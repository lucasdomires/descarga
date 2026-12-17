// Descarga.app: janela nativa para o descarga.py (o motor de cópia e conferência).
// O app acha o projeto.json ao lado dele, sobe o motor em Python sem abrir Terminal nem navegador e mostra a tela
// numa janela própria. Ao sair no meio de uma cópia, pergunta antes. Mostra a porcentagem no ícone do Dock e toca um
// som quando o cartão termina. Roda em Apple Silicon e Intel, macOS 12 ou mais novo.
import Cocoa
import UniformTypeIdentifiers
import WebKit

final class App: NSObject, NSApplicationDelegate, NSWindowDelegate, WKUIDelegate, WKNavigationDelegate,
    WKScriptMessageHandler {
    var janela: NSWindow!
    var web: WKWebView!
    var motor: Process?
    var saida = ""
    var erros = ""
    var urlMotor: URL?
    var saindo = false
    var rodando = false
    var ultimoFim = ""
    var ultimaFase = "?"
    var nFoto = 0
    var criarNovo = false
    let debug = ProcessInfo.processInfo.environment["DESCARGA_DEBUG"].map { URL(fileURLWithPath: $0) }

    // MARK: início

    func applicationDidFinishLaunching(_ n: Notification) {
        montarMenu()
        let cfg = WKWebViewConfiguration()
        cfg.userContentController.add(self, name: "descarga")
        web = WKWebView(frame: NSRect(x: 0, y: 0, width: 1280, height: 860), configuration: cfg)
        web.uiDelegate = self
        web.navigationDelegate = self
        janela = NSWindow(contentRect: NSRect(x: 0, y: 0, width: 1280, height: 860),
                          styleMask: [.titled, .closable, .miniaturizable, .resizable], backing: .buffered, defer: false)
        janela.title = "Descarga"
        janela.contentView = web
        janela.delegate = self
        janela.minSize = NSSize(width: 900, height: 600)
        janela.setFrameAutosaveName("DescargaJanela")
        if !janela.setFrameUsingName("DescargaJanela") { janela.center() }
        janela.makeKeyAndOrderFront(nil)
        NSApp.activate(ignoringOtherApps: true)
        mostrar("Abrindo…", "")
        iniciarMotor()
    }

    /// O último projeto aberto; senão o projeto.json ao lado do app; senão pergunta (abrir ou criar).
    func acharProjeto() -> URL? {
        let fm = FileManager.default
        if let s = UserDefaults.standard.string(forKey: "projeto"), fm.fileExists(atPath: s) {
            return URL(fileURLWithPath: s)
        }
        let aoLado = Bundle.main.bundleURL.deletingLastPathComponent().appendingPathComponent("projeto.json")
        if fm.fileExists(atPath: aoLado.path) { return aoLado }
        let a = NSAlert()
        a.messageText = "Qual projeto?"
        a.informativeText = "Cada projeto tem uma pasta com o arquivo projeto.json (câmeras, som, pastas nos HDs). "
            + "Abra um que já existe ou crie um novo."
        a.addButton(withTitle: "Criar projeto novo…")
        a.addButton(withTitle: "Abrir projeto…")
        a.addButton(withTitle: "Sair")
        switch a.runModal() {
        case .alertFirstButtonReturn:
            guard let d = painelNovo() else { return nil }
            criarNovo = true
            return d.appendingPathComponent("projeto.json")
        case .alertSecondButtonReturn:
            return painelAbrir()
        default:
            return nil
        }
    }

    func painelAbrir() -> URL? {
        let p = NSOpenPanel()
        p.message = "Escolha o projeto.json (ou a pasta do projeto)."
        p.prompt = "Abrir projeto"
        p.allowedContentTypes = [.json]
        p.canChooseDirectories = true
        p.allowsMultipleSelection = false
        guard p.runModal() == .OK, var u = p.url else { return nil }
        if u.hasDirectoryPath || u.pathExtension.lowercased() != "json" { u = u.appendingPathComponent("projeto.json") }
        return u
    }

    func painelNovo() -> URL? {
        let p = NSOpenPanel()
        p.message = "Escolha ou crie (Nova Pasta) a pasta do projeto novo. O nome da pasta vira o nome do projeto."
        p.prompt = "Criar o projeto aqui"
        p.canChooseFiles = false
        p.canChooseDirectories = true
        p.canCreateDirectories = true
        p.allowsMultipleSelection = false
        guard p.runModal() == .OK, let u = p.url else { return nil }
        return u
    }

    /// Chama uma função da tela com um caminho (escapado como JSON).
    func tela(_ funcao: String, _ caminho: String) {
        guard let d = try? JSONSerialization.data(withJSONObject: [caminho]),
              let s = String(data: d, encoding: .utf8) else { return }
        web.evaluateJavaScript("\(funcao)(\(s)[0])", completionHandler: nil)
    }

    @objc func menuNovo() {
        guard urlMotor != nil else { return }
        if let d = painelNovo() { tela("projetoNovo", d.path) }
    }

    @objc func menuAbrir() {
        guard urlMotor != nil else { return }
        if let u = painelAbrir() { tela("projetoAbrir", u.path) }
    }

    @objc func menuEditar() {
        guard urlMotor != nil else { return }
        web.evaluateJavaScript("abrirEditor()", completionHandler: nil)
    }

    func acharPython() -> String? {
        let cands = ["/opt/homebrew/bin/python3", "/usr/local/bin/python3",
                     "/Library/Developer/CommandLineTools/usr/bin/python3",
                     "/Applications/Xcode.app/Contents/Developer/usr/bin/python3"]
        return cands.first { FileManager.default.isExecutableFile(atPath: $0) }
    }

    func iniciarMotor() {
        guard let projeto = acharProjeto() else {
            mostrar("Nenhum projeto escolhido", "Ponha o <b>projeto.json</b> na mesma pasta do Descarga.app e abra de novo.")
            return
        }
        guard let py = acharPython() else {
            mostrar("Falta o Python da Apple",
                    "O Descarga precisa das <b>Ferramentas de Linha de Comando</b> da Apple (grátis). Abra o Terminal, "
                    + "digite <code>xcode-select --install</code>, aperte Enter e clique em <b>Instalar</b>. "
                    + "Depois abra o Descarga de novo.")
            return
        }
        guard let script = Bundle.main.url(forResource: "descarga", withExtension: "py") else {
            mostrar("App incompleto", "O descarga.py não está dentro do app. Monte o app de novo.")
            return
        }
        let p = Process()
        p.executableURL = URL(fileURLWithPath: py)
        p.arguments = ["-u", script.path, "app", "--projeto", projeto.path, "--sem-navegador"] + (criarNovo ? ["--criar"] : [])
        var env = ProcessInfo.processInfo.environment
        env["DESCARGA_PAI"] = String(getpid())
        env["DESCARGA_BIN"] = [projeto.deletingLastPathComponent().path, Bundle.main.resourcePath ?? ""]
            .joined(separator: ":")
        env["PATH"] = "/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin:/usr/sbin:/sbin"
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        p.environment = env
        let out = Pipe(), err = Pipe()
        p.standardOutput = out
        p.standardError = err
        out.fileHandleForReading.readabilityHandler = { [weak self] h in
            let t = String(decoding: h.availableData, as: UTF8.self)
            DispatchQueue.main.async { self?.leuSaida(t) }
        }
        err.fileHandleForReading.readabilityHandler = { [weak self] h in
            let t = String(decoding: h.availableData, as: UTF8.self)
            DispatchQueue.main.async { self?.erros = String(((self?.erros ?? "") + t).suffix(4000)) }
        }
        p.terminationHandler = { [weak self] _ in
            DispatchQueue.main.async { self?.motorParou() }
        }
        do { try p.run() } catch {
            mostrar("Não consegui abrir o motor", "\(error.localizedDescription)")
            return
        }
        motor = p
    }

    func leuSaida(_ t: String) {
        saida += t
        guard urlMotor == nil,
              let r = saida.range(of: #"http://127\.0\.0\.1:\d+/\?t=[A-Za-z0-9_\-]+"#, options: .regularExpression),
              let u = URL(string: String(saida[r])) else { return }
        urlMotor = u
        let abrir = criarNovo ? URL(string: u.absoluteString + "#editar") ?? u : u
        if let d = debug {
            try? FileManager.default.createDirectory(at: d, withIntermediateDirectories: true)
            try? u.absoluteString.write(to: d.appendingPathComponent("url.txt"), atomically: true, encoding: .utf8)
        }
        web.load(URLRequest(url: abrir))
    }

    func motorParou() {
        rodando = false
        NSApp.dockTile.badgeLabel = nil
        if saindo { return }
        let det = (erros + "\n" + saida).trimmingCharacters(in: .whitespacesAndNewlines)
        mostrar("O motor do Descarga parou",
                "Feche e abra o app de novo. Se parou no meio de uma cópia, use <b>Retomar/conferir</b> no mesmo "
                + "rolo.<pre>\(esc(String(det.suffix(1500))))</pre>")
    }

    // MARK: sair

    func applicationShouldTerminate(_ s: NSApplication) -> NSApplication.TerminateReply {
        if rodando {
            let a = NSAlert()
            a.alertStyle = .critical
            a.messageText = "Tem uma descarga em andamento"
            a.informativeText = "Se sair agora, a cópia é cancelada e o cartão NÃO pode ser formatado. "
                + "Os arquivos pela metade são apagados; depois é só descarregar o cartão de novo."
            a.addButton(withTitle: "Continuar descarregando")
            a.addButton(withTitle: "Cancelar a cópia e sair")
            if a.runModal() == .alertFirstButtonReturn { return .terminateCancel }
        }
        encerrarMotor()
        return .terminateNow
    }

    func encerrarMotor() {
        saindo = true
        guard let p = motor, p.isRunning else { return }
        p.interrupt()  // o motor cancela a cópia, limpa os parciais e fecha
        let limite = Date().addingTimeInterval(10)
        while p.isRunning && Date() < limite { RunLoop.current.run(until: Date().addingTimeInterval(0.1)) }
        if p.isRunning { p.terminate() }
    }

    func windowShouldClose(_ w: NSWindow) -> Bool {
        NSApp.terminate(nil)
        return false
    }

    func applicationShouldTerminateAfterLastWindowClosed(_ s: NSApplication) -> Bool { true }

    // MARK: recados da tela

    func userContentController(_ u: WKUserContentController, didReceive m: WKScriptMessage) {
        guard let d = m.body as? [String: Any] else { return }
        if let e = d["escolher"] as? String {
            DispatchQueue.main.async { e == "novo" ? self.menuNovo() : self.menuAbrir() }
            return
        }
        if let t = d["copiar"] as? String {  // texto do resumo da diária para o WhatsApp
            DispatchQueue.main.async {
                NSPasteboard.general.clearContents()
                NSPasteboard.general.setString(t, forType: .string)
            }
            return
        }
        if let pj = d["projeto"] as? String, !pj.isEmpty, UserDefaults.standard.string(forKey: "projeto") != pj {
            UserDefaults.standard.set(pj, forKey: "projeto")
        }
        if let t = d["titulo"] as? String { janela.title = t }
        if let t = d["tema"] as? String {  // a barra da janela acompanha a tela; nil = igual ao Mac
            let nome: NSAppearance.Name? = t == "claro" ? .aqua : t == "escuro" ? .darkAqua : nil
            if janela.appearance?.name != nome { janela.appearance = nome.flatMap { NSAppearance(named: $0) } }
        }
        rodando = d["rodando"] as? Bool ?? false
        let pct = d["pct"] as? Double ?? 0
        let fim = d["fim"] as? String ?? ""
        let pode = d["pode"] as? Bool ?? false
        if rodando {
            NSApp.dockTile.badgeLabel = "\(Int(pct))%"
        } else if !fim.isEmpty {
            NSApp.dockTile.badgeLabel = pode ? "OK" : "!"
            if fim != ultimoFim {
                ultimoFim = fim
                NSSound(named: pode ? "Glass" : "Basso")?.play()
                NSApp.requestUserAttention(.criticalRequest)
            }
        } else {
            NSApp.dockTile.badgeLabel = nil
        }
        let fase = (d["fase"] as? String ?? "") + (fim.isEmpty ? "" : (pode ? "_pode" : "_nao"))
        if debug != nil && fase != ultimaFase {
            ultimaFase = fase
            DispatchQueue.main.asyncAfter(deadline: .now() + 0.8) { self.foto(fase.isEmpty ? "parado" : fase) }
        }
    }

    func foto(_ nome: String) {
        guard let d = debug else { return }
        nFoto += 1
        let arq = d.appendingPathComponent(String(format: "%02d_%@.png", nFoto, nome))
        web.takeSnapshot(with: nil) { img, _ in
            guard let img = img, let t = img.tiffRepresentation, let r = NSBitmapImageRep(data: t),
                  let png = r.representation(using: .png, properties: [:]) else { return }
            try? png.write(to: arq)
        }
    }

    // MARK: alert / confirm da tela, links

    func webView(_ w: WKWebView, runJavaScriptAlertPanelWithMessage msg: String, initiatedByFrame f: WKFrameInfo,
                 completionHandler: @escaping () -> Void) {
        let a = NSAlert()
        a.messageText = msg
        a.addButton(withTitle: "OK")
        a.beginSheetModal(for: janela) { _ in completionHandler() }
    }

    func webView(_ w: WKWebView, runJavaScriptConfirmPanelWithMessage msg: String, initiatedByFrame f: WKFrameInfo,
                 completionHandler: @escaping (Bool) -> Void) {
        let a = NSAlert()
        a.messageText = msg
        a.addButton(withTitle: "Sim")
        a.addButton(withTitle: "Não")
        a.beginSheetModal(for: janela) { r in completionHandler(r == .alertFirstButtonReturn) }
    }

    func webView(_ w: WKWebView, createWebViewWith c: WKWebViewConfiguration, for a: WKNavigationAction,
                 windowFeatures: WKWindowFeatures) -> WKWebView? {
        if let u = a.request.url { NSWorkspace.shared.open(u) }
        return nil
    }

    func webView(_ w: WKWebView, decidePolicyFor a: WKNavigationAction,
                 decisionHandler: @escaping (WKNavigationActionPolicy) -> Void) {
        if let u = a.request.url, let h = u.host, h != "127.0.0.1", u.scheme?.hasPrefix("http") == true {
            NSWorkspace.shared.open(u)
            decisionHandler(.cancel)
            return
        }
        decisionHandler(.allow)
    }

    func webView(_ w: WKWebView, didFinish n: WKNavigation!) {
        if debug != nil && urlMotor != nil {
            DispatchQueue.main.asyncAfter(deadline: .now() + 2) { self.foto("inicio") }
        }
    }

    // MARK: telas de aviso e menu

    func esc(_ s: String) -> String {
        s.replacingOccurrences(of: "&", with: "&amp;").replacingOccurrences(of: "<", with: "&lt;")
    }

    func mostrar(_ titulo: String, _ corpo: String) {
        let html = """
        <html><body style="margin:0;background:Canvas;color:CanvasText;font:16px/1.5 -apple-system,sans-serif;
        display:flex;align-items:center;justify-content:center;height:100vh"><div style="max-width:640px;padding:30px">
        <h1 style="font-size:26px">\(titulo)</h1><p>\(corpo)</p></div>
        <style>:root{color-scheme:light dark}pre{white-space:pre-wrap;font-size:12px;background:rgba(128,128,128,.15);padding:10px;border-radius:8px}
        code{background:rgba(128,128,128,.25);padding:2px 6px;border-radius:5px}</style></body></html>
        """
        web.loadHTMLString(html, baseURL: nil)
    }

    @objc func recarregar() { if let u = urlMotor { web.load(URLRequest(url: u)) } }
    @objc func maior() { web.pageZoom = min(web.pageZoom + 0.1, 2) }
    @objc func menor() { web.pageZoom = max(web.pageZoom - 0.1, 0.6) }
    @objc func normal() { web.pageZoom = 1 }

    func montarMenu() {
        let barra = NSMenu()
        func sub(_ t: String, _ itens: [NSMenuItem]) {
            let i = NSMenuItem(title: t, action: nil, keyEquivalent: "")
            let m = NSMenu(title: t)
            itens.forEach { m.addItem($0) }
            i.submenu = m
            barra.addItem(i)
        }
        func it(_ t: String, _ s: Selector?, _ k: String, _ alvo: AnyObject? = nil) -> NSMenuItem {
            let i = NSMenuItem(title: t, action: s, keyEquivalent: k)
            i.target = alvo
            return i
        }
        sub("Descarga", [it("Ocultar o Descarga", #selector(NSApplication.hide(_:)), "h"), .separator(),
                         it("Sair do Descarga", #selector(NSApplication.terminate(_:)), "q")])
        sub("Arquivo", [it("Novo projeto…", #selector(menuNovo), "n", self), it("Abrir projeto…", #selector(menuAbrir), "o", self),
                        .separator(), it("Editar projeto…", #selector(menuEditar), ",", self)])
        sub("Editar", [it("Desfazer", Selector(("undo:")), "z"), it("Refazer", Selector(("redo:")), "Z"), .separator(),
                       it("Recortar", #selector(NSText.cut(_:)), "x"), it("Copiar", #selector(NSText.copy(_:)), "c"),
                       it("Colar", #selector(NSText.paste(_:)), "v"),
                       it("Selecionar tudo", #selector(NSText.selectAll(_:)), "a")])
        sub("Visualizar", [it("Letra maior", #selector(maior), "+", self), it("Letra menor", #selector(menor), "-", self),
                           it("Tamanho normal", #selector(normal), "0", self), .separator(),
                           it("Recarregar a tela", #selector(recarregar), "r", self)])
        sub("Janela", [it("Minimizar", #selector(NSWindow.miniaturize(_:)), "m")])
        NSApp.mainMenu = barra
    }
}

let app = NSApplication.shared
let delegado = App()
app.delegate = delegado
app.setActivationPolicy(.regular)
app.run()
