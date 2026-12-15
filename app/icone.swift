// Desenha o ícone do Descarga (1024 px): cartão de memória com uma seta para baixo e um selo verde de conferido.
// Uso: swift icone.swift saida.png
import Cocoa

let lado: CGFloat = 1024
let img = NSImage(size: NSSize(width: lado, height: lado))
img.lockFocus()
let fundo = NSBezierPath(roundedRect: NSRect(x: 100, y: 100, width: 824, height: 824), xRadius: 185, yRadius: 185)
NSGradient(starting: NSColor(calibratedRed: 0.16, green: 0.19, blue: 0.23, alpha: 1),
           ending: NSColor(calibratedRed: 0.07, green: 0.08, blue: 0.10, alpha: 1))!.draw(in: fundo, angle: -90)

// cartão (canto cortado)
let c = NSBezierPath()
c.move(to: NSPoint(x: 330, y: 250)); c.line(to: NSPoint(x: 694, y: 250)); c.line(to: NSPoint(x: 694, y: 780))
c.line(to: NSPoint(x: 430, y: 780)); c.line(to: NSPoint(x: 330, y: 680)); c.close()
NSColor(calibratedRed: 0.30, green: 0.62, blue: 1.0, alpha: 1).setFill(); c.fill()
for i in 0..<4 {  // contatos
    let x = 445 + CGFloat(i) * 56
    NSColor(calibratedWhite: 1, alpha: 0.85).setFill()
    NSBezierPath(roundedRect: NSRect(x: x, y: 660, width: 34, height: 86), xRadius: 8, yRadius: 8).fill()
}
// seta para baixo
let s = NSBezierPath()
s.move(to: NSPoint(x: 482, y: 600)); s.line(to: NSPoint(x: 542, y: 600)); s.line(to: NSPoint(x: 542, y: 450))
s.line(to: NSPoint(x: 600, y: 450)); s.line(to: NSPoint(x: 512, y: 330)); s.line(to: NSPoint(x: 424, y: 450))
s.line(to: NSPoint(x: 482, y: 450)); s.close()
NSColor.white.setFill(); s.fill()
// selo verde
let selo = NSBezierPath(ovalIn: NSRect(x: 600, y: 180, width: 250, height: 250))
NSColor(calibratedRed: 0.18, green: 0.75, blue: 0.36, alpha: 1).setFill(); selo.fill()
NSColor(calibratedRed: 0.07, green: 0.08, blue: 0.10, alpha: 1).setStroke(); selo.lineWidth = 22; selo.stroke()
let v = NSBezierPath()
v.move(to: NSPoint(x: 662, y: 305)); v.line(to: NSPoint(x: 712, y: 255)); v.line(to: NSPoint(x: 792, y: 350))
v.lineWidth = 34; v.lineCapStyle = .round; v.lineJoinStyle = .round
NSColor.white.setStroke(); v.stroke()
img.unlockFocus()

let rep = NSBitmapImageRep(bitmapDataPlanes: nil, pixelsWide: 1024, pixelsHigh: 1024, bitsPerSample: 8,
                           samplesPerPixel: 4, hasAlpha: true, isPlanar: false, colorSpaceName: .deviceRGB,
                           bytesPerRow: 0, bitsPerPixel: 0)!
NSGraphicsContext.saveGraphicsState()
NSGraphicsContext.current = NSGraphicsContext(bitmapImageRep: rep)
img.draw(in: NSRect(x: 0, y: 0, width: 1024, height: 1024))
NSGraphicsContext.restoreGraphicsState()
try! rep.representation(using: .png, properties: [:])!.write(to: URL(fileURLWithPath: CommandLine.arguments[1]))
