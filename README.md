# Descarga

App de descarga de cartões para o set, no Mac. Copia cada cartão (câmera, som, fotos) para **dois ou mais HDs ao mesmo tempo**, relê tudo do disco
para conferir por hash e organiza a diária em pastas, com relatórios. Funciona sem internet: ela só serve para saber se há versão nova e para o aviso no celular.

> **Versão 1.24, em teste.** Passou pelos testes automáticos, com cartões simulados. Ainda não foi usada com cartão e HD de verdade, nem com o
> Resolve aberto. Antes de levar para o set, faça uma descarga de ensaio, com um cartão que já tenha cópia segura.

## O que faz

- **Copia e confere:** XXH64, MD5, SHA-1, SHA-256 ou SHA-512, com releitura dos HDs e, por opção, do próprio cartão. Grava ASC MHL (com XXH64, MD5 ou SHA-1).
- **Nunca sobrescreve mídia.** Uma cópia interrompida pode ser retomada.
- **Numera os cartões** pela fonte (A001, SD001…) e reconhece cartão já descarregado.
- **Reconhece a câmera** pelo modelo e pela letra dos clipes, tira a data da diária da gravação e só copia o que não bate depois da sua confirmação.
- **Conserta depois:** confere os HDs de novo, muda um cartão de diária e marca arquivos retirados, sem tocar na mídia.
- **Relatórios da diária:** um frame por clipe, TC, notas do log, resumo em PDF, folha de frames e frames com burn-in.
- **Leva para a edição:** bins e timeline sincronizada pelo som no DaVinci Resolve Studio, ou XML para o Premiere.
- **Duas equipes no mesmo dia**, cada uma com a sua câmera e o seu som.
- **Modo claro e escuro:** segue o Mac, ou fica no que você escolher no alto da janela.
- **Avisa no celular** quando a cópia termina ou dá problema.

## Instalar

Precisa de macOS 12 ou mais novo (Apple Silicon ou Intel) e das Command Line Tools da Apple, que trazem o Python e o compilador:

```bash
xcode-select --install
```

Na pasta do repositório, monte o app:

```bash
zsh app/montar_app.sh
```

Ele sai em `pronto/Descarga.app`. Arraste para Aplicativos.

Para ter frames, TC e alertas nos relatórios, instale também o ffmpeg (com o [Homebrew](https://brew.sh)). Sem ele, a cópia e a conferência
funcionam igual.

```bash
brew install ffmpeg
```

## Atualizar

Ao abrir com internet, o app pergunta ao GitHub qual é a última versão. Se houver uma mais nova, aparece o botão **Atualizar para…** no alto da
janela. Nada muda sem o seu clique. O app baixa a versão nova, confere e troca; depois é só fechar e abrir. A anterior fica guardada em
`~/Library/Application Support/Descarga/versao_anterior/`: para voltar, ponha esse `Descarga.app` no lugar do novo.

Não atualize no meio de uma diária. Essa consulta não envia nenhum dado do projeto.

## Criar o projeto

Abra o app e escolha **Novo projeto**. No editor, preencha o nome, a pasta nos HDs, a conferência, quantas cópias liberam o cartão e as fontes
(câmeras, gravadores, fotos), cada uma com o prefixo do rolo. Tudo fica num `projeto.json`; o
[`projeto.exemplo.json`](projeto.exemplo.json) mostra o formato.

Para câmera em log, escolha a curva na fonte: `slog3`, `clog2` ou uma LUT `.cube` posta na pasta do projeto. Ela só muda os frames dos
relatórios, nunca a mídia.

Apareceu câmera, gravador ou equipe nova no meio do projeto? Na tela do cartão, escolha **+ Nova câmera, som ou outra fonte…** ou **+ Nova equipe…**.
Fica salva no projeto, e dá para fazer durante uma cópia.

## Aviso no celular

Em **Projeto… › Aviso no celular**, clique em **Ligar o aviso**. Instale o app gratuito [ntfy](https://ntfy.sh) no celular (iPhone ou Android), assine o
canal que aparece na tela e clique em **Mandar um teste**. Quem mais precisar do aviso assina o mesmo canal.

A mensagem passa pelo servidor do ntfy e leva só o número do cartão, o tamanho e o resultado, nunca o nome do projeto. Trate o canal como senha. O aviso
não substitui a tela: se ele não chegar, confira no Mac, e só formate com o **PODE FORMATAR**.

## Rotina com cada cartão

1. Monte o cartão e clique nele na coluna **Cartão**.
2. Confira a fonte e a data. Até a hora da virada (padrão 6h), o app sugere a diária do dia anterior.
3. Marque os HDs de destino.
4. Confira a prévia do rolo e do caminho e clique em **Descarregar**.
5. Espere até o fim, inclusive a etapa de metadados e frames. **Só tire e só formate o cartão quando aparecer PODE FORMATAR.** Amarelo é conferido, mas
   com menos cópias do que o projeto pede. Vermelho é: não formate.

Se uma cópia não conferir, apague no HD só os arquivos da lista vermelha e descarregue de novo no mesmo rolo.

## O que sai no HD

```
MEU_PROJETO/
  _DESCARGAS/descargas.json       índice dos rolos: é dele que sai a numeração, não apague
  D01_260115/
    00_RELATORIOS/                relatório, resumo, hashes, planilhas de log, frames
    01_CAMERAS/CAM_A_FX3/A001/    o cartão inteiro, com a estrutura original
    02_SOM-DIRETO/SD001/
    03_OUTROS/FOTOS/F001/
```

O `LOG_A001.csv` é a planilha de quem faz o log (cena, plano, take, notas). Preencha e clique em **Refazer relatórios**.

## DaVinci Resolve e Premiere

O Resolve precisa ser a versão **Studio**, estar aberto, sem nenhum diálogo na tela, e com Preferências › Sistema › Geral › *Uso de scripts
externos* em **Local**. O app escreve no projeto aberto: na primeira vez, use um projeto de teste. Para o Premiere, ele grava um XML para importar.

O sync usa a forma de onda. No Mac, a conta sai da biblioteca Accelerate, da Apple. Onde ela não existe, sai de uma versão em Python, com as
mesmas respostas e mais lenta. `DESCARGA_SYNC=python` força a segunda.

## Linha de comando

```bash
python3 descarga.py copiar --projeto projeto.json --origem /Volumes/CARTAO --fonte A --destinos /Volumes/HD1 /Volumes/HD2
```

```bash
python3 descarga.py verificar /Volumes/HD1/MEU_PROJETO
```

`verificar` relê um HD inteiro e compara com os hashes da descarga: serve para o HD que sai do set. `python3 descarga.py --help` lista o resto.

## Linux e Windows

Ainda não. A janela do app, o burn-in, a lista e a ejeção de cartões são de Mac. A conferência também: ela depende de um recurso do macOS para ler do
disco, e não da memória.

## Mexer no código

O app é um arquivo só, `descarga.py`, e usa apenas a biblioteca padrão (Python 3.9 ou mais novo). A janela fica em `app/main.swift`. Os testes precisam do
ffmpeg:

```bash
python3 testes/test_descarga.py
```

Para saber se uma mudança alterou algum arquivo gravado, compare a versão de antes com a nova:

```bash
python3 testes/comparar.py antes/descarga.py descarga.py
```

### Publicar uma versão

Mude `VERSAO` no `descarga.py`, rode os testes, monte o app e publique com a etiqueta igual à versão. O botão de atualizar procura exatamente o arquivo
`Descarga.app.zip`.

```bash
zsh app/montar_app.sh
```

```bash
ditto -c -k --keepParent pronto/Descarga.app pronto/Descarga.app.zip
```

```bash
gh release create v1.21 pronto/Descarga.app.zip --title "Descarga 1.21" --notes "O que mudou"
```

## Como foi feito

O código foi escrito com o Claude Code, da Anthropic, a partir do trabalho de descarga num set de verdade.

## Licença

[MIT](LICENSE): use, mude e compartilhe, mantendo o crédito. O app vem sem garantia.
