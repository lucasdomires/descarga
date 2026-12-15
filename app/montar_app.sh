#!/bin/zsh
# Monta o Descarga.app (Apple Silicon + Intel, macOS 12+) com o descarga.py dentro.
# Uso: zsh montar_app.sh [pasta de saída]   (padrão: pronto/, ao lado do descarga.py)
# Precisa das Command Line Tools (swiftc). O app procura o projeto.json na mesma pasta em que ele estiver.
set -e
AQUI="$(cd "$(dirname "$0")" && pwd)"
SAIDA="${1:-$AQUI/../pronto}"
TMP="$(mktemp -d)"
APP="$TMP/Descarga.app"
mkdir -p "$APP/Contents/MacOS" "$APP/Contents/Resources"

echo "compilando (arm64 + x86_64)…"
swiftc -O -target arm64-apple-macos12 -o "$TMP/Descarga-arm64" "$AQUI/main.swift" -framework Cocoa -framework WebKit
# As Command Line Tools do macOS 27 não trazem mais as bibliotecas de compatibilidade Swift para Intel: compila sem
# elas (o código não usa nada que precise delas). Testado num MacBook Air 2015 Intel com macOS 12.7.6.
swiftc -O -target x86_64-apple-macos12 -runtime-compatibility-version none -o "$TMP/Descarga-x86_64" \
  "$AQUI/main.swift" -framework Cocoa -framework WebKit 2> >(grep -v '^ld: warning' >&2)
lipo -create -output "$APP/Contents/MacOS/Descarga" "$TMP/Descarga-arm64" "$TMP/Descarga-x86_64"

echo "ícone…"
swift "$AQUI/icone.swift" "$TMP/icone.png"
mkdir "$TMP/AppIcon.iconset"
for t in 16 32 128 256 512; do
  sips -z $t $t "$TMP/icone.png" --out "$TMP/AppIcon.iconset/icon_${t}x${t}.png" >/dev/null
  sips -z $((t*2)) $((t*2)) "$TMP/icone.png" --out "$TMP/AppIcon.iconset/icon_${t}x${t}@2x.png" >/dev/null
done
iconutil -c icns "$TMP/AppIcon.iconset" -o "$APP/Contents/Resources/AppIcon.icns"

cp "$AQUI/../descarga.py" "$APP/Contents/Resources/descarga.py"
echo "XXH64 (arm64 + x86_64)…"
python3 "$AQUI/../descarga.py" compilar-xxh64 "$APP/Contents/Resources/xxh64.dylib" >/dev/null
codesign --force -s - "$APP/Contents/Resources/xxh64.dylib"
VER=$(sed -n 's/^VERSAO = "\(.*\)"/\1/p' "$AQUI/../descarga.py")
cat > "$APP/Contents/Info.plist" <<EOF
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
 <key>CFBundleName</key><string>Descarga</string>
 <key>CFBundleDisplayName</key><string>Descarga</string>
 <key>CFBundleIdentifier</key><string>br.edit.descarga</string>
 <key>CFBundleExecutable</key><string>Descarga</string>
 <key>CFBundleIconFile</key><string>AppIcon</string>
 <key>CFBundlePackageType</key><string>APPL</string>
 <key>CFBundleShortVersionString</key><string>$VER</string>
 <key>CFBundleVersion</key><string>$VER</string>
 <key>LSMinimumSystemVersion</key><string>12.0</string>
 <key>LSApplicationCategoryType</key><string>public.app-category.video</string>
 <key>NSHighResolutionCapable</key><true/>
 <key>NSPrincipalClass</key><string>NSApplication</string>
 <key>NSAppTransportSecurity</key><dict><key>NSAllowsLocalNetworking</key><true/></dict>
 <key>NSRemovableVolumesUsageDescription</key><string>O Descarga lê os cartões de câmera e de som para copiá-los.</string>
 <key>NSNetworkVolumesUsageDescription</key><string>O Descarga pode copiar para HDs e pastas na rede.</string>
 <key>NSDesktopFolderUsageDescription</key><string>O projeto do Descarga pode estar na Mesa.</string>
 <key>NSDocumentsFolderUsageDescription</key><string>O projeto do Descarga pode estar em Documentos.</string>
 <key>NSDownloadsFolderUsageDescription</key><string>O projeto do Descarga pode estar em Downloads.</string>
</dict></plist>
EOF

codesign --force --deep -s - "$APP"
mkdir -p "$SAIDA"
rm -rf "$SAIDA/Descarga.app"
ditto "$APP" "$SAIDA/Descarga.app"
rm -rf "$TMP"
echo "pronto: $SAIDA/Descarga.app (versão $VER)"
lipo -archs "$SAIDA/Descarga.app/Contents/MacOS/Descarga"
