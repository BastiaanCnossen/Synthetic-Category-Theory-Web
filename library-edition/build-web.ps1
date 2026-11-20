$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    & node build.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Conversion failed.' }
    & node diagrams.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Diagram compilation failed; see tmp/diagram-report.json.' }
    & node finalize.mjs
    if ($LASTEXITCODE -ne 0) { throw 'Validation failed; the previous bundle was kept.' }
} finally {
    Pop-Location
}
