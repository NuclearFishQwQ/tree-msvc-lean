param([string]$Lean = "lean")
$ErrorActionPreference = "Stop"
$oldPath = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
  $build = Join-Path $PSScriptRoot (".check-" + [guid]::NewGuid().ToString("N"))
  New-Item -ItemType Directory -Path $build | Out-Null
  $env:LEAN_PATH = $build
  & $Lean --version
  if ($LASTEXITCODE -ne 0) { throw "Lean unavailable" }
  $modules = @("Proof","Branch","Compose","Gadget","Formula","Machine","Primitives","Time","Verifier","Triples","Main",
               "FiveShape","FiveCenter","FiveMetric","FiveScan","FiveTime","DiameterFive","FiveOrder",
               "DegreeArithmetic","DegreeStations","DegreeSpine","DegreeChains",
               "DegreeConstruction","DegreeReduction","DegreeBounds","DegreeSize","DegreeTheorem",
               "DegreeBudget","DegreeClique","DegreeCliqueCorrect","DegreeCliqueFinal",
               "DegreeCliqueSize","DegreePathwidth")
  foreach ($name in $modules) {
    Write-Output ("Checking " + $name + ".lean")
    $src = Join-Path $PSScriptRoot ($name + ".lean")
    $target = Join-Path $build ($name + ".olean")
    & $Lean -t 0 '-DwarningAsError=true' -o $target $src
    if ($LASTEXITCODE -ne 0) { throw ("Lean check failed in " + $name) }
  }
  Write-Output "All $($modules.Length) modules passed."
} finally {
  $env:LEAN_PATH = $oldPath
  Pop-Location
}
