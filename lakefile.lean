import Lake
open Lake DSL

package "LeanSMS" where
  version := v!"0.1.0"

require "mathlib" from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.24.0-rc1"

@[default_target]
lean_lib "LeanSMS" where

lean_exe "murty-simon-generate" where
  root := `LeanSMS.Examples.MurtySimonGenerateParam

lean_exe "turan-generate" where
  root := `LeanSMS.Examples.TuranGenerateParam

lean_exe "cages-generate" where
  root := `LeanSMS.Examples.CagesGenerateParam
