module
import Lean
import SzpiroKO.Solution
import SzpiroTamagawa.Degenerate

/- Package-local adaptation of the MathMoonshots.Audit namespace sweep. -/
#print axioms SzpiroKO.effective_rational_szpiro
#print axioms SzpiroKO.effective_rational_faltings_height
#print axioms SzpiroKO.divisor_product_real
#print axioms SzpiroKO.index_simple
#print axioms SzpiroKO.effective_rational_tamagawa_bound
#print axioms SzpiroKO.field_szpiro_of_abc
#print axioms SzpiroKO.field_sharp
#print axioms SzpiroKO.field_original
#print axioms SzpiroKO.K_EV_primrec
#print axioms SzpiroKO.constantComputable
#print axioms SzpiroKO.component_bound_all_primes
#print axioms SzpiroKO.effective_rational_tamagawa_unconditional
#print axioms SzpiroTamagawa.Node.counterexample
open Lean in
run_meta do
  let allowed : Std.HashSet Name :=
    Std.HashSet.ofList [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut violations : Array (Name × Array Name) := #[]
  for (declName, _) in env.constants.map₁.toList do
    if (`SzpiroKO).isPrefixOf declName || (`SzpiroTamagawa).isPrefixOf declName then
      checked := checked + 1
      let axioms ← Lean.collectAxioms declName
      let bad := axioms.filter fun ax => !allowed.contains ax
      if !bad.isEmpty then
        violations := violations.push (declName, bad)
  if !violations.isEmpty then
    throwError m!"Disallowed axioms detected in SzpiroKO and SzpiroTamagawa: {violations}"
  logInfo m!"Unified audit passed: {checked} declarations in SzpiroKO and SzpiroTamagawa \
    verified against standard axioms only."
