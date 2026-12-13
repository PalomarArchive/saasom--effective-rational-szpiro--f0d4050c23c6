module
public import SzpiroKO.Archive

@[expose] public section
namespace SzpiroKO

/-- Integer-only majorant adapted from the rank-two bridge. -/
def tower (m t : ℕ) : ℕ :=
  let s := 2^(10^10 * m * (10^4 * t))
  let S := (2^(2^(s^2)))^200
  let k := 2^(2 * 3^(3^(3^S)))
  3^(3^((k^2)^2 * 3^k))

def K_EV (n : ℕ) : ℕ := 3^(300 + 12*tower 3 (n+7))
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n + 5 : ℕ) + 1 : ℝ)

end SzpiroKO
