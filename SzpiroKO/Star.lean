module
public import SzpiroKO.Orders
public import SzpiroKO.Minimal

@[expose] public section
noncomputable section
namespace SzpiroKO
open WeierstrassCurve Corollaries.ConductorCount
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℤ_[p]}

theorem cancel_p (n k : ℕ) :
    (p:ℤ_[p])^(n+k) ∣ (p:ℤ_[p])^k*x ↔ (p:ℤ_[p])^n ∣ x := by
  rw [add_comm, pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (NeZero.ne _))]

def shifted (p : ℕ) [Fact p.Prime] (z x : ℤ_[p]) : WeierstrassCurve ℤ_[p] :=
  ⟨0,p*(9*z),0,(p:ℤ_[p])^2*x,(p:ℤ_[p])^3*(z*x)⟩

theorem shifted_tate (h : 5 ≤ p) {z : ℤ_[p]} (hz : IsUnit z)
    {n : ℕ} (hn : 1 ≤ n) (hx : (p:ℤ_[p])^n ∣ x) (hx' : ¬ (p:ℤ_[p])^(n+1) ∣ x) :
    IsTateForm (shifted p z x) (.typeIStar n) := by
  have h9 : IsUnit (9:ℤ_[p]) := by convert (u3 h).mul (u3 h) using 1; norm_num
  have a : (p:ℤ_[p])^(n+2) ∣ (p:ℤ_[p])^2*x := (cancel_p _ _).mpr hx
  have b : (p:ℤ_[p])^(n+3) ∣ (p:ℤ_[p])^3*(z*x) :=
    (cancel_p _ _).mpr (dvd_mul_of_dvd_right hx _)
  have c : ¬ (p:ℤ_[p])^2 ∣ p*(9*z) := by
    simpa only [show 2 = 1+1 from rfl, cancel_p, pow_one] using
      (show ¬ (p:ℤ_[p])^(1+1) ∣ (p:ℤ_[p])^1*(9*z) by
        rw [cancel_p,pow_one]; exact unit_iff.mp (h9.mul hz))
  have d : HasStarOrders (shifted p z x) n :=
    ⟨⟨dvd_zero _,first (dvd_mul_right _ _),dvd_zero _,lower a (by omega),b⟩,c⟩
  have e : SatisfiesStarCondition (shifted p z x) n := by
    unfold SatisfiesStarCondition
    split
    · simp only [b₆,shifted,zero_pow (by decide : 2 ≠ 0), zero_add, (u4 h).dvd_mul_left]
      rw [show n+4 = n+1+3 by omega,cancel_p,hz.dvd_mul_left]
      exact hx'
    · intro div
      have t := dvd_sub (lower (power a 2) (by omega : n+5 ≤ (n+2)*2)) div
      simp only [shifted,sub_sub_cancel] at t
      rw [show 4*((p:ℤ_[p])*(9*z))*((p:ℤ_[p])^3*(z*x)) =
        (p:ℤ_[p])^4*((4*(9*z)*z)*x) by ring,show n+5 = n+1+4 by omega,
        cancel_p, (((u4 h).mul (h9.mul hz)).mul hz).dvd_mul_left] at t
      exact hx' t
  cases n with
  | zero => omega
  | succ n => exact ⟨d,e⟩

theorem cubic_zero {a b : ℤ_[p]} (h : 5 ≤ p)
    (hd : (p:ℤ_[p]) ∣ -4*a^3-27*b^2) : (p:ℤ_[p]) ∣ a ↔ (p:ℤ_[p]) ∣ b := by
  constructor
  · intro ha
    have t := dvd_sub (dvd_mul_of_dvd_right (dvd_pow ha (by decide : 3 ≠ 0)) (-4)) hd
    have h27 : IsUnit (27:ℤ_[p]) := by convert (u3 h).pow 3 using 1; norm_num
    rw [sub_sub_cancel,h27.dvd_mul_left] at t
    exact PadicInt.prime_p.dvd_of_dvd_pow t
  · intro hb
    have t := dvd_add hd (dvd_mul_of_dvd_right (dvd_pow hb (by decide : 2 ≠ 0)) 27)
    rw [sub_add_cancel,neg_mul,dvd_neg,(u4 h).dvd_mul_left] at t
    exact PadicInt.prime_p.dvd_of_dvd_pow t

theorem to_star {a b : ℤ_[p]} (h : 5 ≤ p)
    (hd : (p:ℤ_[p]) ∣ -4*a^3-27*b^2) (ha : ¬ (p:ℤ_[p]) ∣ a)
    (hne : (short ((p:ℤ_[p])^2*a) ((p:ℤ_[p])^3*b)).Δ ≠ 0) :
    ∃ (C : VariableChange ℤ_[p]) (n : ℕ),
      IsTateForm (C • short ((p:ℤ_[p])^2*a) ((p:ℤ_[p])^3*b)) (.typeIStar n) := by
  have ua := unit_iff.mpr ha
  have ub := unit_iff.mpr (mt (cubic_zero h hd).mpr ha)
  obtain ⟨z,hz⟩ := (((u2 h).mul ua).dvd : 2*a ∣ -b)
  have bz : b = -(2*a)*z := by linear_combination -hz
  have zu := isUnit_of_mul_isUnit_right (bz ▸ ub : IsUnit (-(2*a)*z))
  let x := a + 27*z^2
  have eq : -4*a^3-27*b^2 = -(4*a^2)*x := by rw [bz]; unfold x; ring
  rw [eq,neg_mul,dvd_neg,((u4 h).mul (ua.pow 2)).dvd_mul_left] at hd
  have xn : x ≠ 0 := by
    intro ex
    apply hne
    have e : -4*a^3-27*b^2 = 0 := by rw [eq,ex,mul_zero]
    simp only [short,Δ,b₂,b₄,b₆,b₈]
    linear_combination 16*(p:ℤ_[p])^6*e
  let C : VariableChange ℤ_[p] := ⟨1,3*p*z,0,0⟩
  have ec : C • short ((p:ℤ_[p])^2*a) ((p:ℤ_[p])^3*b) = shifted p z x := by
    ext1 <;> simp [variableChange_def,short,shifted,C,x,bz] <;> ring
  refine ⟨C,x.valuation,?_⟩
  rw [ec]
  exact shifted_tate h zu ((ord_iff xn _).mp (first hd))
    ((ord_iff xn _).mpr le_rfl) (by rw [ord_iff xn]; omega)
end SzpiroKO
