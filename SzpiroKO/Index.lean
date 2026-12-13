module
public import SzpiroKO.Orders

@[expose] public section
noncomputable section
namespace SzpiroKO
open WeierstrassCurve Corollaries
variable {p : ℕ} [hp : Fact p.Prime] {V : WeierstrassCurve ℤ_[p]}

theorem integral_y {x y : ℚ_[p]} (h : (V.baseChange ℚ_[p]).toAffine.Equation x y)
    (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  let t : ℤ_[p] := ⟨x,hx⟩
  let b := V.a₁*t+V.a₃
  let c := t^3+V.a₂*t^2+V.a₄*t+V.a₆
  have he : y^2 = c - (b:ℚ_[p])*y := by
    rw [Affine.equation_iff] at h
    change y^2 + (V.a₁:ℚ_[p])*x*y + (V.a₃:ℚ_[p])*y = (c:ℚ_[p]) at h
    change y^2 = (c:ℚ_[p]) - ((V.a₁:ℚ_[p])*x+V.a₃)*y
    linear_combination h
  by_contra! hn
  have a := Padic.nonarchimedean (c:ℚ_[p]) (-((b:ℚ_[p])*y))
  rw [← sub_eq_add_neg,← he,norm_pow,norm_neg,norm_mul] at a
  have t' : ‖y‖^2 ≤ ‖y‖ := a.trans (max_le (c.2.trans hn.le)
    (mul_le_of_le_one_left (norm_nonneg _) b.2))
  nlinarith

theorem singular_sq {x y : ℚ_[p]} (h : (V.baseChange ℚ_[p]).toAffine.Equation x y)
    (hx : ‖x‖ ≤ 1) (hy : ‖2*y + V.a₁*x + V.a₃‖ < 1)
    (hz : ‖V.a₁*y - (3*x^2 + 2*V.a₂*x + V.a₄)‖ < 1) :
    (p:ℤ_[p])^2 ∣ V.Δ := by
  let t : ℤ_[p] := ⟨x,hx⟩
  let u : ℤ_[p] := ⟨y,integral_y h hx⟩
  let C : VariableChange ℤ_[p] := ⟨1,t,0,u⟩
  let U := C • V
  have e : V.toAffine.Equation t u := by
    rw [Affine.equation_iff]
    exact PadicInt.coe_inj.mp ((Affine.equation_iff _ _).mp h)
  have a6 : U.a₆ = 0 := by
    rw [Affine.equation_iff_variableChange,Affine.equation_zero] at e
    exact e
  have a3 : (p:ℤ_[p]) ∣ U.a₃ := by
    rw [← PadicInt.norm_lt_one_iff_dvd,show U.a₃ = 2*u+V.a₁*t+V.a₃ by
      simp [U,C,variableChange_def];ring]
    exact hy
  have a4 : (p:ℤ_[p]) ∣ U.a₄ := by
    rw [← PadicInt.norm_lt_one_iff_dvd,show U.a₄ = -(V.a₁*u-(3*t^2+2*V.a₂*t+V.a₄)) by
      simp [U,C,variableChange_def];ring,norm_neg]
    exact hz
  have de : V.Δ = U.Δ := by simp [U,C,variableChange_Δ]
  rw [de]
  have b6 : (p:ℤ_[p])^2 ∣ U.b₆ := by
    rw [b₆,a6,mul_zero,add_zero]
    exact pow_dvd_pow_of_dvd a3 _
  have b4 : (p:ℤ_[p]) ∣ U.b₄ := dvd_add (dvd_mul_of_dvd_right a4 _) (dvd_mul_of_dvd_right a3 _)
  have b8 : (p:ℤ_[p])^2 ∣ U.b₈ := by
    simp only [b₈,a6,mul_zero,add_zero,zero_sub]
    exact dvd_sub (dvd_add (dvd_neg.mpr (times (dvd_mul_of_dvd_right (first a3) _) (first a4)))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd a3 _) _)) (pow_dvd_pow_of_dvd a4 _)
  exact disc_from_b (a:=0) (by simp) (first b4) b6 b8 (by decide) (by decide) (by decide) (by decide)

theorem index_one (hd : ¬ (p:ℤ_[p])^2 ∣ V.Δ) : localIndex V = 1 := by
  classical
  have eq : nonsingularPoints V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P x y h _
    rintro ⟨hx,hy,hz⟩
    exact hd (singular_sq h.1 hx hy hz)
  rw [localIndex,eq,AddSubgroup.closure_univ,AddSubgroup.index_top]

end SzpiroKO
