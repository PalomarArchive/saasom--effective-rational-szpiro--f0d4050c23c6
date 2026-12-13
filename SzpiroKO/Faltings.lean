module
public import SzpiroKO.Size
public import SzpiroKO.Period
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries Corollaries.ConductorCount WeierstrassCurve MeasureTheory Real Filter Metric
variable (V : WeierstrassCurve ℂ) {B : ℝ}

theorem cubic_ae : ∀ᵐ z : ℂ, twoCubic V z ≠ 0 := by
  have h : V.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro he
    have t := V.twoTorsionPolynomial.coeff_eq_a
    rw [he,Polynomial.coeff_zero] at t
    norm_num [twoTorsionPolynomial] at t
  rw [ae_iff]
  simp only [ne_eq,not_not]
  have e : {z | twoCubic V z = 0} = {z | V.twoTorsionPolynomial.toPoly.IsRoot z} := by
    ext z
    simp [Polynomial.IsRoot,eval_toPoly_twoTorsionPolynomial,twoCubic]
  rw [e]
  exact (Polynomial.finite_setOfPred_isRoot h).measure_zero _

theorem disk_estimate (hb : 0 < B) (ha : ‖V.c₄‖ ≤ B^4) (hc : ‖V.c₆‖ ≤ B^6)
    {z : ℂ} (hz : z ∈ ball (-V.b₂/12) (B^2)) : ‖twoCubic V z‖ ≤ 6*B^6 := by
  let t := z - (-V.b₂/12)
  have ht : ‖t‖ ≤ B^2 := (show ‖t‖ < B^2 from by simpa [mem_ball,dist_eq_norm,t] using hz).le
  rw [show twoCubic V z = 4*t^3 - V.c₄*t/12 - V.c₆/216 by
    unfold t twoCubic c₄ c₆;ring]
  apply (norm_sub_le _ _).trans
  have a : ‖4*t^3‖ ≤ 4*(B^2)^3 := by rw [norm_mul,norm_pow];norm_num;gcongr
  have b : ‖V.c₄*t/12‖ ≤ B^4*B^2/12 := by rw [norm_div,norm_mul];norm_num;gcongr
  have c : ‖V.c₆/216‖ ≤ B^6/216 := by rw [norm_div];norm_num;gcongr
  linarith only [a,b,c,norm_sub_le (4*t^3) (V.c₄*t/12),pow_nonneg hb.le 6]

theorem area_lower (hd : V.Δ ≠ 0) (hb : 0 < B) (ha : ‖V.c₄‖ ≤ B^4) (hc : ‖V.c₆‖ ≤ B^6) :
    (B^2)⁻¹ ≤ curveArea V := by
  let S := ball (-V.b₂/12) (B^2)
  have hi := cubic_integrable V hd
  have f : IntegrableOn (fun _ : ℂ => (6*B^6)⁻¹) S := integrableOn_const measure_ball_lt_top.ne
  have l : (∫ _ : ℂ in S, (6*B^6)⁻¹) ≤ ∫ z, density V z := by
    refine le_trans ?_ (setIntegral_le_integral (s:=S) hi (Eventually.of_forall fun z => by
      change (0:ℝ) ≤ ‖twoCubic V z‖⁻¹;positivity))
    apply integral_mono_ae f hi.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball),
      ae_restrict_of_ae (cubic_ae V)] with z hz hn
    exact (inv_anti₀ (norm_pos_iff.mpr hn) (disk_estimate V hb ha hc hz))
  unfold S at l
  rw [setIntegral_const,smul_eq_mul,Measure.real,Complex.volume_ball,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),ENNReal.coe_toReal] at l
  change (B^2)^2 * π * (6*B^6)⁻¹ ≤ _ at l
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith [Real.pi_gt_three]

theorem effective_rational_faltings_height (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ))) :
    faltingsHeightInt W ≤ log B := by
  have b : 0 < B := hB.symm ▸ size_pos n hΔ
  have h : M W ≤ B^12 := effective_rational_szpiro n W hΔ hW B hB
  let V := W.map (Int.castRingHom ℂ)
  have hd : V.Δ ≠ 0 := by simp [V,hΔ]
  have a : ‖V.c₄‖ ≤ B^4 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0),← pow_mul]
    simpa [V] using (M_bounds W).1.trans h
  have c : ‖V.c₆‖ ≤ B^6 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 2 ≠ 0),← pow_mul]
    simpa [V] using (M_bounds W).2.1.trans h
  have t := log_le_log (by positivity) (area_lower V hd b a c)
  rw [log_inv,log_pow,Nat.cast_ofNat] at t
  change -(1/2)*log (curveArea V) ≤ log B
  linarith
end SzpiroKO
