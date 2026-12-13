module
public import SzpiroKO.Archive
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries WeierstrassCurve MeasureTheory Real Filter Metric Topology

variable (W : WeierstrassCurve ℂ)

def density (x : ℂ) := ‖twoCubic W x‖⁻¹
theorem density_meas : Measurable (density W) := by unfold density twoCubic;fun_prop

theorem cubic_local (hd : W.Δ ≠ 0) : LocallyIntegrable (density W) := by
  intro z
  by_cases h : twoCubic W z = 0
  swap
  · have hc : ContinuousAt (density W) z := by
      have c : Continuous (twoCubic W) := by unfold twoCubic;fun_prop
      exact c.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)
    obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp
      (hc.norm.eventually (gt_mem_nhds (show ‖density W z‖ < ‖density W z‖ + 1 by linarith)))
    refine ⟨ball z r,ball_mem_nhds z hr,?_⟩
    have hi : IntegrableOn (fun _ : ℂ => ‖density W z‖ + 1) (ball z r) :=
      integrableOn_const (measure_ball_lt_top.ne)
    apply Integrable.mono' hi (density_meas W).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht using (H ht).le
  let Q : ℂ → ℂ := fun t => 4*t^2+(12*z+W.b₂)*t+(12*z^2+2*W.b₂*z+2*W.b₄)
  have eq (t : ℂ) : twoCubic W (t+z) = t*Q t := by
    unfold twoCubic at *
    dsimp [Q]
    linear_combination h
  have q0 : Q 0 ≠ 0 := by
    intro hz
    have e : W.twoTorsionPolynomial.discr = Cubic.discr ⟨4,12*z+W.b₂,Q 0,twoCubic W z⟩ := by
      simp only [twoTorsionPolynomial,Cubic.discr,Q,twoCubic]
      ring
    rw [twoTorsionPolynomial_discr,hz,h] at e
    have t : 16*W.Δ = 0 := by simpa [Cubic.discr] using e
    exact (mul_ne_zero (by norm_num) hd) t
  have hq : 0 < ‖Q 0‖/2 := by positivity
  have ct : Continuous fun t => ‖Q t‖ := by unfold Q;fun_prop
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp
    (ct.continuousAt (x:=0) |>.eventually (lt_mem_nhds (show ‖Q 0‖/2 < ‖Q 0‖ by linarith)))
  refine ⟨ball z r,ball_mem_nhds z hr,?_⟩
  rw [← (measurePreserving_add_right volume z).integrableOn_comp_preimage
    (Homeomorph.addRight z).measurableEmbedding,
    show (fun x => x+z) ⁻¹' ball z r = ball 0 r by ext; simp [mem_ball,dist_eq_norm]]
  apply integrableOn_ball_of_norm_le_rpow (by simp) (C:=(‖Q 0‖/2)⁻¹) (α:=1) (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    change ‖(‖twoCubic W (t+z)‖⁻¹:ℝ)‖ ≤ _
    rw [eq,norm_mul,mul_inv,Real.norm_of_nonneg (by positivity),rpow_neg_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hq (H ht).le) (by positivity)
  · exact ((density_meas W).comp (by fun_prop)).aestronglyMeasurable

theorem cubic_tail : IntegrableAtFilter (density W) (cocompact ℂ) := by
  let R := max 1 (max ‖W.b₂‖ (max ‖2*W.b₄‖ ‖W.b₆‖))
  refine ⟨(closedBall 0 R)ᶜ,(isCompact_closedBall _ _).compl_mem_cocompact,?_⟩
  have hi : Integrable (fun x : ℂ => (1+‖x‖)^(-(3:ℝ))) volume :=
    integrable_one_add_norm (by norm_num)
  apply Integrable.mono' ((hi.const_mul 8).integrableOn) (density_meas W).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
  simp only [Set.mem_compl_iff,mem_closedBall,dist_zero_right,not_le,R,max_lt_iff] at hx
  obtain ⟨u,v,w,t⟩ := hx
  have a : ‖W.b₂*x^2‖ ≤ ‖x‖^3 := by rw [norm_mul,norm_pow,pow_succ' ‖x‖ 2];gcongr
  have b : ‖2*W.b₄*x‖ ≤ ‖x‖^3 := by
    rw [norm_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have c : ‖W.b₆‖ ≤ ‖x‖^3 := t.le.trans (le_self_pow₀ u.le (by decide))
  have m : ‖x‖^3 ≤ ‖twoCubic W x‖ := by
    have d := norm_sub_le (twoCubic W x) (W.b₂*x^2 + 2*W.b₄*x + W.b₆)
    rw [show twoCubic W x - (W.b₂*x^2 + 2*W.b₄*x + W.b₆) = 4*x^3 by unfold twoCubic;ring,
      norm_mul,norm_pow,show ‖(4:ℂ)‖ = 4 by norm_num] at d
    linarith only [d,a,b,c,norm_add_le (W.b₂*x^2 + 2*W.b₄*x) W.b₆,
      norm_add_le (W.b₂*x^2) (2*W.b₄*x)]
  change ‖(‖twoCubic W x‖⁻¹:ℝ)‖ ≤ 8 * (1+‖x‖)^(-(3:ℝ))
  rw [Real.norm_of_nonneg (by positivity),rpow_neg (by positivity),rpow_ofNat,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by linarith [pow_pos (by linarith : 0 < ‖x‖) 3])
    (by positivity)]
  linarith only [m,pow_le_pow_left₀ (by positivity) (show 1+‖x‖ ≤ 2*‖x‖ by linarith) 3]

theorem cubic_integrable (hd : W.Δ ≠ 0) : Integrable (density W) :=
  integrable_iff_integrableAtFilter_cocompact.mpr ⟨cubic_tail W,cubic_local W hd⟩

end SzpiroKO
