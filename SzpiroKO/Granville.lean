module
public import SzpiroKO.Constants
public import EffectiveGranville.RidoutFinite
import Solution
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace SzpiroKO
open Real Polynomial EffectiveGranville
open EffectiveGranville.Bounds (S k Q n)

theorem exp_bound {x : ℝ} {b : ℕ} (h : x ≤ b) : exp x ≤ ((3^b : ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine (exp_le_exp.mpr h).trans ?_
  simpa using pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le b

theorem cutoff_bound (d t : ℕ) : granvilleCutoff d t ≤ tower d t := by
  let B : ℕ := 2^(2 * 3^(3^(3^(S d t))))
  have hk : k d t ≤ B := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (exp_bound (exp_bound (exp_bound le_rfl))) (by norm_num)
  have hn : n d t ≤ (B^2)^2 * 3^B :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hk _) _)
      (Nat.ceil_le.mpr (exp_bound (Nat.cast_le.mpr hk)))
  exact exp_bound (exp_bound (Nat.cast_le.mpr hn))


theorem K_pos (n : ℕ) : 0 < (K_EV n:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
theorem K_log (n : ℕ) : 300 + 12 * (granvilleCutoff 3 (n+7)) ≤ log (K_EV n) := by
  have h (t : ℕ) : 300 + 12 * (t:ℝ) ≤ log ((3^(300+12*t) : ℕ):ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    push_cast
    exact le_mul_of_one_le_right (by positivity)
      ((le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cutoff_bound 3 (n+7))
    (by norm_num : (0:ℝ) ≤ 12))).trans (h _)

theorem eps_bounds (n : ℕ) : 0 < eps n ∧ eps n < 1/5 := by
  unfold eps
  push_cast
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩

def form : ℤ[X] := X^2-X
theorem form_support : form.support = {1,2} := by
  ext i
  simp only [form,mem_support_iff,coeff_sub, coeff_X_pow,coeff_X,Finset.mem_insert,Finset.mem_singleton]
  split_ifs <;> simp_all; omega

theorem form_eval (a q : ℤ) : homEval form 3 a q = a*q*(a-q) := by
  rw [homEval,form_support]
  norm_num [form,coeff_sub,coeff_X_pow,coeff_X]
  ring

theorem form_height : height form ≤ 2 := by
  rw [height,coeffNorm,form_support]
  norm_num [form,coeff_sub,coeff_X_pow,coeff_X]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem primitive_bound (n : ℕ) (a q : ℤ) (hc : IsCoprime a q) (hv : a*q*(a-q) ≠ 0) :
    H a q ≤ (1+eps n)*log (rad (a*q*(a-q)).natAbs) + 12*granvilleCutoff 3 (n+7) := by
  have hp : form.IsPrimitive := (monic_X_pow_sub (by simp : (X : ℤ[X]).degree < ↑(2:ℕ))).isPrimitive
  have hd : form.natDegree = 2 := by
    unfold form
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp)]
    simp
  have hs : (form.map (Int.castRingHom ℚ)).Separable := by
    rw [show form.map (Int.castRingHom ℚ) = X*(X-C 1) by simp [form];ring]
    exact separable_X.mul separable_X_sub_C ⟨1,-1,by simp⟩
  have hn : 0 < (n:ℝ)+7 := by positivity
  have he : (1:ℝ)/((n:ℝ)+7) ≤ 1 := by rw [div_le_iff₀ hn];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := effective_granville_additive form 3 hp hs (by omega) (by omega) (by decide)
    _ (by positivity) he a q hc (by rw [form_eval];exact hv)
  have ec : ⌈1 / (1 / ((n:ℝ)+7))⌉₊ = n+7 := by
    rw [one_div,one_div,inv_inv,← show ((n+7:ℕ):ℝ) = (n:ℝ)+7 by push_cast;rfl,Nat.ceil_natCast]
  rw [ec,form_eval] at h
  norm_num only [Nat.cast_ofNat] at h
  have t : 0 ≤ granvilleCutoff 3 (n+7) := (exp_pos _).le
  have g := mul_le_mul_of_nonneg_right form_height t
  have b := eps_bounds n
  have u : (1+eps n)*(1-1/((n:ℝ)+7)) = 1 := by
    unfold eps;push_cast;field_simp;ring
  have v := mul_le_mul_of_nonneg_left h.le (by linarith [b.1] : 0 ≤ 1+eps n)
  rw [← mul_assoc,u,one_mul] at v
  linarith only [v,mul_le_mul_of_nonneg_left g (by linarith [b.1] : 0 ≤ 1+eps n),
    mul_le_mul_of_nonneg_right b.2.le t,t]

end SzpiroKO
