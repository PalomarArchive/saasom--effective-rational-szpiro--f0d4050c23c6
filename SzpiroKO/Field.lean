module
public import SzpiroKO.FieldSum

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries AbcStatement NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

theorem absorb_field (m : ℕ) (H J X R T D K : ℝ)
    (hk : 0 ≤ K) (hj : J ≤ H) (ht : J ≤ X + 11)
    (hs : H-J + 6*R ≤ 6*T + 5*X + 51)
    (ha : X ≤ (1+1/(((36*m+40:ℕ):ℝ)+1))*(R+D)+K) :
    H ≤ (6+1/((m:ℝ)+1))*(T+D) + (7*K+72) := by
  let q := 6 + 1/((m:ℝ)+1)
  let r := 1 + 5*q/6
  have ql : 6 ≤ q := le_add_of_nonneg_right (by positivity)
  have qu : q ≤ 7 := by
    have : 1/((m:ℝ)+1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    unfold q;linarith
  have rl : 0 ≤ r := by unfold r;linarith
  have ru : r ≤ 7 := by unfold r;linarith
  have eq : r*(1+1/(((36*m+40:ℕ):ℝ)+1)) = q := by
    unfold r q;push_cast;field_simp;ring
  have a := mul_le_mul_of_nonneg_left ha rl
  rw [mul_add,← mul_assoc,eq] at a
  have b := mul_le_mul_of_nonneg_left hs (show 0 ≤ q by linarith)
  have c := mul_le_mul_of_nonneg_right ru hk
  have e := mul_nonneg (sub_nonneg.mpr ql) (sub_nonneg.mpr hj)
  change H ≤ q*(T+D)+_
  unfold r at a c
  linarith only [ht,a,b,c,e,qu]

theorem abc_extended (C : ℕ → ℕ → ℕ) (h : FieldAbc C) (d n : ℕ)
    (hd : finrank ℚ F = d) (x : F) : absoluteLogHeight x ≤
      (1+1/((n:ℝ)+1))*(radicalLog x+log |(discr F:ℝ)|/d)+C d n := by
  have hr : 0 ≤ radicalLog x := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply finsum_nonneg
    intro v
    apply mul_nonneg _ (wt_nonneg v)
    unfold hit;split <;> norm_num
  have he : 0 ≤ log |(discr F:ℝ)| := log_nonneg (by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  by_cases t : x = 0 ∨ x = 1
  · have e : absoluteLogHeight x = 0 := by
      rcases t with rfl|rfl <;> simp [absoluteLogHeight,Height.logHeight₁_zero,Height.logHeight₁_one]
    rw [e];positivity
  push Not at t
  exact h d n F hd x t.1 t.2

theorem field_all (C : ℕ → ℕ → ℕ) (h : FieldAbc C) (d m : ℕ)
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (hw : W.Δ ≠ 0) :
    naiveCurveHeight W ≤ (6+1/((m:ℝ)+1))*(logTameCond W+log |(discr F:ℝ)|/d) +
      fieldConstant C d m := by
  let x := jInv W / 1728
  have a := abc_extended C h d (36*m+40) hd x
  have l := sharp_radical W hw
  have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have bound (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ 2^k) : log n ≤ k := by
    have t : (n:ℝ) ≤ 2^k := by exact_mod_cast hk
    have v := log_le_log (by positivity) t
    rw [log_pow] at v
    exact v.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  have six : log 6 ≤ 3 := by simpa using bound 6 3 (by decide) (by decide)
  have big : log 1728 ≤ 11 := by simpa using bound 1728 11 (by decide) (by decide)
  have j : absoluteLogHeight (jInv W) ≤ absoluteLogHeight x + 11 := by
    have t := div_le_div_of_nonneg_right (Height.logHeight₁_mul_le (1728:F) x) (degree_positive F).le
    rw [show 1728*x = jInv W from mul_div_cancel₀ _ (by norm_num),add_div] at t
    have u : absoluteLogHeight (1728:F) = log 1728 := by simpa using int_height (F:=F) 1728 (by decide)
    change absoluteLogHeight (jInv W) ≤ absoluteLogHeight (1728:F) + absoluteLogHeight x at t
    linarith only [t,u,big]
  unfold fieldConstant;push_cast
  exact absorb_field m _ _ _ _ _ _ _ (Nat.cast_nonneg _) l.2.1 j
    (by linarith only [l.2.2,two,six]) a

theorem field_szpiro_of_abc (C : ℕ → ℕ → ℕ) (h : FieldAbc C) :
    SzpiroFieldSharpWith (fieldConstant C) ∧ JInvariantHeightFieldSharpWith (fieldConstant C) ∧
    GeneralisedSzpiroFieldSharpWith (fieldConstant C) := by
  refine ⟨?_,?_,?_⟩ <;> intro d m F _ _ hd W hw
  · exact (sharp_radical W hw).1.trans (field_all C h d m hd W hw)
  · exact (sharp_radical W hw).2.1.trans (field_all C h d m hd W hw)
  · exact field_all C h d m hd W hw

end SzpiroKO
