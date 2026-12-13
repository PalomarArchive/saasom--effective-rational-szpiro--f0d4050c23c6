module
public import SzpiroKO.FieldHeight

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries AbcStatement NumberField Height IsDedekindDomain Real Module Function
variable {F : Type} [Field F] [NumberField F]

private theorem sum_bound {α : Type} {a b c d e f g : α → ℝ}
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (hc : HasFiniteSupport c)
    (hd : HasFiniteSupport d) (he : HasFiniteSupport e) (hf : HasFiniteSupport f)
    (hg : HasFiniteSupport g)
    (h : ∀ v, a v + 6*b v ≤ c v + 6*d v + 16*e v + 2*f v + 3*g v) :
    (∑ᶠ v, a v) + 6*(∑ᶠ v, b v) ≤
      (∑ᶠ v, c v) + 6*(∑ᶠ v, d v) + 16*(∑ᶠ v, e v) + 2*(∑ᶠ v, f v) + 3*(∑ᶠ v, g v) := by
  have h1 : HasFiniteSupport (fun v => 6*b v) := hb.mul_right (fun _ => 6)
  have h2 : HasFiniteSupport (fun v => 6*d v) := hd.mul_right (fun _ => 6)
  have h3 : HasFiniteSupport (fun v => 16*e v) := he.mul_right (fun _ => 16)
  have h4 : HasFiniteSupport (fun v => 2*f v) := hf.mul_right (fun _ => 2)
  have h5 : HasFiniteSupport (fun v => 3*g v) := hg.mul_right (fun _ => 3)
  have h6 : HasFiniteSupport (fun v => c v + 6*d v) := hc.add h2
  have h7 : HasFiniteSupport (fun v => c v + 6*d v + 16*e v) := h6.add h3
  have h8 : HasFiniteSupport (fun v => c v + 6*d v + 16*e v + 2*f v) := h7.add h4
  rw [mul_finsum,mul_finsum,mul_finsum,mul_finsum,mul_finsum,
    ← finsum_add_distrib ha h1,← finsum_add_distrib hc h2,← finsum_add_distrib h6 h3,
    ← finsum_add_distrib h7 h4,← finsum_add_distrib h8 h5]
  exact finsum_le_finsum (ha.add h1) ((((hc.add h2).add h3).add h4).add h5) h

theorem field_split (W : WeierstrassCurve F) (hd : W.Δ ≠ 0) :
    let x := jInv W/1728
    finMass (jInv W)⁻¹ ≤ logMinDisc W ∧
    logMinDisc W + 6*radicalLog x ≤ finMass (jInv W)⁻¹ + 6*logTameCond W +
      16*finMass (6:F) + 2*finMass x + 3*finMass (x-1) := by
  intro x
  have ha : HasFiniteSupport (fun v => (minDiscOrd v W:ℝ) * wt v) :=
    hasFiniteSupport_both _ W hd (by intro v h;simp [h])
  have hc : HasFiniteSupport (fun v => (condExp v W:ℝ) * wt v) :=
    hasFiniteSupport_both _ W hd (by intro v h;simp [condExp,h])
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply finsum_le_finsum (mass_support _) ha
    intro v
    exact mul_le_mul_of_nonneg_right (by simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr (local_field v W hd).1) (wt_nonneg v)
  have t := sum_bound ha (hit_support x) (mass_support (jInv W)⁻¹) hc (mass_support (6:F))
    (mass_support x) (mass_support (x-1)) (by
      intro v
      have h := Int.cast_le (R:=ℝ) |>.mpr (local_field v W hd).2
      push_cast at h
      unfold mass
      dsimp [x]
      linarith only [mul_le_mul_of_nonneg_right h (wt_nonneg v)])
  have eq := div_le_div_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) (finrank ℚ F))
  simp only [add_div,mul_div_assoc] at eq
  exact eq

theorem degree_positive (F : Type) [Field F] [NumberField F] : (0:ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=F)

theorem int_height (n : ℕ) (h : 1 ≤ n) : absoluteLogHeight (n:F) = log n := by
  rw [absoluteLogHeight,logHeight₁_natCast_eq n h,mul_div_cancel_left₀ _ (degree_positive F).ne']

theorem sharp_radical (W : WeierstrassCurve F) (hd : W.Δ ≠ 0) :
    let x := jInv W / 1728
    logMinDisc W ≤ naiveCurveHeight W ∧
    absoluteLogHeight (jInv W) ≤ naiveCurveHeight W ∧
    naiveCurveHeight W - absoluteLogHeight (jInv W) + 6*radicalLog x ≤
      6*logTameCond W + 16*log 6 + 5*absoluteLogHeight x + 3*log 2 := by
  intro x
  have h := field_split W hd
  have six : finMass (6:F) ≤ log 6 := (fin_le _).trans_eq (by simpa using int_height (F:=F) 6 (by decide))
  have tr : absoluteLogHeight (x-1) ≤ absoluteLogHeight x + log 2 := by
    have t := Height.logHeight₁_sub_le x 1
    rw [NumberField.totalWeight_eq_finrank,Height.logHeight₁_one,add_zero] at t
    have u := div_le_div_of_nonneg_right t (degree_positive F).le
    rw [add_div,mul_div_cancel_left₀ _ (degree_positive F).ne'] at u
    rw [add_comm];exact u
  change logMinDisc W ≤ logMinDisc W + infMass (jInv W) / finrank ℚ F ∧ _
  refine ⟨le_add_of_nonneg_right (div_nonneg (inf_nn _) (by positivity)),?_⟩
  rw [height_formula (jInv W)]
  change _ ≤ logMinDisc W + infMass (jInv W) / finrank ℚ F ∧
    logMinDisc W + infMass (jInv W) / finrank ℚ F - _ + _ ≤ _
  constructor
  · linarith only [h.1]
  · linarith only [h.2,six,fin_le x,fin_le (x-1),tr]

end SzpiroKO
