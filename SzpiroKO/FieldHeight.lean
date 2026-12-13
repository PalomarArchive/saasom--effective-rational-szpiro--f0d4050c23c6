module
public import SzpiroKO.FieldLocal
public import Mathlib.Algebra.FiniteSupport.Basic

/- Support and rational-integer height lemmas adapted from MathMoonshots.Dir4C.Bridges
   (Sigurd Høystad, Apache-2.0). -/
@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries AbcStatement NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]
lemma hasFiniteSupport_val_ne_one {y : F} (hy : y ≠ 0) :
    Set.Finite {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1} := by
  have hfin := (NumberField.FinitePlace.hasFiniteMulSupport hy).image
    (NumberField.FinitePlace.equivHeightOneSpectrum (K := F))
  refine hfin.subset ?_
  intro v hv
  refine ⟨NumberField.FinitePlace.equivHeightOneSpectrum.symm v, ?_, by simp⟩
  change (NumberField.FinitePlace.equivHeightOneSpectrum.symm v) y ≠ 1
  rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
    NumberField.FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def]
  intro h1
  have hval0 : v.valuation F y ≠ 0 := by
    simpa [Valuation.zero_iff] using hy
  rw [WithZeroMulInt.toNNReal_neg_apply
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hval0] at h1
  have hq : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hz : ((Ideal.absNorm v.asIdeal : ℝ) ^ (v.valuation F y).log) = 1 := by
    simpa using h1
  have hlog : (v.valuation F y).log = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (Ideal.absNorm v.asIdeal : ℝ) ^ (v.valuation F y).log < 1 :=
        zpow_lt_one_of_neg₀ hq hlt
      linarith
    · have : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ (v.valuation F y).log :=
        one_lt_zpow₀ hq hgt
      linarith
  have hveq : v.valuation F y = WithZero.exp (v.valuation F y).log :=
    (WithZero.exp_log hval0).symm
  rw [hlog, WithZero.exp_zero] at hveq
  exact hv hveq

lemma logHeight₁_natCast_eq (n : ℕ) (hn : 1 ≤ n) :
    logHeight₁ (n : F) = (finrank ℚ F : ℝ) * log (n : ℝ) := by
  rw [NumberField.logHeight₁_eq]
  have hfin : (∑ᶠ w : FinitePlace F, Real.posLog (w (n : F))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (AbsoluteValue.nonneg _ _)]
    rw [← NumberField.FinitePlace.mk_maximalIdeal w, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding]
    exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w.maximalIdeal n
  have harch : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (n : F))) =
      (finrank ℚ F : ℝ) * log (n : ℝ) := by
    have hv_eq : ∀ v : InfinitePlace F, Real.posLog (v (n : F)) = log (n : ℝ) := by
      intro v
      have hvn : v (n : F) = (n : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [hvn, Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hn1)]
    simp_rw [hv_eq, ← Finset.sum_mul]
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (finrank ℚ F : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := F)
    rw [hmult]
  rw [hfin, add_zero, harch]

lemma hasFiniteSupport_both (f : Place F → ℝ) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hz : ∀ v, minDiscOrd v W = 0 → f v = 0) :
    Function.HasFiniteSupport f := by
  have fin_of : ∀ a : F, Set.Finite {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v a 0} := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have : {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v (0 : F) 0} = ∅ := by
        ext v; simp [DivAt]
      rw [this]; exact Set.finite_empty
    · refine (hasFiniteSupport_val_ne_one ha).subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq, DivAt] at hv ⊢
      intro h1; exact hv (by simpa [WithZero.exp_zero] using h1.le)
  have hU : Set.Finite (
      {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v W.a₁ 0} ∪
      {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v W.a₂ 0} ∪
      {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v W.a₃ 0} ∪
      {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v W.a₄ 0} ∪
      {v : HeightOneSpectrum (𝓞 F) | ¬ DivAt v W.a₆ 0} ∪
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F W.Δ ≠ 1}) :=
    (((((fin_of W.a₁).union (fin_of W.a₂)).union (fin_of W.a₃)).union
      (fin_of W.a₄)).union (fin_of W.a₆)).union (hasFiniteSupport_val_ne_one hΔ)
  refine hU.subset ?_
  intro v hv
  simp only [Function.mem_support] at hv
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
  rcases hnot with ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha6⟩, hΔ1⟩
  have hmod : IsModelAt v W W := ⟨⟨1, by simp⟩, ha1, ha2, ha3, ha4, ha6⟩
  have hndiv : ¬ DivAt v W.Δ 1 := by
    unfold DivAt
    rw [hΔ1, ← WithZero.exp_zero]
    exact not_le.mpr (WithZero.exp_lt_exp.mpr (by omega))
  have h0 : minDiscOrd v W = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hmod, hndiv⟩)
  apply hv
  exact hz v h0


def mass (x : F) (v : Place F) := (part v x:ℝ)*wt v
def infMass (x : F) := ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)
def finMass (x : F) := (∑ᶠ v, mass x v) / finrank ℚ F

theorem wt_nonneg (v : Place F) : 0 ≤ wt v :=
  log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

theorem mass_support (x : F) : Function.HasFiniteSupport (mass x) := by
  by_cases hx : x = 0
  · subst x
    have e : mass (0:F) = 0 := by ext v;simp [mass,part,ord]
    rw [e];exact Function.hasFiniteSupport_zero
  refine (hasFiniteSupport_val_ne_one hx).subset ?_
  intro v hv h
  apply hv
  simp [mass,part,ord,h]

theorem hit_support (x : F) : Function.HasFiniteSupport (fun v => (hit v x:ℝ)*wt v) := by
  by_cases h : x ≠ 0 ∧ x ≠ 1
  · refine ((hasFiniteSupport_val_ne_one h.1).union (hasFiniteSupport_val_ne_one
      (sub_ne_zero.mpr h.2))).subset ?_
    intro v hv
    by_contra hn
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hn
    apply hv
    simp [hit,hn]
  push Not at h
  have e : (fun v => (hit v x:ℝ)*wt v) = 0 := by
    ext v;by_cases z : x = 0
    · simp [hit,z]
    · simp [hit,h z]
  rw [e];exact Function.hasFiniteSupport_zero

theorem mass_eq (x : F) (v : Place F) : mass x v =
    posLog ((FinitePlace.equivHeightOneSpectrum.symm v) x⁻¹) := by
  by_cases h : x = 0
  · simp [h,mass,part,ord]
  have hn : v.valuation F x⁻¹ ≠ 0 := by simpa [Valuation.zero_iff] using h
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def,WithZeroMulInt.toNNReal_neg_apply
    (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hn]
  simp only [NNReal.coe_zpow,NNReal.coe_natCast,Real.posLog_def,Pi.sup_apply,Pi.zero_apply,
    Real.log_zpow,map_inv₀,WithZero.log_inv]
  unfold mass part
  rw [Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ (wt_nonneg v),zero_mul]
  rfl

theorem height_formula (x : F) :
    absoluteLogHeight x = infMass x / finrank ℚ F + finMass x⁻¹ := by
  classical
  have arch : infMass x = ∑ v : InfinitePlace F, (v.mult:ℝ)*posLog (v x) := by
    rw [infMass,← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
    apply Finset.sum_congr rfl
    intro w _
    have eq (φ : F →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
        log (max 1 ‖φ x‖) = posLog (w x) := by
      rw [← (Finset.mem_filter.mp hφ).2,InfinitePlace.apply,posLog_eq_log_max_one (norm_nonneg _)]
    rw [Finset.sum_congr rfl eq,Finset.sum_const,InfinitePlace.card_filter_mk_eq,nsmul_eq_mul]
  have fin : (∑ᶠ v, mass x⁻¹ v) = ∑ᶠ w : FinitePlace F, posLog (w x) := by
    simp_rw [mass_eq,inv_inv]
    exact finsum_comp_equiv (f := fun w : FinitePlace F => posLog (w x))
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm
  rw [absoluteLogHeight,NumberField.logHeight₁_eq,add_div,arch,finMass,fin]

theorem inf_nn (x : F) : 0 ≤ infMass x :=
  Finset.sum_nonneg fun _ _ => log_nonneg (le_max_left _ _)

theorem fin_le (x : F) : finMass x ≤ absoluteLogHeight x := by
  have h := height_formula x⁻¹
  rw [inv_inv,show absoluteLogHeight x⁻¹ = absoluteLogHeight x by simp [absoluteLogHeight,Height.logHeight₁_inv]] at h
  rw [h]
  exact le_add_of_nonneg_left (div_nonneg (inf_nn _) (by positivity))
end SzpiroKO
