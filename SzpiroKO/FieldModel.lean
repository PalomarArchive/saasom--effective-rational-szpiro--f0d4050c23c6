module
public import SzpiroKO.FieldDefs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/- Local integrality and model extraction adapted from MathMoonshots.Dir4C.Bridges
   (Sigurd Høystad, Apache-2.0). -/
@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries NumberField Height IsDedekindDomain Real Module WeierstrassCurve
variable {F : Type} [Field F] [NumberField F]
lemma valuation_natCast_le_one (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  have h : (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) := by simp
  rw [h]
  exact v.valuation_le_one (n : 𝓞 F)
lemma integralAt_iff_isIntegral (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    IntegralAt v W ↔ WeierstrassCurve.IsIntegral (v.valuation F).valuationSubring W := by
  let R := (v.valuation F).valuationSubring
  constructor
  · rintro ⟨h1, h2, h3, h4, h6⟩
    have mem_of : ∀ {a : F}, DivAt v a 0 → ∃ r : R, algebraMap R F r = a := by
      intro a ha
      have hle : v.valuation F a ≤ 1 := by simpa [DivAt, WithZero.exp_zero] using ha
      exact ⟨⟨a, (Valuation.mem_valuationSubring_iff _ _).mpr hle⟩, rfl⟩
    exact WeierstrassCurve.isIntegral_of_exists_lift R
      (mem_of h1) (mem_of h2) (mem_of h3) (mem_of h4) (mem_of h6)
  · intro hI
    have hdiv : ∀ a : F, (∃ r : R, algebraMap R F r = a) → DivAt v a 0 := by
      rintro a ⟨r, rfl⟩
      simpa [DivAt, WithZero.exp_zero] using (Valuation.mem_valuationSubring_iff _ _).mp r.2
    refine ⟨hdiv _ ⟨_, WeierstrassCurve.integralModel_a₁_eq R W⟩,
      hdiv _ ⟨_, WeierstrassCurve.integralModel_a₂_eq R W⟩,
      hdiv _ ⟨_, WeierstrassCurve.integralModel_a₃_eq R W⟩,
      hdiv _ ⟨_, WeierstrassCurve.integralModel_a₄_eq R W⟩,
      hdiv _ ⟨_, WeierstrassCurve.integralModel_a₆_eq R W⟩⟩
omit [NumberField F] in
lemma jInv_variableChange (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F) :
    jInv (C • W) = jInv W := by
  unfold jInv
  rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [mul_pow, ← pow_mul]
  have h12 : 4 * 3 = 12 := by norm_num
  rw [h12]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 hu)
lemma valuation_1728_eq_one_of_six {v : HeightOneSpectrum (𝓞 F)}
    (h6 : v.valuation F (6 : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have h2le : v.valuation F (2 : F) ≤ 1 := valuation_natCast_le_one v 2
  have h3le : v.valuation F (3 : F) ≤ 1 := valuation_natCast_le_one v 3
  have hmul : v.valuation F (2 : F) * v.valuation F (3 : F) = 1 := by
    rw [← map_mul]; norm_num; exact h6
  have h2 : v.valuation F (2 : F) = 1 := by
    by_contra hne
    have hlt : v.valuation F (2 : F) < 1 := lt_of_le_of_ne h2le hne
    have hle : v.valuation F (2 : F) * v.valuation F (3 : F) ≤ v.valuation F (2 : F) * 1 := by
      gcongr
    rw [hmul, mul_one] at hle
    exact not_lt_of_ge hle hlt
  have h3 : v.valuation F (3 : F) = 1 := by
    rw [h2, one_mul] at hmul; exact hmul
  have h1728 : (1728 : F) = (2 : F) ^ 6 * (3 : F) ^ 3 := by norm_num
  rw [h1728, map_mul, map_pow, map_pow, h2, h3, one_pow, one_pow, mul_one]


variable (v : Place F) (W : WeierstrassCurve F)

theorem ord_spec {x : F} (h : x ≠ 0) : v.valuation F x = WithZero.exp (-ord v x) := by
  unfold ord
  rw [neg_neg,WithZero.exp_log (by simpa [Valuation.zero_iff] using h)]

theorem ord_nn {x : F} (h : v.valuation F x ≤ 1) : 0 ≤ ord v x := by
  by_cases z : x = 0
  · simp [z,ord]
  rw [ord_spec v z,← WithZero.exp_zero,WithZero.exp_le_exp] at h
  omega

theorem min_le_model {V : WeierstrassCurve F} (hv : IsModelAt v W V) :
    DivAt v V.Δ (minDiscOrd v W) := by
  cases e : minDiscOrd v W with
  | zero =>
    have : IsIntegral (v.valuation F).valuationSubring V := (integralAt_iff_isIntegral v V).mp hv.2
    obtain ⟨r,hr⟩ := Δ_integral_of_isIntegral (v.valuation F).valuationSubring V
    simpa [DivAt,← hr,WithZero.exp_zero] using (Valuation.mem_valuationSubring_iff _ _).mp r.2
  | succ n =>
    by_contra h
    have : minDiscOrd v W ≤ n := Nat.sInf_le ⟨V,hv,h⟩
    omega

theorem best_model (hd : W.Δ ≠ 0) :
    ∃ V, IsModelAt v W V ∧ ¬ DivAt v V.Δ (minDiscOrd v W+1) ∧
      (condExp v W = 1 → ¬ DivAt v V.c₄ 1) := by
  classical
  by_cases h : ∃ V, IsModelAt v W V ∧ ¬ DivAt v V.Δ (minDiscOrd v W+1) ∧ ¬ DivAt v V.c₄ 1
  · obtain ⟨V,hv,d,c⟩ := h
    exact ⟨V,hv,d,fun _ => c⟩
  let R := (v.valuation F).valuationSubring
  have hne : {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
    obtain ⟨C, hC⟩ := WeierstrassCurve.exists_isIntegral R W
    have hmod : IsModelAt v W (C • W) := ⟨⟨C, rfl⟩, (integralAt_iff_isIntegral v _).mpr hC⟩
    have hΔ' : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hd
    have hv0 : v.valuation F (C • W).Δ ≠ 0 := by simpa [Valuation.zero_iff] using hΔ'
    obtain ⟨k, hk⟩ := WithZero.exists_exp_neg_natCast_lt hv0
    refine ⟨k, C • W, hmod, ?_⟩
    unfold DivAt
    push Not
    refine lt_of_le_of_lt ?_ hk
    exact WithZero.exp_le_exp.mpr (by omega)
  have hmem : minDiscOrd v W ∈ {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)} :=
    Nat.sInf_mem hne
  obtain ⟨V,hv,d⟩ := hmem
  refine ⟨V,hv,d,?_⟩
  unfold condExp
  split_ifs <;> simp_all only [ne_eq,OfNat.ofNat_ne_one,
    false_implies]

theorem limited (V : WeierstrassCurve F) (hv : IsModelAt v W V)
    (hd : v.valuation F V.Δ = WithZero.exp (-(minDiscOrd v W:ℤ))) :
    ¬ (v.valuation F V.c₄ ≤ WithZero.exp (-(4*(ord v 6+1))) ∧
      v.valuation F V.c₆ ≤ WithZero.exp (-(6*(ord v 6+1)))) := by
  rintro ⟨ha,hb⟩
  obtain ⟨s,hs⟩ := v.valuation_surjective F (WithZero.exp (-(ord v 6+1)))
  have sn : s ≠ 0 := by intro z;rw [z,map_zero] at hs;exact WithZero.exp_ne_zero hs.symm
  let D : VariableChange F := ⟨(Units.mk0 (6/s) (div_ne_zero (by norm_num) sn))⁻¹,-V.b₂/12,
    -V.a₁/2,(V.b₂*V.a₁/12-V.a₃)/2⟩
  have eq : D • V = (⟨0,0,0, -27*V.c₄/s^4,-54*V.c₆/s^6⟩ : WeierstrassCurve F) := by
    ext1 <;> simp [D,variableChange_def,sn,c₄,c₆,b₂,b₄,b₆] <;> ring
  have ok (x : F) (z n : ℕ)
      (h : v.valuation F x ≤ WithZero.exp (-((n:ℤ)*(ord v 6+1)))) :
      DivAt v (-(z:F)*x/s^n) 0 := by
    simp only [DivAt,map_div₀,map_mul,Valuation.map_neg,map_pow,hs,← WithZero.exp_nsmul,
      Nat.cast_zero,neg_zero,WithZero.exp_zero]
    rw [nsmul_eq_mul,mul_neg,div_le_iff₀ WithZero.exp_pos,one_mul]
    exact (mul_le_of_le_one_left' (valuation_natCast_le_one v z)).trans h
  have hi : IsModelAt v W (D • V) := by
    obtain ⟨C,hc⟩ := hv.1
    refine ⟨⟨D*C,by rw [mul_smul,hc]⟩,?_⟩
    rw [eq]
    exact ⟨by simp [DivAt],by simp [DivAt],by simp [DivAt],ok V.c₄ 27 4 ha,ok V.c₆ 54 6 hb⟩
  have bad := min_le_model v W hi
  have u : v.valuation F (6/s) = WithZero.exp (1:ℤ) := by
    rw [map_div₀,hs,ord_spec v (by norm_num : (6:F) ≠ 0),← WithZero.exp_sub]
    congr 1;omega
  have d : (D • V).Δ = (6/s)^12*V.Δ := by simp [variableChange_Δ,D]
  rw [DivAt,d,map_mul,map_pow,u,hd,← WithZero.exp_nsmul,← WithZero.exp_add,
    WithZero.exp_le_exp,nsmul_eq_mul] at bad
  omega
end SzpiroKO
