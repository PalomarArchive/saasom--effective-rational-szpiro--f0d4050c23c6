module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic
public import Mathlib.Computability.Partrec

/-!
# Effective rational Szpiro and conditional extensions
The conventions follow Levent Alpöge's SzpiroConjecture and SzpiroConjectureSharp.
The rational conductor uses an infimum over explicit Tate tests. Over number fields
only the tame exponent is used. Both use natural logarithms for heights.
-/

@[expose] public section
open NumberField Height IsDedekindDomain Real Module MeasureTheory WeierstrassCurve
open scoped Classical

namespace SzpiroKO

namespace AbcStatement
/-- Iterate exponentiation with base two, starting at the second argument. -/
def tower : ℕ → ℕ → ℕ
  | 0, seed => seed
  | n+1, seed => 2 ^ tower n seed
/-- Logarithmic height divided by the absolute field degree. -/
noncomputable def absoluteLogHeight {F : Type} [Field F] [NumberField F] (a : F) : ℝ :=
  logHeight₁ a / finrank ℚ F
end AbcStatement

namespace Corollaries
/-- Minimal absolute discriminant among integral equations in the rational orbit. -/
def IsGloballyMinimal (E : WeierstrassCurve ℤ) : Prop :=
  ∀ (u : VariableChange ℚ) (A : WeierstrassCurve ℤ),
    A.baseChange ℚ = u • E.baseChange ℚ → |E.Δ| ≤ |A.Δ|
/-- Cubic obtained by completing the square on the left of the equation. -/
def twoCubic {R : Type} [CommRing R] (E : WeierstrassCurve R) (z : R) : R :=
  4*z^3 + E.b₂*z^2 + 2*E.b₄*z + E.b₆
/-- Twice the plane integral of the reciprocal norm of the cubic. -/
noncomputable def curveArea (E : WeierstrassCurve ℂ) : ℝ :=
  2 * ∫ z : ℂ, ‖twoCubic E z‖⁻¹
/-- Area normalization of the height for a minimal integral equation. -/
noncomputable def faltingsHeightInt (E : WeierstrassCurve ℤ) : ℝ :=
  -(1/2) * log (curveArea (E.map (Int.castRingHom ℂ)))
/-- Positive scale for the rational bounds when K and N are positive and ε < 1/5. -/
noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N:ℝ))^(1+ε))^(1/(2*(1-5*ε)))

namespace ConductorCount
/-- Labels for the local coefficient tests, including good reduction I₀. -/
inductive KodairaSymbol
  | typeI (order : ℕ) | typeII | typeIII | typeIV
  | typeIStar (order : ℕ) | typeIVStar | typeIIIStar | typeIIStar
/-- Tabulated geometric component count used in the Ogg equation. -/
def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI r => max r 1
  | typeII => 1 | typeIII => 2 | typeIV => 3
  | typeIStar r => r + 5
  | typeIVStar => 7 | typeIIIStar => 8 | typeIIStar => 9
variable {p : ℕ} [Fact p.Prime] (A : WeierstrassCurve ℤ_[p])
/-- Lower bounds on the orders of a₁, a₂, a₃, a₄ and a₆ in that order. -/
def HasCoefficientOrders (i j k l m : ℕ) : Prop :=
  (p:ℤ_[p])^i ∣ A.a₁ ∧ (p:ℤ_[p])^j ∣ A.a₂ ∧ (p:ℤ_[p])^k ∣ A.a₃ ∧
  (p:ℤ_[p])^l ∣ A.a₄ ∧ (p:ℤ_[p])^m ∣ A.a₆
/-- Vanishing of a₃, a₄, a₆ and b₂ in the residue field. -/
def HasCuspAtOrigin : Prop :=
  (p:ℤ_[p]) ∣ A.a₃ ∧ (p:ℤ_[p]) ∣ A.a₄ ∧ (p:ℤ_[p]) ∣ A.a₆ ∧ (p:ℤ_[p]) ∣ A.b₂
/-- Discriminant of the monic cubic on the right of the equation. -/
noncomputable def cubicDisc : ℤ_[p] :=
  let a := A.a₂
  let b := A.a₄
  let c := A.a₆
  a^2*b^2 - 4*b^3 - 4*a^3*c + 18*a*b*c - 27*c^2
/-- Order pattern for positive-index I* with a₂ of order exactly one. -/
def HasStarOrders (r : ℕ) : Prop :=
  HasCoefficientOrders A 1 1 ((r+4)/2) ((r+5)/2) (r+3) ∧ ¬ (p:ℤ_[p])^2 ∣ A.a₂
/-- Final nondivisibility test for I*, determined by the parity of its index. -/
def SatisfiesStarCondition (r : ℕ) : Prop :=
  if Odd r then ¬ (p:ℤ_[p])^(r+4) ∣ A.b₆
  else ¬ (p:ℤ_[p])^(r+5) ∣ A.a₄^2 - 4*A.a₂*A.a₆
/-- The local equation passes the indicated Tate coefficient test. -/
def IsTateForm : KodairaSymbol → Prop
  | .typeI r => (p:ℤ_[p])^r ∣ A.Δ ∧ ¬ (p:ℤ_[p])^(r+1) ∣ A.Δ ∧ (r = 0 ∨ ¬ (p:ℤ_[p]) ∣ A.c₄)
  | .typeII => HasCuspAtOrigin A ∧ ¬ (p:ℤ_[p])^2 ∣ A.a₆
  | .typeIII => HasCuspAtOrigin A ∧ (p:ℤ_[p])^2 ∣ A.a₆ ∧ ¬ (p:ℤ_[p])^3 ∣ A.b₈
  | .typeIV => HasCuspAtOrigin A ∧ (p:ℤ_[p])^2 ∣ A.a₆ ∧ (p:ℤ_[p])^3 ∣ A.b₈ ∧ ¬ (p:ℤ_[p])^3 ∣ A.b₆
  | .typeIStar 0 => HasCoefficientOrders A 1 1 2 2 3 ∧ ¬ (p:ℤ_[p])^7 ∣ cubicDisc A
  | .typeIStar (r+1) => HasStarOrders A (r+1) ∧ SatisfiesStarCondition A (r+1)
  | .typeIVStar => HasCoefficientOrders A 1 2 2 3 4 ∧ ¬ (p:ℤ_[p])^5 ∣ A.b₆
  | .typeIIIStar => HasCoefficientOrders A 1 2 3 3 5 ∧ ¬ (p:ℤ_[p])^4 ∣ A.a₄
  | .typeIIStar => HasCoefficientOrders A 1 2 3 4 5 ∧ ¬ (p:ℤ_[p])^6 ∣ A.a₆
/-- A lies in the p-adic variable-change orbit of E. -/
def IsModelOf (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ u : VariableChange ℚ_[p], u • E = A.baseChange ℚ_[p]
/-- Nonnegative Ogg exponents witnessed by integral Tate forms. -/
def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {n | ∃ (V : WeierstrassCurve ℤ_[p]) (s : KodairaSymbol),
    IsModelOf V E ∧ IsTateForm V s ∧ n + s.componentCount = V.Δ.valuation + 1}
/-- Least witnessed exponent, with the natural infimum of the empty set equal to zero. -/
noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) := sInf (oggValues E)
/-- Product of prime powers with the preceding Ogg exponents. -/
noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ q : Nat.Primes, letI : Fact q.val.Prime := ⟨q.property⟩
                     q.val ^ conductorExponent (E.baseChange ℚ_[q.val])
end ConductorCount
/-- Exclude finite points with integral x at which both partials vanish modulo p. -/
def nonsingularPoints {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℤ_[p]) :
    Set (E.baseChange ℚ_[p]).toAffine.Point :=
  {Q | ∀ u v h, Q = .some u v h →
    ¬ (‖u‖ ≤ 1 ∧ ‖2*v + E.a₁*u + E.a₃‖ < 1 ∧ ‖E.a₁*v - (3*u^2 + 2*E.a₂*u + E.a₄)‖ < 1)}
/-- Index of the subgroup generated by these points, zero for infinite index in Mathlib. -/
noncomputable def localIndex {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℤ_[p]) :=
  (AddSubgroup.closure (nonsingularPoints E)).index
/-- Product over rational primes of the natural-number subgroup indices. -/
noncomputable def tamagawaProduct (E : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ q : Nat.Primes, letI : Fact q.val.Prime := ⟨q.property⟩
                     localIndex (E.baseChange ℤ_[q.val])
section
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
/-- Order at v at least r, including zero as divisible to every order. -/
def DivAt (a : F) (r : ℕ) := v.valuation F a ≤ WithZero.exp (-(r:ℤ))
/-- All five coefficients are integral at v. -/
def IntegralAt (A : WeierstrassCurve F) :=
  DivAt v A.a₁ 0 ∧ DivAt v A.a₂ 0 ∧ DivAt v A.a₃ 0 ∧ DivAt v A.a₄ 0 ∧ DivAt v A.a₆ 0
/-- V is a v-integral equation obtained from E over F. -/
def IsModelAt (E V : WeierstrassCurve F) :=
  (∃ u : VariableChange F, V = u • E) ∧ IntegralAt v V
/-- Minimal local discriminant order, via upper bounds realized by integral models. -/
noncomputable def minDiscOrd (E : WeierstrassCurve F) : ℕ :=
  sInf {r | ∃ V, IsModelAt v E V ∧ ¬ DivAt v V.Δ (r+1)}
open scoped Classical in
/-- Tame exponent, zero at good places, one for unit c₄ at a bad minimal model, two otherwise. -/
noncomputable def condExp (E : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v E = 0 then 0
  else if ∃ V, IsModelAt v E V ∧ ¬ DivAt v V.Δ (minDiscOrd v E + 1) ∧ ¬ DivAt v V.c₄ 1 then 1 else 2
/-- Log norm of the minimal discriminant divided by the field degree. -/
noncomputable def logMinDisc (E : WeierstrassCurve F) : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 F), (minDiscOrd w E:ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ F
/-- Analogous normalized log norm for the tame conductor. -/
noncomputable def logTameCond (E : WeierstrassCurve F) : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 F), (condExp w E:ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ F
/-- The j-invariant, used for equations of nonzero discriminant. -/
def jInv (E : WeierstrassCurve F) := E.c₄^3 / E.Δ
/-- Normalized minimal discriminant term plus the archimedean part of the j-height. -/
noncomputable def naiveCurveHeight (E : WeierstrassCurve F) : ℝ :=
  logMinDisc E + (∑ τ : F →+* ℂ, log (max 1 ‖τ (jInv E)‖)) / finrank ℚ F
end
/-- Common field estimate for the specified height function and additive constant. -/
def FieldEstimate (C : ℕ → ℕ → ℕ)
    (H : ∀ {F : Type} [Field F] [NumberField F], WeierstrassCurve F → ℝ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ E : WeierstrassCurve F, E.Δ ≠ 0 →
      H E ≤ (6 + 1 / ((m:ℝ)+1)) * (logTameCond E + log |(discr F:ℝ)| / d) + C d m
/-- Field estimate for the normalized minimal discriminant. -/
def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) := FieldEstimate C @logMinDisc
/-- Field estimate for the absolute logarithmic height of j. -/
def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) :=
  FieldEstimate C (fun E => AbcStatement.absoluteLogHeight (jInv E))
/-- Field estimate for the naive curve height. -/
def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) := FieldEstimate C @naiveCurveHeight
end Corollaries

open Corollaries Corollaries.ConductorCount AbcStatement

/-- Integer majorant for the Granville cutoff at degree m and error 1/t. -/
def tower (m t : ℕ) : ℕ :=
  let s := 2^(10^10 * m * (10^4 * t))
  let S := (2^(2^(s^2)))^200
  let k := 2^(2 * 3^(3^(3^S)))
  3^(3^((k^2)^2 * 3^k))
/-- Rational constant obtained by bounding the cutoff with integer powers. -/
def K_EV (n : ℕ) : ℕ := 3^(300 + 12*tower 3 (n+7))

noncomputable section
variable {F : Type} [Field F] [NumberField F]
/-- Finite place represented by a height-one prime of the ring of integers. -/
abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
/-- Logarithm of the absolute ideal norm. -/
def wt (v : Place F) : ℝ := log (Ideal.absNorm v.asIdeal)
open scoped Classical in
/-- Indicator of nonunit x or x−1, set to zero for x equal to zero or one. -/
def hit (v : Place F) (x : F) : ℤ :=
  if x ≠ 0 ∧ x ≠ 1 ∧ (v.valuation F x ≠ 1 ∨ v.valuation F (x-1) ≠ 1) then 1 else 0
/-- Normalized sum of log norms at the indicated places. -/
def radicalLog (x : F) : ℝ := (∑ᶠ v : Place F, (hit v x : ℝ)*wt v) / finrank ℚ F
/-- Field abc hypothesis with indicator radical, root discriminant and specified error term. -/
def FieldAbc (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ x : F, x ≠ 0 → x ≠ 1 → absoluteLogHeight x ≤
      (1 + 1 / ((n:ℝ)+1)) * (radicalLog x + log |(discr F : ℝ)| / d) + C d n
/-- Transfer an abc constant to the three height estimates. -/
def fieldConstant (C : ℕ → ℕ → ℕ) (d m : ℕ) := 7 * C d (36*m+40) + 72
/-- Local factor one at orders zero and one, and max(4,e) thereafter. -/
def componentMajorant (e : ℕ) : ℕ := if 2 ≤ e then max 4 e else 1
/-- Index bound required only at primes dividing the discriminant at least twice. -/
def ComponentBound (W : WeierstrassCurve ℤ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p^2 ∣ W.Δ.natAbs →
    localIndex (W.baseChange ℤ_[p]) ≤ max 4 (W.Δ.natAbs.factorization p)
/-- Field abc hypothesis with the sum restricted to the primes counted in the radical. -/
def AbcField (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ x : F, x ≠ 0 → x ≠ 1 → absoluteLogHeight x ≤
      (1 + 1 / ((n:ℝ)+1)) * (((∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x-1) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F) + log |(discr F : ℝ)| / d) + C d n

/-- Bound the three invariants of every globally minimal integral equation with Δ ≠ 0. -/
public theorem effective_rational_szpiro (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := by sorry

/-- Bound the area height by the logarithm of the same rational scale. -/
public theorem effective_rational_faltings_height (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ))) :
    faltingsHeightInt W ≤ log B := by sorry

/-- Bound the product of local factors over the prime divisors of a positive integer. -/
public theorem divisor_product_real (D k : ℕ) (hd : D ≠ 0) (hk : 1 ≤ k) :
    ((∏ p ∈ D.primeFactors, componentMajorant (D.factorization p) : ℕ):ℝ) ≤
      (2*(k:ℝ))^(2^k) * (D:ℝ)^(1/(k:ℝ)) := by sorry

/-- The subgroup has index one whenever the square of the prime does not divide Δ. -/
public theorem index_simple (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (h : ¬ p^2 ∣ W.Δ.natAbs) :
    localIndex (W.baseChange ℤ_[p]) = 1 := by sorry

/-- Bound the index product assuming the missing local estimate at square divisors. -/
public theorem effective_rational_tamagawa_bound (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ)))
    (hc : ComponentBound W) (k : ℕ) (hk : 1 ≤ k) :
    (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by sorry

/-- Deduce the three field inequalities from abc with any specified constant C. -/
public theorem field_szpiro_of_abc (C : ℕ → ℕ → ℕ) (h : FieldAbc C) :
    SzpiroFieldSharpWith (fieldConstant C) ∧ JInvariantHeightFieldSharpWith (fieldConstant C) ∧
    GeneralisedSzpiroFieldSharpWith (fieldConstant C) := by sorry

/-- Obtain the three sharp-form conclusions assuming double-exponential field abc. -/
public theorem field_sharp (h : AbcField (fun d n => 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2))) :
    ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
      SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C := by sorry

/-- Obtain the field discriminant conclusion assuming the iterated-power form of abc. -/
public theorem field_original (h : AbcField (fun d n => AbcStatement.tower (100 * (d+1)) (d+n))) :
    SzpiroFieldSharpWith (fun d m => 7 * AbcStatement.tower (100 * (d+1)) (d+(36*m+40)) + 72) := by sorry

/-- The replacement constant is primitive recursive in n. -/
public theorem K_EV_primrec : Primrec K_EV := by sorry

/-- The iterated-power field conclusion has a computable constant in d and m. -/
public theorem constantComputable :
    Computable₂ (fun d m : ℕ => 7 * AbcStatement.tower (100*(d+1)) (d+(36*m+40)) + 72) := by sorry

end
end SzpiroKO
