module
public import SzpiroKO.Size
public import SzpiroKO.Index
public import SzpiroKO.Divisors

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries Corollaries.ConductorCount Finset Real

def ComponentBound (W : WeierstrassCurve ℤ) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p^2 ∣ W.Δ.natAbs →
    localIndex (W.baseChange ℤ_[p]) ≤ max 4 (W.Δ.natAbs.factorization p)

theorem index_simple (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] (h : ¬ p^2 ∣ W.Δ.natAbs) :
    localIndex (W.baseChange ℤ_[p]) = 1 := by
  apply index_one
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ,algebraMap_int_eq,Int.coe_castRingHom]
  rwa [PadicInt.pow_p_dvd_int_iff,pw]

theorem tamagawa_le (W : WeierstrassCurve ℤ) (hd : W.Δ ≠ 0) (hc : ComponentBound W) :
    tamagawaProduct W ≤ ∏ p ∈ W.Δ.natAbs.primeFactors, componentMajorant (W.Δ.natAbs.factorization p) := by
  let D := W.Δ.natAbs
  have hn : D ≠ 0 := Int.natAbs_ne_zero.mpr hd
  let f := fun p : Nat.Primes =>
    haveI : Fact (p:ℕ).Prime := ⟨p.2⟩
    localIndex (W.baseChange ℤ_[p.val])
  have e : tamagawaProduct W = ∏ q ∈ badSet D, f q := by
    apply finprod_eq_prod_of_mulSupport_subset f
    intro q h
    rw [Finset.mem_coe,mem_bad hn]
    have : Fact (q:ℕ).Prime := ⟨q.2⟩
    by_contra t
    exact h (index_simple W q (fun d => t ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans d)))
  rw [e]
  trans ∏ q ∈ badSet D, componentMajorant (D.factorization q.val)
  · apply prod_le_prod
    intro q h
    have : Fact (q:ℕ).Prime := ⟨q.2⟩
    by_cases h2 : q.val^2 ∣ D
    · rw [componentMajorant,ite_eq_left ((q.2.pow_dvd_iff_le_factorization hn).mp h2)]
      exact hc q h2
    unfold f
    rw [index_simple W q h2]
    rw [componentMajorant,ite_eq_right (mt (q.2.pow_dvd_iff_le_factorization hn).mpr h2)]
  · apply le_of_eq
    refine prod_bij (fun q _ => q.val) (fun q h =>
      Nat.mem_primeFactors.mpr ⟨q.2,(mem_bad hn).mp h,hn⟩)
      (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
    intro p h
    exact ⟨⟨p,Nat.prime_of_mem_primeFactors h⟩,(mem_bad hn).mpr (Nat.dvd_of_mem_primeFactors h),rfl⟩

theorem effective_rational_tamagawa_bound (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ)))
    (hc : ComponentBound W) (k : ℕ) (hk : 1 ≤ k) :
    (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  have b : 0 < B := hB.symm ▸ size_pos n hΔ
  have h := (M_bounds W).2.2.trans (effective_rational_szpiro n W hΔ hW B hB)
  refine (Nat.cast_le.mpr (tamagawa_le W hΔ hc)).trans
    ((divisor_product_real _ k (Int.natAbs_ne_zero.mpr hΔ) hk).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (12:ℝ)/k = ((12:ℕ):ℝ)*(1/k) by push_cast;ring,rpow_natCast_mul b.le]
  exact rpow_le_rpow (by positivity) h (by positivity)

end SzpiroKO
