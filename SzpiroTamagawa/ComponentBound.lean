module
public import SzpiroTamagawa.Count

@[expose] public section
noncomputable section
namespace SzpiroTamagawa
open WeierstrassCurve SzpiroKO SzpiroKO.Corollaries

/-- A finite quotient with the requested bound, including the wild primes. -/
theorem local_bound (W : WeierstrassCurve ℤ) (hm : IsGloballyMinimal W) (hd : W.Δ ≠ 0)
    (p : ℕ) [hp : Fact p.Prime] (h : p^2 ∣ W.Δ.natAbs) :
    Finite (GroupOf (W.baseChange ℤ_[p])) ∧
    localIndex (W.baseChange ℤ_[p]) ≤ max 4 (W.Δ.natAbs.factorization p) := by
  by_cases hc : ∃ P : Bad (W.baseChange ℤ_[p]), P.cusp
  · exact (additive hm hd hc).imp_right (fun h => h.trans (le_max_left ..))
  have hn := hp.out.pow_dvd_iff_le_factorization (k:=2) (Int.natAbs_ne_zero.mpr hd)
  have h2 := hn.mp h
  have ho : Bad.Order (W.baseChange ℤ_[p]) (W.Δ.natAbs.factorization p) := by
    intro k hk
    simp only [baseChange,map_Δ,algebraMap_int_eq,Int.coe_castRingHom,
      PadicInt.pow_p_dvd_int_iff,← Int.natCast_pow,Int.natCast_dvd] at hk
    exact (hp.out.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hd)).mp hk
  exact (multiplicative hc (by omega) ho).imp_right (fun h => h.trans (le_max_right ..))

/-- The literal body of SzpiroKO.ComponentBound, without importing the global bound. -/
theorem component_bound_all_primes (W : WeierstrassCurve ℤ) (hm : IsGloballyMinimal W)
    (hd : W.Δ ≠ 0) :
    ∀ p : ℕ, ∀ [Fact p.Prime], p^2 ∣ W.Δ.natAbs →
      localIndex (W.baseChange ℤ_[p]) ≤ max 4 (W.Δ.natAbs.factorization p) :=
  fun p _ h => (local_bound W hm hd p h).2

end SzpiroTamagawa
