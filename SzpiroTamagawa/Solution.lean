module
public import SzpiroTamagawa.ComponentBound
public import SzpiroKO.Tamagawa

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries Corollaries.ConductorCount

/-- The reduction subgroup has positive index at most max(4, ordₚ Δ) at every prime. -/
theorem component_bound_all_primes (W : WeierstrassCurve ℤ) (hm : IsGloballyMinimal W)
    (hd : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    1 ≤ localIndex (W.baseChange ℤ_[p]) ∧
    localIndex (W.baseChange ℤ_[p]) ≤ max 4 (W.Δ.natAbs.factorization p) := by
  classical
  by_cases h : p^2 ∣ W.Δ.natAbs
  · obtain ⟨hf, he⟩ := SzpiroTamagawa.local_bound W hm hd p h
    exact ⟨Nat.pos_of_ne_zero (AddSubgroup.index_ne_zero_iff_finite.mpr hf), he⟩
  rw [index_simple W p h]
  exact ⟨le_rfl, le_trans (by decide : 1 ≤ 4) (le_max_left ..)⟩

/-- The effective product bound with no component hypothesis. -/
theorem effective_rational_tamagawa_unconditional (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ)))
    (k : ℕ) (hk : 1 ≤ k) :
    (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) :=
  effective_rational_tamagawa_bound n W hΔ hW B hB
    (fun p _ _ => (component_bound_all_primes W hW hΔ p).2) k hk

end SzpiroKO
