module
public import SzpiroTamagawa.Minimal

@[expose] public section
noncomputable section
namespace SzpiroTamagawa
open SzpiroKO SzpiroKO.Corollaries
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve ℤ_[p]}

private theorem at_most_four {G : Type} [AddCommGroup G]
    (h : ∀ f : Fin 4 → G, (∀ i, f i ≠ 0) → Function.Injective f → False) :
    Finite G ∧ Nat.card G ≤ 4 := by
  have he : ∀ f : Fin 5 ↪ G, False := by
    intro f
    apply h (fun i => f i.castSucc - f 4)
    · intro i
      exact sub_ne_zero.mpr (f.injective.ne (by revert i; decide))
    intro i j e
    exact Fin.castSucc_injective _ (f.injective (sub_left_inj.mp e))
  have : Finite G := by
    by_contra hi
    have : Infinite G := ⟨hi⟩
    exact he (Fin.valEmbedding.trans (Infinite.natEmbedding G))
  let := Fintype.ofFinite G
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  by_contra! hn
  exact he (Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; omega)))

theorem additive {W : WeierstrassCurve ℤ} (hm : IsGloballyMinimal W) (hd : W.Δ ≠ 0)
    (hc : ∃ P : Bad (W.baseChange ℤ_[p]), P.cusp) :
    Finite (GroupOf (W.baseChange ℤ_[p])) ∧ localIndex (W.baseChange ℤ_[p]) ≤ 4 := by
  obtain ⟨A,ha⟩ := hc
  apply at_most_four
  intro f hf hi
  choose P hP using fun i => Bad.represent (f i) (hf i)
  have ne (i j : Fin 4) (h : i ≠ j) : (P i).cl ≠ (P j).cl := by
    rw [hP,hP]; exact hi.ne h
  obtain ⟨s,hs⟩ := Bad.scalable (Bad.cusp_all ha (P 0))
    (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 0 3 (by decide))
    (ne 1 2 (by decide)) (ne 1 3 (by decide)) (ne 2 3 (by decide))
  exact no_scalable hm hd _ s hs

/-- An arbitrary order distinguishes opposite classes. At the midpoint
the strict discriminant estimate rules out a pair of distinct opposites. -/
private theorem count_levels {G : Type} [AddCommGroup G] (n : ℕ) (hn : 0 < n)
    (k : G → ℕ)
    (pos : ∀ g, g ≠ 0 → 0 < k g)
    (low : ∀ g, 2*k g ≤ n)
    (strict : ∀ g, g + g ≠ 0 → 2*k g < n)
    (sep : ∀ g h, k g = k h → g ≠ h → g+h = 0) :
    Finite G ∧ Nat.card G ≤ n := by
  let := linearOrderOfSTO (α:=G) WellOrderingRel
  let f : G → Fin n := fun g => ⟨if g ≤ -g then k g else n-k g,by
    have := low g
    split
    · omega
    · have := pos g (by rintro rfl; simp_all only [neg_zero, le_refl, not_true_eq_false])
      omega⟩
  have hi : Function.Injective f := by
    intro g h e
    have ee := congrArg Fin.val e
    change (if g ≤ -g then k g else n-k g) = (if h ≤ -h then k h else n-k h) at ee
    have lg := low g
    have lh := low h
    have ek : k g = k h := by split_ifs at ee <;> omega
    by_contra ne
    have eq := eq_neg_of_add_eq_zero_left (sep g h ek ne)
    have st := strict g (by
      intro t
      exact ne ((eq_neg_of_add_eq_zero_left t).trans (by rw [eq,neg_neg])))
    have eq' : -g = h := by rw [eq,neg_neg]
    rw [eq',← eq] at ee
    split_ifs at ee <;> first | omega | order
  exact ⟨Finite.of_injective f hi,by simpa using Nat.card_le_card_of_injective f hi⟩


theorem multiplicative (hc : ¬ ∃ P : Bad V, P.cusp)
    {n : ℕ} (hn : 0 < n) (ho : Bad.Order V n) :
    Finite (GroupOf V) ∧ localIndex V ≤ n := by
  have ex (g : GroupOf V) : ∃ k : ℕ, (g ≠ 0 → 0 < k) ∧ 2*k ≤ n ∧
      (g+g ≠ 0 → 2*k < n) ∧ (g = 0 → k = 0) ∧
      (g ≠ 0 → ∃ P : Bad V, P.cl = g ∧ P.Level k) := by
    by_cases h : g = 0
    · exact ⟨0,by simp [h,hn]⟩
    obtain ⟨P,rfl⟩ := Bad.represent g h
    obtain ⟨k,hk,hl,hu⟩ := P.level ho
    exact ⟨k,fun _ => hk.pos,hl,hu,fun e => (h e).elim,fun _ => ⟨P,rfl,hk⟩⟩
  choose k pos low st hz rep using ex
  apply count_levels n hn k pos low st
  intro g u e ne
  have hg : g ≠ 0 := by
    intro a
    have := hz g a
    have := pos u (ne.symm.trans_eq a)
    omega
  have hu : u ≠ 0 := by
    intro a
    have := hz u a
    have := pos g hg
    omega
  obtain ⟨P,hp,h1⟩ := rep g hg
  obtain ⟨Q,hq,h2⟩ := rep u hu
  rw [e] at h1
  by_contra h
  exact Bad.separate (fun h => hc ⟨P,h⟩) h1 h2 (by rwa [hp,hq]) (by rwa [hp,hq])

end SzpiroTamagawa
