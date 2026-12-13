module
public import SzpiroTamagawa.Node
public import SzpiroKO.Tamagawa

/-! The nonzero discriminant assumption is necessary for the local statement. -/
@[expose] public section
noncomputable section
namespace SzpiroTamagawa.Node
open WeierstrassCurve SzpiroKO SzpiroKO.Corollaries
open scoped Classical

def coset (z : ℤ_[5]) := project V (pt (5*(z:ℚ_[5])))

theorem ker5 (z : ℤ_[5]) : PadicInt.toZMod z = 0 ↔ ‖(z:ℚ_[5])‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_coe,PadicInt.norm_lt_one_iff_dvd]

theorem n5 : ‖(5:ℚ_[5])‖ < 1 := by simpa using (Padic.norm_p_lt_one (p:=5))

theorem coset_ne (z : ℤ_[5]) : coset z ≠ 0 := by
  rw [coset,ne_eq,kernel,good,not_le,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) z.2).trans_lt n5

theorem coset_eq (z w : ℤ_[5]) :
    coset z = coset w ↔ PadicInt.toZMod z = PadicInt.toZMod w := by
  by_cases h : z = w
  · simp [h]
  have hn : (z:ℚ_[5]) - w ≠ 0 := sub_ne_zero.mpr (fun e => h (PadicInt.coe_inj.mp e))
  have hn' : 5*(z:ℚ_[5])+-(5*(w:ℚ_[5])) ≠ 0 := by
    rw [← sub_eq_add_neg,← mul_sub]
    exact mul_ne_zero (by norm_num) hn
  rw [coset,coset,← sub_eq_zero,← map_sub,kernel,sub_eq_add_neg,neg,add _ _ hn',good]
  rw [show (5*(z:ℚ_[5]) * -(5*(w:ℚ_[5]))+50)/(5*(z:ℚ_[5])+-(5*(w:ℚ_[5]))) =
      5*((2-z*w:ℤ_[5]):ℚ_[5])/((z-w:ℤ_[5]):ℚ_[5]) by
        change _ = 5*(2-(z:ℚ_[5])*w)/((z:ℚ_[5])-w)
        rw [div_eq_div_iff hn' hn]; ring]
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (show ((z-w:ℤ_[5]):ℚ_[5]) ≠ 0 from hn)),
    one_mul,norm_mul]
  constructor
  · intro e
    rw [← sub_eq_zero,← map_sub,ker5]
    exact e.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (2-z*w:ℤ_[5]).2).trans_lt n5)
  intro e
  have hnz : PadicInt.toZMod (2-z*w) ≠ 0 := by
    rw [map_sub,map_ofNat,map_mul,e,← sq,sub_ne_zero]
    exact (nonsquare _).symm
  have he := le_of_not_gt (mt (ker5 _).mpr hnz)
  rw [le_antisymm (show ‖((2-z*w:ℤ_[5]):ℚ_[5])‖ ≤ 1 from (2-z*w:ℤ_[5]).2) he,mul_one]
  rw [← sub_eq_zero,← map_sub,ker5] at e
  obtain ⟨a,ha⟩ := small _ e
  rw [ha,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) a.2

def rep : Option (ZMod 5) → GroupOf V
  | none => 0
  | some a => coset a.val

theorem rep_bijective : Function.Bijective rep := by
  constructor
  · rintro (_|a) (_|b)
    · simp
    · exact fun h => (coset_ne b.val h.symm).elim
    · exact fun h => (coset_ne a.val h).elim
    simp [rep,coset_eq]
  intro g
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.closure (nonsingularPoints V)) g
  change ∃ a, rep a = project V P
  by_cases h : project V P = 0
  · exact ⟨none,h.symm⟩
  rcases cover P with rfl|⟨t,rfl⟩
  · exact (h (map_zero _)).elim
  rw [kernel,good,not_le] at h
  obtain ⟨z,rfl⟩ := small t h
  exact ⟨some (PadicInt.toZMod z), (coset_eq _ z).mpr (by rw [map_natCast,ZMod.natCast_zmod_val])⟩

theorem index_six : localIndex V = 6 := by
  change Nat.card (GroupOf V) = 6
  rw [← Nat.card_congr (Equiv.ofBijective _ rep_bijective), Nat.card_eq_fintype_card]
  simp

theorem zero_discriminant : W.Δ = 0 := by norm_num [W,Δ,b₂,b₄,b₆,b₈]

theorem counterexample : IsGloballyMinimal W ∧ ¬ ComponentBound W := by
  constructor
  · intro _ A _
    rw [zero_discriminant,abs_zero]
    exact abs_nonneg _
  intro h
  have he := h 5 (by simp [zero_discriminant])
  rw [index_six,zero_discriminant] at he
  simp at he

end SzpiroTamagawa.Node
