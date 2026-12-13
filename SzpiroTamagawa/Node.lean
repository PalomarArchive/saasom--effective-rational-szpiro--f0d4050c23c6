module
public import SzpiroTamagawa.Chords
public import Mathlib.NumberTheory.Padics.RingHoms

/-! An integral nodal cubic with zero discriminant. -/

@[expose] public section
noncomputable section
namespace SzpiroTamagawa.Node
open WeierstrassCurve SzpiroKO.Corollaries
open scoped Classical

scoped instance five : Fact (Nat.Prime 5) := ⟨by decide⟩
def W : WeierstrassCurve ℤ := ⟨0,50,0,0,0⟩
abbrev V := W.baseChange ℤ_[5]
abbrev E := (V.baseChange ℚ_[5]).toAffine
def X (t : ℚ_[5]) := t^2-50

theorem small (t : ℚ_[5]) (ht : ‖t‖ < 1) : ∃ z : ℤ_[5], t = 5*(z:ℚ_[5]) := by
  let a : ℤ_[5] := ⟨t,ht.le⟩
  obtain ⟨z,hz⟩ := (PadicInt.norm_lt_one_iff_dvd a).mp ht
  exact ⟨z,by convert PadicInt.coe_inj.mpr hz using 1; norm_cast⟩

theorem nonsquare (a : ZMod 5) : a^2 ≠ 2 := by revert a; decide

theorem n50 : ‖(50:ℚ_[5])‖ < 1 := by
  simpa using (Padic.norm_natCast_lt_one_iff (p:=5) (n:=50)).mpr (by decide)

theorem xn (t : ℚ_[5]) : X t ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp (show t^2-50=0 from h)
  have ht : ‖t‖ < 1 := by
    have hh := congrArg norm e
    rw [norm_pow] at hh
    nlinarith [n50]
  obtain ⟨z,rfl⟩ := small t ht
  have hz : z^2 = 2 := by
    apply PadicInt.coe_inj.mp
    change (z:ℚ_[5])^2 = 2
    linear_combination e/25
  exact nonsquare (PadicInt.toZMod z) (by rw [← map_pow,hz,map_ofNat])

theorem regular (t : ℚ_[5]) : E.Nonsingular (X t) (t*X t) := by
  rw [Affine.nonsingular_iff',Affine.equation_iff]
  simp only [E,V,W,baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_zero,map_ofNat]
  constructor
  · unfold X; ring
  by_cases e : t = 0
  · left; norm_num [X,e]
  right
  simpa using mul_ne_zero (show (2:ℚ_[5]) ≠ 0 by norm_num) (mul_ne_zero e (xn t))

def pt (t : ℚ_[5]) : E.Point := .some _ _ (regular t)

theorem cover (P : E.Point) : P = 0 ∨ ∃ t : ℚ_[5], P = pt t := by
  cases P with
  | zero => exact .inl rfl
  | some x y h =>
    right
    obtain ⟨he,hn⟩ := (Affine.nonsingular_iff' ..).mp h
    rw [Affine.equation_iff] at he
    simp only [E,V,W,baseChange,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_zero,map_ofNat,zero_mul,add_zero] at he hn
    have hx : x ≠ 0 := by
      rintro rfl
      simp at he
      simp [he] at hn
    refine ⟨y/x,?_⟩
    have h' : X (y/x) = x := by
      unfold X
      field_simp
      linear_combination he
    rw [pt,Affine.Point.some.injEq,h',div_mul_cancel₀ _ hx]
    exact ⟨rfl,rfl⟩

theorem neg (t : ℚ_[5]) : -pt t = pt (-t) := by
  rw [pt,pt,Affine.Point.neg_some,Affine.Point.some.injEq]
  simp [E,V,W,baseChange,X]

theorem add (t u : ℚ_[5]) (h : t+u ≠ 0) :
    pt t + pt u = pt ((t*u+50)/(t+u)) := by
  have hx : X t = X u → t = u := by
    intro e
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ h
    rw [zero_mul]
    unfold X at e
    linear_combination e
  have hy : ¬ (X t = X u ∧ t*X t = E.negY (X u) (u*X u)) := by
    rintro ⟨e,e'⟩
    simp [E,V,W,baseChange,e] at e'
    apply mul_ne_zero h (xn u)
    linear_combination e'
  have sl : E.slope (X t) (X u) (t*X t) (u*X u) =
      t+u-(t*u+50)/(t+u) := by
    by_cases e : X t = X u
    · have hh := hx e
      subst u
      rw [Affine.slope_of_Y_ne rfl (fun e => hy ⟨rfl,e⟩)]
      simp only [E,V,W,baseChange,Affine.negY,map_a₁,map_a₂,map_a₃,map_a₄,map_zero,map_ofNat,zero_mul,sub_zero,add_zero]
      have ht : t ≠ 0 := by rintro rfl; simp at h
      have hn := xn t
      field_simp
      unfold X
      ring
    rw [Affine.slope_of_X_ne e]
    field_simp [sub_ne_zero.mpr e]
    unfold X
    ring
  rw [pt,pt,pt,Affine.Point.add_some hy,Affine.Point.some.injEq,sl]
  simp only [Affine.addY,Affine.negAddY,Affine.addX,Affine.negY,E,V,W,baseChange,map_a₁,map_a₂,
    map_a₃,map_zero,map_ofNat,X]
  constructor <;> field_simp <;> ring


theorem large {t : ℚ_[5]} (ht : 1 ≤ ‖t‖) : 1 ≤ ‖X t‖ := by
  have h : 1 ≤ ‖t^2‖ := by rw [norm_pow]; nlinarith
  have e : ‖X t‖ = ‖t^2‖ := Padic.norm_eq_of_norm_sub_lt_right (by
    rw [X,sub_right_comm,sub_self,zero_sub,norm_neg]; exact n50.trans_le h)
  rwa [e]

private theorem small_mul {x y : ℚ_[5]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) :
    ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans_lt hy

private theorem small_add {x y : ℚ_[5]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x+y‖ < 1 := (Padic.nonarchimedean x y).trans_lt (max_lt hx hy)

theorem good (t : ℚ_[5]) : pt t ∈ nonsingularPoints V ↔ 1 ≤ ‖t‖ := by
  have h2 : ‖(2:ℚ_[5])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=5) (n:=2)).mpr (by decide)
  have h3 : ‖(3:ℚ_[5])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=5) 3
  have e : pt t ∈ nonsingularPoints V ↔
      ¬ (‖X t‖ ≤ 1 ∧ ‖2*(t*X t)‖ < 1 ∧ ‖3*X t^2 + 2*50*X t‖ < 1) := by
    unfold nonsingularPoints pt
    simp only [Set.mem_ofPred_eq,Affine.Point.some.injEq]
    constructor
    · intro h
      have a := h _ _ (regular t) ⟨rfl,rfl⟩
      change ¬ (_ ∧ ‖2*(t*X t)+0*X t+0‖ < 1 ∧ ‖0*(t*X t)-(3*X t^2+2*50*X t+0)‖ < 1) at a
      simpa only [zero_mul,add_zero,zero_sub,norm_neg] using a
    · rintro h x y _ ⟨rfl,rfl⟩
      change ¬ (_ ∧ ‖2*(t*X t)+0*X t+0‖ < 1 ∧ ‖0*(t*X t)-(3*X t^2+2*50*X t+0)‖ < 1)
      simpa only [zero_mul,add_zero,zero_sub,norm_neg] using h
  rw [e]
  constructor
  · intro hh
    by_contra! ht
    have hx : ‖X t‖ < 1 := by
      rw [X,sq,sub_eq_add_neg]
      exact small_add (small_mul ht.le ht) (by rw [norm_neg]; exact n50)
    exact hh ⟨hx.le,small_mul h2.le (small_mul ht.le hx),
      small_add (small_mul h3 (by rw [sq]; exact small_mul hx.le hx))
        (small_mul (small_mul h2.le n50).le hx)⟩
  rintro ht ⟨_,hy,_⟩
  rw [norm_mul,h2,one_mul,norm_mul] at hy
  exact hy.not_ge (one_le_mul_of_one_le_of_one_le ht (large ht))

theorem good_zero : (0 : E.Point) ∈ nonsingularPoints V := by
  intro x y h e
  exact (Affine.Point.some_ne_zero h e.symm).elim

theorem good_add {P Q : E.Point} (hp : P ∈ nonsingularPoints V) (hq : Q ∈ nonsingularPoints V) :
    P+Q ∈ nonsingularPoints V := by
  rcases cover P with rfl|⟨t,rfl⟩
  · rwa [zero_add]
  rcases cover Q with rfl|⟨u,rfl⟩
  · rwa [add_zero]
  by_cases e : t+u=0
  · rw [eq_neg_of_add_eq_zero_left e,← neg,neg_add_cancel]
    exact good_zero
  rw [add t u e,good,norm_div,le_div_iff₀ (norm_pos_iff.mpr e),one_mul]
  rw [good] at hp hq
  have h : 1 ≤ ‖t*u‖ := by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le hp hq
  have he : ‖t*u+50‖ = ‖t*u‖ := Padic.norm_eq_of_norm_sub_lt_right (by
    rw [add_sub_cancel_left]; exact n50.trans_le h)
  rw [he,norm_mul]
  exact (Padic.nonarchimedean _ _).trans (max_le (le_mul_of_one_le_right (norm_nonneg _) hq)
    (le_mul_of_one_le_left (norm_nonneg _) hp))

theorem kernel (P : E.Point) : project V P = 0 ↔ P ∈ nonsingularPoints V := by
  rw [project,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  refine ⟨fun h => ?_,fun h => AddSubgroup.subset_closure h⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h => exact h
  | zero => exact good_zero
  | add _ _ _ _ h i => exact good_add h i
  | neg P _ h =>
    rcases cover P with rfl|⟨t,rfl⟩
    · simpa using good_zero
    rwa [neg,good,norm_neg,← good]

end SzpiroTamagawa.Node
