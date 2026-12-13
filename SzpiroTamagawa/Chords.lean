module
public import SzpiroKO.Index

@[expose] public section
noncomputable section
namespace SzpiroTamagawa
open WeierstrassCurve SzpiroKO SzpiroKO.Corollaries
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve ℤ_[p]}

abbrev GroupOf (V : WeierstrassCurve ℤ_[p]) :=
  (V.baseChange ℚ_[p]).toAffine.Point ⧸ AddSubgroup.closure (nonsingularPoints V)

abbrev project (V : WeierstrassCurve ℤ_[p]) :=
  QuotientAddGroup.mk' (AddSubgroup.closure (nonsingularPoints V))

structure Bad (V : WeierstrassCurve ℤ_[p]) where
  x : ℤ_[p]
  y : ℤ_[p]
  h : (V.baseChange ℚ_[p]).toAffine.Nonsingular x y
  hy : (p:ℤ_[p]) ∣ 2*y + V.a₁*x + V.a₃
  hx : (p:ℤ_[p]) ∣ 3*x^2 + 2*V.a₂*x + V.a₄ - V.a₁*y

namespace Bad

def pt (P : Bad V) : (V.baseChange ℚ_[p]).toAffine.Point := .some _ _ P.h
def cl (P : Bad V) : GroupOf V := project V P.pt
def dy (P : Bad V) := 2*P.y + V.a₁*P.x + V.a₃
def dx (P : Bad V) := 3*P.x^2 + 2*V.a₂*P.x + V.a₄ - V.a₁*P.y
def b (P : Bad V) := V.a₂ + 3*P.x

theorem eqn (P : Bad V) : P.y^2 + V.a₁*P.x*P.y + V.a₃*P.y =
    P.x^3 + V.a₂*P.x^2 + V.a₄*P.x + V.a₆ :=
  PadicInt.coe_inj.mp ((Affine.equation_iff _ _).mp P.h.1)

theorem exists_bad (T : (V.baseChange ℚ_[p]).toAffine.Point) (ht : project V T ≠ 0) :
    ∃ P : Bad V, T = P.pt := by
  have hn : T ∉ nonsingularPoints V := by
    intro hh
    exact ht ((QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hh))
  unfold nonsingularPoints at hn
  simp only [Set.mem_ofPred_eq,not_forall,not_not] at hn
  obtain ⟨x,y,h,rfl,hx,hy,hz⟩ := hn
  refine ⟨⟨⟨x,hx⟩,⟨y,integral_y h.1 hx⟩,h,?_,?_⟩,rfl⟩
  · rw [← PadicInt.norm_lt_one_iff_dvd]
    exact hy
  · rw [← PadicInt.norm_lt_one_iff_dvd, norm_sub_rev]
    exact hz

theorem represent (g : GroupOf V) (hg : g ≠ 0) : ∃ P : Bad V, P.cl = g := by
  obtain ⟨T,rfl⟩ := (QuotientAddGroup.mk'_surjective (AddSubgroup.closure (nonsingularPoints V))) g
  obtain ⟨P,rfl⟩ := exists_bad T hg
  exact ⟨P,rfl⟩

theorem close (P Q : Bad V) : (p:ℤ_[p]) ∣ Q.x - P.x := by
  apply PadicInt.prime_p.dvd_of_dvd_pow (n := 3)
  rw [show (Q.x-P.x)^3 = (P.dx+Q.dx)*(Q.x-P.x) - (P.dy+Q.dy)*(Q.y-P.y) by
    unfold dx dy
    linear_combination 2*Q.eqn - 2*P.eqn]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_add P.hx Q.hx) _)
    (dvd_mul_of_dvd_left (dvd_add P.hy Q.hy) _)

def flip (P : Bad V) : Bad V where
  x := P.x
  y := V.toAffine.negY P.x P.y
  h := (Affine.nonsingular_neg ..).mpr P.h
  hy := by
    rw [show 2 * V.toAffine.negY P.x P.y + V.a₁ * P.x + V.a₃ = -P.dy by
      unfold Affine.negY dy; ring]
    exact dvd_neg.mpr P.hy
  hx := by
    rw [show 3*P.x^2 + 2*V.a₂*P.x + V.a₄ - V.a₁*V.toAffine.negY P.x P.y =
      P.dx + V.a₁*P.dy by unfold dx dy Affine.negY; ring]
    exact dvd_add P.hx (dvd_mul_of_dvd_right P.hy _)

theorem flip_cl (P : Bad V) : P.flip.cl = -P.cl := map_neg (project V) P.pt

theorem x_eq (P Q : Bad V) (h : P.x = Q.x) : P.cl = Q.cl ∨ P.cl = -Q.cl := by
  have ht : P.pt = Q.pt ∨ P.pt = -Q.pt :=
    Affine.Point.X_eq_iff.mp (PadicInt.coe_inj.mpr h)
  unfold cl
  rcases ht with ht|ht <;> simp only [ht,map_neg] <;> simp

private theorem integral_slope (l : ℚ_[p]) (a c : ℤ_[p])
    (he : l^2 = c - (a:ℚ_[p])*l) : ‖l‖ ≤ 1 := by
  by_contra! hn
  have hh := Padic.nonarchimedean (c:ℚ_[p]) (-((a:ℚ_[p])*l))
  rw [← sub_eq_add_neg,← he,norm_pow,norm_neg,norm_mul] at hh
  have t : ‖l‖^2 ≤ ‖l‖ := hh.trans (max_le (c.2.trans hn.le)
    (mul_le_of_le_one_left (norm_nonneg _) a.2))
  nlinarith


def root (P : Bad V) (t : ℤ_[p]) := (p:ℤ_[p]) ∣ t^2 + V.a₁*t - P.b

/-- A surviving sum supplies an integral slope, a tangent direction modulo p,
and the first divided difference of the cubic. This includes doubling. -/
theorem chord (P Q : Bad V) (h : P.cl + Q.cl ≠ 0) :
    ∃ t : ℤ_[p], P.root t ∧ Q.y-P.y = t*(Q.x-P.x) ∧
      P.dx = t*P.dy + (t^2 + V.a₁*t - P.b - (Q.x-P.x))*(Q.x-P.x) := by
  let W := (V.baseChange ℚ_[p]).toAffine
  have hn : ¬ ((P.x:ℚ_[p]) = Q.x ∧ (P.y:ℚ_[p]) = W.negY Q.x Q.y) := by
    intro e
    apply h
    unfold cl
    rw [← map_add,pt,pt,Affine.Point.add_of_Y_eq e.1 e.2,map_zero]
  obtain ⟨R,hr⟩ := exists_bad (V := V) (P.pt+Q.pt) (by rw [map_add]; exact h)
  let l := W.slope P.x Q.x P.y Q.y
  have hx : l^2 + (V.a₁:ℚ_[p])*l - V.a₂ - P.x - Q.x = R.x := by
    unfold pt at hr
    rw [Affine.Point.add_some hn,Affine.Point.some.injEq] at hr
    exact hr.1
  have hi : ‖l‖ ≤ 1 := by
    apply integral_slope l V.a₁ (R.x + P.x + Q.x + V.a₂)
    push_cast
    linear_combination hx
  let t : ℤ_[p] := ⟨l,hi⟩
  have he : t^2 + V.a₁*t - V.a₂ - P.x - Q.x = R.x := PadicInt.coe_inj.mp hx
  refine ⟨t,?_,?_⟩
  · unfold root b
    rw [show t^2 + V.a₁*t - (V.a₂+3*P.x) = (R.x-P.x)+(Q.x-P.x) by
      linear_combination he]
    exact dvd_add (P.close R) (P.close Q)
  by_cases e : (P.x:ℚ_[p]) = Q.x
  · have hy := Affine.Y_eq_of_Y_ne P.h.1 Q.h.1 e (fun h' => hn ⟨e,h'⟩)
    have ht : P.dx = t*P.dy := by
      apply PadicInt.coe_inj.mp
      change 3*(P.x:ℚ_[p])^2 + 2*V.a₂*P.x + V.a₄ - V.a₁*P.y =
        W.slope P.x Q.x P.y Q.y * (2*P.y+V.a₁*P.x+V.a₃)
      rw [Affine.slope_of_Y_ne e (fun h' => hn ⟨e,h'⟩),
        show (2:ℚ_[p])*P.y+V.a₁*P.x+V.a₃ = (P.y:ℚ_[p])-W.negY P.x P.y by
          change _ = (P.y:ℚ_[p])-(-P.y-(V.a₁:ℚ_[p])*P.x-V.a₃)
          ring]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (fun z => hn ⟨e,by rw [← e,← hy]; exact z⟩))).symm
    simp [PadicInt.coe_inj.mp e,PadicInt.coe_inj.mp hy,ht]
  · have hs : Q.y - P.y = t * (Q.x-P.x) := by
      apply PadicInt.coe_inj.mp
      change (Q.y:ℚ_[p])-P.y = W.slope P.x Q.x P.y Q.y * ((Q.x:ℚ_[p])-P.x)
      rw [Affine.slope_of_X_ne e,← neg_sub (P.x:ℚ_[p]),mul_neg,div_mul_cancel₀ _ (sub_ne_zero.mpr e),
        neg_sub]
    refine ⟨hs,?_⟩
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show Q.x ≠ P.x from
      fun e' => e (PadicInt.coe_inj.mpr e'.symm)))
    unfold dx dy b
    linear_combination P.eqn - Q.eqn + (Q.y + P.y + t*(Q.x-P.x) + V.a₁*Q.x + V.a₃)*hs

theorem diffChord (P Q : Bad V) (h : P.cl ≠ Q.cl) :
    ∃ t : ℤ_[p], P.root t ∧ -Q.y-V.a₁*Q.x-V.a₃-P.y = t*(Q.x-P.x) ∧
      P.dx = t*P.dy + (t^2 + V.a₁*t - P.b - (Q.x-P.x))*(Q.x-P.x) :=
  P.chord Q.flip (by rw [flip_cl,← sub_eq_add_neg]; exact sub_ne_zero.mpr h)

end Bad
end SzpiroTamagawa
