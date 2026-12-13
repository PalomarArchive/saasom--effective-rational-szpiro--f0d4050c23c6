module
public import SzpiroTamagawa.Triple
public import SzpiroKO.Minimal
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
noncomputable section
namespace SzpiroTamagawa
open WeierstrassCurve SzpiroKO SzpiroKO.Corollaries
variable {p : ℕ} [hp : Fact p.Prime] {W : WeierstrassCurve ℤ}

private theorem descend {n : ℕ} (hn : n ≤ 6) {x : ℤ} {y : ℤ_[p]}
    (he : (x : ZMod (p^6)) = PadicInt.toZModPow 6 y)
    (hy : (p:ℤ_[p])^n ∣ y) : (p:ℤ)^n ∣ x := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  apply (dvd_sub_left hy).mp
  apply (pow_dvd_pow (p:ℤ_[p]) hn).trans
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
    map_sub,map_intCast,he,sub_self]

/-- Reduce the change of variables modulo p⁶, lift its three parameters
to integers, and invoke global minimality on the resulting rational orbit. -/
theorem no_scalable (hm : IsGloballyMinimal W) (hd : W.Δ ≠ 0)
    (P : Bad (W.baseChange ℤ_[p])) (s : ℤ_[p])
    (h : ConductorCount.HasCoefficientOrders (P.atPoint s) 1 2 3 4 6) : False := by
  let f : ℤ_[p] →+* ZMod (p^6) := PadicInt.toZModPow 6
  let z : ℤ →+* ZMod (p^6) := Int.castRingHom _
  let C : VariableChange ℤ := ⟨1,(f P.x).cast,(f s).cast,(f P.y).cast⟩
  let D : VariableChange ℤ_[p] := ⟨1,P.x,s,P.y⟩
  have he : C.map z = D.map f := by
    ext <;> simp [C,D,z,VariableChange.map]
  have eq : (C • W).map z = (P.atPoint s).map f := by
    change (C • W).map z = (D • W.baseChange ℤ_[p]).map f
    rw [← map_variableChange,← map_variableChange,he]
    congr 1
    ext <;> simp [baseChange,z]
  obtain ⟨e1,e2,e3,e4,e6⟩ := WeierstrassCurve.ext_iff.mp eq
  obtain ⟨h1,h2,h3,h4,h6⟩ := h
  have hp' : (1:ℤ) < p := by exact_mod_cast hp.out.one_lt
  exact no_scale hm hd (C.map (algebraMap ℤ ℚ)) (V:=C • W) (e:=1)
    (map_variableChange W C _).symm (by simp [C,variableChange_Δ]) (by decide) hp'
    (by simpa using descend (by decide : 1 ≤ 6) (x:=(C • W).a₁) e1 h1)
    (descend (by decide : 2 ≤ 6) (x:=(C • W).a₂) e2 h2)
    (descend (by decide : 3 ≤ 6) (x:=(C • W).a₃) e3 h3)
    (descend (by decide : 4 ≤ 6) (x:=(C • W).a₄) e4 h4)
    (descend le_rfl (x:=(C • W).a₆) e6 h6)

end SzpiroTamagawa
