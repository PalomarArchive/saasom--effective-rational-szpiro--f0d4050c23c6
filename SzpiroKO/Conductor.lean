module
public import SzpiroKO.Tate

@[expose] public section
noncomputable section
namespace SzpiroKO
open WeierstrassCurve Corollaries Corollaries.ConductorCount
variable {p : ℕ} [hp : Fact p.Prime] {W : WeierstrassCurve ℤ} {V : WeierstrassCurve ℤ_[p]}

abbrev localQ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ) :=
  (W.baseChange ℚ).baseChange ℚ_[p]

theorem base_ext (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    (W.baseChange ℤ_[p]).baseChange ℚ_[p] = localQ p W := by
  unfold localQ baseChange
  rw [map_map,map_map]
  congr 1

theorem model_eq {C : VariableChange ℚ_[p]} (e : C • localQ p W = V.baseChange ℚ_[p]) :
    (V.c₄:ℚ_[p]) = (C.u⁻¹ : ℚ_[p])^4 * W.c₄ ∧
    (V.c₆:ℚ_[p]) = (C.u⁻¹ : ℚ_[p])^6 * W.c₆ ∧
    (V.Δ:ℚ_[p]) = (C.u⁻¹ : ℚ_[p])^12 * W.Δ := by
  rw [← base_ext] at e
  constructor
  · simpa [variableChange_c₄,baseChange] using (congrArg c₄ e.symm)
  constructor
  · simpa [variableChange_c₆,baseChange] using (congrArg c₆ e.symm)
  · simpa [variableChange_Δ,baseChange] using (congrArg Δ e.symm)

theorem nonzero_model (hd : W.Δ ≠ 0) (hv : IsModelOf V (localQ p W)) : V.Δ ≠ 0 := by
  obtain ⟨C,e⟩ := hv
  rw [← PadicInt.coe_ne_zero,(model_eq e).2.2]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero C.u.ne_zero)) (Int.cast_ne_zero.mpr hd)

theorem no_down (h : 5 ≤ p) (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    {C : VariableChange ℚ_[p]} (e : C • localQ p W = V.baseChange ℚ_[p]) :
    ‖(C.u⁻¹:ℚ_[p])‖ ≤ 1 := by
  by_contra! he
  have hu : ‖(C.u:ℚ_[p])‖ < 1 := by
    rw [norm_inv] at he
    exact lt_of_not_ge fun z => (inv_le_one_of_one_le₀ z).not_gt he
  let t : ℤ_[p] := ⟨C.u,hu.le⟩
  have ht : (p:ℤ_[p]) ∣ t := (PadicInt.norm_lt_one_iff_dvd t).mp hu
  have aux (m : ℕ) (v : ℤ_[p]) (a : ℤ) (ha : (v:ℚ_[p]) = (C.u⁻¹:ℚ_[p])^m * a) :
      (p:ℤ)^m ∣ a := by
    have eq : (a:ℤ_[p]) = t^m*v := by
      apply PadicInt.coe_inj.mp
      rw [PadicInt.coe_intCast, PadicInt.coe_mul, PadicInt.coe_pow, ha,← mul_assoc,← mul_pow]
      change _ = ((C.u:ℚ_[p]) * (C.u⁻¹:ℚ_[p]))^m * _
      rw [mul_inv_cancel₀ C.u.ne_zero,one_pow,one_mul]
    rw [← PadicInt.pow_p_dvd_int_iff,eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _
  have t' := model_eq e
  exact avoid_large hw hd hp.out h (aux 4 _ _ t'.1) (aux 6 _ _ t'.2.1)

theorem ogg_lower (h : 5 ≤ p) (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    (bad : (p:ℤ) ∣ W.Δ) {f : ℕ} (hf : f ∈ oggValues (localQ p W)) :
    1 ≤ f ∧ ((p:ℤ) ∣ W.c₄ → 2 ≤ f) := by
  obtain ⟨V,κ,hv,ht,he⟩ := hf
  have hn := nonzero_model hd hv
  by_cases H : ∃ n, κ = .typeI n
  · obtain ⟨n,rfl⟩ := H
    obtain ⟨C,e⟩ := hv
    let u : ℤ_[p] := ⟨C.u⁻¹,no_down h hd hw e⟩
    have aux (m : ℕ) (v : ℤ_[p]) (a : ℤ) (ha : (v:ℚ_[p]) = (C.u⁻¹:ℚ_[p])^m * a)
        (d : (p:ℤ) ∣ a) : (p:ℤ_[p]) ∣ v := by
      have eq : v = u^m*a := PadicInt.coe_inj.mp ha
      rw [eq]
      apply dvd_mul_of_dvd_right
      simpa using (PadicInt.pow_p_dvd_int_iff (p:=p) 1 a).mpr (by simpa using d)
    have t := model_eq e
    have hv' := (ord_iff hn _).mp (first (aux 12 _ _ t.2.2 bad))
    obtain ⟨a,b,c⟩ := ht
    rw [ord_iff hn] at a b
    simp only [KodairaSymbol.componentCount] at he
    exact ⟨by omega,fun d => False.elim (c.elim (by omega) (fun hn => hn (aux 4 _ _ t.1 d)))⟩
  · push Not at H
    have := (ord_iff hn _).mp (additive_ord h ht H)
    exact ⟨by omega,fun _ => by omega⟩

theorem ogg_exists (h : 5 ≤ p) (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W) :
    (oggValues (localQ p W)).Nonempty := by
  let T := (reduced W).baseChange ℤ_[p]
  have te : T = short (-27*(W.c₄:ℤ_[p])) (-54*(W.c₆:ℤ_[p])) := by
    ext1 <;> simp [T,reduced,baseChange,short]
  have tm : IsModelOf T (localQ p W) := by
    refine ⟨(shorten (W.baseChange ℚ)).map (algebraMap ℚ ℚ_[p]),?_⟩
    rw [show T = _ from rfl,base_ext]
    unfold localQ
    change _ • (W.baseChange ℚ).map _ = ((reduced W).baseChange ℚ).map _
    rw [map_variableChange,short_eq]
  have tn := nonzero_model hd tm
  rw [te] at tn
  have cp := cop6 hp.out h
  have ma : IsCoprime ((p:ℤ)^4) (-27) := (cp.pow (m:=4) (n:=3)).of_isCoprime_of_dvd_right (by decide)
  have mb : IsCoprime ((p:ℤ)^6) (-54) := (cp.pow (m:=6) (n:=3)).of_isCoprime_of_dvd_right (by decide)
  obtain ⟨C,κ,ht⟩ := short_tate h tn (fun ha hb => avoid_large hw hd hp.out h
    (ma.dvd_of_dvd_mul_left ((PadicInt.pow_p_dvd_int_iff (p:=p) 4 _).mp (by push_cast;exact ha)))
    (mb.dvd_of_dvd_mul_left ((PadicInt.pow_p_dvd_int_iff (p:=p) 6 _).mp (by push_cast;exact hb))))
  rw [← te] at ht
  obtain ⟨D,hm⟩ := tm
  have hv : IsModelOf (C • T) (localQ p W) := by
    refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]) * D,?_⟩
    rw [mul_smul,hm]
    exact map_variableChange _ _ _
  have vn := nonzero_model hd hv
  refine ⟨(C • T).Δ.valuation + 1 - κ.componentCount, C • T,κ,hv,ht,Nat.sub_add_cancel ?_⟩
  by_cases H : ∃ n, κ = .typeI n
  · obtain ⟨n,rfl⟩ := H
    have := (ord_iff vn _).mp ht.1
    simp only [KodairaSymbol.componentCount]
    omega
  · push Not at H
    have := (ord_iff vn _).mp (additive_ord h ht H)
    omega


def badSet (D : ℕ) : Finset Nat.Primes :=
  (D.primeFactors.finite_toSet.preimage (f:=fun q : Nat.Primes => q.val) Subtype.val_injective.injOn).toFinset

theorem mem_bad {D : ℕ} {q : Nat.Primes} (hd : D ≠ 0) :
    q ∈ badSet D ↔ (q:ℕ) ∣ D := by
  simp [badSet,Nat.mem_primeFactors,hd,q.2]

def contribution (W : WeierstrassCurve ℤ) (q : Nat.Primes) : ℕ :=
  haveI : Fact (q:ℕ).Prime := ⟨q.2⟩
  (q:ℕ) ^ conductorExponent (localQ q W)

theorem conductor_eq (hd : W.Δ ≠ 0) :
    conductor (W.baseChange ℚ) = ∏ q ∈ badSet W.Δ.natAbs, contribution W q := by
  apply finprod_eq_prod_of_mulSupport_subset (contribution W)
  intro q hq
  rw [Finset.mem_coe,mem_bad (Int.natAbs_ne_zero.mpr hd)]
  by_contra H
  have : Fact (q:ℕ).Prime := ⟨q.2⟩
  let U := W.baseChange ℤ_[q.val]
  have hu : IsModelOf U (localQ q W) := ⟨1,by rw [one_smul,← base_ext]⟩
  have hn := nonzero_model hd hu
  have e : ¬ (q.val:ℤ_[q.val])^1 ∣ U.Δ := by
    simp only [U,baseChange,map_Δ,algebraMap_int_eq,Int.coe_castRingHom]
    rw [PadicInt.pow_p_dvd_int_iff,pow_one,Int.natCast_dvd]
    exact H
  have v : U.Δ.valuation = 0 := by rw [ord_iff hn] at e;omega
  have zero : conductorExponent (localQ q W) = 0 :=
    Nat.sInf_eq_zero.mpr (Or.inl ⟨U,.typeI 0,hu,⟨by simp,e,Or.inl rfl⟩,by
      simp [v,KodairaSymbol.componentCount]⟩)
  apply hq
  unfold contribution
  rw [zero,pow_zero]

theorem conductor_pos (hd : W.Δ ≠ 0) : 0 < conductor (W.baseChange ℚ) := by
  rw [conductor_eq hd]
  exact Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem cond_ord (h : 5 ≤ p) (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    (bad : (p:ℤ) ∣ W.Δ) :
    1 ≤ (conductor (W.baseChange ℚ)).factorization p ∧
    ((p:ℤ) ∣ W.c₄ → 2 ≤ (conductor (W.baseChange ℚ)).factorization p) := by
  let q : Nat.Primes := ⟨p,hp.out⟩
  have dq : p ^ conductorExponent (localQ p W) ∣ conductor (W.baseChange ℚ) := by
    rw [conductor_eq hd]
    exact Finset.dvd_prod_of_mem (contribution W) (a:=q)
      ((mem_bad (Int.natAbs_ne_zero.mpr hd)).mpr (Int.natCast_dvd.mp bad))
  have t := (hp.out.pow_dvd_iff_le_factorization (conductor_pos hd).ne').mp dq
  have low := ogg_lower h hd hw bad (Nat.sInf_mem (ogg_exists h hd hw))
  exact ⟨low.1.trans t,fun d => (low.2 d).trans t⟩
end SzpiroKO
