module
public import SzpiroKO.Conductor
public import EffectiveGranville.RidoutFinite

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries Corollaries.ConductorCount EffectiveGranville Finset
variable {W : WeierstrassCurve ℤ} {p g : ℕ}

def N (W : WeierstrassCurve ℤ) := conductor (W.baseChange ℚ)

theorem pw {x : ℤ} {n : ℕ} : (p:ℤ)^n ∣ x ↔ p^n ∣ x.natAbs := by
  rw [← Int.natCast_pow,Int.natCast_dvd]

theorem small6 (hp : p.Prime) (h : ¬ 5 ≤ p) : 1 ≤ (6:ℕ).factorization p := by
  have := hp.two_le
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have : p = 2 ∨ p = 3 := by omega
  rw [← hp.dvd_iff_one_le_factorization (by decide : 6 ≠ 0)]
  rcases this with rfl|rfl <;> decide

theorem away {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) : IsCoprime (p:ℤ) 1728 :=
  ((cop6 hp h).pow_right (n:=6)).of_isCoprime_of_dvd_right (by decide)

theorem common (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    (hg : g ≠ 0) (ha : g ∣ W.c₄.natAbs^3) (hb : g ∣ W.c₆.natAbs^2)
    (hp : p.Prime) :
    g.factorization p < 36 ∧
    (5 ≤ p → g.factorization p ≤ 10 ∧
    (0 < g.factorization p → 2 ≤ (N W).factorization p)) := by
  have ga := (hp.pow_dvd_iff_le_factorization hg).mpr (le_refl (g.factorization p))
  have aux (n m : ℕ) (x : ℤ) (h : g ∣ x.natAbs^m)
      (l : (n-1)*m < g.factorization p) (hm : m ≠ 0) : (p:ℤ)^n ∣ x := by
    rw [pw]
    by_cases hx : x.natAbs = 0
    · rw [hx];exact dvd_zero _
    have t := (hp.pow_dvd_iff_le_factorization (pow_ne_zero m hx)).mp (ga.trans h)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at t
    apply (hp.pow_dvd_iff_le_factorization hx).mpr
    by_contra! e
    exact (l.trans_le t).not_ge (by rw [mul_comm m];exact Nat.mul_le_mul_right _ (by omega))
  constructor
  · by_contra! h
    exact avoid_small hw hd hp.two_le (aux 12 3 _ ha (by omega) (by decide)) (aux 18 2 _ hb (by omega) (by decide))
  intro h
  constructor
  · by_contra! e
    exact avoid_large hw hd hp h (aux 4 3 _ ha (by omega) (by decide))
      (aux 6 2 _ hb (by omega) (by decide))
  · intro t
    have a : (p:ℤ) ∣ W.c₄ := by
      rw [Int.natCast_dvd];exact hp.dvd_of_dvd_pow (((dvd_pow_self _ t.ne').trans ga).trans ha)
    have b : (p:ℤ) ∣ W.c₆ := by
      rw [Int.natCast_dvd];exact hp.dvd_of_dvd_pow (((dvd_pow_self _ t.ne').trans ga).trans hb)
    have d : (p:ℤ) ∣ W.Δ := (away hp h).dvd_of_dvd_mul_left (by
      rw [W.c_relation];exact dvd_sub (dvd_pow a (by decide)) (dvd_pow b (by decide)))
    have : Fact p.Prime := ⟨hp⟩
    exact (cond_ord h hd hw d).2 a

theorem whole_content (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    (hg : g ≠ 0) (ha : g ∣ W.c₄.natAbs^3) (hb : g ∣ W.c₆.natAbs^2) :
    g ≤ 6^36 * N W ^ 5 := by
  have hn : 0 < N W := conductor_pos hd
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.factorization_le_iff_dvd hg (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime g hp];exact Nat.zero_le _
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  obtain ⟨t,u⟩ := common hd hw hg ha hb hp
  by_cases h : 5 ≤ p
  · obtain ⟨v,w⟩ := u h;omega
  · have := small6 hp h;omega

theorem rad_val (p m : ℕ) :
    (rad m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  unfold rad
  rw [Nat.factorization_prod_apply (fun _ hi => (Nat.prime_of_mem_primeFactors hi).ne_zero)]
  trans ∑ i ∈ m.primeFactors, if i = p then 1 else 0
  · apply sum_congr rfl
    intro i hi
    rw [(Nat.prime_of_mem_primeFactors hi).factorization,Finsupp.single_apply]
  simp

theorem content_rad (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    (hg : g ≠ 0) (ha : g ∣ W.c₄.natAbs^3) (hb : g ∣ W.c₆.natAbs^2)
    (ha0 : W.c₄.natAbs ≠ 0) (hb0 : W.c₆.natAbs ≠ 0) {m : ℕ}
    (hm : m ∣ (W.c₄^3 * W.c₆^2 * (1728 * W.Δ)).natAbs) :
    g * rad m ≤ 6^36 * N W * W.c₄.natAbs * W.c₆.natAbs := by
  have hn : 0 < N W := conductor_pos hd
  have hr := Ridout.rad_pos m
  apply Nat.le_of_dvd (by positivity)
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp];exact Nat.zero_le _
  rw [Nat.factorization_mul hg hr.ne',Nat.factorization_mul (by positivity) hb0,
    Nat.factorization_mul (by positivity) ha0,Nat.factorization_mul (by positivity) hn.ne']
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,rad_val]
  obtain ⟨t,u⟩ := common hd hw hg ha hb hp
  by_cases h : 5 ≤ p
  swap
  · have := small6 hp h;split <;> omega
  obtain ⟨v,w⟩ := u h
  have va := (Nat.factorization_le_iff_dvd hg (pow_ne_zero 3 ha0)).mpr ha p
  have vb := (Nat.factorization_le_iff_dvd hg (pow_ne_zero 2 hb0)).mpr hb p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at va vb
  by_cases z : 0 < g.factorization p
  · have := w z;split <;> omega
  split
  swap
  · omega
  rename_i hx
  have e := Int.natCast_dvd.mpr ((Nat.dvd_of_mem_primeFactors hx).trans hm)
  have pi := Nat.prime_iff_prime_int.mp hp
  rcases pi.dvd_or_dvd e with ab|d
  · rcases pi.dvd_or_dvd ab with a|b
    · have := (hp.dvd_iff_one_le_factorization ha0).mp (Int.natCast_dvd.mp (pi.dvd_of_dvd_pow a))
      omega
    · have := (hp.dvd_iff_one_le_factorization hb0).mp (Int.natCast_dvd.mp (pi.dvd_of_dvd_pow b))
      omega
  · have : Fact p.Prime := ⟨hp⟩
    have q : 1 ≤ (N W).factorization p :=
      (cond_ord h hd hw ((away hp h).dvd_of_dvd_mul_left d)).1
    omega

end SzpiroKO
