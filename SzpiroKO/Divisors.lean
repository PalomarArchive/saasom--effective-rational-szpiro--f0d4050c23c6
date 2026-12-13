module
public import SzpiroKO.Archive

@[expose] public section
namespace SzpiroKO
open Finset Real

theorem local_product (p e k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    e^k ≤ (if p < 2^k then (2*k)^k else 1) * p^e := by
  split
  · have t : e < (e/k + 1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    have b : e ≤ 2*k*2^(e/k) := by
      rw [mul_comm 2 k,mul_assoc,← pow_succ']
      exact t.le.trans (by rw [mul_comm _ k];gcongr;exact Nat.lt_two_pow_self.le)
    refine (Nat.pow_le_pow_left b k).trans ?_
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self _ _)).trans (Nat.pow_le_pow_left hp.two_le _))
  · rename_i h
    rw [one_mul]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) _

/-- Ignore simple primes, at which the index is already one. -/
def componentMajorant (e : ℕ) : ℕ := if 2 ≤ e then max 4 e else 1

theorem component_local (p e k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    componentMajorant e ^ k ≤ (if p < 2^k then (2*k)^k else 1) * p^e := by
  have h := local_product p e k hp hk
  unfold componentMajorant
  split
  · rename_i he
    rcases le_total 4 e with u|u
    · rwa [max_eq_right u]
    rw [max_eq_left u]
    split
    · rename_i hm
      have two : 2 ≤ k := by
        by_contra! t
        have : k = 1 := by omega
        rw [this,pow_one] at hm
        exact hp.two_le.not_gt hm
      exact (Nat.pow_le_pow_left (by omega : 4 ≤ 2*k) k).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    · rename_i hm
      rw [one_mul,show (4:ℕ)=2^2 from rfl,← pow_mul,mul_comm,pow_mul]
      exact (Nat.pow_le_pow_left (le_of_not_gt hm) 2).trans (Nat.pow_le_pow_right hp.pos he)
  · rw [one_pow]
    have := hp.pos
    split <;> exact Nat.one_le_of_lt (by positivity)

theorem divisor_product (D k : ℕ) (hd : D ≠ 0) (hk : 1 ≤ k) :
    (∏ p ∈ D.primeFactors, componentMajorant (D.factorization p))^k ≤ ((2*k)^(2^k))^k * D := by
  rw [← prod_pow]
  have hh := prod_le_prod (s:=D.primeFactors) (fun p h =>
    component_local p (D.factorization p) k (Nat.prime_of_mem_primeFactors h) hk)
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hd,← prod_filter,prod_const] at hh
  refine hh.trans (Nat.mul_le_mul_right _ ?_)
  rw [← pow_mul,← pow_mul,mul_comm k]
  have l : (D.primeFactors.filter (· < 2^k)).card ≤ 2^k :=
    (card_le_card (show D.primeFactors.filter (· < 2^k) ⊆ range (2^k) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ l)

theorem divisor_product_real (D k : ℕ) (hd : D ≠ 0) (hk : 1 ≤ k) :
    ((∏ p ∈ D.primeFactors, componentMajorant (D.factorization p) : ℕ):ℝ) ≤
      (2*(k:ℝ))^(2^k) * (D:ℝ)^(1/(k:ℝ)) := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0),
    mul_pow,one_div,rpow_inv_natCast_pow (by positivity) (by omega)]
  exact_mod_cast divisor_product D k hd hk

end SzpiroKO
