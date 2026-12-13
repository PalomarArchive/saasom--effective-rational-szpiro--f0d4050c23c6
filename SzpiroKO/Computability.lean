module
public import SzpiroKO.Constants
public import Mathlib.Computability.Partrec

@[expose] public section
namespace SzpiroKO
open Primrec

private theorem prim_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem K_EV_primrec : Primrec K_EV := by
  have hs := prim_pow.comp (const 2)
    (nat_mul.comp (const (10^10*3)) (nat_mul.comp (const (10^4)) (nat_add.comp (@Primrec.id ℕ _) (const 7))))
  have hS := prim_pow.comp (prim_pow.comp (const 2) (prim_pow.comp (const 2)
    (prim_pow.comp hs (const 2)))) (const 200)
  have hk := prim_pow.comp (const 2) (nat_mul.comp (const 2)
    (prim_pow.comp (const 3) (prim_pow.comp (const 3) (prim_pow.comp (const 3) hS))))
  have ht := prim_pow.comp (const 3) (prim_pow.comp (const 3) (nat_mul.comp
    (prim_pow.comp (prim_pow.comp hk (const 2)) (const 2)) (prim_pow.comp (const 3) hk)))
  exact prim_pow.comp (const 3) (nat_add.comp (const 300) (nat_mul.comp (const 12) ht))

theorem tower_primrec : Primrec₂ AbcStatement.tower := by
  have h := Primrec.nat_rec (f:=fun x : ℕ => x) (g:=fun _ p => 2 ^ p.2) Primrec.id
    ((prim_pow.comp (const 2) (snd.comp snd)).to₂)
  apply (h.comp (snd (α:=ℕ) (β:=ℕ)) fst).to₂.of_eq
  intro n x
  induction n with
  | zero => rfl
  | succ n ih => simp [AbcStatement.tower,← ih]

theorem constantComputable :
    Computable₂ (fun d m : ℕ => 7 * AbcStatement.tower (100*(d+1)) (d+(36*m+40)) + 72) := by
  have hd : Primrec (fun x : ℕ × ℕ => 100 * (x.1 + 1)) :=
    nat_mul.comp (const 100) (nat_add.comp fst (const 1))
  have hm : Primrec (fun x : ℕ × ℕ => x.1 + (36*x.2+40)) :=
    nat_add.comp fst (nat_add.comp (nat_mul.comp (const 36) snd) (const 40))
  exact (nat_add.comp (nat_mul.comp (const 7) (tower_primrec.comp hd hm)) (const 72)).to_comp

end SzpiroKO
