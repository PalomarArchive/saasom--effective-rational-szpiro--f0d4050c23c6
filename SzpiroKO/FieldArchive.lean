module
public import SzpiroKO.Field

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries AbcStatement NumberField Height IsDedekindDomain Real Module

theorem abc_compat (C : ℕ → ℕ → ℕ) (h : AbcField C) : FieldAbc C := by
  intro d n F _ _ hd x hx hy
  have e := h d n F hd x hx hy
  convert e using 1
  unfold radicalLog
  congr 5
  funext v
  by_cases t : v.valuation F x ≠ 1 ∨ v.valuation F (x-1) ≠ 1
  · have : Unique (v.valuation F x ≠ 1 ∨ v.valuation F (x-1) ≠ 1) :=
      ⟨⟨t⟩,fun _ => Subsingleton.elim _ _⟩
    rw [finsum_unique]
    simp [hit,hx,hy,t,wt]
  · simp [hit,hx,hy,t]

theorem field_sharp
    (h : AbcField (fun d n => 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2))) :
    ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
      SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C := by
  rintro _ rfl
  let B : ℕ → ℕ → ℕ := fun d n => 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)
  have e : (fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) =
      fieldConstant B := by
    funext d m
    simp only [fieldConstant,B,show (36*m+40)+2 = 36*m+42 by omega]
  rw [e]
  exact field_szpiro_of_abc B (abc_compat B h)

theorem field_original (h : AbcField (fun d n => AbcStatement.tower (100 * (d+1)) (d+n))) :
    SzpiroFieldSharpWith (fun d m => 7 * AbcStatement.tower (100 * (d+1)) (d+(36*m+40)) + 72) :=
  (field_szpiro_of_abc _ (abc_compat _ h)).1

end SzpiroKO
