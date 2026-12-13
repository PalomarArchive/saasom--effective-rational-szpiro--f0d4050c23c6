module
public import SzpiroKO.FieldModel

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries NumberField Height IsDedekindDomain Real Module WeierstrassCurve

theorem orders_at_hit (a b d c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (zero : c = 0 → d = 0) (one : c = 1 → a = 0)
    (minim : a < 4 ∨ b < 6)
    (eq1 : min (3*a) d ≤ 2*b) (eq2 : min (2*b) d ≤ 3*a)
    (hit : 3*a ≠ d ∨ 2*b ≠ d) :
    d - max 0 (d-3*a) + 6 ≤ 6*c + 2*max 0 (3*a-d) + 3*max 0 (2*b-d) := by
  by_cases h0 : c = 0
  · have := zero h0;omega
  by_cases h1 : c = 1
  · have := one h1;omega
  by_cases h : d - max 0 (d-3*a) ≤ 6
  · omega
  by_cases t : 3*a ≤ d
  · by_cases i : a = 3 <;> by_cases j : b = 4 <;> omega
  · omega

variable {F : Type} [Field F] [NumberField F] (v : Place F)

theorem pole_spec (x : F) : v.valuation F x ≤ WithZero.exp (part v x⁻¹) := by
  by_cases h : x = 0
  · rw [h,map_zero];exact WithZero.exp_pos.le
  unfold part ord
  rw [map_inv₀,WithZero.log_inv,neg_neg]
  conv_lhs => rw [← WithZero.exp_log (by simpa [Valuation.zero_iff] using h : v.valuation F x ≠ 0)]
  exact WithZero.exp_le_exp.mpr (le_max_right _ _)

theorem pow_small {x : F} {k n : ℕ} (hn : 0 < n) {r : ℤ}
    (hx : v.valuation F x ^ n ≤ WithZero.exp r)
    (hr : r < -((k:ℤ)-1)*n) : v.valuation F x ≤ WithZero.exp (-(k:ℤ)) := by
  by_cases h : x = 0
  · rw [h,map_zero];exact WithZero.exp_pos.le
  rw [ord_spec v h,← WithZero.exp_nsmul,WithZero.exp_le_exp,nsmul_eq_mul] at hx
  rw [ord_spec v h,WithZero.exp_le_exp]
  by_contra! hu
  exact (hx.trans_lt hr).not_ge (by rw [mul_comm];gcongr;omega)

theorem loss_bound (W V : WeierstrassCurve F) (hv : IsModelAt v W V)
    (hd : v.valuation F V.Δ = WithZero.exp (-(minDiscOrd v W:ℤ))) :
    (minDiscOrd v W:ℤ) - part v (jInv W)⁻¹ ≤ 10 + 12 * part v 6 := by
  obtain ⟨C,rfl⟩ := hv.1
  let r := part v (jInv W)⁻¹ - minDiscOrd v W
  have a : v.valuation F (C • W).c₄ ^ 3 ≤ WithZero.exp r := by
    have t := pole_spec v (jInv W)
    conv_lhs at t => rw [← jInv_variableChange W C,jInv]
    rw [map_div₀,map_pow,hd,div_le_iff₀ WithZero.exp_pos] at t
    unfold r
    rwa [sub_eq_add_neg,WithZero.exp_add]
  have b : v.valuation F (C • W).c₆ ^ 2 ≤ WithZero.exp r := by
    rw [← map_pow,show (C • W).c₆^2 = (C • W).c₄^3 - 1728*(C • W).Δ by
      linear_combination (C • W).c_relation]
    apply Valuation.map_sub_le
    · rwa [map_pow]
    rw [map_mul,hd]
    refine (mul_le_of_le_one_left' (valuation_natCast_le_one v 1728)).trans (WithZero.exp_le_exp.mpr ?_)
    unfold r part;omega
  have e : 0 ≤ ord v 6 := ord_nn v (valuation_natCast_le_one v 6)
  by_contra! h
  have x := pow_small v (k:=4*((ord v 6).toNat+1)) (by decide) a (by unfold r; unfold part at *;omega)
  have y := pow_small v (k:=6*((ord v 6).toNat+1)) (by decide) b (by unfold r; unfold part at *;omega)
  apply limited v W _ hv hd
  push_cast at x y
  rw [Int.toNat_of_nonneg e] at x y
  exact ⟨x,y⟩

theorem ord_div_pow {a d : F} (ha : a ≠ 0) (hd : d ≠ 0) (n : ℕ) :
    ord v (a^n/d) = n*ord v a - ord v d := by
  unfold ord
  rw [map_div₀,map_pow,WithZero.log_div (by simpa [Valuation.zero_iff] using pow_ne_zero n ha)
    (by simpa [Valuation.zero_iff] using hd),WithZero.log_pow,nsmul_eq_mul]
  ring

theorem ord_inv (x : F) : ord v x⁻¹ = -ord v x := by
  simp [ord,map_inv₀,WithZero.log_inv]

theorem ord_sub_bound {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (he : x-y = 1) :
    min (ord v x) 0 ≤ ord v y ∧ min (ord v y) 0 ≤ ord v x := by
  have m := (v.valuation F).map_sub x 1
  have n := (v.valuation F).map_add y 1
  rw [show x-1 = y by linear_combination he,ord_spec v hx,ord_spec v hy,
    map_one,← WithZero.exp_zero,le_max_iff,WithZero.exp_le_exp,WithZero.exp_le_exp] at m
  rw [show y+1 = x by linear_combination -he,ord_spec v hx,ord_spec v hy,
    map_one,← WithZero.exp_zero,le_max_iff,WithZero.exp_le_exp,WithZero.exp_le_exp] at n
  omega

theorem local_field (W : WeierstrassCurve F) (hne : W.Δ ≠ 0) :
    part v (jInv W)⁻¹ ≤ minDiscOrd v W ∧
    (minDiscOrd v W:ℤ) + 6 * hit v (jInv W/1728) ≤
      part v (jInv W)⁻¹ + 6 * condExp v W + 16 * part v 6 +
      2 * part v (jInv W/1728) + 3 * part v (jInv W/1728-1) := by
  obtain ⟨V,hv,hnd,hm⟩ := best_model v W hne
  have hd := min_le_model v W hv
  obtain ⟨C,rfl⟩ := hv.1
  let V := C • W
  have dn : V.Δ ≠ 0 := by
    rw [show V = C • W by rfl,variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hne
  have de : ord v V.Δ = minDiscOrd v W := by
    change DivAt v V.Δ _ at hd
    change ¬ DivAt v V.Δ _ at hnd
    rw [DivAt,ord_spec v dn,WithZero.exp_le_exp] at hd hnd
    omega
  have dv := ord_spec v dn
  rw [de] at dv
  have lim := limited v W V hv dv
  have low := loss_bound v W V hv dv
  let R := (v.valuation F).valuationSubring
  have : IsIntegral R V := (integralAt_iff_isIntegral v V).mp hv.2
  have a : 0 ≤ ord v V.c₄ := ord_nn v (by
    rw [← integralModel_c₄_eq R V]
    exact (Valuation.mem_valuationSubring_iff _ _).mp ((integralModel R V).c₄).2)
  have b : 0 ≤ ord v V.c₆ := ord_nn v (by
    rw [← integralModel_c₆_eq R V]
    exact (Valuation.mem_valuationSubring_iff _ _).mp ((integralModel R V).c₆).2)
  have je : jInv W = V.c₄^3 / V.Δ := (jInv_variableChange W C).symm
  have pole (ha : V.c₄ ≠ 0) :
      part v (jInv W)⁻¹ = max 0 ((minDiscOrd v W : ℤ)-3*ord v V.c₄) := by
    rw [part,ord_inv,je,ord_div_pow v ha dn,de]
    push_cast;ring_nf
  constructor
  · by_cases ha : V.c₄ = 0
    · simp [je,ha,part,ord]
    rw [pole ha];omega
  have zz : (condExp v W : ℤ) = 0 → (minDiscOrd v W : ℤ) = 0 := by
    unfold condExp; split_ifs <;> omega
  have oo (h : (condExp v W : ℤ) = 1) : V.c₄ ≠ 0 ∧ ord v V.c₄ = 0 := by
    have t : ¬ DivAt v V.c₄ 1 := hm (by exact_mod_cast h)
    have u : V.c₄ ≠ 0 := by intro z; simp [z,DivAt] at t
    rw [DivAt,ord_spec v u,WithZero.exp_le_exp] at t
    exact ⟨u,by omega⟩
  have oz (h : (condExp v W : ℤ) = 1) : part v (jInv W)⁻¹ = minDiscOrd v W := by
    rw [pole (oo h).1,(oo h).2];omega
  let x := jInv W/1728
  have e : 0 ≤ ord v 6 := ord_nn v (valuation_natCast_le_one v 6)
  have cap : hit v x ≤ 1 := by unfold hit;split <;> omega
  change (minDiscOrd v W:ℤ) + 6 * hit v x ≤ _ + 3 * part v (x-1)
  by_cases special : hit v x = 0 ∨ 0 < ord v 6
  · have j := le_max_left 0 (ord v (jInv W)⁻¹)
    unfold part at *
    omega
  push Not at special
  have eh : ord v 6 = 0 := by omega
  have vh : v.valuation F (1728:F) = 1 :=
    valuation_1728_eq_one_of_six (by rw [ord_spec v (by norm_num : (6:F) ≠ 0),eh,neg_zero,WithZero.exp_zero])
  obtain ⟨hx,hy,ht⟩ : x ≠ 0 ∧ x ≠ 1 ∧ (v.valuation F x ≠ 1 ∨ v.valuation F (x-1) ≠ 1) := by
    have t := special.1
    unfold hit at t
    split at t
    · assumption
    · contradiction
  have hy' := sub_ne_zero.mpr hy
  have xe : x = V.c₄^3/(1728*V.Δ) := by unfold x;rw [je,div_div,mul_comm]
  have nd := mul_ne_zero (by norm_num : (1728:F) ≠ 0) dn
  have ye : x-1 = V.c₆^2/(1728*V.Δ) := by
    rw [xe,div_sub_one nd]
    congr 1;linear_combination -V.c_relation
  have an : V.c₄ ≠ 0 := by intro z;simp [xe,z] at hx
  have bn : V.c₆ ≠ 0 := by intro z;rw [ye,z] at hy';simp at hy'
  have ue : ord v (1728*V.Δ) = minDiscOrd v W := by
    rw [ord,map_mul,vh,one_mul];exact de
  have ax : ord v x = 3 * ord v V.c₄ - minDiscOrd v W := by
    rw [xe,ord_div_pow v an nd,ue];norm_num
  have by' : ord v (x-1) = 2 * ord v V.c₆ - minDiscOrd v W := by
    rw [ye,ord_div_pow v bn nd,ue];norm_num
  have nt : ord v x ≠ 0 ∨ ord v (x-1) ≠ 0 := by
    rw [ord_spec v hx,ord_spec v hy',← WithZero.exp_zero] at ht
    by_contra! hz
    simp [hz] at ht
  have sub := ord_sub_bound v hx hy' (by ring)
  rw [ord_spec v an,ord_spec v bn,WithZero.exp_le_exp,WithZero.exp_le_exp,eh] at lim
  have m := orders_at_hit (ord v V.c₄) (ord v V.c₆) (minDiscOrd v W) (condExp v W)
    a b (by omega) (by omega) zz (fun h => (oo h).2) (by omega) (by omega) (by omega) (by omega)
  rw [pole an]
  change _ ≤ _ + 2 * part v x + _
  have ep : 0 ≤ part v 6 := le_max_left _ _
  simp only [part,ax,by'] at ep ⊢
  linarith only [m,cap,ep]

end SzpiroKO
