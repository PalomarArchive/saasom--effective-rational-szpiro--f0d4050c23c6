module
public import SzpiroKO.Content
public import SzpiroKO.Granville

@[expose] public section
noncomputable section
namespace SzpiroKO
open Real Corollaries Corollaries.ConductorCount EffectiveGranville

def M (W : WeierstrassCurve ℤ) : ℝ :=
  ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ)

variable {W : WeierstrassCurve ℤ}

theorem triple (W : WeierstrassCurve ℤ) :
    M W = ((max (max |W.c₄^3| |W.c₆^2|) |W.c₄^3 - W.c₆^2| : ℤ) : ℝ) := by
  rw [← W.c_relation,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg W.c₆),abs_of_pos (by decide : (0:ℤ)<1728)]
  rfl

theorem M_pos (hd : W.Δ ≠ 0) : 0 < M W := by
  unfold M
  exact Int.cast_pos.mpr (lt_max_of_lt_right (mul_pos (by decide) (abs_pos.mpr hd)))

theorem M_bounds (W : WeierstrassCurve ℤ) :
    (W.c₄.natAbs:ℝ)^3 ≤ M W ∧ (W.c₆.natAbs:ℝ)^2 ≤ M W ∧ (W.Δ.natAbs:ℝ) ≤ M W := by
  unfold M
  have v (x : ℤ) : (x.natAbs:ℝ) = ((|x|:ℤ):ℝ) := by simp
  rw [v,v,v,← Int.cast_pow,← Int.cast_pow,sq_abs]
  exact ⟨Int.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _)),
    Int.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)),
    Int.cast_le.mpr ((le_mul_of_one_le_left (abs_nonneg _) (by decide : (1:ℤ) ≤ 1728)).trans
      (le_max_right _ _))⟩

theorem content_log (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W)
    {g m : ℕ} (hg : 0 < g) (ha : g ∣ W.c₄.natAbs^3) (hb : g ∣ W.c₆.natAbs^2)
    (ha0 : W.c₄.natAbs ≠ 0) (hb0 : W.c₆.natAbs ≠ 0)
    (hm : m ∣ (W.c₄^3 * W.c₆^2 * (1728 * W.Δ)).natAbs) :
    log g + log (rad m) ≤ 180 + log (N W) + 5/6 * log (M W) := by
  have hn : 0 < N W := conductor_pos hd
  have hr := Ridout.rad_pos m
  have l : (g:ℝ) * rad m ≤ 6^36 * (N W:ℝ) * W.c₄.natAbs * W.c₆.natAbs := by
    exact_mod_cast content_rad hd hw hg.ne' ha hb ha0 hb0 hm
  have t := log_le_log (by positivity) l
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at t
  have a := log_le_log (by positivity) (M_bounds W).1
  have b := log_le_log (by positivity) (M_bounds W).2.1
  rw [log_pow] at a b
  norm_num only [Nat.cast_ofNat] at a b t
  linarith only [a,b,t,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem triple_log {x y a q : ℤ} {g : ℕ} (hg : 0 < g)
    (ha : x = a * g) (hb : y = q * g) (hx : x ≠ 0) :
    log (((max (max |x| |y|) |x-y| : ℤ) : ℝ)) ≤ 1 + log g + H a q := by
  let z := max |a| |q|
  have az : a ≠ 0 := fun h => hx (by rw [ha,h,zero_mul])
  have zp : 0 < z := lt_max_of_lt_left (abs_pos.mpr az)
  have le : max (max |x| |y|) |x-y| ≤ 2 * g * z := by
    have t : max |x| |y| = (g:ℤ) * z := by
      rw [ha,hb,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (g:ℤ)),← max_mul_of_nonneg _ _
        (by positivity),mul_comm]
    have h : |x-y| ≤ |x|+|y| := abs_sub _ _
    have v := le_max_left |x| |y|
    have w := le_max_right |x| |y|
    apply max_le <;> linarith [abs_nonneg x]
  have e := log_le_log (Int.cast_pos.mpr (lt_max_of_lt_left (lt_max_of_lt_left (abs_pos.mpr hx))))
    (Int.cast_le (R:=ℝ) |>.mpr le)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,log_mul (by positivity)
    (by positivity),log_mul (by positivity) (by positivity)] at e
  have eq : H a q = log (z:ℝ) := by simp [H,z]
  rw [eq]
  linarith only [e,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_key (n : ℕ) (hd : W.Δ ≠ 0) (hw : IsGloballyMinimal W) :
    (1-5*eps n)/6 * log (M W) ≤ log (K_EV n) + (1+eps n)*log (N W) := by
  have hn : 0 < N W := conductor_pos hd
  have lN : 0 ≤ log (N W) := log_nonneg (by exact_mod_cast hn)
  have gp : 0 < Int.gcd (W.c₄^3) (W.c₆^2) := by
    rw [Int.gcd_eq_natAbs]
    by_cases a : W.c₄ = 0
    · have b : W.c₆ ≠ 0 := by
        intro b
        have := W.c_relation
        rw [a,b] at this
        exact hd (by linarith)
      simp [a,Int.natAbs_pos.mpr b]
    exact Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr (pow_ne_zero _ a)))
  let g := Int.gcd (W.c₄^3) (W.c₆^2)
  have hg : 0 < g := gp
  have ha : g ∣ W.c₄.natAbs^3 := by rw [← Int.natAbs_pow,← Int.natCast_dvd];exact Int.gcd_dvd_left _ _
  have hb : g ∣ W.c₆.natAbs^2 := by rw [← Int.natAbs_pow,← Int.natCast_dvd];exact Int.gcd_dvd_right _ _
  have lg : 0 ≤ log g := log_nonneg (by exact_mod_cast hg)
  have b := eps_bounds n
  have hk := K_log n
  have t : 0 ≤ granvilleCutoff 3 (n+7) := (exp_pos _).le
  by_cases zero : W.c₄ = 0 ∨ W.c₆ = 0
  · have e : M W = (g:ℝ) := by
      rw [triple]
      rcases zero with h|h <;> simp [g,h,Int.gcd_eq_natAbs,abs_nonneg,sq_nonneg]
    have l : (g:ℝ) ≤ (6:ℝ)^36 * (N W:ℝ)^5 := by exact_mod_cast whole_content hd hw hg.ne' ha hb
    have v := log_le_log (by positivity) l
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at v
    norm_num only [Nat.cast_ofNat] at v
    rw [e]
    linarith only [hk,t,v,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6),
      mul_nonneg b.1.le lg,mul_nonneg b.1.le lN,lN]
  push Not at zero
  obtain ⟨a,q,hc,ea,eq⟩ := Int.exists_gcd_one gp
  change W.c₄^3 = a*g at ea
  change W.c₆^2 = q*g at eq
  have d : 1728*W.Δ = (a-q)*g := by rw [W.c_relation,ea,eq,sub_mul]
  have hm : (a*q*(a-q)).natAbs ∣ (W.c₄^3*W.c₆^2*(1728*W.Δ)).natAbs := by
    rw [Int.natAbs_dvd_natAbs,ea,eq,d]
    exact ⟨(g:ℤ)^3,by unfold g;ring⟩
  have hv : a*q*(a-q) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (left_ne_zero_of_mul (ea ▸ pow_ne_zero 3 zero.1))
        (left_ne_zero_of_mul (eq ▸ pow_ne_zero 2 zero.2))
    exact left_ne_zero_of_mul (d ▸ mul_ne_zero (by decide : (1728:ℤ) ≠ 0) hd)
  have l := content_log hd hw hg ha hb (Int.natAbs_ne_zero.mpr zero.1) (Int.natAbs_ne_zero.mpr zero.2) hm
  have r := primitive_bound n a q (Int.isCoprime_iff_gcd_eq_one.mpr hc) hv
  have v := triple_log hg ea eq (pow_ne_zero 3 zero.1)
  rw [← triple] at v
  linarith only [hk,b.2,v,r,mul_nonneg b.1.le lg,
    mul_le_mul_of_nonneg_left l (by linarith [b.1] : 0 ≤ 1+eps n)]


theorem size_pos (n : ℕ) (hd : W.Δ ≠ 0) :
    0 < sizeRoot (eps n) (K_EV n) (N W) := by
  have hn : 0 < N W := conductor_pos hd
  have hk := K_pos n
  unfold sizeRoot
  positivity

theorem effective_rational_szpiro (n : ℕ) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (B : ℝ)
    (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (K_EV n) (conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := by
  change B = sizeRoot (eps n) (K_EV n) (N W) at hB
  subst B
  change M W ≤ _
  rw [← log_le_log_iff (M_pos hΔ) (pow_pos (size_pos n hΔ) _),log_pow]
  have hn : 0 < N W := conductor_pos hΔ
  have hk := K_pos n
  have he := eps_bounds n
  have h : 0 < 2*(1-5*eps n) := by linarith [he.2]
  have a := log_key n hΔ hW
  have v : log (N W) ≤ log (36*(N W:ℝ)) :=
    log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num))
  unfold sizeRoot
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),log_mul hk.ne'
    (by positivity),log_rpow (by positivity)]
  norm_num only [Nat.cast_ofNat]
  have x : log (M W) ≤ 12*(1/(2*(1-5*eps n))*(log (K_EV n)+(1+eps n)*log (36*(N W:ℝ)))) := by
    rw [one_div,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ h]
    linarith only [a,mul_le_mul_of_nonneg_left v (by linarith [he.1] : 0 ≤ 1+eps n)]
  linarith only [x,log_nonneg (by norm_num : (1:ℝ) ≤ 6)]
end SzpiroKO
