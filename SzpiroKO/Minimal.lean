module
public import SzpiroKO.Archive

@[expose] public section
namespace SzpiroKO
open WeierstrassCurve Corollaries

def short {R : Type} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0,0,0,A,B⟩

def reduced (W : WeierstrassCurve ℤ) := short (-27 * W.c₄) (-54 * W.c₆)

def shorten (W : WeierstrassCurve ℚ) : VariableChange ℚ :=
  ⟨(Units.mk0 6 (by norm_num))⁻¹, -W.b₂/12, -W.a₁/2, (W.b₂*W.a₁/12 - W.a₃)/2⟩

theorem short_eq (W : WeierstrassCurve ℤ) :
    (reduced W).baseChange ℚ = shorten (W.baseChange ℚ) • W.baseChange ℚ := by
  ext <;> simp [reduced, short, shorten, variableChange_def, baseChange, c₄,c₆,b₂,b₄,b₆] <;> ring

theorem red_disc (W : WeierstrassCurve ℤ) : (reduced W).Δ = 6^12 * W.Δ := by
  apply Int.cast_injective (α := ℚ)
  have h :=
    (congrArg WeierstrassCurve.Δ (short_eq W)).trans (variableChange_Δ _ _)
  norm_num [baseChange,shorten] at h ⊢
  exact h

theorem no_scale {W V : WeierstrassCurve ℤ} {d e : ℤ}
    (hW : IsGloballyMinimal W) (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℚ) (hc : V.baseChange ℚ = C • W.baseChange ℚ)
    (he : V.Δ = e^12 * W.Δ) (he0 : 0 < e) (hd : e < d)
    (h1 : d ∣ V.a₁) (h2 : d^2 ∣ V.a₂) (h3 : d^3 ∣ V.a₃)
    (h4 : d^4 ∣ V.a₄) (h6 : d^6 ∣ V.a₆) : False := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc'⟩ := h3
  obtain ⟨f,hf⟩ := h4
  obtain ⟨g,hg⟩ := h6
  let U : WeierstrassCurve ℤ := ⟨a,b,c,f,g⟩
  have hd' : 0 < d := by omega
  have dn : (d:ℚ) ≠ 0 := by positivity
  let D : VariableChange ℚ := ⟨Units.mk0 d dn,0,0,0⟩
  have hu : U.baseChange ℚ = D • V.baseChange ℚ := by
    ext <;> simp [U,D,variableChange_def,baseChange,ha,hb,hc',hf,hg] <;> field_simp
  have hu' : d^12 * U.Δ = V.Δ := by
    apply Int.cast_injective (α := ℚ)
    have h := congrArg WeierstrassCurve.Δ hu
    rw [variableChange_Δ] at h
    simp [baseChange,D] at h
    push_cast
    rw [h]
    field_simp
  have hw := hW (D*C) U (by rw [mul_smul,← hc,hu])
  have hh := congrArg abs (hu'.trans he)
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hd',abs_of_pos he0] at hh
  exact (ne_of_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
    (pow_lt_pow_left₀ hd he0.le (by decide : 12 ≠ 0)) hw (by positivity) ((abs_pos.mpr hΔ).trans_le hw))) hh

theorem avoid_small {W : WeierstrassCurve ℤ} (hW : IsGloballyMinimal W) (hΔ : W.Δ ≠ 0)
    {p : ℕ} (hp : 2 ≤ p) (ha : (p:ℤ)^12 ∣ W.c₄) (hb : (p:ℤ)^18 ∣ W.c₆) : False := by
  have h : (6:ℤ) < (p:ℤ)^3 := by
    have h' : (2:ℤ)^3 ≤ (p:ℤ)^3 := by gcongr; omega
    omega
  refine no_scale hW hΔ _ (short_eq W) (red_disc W) (by decide) h (dvd_zero _) (dvd_zero _)
    (dvd_zero _) ?_ ?_
  · rw [← pow_mul]; exact dvd_mul_of_dvd_right ha _
  · rw [← pow_mul]; exact dvd_mul_of_dvd_right hb _

private theorem translate {d m : ℤ} (h : IsCoprime d m) (x : ℤ) :
    ∃ y, d ∣ x + m*y := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨-v*x,u*x,by linear_combination -x*h⟩

theorem cop6 {p : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) : IsCoprime (p:ℤ) 6 := by
  have nh : ¬ p ∣ 6 := by
    rw [show (6:ℕ) = 2*3 by decide, hp.dvd_mul]
    exact fun h => h.elim (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  exact_mod_cast (hp.coprime_iff_not_dvd.mpr nh).isCoprime

theorem avoid_large {W : WeierstrassCurve ℤ} (hW : IsGloballyMinimal W) (hΔ : W.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    (ha : (p:ℤ)^4 ∣ W.c₄) (hb : (p:ℤ)^6 ∣ W.c₆) : False := by
  let d : ℤ := p
  have h : IsCoprime (d^6) 6 := (cop6 hp hp').pow_left
  have h2 := h.of_isCoprime_of_dvd_right (show (2:ℤ) ∣ 6 by decide)
  have h3 := h.of_isCoprime_of_dvd_right (show (3:ℤ) ∣ 6 by decide)
  obtain ⟨s,hs⟩ := translate h2 W.a₁
  obtain ⟨r,hr⟩ := translate h3 (W.a₂ - s * W.a₁ - s^2)
  obtain ⟨t,ht⟩ := translate h2 (W.a₃ + r * W.a₁)
  let C : VariableChange ℤ := ⟨1,r,s,t⟩
  let V := C • W
  have a : d^6 ∣ V.a₁ := by simpa [V,C,variableChange_def] using hs
  have b : d^6 ∣ V.a₂ := by
    simpa [V,C,variableChange_def,sub_add_eq_add_sub] using hr
  have c : d^6 ∣ V.a₃ := by simpa [V,C,variableChange_def] using ht
  have i : d^6 ∣ V.b₂ := dvd_add (dvd_pow a (by decide)) (dvd_mul_of_dvd_right b _)
  have j : d^4 ∣ V.c₄ := by simpa [V,variableChange_c₄,C] using ha
  have k : d^6 ∣ V.c₆ := by simpa [V,variableChange_c₆,C] using hb
  have l : d^4 ∣ 48 * V.a₄ := by
    rw [show 48*V.a₄ = V.b₂^2 - 24*(V.a₁*V.a₃) - V.c₄ by unfold c₄ b₄; ring]
    exact dvd_sub ((pow_dvd_pow d (by decide : 4 ≤ 6)).trans (dvd_sub
      (dvd_pow i (by decide)) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left a _) _))) j
  have m : d^6 ∣ 864 * V.a₆ := by
    rw [show 864*V.a₆ = -V.b₂^3 + 36*V.b₂*V.b₄ - 216*V.a₃^2 - V.c₆ by unfold c₆ b₆; ring]
    exact dvd_sub (dvd_sub (dvd_add (dvd_neg.mpr (dvd_pow i (by decide)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right i _) _))
      (dvd_mul_of_dvd_right (dvd_pow c (by decide)) _)) k
  have H : IsCoprime (d^6) (6^5) := h.pow_right
  exact no_scale hW hΔ (C.map (algebraMap ℤ ℚ)) (V := V) (e := 1)
    (map_variableChange W C _).symm (by simp [V,variableChange_Δ,C]) (by decide)
    (show 1 < d by unfold d;omega)
    (dvd_trans (dvd_pow_self d (by decide : 6 ≠ 0)) a)
    ((pow_dvd_pow d (by decide : 2 ≤ 6)).trans b)
    ((pow_dvd_pow d (by decide : 3 ≤ 6)).trans c)
    (((H.of_isCoprime_of_dvd_left (pow_dvd_pow d (by decide : 4 ≤ 6))).of_isCoprime_of_dvd_right
      (by decide : (48:ℤ) ∣ 6^5)).dvd_of_dvd_mul_left l)
    ((H.of_isCoprime_of_dvd_right (by decide : (864:ℤ) ∣ 6^5)).dvd_of_dvd_mul_left m)

end SzpiroKO
