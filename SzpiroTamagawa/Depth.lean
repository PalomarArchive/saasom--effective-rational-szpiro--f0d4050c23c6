module
public import SzpiroTamagawa.Chords

@[expose] public section
noncomputable section
namespace SzpiroTamagawa.Bad
open WeierstrassCurve SzpiroKO
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve ℤ_[p]}

def atPoint (P : Bad V) (s : ℤ_[p]) : WeierstrassCurve ℤ_[p] :=
  (⟨1,P.x,s,P.y⟩ : VariableChange ℤ_[p]) • V

theorem coeffs (P : Bad V) (s : ℤ_[p]) :
    (P.atPoint s).a₁ = V.a₁+2*s ∧ (P.atPoint s).a₂ = P.b - s*V.a₁ - s^2 ∧
    (P.atPoint s).a₃ = P.dy ∧ (P.atPoint s).a₄ = P.dx - s*P.dy ∧
    (P.atPoint s).a₆ = 0 ∧ (P.atPoint s).Δ = V.Δ := by
  refine ⟨?_,?_,?_,?_,?_,by simp [atPoint,variableChange_Δ]⟩
  all_goals simp [atPoint,variableChange_def,b,dx,dy]
  all_goals first | ring1 | linear_combination -P.eqn

def Deep (P : Bad V) (k : ℕ) :=
  (p:ℤ_[p])^k ∣ P.dy ∧ (p:ℤ_[p])^k ∣ P.dx

private theorem disc (P : Bad V) {k : ℕ} (hk : 1 ≤ k) (h : P.Deep k)
    (i : ℕ) (hi : i ≤ 1) (hs : i = 1 → P.cl + P.cl ≠ 0) :
    (p:ℤ_[p])^(k*2+i) ∣ V.Δ := by
  obtain ⟨s,hs⟩ : ∃ s : ℤ_[p], i = 1 → P.root s ∧ P.dx = s*P.dy := by
    by_cases e : i = 1
    · obtain ⟨s,hr,_,ht⟩ := P.chord P (hs e)
      exact ⟨s,fun _ => ⟨hr,by simpa using ht⟩⟩
    exact ⟨0,fun hi => (e hi).elim⟩
  let U := P.atPoint s
  obtain ⟨_,h2,h3,h4,h6,hd⟩ := P.coeffs s
  have h3' : (p:ℤ_[p])^k ∣ U.a₃ := h3.symm ▸ h.1
  have h4' : (p:ℤ_[p])^k ∣ U.a₄ := by
    rw [show U.a₄ = _ from h4]
    exact dvd_sub h.2 (dvd_mul_of_dvd_right h.1 _)
  have b4 : (p:ℤ_[p])^k ∣ U.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h4' _) (dvd_mul_of_dvd_right h3' _)
  have b6 : (p:ℤ_[p])^(k*2) ∣ U.b₆ := by
    rw [b₆,show U.a₆ = 0 from h6,mul_zero,add_zero]
    exact power h3' _
  have b8 : (p:ℤ_[p])^(k*2+i) ∣ U.b₈ := by
    simp only [b₈,show U.a₆ = 0 from h6,mul_zero,add_zero,zero_sub]
    by_cases e : i = 1
    · have hz : U.a₄ = 0 := h4.trans (sub_eq_zero.mpr (hs e).2)
      have ha : (p:ℤ_[p]) ∣ U.a₂ := by
        rw [show U.a₂ = -(s^2+V.a₁*s-P.b) by change (P.atPoint s).a₂ = _; rw [h2]; ring]
        exact dvd_neg.mpr (hs e).1
      rw [hz,e,mul_zero,neg_zero,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero]
      rw [mul_comm U.a₂]; exact times (power h3' 2) (first ha)
    exact dvd_sub (dvd_add (dvd_neg.mpr (lower
      (times (dvd_mul_of_dvd_right h3' _) h4') (by omega)))
      (dvd_mul_of_dvd_right (lower (power h3' 2) (by omega)) _))
      (lower (power h4' 2) (by omega))
  rw [← hd]
  exact disc_from_b (a:=0) (by simp) b4 b6 b8 (by omega) (by omega) (by omega) (by omega)

structure Level (P : Bad V) (k : ℕ) : Prop where
  pos : 1 ≤ k
  low : P.Deep k
  high : ¬ P.Deep (k+1)

def Order (V : WeierstrassCurve ℤ_[p]) (e : ℕ) :=
  ∀ n, (p:ℤ_[p])^n ∣ V.Δ → n ≤ e

theorem level (P : Bad V) {e : ℕ} (he : Order V e) :
    ∃ k, P.Level k ∧ 2*k ≤ e ∧ (P.cl + P.cl ≠ 0 → 2*k < e) := by
  have h : ∃ n, ¬ P.Deep (n+1) := by
    refine ⟨e,fun h => ?_⟩
    have := he _ (P.disc (by omega) h 0 (by decide) (by simp))
    omega
  let k := Nat.find h
  have low : P.Deep k := by
    by_cases hk : k = 0
    · simp [Deep,hk]
    have hn := not_not.mp (Nat.find_min h (show k-1 < k by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hn
  have high : ¬ P.Deep (k+1) := Nat.find_spec h
  have pos : 1 ≤ k := by
    by_contra! hn
    rw [show k = 0 by omega] at high
    exact high ⟨first P.hy,first P.hx⟩
  refine ⟨k,⟨pos,low,high⟩,?_,fun hc => ?_⟩
  · have := he _ (P.disc pos low 0 (by decide) (by simp))
    omega
  · have := he _ (P.disc pos low 1 le_rfl (fun _ => hc))
    omega



def cusp (P : Bad V) := (p:ℤ_[p]) ∣ V.a₁^2 + 4*P.b

theorem root_sq (P : Bad V) {t : ℤ_[p]} (ht : P.root t) :
    (p:ℤ_[p]) ∣ (V.a₁ + 2*t)^2 - (V.a₁^2 + 4*P.b) := by
  rw [show (V.a₁ + 2*t)^2 - (V.a₁^2 + 4*P.b) = 4*(t^2 + V.a₁*t - P.b) by ring]
  exact dvd_mul_of_dvd_right ht _

private theorem not_deeper {P Q : Bad V} {k : ℕ} (hl : P.Level k)
    (hne : P.cl ≠ Q.cl) (h : (p:ℤ_[p])^k ∣ Q.x-P.x) :
    ¬ (p:ℤ_[p])^(k+1) ∣ P.dy := by
  intro h'
  apply hl.high
  obtain ⟨t,hr,_,he⟩ := P.diffChord Q hne
  refine ⟨h',?_⟩
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right h' _) (by
    rw [Nat.add_comm]
    exact times (first (dvd_sub hr (P.close Q))) h)

/-- At a node the two slopes either coincide or are opposite tangent roots.
Exactly one of the two vertical partials gains a factor p. -/
theorem separate {P Q : Bad V} {k : ℕ} (hn : ¬ P.cusp)
    (hp : P.Level k) (hq : Q.Level k) (hne : P.cl ≠ Q.cl) (hs : P.cl + Q.cl ≠ 0) :
    False := by
  obtain ⟨t,ht,h1,_⟩ := P.diffChord Q hne
  obtain ⟨u,hu,h2,_⟩ := P.chord Q hs
  have e : P.dy = -(t+u+V.a₁)*(Q.x-P.x) := by
    unfold dy
    linear_combination -h1 - h2
  have f : Q.dy = (u-t)*(Q.x-P.x) := by
    unfold dy
    linear_combination -h1 + h2
  have n : ¬ (p:ℤ_[p]) ∣ V.a₁+2*t := by
    intro h
    have ha := dvd_sub (dvd_pow h (by decide : 2 ≠ 0)) (P.root_sq ht)
    rw [sub_sub_cancel] at ha
    exact hn ha
  have a : (p:ℤ_[p]) ∣ (t+u+V.a₁)*(u-t) := by
    rw [show (t+u+V.a₁)*(u-t) = (u^2+V.a₁*u-P.b)-(t^2+V.a₁*t-P.b) by ring]
    exact dvd_sub hu ht
  have b : ¬ ((p:ℤ_[p]) ∣ t+u+V.a₁ ∧ (p:ℤ_[p]) ∣ u-t) := by
    rintro ⟨h,i⟩
    apply n
    rw [show V.a₁+2*t = (t+u+V.a₁)-(u-t) by ring]
    exact dvd_sub h i
  have dp := hp.low.1
  have dq := hq.low.1
  rw [e,neg_mul,dvd_neg] at dp
  rw [f] at dq
  rcases PadicInt.prime_p.dvd_or_dvd a with h|h
  · rw [(unit_iff.mpr (fun i => b ⟨h,i⟩)).dvd_mul_left] at dq
    apply not_deeper hp hne dq
    rw [e,Nat.add_comm]
    exact times (first (dvd_neg.mpr h)) dq
  · rw [(unit_iff.mpr (fun i => b ⟨i,h⟩)).dvd_mul_left] at dp
    apply not_deeper hq (Ne.symm hne) (by rwa [← neg_sub Q.x,dvd_neg])
    rw [f,Nat.add_comm]
    exact times (first h) dp

end SzpiroTamagawa.Bad
