module
public import SzpiroKO.Star

@[expose] public section
noncomputable section
namespace SzpiroKO
open WeierstrassCurve Corollaries.ConductorCount
variable {p : ℕ} [hp : Fact p.Prime] {A B : ℤ_[p]}

theorem mult_tate {V : WeierstrassCurve ℤ_[p]} (hn : V.Δ ≠ 0)
    (h : ¬ (p:ℤ_[p]) ∣ V.c₄) : IsTateForm V (.typeI V.Δ.valuation) :=
  ⟨(ord_iff hn _).mpr le_rfl, by rw [ord_iff hn]; omega, Or.inr h⟩

theorem short_tate (h : 5 ≤ p) (hn : (short A B).Δ ≠ 0)
    (hm : (p:ℤ_[p])^4 ∣ A → (p:ℤ_[p])^6 ∣ B → False) :
    ∃ (C : VariableChange ℤ_[p]) (κ : KodairaSymbol), IsTateForm (C • short A B) κ := by
  by_cases hd : (p:ℤ_[p]) ∣ (short A B).Δ
  swap
  · refine ⟨1,.typeI 0,?_⟩
    rw [one_smul]
    exact ⟨by simp,by simpa,Or.inl rfl⟩
  by_cases ha : (p:ℤ_[p]) ∣ A
  swap
  · refine ⟨1,.typeI (short A B).Δ.valuation,?_⟩
    rw [one_smul]
    apply mult_tate hn
    have u : IsUnit (48:ℤ_[p]) := by convert ((u4 h).pow 2).mul (u3 h) using 1; norm_num
    rw [show (short A B).c₄ = -(48*A) by simp [short,c₄,b₂,b₄]; ring, dvd_neg,u.dvd_mul_left]
    exact ha
  have hb : (p:ℤ_[p]) ∣ B := by
    rw [show (short A B).Δ = 16*(-4*A^3-27*B^2) by simp [short,Δ,b₂,b₄,b₆,b₈]; ring,
      show (16:ℤ_[p]) = 4^2 by norm_num, ((u4 h).pow 2).dvd_mul_left] at hd
    exact (cubic_zero h hd).mp ha
  have cusp : HasCuspAtOrigin (short A B) := ⟨dvd_zero _,ha,hb,by simp [short,b₂]⟩
  by_cases b2 : (p:ℤ_[p])^2 ∣ B
  swap
  · exact ⟨1,.typeII,by rw [one_smul]; exact ⟨cusp,b2⟩⟩
  by_cases a2 : (p:ℤ_[p])^2 ∣ A
  swap
  · refine ⟨1,.typeIII,?_⟩
    rw [one_smul]
    refine ⟨cusp,b2,?_⟩
    have an : A ≠ 0 := fun e => a2 (e ▸ dvd_zero _)
    rw [show (short A B).b₈ = -(A^2) by simp [short,b₈],dvd_neg,ord_iff (pow_ne_zero _ an),
      PadicInt.valuation_pow]
    rw [ord_iff an] at a2
    omega
  have b6 : (short A B).b₆ = 4*B := by simp [short,b₆]
  by_cases b3 : (p:ℤ_[p])^3 ∣ B
  swap
  · refine ⟨1,.typeIV,?_⟩
    rw [one_smul]
    refine ⟨cusp,b2,?_,by rw [b6,(u4 h).dvd_mul_left];exact b3⟩
    rw [show (short A B).b₈ = -(A^2) by simp [short,b₈],dvd_neg]
    exact lower (power a2 2) (by decide)
  by_cases hs : (p:ℤ_[p])^7 ∣ cubicDisc (short A B)
  swap
  · refine ⟨1,.typeIStar 0,?_⟩
    rw [one_smul]
    exact ⟨⟨dvd_zero _,dvd_zero _,dvd_zero _,a2,b3⟩,hs⟩
  have hx : ((p:ℤ_[p])^3 ∣ A ↔ (p:ℤ_[p])^4 ∣ B) ∧
      (¬ (p:ℤ_[p])^3 ∣ A → ∃ (C : VariableChange ℤ_[p]) (n : ℕ),
      IsTateForm (C • short A B) (.typeIStar n)) := by
    obtain ⟨a,rfl⟩ := a2
    obtain ⟨b,rfl⟩ := b3
    rw [show cubicDisc (short ((p:ℤ_[p])^2*a) ((p:ℤ_[p])^3*b)) =
      (p:ℤ_[p])^6*(-4*a^3-27*b^2) by simp [short,cubicDisc]; ring,
      show 7 = 1+6 from rfl,cancel_p,pow_one] at hs
    simp only [show 3 = 1+2 from rfl,show 4 = 1+(1+2) from rfl,cancel_p,pow_one]
    exact ⟨cubic_zero h hs,fun hu => to_star h hs hu hn⟩
  by_cases a3 : (p:ℤ_[p])^3 ∣ A
  swap
  · obtain ⟨C,n,ht⟩ := hx.2 a3
    exact ⟨C,_,ht⟩
  have b4 := hx.1.mp a3
  by_cases b5 : (p:ℤ_[p])^5 ∣ B
  swap
  · refine ⟨1,.typeIVStar,?_⟩
    rw [one_smul]
    exact ⟨⟨dvd_zero _,dvd_zero _,dvd_zero _,a3,b4⟩,by rw [b6,(u4 h).dvd_mul_left]; exact b5⟩
  by_cases a4 : (p:ℤ_[p])^4 ∣ A
  · refine ⟨1,.typeIIStar,?_⟩
    rw [one_smul]
    exact ⟨⟨dvd_zero _,dvd_zero _,dvd_zero _,a4,b5⟩,hm a4⟩
  · refine ⟨1,.typeIIIStar,?_⟩
    rw [one_smul]
    exact ⟨⟨dvd_zero _,dvd_zero _,dvd_zero _,a3,b5⟩,a4⟩
end SzpiroKO
