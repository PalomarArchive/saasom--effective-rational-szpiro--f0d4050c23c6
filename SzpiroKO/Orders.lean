module
public import SzpiroKO.Archive

@[expose] public section
namespace SzpiroKO
open WeierstrassCurve Corollaries.ConductorCount
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℤ_[p]} {a b c : ℕ}

theorem ord_iff (hx : x ≠ 0) (n : ℕ) :
    (p:ℤ_[p])^n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton,PadicInt.mem_span_pow_iff_le_valuation _ hx]

theorem unit_iff : IsUnit x ↔ ¬ (p:ℤ_[p]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd,← PadicInt.not_isUnit_iff,not_not]

theorem unit_small (h : 5 ≤ p) (z : ℕ) (hz : 0 < z) (hz' : z ≤ 4) :
    IsUnit (z:ℤ_[p]) := by
  rw [unit_iff]
  intro he
  have e := (PadicInt.pow_p_dvd_int_iff (p := p) 1 z).mp (by simpa using he)
  rw [pow_one,Int.natCast_dvd_natCast] at e
  have := Nat.le_of_dvd hz e
  omega

theorem u2 (h : 5 ≤ p) : IsUnit (2:ℤ_[p]) := by
  simpa using unit_small h 2 (by decide) (by decide)
theorem u3 (h : 5 ≤ p) : IsUnit (3:ℤ_[p]) := by
  simpa using unit_small h 3 (by decide) (by decide)
theorem u4 (h : 5 ≤ p) : IsUnit (4:ℤ_[p]) := by
  simpa using unit_small h 4 (by decide) (by decide)

theorem lower (h : (p:ℤ_[p])^a ∣ x) (hab : b ≤ a) : (p:ℤ_[p])^b ∣ x :=
  (pow_dvd_pow _ hab).trans h
theorem times (h : (p:ℤ_[p])^a ∣ x) (k : (p:ℤ_[p])^b ∣ y) :
    (p:ℤ_[p])^(a+b) ∣ x*y := by rw [pow_add]; exact mul_dvd_mul h k
theorem power (h : (p:ℤ_[p])^a ∣ x) (n : ℕ) :
    (p:ℤ_[p])^(a*n) ∣ x^n := by rw [pow_mul]; exact pow_dvd_pow_of_dvd h _
theorem first (h : (p:ℤ_[p]) ∣ x) : (p:ℤ_[p])^1 ∣ x := by simpa

variable {V : WeierstrassCurve ℤ_[p]}

theorem disc_from_b {d n : ℕ} (h₂ : (p:ℤ_[p])^a ∣ V.b₂)
    (h₄ : (p:ℤ_[p])^b ∣ V.b₄) (h₆ : (p:ℤ_[p])^c ∣ V.b₆)
    (h₈ : (p:ℤ_[p])^d ∣ V.b₈) (i : n ≤ a*2+d) (j : n ≤ b*3)
    (k : n ≤ c*2) (l : n ≤ a+b+c) : (p:ℤ_[p])^n ∣ V.Δ := by
  unfold Δ
  exact dvd_add (dvd_sub (dvd_sub (lower (times (dvd_neg.mpr (power h₂ 2)) h₈) i)
    (dvd_mul_of_dvd_right (lower (power h₄ 3) j) _))
    (dvd_mul_of_dvd_right (lower (power h₆ 2) k) _))
    (lower (times (times (dvd_mul_of_dvd_right h₂ _) h₄) h₆) l)

theorem disc_from_a {i j k l m n : ℕ} (h : 5 ≤ p) (H : HasCoefficientOrders V i j k l m)
    (i' : a ≤ i*2) (j' : a ≤ j) (k' : c ≤ k*2) (l' : b ≤ l) (m' : c ≤ m)
    (u : b ≤ i+k) (v : n ≤ 3*a+c) (w : n ≤ 2*a+2*b)
    (r : n ≤ b*3) (s : n ≤ c*2) (t : n ≤ a+b+c) : (p:ℤ_[p])^n ∣ V.Δ := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := H
  have X : (p:ℤ_[p])^a ∣ V.b₂ := dvd_add (lower (power h1 2) i') (dvd_mul_of_dvd_right (lower h2 j') _)
  have Y : (p:ℤ_[p])^b ∣ V.b₄ := dvd_add (dvd_mul_of_dvd_right (lower h4 l') _) (lower (times h1 h3) u)
  have Z : (p:ℤ_[p])^c ∣ V.b₆ := dvd_add (lower (power h3 2) k') (dvd_mul_of_dvd_right (lower h6 m') _)
  refine disc_from_b X Y Z (d := min (a+c) (b*2)) ?_ (by omega) r s t
  rw [← (u4 h).dvd_mul_left,V.b_relation]
  exact dvd_sub (lower (times X Z) (min_le_left _ _)) (lower (power Y 2) (min_le_right _ _))

theorem star_ord (h : 5 ≤ p) (n : ℕ)
    (H : HasCoefficientOrders V 1 1 ((n+4)/2) ((n+5)/2) (n+3)) :
    (p:ℤ_[p])^(n+6) ∣ V.Δ := by
  apply disc_from_a (a := 1) (b := (n+5)/2) (c := n+3) h H <;> omega

theorem cusp_ord (H : HasCuspAtOrigin V) :
    (p:ℤ_[p])^1 ∣ V.b₂ ∧ (p:ℤ_[p])^1 ∣ V.b₄ ∧ (p:ℤ_[p])^1 ∣ V.b₆ := by
  obtain ⟨x,y,z,w⟩ := H
  exact ⟨first w,first (dvd_add (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_right x _)),
    first (dvd_add (dvd_pow x (by decide)) (dvd_mul_of_dvd_right z _))⟩

theorem additive_ord (h : 5 ≤ p) {κ : KodairaSymbol} (H : IsTateForm V κ)
    (hn : ∀ n, κ ≠ .typeI n) : (p:ℤ_[p])^(κ.componentCount+1) ∣ V.Δ := by
  cases κ with
  | typeI n => exact (hn n rfl).elim
  | typeII =>
    obtain ⟨x,y,z⟩ := cusp_ord H.1
    exact disc_from_b x y z (d := 0) (by simp) (by decide) (by decide) (by decide) (by decide)
  | typeIII =>
    obtain ⟨x,y,_⟩ := cusp_ord H.1
    have z : (p:ℤ_[p])^2 ∣ V.b₆ :=
      dvd_add (pow_dvd_pow_of_dvd H.1.1 2) (dvd_mul_of_dvd_right H.2.1 _)
    refine disc_from_b x y z (d := 2) ?_ (by decide) (by decide) (by decide) (by decide)
    rw [← (u4 h).dvd_mul_left,V.b_relation]
    exact dvd_sub (dvd_mul_of_dvd_right z _) (power y 2)
  | typeIV =>
    obtain ⟨x,y,_⟩ := cusp_ord H.1
    have z : (p:ℤ_[p])^2 ∣ V.b₆ :=
      dvd_add (pow_dvd_pow_of_dvd H.1.1 2) (dvd_mul_of_dvd_right H.2.1 _)
    have w := H.2.2.1
    have j : (p:ℤ_[p])^3 ∣ V.b₄^2 := by
      rw [show V.b₄^2 = V.b₂*V.b₆-4*V.b₈ by linear_combination V.b_relation]
      exact dvd_sub (times x z) (dvd_mul_of_dvd_right w _)
    have j' : (p:ℤ_[p])^4 ∣ V.b₄^3 := by rw [pow_succ V.b₄]; exact times j y
    unfold Δ
    exact dvd_add (dvd_sub (dvd_sub (lower (times (dvd_neg.mpr (power x 2)) w) (by decide))
      (dvd_mul_of_dvd_right j' _)) (dvd_mul_of_dvd_right (power z 2) _))
      (times (a:=2) (b:=2) (times (dvd_mul_of_dvd_right x _) y) z)
  | typeIStar n =>
    cases n with
    | zero => exact star_ord h 0 H.1
    | succ n => exact star_ord h (n+1) H.1.1
  | typeIVStar => apply disc_from_a (a:=2) (b:=3) (c:=4) h H.1 <;> decide
  | typeIIIStar => apply disc_from_a (a:=2) (b:=3) (c:=5) h H.1 <;> decide
  | typeIIStar => apply disc_from_a (a:=2) (b:=4) (c:=5) h H.1 <;> decide

end SzpiroKO
