module
public import SzpiroTamagawa.Depth

@[expose] public section
noncomputable section
namespace SzpiroTamagawa.Bad
open WeierstrassCurve SzpiroKO
variable {p : ℕ} [Fact p.Prime] {V : WeierstrassCurve ℤ_[p]}

theorem cusp_all {P : Bad V} (h : P.cusp) (Q : Bad V) : Q.cusp := by
  unfold cusp b at *
  rw [show V.a₁^2+4*(V.a₂+3*Q.x) = V.a₁^2+4*(V.a₂+3*P.x) + 12*(Q.x-P.x) by ring]
  exact dvd_add h (dvd_mul_of_dvd_right (P.close Q) _)

theorem repeated {P : Bad V} (h : P.cusp) {s : ℤ_[p]} (hs : P.root s) :
    (p:ℤ_[p]) ∣ V.a₁ + 2*s := by
  have ha := dvd_add (P.root_sq hs) h
  rw [sub_add_cancel] at ha
  exact PadicInt.prime_p.dvd_of_dvd_pow ha

theorem same_root {P Q : Bad V} (h : P.cusp) {s t : ℤ_[p]}
    (hs : P.root s) (ht : Q.root t) : (p:ℤ_[p]) ∣ t-s := by
  apply PadicInt.prime_p.dvd_of_dvd_pow (n:=2)
  rw [show (t-s)^2 = (t^2+V.a₁*t-Q.b)-(s^2+V.a₁*s-P.b) +
    3*(Q.x-P.x) - (V.a₁+2*s)*(t-s) by unfold b; ring]
  exact dvd_sub (dvd_add (dvd_sub ht hs) (dvd_mul_of_dvd_right (P.close Q) _))
    (dvd_mul_of_dvd_left (repeated h hs) _)

theorem quadratic {P Q R : Bad V} (h : P.cusp) {s t u : ℤ_[p]}
    (hs : P.root s) (ht : Q.root t) (hu : R.root u) :
    (p:ℤ_[p])^2 ∣ (t-s)*(V.a₁+s+u) := by
  rw [sq,show V.a₁+s+u = (V.a₁+2*s)+(u-s) by ring]
  exact mul_dvd_mul (same_root h hs ht) (dvd_add (repeated h hs) (same_root h hs hu))

private theorem triple_aux {P Q R S : Bad V} (hc : S.cusp) {s : ℤ_[p]} (hs : S.root s)
    (h1 : P.cl ≠ Q.cl) (h2 : P.cl ≠ R.cl) (h3 : Q.cl ≠ R.cl)
    (hne : Q.x ≠ R.x) :
    (p:ℤ_[p])^2 ∣ V.a₂ + P.x + Q.x + R.x - (s^2 + V.a₁*s) := by
  obtain ⟨t,ht,h4,h5⟩ := P.diffChord Q h1
  obtain ⟨u,hu,h6,h7⟩ := P.diffChord R h2
  obtain ⟨v,hv,h8,_⟩ := Q.diffChord R h3
  have hy : P.dy = -(t+V.a₁+v)*(Q.x-P.x)+(v-u)*(R.x-P.x) := by
    unfold dy
    linear_combination -h4 - h6 + h8
  have he : V.a₂+P.x+Q.x+R.x = (t^2+V.a₁*t)+(u-t)*(V.a₁+t+v) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    unfold b at h5 h7
    linear_combination h5 - h7 + (t-u)*hy
  rw [he,show (t^2+V.a₁*t)+(u-t)*(V.a₁+t+v)-(s^2+V.a₁*s) =
    (t-s)*(V.a₁+s+t)+(u-t)*(V.a₁+t+v) by ring]
  exact dvd_add (quadratic hc hs ht ht) (quadratic (cusp_all hc P) ht hu hv)

/-- Any three distinct surviving classes force a congruence modulo p².
If two abscissas agree, pivot around a different vertex. -/
theorem triple {P Q R S : Bad V} (hc : S.cusp) {s : ℤ_[p]} (hs : S.root s)
    (h1 : P.cl ≠ Q.cl) (h2 : P.cl ≠ R.cl) (h3 : Q.cl ≠ R.cl) :
    (p:ℤ_[p])^2 ∣ V.a₂ + P.x + Q.x + R.x - (s^2 + V.a₁*s) := by
  by_cases e : Q.x = R.x
  · have ne : P.x ≠ R.x := by
      intro h
      exact h1 (((P.x_eq R h).resolve_left h2).trans ((Q.x_eq R e).resolve_left h3).symm)
    rw [add_right_comm V.a₂ P.x Q.x]
    exact triple_aux hc hs h1.symm h3 h2 ne
  exact triple_aux hc hs h1 h2 h3 e

theorem four_close {P Q R S : Bad V} (hc : P.cusp) {s : ℤ_[p]} (hs : P.root s)
    (h2 : P.cl ≠ R.cl) (h3 : P.cl ≠ S.cl)
    (h4 : Q.cl ≠ R.cl) (h5 : Q.cl ≠ S.cl) (h6 : R.cl ≠ S.cl) :
    (p:ℤ_[p])^2 ∣ Q.x-P.x := by
  have h := dvd_sub (triple hc hs h4 h5 h6) (triple hc hs h2 h3 h6)
  simp only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub] at h
  exact h


/-- Four nonzero classes at a cusp would make this translated model scalable.
No restrictions on residue characteristic or the multiplicity of star fibers. -/
theorem scalable {P Q R S : Bad V} (hc : P.cusp)
    (h1 : P.cl ≠ Q.cl) (h2 : P.cl ≠ R.cl) (h3 : P.cl ≠ S.cl)
    (h4 : Q.cl ≠ R.cl) (h5 : Q.cl ≠ S.cl) (h6 : R.cl ≠ S.cl) :
    ∃ s, Corollaries.ConductorCount.HasCoefficientOrders (P.atPoint s) 1 2 3 4 6 := by
  obtain ⟨t,ht,eq1,eq2⟩ := P.diffChord Q h1
  obtain ⟨u,hu,eq3,_⟩ := P.diffChord R h2
  obtain ⟨v,hv,eq4,_⟩ := Q.diffChord R h4
  have d := four_close hc ht h2 h3 h4 h5 h6
  have z := four_close hc ht h1 h3 h4.symm h6 h5
  have ha : (p:ℤ_[p])^2 ∣ P.b-t*V.a₁-t^2 := by
    rw [show P.b-t*V.a₁-t^2 = (V.a₂+P.x+Q.x+R.x-(t^2+V.a₁*t))-
      (Q.x-P.x)-(R.x-P.x) by unfold b; ring]
    exact dvd_sub (dvd_sub (triple hc ht h1 h2 h4) d) z
  refine ⟨t,?_⟩
  unfold Corollaries.ConductorCount.HasCoefficientOrders
  obtain ⟨a,b,c,f,g,_⟩ := P.coeffs t
  rw [a,b,c,f,g]
  refine ⟨first (repeated hc ht),ha,?_,?_,dvd_zero _⟩
  · rw [show P.dy = -((V.a₁+2*t)+(v-t))*(Q.x-P.x) +
        ((v-t)-(u-t))*(R.x-P.x) by unfold dy; linear_combination -eq1 - eq3 + eq4]
    have vt := same_root hc ht hv
    exact dvd_add (times (first (dvd_neg.mpr (dvd_add (repeated hc ht) vt))) d)
      (times (first (dvd_sub vt (same_root hc ht hu))) z)
  · rw [show P.dx-t*P.dy = -((P.b-t*V.a₁-t^2)+(Q.x-P.x))*(Q.x-P.x) by
      linear_combination eq2]
    exact times (dvd_neg.mpr (dvd_add ha d)) d

end SzpiroTamagawa.Bad
