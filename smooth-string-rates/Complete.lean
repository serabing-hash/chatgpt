import Literal
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

def Closed (b : Bool) (a : ℕ) (q d e : ℝ) (T : ℕ → ℝ) :=
  let n := count b a
  let D := lastLen b d
  let c := width q D n 1
  let η := tilt q e n 1
  let f := exactWell q D e n
  Result b a q d e T ∧ Coordinates 0 (2*c) 0 (2*c) ∧
  ∃ ρ σ, Stair ρ q D 0 c n 1 0 0 ∧ Stair σ q D e c n 1 0 0 ∧
    (∀ x ∈ Icc 0 (2*c), symmetricStep σ c x ≤ f x ∧ f x ≤ symmetricStep ρ c x+η ∧
      symmetricStep ρ c x+η ≤ (1+e/2)*symmetricStep ρ c x) ∧
    ∀ j : ℕ, 0 < j →
      let S := freq b a q d j
      let y := earlyRoot q D e n j
      ∃ U, 0 < U ∧ IsLeast (levels (symmetricStep ρ c) 0 (2*c) j) (S^2) ∧
        IsLeast (levels (symmetricStep σ c) 0 (2*c) j) (y^2) ∧
        IsLeast (levels (lifted (symmetricStep ρ c) η) 0 (2*c) j) (U^2) ∧
        IsLeast (levels f 0 (2*c) j) ((T j)^2) ∧
        IsLeast (levels (specific b a q d e) 0 1 j) ((T j)^2) ∧
        U ≤ T j ∧ T j ≤ y ∧ y ≤ S/(1-e/2) ∧ S ≤ √(1+e/2)*U ∧
        (1-e/2)*T j ≤ S ∧ S ≤ √(1+e/2)*T j

theorem full63 (b : Bool) (a : ℕ) {e : ℝ} (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d)
    (qd : q ≤ lastLen b d) (pe : 0 < e) (se : e ≤ 1) :
    ∃ T, Closed b a q d e T := by
  obtain ⟨T,z⟩ := remark63 b a pq sq pd qd pe se
  let D := lastLen b d
  let n := count b a
  let c := width q D n 1
  let f := exactWell q D e n
  let η := tilt q e n 1
  obtain ⟨ρ,σ,i,k,m,_,_,_,all⟩ := z.2.2
  have pan := exactPanels pq sq (pq.trans_le qd) pe se n
  have br := literalBracket (upperLower i k zero_lt_one pq sq
    (η:=η) (f:=f) (by simpa [f,c,η,D] using pan)) z.1.well
  refine ⟨T,z,charts m,ρ,σ,i,k,br,?_⟩
  intro j hj
  obtain ⟨U,pu,h1,h2,h3,h4,h5⟩ := all j hj
  obtain ⟨e1,e2,e3⟩ := reflectedValues i k j η
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have a1 := actualMinMax z.2.1 j hj
  rw [show (2:ℝ)*(1/2)=1 by norm_num] at a1
  exact ⟨U,pu,h1,h2,h3,h4,a1,h5⟩

theorem even63 (a : ℕ) {s : ℝ} (p : 0 < s) (h : s^2 ≤ 1/128) :
    ∃ T, Closed true a (s^6) (s^2) (s^2/(4*(a+1:ℝ))/8) T ∧
      s^2/(8*(a+1:ℝ)) ≤ deviation true a T ∧ deviation true a T ≤ 15*s^2 ∧
      ∀ N : ℕ, ∃ j : ℕ, N < j ∧ s^2/(8*(a+1:ℝ)) ≤ |T j/(T (rank true a)*U true a j)-1| := by
  have v : s^6 ≤ s^2 := by nlinarith [param h,sq_nonneg s]
  have nn := Nat.cast_nonneg (α:=ℝ) a
  have se : s^2/(4*(a+1:ℝ))/8 ≤ 1 := by
    linarith [div_le_self (sq_nonneg s) (show (1:ℝ) ≤ 4*(a+1:ℝ) by linarith)]
  obtain ⟨T,z⟩ := full63 true a (pow_pos p 6) (by linarith) (pow_pos p 2) v (by positivity) se
  obtain ⟨_,V,rfl,ac,_,w⟩ := explicitEven a p h
  rw [actualUnique ac z.1.2.1] at w
  exact ⟨T,z,w⟩

theorem odd63 (a : ℕ) (ha : 1 ≤ a) {s : ℝ} (p : 0 < s) (h : s^2 ≤ 1/128) :
    ∃ T, Closed false a (s^6) (3*s^3) (s^3/4/8) T ∧ s^3/8 ≤ deviation false a T ∧
      deviation false a T ≤ 45*s^3 ∧ s^3/8 ≤ |T 1/(T (rank false a)*U false a 1)-1| := by
  have sq : s^6 ≤ 1 := by nlinarith [param h,sq_nonneg s]
  have se : s^3/4/8 ≤ 1 := by linarith [cubicSmall p h]
  obtain ⟨T,z⟩ := full63 false a (pow_pos p 6) sq (show 0 < 3*s^3 by positivity)
    sq (by positivity) se
  obtain ⟨_,V,rfl,ac,_,w⟩ := explicitOdd a ha p h
  rw [actualUnique ac z.1.2.1] at w
  exact ⟨T,z,w⟩

theorem first63 {ε : ℝ} (p : 0 < ε) :
    let δ := min (ε/30) (1/128)
    ∃ T, Closed false 0 (δ^2/8) δ δ T ∧ deviation false 0 T < ε := by
  let δ := min (ε/30) (1/128)
  have pd : 0 < δ := by unfold δ;positivity
  have sd : δ ≤ 1/128 := min_le_right _ _
  have sq : δ^2/8 ≤ 1 := by nlinarith
  obtain ⟨T,z⟩ := full63 false 0 (show 0 < δ^2/8 by positivity) sq pd sq pd (by linarith)
  obtain ⟨_,V,rfl,ac,w⟩ := explicitFirst p
  rw [actualUnique ac z.1.2.1] at w
  exact ⟨T,z,w⟩
end Rate.Variation
#print axioms Rate.Variation.full63
#print axioms Rate.Variation.first63
#print axioms Rate.Variation.even63
#print axioms Rate.Variation.odd63
