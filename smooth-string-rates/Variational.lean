import Raised
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {e η : ℝ} {n : ℕ} {σ : ℝ → ℝ} {T : ℕ → ℝ}

theorem minmaxComparison (i : Stair ρ q d 0 c n 1 0 0) (i' : 0 < ρ (2*c-0))
    (k : Stair σ q d e c n 1 0 0) (k' : 0 < σ (2*c-0))
    (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (qd : q ≤ d)
    (pe : 0 < e) (se : e ≤ 1) (ph : 0 < η)
    (ac : Actual f c T) (pan : Panels q d e η n f 1 c)
    (j : ℕ) (pj : 0 < j) {S : ℝ} (ps : 0 < S) (hs : earlyPhase q d 0 n S = j) :
    let y := earlyRoot q d e n j
    ∃ U, 0 < U ∧ IsLeast (levels ρ 0 (2*c) j) (S^2) ∧
      IsLeast (levels σ 0 (2*c) j) (y^2) ∧
      IsLeast (levels (lifted ρ η) 0 (2*c) j) (U^2) ∧
      IsLeast (levels f 0 (2*c) j) ((T j)^2) ∧
      U ≤ T j ∧ T j ≤ y ∧ y ≤ S/(1-e/2) ∧ S ≤ √(1+e/2)*U ∧
      (1-e/2)*T j ≤ S ∧ S ≤ √(1+e/2)*T j := by
  have wt := i.weight pq i'
  have wk := k.weight pq k'
  have wh := liftWeight wt ph
  have wf : Weight f 0 (2*c) := ⟨ac.well.smooth.continuous.intervalIntegrable _ _,
    fun x _ => ac.well.pos x,fun _ _ => ac.well.smooth.continuous.continuousWithinAt⟩
  have pc : 0 < 2*c := mul_pos (by norm_num) ac.well.center
  have align := aligned i k zero_lt_one pq sq qd pe.le (by
    intro D h;have := hp;have := pq.trans_le h;rw [sub_zero];positivity)
  rw [sub_zero] at align
  have br := bothHalves (upperLower i k zero_lt_one pq sq
    (η:=η) (f:=f) (by simpa using pan)) ac.well
  obtain ⟨py,hy⟩ := findEarly pq pd pe se j pj ps hs
  have nom := stairMinMax i pq ps i' j pj hs
  have low := stairMinMax k pq py k' j pj hy
  obtain ⟨U,pu,up⟩ := upperMinMax i pq ph i' j pj
  have act := actualMinMax ac j pj
  have tpos := ac.pos pj
  have pp : 0 < 1-e/2 := by linarith
  have upper : U ≤ T j := by
    apply le_of_sq_le_sq _ tpos.le
    have g := up.2 (orderValues pc wf wh (L:=1)
      (fun x hx => by rw [one_mul];exact (br x hx).2.1) zero_lt_one act)
    simpa using g
  have lower : T j ≤ earlyRoot q d e n j := by
    apply le_of_sq_le_sq _ py.le
    have g := act.2 (orderValues pc wk wf (L:=1)
      (fun x hx => by rw [one_mul];exact (br x hx).1) zero_lt_one low)
    simpa using g
  have a := compareMatched align pp wt wk nom low ps.le
  have b : S ≤ √(1+e/2)*U := by
    apply le_of_sq_le_sq _ (show 0 ≤ √(1+e/2)*U by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact nom.2 (orderValues pc wh wt (fun x hx => (br x hx).2.2) (by positivity) up)
  have last : (1-e/2)*T j ≤ S := by rw [mul_comm];exact (le_div_iff₀ pp).mp (lower.trans a)
  exact ⟨U,pu,nom,low,up,act,upper,lower,a,b,last,b.trans (mul_le_mul_of_nonneg_left upper (by positivity))⟩

def Result (b : Bool) (a : ℕ) (q d e : ℝ) (T : ℕ → ℝ) :=
  let n := count b a
  let D := lastLen b d
  let c := width q D n 1
  let η := tilt q e n 1
  let f := exactWell q D e n
  Actual f c T ∧ Actual (specific b a q d e) (1/2) T ∧
  ∃ ρ σ, Stair ρ q D 0 c n 1 0 0 ∧ Stair σ q D e c n 1 0 0 ∧
    Matched ρ σ (1-e/2) (1+e/2) 0 (2*c) 0 (2*c) ∧
    Transfer ρ σ 0 (2*c) 0 (2*c) (1-e/2)⁻¹ ∧ Transfer σ ρ 0 (2*c) 0 (2*c) (1+e/2) ∧
    (∀ x ∈ Ioo 0 (2*c), σ x ≤ f x ∧ f x ≤ ρ x+η ∧ ρ x+η ≤ (1+e/2)*ρ x) ∧
    ∀ j : ℕ, 0 < j →
      let S := freq b a q d j
      let y := earlyRoot q D e n j
      ∃ U, 0 < U ∧ IsLeast (levels ρ 0 (2*c) j) (S^2) ∧
        IsLeast (levels σ 0 (2*c) j) (y^2) ∧
        IsLeast (levels (lifted ρ η) 0 (2*c) j) (U^2) ∧
        IsLeast (levels f 0 (2*c) j) ((T j)^2) ∧
        U ≤ T j ∧ T j ≤ y ∧ y ≤ S/(1-e/2) ∧ S ≤ √(1+e/2)*U ∧
        (1-e/2)*T j ≤ S ∧ S ≤ √(1+e/2)*T j

theorem remark63 (b : Bool) (a : ℕ) (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d)
    (qd : q ≤ lastLen b d) (pe : 0 < e) (se : e ≤ 1) :
    ∃ T, Result b a q d e T := by
  let D := lastLen b d
  let n := count b a
  let C := width q D n 1
  let η := tilt q e n 1
  let f := exactWell q D e n
  have pD := pq.trans_le qd
  have ph : 0 < η := by unfold η tilt;positivity
  have pan := exactPanels pq sq pD pe se n
  obtain ⟨c,g,hc,hg,hw,_⟩ := makeExplicit pq sq pD pe se n
  subst c g
  obtain ⟨F,T,h⟩ := shooting hw
  have ac := sturm hw h
  have un : Actual (specific b a q d e) (1/2) T := by
    apply sturm (normalized hw) (F:=fun t x => phaseJump (2*C)⁻¹ (F t (2*C*x)))
    refine ⟨fun t => unitRay hw (h.ray t),h.order,h.atZero,?_⟩
    intro j
    rw [show 2*C*(1/2) = C by ring,h.hit,fixes]
  obtain ⟨ρ,i,i'⟩ := buildStair (n:=n) (c:=C) (a:=0) pq pD zero_lt_one
    (e:=0) le_rfl zero_le_one le_rfl (by rw [zero_add])
  obtain ⟨σ,k,k'⟩ := buildStair (n:=n) (c:=C) (a:=0) pq pD zero_lt_one
    pe.le se le_rfl (by rw [zero_add])
  have align := aligned i k zero_lt_one pq sq qd pe.le (by
    intro X hx;have := hp;have := pq.trans_le hx;rw [sub_zero];positivity)
  rw [sub_zero] at align
  obtain ⟨fw,bw⟩ := bothWays align (by linarith) (i.weight pq i') (k.weight pq k')
  have br := bothHalves (upperLower i k zero_lt_one pq sq
    (η:=η) (f:=f) (by simpa [f,C,η,D] using pan)) hw
  refine ⟨T,ac,un,ρ,σ,i,k,align,fw,bw,br,?_⟩
  intro j pj
  obtain ⟨eq,ps⟩ := root pq pd b a j pj
  apply minmaxComparison i i' k k' pq sq pD qd pe se ph ac pan j pj ps
  rw [earlyPhase,zeroShift]
  cases b <;> simpa [phase,lastLen,count,n] using eq
end Rate.Variation
#print axioms Rate.Variation.remark63
