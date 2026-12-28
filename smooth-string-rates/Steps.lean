import Shifted
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

theorem actualUnique {T V : ℕ → ℝ} (u : Actual ρ c T) (v : Actual ρ c V) : T = V := by
  funext j
  induction j with
  | zero => rw [u.zero,v.zero]
  | succ i ih =>
    obtain ⟨k,_,h⟩ := (v.spectrum _).mp ((u.spectrum _).mpr ⟨i+1,by omega,rfl⟩)
    obtain ⟨l,_,g⟩ := (u.spectrum _).mp ((v.spectrum _).mpr ⟨i+1,by omega,rfl⟩)
    have a : i < k := v.order.lt_iff_lt.mp (by rw [←h,←ih];exact u.order (by omega))
    have b : i < l := u.order.lt_iff_lt.mp (by rw [←g,ih];exact v.order (by omega))
    exact le_antisymm ((u.order.monotone b).trans_eq g.symm) ((v.order.monotone a).trans_eq h.symm)

def earlyRoot (q d e : ℝ) (n j : ℕ) := Function.invFun (earlyPhase q d e n) (j:ℝ)

theorem shiftedCheck (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (b : Bool) (a : ℕ) {V : ℕ → ℝ} (av : Actual (specific b a q d e) (1/2) V)
    (j : ℕ) (hj : 0 < j) :
    let D := lastLen b d
    let n := count b a
    let y := earlyRoot q D e n j
    earlyPhase q D e n y = j ∧ V j ≤ y ∧ y ≤ freq b a q d j/(1-e/2) ∧
      freq b a q d j ≤ √(1+e/2)*V j := by
  have pl : 0 < lastLen b d := by cases b <;> simp [lastLen,pd]
  obtain ⟨R,_,ar,ht⟩ := tightFrequencies pq sq pd pe se b a
  rw [actualUnique ar av] at ht
  obtain ⟨c,ρ,T,hc,hr,ac,_,⟨F,sh⟩,_⟩ := realExplicit pq sq pd pe se b a
  have atv : Actual (specific b a q d e) (1/2) T := by
    unfold specific
    rw [←hr,←hc]
    apply sturm (normalized ac.well) (F:=fun t x => phaseJump (2*c)⁻¹ (F t (2*c*x)))
    refine ⟨fun t => unitRay ac.well (sh.ray t),sh.order,sh.atZero,?_⟩
    intro i
    rw [show 2*c*(1/2) = c by ring,sh.hit,fixes]
  rw [actualUnique av atv] at ht ⊢
  have til := exactPanels pq sq pl pe se (count b a)
  rw [←hr,←hc] at til
  have r := sh.ray (T j)
  have g : Spin ρ (F (T j)) 1 (T j) c := by
    intro x hx
    have l := r.2 x ⟨hx.1,hx.2.trans (midIn ac.well).2⟩
    simpa only [velDot,mul_one,one_pow,div_one] using l
  have lower := traceEarly pq sq (sh.positive hj) zero_lt_one pl pe se til g j 0
    (sh.hit j) (by simp [early,r.1])
  rw [zero_add] at lower
  let x := freq b a q d j/(1-e/2)
  have pp : 0 < 1-e/2 := by linarith
  have px := div_pos (root pq pd b a j hj).2 pp
  have u := earlyLarger pq pe pl px (count b a)
  rw [mul_div_cancel₀ _ pp.ne'] at u
  have upper : (j:ℝ) ≤ earlyPhase q (lastLen b d) e (count b a) x := by
    apply le_trans _ u
    have he := (root pq pd b a j hj).1.symm
    exact le_of_eq (by cases b <;> simpa [phase,lastLen,count] using he)
  obtain ⟨hc',hm,_⟩ := earlyRegular pq pe se pl (count b a)
  obtain ⟨z,_,he⟩ := intermediate_value_Icc (hm.le_iff_le.mp (lower.trans upper)) hc'.continuousOn
    (show (j:ℝ) ∈ Icc _ _ from ⟨lower,upper⟩)
  have eq : earlyPhase q (lastLen b d) e (count b a)
      (earlyRoot q (lastLen b d) e (count b a) j) = j := Function.invFun_eq ⟨z,he⟩
  exact ⟨eq,hm.le_iff_le.mp (lower.trans_eq eq.symm),hm.le_iff_le.mp (eq.le.trans upper),(ht j hj).2⟩
end Rate
#print axioms Rate.shiftedCheck
