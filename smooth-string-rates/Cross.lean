import Tight
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

lemma crossPanels {f g : ℝ → ℝ} {A η : ℝ} {n : ℕ} (pq : 0 < q) (pt : 0 < t) (pw : 0 < w)
    (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1) (pA : 0 < A) (hA : A^2 = 1+e/2)
    (til : Panels q d e η n ρ w c) (sf : Spin ρ f w t c) (sg : Spin ρ g (A*w) t c)
    (j i : ℕ) (fin : f c = j*H) (gin : g c = j*H)
    (lo : chain q ((1-e/2)*t) i ≤ f 0/H) (hi : g 0/H ≤ chain q (A*t) i) :
    chain q ((1-e/2)*t) (i+n) + d*((1-e/2)*t) ≤ j ∧
    (j:ℝ) ≤ chain q (A*t) (i+n) + d*(A*t) := by
  induction n generalizing ρ f g w c i with
  | zero =>
    rw [Panels] at til
    obtain ⟨rfl,l⟩ := til
    have h := tightLayer pw pt pe se pd pA hA sf sg l
    rw [fin,gin,mul_div_cancel_right₀ _ hp.ne'] at h
    simpa using And.intro ((add_le_add lo le_rfl).trans h.1)
      (h.2.trans (add_le_add hi le_rfl))
  | succ n ih =>
    rw [Panels] at til
    obtain ⟨p,l,tail⟩ := til
    have sub : 1*H/w ≤ c := by rw [one_mul];linarith
    have h := tightLayer (f:=f) (g:=g) (ρ:=ρ) (v:=q*w) (η:=η) pw pt pe se zero_lt_one pA hA
      (fun x hx => sf x ⟨hx.1,hx.2.trans sub⟩) (fun x hx => sg x ⟨hx.1,hx.2.trans sub⟩)
      (by rw [one_mul];exact l)
    simp only [one_mul] at h
    have sh := shiftSpin pw pq sf (div_pos hp pw)
    have gh := shiftSpin (mul_pos pA pw) pq sg (div_pos hp pw)
    rw [show q*(A*w)=A*(q*w) by ring] at gh
    rw [show i+n.succ=i+1+n by omega]
    apply ih (mul_pos pq pw) tail sh gh (i+1)
    · rw [show H/w+(c-H/w)=c by ring,fin,fixes]
    · rw [show H/w+(c-H/w)=c by ring,gin,fixes]
    · rw [chain,add_zero,show phaseJump q (f (H/w))/H = jump q (f (H/w)/H) by
        rw [jump,div_mul_cancel₀ _ hp.ne']]
      exact (inc pq).monotone ((add_le_add lo le_rfl).trans h.1)
    · rw [chain,add_zero,show phaseJump q (g (H/w))/H = jump q (g (H/w)/H) by
        rw [jump,div_mul_cancel₀ _ hp.ne']]
      exact (inc pq).monotone (h.2.trans (add_le_add hi le_rfl))

theorem tightFrequencies (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (b : Bool) (a : ℕ) :
    ∃ T, Actual (exactWell q (lastLen b d) e (count b a)) (width q (lastLen b d) (count b a) 1) T ∧
      Actual (specific b a q d e) (1/2) T ∧
      ∀ j : ℕ, 0 < j → (1-e/2)*T j ≤ freq b a q d j ∧ freq b a q d j ≤ √(1+e/2)*T j := by
  have pl : 0 < lastLen b d := by cases b <;> simp [lastLen,pd]
  obtain ⟨c,ρ,T,hc,hr,ac,_,⟨F,sh⟩,_⟩ := realExplicit pq sq pd pe se b a
  have til := exactPanels pq sq pl pe se (count b a)
  rw [←hr,←hc] at til
  refine ⟨T,by rw [←hr,←hc];exact ac,?_,?_⟩
  · unfold specific
    rw [←hr,←hc]
    apply sturm (normalized ac.well) (F:=fun t x => phaseJump (2*c)⁻¹ (F t (2*c*x)))
    refine ⟨fun t => unitRay ac.well (sh.ray t),sh.order,sh.atZero,?_⟩
    intro j
    rw [show 2*c*(1/2) = c by ring,sh.hit,fixes]
  intro j hj
  have r := sh.ray (T j)
  have g : Spin ρ (F (T j)) 1 (T j) c := by
    intro x hx
    have l := r.2 x ⟨hx.1,hx.2.trans (midIn ac.well).2⟩
    simpa only [velDot,mul_one,one_pow,div_one] using l
  have pa : 0 < √(1+e/2) := by positivity
  have l := crossPanels pq (sh.positive hj) zero_lt_one pl pe se pa (Real.sq_sqrt (by positivity))
    til g (newFrame zero_lt_one pa g) j 0 (sh.hit j) (by rw [sh.hit,fixes])
    (by simp [chain,r.1]) (by simp [chain,r.1,phaseJump,phaseDet])
  have m := (regular pq pd b a).2.1
  have z := (root pq pd b a j hj).1
  rw [← m.le_iff_le,←m.le_iff_le (a:=freq b a q d j),z]
  cases b <;> simpa [phase,lastLen,count] using l
end Rate
#print axioms Rate.tightFrequencies
