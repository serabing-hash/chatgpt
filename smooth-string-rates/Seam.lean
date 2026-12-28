import Match
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

lemma spl (h : x ≤ c) : splice c f g x = f x := if_pos h
lemma spr (e : f c = g c) (h : c ≤ x) : splice c f g x = g x := by
  rcases h.eq_or_lt with eq|l
  · subst x;exact (spl le_rfl).trans e
  · exact if_neg (not_le.mpr l)

lemma spliceCont (l : a ≤ c) (r : c ≤ b) (e : f c = g c)
    (i : ContinuousOn f (Icc a c)) (j : ContinuousOn g (Icc c b)) :
    ContinuousOn (splice c f g) (Icc a b) := by
  rw [←Icc_union_Icc_eq_Icc l r]
  exact ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc
    (i.congr fun _ h => spl h.2) (j.congr fun _ h => spr e h.1)

lemma spliceMono (l : a ≤ c) (r : c ≤ b) (e : f c = g c)
    (i : StrictMonoOn f (Icc a c)) (j : StrictMonoOn g (Icc c b)) :
    StrictMonoOn (splice c f g) (Icc a b) := by
  rw [←Icc_union_Icc_eq_Icc l r]
  apply StrictMonoOn.union (c:=c) _ _ (isGreatest_Icc l) (isLeast_Icc r)
  · intro x hx y hy h;rw [spl hx.2,spl hy.2];exact i hx hy h
  · intro x hx y hy h;rw [spr e hx.1,spr e hy.1];exact j hx hy h

lemma seamDer (l : a ≤ c) (r : c ≤ b) (e : f c = g c) (z : u c = v c)
    (i : ∀ x ∈ Icc a c, HasDerivAt f (u x) x) (j : ∀ x ∈ Icc c b, HasDerivAt g (v x) x)
    (x) (hx : x ∈ Icc a b) : HasDerivAt (splice c f g) (splice c u v x) x := by
  rcases lt_trichotomy x c with lt|rfl|gt
  · rw [spl lt.le]
    apply (i x ⟨hx.1,lt.le⟩).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds lt] with y hy using spl (le_of_lt hy)
  · rw [spl le_rfl]
    have m := (i x ⟨l,le_rfl⟩).hasDerivWithinAt (s:=Iic x)
    have n := (j x ⟨le_rfl,r⟩).hasDerivWithinAt (s:=Ici x)
    rw [←z] at n
    apply ((m.congr (fun _ h => spl h) (spl le_rfl)).union
      (n.congr (fun _ h => spr e h) (spr e le_rfl))).hasDerivAt
    rw [Iic_union_Ici];exact univ_mem
  · rw [spr z gt.le]
    apply (j x ⟨gt.le,hx.2⟩).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds gt] with y hy using spr e (le_of_lt hy)

structure Plate (ρ : ℝ → ℝ) (c a b w : ℝ) : Prop where
  left : ∀ x ∈ Ico a b, ρ x = w^2
  right : ∀ x ∈ Ioc a b, ρ (2*c-x) = w^2

structure Track (ρ : ℝ → ℝ) (c t a : ℝ) (u v F : ℝ → ℝ) : Prop where
  pa : 0 ≤ a
  du : ∀ x ∈ Icc 0 a, HasDerivAt u (v x) x
  cv : ContinuousOn v (Icc 0 a)
  dr : ∀ x ∈ Ico 0 a, HasDerivWithinAt v (-(t^2)*ρ x*u x) (Ioi x) x
  dl : ∀ x ∈ Ioc 0 a, HasDerivWithinAt v (-(t^2)*ρ (2*c-x)*u x) (Iio x) x
  simple : ∀ x ∈ Icc 0 a, u x = 0 → v x ≠ 0
  ct : ContinuousOn F (Icc 0 a)
  inc : StrictMonoOn F (Icc 0 a)
  start : F 0 = 0
  zeros : ∀ x ∈ Icc 0 a, u x = 0 ↔ sin (F x) = 0

def Arrive (ρ : ℝ → ℝ) (c t a w θ : ℝ) :=
  ∃ u v F A, Track ρ c t a u v F ∧ 0 < A ∧ F a = θ*H ∧
    v a = A*cos (F a) ∧ t*w*u a = A*sin (F a)

lemma launch (ρ : ℝ → ℝ) (c t w : ℝ) : Arrive ρ c t 0 w 0 := by
  refine ⟨id,fun _ => 1,id,1,⟨le_rfl,fun x _ => hasDerivAt_id x,continuousOn_const,
    ?_,?_,fun _ _ _ => one_ne_zero,continuousOn_id,(fun _ _ _ _ h => h),rfl,?_⟩,
    zero_lt_one,by simp,by simp,by simp⟩
  · intro x hx;linarith [hx.1,hx.2]
  · intro x hx;linarith [hx.1,hx.2]
  · intro x hx;rw [le_antisymm hx.2 hx.1];simp

lemma resetFrame (i : Arrive ρ c t a w θ) (pq : 0 < q) :
    Arrive ρ c t a (q*w) (jump q θ) := by
  obtain ⟨u,v,F,A,h,p,e,l,r⟩ := i
  obtain ⟨B,pb,x,y⟩ := phaseJump_vector pq (F a)
  refine ⟨u,v,fun z => phaseJump q (F z),A*B,
    ⟨h.pa,h.du,h.cv,h.dr,h.dl,h.simple,?_,?_,?_,?_⟩,mul_pos p pb,?_,?_,?_⟩
  · exact (show Continuous (phaseJump q) from continuous_iff_continuousAt.mpr
      fun _ => (phaseJump_deriv pq _).continuousAt).comp_continuousOn h.ct
  · exact fun _ i _ j lt => phaseJump_strict pq (h.inc i j lt)
  · simp [h.start,phaseJump,phaseDet]
  · intro z hz
    obtain ⟨b,pb',_,he⟩ := phaseJump_vector pq (F z)
    rw [h.zeros z hz]
    simpa [mul_eq_zero,pq.ne',pb'.ne'] using (show q*sin (F z) = 0 ↔
      b*sin (phaseJump q (F z)) = 0 by rw [he])
  · dsimp only;rw [e,jump,div_mul_cancel₀ _ hp.ne']
  · rw [mul_assoc,x,l]
  · rw [mul_assoc A B,y];linear_combination q*r
end Rate.Variation
