import Picone
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

def Clear (u : ℝ → ℝ) (a b : ℝ) := ∀ z ∈ Ioo a b, u z ≠ 0

lemma gapLower (m : Motion ρ u v K a b) (p : a < b) (clear : Clear u a b)
    (h : Path f g a b) (l : f a = 0) (r : f b = 0) : K*mass ρ f a b ≤ en g a b := by
  let B := barrier ρ f g u v K a
  have zero : ∀ x ∈ Icc a b, u x = 0 → f x = 0 := by
    rintro x ⟨hx,hy⟩ e
    rcases hx.eq_or_lt with eq|lt
    · rwa [←eq]
    rcases hy.eq_or_lt with eq|gl
    · rwa [eq]
    exact (clear x ⟨lt,gl⟩ e).elim
  have cm : ContinuousOn (mass ρ f a) (Icc a b) := primitiveCt (massInt m.wt p.le h.ct) p.le
  have ce : ContinuousOn (en g a) (Icc a b) := primitiveCt h.sq p.le
  have cb : ContinuousOn B (Icc a b) :=
    ((continuousOn_const.mul cm).add (contactCt m h zero)).sub ce
  have each (x) (hx : x ∈ Ioo a b) : B b ≤ B x := by
    have s := image_le_of_liminf_slope_right_le_deriv_boundary
      (f:=B) (a:=x) (b:=b) (B:=fun _ => B x) (B':=fun _ => 0)
      (cb.mono (Icc_subset_Icc_left hx.1.le)) le_rfl continuousOn_const
      (fun z _ => hasDerivWithinAt_const _ _ _)
      (fun y hy => localBound m h ⟨hx.1.trans_le hy.1,hy.2⟩
        (clear y ⟨hx.1.trans_le hy.1,hy.2⟩))
    exact s (right_mem_Icc.mpr hx.2.le)
  have cl : a ∈ closure (Ioo a b) := by rw [closure_Ioo p.ne];exact left_mem_Icc.mpr p.le
  have z : B b ≤ B a := ContinuousWithinAt.closure_le cl
    (show ContinuousWithinAt (fun _ => B b) (Ioo a b) a from continuousWithinAt_const) ((cb a (left_mem_Icc.mpr p.le)).mono Ioo_subset_Icc_self) each
  simp [B,barrier,l,r,en,mass] at z
  unfold mass en
  linarith

lemma singleMode (m : Motion ρ u v K a b) (p : a < b)
    (l : u a = 0) (r : u b = 0) (clear : Clear u a b) (z : ℝ) :
    let F := fun x => z*u x
    let G := fun x => z*v x
    Path F G a b ∧ en G a b = K*mass ρ F a b ∧
      0 ≤ mass ρ F a b ∧ (z ≠ 0 → 0 < mass ρ F a b) := by
  let F := fun x => z*u x
  let G := fun x => z*v x
  have df (x) (hx : x ∈ Icc a b) : HasDerivAt F (G x) x := (m.du x hx).const_mul z
  have cf : ContinuousOn F (Icc a b) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn G (Icc a b) := continuousOn_const.mul m.cv
  have ig := cg.intervalIntegrable_of_Icc (μ:=volume) p.le
  have ie := (cg.pow 2).intervalIntegrable_of_Icc (μ:=volume) p.le
  have im := massInt m.wt p.le cf
  refine ⟨⟨cf,ig,ie,?_⟩,?_,?_,?_⟩
  · intro x y i j k
    exact integral_eq_sub_of_hasDerivAt_of_le j (cf.mono (Icc_subset_Icc i k))
      (fun t ht => df t (Icc_subset_Icc i k (Ioo_subset_Icc_self ht))) (subint ig i j k)
  · have a1 := integral_eq_sub_of_hasDeriv_right_of_le p.le (cf.mul cg)
      (f':=fun t => G t^2-K*(ρ t*F t^2)) (by
        intro t ht
        convert ((df t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.mul
          ((m.dv t ht).const_mul z)) using 1
        simp only [F,G];ring)
      (ie.sub (im.const_mul K))
    rw [intervalIntegral.integral_sub ie (im.const_mul K),intervalIntegral.integral_const_mul] at a1
    simp only [F,G,l,r,mul_zero,zero_mul,sub_zero] at a1
    exact sub_eq_zero.mp a1
  · exact intervalIntegral.integral_nonneg p.le (fun t ht => mul_nonneg (m.wt.pos t ht).le (sq_nonneg _))
  · intro nz
    exact intervalIntegral_pos_of_pos_on im (fun t ht =>
      mul_pos (m.wt.pos _ (Ioo_subset_Icc_self ht)) (sq_pos_of_ne_zero (mul_ne_zero nz (clear t ht)))) p
end Rate.Variation
