import Seam
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

lemma fly (i : Arrive ρ c t a w θ) (pt : 0 < t) (pw : 0 < w)
    (ab : a < b) (tile : Plate ρ c a b w) :
    Arrive ρ c t b w (θ+t*w*(b-a)/H) := by
  obtain ⟨u,v,F,A,h,p,e,l,r⟩ := i
  let G := fun x => F a+t*w*(x-a)
  let U := fun x => A*sin (G x)/(t*w)
  let V := fun x => A*cos (G x)
  have pw' := mul_pos pt pw
  have fg : F a = G a := by simp [G]
  have ul : u a = U a := by
    unfold U; rw [←fg,←r,mul_div_cancel_left₀ _ pw'.ne']
  have vl : v a = V a := by unfold V;rw [←fg,l]
  have dg (x) : HasDerivAt G (t*w) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul (t*w)).const_add (F a)
  have du (x) : HasDerivAt U (V x) x := by
    convert ((dg x).sin.const_mul A).div_const (t*w) using 1
    unfold V;field_simp;ring
  have dv (x) : HasDerivAt V (-(t^2)*w^2*U x) x := by
    convert (dg x).cos.const_mul A using 1
    unfold U;field_simp;ring
  have zz (x) : U x = 0 ↔ sin (G x) = 0 := by
    simp [U,div_eq_zero_iff,p.ne',pw'.ne',pw.ne',pt.ne']
  refine ⟨splice a u U,splice a v V,splice a F G,A,⟨h.pa.trans ab.le,
    seamDer h.pa ab.le ul vl h.du (fun x _ => du x),
    spliceCont h.pa ab.le vl h.cv (fun x _ => (dv x).continuousAt.continuousWithinAt),
    ?_,?_,?_,spliceCont h.pa ab.le fg h.ct (fun x _ => (dg x).continuousAt.continuousWithinAt),
    spliceMono h.pa ab.le fg h.inc ?_,by rw [spl h.pa,h.start],?_⟩,
    p,?_,?_,?_⟩
  · intro x hx
    rcases lt_or_ge x a with k|k
    · rw [spl k.le]
      apply (h.dr x ⟨hx.1,k⟩).congr_of_eventuallyEq _ (spl k.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds k)] with y hy using spl (le_of_lt hy)
    · rw [spr ul k,tile.left _ ⟨k,hx.2⟩]
      exact (dv x).hasDerivWithinAt.congr (fun y hy => spr vl (k.trans (le_of_lt hy))) (spr vl k)
  · intro x hx
    rcases le_or_gt x a with k|k
    · rw [spl k]
      exact (h.dl x ⟨hx.1,k⟩).congr (fun y hy => spl ((le_of_lt hy).trans k)) (spl k)
    · rw [spr ul k.le,tile.right _ ⟨k,hx.2⟩]
      apply (dv x).hasDerivWithinAt.congr_of_eventuallyEq _ (spr vl k.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds k)] with y hy using spr vl (le_of_lt hy)
  · intro x hx
    rcases le_total x a with k|k
    · rw [spl k,spl k];exact h.simple x ⟨hx.1,k⟩
    · rw [spr ul k,spr vl k,zz]
      intro eq
      exact mul_ne_zero p.ne' (by
        intro g;have z := sin_sq_add_cos_sq (G x);rw [g,eq] at z;norm_num at z)
  · intro x _ y _ k
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right k a) pw') _
  · intro x hx
    rcases le_total x a with k|k
    · rw [spl k,spl k];exact h.zeros x ⟨hx.1,k⟩
    · rw [spr ul k,spr fg k,zz]
  · rw [spr fg ab.le,add_mul,div_mul_cancel₀ _ hp.ne'];unfold G;rw [e]
  · rw [spr vl ab.le,spr fg ab.le]
  · rw [spr ul ab.le,spr fg ab.le];unfold U;field_simp
end Rate.Variation
