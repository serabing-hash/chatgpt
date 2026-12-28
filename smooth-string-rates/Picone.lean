import Energy
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

structure Motion (ρ u v : ℝ → ℝ) (K a b : ℝ) : Prop where
  wt : Weight ρ a b
  du : ∀ x ∈ Icc a b, HasDerivAt u (v x) x
  cv : ContinuousOn v (Icc a b)
  dv : ∀ x ∈ Ioo a b, HasDerivWithinAt v (-K*ρ x*u x) (Ioi x) x
  simple : ∀ x ∈ Icc a b, u x = 0 → v x ≠ 0

lemma Motion.sub (m : Motion ρ u v K a b) (l : a ≤ x) (p : x ≤ y) (r : y ≤ b) :
    Motion ρ u v K x y :=
  ⟨m.wt.sub l p r,fun z hz => m.du z (Icc_subset_Icc l r hz),
   m.cv.mono (Icc_subset_Icc l r),fun z hz => m.dv z (Ioo_subset_Ioo l r hz),
   fun z hz => m.simple z (Icc_subset_Icc l r hz)⟩

lemma Path.trace (h : Path f g a b) (hx : x ∈ Icc a b) (fx : f x = 0) :
    Tendsto (fun y => f y^2/(y-x)) (𝓝[Icc a b] x) (𝓝 0) := by
  have ct : ContinuousOn (en g a) (Icc a b) := primitiveCt h.sq (hx.1.trans hx.2)
  have z : Tendsto (fun y => |en g a y-en g a x|) (𝓝[Icc a b] x) (𝓝 0) := by
    simpa using ((ct x hx).tendsto.sub_const (en g a x)).abs
  apply squeeze_zero_norm' _ z
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg _)]
  rcases lt_trichotomy x y with l|rfl|l
  · rw [abs_of_pos (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l),mul_comm]
    have w := (h.sub hx.1 l.le hy.2).cs l
    rw [fx,sub_zero,←h.inc hx.1 l.le hy.2] at w
    exact w.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))
  · simp
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l),mul_comm,
      abs_sub_comm (en g a y)]
    have w := (h.sub hy.1 l.le hx.2).cs l
    rw [fx,zero_sub,neg_sq,←h.inc hy.1 l.le hx.2] at w
    exact w.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith))

lemma contactCt (m : Motion ρ u v K a b) (h : Path f g a b)
    (zero : ∀ x ∈ Icc a b, u x = 0 → f x = 0) :
    ContinuousOn (fun z => v z/u z*f z^2) (Icc a b) := by
  intro x hx
  by_cases z : u x = 0
  · rw [←continuousWithinAt_diff_singleton (y:=x)]
    have eq := zero x hx z
    have p := (m.du x hx).hasDerivWithinAt (s:=Icc a b)
    have sl := hasDerivWithinAt_iff_tendsto_slope.mp p
    have l := nhdsWithin_mono x (show Icc a b \ {x} ⊆ Icc a b from diff_subset)
    have t := (((m.cv x hx).tendsto.mono_left l).div sl (m.simple x hx z)).mul
      ((h.trace hx eq).mono_left l)
    rw [mul_zero] at t
    unfold ContinuousWithinAt
    dsimp only
    rw [eq,zero_pow (by decide : 2 ≠ 0),mul_zero]
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ne : y ≠ x := hy.2
    rw [Pi.div_apply,slope_def_field,z,sub_zero,div_div_eq_mul_div]
    have := sub_ne_zero.mpr ne
    by_cases z1 : u y = 0
    · simp [z1]
    field_simp;ring
  · exact ((m.cv x hx).div (m.du x hx).continuousAt.continuousWithinAt z).mul ((h.ct x hx).pow 2)

lemma tangent {p q h r E : ℝ} (ph : 0 < h) (pr : 0 < 1-h*r)
    (he : (q-p)^2 ≤ h*E) : r*q^2-E ≤ r/(1-h*r)*p^2 := by
  rw [div_mul_eq_mul_div,le_div_iff₀ pr]
  apply le_of_mul_le_mul_left _ ph
  linarith only [mul_le_mul_of_nonneg_right he pr.le,sq_nonneg ((1-h*r)*q-p)]

def barrier (ρ f g u v : ℝ → ℝ) (K a x : ℝ) :=
  K*mass ρ f a x+v x/u x*f x^2-en g a x

lemma localBound (m : Motion ρ u v K a b) (h : Path f g a b)
    (hx : x ∈ Ioo a b) (ux : u x ≠ 0) (r : ℝ) (pr : 0 < r) :
    ∃ᶠ y in 𝓝[>] x, slope (barrier ρ f g u v K a) x y < r := by
  let R := fun y => v y/u y
  have ix := Ioo_subset_Icc_self hx
  have du := (m.du x ix).hasDerivWithinAt (s:=Ioi x)
  have dv := m.dv x hx
  have dr : HasDerivWithinAt R (-K*ρ x-R x^2) (Ioi x) x := by
    convert dv.div du ux using 1
    unfold R;field_simp;ring
  let B := fun y => K*mass ρ f a y+R y/(1-(y-x)*R y)*f x^2-en g a x
  have db : HasDerivWithinAt B 0 (Ioi x) x := by
    have dd := ((((hasDerivAt_id' x).hasDerivWithinAt (s:=Ioi x)).sub_const x).mul dr).const_sub 1
    convert (((massDer m.wt h.ct hx).const_mul K).add
      ((dr.div dd (by simp)).mul_const (f x^2))).sub_const (en g a x) using 1
    simp only [sub_self,zero_mul,sub_zero,one_pow,div_one]
    ring
  have t := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x by simp)).mp db
  have pp : ∀ᶠ y in 𝓝[>] x, 0 < 1-(y-x)*R y := by
    have k := ((((hasDerivAt_id' x).hasDerivWithinAt (s:=Ioi x)).sub_const x).mul dr).const_sub 1
    exact k.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds (by simp))
  apply Eventually.frequently
  filter_upwards [pp,t.eventually (Iio_mem_nhds pr),Ioo_mem_nhdsGT hx.2] with y py lt hy
  apply lt_of_le_of_lt _ lt
  rw [slope_def_field,slope_def_field,div_le_div_iff_of_pos_right (sub_pos.mpr hy.1)]
  have e := (h.sub ix.1 hy.1.le hy.2.le).cs hy.1
  rw [←h.inc ix.1 hy.1.le hy.2.le] at e
  have w := tangent (sub_pos.mpr hy.1) py e
  change R y * _ - _ ≤ _ at w
  unfold B barrier
  unfold R at w ⊢
  simp only [sub_self,zero_mul,sub_zero,div_one]
  linarith only [w]
end Rate.Variation
