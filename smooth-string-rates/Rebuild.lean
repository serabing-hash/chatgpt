import Shoot4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

variable {f u v : ℝ → ℝ}
def Sol (ρ : ℝ → ℝ) (c t : ℝ) (u v : ℝ → ℝ) :=
  ∀ x ∈ Icc 0 (2*c), HasDerivAt u (v x) x ∧ HasDerivAt v (-(t^2)*ρ x*u x) x
def DD (ρ : ℝ → ℝ) (c t : ℝ) :=
  0 < t ∧ ∃ u v, Sol ρ c t u v ∧ u 0 = 0 ∧ u (2*c) = 0 ∧ ∃ x ∈ Icc 0 (2*c), u x ≠ 0

def radial (ρ f : ℝ → ℝ) (t x : ℝ) :=
  t*(1-ρ x)*sin (f x)*cos (f x)
def capped (ρ f : ℝ → ℝ) (c t x : ℝ) := radial ρ f t (max 0 (min x (2*c)))
def amp (ρ f : ℝ → ℝ) (c t x : ℝ) :=
  exp (∫ z in (0:ℝ)..x, capped ρ f c t z)
lemma amplitude (h : Well ρ c) (r : Ray ρ c t f) {x : ℝ} (hx : x ∈ Icc 0 (2*c)) :
    HasDerivAt (amp ρ f c t) (amp ρ f c t x * radial ρ f t x) x := by
  have p (z : ℝ) (hz : z ∈ Icc 0 (2*c)) : ContinuousAt (radial ρ f t) z := by
    exact ((continuousAt_const.mul (continuousAt_const.sub h.smooth.continuous.continuousAt)).mul
      ((r.2 z hz).sin.continuousAt)).mul (r.2 z hz).cos.continuousAt
  have cont : Continuous (capped ρ f c t) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have a := p (max 0 (min z (2*c))) ⟨le_max_left _ _,max_le (endIn h).1 (min_le_right _ _)⟩
    exact a.comp (f:=fun z : ℝ => max 0 (min z (2*c))) ((continuous_const.max (continuous_id.min continuous_const)).continuousAt)
  have der := (intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 x)
    (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt).exp
  rw [show capped ρ f c t x = radial ρ f t x by simp [capped,min_eq_left hx.2,max_eq_right hx.1]] at der
  exact der

def wave (ρ f : ℝ → ℝ) (c t x : ℝ) := amp ρ f c t x*sin (f x)/t
def flux (ρ f : ℝ → ℝ) (c t x : ℝ) := amp ρ f c t x*cos (f x)
lemma solve (h : Well ρ c) (r : Ray ρ c t f) (pt : 0 < t) :
    Sol ρ c t (wave ρ f c t) (flux ρ f c t) ∧ wave ρ f c t 0 = 0 ∧ flux ρ f c t 0 = 1 := by
  refine ⟨?_,by simp [wave,r.1],by simp [flux,r.1,amp]⟩
  intro x hx
  have d := amplitude h r hx
  have e := r.2 x hx
  constructor
  · convert ((d.mul e.sin).div_const t) using 1
    unfold flux radial vel
    field_simp
    ring
  · convert (d.mul e.cos) using 1
    unfold wave radial vel
    field_simp
    linear_combination -amp ρ f c t x * t^2 * (1-ρ x) * sin (f x) * (sin_sq_add_cos_sq (f x))

end Rate


