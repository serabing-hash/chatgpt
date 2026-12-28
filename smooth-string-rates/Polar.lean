import Odd
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

structure Well (ρ : ℝ → ℝ) (c : ℝ) : Prop where
  center : 0 < c
  smooth : ContDiff ℝ ∞ ρ
  pos : ∀ x, 0 < ρ x
  symm : ∀ x, ρ (2*c-x) = ρ x
  left : StrictAntiOn ρ (Icc 0 c)
  right : StrictMonoOn ρ (Icc c (2*c))

def vel (ρ : ℝ → ℝ) (t x z : ℝ) := t * (1 + (ρ x - 1) * sin z ^ 2)
lemma velDot (ρ : ℝ → ℝ) (t x z : ℝ) : vel ρ t x z = t*phaseDot (ρ x) z := by
  unfold vel phaseDot
  linear_combination -t*(sin_sq_add_cos_sq z)

lemma sineLip (x y : ℝ) : |sin x ^ 2 - sin y ^ 2| ≤ |x-y| := by
  have der (z : ℝ) : HasDerivAt (fun z => sin z ^ 2) (sin (2*z)) z := by
    convert (hasDerivAt_sin z).pow 2 using 1
    rw [sin_two_mul];norm_num
  have li : LipschitzWith 1 (fun z => sin z ^ 2) :=
    lipschitzWith_of_nnnorm_deriv_le (fun z => (der z).differentiableAt) (fun z => by
      rw [(der z).deriv]
      change ‖sin (2*z)‖₊ ≤ (1:ℝ≥0)
      exact_mod_cast (show ‖sin (2*z)‖ ≤ (1:ℝ) by rw [Real.norm_eq_abs];exact abs_sin_le_one _))
  simpa [Real.dist_eq] using li.dist_le_mul x y

structure Box (ρ : ℝ → ℝ) (c M : ℝ) : Prop where
  m : 0 < M
  bd : ∀ x ∈ Icc (-1) (2*c+1), |ρ x-1| ≤ M

lemma box (h : Well ρ c) : ∃ M, Box ρ c M := by
  obtain ⟨M,b⟩ := isCompact_Icc (a:=(-1:ℝ)) (b:=2*c+1) |>.exists_bound_of_continuousOn
    ((h.smooth.continuous.sub continuous_const : Continuous (fun x => ρ x-1)).continuousOn)
  refine ⟨|M|+1,by positivity,?_⟩
  intro x hx
  have r := b x hx
  rw [Real.norm_eq_abs] at r
  linarith [le_abs_self M]

variable {M : ℝ}
lemma velLip (b : Box ρ c M) (t : ℝ) {x : ℝ} (hx : x ∈ Icc (-1) (2*c+1)) (z y : ℝ) :
    |vel ρ t x z - vel ρ t x y| ≤ |t| *M*|z-y| := by
  rw [show vel ρ t x z - vel ρ t x y = t*(ρ x-1)*(sin z^2-sin y^2) by unfold vel;ring,
    abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (b.bd x hx) (abs_nonneg _))
    (sineLip _ _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) b.m.le)

lemma velBd (b : Box ρ c M) (t : ℝ) {x : ℝ} (hx : x ∈ Icc (-1) (2*c+1)) (z : ℝ) :
    |vel ρ t x z| ≤ |t| *(1+M) := by
  rw [vel,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul,abs_of_nonneg (sq_nonneg (sin z))]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one _)).trans (b.bd _ hx))

def Ray (ρ : ℝ → ℝ) (c t : ℝ) (f : ℝ → ℝ) :=
  f 0 = 0 ∧ ∀ x ∈ Icc 0 (2*c), HasDerivAt f (vel ρ t x (f x)) x

lemma enlarge {x : ℝ} (hx : x ∈ Icc 0 (2*c)) : x ∈ Icc (-1) (2*c+1) :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩
end Rate

