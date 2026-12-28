import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
-- Adapted from research 104 Arc/Phase.lean. Only the universal jump lemmas.
noncomputable section

open Real

namespace StringArc.Witness

/-- Dot product of the incoming unit direction and the rescaled vector. -/
def phaseDot (a θ : ℝ) : ℝ := cos θ ^ 2 + a * sin θ ^ 2

/-- Signed area of the incoming direction and the rescaled vector. -/
def phaseDet (a θ : ℝ) : ℝ := (a-1) * sin θ * cos θ

def phaseJump (a θ : ℝ) : ℝ := θ + arctan (phaseDet a θ / phaseDot a θ)

theorem phaseDot_pos {a : ℝ} (ha : 0 < a) (θ : ℝ) : 0 < phaseDot a θ := by
  unfold phaseDot
  rcases (sq_nonneg (sin θ)).eq_or_lt with hs|hs
  · rw [← hs, mul_zero, add_zero]
    linarith only [cos_sq_add_sin_sq θ, hs]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha hs)

theorem phaseJump_bound (a θ : ℝ) : |phaseJump a θ - θ| < π/2 := by
  rw [phaseJump, add_sub_cancel_left, abs_lt]
  exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

private theorem phaseDot_deriv (a θ : ℝ) :
    HasDerivAt (phaseDot a) (2 * phaseDet a θ) θ := by
  unfold phaseDot phaseDet
  convert ((hasDerivAt_cos θ).pow 2).add (((hasDerivAt_sin θ).pow 2).const_mul a) using 1
  ring

private theorem phaseDet_deriv (a θ : ℝ) :
    HasDerivAt (phaseDet a) ((a-1) * (cos θ ^ 2 - sin θ ^ 2)) θ := by
  unfold phaseDet
  convert ((hasDerivAt_sin θ).const_mul (a-1)).mul (hasDerivAt_cos θ) using 1
  ring

private theorem jump_algebra {d n r : ℝ} (hd : 0 < d) :
    1 + 1 / (1 + (n/d)^2) * ((r*d - n*(2*n)) / d^2) =
      (d^2 - n^2 + r*d) / (d^2 + n^2) := by
  have hu : 0 < 1 + (n/d)^2 := by positivity
  have hv : 0 < d^2 + n^2 := by positivity
  field_simp
  ring

/-- Angular derivative of the interface rescaling (cos θ, a sin θ). -/
theorem phaseJump_deriv {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    HasDerivAt (phaseJump a) (a / phaseDot (a^2) θ) θ := by
  have hd := phaseDot_pos ha θ
  have h := (hasDerivAt_id' θ).add
    (((phaseDet_deriv a θ).div (phaseDot_deriv a θ) hd.ne').arctan)
  have num : phaseDot a θ ^ 2 - phaseDet a θ ^ 2 +
      (a-1) * (cos θ ^ 2 - sin θ ^ 2) * phaseDot a θ = a := by
    calc
      _ = a * (cos θ ^ 2 + sin θ ^ 2)^2 := by unfold phaseDot phaseDet; ring
      _ = a := by rw [cos_sq_add_sin_sq, one_pow, mul_one]
  have den : phaseDot a θ ^ 2 + phaseDet a θ ^ 2 = phaseDot (a^2) θ := by
    calc
      _ = (cos θ ^ 2 + sin θ ^ 2) * phaseDot (a^2) θ := by unfold phaseDot phaseDet; ring
      _ = _ := by rw [cos_sq_add_sin_sq, one_mul]
  rw [jump_algebra hd, num, den] at h
  exact h

theorem phaseJump_strict {a : ℝ} (ha : 0 < a) : StrictMono (phaseJump a) := by
  apply strictMono_of_deriv_pos
  intro θ
  rw [(phaseJump_deriv ha θ).deriv]
  exact div_pos ha (phaseDot_pos (pow_pos ha 2) θ)
theorem phaseJump_vector {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b * cos (phaseJump a θ) = cos θ ∧
      b * sin (phaseJump a θ) = a * sin θ := by
  have hd := phaseDot_pos ha θ
  have hs : 0 < √(1 + (phaseDet a θ / phaseDot a θ)^2) := by positivity
  refine ⟨phaseDot a θ * √(1 + (phaseDet a θ / phaseDot a θ)^2), mul_pos hd hs, ?_, ?_⟩
  · rw [phaseJump, cos_add, cos_arctan, sin_arctan]
    have he : phaseDot a θ * cos θ - phaseDet a θ * sin θ = cos θ := by
      calc
        _ = (cos θ ^ 2 + sin θ ^ 2) * cos θ := by unfold phaseDot phaseDet; ring
        _ = cos θ := by rw [cos_sq_add_sin_sq, one_mul]
    convert he using 1
    field_simp
    ring
  · rw [phaseJump, sin_add, cos_arctan, sin_arctan]
    have he : phaseDot a θ * sin θ + phaseDet a θ * cos θ = a * sin θ := by
      calc
        _ = (cos θ ^ 2 + sin θ ^ 2) * (a * sin θ) := by unfold phaseDot phaseDet; ring
        _ = a * sin θ := by rw [cos_sq_add_sin_sq, one_mul]
    convert he using 1
    field_simp
    ring

/-- For the pair (u', t√ρ u), propagation across a constant layer is rotation. -/
def rotateState (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1*cos θ - v.2*sin θ, v.1*sin θ + v.2*cos θ)

theorem rotate_direction (b θ α : ℝ) :
    rotateState α (b*cos θ, b*sin θ) = (b*cos (θ+α), b*sin (θ+α)) := by
  rw [rotateState, cos_add, sin_add]
  apply Prod.ext <;> dsimp <;> ring

/-- The explicit propagated pair solves u'' = -ω²u on a constant layer. -/
theorem rotate_ode (v : ℝ × ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    HasDerivAt (fun z => (rotateState (ω*z) v).2 / ω) (rotateState (ω*s) v).1 s ∧
    HasDerivAt (fun z => (rotateState (ω*z) v).1)
      (-(ω^2) * ((rotateState (ω*s) v).2 / ω)) s := by
  have h := (hasDerivAt_id' s).const_mul ω
  dsimp only [rotateState]
  constructor
  · convert (((h.sin.const_mul v.1).add (h.cos.const_mul v.2)).div_const ω) using 1
    field_simp
    ring
  · convert ((h.cos.const_mul v.1).sub (h.sin.const_mul v.2)) using 1
    field_simp
    ring

end StringArc.Witness
