import Link4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

def unitDensity (ρ : ℝ → ℝ) (c x : ℝ) := (2*c)^2 * ρ (2*c*x)
lemma normalized (h : Well ρ c) : Well (unitDensity ρ c) (1/2) := by
  have pc := h.center
  have p : 0 < 2*c := by positivity
  constructor
  · norm_num
  · exact contDiff_const.mul (h.smooth.comp (contDiff_const.mul contDiff_id))
  · intro x;exact mul_pos (sq_pos_of_pos p) (h.pos _)
  · intro x
    unfold unitDensity
    rw [show 2*c*(2*(1/2)-x)=2*c-2*c*x by ring,h.symm]
  · intro x hx y hy lt
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos p)
    apply h.left _ _ (mul_lt_mul_of_pos_left lt p)
    · exact ⟨mul_nonneg p.le hx.1,by linarith [mul_le_mul_of_nonneg_left hx.2 p.le]⟩
    · exact ⟨mul_nonneg p.le hy.1,by linarith [mul_le_mul_of_nonneg_left hy.2 p.le]⟩
  · intro x hx y hy lt
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos p)
    apply h.right _ _ (mul_lt_mul_of_pos_left lt p)
    · exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 p.le],by linarith [mul_le_mul_of_nonneg_left hx.2 p.le]⟩
    · exact ⟨by linarith [mul_le_mul_of_nonneg_left hy.1 p.le],by linarith [mul_le_mul_of_nonneg_left hy.2 p.le]⟩

lemma unitRay (h : Well ρ c) {f : ℝ → ℝ} (r : Ray ρ c t f) :
    Ray (unitDensity ρ c) (1/2) t (fun x => phaseJump (2*c)⁻¹ (f (2*c*x))) := by
  have pc := h.center
  have p : 0 < 2*c := by positivity
  have pi := inv_pos.mpr p
  constructor
  · simp [r.1,phaseJump,phaseDet]
  intro x hx
  have g := r.2 (2*c*x) ⟨mul_nonneg p.le hx.1,by linarith [mul_le_mul_of_nonneg_left hx.2 p.le]⟩
  convert (phaseJump_deriv pi _).comp x (g.comp x ((hasDerivAt_id' x).const_mul (2*c))) using 1
  dsimp only
  rw [velDot,velDot]
  have a := scaleDot (f (2*c*x)) (ρ (2*c*x)) zero_lt_one pi
  rw [mul_one,one_pow,div_one,inv_pow,div_inv_eq_mul,mul_comm (ρ _)] at a
  rw [←inv_pow] at a
  unfold unitDensity
  rw [←a]
  have z := (phaseDot_pos (sq_pos_of_pos pi) (f (2*c*x))).ne'
  have aux (a b v t : ℝ) (pa : 0 < a) (pb : b ≠ 0) :
      t*v = a⁻¹/b*(t*(v*b)*(a*1)) := by field_simp;ring
  exact aux _ _ _ _ p z

theorem unitModel (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (b : Bool) (a : ℕ) : ∃ ρ T, Actual ρ (1/2) T ∧ Near T (freq b a q d) e := by
  obtain ⟨c,ρ,T,ac,br,⟨F,sh⟩,_⟩ := realization pq sq pd pe se b a
  refine ⟨unitDensity ρ c,T,sturm (normalized ac.well)
    (F:=fun t x => phaseJump (2*c)⁻¹ (F t (2*c*x))) ?_,br⟩
  refine ⟨fun t => unitRay ac.well (sh.ray t),sh.order,sh.atZero,?_⟩
  intro j
  rw [show 2*c*(1/2) = c by ring,sh.hit,fixes]

end Rate


