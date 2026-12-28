import Smooth4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

theorem makeWell (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (n : ℕ) : ∃ c ρ, Well ρ c ∧ Tiles q d e n ρ 1 c := by
  obtain ⟨c,f,η,h,pa,get⟩ := buildRaw pq sq pd pe se n zero_lt_one
  have pc := h.pc
  let A := η/c^2
  have p : 0 < A := by unfold A;positivity
  let ρ := fun x => f x+f (2*c-x)-f c+A*(c-x)^2
  have sm : ContDiff ℝ ∞ ρ :=
    ((h.sm.add (h.sm.comp (contDiff_const.sub contDiff_id))).sub contDiff_const).add
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))
  have sy (x) : ρ (2*c-x) = ρ x := by
    unfold ρ;rw [show 2*c-(2*c-x)=x by ring];ring
  have l (x) (hx : x ≤ c) : ρ x = f x + A*(c-x)^2 := by
    unfold ρ
    rw [h.after (2*c-x) (by linarith),add_sub_cancel_right]
  have pos (x) (hx : x ≤ c) : 0 < ρ x := by
    rw [l x hx];exact add_pos_of_pos_of_nonneg (h.pos _) (by positivity)
  have dec : StrictAntiOn ρ (Icc 0 c) := by
    intro x hx y hy lt
    rw [l _ hx.2,l _ hy.2]
    exact add_lt_add_of_le_of_lt (h.ant lt.le)
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith : c-y < c-x)
        (sub_nonneg.mpr hy.2) (by decide : (2:ℕ) ≠ 0)) p)
  refine ⟨c,ρ,⟨pc,sm,?_,sy,dec,?_⟩,get _ ?_⟩
  · intro x
    rcases le_total x c with hx|hx
    · exact pos x hx
    · rw [←sy x];exact pos _ (by linarith)
  · intro x hx y hy lt
    rw [←sy x,←sy y]
    exact dec ⟨by linarith [hy.2],by linarith [hy.1]⟩
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)
  · intro x hx
    rw [l x hx.2]
    have ub : (c-x)^2 ≤ c^2 := pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) _
    refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ?_⟩
    exact (mul_le_mul_of_nonneg_left ub p.le).trans_eq (div_mul_cancel₀ _ (by positivity))

end Rate

