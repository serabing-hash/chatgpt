import Polar
import Mathlib.Analysis.ODE.PicardLindelof
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

lemma hasRay (h : Well ρ c) (t : ℝ) : ∃ f, Ray ρ c t f := by
  obtain ⟨M,b⟩ := box h
  have pc := h.center
  have pm := b.m
  let A := |t| *(1+M)
  let K : ℝ≥0 := ⟨|t| *M,by positivity⟩
  have pl : IsPicardLindelof (vel ρ t) (-1) 0 (2*c+1) 0 K
      (A*max (2*c+1-0) (0-(-1))) A := by
    constructor
    · exact ⟨by norm_num,by linarith⟩
    · unfold A;positivity
    · intro x hx
      refine LipschitzWith.lipschitzOnWith ?_
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro z y
      rw [Real.dist_eq, Real.dist_eq]
      exact velLip b t hx z y
    · intro z _
      exact (continuous_const.mul (continuous_const.add
        ((h.smooth.continuous.sub continuous_const).mul continuous_const))).continuousOn
    · intro x hx z _
      rw [Real.norm_eq_abs];exact velBd b t hx z
    · exact le_rfl
  obtain ⟨f,hf,p⟩ := pl.exists_forall_hasDerivWithinAt_Icc_eq 0
  refine ⟨f,hf,fun x hx => (p x (enlarge hx)).hasDerivAt ?_⟩
  exact Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])

variable {f g : ℝ → ℝ} {s : ℝ}
lemma Ray.ct (r : Ray ρ c t f) : ContinuousOn f (Icc 0 (2*c)) :=
  fun x hx => (r.2 x hx).continuousAt.continuousWithinAt

lemma Ray.inc (h : Well ρ c) (r : Ray ρ c t f) (pt : 0 < t) : StrictMonoOn f (Icc 0 (2*c)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) r.ct
  intro x hx
  rw [(r.2 x (interior_subset hx)).deriv,velDot]
  exact mul_pos pt (phaseDot_pos (h.pos x) _)

lemma zeroIn (h : Well ρ c) : (0:ℝ) ∈ Icc 0 (2*c) := ⟨le_rfl,by linarith [h.center]⟩
lemma midIn (h : Well ρ c) : c ∈ Icc 0 (2*c) := ⟨h.center.le,by linarith [h.center]⟩
lemma endIn (h : Well ρ c) : 2*c ∈ Icc 0 (2*c) := ⟨by linarith [h.center],le_rfl⟩

lemma shootLT (h : Well ρ c) (r : Ray ρ c t f) (u : Ray ρ c s g) (lt : t < s) :
    f c < g c := by
  have pv (x z : ℝ) : vel ρ t x z < vel ρ s x z := by
    rw [velDot,velDot];exact mul_lt_mul_of_pos_right lt (phaseDot_pos (h.pos x) _)
  have le : ∀ ⦃x⦄, x ∈ Icc 0 (2*c) → f x ≤ g x :=
    image_le_of_deriv_right_lt_deriv_boundary' (f':=fun x => vel ρ t x (f x))
      (B':=fun x => vel ρ s x (g x)) r.ct
      (fun x hx => (r.2 x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (r.1.trans u.1.symm).le u.ct
      (fun x hx => (u.2 x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun x _ e => by dsimp only;rw [e];exact pv x _)
  refine lt_of_le_of_ne (le (midIn h)) ?_
  intro eq
  have loc : IsLocalMax (fun x => f x-g x) c := by
    filter_upwards [Icc_mem_nhds h.center (show c < 2*c by linarith [h.center])] with x hx
    exact show f x-g x ≤ f c-g c by linarith [le hx]
  have v := loc.deriv_eq_zero
  rw [((r.2 c (midIn h)).sub (u.2 c (midIn h))).deriv,eq] at v
  linarith [pv c (g c)]

lemma shootCont (h : Well ρ c) {F : ℝ → ℝ → ℝ} (ray : ∀ t, Ray ρ c t (F t)) :
    Continuous (fun t => F t c) := by
  obtain ⟨M,b⟩ := box h
  apply continuous_iff_continuousAt.mpr
  intro t
  have est (s : ℝ) : ‖F t c - F s c‖ ≤ gronwallBound 0 (|t| *M) (|t-s| *(1+M)) c := by
    have w := norm_le_gronwallBound_of_norm_deriv_right_le
      (f':=fun x => vel ρ t x (F t x)-vel ρ s x (F s x)) (δ:=0) (K:=|t| *M) (ε:=|t-s| *(1+M))
      ((ray t).ct.sub (ray s).ct)
      (fun x hx => (((ray t).2 x (Ico_subset_Icc_self hx)).sub
        ((ray s).2 x (Ico_subset_Icc_self hx))).hasDerivWithinAt)
      (by simp [(ray t).1,(ray s).1]) (by
        intro x hx
        have hx' := enlarge (Ico_subset_Icc_self hx)
        dsimp only
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have e := velBd b (t-s) hx' (F s x)
        rw [show vel ρ (t-s) x (F s x) = vel ρ t x (F s x)-vel ρ s x (F s x) by
          unfold vel;ring] at e
        exact (abs_sub_le _ (vel ρ t x (F s x)) _).trans
          (add_le_add (velLip b t hx' _ _) e)) c (midIn h)
    simpa using w
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have p : Continuous (fun s => gronwallBound 0 (|t| *M) (|t-s| *(1+M)) c) :=
    (gronwallBound_continuous_ε 0 (|t| *M) c).comp
      ((continuous_const.sub continuous_id).abs.mul continuous_const)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => (norm_sub_rev _ _).le.trans (est s)) ?_
  simpa [ContinuousAt,gronwallBound_ε0_δ0] using p.continuousAt (x:=t)

end Rate

