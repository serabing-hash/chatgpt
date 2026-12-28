import MinMax
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

variable {s h : ℝ}
lemma moveInt (ps : 0 < s) (i : IntervalIntegrable g volume (s*c+h) (s*d+h)) :
    IntervalIntegrable (fun t => g (s*t+h)) volume c d := by
  have l := (i.comp_add_right h).comp_mul_left s
  simpa only [add_sub_cancel_right,mul_div_cancel_left₀ _ ps.ne'] using l

theorem affinePath (_p : c < d) (ps : 0 < s) (w : Path f g (s*c+h) (s*d+h)) :
    Path (fun t => f (s*t+h)) (fun t => s*g (s*t+h)) c d ∧
    en (fun t => s*g (s*t+h)) c d = s*en g (s*c+h) (s*d+h) := by
  have i := moveInt ps w.int
  have k := moveInt ps w.sq
  have e : (fun t => (s*g (s*t+h))^2) = fun t => s^2*g (s*t+h)^2 := by
    funext x;rw [mul_pow]
  refine ⟨⟨?_,i.const_mul _,by rw [e];exact k.const_mul _,?_⟩,?_⟩
  · exact w.ct.comp (continuousOn_const.mul continuousOn_id |>.add continuousOn_const)
      (fun t ht => ⟨add_le_add (mul_le_mul_of_nonneg_left ht.1 ps.le) le_rfl,
        add_le_add (mul_le_mul_of_nonneg_left ht.2 ps.le) le_rfl⟩)
  · intro x y l j r
    rw [intervalIntegral.integral_const_mul,integral_comp_mul_add g ps.ne',smul_eq_mul,
      mul_inv_cancel_left₀ ps.ne']
    exact w.diff _ _ (by nlinarith) (by nlinarith) (by nlinarith)
  · unfold en
    rw [e,intervalIntegral.integral_const_mul,integral_comp_mul_add (fun t => g t^2) ps.ne',
      smul_eq_mul,sq,mul_assoc,mul_inv_cancel_left₀ ps.ne']

lemma openChange (p : a ≤ b) (e : EqOn f g (Ioo a b)) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le p]
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ b from by rw [ae_iff];simp] with x hx h
  exact e ⟨h.1,lt_of_le_of_ne h.2 hx⟩

theorem affineMass {σ : ℝ → ℝ} (p : c < d) (ps : 0 < s)
    (matchW : ∀ t ∈ Ioo c d, σ t = ρ (s*t+h)) :
    mass σ (fun t => f (s*t+h)) c d = s⁻¹*mass ρ f (s*c+h) (s*d+h) := by
  unfold mass
  rw [←smul_eq_mul,←integral_comp_mul_add (fun x => ρ x*f x^2) ps.ne']
  apply openChange p.le
  intro t ht
  simp only [matchW t ht]

-- Layerwise transport of every trial frame, including nonzero traces.
def Transfer (ρ σ : ℝ → ℝ) (a b c d L : ℝ) :=
  ∀ (j : ℕ) (A B : Frame j), ∃ C D : Frame j,
    C c = A a ∧ C d = A b ∧
    ∀ z, Path (val A z) (val B z) a b →
      Path (val C z) (val D z) c d ∧ en (val D z) c d ≤ L*en (val B z) a b ∧
      mass ρ (val A z) a b ≤ L*mass σ (val C z) c d

lemma massNN (w : Weight ρ a b) (p : a ≤ b) :
    0 ≤ mass ρ f a b := intervalIntegral.integral_nonneg p
      (fun t ht => mul_nonneg (w.pos t ht).le (sq_nonneg _))

theorem moveFrame {σ : ℝ → ℝ} (p : c < d) (ps : 0 < s) (l : s*c+h = a) (r : s*d+h = b)
    (w : Weight ρ a b) (matchW : ∀ t ∈ Ioo c d, σ t = ρ (s*t+h)) (bd : s ≤ L) :
    Transfer ρ σ a b c d L := by
  subst a b
  intro j A B
  refine ⟨fun x => A (s*x+h),fun x => s • B (s*x+h),rfl,rfl,?_⟩
  intro z hz
  obtain ⟨ct,eq⟩ := affinePath p ps hz
  have ab : s*c+h ≤ s*d+h := by nlinarith
  refine ⟨ct,eq.le.trans (mul_le_mul_of_nonneg_right bd
    (intervalIntegral.integral_nonneg ab (fun _ _ => sq_nonneg _))),?_⟩
  change _ ≤ L*mass σ (fun t => val A z (s*t+h)) c d
  rw [affineMass p ps matchW,←mul_assoc,←div_eq_mul_inv]
  exact le_mul_of_one_le_left (massNN w ab) ((one_le_div ps).mpr bd)
end Rate.Variation
