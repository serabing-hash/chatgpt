import Bracket
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

variable {A v η : ℝ} {f g : ℝ → ℝ}

lemma newFrame (pw : 0 < w) (pA : 0 < A) (s : Spin ρ f w t c) :
    Spin ρ (fun x => phaseJump A (f x)) (A*w) t c := by
  intro x hx
  convert (phaseJump_deriv pA _).comp x (s x hx) using 1
  have z := (phaseDot_pos (sq_pos_of_pos pA) (f x)).ne'
  rw [←scaleDot _ _ pw pA]
  field_simp
  ring

lemma tightLayer (pw : 0 < w) (pt : 0 < t) (pe : 0 < e) (se : e ≤ 1)
    (pd : 0 < d) (pA : 0 < A) (hA : A^2 = 1+e/2)
    (sf : Spin ρ f w t (d*H/w)) (sg : Spin ρ g (A*w) t (d*H/w))
    (l : Bands ρ w v (d*H/w) e η) :
    f 0/H+d*((1-e/2)*t) ≤ f (d*H/w)/H ∧ g (d*H/w)/H ≤ g 0/H+d*(A*t) := by
  let L := d*H/w
  let a := (1-e/2)*L
  have pL : 0 < L := div_pos (mul_pos pd hp) pw
  have pa : 0 ≤ a := mul_nonneg (by linarith) pL.le
  have al : a ≤ L := mul_le_of_le_one_left pL.le (by linarith)
  have low (x) (hx : x ∈ Icc 0 L) : 0 ≤ ρ x := by
    apply le_trans _ (l x hx).1
    split <;> positivity
  have high (x) (hx : x ∈ Icc 0 L) : ρ x ≤ (1+e/2)*w^2 :=
    (l x hx).2.1.trans (l x hx).2.2
  have bh (x) (hx : x ∈ Icc 0 L) : 0 ≤ phaseDot (ρ x/w^2) (f x) ∧
      phaseDot (ρ x/w^2) (f x) ≤ 2 := by
    have nn := div_nonneg (low x hx) (sq_nonneg w)
    have ub := (div_le_iff₀ (sq_pos_of_pos pw)).mpr (high x hx)
    have h := dotClose (z:=f x) (R:=ρ x/w^2) (ε:=1) (abs_le.mpr ⟨by linarith,by linarith⟩)
    constructor <;> linarith [h.1,h.2]
  have m := sandwich (f:=f) (D:=fun x => t*w*phaseDot (ρ x/w^2) (f x))
    (A:=t*w) (B:=t*w*2) pa
    (fun x hx => sf x ⟨hx.1,hx.2.trans al⟩) (by
      intro x hx
      have h : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans al⟩
      have lc := (l x h).1
      rw [if_pos hx.2] at lc
      have u : 1 ≤ ρ x/w^2 := (le_div_iff₀ (sq_pos_of_pos pw)).mpr (by simpa using lc)
      refine ⟨le_mul_of_one_le_right (by positivity) ?_,mul_le_mul_of_nonneg_left (bh x h).2 (by positivity)⟩
      unfold phaseDot
      linarith [mul_le_mul_of_nonneg_right u (sq_nonneg (sin (f x))),sin_sq_add_cos_sq (f x)])
  have n := sandwich (f:=f) (D:=fun x => t*w*phaseDot (ρ x/w^2) (f x))
    (A:=0) (B:=t*w*2) al (fun x hx => sf x ⟨pa.trans hx.1,hx.2⟩) (by
      intro x hx
      have h := bh x ⟨pa.trans hx.1,hx.2⟩
      exact ⟨mul_nonneg (by positivity) h.1,mul_le_mul_of_nonneg_left h.2 (by positivity)⟩)
  have r := sandwich (f:=g) (D:=fun x => t*(A*w)*phaseDot (ρ x/(A*w)^2) (g x))
    (A:=0) (B:=t*(A*w)) pL.le sg (by
      intro x hx
      have nn := div_nonneg (low x hx) (sq_nonneg (A*w))
      have u : ρ x/(A*w)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr
        (by rw [one_mul,mul_pow,hA];exact high x hx)
      unfold phaseDot
      refine ⟨by positivity,mul_le_of_le_one_right (by positivity) ?_⟩
      linarith [mul_le_mul_of_nonneg_right u (sq_nonneg (sin (g x))),sin_sq_add_cos_sq (g x)])
  change f 0/H+d*((1-e/2)*t) ≤ f L/H ∧ g L/H ≤ g 0/H+d*(A*t)
  have h := hp
  have u : t*w*a = d*((1-e/2)*t)*H := by unfold a L;field_simp;ring
  have y : t*(A*w)*L = d*(A*t)*H := by unfold L;field_simp;ring
  constructor
  · rw [le_div_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne'];linarith only [m.1,n.1,u]
  · rw [div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne'];linarith only [r.2,y]
end Rate
