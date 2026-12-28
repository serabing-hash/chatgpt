import Smooth4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

variable {f : ℝ → ℝ} {L : ℝ}
def Spin (ρ f : ℝ → ℝ) (w t c : ℝ) :=
  ∀ x ∈ Icc 0 c, HasDerivAt f (t*w*phaseDot (ρ x/w^2) (f x)) x

lemma scaleDot (z R : ℝ) (pw : 0 < w) (pq : 0 < q) :
    phaseDot (R/(q*w)^2) (phaseJump q z) * phaseDot (q^2) z =
    phaseDot (R/w^2) z := by
  obtain ⟨b,p,u,v⟩ := phaseJump_vector pq z
  have g : phaseDot (q^2) z = b^2 := by
    unfold phaseDot
    calc
      _ = (b*cos (phaseJump q z))^2+(b*sin (phaseJump q z))^2 := by rw [u,v];ring
      _ = b^2 := by linear_combination b^2*(cos_sq_add_sin_sq (phaseJump q z))
  rw [g]
  unfold phaseDot
  calc
    _ = (b*cos (phaseJump q z))^2 + R/(q*w)^2*(b*sin (phaseJump q z))^2 := by ring
    _ = _ := by rw [u,v];field_simp;ring

lemma shiftSpin (pw : 0 < w) (pq : 0 < q) (s : Spin ρ f w t c) (pl : 0 < L) :
    Spin (fun x => ρ (L+x)) (fun x => phaseJump q (f (L+x))) (q*w) t (c-L) := by
  intro x hx
  have u := s (L+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  convert (phaseJump_deriv pq _).comp x (u.comp x ((hasDerivAt_id' x).const_add L)) using 1
  dsimp only
  have z := (phaseDot_pos (sq_pos_of_pos pq) (f (L+x))).ne'
  rw [←scaleDot _ _ pw pq]
  field_simp
  ring

lemma sandwich {a b A B : ℝ} (ab : a ≤ b) {D : ℝ → ℝ}
    (p : ∀ x ∈ Icc a b, HasDerivAt f (D x) x)
    (h : ∀ x ∈ Icc a b, A ≤ D x ∧ D x ≤ B) :
    A*(b-a) ≤ f b-f a ∧ f b-f a ≤ B*(b-a) := by
  have m : ContinuousOn f (Icc a b) := fun y hy => (p y hy).continuousAt.continuousWithinAt
  have d : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun y hy => (p y (interior_subset hy)).differentiableAt.differentiableWithinAt
  exact ⟨(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv m d
    (fun y hy => by rw [(p y (interior_subset hy)).deriv];exact (h y (interior_subset hy)).1)
    a ⟨le_rfl,ab⟩ b ⟨ab,le_rfl⟩ ab,
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le m d
    (fun y hy => by rw [(p y (interior_subset hy)).deriv];exact (h y (interior_subset hy)).2)
    a ⟨le_rfl,ab⟩ b ⟨ab,le_rfl⟩ ab⟩

lemma dotClose {R z ε : ℝ} (h : |R-1| ≤ ε) :
    1-ε ≤ phaseDot R z ∧ phaseDot R z ≤ 1+ε := by
  have l : |(R-1)*sin z^2| ≤ ε := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (sin z))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one z)).trans h
  have g := abs_le.mp l
  unfold phaseDot
  constructor <;> linarith [sin_sq_add_cos_sq z]

lemma passLayer (pw : 0 < w) (pt : 0 < t) (pe : 0 < e) (se : e ≤ 1)
    (pd : 0 < d) (s : Spin ρ f w t (d*H/w)) (l : Layer ρ w (d*H/w) e) :
    f 0/H+d*((1-e)*t) ≤ f (d*H/w)/H ∧ f (d*H/w)/H ≤ f 0/H+d*((1+e)*t) := by
  let L := d*H/w
  let a := (1-e/2)*L
  have pL : 0 < L := div_pos (mul_pos pd hp) pw
  have pa : 0 ≤ a := mul_nonneg (by linarith) pL.le
  have al : a ≤ L := mul_le_of_le_one_left pL.le (by linarith)
  have m := sandwich (f:=f) (D:=fun x => t*w*phaseDot (ρ x/w^2) (f x))
    (A:=t*w*(1-e/2)) (B:=t*w*(1+e/2)) pa
    (fun x hx => s x ⟨hx.1,hx.2.trans al⟩) (by
      intro x hx
      have g := dotClose (z:=f x) ((l x ⟨hx.1,hx.2.trans al⟩).2 hx.2)
      exact ⟨mul_le_mul_of_nonneg_left g.1 (by positivity),mul_le_mul_of_nonneg_left g.2 (by positivity)⟩)
  have n := sandwich (f:=f) (D:=fun x => t*w*phaseDot (ρ x/w^2) (f x))
    (A:=t*w*(1-1)) (B:=t*w*(1+1)) al
    (fun x hx => s x ⟨pa.trans hx.1,hx.2⟩) (by
      intro x hx
      have g := dotClose (z:=f x) (l x ⟨pa.trans hx.1,hx.2⟩).1
      exact ⟨mul_le_mul_of_nonneg_left g.1 (by positivity),mul_le_mul_of_nonneg_left g.2 (by positivity)⟩)
  have ec : t*w*(e/2)*a ≤ t*w*(e/2)*L := mul_le_mul_of_nonneg_left al (by positivity)
  have z : (1-e/2)*L = a := rfl
  have v : t*w*L = t*d*H := by unfold L;field_simp;ring
  change f 0/H+d*((1-e)*t) ≤ f L/H ∧ f L/H ≤ f 0/H+d*((1+e)*t)
  have p := hp
  have u := congrArg (fun y => t*w*y) z
  have v' := congrArg (fun y => e*y) v
  dsimp only at u v'
  constructor <;> field_simp <;> rw [div_le_div_iff_of_pos_right p] <;> linarith only [m.1,m.2,n.1,n.2,ec,u,v,v']

end Rate


