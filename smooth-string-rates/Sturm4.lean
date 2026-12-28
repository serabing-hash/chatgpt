import Rebuild
import Roots4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

variable {f u v a b : ℝ → ℝ}
lemma flat4 (h : Well ρ c) (p : ∀ x ∈ Icc 0 (2*c), HasDerivAt f 0 x)
    {x : ℝ} (hx : x ∈ Icc 0 (2*c)) : f x = f 0 := by
  have m : ContinuousOn f (Icc 0 (2*c)) := fun y hy => (p y hy).continuousAt.continuousWithinAt
  have d : DifferentiableOn ℝ f (interior (Icc 0 (2*c))) :=
    fun y hy => (p y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have l := (convex_Icc (0:ℝ) (2*c)).mul_sub_le_image_sub_of_le_deriv m d
    (C:=0) (fun y hy => (p y (interior_subset hy)).deriv.ge) 0 (zeroIn h) x hx hx.1
  have r := (convex_Icc (0:ℝ) (2*c)).image_sub_le_mul_sub_of_deriv_le m d
    (C:=0) (fun y hy => (p y (interior_subset hy)).deriv.le) 0 (zeroIn h) x hx hx.1
  linarith

lemma wronskian (h : Well ρ c) (r : Sol ρ c t u v) (s : Sol ρ c t a b)
    {x : ℝ} (hx : x ∈ Icc 0 (2*c)) : u x*b x-v x*a x = u 0*b 0-v 0*a 0 := by
  refine flat4 (f:=fun x => u x*b x-v x*a x) h ?_ hx
  intro y hy
  obtain ⟨l,g⟩ := r y hy
  obtain ⟨m,n⟩ := s y hy
  convert (l.mul n).sub (g.mul m) using 1
  ring

lemma noDouble (h : Well ρ c) (r : Sol ρ c t u v) (u0 : u 0 = 0)
    (nz : ∃ x ∈ Icc 0 (2*c), u x ≠ 0) : v 0 ≠ 0 := by
  intro v0
  obtain ⟨x,hx,n⟩ := nz
  obtain ⟨K,b⟩ := isCompact_Icc (a:=(0:ℝ)) (b:=2*c) |>.exists_bound_of_continuousOn
    ((continuous_const.sub (continuous_const.mul h.smooth.continuous) :
      Continuous (fun z => 1-t^2*ρ z)).continuousOn)
  let E := fun z => u z ^ 2 + v z ^ 2
  let D := fun z => (1-t^2*ρ z)*(2*u z*v z)
  have p (z : ℝ) (hz : z ∈ Icc 0 (2*c)) : HasDerivAt E (D z) z := by
    obtain ⟨i,j⟩ := r z hz
    convert (i.pow 2).add (j.pow 2) using 1
    unfold D;ring
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f:=E) (f':=D)
    (δ:=0) (ε:=0) (K:=K) (a:=0) (b:=2*c)
    (fun y hy => (p y hy).continuousAt.continuousWithinAt)
    (fun y hy => (p y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
    (by simp [E,u0,v0]) (by
      intro y hy
      have l := b y (Ico_subset_Icc_self hy)
      unfold D E
      rw [add_zero,norm_mul]
      apply mul_le_mul l _ (norm_nonneg _) ((norm_nonneg _).trans l)
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (sq_nonneg (u y)) (sq_nonneg (v y))),abs_le]
      constructor <;> linarith [sq_nonneg (u y-v y),sq_nonneg (u y+v y)]) x hx
  rw [gronwallBound_ε0_δ0] at g
  have a1 := (norm_le_zero_iff.mp g)
  unfold E at a1
  linarith [sq_pos_of_ne_zero n,sq_nonneg (v x)]

lemma reflect (h : Well ρ c) (r : Ray ρ c t f) (n : ℕ)
    (x : ℝ) (hx : x ∈ Icc 0 (2*c)) :
    HasDerivAt (fun y => n*π - f (2*c-y)) (vel ρ t x (n*π-f (2*c-x))) x := by
  have z := r.2 (2*c-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  convert (z.comp x ((hasDerivAt_id' x).const_sub (2*c))).const_sub (n*π) using 1
  dsimp only
  have sq : ((-1:ℝ)^n)^2 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];simp
  simp [vel,h.symm x,sin_nat_mul_pi_sub,mul_pow,sq]

lemma mirror (h : Well ρ c) (r : Ray ρ c t f) (n : ℕ) :
    f (2*c) = n*π ↔ f c = n*H := by
  obtain ⟨M,bx⟩ := box h
  let K : ℝ≥0 := ⟨|t| *M,mul_nonneg (abs_nonneg _) bx.m.le⟩
  let g := fun x => n*π-f (2*c-x)
  have lip (x : ℝ) (hx : x ∈ Icc 0 (2*c)) : LipschitzOnWith K (vel ρ t x) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z y
    rw [Real.dist_eq,Real.dist_eq]
    exact velLip bx t (enlarge hx) z y
  have cont : ContinuousOn g (Icc 0 (2*c)) :=
    fun x hx => (reflect h r n x hx).continuousAt.continuousWithinAt
  constructor
  · intro e
    have z : f 0 = g 0 := by simp [g,r.1,e]
    have a1 := ODE_solution_unique_of_mem_Icc_right (v:=vel ρ t) (s:=fun _ => univ)
      (fun x hx => lip x (Ico_subset_Icc_self hx)) r.ct
      (fun x hx => (r.2 x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (fun _ _ => trivial)
      cont (fun x hx => (reflect h r n x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun _ _ => trivial) z (midIn h)
    unfold g at a1
    rw [show 2*c-c=c by ring] at a1
    unfold H;linarith
  · intro e
    have z : f c = g c := by unfold g;rw [show 2*c-c=c by ring];unfold H at e;linarith
    have a1 := ODE_solution_unique_of_mem_Icc (v:=vel ρ t) (s:=fun _ => univ)
      (fun x hx => lip x (Ioo_subset_Icc_self hx)) (show c ∈ Ioo 0 (2*c) from
        ⟨h.center,by linarith [h.center]⟩) r.ct
      (fun x hx => r.2 x (Ioo_subset_Icc_self hx)) (fun _ _ => trivial)
      cont (fun x hx => reflect h r n x (Ioo_subset_Icc_self hx)) (fun _ _ => trivial) z (endIn h)
    simpa [g,r.1] using a1

end Rate

