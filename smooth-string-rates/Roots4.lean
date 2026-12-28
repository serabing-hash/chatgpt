import Shoot4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

variable {f : ℝ → ℝ}
lemma Ray.lower (h : Well ρ c) (r : Ray ρ c t f) (pt : 0 ≤ t) :
    t*min 1 (ρ c)*c ≤ f c := by
  have sub : Icc 0 c ⊆ Icc 0 (2*c) := Icc_subset_Icc_right (by linarith [h.center])
  have z := (convex_Icc (0:ℝ) c).mul_sub_le_image_sub_of_le_deriv
    (r.ct.mono sub) (fun x hx => (r.2 x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (C:=t*min 1 (ρ c)) (by
      intro x hx
      have a := interior_subset hx
      rw [(r.2 x (sub a)).deriv,velDot]
      apply mul_le_mul_of_nonneg_left _ pt
      have g := h.left.antitoneOn a (show c ∈ Icc 0 c from ⟨h.center.le,le_rfl⟩) a.2
      let m := min 1 (ρ c)
      have l : m ≤ ρ x := (min_le_right _ _).trans g
      have b : m ≤ 1 := min_le_left _ _
      unfold phaseDot
      change m ≤ _
      linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (sin (f x))),
        mul_le_mul_of_nonneg_right b (sq_nonneg (cos (f x))),
        congrArg (fun z => m*z) (sin_sq_add_cos_sq (f x)) |>.trans (mul_one m)])
    0 ⟨le_rfl,h.center.le⟩ c ⟨h.center.le,le_rfl⟩ h.center.le
  simpa [r.1] using z

structure Shots (ρ : ℝ → ℝ) (c : ℝ) (F : ℝ → ℝ → ℝ) (T : ℕ → ℝ) : Prop where
  ray : ∀ t, Ray ρ c t (F t)
  order : StrictMono T
  atZero : T 0 = 0
  hit : ∀ j, F (T j) c = j * H

theorem shooting (h : Well ρ c) : ∃ F T, Shots ρ c F T := by
  choose F r using hasRay h
  have mono : StrictMono (fun t => F t c) := fun _ _ lt => shootLT h (r _) (r _) lt
  have z : F 0 c = 0 := by
    have m := (r 0).ct
    have a : ∀ x ∈ Icc 0 (2*c), HasDerivAt (F 0) 0 x := fun x hx => by
      simpa [vel] using (r 0).2 x hx
    have D := (convex_Icc (0:ℝ) (2*c)).mul_sub_le_image_sub_of_le_deriv m
      (fun x hx => (a x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (C:=0) (fun x hx => (a x (interior_subset hx)).deriv.ge) 0 (zeroIn h) c (midIn h) h.center.le
    have E := (convex_Icc (0:ℝ) (2*c)).image_sub_le_mul_sub_of_deriv_le m
      (fun x hx => (a x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (C:=0) (fun x hx => (a x (interior_subset hx)).deriv.le) 0 (zeroIn h) c (midIn h) h.center.le
    linarith [(r 0).1]
  have get (j : ℕ) : ∃ t, F t c = j * H := by
    have pc := h.center
    have p := lt_min (show (0:ℝ)<1 by norm_num) (h.pos c)
    let t := j * H / (min 1 (ρ c)*c)
    have pt : 0 ≤ t := by unfold t;have := hp;positivity
    have l := Ray.lower h (r t) pt
    rw [mul_assoc,show t * (min 1 (ρ c)*c) = j*H from div_mul_cancel₀ _ (mul_pos p pc).ne'] at l
    obtain ⟨x,_,e⟩ := intermediate_value_Icc pt (shootCont h r).continuousOn
      (show (j:ℝ)*H ∈ Icc (F 0 c) (F t c) from ⟨z.le.trans (mul_nonneg (Nat.cast_nonneg _) hp.le),l⟩)
    exact ⟨x,e⟩
  choose T hit using get
  refine ⟨F,T,r,?_,mono.injective ((hit 0).trans (by simpa using z.symm)),hit⟩
  intro i j lt
  apply mono.lt_iff_lt.mp
  dsimp only
  rw [hit,hit]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast lt) hp

lemma Shots.positive {F T} (s : Shots ρ c F T) {j : ℕ} (p : 0 < j) : 0 < T j :=
  s.atZero.symm.trans_lt (s.order p)

end Rate
