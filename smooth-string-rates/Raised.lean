import Envelope
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {η : ℝ} {n : ℕ}
def lifted (ρ : ℝ → ℝ) (η : ℝ) (x : ℝ) := ρ x + η
def liftW (η w : ℝ) := √(w^2+η)

lemma liftWeight (h : Weight ρ a b) (p : 0 < η) : Weight (lifted ρ η) a b :=
  ⟨h.int.add intervalIntegrable_const,fun x hx => add_pos (h.pos x hx) p,
    fun x hx => (h.right x hx).add continuousWithinAt_const⟩

lemma liftPlate (h : Plate ρ c a b w) (p : 0 < η) :
    Plate (lifted ρ η) c a b (liftW η w) := by
  have eq : liftW η w ^ 2 = w^2+η := Real.sq_sqrt (by positivity)
  exact ⟨fun x hx => by rw [lifted,h.left x hx,eq],fun x hx => by rw [lifted,h.right x hx,eq]⟩

lemma raiseTo (i : Stair ρ q d 0 c n w a a) (pq : 0 < q) (pw : 0 < w)
    (p : 0 < η) {j : ℕ} (pj : 0 < j)
    (ct : Continuous F) (mo : Monotone F) (z : F 0 = 0)
    (run : ∀ t, 0 < t → Arrive (lifted ρ η) c t a (liftW η w) (F t)) :
    ∃ t W, 0 < t ∧ 0 < W ∧ Arrive (lifted ρ η) c t c W j := by
  have ph := hp
  induction n generalizing a w F with
  | zero =>
    rw [Stair] at i
    have u := i.2.2.1
    have w1 : 0 < liftW η w := by unfold liftW;positivity
    let k := liftW η w*(c-a)/H
    have pk : 0 < k := div_pos (mul_pos w1 (sub_pos.mpr u)) ph
    let G := fun t => F t+t*k
    have cg : Continuous G := ct.add (continuous_id.mul continuous_const)
    have zg : G 0 = 0 := by simp [G,z]
    have px : 0 < (j:ℝ)/k := by positivity
    have bound : (j:ℝ) ≤ G (j/k) := by
      unfold G
      rw [div_mul_cancel₀ _ pk.ne']
      exact le_add_of_nonneg_left (z.ge.trans (mo px.le))
    have pos : (0:ℝ) < j := by positivity
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc px.le cg.continuousOn
      (show (j:ℝ) ∈ Icc _ _ from ⟨zg.le.trans pos.le,bound⟩)
    have pt : 0 < t := lt_of_le_of_ne ht.1 (by intro eq;rw [←eq,zg] at he;linarith)
    refine ⟨t,_,pt,w1,?_⟩
    have ar := fly (run t pt) pt w1 u (liftPlate i.2.2.2 p)
    rw [show F t+t*liftW η w*(c-a)/H=G t by unfold G k;ring,he] at ar
    exact ar
  | succ n ih =>
    rw [Stair] at i
    rw [show edge a w 0=a+H/w by simp [edge]] at i
    obtain ⟨_,u,_,tile,tail⟩ := i
    let X := a+H/w
    let k := liftW η w*(X-a)/H
    have w1 : 0 < liftW η w := by unfold liftW;positivity
    have w2 : 0 < liftW η (q*w) := by unfold liftW;positivity
    have pk : 0 < k := div_pos (mul_pos w1 (sub_pos.mpr u)) ph
    let R := liftW η (q*w)/liftW η w
    have pr := div_pos w2 w1
    let G := fun t => jump R (F t+t*k)
    apply ih tail (mul_pos pq pw) (F:=G)
    · exact (continuousJump pr).comp (ct.add (continuous_id.mul continuous_const))
    · exact fun _ _ h => (inc pr).monotone (add_le_add (mo h) (mul_le_mul_of_nonneg_right h pk.le))
    · simp [G,z,jump0]
    · intro t pt
      have ar := resetFrame (fly (run t pt) pt w1 u (liftPlate tile p)) pr
      rw [div_mul_cancel₀ _ w1.ne',show F t+t*liftW η w*(a+H/w-a)/H=F t+t*k by unfold k X;ring] at ar
      exact ar

theorem upperMinMax (i : Stair ρ q d 0 c n 1 0 0) (pq : 0 < q) (p : 0 < η)
    (ep : 0 < ρ (2*c-0)) (j : ℕ) (pj : 0 < j) :
    ∃ t, 0 < t ∧ IsLeast (levels (lifted ρ η) 0 (2*c) j) (t^2) := by
  obtain ⟨t,W,pt,pw,a⟩ := raiseTo i pq zero_lt_one p pj (F:=fun _ => 0)
    continuous_const (fun _ _ _ => le_rfl) rfl (fun _ _ => launch _ _ _ _)
  exact ⟨t,pt,stepRayleigh a i.start.2.1 pw pt pj (liftWeight (i.weight pq ep) p)⟩
end Rate.Variation
