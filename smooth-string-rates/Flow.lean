import Window
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

open Real
/-- Layer coordinate y in [0,1]. R is the density relative to the nominal layer.
    v is nominal optical length times frequency, in quarter turns. -/
def Segment (d v A Z : ℝ) : Prop :=
  ∃ θ R B E : ℝ → ℝ, θ 0 = A ∧ θ 1 = Z ∧ B 1 - B 0 ≤ d ∧
    ∀ y ∈ Set.Icc (0:ℝ) 1, HasDerivAt θ (v*(1+(R y-1)*sin (H*θ y)^2)) y ∧
      HasDerivAt B (E y) y ∧ |R y-1| ≤ E y

lemma endpoint {f f' : ℝ → ℝ}
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' y) y ∧ 0 ≤ f' y) : f 0 ≤ f 1 := by
  have g : MonotoneOn f (Set.Icc (0:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (h y hy).1.continuousAt.continuousWithinAt)
      (fun y hy => (h y (interior_subset hy)).1.differentiableAt.differentiableWithinAt)
      (fun y hy => by
        obtain ⟨e,l⟩ := h y (interior_subset hy)
        rw [e.deriv];exact l)
  exact g (by simp) (by simp) zero_le_one

lemma segmentBound {v A Z : ℝ} (hv : 0 ≤ v) (h : Segment d v A Z) :
    A+(1-d)*v ≤ Z ∧ Z ≤ A+(1+d)*v := by
  obtain ⟨θ,R,B,E,rfl,rfl,he,h⟩ := h
  let F (y : ℝ) := v*(1+(R y-1)*sin (H*θ y)^2)
  have err (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      -(v*E y) ≤ F y-v ∧ F y-v ≤ v*E y := by
    have h1 : |(R y-1)*sin (H*θ y)^2| ≤ E y := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (sin (H*θ y)))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sin_sq_le_one _)).trans (h y hy).2.2
    apply abs_le.mp
    rw [show F y-v=v*((R y-1)*sin (H*θ y)^2) by unfold F;ring,abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left h1 hv
  have low := endpoint (f:=fun y => θ y - v*(y-B y)) (f':=fun y => F y-v*(1-E y))
    (fun y hy => ⟨(h y hy).1.sub (((hasDerivAt_id' y).sub (h y hy).2.1).const_mul v),
      by dsimp only; linarith only [(err y hy).1]⟩)
  have hi := endpoint (f:=fun y => v*(y+B y)-θ y) (f':=fun y => v*(1+E y)-F y)
    (fun y hy => ⟨(((hasDerivAt_id' y).add (h y hy).2.1).const_mul v).sub (h y hy).1,
      by dsimp only; linarith only [(err y hy).2]⟩)
  dsimp only at low hi
  constructor <;> linarith only [low,hi,mul_le_mul_of_nonneg_left he hv]

def count (b : Bool) (a : ℕ) := if b then a+1 else a
def lastLen (b : Bool) (d : ℝ) := if b then d else 1
def Trajectory (b : Bool) (a : ℕ) (q d t : ℝ) (j : ℕ) : Prop :=
  ∃ z w : ℕ → ℝ, z 0 = 0 ∧
    (∀ i < count b a, Segment d t (z i) (w i) ∧ z (i+1) = jump q (w i)) ∧
    Segment d (lastLen b d*t) (z (count b a)) j

lemma compare {b : Bool} {a j : ℕ} (hq : 0 < q) (hd : 0 < d) (ht : 0 < t)
    (hj : 0 < j) (tr : Trajectory b a q d t j) :
    (1-d)*t ≤ freq b a q d j ∧ freq b a q d j ≤ (1+d)*t := by
  obtain ⟨z,w,hz,h,endh⟩ := tr
  have aux (n : ℕ) (hn : n ≤ count b a) :
      chain q ((1-d)*t) n ≤ z n ∧ z n ≤ chain q ((1+d)*t) n := by
    induction n with
    | zero => simp [chain,hz]
    | succ n ih =>
      obtain ⟨l,u⟩ := ih (by omega)
      obtain ⟨a1,a2⟩ := h n hn
      obtain ⟨f,g⟩ := segmentBound ht.le a1
      rw [chain,chain,a2]
      exact ⟨(inc hq).monotone (by linarith),(inc hq).monotone (by linarith)⟩
  have e := (root hq hd b a j hj).1
  have m := (regular hq hd b a).2.1
  rw [← m.le_iff_le,← m.le_iff_le (a:=freq b a q d j),e]
  have v : 0 ≤ lastLen b d*t := by cases b <;> simp [lastLen] <;> positivity
  have r := segmentBound v endh
  have s := aux (count b a) le_rfl
  cases b <;> simp [phase,count,lastLen] at r s ⊢ <;> constructor <;> linarith
end Rate

