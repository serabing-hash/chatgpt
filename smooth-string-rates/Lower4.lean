import Link4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

variable {L : ℝ} {S T : ℕ → ℝ}
theorem transportLower {x y a b u : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pu : 0 < u) (pL : 0 < L) (sL : L ≤ 1)
    (j : (1-L/8)*x ≤ y ∧ y ≤ (1+L/8)*x)
    (m : (1-L/8)*a ≤ b ∧ b ≤ (1+L/8)*a)
    (gap : L ≤ |y/(b*u)-1|) : L/2 ≤ |x/(a*u)-1| := by
  by_contra! bad
  have z := abs_lt.mp bad
  have l : (1-L/2)*(a*u) < x := (lt_div_iff₀ (mul_pos pa pu)).mp (by linarith)
  have g : x < (1+L/2)*(a*u) := (div_lt_iff₀ (mul_pos pa pu)).mp (by linarith)
  have c1 : (1-L)*(1+L/8) ≤ (1-L/8)*(1-L/2) := by linarith [sq_nonneg L]
  have c2 : (1+L/8)*(1+L/2) ≤ (1+L)*(1-L/8) := by
    linarith [mul_le_mul_of_nonneg_left sL pL.le]
  have low : 1-L < y/(b*u) := by
    rw [lt_div_iff₀ (mul_pos pb pu)]
    calc
      _ ≤ (1-L)*((1+L/8)*a*u) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right m.2 pu.le) (by linarith)
      _ = (1-L)*(1+L/8)*(a*u) := by ring
      _ ≤ (1-L/8)*(1-L/2)*(a*u) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ < (1-L/8)*x := by rw [mul_assoc];exact mul_lt_mul_of_pos_left l (by linarith)
      _ ≤ y := j.1
  have high : y/(b*u) < 1+L := by
    rw [div_lt_iff₀ (mul_pos pb pu)]
    calc
      _ ≤ (1+L/8)*x := j.2
      _ < (1+L/8)*((1+L/2)*(a*u)) := mul_lt_mul_of_pos_left g (by positivity)
      _ = (1+L/8)*(1+L/2)*(a*u) := by ring
      _ ≤ (1+L)*(1-L/8)*(a*u) := mul_le_mul_of_nonneg_right c2 (by positivity)
      _ = (1+L)*((1-L/8)*a*u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m.1 pu.le) (by positivity)
  exact (not_lt_of_ge gap) (abs_lt.mpr ⟨by linarith,by linarith⟩)

lemma Actual.pos (ac : Actual ρ c T) {j : ℕ} (hj : 0 < j) : 0 < T j :=
  ac.zero.symm.trans_lt (ac.order hj)

lemma Near.weaken (ac : Actual ρ c T) (g : Near T S e) (le : e ≤ d) : Near T S d := by
  intro j hj
  obtain ⟨l,r⟩ := g j hj
  constructor <;> linarith [mul_le_mul_of_nonneg_right le (ac.pos hj).le]

lemma moved (ac : Actual ρ c T) (pq : 0 < q) (pd : 0 < d) (pL : 0 < L) (sL : L ≤ 1)
    {b : Bool} {a j : ℕ} (hj : 0 < j) (br : Near T (freq b a q d) (L/8))
    (gap : L ≤ |freq b a q d j/(freq b a q d (rank b a)*U b a j)-1|) :
    L/2 ≤ |T j/(T (rank b a)*U b a j)-1| :=
  transportLower (ac.pos (self b a).1) (root pq pd _ _ _ (self b a).1).2
    (zero_lt_one.trans_le (block b a j hj).1) pL sL (br _ hj) (br _ (self b a).1) gap

end Rate
