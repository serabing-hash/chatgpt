import Jump
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

def rank (b : Bool) (a : ℕ) := if b then 2*(a+1) else 2*a+1
def cell (a j : ℕ) := (j-1)/(2*(a+1))
def U (b : Bool) (a j : ℕ) : ℝ :=
  if j ≤ 2*(a+1)*cell a j + rank b a then 2*(cell a j:ℝ)+1 else 2*(cell a j:ℝ)+2

lemma self (b : Bool) (a : ℕ) : 0 < rank b a ∧ U b a (rank b a) = 1 := by
  have h : rank b a - 1 < 2*(a+1) := by cases b <;> simp [rank]
  constructor
  · cases b <;> simp [rank]
  · simp [U,cell,Nat.div_eq_of_lt h]

lemma block (b : Bool) (a j : ℕ) (hj : 0 < j) :
    1 ≤ U b a j ∧ (a+1:ℝ)*(U b a j-1) ≤ j ∧ (j:ℝ) ≤ (a+1:ℝ)*(U b a j+1) ∧
    ((U b a j = 2*(cell a j:ℝ)+1 ∧ 2*(a+1:ℝ)*cell a j+1 ≤ j ∧
       (j:ℝ) ≤ 2*(a+1:ℝ)*cell a j+rank b a) ∨
      (b=false ∧ U b a j=2*((cell a j:ℝ)+1) ∧ (j:ℝ)=2*(a+1:ℝ)*((cell a j:ℝ)+1))) := by
  let k := cell a j
  have l : 2*(a+1)*k ≤ j-1 := Nat.mul_div_le _ _
  have g : 2*(a+1)*k+1 ≤ j := by omega
  have h : j-1 < (k+1)*(2*(a+1)) := (Nat.div_lt_iff_lt_mul (by omega :
      0 < 2*(a+1))).mp (Nat.lt_succ_self k)
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one] at h
  have hh : j ≤ 2*(a+1)*k + 2*(a+1) := by omega
  have lo : 2*(a+1:ℝ)*k+1 ≤ j := by exact_mod_cast g
  have hi : (j:ℝ) ≤ 2*(a+1:ℝ)*k+2*(a+1:ℝ) := by exact_mod_cast hh
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  unfold U
  split
  next cond =>
    have c : (j:ℝ) ≤ 2*(a+1:ℝ)*k + rank b a := by exact_mod_cast cond
    exact ⟨by change 1 ≤ 2*(k:ℝ)+1;linarith,by linarith,by linarith,Or.inl ⟨rfl,lo,c⟩⟩
  next cond =>
    change ¬ j ≤ 2*(a+1)*k + rank b a at cond
    cases b
    · simp [rank] at cond
      have eq : j = 2*(a+1)*k + 2*(a+1) := by omega
      have e : (j:ℝ) = 2*(a+1:ℝ)*k+2*(a+1:ℝ) := by exact_mod_cast eq
      have ha : (0:ℝ) ≤ a := Nat.cast_nonneg _
      exact ⟨by linarith,by linarith,by linarith,Or.inr ⟨rfl,by ring,by linarith⟩⟩
    · simp [rank] at cond
      omega
end Rate

