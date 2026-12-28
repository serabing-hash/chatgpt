import Index
noncomputable section
namespace Rate
-- k+1 certified to be the least n satisfying j ≤ p n.
theorem checkList (b : Bool) (a j : ℕ) (hj : 0 < j) :
    let p := 2*(a+1)
    let n := cell a j + 1
    (∀ i : ℕ, j ≤ p*i ↔ n ≤ i) ∧
    U b a j = 2*(n:ℝ)-1 + (if b = false ∧ p ∣ j then (1:ℝ) else 0) := by
  let p := 2*(a+1)
  let k := cell a j
  have pp : 0 < p := by unfold p;omega
  have lo : p*k < j := by
    have z : p*k ≤ j-1 := Nat.mul_div_le _ _
    omega
  have hi : j ≤ p*(k+1) := by
    have h : j-1 < (k+1)*p := (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self k)
    rw [Nat.mul_comm] at h
    omega
  have minimal (i : ℕ) : j ≤ p*i ↔ k+1 ≤ i := by
    constructor
    · intro h
      by_contra g
      have := Nat.mul_le_mul_left p (show i ≤ k by omega)
      omega
    · intro h
      exact hi.trans (Nat.mul_le_mul_left p h)
  have edge : p ∣ j ↔ j = p*(k+1) := by
    constructor
    · rintro ⟨i,he⟩
      exact le_antisymm hi ((Nat.mul_le_mul_left p ((minimal i).mp he.le)).trans he.ge)
    · intro h
      exact ⟨_,h⟩
  refine ⟨minimal,?_⟩
  change U b a j = 2*((k+1:ℕ):ℝ)-1 + (if b = false ∧ p ∣ j then (1:ℝ) else 0)
  simp only [edge,Nat.cast_add,Nat.cast_one]
  simp only [Nat.mul_add,Nat.mul_one] at hi ⊢
  change (if j ≤ p*k + rank b a then 2*(k:ℝ)+1 else 2*(k:ℝ)+2) = _
  have pp' : p = 2*a+2 := by unfold p;omega
  cases b <;> simp only [rank, Bool.false_eq_true, if_true, if_false, Bool.true_eq_false,
    false_and,true_and] <;> split_ifs <;> first | omega | ring
end Rate
#print axioms Rate.checkList
