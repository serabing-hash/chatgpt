import Families4
noncomputable section
open Set
namespace Rate
def squaredErrors (b : Bool) (a : ℕ) (T : ℕ → ℝ) : Set ℝ :=
  {x | ∃ j : ℕ, 0 < j ∧ x = |(T j)^2/((T (rank b a))^2*(U b a j)^2)-1|}

theorem squaredCheck {ρ : ℝ → ℝ} {T : ℕ → ℝ} {b : Bool} {a : ℕ} {B : ℝ}
    (ac : Actual ρ (1/2) T) (up : UniformError b a T B) :
    deviation b a T ≤ sSup (squaredErrors b a T) ∧
    sSup (squaredErrors b a T) ≤ (2+deviation b a T)*deviation b a T := by
  let D := deviation b a T
  let R (j : ℕ) := T j/(T (rank b a)*U b a j)
  have bd : BddAbove (errors b a T) := by
    refine ⟨B,?_⟩
    rintro x ⟨j,p,rfl⟩
    exact up j p
  have z (j : ℕ) (p : 0 < j) : |R j - 1| ≤ D :=
    le_csSup bd (show |R j - 1| ∈ errors b a T from ⟨j,p,rfl⟩)
  have aux (j : ℕ) (p : 0 < j) :
      |R j-1| ≤ |(T j)^2/((T (rank b a))^2*(U b a j)^2)-1| ∧
      |(T j)^2/((T (rank b a))^2*(U b a j)^2)-1| ≤ (2+D)*D := by
    have pos : 0 < R j := div_pos (ac.pos p) (mul_pos (ac.pos (self b a).1)
      (zero_lt_one.trans_le (block b a j p).1))
    have eq : (T j)^2/((T (rank b a))^2*(U b a j)^2)-1 = (R j+1)*(R j-1) := by
      rw [←mul_pow,←div_pow]; unfold R; ring
    rw [eq,abs_mul,abs_of_pos (show 0 < R j+1 by linarith)]
    constructor
    · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    · exact mul_le_mul (by linarith [(abs_le.mp (z j p)).2]) (z j p) (abs_nonneg _)
        (by linarith [(abs_nonneg (R j-1)).trans (z j p)])
  have bound : ∀ x ∈ squaredErrors b a T, x ≤ (2+D)*D := by
    rintro _ ⟨j,p,rfl⟩
    exact (aux j p).2
  constructor
  · apply csSup_le (show (errors b a T).Nonempty from ⟨_,1,by decide,rfl⟩)
    rintro _ ⟨j,p,rfl⟩
    exact (aux j p).1.trans (le_csSup ⟨_,fun _ h => bound _ h⟩ ⟨j,p,rfl⟩)
  · exact csSup_le ⟨_,1,by decide,rfl⟩ bound
end Rate
#print axioms Rate.squaredCheck
