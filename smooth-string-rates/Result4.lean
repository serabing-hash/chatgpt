import Unit4
import Lower4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

def errors (b : Bool) (a : ℕ) (T : ℕ → ℝ) : Set ℝ :=
  {x | ∃ j : ℕ, 0 < j ∧ x = |T j/(T (rank b a)*U b a j)-1|}
def deviation (b : Bool) (a : ℕ) (T : ℕ → ℝ) := sSup (errors b a T)

lemma devBounds {b : Bool} {a : ℕ} {T : ℕ → ℝ} {L B : ℝ}
    (up : UniformError b a T B) {j : ℕ} (hj : 0 < j)
    (low : L ≤ |T j/(T (rank b a)*U b a j)-1|) :
    L ≤ deviation b a T ∧ deviation b a T ≤ B := by
  have m : |T j/(T (rank b a)*U b a j)-1| ∈ errors b a T := ⟨j,hj,rfl⟩
  have g : ∀ x ∈ errors b a T, x ≤ B := by
    rintro x ⟨k,h,rfl⟩;exact up k h
  exact ⟨low.trans (le_csSup ⟨B,fun _ hx => g _ hx⟩ m),csSup_le ⟨_,m⟩ g⟩

variable {s : ℝ}
lemma cubicSmall (p : 0 < s) (hs : s^2 ≤ 1/128) : 3*s^3 ≤ 1/128 := by
  have a : s ≤ 1/3 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right a (sq_nonneg s)]

/-- Even denominator m = 2(a+1), positive DD frequencies on [0,1].
    One and the same smooth well works for every observation rank. -/
theorem smoothEven (a : ℕ) (p : 0 < s) (hs : s^2 ≤ 1/128) :
    ∃ ρ T, Actual ρ (1/2) T ∧ Near T (freq true a (s^6) (s^2)) (s^2/(4*(a+1:ℝ))/8) ∧
      s^2/(8*(a+1:ℝ)) ≤ deviation true a T ∧ deviation true a T ≤ 15*s^2 ∧
      ∀ N : ℕ, ∃ j : ℕ, N < j ∧ s^2/(8*(a+1:ℝ)) ≤
        |T j/(T (rank true a)*U true a j)-1| := by
  let L := s^2/(4*(a+1:ℝ))
  have pl : 0 < L := by unfold L;positivity
  have l : L ≤ s^2 := div_le_self (sq_nonneg s) (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have pq : 0 < s^6 := by positivity
  have pd : 0 < s^2 := by positivity
  have sq : s^6 ≤ 1 := (param hs).trans (by nlinarith [sq_nonneg s])
  obtain ⟨ρ,T,ac,g⟩ := unitModel pq sq pd (show 0 < L/8 by positivity) (by linarith) true a
  have u := uniform pq pd hs (param hs) true a T (Near.weaken ac g (by linarith))
  have y (N : ℕ) : ∃ j : ℕ, N < j ∧ s^2/(8*(a+1:ℝ)) ≤
      |T j/(T (rank true a)*U true a j)-1| := by
    obtain ⟨j,hj,low⟩ := evenLower pq pd hs a N
    refine ⟨j,hj,?_⟩
    rw [show s^2/(8*(a+1:ℝ))=L/2 by unfold L;rw [div_div];ring]
    exact moved ac pq pd pl (by linarith) (by omega : 0 < j) g low
  obtain ⟨j,hj,b⟩ := y 0
  have z := devBounds u hj b
  exact ⟨ρ,T,ac,g,z.1,z.2,y⟩

/-- Odd denominator m = 2a+1 ≥ 3. The first rank alone gives the lower bound. -/
theorem smoothOdd (a : ℕ) (ha : 1 ≤ a) (p : 0 < s) (hs : s^2 ≤ 1/128) :
    ∃ ρ T, Actual ρ (1/2) T ∧ Near T (freq false a (s^6) (s^2)) (s^3/4/8) ∧
      s^3/8 ≤ deviation false a T ∧ deviation false a T ≤ 45*s^3 ∧
      s^3/8 ≤ |T 1/(T (rank false a)*U false a 1)-1| := by
  have pq : 0 < s^6 := by positivity
  have pd : 0 < s^2 := by positivity
  have sq : s^6 ≤ 1 := (param hs).trans (by nlinarith [sq_nonneg s])
  have sm := cubicSmall p hs
  have pp : 0 < s^3 := by positivity
  obtain ⟨ρ,T,ac,g⟩ := unitModel pq sq pd (show 0 < s^3/4/8 by positivity)
    (by linarith) false a
  have c : s^6 ≤ (3*s^3)^2/8 := by linarith [sq_nonneg (s^3)]
  have br : Near T (freq false a (s^6) (3*s^3)) (3*s^3) := by
    have v := Near.weaken (d:=3*s^3) ac g (by linarith)
    exact v
  have u : UniformError false a T (45*s^3) := by
    rw [show 45*s^3=15*(3*s^3) by ring]
    exact uniform pq (by positivity) sm c false a T br
  have low := moved ac pq pd (show 0 < s^3/4 by positivity) (by linarith)
    (show 0 < (1:ℕ) by decide) g (oddLower p sm a ha)
  rw [show s^3/4/2=s^3/8 by ring] at low
  have z := devBounds u (by decide : 0 < (1:ℕ)) low
  exact ⟨ρ,T,ac,g,z.1,z.2,low⟩

end Rate

