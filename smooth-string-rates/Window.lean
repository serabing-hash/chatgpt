import Phase
import Index
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

lemma window (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (hq' : q ≤ d^2/8)
    (b : Bool) (a k : ℕ) (ht : d*(2*k+1:ℝ) ≤ 1/2) :
    phase b a q d (2*k+1-d) < 2*(a+1:ℝ)*k+1 ∧
    2*(a+1:ℝ)*k+rank b a < phase b a q d (2*k+1+d) := by
  have hl (n : ℕ) := abs_le.mp (lock hq hd hq' k
    (show |2*(k:ℝ)+1-d-2*k| ≤ 1-d by rw [abs_le];constructor <;> linarith) n)
  have hu (n : ℕ) := abs_le.mp (lock hq hd hq' (k+1)
    (show |2*(k:ℝ)+1+d-2*↑(k+1)| ≤ 1-d by push_cast;rw [abs_le];constructor <;> linarith) n)
  cases b
  · have i := hl a
    have j := hu a
    push_cast at j
    simp [phase,rank]
    constructor <;> linarith
  · have i := hl (a+1)
    have j := hu (a+1)
    push_cast at i j
    simp [phase,rank]
    constructor <;> linarith [sq_nonneg d,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k)]

lemma tail {r u j : ℝ} (hr : 1 ≤ r) (hd : 0 < d)  
    (hl : r*(u-1) ≤ j) (hh : j ≤ r*(u+1))
    (e : r*t-r ≤ j) (f : j ≤ (r+d)*t+r) (h : 1/2 < d*u) :
    (1-5*d)*u ≤ t ∧ t ≤ (1+5*d)*u := by
  have pr : 0 < r := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < r+d by positivity)
    have g := mul_le_mul_of_nonneg_left (show 2 ≤ 4*(d*u) by linarith) pr.le
    linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ d*u by linarith),
      mul_nonneg hd.le (show 0 ≤ d*u by linarith)]
  · apply le_of_mul_le_mul_left _ pr
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ 5*(d*u) by linarith) pr.le]

lemma step (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (hq' : q ≤ d^2/8)
    (b : Bool) (a j : ℕ) (hj : 0 < j) :
    (1-5*d)*U b a j ≤ freq b a q d j ∧ freq b a q d j ≤ (1+5*d)*U b a j := by
  obtain ⟨e,ht⟩ := root hq hd b a j hj
  have hm := (regular hq hd b a).2.1
  obtain ⟨hu,hl,hh,c⟩ := block b a j hj
  by_cases small : d*U b a j ≤ 1/2
  · have z := mul_le_mul_of_nonneg_left hu hd.le
    rcases c with ⟨u,l,h⟩|⟨rfl,u,h⟩
    · rw [u] at small
      obtain ⟨f,g⟩ := window hq hd hs hq' b a _ small
      have i := hm.lt_iff_lt.mp ((f.trans_le l).trans_eq e.symm)
      have k := hm.lt_iff_lt.mp (e.trans_lt (h.trans_lt g))
      rw [u] at z ⊢
      constructor <;> linarith
    · have y : phase false a q d (U false a j) = j := by
        rw [u,← Nat.cast_succ,phase,if_neg (by decide),center,h]
        push_cast;ring
      rw [hm.injective (e.trans y.symm)]
      constructor <;> linarith
  · obtain ⟨l,h⟩ := rangePhase b a q hd ht.le
    rw [e] at l h
    exact tail (by linarith [Nat.cast_nonneg (α:=ℝ) a]) hd hl hh l h (lt_of_not_ge small)
end Rate

