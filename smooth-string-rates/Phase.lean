import Jump
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

def chain (q t : ℝ) : ℕ → ℝ
| 0 => 0
| n+1 => jump q (chain q t n + t)
def phase (b : Bool) (a : ℕ) (q d t : ℝ) :=
  if b then chain q t (a+1) + d*t else chain q t a + t

lemma lock (hq : 0 < q) (hd : 0 < d) (hq' : q ≤ d^2/8)
    (k : ℕ) (ht : |t-2*k| ≤ 1-d) (n : ℕ) :
    |chain q t n - 2*n*k| ≤ d/4 := by
  induction n with
  | zero => simp [chain];positivity
  | succ n ih =>
    have h : |chain q t n - 2*n*k + (t-2*k)| ≤ 1-3*d/4 :=
      (abs_add_le _ _).trans (by linarith)
    rw [chain,show chain q t n+t=chain q t n-2*n*k+(t-2*k)+2*↑((n+1)*k) by
          push_cast;ring,jumpAdd]
    push_cast
    rw [← mul_assoc (2:ℝ) ((n:ℝ)+1),add_sub_cancel_right]
    exact reset hq hd hq' h

lemma center (q : ℝ) (k n : ℕ) : chain q (2*k) n = 2*n*k := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,ih,show 2*(n:ℝ)*k+2*k=0+2*↑((n+1)*k) by push_cast;ring,jumpAdd,jump0]
    push_cast;ring

lemma coarse (q t : ℝ) (n : ℕ) : |chain q t n - n*t| ≤ n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain];push_cast
    obtain ⟨l,r⟩ := abs_le.mp ih
    obtain ⟨u,v⟩ := abs_le.mp (jumpBound q (chain q t n+t))
    rw [abs_le];constructor <;> linarith

lemma rangePhase (b : Bool) (a : ℕ) (q : ℝ) (hd : 0 < d) (ht : 0 ≤ t) :
    (a+1:ℝ)*t-(a+1) ≤ phase b a q d t ∧
    phase b a q d t ≤ (a+1+d:ℝ)*t+(a+1) := by
  have ha := abs_le.mp (coarse q t a)
  have hb := abs_le.mp (coarse q t (a+1))
  push_cast at hb
  cases b <;> simp only [phase,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> linarith [mul_nonneg hd.le ht]

lemma regular (hq : 0 < q) (hd : 0 < d) (b : Bool) (a : ℕ) :
    Continuous (phase b a q d) ∧ StrictMono (phase b a q d) ∧ phase b a q d 0 = 0 := by
  have aux (n : ℕ) : Continuous (fun x => chain q x n) ∧
      Monotone (fun x => chain q x n) ∧ chain q 0 n = 0 := by
    induction n with
    | zero => exact ⟨continuous_const,fun _ _ _ => le_rfl,rfl⟩
    | succ n ih =>
      simp only [chain,ih.2.2,add_zero,jump0]
      exact ⟨(continuousJump hq).comp (ih.1.add continuous_id),
        fun _ _ h => (inc hq).monotone (add_le_add (ih.2.1 h) h), trivial⟩
  cases b
  · exact ⟨(aux a).1.add continuous_id,fun _ _ h => add_lt_add_of_le_of_lt
      ((aux a).2.1 h.le) h,by simp [phase,(aux a).2.2]⟩
  · exact ⟨(aux (a+1)).1.add (continuous_const.mul continuous_id),
      fun _ _ h => add_lt_add_of_le_of_lt ((aux (a+1)).2.1 h.le)
        (mul_lt_mul_of_pos_left h hd), by simp [phase,(aux (a+1)).2.2]⟩

def freq (b : Bool) (a : ℕ) (q d : ℝ) (j : ℕ) := Function.invFun (phase b a q d) (j:ℝ)

lemma root (hq : 0 < q) (hd : 0 < d) (b : Bool) (a j : ℕ) (hj : 0 < j) :
    phase b a q d (freq b a q d j) = j ∧ 0 < freq b a q d j := by
  obtain ⟨hc,hm,hz⟩ := regular hq hd b a
  let x := (j:ℝ)+a+1
  have hx : 0 ≤ x := by unfold x;positivity
  have hi := (rangePhase b a q hd hx).1
  have g : (j:ℝ) ≤ phase b a q d x := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hx,
      show x = (j:ℝ)+a+1 from rfl]
  have p : 0 < (j:ℝ) := by positivity
  obtain ⟨z,_,he⟩ := intermediate_value_Icc hx hc.continuousOn
    (show (j:ℝ) ∈ Set.Icc (phase b a q d 0) (phase b a q d x) from ⟨hz.le.trans p.le,g⟩)
  have e : phase b a q d (freq b a q d j) = j := Function.invFun_eq ⟨z,he⟩
  exact ⟨e,hm.lt_iff_lt.mp (by rw [hz,e];exact p)⟩
end Rate

