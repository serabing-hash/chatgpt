import Flow
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

lemma normRatio {x y u : ℝ} (hd : 0 < d) (hs : d ≤ 1/128)
    (hu : 1 ≤ u) (hx : (1-7*d)*u ≤ x ∧ x ≤ (1+7*d)*u)
    (hy : 1-7*d ≤ y ∧ y ≤ 1+7*d) :
    |x/(y*u)-1| ≤ 15*d := by
  have pu : 0 < u := by linarith
  have py : 0 < y := by linarith
  have lo := mul_le_mul_of_nonneg_right hy.1 pu.le
  have hi := mul_le_mul_of_nonneg_right hy.2 pu.le
  have tmp : 14*d ≤ 15*d*y := by
    linarith [mul_le_mul_of_nonneg_left hy.1 hd.le,mul_le_mul_of_nonneg_left hs hd.le]
  rw [div_sub' (mul_pos py pu).ne',abs_div,abs_of_pos (mul_pos py pu),
    div_le_iff₀ (mul_pos py pu),abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right tmp pu.le]

def UniformError (b : Bool) (a : ℕ) (f : ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → |f j/(f (rank b a)*U b a j)-1| ≤ e

theorem uniform (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (hq' : q ≤ d^2/8)
    (b : Bool) (a : ℕ) (f : ℕ → ℝ)
    (br : ∀ j : ℕ, 0 < j → (1-d)*f j ≤ freq b a q d j ∧ freq b a q d j ≤ (1+d)*f j) :
    UniformError b a f (15*d) := by
  have aux (i : ℕ) (h : 0 < i) :
      (1-7*d)*U b a i ≤ f i ∧ f i ≤ (1+7*d)*U b a i := by
    obtain ⟨l,u⟩ := step hq hd hs hq' b a i h
    obtain ⟨s,t'⟩ := br i h
    have p : 0 ≤ U b a i := zero_le_one.trans (block b a i h).1
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < 1+d by positivity)
      have ll : (1+d)*(1-7*d) ≤ 1-5*d := by linarith [sq_nonneg d]
      linarith [mul_le_mul_of_nonneg_right ll p]
    · apply le_of_mul_le_mul_left _ (show 0 < 1-d by linarith)
      have uu : 1+5*d ≤ (1-d)*(1+7*d) := by linarith [mul_le_mul_of_nonneg_right hs hd.le]
      linarith [mul_le_mul_of_nonneg_right uu p]
  intro j hj
  have m := aux _ (self b a).1
  rw [(self b a).2,mul_one,mul_one] at m
  exact normRatio hd hs (block b a j hj).1 (aux j hj) m

theorem stepAll (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (hq' : q ≤ d^2/8)
    (b : Bool) (a : ℕ) : UniformError b a (freq b a q d) (15*d) := by
  apply uniform hq hd hs hq'
  intro j hj
  have e := mul_pos hd (root hq hd b a j hj).2
  constructor <;> linarith

theorem flowAll (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (hq' : q ≤ d^2/8)
    (b : Bool) (a : ℕ) (f : ℕ → ℝ)
    (tr : ∀ j : ℕ, 0 < j → 0 < f j ∧ Trajectory b a q d (f j) j) :
    UniformError b a f (15*d) :=
  uniform hq hd hs hq' b a f (fun j hj => compare hq hd (tr j hj).1 hj (tr j hj).2)

lemma param {s : ℝ} (hs : s^2 ≤ 1/128) : s^6 ≤ (s^2)^2/8 := by
  linarith [mul_le_mul_of_nonneg_left (show s^2 ≤ 1/8 by linarith) (sq_nonneg (s^2))]

theorem stepQuadratic {s : ℝ} (hp : 0 < s) (hs : s^2 ≤ 1/128) (b : Bool) (a : ℕ) :
    UniformError b a (freq b a (s^6) (s^2)) (15*s^2) :=
  stepAll (by positivity) (by positivity) hs (param hs) b a

theorem quadratic {s : ℝ} (hp : 0 < s) (hs : s^2 ≤ 1/128)
    (b : Bool) (a : ℕ) (f : ℕ → ℝ)
    (tr : ∀ j : ℕ, 0 < j → 0 < f j ∧ Trajectory b a (s^6) (s^2) (f j) j) :
    UniformError b a f (24*s^2) := by
  intro j hj
  exact (flowAll (by positivity) (by positivity) hs (param hs) b a f tr j hj).trans
    (by linarith [sq_nonneg s])
end Rate

