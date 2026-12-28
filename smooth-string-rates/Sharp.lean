import Uniform
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

lemma atOne (q : ℝ) (n : ℕ) : chain q 1 n = n := by
  have aux (i : ℕ) : jump q i = i := by
    rcases Nat.even_or_odd i with ⟨k,h⟩|⟨k,h⟩
    · rw [show (i:ℝ) = 0+2*k by rw [h];push_cast;ring,jumpAdd,jump0]
    · rw [show (i:ℝ) = 1+2*k by rw [h];push_cast;ring,jumpAdd,jump1]
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain,ih,←Nat.cast_succ,aux]

lemma refEven (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (a : ℕ) :
    1 ≤ freq true a q d (rank true a) := by
  rw [← (regular hq hd true a).2.1.le_iff_le, (root hq hd true a _ (self true a).1).1]
  simp [phase,rank,atOne]
  linarith [Nat.cast_nonneg (α:=ℝ) a]

lemma lowerAux {r u x y : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hs : d ≤ 1/128)
    (hu : 1 ≤ u) (hy : 1 ≤ y) (hx : 0 < x)
    (hl : (r+d)*x ≤ r*u+2*r) (big : 4*r ≤ d*u) :
    d/(4*r) ≤ |x/(y*u)-1| := by
  have pu : 0 < u := by linarith
  have pr : 0 < r := by linarith
  have py : 0 < y := by linarith
  have a : x/(y*u) ≤ x/u := div_le_div_of_nonneg_left hx.le pu
    (le_mul_of_one_le_left pu.le hy)
  have b : d/(4*r) ≤ 1-x/u := by
    have e : 2*(r+d)*x ≤ (2*r+d)*u := by linarith
    have g : 4*r*x ≤ (4*r-d)*u := by
      apply le_of_mul_le_mul_left _ (show 0 < r+d by positivity)
      linarith [mul_le_mul_of_nonneg_left e pr.le,
        mul_nonneg (show 0 ≤ r-d by linarith) (mul_pos hd pu).le]
    rw [one_sub_div pu.ne',div_le_div_iff₀ (by positivity) pu]
    linarith
  linarith [neg_le_abs (x/(y*u)-1)]

theorem evenLower (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (a : ℕ) (N : ℕ) :
    ∃ j : ℕ, N < j ∧ d/(4*(a+1:ℝ)) ≤
    |freq true a q d j/(freq true a q d (rank true a)*U true a j)-1| := by
  let r := (a:ℝ)+1
  have hr : 1 ≤ r := by unfold r;linarith [Nat.cast_nonneg (α:=ℝ) a]
  have pr : 0 < r := by linarith
  obtain ⟨j,g⟩ := exists_nat_gt (max (N:ℝ) (r*(4*r/d+1)))
  have nj : N < j := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) g)
  have hj : 0 < j := by omega
  obtain ⟨e,p⟩ := root hq hd true a j hj
  obtain ⟨h,_,u,_⟩ := block true a j hj
  have f := (abs_le.mp (coarse q (freq true a q d j) (a+1))).1
  simp only [phase,↓reduceIte] at e
  push_cast at f
  refine ⟨j,nj,lowerAux hr hd hs h (refEven hq hd hs a) p ?_ ?_⟩
  · linarith
  · have bb := (lt_of_le_of_lt (le_max_right _ _) g).trans_le u
    have cc : 4*r/d+1 < U true a j+1 := lt_of_mul_lt_mul_left bb pr.le
    rw [mul_comm d, ←div_le_iff₀ hd]
    linarith

theorem oddCubic {s : ℝ} (hp : 0 < s) (hs : 3*s^3 ≤ 1/128) (a : ℕ) :
    UniformError false a (freq false a (s^6) (s^2)) (45*s^3) := by
  have c : s^6 ≤ (3*s^3)^2/8 := by linarith [sq_nonneg (s^3)]
  have f := stepAll (by positivity) (by positivity) hs c false a
  rw [show 45*s^3 = 15*(3*s^3) by ring]
  exact f
end Rate

