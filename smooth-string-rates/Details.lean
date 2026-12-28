import Charts
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}
open scoped NNReal
lemma rayUnique (h : Well ρ c) (r : Ray ρ c t f) (s : Ray ρ c t g) :
    EqOn f g (Icc 0 (2*c)) := by
  obtain ⟨M,bx⟩ := box h
  let K : ℝ≥0 := ⟨|t| *M,mul_nonneg (abs_nonneg _) bx.m.le⟩
  have lip (x : ℝ) (hx : x ∈ Icc 0 (2*c)) : LipschitzOnWith K (vel ρ t x) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z y
    rw [Real.dist_eq,Real.dist_eq]
    exact velLip bx t (enlarge hx) z y
  exact ODE_solution_unique_of_mem_Icc_right (v:=vel ρ t) (s:=fun _ => univ)
    (fun x hx => lip x (Ico_subset_Icc_self hx)) r.ct
    (fun x hx => (r.2 x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (fun _ _ => trivial)
    s.ct (fun x hx => (s.2 x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun _ _ => trivial) (r.1.trans s.1.symm)

lemma integerShift (q x : ℝ) (k : ℤ) : jump q (x+2*k) = jump q x+2*k := by
  cases k with
  | ofNat n => simpa using jumpAdd q x n
  | negSucc n =>
    have z := jumpAdd q (x+2*((Int.negSucc n:ℤ):ℝ)) (n+1)
    rw [show x+2*((Int.negSucc n:ℤ):ℝ)+2*((n+1:ℕ):ℝ)=x by simp;ring] at z
    push_cast at z ⊢
    simp at z ⊢
    linarith

lemma extraRoot (pq : 0 < q) (pd : 0 < d) (a k : ℕ) :
    freq false a q d (2*(a+1)*(k+1)) = 2*((k+1:ℕ):ℝ) := by
  apply (regular pq pd false a).2.1.injective
  rw [(root pq pd false a _ (by positivity)).1,phase,if_neg (by decide),center]
  push_cast;ring

lemma signedAux {r u x y : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hs : d ≤ 1/128)
    (hu : 1 ≤ u) (hy : 1 ≤ y) (hx : 0 < x)
    (hl : (r+d)*x ≤ r*u+2*r) (big : 4*r ≤ d*u) :
    d/(4*r) ≤ 1-x/(y*u) := by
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
  linarith

theorem signedOdd {s : ℝ} (hp' : 0 < s) (hs : 3*s^3 ≤ 1/128) (a : ℕ) (ha : 1 ≤ a) :
    s^3/4 ≤ 1-freq false a (s^6) (s^2) 1 /
      (freq false a (s^6) (s^2) (rank false a)*U false a 1) := by
  let h := s^3/4
  have ph : 0 < h := by unfold h;positivity
  have sh : h ≤ 1/4 := by unfold h;linarith
  have hq : 0 < s^6 := by positivity
  have hd : 0 < s^2 := by positivity
  have m := (regular hq hd false a).2.1
  have aux (n : ℕ) : h ≤ chain (s^6) (1-h) (n+1) := by
    induction n with
    | zero =>
      rw [chain,chain,zero_add]
      exact splitAt ph sh hq (by unfold h;ring)
    | succ n ih =>
      rw [chain]
      exact (show h ≤ 1 by linarith).trans ((jump1 _).symm.le.trans
        ((inc hq).monotone (by linarith)))
  have l : h ≤ chain (s^6) (1-h) a := by
    simpa [Nat.sub_add_cancel ha] using aux (a-1)
  have lo : freq false a (s^6) (s^2) 1 ≤ 1-h := by
    rw [←m.le_iff_le,(root hq hd false a 1 (by decide)).1]
    simp [phase];linarith
  have hi : 1 ≤ freq false a (s^6) (s^2) (rank false a) := by
    rw [←m.le_iff_le,(root hq hd false a _ (self false a).1).1]
    simp [phase,rank,atOne];linarith [Nat.cast_nonneg (α:=ℝ) a]
  have e : U false a 1 = 1 := by simp [U,cell,rank]
  rw [e,mul_one]
  have g := div_le_self (root hq hd false a 1 (by decide)).2.le hi
  change h ≤ _
  linarith

theorem signedEven (hq : 0 < q) (hd : 0 < d) (hs : d ≤ 1/128) (a j : ℕ)
    (hj : 0 < j) (big : 4*(a+1:ℝ) ≤ d*U true a j) :
    d/(4*(a+1:ℝ)) ≤ 1-freq true a q d j/(freq true a q d (rank true a)*U true a j) := by
  obtain ⟨e,p⟩ := root hq hd true a j hj
  obtain ⟨h,_,u,_⟩ := block true a j hj
  have z := (abs_le.mp (coarse q (freq true a q d j) (a+1))).1
  simp only [phase,↓reduceIte] at e
  push_cast at z
  exact signedAux (by linarith [Nat.cast_nonneg (α:=ℝ) a]) hd hs h
    (refEven hq hd hs a) p (by linarith) big

lemma layerBudget {e : ℝ} (l : Layer ρ w L e) (ct : ContinuousOn ρ (Icc 0 L))
    (pl : 0 < L) (pe : 0 < e) (se : e ≤ 1) :
    (∫ x in (0:ℝ)..L, |ρ x/w^2-1|) ≤ L*((1-e/2)*(e/2)+e/2) ∧
    L*((1-e/2)*(e/2)+e/2) ≤ e*L := by
  let A := (1-e/2)*L
  have pa : 0 ≤ A := mul_nonneg (by linarith) pl.le
  have al : A ≤ L := mul_le_of_le_one_left pl.le (by linarith)
  have h : IntervalIntegrable (fun x => |ρ x/w^2-1|) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc pl.le ((ct.div_const _).sub continuousOn_const).abs
  have i := subint h le_rfl pa al
  have j := subint h pa al le_rfl
  have p := intervalIntegral.integral_mono_on pa i (g:=fun _ => e/2) intervalIntegrable_const
    (fun x hx => (l x ⟨hx.1,hx.2.trans al⟩).2 hx.2)
  have q := intervalIntegral.integral_mono_on al j (g:=fun _ => 1) intervalIntegrable_const
    (fun x hx => (l x ⟨pa.trans hx.1,hx.2⟩).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at p q
  rw [←integral_add_adjacent_intervals i j]
  constructor
  · unfold A at *;linarith
  · linarith [mul_nonneg pl.le (sq_nonneg e)]
end Rate.Variation
