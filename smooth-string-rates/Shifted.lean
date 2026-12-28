import Cross
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

-- Measured at the original interfaces. Jump at the core end, then
-- traverse the remaining e/2 of the layer in the next frame.
def early (q e t : ℝ) : ℕ → ℝ
| 0 => 0
| i+1 => jump q (early q e t i+(1-e/2)*t) + (q*(e/2))*t

def earlyPhase (q d e : ℝ) (n : ℕ) (t : ℝ) := early q e t n+d*t

lemma earlyRegular (pq : 0 < q) (pe : 0 < e) (se : e ≤ 1) (pd : 0 < d) (n : ℕ) :
    Continuous (earlyPhase q d e n) ∧ StrictMono (earlyPhase q d e n) ∧ earlyPhase q d e n 0 = 0 := by
  have aux (i : ℕ) : Continuous (fun x => early q e x i) ∧
      Monotone (fun x => early q e x i) ∧ early q e 0 i = 0 := by
    induction i with
    | zero => exact ⟨continuous_const,fun _ _ _ => le_rfl,rfl⟩
    | succ i ih =>
      simp only [early,ih.2.2,mul_zero,add_zero,jump0]
      exact ⟨((continuousJump pq).comp (ih.1.add (continuous_const.mul continuous_id))).add
        (continuous_const.mul continuous_id),
        fun _ _ h => add_le_add ((inc pq).monotone (add_le_add (ih.2.1 h)
          (mul_le_mul_of_nonneg_left h (by linarith)))) (mul_le_mul_of_nonneg_left h (by positivity)),trivial⟩
  exact ⟨(aux n).1.add (continuous_const.mul continuous_id),
    fun _ _ h => add_lt_add_of_le_of_lt ((aux n).2.1 h.le) (mul_lt_mul_of_pos_left h pd),
    by simp [earlyPhase,(aux n).2.2]⟩

lemma earlyLarger (pq : 0 < q) (pe : 0 < e) (pd : 0 < d) (pt : 0 < t) (n : ℕ) :
    chain q ((1-e/2)*t) n + d*((1-e/2)*t) ≤ earlyPhase q d e n t := by
  have l : chain q ((1-e/2)*t) n ≤ early q e t n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [chain,early]
      exact ((inc pq).monotone (add_le_add ih le_rfl)).trans (le_add_of_nonneg_right (by positivity))
  exact add_le_add l (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left pt.le (by linarith)) pd.le)

lemma growAngle {f : ℝ → ℝ} {x y : ℝ} (pw : 0 < w) (pt : 0 < t)
    (sf : Spin ρ f w t c) (px : 0 ≤ x) (xy : x ≤ y) (yc : y ≤ c)
    (l : ∀ z ∈ Icc x y, w^2 ≤ ρ z) : t*w*(y-x) ≤ f y-f x := by
  have h (z) (hz : z ∈ Icc x y) := sf z ⟨px.trans hz.1,hz.2.trans yc⟩
  exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      have a := interior_subset hz
      rw [(h z a).deriv]
      apply le_mul_of_one_le_right (by positivity)
      have u : 1 ≤ ρ z/w^2 := (le_div_iff₀ (sq_pos_of_pos pw)).mpr (by simpa using l z a)
      unfold phaseDot
      linarith [mul_le_mul_of_nonneg_right u (sq_nonneg (sin (f z))),sin_sq_add_cos_sq (f z)])
    x ⟨le_rfl,xy⟩ y ⟨xy,le_rfl⟩ xy

lemma traceEarly {f : ℝ → ℝ} {η : ℝ} {n : ℕ} (pq : 0 < q) (sq : q ≤ 1)
    (pt : 0 < t) (pw : 0 < w) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (til : Panels q d e η n ρ w c) (sf : Spin ρ f w t c)
    (j i : ℕ) (fin : f c = j*H) (lo : early q e t i ≤ f 0/H) :
    earlyPhase q d e (i+n) t ≤ j := by
  have ph := hp
  induction n generalizing ρ f w c i with
  | zero =>
    rw [Panels] at til
    obtain ⟨rfl,l⟩ := til
    have h := growAngle pw pt sf le_rfl (show 0 ≤ d*H/w by positivity) le_rfl
      (fun z hz => by simpa only [ite_self] using (l z hz).1)
    rw [fin,sub_zero,show t*w*(d*H/w) = d*t*H by field_simp;ring] at h
    unfold earlyPhase
    rw [Nat.add_zero]
    rw [le_div_iff₀ ph] at lo
    apply le_of_mul_le_mul_right _ ph
    linarith
  | succ n ih =>
    rw [Panels] at til
    obtain ⟨p,l,tail⟩ := til
    let L := H/w
    let a := (1-e/2)*L
    have pl : 0 < L := div_pos ph pw
    have pa : 0 ≤ a := mul_nonneg (by linarith) pl.le
    have al : a ≤ L := mul_le_of_le_one_left pl.le (by linarith)
    have lc : L ≤ c := by unfold L;linarith
    have h := growAngle pw pt sf le_rfl pa (al.trans lc) (by
      intro z hz
      have g := (l z ⟨hz.1,hz.2.trans al⟩).1
      rwa [if_pos hz.2] at g)
    have g := growAngle (mul_pos pq pw) pt (newFrame pw pq sf) pa al lc (by
      intro z hz
      apply le_trans _ (l z ⟨pa.trans hz.1,hz.2⟩).1
      split
      · exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left pw.le sq) 2
      · exact le_rfl)
    have hl : early q e t i+(1-e/2)*t ≤ f a/H := by
      rw [le_div_iff₀ ph] at lo ⊢
      rw [sub_zero,show t*w*a = (1-e/2)*t*H by unfold a L;field_simp;ring] at h
      linarith
    have hm := (inc pq).monotone hl
    change _ ≤ phaseJump q (f a/H*H)/H at hm
    rw [div_mul_cancel₀ _ ph.ne',le_div_iff₀ ph] at hm
    rw [show t*(q*w)*(L-a)=q*(e/2)*t*H by unfold a L;field_simp;ring] at g
    rw [show i+n.succ=i+1+n by omega]
    apply ih (mul_pos pq pw) tail (shiftSpin pw pq sf pl) (i+1)
    · rw [show H/w+(c-H/w)=c by ring,fin,fixes]
    · rw [early,add_zero,le_div_iff₀ ph]
      change _ ≤ phaseJump q (f L)
      linarith only [g,hm]
end Rate
