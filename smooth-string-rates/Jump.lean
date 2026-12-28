import Kernel104
noncomputable section
open Real StringArc.Witness
namespace Rate
set_option maxHeartbeats 900000
def H := π / 2
lemma hp : 0 < H := by unfold H; positivity
def jump (q x : ℝ) := phaseJump q (x*H) / H

lemma inc {q : ℝ} (hq : 0 < q) : StrictMono (jump q) := by
  intro a b h
  exact div_lt_div_of_pos_right (phaseJump_strict hq (mul_lt_mul_of_pos_right h hp)) hp

lemma continuousJump {q : ℝ} (hq : 0 < q) : Continuous (jump q) := by
  have h : Continuous (phaseJump q) := continuous_iff_continuousAt.mpr fun x =>
    (phaseJump_deriv hq x).continuousAt
  exact (h.comp (continuous_id.mul continuous_const)).div_const H

lemma jump0 (q : ℝ) : jump q 0 = 0 := by simp [jump,phaseJump,phaseDet]
lemma jump1 (q : ℝ) : jump q 1 = 1 := by
  simp [jump, phaseJump, phaseDet, H, div_self (show π / 2 ≠ 0 by positivity)]
lemma jumpNeg (q x : ℝ) : jump q (-x) = -jump q x := by
  simp only [jump,neg_mul,phaseJump,phaseDot,phaseDet,cos_neg,sin_neg,neg_sq,mul_neg,
    neg_mul,neg_div,arctan_neg,neg_add_rev]
  ring

lemma jumpAdd (q x : ℝ) (n : ℕ) : jump q (x+2*n) = jump q x + 2*n := by
  have h : (x+2*n)*H = x*H + n*π := by unfold H; ring
  have sq : ((-1 : ℝ)^n)^2=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have e : phaseDet q (x*H+n*π) = phaseDet q (x*H) := by
    rw [phaseDet,phaseDet,sin_add_nat_mul_pi,cos_add_nat_mul_pi]
    linear_combination (q-1)*sin (x*H)*cos (x*H)*sq
  have f : phaseDot q (x*H+n*π) = phaseDot q (x*H) := by
    rw [phaseDot,phaseDot,sin_add_nat_mul_pi,cos_add_nat_mul_pi,mul_pow,mul_pow,sq]
    ring
  rw [jump,jump,h,phaseJump,phaseJump,e,f]
  have z := hp.ne'
  field_simp
  unfold H
  ring

lemma jumpBound (q x : ℝ) : |jump q x - x| ≤ 1 := by
  have b := (phaseJump_bound q (x*H)).le
  rw [jump, div_sub' hp.ne',mul_comm H x, abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact b

lemma sLower {x : ℝ} (h : |x| ≤ 1) : |x| ≤ |sin (x*H)| := by
  have z : |x| * H ≤ π/2 := (mul_le_mul_of_nonneg_right h hp.le).trans_eq (one_mul H)
  have m := Real.mul_le_sin (mul_nonneg (abs_nonneg x) hp.le) z
  rw [show 2/π*(|x| * H) = |x| by unfold H;field_simp;ring] at m
  refine m.trans ?_
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx];exact le_abs_self _
  · rw [abs_of_nonpos hx,neg_mul,sin_neg];exact neg_le_abs _

lemma cLower {x : ℝ} (h : |x| ≤ 1) : 1-|x| ≤ cos (x*H) := by
  have g : abs (1 - |x|) ≤ 1 := by rw [abs_le];constructor <;> linarith [abs_nonneg x]
  have b := sLower g
  rw [abs_of_nonneg (sub_nonneg.mpr h),sub_mul,one_mul,H,sin_pi_div_two_sub] at b
  have a : |x| * H ≤ π/2 := (mul_le_mul_of_nonneg_right h hp.le).trans_eq (one_mul H)
  have c : 0 ≤ cos (|x| * H) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [mul_nonneg (abs_nonneg x) hp.le,pi_pos],a⟩
  change 1-|x| ≤ |cos (|x| * H)| at b
  rw [abs_of_nonneg c,← abs_of_pos hp,←abs_mul,Real.cos_abs] at b
  exact b

lemma reset {q x d : ℝ} (hq : 0 < q) (hd : 0 < d) (hqd : q ≤ d^2/8)
    (hx : |x| ≤ 1-3*d/4) : |jump q x| ≤ d/4 := by
  have s := abs_lt.mp (show |x| < 1 by linarith)
  have j : |jump q x| ≤ 1 := by
    have low := inc hq s.1
    have high := inc hq s.2
    rw [jumpNeg,jump1] at low
    rw [jump1] at high
    exact abs_le.mpr ⟨low.le,high.le⟩
  obtain ⟨b,hb,c,v⟩ := phaseJump_vector hq (x*H)
  have bl : 3*d/4 ≤ b := by
    have l := cLower (show |x| ≤ 1 by linarith)
    have g := mul_le_mul_of_nonneg_left (Real.cos_le_one (phaseJump q (x*H))) hb.le
    linarith
  have sl := sLower j
  rw [show jump q x * H = phaseJump q (x*H) by rw [jump,div_mul_cancel₀ _ hp.ne']] at sl
  have vv := congrArg abs v
  rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hq] at vv
  have y := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (x*H)) hq.le
  by_contra! hh
  nlinarith [mul_lt_mul_of_pos_left (hh.trans_le sl) hb, mul_le_mul_of_nonneg_right bl hd.le]
end Rate


