import Physical
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

open Real StringArc.Witness
lemma splitAt {h : ℝ} (ph : 0 < h) (sh : h ≤ 1/4) (hq : 0 < q)
    (sq : q = 16*h^2) : h ≤ jump q (1-h) := by
  by_contra! bad
  let y := jump q (1-h)
  have py : 0 < y := (jump0 q).symm.trans_lt (inc hq (by linarith))
  have hy : y < h := bad
  have c : 3/4 ≤ cos (y*H) := by
    have ay : |y| ≤ 1/4 := by rw [abs_of_pos py];linarith
    linarith [cLower (show |y| ≤ 1 by linarith)]
  have v : 3/4 ≤ sin ((1-h)*H) := by
    rw [sub_mul,one_mul,H,sin_pi_div_two_sub]
    have ah : |h| ≤ 1/4 := by rw [abs_of_pos ph];linarith
    have f := cLower (show |h| ≤ 1 by linarith)
    unfold H at f
    linarith
  have h2 : H ≤ 2 := by unfold H;linarith [pi_lt_four]
  have f : sin (y*H) ≤ 2*h := (sin_le (mul_pos py hp).le).trans
    (by linarith [mul_le_mul_of_nonneg_left h2 py.le])
  have g : cos ((1-h)*H) ≤ 2*h := by
    rw [sub_mul,one_mul,H,cos_pi_div_two_sub]
    change sin (h*H) ≤ 2*h
    exact (sin_le (mul_pos ph hp).le).trans (by linarith [mul_le_mul_of_nonneg_left h2 ph.le])
  obtain ⟨b,hb,u,w⟩ := phaseJump_vector hq ((1-h)*H)
  rw [←show y*H = phaseJump q ((1-h)*H) by unfold y jump;rw [div_mul_cancel₀ _ hp.ne']] at u w
  have bl : b ≤ 3*h := by linarith [mul_le_mul_of_nonneg_left c hb.le]
  have z : q*(3/4) ≤ b*(2*h) := calc
    _ ≤ q*sin ((1-h)*H) := mul_le_mul_of_nonneg_left v hq.le
    _ = _ := w.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left f hb.le
  linarith [mul_le_mul_of_nonneg_right bl ph.le,sq]

theorem oddLower {s : ℝ} (hp' : 0 < s) (hs : 3*s^3 ≤ 1/128) (a : ℕ) (ha : 1 ≤ a) :
    s^3/4 ≤ |freq false a (s^6) (s^2) 1 /
      (freq false a (s^6) (s^2) (rank false a)*U false a 1)-1| := by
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
  apply le_trans _ (neg_le_abs _)
  change h ≤ _
  linarith
end Rate
