import Contrast
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

-- In a layer of length L the earlier step has weight v on the last eL/2.
-- On the final layer both weights coincide.
def Bands (ρ : ℝ → ℝ) (w v L e η : ℝ) :=
  ∀ x ∈ Icc 0 L, (if x ≤ (1-e/2)*L then w^2 else v^2) ≤ ρ x ∧
    ρ x ≤ w^2+η ∧ w^2+η ≤ (1+e/2)*w^2

def Panels (q d e η : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ → Prop
| 0, ρ,w,c => c = d*H/w ∧ Bands ρ w w c e η
| n+1, ρ,w,c => 0 < c-H/w ∧ Bands ρ w (q*w) (H/w) e η ∧
    Panels q d e η n (fun x => ρ (H/w+x)) (q*w) (c-H/w)

theorem panelBounds (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (n : ℕ) (pw : 0 < w)
    (g : ∀ x ∈ Icc 0 (width q d n w), baseFn q e n w x ≤ ρ x ∧
      ρ x ≤ baseFn q e n w x + tilt q e n w) :
    Panels q d e (tilt q e n w) n ρ w (width q d n w) := by
  induction n generalizing w ρ with
  | zero =>
    rw [Panels]
    refine ⟨by rw [width],fun x hx => ?_⟩
    have h := g x hx
    simp only [baseFn,tilt,pow_zero,one_mul,ite_self] at h ⊢
    exact ⟨h.1,h.2,by linarith⟩
  | succ n ih =>
    obtain ⟨c,f,η,h,_,hc,hf,_,_,_⟩ := explicitRaw pq sq pd pe se n (mul_pos pq pw)
    subst c f
    let L := H/w
    let B := e/2*L
    have pl : 0 < L := div_pos hp pw
    have pb : 0 < B := by unfold B;positivity
    have pc := h.pc
    have ta : tilt q e (n+1) w = tilt q e n (q*w) := by unfold tilt;rw [pow_succ];ring
    have right (x) (hx : L ≤ x) :
        baseFn q e (n+1) w x = baseFn q e n (q*w) (x-L) := by
      rw [baseFn,smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) pb.le),mul_zero,add_zero]
    rw [Panels,width,add_sub_cancel_left]
    refine ⟨pc,?_,?_⟩
    · intro x hx
      have r := g x (by rw [width];exact ⟨hx.1,hx.2.trans (le_add_of_nonneg_right pc.le)⟩)
      have tr := smoothTransition.nonneg ((L-x)/B)
      have ub := smoothTransition.le_one ((L-x)/B)
      have p2 := pow_le_pow_left₀ (mul_pos pq pw).le (mul_le_of_le_one_left pw.le sq) 2
      have val : baseFn q e (n+1) w x =
          (q*w)^2+(w^2-(q*w)^2)*smoothTransition ((L-x)/B) := by
        rw [baseFn,h.before _ (sub_nonpos.mpr hx.2)]
      have tlt : (q^(n+1)*w)^2 ≤ w^2 := pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left pw.le (pow_le_one₀ pq.le sq)) 2
      rw [val] at r
      refine ⟨?_,?_,?_⟩
      · split
        next l =>
          rw [smoothTransition.one_of_one_le ((le_div_iff₀ pb).mpr
            (by unfold B;change x ≤ (1-e/2)*L at l;linarith))] at r
          linarith
        next => linarith [mul_nonneg (sub_nonneg.mpr p2) tr]
      · linarith [mul_le_of_le_one_right (sub_nonneg.mpr p2) ub]
      · unfold tilt;linarith [mul_le_mul_of_nonneg_left tlt (show 0 ≤ e/2 by positivity)]
    · rw [ta]
      apply ih (mul_pos pq pw)
      intro x hx
      have r := g (L+x) (by rw [width];exact ⟨add_nonneg pl.le hx.1,add_le_add le_rfl hx.2⟩)
      rw [right _ (le_add_of_nonneg_right hx.1),add_sub_cancel_left,ta] at r
      exact r

theorem exactPanels (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (n : ℕ) : Panels q d e (tilt q e n 1) n (exactWell q d e n) 1 (width q d n 1) := by
  obtain ⟨c,f,η,h,pa,hc,hf,he,_,_⟩ := explicitRaw pq sq pd pe se n zero_lt_one
  subst c f η
  apply panelBounds pq sq pd pe se n zero_lt_one
  intro x hx
  let C := width q d n 1
  have pc : 0 < C := h.pc
  have u : (C-x)^2 ≤ C^2 := pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) _
  have l : 0 < tilt q e n 1 / C^2 := by positivity
  unfold exactWell
  dsimp only
  rw [h.after (2*width q d n 1-x) (by linarith [hx.2]),add_sub_cancel_right]
  exact ⟨le_add_of_nonneg_right (mul_nonneg l.le (sq_nonneg _)),add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left u l.le).trans_eq (div_mul_cancel₀ _ (by exact (sq_pos_of_pos pc).ne')))⟩
end Rate
#print axioms Rate.exactPanels
