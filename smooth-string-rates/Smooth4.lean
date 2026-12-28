import Polar
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

lemma glueMono : Monotone expNegInvGlue := by
  intro x y h
  by_cases z : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos z];exact expNegInvGlue.nonneg _
  · have p := lt_of_not_ge z
    simp only [expNegInvGlue,if_neg z,if_neg (not_le.mpr (p.trans_le h))]
    exact exp_le_exp.mpr (neg_le_neg (one_div_le_one_div_of_le p h |>.trans_eq (one_div x) |>
      (fun a => (one_div y).symm.le.trans a)))

lemma smoothMono : Monotone smoothTransition := by
  intro x y h
  rw [smoothTransition,smoothTransition,div_le_div_iff₀ (smoothTransition.pos_denom _)
    (smoothTransition.pos_denom _)]
  linarith [mul_le_mul (glueMono h) (glueMono (sub_le_sub_left h 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)]

def Layer (ρ : ℝ → ℝ) (w L e : ℝ) :=
  ∀ x ∈ Icc 0 L, |ρ x / w^2-1| ≤ 1 ∧
    (x ≤ (1-e/2)*L → |ρ x / w^2-1| ≤ e/2)

def Tiles (q d e : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ → Prop
| 0, ρ,w,c => c = d*H/w ∧ Layer ρ w c e
| n+1, ρ,w,c => 0 < c-H/w ∧ Layer ρ w (H/w) e ∧
    Tiles q d e n (fun x => ρ (H/w+x)) (q*w) (c-H/w)

structure Raw (f : ℝ → ℝ) (w c : ℝ) : Prop where
  pc : 0 < c
  sm : ContDiff ℝ ∞ f
  pos : ∀ x, 0 < f x
  ant : Antitone f
  before : ∀ x, x ≤ 0 → f x = w^2
  after : ∀ x, c ≤ x → f x = f c

lemma layerOK {f : ℝ → ℝ} {L : ℝ} (pw : 0 < w) (pe : 0 < e) (se : e ≤ 1)
    (hf : ∀ x ∈ Icc 0 L, 0 < f x ∧ f x ≤ w^2 ∧ (x ≤ (1-e/2)*L → f x = w^2))
    (g : ∀ x ∈ Icc 0 L, f x ≤ ρ x ∧ ρ x ≤ f x+e/2*w^2) : Layer ρ w L e := by
  intro x hx
  obtain ⟨p,l,u⟩ := hf x hx
  obtain ⟨a,b⟩ := g x hx
  have r : 0 < ρ x/w^2 := div_pos (p.trans_le a) (by positivity)
  have s : ρ x/w^2 ≤ 1+e/2 := (div_le_iff₀ (by positivity : 0 < w^2)).mpr (by linarith)
  constructor
  · rw [abs_le];constructor <;> linarith
  · intro h
    have t : 1 ≤ ρ x/w^2 := (le_div_iff₀ (by positivity : 0 < w^2)).mpr (by linarith [u h])
    rw [abs_le];constructor <;> linarith

theorem buildRaw (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (n : ℕ) (pw : 0 < w) :
    ∃ c f η, Raw f w c ∧ 0 < η ∧
      ∀ ρ : ℝ → ℝ, (∀ x ∈ Icc 0 c, f x ≤ ρ x ∧ ρ x ≤ f x+η) → Tiles q d e n ρ w c := by
  have ph := hp
  induction n generalizing w with
  | zero =>
    refine ⟨d*H/w,fun _ => w^2,e/2*w^2,⟨by positivity,contDiff_const,
      fun _ => by positivity,fun _ _ _ => le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
      by positivity,fun ρ b => ?_⟩
    rw [Tiles]
    exact ⟨rfl,layerOK (f:=fun _ => w^2) pw pe se (fun _ _ =>
      ⟨by positivity,le_rfl,fun _ => rfl⟩) b⟩
  | succ n ih =>
    obtain ⟨c,f,η,h,pa,tail⟩ := ih (mul_pos pq pw)
    let L := H/w
    let B := e/2*L
    let A := w^2-(q*w)^2
    have pl : 0 < L := div_pos hp pw
    have pb : 0 < B := by unfold B;positivity
    have bl : B ≤ L := by unfold B;linarith [mul_le_mul_of_nonneg_right se pl.le]
    have aa : 0 ≤ A := sub_nonneg.mpr (pow_le_pow_left₀ (mul_pos pq pw).le
      (mul_le_of_le_one_left pw.le sq) 2)
    let F := fun x => f (x-L) + A*smoothTransition ((L-x)/B)
    have pp (x) : 0 < F x := add_pos_of_pos_of_nonneg (h.pos _)
      (mul_nonneg aa (smoothTransition.nonneg _))
    have anti : Antitone F := fun x y l => add_le_add (h.ant (sub_le_sub_right l L))
      (mul_le_mul_of_nonneg_left (smoothMono (div_le_div_of_nonneg_right
        (sub_le_sub_left l _) pb.le)) aa)
    have left (x) (hx : x ≤ L-B) : F x = w^2 := by
      unfold F
      rw [h.before _ (by linarith),smoothTransition.one_of_one_le
        ((le_div_iff₀ pb).mpr (by linarith))]
      unfold A; ring
    have right (x) (hx : L ≤ x) : F x = f (x-L) := by
      unfold F
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) pb.le),mul_zero,add_zero]
    have pc := h.pc
    refine ⟨L+c,F,min η (e/2*w^2),⟨by positivity,?_,pp,anti,
      fun x hx => left x (by linarith),?_⟩,by positivity,?_⟩
    · exact (h.sm.comp (contDiff_id.sub contDiff_const)).add
        (contDiff_const.mul (smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const B)))
    · intro x hx
      rw [right x (by linarith),right (L+c) (by linarith),add_sub_cancel_left]
      exact h.after _ (by linarith)
    · intro ρ g
      rw [Tiles,show L+c-H/w = c by unfold L;ring]
      refine ⟨pc,layerOK (f:=F) pw pe se ?_ ?_,tail _ ?_⟩
      · intro x hx
        change x ∈ Icc 0 L at hx
        exact ⟨pp x,(anti hx.1).trans_eq (left 0 (by linarith)),fun l =>
          left x (by change x ≤ (1-e/2)*L at l;unfold B;linarith)⟩
      · intro x hx
        have y := g x ⟨hx.1,hx.2.trans (le_add_of_nonneg_right pc.le)⟩
        exact ⟨y.1,y.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
      · intro x hx
        have y := g (L+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
        rw [right (L+x) (by linarith [hx.1]),add_sub_cancel_left] at y
        exact ⟨y.1,y.2.trans (add_le_add le_rfl (min_le_left _ _))⟩

end Rate
