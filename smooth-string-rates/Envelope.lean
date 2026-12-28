import Aligned
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {e η : ℝ} {n : ℕ} {σ : ℝ → ℝ}
def Between (f ρ σ : ℝ → ℝ) (e η c a b : ℝ) :=
  (∀ x ∈ Ico a b, σ x ≤ f x ∧ f x ≤ ρ x+η ∧ ρ x+η ≤ (1+e/2)*ρ x) ∧
  (∀ x ∈ Ioc a b, σ (2*c-x) ≤ f x ∧ f x ≤ ρ (2*c-x)+η ∧
    ρ (2*c-x)+η ≤ (1+e/2)*ρ (2*c-x))

lemma upperLower (i : Stair ρ q d 0 c n w a a) (j : Stair σ q d e c n w a b)
    (pw : 0 < w) (pq : 0 < q) (sq : q ≤ 1)
    (pan : Panels q d e η n (fun z => f (a+z)) w (c-a)) :
    Between f ρ σ e η c a c := by
  induction n generalizing a b w with
  | zero =>
    rw [Stair] at i j
    rw [Panels] at pan
    obtain ⟨_,_,_,u⟩ := i
    obtain ⟨_,l,_,v⟩ := j
    have bound (x) (hx : x ∈ Icc a c) : w^2 ≤ f x ∧ f x ≤ w^2+η ∧ w^2+η ≤ (1+e/2)*w^2 := by
      have z := pan.2 (x-a) ⟨sub_nonneg.mpr hx.1,sub_le_sub_right hx.2 a⟩
      simpa only [ite_self,add_sub_cancel] using z
    constructor
    · intro x hx
      rw [u.left x hx,v.left x ⟨l.trans hx.1,hx.2⟩]
      exact bound x ⟨hx.1,hx.2.le⟩
    · intro x hx
      rw [u.right x hx,v.right x ⟨l.trans_lt hx.1,hx.2⟩]
      exact bound x ⟨hx.1.le,hx.2⟩
  | succ n ih =>
    rw [Stair] at i j
    rw [show edge a w 0 = a+H/w by simp [edge]] at i
    rw [Panels] at pan
    obtain ⟨_,_,_,u,s⟩ := i
    obtain ⟨l,_,_,v,t⟩ := j
    obtain ⟨_,_,z,zp,o⟩ := t.start
    have g := ih s t (mul_pos pq pw) (by
      rw [show c-(a+H/w)=c-a-H/w by ring]
      simpa only [add_assoc] using pan.2.2)
    have bound (x) (hx : x ∈ Icc a (a+H/w)) :
        (if x ≤ edge a w e then w^2 else (q*w)^2) ≤ f x ∧
        f x ≤ w^2+η ∧ w^2+η ≤ (1+e/2)*w^2 := by
      have z := pan.2.1 (x-a) ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
      dsimp only at z
      simp only [add_sub_cancel,show x-a ≤ (1-e/2)*(H/w) ↔ x ≤ edge a w e by unfold edge;constructor <;> intro <;> linarith] at z
      exact z
    have y : (q*w)^2 ≤ w^2 :=
      pow_le_pow_left₀ (mul_pos pq pw).le (mul_le_of_le_one_left pw.le sq) 2
    constructor
    · intro x hx
      rcases lt_or_ge x (a+H/w) with k|k
      · rw [u.left x ⟨hx.1,k⟩]
        obtain ⟨m,r⟩ := bound x ⟨hx.1,k.le⟩
        refine ⟨?_,r⟩
        rcases lt_or_ge x (edge a w e) with lt|ge
        · rw [v.left x ⟨l.trans hx.1,lt⟩]
          rwa [if_pos lt.le] at m
        · rw [o.left x ⟨ge,k.trans zp⟩]
          exact le_trans (by split <;> first | exact y | exact le_rfl) m
      · exact g.1 x ⟨k,hx.2⟩
    · intro x hx
      rcases le_or_gt x (a+H/w) with k|k
      · rw [u.right x ⟨hx.1,k⟩]
        obtain ⟨m,r⟩ := bound x ⟨hx.1.le,k⟩
        refine ⟨?_,r⟩
        rcases le_or_gt x (edge a w e) with le|gt
        · rw [v.right x ⟨l.trans_lt hx.1,le⟩]
          rwa [if_pos le] at m
        · rw [o.right x ⟨gt,k.trans zp.le⟩]
          rwa [if_neg (not_le.mpr gt)] at m
      · exact g.2 x ⟨k,hx.2⟩

lemma bothHalves (i : Between f ρ σ e η c 0 c) (h : Well f c) :
    ∀ x ∈ Ioo 0 (2*c), σ x ≤ f x ∧ f x ≤ ρ x+η ∧ ρ x+η ≤ (1+e/2)*ρ x := by
  intro x hx
  rcases lt_or_ge x c with l|l
  · exact i.1 x ⟨hx.1.le,l⟩
  · have g := i.2 (2*c-x) ⟨by linarith [hx.2],by linarith⟩
    rw [show 2*c-(2*c-x)=x by ring,h.symm x] at g
    exact g
end Rate.Variation
