import Details
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {e η : ℝ} {n : ℕ} {σ : ℝ → ℝ}

def symmetricStep (ρ : ℝ → ℝ) (c x : ℝ) := ρ (min x (2*c-x))

lemma literalSymmetry (ρ : ℝ → ℝ) (c x : ℝ) :
    symmetricStep ρ c (2*c-x) = symmetricStep ρ c x := by
  unfold symmetricStep;rw [show 2*c-(2*c-x)=x by ring,min_comm]

lemma plateAE (h : Plate ρ c a b w) (p : b ≤ c) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Ico (2*c-b) (2*c-a) → ρ x = symmetricStep ρ c x := by
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 2*c-b from by rw [ae_iff];simp] with x hx mem
  rw [h.flip x mem,symmetricStep,min_eq_right (by linarith [mem.1]),h.left]
  exact ⟨by linarith [mem.2],by linarith [lt_of_le_of_ne mem.1 (Ne.symm hx)]⟩

theorem stairAE (i : Stair ρ q d e c n w a b) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Ico b (2*c-b) → ρ x = symmetricStep ρ c x := by
  induction n generalizing a b w with
  | zero =>
    rw [Stair] at i
    filter_upwards [plateAE i.2.2.2 le_rfl] with x hx mem
    rcases le_total x c with l|l
    · rw [symmetricStep,min_eq_left (by linarith)]
    · exact hx ⟨by linarith,mem.2⟩
  | succ n ih =>
    rw [Stair] at i
    obtain ⟨_,_,p,h,k⟩ := i
    filter_upwards [plateAE h p.le,ih k] with x hx g mem
    rcases lt_or_ge x (edge a w e) with l|l
    · rw [symmetricStep,min_eq_left (by linarith)]
    rcases lt_or_ge x (2*c-edge a w e) with r|r
    · exact g ⟨l,r⟩
    · exact hx ⟨r,mem.2⟩

lemma levelsAE (p : a ≤ b) (h : ∀ᵐ x : ℝ ∂volume, x ∈ Ico a b → ρ x = σ x) (j : ℕ) :
    levels ρ a b j = levels σ a b j := by
  have eq (f : ℝ → ℝ) : mass ρ f a b = mass σ f a b := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le p]
    filter_upwards [h,show ∀ᵐ x : ℝ ∂volume, x ≠ b from by rw [ae_iff];simp] with x hx ne mem
    rw [hx ⟨mem.1.le,lt_of_le_of_ne mem.2 ne⟩]
  simp only [levels,eq]

lemma literalBracket (h : Between f ρ σ e η c 0 c) (s : Well f c) :
    ∀ x ∈ Icc 0 (2*c), symmetricStep σ c x ≤ f x ∧ f x ≤ symmetricStep ρ c x+η ∧
      symmetricStep ρ c x+η ≤ (1+e/2)*symmetricStep ρ c x := by
  have aux (x : ℝ) (hx : x ∈ Icc 0 c) :
      σ x ≤ f x ∧ f x ≤ ρ x+η ∧ ρ x+η ≤ (1+e/2)*ρ x := by
    rcases hx.2.eq_or_lt with eq|l
    · subst x
      simpa only [show 2*c-c=c by ring] using h.2 c ⟨s.center,le_rfl⟩
    · exact h.1 x ⟨hx.1,l⟩
  intro x hx
  unfold symmetricStep
  rcases le_total x c with l|l
  · rw [min_eq_left (by linarith)]
    exact aux x ⟨hx.1,l⟩
  · rw [min_eq_right (by linarith)]
    simpa only [s.symm] using aux (2*c-x) ⟨by linarith [hx.2],by linarith⟩

theorem reflectedValues (i : Stair ρ q d 0 c n 1 0 0) (k : Stair σ q d e c n 1 0 0)
    (j : ℕ) (η : ℝ) :
    levels ρ 0 (2*c) j = levels (symmetricStep ρ c) 0 (2*c) j ∧
    levels σ 0 (2*c) j = levels (symmetricStep σ c) 0 (2*c) j ∧
    levels (lifted ρ η) 0 (2*c) j = levels (lifted (symmetricStep ρ c) η) 0 (2*c) j := by
  have u := stairAE i
  have v := stairAE k
  rw [sub_zero] at u v
  have p : 0 ≤ 2*c := by linarith [i.start.2.1]
  refine ⟨levelsAE p u j,levelsAE p v j,levelsAE p ?_ j⟩
  filter_upwards [u] with t h ht
  rw [lifted,lifted,h ht]
end Rate.Variation
