import Steps
import Power
import Three
import Forms
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

-- The contrast estimate and the two comparisons concern one and the same spectrum.
def Joint (b : Bool) (a : ℕ) (q d e C K α : ℝ) : Prop :=
  let ρ := specific b a q d e
  (∀ x ∈ Icc (0:ℝ) 1, ρ (1/2) ≤ ρ x ∧ ρ x ≤ ρ 0) ∧
  contrastRatio ρ = 1/(q^(count b a))^2 + e/2 ∧
  (∃ T, Actual ρ (1/2) T) ∧
  ∀ T, Actual ρ (1/2) T →
    (C * contrastRatio ρ ^ (-α) ≤ deviation b a T ∧
      deviation b a T ≤ K * contrastRatio ρ ^ (-α)) ∧
    ∀ j : ℕ, 0 < j →
      let y := earlyRoot q (lastLen b d) e (count b a) j
      T j ≤ y ∧ y ≤ freq b a q d j/(1-e/2) ∧
      (1-e/2)*T j ≤ freq b a q d j ∧ freq b a q d j ≤ √(1+e/2)*T j

lemma combine {b : Bool} {a : ℕ} {C K α : ℝ}
    (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (h : ContrastRate b a (specific b a q d e) C K α) : Joint b a q d e C K α := by
  obtain ⟨exts,V,hv,z⟩ := h
  refine ⟨exts,(contrastCheck pq sq pd pe se b a).2,⟨V,hv⟩,?_⟩
  intro T ht
  rw [actualUnique ht hv]
  refine ⟨z,?_⟩
  intro j hj
  obtain ⟨_,l,u,r⟩ := shiftedCheck pq sq pd pe se b a hv j hj
  exact ⟨l,u,by rw [mul_comm];exact (le_div_iff₀ (by linarith)).mp (l.trans u),r⟩

theorem jointEven (a : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Joint true a (s^6) (s^2) (s^2/(4*(a+1:ℝ))/8)
      (1/(8*(a+1:ℝ))) 30 (1/(6*(a+1:ℝ))) := by
  filter_upwards [smallParam,corEven a] with s h z
  obtain ⟨p,u,v⟩ := h
  have nn := Nat.cast_nonneg (α:=ℝ) a
  exact combine (pow_pos p 6) (pow_le_one₀ p.le u) (pow_pos p 2) (by positivity)
    (by linarith [div_le_self (sq_nonneg s) (show (1:ℝ) ≤ 4*(a+1:ℝ) by linarith)]) z

theorem jointOdd (a : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Joint false a (s^6) (3*s^3) (s^3/4/8)
      (1/8) 90 (1/(4*(a:ℝ))) := by
  filter_upwards [smallParam,corOdd a ha] with s h z
  obtain ⟨p,u,v⟩ := h
  exact combine (pow_pos p 6) (pow_le_one₀ p.le u) (by positivity) (by positivity)
    (by linarith [cubicSmall p v]) z
end Rate
#print Rate.Joint
#print Rate.firstDeficit
#print Rate.Panels
#print Rate.Bands
#print Rate.ContrastRate
#check Rate.threeRoots
#check Rate.threeLimit
#check Rate.tightFrequencies
#check Rate.shiftedCheck
#check Rate.layerMinMax
#check Rate.massMinMax
#check Rate.jointEven
#check Rate.jointOdd
#print axioms Rate.jointEven
#print axioms Rate.jointOdd
