import Contrast
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

-- New length = L + incoming shift - outgoing shift. At the final
-- interface with the reflected half the outgoing shift is zero.
theorem adjacentLengths (pw : 0 < w) (pq : 0 < q) (p : q ≤ d) :
    H/w ≤ d*H/(q*w) := by
  rw [div_le_div_iff₀ pw (mul_pos pq pw)]
  linarith [mul_le_mul_of_nonneg_right p (mul_pos hp pw).le]

theorem familyLengths (p : 0 < s) (h : s^2 ≤ 1/128) (b : Bool) (pw : 0 < w) :
    H/w ≤ lastLen b (s^2)*H/(s^6*w) := by
  apply adjacentLengths pw (pow_pos p 6)
  have u : s^6 ≤ s^2 := by nlinarith [param h,sq_nonneg s]
  cases b <;> simp [lastLen] <;> linarith

theorem slopeBounds {L P Q : ℝ} (p : 0 < L) (pe : 0 < e)
    (l : 0 ≤ P) (u : P ≤ L) (v : 0 ≤ Q) (z : Q ≤ L) :
    1-e/2 ≤ (L+e/2*P-e/2*Q)/L ∧ (L+e/2*P-e/2*Q)/L ≤ 1+e/2 := by
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> nlinarith

theorem affineEnergy {u : ℝ → ℝ} {x a b σ v : ℝ} (p : 0 < σ) (h : HasDerivAt u v x) :
    HasDerivAt (fun y => u (a+(y-b)/σ)) (v/σ) (b+σ*(x-a)) ∧
    (v/σ)^2*σ = v^2/σ ∧
    w^2*(u (a+((b+σ*(x-a))-b)/σ))^2*σ = σ*(w^2*(u x)^2) := by
  have g : a+((b+σ*(x-a))-b)/σ = x := by field_simp
  refine ⟨?_,by field_simp;ring,by rw [g];ring⟩
  have r := (((hasDerivAt_id' (b+σ*(x-a))).sub_const b).div_const σ).const_add a
  have j : HasDerivAt u v (a+((b+σ*(x-a))-b)/σ) := by rwa [g]
  simpa [Function.comp_def,div_eq_mul_inv] using j.comp (b+σ*(x-a)) (h:=fun y => a+(y-b)/σ) r

-- A common index set of trials, after transporting the trial spaces.
-- Each C i is the nonzero part of a trial subspace.
def upperQuotients {X I : Type} (C : I → Set X) (R : X → ℝ) : Set ℝ :=
  {z | ∃ i, ∀ x ∈ C i, R x ≤ z}

theorem minmaxOrder {X I : Type} {C : I → Set X} {R S : X → ℝ} {L1 L2 K : ℝ}
    (k : 0 < K) (l : IsGLB (upperQuotients C R) L1)
    (u : IsGLB (upperQuotients C S) L2) (h : ∀ x, S x ≤ K*R x) : L2 ≤ K*L1 := by
  rw [mul_comm,←div_le_iff₀ k]
  apply l.2
  rintro z ⟨i,hi⟩
  rw [div_le_iff₀ k,mul_comm]
  exact u.1 (show K*z ∈ upperQuotients C S from
    ⟨i,fun x hx => (h x).trans (mul_le_mul_of_nonneg_left (hi x hx) k.le)⟩)

theorem energyMass {ι : Type} (F : Finset ι) (E M σ : ι → ℝ) {a : ℝ} (p : 0 < a)
    (lo : ∀ i ∈ F, a ≤ σ i) (ne : ∀ i ∈ F, 0 ≤ E i) (nm : ∀ i ∈ F, 0 ≤ M i)
    (pm : 0 < ∑ i ∈ F, M i) :
    (∑ i ∈ F, E i / σ i)/(∑ i ∈ F, σ i * M i) ≤
      (1/a^2)*((∑ i ∈ F, E i)/(∑ i ∈ F, M i)) := by
  have e : (∑ i ∈ F, E i / σ i) ≤ (∑ i ∈ F, E i)/a := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i hi => div_le_div_of_nonneg_left (ne i hi) p (lo i hi))
  have m : a*(∑ i ∈ F, M i) ≤ ∑ i ∈ F, σ i * M i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (lo i hi) (nm i hi)
  apply le_trans ((div_le_div_of_nonneg_right e ((mul_pos p pm).le.trans m)).trans (div_le_div_of_nonneg_left (div_nonneg (Finset.sum_nonneg ne) p.le) (mul_pos p pm) m))
  exact le_of_eq (by field_simp;left;ring)

theorem layerMinMax {X I ι : Type} {C : I → Set X} {S T : ℝ}
    (F : Finset ι) (E M : X → ι → ℝ) (σ : ι → ℝ) {a : ℝ} (p : 0 < a)
    (lo : ∀ i ∈ F, a ≤ σ i) (ne : ∀ x, ∀ i ∈ F, 0 ≤ E x i)
    (nm : ∀ x, ∀ i ∈ F, 0 ≤ M x i) (pm : ∀ x, 0 < ∑ i ∈ F, M x i)
    (l : IsGLB (upperQuotients C (fun x => (∑ i ∈ F, E x i)/(∑ i ∈ F, M x i))) (S^2))
    (u : IsGLB (upperQuotients C (fun x =>
       (∑ i ∈ F, E x i / σ i)/(∑ i ∈ F, σ i * M x i))) (T^2)) (ps : 0 ≤ S) :
    T ≤ S/a := by
  have h := minmaxOrder (K:=1/a^2) (by positivity) l u
    (fun x => energyMass F (E x) (M x) σ p lo (ne x) (nm x) (pm x))
  have he : (1/a^2)*S^2 = (S/a)^2 := by field_simp
  rw [he] at h
  exact le_of_sq_le_sq h (by positivity)
theorem massMinMax {X I : Type} {C : I → Set X} {S T B : ℝ}
    (E M N : X → ℝ) (p : 0 < B) (ne : ∀ x, 0 ≤ E x)
    (pm : ∀ x, 0 < M x) (pn : ∀ x, 0 < N x) (ub : ∀ x, N x ≤ B*M x)
    (l : IsGLB (upperQuotients C (fun x => E x/N x)) (T^2))
    (u : IsGLB (upperQuotients C (fun x => E x/M x)) (S^2)) (pt : 0 ≤ T) :
    S ≤ √B*T := by
  have comp (x : X) : E x/M x ≤ B*(E x/N x) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (pm x) (pn x)]
    linarith [mul_le_mul_of_nonneg_left (ub x) (ne x)]
  have h := minmaxOrder p l u comp
  apply le_of_sq_le_sq _ (show 0 ≤ √B*T by positivity)
  rw [mul_pow,Real.sq_sqrt p.le]
  exact h
end Rate
#print axioms Rate.familyLengths
#print axioms Rate.slopeBounds
#print axioms Rate.affineEnergy
#print axioms Rate.layerMinMax
#print axioms Rate.massMinMax
