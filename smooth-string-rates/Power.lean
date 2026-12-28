import Contrast
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

def contrastRatio (ρ : ℝ → ℝ) := ρ 0 / ρ (1/2)

theorem convertContrast {n k : ℕ} {α M : ℝ} (p : 0 < s) (u : s ≤ 1)
    (pe : 0 < e) (se : e ≤ 1) (eq : M = 1/((s^6)^n)^2+e/2)
    (pa : 0 ≤ α) (sa : α ≤ 1) (idk : ((6*n*2:ℕ):ℝ)*α = k) :
    M^(-α) ≤ s^k ∧ s^k ≤ 2*M^(-α) := by
  have pm : 0 < M := by rw [eq];positivity
  let N := 6*n*2
  have g : M*s^N = 1+e/2*s^N := by
    rw [eq,add_mul,show s^N = ((s^6)^n)^2 by unfold N;rw [pow_mul,pow_mul],
      div_mul_cancel₀ _ (by positivity)]
  have l : 1 ≤ M*s^N := by rw [g];exact le_add_of_nonneg_right (by positivity)
  have b : M*s^N ≤ 2 := by
    rw [g]
    linarith [mul_le_of_le_one_right (show 0 ≤ e/2 by positivity) (pow_le_one₀ p.le u (n:=N))]
  have lb := Real.one_le_rpow l pa
  have ub : (M*s^N)^α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le l sa).trans (by rw [Real.rpow_one];exact b)
  have z : (s^N)^α = s^k := by
    rw [←Real.rpow_natCast_mul p.le,show (N:ℝ)*α = k from idk,Real.rpow_natCast]
  rw [Real.mul_rpow pm.le (by positivity),z] at lb ub
  rw [Real.rpow_neg pm.le,←one_div,←div_eq_mul_one_div]
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm]),(le_div_iff₀ (by positivity)).mpr
    (by rwa [mul_comm])⟩

def ContrastRate (b : Bool) (a : ℕ) (ρ : ℝ → ℝ) (C K α : ℝ) :=
  (∀ x ∈ Icc (0:ℝ) 1, ρ (1/2) ≤ ρ x ∧ ρ x ≤ ρ 0) ∧
  ∃ T, Actual ρ (1/2) T ∧ C * contrastRatio ρ ^ (-α) ≤ deviation b a T ∧
    deviation b a T ≤ K * contrastRatio ρ ^ (-α)

lemma smallParam : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s ≤ 1 ∧ s^2 ≤ 1/128 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/16 by norm_num)] with s h
  exact ⟨h.1,by linarith [h.2],by nlinarith [h.1,h.2]⟩

theorem corEven (a : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ContrastRate true a
      (specific true a (s^6) (s^2) (s^2/(4*(a+1:ℝ))/8))
      (1/(8*(a+1:ℝ))) 30 (1/(6*(a+1:ℝ))) := by
  filter_upwards [smallParam] with s h
  obtain ⟨p,u,v⟩ := h
  obtain ⟨ρ,T,rfl,ac,_,lo,hi,_⟩ := explicitEven a p v
  have nn := Nat.cast_nonneg (α:=ℝ) a
  have se : s^2/(4*(a+1:ℝ))/8 ≤ 1 := by
    linarith [div_le_self (sq_nonneg s) (show (1:ℝ) ≤ 4*(a+1:ℝ) by linarith)]
  obtain ⟨exts,eq⟩ := contrastCheck (pow_pos p 6) (pow_le_one₀ p.le u) (pow_pos p 2)
    (by positivity) se true a
  have g := convertContrast (k:=2) (α:=1/(6*(a+1:ℝ))) p u (by positivity) se eq
    (by positivity) (div_le_self (by norm_num) (by linarith)) (by
      simp only [count,if_true];push_cast;field_simp)
  refine ⟨exts,T,ac,?_,?_⟩
  · rw [one_div,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right g.1 (by positivity)).trans lo
  · unfold contrastRatio
    linarith [g.2]

theorem corOdd (a : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ContrastRate false a
      (specific false a (s^6) (3*s^3) (s^3/4/8)) (1/8) 90 (1/(4*(a:ℝ))) := by
  filter_upwards [smallParam] with s h
  obtain ⟨p,u,v⟩ := h
  obtain ⟨ρ,T,rfl,ac,_,lo,hi,_⟩ := explicitOdd a ha p v
  have nn : (1:ℝ) ≤ a := by exact_mod_cast ha
  have pa : (0:ℝ) < a := by linarith
  have se : s^3/4/8 ≤ 1 := by linarith [cubicSmall p v]
  obtain ⟨exts,eq⟩ := contrastCheck (pow_pos p 6) (pow_le_one₀ p.le u)
    (show 0 < 3*s^3 by positivity) (by positivity) se false a
  have g := convertContrast (k:=3) (α:=1/(4*(a:ℝ))) p u (by positivity) se eq
    (by positivity) (div_le_self (by norm_num) (by linarith)) (by
      simp [count];field_simp;ring)
  refine ⟨exts,T,ac,?_,?_⟩ <;> unfold contrastRatio <;> linarith [g.1,g.2]
end Rate
#print axioms Rate.corEven
#print axioms Rate.corOdd
