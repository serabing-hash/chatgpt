import Complete
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

def ratios (ρ : ℝ → ℝ) (a b : ℝ) {j : ℕ} (A B : Frame j) :=
  {r : ℝ | ∃ z : Coef j, z ≠ 0 ∧ r = en (val B z) a b / mass ρ (val A z) a b}

def peaks (ρ : ℝ → ℝ) (a b : ℝ) (j : ℕ) :=
  {M | ∃ A B : Frame j, A a = 0 ∧ A b = 0 ∧
    (∀ z, z ≠ 0 → Path (val A z) (val B z) a b ∧ 0 < mass ρ (val A z) a b) ∧
    IsLUB (ratios ρ a b A B) M}

theorem minSup {j : ℕ} (p : 0 < j) (m : IsLeast (levels ρ a b j) K) :
    IsLeast (peaks ρ a b j) K ∧ sInf (peaks ρ a b j) = K := by
  have least : IsLeast (peaks ρ a b j) K := by
    constructor
    · obtain ⟨A,B,l,r,h⟩ := m.1
      have valid (z) (nz : z ≠ 0) := And.intro (h z nz).1 (h z nz).2.1
      have ne : (ratios ρ a b A B).Nonempty := by
        have n : (fun _ : Fin j => (1:ℝ)) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0,p⟩)
        exact ⟨_,_,n,rfl⟩
      have ub : K ∈ upperBounds (ratios ρ a b A B) := by
        rintro _ ⟨z,n,rfl⟩
        exact (h z n).2.2
      have y := isLUB_csSup ne (show BddAbove (ratios ρ a b A B) from ⟨K,ub⟩)
      have ll : sSup (ratios ρ a b A B) ∈ levels ρ a b j :=
        ⟨A,B,l,r,fun z n => ⟨(valid z n).1,(valid z n).2,y.1 ⟨z,n,rfl⟩⟩⟩
      have e := le_antisymm (y.2 ub) (m.2 ll)
      exact ⟨A,B,l,r,valid,e ▸ y⟩
    · rintro x ⟨A,B,l,r,h,y⟩
      exact m.2 ⟨A,B,l,r,fun z nz => ⟨(h z nz).1,(h z nz).2,y.1 ⟨z,nz,rfl⟩⟩⟩
  exact ⟨least,least.csInf_eq⟩

theorem minSupActual {T : ℕ → ℝ} (ac : Actual ρ c T) (j : ℕ) (pj : 0 < j) :
    sInf (peaks ρ 0 (2*c) j) = (T j)^2 := (minSup pj (actualMinMax ac j pj)).2

theorem unboundedTarget (b : Bool) (a : ℕ) :
    Tendsto (U b a) atTop atTop := by
  apply tendsto_atTop.2
  intro A
  have pr : 0 < (a:ℝ)+1 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (((a:ℝ)+1)*(A+1))
  filter_upwards [eventually_ge_atTop (k+1)] with j hj
  have l : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by omega)
  have h := (block b a j (by omega)).2.2.1
  have g := lt_of_mul_lt_mul_left ((hk.trans_le l).trans_le h) pr.le
  linarith

theorem evenLimit (pq : 0 < q) (pd : 0 < d) (a : ℕ) :
    Tendsto (fun j => freq true a q d j/U true a j) atTop
      (𝓝 (((a:ℝ)+1)/(a+1+d))) := by
  let r := (a:ℝ)+1
  have pr : 0 < r := by unfold r;positivity
  have pk : 0 < r+d := by positivity
  have z := (unboundedTarget true a).inv_tendsto_atTop.const_mul (2*r/(r+d))
  rw [mul_zero] at z
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  filter_upwards [eventually_gt_atTop 0,z.eventually (Iio_mem_nhds pe)] with j pj hj
  apply lt_of_le_of_lt _ hj
  obtain ⟨e,_⟩ := root pq pd true a j pj
  obtain ⟨p,l,h,_⟩ := block true a j pj
  have u := abs_le.mp (coarse q (freq true a q d j) (a+1))
  push_cast at u
  simp only [phase,↓reduceIte] at e
  have pu : 0 < U true a j := by linarith
  change dist (freq true a q d j/U true a j) (r/(r+d)) ≤ 2*r/(r+d)*(U true a j)⁻¹
  rw [Real.dist_eq,abs_le]
  constructor <;> field_simp <;> rw [mul_comm (r+d) (U true a j),div_le_div_iff_of_pos_right (mul_pos pu pk)] <;> unfold r <;> linarith [u.1,u.2]
end Rate.Variation
