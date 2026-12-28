import Rayleigh
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

theorem minmax (m : Motion ρ u v K a b) (p : a < b) (ua : u a = 0) (ub : u b = 0)
    (Z : Finset ℝ) (hz : ∀ x, x ∈ Z ↔ x ∈ Ioo a b ∧ u x = 0)
    (j : ℕ) (sz : Z.card+1 = j) :
    IsLeast (levels ρ a b j) K := by
  subst j
  obtain ⟨⟨A,B,l,r,h⟩,w⟩ := nodalSides m p ua ub Z hz Z.card rfl
  constructor
  · refine ⟨A,B,l,r,fun z nz => ?_⟩
    obtain ⟨g,e,_,t⟩ := h z
    exact ⟨g,t nz,(div_le_iff₀ (t nz)).mpr e.le⟩
  · rintro R ⟨U,V,lu,ru,H⟩
    let F : Coef (Z.card+1) →ₗ[ℝ] (↥Z → ℝ) := LinearMap.pi (fun i : ↥Z => U i.val)
    have ker : ∃ z, z ≠ 0 ∧ F z = 0 := by
      by_contra! bad
      have inj : Function.Injective F := (injective_iff_map_eq_zero F).mpr
        (fun z hz => by by_contra n;exact bad z n hz)
      have e := LinearMap.finrank_le_finrank_of_injective inj
      simp only [Coef,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at e
      omega
    obtain ⟨z,nz,zero⟩ := ker
    obtain ⟨g,pm,le⟩ := H z nz
    have ll := w (val U z) (val V z) g (by simp [val,lu]) (by simp [val,ru])
      (fun x hx => congrFun zero (⟨x,hx⟩ : ↥Z))
    exact le_trans ((le_div_iff₀ pm).mpr ll) le

theorem fromNodes {j : ℕ} (m : Motion ρ u v K 0 (2*c)) (pc : 0 < c)
    (ua : u 0 = 0) (ub : u (2*c) = 0) (n : Nodes c u j) (pj : 0 < j) :
    IsLeast (levels ρ 0 (2*c) j) K := by
  obtain ⟨z,hz⟩ := n
  let Z := (Finset.Ioo 0 j).image z
  apply minmax m (by linarith) ua ub Z
  · have eq : (↑Z : Set ℝ) = {x | x ∈ Ioo 0 (2*c) ∧ u x = 0} := by
      unfold Z;rw [Finset.coe_image,Finset.coe_Ioo]
      exact hz.image_eq
    intro x
    rw [←Finset.mem_coe,eq]
    rfl
  · have i : Set.InjOn z ↑(Finset.Ioo 0 j) := by rw [Finset.coe_Ioo];exact hz.2.1
    unfold Z
    rw [Finset.card_image_of_injOn i,Nat.card_Ioo]
    omega

theorem actualMinMax {T : ℕ → ℝ} (ac : Actual ρ c T) (j : ℕ) (pj : 0 < j) :
    IsLeast (levels ρ 0 (2*c) j) ((T j)^2) := by
  have h := ac.well
  obtain ⟨F,V,s⟩ := shooting h
  have e := actualUnique ac (sturm h s)
  rw [e]
  have p := s.positive pj
  have r := s.ray (V j)
  obtain ⟨sol,z,_⟩ := solve h r p
  have b := (mirror h r j).mpr (s.hit j)
  have t := nodal h p r b
  have en := (waveZero ρ _ c p _).mpr (show sin (F (V j) (2*c)) = 0 by rw [b,sin_nat_mul_pi])
  apply fromNodes (v:=flux ρ (F (V j)) c (V j)) _ h.center z en t pj
  refine ⟨⟨h.smooth.continuous.intervalIntegrable _ _,fun x _ => h.pos x,
    fun _ _ => h.smooth.continuous.continuousWithinAt⟩,
    fun x hx => (sol x hx).1,fun x hx => (sol x hx).2.continuousAt.continuousWithinAt,
    fun x hx => (sol x (Ioo_subset_Icc_self hx)).2.hasDerivWithinAt,?_⟩
  intro x _ hx
  have zz := (waveZero _ _ _ p _).mp hx
  have co : cos (F (V j) x) ≠ 0 := by
    intro l
    have ss := sin_sq_add_cos_sq (F (V j) x)
    rw [zz,l] at ss
    norm_num at ss
  exact mul_ne_zero (exp_pos _).ne' co

theorem actualRayleigh {T : ℕ → ℝ} (ac : Actual ρ c T) (j : ℕ) (pj : 0 < j) :
    IsGLB (levels ρ 0 (2*c) j) ((T j)^2) ∧ sInf (levels ρ 0 (2*c) j) = (T j)^2 :=
  ⟨(actualMinMax ac j pj).isGLB,(actualMinMax ac j pj).csInf_eq⟩
end Rate.Variation
#print axioms Rate.Variation.actualRayleigh
