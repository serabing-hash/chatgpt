import Sturm4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

variable {f u v : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {T : ℕ → ℝ}

lemma sineNat {x : ℝ} (p : 0 < x) : sin x = 0 ↔ ∃ j : ℕ, 0 < j ∧ x = j*π := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := sin_eq_zero_iff.mp h
    have a : (0:ℝ) < i := pos_of_mul_pos_left (p.trans_eq e.symm) pi_pos.le
    have g : 0 < i := by exact_mod_cast a
    refine ⟨i.toNat,by omega,?_⟩
    have hi : (i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg g.le)
    rw [hi];exact e.symm
  · rintro ⟨j,_,rfl⟩;exact sin_nat_mul_pi j

lemma waveZero (ρ f : ℝ → ℝ) (c : ℝ) (pt : 0 < t) (x : ℝ) :
    wave ρ f c t x = 0 ↔ sin (f x) = 0 := by simp [wave,amp,div_eq_zero_iff,pt.ne']

lemma endZero (h : Well ρ c) (p : 0 < t) (r : Ray ρ c t f) :
    DD ρ c t ↔ sin (f (2*c)) = 0 := by
  obtain ⟨sol,z,v0⟩ := solve h r p
  constructor
  · rintro ⟨_,u,v,s,l,g,n⟩
    have e := wronskian h s sol (endIn h)
    rw [g,l,z,zero_mul,zero_mul,mul_zero,sub_zero,zero_sub,neg_eq_zero,mul_eq_zero] at e
    exact (waveZero ρ f c p _).mp (e.resolve_left (by
      intro a

      exact False.elim (by
        have dl := noDouble h (u:=fun x => u (2*c-x)) (v:=fun x => -v (2*c-x)) (t:=t)
          (by
            intro x hx
            obtain ⟨du,dv⟩ := s (2*c-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
            constructor
            · convert du.comp x ((hasDerivAt_id' x).const_sub (2*c)) using 1;dsimp;ring
            · convert (dv.comp x ((hasDerivAt_id' x).const_sub (2*c))).neg using 1
              dsimp;rw [h.symm];ring)
          (by simpa using g)
          (by
            obtain ⟨x,hx,w⟩ := n
            refine ⟨2*c-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
            simpa using w)
        exact dl (by simp [a]))))
  · intro e
    refine ⟨p,_,_,sol,z,(waveZero ρ f c p _).mpr e,?_⟩
    have pc := (Ray.inc h r p) (zeroIn h) (midIn h) h.center
    rw [r.1] at pc
    let y := min (f c) H
    have py : 0 < y := lt_min pc hp
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc h.center.le
      (r.ct.mono (Icc_subset_Icc_right (show c ≤ 2*c by linarith [h.center])))
      (show y ∈ Icc (f 0) (f c) from ⟨r.1.le.trans py.le,min_le_left _ _⟩)
    refine ⟨x,⟨hx.1,hx.2.trans (midIn h).2⟩,?_⟩
    rw [ne_eq,waveZero _ _ _ p,ex]
    exact (sin_pos_of_pos_of_lt_pi py ((min_le_right _ H).trans_lt
      (by unfold H;linarith [pi_pos]))).ne'

def Nodes (c : ℝ) (u : ℝ → ℝ) (j : ℕ) :=
  ∃ z : ℕ → ℝ, BijOn z (Ioo 0 j) {x | x ∈ Ioo 0 (2*c) ∧ u x = 0}

lemma nodal (h : Well ρ c) (p : 0 < t) (r : Ray ρ c t f) {j : ℕ}
    (endp : f (2*c) = j*π) : Nodes c (wave ρ f c t) j := by
  have incf := Ray.inc h r p
  have get (k : ℕ) (hk : k ∈ Ioo 0 j) : ∃ x ∈ Ioo 0 (2*c), f x = k*π := by
    have pk : f 0 < k*π := by rw [r.1];exact mul_pos (by exact_mod_cast hk.1) pi_pos
    have lk : (k:ℝ)*π < f (2*c) := by rw [endp];exact mul_lt_mul_of_pos_right (by exact_mod_cast hk.2) pi_pos
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc (endIn h).1 r.ct
      (show (k:ℝ)*π ∈ Icc (f 0) (f (2*c)) from ⟨pk.le,lk.le⟩)
    exact ⟨x,⟨(incf.lt_iff_lt (zeroIn h) hx).mp (pk.trans_eq e.symm),
      (incf.lt_iff_lt hx (endIn h)).mp (e.trans_lt lk)⟩,e⟩
  choose! z mem eq using get
  refine ⟨z,?_,?_,?_⟩
  · intro k hk
    refine ⟨mem k hk,?_⟩
    rw [waveZero _ _ _ p,eq k hk,sin_nat_mul_pi]
  · intro i hi k hk e
    have b := (eq i hi).symm.trans ((congrArg f e).trans (eq k hk))
    exact_mod_cast mul_right_cancel₀ pi_pos.ne' b
  · rintro x ⟨hx,g⟩
    have a := Ioo_subset_Icc_self hx
    have b := incf (zeroIn h) a hx.1
    rw [r.1] at b
    obtain ⟨k,hk,e⟩ := (sineNat b).mp ((waveZero _ _ _ p _).mp g)
    have l := incf a (endIn h) hx.2
    rw [endp,e] at l
    have ik : k ∈ Ioo 0 j := ⟨hk,by exact_mod_cast lt_of_mul_lt_mul_right l pi_pos.le⟩
    exact ⟨k,ik,incf.injOn (Ioo_subset_Icc_self (mem k ik)) a ((eq k ik).trans e.symm)⟩

structure Actual (ρ : ℝ → ℝ) (c : ℝ) (T : ℕ → ℝ) : Prop where
  well : Well ρ c
  order : StrictMono T
  zero : T 0 = 0
  spectrum : ∀ t, DD ρ c t ↔ ∃ j : ℕ, 0 < j ∧ t = T j
  oscillation : ∀ j : ℕ, 0 < j → ∃ u v, Sol ρ c (T j) u v ∧ u 0 = 0 ∧ v 0 = 1 ∧
    u (2*c) = 0 ∧ Nodes c u j

theorem sturm (h : Well ρ c) (s : Shots ρ c F T) : Actual ρ c T := by
  refine ⟨h,s.order,s.atZero,?_,?_⟩
  · intro t
    constructor
    · intro d
      have p := d.1
      have r := s.ray t
      have a := Ray.inc h r p (zeroIn h) (endIn h) (by linarith [h.center])
      rw [r.1] at a
      obtain ⟨j,hj,b⟩ := (sineNat a).mp ((endZero h p r).mp d)
      have m : StrictMono (fun z => F z c) := fun _ _ lt => shootLT h (s.ray _) (s.ray _) lt
      exact ⟨j,hj,m.injective (((mirror h r j).mp b).trans (s.hit j).symm)⟩
    · rintro ⟨j,hj,rfl⟩
      rw [endZero h (s.positive hj) (s.ray _),(mirror h (s.ray _) j).mpr (s.hit j),sin_nat_mul_pi]
  · intro j hj
    have p := s.positive hj
    have r := s.ray (T j)
    obtain ⟨sol,z,v⟩ := solve h r p
    have b := (mirror h r j).mpr (s.hit j)
    exact ⟨_,_,sol,z,v,(waveZero _ _ _ p _).mpr (by rw [b,sin_nat_mul_pi]),nodal h p r b⟩

end Rate


