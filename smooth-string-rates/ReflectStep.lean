import Flight
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

lemma nodeCount {j : ℕ} (pc : 0 < c) (ct : ContinuousOn f (Icc 0 (2*c)))
    (incf : StrictMonoOn f (Icc 0 (2*c))) (start : f 0 = 0) (endp : f (2*c) = j*π)
    (zz : ∀ x ∈ Icc 0 (2*c), u x = 0 ↔ sin (f x) = 0) : Nodes c u j := by
  have ed := right_mem_Icc.mpr (show 0 ≤ 2*c by positivity)
  have st := left_mem_Icc.mpr ed.1
  have get (k : ℕ) (hk : k ∈ Ioo 0 j) : ∃ x ∈ Ioo 0 (2*c), f x = k*π := by
    have pk : f 0 < k*π := by rw [start];exact mul_pos (by exact_mod_cast hk.1) pi_pos
    have lk : (k:ℝ)*π < f (2*c) := by rw [endp];exact mul_lt_mul_of_pos_right (by exact_mod_cast hk.2) pi_pos
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc ed.1 ct
      (show (k:ℝ)*π ∈ Icc (f 0) (f (2*c)) from ⟨pk.le,lk.le⟩)
    exact ⟨x,⟨(incf.lt_iff_lt st hx).mp (pk.trans_eq e.symm),
      (incf.lt_iff_lt hx ed).mp (e.trans_lt lk)⟩,e⟩
  choose! z mem eq using get
  refine ⟨z,?_,?_,?_⟩
  · intro k hk
    refine ⟨mem k hk,?_⟩
    rw [zz _ (Ioo_subset_Icc_self (mem k hk)),eq k hk,sin_nat_mul_pi]
  · intro i hi k hk e
    have b := (eq i hi).symm.trans ((congrArg f e).trans (eq k hk))
    exact_mod_cast mul_right_cancel₀ pi_pos.ne' b
  · rintro x ⟨hx,g⟩
    have a := Ioo_subset_Icc_self hx
    have b := incf st a hx.1
    rw [start] at b
    obtain ⟨k,hk,e⟩ := (sineNat b).mp ((zz _ a).mp g)
    have l := incf a ed hx.2
    rw [endp,e] at l
    have ik : k ∈ Ioo 0 j := ⟨hk,by exact_mod_cast lt_of_mul_lt_mul_right l pi_pos.le⟩
    exact ⟨k,ik,incf.injOn (Ioo_subset_Icc_self (mem k ik)) a ((eq k ik).trans e.symm)⟩


theorem stepRayleigh {j : ℕ} (arr : Arrive ρ c t c w j) (pc : 0 < c) (pw : 0 < w)
    (pt : 0 < t) (pj : 0 < j) (wt : Weight ρ 0 (2*c)) :
    IsLeast (levels ρ 0 (2*c) j) (t^2) := by
  obtain ⟨u,v,F,A,h,_,e,l,r⟩ := arr
  let S := (-1:ℝ)^j
  have sn : S ≠ 0 := pow_ne_zero _ (by norm_num)
  let U := fun x => -S*u (2*c-x)
  let V := fun x => S*v (2*c-x)
  let G := fun x => j*π-F (2*c-x)
  have rc : c ≤ 2*c := by linarith
  have back (x) (hx : x ∈ Icc c (2*c)) : 2*c-x ∈ Icc 0 c :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have z : j*π-F c = F c := by rw [e,H];ring
  have uc : u c = U c := by
    unfold U;rw [show 2*c-c=c by ring]
    have s := sin_nat_mul_pi_sub (F c) j
    rw [z] at s
    apply mul_left_cancel₀ (mul_pos pt pw).ne'
    change sin (F c) = -(S*sin (F c)) at s
    linear_combination (1+S)*r + A*s
  have vc : v c = V c := by
    unfold V;rw [show 2*c-c=c by ring]
    have s := cos_nat_mul_pi_sub (F c) j
    rw [z] at s
    change cos (F c) = S*cos (F c) at s
    linear_combination (1-S)*l + A*s
  have fc : F c = G c := by unfold G;rw [show 2*c-c=c by ring,z]
  have du (x) (hx : x ∈ Icc c (2*c)) : HasDerivAt U (V x) x := by
    convert (((h.du _ (back _ hx)).comp x ((hasDerivAt_id' x).const_sub (2*c))).const_mul (-S)) using 1
    unfold V;ring
  have cv : ContinuousOn V (Icc c (2*c)) := continuousOn_const.mul
    (h.cv.comp (continuousOn_const.sub continuousOn_id) (fun x hx => back x hx))
  have ct := spliceCont pc.le rc fc h.ct
    (continuousOn_const.sub (h.ct.comp (continuousOn_const.sub continuousOn_id)
      (fun x hx => back x hx)))
  have sm := spliceMono pc.le rc fc h.inc (by
    intro x hx y hy lt
    exact sub_lt_sub_left (h.inc (back _ hy) (back _ hx) (sub_lt_sub_left lt _)) _)
  have st : splice c F G 0 = 0 := (spl pc.le).trans h.start
  have ed : splice c F G (2*c) = j*π := by rw [spr fc rc];simp [G,h.start]
  have zz (x) (hx : x ∈ Icc 0 (2*c)) : splice c u U x = 0 ↔ sin (splice c F G x) = 0 := by
    rcases le_total x c with k|k
    · rw [spl k,spl k];exact h.zeros x ⟨hx.1,k⟩
    · rw [spr uc k,spr fc k]
      unfold U G
      rw [sin_nat_mul_pi_sub]
      simp only [←show S = (-1:ℝ)^j from rfl,neg_eq_zero,mul_eq_zero,sn,false_or,
        h.zeros _ (back x ⟨k,hx.2⟩)]
  have p2 : 0 ≤ 2*c := by positivity
  apply fromNodes (v:=splice c v V) _ pc
    ((zz _ (left_mem_Icc.mpr p2)).mpr (by rw [st,sin_zero]))
    ((zz _ (right_mem_Icc.mpr p2)).mpr (by rw [ed,sin_nat_mul_pi]))
    (nodeCount pc ct sm st ed zz) pj
  refine ⟨wt,seamDer pc.le rc uc vc h.du du,spliceCont pc.le rc vc h.cv cv,?_,?_⟩
  · intro x hx
    rcases lt_or_ge x c with k|k
    · rw [spl k.le]
      apply (h.dr x ⟨hx.1.le,k⟩).congr_of_eventuallyEq _ (spl k.le)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds k)] with y hy using spl (le_of_lt hy)
    · rw [spr uc k]
      have d := h.dl (2*c-x) ⟨by linarith [hx.2],by linarith⟩
      rw [show 2*c-(2*c-x)=x by ring] at d
      have dv : HasDerivWithinAt V (-(t^2)*ρ x*U x) (Ioi x) x := by
        convert (d.comp (h:=fun y => 2*c-y) x
          (((hasDerivAt_id' x).const_sub (2*c)).hasDerivWithinAt (s:=Ioi x))
          (fun y hy => show 2*c-y < 2*c-x from sub_lt_sub_left (show x < y from hy) (2*c))).const_mul S using 1
        unfold U;ring
      exact dv.congr (fun y hy => spr vc (k.trans (le_of_lt hy))) (spr vc k)
  · intro x hx
    rcases le_total x c with k|k
    · rw [spl k,spl k];exact h.simple x ⟨hx.1,k⟩
    · rw [spr uc k,spr vc k]
      intro eq
      exact mul_ne_zero sn (h.simple _ (back _ ⟨k,hx.2⟩)
        ((mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr sn)))
end Rate.Variation
