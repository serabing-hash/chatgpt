import Contrast
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

theorem threeRoots (pq : 0 < q) (pd : 0 < d) :
    let S := freq false 1 q d
    let β := S 1*H
    0 < β ∧ β < H ∧ β + arctan (q*tan β) = H ∧
    S 1 = 1-(2/π)*arctan (√q) ∧ S 3 = 2-S 1 := by
  let t := freq false 1 q d 1
  obtain ⟨hz,pt⟩ := root pq pd false 1 1 (by decide)
  change 0 < t at pt
  have z : jump q t + t = 1 := by simpa [phase,chain,t] using hz
  have lt : t < 1 := by
    have l := inc pq pt
    rw [jump0] at l
    linarith
  have pb := mul_pos pt hp
  have lb := mul_lt_of_lt_one_left hp lt
  obtain ⟨b,bp,u,v⟩ := phaseJump_vector pq (t*H)
  have a : phaseJump q (t*H) = π/2-t*H := by
    rw [show π/2-t*H = (1-t)*H by unfold H;ring]
    exact (div_eq_iff hp.ne').mp (show jump q t = 1-t by linarith)
  rw [a,cos_pi_div_two_sub] at u
  rw [a,sin_pi_div_two_sub] at v
  have ps := sin_pos_of_pos_of_lt_pi pb (lt_trans lb (by unfold H;linarith [pi_pos]))
  have pc : 0 < cos (t*H) := u ▸ mul_pos bp ps
  have bb : b^2 = q := by
    apply mul_right_cancel₀ ps.ne'
    rw [sq,mul_assoc,u,v]
  have eq : arctan b = π/2-t*H := by
    have tt : tan (π/2-t*H) = b := by
      rw [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
      exact (div_eq_iff ps.ne').mpr u.symm
    rw [←tt,arctan_tan (by change -H < H-t*H;linarith [hp]) (by linarith)]
  refine ⟨pb,lb,?_,?_,?_⟩
  · change t*H + arctan (q*tan (t*H)) = H
    rw [tan_eq_sin_div_cos,←mul_div_assoc,←v,mul_div_cancel_right₀ _ pc.ne',eq]
    unfold H;ring
  · change t = _
    rw [←bb,Real.sqrt_sq bp.le,eq]
    unfold H
    have := pi_pos
    field_simp
    ring
  · apply (regular pq pd false 1).2.1.injective
    rw [(root pq pd false 1 3 (by decide)).1]
    simp only [phase, Bool.false_eq_true, ↓reduceIte, chain, zero_add]
    change ((3:ℕ):ℝ) = jump q (2-t) + (2-t)
    have h := jumpAdd q (-t) 1
    rw [jumpNeg] at h
    norm_num at h ⊢
    rw [show 2-t = -t+2 by ring,h]
    linarith

def firstDeficit (s : ℝ) :=
  let S := freq false 1 (s^6) (s^2)
  1-S 1/(S (rank false 1)*U false 1 1)

theorem threeLimit :
    Tendsto (fun s => firstDeficit s / s^3) (𝓝[>] (0:ℝ)) (𝓝 (4/π)) := by
  have h : Tendsto (fun s : ℝ => s^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).pow 3).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have p : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have dn : Tendsto (fun s : ℝ => s^3) (𝓝[>] (0:ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,p.mono fun s ps => (pow_pos ps 3).ne'⟩
  have lim : Tendsto (fun s : ℝ => arctan (s^3)/s^3) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [Function.comp_def,slope_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_arctan 0)).comp dn
  have ar : Tendsto (fun s : ℝ => arctan (s^3)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_arctan.tendsto 0).comp h
  have u := (lim.const_mul (4/π)).div ((ar.const_mul (2/π)).const_add 1) (by norm_num)
  simp only [mul_one,mul_zero,add_zero,div_one] at u
  apply u.congr'
  filter_upwards [p] with s ps
  obtain ⟨_,_,_,a,b⟩ := threeRoots (q:=s^6) (d:=s^2) (by positivity) (by positivity)
  have us : U false 1 1 = 1 := by norm_num [U,cell,rank]
  have sr : √(s^6) = s^3 := by rw [show s^6 = (s^3)^2 by ring,Real.sqrt_sq (by positivity)]
  unfold firstDeficit
  dsimp only
  rw [us,mul_one,show rank false 1 = 3 by decide,b,a,sr]
  simp only [Pi.div_apply]
  have pa := Real.arctan_strictMono (pow_pos ps 3)
  rw [arctan_zero] at pa
  have g : 0 < 1+2/π*arctan (s^3) := by positivity
  rw [show 2-(1-2/π*arctan (s^3)) = 1+2/π*arctan (s^3) by ring]
  field_simp
  ring
end Rate
#print axioms Rate.threeRoots
#print axioms Rate.threeLimit
