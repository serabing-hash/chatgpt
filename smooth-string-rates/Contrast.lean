import Explicit
noncomputable section
open Real Set
namespace Rate
set_option maxHeartbeats 1300000
variable {q d e : ℝ}
theorem contrastCheck (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d)
    (pe : 0 < e) (se : e ≤ 1) (b : Bool) (a : ℕ) :
    let ρ := specific b a q d e
    (∀ x ∈ Icc (0:ℝ) 1, ρ (1/2) ≤ ρ x ∧ ρ x ≤ ρ 0) ∧
    ρ 0 / ρ (1/2) = 1/(q^(count b a))^2 + e/2 := by
  let D := lastLen b d
  let n := count b a
  have pD : 0 < D := by cases b <;> simp [D,lastLen,pd]
  obtain ⟨c,f,η,h,_,hc,hf,he,hl,_⟩ := explicitRaw pq sq pD pe se n zero_lt_one
  obtain ⟨C,g,hC,hg,hw,_⟩ := makeExplicit pq sq pD pe se n
  have pc := h.pc
  have ec : C = c := hC.trans hc.symm
  rw [ec] at hw
  change (∀ x ∈ Icc (0:ℝ) 1, unitDensity (exactWell q D e n) (width q D n 1) (1/2) ≤
    unitDensity (exactWell q D e n) (width q D n 1) x ∧
    unitDensity (exactWell q D e n) (width q D n 1) x ≤ unitDensity (exactWell q D e n) (width q D n 1) 0) ∧
    unitDensity (exactWell q D e n) (width q D n 1) 0 /
    unitDensity (exactWell q D e n) (width q D n 1) (1/2) = 1/(q^n)^2 + e/2
  rw [←hg,←hc]
  constructor
  · have h1 := normalized hw
    intro x hx
    have aux (y : ℝ) (p : y ∈ Icc (0:ℝ) (1/2)) :=
      And.intro (h1.left.antitoneOn p (right_mem_Icc.mpr (by norm_num)) p.2)
        (h1.left.antitoneOn (left_mem_Icc.mpr (by norm_num)) p p.1)
    rcases le_total x (1/2) with l|l
    · exact aux x ⟨hx.1,l⟩
    · rw [←h1.symm x]; exact aux _ ⟨by linarith [hx.2],by linarith⟩
  · have fg : ∀ x : ℝ, g x = f x + f (2*c-x) - f c + (η/c^2)*(c-x)^2 := by
      intro x
      rw [hg,hf,he,hc];rfl
    have e0 : g 0 = 1+η := by
      rw [fg,sub_zero,sub_zero,h.after (2*c) (by linarith),h.before 0 le_rfl,
        div_mul_cancel₀ _ (by positivity)]
      ring
    have em : g c = (q^n)^2 := by
      rw [fg,show 2*c-c=c by ring,sub_self,hl];ring
    unfold unitDensity
    rw [mul_zero,show 2*c*(1/2)=c by ring,e0,em,he,tilt,mul_one]
    field_simp
    ring
end Rate
#print axioms Rate.contrastCheck
