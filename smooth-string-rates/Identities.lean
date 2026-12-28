import Together
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}

-- Additional check after Proposition 2.2.
theorem endpointProduct {u v : ℝ → ℝ} (h : Well ρ c) (r : Sol ρ c t u v)
    (u0 : u 0 = 0) (v0 : v 0 = 1) : u (2*c) = 2*u c*v c := by
  have rev : Sol ρ c t (fun x => u (2*c-x)) (fun x => -v (2*c-x)) := by
    intro x hx
    obtain ⟨m,n⟩ := r (2*c-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    constructor
    · convert m.comp x ((hasDerivAt_id' x).const_sub (2*c)) using 1
      ring
    · convert (n.comp x ((hasDerivAt_id' x).const_sub (2*c))).neg using 1
      rw [h.symm x]
      ring
  have z := wronskian h r rev (midIn h)
  rw [show 2*c-c=c by ring,sub_zero,u0,v0] at z
  linarith

-- Absolute error at the first rank for the step string.
def stepGap (s : ℝ) :=
  let S := freq false 1 (s^6) (s^2)
  |S 1/(S (rank false 1)*U false 1 1)-1|

theorem threeAbs :
    Tendsto (fun s => stepGap s / s^3) (𝓝[>] (0:ℝ)) (𝓝 (4/π)) := by
  apply threeLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have p : 0 < s := hs
  have pq := pow_pos p 6
  have pd := pow_pos p 2
  obtain ⟨_,_,_,a,b⟩ := threeRoots pq pd
  have p3 := (root pq pd false 1 3 (by decide)).2
  have l : freq false 1 (s^6) (s^2) 1 ≤ freq false 1 (s^6) (s^2) 3 := by
    rw [b,a]
    have u := Real.arctan_strictMono (Real.sqrt_pos.mpr pq)
    rw [arctan_zero] at u
    have y : 0 < 2/π*arctan (√(s^6)) := by positivity
    linarith
  unfold firstDeficit stepGap
  dsimp only
  rw [show U false 1 1 = 1 by norm_num [U,cell,rank],mul_one,show rank false 1 = 3 by decide,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ p3).mpr (by simpa using l))),neg_sub]
end Rate
#print axioms Rate.endpointProduct
#print axioms Rate.threeAbs
