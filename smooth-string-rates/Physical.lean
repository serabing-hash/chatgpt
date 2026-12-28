import Sharp
noncomputable section
namespace Rate
set_option maxHeartbeats 800000
variable {q d t : ℝ}

open Real
/-- On rescaling a layer to [0,1], X = u', Y = t*w*u, v = t*w*length/H.
    Derive the phase equation from the two first-order equations. -/
theorem directionODE {X Y b θ : ℝ → ℝ} {x R v b' θ' : ℝ}
    (hX : X = fun z => b z*cos (H*θ z)) (hY : Y = fun z => b z*sin (H*θ z))
    (hx : HasDerivAt X (-(H*v)*R*Y x) x) (hy : HasDerivAt Y (H*v*X x) x)
    (hb : HasDerivAt b b' x) (ht : HasDerivAt θ θ' x) (p : 0 < b x) :
    HasDerivAt θ (v*(1+(R-1)*sin (H*θ x)^2)) x := by
  subst X;subst Y
  have u := (hb.mul (ht.const_mul H).cos).unique hx
  have w := (hb.mul (ht.const_mul H).sin).unique hy
  dsimp only at u w
  let c := cos (H*θ x)
  let s := sin (H*θ x)
  have e : c^2+s^2=1 := cos_sq_add_sin_sq _
  have g : b x*H*θ'*(c^2+s^2) = b x*H*v*(c^2+R*s^2) := by
    unfold c s
    linear_combination cos (H*θ x)*w - sin (H*θ x)*u
  rw [e,mul_one,show c^2+R*s^2=1+(R-1)*s^2 by linarith,mul_assoc (b x*H)] at g
  rw [← mul_left_cancel₀ (mul_pos p hp).ne' g]
  exact ht

theorem conflict (s : ℝ) (hp : 0 < s) (hs : s^2 ≤ 1/128)
    (f : ℕ → ℝ) (tr : ∀ j : ℕ, 0 < j → 0 < f j ∧ Trajectory true 0 (s^6) (s^2) (f j) j) :
    3/2 < f 3/f 2 := by
  have h := (abs_le.mp (quadratic hp hs true 0 f tr 3 (by decide))).1
  have g : U true 0 3 = 3 := by norm_num [U,cell,rank]
  rw [g,show rank true 0 = 2 from rfl,← div_div] at h
  linarith
end Rate
