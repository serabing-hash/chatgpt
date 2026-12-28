import Result4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

/-- The argument is s, restricted to the stated punctured neighborhood. -/
abbrev smallS := {s : ℝ // 0 < s ∧ s^2 ≤ 1/128}

theorem evenFamily (a : ℕ) :
    ∃ (ρ : smallS → ℝ → ℝ) (T : smallS → ℕ → ℝ), ∀ s : smallS,
      Actual (ρ s) (1/2) (T s) ∧
      (s:ℝ)^2/(8*(a+1:ℝ)) ≤ deviation true a (T s) ∧
      deviation true a (T s) ≤ 15*(s:ℝ)^2 := by
  choose ρ T prop using (fun s : smallS => smoothEven a s.property.1 s.property.2)
  exact ⟨ρ,T,fun s => ⟨(prop s).1,(prop s).2.2.1,(prop s).2.2.2.1⟩⟩

theorem oddFamily (a : ℕ) (ha : 1 ≤ a) :
    ∃ (ρ : smallS → ℝ → ℝ) (T : smallS → ℕ → ℝ), ∀ s : smallS,
      Actual (ρ s) (1/2) (T s) ∧
      (s:ℝ)^3/8 ≤ deviation false a (T s) ∧
      deviation false a (T s) ≤ 45*(s:ℝ)^3 := by
  choose ρ T prop using (fun s : smallS => smoothOdd a ha s.property.1 s.property.2)
  exact ⟨ρ,T,fun s => ⟨(prop s).1,(prop s).2.2.1,(prop s).2.2.2.1⟩⟩

theorem firstMode {ε : ℝ} (p : 0 < ε) :
    ∃ ρ T, Actual ρ (1/2) T ∧ deviation false 0 T < ε := by
  let δ := min (ε/30) (1/128)
  have pd : 0 < δ := by unfold δ;positivity
  have sd : δ ≤ 1/128 := min_le_right _ _
  have ld : δ ≤ ε/30 := min_le_left _ _
  have pq : 0 < δ^2/8 := by positivity
  obtain ⟨ρ,T,ac,g⟩ := unitModel pq (by nlinarith) pd pd (by linarith) false 0
  have u := uniform pq pd sd le_rfl false 0 T g
  have z := devBounds u (by decide : 0 < (1:ℕ)) (abs_nonneg _)
  exact ⟨ρ,T,ac,z.2.trans_lt (by linarith)⟩

end Rate
