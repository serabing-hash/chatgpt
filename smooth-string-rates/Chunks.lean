import Stair
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {e : ℝ} {n : ℕ}
structure Chunk (ρ : ℝ → ℝ) (a b : ℝ) : Prop where
  int : IntervalIntegrable ρ volume a b
  pos : ∀ x ∈ Ico a b, 0 < ρ x
  ct : ∀ x ∈ Ico a b, ContinuousWithinAt ρ (Ioi x) x

lemma Chunk.join (i : Chunk ρ a b) (j : Chunk ρ b c) : Chunk ρ a c := by
  refine ⟨i.int.trans j.int,?_,?_⟩
  · intro x hx
    rcases lt_or_ge x b with l|l
    · exact i.pos _ ⟨hx.1,l⟩
    · exact j.pos _ ⟨l,hx.2⟩
  · intro x hx
    rcases lt_or_ge x b with l|l
    · exact i.ct _ ⟨hx.1,l⟩
    · exact j.ct _ ⟨l,hx.2⟩

lemma chunkOf (p : a < b) (pw : 0 < w) (h : ∀ x ∈ Ico a b, ρ x = w^2) :
    Chunk ρ a b := by
  refine ⟨?_,fun x hx => by rw [h x hx];positivity,?_⟩
  · have i : IntervalIntegrable (fun _ : ℝ => w^2) volume a b := intervalIntegrable_const
    apply i.congr
    rw [uIoc_of_le p.le,EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ b from by rw [ae_iff];simp] with x hn hx
    exact (h x ⟨hx.1.le,lt_of_le_of_ne hx.2 hn⟩).symm
  · intro x hx
    apply (show ContinuousWithinAt (fun _ => w^2) (Ioi x) x from continuousWithinAt_const).congr_of_eventuallyEq _ (h _ hx)
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy using h y ⟨hx.1.trans hy.1.le,hy.2⟩

lemma Plate.flip (h : Plate ρ c a b w) : ∀ z ∈ Ico (2*c-b) (2*c-a), ρ z = w^2 := by
  intro z hz
  simpa [show 2*c-(2*c-z)=z by ring] using h.right (2*c-z)
    ⟨by linarith [hz.2],by linarith [hz.1]⟩

lemma Plate.chunks (h : Plate ρ c a b w) (p : a < b) (pw : 0 < w) :
    Chunk ρ a b ∧ Chunk ρ (2*c-b) (2*c-a) :=
  ⟨chunkOf p pw h.left,chunkOf (by linarith) pw h.flip⟩

lemma Stair.chunk (i : Stair ρ q d e c n w a b) (pq : 0 < q) (pw : 0 < w) :
    Chunk ρ b (2*c-b) := by
  induction n generalizing a b w with
  | zero =>
    rw [Stair] at i
    obtain ⟨h,k⟩ := i.2.2.2.chunks (i.2.1.trans_lt i.2.2.1) pw
    rw [show 2*c-c=c by ring] at k
    exact h.join k
  | succ n ih =>
    rw [Stair] at i
    obtain ⟨l,p,_,r,s⟩ := i
    obtain ⟨h,k⟩ := r.chunks (l.trans_lt p) pw
    exact (h.join (ih s (mul_pos pq pw))).join k

lemma Stair.weight (i : Stair ρ q d e c n 1 0 0) (pq : 0 < q) (endpt : 0 < ρ (2*c-0)) :
    Weight ρ 0 (2*c) := by
  have h := i.chunk pq zero_lt_one
  rw [sub_zero] at h endpt
  refine ⟨h.int,?_,fun _ hx => h.ct _ ⟨hx.1.le,hx.2⟩⟩
  intro x hx
  rcases hx.2.eq_or_lt with l|l
  · rwa [l]
  · exact h.pos _ ⟨hx.1,l⟩

lemma travel (i : Stair ρ q d e c n w a b) (pq : 0 < q) (pw : 0 < w) (pt : 0 < t)
    (k : ℕ) (arr : Arrive ρ c t b w (early q e t k - t*w*(a-b)/H)) :
    ∃ W, 0 < W ∧ Arrive ρ c t c W (earlyPhase q d e (k+n) t) := by
  have ph := hp
  induction n generalizing a b w k with
  | zero =>
    rw [Stair] at i
    obtain ⟨l,u,p,h⟩ := i
    have z := fly arr pt pw (u.trans_lt p) h
    refine ⟨w,pw,?_⟩
    rw [earlyPhase,Nat.add_zero,show early q e t k+d*t =
      early q e t k-t*w*(a-b)/H+t*w*(c-b)/H by rw [l];field_simp;ring]
    exact z
  | succ n ih =>
    rw [Stair] at i
    obtain ⟨l,u,_,h,s⟩ := i
    have z := resetFrame (fly arr pt pw (l.trans_lt u) h) pq
    rw [show k+n.succ=k+1+n by omega]
    apply ih s (mul_pos pq pw) (k+1)
    rw [show early q e t k - t*w*(a-b)/H+t*w*(edge a w e-b)/H =
        early q e t k+(1-e/2)*t by unfold edge;field_simp;ring] at z
    have r : t*(q*w)*(a+H/w-edge a w e)/H=q*(e/2)*t := by unfold edge;field_simp;ring
    rw [early,r,add_sub_cancel_right]
    exact z

theorem stairMinMax (i : Stair ρ q d e c n 1 0 0) (pq : 0 < q) (pt : 0 < t)
    (endpt : 0 < ρ (2*c-0)) (j : ℕ) (pj : 0 < j) (hit : earlyPhase q d e n t = j) :
    IsLeast (levels ρ 0 (2*c) j) (t^2) := by
  have z := launch ρ c t 1
  obtain ⟨W,p,arr⟩ := travel i pq zero_lt_one pt 0 (by simpa [early] using z)
  rw [zero_add,hit] at arr
  exact stepRayleigh arr i.start.2.1 p pt pj (i.weight pq endpt)
end Rate.Variation
