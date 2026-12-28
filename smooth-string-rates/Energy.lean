import Identities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Dimension.Constructions
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

def en (g : ℝ → ℝ) (a b : ℝ) := ∫ z in a..b, (g z)^2
def mass (ρ f : ℝ → ℝ) (a b : ℝ) := ∫ z in a..b, ρ z*(f z)^2

-- One-dimensional absolutely continuous representative with square-integrable velocity.
structure Path (f g : ℝ → ℝ) (a b : ℝ) : Prop where
  ct : ContinuousOn f (Icc a b)
  int : IntervalIntegrable g volume a b
  sq : IntervalIntegrable (fun z => g z ^ 2) volume a b
  diff : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∫ z in x..y, g z) = f y - f x

lemma subint (h : IntervalIntegrable f volume a b) (l : a ≤ x) (p : x ≤ y) (r : y ≤ b) :
    IntervalIntegrable f volume x y := by
  apply h.mono_set
  rw [uIcc_of_le p,uIcc_of_le (l.trans (p.trans r))]
  exact Icc_subset_Icc l r

lemma Path.sub (h : Path f g a b) (l : a ≤ x) (p : x ≤ y) (r : y ≤ b) : Path f g x y :=
  ⟨h.ct.mono (Icc_subset_Icc l r),subint h.int l p r,subint h.sq l p r,
   fun i j hi ij hj => h.diff i j (l.trans hi) ij (hj.trans r)⟩

lemma Path.cs (h : Path f g a b) (lt : a < b) :
    (f b-f a)^2 ≤ (b-a)*en g a b := by
  let p := (f b-f a)/(b-a)
  have i : IntervalIntegrable (fun z => (2*p)*g z) volume a b := h.int.const_mul _
  have j : IntervalIntegrable (fun _ : ℝ => p^2) volume a b := intervalIntegrable_const
  have k := integral_mono_on lt.le i (h.sq.add j) (fun z _ => by
    linarith [sq_nonneg (g z-p)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add h.sq j,intervalIntegral.integral_const,smul_eq_mul,
    h.diff a b le_rfl lt.le le_rfl] at k
  have v : 0 < b-a := sub_pos.mpr lt
  have eq : p*(b-a) = f b-f a := div_mul_cancel₀ _ v.ne'
  unfold en
  nlinarith only [mul_le_mul_of_nonneg_left k v.le,congrArg (fun z : ℝ => z^2) eq,
    congrArg (fun z : ℝ => z*(f b-f a)) eq]

lemma primitiveCt (h : IntervalIntegrable f volume a b) (p : a ≤ b) :
    ContinuousOn (fun x => ∫ z in a..x, f z) (Icc a b) := by
  rw [← uIcc_of_le p]
  exact continuousOn_primitive_interval (intervalIntegrable_iff'.mp h)

lemma Path.inc (h : Path f g a b) (l : a ≤ x) (p : x ≤ y) (r : y ≤ b) :
    en g a y - en g a x = en g x y := by
  unfold en
  rw [←integral_add_adjacent_intervals (subint h.sq le_rfl l (p.trans r))
    (subint h.sq l p r)]
  ring

structure Weight (ρ : ℝ → ℝ) (a b : ℝ) : Prop where
  int : IntervalIntegrable ρ volume a b
  pos : ∀ x ∈ Icc a b, 0 < ρ x
  right : ∀ x ∈ Ioo a b, ContinuousWithinAt ρ (Ioi x) x

lemma Weight.sub (h : Weight ρ a b) (l : a ≤ x) (p : x ≤ y) (r : y ≤ b) :
    Weight ρ x y :=
  ⟨subint h.int l p r,fun _ hx => h.pos _ (Icc_subset_Icc l r hx),
   fun _ hx => h.right _ (Ioo_subset_Ioo l r hx)⟩

lemma massInt (w : Weight ρ a b) (p : a ≤ b) (ct : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun z => ρ z*f z^2) volume a b :=
  w.int.mul_continuousOn (by rw [uIcc_of_le p];exact ct.pow 2)

lemma massDer (w : Weight ρ a b) (ct : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivWithinAt (mass ρ f a) (ρ x*f x^2) (Ioi x) x := by
  have i := massInt w (hx.1.trans hx.2).le ct
  have m := subint i le_rfl hx.1.le hx.2.le
  have n := subint i hx.1.le hx.2.le le_rfl
  apply HasDerivWithinAt.mono _ (Ioi_subset_Ici_self (a:=x))
  apply integral_hasDerivWithinAt_right (s:=Ici x) (t:=Ioi x) m
  · exact ⟨Ioc x b,Ioc_mem_nhdsGT hx.2,n.aestronglyMeasurable⟩
  · exact (w.right x hx).mul ((ct.continuousAt (Icc_mem_nhds hx.1 hx.2)).continuousWithinAt.pow 2)
end Rate.Variation
