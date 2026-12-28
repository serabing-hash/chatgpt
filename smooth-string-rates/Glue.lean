import Nodal
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

lemma onOpen (p : a ≤ b) (e : EqOn f g (Ioc a b)) : (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le p]
  exact Eventually.of_forall (fun _ ht => e ht)

lemma intChange (p : a ≤ b) (e : EqOn f g (Ioc a b)) (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable g volume a b := by
  apply h.congr
  rw [uIoc_of_le p,EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall (fun _ ht => e ht)

lemma pathChange (p : a ≤ b) (ef : EqOn f u (Icc a b)) (eg : EqOn g v (Ioc a b))
    (h : Path f g a b) : Path u v a b ∧ en v a b = en g a b ∧ mass ρ u a b = mass ρ f a b := by
  have sq : EqOn (fun t => g t^2) (fun t => v t^2) (Ioc a b) := fun t ht => congrArg (fun a : ℝ => a^2) (eg ht)
  refine ⟨⟨h.ct.congr ef.symm,h.int.congr ?_,intChange p sq h.sq,?_⟩,(onOpen p sq).symm,?_⟩
  · rw [uIoc_of_le p,EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall (fun _ ht => eg ht)
  · intro x y l q r
    rw [←onOpen q (eg.mono (Ioc_subset_Ioc l r)),h.diff x y l q r,ef ⟨l,q.trans r⟩,ef ⟨l.trans q,r⟩]
  · exact onOpen p (fun t ht => by rw [ef (Ioc_subset_Icc_self ht)])

lemma joinPath (l : a ≤ c) (r : c ≤ b) (h : Path f g a c) (k : Path f g c b) :
    Path f g a b := by
  have i := h.int.trans k.int
  have z (y) (hy : y ∈ Icc a b) : (∫ t in a..y, g t) = f y-f a := by
    rcases le_total y c with u|u
    · exact h.diff a y le_rfl hy.1 u
    · rw [←integral_add_adjacent_intervals h.int (subint k.int le_rfl u hy.2),
        h.diff a c le_rfl l le_rfl,k.diff c y le_rfl u hy.2];ring
  have pl := l.trans r
  refine ⟨?_,i,h.sq.trans k.sq,?_⟩
  · apply ((primitiveCt i pl).add (continuousOn_const (c:=f a))).congr
    intro y hy
    simp only [z y hy,sub_add_cancel]
  · intro x y hx xy hy
    have e := integral_add_adjacent_intervals (subint i le_rfl hx (xy.trans hy)) (subint i hx xy hy)
    rw [z x ⟨hx,xy.trans hy⟩,z y ⟨hx.trans xy,hy⟩] at e
    linarith

lemma merge (l : a ≤ c) (r : c ≤ b) (w : Weight ρ a b) (h : Path f g a c) (k : Path f g c b) :
    Path f g a b ∧ en g a b = en g a c+en g c b ∧ mass ρ f a b = mass ρ f a c+mass ρ f c b :=
  ⟨joinPath l r h k,(integral_add_adjacent_intervals h.sq k.sq).symm,
   (integral_add_adjacent_intervals (massInt (w.sub le_rfl l r) l h.ct)
      (massInt (w.sub l r le_rfl) r k.ct)).symm⟩

def splice (c : ℝ) (f u : ℝ → ℝ) (x : ℝ) := if x ≤ c then f x else u x

lemma gluePath (l : a ≤ c) (r : c ≤ b) (w : Weight ρ a b) (h : Path f g a c) (k : Path u v c b)
    (e : f c = u c) :
    Path (splice c f u) (splice c g v) a b ∧
    en (splice c g v) a b = en g a c+en v c b ∧
    mass ρ (splice c f u) a b = mass ρ f a c+mass ρ u c b := by
  obtain ⟨i,j,m⟩ := pathChange (u:=splice c f u) (v:=splice c g v) (ρ:=ρ) l
    (fun _ hx => (if_pos hx.2).symm) (fun _ hx => (if_pos hx.2).symm) h
  obtain ⟨i',j',m'⟩ := pathChange (u:=splice c f u) (v:=splice c g v) (ρ:=ρ) r (by
    intro x hx
    rcases hx.1.eq_or_lt with eq|lt
    · subst x; simp [splice,e]
    · exact (if_neg (not_le.mpr lt)).symm) (fun _ hx => (if_neg (not_le.mpr hx.1)).symm) k
  simpa only [j,j',m,m'] using merge l r w i i'
end Rate.Variation
