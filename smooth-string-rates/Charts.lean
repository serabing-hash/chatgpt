import Variational
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {σ : ℝ → ℝ} {α β : ℝ} {P Q R S : ℝ → ℝ}

structure Change (P Q : ℝ → ℝ) (a b c d : ℝ) : Prop where
  first : P c = a
  last : P d = b
  mono : StrictMonoOn P (Icc c d)
  ct : ContinuousOn P (Icc c d)
  pull : ∀ f g, Path f g a b → Path (fun t => f (P t)) (fun t => Q t*g (P t)) c d

def InverseOnCells (P Q R S : ℝ → ℝ) (c d : ℝ) :=
  ∀ z ∈ Ioc c d, R (P z) = z ∧ Q z*S (P z) = 1

lemma chartBase (p : c < d) (pw : 0 < w) (l : w*c+x = a) (r : w*d+x = b) :
    Change (fun t => w*t+x) (fun _ => w) a b c d := by
  subst a b
  exact ⟨rfl,rfl,fun _ _ _ _ lt => add_lt_add_right (mul_lt_mul_of_pos_left lt pw) _,
    (continuous_const.mul continuous_id |>.add continuous_const).continuousOn,
    fun _ _ h => (affinePath p pw h).1⟩

lemma Change.join (l : a < x) (r : x < b) (q : c < y) (s : y < d)
    (h : Change P Q a x c y) (k : Change R S x b y d) :
    Change (splice y P R) (splice y Q S) a b c d := by
  have e := h.last.trans k.first.symm
  refine ⟨(spl q.le).trans h.first,(spr e s.le).trans k.last,
    spliceMono q.le s.le e h.mono k.mono,spliceCont q.le s.le e h.ct k.ct,?_⟩
  intro f g u
  have m := h.pull _ _ (u.sub le_rfl l.le r.le)
  have n := k.pull _ _ (u.sub l.le r.le le_rfl)
  apply joinPath q.le s.le
  · exact (pathChange (ρ:=fun _ => 1) q.le
      (fun t ht => by simp only [spl ht.2]) (fun t ht => by simp only [spl ht.2]) m).1
  · exact (pathChange (ρ:=fun _ => 1) s.le
      (fun t ht => by simp only [spr e ht.1])
      (fun t ht => by simp only [spr e ht.1.le,splice,if_neg (not_le.mpr ht.1)]) n).1

lemma glueInverse {P' Q' R' S' : ℝ → ℝ}
    (q : c < y) (s : y < d) (h : Change P Q a x c y) (k : Change R S x b y d)
    (i : InverseOnCells P Q P' Q' c y) (j : InverseOnCells R S R' S' y d) :
    InverseOnCells (splice y P R) (splice y Q S) (splice x P' R') (splice x Q' S') c d := by
  intro z hz
  rcases le_or_gt z y with l|l
  · have e : P z ≤ x := (h.mono.monotoneOn ⟨hz.1.le,l⟩ (right_mem_Icc.mpr q.le) l).trans_eq h.last
    rw [spl l,spl l,spl e,spl e]
    exact i z ⟨hz.1,l⟩
  · have e : x < R z := k.first.ge.trans_lt (k.mono (left_mem_Icc.mpr s.le) ⟨l.le,hz.2⟩ l)
    simp only [splice,if_neg (not_le.mpr l),if_neg (not_le.mpr e)]
    exact j z ⟨l,hz.2⟩

def Coordinates (a b c d : ℝ) :=
  ∃ P Q R S, Change P Q a b c d ∧ Change R S c d a b ∧
    InverseOnCells P Q R S c d ∧ InverseOnCells R S P Q a b

theorem charts (m : Matched ρ σ α β a b c d) : Coordinates a b c d := by
  induction m with
  | @tile a b c d w p q lo hi e z =>
    let k := (b-a)/(d-c)
    have pk : 0 < k := div_pos (sub_pos.mpr p) (sub_pos.mpr q)
    have h : k*(d-c) = b-a := div_mul_cancel₀ _ (sub_pos.mpr q).ne'
    have g : k⁻¹*(b-a) = d-c := by rw [←h,inv_mul_cancel_left₀ pk.ne']
    refine ⟨_,_,_,_,chartBase q pk (x:=a-k*c) (by ring) (by linarith),
      chartBase p (inv_pos.mpr pk) (x:=c-k⁻¹*a) (by ring) (by linarith),?_,?_⟩
    · intro t _
      exact ⟨by field_simp;ring,mul_inv_cancel₀ pk.ne'⟩
    · intro t _
      exact ⟨by field_simp;ring,inv_mul_cancel₀ pk.ne'⟩
  | join l r i j =>
    obtain ⟨u,v⟩ := l.ordered
    obtain ⟨w,z⟩ := r.ordered
    obtain ⟨_,_,_,_,A,B,C,D⟩ := i
    obtain ⟨_,_,_,_,E,F,G,H⟩ := j
    exact ⟨_,_,_,_,A.join u w v z E,B.join v z u w F,glueInverse v z A E C G,glueInverse u w B F D H⟩

theorem roundTrip (h : Change P Q a b c d) (k : Change R S c d a b)
    (i : InverseOnCells R S P Q a b) (f g : ℝ → ℝ) :
    EqOn (fun x => f (P (R x))) f (Icc a b) ∧
    EqOn (fun x => S x*(Q (R x)*g (P (R x)))) g (Ioc a b) := by
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with e|l
    · subst x; simp only [k.first,h.first]
    · simp only [(i x ⟨l,hx.2⟩).1]
  · intro x hx
    simp only [(i x hx).1,←mul_assoc,(i x hx).2,one_mul]
end Rate.Variation
