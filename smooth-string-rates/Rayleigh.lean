import Glue
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

abbrev Coef (j : ℕ) := Fin j → ℝ
abbrev Frame (j : ℕ) := ℝ → (Coef j →ₗ[ℝ] ℝ)
def val {j : ℕ} (A : Frame j) (z : Coef j) (x : ℝ) := A x z

-- Each nonzero coefficient vector must have strictly positive mass.
def levels (ρ : ℝ → ℝ) (a b : ℝ) (j : ℕ) : Set ℝ :=
  {R | ∃ A B : Frame j, A a = 0 ∧ A b = 0 ∧ ∀ z : Coef j, z ≠ 0 →
      Path (val A z) (val B z) a b ∧ 0 < mass ρ (val A z) a b ∧ en (val B z) a b / mass ρ (val A z) a b ≤ R}

def EqualFrame (ρ : ℝ → ℝ) (K a b : ℝ) (j : ℕ) :=
  ∃ A B : Frame j, A a = 0 ∧ A b = 0 ∧ ∀ z : Coef j,
      Path (val A z) (val B z) a b ∧ en (val B z) a b = K*mass ρ (val A z) a b ∧
        0 ≤ mass ρ (val A z) a b ∧ (z ≠ 0 → 0 < mass ρ (val A z) a b)

def VanishLower (ρ : ℝ → ℝ) (K a b : ℝ) (Z : Finset ℝ) :=
  ∀ f g, Path f g a b → f a = 0 → f b = 0 → (∀ x ∈ Z, f x = 0) →
    K*mass ρ f a b ≤ en g a b

def tailMap (n : ℕ) : Coef (n+1) →ₗ[ℝ] Coef n :=
  LinearMap.pi fun i => LinearMap.proj i.succ

lemma assemble {n : ℕ} (m : Motion ρ u v K a b) (l : a < c) (r : c < b)
    (ua : u a = 0) (uc : u c = 0) (clear : Clear u a c)
    (h : EqualFrame ρ K c b n) : EqualFrame ρ K a b (n+1) := by
  obtain ⟨A,B,ac,ab,k⟩ := h
  let F : Frame (n+1) := fun x => u x • LinearMap.proj 0
  let G : Frame (n+1) := fun x => (A x).comp (tailMap n)
  let D : Frame (n+1) := fun x => if x ≤ c then F x else G x
  let V : Frame (n+1) := fun x => if x ≤ c then v x • LinearMap.proj 0 else (B x).comp (tailMap n)
  refine ⟨D,V,by simp [D,l.le,F,ua],by simp [D,not_le.mpr r,G,ab],?_⟩
  intro z
  let y := tailMap n z
  obtain ⟨hg,eg,mg,pg⟩ := k y
  obtain ⟨hf,ef,mf,pf⟩ := singleMode (m.sub le_rfl l.le r.le) l ua uc clear (z 0)
  have eq : val D z = splice c (fun x => z 0*u x) (val A y) := by
    funext x
    by_cases p : x ≤ c
    · simp [val,D,p,F,splice,mul_comm]
    · simp [val,D,p,G,splice,y]
  have ev : val V z = splice c (fun x => z 0*v x) (val B y) := by
    funext x
    by_cases p : x ≤ c
    · simp [val,V,p,splice,mul_comm]
    · simp [val,V,p,splice,y]
  rw [eq,ev]
  obtain ⟨hp,ep,mp⟩ := gluePath l.le r.le m.wt hf hg (by simp [uc,val,ac])
  refine ⟨hp,by rw [ep,mp,ef,eg,mul_add],by rw [mp];exact add_nonneg mf mg,?_⟩
  intro nz
  rw [mp]
  by_cases a0 : z 0 = 0
  · have ny : y ≠ 0 := by
      intro zy
      apply nz
      funext i
      refine Fin.cases a0 (fun j => ?_) i
      exact congrFun zy j
    exact add_pos_of_nonneg_of_pos mf (pg ny)
  · exact add_pos_of_pos_of_nonneg (pf a0) mg

lemma nodalSides (m : Motion ρ u v K a b) (p : a < b) (ua : u a = 0) (ub : u b = 0)
    (Z : Finset ℝ) (hz : ∀ x, x ∈ Z ↔ x ∈ Ioo a b ∧ u x = 0)
    (n : ℕ) (sz : Z.card = n) :
    EqualFrame ρ K a b (n+1) ∧ VanishLower ρ K a b Z := by
  induction n generalizing a Z with
  | zero =>
    have clr : Clear u a b := by
      intro x hx z
      have g := (hz x).mpr ⟨hx,z⟩
      rw [Finset.card_eq_zero.mp sz] at g
      simp at g
    refine ⟨⟨fun x => u x • LinearMap.proj 0,fun x => v x • LinearMap.proj 0,by simp [ua],by simp [ub],?_⟩,
      fun _ _ h l r _ => gapLower m p clr h l r⟩
    intro z
    have e : val (j:=1) (fun x => u x • LinearMap.proj 0) z = fun x => z 0*u x := by
      funext x; simp [val,mul_comm]
    have ev : val (j:=1) (fun x => v x • LinearMap.proj 0) z = fun x => z 0*v x := by
      funext x; simp [val,mul_comm]
    rw [e,ev]
    obtain ⟨d,i,t,s⟩ := singleMode m p ua ub clr (z 0)
    refine ⟨d,i,t,fun nz => s ?_⟩
    intro l
    apply nz
    funext x
    rw [show x = 0 by omega]
    exact l
  | succ n ih =>
    have ne := Finset.card_pos.mp (show 0 < Z.card by omega)
    let c := Z.min' ne
    have mc := Z.min'_mem ne
    obtain ⟨⟨l,r⟩,uc⟩ := (hz c).mp mc
    have clr : Clear u a c := by
      intro x hx z
      exact (not_le.mpr hx.2) (Z.min'_le x ((hz x).mpr ⟨⟨hx.1,hx.2.trans r⟩,z⟩))
    have zn (x) : x ∈ Z.erase c ↔ x ∈ Ioo c b ∧ u x = 0 := by
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨dif,mem⟩
        obtain ⟨⟨_,j⟩,k⟩ := (hz x).mp mem
        exact ⟨⟨lt_of_le_of_ne (Z.min'_le x mem) (Ne.symm dif),j⟩,k⟩
      · rintro ⟨⟨i,j⟩,k⟩
        exact ⟨i.ne',(hz x).mpr ⟨⟨l.trans i,j⟩,k⟩⟩
    obtain ⟨t,s⟩ := ih (m.sub l.le r.le le_rfl) r uc _ zn (by rw [Finset.card_erase_of_mem mc,sz];omega)
    refine ⟨assemble m l r ua uc clr t,?_⟩
    intro f g h fa fb fz
    have fc := fz c mc
    have h1 := h.sub le_rfl l.le r.le
    have h2 := h.sub l.le r.le le_rfl
    have i := gapLower (m.sub le_rfl l.le r.le) l clr h1 fa fc
    have j := s f g h2 fc fb (fun _ hx => fz _ (Finset.mem_of_mem_erase hx))
    obtain ⟨_,e,d⟩ := merge l.le r.le m.wt h1 h2
    rw [e,d,mul_add]
    exact add_le_add i j
end Rate.Variation
