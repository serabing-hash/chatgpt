import ReflectStep
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {e : ℝ} {n : ℕ}
-- a is the nominal start, b the new start, c the midpoint.
def edge (a w e : ℝ) := a+H/w-e/2*(H/w)
def Stair (ρ : ℝ → ℝ) (q d e c : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
| 0,w,a,b => c=a+d*H/w ∧ b ≤ a ∧ a < c ∧ Plate ρ c b c w
| n+1,w,a,b => b ≤ a ∧ a < edge a w e ∧ edge a w e < c ∧
    Plate ρ c b (edge a w e) w ∧ Stair ρ q d e c n (q*w) (a+H/w) (edge a w e)

lemma Stair.start (i : Stair ρ q d e c n w a b) : b ≤ a ∧ a < c ∧
    ∃ y, a < y ∧ Plate ρ c b y w := by
  cases n with
  | zero => rw [Stair] at i;exact ⟨i.2.1,i.2.2.1,c,i.2.2.1,i.2.2.2⟩
  | succ n => rw [Stair] at i;exact ⟨i.1,i.2.1.trans i.2.2.1,_,i.2.1,i.2.2.2.1⟩

lemma Stair.congr (i : Stair ρ q d e c n w a b) (h : EqOn ρ f (Ico b (2*c-b))) :
    Stair f q d e c n w a b := by
  have copy (y) (ly : y ≤ c) (t : Plate ρ c b y w) : Plate f c b y w := by
    constructor
    · intro z hz
      rw [←h (show z ∈ Ico b (2*c-b) from ⟨hz.1,by linarith [hz.1,hz.2]⟩)]
      exact t.left z hz
    · intro z hz
      rw [←h (show 2*c-z ∈ Ico b (2*c-b) from ⟨by linarith [hz.1,hz.2],by linarith [hz.1]⟩)]
      exact t.right z hz
  induction n generalizing a b w with
  | zero =>
    rw [Stair] at i ⊢
    exact ⟨i.1,i.2.1,i.2.2.1,copy _ le_rfl i.2.2.2⟩
  | succ n ih =>
    rw [Stair] at i ⊢
    obtain ⟨l,j,k,s,r⟩ := i
    have y := l.trans j.le
    refine ⟨l,j,k,copy _ k.le s,ih r (h.mono (Ico_subset_Ico y (sub_le_sub_left y _))) ?_⟩
    intro z hz t
    constructor
    · intro x hx
      rw [←h (show x ∈ Ico b (2*c-b) from ⟨y.trans hx.1,by linarith [hx.1,hx.2]⟩)]
      exact t.left x hx
    · intro x hx
      rw [←h (show 2*c-x ∈ Ico b (2*c-b) from ⟨by linarith [hx.1,hx.2],by linarith [hx.1]⟩)]
      exact t.right x hx

lemma widthPos (pq : 0 < q) (pd : 0 < d) (pw : 0 < w) (n : ℕ) : 0 < width q d n w := by
  have h := hp
  induction n generalizing w with
  | zero => rw [width];positivity
  | succ n ih => rw [width];exact add_pos (div_pos hp pw) (ih (mul_pos pq pw))

theorem buildStair (pq : 0 < q) (pd : 0 < d) (pw : 0 < w) (pe : 0 ≤ e) (se : e ≤ 1)
    (l : b ≤ a) (eq : c = a+width q d n w) :
    ∃ ρ, Stair ρ q d e c n w a b ∧ 0 < ρ (2*c-b) := by
  induction n generalizing a b w with
  | zero =>
    rw [width] at eq
    have := hp
    refine ⟨fun _ => w^2,?_,by positivity⟩
    rw [Stair]
    exact ⟨eq,l,by rw [eq];exact lt_add_of_pos_right _ (by positivity),⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
  | succ n ih =>
    rw [width,←add_assoc] at eq
    let y := edge a w e
    have pl := div_pos hp pw
    have k : a < y := by unfold y edge;nlinarith
    have j : y ≤ a+H/w := sub_le_self _ (by positivity)
    have z : y < c := by linarith [widthPos pq pd (mul_pos pq pw) n]
    obtain ⟨f,h,_⟩ := ih (mul_pos pq pw) j eq
    let g := fun x => if x ∈ Ico y (2*c-y) then f x else w^2
    refine ⟨g,?_,by simp [g,Set.mem_Ico,show ¬2*c-b < 2*c-y by linarith];positivity⟩
    rw [Stair]
    refine ⟨l,k,z,⟨?_,?_⟩,h.congr (fun _ hx => (if_pos hx).symm)⟩
    · intro x hx
      exact if_neg (fun he : x ∈ Ico y (2*c-y) => (not_le.mpr hx.2) he.1)
    · intro x hx
      exact if_neg (fun he : 2*c-x ∈ Ico y (2*c-y) => by
        change x ∈ Ioc b y at hx;linarith [he.2,hx.2])
end Rate.Variation
