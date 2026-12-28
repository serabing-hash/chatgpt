import Affine
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}

variable {σ : ℝ → ℝ} {α β : ℝ}

theorem joinTransfer (l : a < x) (r : x < b) (q : c < y) (s : y < d)
    (w : Weight ρ a b) (v : Weight σ c d)
    (i : Transfer ρ σ a x c y L) (j : Transfer ρ σ x b y d L) :
    Transfer ρ σ a b c d L := by
  intro n A B
  obtain ⟨F,G,fc,fy,g⟩ := i n A B
  obtain ⟨U,V,uy,ud,h⟩ := j n A B
  let P := fun t => if t ≤ y then F t else U t
  let Q := fun t => if t ≤ y then G t else V t
  refine ⟨P,Q,by simp [P,q.le,fc],by simp [P,not_le.mpr s,ud],?_⟩
  intro z hz
  have hz1 := hz.sub le_rfl l.le r.le
  have hz2 := hz.sub l.le r.le le_rfl
  obtain ⟨p1,e1,m1⟩ := g z hz1
  obtain ⟨p2,e2,m2⟩ := h z hz2
  obtain ⟨_,es,ms⟩ := merge l.le r.le w hz1 hz2
  obtain ⟨p3,et,mt⟩ := gluePath q.le s.le v p1 p2 (by simp [val,fy,uy])
  have eq : val P z = splice y (val F z) (val U z) := by
    funext t;by_cases k : t ≤ y <;> simp [val,splice,P,k]
  have ev : val Q z = splice y (val G z) (val V z) := by
    funext t;by_cases k : t ≤ y <;> simp [val,splice,Q,k]
  rw [eq,ev,et,mt,es,ms,mul_add,mul_add]
  exact ⟨p3,add_le_add e1 e2,add_le_add m1 m2⟩

-- A finite partition. Length ratios are measured target over source.
inductive Matched (ρ σ : ℝ → ℝ) (α β : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop
| tile {a b c d w : ℝ} (p : a < b) (q : c < d)
    (lo : α*(b-a) ≤ d-c) (hi : d-c ≤ β*(b-a))
    (f : ∀ t ∈ Ioo a b, ρ t = w) (g : ∀ t ∈ Ioo c d, σ t = w) : Matched ρ σ α β a b c d
| join {a b c d x y : ℝ} (u : Matched ρ σ α β a x c y)
    (v : Matched ρ σ α β x b y d) : Matched ρ σ α β a b c d

lemma Matched.ordered (m : Matched ρ σ α β a b c d) : a < b ∧ c < d := by
  induction m with
  | tile p q => exact ⟨p,q⟩
  | join _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma layerTransfer {w : ℝ} (p : a < b) (q : c < d) (l : b-a ≤ L*(d-c))
    (m : Weight ρ a b) (e : ∀ t ∈ Ioo a b, ρ t = w) (z : ∀ t ∈ Ioo c d, σ t = w) :
    Transfer ρ σ a b c d L := by
  let s := (b-a)/(d-c)
  let h := a-s*c
  have ps := div_pos (sub_pos.mpr p) (sub_pos.mpr q)
  have e1 : s*c+h = a := by unfold h;ring
  have e2 : s*d+h = b := by
    unfold h
    linarith [show s*(d-c) = b-a from div_mul_cancel₀ _ (sub_pos.mpr q).ne']
  apply moveFrame q ps e1 e2 m _ ((div_le_iff₀ (sub_pos.mpr q)).mpr l)
  intro t ht
  change σ t = ρ (s*t+h)
  rw [z t ht]
  exact (e _ ⟨by rw [←e1];exact add_lt_add_right (mul_lt_mul_of_pos_left ht.1 ps) _,
    by rw [←e2];exact add_lt_add_right (mul_lt_mul_of_pos_left ht.2 ps) _⟩).symm

theorem bothWays (m : Matched ρ σ α β a b c d) (pa : 0 < α)
    (w : Weight ρ a b) (v : Weight σ c d) :
    Transfer ρ σ a b c d α⁻¹ ∧ Transfer σ ρ c d a b β := by
  induction m with
  | tile p q lo hi f g =>
    exact ⟨layerTransfer p q ((le_inv_mul_iff₀ pa).mpr lo) w f g,layerTransfer q p hi v g f⟩
  | join l r i j =>
    obtain ⟨p,q⟩ := l.ordered
    obtain ⟨s,t⟩ := r.ordered
    obtain ⟨l1,l2⟩ := i (w.sub le_rfl p.le s.le) (v.sub le_rfl q.le t.le)
    obtain ⟨r1,r2⟩ := j (w.sub p.le s.le le_rfl) (v.sub q.le t.le le_rfl)
    exact ⟨joinTransfer p s q t w v l1 r1,joinTransfer q t p s v w l2 r2⟩

theorem transportLevels {j : ℕ} (p : a < b) (l : 0 < L)
    (m : Transfer ρ σ a b c d L) (h : K ∈ levels ρ a b j) :
    L^2*K ∈ levels σ c d j := by
  obtain ⟨A,B,i,k,hz⟩ := h
  obtain ⟨C,D,ca,cb,r⟩ := m _ A B
  refine ⟨C,D,ca.trans i,cb.trans k,?_⟩
  intro z nz
  obtain ⟨path,pm,ub⟩ := hz z nz
  obtain ⟨q,e,ma⟩ := r z path
  have pt := pos_of_mul_pos_right (pm.trans_le ma) l.le
  have ne : 0 ≤ en (val B z) a b := intervalIntegral.integral_nonneg p.le (fun _ _ => sq_nonneg _)
  have pk := (div_nonneg ne pm.le).trans ub
  refine ⟨q,pt,(div_le_iff₀ pt).mpr (e.trans ?_)⟩
  have y := ((div_le_iff₀ pm).mp ub).trans (mul_le_mul_of_nonneg_left ma pk)
  exact (mul_le_mul_of_nonneg_left y l.le).trans_eq (by ring)

theorem compareMatched {j : ℕ} {S T : ℝ} (m : Matched ρ σ α β a b c d)
    (pa : 0 < α) (w : Weight ρ a b) (v : Weight σ c d)
    (h : IsLeast (levels ρ a b j) (S^2)) (k : IsLeast (levels σ c d j) (T^2)) (ps : 0 ≤ S) :
    T ≤ S/α := by
  have g := k.2 (transportLevels m.ordered.1 (inv_pos.mpr pa) (bothWays m pa w v).1 h.1)
  apply le_of_sq_le_sq _ (show 0 ≤ S/α by positivity)
  rw [div_pow,div_eq_inv_mul,←inv_pow]
  exact g
end Rate.Variation
