import Chunks
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral
namespace Rate.Variation
set_option maxHeartbeats 1600000
variable {ρ f g u v : ℝ → ℝ} {a b c d x y L K : ℝ}
open StringArc.Witness
variable {t w q θ : ℝ} {F G : ℝ → ℝ}

variable {e : ℝ} {n : ℕ} {σ : ℝ → ℝ}
lemma pairTile {X Y α β : ℝ} (i : Plate ρ c a X w) (j : Plate σ c b Y w)
    (p : a < X) (q : b < Y) (lo : α*(X-a) ≤ Y-b) (hi : Y-b ≤ β*(X-a)) :
    Matched ρ σ α β a X b Y ∧ Matched ρ σ α β (2*c-X) (2*c-a) (2*c-Y) (2*c-b) := by
  refine ⟨.tile (w:=w^2) p q lo hi (fun _ h => i.left _ ⟨h.1.le,h.2⟩)
    (fun _ h => j.left _ ⟨h.1.le,h.2⟩),?_⟩
  exact .tile (w:=w^2) (by linarith) (by linarith) (by linarith) (by linarith)
    (fun _ h => i.flip _ ⟨h.1.le,h.2⟩) (fun _ h => j.flip _ ⟨h.1.le,h.2⟩)

theorem aligned (i : Stair ρ q d 0 c n w a a) (j : Stair σ q d e c n w a b)
    (pw : 0 < w) (pq : 0 < q) (sq : q ≤ 1) (qd : q ≤ d) (pe : 0 ≤ e)
    (lag : ∀ D, q ≤ D → a-b ≤ e/2*(D*H/w)) :
    Matched ρ σ (1-e/2) (1+e/2) a (2*c-a) b (2*c-b) := by
  have ph := hp
  induction n generalizing a b w with
  | zero =>
    rw [Stair] at i j
    obtain ⟨eq,_,p,u⟩ := i
    obtain ⟨_,l,_,v⟩ := j
    have g : a-b ≤ e/2*(c-a) := by rw [eq,add_sub_cancel_left];exact lag d qd
    obtain ⟨m,k⟩ := pairTile (α:=1-e/2) (β:=1+e/2) u v p (l.trans_lt p)
      (by nlinarith) (by linarith)
    rw [show 2*c-c=c by ring] at k
    exact m.join k
  | succ n ih =>
    rw [Stair] at i j
    rw [show edge a w 0=a+H/w by simp [edge]] at i
    obtain ⟨_,p,_,u,f⟩ := i
    obtain ⟨l,r,_,v,g⟩ := j
    obtain ⟨m,k⟩ := pairTile (α:=1-e/2) (β:=1+e/2) u v p (l.trans_lt r)
      (by unfold edge;linarith) (by unfold edge;have g1 := lag 1 sq;rw [one_mul] at g1;linarith [mul_nonneg pe (div_pos ph pw).le])
    refine (m.join (ih f g (mul_pos pq pw) ?_)).join k
    intro D hD
    rw [show a+H/w-edge a w e = e/2*(H/w) by unfold edge;ring]
    exact mul_le_mul_of_nonneg_left (adjacentLengths pw pq hD) (by positivity)

theorem orderValues {j : ℕ} (p : a < b) (w : Weight ρ a b) (z : Weight σ a b)
    (dom : ∀ t ∈ Ioo a b, ρ t ≤ L*σ t) (pl : 0 < L)
    (h : IsLeast (levels ρ a b j) K) : L*K ∈ levels σ a b j := by
  obtain ⟨A,B,l,r,k⟩ := h.1
  refine ⟨A,B,l,r,?_⟩
  intro y ny
  obtain ⟨f,m,v⟩ := k y ny
  have im := massInt w p.le f.ct
  have iz := massInt z p.le f.ct
  have g : mass ρ (val A y) a b ≤ L*mass σ (val A y) a b := by
    unfold mass
    rw [←intervalIntegral.integral_const_mul]
    apply integral_mono_on_of_le_Ioo p.le im (iz.const_mul L)
    intro t ht
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (dom t ht) (sq_nonneg _)
  have ms := pos_of_mul_pos_right (m.trans_le g) pl.le
  have ne : 0 ≤ en (val B y) a b := intervalIntegral.integral_nonneg p.le (fun _ _ => sq_nonneg _)
  have pk := (div_nonneg ne m.le).trans v
  refine ⟨f,ms,(div_le_iff₀ ms).mpr ?_⟩
  exact ((div_le_iff₀ m).mp v).trans ((mul_le_mul_of_nonneg_left g pk).trans_eq (by ring))

lemma zeroShift (q t : ℝ) (n : ℕ) : early q 0 t n = chain q t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [early,chain,ih]

theorem findEarly (pq : 0 < q) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1) (j : ℕ) (pj : 0 < j)
    (p : 0 < t) (hit : earlyPhase q d 0 n t = j) :
    let y := earlyRoot q d e n j
    0 < y ∧ earlyPhase q d e n y = j := by
  have pp : 0 < 1-e/2 := by linarith
  have px := div_pos p pp
  have g := earlyLarger pq pe pd px n
  rw [mul_div_cancel₀ _ pp.ne'] at g
  rw [earlyPhase,zeroShift] at hit
  obtain ⟨ct,sm,z⟩ := earlyRegular pq pe se pd n
  have pos : (0:ℝ) < j := by positivity
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc px.le ct.continuousOn
    (show (j:ℝ) ∈ Icc _ _ from ⟨z.le.trans pos.le,hit.ge.trans g⟩)
  have eq : earlyPhase q d e n (earlyRoot q d e n j) = j := Function.invFun_eq ⟨v,hv⟩
  exact ⟨sm.lt_iff_lt.mp (by rw [z,eq];exact pos),eq⟩
end Rate.Variation
