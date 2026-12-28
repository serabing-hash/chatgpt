import Families4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 1800000
variable {ρ : ℝ → ℝ} {c t w q d e s : ℝ}
-- The number n here is the number of jumps. The last optical length is D*H.
def width (q D : ℝ) : ℕ → ℝ → ℝ
| 0, w => D*H/w
| n+1, w => H/w + width q D n (q*w)
def baseFn (q e : ℝ) : ℕ → ℝ → ℝ → ℝ
| 0,w,_ => w^2
| n+1,w,x => baseFn q e n (q*w) (x-H/w) +
    (w^2-(q*w)^2)*smoothTransition ((H/w-x)/(e/2*(H/w)))
def tilt (q e : ℝ) (n : ℕ) (w : ℝ) := e/2*(q^n*w)^2
def exactWell (q D e : ℝ) (n : ℕ) (x : ℝ) :=
  let c := width q D n 1
  let f := baseFn q e n 1
  f x + f (2*c-x) - f c + (tilt q e n 1/c^2)*(c-x)^2
def specific (b : Bool) (a : ℕ) (q d e : ℝ) :=
  unitDensity (exactWell q (lastLen b d) e (count b a)) (width q (lastLen b d) (count b a) 1)

theorem explicitRaw (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (n : ℕ) (pw : 0 < w) :
    ∃ c f η, Raw f w c ∧ 0 < η ∧
      c = width q d n w ∧ f = baseFn q e n w ∧ η = tilt q e n w ∧ f c = (q^n*w)^2 ∧
      ∀ ρ : ℝ → ℝ, (∀ x ∈ Icc 0 c, f x ≤ ρ x ∧ ρ x ≤ f x+η) → Tiles q d e n ρ w c := by
  have ph := hp
  induction n generalizing w with
  | zero =>
    refine ⟨d*H/w,fun _ => w^2,e/2*w^2,⟨by positivity,contDiff_const,
      fun _ => by positivity,fun _ _ _ => le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩,
      by positivity,by rw [width],by funext x;rw [baseFn],by simp [tilt],
      by simp,fun ρ b => ?_⟩
    rw [Tiles]
    exact ⟨rfl,layerOK (f:=fun _ => w^2) pw pe se (fun _ _ =>
      ⟨by positivity,le_rfl,fun _ => rfl⟩) b⟩
  | succ n ih =>
    obtain ⟨c,f,η,h,pa,hc,hf,he,hlast,tail⟩ := ih (mul_pos pq pw)
    let L := H/w
    let B := e/2*L
    let A := w^2-(q*w)^2
    have pl : 0 < L := div_pos hp pw
    have pb : 0 < B := by unfold B;positivity
    have bl : B ≤ L := by unfold B;linarith [mul_le_mul_of_nonneg_right se pl.le]
    have aa : 0 ≤ A := sub_nonneg.mpr (pow_le_pow_left₀ (mul_pos pq pw).le
      (mul_le_of_le_one_left pw.le sq) 2)
    let F := fun x => f (x-L) + A*smoothTransition ((L-x)/B)
    have pp (x) : 0 < F x := add_pos_of_pos_of_nonneg (h.pos _)
      (mul_nonneg aa (smoothTransition.nonneg _))
    have anti : Antitone F := fun x y l => add_le_add (h.ant (sub_le_sub_right l L))
      (mul_le_mul_of_nonneg_left (smoothMono (div_le_div_of_nonneg_right
        (sub_le_sub_left l _) pb.le)) aa)
    have left (x) (hx : x ≤ L-B) : F x = w^2 := by
      unfold F
      rw [h.before _ (by linarith),smoothTransition.one_of_one_le
        ((le_div_iff₀ pb).mpr (by linarith))]
      unfold A; ring
    have right (x) (hx : L ≤ x) : F x = f (x-L) := by
      unfold F
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) pb.le),mul_zero,add_zero]
    have pc := h.pc
    refine ⟨L+c,F,min η (e/2*w^2),⟨by positivity,?_,pp,anti,
      fun x hx => left x (by linarith),?_⟩,by positivity,?_,?_,?_,?_,?_⟩
    · exact (h.sm.comp (contDiff_id.sub contDiff_const)).add
        (contDiff_const.mul (smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const B)))
    · intro x hx
      rw [right x (by linarith),right (L+c) (by linarith),add_sub_cancel_left]
      exact h.after _ (by linarith)
    · rw [width,hc]
    · funext x
      unfold F
      rw [baseFn,hf]
    · have le : (q^n*(q*w))^2 ≤ w^2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ pq.le sq)).trans
          (mul_le_of_le_one_left pw.le sq)
      rw [he,tilt,tilt,min_eq_left (mul_le_mul_of_nonneg_left le (by positivity)),pow_succ]
      ring
    · rw [right (L+c) (by linarith),add_sub_cancel_left,hlast,pow_succ];ring
    · intro ρ g
      rw [Tiles,show L+c-H/w = c by unfold L;ring]
      refine ⟨pc,layerOK (f:=F) pw pe se ?_ ?_,tail _ ?_⟩
      · intro x hx
        change x ∈ Icc 0 L at hx
        exact ⟨pp x,(anti hx.1).trans_eq (left 0 (by linarith)),fun l =>
          left x (by change x ≤ (1-e/2)*L at l;unfold B;linarith)⟩
      · intro x hx
        have y := g x ⟨hx.1,hx.2.trans (le_add_of_nonneg_right pc.le)⟩
        exact ⟨y.1,y.2.trans (add_le_add le_rfl (min_le_right _ _))⟩
      · intro x hx
        have y := g (L+x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
        rw [right (L+x) (by linarith [hx.1]),add_sub_cancel_left] at y
        exact ⟨y.1,y.2.trans (add_le_add le_rfl (min_le_left _ _))⟩

theorem makeExplicit (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (n : ℕ) : ∃ c ρ, c = width q d n 1 ∧ ρ = exactWell q d e n ∧ Well ρ c ∧ Tiles q d e n ρ 1 c := by
  obtain ⟨c,f,η,h,pa,hc,hf,he,_,get⟩ := explicitRaw pq sq pd pe se n zero_lt_one
  have pc := h.pc
  let A := η/c^2
  have p : 0 < A := by unfold A;positivity
  let ρ := fun x => f x+f (2*c-x)-f c+A*(c-x)^2
  have sm : ContDiff ℝ ∞ ρ :=
    ((h.sm.add (h.sm.comp (contDiff_const.sub contDiff_id))).sub contDiff_const).add
      (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))
  have sy (x) : ρ (2*c-x) = ρ x := by
    unfold ρ;rw [show 2*c-(2*c-x)=x by ring];ring
  have l (x) (hx : x ≤ c) : ρ x = f x + A*(c-x)^2 := by
    unfold ρ
    rw [h.after (2*c-x) (by linarith),add_sub_cancel_right]
  have pos (x) (hx : x ≤ c) : 0 < ρ x := by
    rw [l x hx];exact add_pos_of_pos_of_nonneg (h.pos _) (by positivity)
  have dec : StrictAntiOn ρ (Icc 0 c) := by
    intro x hx y hy lt
    rw [l _ hx.2,l _ hy.2]
    exact add_lt_add_of_le_of_lt (h.ant lt.le)
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith : c-y < c-x)
        (sub_nonneg.mpr hy.2) (by decide : (2:ℕ) ≠ 0)) p)
  have eq : ρ = exactWell q d e n := by
    funext x
    unfold ρ A
    rw [hc,hf,he]
    rfl
  refine ⟨c,ρ,hc,eq,⟨pc,sm,?_,sy,dec,?_⟩,get _ ?_⟩
  · intro x
    rcases le_total x c with hx|hx
    · exact pos x hx
    · rw [←sy x];exact pos _ (by linarith)
  · intro x hx y hy lt
    rw [←sy x,←sy y]
    exact dec ⟨by linarith [hy.2],by linarith [hy.1]⟩
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)
  · intro x hx
    rw [l x hx.2]
    have ub : (c-x)^2 ≤ c^2 := pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) _
    refine ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl ?_⟩
    exact (mul_le_mul_of_nonneg_left ub p.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem realExplicit (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (b : Bool) (a : ℕ) : ∃ c ρ T, c = width q (lastLen b d) (count b a) 1 ∧
      ρ = exactWell q (lastLen b d) e (count b a) ∧ Actual ρ c T ∧ Near T (freq b a q d) e ∧ (∃ F, Shots ρ c F T) ∧
      Tiles q (lastLen b d) e (count b a) ρ 1 c := by
  have pl : 0 < lastLen b d := by cases b <;> simp [lastLen,pd]
  obtain ⟨c,ρ,hc,hr,h,til⟩ := makeExplicit pq sq pl pe se (count b a)
  obtain ⟨F,T,sh⟩ := shooting h
  refine ⟨c,ρ,T,hc,hr,sturm h sh,?_,⟨F,sh⟩,til⟩
  intro j hj
  have r := sh.ray (T j)
  have g : Spin ρ (F (T j)) 1 (T j) c := by
    intro x hx
    have l := r.2 x ⟨hx.1,hx.2.trans (midIn h).2⟩
    simpa only [velDot,mul_one,one_pow,div_one] using l
  have l := traverse pq (sh.positive hj) zero_lt_one pl pe se til g j 0
    (sh.hit j) (by simp [chain,r.1]) (by simp [chain,r.1])
  have m := (regular pq pd b a).2.1
  have z := (root pq pd b a j hj).1
  rw [← m.le_iff_le,←m.le_iff_le (a:=freq b a q d j),z]
  cases b <;> simpa [phase,lastLen,count] using l

theorem unitExplicit (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (b : Bool) (a : ℕ) : ∃ ρ T, ρ = specific b a q d e ∧ Actual ρ (1/2) T ∧ Near T (freq b a q d) e := by
  obtain ⟨c,ρ,T,hc,hr,ac,br,⟨F,sh⟩,_⟩ := realExplicit pq sq pd pe se b a
  refine ⟨unitDensity ρ c,T,by rw [hc,hr];rfl,sturm (normalized ac.well)
    (F:=fun t x => phaseJump (2*c)⁻¹ (F t (2*c*x))) ?_,br⟩
  refine ⟨fun t => unitRay ac.well (sh.ray t),sh.order,sh.atZero,?_⟩
  intro j
  rw [show 2*c*(1/2) = c by ring,sh.hit,fixes]

theorem explicitEven (a : ℕ) (p : 0 < s) (hs : s^2 ≤ 1/128) :
    ∃ ρ T, ρ = specific true a (s^6) (s^2) (s^2/(4*(a+1:ℝ))/8) ∧ Actual ρ (1/2) T ∧ Near T (freq true a (s^6) (s^2)) (s^2/(4*(a+1:ℝ))/8) ∧
      s^2/(8*(a+1:ℝ)) ≤ deviation true a T ∧ deviation true a T ≤ 15*s^2 ∧
      ∀ N : ℕ, ∃ j : ℕ, N < j ∧ s^2/(8*(a+1:ℝ)) ≤
        |T j/(T (rank true a)*U true a j)-1| := by
  let L := s^2/(4*(a+1:ℝ))
  have pl : 0 < L := by unfold L;positivity
  have l : L ≤ s^2 := div_le_self (sq_nonneg s) (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have pq : 0 < s^6 := by positivity
  have pd : 0 < s^2 := by positivity
  have sq : s^6 ≤ 1 := (param hs).trans (by nlinarith [sq_nonneg s])
  obtain ⟨ρ,T,eq,ac,g⟩ := unitExplicit pq sq pd (show 0 < L/8 by positivity) (by linarith) true a
  have u := uniform pq pd hs (param hs) true a T (Near.weaken ac g (by linarith))
  have y (N : ℕ) : ∃ j : ℕ, N < j ∧ s^2/(8*(a+1:ℝ)) ≤
      |T j/(T (rank true a)*U true a j)-1| := by
    obtain ⟨j,hj,low⟩ := evenLower pq pd hs a N
    refine ⟨j,hj,?_⟩
    rw [show s^2/(8*(a+1:ℝ))=L/2 by unfold L;rw [div_div];ring]
    exact moved ac pq pd pl (by linarith) (by omega : 0 < j) g low
  obtain ⟨j,hj,b⟩ := y 0
  have z := devBounds u hj b
  exact ⟨ρ,T,eq,ac,g,z.1,z.2,y⟩

/-- Odd denominator m = 2a+1 ≥ 3. The first rank alone gives the lower bound. -/
theorem explicitOdd (a : ℕ) (ha : 1 ≤ a) (p : 0 < s) (hs : s^2 ≤ 1/128) :
    ∃ ρ T, ρ = specific false a (s^6) (3*s^3) (s^3/4/8) ∧ Actual ρ (1/2) T ∧ Near T (freq false a (s^6) (s^2)) (s^3/4/8) ∧
      s^3/8 ≤ deviation false a T ∧ deviation false a T ≤ 45*s^3 ∧
      s^3/8 ≤ |T 1/(T (rank false a)*U false a 1)-1| := by
  have pq : 0 < s^6 := by positivity
  have pd : 0 < s^2 := by positivity
  have sq : s^6 ≤ 1 := (param hs).trans (by nlinarith [sq_nonneg s])
  have sm := cubicSmall p hs
  have pp : 0 < s^3 := by positivity
  obtain ⟨ρ,T,eq,ac,g⟩ := unitExplicit pq sq pd (show 0 < s^3/4/8 by positivity)
    (by linarith) false a
  have c : s^6 ≤ (3*s^3)^2/8 := by linarith [sq_nonneg (s^3)]
  have br : Near T (freq false a (s^6) (3*s^3)) (3*s^3) := by
    have v := Near.weaken (d:=3*s^3) ac g (by linarith)
    exact v
  have u : UniformError false a T (45*s^3) := by
    rw [show 45*s^3=15*(3*s^3) by ring]
    exact uniform pq (by positivity) sm c false a T br
  have low := moved ac pq pd (show 0 < s^3/4 by positivity) (by linarith)
    (show 0 < (1:ℕ) by decide) g (oddLower p sm a ha)
  rw [show s^3/4/2=s^3/8 by ring] at low
  have z := devBounds u (by decide : 0 < (1:ℕ)) low
  exact ⟨ρ,T,eq,ac,g,z.1,z.2,low⟩

theorem explicitFirst {ε : ℝ} (p : 0 < ε) :
    let δ := min (ε/30) (1/128)
    ∃ ρ T, ρ = specific false 0 (δ^2/8) δ δ ∧ Actual ρ (1/2) T ∧ deviation false 0 T < ε := by
  let δ := min (ε/30) (1/128)
  have pd : 0 < δ := by unfold δ;positivity
  have sd : δ ≤ 1/128 := min_le_right _ _
  have ld : δ ≤ ε/30 := min_le_left _ _
  have pq : 0 < δ^2/8 := by positivity
  obtain ⟨ρ,T,eq,ac,g⟩ := unitExplicit pq (by nlinarith) pd pd (by linarith) false 0
  have u := uniform pq pd sd le_rfl false 0 T g
  have z := devBounds u (by decide : 0 < (1:ℕ)) (abs_nonneg _)
  exact ⟨ρ,T,eq,ac,z.2.trans_lt (by linarith)⟩


end Rate
#check Rate.explicitEven
#check Rate.explicitOdd
#check Rate.explicitFirst
#print axioms Rate.explicitEven
#print axioms Rate.explicitOdd
#print axioms Rate.explicitFirst
