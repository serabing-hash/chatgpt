import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two stationary maxima and a positive fourth derivative

Only the real mean value theorem is used. Derivatives are supplied explicitly,
so endpoint values of the first derivative are values of its continuous extension.
-/

open Set

namespace RightArc

variable {a b : ℝ}

private theorem mvt_nonpos {g d : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (d x) x)
    {l r : ℝ} (hal : a ≤ l) (hlr : l < r) (hrb : r ≤ b)
    (h : g r ≤ g l) : ∃ x ∈ Ioo l r, d x ≤ 0 := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g d hlr
    (hc.mono (Icc_subset_Icc hal hrb))
    (fun y hy => hd y (Ioo_subset_Ioo hal hrb hy))
  refine ⟨x, hx, ?_⟩
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hlr.le)

private theorem mvt_nonneg {g d : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt g (d x) x)
    {l r : ℝ} (hal : a ≤ l) (hlr : l < r) (hrb : r ≤ b)
    (h : g l ≤ g r) : ∃ x ∈ Ioo l r, 0 ≤ d x := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g d hlr
    (hc.mono (Icc_subset_Icc hal hrb))
    (fun y hy => hd y (Ioo_subset_Ioo hal hrb hy))
  refine ⟨x, hx, ?_⟩
  rw [he]
  exact div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlr.le)

variable {f d1 d2 d3 d4 : ℝ → ℝ}
    (c0 : ContinuousOn f (Icc a b))
    (c1 : ContinuousOn d1 (Icc a b))
    (c2 : ContinuousOn d2 (Icc a b))
    (c3 : ContinuousOn d3 (Icc a b))
    (h1 : ∀ x ∈ Ioo a b, HasDerivAt f (d1 x) x)
    (h2 : ∀ x ∈ Ioo a b, HasDerivAt d1 (d2 x) x)
    (h3 : ∀ x ∈ Ioo a b, HasDerivAt d2 (d3 x) x)
    (h4 : ∀ x ∈ Ioo a b, HasDerivAt d3 (d4 x) x)

include c0 c1 c2 c3 h1 h2 h3 h4

/-- One interior point below or level with both endpoints forces a
nonpositive fourth derivative somewhere, under the stated endpoint slopes. -/
theorem exists_fourth_nonpos
    (ha : 0 ≤ d1 a) (hb : d1 b ≤ 0)
    {t : ℝ} (ht : t ∈ Ioo a b) (hta : f t ≤ f a) (htb : f t ≤ f b) :
    ∃ z ∈ Ioo a b, d4 z ≤ 0 := by
  -- d1 takes a nonpositive value followed by a nonnegative value.
  obtain ⟨p, hp, dp⟩ := mvt_nonpos c0 h1 le_rfl ht.1 ht.2.le hta
  obtain ⟨q, hq, dq⟩ := mvt_nonneg c0 h1 ht.1.le ht.2 le_rfl htb
  have hpq := hp.2.trans hq.1
  -- The endpoint slopes give three ordered values of d2, with signs −, +, −.
  obtain ⟨u, hu, du⟩ := mvt_nonpos c1 h2 le_rfl hp.1
    (hpq.trans hq.2).le (dp.trans ha)
  obtain ⟨v, hv, dv⟩ := mvt_nonneg c1 h2 hp.1.le hpq hq.2.le (dp.trans dq)
  obtain ⟨w, hw, dw⟩ := mvt_nonpos c1 h2 (hp.1.trans hpq).le hq.2 le_rfl
    (hb.trans dq)
  -- Thus d3 has signs +, − in order. All sign statements are weak.
  obtain ⟨x, hx, dx⟩ := mvt_nonneg c2 h3 hu.1.le (hu.2.trans hv.1)
    (hv.2.trans hq.2).le (du.trans dv)
  obtain ⟨y, hy, dy⟩ := mvt_nonpos c2 h3 (hp.1.trans hv.1).le
    (hv.2.trans hw.1) hw.2.le (dw.trans dv)
  have hax := hu.1.trans hx.1
  have hyb := hy.2.trans hw.2
  obtain ⟨z, hz, dz⟩ := mvt_nonpos c3 h4 hax.le (hx.2.trans hy.1)
    hyb.le (dy.trans dx)
  exact ⟨z, ⟨hax.trans hz.1, hz.2.trans hyb⟩, dz⟩

/-- Every interior value strictly exceeds the common stationary endpoint value. -/
theorem above_stationary_endpoints
    (heq : f a = f b) (ha : d1 a = 0) (hb : d1 b = 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < d4 x) :
    ∀ t ∈ Ioo a b, f a < f t := by
  intro t ht
  by_contra! h
  obtain ⟨z, hz, dz⟩ := exists_fourth_nonpos c0 c1 c2 c3 h1 h2 h3 h4
    ha.ge hb.le ht h (h.trans heq.le)
  exact not_le_of_gt (hpos z hz) dz

/-- Two stationary maxima of equal height cannot enclose a positive fourth derivative. -/
theorem no_two_stationary_maxima
    (hab : a < b) (heq : f a = f b) (ha : d1 a = 0) (hb : d1 b = 0)
    (hmax : ∀ t ∈ Icc a b, f t ≤ f a)
    (hpos : ∀ x ∈ Ioo a b, 0 < d4 x) : False := by
  obtain ⟨t, hat, htb⟩ := exists_between hab
  have hlt := above_stationary_endpoints c0 c1 c2 c3 h1 h2 h3 h4
    heq ha hb hpos t ⟨hat, htb⟩
  exact not_le_of_gt hlt (hmax t ⟨hat.le, htb.le⟩)

end RightArc
namespace RightArc

abbrev Scores := Fin 6 → ℝ
abbrev Controls := Fin 7 → ℝ

/-- Full augmented row rank gives M z + b = (W b) 1.
Here M models the seven old controls, W the normalized multiplier. -/
theorem equalize
    (M : Controls →ₗ[ℝ] Scores) (W : Scores →ₗ[ℝ] ℝ)
    (normalized : ∀ c, W (fun _ => c) = c)
    (stationary : ∀ z, W (M z) = 0)
    (rank : ∀ v : Scores, ∃ z c, M z + (fun _ => c) = v)
    (b : Scores) : ∃ z, ∀ i, M z i + b i = W b := by
  obtain ⟨z, c, he⟩ := rank b
  have hw := congrArg W he
  rw [map_add, stationary, zero_add, normalized] at hw
  refine ⟨-z, ?_⟩
  intro i
  rw [map_neg, Pi.neg_apply, ← hw]
  have hi := congrFun he i
  change M z i + c = b i at hi
  rw [← hi, neg_add_cancel_left]

/-- If the correction controls span the five-dimensional kernel, then
no first-order active subset can omit a rank of nonzero weight. -/
theorem all_binding
    (M : Controls →ₗ[ℝ] Scores) (W : Scores →ₗ[ℝ] ℝ)
    (normalized : ∀ c, W (fun _ => c) = c)
    (stationary : ∀ z, W (M z) = 0)
    (rank : ∀ v : Scores, ∃ z c, M z + (fun _ => c) = v)
    (active : Fin 6 → Prop)
    (pos : ∀ j, 0 < W (fun i => if i = j then 1 else 0))
    (optimal : ∀ z, ¬ ∀ i, active i → 0 < M z i) : ∀ i, active i := by
  intro j
  by_contra hj
  obtain ⟨z, hz⟩ := equalize M W normalized stationary rank
    (fun i => if i = j then 1 else 0)
  apply optimal z
  intro i hi
  have ne : i ≠ j := fun he => hj (he ▸ hi)
  have eq := hz i
  rw [if_neg ne, add_zero] at eq
  rw [eq]
  exact pos j

open Filter Topology

/-- A strictly positive derivative at zero gives a gain for all sufficiently
small positive times. A differentiable extension to negative times is allowed. -/
theorem increasing_right {f : ℝ → ℝ} {c : ℝ}
    (hd : HasDerivAt f c 0) (pos : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually_const_lt pos,
    eventually_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  rw [smul_eq_mul, zero_add, ← div_eq_inv_mul] at ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right ht').mp ht)

/-- The corrected insertion beats the old optimum in each of the six scores
at the same positive time. The feasibility condition can depend on z. -/
theorem one_more_layer
    (M : Controls →ₗ[ℝ] Scores) (W : Scores →ₗ[ℝ] ℝ)
    (normalized : ∀ c, W (fun _ => c) = c)
    (stationary : ∀ z, W (M z) = 0)
    (rank : ∀ v : Scores, ∃ z c, M z + (fun _ => c) = v)
    (b : Scores) (gain : 0 < W b)
    (S : Controls → Fin 6 → ℝ → ℝ) (feasible : Controls → ℝ → Prop)
    (variation : ∀ z i, HasDerivAt (S z i) (M z i + b i) 0)
    (allowed : ∀ z, ∀ᶠ t in 𝓝[>] (0 : ℝ), feasible z t) :
    ∃ z t, 0 < t ∧ feasible z t ∧ ∀ i, S z i 0 < S z i t := by
  obtain ⟨z, hz⟩ := equalize M W normalized stationary rank b
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, S z i 0 < S z i t :=
    eventually_all.mpr (fun i => increasing_right (variation z i) (by rw [hz i]; exact gain))
  exact ⟨z, (eventually_mem_nhdsWithin.and ((allowed z).and all)).exists⟩

/-- Compactness transfers uniqueness at one parameter to localization for
every competitor scoring at least as well as the continued feasible trial. -/
theorem localize {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : ℝ × X → ℝ) (hS : Continuous S) (trial : ℝ → ℝ) (ht : Continuous trial)
    (r : ℝ) (p : X) (unique : ∀ x, trial r ≤ S (r,x) → x = p)
    (U : Set X) (hu : IsOpen U) (hp : p ∈ U) :
    ∀ᶠ s in 𝓝 r, ∀ x, trial s ≤ S (s,x) → x ∈ U := by
  let bad : Set (ℝ × X) := {z | trial z.1 ≤ S z} ∩ Prod.snd ⁻¹' Uᶜ
  have closed : IsClosed bad := (isClosed_le (ht.comp continuous_fst) hS).inter
    (hu.isClosed_compl.preimage continuous_snd)
  have outside : r ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨s,x⟩, ⟨h,hn⟩, he⟩
    change s = r at he
    subst s
    exact hn (show x ∈ U from (unique x h).symm ▸ hp)
  filter_upwards [(isClosedMap_fst_of_compactSpace _ closed).isOpen_compl.mem_nhds outside] with s hs
  intro x hx
  by_contra hn
  exact hs ⟨(s,x), ⟨hx,hn⟩, rfl⟩

/-- Any score-convergent family of continuous approximants eventually beats
the full lower class, provided the limit clears its attained maximum. -/
theorem smooth_beats_class {X : Type} (logScore : X → ℝ) (lower : X → Prop)
    (best : ℝ) (ub : ∀ x, lower x → logScore x ≤ best)
    (approx : ℕ → X) (limit : ℝ)
    (conv : Tendsto (logScore ∘ approx) atTop (𝓝 limit)) (gain : best < limit) :
    ∀ᶠ n in atTop, ∀ x, lower x → logScore x < logScore (approx n) := by
  filter_upwards [conv.eventually_const_lt gain] with n hn
  exact fun x hx => (ub x hx).trans_lt hn


/-- Assembly in the situation of a restricted optimum with two adjacent
stationary atoms. Dependences on the spectral problem are visible in
the inputs, in particular the differential and approximation hypotheses. -/
theorem continuous_counterexample
    {a b t D : ℝ} {f d e h k : ℝ → ℝ}
    (c0 : ContinuousOn f (Icc a b)) (c1 : ContinuousOn d (Icc a b))
    (c2 : ContinuousOn e (Icc a b)) (c3 : ContinuousOn h (Icc a b))
    (d1 : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (d2 : ∀ x ∈ Ioo a b, HasDerivAt d (e x) x)
    (d3 : ∀ x ∈ Ioo a b, HasDerivAt e (h x) x)
    (d4 : ∀ x ∈ Ioo a b, HasDerivAt h (k x) x)
    (same : f a = f b) (da : d a = 0) (db : d b = 0)
    (fourth : ∀ x ∈ Ioo a b, 0 < k x) (inside : t ∈ Ioo a b)
    (M : Controls →ₗ[ℝ] Scores) (W : Scores →ₗ[ℝ] ℝ)
    (normalized : ∀ c, W (fun _ => c) = c)
    (stationary : ∀ z, W (M z) = 0)
    (rank : ∀ v : Scores, ∃ z c, M z + (fun _ => c) = v)
    (v : Scores) (contrast : 0 < D) (formula : W v = D/2 * (f t - f a))
    {X : Type} (score : X → ℝ) (lower upper smooth : X → Prop)
    (best : ℝ) (ub : ∀ x, lower x → score x ≤ best)
    (path : Controls → ℝ → X) (S : Controls → Fin 6 → ℝ → ℝ)
    (base : ∀ z i, best ≤ S z i 0)
    (variation : ∀ z i, HasDerivAt (S z i) (M z i + v i) 0)
    (feas : ∀ z, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      upper (path z r) ∧ ∃ i, score (path z r) = S z i r)
    (approx : X → ℕ → X) (isSmooth : ∀ x, upper x → ∀ n, smooth (approx x n))
    (conv : ∀ x, upper x → Tendsto (score ∘ approx x) atTop (𝓝 (score x))) :
    (∃ y, upper y ∧ best < score y) ∧
    (∃ u, smooth u ∧ ∀ x, lower x → score x < score u) := by
  have rise := above_stationary_endpoints c0 c1 c2 c3 d1 d2 d3 d4
    same da db fourth t inside
  have gain : 0 < W v := by
    rw [formula]
    exact mul_pos (half_pos contrast) (sub_pos.mpr rise)
  obtain ⟨z, r, _, ⟨hy, i, hi⟩, inc⟩ := one_more_layer M W normalized stationary rank
    v gain S _ variation feas
  have good : best < score (path z r) := by
    rw [hi]
    exact (base z i).trans_lt (inc i)
  obtain ⟨n, hn⟩ := (smooth_beats_class score lower best ub _ _ (conv _ hy) good).exists
  exact ⟨⟨_, hy, good⟩, ⟨_, isSmooth _ hy n, hn⟩⟩

end RightArc

namespace Explicit104
open Set

/-- D and d are physical L1 distances before and after clipping. -/
theorem quantitative_localization
    (s d D gain delta : ℝ)
    (cubic : s^3 ≤ (10:ℝ)^18 * gain)
    (tilted : gain ≤ s / (10:ℝ)^190)
    (compare : d ≤ s + (10:ℝ)^190 * delta)
    (clip : D ≤ d + delta) (eps : delta ≤ 1 / (10:ℝ)^299) :
    D < 1 / (10:ℝ)^85 := by
  have bd : s ≤ 1 / (10:ℝ)^86 := by
    by_contra! hx
    have hn : 0 < s := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^86) hx.le
    have hq := mul_lt_mul_of_pos_right (mul_self_lt_mul_self (by norm_num) hx) hn
    linarith only [hq,cubic,tilted]
  linarith only [clip, compare, bd, eps]

/-- A closed support with stationary maxima and strictly positive fourth
derivative on every gap must fill the interval. Derivative extensions may
depend on the gap, without regularity across jumps. -/
theorem filled_contact_interval
    (S : Set ℝ) (closed : IsClosed S) (f : ℝ → ℝ) (M : ℝ)
    (contact : ∀ x ∈ S, f x = M) (maximal : ∀ x, f x ≤ M)
    (jets : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ x ∈ Ioo a b, x ∉ S) →
      ∃ d e h k : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
        ContinuousOn d (Icc a b) ∧ ContinuousOn e (Icc a b) ∧ ContinuousOn h (Icc a b) ∧
        (∀ x ∈ Ioo a b, HasDerivAt f (d x) x) ∧
        (∀ x ∈ Ioo a b, HasDerivAt d (e x) x) ∧
        (∀ x ∈ Ioo a b, HasDerivAt e (h x) x) ∧
        (∀ x ∈ Ioo a b, HasDerivAt h (k x) x) ∧
        d a = 0 ∧ d b = 0 ∧ (∀ x ∈ Ioo a b, 0 < k x))
    (l r : ℝ) (hl : l ∈ S) (hr : r ∈ S) : Icc l r ⊆ S := by
  intro t ht
  by_contra out
  let A := S ∩ Iic t
  let B := S ∩ Ici t
  have an : A.Nonempty := ⟨l, hl, ht.1⟩
  have bn : B.Nonempty := ⟨r, hr, ht.2⟩
  have au : BddAbove A := ⟨t, fun _ hx => hx.2⟩
  have bl : BddBelow B := ⟨t, fun _ hx => hx.2⟩
  have ha : sSup A ∈ A := (closed.inter isClosed_Iic).csSup_mem an au
  have hb : sInf B ∈ B := (closed.inter isClosed_Ici).csInf_mem bn bl
  have ax : sSup A < t := lt_of_le_of_ne ha.2 (fun h => out (h ▸ ha.1))
  have xb : t < sInf B := lt_of_le_of_ne hb.2 (fun h => out (h.symm ▸ hb.1))
  have gap : ∀ x ∈ Ioo (sSup A) (sInf B), x ∉ S := by
    intro x hx hxS
    rcases le_total x t with h|h
    · exact not_le_of_gt hx.1 (le_csSup au ⟨hxS,h⟩)
    · exact not_le_of_gt hx.2 (csInf_le bl ⟨hxS,h⟩)
  obtain ⟨d,e,h,k,c0,c1,c2,c3,d1,d2,d3,d4,da,db,p⟩ :=
    jets _ ha.1 _ hb.1 (ax.trans xb) gap
  have eq := (contact _ ha.1).trans (contact _ hb.1).symm
  have up := RightArc.above_stationary_endpoints c0 c1 c2 c3 d1 d2 d3 d4 eq da db p
    t ⟨ax,xb⟩
  exact not_le_of_gt up ((maximal t).trans (contact _ ha.1).ge)

theorem decreasing_arc (l r : ℝ) (rho K Kx : ℝ → ℝ)
    (positive : ∀ x ∈ Ioo l r, 0 < rho x ∧ 0 < K x ∧ 0 < Kx x)
    (ode : ∀ x ∈ Ioo l r, HasDerivAt rho (-(2*rho x*Kx x)/K x) x) :
    StrictAntiOn rho (Ioo l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo l r)
  · exact fun x hx => (ode x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hi := interior_subset hx
    obtain ⟨hp,hk,hd⟩ := positive x hi
    rw [(ode x hi).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos (by norm_num) hp) hd)) hk

end Explicit104

namespace Explicit104

/-- The rational contrast numerator and exact interval endpoints from witness.json.
The latter are in units of 10^(-1560). -/
def rNum : ℕ := 1431121217525174496683918111137938538718718566570981028237518234209830188613981057837198195965758202632892867116730729551649393570002956815584677220405269596394798807961506451092884084127266757809116896268304141816222239659312129533722124161723455170494793523705729198180885307076346896239654018017358
def sixL : ℕ := 512280650612177257808467305313970953806731840461742514628687604207915535513772191555225472438763907384716833619323471595496482980793839475587956520218953788994300441337883725981143005624701385887821666311515504629197682728215118526134454358001944757121291195681277751722778453828624484679366241514975349498974618827074713774953601645952621116164849947662506946402393552798758729650565496203424312122601256198977500322846874533260961028427057809645416542081952621643580748872749910798924659663302718048741020686697814750537381911006001523686410662513328005246284817809084901757813454644116144216467648344341187563823512139941777808668445535113618012486556156409251525936321661537264217274671569444783745039939081907339374245356091762951459379091920033472981336111768198254383389418309463328265078186552394742023555440180407077548223830996534901649254769404361437612262641956210219305464148782220905966271724294592091715677269893439411290971616005250009994647216127259286712709976350325880617067086133662304408271891642676145688217293337332933660241075533096295802375391812274786159602402602462001853032689421979756163813020318814844941271555847411474317662898722567567963081486856494662535218333759471816569018556810008455939969042638693481693078153628378885767770713379874638719011132511809813617135998233704861670932804228618412966189797672438337881292479279183759909605671132772433763425112560196510374931652113327244413517266514478019147670640193778618128899709784895678983819479041024566977636087226860919650402606720840005581974548650688466247023663972570
def sixU : ℕ := 512280650612177257808467305313970953806731840461742514628687604207915535513772191555225472438763907384716833619323471595496482980793839475587956520218953788994300441337883725981143005624701385887821666311515504629197682728215118526134454358001944757121291195681277751722778453828624484679366241514975349498974618827074713774953601645952621116164849947662506946402393552798758729650565496203424312122601256198977500322846874533260961028427057809645416542081952621643580748872749910798924659663302718048741020686697814750537381911006001523686410662513328005246284817809084901757813454644116144216467648344341187563823512139941777808668445535113618012486556156409251525936321661537264217274671569444783745039939081907339374245356091762951459379091920033472981336111768198254383389418309463328265078186552394742023555440180407077548223830996534901649254769404361437612262641956210219305464148782220905966271724294592091715677269893439411290971616005250009994647216127259286712709976350325880617067086133662304408271891642676145688217293337332933660241075533096295802375391812274786159602402602462001853032689421979756163813020318814844941271555847411474317662898722567567963081486856494662535218333759471816569018556810008455939969042638693481693078153628378885767770713379874638719011132511809813617135998233704861670932804228618412966189797672438337881292479279183759909605671132772433763425112560196510374931652113327244413517266514478019147670640193778618128899709784895678983819479041024566977636087226860919650402606720840005581974548650688466247043663972570
def sevenL : ℕ := 512280650612177257808467305313970953806731840461742514628687604207915535513772191555225472438763907384716833619323471595496482980793839475587956520218953788994300441337883725981143005624701385887821666311515504629197682728215118526134454358001944757121291195681277751722778453828624484679366241514975349498974618827074713774953601645952621116164849947662506946402393552798758729650565496203424312122601256198977500322846874533260961028427057809645416542081952621643580748872749910798924659663302718048741020686697814750537381911006001523686410662513328005246284817809084901757813454644116144216467648344341187563823512139941777808668445535113618012486556156409251525936321661537264217274671569444783745039939081907339374245356091762951459379091920033472981336111768198254383389418309463328265078186552394742023555440180407077548223830996534901649254769404361437612262641956210219305464148782220905966271724294592091715677269893439411290971616005250009994647216127259286712709976350325880617067086133662304408271891642676145688217293337332933660241075533096295802375391812274786159602402602462001853032689421979756163813020318814844941271555847411474317662898722567567963081486856494662535218333759471816569018556810008455939969042638693481693078153628378885767770713379874638719011132511809813617135998233704861670932804228618412966189797672438337881292479279183759909605671132772433763425112560196510374931652113327244413517266514478019147670640193778618128899709784895678983819479041024566977636087226861124100924357123271056611902548323260162908383408914007
def sevenU : ℕ := 512280650612177257808467305313970953806731840461742514628687604207915535513772191555225472438763907384716833619323471595496482980793839475587956520218953788994300441337883725981143005624701385887821666311515504629197682728215118526134454358001944757121291195681277751722778453828624484679366241514975349498974618827074713774953601645952621116164849947662506946402393552798758729650565496203424312122601256198977500322846874533260961028427057809645416542081952621643580748872749910798924659663302718048741020686697814750537381911006001523686410662513328005246284817809084901757813454644116144216467648344341187563823512139941777808668445535113618012486556156409251525936321661537264217274671569444783745039939081907339374245356091762951459379091920033472981336111768198254383389418309463328265078186552394742023555440180407077548223830996534901649254769404361437612262641956210219305464148782220905966271724294592091715677269893439411290971616005250009994647216127259286712709976350325880617067086133662304408271891642676145688217293337332933660241075533096295802375391812274786159602402602462001853032689421979756163813020318814844941271555847411474317662898722567567963081486856494662535218333759471816569018556810008455939969042638693481693078153628378885767770713379874638719011132511809813617135998233704861670932804228618412966189797672438337881292479279183759909605671132772433763425112560196510374931652113327244413517266514478019147670640193778618128899709784895678983819479041024566977636087226861124100924357123271056611902548323260162908403408914007

theorem rational_inside (r : ℝ)
    (lower : (rNum:ℝ) - 2 < r * 10^300)
    (upper : r * 10^300 < (rNum:ℝ) - 1) :
    r < (rNum:ℝ) / 10^300 ∧ (rNum:ℝ) / 10^300 ≤ r + 1 / 10^299 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 10^300)]
    linarith
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10^300)]
    linarith

theorem exact_brackets :
    sixU + 20445 * 10^49 + 1 < sevenL ∧
    sevenU + 1 < sixL + 20446 * 10^49 := by
  constructor <;> decide

/-- The inputs B, S, C are actual scores scaled by 10^1560.
All rounding is handled by the integer endpoints. -/
theorem strict_numerical_gap (B S C : ℝ)
    (b0 : (sixL : ℝ) ≤ B) (b1 : B ≤ (sixU : ℝ))
    (s0 : (sevenL : ℝ) ≤ S) (s1 : S ≤ (sevenU : ℝ))
    (loss : |C-S| ≤ 1) :
    (20445 : ℝ)*10^49 < C-B ∧ C-B < (20446:ℝ)*10^49 := by
  have l : (sixU:ℝ) + 20445 * 10^49 + 1 < (sevenL:ℝ) := by
    exact_mod_cast exact_brackets.1
  have u : (sevenU:ℝ) + 1 < (sixL:ℝ) + 20446 * 10^49 := by
    exact_mod_cast exact_brackets.2
  obtain ⟨hl, hu⟩ := abs_le.mp loss
  constructor <;> linarith only [b0,b1,s0,s1,hl,hu,l,u]

end Explicit104

namespace Explicit104

/-- The contraction controls the attained optimum of the *whole* six-layer
class provided every maximizer has been localized to its stationary box.
Scale all scores by 10^1560. The test and localization hypotheses are external. -/
theorem compare_with_entire_class
    {X A : Type} [MetricSpace X] (box : Set X) (T : X → X) (value : X → ℝ)
    (contract : ∀ x ∈ box, ∀ y ∈ box, dist (T x) (T y) ≤ dist x y / 2)
    (z : X) (hz : z ∈ box) (fixed : T z = z)
    (enc : (sixL:ℝ) ≤ value z ∧ value z ≤ (sixU:ℝ))
    (score : A → ℝ) (six : Set A)
    (attains : ∃ p ∈ six, ∀ a ∈ six, score a ≤ score p)
    (localizes : ∀ p ∈ six, (∀ a ∈ six, score a ≤ score p) →
        ∃ x ∈ box, T x = x ∧ score p = value x)
    (s c : A) (raw : (sevenL:ℝ) ≤ score s ∧ score s ≤ (sevenU:ℝ))
    (loss : |score c - score s| ≤ 1) :
    (∀ p ∈ six, score p + (20445:ℝ)*10^49 < score c) ∧
    (∃ p ∈ six, score c - score p < (20446:ℝ)*10^49) := by
  obtain ⟨p,hp,best⟩ := attains
  obtain ⟨x,hx,fx,eq⟩ := localizes p hp best
  have h := contract x hx z hz
  rw [fx,fixed] at h
  have xz : x = z := dist_eq_zero.mp (by linarith [dist_nonneg (x:=x) (y:=z)])
  rw [xz] at eq
  have bounds := strict_numerical_gap _ _ _ enc.1 enc.2 raw.1 raw.2 loss
  rw [← eq] at bounds
  constructor
  · intro a ha
    linarith only [bounds.1, best a ha]
  · exact ⟨p,hp,bounds.2⟩

end Explicit104
#print axioms RightArc.exists_fourth_nonpos
#print axioms RightArc.above_stationary_endpoints
#print axioms RightArc.no_two_stationary_maxima
#print axioms Explicit104.quantitative_localization
#print axioms Explicit104.filled_contact_interval
#print axioms Explicit104.decreasing_arc
#print axioms Explicit104.rational_inside
#print axioms Explicit104.exact_brackets
#print axioms Explicit104.strict_numerical_gap
#print axioms Explicit104.compare_with_entire_class
#print axioms RightArc.equalize
#print axioms RightArc.all_binding
#print axioms RightArc.increasing_right
#print axioms RightArc.one_more_layer
#print axioms RightArc.localize
#print axioms RightArc.smooth_beats_class
#print axioms RightArc.continuous_counterexample
