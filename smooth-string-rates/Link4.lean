import Ranks4
import Make4
import Local4
noncomputable section
open Real Set Filter Topology StringArc.Witness
open scoped NNReal ContDiff
namespace Rate
set_option maxHeartbeats 900000
variable {ρ : ℝ → ℝ} {c t w q d e : ℝ}

lemma fixes (q : ℝ) (j : ℕ) : phaseJump q (j*H) = j*H := by
  have aux : jump q j = j := by
    rcases Nat.even_or_odd j with ⟨k,h⟩|⟨k,h⟩
    · rw [show (j:ℝ) = 0+2*k by rw [h];push_cast;ring,jumpAdd,jump0]
    · rw [show (j:ℝ) = 1+2*k by rw [h];push_cast;ring,jumpAdd,jump1]
  exact (div_eq_iff hp.ne').mp aux

lemma traverse {f : ℝ → ℝ} {n : ℕ} (pq : 0 < q) (pt : 0 < t) (pw : 0 < w)
    (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (til : Tiles q d e n ρ w c) (s : Spin ρ f w t c) (j i : ℕ) (fin : f c = j*H)
    (lo : chain q ((1-e)*t) i ≤ f 0/H) (hi : f 0/H ≤ chain q ((1+e)*t) i) :
    chain q ((1-e)*t) (i+n) + d*((1-e)*t) ≤ j ∧
    (j:ℝ) ≤ chain q ((1+e)*t) (i+n) + d*((1+e)*t) := by
  induction n generalizing ρ f w c i with
  | zero =>
    rw [Tiles] at til
    obtain ⟨rfl,l⟩ := til
    have g := passLayer pw pt pe se pd s l
    rw [fin,mul_div_cancel_right₀ _ hp.ne'] at g
    simpa using And.intro ((add_le_add lo le_rfl).trans g.1)
      (g.2.trans (add_le_add hi le_rfl))
  | succ n ih =>
    rw [Tiles] at til
    obtain ⟨p,l,tail⟩ := til
    have sub : Spin ρ f w t (1*H/w) := by
      rw [one_mul]
      exact fun x hx => s x ⟨hx.1,hx.2.trans (by linarith)⟩
    have g := passLayer pw pt pe se zero_lt_one sub (by rw [one_mul];exact l)
    simp only [one_mul] at g
    have sh := shiftSpin pw pq s (div_pos hp pw)
    rw [show i+n.succ=i+1+n by omega]
    apply ih (mul_pos pq pw) tail sh (i+1)
    · rw [show H/w+(c-H/w)=c by ring,fin,fixes]
    · rw [chain,add_zero,show phaseJump q (f (H/w))/H = jump q (f (H/w)/H) by
        rw [jump,div_mul_cancel₀ _ hp.ne']]
      exact (inc pq).monotone ((add_le_add lo le_rfl).trans g.1)
    · rw [chain,add_zero,show phaseJump q (f (H/w))/H = jump q (f (H/w)/H) by
        rw [jump,div_mul_cancel₀ _ hp.ne']]
      exact (inc pq).monotone (g.2.trans (add_le_add hi le_rfl))

def Near (T S : ℕ → ℝ) (e : ℝ) :=
  ∀ j : ℕ, 0 < j → (1-e)*T j ≤ S j ∧ S j ≤ (1+e)*T j

theorem realization (pq : 0 < q) (sq : q ≤ 1) (pd : 0 < d) (pe : 0 < e) (se : e ≤ 1)
    (b : Bool) (a : ℕ) : ∃ c ρ T, Actual ρ c T ∧ Near T (freq b a q d) e ∧ (∃ F, Shots ρ c F T) ∧
      Tiles q (lastLen b d) e (count b a) ρ 1 c := by
  have pl : 0 < lastLen b d := by cases b <;> simp [lastLen,pd]
  obtain ⟨c,ρ,h,til⟩ := makeWell pq sq pl pe se (count b a)
  obtain ⟨F,T,sh⟩ := shooting h
  refine ⟨c,ρ,T,sturm h sh,?_,⟨F,sh⟩,til⟩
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

end Rate

