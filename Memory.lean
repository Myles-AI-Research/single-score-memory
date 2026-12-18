import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open Finset
noncomputable section
/- All expectations below are finite sums. The symbols in P refer to
   the original (unmasked) maps. See Verification.md for scope. -/
namespace Cue

variable {m D : ℕ}
abbrev Cube (m : ℕ) := Fin m → Bool
abbrev Feature (m D : ℕ) := Cube m → Fin D → ℝ
def sign (b : Bool) : ℝ := if b then 1 else -1
def W (S : Finset (Fin m)) (x : Cube m) := ∏ i ∈ S, sign (x i)
def L (r : ℝ) (x y : Cube m) := ∏ i, (1 + r * (sign (x i) * sign (y i)))
def K (a b : Feature m D) (x y : Cube m) := ∑ j, a x j * b y j
def N (m : ℕ) : ℝ := 2^m
def avg (f : Cube m → ℝ) := (∑ x, f x) / N m
def P (a b : Feature m D) (r : ℝ) :=
  avg fun x => avg fun y => K a b x y * L r x y
def hat (a : Feature m D) (S : Finset (Fin m)) (j : Fin D) :=
  avg fun x => a x j * W S x
def coeff (a b : Feature m D) (S : Finset (Fin m)) :=
  ∑ j, hat a S j * hat b S j
def Ball (a : Feature m D) := ∀ x, K a a x x ≤ 1

theorem Npos (m : ℕ) : 0 < N m := by unfold N; positivity

theorem mass (r : ℝ) (x : Cube m) : avg (L r x) = 1 := by
  unfold avg L
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun i b => 1 + r * (sign (x i) * sign b))]
  have h (i : Fin m) : (∑ b : Bool, (1 + r * (sign (x i) * sign b))) = 2 := by
    simp [ sign]; ring
  simp only [h, prod_const, card_univ, Fintype.card_fin]
  exact div_self (Npos m).ne'

theorem size (m : ℕ) : (Fintype.card (Cube m) : ℝ) = N m := by simp [N,Cube]

theorem moment (r : ℝ) (x : Cube m) :
    avg (fun y => L r x y ^ 3) = (1+3*r^2)^m := by
  unfold avg L
  simp only [← Finset.prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun i b => (1 + r * (sign (x i) * sign b))^3)]
  have h (i : Fin m) : (∑ b : Bool, (1 + r * (sign (x i) * sign b))^3) =
      (1+3*r^2)*2 := by
    cases e : x i <;> simp [sign] <;> ring
  simp only [h,prod_const,card_univ,Fintype.card_fin,mul_pow]
  exact mul_div_cancel_right₀ _ (Npos m).ne'

theorem diagonal (x y : Cube m) :
    L 1 x y = if x = y then N m else 0 := by
  split
  next h =>
    subst y
    have hh (i : Fin m) : 1 + 1 * (sign (x i) * sign (x i)) = 2 := by
      cases x i <;> norm_num [sign]
    simp only [L,hh,prod_const,card_univ,Fintype.card_fin,N]
  next h =>
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! e
      exact h (funext e)
    apply prod_eq_zero (mem_univ i)
    cases ex : x i <;> cases ey : y i <;> simp_all [sign]

theorem spectral (a b : Feature m D) (r : ℝ) :
    P a b r = ∑ S, coeff a b S * r^S.card := by
  have e (x y : Cube m) : L r x y =
      ∑ S : Finset (Fin m), r^S.card * (W S x * W S y) := by
    unfold L
    rw [prod_one_add]
    simp [W,prod_mul_distrib]
  unfold P avg coeff hat
  simp only [avg,e,K,div_eq_mul_inv,mul_sum,sum_mul]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine sum_congr rfl fun x _ => ?_
  ring

theorem energy (a : Feature m D) (ha : Ball a) : (∑ S, coeff a a S) ≤ 1 := by
  have h := spectral a a 1
  simp only [one_pow,mul_one] at h
  rw [← h]
  have e (x : Cube m) : avg (fun y => K a a x y * L 1 x y) = K a a x x := by
    simp only [avg,diagonal,mul_ite,mul_zero,Fintype.sum_ite_eq]
    exact mul_div_cancel_right₀ _ (Npos m).ne'
  unfold P
  simp only [e]
  unfold avg
  rw [div_le_iff₀ (Npos m),one_mul]
  calc
    _ ≤ ∑ _ : Cube m, (1:ℝ) := sum_le_sum fun x _ => ha x
    _ = _ := by simp [Cube,N]

theorem budget (a b : Feature m D) (ha : Ball a) (hb : Ball b) :
    (∑ S, |coeff a b S|) ≤ 1 := by
  have h : ∀ S, 2 * |coeff a b S| ≤ coeff a a S + coeff b b S := by
    intro S
    unfold coeff
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    nlinarith [sq_nonneg (|hat a S j| - |hat b S j|),sq_abs (hat a S j),sq_abs (hat b S j)]
  have h' := sum_le_sum (s := univ) (fun S _ => h S)
  rw [← mul_sum,sum_add_distrib] at h'
  linarith [energy a ha,energy b hb]

def part (a b : Feature m D) (k : ℕ) :=
  ∑ S : Finset (Fin m), if S.card = k then coeff a b S else 0
theorem quadratic (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    (r : ℝ) (hr : |r| ≤ 1) :
    |P a b r - (part a b 0 + part a b 1 * r + part a b 2 * r^2)| ≤ |r|^3 := by
  rw [spectral]
  unfold part
  rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (show (∑ S, |coeff a b S|) * |r|^3 ≤ |r|^3 from
    mul_le_of_le_one_left (by positivity) (budget a b ha hb))
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  by_cases h : 3 ≤ S.card
  · have h0 : S.card ≠ 0 := by omega
    have h1 : S.card ≠ 1 := by omega
    have h2 : S.card ≠ 2 := by omega
    simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,zero_mul,add_zero,sub_zero,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg r) hr h) (abs_nonneg _)
  · have hh : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hh with h|h|h <;> simp [h] <;> positivity

theorem threeTests (a b c r t B R S U : ℝ)
    (ht : 0 ≤ t) (hr : t ≤ r) (hB : 0 ≤ B)
    (h0 : -B ≤ a)
    (hp : a + b*t + c*t^2 + S ≤ B)
    (hm : a - b*t + c*t^2 + U ≤ B)
    (hs : -(t^3) ≤ S) (hu : -(t^3) ≤ U)
    (hR : R ≤ r^3) :
    t^2 * (a + b*r + c*r^2 + R - r^3) ≤ 2*r^2*B + r^2*t^3 := by
  have rr : 0 ≤ r := le_trans ht hr
  have p : a + b*t + c*t^2 ≤ B + t^3 := by linarith only [hp,hs]
  have m : a - b*t + c*t^2 ≤ B + t^3 := by linarith only [hm,hu]
  have rp := mul_le_mul_of_nonneg_left p (mul_nonneg rr (add_nonneg rr ht))
  have rm := mul_le_mul_of_nonneg_left m (mul_nonneg rr (sub_nonneg.mpr hr))
  have ra := mul_le_mul_of_nonneg_left h0
    (mul_nonneg (sub_nonneg.mpr hr) (add_nonneg rr ht))
  have rR := mul_le_mul_of_nonneg_left hR (mul_nonneg ht ht)
  have rB := mul_nonneg (mul_nonneg ht ht) hB
  linarith only [rp,rm,ra,rR,rB]

theorem obstruction (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    (r t B : ℝ) (ht : 0 ≤ t) (hr : t ≤ r) (h1 : r ≤ 1) (hB : 0 ≤ B)
    (hp : P a b t ≤ B) (hm : P a b (-t) ≤ B) (hz : -B ≤ P a b 0) :
    t^2 * (P a b r - r^3) ≤ 2*r^2*B + r^2*t^3 := by
  let R (u : ℝ) := P a b u - (part a b 0 + part a b 1 * u + part a b 2 * u^2)
  have p := (abs_le.mp (quadratic a b ha hb t
    (by rw [abs_of_nonneg ht]; exact hr.trans h1))).1
  have q := (abs_le.mp (quadratic a b ha hb (-t)
    (by rw [abs_neg,abs_of_nonneg ht]; exact hr.trans h1))).1
  have s := (abs_le.mp (quadratic a b ha hb r
    (by rw [abs_of_nonneg (ht.trans hr)]; exact h1))).2
  have z := quadratic a b ha hb 0 (by norm_num)
  rw [abs_of_nonneg ht] at p
  rw [abs_neg,abs_of_nonneg ht] at q
  rw [abs_of_nonneg (ht.trans hr)] at s
  simp at z
  have h := threeTests (part a b 0) (part a b 1) (part a b 2) r t B (R r) (R t) (R (-t))
    ht hr hB (by linarith) (by unfold R; linarith) (by unfold R; linarith) p q s
  unfold R at h
  linarith only [h]

def heavy (v c : ℝ) := if c < |v| then |v| else 0

theorem point (v l c H : ℝ) (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < H)
    (hv : |v| ≤ 1) :
    |v*l| ≤ c*l + H*heavy v c + (1/H^2)*l^3 := by
  rw [abs_mul, abs_of_nonneg hl]
  unfold heavy
  split
  next h =>
    by_cases w : l ≤ H
    · have g := mul_le_mul_of_nonneg_left w (abs_nonneg v)
      linarith [mul_nonneg hc hl,show 0 ≤ (1/H^2)*l^3 by positivity]
    · have g : l ≤ (1/H^2)*l^3 := by
        rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
        have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (le_of_not_ge w) 2) hl
        linarith
      linarith [mul_le_mul_of_nonneg_right hv hl,mul_nonneg hc hl,
        mul_nonneg hh.le (abs_nonneg v)]
  next h =>
    rw [mul_zero,add_zero]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (le_of_not_gt h) hl) (by positivity)

theorem Kbound (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    (x y : Cube m) : |K a b x y| ≤ 1 := by
  have hu : ∀ u : ℝ, (u = 1 ∨ u = -1) → 2*u*K a b x y ≤ K a a x x + K b b y y := by
    intro u h
    unfold K
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases h with e|e <;> rw [e] <;> nlinarith [sq_nonneg (a x j - b y j), sq_nonneg (a x j + b y j)]
  rw [abs_le]
  constructor <;> linarith [hu 1 (.inl rfl), hu (-1) (.inr rfl), ha x,hb y]

theorem posL (x y : Cube m) {r : ℝ} (h : |r| ≤ 1) : 0 ≤ L r x y := by
  have hh := abs_le.mp h
  refine prod_nonneg fun i _ => ?_
  cases x i <;> cases y i <;> norm_num [sign] <;> linarith

theorem avg_const (c : ℝ) : avg (fun _ : Cube m => c) = c := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul,size]
  rw [mul_comm, mul_div_cancel_right₀ _ (Npos m).ne']

theorem avg_add (f g : Cube m → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg,sum_add_distrib,add_div]
theorem avg_mul (c : ℝ) (f : Cube m → ℝ) :
    avg (fun x => c * f x) = c * avg f := by simp [avg,← mul_sum,mul_div_assoc]
theorem avg_le (f g : Cube m → ℝ) (h : ∀ i, |f i| ≤ g i) : |avg f| ≤ avg g := by
  unfold avg
  rw [abs_div,abs_of_pos (Npos m)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => h x)) (Npos m).le

def mu (a b : Feature m D) (c : ℝ) :=
  avg fun x => avg fun y => heavy (K a b x y) c
theorem transfer (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    {r c H : ℝ} (hr : |r| ≤ 1) (hc : 0 ≤ c) (hh : 0 < H) :
    |P a b r| ≤ c + H * mu a b c + (1/H^2)*(1+3*r^2)^m := by
  let g (x y : Cube m) := c * L r x y + H * heavy (K a b x y) c + (1/H^2)*(L r x y)^3
  have h (x : Cube m) := avg_le (fun y => K a b x y * L r x y) (g x)
    (fun y => point _ _ _ _ (posL x y hr) hc hh (Kbound a b ha hb x y))
  have k := avg_le _ _ h
  unfold g at k
  simp only [avg_add,avg_mul,mass,mul_one,moment,avg_const] at k
  exact k

theorem finite (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    {r t c H : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (h1 : r ≤ 1) (hc : 0 ≤ c) (hh : 0 < H) :
    t^2 * (P a b r - r^3) ≤
    2*r^2*(c + H * mu a b c + (1/H^2)*(1+3*t^2)^m) + r^2*t^3 := by
  have hp := transfer a b ha hb (r:=t) (by rw [abs_of_nonneg ht]; exact hr.trans h1) hc hh
  have hm := transfer a b ha hb (r:=-t) (by rw [abs_neg,abs_of_nonneg ht]; exact hr.trans h1) hc hh
  rw [neg_sq] at hm
  have hz := transfer a b ha hb (r:=0) (by norm_num) hc hh
  have u : (1+3*(0:ℝ)^2)^m ≤ (1+3*t^2)^m := by
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  exact obstruction a b ha hb r t _ ht hr h1 ((abs_nonneg _).trans hp)
    (abs_le.mp hp).2 (abs_le.mp hm).2 (by linarith [(abs_le.mp hz).1, mul_le_mul_of_nonneg_left u (show 0 ≤ 1/H^2 by positivity)])
#print axioms spectral
#print axioms budget
#print axioms finite
end Cue


namespace Cue

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev State (I : Type) := I → Bool → ℝ
abbrev Gram (I : Type) := I → State I
def labels (z : ℝ) := z = -1 ∨ z = 0 ∨ z = 1
def supp (u : I → ℝ) := univ.filter fun i => u i ≠ 0
def legal (s : ℕ) (u : I → ℝ) := (∀ i, labels (u i)) ∧ (supp u).card ≤ s
def read (t z : ℝ) : ℝ := if t < z then 1 else if z < -t then -1 else 0
def right (t z y : ℝ) := z ≠ t ∧ z ≠ -t ∧ read t z = y
def ok (t η : ℝ) (u : I → ℝ) (M : State I) :=
  ∀ i b e, |e| ≤ η → right t (M i b + e) (u i)
def repr (G : Gram I) (u : I → ℝ) : State I :=
  fun i b => ∑ j, u j * G j i b
def step (G : Gram I) (t : ℝ) (M : State I) (j : I) (v e : ℝ) : State I :=
  fun i b => M i b + (v - read t (M j false + e)) * G j i b

inductive Reach (G : Gram I) (t η : ℝ) (s : ℕ) : (I → ℝ) → State I → Prop
| start : Reach G t η s (fun _ => 0) (fun _ _ => 0)
| write {u M} (r : Reach G t η s u M) (j : I) (v e : ℝ) (he : |e| ≤ η)
    (hl : legal s (Function.update u j v)) :
    Reach G t η s (Function.update u j v) (step G t M j v e)

variable (G : Gram I) (t η : ℝ) (s : ℕ)
def History := ∀ u M, Reach G t η s u M → ok t η u M
def Static := ∀ u, legal s u → ok t η u (repr G u)

theorem advance (u : I → ℝ) (j : I) (v e : ℝ)
    (h : read t (repr G u j false + e) = u j) :
    step G t (repr G u) j v e = repr G (Function.update u j v) := by
  funext i b
  unfold step
  rw [h]
  unfold repr
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun x => Function.update u j v x * G x i b) (mem_univ j)]
  have he : (∑ k ∈ univ.erase j, Function.update u j v k * G k i b) =
      ∑ k ∈ univ.erase j, u k * G k i b := by
    refine sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [he,Function.update_self]
  ring

theorem invariant (h : Static G t η s) {u M} (r : Reach G t η s u M) :
    legal s u ∧ M = repr G u := by
  induction r with
  | start =>
    constructor
    · simp [legal,labels,supp]
    · funext i b; simp [repr]
  | @write u M r j v e he hl ih =>
    obtain ⟨hu,rfl⟩ := ih
    exact ⟨hl,advance G t u j v e (h u hu j false e he).2.2⟩

theorem attain (hn : 0 ≤ η) (h : History G t η s) (u : I → ℝ) (hu : legal s u) :
    Reach G t η s u (repr G u) := by
  by_cases hz : ∀ i, u i = 0
  · have e : u = fun _ => 0 := funext hz
    rw [e]
    have q : repr G (fun _ => 0) = fun _ _ => 0 := by funext i b; simp [repr]
    rw [q]
    exact .start
  simp only [not_forall] at hz
  obtain ⟨j,hj⟩ := hz
  let w := Function.update u j 0
  have e : supp w = (supp u).erase j := by
    ext k
    by_cases hk : k = j
    · subst k; simp [supp,w]
    · simp [supp,w,hk]
  have small : (supp w).card < (supp u).card := by
    rw [e]; exact card_erase_lt_of_mem (by simp [supp,hj])
  have hw : legal s w := by
    refine ⟨fun k => ?_,small.le.trans hu.2⟩
    by_cases hk : k = j
    · subst k; simp [w,labels]
    · simp [w,Function.update_of_ne hk,hu.1 k]
  have r := attain hn h w hw
  have r0 : |(0:ℝ)| ≤ η := by simpa using hn
  have eq : Function.update w j (u j) = u := by simp [w]
  have z := r.write j (u j) 0 r0 (by rw [eq]; exact hu)
  rw [advance G t w j (u j) 0 (h _ _ r j false 0 r0).2.2,eq] at z
  exact z
termination_by (supp u).card

theorem equivalence (hn : 0 ≤ η) : History G t η s ↔ Static G t η s := by
  constructor
  · exact fun h u hu => h _ _ (attain G t η s hn h u hu)
  · intro h u M r
    obtain ⟨hu,rfl⟩ := invariant G t η s h r
    exact h u hu


def align (J : Finset I) (v : I → ℝ) (k : I) : ℝ :=
  if k ∈ J then (if 0 ≤ v k then 1 else -1) else 0

theorem aligned (J : Finset I) (v : I → ℝ) (hs : J.card ≤ s) :
    legal s (align J v) ∧ (∑ k, align J v k * v k) = ∑ k ∈ J, |v k| := by
  constructor
  · constructor
    · intro k
      unfold align
      split_ifs <;> simp [labels]
    · apply le_trans _ hs
      apply card_le_card
      intro k hk
      by_contra hh
      simp [supp,align,hh] at hk
  · rw [← univ_inter J,← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold align
    simp only [mem_filter,mem_univ,true_and]
    by_cases h : 0 ≤ v k
    · simp [h,abs_of_nonneg h,ite_mul]
    · simp [h,abs_of_neg (lt_of_not_ge h),ite_mul]

theorem emptyBound (hn : 0 ≤ η) (h : History G t η s) (i : I) (b : Bool)
    (J : Finset I) (hj : i ∉ J) (hs : J.card ≤ s) :
    (∑ k ∈ J, |G k i b|) + η < t := by
  have a := aligned s J (fun k => G k i b) hs
  have z := (equivalence G t η s hn).mp h _ a.1 i b η (by rw [abs_of_nonneg hn])
  unfold repr at z
  rw [a.2,show align J (fun k => G k i b) i = 0 by simp [align,hj]] at z
  apply lt_of_le_of_ne _ z.1
  by_contra! he
  have e := z.2.2
  norm_num [read,he] at e

theorem liveBound (hn : 0 ≤ η) (h : History G t η s) (i : I) (b : Bool)
    (J : Finset I) (hj : i ∉ J) (hs : J.card < s) :
    t + η + (∑ k ∈ J, |G k i b|) < G i i b := by
  let u := align J (fun k => G k i b)
  have a := aligned s J (fun k => G k i b) hs.le
  let w : I → ℝ := fun k => -u k
  have l : legal s (Function.update w i 1) := by
    constructor
    · intro k
      by_cases hk : k = i
      · subst k; simp [labels]
      · rw [Function.update_of_ne hk]
        unfold w u align
        split_ifs <;> norm_num [labels]
    · apply le_trans _ (show (insert i J).card ≤ s by rw [card_insert_of_notMem hj]; exact hs)
      apply card_le_card
      intro k hk
      by_contra he
      simp only [mem_insert,not_or] at he
      simp [supp,he.1,w,u,align,he.2] at hk
  have z := (equivalence G t η s hn).mp h _ l i b (-η) (by rw [abs_neg,abs_of_nonneg hn])
  have hg : repr G (Function.update w i 1) i b =
      -(∑ k ∈ J, |G k i b|) + G i i b := by
    rw [← a.2,← sum_neg_distrib]
    unfold repr
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun k => -(u k * G k i b)) (mem_univ i)]
    have ee : (∑ k ∈ univ.erase i, Function.update w i 1 k * G k i b) =
        ∑ k ∈ univ.erase i, -(u k * G k i b) := by
      apply sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (mem_erase.mp hk).1]
      simp [w]
    rw [ee,Function.update_self]
    change _ = (∑ k ∈ univ.erase i, -(u k * G k i b)) + -(u i * G i i b) + _
    rw [show u i = 0 by simp [u,align,hj]]
    ring
  rw [hg,Function.update_self] at z
  have e := z.2.2
  unfold read at e
  split at e
  next => linarith
  next => split at e <;> norm_num at e

#print axioms equivalence
#print axioms emptyBound
#print axioms liveBound

theorem sufficient
    (hn : 0 ≤ η)
    (empty : ∀ i b (J : Finset I), i ∉ J → J.card ≤ s →
      (∑ k ∈ J, |G k i b|) + η < t)
    (live : ∀ i b (J : Finset I), i ∉ J → J.card < s →
      t + η + (∑ k ∈ J, |G k i b|) < G i i b) : History G t η s := by
  apply (equivalence G t η s hn).mpr
  intro u hu i b e he
  let J := (supp u).erase i
  let z := ∑ k ∈ J, u k * G k i b
  have hi : i ∉ J := notMem_erase _ _
  have hj : J.card ≤ s := (card_le_card (erase_subset _ _)).trans hu.2
  have h0 := empty i b J hi hj
  have hz : |z| ≤ ∑ k ∈ J, |G k i b| := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rcases hu.1 k with h|h|h <;> rw [h] <;> norm_num
  have hr : repr G u i b = z + u i * G i i b := by
    unfold repr
    rw [← sum_erase_add _ _ (mem_univ i)]
    congr 1
    symm
    apply sum_subset (erase_subset_erase _ (subset_univ _))
    intro k hk hn'
    have hx : u k = 0 := by
      by_contra hx
      exact hn' (mem_erase.mpr ⟨(mem_erase.mp hk).1,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
    rw [hx,zero_mul]
  have ht : 0 < t := by linarith [abs_nonneg z]
  have ee := abs_le.mp he
  have zz := abs_le.mp hz
  rw [hr]
  by_cases h : u i = 0
  · rw [h,zero_mul,add_zero]
    have a : z + e < t := by linarith
    have d : -t < z + e := by linarith
    exact ⟨a.ne,d.ne',by simp [read,not_lt.mpr a.le,not_lt.mpr d.le]⟩
  have sm : J.card < s := lt_of_lt_of_le (card_erase_lt_of_mem (show i ∈ supp u by
    simp [supp,h])) hu.2
  have hv := live i b J hi sm
  rcases hu.1 i with h'|h'|h'
  · rw [h']
    have l : z + -1 * G i i b + e < -t := by linarith
    have k : z + -1 * G i i b + e < t := by linarith
    exact ⟨k.ne,l.ne,by unfold read; rw [ite_eq_right k.not_gt,ite_eq_left l]⟩
  · exact (h h').elim
  · rw [h']
    have k : t < z + 1 * G i i b + e := by linarith
    exact ⟨k.ne',by linarith,by unfold read; rw [ite_eq_left k]⟩
#print axioms sufficient
end Cue


namespace Cue

variable {Ω I : Type} [Fintype Ω] [Fintype I]
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 ≤ p x
  norm : ∑ x, p x = 1

def E (q : Law Ω) (f : Ω → ℝ) := ∑ x, q.p x * f x

theorem esum (q : Law Ω) (f : I → Ω → ℝ) :
    E q (fun x => ∑ i, f i x) = ∑ i, E q (f i) := by
  unfold E
  simp only [mul_sum]
  rw [sum_comm]

theorem emono (q : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : E q f ≤ E q g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q.pos x)

theorem econ (q : Law Ω) (u : ℝ) : E q (fun _ => u) = u := by
  simp [E, ← sum_mul,q.norm]
theorem eadd (q : Law Ω) (f g : Ω → ℝ) :
    E q (fun x => f x + g x) = E q f + E q g := by simp [E,mul_add,sum_add_distrib]
theorem escale (q : Law Ω) (r : ℝ) (f : Ω → ℝ) :
    E q (fun x => r * f x) = r * E q f := by
  simp [E,mul_sum,mul_left_comm]

-- A dependency neighbourhood includes its centre.
theorem rectangle (q : Law Ω) (U : I → Ω → ℝ) (nbr : I → Finset I)
    (avg Δ c : ℝ) (havg : 0 ≤ avg) (hd : ∀ i, ((nbr i).card : ℝ) ≤ Δ)
    (hU : ∀ i x, 0 ≤ U i x ∧ U i x ≤ 1) (he : ∀ i, E q (U i) = avg)
    (hdis : ∀ i j, j ∉ nbr i → E q (fun x => U i x * U j x) = avg^2)
    (bad : Ω → Bool) (hbad : E q (fun x => if bad x then 1 else 0) ≤ 1/2)
    (hc : 0 ≤ c) (hgood : ∀ x, bad x = false → (∑ i, U i x) ≤ c) :
    (Fintype.card I : ℝ) * avg ≤ 4*c + 2*Δ ∨ avg = 0 ∨ Fintype.card I = 0 := by
  classical
  let Z (x : Ω) := ∑ i, U i x
  let M := (Fintype.card I : ℝ) * avg
  have hz : E q Z = M := by
    unfold Z M
    rw [esum]
    simp [he]
  have row (i : I) : (∑ j, E q (fun x => U i x * U j x)) ≤
      (Fintype.card I : ℝ)*avg^2 + Δ*avg := by
    calc
      _ ≤ ∑ j, (avg^2 + if j ∈ nbr i then avg else 0) := by
        refine sum_le_sum fun j _ => ?_
        split
        next =>
          have hh : E q (fun x => U i x * U j x) ≤ E q (U i) :=
            emono q fun x => mul_le_of_le_one_right (hU i x).1 (hU j x).2
          nlinarith [he i]
        next h => rw [hdis i j h,add_zero]
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter]
        simp only [sum_const,card_univ,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hd i) havg) _
  have h2 : E q (fun x => Z x ^ 2) ≤ M^2 + M*Δ := by
    have e (x : Ω) : Z x ^ 2 = ∑ i, ∑ j, U i x * U j x := by
      simp only [Z,sq,sum_mul,mul_sum]
      rw [sum_comm]
    simp only [e,esum]
    apply le_trans (sum_le_sum fun i _ => row i)
    simp only [sum_const,card_univ,nsmul_eq_mul,M]
    exact le_of_eq (by ring)
  have m0 : 0 ≤ M := by unfold M; positivity
  let B (x : Ω) : ℝ := if bad x then 1 else 0
  have h : E q (fun x => 2*M*Z x) ≤ E q (fun x => 2*M*c + Z x ^ 2 + M^2 * B x) := by
    refine emono q fun x => ?_
    unfold B
    cases hb : bad x
    · simp only [Bool.false_eq_true,↓reduceIte,mul_zero,add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hgood x hb) m0]
    · simp only [↓reduceIte,mul_one]
      nlinarith [sq_nonneg (Z x - M),mul_nonneg m0 hc]
  rw [escale,eadd,eadd,econ,escale,hz] at h
  have hh := mul_le_mul_of_nonneg_left (show E q B ≤ 1/2 from hbad) (sq_nonneg M)
  by_cases mp : M = 0
  · right
    unfold M at mp
    rcases mul_eq_zero.mp mp with h'|h'
    · right; exact_mod_cast h'
    · exact .inl h'
  left
  change M ≤ _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne m0 (Ne.symm mp))
  linarith
theorem trimming (v : I → ℝ) (s : ℕ) (hs : 0 < s)
    (h : ∀ J : Finset I, J.card ≤ s → (∑ i ∈ J, |v i|) ≤ 1) :
    (∑ i, if 1 / (s:ℝ) < |v i| then |v i| else 0) ≤ 1 := by
  rw [← sum_filter]
  apply h
  by_contra! hbig
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq hbig.le
  have hh : (∑ _i ∈ J, 1 / (s:ℝ)) < ∑ i ∈ J, |v i| := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (hc.symm ▸ hs))
    exact fun i hi => (mem_filter.mp (hj hi)).2
  have hn : (s:ℝ) ≠ 0 := by positivity
  rw [sum_const,hc,nsmul_eq_mul,mul_one_div,div_self hn] at hh
  exact (h J hc.le).not_gt hh

#print axioms rectangle
#print axioms trimming
end Cue


namespace Cue
variable {m D s : ℕ} {I Ω R C : Type}
  [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype R] [Fintype C]
def cross (a b : Feature m D) (X Y : Ω → I → Cube m) (w : Ω) : Gram I :=
  fun j i v => K a b (X w j) (if v then Y w i else X w i)
def Urc (a b : Feature m D) (X Y : Ω → I → Cube m)
    (rows : R → I) (cols : C → I) (s : ℕ) (p : R × C) (w : Ω) :=
  heavy (K a b (X w (cols p.2)) (Y w (rows p.1))) (1 / s)

omit [Fintype Ω] in
theorem rowcert (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    (X Y : Ω → I → Cube m) (w : Ω) (cols : C → I) (i : I)
    (inj : Function.Injective cols) (disj : ∀ j, i ≠ cols j)
    {t η : ℝ} (hn : 0 ≤ η) (hs : 0 < s) (h : History (cross a b X Y w) t η s) :
    (∑ j, heavy (K a b (X w (cols j)) (Y w i)) (1/s)) ≤ 1 := by
  have h1 := liveBound _ _ _ _ hn h i true ∅ (by simp) (by simpa using hs)
  simp only [sum_empty,add_zero,cross,↓reduceIte] at h1
  have ht : t ≤ 1 := by linarith [(abs_le.mp (Kbound a b ha hb (X w i) (Y w i))).2]
  apply trimming (fun j => K a b (X w (cols j)) (Y w i)) s hs
  intro J hJ
  have hi : i ∉ J.image cols := by
    intro e
    obtain ⟨j,_,hj⟩ := mem_image.mp e
    exact disj j hj.symm
  have h0 := emptyBound _ _ _ _ hn h i true (J.image cols) hi (card_image_le.trans hJ)
  rw [sum_image inj.injOn] at h0
  simp only [cross,↓reduceIte] at h0
  linarith

-- Only marginal expectations and independence of separated edges enter.
theorem capacity (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    (q : Law Ω) (X Y : Ω → I → Cube m) (rows : R → I) (cols : C → I)
    (inj : Function.Injective cols) (disj : ∀ i j, rows i ≠ cols j)
    (i₀ : I) (bad : Ω → Bool) (t η r u H Δ δ : ℝ)
    (hn : 0 ≤ η) (hs : 0 < s) (hu : 0 ≤ u) (hr : u ≤ r) (h1 : r ≤ 1)
    (hh : 0 < H) (hd : 0 ≤ Δ)
    (hbad : E q (fun w => if bad w then 1 else 0) ≤ δ) (half : δ ≤ 1/2)
    (good : ∀ w, bad w = false → History (cross a b X Y w) t η s)
    (diag : E q (fun w => K a b (X w i₀) (Y w i₀)) = P a b r)
    (marginal : ∀ p, E q (Urc a b X Y rows cols s p) = mu a b (1/s))
    (nbr : R × C → Finset (R × C)) (degree : ∀ p, ((nbr p).card : ℝ) ≤ Δ)
    (indep : ∀ p l, l ∉ nbr p → E q (fun w => Urc a b X Y rows cols s p w *
        Urc a b X Y rows cols s l w) = mu a b (1/s)^2)
    (p₀ : R × C) :
    u^2 * (2*η - 2*δ - r^3) ≤
    2*r^2*(1/(s:ℝ) + H *((4*Fintype.card R + 2*Δ) / Fintype.card (R × C))
      + (1/H^2)*(1+3*u^2)^m) + r^2*u^3 := by
  let U := Urc a b X Y rows cols s
  let B (w : Ω) : ℝ := if bad w then 1 else 0
  have existsGood : ∃ w, bad w = false := by
    by_contra! h
    have e : ∀ w, bad w = true := fun w => Bool.eq_true_of_not_eq_false (h w)
    simp only [e,↓reduceIte,econ] at hbad
    linarith
  obtain ⟨w,hw⟩ := existsGood
  have key (w : Ω) (h : bad w = false) : 2*η ≤ K a b (X w i₀) (Y w i₀) := by
    have e := emptyBound _ _ _ _ hn (good w h) i₀ true ∅ (by simp) (by simp)
    have l := liveBound _ _ _ _ hn (good w h) i₀ true ∅ (by simp) (by simpa using hs)
    simp only [sum_empty,zero_add,add_zero,cross,↓reduceIte] at e l
    linarith
  have d : 2*η ≤ 1 := (key w hw).trans (abs_le.mp (Kbound a b ha hb _ _)).2
  have low : 2*η - 2*δ ≤ P a b r := by
    have h : E q (fun _ => 2*η) ≤ E q (fun z => K a b (X z i₀) (Y z i₀) + 2*B z) := by
      refine emono q fun z => ?_
      unfold B
      cases hz : bad z
      · simpa using key z hz
      · simp only [↓reduceIte,mul_one]
        linarith [(abs_le.mp (Kbound a b ha hb (X z i₀) (Y z i₀))).1]
    rw [econ,eadd,diag,escale] at h
    change E q B ≤ δ at hbad
    linarith
  have ub : ∀ p z, 0 ≤ U p z ∧ U p z ≤ 1 := by
    intro p z
    unfold U Urc heavy
    split
    · exact ⟨abs_nonneg _, Kbound a b ha hb _ _⟩
    · norm_num
  have mg : 0 ≤ mu a b (1/s) := by
    rw [← marginal p₀,← econ q 0]
    exact emono q fun z => (ub p₀ z).1
  have hg (z : Ω) (hz : bad z = false) : (∑ p, U p z) ≤ Fintype.card R := by
    rw [Fintype.sum_prod_type]
    apply le_trans (sum_le_sum fun i _ =>
      rowcert a b ha hb X Y z cols (rows i) inj (disj i) hn hs (good z hz))
    simp
  have hrec := rectangle q U nbr _ Δ _ mg degree ub marginal indep bad (hbad.trans half)
    (by positivity) hg
  have np : (0:ℝ) < Fintype.card (R × C) := by
    have : Nonempty (R × C) := ⟨p₀⟩
    positivity
  have m0 : mu a b (1/s) ≤ (4*Fintype.card R + 2*Δ) / Fintype.card (R × C) := by
    rw [le_div_iff₀ np,mul_comm]
    rcases hrec with h|h|h
    · exact h
    · rw [h,mul_zero]; positivity
    · simp [h] at np
  have hf := finite a b ha hb (c:=1/s) hu hr h1 (by positivity) hh
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right low _) (sq_nonneg _))
  apply le_trans hf
  gcongr
#print axioms capacity
end Cue


namespace Cue
variable {m : ℕ}

-- P(1) and P(0) give the second moment and squared mean for scalar features.
def single (f : Cube m → ℝ) : Feature m 1 := fun x _ => f x
def corr (f : Cube m → ℝ) (r : ℝ) := P (single f) (single f) r
theorem second (f : Cube m → ℝ) : corr f 1 = avg (fun x => f x ^ 2) := by
  unfold corr P
  congr 1
  funext x
  simp only [avg,diagonal,mul_ite,mul_zero,Fintype.sum_ite_eq]
  rw [mul_div_cancel_right₀ _ (Npos m).ne']
  simp [K,single,sq]

theorem independent (f : Cube m → ℝ) : corr f 0 = avg f ^ 2 := by
  have h (x : Cube m) : avg (fun y => K (single f) (single f) x y * L 0 x y) = avg f * f x := by
    simp only [K,single,L,zero_mul,add_zero,prod_const_one,mul_one]
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.cast_one,nsmul_eq_mul,one_mul]
    rw [avg_mul,mul_comm]
  unfold corr P
  simp only [h,avg_mul,sq]

theorem decorrelation (f : Cube m → ℝ) {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    (1-r) * (avg (fun x => f x ^ 2) - avg f ^ 2) ≤
      avg (fun x => f x ^ 2) - corr f r := by
  rw [← second,← independent]
  unfold corr
  simp only [spectral,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases h : S.card = 0
  · simp [h]
  have p : r^S.card ≤ r := by
    simpa using pow_le_pow_of_le_one hr h1 (show 1 ≤ S.card by omega)
  have nn : 0 ≤ coeff (single f) (single f) S := by
    unfold coeff
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  rw [zero_pow h,one_pow]
  linarith [mul_le_mul_of_nonneg_left p nn]

def repeatEdit (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (repeatEdit a b n + a) - b
theorem drift (a b t η : ℝ) (n : ℕ)
    (h : |repeatEdit a b n| + η < t) :
    (n:ℝ)*|a-b| < t-η := by
  have he : ∀ l, repeatEdit a b l = (l:ℝ)*(a-b) := by
    intro l
    induction l with
    | zero => simp [repeatEdit]
    | succ l ih => rw [repeatEdit,ih,Nat.cast_succ]; ring
  rw [he n,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  linarith

#print axioms decorrelation
#print axioms drift
end Cue

namespace Cue
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
def iid (I : Type) [Fintype I] [DecidableEq I] (q : Law A) : Law (I → A) where
  p w := ∏ i, q.p (w i)
  pos w := prod_nonneg fun i _ => q.pos _
  norm := by
    rw [← Fintype.prod_sum (κ:=fun _ : I => A) (fun _ a => q.p a)]
    simp [q.norm]

def swapAt (i : I) (x : (I → A) × A) : (I → A) × A :=
  (Function.update x.1 i x.2, x.1 i)
theorem peel (q : Law A) (i : I) (f : (I → A) → ℝ) :
    E (iid I q) f =
    E (iid I q) (fun w => E q (fun x => f (Function.update w i x))) := by
  have e : Function.Involutive (swapAt (A:=A) i) := by
    rintro ⟨w,x⟩
    simp [swapAt]
  let σ : ((I → A) × A) ≃ ((I → A) × A) := ⟨_,_,e,e⟩
  let F (z : (I → A) × A) := (iid I q).p z.1 * (q.p z.2 * f z.1)
  have h := Equiv.sum_comp σ F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have k (w : I → A) (x : A) : F (σ (w,x)) =
      (iid I q).p w * (q.p x * f (Function.update w i x)) := by
    change (∏ j, q.p (Function.update w i x j)) * (q.p (w i) * f (Function.update w i x)) =
      (∏ j, q.p (w j)) * (q.p x * f (Function.update w i x))
    rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => q.p (w j)) (mem_univ i)]
    have hp : (∏ j ∈ univ.erase i, q.p (Function.update w i x j)) =
        (∏ j ∈ univ.erase i, q.p (w j)) := by
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hp,Function.update_self]
    ring
  have l (w : I → A) : (∑ x, F (w,x)) = (iid I q).p w * f w := by
    unfold F
    simp only [← mul_sum,← sum_mul,q.norm,one_mul]
  simp only [k,l] at h
  unfold E
  simp only [mul_sum]
  exact h.symm

theorem takeOne (q : Law A) (i : I) (f : A → ℝ) :
    E (iid I q) (fun w => f (w i)) = E q f := by
  rw [peel q i]
  simp only [Function.update_self,econ]

theorem twice (q : Law A) (i j : I) (h : j ≠ i) (f : A → A → ℝ) :
    E (iid I q) (fun w => f (w i) (w j)) = E q (fun x => E q (f x)) := by
  rw [peel q i,peel q j]
  simp only [Function.update_self,Function.update_of_ne h,econ]
  unfold E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem eright (q : Law A) (f : A → ℝ) (r : ℝ) :
    E q (fun w => f w * r) = E q f * r := by simp [E,sum_mul,mul_assoc]

theorem apart (q : Law A) (i j k l : I) (f : A → A → ℝ)
    (ji : j ≠ i) (ki : k ≠ i) (li : l ≠ i) (kj : k ≠ j) (lj : l ≠ j) (lk : l ≠ k) :
    E (iid I q) (fun w => f (w i) (w j) * f (w k) (w l)) =
    (E q (fun x => E q (f x)))^2 := by
  rw [peel q j,peel q i]
  simp only [Function.update_self,Function.update_of_ne ji.symm,
    Function.update_of_ne ki,Function.update_of_ne li,Function.update_of_ne kj,
    Function.update_of_ne lj,eright]
  rw [escale,twice q k l lk,sq]
end Cue

namespace Cue
variable {m : ℕ}

abbrev Pair (m : ℕ) := Cube m × Cube m
def joint (m : ℕ) (r : ℝ) (hr : |r| ≤ 1) : Law (Pair m) where
  p x := L r x.1 x.2 / N m / N m
  pos x := div_nonneg (div_nonneg (posL _ _ hr) (Npos m).le) (Npos m).le
  norm := by
    rw [Fintype.sum_prod_type]
    have row (x : Cube m) : (∑ y, L r x y / N m / N m) = 1/N m := by
      have h := mass r x
      simp only [avg,div_eq_mul_inv] at h
      simp only [div_eq_mul_inv,mul_assoc,← sum_mul]
      rw [← mul_assoc,h]
    simp only [row,sum_const,nsmul_eq_mul,card_univ,size,mul_one_div,div_self (Npos m).ne']

theorem jointE (r : ℝ) (hr : |r| ≤ 1) (f : Pair m → ℝ) :
    E (joint m r hr) f = avg (fun x => avg fun y => f (x,y) * L r x y) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [joint,avg,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem leftE (r : ℝ) (hr : |r| ≤ 1) (f : Cube m → ℝ) :
    E (joint m r hr) (fun p => f p.1) = avg f := by
  rw [jointE]
  simp only [avg_mul,mass,mul_one]

theorem rightE (r : ℝ) (hr : |r| ≤ 1) (f : Cube m → ℝ) :
    E (joint m r hr) (fun p => f p.2) = avg f := by
  rw [jointE, ← leftE r hr f, jointE]
  unfold avg
  simp only [div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have h : L r x y = L r y x := by
    exact prod_congr rfl fun i _ => by rw [mul_comm (sign (x i))]
  rw [h]

end Cue

namespace Cue
variable {I R C : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype C]
variable {m D s : ℕ}

def first (w : I → Pair m) (i : I) := (w i).1
def other (w : I → Pair m) (i : I) := (w i).2

theorem randomCatalogue (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    (rows : R → I) (cols : C → I)
    (ri : Function.Injective rows) (ci : Function.Injective cols) (disj : ∀ i j, rows i ≠ cols j)
    (p₀ : R × C) (t η r u H δ : ℝ)
    (hn : 0 ≤ η) (hs : 0 < s) (hu : 0 ≤ u) (hr : u ≤ r) (h1 : r ≤ 1)
    (hh : 0 < H) (half : δ ≤ 1/2)
    (bad : (I → Pair m) → Bool)
    (hbad : E (iid I (joint m r (by rw [abs_of_nonneg (hu.trans hr)]; exact h1)))
      (fun w => if bad w then 1 else 0) ≤ δ)
    (good : ∀ w, bad w = false → History (cross a b first other w) t η s) :
    u^2 * (2*η - 2*δ - r^3) ≤
    2*r^2*(1/(s:ℝ) + H *((4*Fintype.card R + 2*((Fintype.card R:ℝ) + Fintype.card C - 1))
      / ((Fintype.card R:ℝ)* Fintype.card C)) + (1/H^2)*(1+3*u^2)^m) + r^2*u^3 := by
  classical
  have hρ : |r| ≤ 1 := by rw [abs_of_nonneg (hu.trans hr)]; exact h1
  let Q := joint m r hρ
  let f := fun (x y : Pair m) => heavy (K a b x.1 y.2) (1/(s:ℝ))
  have marg : E Q (fun x => E Q (f x)) = mu a b (1/s) := by
    have h (x : Pair m) : E Q (f x) = avg (fun y => heavy (K a b x.1 y) (1/s)) :=
      rightE r hρ (fun y => heavy (K a b x.1 y) (1/s))
    simp only [h]
    exact leftE r hρ (fun x => avg (fun y => heavy (K a b x y) (1/s)))
  let nbr (p : R × C) := ({p.1} ×ˢ (univ : Finset C)) ∪ ((univ : Finset R) ×ˢ {p.2})
  have rc : 1 ≤ Fintype.card R := by have : Nonempty R := ⟨p₀.1⟩; exact Fintype.card_pos
  have cc : 1 ≤ Fintype.card C := by have : Nonempty C := ⟨p₀.2⟩; exact Fintype.card_pos
  have deg (p : R × C) : ((nbr p).card : ℝ) ≤ (Fintype.card R:ℝ) + Fintype.card C - 1 := by
    let row : Finset (R × C) := {p.1} ×ˢ univ
    let col : Finset (R × C) := univ ×ˢ {p.2}
    have h := card_union_add_card_inter row col
    have one : 1 ≤ (row ∩ col).card := card_pos.mpr ⟨p,by simp [row,col]⟩
    have h₁ : row.card = Fintype.card C := by simp [row]
    have h₂ : col.card = Fintype.card R := by simp [col]
    change ((row ∪ col).card : ℝ) ≤ _
    rw [le_sub_iff_add_le]
    exact_mod_cast (show (row ∪ col).card + 1 ≤ Fintype.card R + Fintype.card C by omega)
  rw [← Nat.cast_mul,← Fintype.card_prod]
  refine capacity a b ha hb (iid I Q) first other rows cols ci disj (rows p₀.1)
    bad t η r u H _ δ hn hs hu hr h1 hh ?_ hbad half good ?_ ?_ nbr deg ?_ p₀
  · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ Fintype.card R + Fintype.card C by omega))
  · exact (takeOne Q (rows p₀.1) (fun x => K a b x.1 x.2)).trans (jointE r hρ _)
  · intro p
    exact (twice Q (cols p.2) (rows p.1) (disj _ _) f).trans marg
  · intro p l h
    have hfst : l.1 ≠ p.1 := fun e => h (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr e,mem_univ _⟩))
    have hsnd : l.2 ≠ p.2 := fun e => h (mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr e⟩))
    rw [← marg]
    exact apart Q (cols p.2) (rows p.1) (cols l.2) (rows l.1) f (disj _ _)
      (fun e => hsnd (ci e)) (disj _ _) (disj _ _).symm (fun e => hfst (ri e)) (disj _ _)
#print axioms randomCatalogue
end Cue

namespace Cue
variable {I : Type} [Fintype I] [DecidableEq I] {s d : ℕ}

theorem coherent (G : Gram I) {θ η c base : ℝ} (hn : 0 ≤ η) (hc : 0 ≤ c)
    (bound : (s:ℝ)*c + η < θ) (gap : θ + η + s*c < base)
    (diag : ∀ i b, base ≤ G i i b) (off : ∀ i j b, i ≠ j → |G j i b| ≤ c) :
    History G θ η s := by
  have control (i : I) (b : Bool) (J : Finset I) (hi : i ∉ J) (hs : J.card ≤ s) :
      (∑ k ∈ J, |G k i b|) ≤ s*c := by
    apply le_trans (sum_le_sum (s:=J) fun k hk => off i k b (fun e => hi (e.symm ▸ hk)))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hc
  apply sufficient G θ η s hn
  · exact fun i b J hi hs => by linarith [control i b J hi hs]
  · exact fun i b J hi hs => by linarith [control i b J hi hs.le,diag i b]

def innerBlock (x y : Fin d → ℝ) := ∑ i, x i * y i
def tensor (x u : Fin d → ℝ) (p : Fin d × Fin d) := x p.1 * u p.2

theorem factor (x y u v : Fin d → ℝ) :
    (∑ p, tensor x u p * tensor y v p) = innerBlock x y * innerBlock u v := by
  rw [Fintype.sum_prod_type]
  simp only [tensor,innerBlock,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def outerGram (a b : I → Bool → Fin d → ℝ) : Gram I :=
  fun j i w => ∑ p, tensor (a j false) (b j false) p * tensor (a i w) (b i w) p

theorem outerHistory (a b : I → Bool → Fin d → ℝ) {η c r : ℝ}
    (hn : 0 ≤ η) (hr : 0 ≤ r) (gap : 2*((s:ℝ)*c^2 + η) < r^2)
    (da : ∀ i w, r ≤ innerBlock (a i false) (a i w))
    (db : ∀ i w, r ≤ innerBlock (b i false) (b i w))
    (oa : ∀ i j w, i ≠ j → |innerBlock (a j false) (a i w)| ≤ c)
    (ob : ∀ i j w, i ≠ j → |innerBlock (b j false) (b i w)| ≤ c) :
    History (outerGram a b) (r^2/2) η s := by
  apply coherent _ hn (sq_nonneg c) (by linarith) (base:=r^2) (by linarith)
  · intro i w
    unfold outerGram
    rw [factor,sq]
    exact mul_le_mul (da i w) (db i w) hr (hr.trans (da i w))
  · intro i j w h
    unfold outerGram
    rw [factor,abs_mul,sq]
    exact mul_le_mul (oa i j w h) (ob i j w h) (abs_nonneg _) ((abs_nonneg _).trans (oa i j w h))

theorem tensorUnit (x y : Fin d → ℝ) (a : innerBlock x x = 1) (b : innerBlock y y = 1) :
    (∑ p, tensor x y p * tensor x y p) = 1 := by rw [factor,a,b,mul_one]

theorem offset (A B C u l : ℝ) (h0 : -u ≤ A)
    (hp : A + B*l + C*l^2 ≤ u) (hm : A - B*l + C*l^2 ≤ u) :
    C*l^2 ≤ 2*u ∧ (0 ≤ A → C*l^2 ≤ u) := by
  constructor
  · linarith
  · intro; linarith

#print axioms outerHistory
#print axioms tensorUnit
#print axioms offset
end Cue

namespace Cue
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]

theorem eprod (q : Law A) (f : A → ℝ) :
    E (iid I q) (fun w => ∏ i, f (w i)) = (E q f) ^ Fintype.card I := by
  unfold E
  simp only [iid, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : I => A) (fun _ x => q.p x * f x)]
  simp

theorem mgf (q : Law A) (f : A → ℝ) (h0 : E q f = 0) (h : ∀ x, |f x| ≤ 2)
    (t : ℝ) (ht : 0 ≤ t) (ho : t ≤ 1/2) :
    E q (fun x => Real.exp (t*f x)) ≤ Real.exp (4*t^2) := by
  have g (x : A) : Real.exp (t*f x) ≤ 1 + t * f x + 4*t^2 := by
    have hk : |t*f x| ≤ 2*t := by
      rw [abs_mul,abs_of_nonneg ht,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (h x) ht
    have p := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (show |t*f x| ≤ 1 by linarith))).2
    have hh := pow_le_pow_left₀ (abs_nonneg _) hk 2
    rw [sq_abs] at hh
    linarith
  apply le_trans (emono q g)
  rw [eadd,eadd,econ,escale,h0,econ]
  linarith [Real.add_one_le_exp (4*t^2)]

theorem tail (q : Law A) (f : A → ℝ) (h0 : E q f = 0) (h : ∀ x, |f x| ≤ 2)
    (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 2) :
    E (iid I q) (fun w => if Fintype.card I * r ≤ ∑ i, f (w i) then 1 else 0) ≤
    Real.exp (-(Fintype.card I:ℝ) * r^2 / 16) := by
  let t := r/8
  let n : ℝ := Fintype.card I
  have ht : 0 ≤ t := by unfold t; positivity
  have small : t ≤ 1/2 := by unfold t; linarith
  have p (w : I → A) : (if n*r ≤ ∑ i, f (w i) then (1:ℝ) else 0) ≤
      Real.exp (-(n*r*t)) * ∏ i, Real.exp (t*f (w i)) := by
    rw [← Real.exp_sum,← mul_sum,← Real.exp_add]
    split
    next hh =>
      rw [Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left hh ht]
    next => exact (Real.exp_pos _).le
  apply le_trans (emono (iid I q) p)
  rw [escale,eprod (I:=I) q (fun x => Real.exp (t*f x))]
  have g := mgf q f h0 h t ht small
  have non : 0 ≤ E q (fun x => Real.exp (t*f x)) :=
    sum_nonneg fun x _ => mul_nonneg (q.pos x) (Real.exp_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ non g (Fintype.card I))
    (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add]
  unfold n t
  exact le_of_eq (by congr 1; ring)

#print axioms tail
end Cue

namespace Cue
variable {Ω : Type} [Fintype Ω]

-- Fourth-moment comparison for one retained column. The Bonami bound is
-- an input here. The conclusion bounds the high moment by the cutoff.
theorem fourth (q : Law Ω) (v : Ω → ℝ) (c A : ℝ) (p : ℕ)
    (ha : 0 < A) (_hc : 0 ≤ c)
    (hyper : E q (fun x => (v x ^ p)^4) ≤ A * (E q (fun x => (v x ^ p)^2))^2)
    (rare : 4*A * E q (fun x => if c < |v x| then 1 else 0) ≤ 1) :
    E q (fun x => (v x ^ p)^2) ≤ 2 * (c ^ p)^2 := by
  let M := E q (fun x => (v x ^ p)^2)
  let B (x : Ω) : ℝ := if c < |v x| then 1 else 0
  have nn : 0 ≤ M := sum_nonneg fun x _ => mul_nonneg (q.pos x) (sq_nonneg _)
  by_cases h0 : M = 0
  · change M ≤ _
    rw [h0]; positivity
  have pos : 0 < M := lt_of_le_of_ne nn (Ne.symm h0)
  have h (x : Ω) : 4*A*M * (v x ^ p)^2 ≤
      4*A*M * (c^p)^2 + (v x ^ p)^4 + (2*A*M)^2 * B x := by
    unfold B
    split
    next =>
      rw [mul_one]
      linarith [sq_nonneg ((v x ^ p)^2 - 2*A*M),
        show 0 ≤ 4*A*M*(c^p)^2 by positivity]
    next h =>
      have e : (v x^p)^2 ≤ (c^p)^2 := by
        rw [← sq_abs,abs_pow]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) _) _
      linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 4*A*M by positivity),
        show 0 ≤ (v x ^ p)^4 by positivity]
  have hh := emono q h
  rw [escale,eadd,eadd,econ,escale] at hh
  change 4*A*M*M ≤ 4*A*M*(c^p)^2 + E q (fun x => (v x ^ p)^4) +
    (2*A*M)^2 * E q B at hh
  change E q (fun x => (v x ^ p)^4) ≤ A*M^2 at hyper
  change 4*A*E q B ≤ 1 at rare
  change M ≤ _
  apply le_of_mul_le_mul_left _ (mul_pos ha pos)
  linarith [mul_le_mul_of_nonneg_left rare (show 0 ≤ A*M^2 by positivity)]
#print axioms fourth
end Cue

namespace Cue
variable {m D : ℕ}

theorem asymmetricDrift (a b : Feature m D) (ha : Ball a) (hb : Ball b)
    {u r v : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) (hr : r ≤ 1) (hv : 0 ≤ v)
    (eq : u + v*r = 2*v) :
    P a b u - P a b 0 ≤ v + v * (P a b 1 - P a b r) := by
  apply sub_le_iff_le_add.mp
  simp only [spectral,← sum_sub_distrib,mul_sum]
  apply le_trans _ (show v * (∑ S, |coeff a b S|) ≤ v from
    mul_le_of_le_one_right hv (budget a b ha hb))
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases h : S.card = 0
  · simpa [h] using mul_nonneg hv (abs_nonneg (coeff a b S))
  have rp := hu.trans hur
  have re : r^S.card ≤ r := by
    simpa using pow_le_pow_of_le_one rp hr (show 1 ≤ S.card by omega)
  have ue : u^S.card ≤ u := by
    simpa using pow_le_pow_of_le_one hu (hur.trans hr) (show 1 ≤ S.card by omega)
  have d : |u^S.card - v * (1-r^S.card)| ≤ v := by
    rw [abs_le]
    constructor
    · linarith [pow_nonneg hu S.card,mul_nonneg hv (pow_nonneg rp S.card)]
    · linarith [mul_le_mul_of_nonneg_left re hv]
  rw [zero_pow h,one_pow]
  have f := mul_le_mul_of_nonneg_left d (abs_nonneg (coeff a b S))
  rw [← abs_mul] at f
  linarith [(abs_le.mp f).2]

theorem symmetricDrift (a : Feature m D) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    (1-r)*(P a a 1 - P a a 0) ≤ P a a 1 - P a a r := by
  simp only [spectral,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases h : S.card = 0
  · simp [h]
  have p : r^S.card ≤ r := by
    simpa using pow_le_pow_of_le_one hr hu (show 1 ≤ S.card by omega)
  have nn : 0 ≤ coeff a a S := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [zero_pow h,one_pow]
  linarith [mul_le_mul_of_nonneg_left p nn]
#print axioms asymmetricDrift
#print axioms symmetricDrift
end Cue
