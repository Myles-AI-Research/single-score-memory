/- Append to Memory.lean in the same Lean input stream. No numerical search in Lean. -/
namespace Cue
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

-- The shifted kernel: pass from the simultaneous event to all legal histories.
theorem shifted159 (G : Gram I)
    (diag : ∀ i b, (12012973138 : ℝ) / 19328992712 ≤ G i i b)
    (blank : ∀ i b (J : Finset I), i ∉ J → J.card ≤ 159 →
        (∑ k ∈ J, |G k i b|) ≤ (594099574 : ℝ) / 19328992712)
    (live : ∀ i b (J : Finset I), i ∉ J → J.card < 159 →
        (∑ k ∈ J, |G k i b|) ≤ (590888508 : ℝ) / 19328992712) :
    History G (3108/10000) (7/25) 159 := by
  apply sufficient G _ _ _ (by norm_num)
  · intro i b J hj h
    linarith [blank i b J hj h]
  · intro i b J hj h
    linarith [live i b J hj h,diag i b]

-- The plain kernel: any threshold fails on the specified obstruction.
theorem plain151 (G : Gram I) {s : ℕ} (hs : 151 ≤ s)
    (i : I) (J : Finset I) (hj : i ∉ J) (hc : J.card = 150)
    (diag : G i i true ≤ (12072515625 : ℝ) / 19327394529)
    (scores : ∀ k ∈ J, (4173849 : ℝ) / 19327394529 ≤ |G k i true|) :
    ∀ t, ¬ History G t (7/25) s := by
  intro t h
  have small : J.card < s := by omega
  have he := emptyBound G t _ s (by norm_num) h i true J hj small.le
  have hl := liveBound G t _ s (by norm_num) h i true J hj small
  have hg := sum_le_sum scores
  rw [sum_const,hc,nsmul_eq_mul] at hg
  norm_num at hg
  linarith

-- The rank budgets telescope. The estimate allows both readings of each row.
theorem rankBudget (n : ℝ) (hn : 0 < n) (s : ℕ) :
    (1:ℝ)/200 + 2*n*(∑ j ∈ range s,
      1/(400*n*((j:ℝ)+1)*(j+2))) ≤ 1/100 := by
  have tel (k : ℕ) : (∑ j ∈ range k, 1/(400*n*((j:ℝ)+1)*(j+2))) =
      (1-1/((k:ℝ)+1))/(400*n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      rw [show (k:ℝ)+1+1 = k+2 by ring]
      field_simp
      ring
  rw [tel]
  have e : 2*n*((1-1/((s:ℝ)+1))/(400*n)) = (1-1/((s:ℝ)+1))/200 := by
    field_simp
    ring
  rw [e]
  linarith [show 0 ≤ 1/((s:ℝ)+1) by positivity]

theorem lowerTail (u j : ℝ) (hu : 0 < u) (hj : 0 ≤ j)
    (h : j + 12 + Real.sqrt (12*j+144) ≤ u) :
    6 ≤ (u-j)^2 / (2*u) := by
  rw [le_div_iff₀ (by positivity)]
  have z : Real.sqrt (12*j+144) ≤ u-j-12 := by linarith
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) z 2
  rw [Real.sq_sqrt (by positivity)] at q
  linarith [Real.sqrt_nonneg (12*j+144)]

#print axioms shifted159
#print axioms plain151
#print axioms rankBudget
#print axioms lowerTail
end Cue
