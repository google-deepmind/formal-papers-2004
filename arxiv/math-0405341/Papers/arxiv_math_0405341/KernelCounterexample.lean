module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Panchenko, "A note on Talagrand's
   concentration inequality for empirical processes", arXiv:math/0405341,
   https://arxiv.org/abs/math/0405341. Original paper copyright (c) 2004 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_math_0405341.KernelRow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Counterexample and Explicit Witness for Talagrand's Kernel Inequality

This module formalizes Panchenko's two-atom counterexample showing that the kernel inequality fails
for `0 < L ≤ 1.07` (showing near-optimality of `L = 1.12`), together with an explicit non-vacuity
witness on `Fin 2` at `L = 1.12`.

## Main declarations

- `not_kernel_inequality_of_le`: counterexample on `Fin 2` refuting the kernel inequality for
  `0 < L ≤ 1.07`.
- `kernel_inequality_witness_finTwo`: explicit feasible weights on `Fin 2` satisfying the kernel
  inequality at `L = 1.12`.

## Source correspondence

- Failure of Lemma 1 for $L \le 1.07$ ($m = 2$): Section 1, Remark (`tal.tex`, lines 202–205).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_math_0405341

/-- Counterexample on `Fin 2` refuting the kernel inequality for every `0 < L ≤ 1.07`. -/
theorem not_kernel_inequality_of_le {L : ℝ} (hL0 : 0 < L) (hL : L ≤ 1.07) :
    ∃ (p g : Fin 2 → ℝ), (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ Antitone g ∧ (∀ i, 0 < g i) ∧
      ¬ ∃ k : Fin 2 → Fin 2 → ℝ,
        (∀ i j, j < i → 0 ≤ k i j) ∧
        (∀ i, ∑ j ∈ Finset.Iio i, k i j * p j ≤ 1) ∧
        ∑ i, (p i / g i) * Real.exp
          (∑ j ∈ Finset.Iio i, (Real.log (g i / g j) * k i j + psi (k i j) / L) * p j) ≤
          1 / ∑ i, p i * g i := by
  let p0 : ℝ := 1 / 1000
  let p1 : ℝ := 999 / 1000
  let p : Fin 2 → ℝ := ![p0, p1]
  let g : Fin 2 → ℝ := ![1, Real.exp (-1 / L)]
  have hp_pos : ∀ i, 0 < p i := fun i => by fin_cases i <;> norm_num [p, p0, p1]
  have hp_sum : ∑ i, p i = 1 := by rw [Fin.sum_univ_two]; simp [p, p0, p1]; norm_num
  have hg_anti : Antitone g := fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · simp only [g]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hL0.le)
    · exfalso; exact absurd hab (by decide)
    · exact le_rfl
  have hg_pos : ∀ i, 0 < g i := fun i => by fin_cases i <;> simp [g, Real.exp_pos]
  refine ⟨p, g, hp_pos, hp_sum, hg_anti, hg_pos, ?_⟩
  rintro ⟨k, _, _, h_ineq⟩
  let t : ℝ := 1 / L
  have ht_ge : (100 / 107 : ℝ) ≤ t := by
    rw [show (100 : ℝ) / 107 = 1 / 1.07 by norm_num]; exact one_div_le_one_div_of_le hL0 hL
  let t0 : ℝ := 100 / 107
  let f : ℝ → ℝ := fun s => (p0 + p1 * Real.exp (p1 * s)) * (p0 + p1 * Real.exp (-s))
  have hf_deriv : ∀ s, HasDerivAt f
      (p0 * p1 * (-Real.exp (-s) + p1 * Real.exp (p1 * s) - p1 * Real.exp (-p0 * s))) s := by
    intro s
    have hA : HasDerivAt (fun u => p0 + p1 * Real.exp (p1 * u)) (p1 * p1 * Real.exp (p1 * s)) s :=
      ((((hasDerivAt_id' s).const_mul p1).exp.const_mul p1).const_add p0).congr_deriv (by ring)
    have hB : HasDerivAt (fun u => p0 + p1 * Real.exp (-u)) (-p1 * Real.exp (-s)) s :=
      (((hasDerivAt_id' s).fun_neg.exp.const_mul p1).const_add p0).congr_deriv (by ring)
    refine (hA.mul hB).congr_deriv ?_
    have hp01 : p1 - 1 = -p0 := by norm_num [p0, p1]
    have hexp_mul : Real.exp (p1 * s) * Real.exp (-s) = Real.exp (-p0 * s) := by
      rw [← Real.exp_add]; congr 1; linarith [show (p1 - 1) * s = -p0 * s by rw [hp01]]
    calc p1 * p1 * Real.exp (p1 * s) * (p0 + p1 * Real.exp (-s)) +
          (p0 + p1 * Real.exp (p1 * s)) * (-p1 * Real.exp (-s))
        = p0 * p1 * (-Real.exp (-s) + p1 * Real.exp (p1 * s)) +
            p1 * p1 * (p1 - 1) * (Real.exp (p1 * s) * Real.exp (-s)) := by ring
      _ = p0 * p1 * (-Real.exp (-s) + p1 * Real.exp (p1 * s) - p1 * Real.exp (-p0 * s)) := by
          rw [hexp_mul, hp01]; ring
  have hf_mono : MonotoneOn f (Set.Ici t0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t0)
      (fun s _ => (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hf_deriv s).hasDerivWithinAt) fun s hs => by
        rw [interior_Ici, Set.mem_Ioi] at hs
        have hs_pos : 0 ≤ s := by linarith [show (0 : ℝ) < t0 by norm_num [t0]]
        have hexp_neg1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_neg2 : Real.exp (-p0 * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num [p0]) hs_pos)
        have hexp_pos : 1 + p1 * s + (p1 * s) ^ 2 / 2 ≤ Real.exp (p1 * s) := by
          have h := Real.sum_le_exp_of_nonneg (x := p1 * s) (mul_nonneg (by norm_num [p1]) hs_pos) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at h
          linarith
        have hpoly : 0 ≤ -1 + p1 * (1 + p1 * s + (p1 * s) ^ 2 / 2) - p1 := by
          have hs0 : t0 ≤ s := hs.le
          have hsq : t0 ^ 2 ≤ s ^ 2 := by nlinarith [show (0 : ℝ) ≤ t0 by norm_num [t0]]
          dsimp [p1, t0] at *; nlinarith
        have hp1_exp := mul_le_mul_of_nonneg_left hexp_pos (by norm_num [p1] : 0 ≤ p1)
        have hp1_neg : p1 * Real.exp (-p0 * s) ≤ p1 := by
          simpa using mul_le_mul_of_nonneg_left hexp_neg2 (by norm_num [p1] : 0 ≤ p1)
        have hcore : 0 ≤ -Real.exp (-s) + p1 * Real.exp (p1 * s) - p1 * Real.exp (-p0 * s) :=
          le_trans hpoly (sub_le_sub (add_le_add (neg_le_neg hexp_neg1) hp1_exp) hp1_neg)
        exact mul_nonneg (by norm_num [p0, p1]) hcore
  have hf_t0 : 1 < f t0 := by
    have hb1 := Real.exp_bound (x := (999 / 1070 : ℝ)) (by norm_num) (n := 12) (by norm_num)
    have hb2 := Real.exp_bound (x := (-100 / 107 : ℝ)) (by norm_num) (n := 12) (by norm_num)
    have hexp1 : (2543762 : ℝ) / 1000000 < Real.exp (p1 * t0) := by
      have hlow : (2543762 : ℝ) / 1000000 <
          (∑ m ∈ Finset.range 12, (999 / 1070 : ℝ) ^ m / m.factorial) -
            |(999 / 1070 : ℝ)| ^ 12 * ((12 : ℕ).succ / ((Nat.factorial 12 : ℝ) * 12)) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have h1 := (abs_sub_le_iff.1 hb1).2
      rw [show p1 * t0 = 999 / 1070 by norm_num [p1, t0]]; linarith
    have hexp2 : (3927505 : ℝ) / 10000000 < Real.exp (-t0) := by
      have hlow : (3927505 : ℝ) / 10000000 <
          (∑ m ∈ Finset.range 12, (-100 / 107 : ℝ) ^ m / m.factorial) -
            |(-100 / 107 : ℝ)| ^ 12 * ((12 : ℕ).succ / ((Nat.factorial 12 : ℝ) * 12)) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have h2 := (abs_sub_le_iff.1 hb2).2
      rw [show -t0 = -100 / 107 by norm_num [t0]]; linarith
    have hA : p0 + p1 * ((2543762 : ℝ) / 1000000) < p0 + p1 * Real.exp (p1 * t0) :=
      add_lt_add_of_le_of_lt le_rfl
        (mul_lt_mul_of_pos_left hexp1 (by norm_num [p1] : 0 < p1))
    have hB : p0 + p1 * ((3927505 : ℝ) / 10000000) < p0 + p1 * Real.exp (-t0) :=
      add_lt_add_of_le_of_lt le_rfl
        (mul_lt_mul_of_pos_left hexp2 (by norm_num [p1] : 0 < p1))
    have hprod : (p0 + p1 * ((2543762 : ℝ) / 1000000)) *
        (p0 + p1 * ((3927505 : ℝ) / 10000000)) < f t0 :=
      mul_lt_mul hA hB.le (by norm_num [p0, p1]) (by dsimp [p0, p1]; positivity)
    norm_num [p0, p1] at hprod; linarith
  have hf_gt : 1 < f t := hf_t0.trans_le (hf_mono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr ht_ge) ht_ge)
  have h_lhs_ge : p0 + p1 * Real.exp (p1 * t) ≤ ∑ i, (p i / g i) * Real.exp
      (∑ j ∈ Finset.Iio i, (Real.log (g i / g j) * k i j + psi (k i j) / L) * p j) := by
    rw [Fin.sum_univ_two]
    have h0 : Finset.Iio (0 : Fin 2) = ∅ := Finset.Iio_bot
    have h1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
    have hterm0 : (p 0 / g 0) * Real.exp (∑ j ∈ Finset.Iio 0,
        (Real.log (g 0 / g j) * k 0 j + psi (k 0 j) / L) * p j) = p0 := by
      rw [h0, Finset.sum_empty, Real.exp_zero]; simp [p, g]
    have hterm1 : p1 * Real.exp (p1 * t) ≤ (p 1 / g 1) * Real.exp (∑ j ∈ Finset.Iio 1,
        (Real.log (g 1 / g j) * k 1 j + psi (k 1 j) / L) * p j) := by
      rw [h1, Finset.sum_singleton]
      have hp01 : 1 - p0 = p1 := by norm_num [p0, p1]
      have hdiv : p 1 / g 1 = p1 * Real.exp t := by
        calc p 1 / g 1 = p1 * (Real.exp (-1 / L))⁻¹ := by simp [p, g, div_eq_mul_inv]
          _ = p1 * Real.exp (1 / L) := by rw [← Real.exp_neg, neg_div, neg_neg]
          _ = p1 * Real.exp t := rfl
      have hlog : Real.log (g 1 / g 0) = -t := by
        dsimp [g, t]; rw [div_one, Real.log_exp, neg_div]
      have hexp_ge : -p0 * t ≤ (Real.log (g 1 / g 0) * k 1 0 + psi (k 1 0) / L) * p 0 := by
        rw [hlog, show p 0 = p0 by simp [p]]
        have hpsi : -(1 / L) ≤ psi (k 1 0) / L - k 1 0 / L := by
          rw [← neg_div, ← sub_div]
          exact div_le_div_of_nonneg_right (psi_sub_self_ge_neg_one (k 1 0)) hL0.le
        have hmul : -t ≤ -t * k 1 0 + psi (k 1 0) / L := by
          dsimp [t]; rw [show -(1 / L) * k 1 0 = -(k 1 0 / L) by ring]; linarith
        calc -p0 * t = (-t) * p0 := by ring
          _ ≤ (-t * k 1 0 + psi (k 1 0) / L) * p0 :=
            mul_le_mul_of_nonneg_right hmul (by norm_num [p0])
      rw [hdiv, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num [p1])
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hid : t + -p0 * t = p1 * t := by rw [← hp01]; ring
      linarith
    rw [hterm0]; linarith
  have hden_eq : ∑ i, p i * g i = p0 + p1 * Real.exp (-t) := by
    rw [Fin.sum_univ_two]
    simp only [p, g, t, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, neg_div]
  have hf_le : f t ≤ 1 := by
    have hle := h_lhs_ge.trans h_ineq; rw [hden_eq] at hle
    exact (le_div_iff₀ (by positivity : 0 < p0 + p1 * Real.exp (-t))).mp hle
  dsimp [f] at hf_gt hf_le; linarith

/-- Explicit two-point witness for the kernel inequality at `L = 1.12`. -/
theorem kernel_inequality_witness_finTwo :
    ∃ k : Fin 2 → Fin 2 → ℝ,
      (∀ i j, j < i → 0 ≤ k i j) ∧
      (∀ i, ∑ j ∈ Finset.Iio i, k i j * (![1 / 3, 2 / 3] : Fin 2 → ℝ) j ≤ 1) ∧
      ∑ i, ((![1 / 3, 2 / 3] : Fin 2 → ℝ) i / (![2, 1] : Fin 2 → ℝ) i) * Real.exp
        (∑ j ∈ Finset.Iio i,
          (Real.log ((![2, 1] : Fin 2 → ℝ) i / (![2, 1] : Fin 2 → ℝ) j) * k i j +
            psi (k i j) / (1.12 : ℝ)) * (![1 / 3, 2 / 3] : Fin 2 → ℝ) j) ≤
        1 / ∑ i, (![1 / 3, 2 / 3] : Fin 2 → ℝ) i * (![2, 1] : Fin 2 → ℝ) i := by
  let k : Fin 2 → Fin 2 → ℝ := fun i j => if i = 1 ∧ j = 0 then 3 / 2 else 0
  refine ⟨k, fun i j _ => ?_, fun i => ?_, ?_⟩
  · dsimp [k]; split_ifs <;> norm_num
  · fin_cases i
    · dsimp; rw [show Finset.Iio (0 : Fin 2) = ∅ from Finset.Iio_bot, Finset.sum_empty]; norm_num
    · dsimp
      have h1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
      rw [h1, Finset.sum_singleton]; simp [k]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : Finset.Iio (0 : Fin 2) = ∅ := Finset.Iio_bot
    have h1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
    rw [h0, h1, Finset.sum_empty, Finset.sum_singleton, Real.exp_zero]
    have hpsi : psi (3 / 2) = 9 / 16 := by rw [psi_of_le_two (by norm_num)]; norm_num
    have hlog2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hexp_split : Real.exp ((-Real.log 2 * (3 / 2) + (9 / 16) / 1.12) * (1 / 3)) =
        Real.exp (-(1 / 2) * Real.log 2) * Real.exp (75 / 448) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp (-(1 / 2) * Real.log 2) ≤ 73 / 100 := by
      have hlog_bd : -(1 / 2 : ℝ) * Real.log 2 ≤ -3465 / 10000 := by linarith [Real.log_two_gt_d9]
      have hb := Real.exp_bound (x := (-3465 / 10000 : ℝ)) (by norm_num) (n := 3) (by norm_num)
      have hup : (∑ m ∈ Finset.range 3, (-3465 / 10000 : ℝ) ^ m / m.factorial) +
          |(-3465 / 10000 : ℝ)| ^ 3 * ((3 : ℕ).succ / ((Nat.factorial 3 : ℝ) * 3)) ≤
          73 / 100 := by norm_num [Finset.sum_range_succ, Nat.factorial]
      exact (Real.exp_le_exp.mpr hlog_bd).trans (by linarith [(abs_sub_le_iff.1 hb).1])
    have hexp_pos : Real.exp (75 / 448 : ℝ) ≤ 119 / 100 := by
      have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 75 / 448)
        (by norm_num : (75 : ℝ) / 448 ≤ 1) (n := 3) (by norm_num)
      have hup : (∑ m ∈ Finset.range 3, (75 / 448 : ℝ) ^ m / m.factorial) +
          (75 / 448 : ℝ) ^ 3 * (3 + 1) / ((Nat.factorial 3 : ℝ) * 3) ≤ 119 / 100 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact hb.trans hup
    have hprod : Real.exp (-(1 / 2) * Real.log 2) * Real.exp (75 / 448) ≤
        (73 / 100) * (119 / 100) :=
      mul_le_mul hexp_neg hexp_pos (Real.exp_pos _).le (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, k, ↓reduceIte, and_self]
    rw [hpsi, hlog2, hexp_split]
    linarith

end Papers.arxiv_math_0405341
