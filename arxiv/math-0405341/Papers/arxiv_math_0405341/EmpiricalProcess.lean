module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Panchenko, "A note on Talagrand's
   concentration inequality for empirical processes", arXiv:math/0405341v2,
   https://arxiv.org/abs/math/0405341v2. Original paper copyright (c) 2004 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Papers.arxiv_math_0405341.KernelRow
import Papers.arxiv_math_0405341.ProductKernelConcentration

/-!
# Talagrand's Concentration Inequality for Empirical Processes

This module formalizes Section 2 of Panchenko's paper (`arXiv:math/0405341v2`), proving Talagrand's
exponential concentration inequality around a median for the supremum of a countable empirical
process of `[0, 1]`-valued measurable functions with constant $L \ge 1.12$ (and specifically
$L = 1.12$) controlled by the uniform second moment $\sigma = \sqrt{n \sup_f \int f^2\,d\mu}$.

## Main declarations

- `empiricalSup`: the centered empirical supremum
  $Z(x) = \sup_{j \in \iota} \sum_{i < n} (\int f_j\,d\mu - f_j(x_i))$.
- `uniformSecondMoment`: the uniform second-moment parameter
  $\sigma = \sqrt{n \sup_{j \in \iota} \int f_j^2\,d\mu}$.
- `measurable_empiricalSup`: measurability of `empiricalSup` for countable families.
- `empiricalSup_median_tail_bounds` and `empiricalSup_median_tail_bounds_one_point_one_two`:
  two-sided median tail bounds for $L \ge 1.12$ and $L = 1.12$.
- `empiricalProcess_witness_bool_two`: explicit non-vacuity witness on `Fin 2 → Bool` with
  $\sigma = 1$ and median $M = 1 / 2$.

## Source correspondence

- Definitions of $Z(x)$ and $\sigma$: Section 2, eq. (2.1) (`main.tex`).
- Theorem 2 (two-sided median concentration for countable classes): Section 2, Theorem 2
  (`main.tex`).
-/

public section

namespace Papers.arxiv_math_0405341

open MeasureTheory
open scoped BigOperators ENNReal

section Definitions

/-- The centered empirical supremum
$Z(x) = \sup_{j \in \iota} \sum_{i < n} (\int f_j\,d\mu - f_j(x_i))$. -/
@[expose] noncomputable def empiricalSup {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (f : ι → Ω → ℝ) (x : Fin n → Ω) : ℝ :=
  ⨆ j : ι, ∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (x i))

/-- Definitional unfolding of `empiricalSup`. -/
lemma empiricalSup_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (f : ι → Ω → ℝ) (x : Fin n → Ω) :
    empiricalSup μ f x = ⨆ j : ι, ∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (x i)) := rfl

/-- When the index family `ι` is empty, `empiricalSup` vanishes identically. -/
@[simp] lemma empiricalSup_eq_zero_of_isEmpty {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (f : ι → Ω → ℝ) [IsEmpty ι] (x : Fin n → Ω) :
    empiricalSup μ f x = 0 := by
  simp [empiricalSup_def]

/-- The uniform second-moment parameter
$\sigma = \sqrt{n \sup_{j \in \iota} \int f_j^2\,d\mu}$. -/
@[expose] noncomputable def uniformSecondMoment {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (f : ι → Ω → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) * ⨆ j : ι, ∫ ω, (f j ω) ^ 2 ∂μ)

/-- Definitional unfolding of `uniformSecondMoment`. -/
lemma uniformSecondMoment_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (f : ι → Ω → ℝ) :
    uniformSecondMoment μ n f = Real.sqrt ((n : ℝ) * ⨆ j : ι, ∫ ω, (f j ω) ^ 2 ∂μ) := rfl

/-- Nonnegativity of `uniformSecondMoment`. -/
lemma uniformSecondMoment_nonneg {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (f : ι → Ω → ℝ) : 0 ≤ uniformSecondMoment μ n f :=
  Real.sqrt_nonneg _

/-- Squared value of `uniformSecondMoment`. -/
lemma uniformSecondMoment_sq {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (f : ι → Ω → ℝ) :
    uniformSecondMoment μ n f ^ 2 = (n : ℝ) * ⨆ j : ι, ∫ ω, (f j ω) ^ 2 ∂μ := by
  rw [uniformSecondMoment_def, Real.sq_sqrt]
  exact mul_nonneg (Nat.cast_nonneg n)
    (Real.iSup_nonneg fun j ↦ integral_nonneg fun ω ↦ sq_nonneg _)

/-- When the index family `ι` is empty, `uniformSecondMoment` vanishes. -/
@[simp] lemma uniformSecondMoment_eq_zero_of_isEmpty {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n : ℕ) (f : ι → Ω → ℝ) [IsEmpty ι] :
    uniformSecondMoment μ n f = 0 := by
  simp [uniformSecondMoment_def]

/-- Measurability of `empiricalSup μ f` when `ι` is countable and each `f j` is measurable. -/
lemma measurable_empiricalSup {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) {n : ℕ} {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j)) :
    Measurable (empiricalSup μ f : (Fin n → Ω) → ℝ) := by
  rw [show (empiricalSup μ f : (Fin n → Ω) → ℝ) =
      fun x ↦ ⨆ j : ι, ∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (x i)) from rfl]
  exact Measurable.iSup fun j ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.sub ((hf_meas j).comp (measurable_pi_apply i))

end Definitions

section Helpers

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) : Integrable g μ :=
  Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (hg_mem ω).1]
    exact (hg_mem ω).2)

private lemma integrable_sq_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
  Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ g ω := (hg_mem ω).1
    have h1 : g ω ≤ 1 := (hg_mem ω).2
    nlinarith)

private lemma integral_sq_le_one_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) : ∫ ω, (g ω) ^ 2 ∂μ ≤ 1 := by
  have hint : Integrable (fun ω ↦ (g ω) ^ 2) μ := integrable_sq_of_mem_Icc μ hg_meas hg_mem
  calc ∫ ω, (g ω) ^ 2 ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const 1) fun ω ↦ by
          have h0 : 0 ≤ g ω := (hg_mem ω).1
          have h1 : g ω ≤ 1 := (hg_mem ω).2
          nlinarith
    _ = 1 := by simp

private lemma empiricalSum_le_nat_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Ω) :
    ∑ i : Fin n, ((∫ ω, g ω ∂μ) - g (x i)) ≤ (n : ℝ) := by
  have hint : Integrable g μ := integrable_of_mem_Icc μ hg_meas hg_mem
  have hint_le : ∫ ω, g ω ∂μ ≤ 1 := by
    calc ∫ ω, g ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun ω ↦ (hg_mem ω).2
      _ = 1 := by simp
  calc ∑ i : Fin n, ((∫ ω, g ω ∂μ) - g (x i))
      ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by linarith [(hg_mem (x i)).1]
    _ = (n : ℝ) := by simp

private lemma bddAbove_empiricalSum_range {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Ω) :
    BddAbove (Set.range fun j : ι ↦ ∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (x i))) :=
  ⟨n, by rintro _ ⟨j, rfl⟩; exact empiricalSum_le_nat_of_mem_Icc μ (hf_meas j) (hf_mem j) x⟩

private lemma bddAbove_integral_sq_range {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove (Set.range fun j : ι ↦ ∫ ω, (f j ω) ^ 2 ∂μ) :=
  ⟨1, by rintro _ ⟨j, rfl⟩; exact integral_sq_le_one_of_mem_Icc μ (hf_meas j) (hf_mem j)⟩

private lemma sq_div_delta_add_delta_mul_le {σ L u : ℝ} (hσ : 0 ≤ σ) (hL : 0 < L) (hu : 0 < u) :
    σ ^ 2 / max 1 (σ / Real.sqrt (L * u)) + max 1 (σ / Real.sqrt (L * u)) * (L * u) ≤
      2 * max (L * u) (σ * Real.sqrt (L * u)) := by
  let s : ℝ := Real.sqrt (L * u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hL hu)
  have hs_sq : s ^ 2 = L * u := Real.sq_sqrt (mul_pos hL hu).le
  by_cases h : σ / s ≤ 1
  · have hmax : max 1 (σ / s) = 1 := max_eq_left h
    have hσs : σ ≤ s := (div_le_one hs_pos).mp h
    have hσ2 : σ ^ 2 ≤ L * u := by rw [← hs_sq]; nlinarith
    calc σ ^ 2 / max 1 (σ / s) + max 1 (σ / s) * (L * u)
        = σ ^ 2 + L * u := by rw [hmax]; simp
      _ ≤ 2 * (L * u) := by linarith
      _ ≤ 2 * max (L * u) (σ * s) := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · have hlt : 1 < σ / s := lt_of_not_ge h
    have hmax : max 1 (σ / s) = σ / s := max_eq_right hlt.le
    have hσ_pos : 0 < σ := by nlinarith [div_mul_cancel₀ σ hs_pos.ne']
    have hcalc : σ ^ 2 / (σ / s) + (σ / s) * (L * u) = 2 * (σ * s) := by
      rw [← hs_sq]; field_simp [hs_pos.ne', hσ_pos.ne']; ring
    rw [hmax, hcalc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

private lemma max_mul_sqrt_strictMono {L σ u' u : ℝ} (hL : 0 < L) (hu' : 0 < u')
    (hu : u' < u) :
    2 * max (L * u') (σ * Real.sqrt (L * u')) < 2 * max (L * u) (σ * Real.sqrt (L * u)) := by
  have h1 : L * u' < L * u := mul_lt_mul_of_pos_left hu hL
  have hsq : Real.sqrt (L * u') < Real.sqrt (L * u) :=
    Real.sqrt_lt_sqrt (mul_pos hL hu').le h1
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  rcases le_or_gt (σ * Real.sqrt (L * u')) (L * u') with hle | hlt
  · rw [max_eq_left hle]; exact h1.trans_le (le_max_left _ _)
  · rw [max_eq_right hlt.le]
    have hσ_pos : 0 < σ := by nlinarith [mul_pos hL hu', Real.sqrt_nonneg (L * u')]
    exact (mul_lt_mul_of_pos_left hsq hσ_pos).trans_le (le_max_right _ _)

private lemma le_exp_neg_of_forall_lt {A u : ℝ} (hu : 0 < u)
    (happrox : ∀ u' : ℝ, 0 < u' → u' < u → A ≤ Real.exp (-u')) :
    A ≤ Real.exp (-u) := by
  let u_seq : ℕ → ℝ := fun k ↦ u * (1 - 1 / ((k : ℝ) + 2))
  have hbound_k : ∀ k : ℕ, A ≤ Real.exp (-u_seq k) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_div : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr hk_pos
    have hk_lt1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk_pos).mpr (by linarith)
    exact happrox (u_seq k) (mul_pos hu (sub_pos.mpr hk_lt1)) (by dsimp [u_seq]; nlinarith)
  have htend_u : Filter.Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  have htend_exp : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-u_seq k))
      Filter.atTop (nhds (Real.exp (-u))) := by
    have htend_neg : Filter.Tendsto (fun k : ℕ ↦ -u_seq k) Filter.atTop (nhds (-u)) := by
      simpa [u_seq] using (tendsto_const_nhds.mul htend_u).neg
    exact (Real.continuous_exp.tendsto (-u)).comp htend_neg
  exact ge_of_tendsto htend_exp (Filter.Eventually.of_forall hbound_k)

end Helpers

section ReductionSteps

private lemma empiricalSup_le_add_setTalagrandDist {Ω ι : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hμ_pos : ∀ ω, 0 < μ {ω})
    [Finite ι] [Nonempty ι] (n : ℕ) (f : ι → Ω → ℝ)
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) (a : ℝ)
    (hA : ({x : Fin n → Ω | empiricalSup μ f x ≤ a}).Nonempty)
    {δ : ℝ} (hδ_ge_one : 1 ≤ δ) (x : Fin n → Ω) :
    empiricalSup μ f x ≤
      a + uniformSecondMoment μ n f ^ 2 / δ +
        δ * setTalagrandDist μ {y | empiricalSup μ f y ≤ a} x := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ := Fintype.ofFinite ι
  set Z : (Fin n → Ω) → ℝ := empiricalSup μ f
  set σ : ℝ := uniformSecondMoment μ n f
  let A : Set (Fin n → Ω) := {y | Z y ≤ a}
  have hδ_pos : 0 < δ := by linarith
  let S : ι → ℝ := fun j ↦ ∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (x i))
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ S Finset.univ_nonempty
  have hZx : Z x = S j₀ := by
    refine le_antisymm (ciSup_le fun j ↦ hj₀_max j (Finset.mem_univ j))
      (le_ciSup (Finite.bddAbove_range S) j₀)
  have hσ_j₀ : (n : ℝ) * ∫ ω, (f j₀ ω) ^ 2 ∂μ ≤ σ ^ 2 := by
    dsimp [σ]
    rw [uniformSecondMoment_sq]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Finite.bddAbove_range fun j ↦ ∫ ω, (f j ω) ^ 2 ∂μ) j₀) (Nat.cast_nonneg n)
  have hν_bound : ∀ ν : Measure (Fin n → Ω), IsProbabilityMeasure ν → ν A = 1 →
      Z x - a ≤ σ ^ 2 / δ + δ * measureTalagrandDist μ ν x := by
    intro ν hνP hνA
    have hAc : ν Aᶜ = 0 :=
      (prob_compl_eq_zero_iff (Set.Finite.measurableSet (Set.toFinite A))).mpr hνA
    have hae_A : ∀ᵐ y ∂ν, y ∈ A := mem_ae_iff.mpr (by simpa using hAc)
    have h_int_le_a : ∫ y, ∑ i : Fin n, ((∫ ω, f j₀ ω ∂μ) - f j₀ (y i)) ∂ν ≤ a := by
      have h1 : ∀ᵐ y ∂ν, ∑ i : Fin n, ((∫ ω, f j₀ ω ∂μ) - f j₀ (y i)) ≤ a := by
        filter_upwards [hae_A] with y hy
        exact (le_ciSup (Finite.bddAbove_range fun j ↦
          ∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (y i))) j₀).trans hy
      calc ∫ y, ∑ i : Fin n, ((∫ ω, f j₀ ω ∂μ) - f j₀ (y i)) ∂ν
          ≤ ∫ _ : Fin n → Ω, a ∂ν :=
            integral_mono_ae Integrable.of_finite (integrable_const a) h1
        _ = a := by simp
    have h_const_eq : ∫ _ : Fin n → Ω, S j₀ ∂ν = Z x := by simp [hZx]
    have h_diff : Z x - a ≤ ∑ i : Fin n, ∫ y, (f j₀ (y i) - f j₀ (x i)) ∂ν := by
      have hsub : Z x - a ≤
          ∫ y, (S j₀ - ∑ i : Fin n, ((∫ ω, f j₀ ω ∂μ) - f j₀ (y i))) ∂ν := by
        rw [integral_sub Integrable.of_finite Integrable.of_finite, h_const_eq]
        linarith
      have heq_fn : (fun y : Fin n → Ω ↦
          S j₀ - ∑ i : Fin n, ((∫ ω, f j₀ ω ∂μ) - f j₀ (y i))) =
          fun y ↦ ∑ i : Fin n, (f j₀ (y i) - f j₀ (x i)) := by
        ext y
        dsimp [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [heq_fn, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)] at hsub
      exact hsub
    have h_coord : ∀ i : Fin n,
        ∫ y, (f j₀ (y i) - f j₀ (x i)) ∂ν ≤
          (∫ ω, (f j₀ ω) ^ 2 ∂μ) / δ +
            δ * ∫ ω, psi (coordRadonNikodym μ ν x i ω) ∂μ := fun i ↦ by
      have hpt : ∀ y : Fin n → Ω,
          f j₀ (y i) - f j₀ (x i) ≤ (disagreeSet x i).indicator (fun z ↦ f j₀ (z i)) y :=
        fun y ↦ by
          by_cases hy : y ∈ disagreeSet x i
          · rw [Set.indicator_of_mem hy]
            linarith [(hf_mem j₀ (x i)).1]
          · have hyx : y i = x i := by simpa [mem_disagreeSet_iff] using hy
            rw [Set.indicator_of_notMem hy, hyx, sub_self]
      have h1 : ∫ y, (f j₀ (y i) - f j₀ (x i)) ∂ν ≤ ∫ y in disagreeSet x i, f j₀ (y i) ∂ν := by
        rw [← integral_indicator (measurableSet_disagreeSet x i)]
        exact integral_mono Integrable.of_finite Integrable.of_finite hpt
      have h2 := integral_coordRadonNikodym_mul μ hμ_pos ν x i (f j₀)
      have h3 : ∀ ω : Ω, f j₀ ω * coordRadonNikodym μ ν x i ω ≤
          (f j₀ ω) ^ 2 / δ + δ * psi (coordRadonNikodym μ ν x i ω) := fun ω ↦ by
        have hmul := mul_le_sq_add_psi (div_nonneg (hf_mem j₀ ω).1 hδ_pos.le)
          ((div_le_one hδ_pos).mpr ((hf_mem j₀ ω).2.trans hδ_ge_one))
          (coordRadonNikodym_nonneg μ ν x i ω)
        have hmul' := mul_le_mul_of_nonneg_left hmul hδ_pos.le
        have hlhs : δ * ((f j₀ ω / δ) * coordRadonNikodym μ ν x i ω) =
            f j₀ ω * coordRadonNikodym μ ν x i ω := by field_simp [hδ_pos.ne']
        have hrhs : δ * ((f j₀ ω / δ) ^ 2 + psi (coordRadonNikodym μ ν x i ω)) =
            (f j₀ ω) ^ 2 / δ + δ * psi (coordRadonNikodym μ ν x i ω) := by
          field_simp [hδ_pos.ne']
        linarith
      have h4 : ∫ ω, f j₀ ω * coordRadonNikodym μ ν x i ω ∂μ ≤
          (∫ ω, (f j₀ ω) ^ 2 ∂μ) / δ + δ * ∫ ω, psi (coordRadonNikodym μ ν x i ω) ∂μ := by
        have hint : ∫ ω, f j₀ ω * coordRadonNikodym μ ν x i ω ∂μ ≤
            ∫ ω, ((f j₀ ω) ^ 2 / δ + δ * psi (coordRadonNikodym μ ν x i ω)) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite h3
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_div,
          integral_const_mul] at hint
        exact hint
      linarith
    calc Z x - a
        ≤ ∑ i : Fin n, ∫ y, (f j₀ (y i) - f j₀ (x i)) ∂ν := h_diff
      _ ≤ ∑ i : Fin n, ((∫ ω, (f j₀ ω) ^ 2 ∂μ) / δ +
            δ * ∫ ω, psi (coordRadonNikodym μ ν x i ω) ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ h_coord i
      _ = ((n : ℝ) * ∫ ω, (f j₀ ω) ^ 2 ∂μ) / δ + δ * measureTalagrandDist μ ν x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← mul_div_assoc, ← Finset.mul_sum, measureTalagrandDist_def]
      _ ≤ σ ^ 2 / δ + δ * measureTalagrandDist μ ν x := by
          linarith [div_le_div_of_nonneg_right hσ_j₀ hδ_pos.le]
  let S_set : Set ℝ := {r : ℝ | ∃ ν : Measure (Fin n → Ω), IsProbabilityMeasure ν ∧
    ν A = 1 ∧ r = measureTalagrandDist μ ν x}
  obtain ⟨y₀, hy₀⟩ := hA
  have hne : S_set.Nonempty :=
    ⟨measureTalagrandDist μ (Measure.dirac y₀) x, Measure.dirac y₀, inferInstance,
      Measure.dirac_apply_of_mem hy₀, rfl⟩
  have hlow : (Z x - a - σ ^ 2 / δ) / δ ≤ sInf S_set := by
    refine le_csInf hne ?_
    rintro r ⟨ν, hνP, hνA, rfl⟩
    rw [div_le_iff₀ hδ_pos]
    linarith [hν_bound ν hνP hνA]
  have hinf_eq : sInf S_set = setTalagrandDist μ A x := (setTalagrandDist_def μ A x).symm
  rw [hinf_eq, div_le_iff₀ hδ_pos] at hlow
  linarith

private lemma two_sided_threshold_product_finite {Ω ι : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hμ_pos : ∀ ω, 0 < μ {ω})
    [Finite ι] [Nonempty ι] (n : ℕ) (f : ι → Ω → ℝ) (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1)
    {L : ℝ} (hL : 1.12 ≤ L) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun _ : Fin n ↦ μ).real {x | empiricalSup μ f x ≤ a} *
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x | a + 2 * max (L * u) (uniformSecondMoment μ n f * Real.sqrt (L * u)) ≤
          empiricalSup μ f x} ≤ Real.exp (-u) := by
  classical
  let _ := Fintype.ofFinite Ω
  set P : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  set Z : (Fin n → Ω) → ℝ := empiricalSup μ f
  set σ : ℝ := uniformSecondMoment μ n f
  set t : ℝ := 2 * max (L * u) (σ * Real.sqrt (L * u))
  let A : Set (Fin n → Ω) := {x | Z x ≤ a}
  by_cases hA_empty : A = ∅
  · rw [show {x | Z x ≤ a} = A from rfl, hA_empty, measureReal_empty, zero_mul]
    exact (Real.exp_pos _).le
  have hA : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_empty
  have hLpos : 0 < L := by linarith
  have hσ_nonneg : 0 ≤ σ := uniformSecondMoment_nonneg μ n f
  let δ : ℝ := max 1 (σ / Real.sqrt (L * u))
  have hδ_ge_one : 1 ≤ δ := le_max_left _ _
  have hδ_pos : 0 < δ := by linarith
  have hZ_le : ∀ x : Fin n → Ω,
      Z x ≤ a + σ ^ 2 / δ + δ * setTalagrandDist μ A x :=
    fun x ↦ empiricalSup_le_add_setTalagrandDist μ hμ_pos n f hf_mem a hA hδ_ge_one x
  have ht_bd : σ ^ 2 / δ + δ * (L * u) ≤ t :=
    sq_div_delta_add_delta_mul_le hσ_nonneg hLpos hu
  have hsub : {x : Fin n → Ω | a + t ≤ Z x} ⊆
      {x : Fin n → Ω | Real.exp u ≤ Real.exp (setTalagrandDist μ A x / L)} := by
    intro x hx
    change a + t ≤ Z x at hx
    have hz := hZ_le x
    have hdu : δ * (L * u) ≤ δ * setTalagrandDist μ A x := by linarith
    have hu_le : u ≤ setTalagrandDist μ A x / L := by
      rw [le_div_iff₀ hLpos]
      exact le_of_mul_le_mul_left (by linarith) hδ_pos
    exact Real.exp_le_exp.mpr hu_le
  have hmarkov : Real.exp u * P.real {x | a + t ≤ Z x} ≤
      ∫ x, Real.exp (setTalagrandDist μ A x / L) ∂P := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun x ↦ (Real.exp_pos _).le)
      (Integrable.of_finite : Integrable (fun x ↦ Real.exp (setTalagrandDist μ A x / L)) P)
      (Real.exp u)
    have hmono := measureReal_mono (μ := P) hsub
    exact (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hm
  have hthm1 := integral_exp_setTalagrandDist_div_le μ hμ_pos hA hL
  have hmul : Real.exp u * (P.real A * P.real {x | a + t ≤ Z x}) ≤ 1 := by
    calc Real.exp u * (P.real A * P.real {x | a + t ≤ Z x})
        = P.real A * (Real.exp u * P.real {x | a + t ≤ Z x}) := by ring
      _ ≤ P.real A * (1 / P.real A) :=
          mul_le_mul_of_nonneg_left (hmarkov.trans hthm1) measureReal_nonneg
      _ = 1 := by
          have hPA_pos : 0 < P.real A := by
            rcases hA with ⟨y₀, hy₀⟩
            have hsing : 0 < P.real {y₀} := by
              rw [measureReal_def, Measure.pi_singleton]
              exact ENNReal.toReal_pos
                (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hμ_pos (y₀ i)).ne')
                (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top μ {y₀ i})
            exact hsing.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hy₀))
          field_simp [hPA_pos.ne']
  have hexp_inv := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-u)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hexp_inv
  exact hexp_inv

private noncomputable def quantizeCoord {Ω ι : Type*} (N : ℕ) (f : ι → Ω → ℝ) (ω : Ω)
    (j : ι) : Fin (N + 1) :=
  ⟨min N ⌊(N : ℝ) * f j ω⌋₊, Nat.lt_succ_of_le (min_le_left N _)⟩

private noncomputable def quantizeFun {Ω ι : Type*} (N : ℕ) (f : ι → Ω → ℝ) (j : ι)
    (ω : Ω) : ℝ :=
  ((quantizeCoord N f ω j : ℕ) : ℝ) / (N : ℝ)

private lemma measurable_quantizeCoord {Ω ι : Type*} [MeasurableSpace Ω]
    (N : ℕ) {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j)) :
    Measurable (quantizeCoord N f) := by
  classical
  refine measurable_pi_iff.mpr fun j ↦ ?_
  refine measurable_to_countable' fun c ↦ ?_
  have hnat_meas : Measurable (fun ω ↦ min N ⌊(N : ℝ) * f j ω⌋₊) :=
    measurable_const.min ((hf_meas j).const_mul (N : ℝ)).nat_floor
  have hpre : (fun ω ↦ (⟨min N ⌊(N : ℝ) * f j ω⌋₊,
      Nat.lt_succ_of_le (min_le_left N _)⟩ : Fin (N + 1))) ⁻¹' {c} =
      (fun ω ↦ min N ⌊(N : ℝ) * f j ω⌋₊) ⁻¹' {c.1} := by
    ext ω; simp [Fin.ext_iff]
  dsimp [quantizeCoord]
  rw [hpre]
  exact hnat_meas (measurableSet_singleton c.1)

private lemma quantize_empiricalSup_error {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Nonempty ι] (n : ℕ)
    {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN_pos : 0 < N) :
    (∀ j, Measurable (quantizeFun N f j)) ∧
    (∀ j ω, quantizeFun N f j ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x : Fin n → Ω, |empiricalSup μ f x - empiricalSup μ (quantizeFun N f) x| ≤
      (n : ℝ) / (N : ℝ)) ∧
    uniformSecondMoment μ n (quantizeFun N f) ≤ uniformSecondMoment μ n f := by
  classical
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hq_meas : Measurable (quantizeCoord N f) := measurable_quantizeCoord N hf_meas
  have hft_meas : ∀ j, Measurable (quantizeFun N f j) := fun j ↦ by
    have hfin : Measurable (fun v : Fin (N + 1) ↦ ((v : ℕ) : ℝ) / (N : ℝ)) :=
      measurable_of_countable _
    exact hfin.comp ((measurable_pi_apply j).comp hq_meas)
  have hft_mem : ∀ j ω, quantizeFun N f j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ω ↦ by
    have hleN : (quantizeCoord N f ω j : ℕ) ≤ N := min_le_left N _
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN_real_pos.le,
      (div_le_one hN_real_pos).mpr (by exact_mod_cast hleN)⟩
  have hft_le : ∀ j ω, quantizeFun N f j ω ≤ f j ω := fun j ω ↦ by
    have hfl : (⌊(N : ℝ) * f j ω⌋₊ : ℝ) ≤ (N : ℝ) * f j ω :=
      Nat.floor_le (mul_nonneg hN_real_pos.le (hf_mem j ω).1)
    have hmin : ((min N ⌊(N : ℝ) * f j ω⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * f j ω :=
      (by exact_mod_cast min_le_right N ⌊(N : ℝ) * f j ω⌋₊ :
        ((min N ⌊(N : ℝ) * f j ω⌋₊ : ℕ) : ℝ) ≤ ⌊(N : ℝ) * f j ω⌋₊).trans hfl
    exact (div_le_iff₀ hN_real_pos).mpr (by
      simpa [quantizeFun, quantizeCoord, mul_comm] using hmin)
  have hf_sub_le : ∀ j ω, f j ω - quantizeFun N f j ω ≤ 1 / (N : ℝ) := fun j ω ↦ by
    have hfl : (⌊(N : ℝ) * f j ω⌋₊ : ℝ) ≤ (N : ℝ) * f j ω :=
      Nat.floor_le (mul_nonneg hN_real_pos.le (hf_mem j ω).1)
    have hleN : ⌊(N : ℝ) * f j ω⌋₊ ≤ N :=
      Nat.cast_le.mp (hfl.trans (by nlinarith [(hf_mem j ω).2]))
    have hq_eq : (quantizeCoord N f ω j : ℕ) = ⌊(N : ℝ) * f j ω⌋₊ := min_eq_right hleN
    have hlt : (N : ℝ) * f j ω < (⌊(N : ℝ) * f j ω⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((N : ℝ) * f j ω)
    rw [show f j ω - quantizeFun N f j ω =
        ((N : ℝ) * f j ω - ((quantizeCoord N f ω j : ℕ) : ℝ)) / (N : ℝ) by
      dsimp [quantizeFun]; field_simp [hN_real_pos.ne'], hq_eq]
    exact div_le_div_of_nonneg_right (by linarith) hN_real_pos.le
  refine ⟨hft_meas, hft_mem, fun x ↦ ?_, ?_⟩
  · have hterm_diff : ∀ j : ι, ∀ i : Fin n,
        |((∫ ω, f j ω ∂μ) - f j (x i)) -
          ((∫ ω, quantizeFun N f j ω ∂μ) - quantizeFun N f j (x i))| ≤ 1 / (N : ℝ) := fun j i ↦ by
      have hint_f : Integrable (f j) μ := integrable_of_mem_Icc μ (hf_meas j) (hf_mem j)
      have hint_ft : Integrable (quantizeFun N f j) μ :=
        integrable_of_mem_Icc μ (hft_meas j) (hft_mem j)
      have hdf_nn : 0 ≤ (∫ ω, f j ω ∂μ) - (∫ ω, quantizeFun N f j ω ∂μ) :=
        sub_nonneg.mpr (integral_mono hint_ft hint_f (hft_le j))
      have hdf_le : (∫ ω, f j ω ∂μ) - (∫ ω, quantizeFun N f j ω ∂μ) ≤ 1 / (N : ℝ) := by
        rw [← integral_sub hint_f hint_ft]
        calc ∫ ω, (f j ω - quantizeFun N f j ω) ∂μ
            ≤ ∫ _ : Ω, (1 / (N : ℝ)) ∂μ :=
              integral_mono (hint_f.sub hint_ft) (integrable_const _) (hf_sub_le j)
          _ = 1 / (N : ℝ) := by simp
      have hdx_nn : 0 ≤ f j (x i) - quantizeFun N f j (x i) :=
        sub_nonneg.mpr (hft_le j (x i))
      have hdx_le : f j (x i) - quantizeFun N f j (x i) ≤ 1 / (N : ℝ) := hf_sub_le j (x i)
      rw [show ((∫ ω, f j ω ∂μ) - f j (x i)) -
          ((∫ ω, quantizeFun N f j ω ∂μ) - quantizeFun N f j (x i)) =
        ((∫ ω, f j ω ∂μ) - ∫ ω, quantizeFun N f j ω ∂μ) -
          (f j (x i) - quantizeFun N f j (x i)) by ring]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hsum_diff : ∀ j : ι,
        |(∑ i : Fin n, ((∫ ω, f j ω ∂μ) - f j (x i))) -
          (∑ i : Fin n, ((∫ ω, quantizeFun N f j ω ∂μ) - quantizeFun N f j (x i)))| ≤
          (n : ℝ) / (N : ℝ) := fun j ↦ by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, (((∫ ω, f j ω ∂μ) - f j (x i)) -
              ((∫ ω, quantizeFun N f j ω ∂μ) - quantizeFun N f j (x i)))|
          ≤ ∑ i : Fin n, |((∫ ω, f j ω ∂μ) - f j (x i)) -
              ((∫ ω, quantizeFun N f j ω ∂μ) - quantizeFun N f j (x i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin n, (1 / (N : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm_diff j i
        _ = (n : ℝ) / (N : ℝ) := by simp [div_eq_mul_inv]
    have h1 : empiricalSup μ f x ≤ empiricalSup μ (quantizeFun N f) x + (n : ℝ) / (N : ℝ) := by
      refine ciSup_le fun j ↦ ?_
      have hj := (abs_sub_le_iff.mp (hsum_diff j)).1
      have hsup := le_ciSup (bddAbove_empiricalSum_range μ hft_meas hft_mem x) j
      dsimp [empiricalSup] at hsup ⊢
      linarith
    have h2 : empiricalSup μ (quantizeFun N f) x ≤ empiricalSup μ f x + (n : ℝ) / (N : ℝ) := by
      refine ciSup_le fun j ↦ ?_
      have hj := (abs_sub_le_iff.mp (hsum_diff j)).2
      have hsup := le_ciSup (bddAbove_empiricalSum_range μ hf_meas hf_mem x) j
      dsimp [empiricalSup] at hsup ⊢
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rw [uniformSecondMoment_def, uniformSecondMoment_def]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ciSup_le fun j ↦ ?_) (Nat.cast_nonneg n))
    have hle_j : ∫ ω, (quantizeFun N f j ω) ^ 2 ∂μ ≤ ∫ ω, (f j ω) ^ 2 ∂μ := by
      refine integral_mono (integrable_sq_of_mem_Icc μ (hft_meas j) (hft_mem j))
        (integrable_sq_of_mem_Icc μ (hf_meas j) (hf_mem j)) fun ω ↦ ?_
      have h0 : 0 ≤ quantizeFun N f j ω := (hft_mem j ω).1
      have hle : quantizeFun N f j ω ≤ f j ω := hft_le j ω
      nlinarith
    exact hle_j.trans (le_ciSup (bddAbove_integral_sq_range μ hf_meas hf_mem) j)

private lemma exists_positive_atom_quotient_map {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : Ω → α) (hq_meas : Measurable q) :
    ∃ q' : Ω → {v : α // 0 < (μ.map q) {v}},
      Measurable q' ∧
      IsProbabilityMeasure (μ.map q') ∧
      (∀ u, 0 < (μ.map q') {u}) ∧
      (∀ᵐ ω ∂μ, (q' ω).1 = q ω) := by
  classical
  let _ := Fintype.ofFinite α
  let ν₀ : Measure α := μ.map q
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff hq_meas.aemeasurable).mpr inferInstance
  let Ω_N := {v : α // 0 < ν₀ {v}}
  have hΩ_N_ne : Nonempty Ω_N := by
    by_contra hne
    have hzero : ∀ v : α, ν₀ {v} = 0 := fun v ↦
      eq_bot_iff.mpr (not_lt.mp fun hlt ↦ hne ⟨⟨v, hlt⟩⟩)
    have huniv : ν₀ Set.univ = 0 := by
      have hle : ν₀ (⋃ v ∈ (Finset.univ : Finset α), ({v} : Set α)) ≤ ∑ v : α, ν₀ {v} :=
        measure_biUnion_finset_le _ _
      rw [show (⋃ v ∈ (Finset.univ : Finset α), ({v} : Set α)) = Set.univ by ext v; simp] at hle
      simp only [hzero, Finset.sum_const_zero, nonpos_iff_eq_zero] at hle
      exact hle
    have h1 : ν₀ Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [huniv] at h1
    exact zero_ne_one h1
  let v₀ : Ω_N := Classical.arbitrary Ω_N
  let q' : Ω → Ω_N := fun ω ↦ if h : 0 < ν₀ {q ω} then ⟨q ω, h⟩ else v₀
  have hq'_meas : Measurable q' := by
    refine measurable_to_countable' fun u ↦ ?_
    by_cases huv : u = v₀
    · subst huv
      have hpre : q' ⁻¹' {v₀} = (q ⁻¹' {v₀.1}) ∪ (q ⁻¹' {v : α | ¬ 0 < ν₀ {v}}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq, q']
        split_ifs with h
        · constructor
          · intro heq; left; exact congrArg Subtype.val heq
          · rintro (hq | hbad)
            · exact Subtype.ext hq
            · exact absurd h hbad
        · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩
      rw [hpre]
      exact (hq_meas (measurableSet_singleton v₀.1)).union
        (hq_meas (Set.Finite.measurableSet (Set.toFinite _)))
    · have hpre : q' ⁻¹' {u} = q ⁻¹' {u.1} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, q']
        split_ifs with h
        · exact ⟨fun heq ↦ congrArg Subtype.val heq, fun hq ↦ Subtype.ext hq⟩
        · refine ⟨fun heq ↦ absurd heq.symm huv, fun hq ↦ ?_⟩
          have hpos : 0 < ν₀ {q ω} := hq ▸ u.2
          exact absurd hpos h
      rw [hpre]
      exact hq_meas (measurableSet_singleton u.1)
  have hμ_N_prob : IsProbabilityMeasure (μ.map q') :=
    (Measure.isProbabilityMeasure_map_iff hq'_meas.aemeasurable).mpr inferInstance
  have hμ_N_pos : ∀ u : Ω_N, 0 < (μ.map q') {u} := fun u ↦ by
    have hsub_u : q ⁻¹' {u.1} ⊆ q' ⁻¹' {u} := fun ω hω ↦ by
      have hpos : 0 < ν₀ {q ω} := (show q ω = u.1 from hω) ▸ u.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, q', hpos, ↓reduceDIte]
      exact Subtype.ext hω
    calc (0 : ℝ≥0∞) < ν₀ {u.1} := u.2
      _ = μ (q ⁻¹' {u.1}) := Measure.map_apply hq_meas (measurableSet_singleton u.1)
      _ ≤ μ (q' ⁻¹' {u}) := measure_mono hsub_u
      _ = (μ.map q') {u} := (Measure.map_apply hq'_meas (measurableSet_singleton u)).symm
  have hq'_ae : ∀ᵐ ω ∂μ, (q' ω).1 = q ω := by
    have hbad0 : μ {ω | ¬ 0 < ν₀ {q ω}} = 0 := by
      have heq : {ω | ¬ 0 < ν₀ {q ω}} =
          ⋃ v ∈ (Finset.univ.filter (fun v : α ↦ ν₀ {v} = 0)), q ⁻¹' {v} := by
        ext ω; simp [not_lt, nonpos_iff_eq_zero]
      rw [heq]
      refine measure_biUnion_null_iff (Set.to_countable _) |>.mpr fun v hv ↦ ?_
      have hv0 : ν₀ {v} = 0 := by simpa using (Finset.mem_filter.mp hv).2
      rw [← Measure.map_apply hq_meas (measurableSet_singleton v)]
      exact hv0
    have hsub_bad : {ω | (q' ω).1 ≠ q ω} ⊆ {ω | ¬ 0 < ν₀ {q ω}} := fun ω hω hpos ↦ by
      simp only [Set.mem_ofPred_eq, q', hpos, ↓reduceDIte, ne_eq, not_true_eq_false] at hω
    exact ae_iff.mpr (measure_mono_null hsub_bad hbad0)
  exact ⟨q', hq'_meas, hμ_N_prob, hμ_N_pos, hq'_ae⟩

private lemma measureReal_le_map_of_ae_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    {P : Measure α} [IsFiniteMeasure P] {Q : α → β} (hQ_meas : Measurable Q)
    {F : α → ℝ} {G : β → ℝ} (hae : ∀ᵐ x ∂P, G (Q x) = F x)
    {S : Set α} (T : ℝ → Prop) (hsub : S ⊆ {x | T (F x)}) :
    P.real S ≤ (P.map Q).real {y | T (G y)} := by
  have hae_set : {x | T (F x)} =ᵐ[P] (Q ⁻¹' {y | T (G y)}) := by
    filter_upwards [hae] with x hx
    simp [Set.preimage, hx]
  calc P.real S
      ≤ P.real {x | T (F x)} := measureReal_mono hsub
    _ = P.real (Q ⁻¹' {y | T (G y)}) := measureReal_congr hae_set
    _ = (P.map Q).real {y | T (G y)} := by
        rw [measureReal_def, measureReal_def,
          Measure.map_apply hQ_meas (Set.Finite.measurableSet (Set.toFinite _))]

private lemma two_sided_threshold_product_fin_index {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Finite ι] [Nonempty ι] (n : ℕ)
    {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 1.12 ≤ L) (a : ℝ) {u : ℝ}
    (hu : 0 < u) :
    (Measure.pi fun _ : Fin n ↦ μ).real {x | empiricalSup μ f x ≤ a} *
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x | a + 2 * max (L * u) (uniformSecondMoment μ n f * Real.sqrt (L * u)) ≤
          empiricalSup μ f x} ≤ Real.exp (-u) := by
  classical
  have hLpos : 0 < L := by linarith
  set P : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  set Z : (Fin n → Ω) → ℝ := empiricalSup μ f
  set σ : ℝ := uniformSecondMoment μ n f
  set t : ℝ := 2 * max (L * u) (σ * Real.sqrt (L * u))
  have happrox : ∀ u' : ℝ, 0 < u' → u' < u →
      P.real {x | Z x ≤ a} * P.real {x | a + t ≤ Z x} ≤ Real.exp (-u') := by
    intro u' hu'_pos hu'_lt
    let t' : ℝ := 2 * max (L * u') (σ * Real.sqrt (L * u'))
    have ht'_lt : t' < t := max_mul_sqrt_strictMono hLpos hu'_pos hu'_lt
    let ε : ℝ := (t - t') / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((n : ℝ) / ε)
    let N : ℕ := max 1 N0
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N0)
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hn_div_N : (n : ℝ) / (N : ℝ) ≤ ε := by
      have hN0_le : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 N0
      have hdiv : (n : ℝ) / ε < (N : ℝ) := hN0.trans_le hN0_le
      exact (div_le_iff₀ hN_real_pos).mpr (((div_lt_iff₀ hε).mp hdiv).le.trans_eq (mul_comm _ _))
    let f_tilde := quantizeFun N f
    obtain ⟨_, _, hZ_diff_N, hσ_tilde_le⟩ :=
      quantize_empiricalSup_error μ n hf_meas hf_mem hN_pos
    have hZ_diff : ∀ x : Fin n → Ω, |Z x - empiricalSup μ f_tilde x| ≤ ε :=
      fun x ↦ (hZ_diff_N x).trans hn_div_N
    let q := quantizeCoord N f
    have hq_meas : Measurable q := measurable_quantizeCoord N hf_meas
    obtain ⟨q', hq'_meas, hμ_N_prob, hμ_N_pos, hq'_ae⟩ :=
      exists_positive_atom_quotient_map μ q hq_meas
    let Ω_N := {v : ι → Fin (N + 1) // 0 < (μ.map q) {v}}
    let μ_N : Measure Ω_N := μ.map q'
    let h : ι → Ω_N → ℝ := fun j u ↦ ((u.1 j : ℕ) : ℝ) / (N : ℝ)
    have hh_mem : ∀ j u, h j u ∈ Set.Icc (0 : ℝ) 1 := fun j u ↦ by
      have hleN : (u.1 j : ℕ) ≤ N := Nat.lt_succ_iff.mp (u.1 j).2
      exact ⟨div_nonneg (Nat.cast_nonneg _) hN_real_pos.le,
        (div_le_one hN_real_pos).mpr (by exact_mod_cast hleN)⟩
    have hh_ae : ∀ j, (fun ω ↦ h j (q' ω)) =ᵐ[μ] f_tilde j := fun j ↦ by
      filter_upwards [hq'_ae] with ω hω
      dsimp [h, f_tilde, quantizeFun, q]; rw [hω]
    have hh_int : ∀ j, ∫ u, h j u ∂μ_N = ∫ ω, f_tilde j ω ∂μ := fun j ↦ by
      rw [integral_map hq'_meas.aemeasurable (measurable_of_finite (h j)).aestronglyMeasurable]
      exact integral_congr_ae (hh_ae j)
    have hh_int_sq : ∀ j, ∫ u, (h j u) ^ 2 ∂μ_N = ∫ ω, (f_tilde j ω) ^ 2 ∂μ := fun j ↦ by
      rw [integral_map hq'_meas.aemeasurable
        ((measurable_of_finite (h j)).pow_const 2).aestronglyMeasurable]
      exact integral_congr_ae (by filter_upwards [hh_ae j] with ω hω; simp only [hω])
    have hσ_eq : uniformSecondMoment μ_N n h = uniformSecondMoment μ n f_tilde := by
      simp only [uniformSecondMoment_def, hh_int_sq]
    let Q : (Fin n → Ω) → (Fin n → Ω_N) := fun x i ↦ q' (x i)
    have hQ_meas : Measurable Q :=
      measurable_pi_iff.mpr fun i ↦ hq'_meas.comp (measurable_pi_apply i)
    have hP_map : P.map Q = Measure.pi fun _ : Fin n ↦ μ_N :=
      Measure.pi_map_pi fun _ ↦ hq'_meas.aemeasurable
    have hQ_ae : ∀ᵐ x ∂P, ∀ i : Fin n, (q' (x i)).1 = q (x i) :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hq'_ae
    have hZ_ae : ∀ᵐ x ∂P, empiricalSup μ_N h (Q x) = empiricalSup μ f_tilde x := by
      filter_upwards [hQ_ae] with x hx
      simp only [empiricalSup_def]
      congr 1; ext j
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hh_int j]; dsimp [Q, h, f_tilde, quantizeFun, q]; rw [hx i]
    let t_tilde' : ℝ := 2 * max (L * u') (uniformSecondMoment μ n f_tilde * Real.sqrt (L * u'))
    have ht_tilde_le : t_tilde' ≤ t' := by dsimp [t_tilde', t']; gcongr
    have hZ_le_set : P.real {x | Z x ≤ a} ≤
        (Measure.pi fun _ : Fin n ↦ μ_N).real {y | empiricalSup μ_N h y ≤ a + ε} := by
      rw [← hP_map]
      exact measureReal_le_map_of_ae_comp hQ_meas hZ_ae (fun r ↦ r ≤ a + ε) fun x hx ↦ by
        have hd := (abs_sub_le_iff.mp (hZ_diff x)).2
        change empiricalSup μ f_tilde x ≤ a + ε
        linarith [show Z x ≤ a from hx]
    have hZ_ge_set : P.real {x | a + t ≤ Z x} ≤
        (Measure.pi fun _ : Fin n ↦ μ_N).real
          {y | (a + ε) + t_tilde' ≤ empiricalSup μ_N h y} := by
      rw [← hP_map]
      exact measureReal_le_map_of_ae_comp hQ_meas hZ_ae (fun r ↦ (a + ε) + t_tilde' ≤ r)
        fun x hx ↦ by
          have hd := (abs_sub_le_iff.mp (hZ_diff x)).1
          change (a + ε) + t_tilde' ≤ empiricalSup μ f_tilde x
          have h2e : 2 * ε = t - t' := by dsimp [ε]; ring
          linarith [show a + t ≤ Z x from hx, ht_tilde_le]
    have hfin := two_sided_threshold_product_finite μ_N hμ_N_pos n h hh_mem hL (a + ε) hu'_pos
    rw [hσ_eq] at hfin
    exact (mul_le_mul hZ_le_set hZ_ge_set measureReal_nonneg measureReal_nonneg).trans hfin
  exact le_exp_neg_of_forall_lt hu happrox

private lemma two_sided_threshold_product_countable {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable ι] (n : ℕ)
    {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 1.12 ≤ L) (a : ℝ) {u : ℝ}
    (hu : 0 < u) :
    (Measure.pi fun _ : Fin n ↦ μ).real {x | empiricalSup μ f x ≤ a} *
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x | a + 2 * max (L * u) (uniformSecondMoment μ n f * Real.sqrt (L * u)) ≤
          empiricalSup μ f x} ≤ Real.exp (-u) := by
  classical
  have hLpos : 0 < L := by linarith
  set P : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  set Z : (Fin n → Ω) → ℝ := empiricalSup μ f
  set σ : ℝ := uniformSecondMoment μ n f
  set t : ℝ := 2 * max (L * u) (σ * Real.sqrt (L * u))
  rcases isEmpty_or_nonempty ι with h_emp | h_ne
  · have hZ0 : ∀ x, Z x = 0 := fun x ↦ empiricalSup_eq_zero_of_isEmpty μ f x
    have hσ0 : σ = 0 := uniformSecondMoment_eq_zero_of_isEmpty μ n f
    have ht_pos : 0 < t := by
      dsimp [t]; rw [hσ0, zero_mul, max_eq_left (mul_pos hLpos hu).le]
      positivity
    by_cases ha : 0 ≤ a
    · have hempty : {x : Fin n → Ω | a + t ≤ Z x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hZ0 x]; linarith
      rw [hempty, measureReal_empty, mul_zero]
      exact (Real.exp_pos _).le
    · have hempty : {x : Fin n → Ω | Z x ≤ a} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hZ0 x]; linarith
      rw [hempty, measureReal_empty, zero_mul]
      exact (Real.exp_pos _).le
  obtain ⟨s, hs_surj⟩ := exists_surjective_nat ι
  let J : ℕ → Finset ι := fun m ↦ (Finset.range (m + 1)).image s
  have hJ_mono : Monotone J := fun m₁ m₂ hm ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hm 1))
  have hJm_ne : ∀ m, Nonempty {j // j ∈ J m} := fun m ↦
    ⟨⟨s 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩⟩⟩
  have happrox : ∀ u' : ℝ, 0 < u' → u' < u →
      P.real {x | Z x ≤ a} * P.real {x | a + t ≤ Z x} ≤ Real.exp (-u') := by
    intro u' hu'_pos hu'_lt
    let t' : ℝ := 2 * max (L * u') (σ * Real.sqrt (L * u'))
    have ht'_lt : t' < t := max_mul_sqrt_strictMono hLpos hu'_pos hu'_lt
    let Zm : ℕ → (Fin n → Ω) → ℝ := fun m ↦ empiricalSup μ (fun j : {j // j ∈ J m} ↦ f j.1)
    have hZm_le_Z : ∀ m x, Zm m x ≤ Z x := fun m x ↦ by
      have := hJm_ne m
      dsimp [Zm, Z, empiricalSup]
      refine ciSup_le fun j ↦ ?_
      exact le_ciSup (bddAbove_empiricalSum_range μ hf_meas hf_mem x) j.1
    have hZm_mono : ∀ ⦃m₁ m₂⦄, m₁ ≤ m₂ → ∀ x, Zm m₁ x ≤ Zm m₂ x := fun m₁ m₂ hm x ↦ by
      have := hJm_ne m₁
      dsimp [Zm, empiricalSup]
      refine ciSup_le fun j ↦ ?_
      let j' : {k // k ∈ J m₂} := ⟨j.1, hJ_mono hm j.2⟩
      exact le_ciSup (bddAbove_empiricalSum_range μ (fun k : {k // k ∈ J m₂} ↦ hf_meas k.1)
        (fun k ω ↦ hf_mem k.1 ω) x) j'
    have hσm_le : ∀ m, uniformSecondMoment μ n (fun j : {j // j ∈ J m} ↦ f j.1) ≤ σ :=
      fun m ↦ by
        have := hJm_ne m
        dsimp [σ, uniformSecondMoment]
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ciSup_le fun j ↦ ?_)
          (Nat.cast_nonneg n))
        exact le_ciSup (bddAbove_integral_sq_range μ hf_meas hf_mem) j.1
    have hZm_bound : ∀ m, P.real {x | Z x ≤ a} * P.real {x | a + t' ≤ Zm m x} ≤
        Real.exp (-u') := fun m ↦ by
      have := hJm_ne m
      let tm' := 2 * max (L * u')
        (uniformSecondMoment μ n (fun j : {j // j ∈ J m} ↦ f j.1) * Real.sqrt (L * u'))
      have htm'_le : tm' ≤ t' := by
        dsimp [tm', t']
        gcongr
        exact hσm_le m
      have hsub_le : {x : Fin n → Ω | Z x ≤ a} ⊆ {x : Fin n → Ω | Zm m x ≤ a} :=
        fun x hx ↦ (hZm_le_Z m x).trans hx
      have hsub_ge : {x : Fin n → Ω | a + t' ≤ Zm m x} ⊆
          {x : Fin n → Ω | a + tm' ≤ Zm m x} := fun x hx ↦ by
        change a + t' ≤ Zm m x at hx
        change a + tm' ≤ Zm m x
        linarith
      have hfin := two_sided_threshold_product_fin_index μ n
        (fun j : {j // j ∈ J m} ↦ hf_meas j.1) (fun j ω ↦ hf_mem j.1 ω) hL a hu'_pos
      exact (mul_le_mul (measureReal_mono hsub_le) (measureReal_mono hsub_ge)
        measureReal_nonneg measureReal_nonneg).trans hfin
    let Em : ℕ → Set (Fin n → Ω) := fun m ↦ {x | a + t' ≤ Zm m x}
    have hEm_mono : Monotone Em := fun m₁ m₂ hm x hx ↦
      le_trans (show a + t' ≤ Zm m₁ x from hx) (hZm_mono hm x)
    have h_union : {x : Fin n → Ω | a + t ≤ Z x} ⊆ ⋃ m : ℕ, Em m := by
      intro x hx
      have hlt_Z : a + t' < Z x := by linarith [show a + t ≤ Z x from hx]
      dsimp [Z] at hlt_Z
      rw [empiricalSup_def] at hlt_Z
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (lt_csSup_iff
        (bddAbove_empiricalSum_range μ hf_meas hf_mem x)
        (Set.range_nonempty _)).mp hlt_Z
      obtain ⟨m, rfl⟩ := hs_surj j
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      let jm : {k // k ∈ J m} :=
        ⟨s m, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), rfl⟩⟩
      exact hj.le.trans (le_ciSup (bddAbove_empiricalSum_range μ
        (fun k : {k // k ∈ J m} ↦ hf_meas k.1) (fun k ω ↦ hf_mem k.1 ω) x) jm)
    have htend_E : Filter.Tendsto (fun m : ℕ ↦ P.real (Em m))
        Filter.atTop (nhds (P.real (⋃ m : ℕ, Em m))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hEm_mono)
    have h_lim_le : P.real {x | Z x ≤ a} * P.real (⋃ m : ℕ, Em m) ≤ Real.exp (-u') :=
      le_of_tendsto (tendsto_const_nhds.mul htend_E) (Filter.Eventually.of_forall hZm_bound)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono h_union) measureReal_nonneg).trans h_lim_le
  exact le_exp_neg_of_forall_lt hu happrox

end ReductionSteps

section Theorem2

/-- Two-sided median concentration inequality for countable empirical processes of `[0, 1]`-valued
measurable functions with constant `1.12 ≤ L` and deviation parameter `0 ≤ u`, controlled by the
uniform second moment `uniformSecondMoment μ n f`. -/
theorem empiricalSup_median_tail_bounds {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable ι] {n : ℕ}
    {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) {L : ℝ} (hL : 1.12 ≤ L) {M : ℝ}
    (hM : ProbabilityTheory.IsMedian (Measure.pi fun _ : Fin n ↦ μ) (empiricalSup μ f) M)
    {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | M + 2 * max (L * u) (uniformSecondMoment μ n f * Real.sqrt (L * u)) ≤
          empiricalSup μ f x} ≤ 2 * Real.exp (-u) ∧
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | empiricalSup μ f x ≤
          M - 2 * max (L * u) (uniformSecondMoment μ n f * Real.sqrt (L * u))} ≤
      2 * Real.exp (-u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hP1 : ∀ s : Set (Fin n → Ω),
        (Measure.pi fun _ : Fin n ↦ μ).real s ≤ 2 * Real.exp (-0) := fun s ↦ by
      rw [neg_zero, Real.exp_zero, mul_one]
      exact ((measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ).trans (by norm_num)
    exact ⟨hP1 _, hP1 _⟩
  · let P : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
    let Z : (Fin n → Ω) → ℝ := empiricalSup μ f
    let σ : ℝ := uniformSecondMoment μ n f
    let t : ℝ := 2 * max (L * u) (σ * Real.sqrt (L * u))
    have hmed := (ProbabilityTheory.isMedian_iff P Z M).mp hM
    have h_up := two_sided_threshold_product_countable μ n hf_meas hf_mem hL M hu_pos
    have h_lo := two_sided_threshold_product_countable μ n hf_meas hf_mem hL (M - t) hu_pos
    rw [sub_add_cancel] at h_lo
    have h1 : (1 / 2 : ℝ) * P.real {x | M + t ≤ Z x} ≤ Real.exp (-u) :=
      (mul_le_mul_of_nonneg_right hmed.1 measureReal_nonneg).trans h_up
    have h2 : P.real {x | Z x ≤ M - t} * (1 / 2 : ℝ) ≤ Real.exp (-u) :=
      (mul_le_mul_of_nonneg_left hmed.2 measureReal_nonneg).trans h_lo
    exact ⟨by linarith, by linarith⟩

/-- Specialization of `empiricalSup_median_tail_bounds` to `L = 1.12`. -/
theorem empiricalSup_median_tail_bounds_one_point_one_two {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Countable ι] {n : ℕ}
    {f : ι → Ω → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_mem : ∀ j ω, f j ω ∈ Set.Icc (0 : ℝ) 1) {M : ℝ}
    (hM : ProbabilityTheory.IsMedian (Measure.pi fun _ : Fin n ↦ μ) (empiricalSup μ f) M)
    {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | M + 2 * max ((1.12 : ℝ) * u) (uniformSecondMoment μ n f * Real.sqrt ((1.12 : ℝ) * u)) ≤
          empiricalSup μ f x} ≤ 2 * Real.exp (-u) ∧
    (Measure.pi fun _ : Fin n ↦ μ).real
        {x | empiricalSup μ f x ≤
          M - 2 * max ((1.12 : ℝ) * u) (uniformSecondMoment μ n f * Real.sqrt ((1.12 : ℝ) * u))} ≤
      2 * Real.exp (-u) :=
  empiricalSup_median_tail_bounds μ hf_meas hf_mem (by norm_num) hM hu

/-- Explicit non-vacuity and non-degeneracy witness for `empiricalSup_median_tail_bounds` on
`Fin 2 → Bool` with symmetric Bernoulli measure and two indicator functions (`σ = 1` and
median `1 / 2`). -/
theorem empiricalProcess_witness_bool_two :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let f : Fin 2 → Bool → ℝ := fun j b ↦ if b = decide (j = 0) then 1 else 0
    let P := Measure.pi fun _ : Fin 2 ↦ μ
    let Z := empiricalSup μ f
    let σ := uniformSecondMoment μ 2 f
    IsProbabilityMeasure μ ∧
    (∀ j, Measurable (f j)) ∧
    (∀ j b, f j b ∈ Set.Icc (0 : ℝ) 1) ∧
    σ = 1 ∧
    ProbabilityTheory.IsMedian P Z (1 / 2 : ℝ) ∧
    (∀ u : ℝ, 0 ≤ u →
      P.real {x | (1 / 2 : ℝ) +
          2 * max ((1.12 : ℝ) * u) (σ * Real.sqrt ((1.12 : ℝ) * u)) ≤ Z x} ≤
        2 * Real.exp (-u) ∧
      P.real {x | Z x ≤ (1 / 2 : ℝ) -
          2 * max ((1.12 : ℝ) * u) (σ * Real.sqrt ((1.12 : ℝ) * u))} ≤
        2 * Real.exp (-u)) := by
  classical
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let f : Fin 2 → Bool → ℝ := fun j b ↦ if b = decide (j = 0) then 1 else 0
  let P := Measure.pi fun _ : Fin 2 ↦ μ
  let Z : (Fin 2 → Bool) → ℝ := empiricalSup μ f
  have hμ_univ : μ Set.univ = 1 := by simp [μ, ENNReal.inv_two_add_inv_two]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hf_meas : ∀ j, Measurable (f j) := fun j ↦ measurable_of_finite _
  have hf_mem : ∀ j b, f j b ∈ Set.Icc (0 : ℝ) 1 := fun j b ↦ by
    dsimp [f]; split_ifs <;> norm_num
  have hμ_real : ∀ b : Bool, μ.real {b} = 1 / 2 := fun b ↦ by
    cases b <;> simp [μ, measureReal_def, Measure.dirac_apply']
  have hf_int : ∀ j, ∫ b, f j b ∂μ = 1 / 2 := fun j ↦ by
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    fin_cases j <;> simp [f, hμ_real, smul_eq_mul]
  have hf_sq : ∀ j, ∫ b, (f j b) ^ 2 ∂μ = 1 / 2 := fun j ↦ by
    rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    fin_cases j <;> simp [f, hμ_real, smul_eq_mul]
  have hσ : uniformSecondMoment μ 2 f = 1 := by
    rw [uniformSecondMoment_def]
    have hi : ⨆ j : Fin 2, ∫ b, (f j b) ^ 2 ∂μ = 1 / 2 := by
      simp_rw [hf_sq]
      exact ciSup_const
    rw [hi]; norm_num
  have hZ_val : ∀ x : Fin 2 → Bool, Z x = if x 0 = x 1 then 1 else 0 := fun x ↦ by
    have h01 : ∀ j : Fin 2,
        ∑ i : Fin 2, ((∫ b, f j b ∂μ) - f j (x i)) =
          (1 / 2 - f j (x 0)) + (1 / 2 - f j (x 1)) := fun j ↦ by
      rw [Fin.sum_univ_two, hf_int j]
    dsimp [Z, empiricalSup]
    let S : Fin 2 → ℝ := fun j ↦ ∑ i : Fin 2, ((∫ b, f j b ∂μ) - f j (x i))
    have hsup : (⨆ j : Fin 2, S j) = max (S 0) (S 1) := by
      refine le_antisymm (ciSup_le fun j ↦ ?_)
        (max_le (le_ciSup (Finite.bddAbove_range S) 0) (le_ciSup (Finite.bddAbove_range S) 1))
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    change (⨆ j : Fin 2, S j) = _
    rw [hsup]
    dsimp [S]
    rw [h01 0, h01 1]
    cases x 0 <;> cases x 1 <;> simp [f] <;> norm_num
  have hP_sing : ∀ x : Fin 2 → Bool, P.real {x} = 1 / 4 := fun x ↦ by
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [← measureReal_def, hμ_real]
    norm_num
  have hP_sum : ∀ s : Set (Fin 2 → Bool), P.real s =
      ∑ x : Fin 2 → Bool, if x ∈ s then (1 / 4 : ℝ) else 0 := fun s ↦ by
    have hs : P.real s = ∫ x, s.indicator (1 : (Fin 2 → Bool) → ℝ) x ∂P := by
      rw [integral_indicator_one (Set.Finite.measurableSet (Set.toFinite s))]
    rw [hs, integral_fintype (Integrable.of_finite)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx, hP_sing x, smul_eq_mul]
  have hpi : ∀ g : (Fin 2 → Bool) → ℝ,
      ∑ x : Fin 2 → Bool, g x =
        g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := fun g ↦ by
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e2 g (fun p : Bool × Bool ↦ g ![p.1, p.2])
      (fun x ↦ congrArg g (e2.left_inv x).symm)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    ring
  have hmed : ProbabilityTheory.IsMedian P Z (1 / 2 : ℝ) := by
    rw [ProbabilityTheory.isMedian_iff, hP_sum, hP_sum, hpi, hpi]
    have hle00 : ![false, false] ∉ {x : Fin 2 → Bool | Z x ≤ 1 / 2} := by
      simp [hZ_val]; norm_num
    have hle01 : ![false, true] ∈ {x : Fin 2 → Bool | Z x ≤ 1 / 2} := by simp [hZ_val]
    have hle10 : ![true, false] ∈ {x : Fin 2 → Bool | Z x ≤ 1 / 2} := by simp [hZ_val]
    have hle11 : ![true, true] ∉ {x : Fin 2 → Bool | Z x ≤ 1 / 2} := by
      simp [hZ_val]; norm_num
    have hge00 : ![false, false] ∈ {x : Fin 2 → Bool | 1 / 2 ≤ Z x} := by
      simp [hZ_val]; norm_num
    have hge01 : ![false, true] ∉ {x : Fin 2 → Bool | 1 / 2 ≤ Z x} := by simp [hZ_val]
    have hge10 : ![true, false] ∉ {x : Fin 2 → Bool | 1 / 2 ≤ Z x} := by simp [hZ_val]
    have hge11 : ![true, true] ∈ {x : Fin 2 → Bool | 1 / 2 ≤ Z x} := by
      simp [hZ_val]; norm_num
    simp only [hle00, hle01, hle10, hle11, hge00, hge01, hge10, hge11, ↓reduceIte]
    norm_num
  exact ⟨⟨hμ_univ⟩, hf_meas, hf_mem, hσ, hmed, fun u hu ↦
    empiricalSup_median_tail_bounds_one_point_one_two μ hf_meas hf_mem hmed hu⟩

end Theorem2

end Papers.arxiv_math_0405341
