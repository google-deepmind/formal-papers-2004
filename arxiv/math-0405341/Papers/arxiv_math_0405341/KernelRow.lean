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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.Compact

/-!
# Auxiliary Penalty Function and Optimal Kernel Rows

This module defines Panchenko's quadratic-linear penalty function $\psi$ and the row-wise kernel
optimization problem used in the inductive proof of Talagrand's kernel inequality
(`arXiv:math/0405341`).

## Main declarations

- `psi`: the quadratic-linear penalty function (`x^2 / 4` on `x ≤ 2`, `x - 1` on `2 < x`),
  together with `psi_nonneg`, `measurable_psi`, `hasDerivAt_psi`, `continuous_psi`,
  `convexOn_psi`, `monotoneOn_psi`, `mul_le_sq_add_psi`, and `psi_sub_self_ge_neg_one`.
- `kernelRowObj`, `IsFeasibleKernelRow`, `IsMinimizingKernelRow`, `IsOptimalKernelRow`:
  row-wise optimization objective and feasibility/optimality predicates, with
  `exists_isOptimalKernelRow` and `optimal_kernel_sum_lt_one_iff`.

## Source correspondence

- Definition of $\psi$ and $u v \le u^2 + \psi(v)$: Section 1 (`tal.tex`, lines 154–162) and
  Section 2 (`tal.tex`, lines 584–588).
- Statement and characterization of optimal kernel weights: Section 1, Statement (`tal.tex`,
  lines 217–272).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_math_0405341

open scoped Topology

section Psi

/-- The Talagrand auxiliary quadratic-linear penalty function `ψ(x)`: equal to `x ^ 2 / 4` for
`x ≤ 2` and `x - 1` for `2 < x`. -/
@[expose] noncomputable def psi (x : ℝ) : ℝ :=
  if x ≤ 2 then x ^ 2 / 4 else x - 1

/-- Definitional unfolding of `psi`. -/
lemma psi_def (x : ℝ) : psi x = if x ≤ 2 then x ^ 2 / 4 else x - 1 := rfl

@[simp, grind =] lemma psi_zero : psi 0 = 0 := by simp [psi]
@[simp, grind =] lemma psi_two : psi 2 = 1 := by norm_num [psi]

/-- Evaluation of `psi` on `(-∞, 2]`. -/
lemma psi_of_le_two {x : ℝ} (hx : x ≤ 2) : psi x = x ^ 2 / 4 := by simp [psi, hx]

/-- Evaluation of `psi` on `[2, ∞)`. -/
lemma psi_of_two_le {x : ℝ} (hx : 2 ≤ x) : psi x = x - 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · norm_num [psi]
  · simp [psi, not_le.mpr hx']

/-- Nonnegativity of `psi` on `ℝ`. -/
lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  rw [psi_def]; split_ifs with h
  · positivity
  · linarith

/-- Measurability of `psi`. -/
lemma measurable_psi : Measurable psi := by
  have h : psi = fun x => if x ≤ 2 then x ^ 2 / 4 else x - 1 := rfl
  rw [h]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    ((measurable_id.pow_const 2).div_const 4) (measurable_id.sub measurable_const)

/-- Derivative of `psi` at every point `x : ℝ`. -/
lemma hasDerivAt_psi (x : ℝ) : HasDerivAt psi (if x ≤ 2 then x / 2 else 1) x := by
  rcases lt_trichotomy x 2 with hx | rfl | hx
  · have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (x / 2) x :=
      ((hasDerivAt_pow 2 x).div_const 4).congr_deriv (by ring)
    have hev : (fun y : ℝ => y ^ 2 / 4) =ᶠ[𝓝 x] psi := by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact (psi_of_le_two (le_of_lt hy)).symm
    simpa [le_of_lt hx] using h1.congr_of_eventuallyEq hev.symm
  · have hleft : HasDerivWithinAt psi 1 (Set.Iic 2) 2 :=
      (((hasDerivAt_pow 2 (2 : ℝ)).div_const 4).congr_deriv (by norm_num)).hasDerivWithinAt.congr
        (fun _ hy => psi_of_le_two hy) (by norm_num)
    have hright : HasDerivWithinAt psi 1 (Set.Ici 2) 2 :=
      ((hasDerivAt_id (2 : ℝ)).sub_const 1).hasDerivWithinAt.congr
        (fun _ hy => psi_of_two_le hy) (by norm_num [psi])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion; simpa using hunion.hasDerivAt Filter.univ_mem
  · have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
      simpa using (hasDerivAt_id' x).sub_const 1
    have hev : (fun y : ℝ => y - 1) =ᶠ[𝓝 x] psi := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; exact (psi_of_two_le (le_of_lt hy)).symm
    simpa [not_le.mpr hx] using h1.congr_of_eventuallyEq hev.symm

/-- Continuity of `psi` on `ℝ`. -/
lemma continuous_psi : Continuous psi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_psi x).continuousAt

/-- Convexity of `psi` on `ℝ`. -/
lemma convexOn_psi : ConvexOn ℝ Set.univ psi := by
  refine MonotoneOn.convexOn_of_deriv convex_univ continuous_psi.continuousOn
    (fun x _ => (hasDerivAt_psi x).differentiableAt.differentiableWithinAt) fun x _ y _ hxy => ?_
  rw [(hasDerivAt_psi x).deriv, (hasDerivAt_psi y).deriv]; split_ifs <;> linarith

/-- Monotonicity of `psi` on `[0, ∞)`. -/
lemma monotoneOn_psi : MonotoneOn psi (Set.Ici (0 : ℝ)) := fun x hx y _ hxy => by
  rw [psi_def, psi_def]; split_ifs <;> nlinarith [Set.mem_Ici.mp hx]

/-- Panchenko's elementary Young-type inequality `u * v ≤ u^2 + ψ(v)` for `0 ≤ u ≤ 1`, `0 ≤ v`. -/
lemma mul_le_sq_add_psi {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) :
    u * v ≤ u ^ 2 + psi v := by
  rcases eq_or_lt_of_le hu0 with rfl | _
  · simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact psi_nonneg v
  rcases eq_or_lt_of_le hv with rfl | _
  · simp only [mul_zero, psi_zero, add_zero]; positivity
  rw [psi_def]; split_ifs with hv2
  · nlinarith [sq_nonneg (u - v / 2)]
  · have h1 : 0 ≤ (1 - u) * (v - 1 - u) := mul_nonneg (by linarith) (by linarith)
    nlinarith

private lemma psi_sub_le {x y : ℝ} (hxy : x ≤ y) : psi y - psi x ≤ y - x := by
  rw [psi_def, psi_def]; split_ifs with hy hx hx
  · nlinarith
  · exfalso; linarith
  · nlinarith [sq_nonneg (x - 2)]
  · linarith

/-- Lower bound `-1 ≤ ψ(x) - x` for all `x : ℝ`. -/
lemma psi_sub_self_ge_neg_one (x : ℝ) : -1 ≤ psi x - x := by
  rw [psi_def]; split_ifs with hx
  · nlinarith [sq_nonneg (x - 2)]
  · linarith

end Psi

section KernelOptimization

/-- The row objective minimized in the kernel inequality at row `i`. -/
@[expose] noncomputable def kernelRowObj {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m)
    (k : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.Iio i, (Real.log (g i / g j) * k j + psi (k j) / L) * p j

/-- Definitional unfolding of `kernelRowObj`. -/
lemma kernelRowObj_def {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m) (k : Fin m → ℝ) :
    kernelRowObj p g L i k =
      ∑ j ∈ Finset.Iio i, (Real.log (g i / g j) * k j + psi (k j) / L) * p j := rfl

/-- Feasibility of row `i` weights `k` with respect to probability weights `p`. -/
@[expose] def IsFeasibleKernelRow {m : ℕ} (p : Fin m → ℝ) (i : Fin m) (k : Fin m → ℝ) : Prop :=
  (∀ j < i, 0 ≤ k j) ∧ ∑ j ∈ Finset.Iio i, k j * p j ≤ 1

/-- Definitional unfolding of `IsFeasibleKernelRow`. -/
lemma isFeasibleKernelRow_def {m : ℕ} (p : Fin m → ℝ) (i : Fin m) (k : Fin m → ℝ) :
    IsFeasibleKernelRow p i k ↔ (∀ j < i, 0 ≤ k j) ∧ ∑ j ∈ Finset.Iio i, k j * p j ≤ 1 := Iff.rfl

@[simp, grind =] lemma isFeasibleKernelRow_iff {m : ℕ} (p : Fin m → ℝ) (i : Fin m)
    (k : Fin m → ℝ) : IsFeasibleKernelRow p i k ↔
      (∀ j < i, 0 ≤ k j) ∧ ∑ j ∈ Finset.Iio i, k j * p j ≤ 1 := Iff.rfl

/-- Minimality of a feasible row `k` with respect to `kernelRowObj`. -/
@[expose] def IsMinimizingKernelRow {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m)
    (k : Fin m → ℝ) : Prop :=
  IsFeasibleKernelRow p i k ∧
    ∀ k', IsFeasibleKernelRow p i k' → kernelRowObj p g L i k ≤ kernelRowObj p g L i k'

/-- Definitional unfolding of `IsMinimizingKernelRow`. -/
lemma isMinimizingKernelRow_def {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m) (k : Fin m → ℝ) :
    IsMinimizingKernelRow p g L i k ↔ IsFeasibleKernelRow p i k ∧
      ∀ k', IsFeasibleKernelRow p i k' → kernelRowObj p g L i k ≤ kernelRowObj p g L i k' :=
  Iff.rfl

/-- Equivalent characterization of `IsMinimizingKernelRow`. -/
lemma isMinimizingKernelRow_iff {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m) (k : Fin m → ℝ) :
    IsMinimizingKernelRow p g L i k ↔ IsFeasibleKernelRow p i k ∧
      ∀ k', IsFeasibleKernelRow p i k' → kernelRowObj p g L i k ≤ kernelRowObj p g L i k' :=
  Iff.rfl

/-- Optimality of row `k`: minimizing `kernelRowObj` and maximizing `∑ j < i, k j * p j`. -/
@[expose] def IsOptimalKernelRow {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m)
    (k : Fin m → ℝ) : Prop :=
  IsMinimizingKernelRow p g L i k ∧
    ∀ k', IsMinimizingKernelRow p g L i k' →
      ∑ j ∈ Finset.Iio i, k' j * p j ≤ ∑ j ∈ Finset.Iio i, k j * p j

/-- Definitional unfolding of `IsOptimalKernelRow`. -/
lemma isOptimalKernelRow_def {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m) (k : Fin m → ℝ) :
    IsOptimalKernelRow p g L i k ↔ IsMinimizingKernelRow p g L i k ∧
      ∀ k', IsMinimizingKernelRow p g L i k' →
        ∑ j ∈ Finset.Iio i, k' j * p j ≤ ∑ j ∈ Finset.Iio i, k j * p j := Iff.rfl

/-- Equivalent characterization of `IsOptimalKernelRow`. -/
lemma isOptimalKernelRow_iff {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m) (k : Fin m → ℝ) :
    IsOptimalKernelRow p g L i k ↔ IsMinimizingKernelRow p g L i k ∧
      ∀ k', IsMinimizingKernelRow p g L i k' →
        ∑ j ∈ Finset.Iio i, k' j * p j ≤ ∑ j ∈ Finset.Iio i, k j * p j := Iff.rfl

private lemma kernelRowObj_congr {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m)
    {k₁ k₂ : Fin m → ℝ} (h : ∀ j < i, k₁ j = k₂ j) :
    kernelRowObj p g L i k₁ = kernelRowObj p g L i k₂ :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_Iio.mp hj)]

private lemma continuous_kernelRowObj {m : ℕ} (p g : Fin m → ℝ) (L : ℝ) (i : Fin m) :
    Continuous (kernelRowObj p g L i) := by
  unfold kernelRowObj
  exact continuous_finsetSum _ fun j _ => ((continuous_const.mul (continuous_apply j)).add
    ((continuous_psi.comp (continuous_apply j)).div_const L)).mul continuous_const

/-- Existence of an optimal kernel row for every `i : Fin m` when `0 < p j` for all `j`. -/
theorem exists_isOptimalKernelRow {m : ℕ} {p g : Fin m → ℝ} {L : ℝ}
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    ∃ k, IsOptimalKernelRow p g L i k := by
  let S : Set (Fin m → ℝ) :=
    {k | (∀ j < i, 0 ≤ k j) ∧ (∀ j, i ≤ j → k j = 0) ∧ ∑ j ∈ Finset.Iio i, k j * p j ≤ 1}
  have hS_sub : S ⊆ Set.univ.pi fun j => Set.Icc 0 (1 / p j) := fun k hk j _ => by
    rcases lt_or_ge j i with hji | hij
    · exact ⟨hk.1 j hji, (le_div_iff₀ (hp j)).mpr ((Finset.single_le_sum (fun l hl =>
        mul_nonneg (hk.1 l (Finset.mem_Iio.mp hl)) (hp l).le) (Finset.mem_Iio.mpr hji)).trans
        hk.2.2)⟩
    · rw [hk.2.1 j hij]; exact ⟨le_rfl, div_nonneg zero_le_one (hp j).le⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {k : Fin m → ℝ | ∀ j < i, 0 ≤ k j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {k : Fin m → ℝ | ∀ j, i ≤ j → k j = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    exact h1.inter (h2.inter (isClosed_le (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul continuous_const) continuous_const))
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun j => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have h0_mem : (0 : Fin m → ℝ) ∈ S := ⟨fun _ _ => le_rfl, fun _ _ => rfl, by simp⟩
  obtain ⟨k0, hk0_mem, hk0_min⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0_mem⟩ (continuous_kernelRowObj p g L i).continuousOn
  let v0 : ℝ := kernelRowObj p g L i k0
  have hS0_compact : IsCompact (S ∩ {k | kernelRowObj p g L i k ≤ v0}) :=
    hS_compact.of_isClosed_subset
      (hS_closed.inter (isClosed_le (continuous_kernelRowObj p g L i) continuous_const))
      Set.inter_subset_left
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ :=
    hS0_compact.exists_isMaxOn ⟨k0, ⟨hk0_mem, show kernelRowObj p g L i k0 ≤ v0 from le_rfl⟩⟩
      (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousOn
  have trunc_mem : ∀ k', IsFeasibleKernelRow p i k' →
      (fun j => if j < i then k' j else 0) ∈ S := fun k' hk' =>
    ⟨fun j hj => by simp [hj, hk'.1 j hj], fun j hj => by simp [not_lt.mpr hj],
      (Finset.sum_congr rfl fun j hj => by simp [Finset.mem_Iio.mp hj]).le.trans hk'.2⟩
  have hkstar_min : IsMinimizingKernelRow p g L i kstar := ⟨⟨hkstar_mem.1.1, hkstar_mem.1.2.2⟩,
    fun k' hk' => hkstar_mem.2.trans ((hk0_min (trunc_mem k' hk')).trans_eq
      (kernelRowObj_congr p g L i fun j hj => by simp [hj]))⟩
  refine ⟨kstar, hkstar_min, fun k' hk' => ?_⟩
  let kt : Fin m → ℝ := fun j => if j < i then k' j else 0
  have hobj_eq : kernelRowObj p g L i kt = kernelRowObj p g L i k' :=
    kernelRowObj_congr p g L i fun j hj => by simp [kt, hj]
  calc ∑ j ∈ Finset.Iio i, k' j * p j
      = ∑ j ∈ Finset.Iio i, kt j * p j :=
        Finset.sum_congr rfl fun j hj => by simp [kt, Finset.mem_Iio.mp hj]
    _ ≤ ∑ j ∈ Finset.Iio i, kstar j * p j := hkstar_max ⟨trunc_mem k' hk'.1,
        hobj_eq.le.trans (hk'.2 k0 ⟨hk0_mem.1, hk0_mem.2.2⟩)⟩

private lemma rowTerm_antitone_of_le {a L x y : ℝ} (hL : 0 < L) (ha : 1 / L ≤ a) (hxy : x ≤ y) :
    -a * y + psi y / L ≤ -a * x + psi x / L := by
  have hpsi : psi y / L - psi x / L ≤ (y - x) / L := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right (psi_sub_le hxy) hL.le
  have h1 : (1 / L - a) * (y - x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_nonneg.mpr hxy)
  linarith [show (1 / L - a) * (y - x) = -a * (y - x) + (y - x) / L by ring]

private lemma rowTerm_strict_of_ne {a L x : ℝ} (hL : 0 < L) (ha : a < 1 / L) (hx : x ≠ 2 * L * a) :
    -a * (2 * L * a) + psi (2 * L * a) / L < -a * x + psi x / L := by
  have hx0_lt : 2 * L * a < 2 := by
    have := mul_lt_mul_of_pos_left ha (by positivity : 0 < 2 * L)
    rwa [mul_one_div, mul_div_cancel_right₀ _ hL.ne'] at this
  rw [psi_of_le_two hx0_lt.le, psi_def]; split_ifs with hx2
  · have hsq : 0 < (x - 2 * L * a) ^ 2 / (4 * L) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (by positivity)
    linarith [show -a * x + x ^ 2 / 4 / L - (-a * (2 * L * a) + (2 * L * a) ^ 2 / 4 / L) =
      (x - 2 * L * a) ^ 2 / (4 * L) by field_simp; ring]
  · have hsq : 0 ≤ (2 - 2 * L * a) ^ 2 / (4 * L) := by positivity
    have h2 : -a * (2 * L * a) + (2 * L * a) ^ 2 / 4 / L ≤ -a * 2 + 2 ^ 2 / 4 / L := by
      linarith [show -a * 2 + 2 ^ 2 / 4 / L - (-a * (2 * L * a) + (2 * L * a) ^ 2 / 4 / L) =
        (2 - 2 * L * a) ^ 2 / (4 * L) by field_simp; ring]
    have hinc : 0 < (1 / L - a) * (x - 2) := mul_pos (sub_pos.mpr ha) (sub_pos.mpr (not_le.mp hx2))
    linarith [show -a * x + (x - 1) / L - (-a * 2 + 2 ^ 2 / 4 / L) = (1 / L - a) * (x - 2) by
      field_simp; ring]

private lemma rowTerm_min_at_twoL {a L x : ℝ} (hL : 0 < L) (ha : a < 1 / L) :
    -a * (2 * L * a) + psi (2 * L * a) / L ≤ -a * x + psi x / L := by
  rcases eq_or_ne x (2 * L * a) with rfl | hne
  · exact le_rfl
  · exact (rowTerm_strict_of_ne hL ha hne).le

private lemma rowTerm_strictAntiOn_le {a L x y : ℝ} (hL : 0 < L) (ha : a < 1 / L)
    (hxy : x < y) (hy : y ≤ 2 * L * a) :
    -a * y + psi y / L < -a * x + psi x / L := by
  have hx0_lt : 2 * L * a < 2 := by
    have := mul_lt_mul_of_pos_left ha (by positivity : 0 < 2 * L)
    rwa [mul_one_div, mul_div_cancel_right₀ _ hL.ne'] at this
  rw [psi_of_le_two ((hxy.le.trans hy).trans hx0_lt.le), psi_of_le_two (hy.trans hx0_lt.le)]
  have hdiv : (y - x) * (x + y - 4 * L * a) / (4 * L) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (by linarith)) (by positivity)
  linarith [show -a * y + y ^ 2 / 4 / L - (-a * x + x ^ 2 / 4 / L) =
    (y - x) * (x + y - 4 * L * a) / (4 * L) by field_simp; ring]

private lemma log_div_eq_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / y) = -Real.log (y / x) := by
  rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne', neg_sub]

private lemma update_sum_Iio_eq {m : ℕ} {i j : Fin m} (hj : j < i) (k p : Fin m → ℝ) (v : ℝ) :
    ∑ l ∈ Finset.Iio i, Function.update k j v l * p l =
      v * p j + (∑ l ∈ Finset.Iio i, k l * p l - k j * p j) := by
  have hjmem : j ∈ Finset.Iio i := Finset.mem_Iio.mpr hj
  rw [← Finset.add_sum_erase _ _ hjmem, Function.update_self]
  have hsub : ∑ l ∈ (Finset.Iio i).erase j, Function.update k j v l * p l =
      ∑ l ∈ (Finset.Iio i).erase j, k l * p l :=
    Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
  have hsplit : ∑ l ∈ Finset.Iio i, k l * p l =
      k j * p j + ∑ l ∈ (Finset.Iio i).erase j, k l * p l :=
    (Finset.add_sum_erase (Finset.Iio i) (fun l => k l * p l) hjmem).symm
  rw [hsub]; linarith

private lemma update_kernelRowObj_le {m : ℕ} {i j : Fin m} (hj : j < i) (p g : Fin m → ℝ)
    (L : ℝ) (k : Fin m → ℝ) (v : ℝ)
    (hterm : Real.log (g i / g j) * v + psi v / L ≤
      Real.log (g i / g j) * k j + psi (k j) / L) (hpj : 0 ≤ p j) :
    kernelRowObj p g L i (Function.update k j v) ≤ kernelRowObj p g L i k := by
  have hjmem : j ∈ Finset.Iio i := Finset.mem_Iio.mpr hj
  rw [kernelRowObj_def, kernelRowObj_def, ← Finset.add_sum_erase _ _ hjmem,
    ← Finset.add_sum_erase _ _ hjmem]
  have hsub : ∑ l ∈ (Finset.Iio i).erase j,
        (Real.log (g i / g l) * Function.update k j v l + psi (Function.update k j v l) / L) * p l =
      ∑ l ∈ (Finset.Iio i).erase j, (Real.log (g i / g l) * k l + psi (k l) / L) * p l :=
    Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
  rw [hsub, Function.update_self]; linarith [mul_le_mul_of_nonneg_right hterm hpj]

private lemma update_kernelRowObj_lt {m : ℕ} {i j : Fin m} (hj : j < i) (p g : Fin m → ℝ)
    (L : ℝ) (k : Fin m → ℝ) (v : ℝ)
    (hterm : Real.log (g i / g j) * v + psi v / L <
      Real.log (g i / g j) * k j + psi (k j) / L) (hpj : 0 < p j) :
    kernelRowObj p g L i (Function.update k j v) < kernelRowObj p g L i k := by
  have hjmem : j ∈ Finset.Iio i := Finset.mem_Iio.mpr hj
  rw [kernelRowObj_def, kernelRowObj_def, ← Finset.add_sum_erase _ _ hjmem,
    ← Finset.add_sum_erase _ _ hjmem]
  have hsub : ∑ l ∈ (Finset.Iio i).erase j,
        (Real.log (g i / g l) * Function.update k j v l + psi (Function.update k j v l) / L) * p l =
      ∑ l ∈ (Finset.Iio i).erase j, (Real.log (g i / g l) * k l + psi (k l) / L) * p l :=
    Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
  rw [hsub, Function.update_self]; linarith [mul_lt_mul_of_pos_right hterm hpj]

/-- Panchenko's characterization of optimal kernel rows whose weighted sum is strictly less than
`1`. -/
theorem optimal_kernel_sum_lt_one_iff {m : ℕ} [NeZero m] {p g : Fin m → ℝ} {L : ℝ}
    {i : Fin m} {k : Fin m → ℝ} (hL : 0 < L) (hp : ∀ j, 0 < p j)
    (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j) (hk : IsOptimalKernelRow p g L i k) :
    (∑ j ∈ Finset.Iio i, k j * p j < 1 ↔
      Real.log (g 0 / g i) < 1 / L ∧
        ∑ j ∈ Finset.Iio i, 2 * L * Real.log (g j / g i) * p j < 1) ∧
    (∑ j ∈ Finset.Iio i, k j * p j < 1 →
      ∀ j < i, k j = 2 * L * Real.log (g j / g i)) := by
  have hk_min := hk.1
  have hk_feas := hk_min.1
  have h_imp_cond : ∑ j ∈ Finset.Iio i, k j * p j < 1 →
      Real.log (g 0 / g i) < 1 / L ∧ ∀ j < i, k j = 2 * L * Real.log (g j / g i) := by
    intro hsum
    have hlog0 : Real.log (g 0 / g i) < 1 / L := by
      by_contra hge
      have hge' : 1 / L ≤ Real.log (g 0 / g i) := not_lt.mp hge
      have hi0 : 0 < i := by
        rcases eq_or_ne i 0 with rfl | hine
        · simp only [div_self (hg_pos 0).ne', Real.log_one] at hge'; linarith [one_div_pos.mpr hL]
        · exact Fin.pos_iff_ne_zero.mpr hine
      let d : ℝ := (1 - ∑ j ∈ Finset.Iio i, k j * p j) / p 0
      have hd_pos : 0 < d := div_pos (sub_pos.mpr hsum) (hp 0)
      let k' : Fin m → ℝ := Function.update k 0 (k 0 + d)
      have hdp : d * p 0 = 1 - ∑ j ∈ Finset.Iio i, k j * p j := div_mul_cancel₀ _ (hp 0).ne'
      have hsum_k' : ∑ j ∈ Finset.Iio i, k' j * p j = 1 := by
        dsimp [k']; rw [update_sum_Iio_eq hi0 k p (k 0 + d)]; linarith
      have hk'_feas : IsFeasibleKernelRow p i k' := ⟨fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0; dsimp [k']; rw [Function.update_self]; linarith [hk_feas.1 0 hi0]
        · simpa [k', hj0] using hk_feas.1 j hj, hsum_k'.le⟩
      have hobj_le : kernelRowObj p g L i k' ≤ kernelRowObj p g L i k :=
        update_kernelRowObj_le hi0 p g L k (k 0 + d) (by
          rw [log_div_eq_neg (hg_pos i) (hg_pos 0)]
          exact rowTerm_antitone_of_le hL hge' (by linarith)) (hp 0).le
      linarith [hk.2 k' ⟨hk'_feas, fun k'' hk'' => hobj_le.trans (hk_min.2 k'' hk'')⟩]
    refine ⟨hlog0, fun j hj => ?_⟩
    have haj_lt : Real.log (g j / g i) < 1 / L :=
      (Real.log_le_log (div_pos (hg_pos j) (hg_pos i))
        (div_le_div_of_nonneg_right (hg_anti (Fin.zero_le j)) (hg_pos i).le)).trans_lt hlog0
    have haj_nonneg : 0 ≤ Real.log (g j / g i) :=
      Real.log_nonneg ((one_le_div (hg_pos i)).mpr (hg_anti hj.le))
    let x0 : ℝ := 2 * L * Real.log (g j / g i)
    have hx0_nonneg : 0 ≤ x0 := by positivity
    rcases lt_trichotomy (k j) x0 with hlt | heq | hgt
    · exfalso
      let d : ℝ := min (x0 - k j) ((1 - ∑ l ∈ Finset.Iio i, k l * p l) / p j)
      have hd_pos : 0 < d := lt_min (sub_pos.mpr hlt) (div_pos (sub_pos.mpr hsum) (hp j))
      let k' : Fin m → ℝ := Function.update k j (k j + d)
      have hdp : d * p j ≤ 1 - ∑ l ∈ Finset.Iio i, k l * p l :=
        (le_div_iff₀ (hp j)).mp (min_le_right _ _)
      have hk'_feas : IsFeasibleKernelRow p i k' := ⟨fun l hl => by
        by_cases hlj : l = j
        · subst hlj; dsimp [k']; rw [Function.update_self]; linarith [hk_feas.1 l hl]
        · simpa [k', hlj] using hk_feas.1 l hl,
        by dsimp [k']; rw [update_sum_Iio_eq hj k p (k j + d)]; linarith⟩
      exact not_le_of_gt (update_kernelRowObj_lt hj p g L k (k j + d) (by
        rw [log_div_eq_neg (hg_pos i) (hg_pos j)]
        exact rowTerm_strictAntiOn_le hL haj_lt (by linarith)
          (by linarith [min_le_left (x0 - k j) ((1 - ∑ l ∈ Finset.Iio i, k l * p l) / p j)]))
        (hp j)) (hk_min.2 k' hk'_feas)
    · exact heq
    · exfalso
      let k' : Fin m → ℝ := Function.update k j x0
      have hk'_feas : IsFeasibleKernelRow p i k' := ⟨fun l hl => by
        by_cases hlj : l = j
        · subst hlj; simpa [k'] using hx0_nonneg
        · simpa [k', hlj] using hk_feas.1 l hl, by
        dsimp [k']; rw [update_sum_Iio_eq hj k p x0]
        have hx0_le : x0 * p j ≤ k j * p j := mul_le_mul_of_nonneg_right hgt.le (hp j).le
        linarith [hk_feas.2]⟩
      exact not_le_of_gt (update_kernelRowObj_lt hj p g L k x0 (by
        rw [log_div_eq_neg (hg_pos i) (hg_pos j)]
        exact rowTerm_strict_of_ne hL haj_lt hgt.ne') (hp j)) (hk_min.2 k' hk'_feas)
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => (h_imp_cond h).2⟩
  · obtain ⟨hlog0, heq⟩ := h_imp_cond h
    have hsum_eq : ∑ j ∈ Finset.Iio i, 2 * L * Real.log (g j / g i) * p j =
        ∑ j ∈ Finset.Iio i, k j * p j :=
      Finset.sum_congr rfl fun j hj => by rw [heq j (Finset.mem_Iio.mp hj)]
    exact ⟨hlog0, by linarith⟩
  · rintro ⟨hlog0, hsum2⟩
    let k0 : Fin m → ℝ := fun j => 2 * L * Real.log (g j / g i)
    have hk0_feas : IsFeasibleKernelRow p i k0 := ⟨fun j hj => by
      have hnonneg := Real.log_nonneg ((one_le_div (hg_pos i)).mpr (hg_anti hj.le))
      positivity, hsum2.le⟩
    have hobj_k_le := hk_min.2 k0 hk0_feas
    have hterm_le : ∀ j ∈ Finset.Iio i,
        (Real.log (g i / g j) * k0 j + psi (k0 j) / L) * p j ≤
          (Real.log (g i / g j) * k j + psi (k j) / L) * p j := fun j _ => by
      have haj_le := Real.log_le_log (div_pos (hg_pos j) (hg_pos i))
        (div_le_div_of_nonneg_right (hg_anti (Fin.zero_le j)) (hg_pos i).le)
      refine mul_le_mul_of_nonneg_right ?_ (hp j).le
      rw [log_div_eq_neg (hg_pos i) (hg_pos j)]
      exact rowTerm_min_at_twoL hL (haj_le.trans_lt hlog0)
    have hk_eq : ∀ j ∈ Finset.Iio i, k j = k0 j := fun j hj => by
      by_contra hne
      have haj_le := Real.log_le_log (div_pos (hg_pos j) (hg_pos i))
        (div_le_div_of_nonneg_right (hg_anti (Fin.zero_le j)) (hg_pos i).le)
      have hlt_j : (Real.log (g i / g j) * k0 j + psi (k0 j) / L) * p j <
          (Real.log (g i / g j) * k j + psi (k j) / L) * p j := by
        refine mul_lt_mul_of_pos_right ?_ (hp j)
        rw [log_div_eq_neg (hg_pos i) (hg_pos j)]
        exact rowTerm_strict_of_ne hL (haj_le.trans_lt hlog0) hne
      exact not_le_of_gt (Finset.sum_lt_sum hterm_le ⟨j, hj, hlt_j⟩) hobj_k_le
    have hsum_eq : ∑ j ∈ Finset.Iio i, k j * p j = ∑ j ∈ Finset.Iio i, k0 j * p j :=
      Finset.sum_congr rfl fun j hj => by rw [hk_eq j hj]
    linarith

end KernelOptimization

end Papers.arxiv_math_0405341
