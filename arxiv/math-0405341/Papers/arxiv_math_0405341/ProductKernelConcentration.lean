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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_math_0405341.KernelRow

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Prod.Lex.Basic
import Papers.arxiv_math_0405341.KernelInequality
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Talagrand's Product-Space Concentration Inequality via the Kernel Method

This module formalizes Section 1 of Panchenko's paper (`arXiv:math/0405341`), defining the
coordinate disagreement sets $\mathcal{C}_i$, the coordinate Radon–Nikodym derivatives $d_i$ via
`MeasureTheory.Measure.rnDeriv`, the measure distance $m(\nu, x)$, and the set distance $m(A, x)$,
and proving Theorem 1 for $L \ge 1.12$ on finite positive-atom product probability spaces.

Note on source notation: `tal.tex` (lines 142 and 151–152) swaps $\mu$ and $\nu$ by a notation
typo in the prose description of $d_i$; the mathematical objects throughout Section 1 and Section 2
use the restriction of $\nu$ to $\mathcal{C}_i$, pushed forward along $y \mapsto y_i$,
differentiated with respect to the base measure $\mu$.

## Main declarations

- `disagreeSet`: the coordinate disagreement set $\mathcal{C}_i = \{y \mid y_i \neq x_i\}$.
- `coordRadonNikodym`: the Radon–Nikodym derivative $d_i$ of the pushforward of
  $\nu|_{\mathcal{C}_i}$ along $y \mapsto y_i$ with respect to $\mu$, together with
  `coordRadonNikodym_eq_zero_of_eq`, `coordRadonNikodym_eq_div_of_ne`, and
  `integral_coordRadonNikodym_mul`.
- `measureTalagrandDist` and `setTalagrandDist`: $m(\nu, x)$ and $m(A, x)$.
- `integral_exp_setTalagrandDist_div_le`: exponential concentration bound for $L \ge 1.12$.
- `productKernelConcentration_witness_bool_two`: explicit nontrivial `Bool × Bool` witness
  verifying the product inequality and non-degeneracy of $m(A, x)$.

## Source correspondence

- Definitions of $\mathcal{C}_i$, $d_i$, $m(\nu, x)$, $m(A, x)$: Section 1 (`tal.tex`,
  lines 138–168).
- Theorem 1 ($\int \exp(m(A, x) / L)\,dP(x) \le 1 / P(A)$ for $L \ge 1.12$): Section 1 (`tal.tex`,
  lines 169–177).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_math_0405341

open MeasureTheory
open scoped BigOperators ENNReal

section Definitions

/-- The coordinate disagreement set $\mathcal{C}_i(x) = \{y : \mathrm{Fin}\;n \to \Omega \mid
y_i \neq x_i\}$. -/
@[expose] def disagreeSet {Ω : Type*} {n : ℕ} (x : Fin n → Ω) (i : Fin n) : Set (Fin n → Ω) :=
  {y | y i ≠ x i}

/-- Definitional unfolding of `disagreeSet`. -/
lemma disagreeSet_def {Ω : Type*} {n : ℕ} (x : Fin n → Ω) (i : Fin n) :
    disagreeSet x i = {y | y i ≠ x i} := rfl

/-- Membership characterization for `disagreeSet`. -/
@[simp, grind =] lemma mem_disagreeSet_iff {Ω : Type*} {n : ℕ} {x y : Fin n → Ω} {i : Fin n} :
    y ∈ disagreeSet x i ↔ y i ≠ x i := Iff.rfl

/-- Measurability of `disagreeSet x i` when singletons in `Ω` are measurable. -/
lemma measurableSet_disagreeSet {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {n : ℕ} (x : Fin n → Ω) (i : Fin n) : MeasurableSet (disagreeSet x i) :=
  (measurableSet_singleton (x i)).compl.preimage (measurable_pi_apply i)

/-- The coordinate Radon–Nikodym derivative `d_i` of the image of `ν` restricted to
`disagreeSet x i` under the projection `y ↦ y i`, taken with respect to `μ`. -/
@[expose] noncomputable def coordRadonNikodym {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) (i : Fin n) (ω : Ω) : ℝ :=
  (((ν.restrict (disagreeSet x i)).map (fun y ↦ y i)).rnDeriv μ ω).toReal

/-- Definitional unfolding of `coordRadonNikodym`. -/
lemma coordRadonNikodym_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) (i : Fin n) (ω : Ω) :
    coordRadonNikodym μ ν x i ω =
      (((ν.restrict (disagreeSet x i)).map (fun y ↦ y i)).rnDeriv μ ω).toReal := rfl

/-- Nonnegativity of `coordRadonNikodym`. -/
lemma coordRadonNikodym_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) (i : Fin n) (ω : Ω) :
    0 ≤ coordRadonNikodym μ ν x i ω :=
  ENNReal.toReal_nonneg

/-- Measurability of `coordRadonNikodym μ ν x i`. -/
lemma measurable_coordRadonNikodym {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) (i : Fin n) :
    Measurable (coordRadonNikodym μ ν x i) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Panchenko's measure-based coordinate distance $m(\nu, x) = \sum_{i < n} \int \psi(d_i)\,d\mu$.
-/
@[expose] noncomputable def measureTalagrandDist {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) : ℝ :=
  ∑ i : Fin n, ∫ ω, psi (coordRadonNikodym μ ν x i ω) ∂μ

/-- Definitional unfolding of `measureTalagrandDist`. -/
lemma measureTalagrandDist_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) :
    measureTalagrandDist μ ν x =
      ∑ i : Fin n, ∫ ω, psi (coordRadonNikodym μ ν x i ω) ∂μ := rfl

/-- Nonnegativity of `measureTalagrandDist`. -/
lemma measureTalagrandDist_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (ν : Measure (Fin n → Ω)) (x : Fin n → Ω) :
    0 ≤ measureTalagrandDist μ ν x :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ psi_nonneg _

/-- Panchenko's set-based distance
$m(A, x) = \inf \{m(\nu, x) \mid \nu\text{ prob.},\ \nu(A) = 1\}$. -/
@[expose] noncomputable def setTalagrandDist {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Set (Fin n → Ω)) (x : Fin n → Ω) : ℝ :=
  sInf {r : ℝ | ∃ ν : Measure (Fin n → Ω), IsProbabilityMeasure ν ∧ ν A = 1 ∧
    r = measureTalagrandDist μ ν x}

/-- Definitional unfolding of `setTalagrandDist`. -/
lemma setTalagrandDist_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (A : Set (Fin n → Ω)) (x : Fin n → Ω) :
    setTalagrandDist μ A x =
      sInf {r : ℝ | ∃ ν : Measure (Fin n → Ω), IsProbabilityMeasure ν ∧ ν A = 1 ∧
        r = measureTalagrandDist μ ν x} := rfl

/-- Nonnegativity of `setTalagrandDist`. -/
lemma setTalagrandDist_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (A : Set (Fin n → Ω)) (x : Fin n → Ω) : 0 ≤ setTalagrandDist μ A x := by
  rw [setTalagrandDist_def]
  by_cases hne : {r : ℝ | ∃ ν : Measure (Fin n → Ω), IsProbabilityMeasure ν ∧ ν A = 1 ∧
      r = measureTalagrandDist μ ν x}.Nonempty
  · exact le_csInf hne fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ measureTalagrandDist_nonneg _ _ _
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- Every probability measure supported on `A` gives an upper bound on `setTalagrandDist μ A x`. -/
lemma setTalagrandDist_le_measureTalagrandDist {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) {A : Set (Fin n → Ω)} {ν : Measure (Fin n → Ω)} [IsProbabilityMeasure ν]
    (hνA : ν A = 1) (x : Fin n → Ω) :
    setTalagrandDist μ A x ≤ measureTalagrandDist μ ν x := by
  rw [setTalagrandDist_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ measureTalagrandDist_nonneg _ _ _⟩
    ⟨ν, inferInstance, hνA, rfl⟩

/-- If `x ∈ A`, then `setTalagrandDist μ A x = 0` (witnessed by `Measure.dirac x`). -/
@[simp, grind =] lemma setTalagrandDist_of_mem {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {n : ℕ} (μ : Measure Ω) {A : Set (Fin n → Ω)} {x : Fin n → Ω}
    (hx : x ∈ A) :
    setTalagrandDist μ A x = 0 := by
  refine le_antisymm ?_ (setTalagrandDist_nonneg μ A x)
  have hdirA : Measure.dirac x A = 1 := Measure.dirac_apply_of_mem hx
  refine (setTalagrandDist_le_measureTalagrandDist μ hdirA x).trans_eq ?_
  rw [measureTalagrandDist_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hdir0 : (Measure.dirac x) (disagreeSet x i) = 0 := by
    rw [Measure.dirac_apply' x (measurableSet_disagreeSet x i)]; simp
  have hrest : (Measure.dirac x).restrict (disagreeSet x i) = 0 :=
    Measure.restrict_eq_zero.mpr hdir0
  have hrn : ((0 : Measure Ω).rnDeriv μ) =ᵐ[μ] 0 := Measure.rnDeriv_zero μ
  have hae : (fun ω ↦ psi (coordRadonNikodym μ (Measure.dirac x) x i ω)) =ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [hrn] with ω hω
    have hpt : ((0 : Measure Ω).rnDeriv μ ω) = 0 := hω
    simp [coordRadonNikodym_def, hrest, hpt]
  rw [integral_congr_ae hae, integral_zero]

/-- `setTalagrandDist` is antitone in `A`. -/
lemma setTalagrandDist_antitone {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    {A B : Set (Fin n → Ω)} (hAB : A ⊆ B) (hA : A.Nonempty) (x : Fin n → Ω) :
    setTalagrandDist μ B x ≤ setTalagrandDist μ A x := by
  rw [setTalagrandDist_def, setTalagrandDist_def]
  rcases hA with ⟨y, hy⟩
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ measureTalagrandDist_nonneg _ _ _⟩
    ⟨measureTalagrandDist μ (Measure.dirac y) x, Measure.dirac y, inferInstance,
      Measure.dirac_apply_of_mem hy, rfl⟩ ?_
  rintro r ⟨ν, hνP, hνA, rfl⟩
  have hνB : ν B = 1 := le_antisymm prob_le_one (hνA ▸ measure_mono hAB)
  exact ⟨ν, hνP, hνB, rfl⟩

end Definitions

section FiniteRadonNikodym

private lemma absolutelyContinuous_of_atom_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ σ : Measure Ω} (hμ_pos : ∀ ω, 0 < μ {ω}) : σ ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
    (hμ_pos ω).ne' (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hω)).trans_eq hs0)
      zero_le)
  simp [hs_empty]

private lemma ae_eq_iff_eq_of_atom_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ_pos : ∀ ω, 0 < μ {ω}) {α : Type*} {f g : Ω → α} :
    f =ᵐ[μ] g ↔ ∀ ω, f ω = g ω := by
  constructor
  · intro hae ω
    by_contra hne
    have h0 : μ {z | f z ≠ g z} = 0 := ae_iff.mp hae
    exact (hμ_pos ω).ne'
      (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans_eq h0) zero_le)
  · exact fun h ↦ Filter.Eventually.of_forall h

private lemma coordRadonNikodym_eq_of_fintype_aux {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ} (ν : Measure (Fin n → Ω))
    (x : Fin n → Ω) (i : Fin n) (ω : Ω) :
    coordRadonNikodym μ ν x i ω = if ω = x i then 0 else ν.real {y | y i = ω} / μ.real {ω} := by
  let σ : Measure Ω := (ν.restrict (disagreeSet x i)).map (fun y ↦ y i)
  let f : Ω → ℝ≥0∞ := fun ω' ↦ if ω' = x i then 0 else ν {y | y i = ω'} / μ {ω'}
  have hσ_eq : σ = μ.withDensity f := by
    refine Measure.ext_of_singleton fun ω' ↦ ?_
    have hσ_sing : σ {ω'} = (ν.restrict (disagreeSet x i)) ((fun y : Fin n → Ω ↦ y i) ⁻¹' {ω'}) :=
      Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton ω')
    have hpre : ((fun y : Fin n → Ω ↦ y i) ⁻¹' {ω'}) = {y | y i = ω'} := rfl
    have hmeas_pre : MeasurableSet ({y : Fin n → Ω | y i = ω'}) :=
      (measurableSet_singleton ω').preimage (measurable_pi_apply i)
    rw [hσ_sing, hpre, Measure.restrict_apply hmeas_pre,
      withDensity_apply f (measurableSet_singleton ω'), lintegral_singleton]
    by_cases hω' : ω' = x i
    · have hinter : {y : Fin n → Ω | y i = ω'} ∩ disagreeSet x i = ∅ := by
        ext y; simp [hω']
      rw [hinter]
      simp [f, hω']
    · have hinter : {y : Fin n → Ω | y i = ω'} ∩ disagreeSet x i = {y | y i = ω'} := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_disagreeSet_iff,
          and_iff_left_iff_imp]; intro hy; rw [hy]; exact hω'
      rw [hinter]
      simp only [f, hω', ↓reduceIte]
      exact (ENNReal.div_mul_cancel (hμ_pos ω').ne' (measure_ne_top μ {ω'})).symm
  have hrn : σ.rnDeriv μ =ᵐ[μ] f := by
    rw [hσ_eq]; exact Measure.rnDeriv_withDensity μ (measurable_of_finite f)
  have hrn_pt : σ.rnDeriv μ ω = f ω := (ae_eq_iff_eq_of_atom_pos hμ_pos).mp hrn ω
  rw [coordRadonNikodym_def, show (((ν.restrict (disagreeSet x i)).map (fun y ↦ y i)).rnDeriv μ ω) =
    σ.rnDeriv μ ω from rfl, hrn_pt]
  dsimp [f]
  split_ifs with h
  · simp
  · rw [ENNReal.toReal_div, measureReal_def, measureReal_def]

/-- On a finite positive-atom space, `coordRadonNikodym μ ν x i` vanishes at `x i`. -/
@[simp] lemma coordRadonNikodym_eq_zero_of_eq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ} (ν : Measure (Fin n → Ω))
    (x : Fin n → Ω) (i : Fin n) :
    coordRadonNikodym μ ν x i (x i) = 0 := by
  classical
  simp [coordRadonNikodym_eq_of_fintype_aux μ hμ_pos ν x i (x i)]

/-- On a finite positive-atom space, `coordRadonNikodym μ ν x i ω` equals
`ν.real {y | y i = ω} / μ.real {ω}` whenever `ω ≠ x i`. -/
lemma coordRadonNikodym_eq_div_of_ne {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ} (ν : Measure (Fin n → Ω))
    (x : Fin n → Ω) (i : Fin n) {ω : Ω} (hω : ω ≠ x i) :
    coordRadonNikodym μ ν x i ω = ν.real {y | y i = ω} / μ.real {ω} := by
  classical
  simp [coordRadonNikodym_eq_of_fintype_aux μ hμ_pos ν x i ω, hω]

/-- Radon–Nikodym integral identity:
$\int_{\mathcal{C}_i} g(y_i)\,d\nu(y) = \int_{\Omega} g(\omega) d_i(\omega)\,d\mu(\omega)$. -/
lemma integral_coordRadonNikodym_mul {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ} (ν : Measure (Fin n → Ω)) [IsFiniteMeasure ν]
    (x : Fin n → Ω) (i : Fin n) (g : Ω → ℝ) :
    ∫ y in disagreeSet x i, g (y i) ∂ν = ∫ ω, g ω * coordRadonNikodym μ ν x i ω ∂μ := by
  let σ : Measure Ω := (ν.restrict (disagreeSet x i)).map (fun y ↦ y i)
  have hσμ : σ ≪ μ := absolutelyContinuous_of_atom_pos hμ_pos
  have hmap : ∫ y in disagreeSet x i, g (y i) ∂ν = ∫ ω, g ω ∂σ :=
    (integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable).symm
  rw [hmap, ← integral_toReal_rnDeriv_mul hσμ]
  congr 1; ext ω
  rw [coordRadonNikodym_def, mul_comm]

end FiniteRadonNikodym

section Theorem1

private lemma measureReal_pi_singleton {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → Ω) :
    (Measure.pi fun _ : Fin n ↦ μ).real {x} = ∏ i : Fin n, μ.real {x i} := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

private lemma pi_singleton_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ}
    (x : Fin n → Ω) :
    0 < (Measure.pi fun _ : Fin n ↦ μ).real {x} := by
  rw [measureReal_def]
  have hne : (Measure.pi fun _ : Fin n ↦ μ) {x} ≠ 0 := by
    rw [Measure.pi_singleton]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hμ_pos (x i)).ne'
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

private lemma measureReal_pi_pos_of_nonempty {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ}
    {A : Set (Fin n → Ω)} (hA : A.Nonempty) :
    0 < (Measure.pi fun _ : Fin n ↦ μ).real A := by
  rcases hA with ⟨x, hx⟩
  exact (pi_singleton_pos μ hμ_pos x).trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hx))

private lemma measureReal_pi_succ_eq_sum_slice {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (A : Set (Fin (n + 1) → Ω)) :
    let _ := Fintype.ofFinite Ω
    (Measure.pi fun _ : Fin (n + 1) ↦ μ).real A =
      ∑ ω : Ω, μ.real {ω} * (Measure.pi fun _ : Fin n ↦ μ).real {y | Fin.cons ω y ∈ A} := by
  classical
  let _ := Fintype.ofFinite Ω
  let P_n := Measure.pi fun _ : Fin n ↦ μ
  let P_s := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hA_meas : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite A)
  have hP_s : P_s.real A = ∫ x, A.indicator (1 : (Fin (n + 1) → Ω) → ℝ) x ∂P_s := by
    rw [integral_indicator_one hA_meas]
  rw [hP_s]
  have hint : Integrable
      (fun p : Ω × (Fin n → Ω) ↦ A.indicator (1 : (Fin (n + 1) → Ω) → ℝ) (Fin.cons p.1 p.2))
      (μ.prod P_n) :=
    Measure.integrable_comp_finCons_of_abs_le μ (measurable_of_finite _) (K := 1) fun x ↦ by
      by_cases hx : x ∈ A <;> simp [hx]
  rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons μ _ hint,
    integral_fintype (Integrable.of_finite)]
  have hinner : ∀ y : Fin n → Ω,
      ∫ ω, A.indicator (1 : (Fin (n + 1) → Ω) → ℝ) (Fin.cons ω y) ∂μ =
        ∑ ω : Ω, μ.real {ω} * A.indicator (1 : (Fin (n + 1) → Ω) → ℝ) (Fin.cons ω y) :=
    fun y ↦ by
      rw [integral_fintype (Integrable.of_finite)]
      exact Finset.sum_congr rfl fun ω _ ↦ by simp [smul_eq_mul]
  simp_rw [hinner, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hs_meas : MeasurableSet {y : Fin n → Ω | Fin.cons ω y ∈ A} :=
    Set.Finite.measurableSet (Set.toFinite _)
  have hPn_s : P_n.real {y : Fin n → Ω | Fin.cons ω y ∈ A} =
      ∫ y, ({y : Fin n → Ω | Fin.cons ω y ∈ A}).indicator (1 : (Fin n → Ω) → ℝ) y ∂P_n := by
    rw [integral_indicator_one hs_meas]
  rw [hPn_s, integral_fintype (Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [smul_eq_mul]
  (by_cases hy : Fin.cons ω y ∈ A <;> simp [hy]); ring

private lemma sorted_equiv_of_finset {Ω : Type*} [Fintype Ω] (S : Finset Ω) (g_val : Ω → ℝ) :
    ∃ e : Fin (Fintype.card Ω) ≃ Ω,
      (∀ i : Fin (Fintype.card Ω), (i : ℕ) < S.card ↔ e i ∈ S) ∧
      Antitone (fun j : Fin S.card ↦
        g_val (e ⟨j.1, lt_of_lt_of_le j.2 (Finset.card_le_univ S)⟩)) := by
  classical
  let m := Fintype.card Ω
  let r := S.card
  let e0 : Ω ≃ Fin m := Fintype.equivFin Ω
  let key : Ω → ℝᵒᵈ ×ₗ Fin m := fun ω ↦ toLex (OrderDual.toDual (g_val ω), e0 ω)
  have hkey_inj : Function.Injective key := fun a b hab ↦ by
    have h1 := congrArg ofLex hab
    exact e0.injective (congrArg Prod.snd h1)
  let Kpos := S.image key
  have hKpos_card : Kpos.card = r := Finset.card_image_of_injective S hkey_inj
  let isopos : Fin r ≃o Kpos := Kpos.orderIsoOfFin hKpos_card
  let Kneg := (Finset.univ \ S).image key
  have hKneg_card : Kneg.card = m - r := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ]
  let isoneg : Fin (m - r) ≃o Kneg := Kneg.orderIsoOfFin hKneg_card
  have hpos_ex : ∀ j : Fin r, ∃ ω ∈ S, key ω = (isopos j).1 :=
    fun j ↦ Finset.mem_image.mp (Finset.coe_mem (isopos j))
  let ωpos : Fin r → Ω := fun j ↦ Classical.choose (hpos_ex j)
  have hωpos_mem : ∀ j : Fin r, ωpos j ∈ S := fun j ↦ (Classical.choose_spec (hpos_ex j)).1
  have hωpos_key : ∀ j : Fin r, key (ωpos j) = (isopos j).1 :=
    fun j ↦ (Classical.choose_spec (hpos_ex j)).2
  have hneg_ex : ∀ j : Fin (m - r), ∃ ω ∈ Finset.univ \ S, key ω = (isoneg j).1 :=
    fun j ↦ Finset.mem_image.mp (Finset.coe_mem (isoneg j))
  let ωneg : Fin (m - r) → Ω := fun j ↦ Classical.choose (hneg_ex j)
  have hωneg_mem : ∀ j : Fin (m - r), ωneg j ∉ S :=
    fun j ↦ (Finset.mem_sdiff.mp (Classical.choose_spec (hneg_ex j)).1).2
  have hωneg_key : ∀ j : Fin (m - r), key (ωneg j) = (isoneg j).1 :=
    fun j ↦ (Classical.choose_spec (hneg_ex j)).2
  let f : Fin m → Ω := fun i ↦
    if hi : (i : ℕ) < r then ωpos ⟨i.1, hi⟩
    else ωneg ⟨i.1 - r, by have := i.2; omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : (a : ℕ) < r <;> by_cases hb : (b : ℕ) < r
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hk := congrArg key hab
      rw [hωpos_key, hωpos_key] at hk
      have heq := isopos.injective (Subtype.ext hk)
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · exfalso; simp only [f, ha, hb, ↓reduceDIte] at hab
      exact hωneg_mem _ (hab ▸ hωpos_mem _)
    · exfalso; simp only [f, ha, hb, ↓reduceDIte] at hab
      exact hωneg_mem _ (hab.symm ▸ hωpos_mem _)
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hk := congrArg key hab
      rw [hωneg_key, hωneg_key] at hk
      have heq := isoneg.injective (Subtype.ext hk)
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [m]⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · dsimp [Equiv.ofBijective, f]
    split_ifs with hi
    · exact ⟨fun _ ↦ hωpos_mem _, fun _ ↦ hi⟩
    · exact ⟨fun hlt ↦ absurd hlt hi, fun hmem ↦ absurd hmem (hωneg_mem _)⟩
  · have ha : (a : ℕ) < r := a.isLt
    have hb : (b : ℕ) < r := b.isLt
    simp only [Equiv.ofBijective_apply, f, ha, hb, ↓reduceDIte]
    have hle : key (ωpos a) ≤ key (ωpos b) := by
      rw [hωpos_key, hωpos_key]
      exact isopos.monotone hab
    rw [show key (ωpos a) = toLex (OrderDual.toDual (g_val (ωpos a)), e0 (ωpos a)) from rfl,
      show key (ωpos b) = toLex (OrderDual.toDual (g_val (ωpos b)), e0 (ωpos b)) from rfl] at hle
    rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
    · exact (OrderDual.toDual_lt_toDual.mp hlt).le
    · exact (OrderDual.toDual.injective heq).ge

private lemma measurable_fin_cons {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ω : Ω) :
    Measurable
      (Fin.cons (α := fun _ : Fin (n + 1) ↦ Ω) ω : (Fin n → Ω) → Fin (n + 1) → Ω) :=
  measurable_pi_iff.mpr (Fin.cases measurable_const measurable_pi_apply)

private lemma coordRadonNikodym_mixture_zero {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n r : ℕ} (e : Fin (Fintype.card Ω) ≃ Ω)
    (hrm : r ≤ Fintype.card Ω) (lam : Fin r → ℝ) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : ∑ j, lam j = 1) (νj : Fin r → Measure (Fin n → Ω))
    [∀ j, IsProbabilityMeasure (νj j)] (x₀ : Ω) (y : Fin n → Ω) :
    let ν : Measure (Fin (n + 1) → Ω) :=
      Measure.sum fun j : Fin r ↦ ENNReal.ofReal (lam j) •
        (νj j).map (Fin.cons (α := fun _ ↦ Ω) (e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩))
    IsProbabilityMeasure ν ∧
    (∀ ω : Ω, coordRadonNikodym μ ν (Fin.cons (α := fun _ ↦ Ω) x₀ y) 0 ω =
      if ω = x₀ then 0 else
        (∑ j : Fin r, if e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = ω then lam j else 0) /
          μ.real {ω}) ∧
    (∀ k : Fin n, ∀ ω : Ω,
      coordRadonNikodym μ ν (Fin.cons (α := fun _ ↦ Ω) x₀ y) k.succ ω =
        ∑ j : Fin r, lam j * coordRadonNikodym μ (νj j) y k ω) := by
  let ωj : Fin r → Ω := fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩
  let ν : Measure (Fin (n + 1) → Ω) :=
    Measure.sum fun j : Fin r ↦
      ENNReal.ofReal (lam j) • (νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))
  have hν_univ : ν Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hterm : ∀ j : Fin r,
        (ENNReal.ofReal (lam j) • (νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))) Set.univ =
          ENNReal.ofReal (lam j) := fun j ↦ by
      rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_fin_cons n (ωj j))
        MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hlam_nn j, hlam_sum,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_real : ∀ s : Set (Fin (n + 1) → Ω), MeasurableSet s →
      ν.real s = ∑ j : Fin r, lam j * ((νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))).real s :=
    fun s hs ↦ by
      rw [measureReal_def, Measure.sum_apply _ hs, tsum_fintype]
      have hlt : ∀ j : Fin r,
          (ENNReal.ofReal (lam j) • (νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))) s ≠ ⊤ :=
        fun j ↦ by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      rw [ENNReal.toReal_sum fun j _ ↦ hlt j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hlam_nn j),
        measureReal_def]
  refine ⟨⟨hν_univ⟩, fun ω ↦ ?_, fun k ω ↦ ?_⟩
  · by_cases hω : ω = x₀
    · have h0 : ω = (Fin.cons (α := fun _ : Fin (n + 1) ↦ Ω) x₀ y) 0 := hω
      rw [h0, coordRadonNikodym_eq_zero_of_eq μ hμ_pos ν]
      simp
    · have h0 : ω ≠ (Fin.cons (α := fun _ ↦ Ω) x₀ y) 0 := by simp [hω]
      simp only [hω, ↓reduceIte]
      rw [coordRadonNikodym_eq_div_of_ne μ hμ_pos ν (Fin.cons x₀ y) 0 h0]
      have hm : MeasurableSet {z : Fin (n + 1) → Ω | z 0 = ω} :=
        (measurableSet_singleton ω).preimage (measurable_pi_apply 0)
      rw [hν_real _ hm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmap : ((νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))).real
            {z : Fin (n + 1) → Ω | z 0 = ω} =
          (νj j).real (Fin.cons (α := fun _ ↦ Ω) (ωj j) ⁻¹' {z : Fin (n + 1) → Ω | z 0 = ω}) := by
        rw [measureReal_def, Measure.map_apply (measurable_fin_cons n (ωj j)) hm, measureReal_def]
      rw [hmap]
      by_cases heq : ωj j = ω
      · have heq' : e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = ω := heq
        have hpre : (Fin.cons (α := fun _ ↦ Ω) (ωj j) ⁻¹'
            {z : Fin (n + 1) → Ω | z 0 = ω}) = Set.univ := by
          ext u; simp [heq]
        rw [hpre, probReal_univ, mul_one]; simp [heq']
      · have heq' : e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ ≠ ω := heq
        have hpre : (Fin.cons (α := fun _ ↦ Ω) (ωj j) ⁻¹'
            {z : Fin (n + 1) → Ω | z 0 = ω}) = ∅ := by
          ext u; simp [heq]
        rw [hpre, measureReal_empty, mul_zero]; simp [heq']
  · by_cases hω : ω = y k
    · have hk : ω = (Fin.cons (α := fun _ : Fin (n + 1) ↦ Ω) x₀ y) k.succ := hω
      rw [hk, coordRadonNikodym_eq_zero_of_eq μ hμ_pos ν]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hkk : (Fin.cons (α := fun _ : Fin (n + 1) ↦ Ω) x₀ y) k.succ = y k := rfl
      rw [hkk, coordRadonNikodym_eq_zero_of_eq μ hμ_pos (νj j) y k, mul_zero]
    · have hk : ω ≠ (Fin.cons (α := fun _ ↦ Ω) x₀ y) k.succ := by simp [hω]
      rw [coordRadonNikodym_eq_div_of_ne μ hμ_pos ν (Fin.cons x₀ y) k.succ hk]
      have hm : MeasurableSet {z : Fin (n + 1) → Ω | z k.succ = ω} :=
        (measurableSet_singleton ω).preimage (measurable_pi_apply k.succ)
      rw [hν_real _ hm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coordRadonNikodym_eq_div_of_ne μ hμ_pos (νj j) y k hω]
      have hmap : ((νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))).real
            {z : Fin (n + 1) → Ω | z k.succ = ω} =
          (νj j).real {u : Fin n → Ω | u k = ω} := by
        rw [measureReal_def, Measure.map_apply (measurable_fin_cons n (ωj j)) hm, measureReal_def]
        rfl
      rw [hmap, mul_div_assoc]

private lemma coordZero_mixture_integral_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n r : ℕ} (hrm : r ≤ Fintype.card Ω)
    (e : Fin (Fintype.card Ω) ≃ Ω) (lam_row : Fin r → ℝ) (ν : Measure (Fin (n + 1) → Ω))
    (i : Fin (Fintype.card Ω)) (y : Fin n → Ω)
    (hd0 : ∀ ω : Ω, coordRadonNikodym μ ν (Fin.cons (α := fun _ ↦ Ω) (e i) y) 0 ω =
      if ω = e i then 0 else
        (∑ j : Fin r, if e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = ω then lam_row j else 0) /
          μ.real {ω}) :
    (∫ ω, psi (coordRadonNikodym μ ν (Fin.cons (α := fun _ ↦ Ω) (e i) y) 0 ω) ∂μ) =
      ∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
        μ.real {e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩} *
          psi (lam_row j / μ.real {e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩}) := by
  rw [integral_fintype (Integrable.of_finite)]
  simp only [smul_eq_mul]
  rw [← Fintype.sum_equiv e
    (fun a : Fin (Fintype.card Ω) ↦
      μ.real {e a} * psi (coordRadonNikodym μ ν (Fin.cons (e i) y) 0 (e a)))
    (fun ω : Ω ↦ μ.real {ω} * psi (coordRadonNikodym μ ν (Fin.cons (e i) y) 0 ω))
    fun _ ↦ rfl]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (Fintype.card Ω)))
    (fun a ↦ (a : ℕ) < r)]
  have htail0 : ∑ a ∈ Finset.univ.filter (fun a : Fin (Fintype.card Ω) ↦ ¬ (a : ℕ) < r),
      μ.real {e a} * psi (coordRadonNikodym μ ν (Fin.cons (e i) y) 0 (e a)) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hna := (Finset.mem_filter.mp ha).2
    have hd : coordRadonNikodym μ ν (Fin.cons (e i) y) 0 (e a) = 0 := by
      rw [hd0 (e a)]
      have hsum0 : ∑ j : Fin r,
          (if e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = e a then lam_row j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ ≠ e a := fun h ↦ by
            have hval := congrArg Fin.val (e.injective h)
            exact hna (by simpa using hval ▸ j.2)
          simp [hne]
      rw [hsum0, zero_div, ite_self]
    simp [hd]
  rw [htail0, add_zero]
  refine Finset.sum_bij' (fun a ha ↦ ⟨a.1, (Finset.mem_filter.mp ha).2⟩)
    (fun j _ ↦ ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a ha ↦ ?_
  have ha_lt : (a : ℕ) < r := (Finset.mem_filter.mp ha).2
  let ja : Fin r := ⟨a.1, ha_lt⟩
  rw [hd0 (e a)]
  by_cases hai : (a : ℕ) = (i : ℕ)
  · have heai : e a = e i := congrArg e (Fin.ext hai)
    simp only [heai, hai, ↓reduceIte, psi_zero, mul_zero]
  · have heai : e a ≠ e i := fun h ↦ hai (congrArg Fin.val (e.injective h))
    have hsum_single : ∑ j : Fin r,
        (if e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = e a then lam_row j else 0) = lam_row ja := by
      rw [Finset.sum_eq_single ja]
      · simp [ja]
      · intro j _ hne
        have : e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ ≠ e a := fun h ↦ hne (Fin.ext (by
          simpa [ja] using congrArg Fin.val (e.injective h)))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ ja) h
    simp only [heai, hai, ↓reduceIte, hsum_single]
    rfl

private lemma setTalagrandDist_finCons_pointwise_le {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n r : ℕ} (hrm : r ≤ Fintype.card Ω)
    (A : Set (Fin (n + 1) → Ω)) (S_pos : Finset Ω)
    (hS_pos : ∀ ω, ω ∈ S_pos ↔ ({u : Fin n → Ω | Fin.cons ω u ∈ A}).Nonempty)
    (e : Fin (Fintype.card Ω) ≃ Ω)
    (he_mem : ∀ a : Fin (Fintype.card Ω), (a : ℕ) < r ↔ e a ∈ S_pos)
    {L : ℝ} (hLpos : 0 < L) (y : Fin n → Ω) (g : Fin r → ℝ)
    (hg_eq : ∀ j : Fin r, Real.log (1 / g j) =
      setTalagrandDist μ {u : Fin n → Ω | Fin.cons (e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) u ∈ A} y / L)
    (lam_row : Fin r → ℝ) (hlam_nn : ∀ j, 0 ≤ lam_row j) (hlam_sum : ∑ j, lam_row j = 1)
    (i : Fin (Fintype.card Ω)) :
    setTalagrandDist μ A (Fin.cons (e i) y) / L ≤
      ∑ j : Fin r, lam_row j * Real.log (1 / g j) +
        (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
          μ.real {e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩} *
            psi (lam_row j / μ.real {e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩})) / L := by
  classical
  let slice : Ω → Set (Fin n → Ω) := fun ω ↦ {u | Fin.cons ω u ∈ A}
  let ωj : Fin r → Ω := fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' := ε * L
  have hε' : 0 < ε' := mul_pos hε hLpos
  have hchoice : ∀ j : Fin r, ∃ νj : Measure (Fin n → Ω),
      IsProbabilityMeasure νj ∧ νj (slice (ωj j)) = 1 ∧
      measureTalagrandDist μ νj y < setTalagrandDist μ (slice (ωj j)) y + ε' := fun j ↦ by
    have hj_mem : ωj j ∈ S_pos := (he_mem _).mp j.2
    obtain ⟨u0, hu0⟩ := (hS_pos _).mp hj_mem
    let S_set : Set ℝ := {s : ℝ | ∃ ν : Measure (Fin n → Ω), IsProbabilityMeasure ν ∧
      ν (slice (ωj j)) = 1 ∧ s = measureTalagrandDist μ ν y}
    have hne : S_set.Nonempty :=
      ⟨measureTalagrandDist μ (Measure.dirac u0) y, Measure.dirac u0, inferInstance,
        Measure.dirac_apply_of_mem hu0, rfl⟩
    have hbdd : BddBelow S_set := ⟨0, by
      rintro _ ⟨_, _, _, rfl⟩
      exact measureTalagrandDist_nonneg _ _ _⟩
    have hlt : setTalagrandDist μ (slice (ωj j)) y <
        setTalagrandDist μ (slice (ωj j)) y + ε' := by linarith
    obtain ⟨_, ⟨νj, hνP, hνA, rfl⟩, hs⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact ⟨νj, hνP, hνA, hs⟩
  let νj : Fin r → Measure (Fin n → Ω) := fun j ↦ Classical.choose (hchoice j)
  have hνjP : ∀ j, IsProbabilityMeasure (νj j) := fun j ↦ (Classical.choose_spec (hchoice j)).1
  have hνjA : ∀ j, (νj j) (slice (ωj j)) = 1 := fun j ↦ (Classical.choose_spec (hchoice j)).2.1
  have hνj_dist : ∀ j, measureTalagrandDist μ (νj j) y <
      setTalagrandDist μ (slice (ωj j)) y + ε' := fun j ↦ (Classical.choose_spec (hchoice j)).2.2
  let ν : Measure (Fin (n + 1) → Ω) :=
    Measure.sum fun j : Fin r ↦
      ENNReal.ofReal (lam_row j) • (νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))
  obtain ⟨hνP, hd0, hdk⟩ := coordRadonNikodym_mixture_zero μ hμ_pos e hrm lam_row
    hlam_nn hlam_sum νj (e i) y
  have hνA : ν A = 1 := by
    have hAm : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite A)
    rw [Measure.sum_apply _ hAm, tsum_fintype]
    have hterm : ∀ j : Fin r,
        (ENNReal.ofReal (lam_row j) • (νj j).map (Fin.cons (α := fun _ ↦ Ω) (ωj j))) A =
          ENNReal.ofReal (lam_row j) := fun j ↦ by
      rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_fin_cons n (ωj j)) hAm]
      change ENNReal.ofReal (lam_row j) * (νj j) (slice (ωj j)) = _
      rw [hνjA j, mul_one]
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hlam_nn j, hlam_sum,
      ENNReal.ofReal_one]
  have hm_dist : measureTalagrandDist μ ν (Fin.cons (e i) y) ≤
      ∑ j : Fin r, lam_row j * setTalagrandDist μ (slice (ωj j)) y +
        (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
          μ.real {ωj j} * psi (lam_row j / μ.real {ωj j})) + ε' := by
    rw [measureTalagrandDist_def, Fin.sum_univ_succ]
    have h0_eq := coordZero_mixture_integral_eq μ hrm e lam_row ν i y hd0
    have hsucc_le :
        (∑ k : Fin n, ∫ ω, psi (coordRadonNikodym μ ν (Fin.cons (e i) y) k.succ ω) ∂μ) ≤
          ∑ j : Fin r, lam_row j * measureTalagrandDist μ (νj j) y := by
      have hconv : ∀ k : Fin n, ∀ ω : Ω,
          psi (coordRadonNikodym μ ν (Fin.cons (e i) y) k.succ ω) ≤
            ∑ j : Fin r, lam_row j * psi (coordRadonNikodym μ (νj j) y k ω) := fun k ω ↦ by
        rw [hdk k ω]
        simpa only [smul_eq_mul] using convexOn_psi.map_sum_le (fun j _ ↦ hlam_nn j)
          hlam_sum (fun j _ ↦ Set.mem_univ _)
      have hk_le : ∀ k : Fin n,
          (∫ ω, psi (coordRadonNikodym μ ν (Fin.cons (e i) y) k.succ ω) ∂μ) ≤
            ∑ j : Fin r, lam_row j * ∫ ω, psi (coordRadonNikodym μ (νj j) y k ω) ∂μ := fun k ↦ by
        have hint1 :
            Integrable (fun ω ↦ psi (coordRadonNikodym μ ν (Fin.cons (e i) y) k.succ ω)) μ :=
          Integrable.of_finite
        have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin r)),
            Integrable (fun ω ↦ lam_row j * psi (coordRadonNikodym μ (νj j) y k ω)) μ :=
          fun _ _ ↦ Integrable.of_finite
        refine (integral_mono hint1 Integrable.of_finite (hconv k)).trans_eq ?_
        rw [integral_finsetSum _ hint2]
        exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      refine (Finset.sum_le_sum fun k _ ↦ hk_le k).trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, measureTalagrandDist_def]
    have hdist_lt : ∑ j : Fin r, lam_row j * measureTalagrandDist μ (νj j) y ≤
        ∑ j : Fin r, lam_row j * setTalagrandDist μ (slice (ωj j)) y + ε' := by
      have h1 : ∑ j : Fin r, lam_row j * measureTalagrandDist μ (νj j) y ≤
          ∑ j : Fin r, lam_row j * (setTalagrandDist μ (slice (ωj j)) y + ε') :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hνj_dist j).le (hlam_nn j)
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam_sum, one_mul] at h1
      exact h1
    linarith
  have hdiv := div_le_div_of_nonneg_right
    ((setTalagrandDist_le_measureTalagrandDist μ hνA (Fin.cons (e i) y)).trans hm_dist) hLpos.le
  have hsplit : (∑ j : Fin r, lam_row j * setTalagrandDist μ (slice (ωj j)) y) / L =
      ∑ j : Fin r, lam_row j * Real.log (1 / g j) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hg_eq j, mul_div_assoc]
  have heps_eq : ε' / L = ε := by dsimp [ε']; field_simp [hLpos.ne']
  rw [add_div, add_div, hsplit, heps_eq] at hdiv
  exact hdiv

private lemma setTalagrandDist_finCons_inner_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hμ_pos : ∀ ω, 0 < μ {ω}) {n : ℕ} (A : Set (Fin (n + 1) → Ω)) (hA : A.Nonempty)
    {L : ℝ} (hL : 1.12 ≤ L) (y : Fin n → Ω) (S_pos : Finset Ω)
    (hS_pos : ∀ ω, ω ∈ S_pos ↔ ({u : Fin n → Ω | Fin.cons ω u ∈ A}).Nonempty) :
    ∫ ω, Real.exp (setTalagrandDist μ A (Fin.cons ω y) / L) ∂μ ≤
      (∑ ω ∈ S_pos, μ.real {ω} *
        Real.exp (-setTalagrandDist μ {u : Fin n → Ω | Fin.cons ω u ∈ A} y / L))⁻¹ := by
  classical
  let _ := Fintype.ofFinite Ω
  let slice : Ω → Set (Fin n → Ω) := fun ω ↦ {u | Fin.cons ω u ∈ A}
  have hS_ne : S_pos.Nonempty := by
    rcases hA with ⟨z, hz⟩
    refine ⟨z 0, (hS_pos (z 0)).mpr ⟨Fin.tail z, ?_⟩⟩
    change Fin.cons (z 0) (Fin.tail z) ∈ A
    rwa [Fin.cons_self_tail z]
  let m := Fintype.card Ω
  let r := S_pos.card
  have hr0 : 0 < r := Finset.card_pos.mpr hS_ne
  have hrm : r ≤ m := Finset.card_le_univ S_pos
  let g_val : Ω → ℝ := fun ω ↦ Real.exp (-setTalagrandDist μ (slice ω) y / L)
  obtain ⟨e, he_mem, hg_anti⟩ := sorted_equiv_of_finset S_pos g_val
  let p : Fin m → ℝ := fun i ↦ μ.real {e i}
  have hp_pos : ∀ i, 0 < p i := fun i ↦
    ENNReal.toReal_pos (hμ_pos (e i)).ne' (measure_ne_top μ {e i})
  have hp_sum : ∑ i : Fin m, p i = 1 := by
    have h1 : (∫ _, (1 : ℝ) ∂μ) = 1 := by simp
    rw [integral_fintype (Integrable.of_finite)] at h1
    rw [← h1]
    exact Fintype.sum_equiv e _ (fun ω ↦ μ.real {ω} • (1 : ℝ)) fun _ ↦ by simp [p]
  let g : Fin r → ℝ := fun j ↦ g_val (e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)
  have hg_pos : ∀ j, 0 < g j := fun j ↦ Real.exp_pos _
  obtain ⟨lam, hlam_nn, hlam_sum, _, hkernel⟩ :=
    exists_kernel_inequality_zero_tail hr0 hrm p hp_pos hp_sum g hg_anti hg_pos hL
  have hLpos : 0 < L := by linarith
  have hg_eq : ∀ j : Fin r, Real.log (1 / g j) =
      setTalagrandDist μ (slice (e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) y / L := fun j ↦ by
    dsimp [g, g_val]
    rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hpt : ∀ i : Fin m,
      setTalagrandDist μ A (Fin.cons (e i) y) / L ≤
        ∑ j : Fin r, lam i j * Real.log (1 / g j) +
          (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
            p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
              psi (lam i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L := fun i ↦
    setTalagrandDist_finCons_pointwise_le μ hμ_pos hrm A S_pos hS_pos e he_mem hLpos y g hg_eq
      (lam i) (hlam_nn i) (hlam_sum i) i
  have hexp_sum :
      ∫ ω, Real.exp (setTalagrandDist μ A (Fin.cons ω y) / L) ∂μ =
        ∑ i : Fin m, p i * Real.exp (setTalagrandDist μ A (Fin.cons (e i) y) / L) := by
    rw [integral_fintype (Integrable.of_finite)]
    exact (Fintype.sum_equiv e
      (fun i : Fin m ↦ p i * Real.exp (setTalagrandDist μ A (Fin.cons (e i) y) / L))
      (fun ω : Ω ↦ μ.real {ω} • Real.exp (setTalagrandDist μ A (Fin.cons ω y) / L))
      fun i ↦ by simp [p, smul_eq_mul]).symm
  have hS_sum : ∑ j : Fin r, p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * g j =
      ∑ ω ∈ S_pos, μ.real {ω} * Real.exp (-setTalagrandDist μ (slice ω) y / L) := by
    symm
    refine Finset.sum_bij'
      (fun ω hω ↦ ⟨(e.symm ω).1, (he_mem (e.symm ω)).mpr (by simpa using hω)⟩)
      (fun j _ ↦ e ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ (he_mem _).mp j.2)
      (fun ω _ ↦ by simp) (fun j _ ↦ Fin.ext (by simp))
      (fun ω _ ↦ by simp [p, g, g_val])
  rw [hexp_sum, ← hS_sum, ← one_div]
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hpt i))
    (hp_pos i).le).trans hkernel

/-- Product-space exponential concentration bound for `setTalagrandDist` on finite spaces with
positive-measure atoms: for `1.12 ≤ L` and nonempty `A`,
$$\int \exp\bigl(m(A, x) / L\bigr)\,d\mu^{\otimes n}(x) \le 1 / \mu^{\otimes n}(A).$$ -/
theorem integral_exp_setTalagrandDist_div_le {Ω : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hμ_pos : ∀ ω, 0 < μ {ω}) :
    ∀ {n : ℕ} {A : Set (Fin n → Ω)}, A.Nonempty → ∀ {L : ℝ}, 1.12 ≤ L →
      ∫ x, Real.exp (setTalagrandDist μ A x / L) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        1 / (Measure.pi fun _ : Fin n ↦ μ).real A
  | 0, A, hA, L, _ => by
      have hAu : A = Set.univ := by
        ext x; obtain ⟨y, hy⟩ := hA; simp [Subsingleton.elim x y, hy]
      have hP : (Measure.pi fun _ : Fin 0 ↦ μ).real A = 1 := by rw [hAu, probReal_univ]
      have hdist : ∀ x : Fin 0 → Ω, setTalagrandDist μ A x = 0 := fun x ↦ by
        rw [setTalagrandDist_of_mem μ (hAu ▸ Set.mem_univ x)]
      simp_rw [hdist, zero_div, Real.exp_zero, hP, div_one, integral_const, probReal_univ,
        one_smul, le_rfl]
  | n + 1, A, hA, L, hL => by
      classical
      let _ := Fintype.ofFinite Ω
      let P_n := Measure.pi fun _ : Fin n ↦ μ
      let P_s := Measure.pi fun _ : Fin (n + 1) ↦ μ
      let slice : Ω → Set (Fin n → Ω) := fun ω ↦ {y | Fin.cons ω y ∈ A}
      let S_pos : Finset Ω := Finset.univ.filter (fun ω ↦ (slice ω).Nonempty)
      have hS_ne : S_pos.Nonempty := by
        rcases hA with ⟨z, hz⟩
        refine ⟨z 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.tail z, ?_⟩⟩
        change Fin.cons (z 0) (Fin.tail z) ∈ A
        rwa [Fin.cons_self_tail z]
      have hW_eq : P_s.real A = ∑ ω ∈ S_pos, μ.real {ω} * P_n.real (slice ω) := by
        rw [measureReal_pi_succ_eq_sum_slice μ A,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω ↦ (slice ω).Nonempty)]
        have hzero : ∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ (slice ω).Nonempty),
            μ.real {ω} * P_n.real (slice ω) = 0 :=
          Finset.sum_eq_zero fun ω hω ↦ by
            have hne := (Finset.mem_filter.mp hω).2
            rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, mul_zero]
        rw [hzero, add_zero]
      let W : ℝ := P_s.real A
      have hW_pos : 0 < W := measureReal_pi_pos_of_nonempty μ hμ_pos hA
      have hslice_pos : ∀ ω ∈ S_pos, 0 < P_n.real (slice ω) := fun ω hω ↦
        measureReal_pi_pos_of_nonempty μ hμ_pos (Finset.mem_filter.mp hω).2
      have hμ_real_pos : ∀ ω, 0 < μ.real {ω} := fun ω ↦
        ENNReal.toReal_pos (hμ_pos ω).ne' (measure_ne_top μ {ω})
      have hw_pos : ∀ ω ∈ S_pos, 0 < μ.real {ω} * P_n.real (slice ω) :=
        fun ω hω ↦ mul_pos (hμ_real_pos ω) (hslice_pos ω hω)
      have hcs : ∀ y : Fin n → Ω,
          (∑ ω ∈ S_pos, μ.real {ω} * Real.exp (-setTalagrandDist μ (slice ω) y / L))⁻¹ ≤
            (∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) *
              Real.exp (setTalagrandDist μ (slice ω) y / L)) / W ^ 2 := by
        intro y
        let w : Ω → ℝ := fun ω ↦ μ.real {ω} * P_n.real (slice ω)
        let E : Ω → ℝ := fun ω ↦ Real.exp (setTalagrandDist μ (slice ω) y / L)
        let a : Ω → ℝ := fun ω ↦ P_n.real (slice ω) * E ω
        let u : Ω → ℝ := fun ω ↦ Real.sqrt (w ω * a ω)
        let v : Ω → ℝ := fun ω ↦ Real.sqrt (w ω / a ω)
        have ha_pos : ∀ ω ∈ S_pos, 0 < a ω :=
          fun ω hω ↦ mul_pos (hslice_pos ω hω) (Real.exp_pos _)
        have huv : ∑ ω ∈ S_pos, u ω * v ω = W := by
          dsimp [W]; rw [hW_eq]
          refine Finset.sum_congr rfl fun ω hω ↦ ?_
          dsimp [u, v]
          rw [← Real.sqrt_mul (mul_nonneg (hw_pos ω hω).le (ha_pos ω hω).le),
            show w ω * a ω * (w ω / a ω) = (w ω) ^ 2 by field_simp [(ha_pos ω hω).ne'],
            Real.sqrt_sq (hw_pos ω hω).le]
        have hu2 : ∑ ω ∈ S_pos, u ω ^ 2 =
            ∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) * E ω :=
          Finset.sum_congr rfl fun ω hω ↦ by
            dsimp [u, w, a]
            rw [Real.sq_sqrt (mul_nonneg (hw_pos ω hω).le (ha_pos ω hω).le)]
            ring
        have hv2 : ∑ ω ∈ S_pos, v ω ^ 2 =
            ∑ ω ∈ S_pos, μ.real {ω} * Real.exp (-setTalagrandDist μ (slice ω) y / L) :=
          Finset.sum_congr rfl fun ω hω ↦ by
            dsimp [v]
            rw [Real.sq_sqrt (div_nonneg (hw_pos ω hω).le (ha_pos ω hω).le), neg_div, Real.exp_neg]
            dsimp [w, a, E]
            field_simp [(hslice_pos ω hω).ne', (Real.exp_pos _).ne']
        have h_ineq := Finset.sum_mul_sq_le_sq_mul_sq S_pos u v
        rw [huv, hu2, hv2] at h_ineq
        have hden_pos : 0 <
            ∑ ω ∈ S_pos, μ.real {ω} * Real.exp (-setTalagrandDist μ (slice ω) y / L) :=
          Finset.sum_pos (fun ω _ ↦ mul_pos (hμ_real_pos ω) (Real.exp_pos _)) hS_ne
        rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (sq_pos_of_pos hW_pos), one_mul]
        exact h_ineq
      rcases hS_ne with ⟨ω₀, _⟩
      have hF_bd : ∃ K, ∀ x : Fin (n + 1) → Ω,
          |Real.exp (setTalagrandDist μ A x / L)| ≤ K :=
        ⟨(Finset.univ : Finset (Fin (n + 1) → Ω)).sup'
            ⟨fun _ ↦ ω₀, Finset.mem_univ _⟩
            (fun x ↦ Real.exp (setTalagrandDist μ A x / L)),
          fun x ↦ by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Finset.le_sup'
              (fun z ↦ Real.exp (setTalagrandDist μ A z / L)) (Finset.mem_univ x)⟩
      rcases hF_bd with ⟨K, hKF⟩
      have hpi_split : ∫ x, Real.exp (setTalagrandDist μ A x / L) ∂P_s =
          ∫ y, ∫ ω, Real.exp (setTalagrandDist μ A (Fin.cons ω y) / L) ∂μ ∂P_n :=
        Measure.integral_pi_fin_succ_eq_integral_integral_finCons μ _
          (Measure.integrable_comp_finCons_of_abs_le μ (measurable_of_finite _) hKF)
      have h_int_inner : ∫ y, ∫ ω, Real.exp (setTalagrandDist μ A (Fin.cons ω y) / L) ∂μ ∂P_n ≤
          ∫ y, (∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) *
            Real.exp (setTalagrandDist μ (slice ω) y / L)) / W ^ 2 ∂P_n := by
        refine integral_mono Integrable.of_finite Integrable.of_finite fun y ↦ ?_
        have h_in := setTalagrandDist_finCons_inner_le μ hμ_pos A hA hL y S_pos
          (fun ω ↦ by simp [S_pos, slice])
        exact h_in.trans (hcs y)
      have h_rhs_eq : ∫ y, (∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) *
            Real.exp (setTalagrandDist μ (slice ω) y / L)) / W ^ 2 ∂P_n =
          (∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) *
            ∫ y, Real.exp (setTalagrandDist μ (slice ω) y / L) ∂P_n) / W ^ 2 := by
        rw [integral_div, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
        congr 1
        exact Finset.sum_congr rfl fun ω _ ↦ integral_const_mul _ _
      have h_ih_sum :
          ∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) *
            ∫ y, Real.exp (setTalagrandDist μ (slice ω) y / L) ∂P_n ≤ W := by
        dsimp [W]; rw [hW_eq]
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hih := integral_exp_setTalagrandDist_div_le μ hμ_pos (Finset.mem_filter.mp hω).2 hL
        have hmul : (P_n.real (slice ω)) ^ 2 *
            ∫ y, Real.exp (setTalagrandDist μ (slice ω) y / L) ∂P_n ≤ P_n.real (slice ω) := by
          have h1 := mul_le_mul_of_nonneg_left hih (sq_nonneg (P_n.real (slice ω)))
          have h2 : (P_n.real (slice ω)) ^ 2 * (1 / P_n.real (slice ω)) = P_n.real (slice ω) := by
            field_simp [(hslice_pos ω hω).ne']
          linarith
        have h3 := mul_le_mul_of_nonneg_left hmul (hμ_real_pos ω).le
        linarith
      calc ∫ x, Real.exp (setTalagrandDist μ A x / L) ∂P_s
          = ∫ y, ∫ ω, Real.exp (setTalagrandDist μ A (Fin.cons ω y) / L) ∂μ ∂P_n := hpi_split
        _ ≤ (∑ ω ∈ S_pos, (μ.real {ω} * (P_n.real (slice ω)) ^ 2) *
              ∫ y, Real.exp (setTalagrandDist μ (slice ω) y / L) ∂P_n) / W ^ 2 :=
            h_int_inner.trans_eq h_rhs_eq
        _ ≤ W / W ^ 2 := div_le_div_of_nonneg_right h_ih_sum (sq_nonneg W)
        _ = 1 / W := by field_simp [hW_pos.ne']

/-- Explicit non-vacuity and non-degeneracy witness for `integral_exp_setTalagrandDist_div_le`
on `Fin 2 → Bool` under symmetric Bernoulli measure: verifies joint satisfiability of all
hypotheses, computes `(Measure.pi fun _ : Fin 2 ↦ μ).real A = 3 / 4`, and proves
`1 / 4 ≤ setTalagrandDist μ A (fun _ ↦ false)`. -/
theorem productKernelConcentration_witness_bool_two :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let A : Set (Fin 2 → Bool) := {x | x 0 = true ∨ x 1 = true}
    IsProbabilityMeasure μ ∧
    (∀ b : Bool, 0 < μ {b}) ∧
    A.Nonempty ∧
    (Measure.pi fun _ : Fin 2 ↦ μ).real A = 3 / 4 ∧
    (1 / 4 : ℝ) ≤ setTalagrandDist μ A (fun _ ↦ false) ∧
    ∫ x, Real.exp (setTalagrandDist μ A x / (1.12 : ℝ))
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) ≤
      1 / (Measure.pi fun _ : Fin 2 ↦ μ).real A := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let A : Set (Fin 2 → Bool) := {x | x 0 = true ∨ x 1 = true}
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, ENNReal.inv_two_add_inv_two]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_sing : ∀ b : Bool, μ {b} = 1 / 2 := fun b ↦ by
    cases b <;> simp [μ, Measure.dirac_apply']
  have hμ_pos : ∀ b : Bool, 0 < μ {b} := fun b ↦ by rw [hμ_sing b]; norm_num
  have hA_ne : A.Nonempty := ⟨fun _ ↦ true, Or.inl rfl⟩
  have hP_real : (Measure.pi fun _ : Fin 2 ↦ μ).real A = 3 / 4 := by
    let P := Measure.pi fun _ : Fin 2 ↦ μ
    have hAc : Aᶜ = {(fun _ : Fin 2 ↦ false)} := by
      ext x; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Bool.not_eq_true, not_or]
      constructor
      · intro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
      · intro hx; subst hx; exact ⟨rfl, rfl⟩
    have hPm : P.real {(fun _ : Fin 2 ↦ false)} = 1 - P.real A := by
      rw [← hAc, probReal_compl_eq_one_sub (Set.Finite.measurableSet (Set.toFinite A))]
    have hPsing : P.real {(fun _ : Fin 2 ↦ false)} = 1 / 4 := by
      rw [measureReal_pi_singleton μ]
      simp only [Fin.prod_univ_two, measureReal_def, hμ_sing false]
      norm_num
    linarith
  have hdist_ge : (1 / 4 : ℝ) ≤ setTalagrandDist μ A (fun _ ↦ false) := by
    rw [setTalagrandDist_def]
    refine le_csInf ⟨measureTalagrandDist μ (Measure.dirac (fun _ ↦ true)) (fun _ ↦ false),
      Measure.dirac _, inferInstance, Measure.dirac_apply_of_mem (Or.inl rfl), rfl⟩ ?_
    rintro r ⟨ν, _, hνA, rfl⟩
    let α := ν.real {y : Fin 2 → Bool | y 0 = true}
    let β := ν.real {y : Fin 2 → Bool | y 1 = true}
    have hA_sub : A = {y : Fin 2 → Bool | y 0 = true} ∪ {y : Fin 2 → Bool | y 1 = true} := rfl
    have hαβ : 1 ≤ α + β := by
      have h1 : ν.real A = 1 := by rw [measureReal_def, hνA, ENNReal.toReal_one]
      have h2 := measureReal_union_le (μ := ν)
        {y : Fin 2 → Bool | y 0 = true} {y : Fin 2 → Bool | y 1 = true}
      rw [← hA_sub, h1] at h2; exact h2
    have hμ_real : ∀ b : Bool, μ.real {b} = 1 / 2 := fun b ↦ by
      rw [measureReal_def, hμ_sing b]; norm_num
    have h0 : coordRadonNikodym μ ν (fun _ ↦ false) 0 true = 2 * α := by
      rw [coordRadonNikodym_eq_div_of_ne μ hμ_pos ν _ 0 (by decide), hμ_real]
      dsimp [α]; ring
    have h1 : coordRadonNikodym μ ν (fun _ ↦ false) 1 true = 2 * β := by
      rw [coordRadonNikodym_eq_div_of_ne μ hμ_pos ν _ 1 (by decide), hμ_real]
      dsimp [β]; ring
    have hm_ge : (1 / 2 : ℝ) * psi (2 * α) + (1 / 2 : ℝ) * psi (2 * β) ≤
        measureTalagrandDist μ ν (fun _ ↦ false) := by
      rw [measureTalagrandDist_def, Fin.sum_univ_two]
      have hI : ∀ i : Fin 2, (∫ b, psi (coordRadonNikodym μ ν (fun _ ↦ false) i b) ∂μ) =
          (1 / 2 : ℝ) * psi (coordRadonNikodym μ ν (fun _ ↦ false) i false) +
          (1 / 2 : ℝ) * psi (coordRadonNikodym μ ν (fun _ ↦ false) i true) := fun i ↦ by
        rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
        simp [hμ_real, smul_eq_mul, add_comm]
      rw [hI 0, hI 1, h0, h1]
      linarith [psi_nonneg (coordRadonNikodym μ ν (fun _ ↦ false) 0 false),
        psi_nonneg (coordRadonNikodym μ ν (fun _ ↦ false) 1 false)]
    have hquad : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * psi (2 * α) + (1 / 2 : ℝ) * psi (2 * β) := by
      have hA1 : α ≤ 1 := by simp [α]
      have hB1 : β ≤ 1 := by simp [β]
      rw [psi_of_le_two (by linarith), psi_of_le_two (by linarith)]
      nlinarith [sq_nonneg (α - β)]
    exact hquad.trans hm_ge
  exact ⟨⟨hμ_univ⟩, hμ_pos, hA_ne, hP_real, hdist_ge,
    integral_exp_setTalagrandDist_div_le μ hμ_pos hA_ne (by norm_num)⟩

end Theorem1

end Papers.arxiv_math_0405341
