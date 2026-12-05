module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chrobak, Christoph Durr, Wojciech
   Jawor, Lukasz Kowalik, Maciej Kurowski, "A Note on Scheduling Equal-Length Jobs to Maximize
   Throughput", arXiv:cs/0410046, https://arxiv.org/abs/cs/0410046. Original paper copyright (c)
   2004 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_cs_0410046.TelescopeInstance
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential Lower Bound for Left-to-Right Dynamic Programming

Formalizes the left-to-right dynamic programming framework and exponential state-space lower bound
(Section 4, `sec:no_left_right`, `main.tex:607-635`) of Chrobak, Dürr, Jawor, Kowalik, and Kurowski,
*"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"* (`arXiv:cs/0410046`).

## Main definitions

- `IndistinguishableUpTo`: prefix indistinguishability of two scheduling instances up to time `t`.
- `IsLTRDerivation`, `LeftToRightDP`, `LeftToRightDP.storedUpTo`: formalization of the paper's
  left-to-right dynamic programming model (`main.tex:607-624`).

## Main results

- `ltrInstance_indistinguishable`: for any `x, y : Fin m → Bool` and `t ≤ t_0`, `J_x` and `J_y`
  are indistinguishable up to `t`.
- `ltrDP_exponential_lower_bound`: any correct left-to-right DP algorithm stores at least `2^m`
  distinct partial schedules up to time `t_0` on `J_x`.
- `ltrDP_states_t0_lower_bound`: for carry-forward algorithms, `2^m ≤ |S_{t_0}|`.
- `leftToRightDP_nonempty`: non-vacuity witness constructing a genuine `LeftToRightDP` algorithm.
-/

public section

namespace Papers.arxiv_cs_0410046

/-! ### Left-to-Right Dynamic Programming Model and Exponential Lower Bound -/

/-- Two scheduling instances on `n` jobs are indistinguishable up to time `t` if they share the
same processing time, agree on all release times `≤ t` and deadlines `≤ t`, and induce the same
pairwise order on all deadlines `> t` (`main.tex:620-622`). -/
def IndistinguishableUpTo {n : ℕ} (inst₁ inst₂ : Instance n) (t : ℤ) : Prop :=
  inst₁.p = inst₂.p ∧
  (∀ j, (inst₁.release j ≤ t ↔ inst₂.release j ≤ t) ∧
    (inst₁.release j ≤ t → inst₁.release j = inst₂.release j)) ∧
  (∀ j, (inst₁.deadline j ≤ t ↔ inst₂.deadline j ≤ t) ∧
    (inst₁.deadline j ≤ t → inst₁.deadline j = inst₂.deadline j)) ∧
  (∀ i j, t < inst₁.deadline i → t < inst₁.deadline j →
    (inst₁.deadline i ≤ inst₁.deadline j ↔ inst₂.deadline i ≤ inst₂.deadline j))

/-- Indistinguishability up to `t` implies indistinguishability at every earlier time `t' ≤ t`. -/
theorem IndistinguishableUpTo.mono {n : ℕ} {inst₁ inst₂ : Instance n} {t' t : ℤ}
    (h : IndistinguishableUpTo inst₁ inst₂ t) (hle : t' ≤ t) :
    IndistinguishableUpTo inst₁ inst₂ t' := by
  obtain ⟨hp, hr, hd, hord⟩ := h
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨hiff, heq⟩ := hr j
    refine ⟨?_, fun h1 ↦ heq (le_trans h1 hle)⟩
    constructor
    · intro h1; rw [← heq (le_trans h1 hle)]; exact h1
    · intro h2
      have h1 : inst₁.release j ≤ t := hiff.mpr (le_trans h2 hle)
      rw [heq h1]; exact h2
  · intro j
    obtain ⟨hiff, heq⟩ := hd j
    refine ⟨?_, fun h1 ↦ heq (le_trans h1 hle)⟩
    constructor
    · intro h1; rw [← heq (le_trans h1 hle)]; exact h1
    · intro h2
      have h1 : inst₁.deadline j ≤ t := hiff.mpr (le_trans h2 hle)
      rw [heq h1]; exact h2
  · intro i j hi hj
    by_cases hi_t : inst₁.deadline i ≤ t <;> by_cases hj_t : inst₁.deadline j ≤ t
    · rw [(hd i).2 hi_t, (hd j).2 hj_t]
    · have hj2 : ¬ inst₂.deadline j ≤ t := fun h ↦ hj_t ((hd j).1.mpr h)
      have hi2 : inst₂.deadline i ≤ t := (hd i).1.mp hi_t
      constructor <;> intro _ <;> omega
    · have hi2 : ¬ inst₂.deadline i ≤ t := fun h ↦ hi_t ((hd i).1.mpr h)
      have hj2 : inst₂.deadline j ≤ t := (hd j).1.mp hj_t
      constructor <;> intro _ <;> omega
    · exact hord i j (lt_of_not_ge hi_t) (lt_of_not_ge hj_t)

/-- Every job in `J_x` with deadline `> t_0` is one of `A_i, B_i, D_i`, ordered strictly by
descending block index and `D_i < B_i < A_i` within each block, independently of `x`. -/
private def ltrDeadlineRank {m : ℕ} (j : Fin (4 * m)) : ℕ :=
  let i := j.val / 4
  let kind := match j.val % 4 with
    | 3 => 0
    | 1 => 1
    | _ => 2
  3 * (m - 1 - i) + kind

private theorem ltrInstance_deadline_gt_t0_iff {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    (j : Fin (4 * m)) :
    ltrT0 m p < (ltrInstance m p hp x).deadline j ↔ j ≠ ltrC (ltrBlock j) := by
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
  all_goals
    have hv_ge : ltrT0 m p ≤ ltrV m p x (i.val + 1) := by
      rw [← ltrV_eq_t0 (p := p) x]; exact ltrV_antitone x (by omega)
    have hu_lt : ltrU p i.val + 2 * (p : ℤ) < ltrT0 m p := ltrU_add_two_p_lt_ltrT0 i
    simp only [ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D]
  · have hne : ltrA i ≠ ltrC i := ltrA_ne_ltrC i
    rw [ltrInstance_deadline_A]
    cases hx : x i <;> simp [hne] <;> omega
  · have hne : ltrB i ≠ ltrC i := ltrB_ne_ltrC i
    rw [ltrInstance_deadline_B]
    cases hx : x i <;> simp [hne] <;> omega
  · rw [ltrInstance_deadline_C]
    simp; omega
  · have hne : ltrD i ≠ ltrC i := (ltrC_ne_ltrD i).symm
    rw [ltrInstance_deadline_D]
    cases hx : x i <;> simp [hne] <;> omega

private theorem ltrInstance_deadline_le_iff_rank {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    {j₁ j₂ : Fin (4 * m)} (h₁ : ltrT0 m p < (ltrInstance m p hp x).deadline j₁)
    (h₂ : ltrT0 m p < (ltrInstance m p hp x).deadline j₂) :
    (ltrInstance m p hp x).deadline j₁ ≤ (ltrInstance m p hp x).deadline j₂ ↔
      ltrDeadlineRank j₁ ≤ ltrDeadlineRank j₂ := by
  have hnc₁ : j₁ ≠ ltrC (ltrBlock j₁) := (ltrInstance_deadline_gt_t0_iff hp x j₁).mp h₁
  have hnc₂ : j₂ ≠ ltrC (ltrBlock j₂) := (ltrInstance_deadline_gt_t0_iff hp x j₂).mp h₂
  set i₁ := ltrBlock j₁
  set i₂ := ltrBlock j₂
  have hv_lt_of_gt : ∀ (a b : Fin m), b.val < a.val →
      ltrV m p x a.val ≤ ltrV m p x (b.val + 1) := fun a b hab ↦ ltrV_antitone x hab
  have hgt_vNext : ∀ (j : Fin (4 * m)), j ≠ ltrC (ltrBlock j) →
      ltrV m p x ((ltrBlock j).val + 1) < (ltrInstance m p hp x).deadline j ∧
      (ltrInstance m p hp x).deadline j ≤ ltrV m p x (ltrBlock j).val := by
    intro j hnc
    have h2 := (ltrInstance_window_in_block hp x j).2
    refine ⟨?_, h2⟩
    obtain ⟨i, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
    · simp only [ltrBlock_A]; rw [ltrInstance_deadline_A]
      cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [ltrBlock_B]; rw [ltrInstance_deadline_B]
      cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · exact absurd (by simp) hnc
    · simp only [ltrBlock_D]; rw [ltrInstance_deadline_D]
      cases hx : x i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have ⟨h1_gt, h1_le⟩ := hgt_vNext j₁ hnc₁
  have ⟨h2_gt, h2_le⟩ := hgt_vNext j₂ hnc₂
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · have hsep := hv_lt_of_gt i₂ i₁ hlt
    have hrk : ltrDeadlineRank j₂ < ltrDeadlineRank j₁ := by
      unfold ltrDeadlineRank
      have h1d : j₁.val / 4 = i₁.val := rfl
      have h2d : j₂.val / 4 = i₂.val := rfl
      rw [h1d, h2d]
      dsimp only
      split <;> split <;> omega
    dsimp only [i₁, i₂] at hsep
    constructor <;> intro _ <;> omega
  · have hi_eq : i₁ = i₂ := Fin.ext heq
    obtain ⟨a₁, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j₁ <;>
      obtain ⟨a₂, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j₂
    all_goals
      simp only [i₁, i₂, ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D] at hi_eq hnc₁ hnc₂
      subst hi_eq
      first
      | exact absurd rfl hnc₁
      | exact absurd rfl hnc₂
      | (have hD_lt_B : (ltrInstance m p hp x).deadline (ltrD a₁) <
            (ltrInstance m p hp x).deadline (ltrB a₁) := by
          rw [ltrInstance_deadline_D, ltrInstance_deadline_B]
          cases hx : x a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
         have hB_lt_A : (ltrInstance m p hp x).deadline (ltrB a₁) <
            (ltrInstance m p hp x).deadline (ltrA a₁) := by
          rw [ltrInstance_deadline_B, ltrInstance_deadline_A]
          cases hx : x a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
         have hrD : ltrDeadlineRank (ltrD a₁) = 3 * (m - 1 - a₁.val) := by
          have h1 : (4 * a₁.val + 3) / 4 = a₁.val := by omega
          have h2 : (4 * a₁.val + 3) % 4 = 3 := by omega
          simp [ltrDeadlineRank, ltrD_val, h1, h2]
         have hrB : ltrDeadlineRank (ltrB a₁) = 3 * (m - 1 - a₁.val) + 1 := by
          have h1 : (4 * a₁.val + 1) / 4 = a₁.val := by omega
          have h2 : (4 * a₁.val + 1) % 4 = 1 := by omega
          simp [ltrDeadlineRank, ltrB_val, h1, h2]
         have hrA : ltrDeadlineRank (ltrA a₁) = 3 * (m - 1 - a₁.val) + 2 := by
          have h1 : (4 * a₁.val) / 4 = a₁.val := by omega
          have h2 : (4 * a₁.val) % 4 = 0 := by omega
          simp [ltrDeadlineRank, ltrA_val, h1, h2]
         simp only [hrA, hrB, hrD]
         constructor <;> intro _ <;> omega)
  · have hsep := hv_lt_of_gt i₁ i₂ hgt
    have hrk : ltrDeadlineRank j₁ < ltrDeadlineRank j₂ := by
      unfold ltrDeadlineRank
      have h1d : j₁.val / 4 = i₁.val := rfl
      have h2d : j₂.val / 4 = i₂.val := rfl
      rw [h1d, h2d]
      dsimp only
      split <;> split <;> omega
    dsimp only [i₁, i₂] at hsep
    constructor <;> intro _ <;> omega

/-- All `2^m` instances `J_x` are indistinguishable up to `t_0` (and hence at all `t ≤ t_0`). -/
theorem ltrInstance_indistinguishable {m p : ℕ} (hp : 2 * m + 3 ≤ p)
    (x y : Fin m → Bool) {t : ℤ} (ht : t ≤ ltrT0 m p) :
    IndistinguishableUpTo (ltrInstance m p hp x) (ltrInstance m p hp y) t := by
  refine IndistinguishableUpTo.mono ?_ ht
  refine ⟨by simp [ltrInstance_p], ?_, ?_, ?_⟩
  · intro j
    have hreq : (ltrInstance m p hp x).release j = (ltrInstance m p hp y).release j := by
      obtain ⟨i, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
      · rw [ltrInstance_release_A, ltrInstance_release_A]
      · rw [ltrInstance_release_B, ltrInstance_release_B]
      · rw [ltrInstance_release_C, ltrInstance_release_C]
      · rw [ltrInstance_release_D, ltrInstance_release_D]
    rw [hreq]
    exact ⟨Iff.rfl, fun _ ↦ rfl⟩
  · intro j
    have hx_iff := ltrInstance_deadline_gt_t0_iff hp x j
    have hy_iff := ltrInstance_deadline_gt_t0_iff hp y j
    have hle_iff : (ltrInstance m p hp x).deadline j ≤ ltrT0 m p ↔
        (ltrInstance m p hp y).deadline j ≤ ltrT0 m p := by
      constructor <;> intro h <;> by_contra hgt <;> push Not at hgt
      · exact absurd (hx_iff.mpr (hy_iff.mp hgt)) (not_lt.mpr h)
      · exact absurd (hy_iff.mpr (hx_iff.mp hgt)) (not_lt.mpr h)
    refine ⟨hle_iff, fun hle ↦ ?_⟩
    have hC : j = ltrC (ltrBlock j) := by
      by_contra hne
      exact absurd (hx_iff.mpr hne) (not_lt.mpr hle)
    rw [hC, ltrInstance_deadline_C, ltrInstance_deadline_C]
  · intro i j hi hj
    have hi2 : ltrT0 m p < (ltrInstance m p hp y).deadline i :=
      (ltrInstance_deadline_gt_t0_iff hp y i).mpr
        ((ltrInstance_deadline_gt_t0_iff hp x i).mp hi)
    have hj2 : ltrT0 m p < (ltrInstance m p hp y).deadline j :=
      (ltrInstance_deadline_gt_t0_iff hp y j).mpr
        ((ltrInstance_deadline_gt_t0_iff hp x j).mp hj)
    rw [ltrInstance_deadline_le_iff_rank hp x hi hj,
        ltrInstance_deadline_le_iff_rank hp y hi2 hj2]

/-- Inductive derivation of a partial schedule `s ∈ states inst t` in a left-to-right dynamic
programming algorithm (`main.tex:612-624`): starting from `[]` at `t = 0`, each step either
carries a schedule forward or appends a non-expired job (`t ≤ d_j`) to a schedule from an
earlier time `t' < t`. -/
inductive IsLTRDerivation {n : ℕ} (states : ℤ → Finset (List (Fin n)))
    (inst : Instance n) : ℤ → List (Fin n) → Prop
  | base : [] ∈ states 0 → IsLTRDerivation states inst 0 []
  | carry {t' t : ℤ} {s : List (Fin n)} :
      t' < t → s ∈ states t → IsLTRDerivation states inst t' s →
      IsLTRDerivation states inst t s
  | append {t' t : ℤ} {s : List (Fin n)} {j : Fin n} :
      t' < t → s ++ [j] ∈ states t → t ≤ inst.deadline j →
      IsLTRDerivation states inst t' s →
      IsLTRDerivation states inst t (s ++ [j])

private theorem IsLTRDerivation.mem_states {n : ℕ} {states : ℤ → Finset (List (Fin n))}
    {inst : Instance n} {t : ℤ} {s : List (Fin n)}
    (h : IsLTRDerivation states inst t s) : s ∈ states t := by
  cases h <;> assumption

private theorem IsLTRDerivation.nonneg_time {n : ℕ} {states : ℤ → Finset (List (Fin n))}
    {inst : Instance n} {t : ℤ} {s : List (Fin n)}
    (h : IsLTRDerivation states inst t s) : 0 ≤ t := by
  induction h with
  | base _ => exact le_rfl
  | carry hlt _ _ ih => omega
  | append hlt _ _ _ ih => omega

/-- Any left-to-right derivation of `s` crosses any threshold `t₀ ≥ 0` through a prefix
`pref ∈ states t'` (`0 ≤ t' ≤ t₀`) containing every job of `s` with deadline `≤ t₀`. -/
theorem IsLTRDerivation.exists_prefix_le {n : ℕ} {states : ℤ → Finset (List (Fin n))}
    {inst : Instance n} {t : ℤ} {s : List (Fin n)}
    (h : IsLTRDerivation states inst t s) {t₀ : ℤ} (ht₀ : 0 ≤ t₀) :
    ∃ t' : ℤ, 0 ≤ t' ∧ t' ≤ t₀ ∧ ∃ pref ∈ states t',
      pref <+: s ∧ ∀ j ∈ s, j ∉ pref → t₀ < inst.deadline j := by
  induction h with
  | base hmem =>
    exact ⟨0, le_rfl, ht₀, [], hmem, List.prefix_refl _, fun _ hj _ ↦ by cases hj⟩
  | @carry t' t s hlt hmem hprev ih =>
    by_cases hle : t ≤ t₀
    · exact ⟨t, hprev.nonneg_time.trans (le_of_lt hlt), hle, s, hmem, List.prefix_refl _,
        fun _ _ hnot ↦ absurd ‹_› hnot⟩
    · exact ih
  | @append t' t s j hlt hmem hdj hprev ih =>
    by_cases hle : t ≤ t₀
    · exact ⟨t, hprev.nonneg_time.trans (le_of_lt hlt), hle, s ++ [j], hmem, List.prefix_refl _,
        fun _ _ hnot ↦ absurd ‹_› hnot⟩
    · obtain ⟨t₁, ht₁0, ht₁le, pref, hpref_mem, hpref_pfx, hrem⟩ := ih
      refine ⟨t₁, ht₁0, ht₁le, pref, hpref_mem, hpref_pfx.trans (List.prefix_append s [j]), ?_⟩
      intro k hk hknot
      simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hks | rfl
      · exact hrem k hks hknot
      · omega

/-- A left-to-right dynamic programming algorithm (`main.tex:607-624`) solving
$1 \mid r_j; p_j = p \mid \sum U_j$ on instances with nonnegative release times. -/
structure LeftToRightDP where
  /-- Collection `S_t` of partial job sequences maintained at integer time `t`. -/
  states : ∀ {n : ℕ}, Instance n → ℤ → Finset (List (Fin n))
  /-- Final output job sequence chosen by the algorithm. -/
  output : ∀ {n : ℕ}, Instance n → List (Fin n)
  /-- Causality (`main.tex:620-622`): `S_t` depends only on `p`, release times `≤ t`, deadlines
  `≤ t`, and pairwise comparisons among deadlines `> t`. -/
  causal : ∀ {n : ℕ} (inst₁ inst₂ : Instance n) (t : ℤ),
    IndistinguishableUpTo inst₁ inst₂ t → states inst₁ t = states inst₂ t
  /-- Every final output is derived left-to-right by extending schedules with non-expired jobs. -/
  derived : ∀ {n : ℕ} (inst : Instance n), (∀ j, 0 ≤ inst.release j) →
    ∃ tEnd : ℤ, IsLTRDerivation (states inst) inst tEnd (output inst)
  /-- Correctness: the output sequence yields an optimal left-shifted schedule. -/
  optimal : ∀ {n : ℕ} (inst : Instance n), (∀ j, 0 ≤ inst.release j) →
    (inst.leftShiftSchedule (output inst)).IsOptimal inst ∧
    (inst.leftShiftSchedule (output inst)).jobSequence = output inst

/-- Total collection of distinct partial schedules stored at times `0 ≤ t ≤ t₀`. -/
def LeftToRightDP.storedUpTo (A : LeftToRightDP) {n : ℕ} (inst : Instance n) (t₀ : ℤ) :
    Finset (List (Fin n)) :=
  (Finset.Icc 0 t₀).biUnion (A.states inst)

/-- Exponential lower bound (Section 4, `main.tex:626-635`):
Any correct left-to-right dynamic programming algorithm must store at least `2^m` distinct partial
schedules up to time `t_0` on `J_x` (where `n = 4m` jobs). -/
theorem ltrDP_exponential_lower_bound (A : LeftToRightDP) {m p : ℕ} (hp : 2 * m + 3 ≤ p)
    (x₀ : Fin m → Bool) :
    2 ^ m ≤ (A.storedUpTo (ltrInstance m p hp x₀) (ltrT0 m p)).card := by
  set t₀ := ltrT0 m p
  have ht₀ : 0 ≤ t₀ := ltrT0_nonneg m p
  -- Show `A.storedUpTo (J_x) t₀ = A.storedUpTo (J_{x₀}) t₀` for every `x`.
  have hstored_eq : ∀ x : Fin m → Bool,
      A.storedUpTo (ltrInstance m p hp x) t₀ = A.storedUpTo (ltrInstance m p hp x₀) t₀ := by
    intro x
    unfold LeftToRightDP.storedUpTo
    refine Finset.biUnion_congr rfl fun t ht ↦ ?_
    have hle : t ≤ t₀ := (Finset.mem_Icc.mp ht).2
    exact A.causal _ _ t (ltrInstance_indistinguishable hp x x₀ hle)
  -- For each `x`, extract a prefix `pref x ∈ storedUpTo (J_{x₀}) t₀` of `R_x.jobSequence`.
  have hex : ∀ x : Fin m → Bool,
      ∃ pref ∈ A.storedUpTo (ltrInstance m p hp x₀) t₀,
        pref <+: ltrExpectedSeq m x ∧
        ∀ j ∈ ltrExpectedSeq m x, j ∉ pref → t₀ < (ltrInstance m p hp x).deadline j := by
    intro x
    have hnonneg : ∀ j, 0 ≤ (ltrInstance m p hp x).release j := by
      intro j
      have h1 := (ltrInstance_window_suffix hp x (k := 0) (j := j) (Nat.zero_le _)).1
      have h0 : ltrU p 0 = 0 := ltrU_zero p
      omega
    obtain ⟨tEnd, hder⟩ := A.derived (ltrInstance m p hp x) hnonneg
    obtain ⟨hopt, hseq⟩ := A.optimal (ltrInstance m p hp x) hnonneg
    have hout_eq : A.output (ltrInstance m p hp x) = ltrExpectedSeq m x := by
      rw [← hseq]
      exact jobSequence_eq_ltrExpectedSeq_of_isOptimal hp x hopt
    rw [hout_eq] at hder
    obtain ⟨t', ht'0, ht'le, pref, hpref_mem, hpref_pfx, hrem⟩ := hder.exists_prefix_le ht₀
    refine ⟨pref, ?_, hpref_pfx, hrem⟩
    rw [← hstored_eq x]
    exact Finset.mem_biUnion.mpr ⟨t', Finset.mem_Icc.mpr ⟨ht'0, ht'le⟩, hpref_mem⟩
  classical
  choose f hf_mem hf_pfx hf_rem using hex
  -- Show `f : (Fin m → Bool) → List (Fin (4 * m))` is injective using the `C_i` jobs!
  have hinj : Function.Injective f := by
    intro x y hxy
    funext i
    have hC_in_exp : ∀ z : Fin m → Bool, ltrC i ∈ ltrExpectedSeq m z ↔ z i = true := by
      intro z
      have hopt_z := ltrOptSchedule_isOptimal hp z
      have hseq_z := jobSequence_eq_ltrExpectedSeq_of_isOptimal hp z hopt_z
      rw [← hseq_z, mem_jobSequence_iff, mem_scheduled_iff_exists, ltrOptSchedule_start_C]
      cases hz : z i <;> simp
    have hC_in_f : ∀ z : Fin m → Bool, ltrC i ∈ f z ↔ z i = true := by
      intro z
      constructor
      · intro hmem
        exact (hC_in_exp z).mp ((hf_pfx z).subset hmem)
      · intro hz
        by_contra hnot
        have hgt := hf_rem z (ltrC i) ((hC_in_exp z).mpr hz) hnot
        have hC_le : (ltrInstance m p hp z).deadline (ltrC i) ≤ t₀ := by
          have := (ltrInstance_deadline_gt_t0_iff hp z (ltrC i)).not
          have hbl : ltrBlock (ltrC i) = i := ltrBlock_C i
          rw [hbl] at this
          exact not_lt.mp (this.mpr (not_not.mpr rfl))
        omega
    have hiff : x i = true ↔ y i = true := by
      rw [← hC_in_f x, hxy, hC_in_f y]
    cases hx : x i <;> cases hy : y i <;> simp_all
  calc
    2 ^ m = Fintype.card (Fin m → Bool) := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    _ = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (A.storedUpTo (ltrInstance m p hp x₀) t₀).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ ↦ hf_mem x)

/-- Corollary for carry-forward left-to-right DP algorithms (`S_{t'} ⊆ S_t` for `0 ≤ t' ≤ t`):
the single collection `S_{t_0}` at time `t_0` already contains at least `2^m` partial schedules. -/
theorem ltrDP_states_t0_lower_bound (A : LeftToRightDP) {m p : ℕ} (hp : 2 * m + 3 ≤ p)
    (x₀ : Fin m → Bool)
    (hmono : ∀ t₁ t₂ : ℤ, 0 ≤ t₁ → t₁ ≤ t₂ →
      A.states (ltrInstance m p hp x₀) t₁ ⊆ A.states (ltrInstance m p hp x₀) t₂) :
    2 ^ m ≤ (A.states (ltrInstance m p hp x₀) (ltrT0 m p)).card := by
  refine le_trans (ltrDP_exponential_lower_bound A hp x₀) ?_
  refine Finset.card_le_card ?_
  intro s hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨ht0, htle⟩ := Finset.mem_Icc.mp ht
  exact hmono t (ltrT0 m p) ht0 htle hst

/-! ### Non-Vacuity Witness for `LeftToRightDP` -/

/-- A concrete brute-force left-to-right DP algorithm: at time `t ≥ 0`, `states inst t` stores
every duplicate-free job sequence whose left-shifted schedule is valid and executes in `[0, t]`. -/
private noncomputable def validSeqsUpTo {n : ℕ} (inst : Instance n) (t : ℤ) :
    Finset (List (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).biUnion fun A ↦
    A.toList.permutations.toFinset).filter fun seq ↦
      seq.Nodup ∧ (inst.leftShiftSchedule seq).IsValid inst ∧
      (inst.leftShiftSchedule seq).InInterval inst 0 t ∧
      (inst.leftShiftSchedule seq).jobSequence = seq

private theorem mem_validSeqsUpTo_of_nodup {n : ℕ} {inst : Instance n} {t : ℤ}
    {seq : List (Fin n)} (hnd : seq.Nodup)
    (hval : (inst.leftShiftSchedule seq).IsValid inst)
    (hI : (inst.leftShiftSchedule seq).InInterval inst 0 t)
    (hseq : (inst.leftShiftSchedule seq).jobSequence = seq) :
    seq ∈ validSeqsUpTo inst t := by
  classical
  unfold validSeqsUpTo
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    List.mem_permutations]
  refine ⟨⟨seq.toFinset, ?_⟩, hnd, hval, hI, hseq⟩
  refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun j ↦ by simp

private theorem leftShiftSchedule_eq_of_indist {n : ℕ} {inst₁ inst₂ : Instance n} {t : ℤ}
    (hind : IndistinguishableUpTo inst₁ inst₂ t) {seq : List (Fin n)}
    (hval : (inst₁.leftShiftSchedule seq).IsValid inst₁)
    (hI : (inst₁.leftShiftSchedule seq).InInterval inst₁ 0 t)
    (hseq : (inst₁.leftShiftSchedule seq).jobSequence = seq) :
    inst₂.leftShiftSchedule seq = inst₁.leftShiftSchedule seq ∧
    (inst₂.leftShiftSchedule seq).IsValid inst₂ ∧
    (inst₂.leftShiftSchedule seq).InInterval inst₂ 0 t := by
  obtain ⟨hp, hr, hd, _⟩ := hind
  have hp_pos : (0 : ℤ) < inst₁.p := Int.natCast_pos.mpr inst₁.p_pos
  have hrel_seq : ∀ j ∈ seq, inst₁.release j = inst₂.release j := by
    intro j hj
    have hj_sched : j ∈ (inst₁.leftShiftSchedule seq).scheduled := by
      rw [← mem_jobSequence_iff, hseq]; exact hj
    obtain ⟨s, hs⟩ := (mem_scheduled_iff_exists _ j).mp hj_sched
    have h1 := hval.release_le hs
    have h2 := (inInterval_iff.mp hI j s hs).2
    exact (hr j).2 (by omega)
  have hsched_eq : inst₂.leftShiftSchedule seq = inst₁.leftShiftSchedule seq :=
    (leftShiftSchedule_congr hp hrel_seq).symm
  refine ⟨hsched_eq, ?_, ?_⟩
  · rw [hsched_eq, isValid_iff]
    refine ⟨?_, ?_⟩
    · intro j s hs
      have hj_seq : j ∈ seq := by
        rw [← hseq, mem_jobSequence_iff, mem_scheduled_iff_exists]; exact ⟨s, hs⟩
      have h1 := hval.release_le hs
      have h2 := hval.finish_le_deadline hs
      have h3 := (inInterval_iff.mp hI j s hs).2
      refine ⟨by rw [← hrel_seq j hj_seq]; exact h1, ?_⟩
      by_cases hdt : inst₁.deadline j ≤ t
      · rw [← (hd j).2 hdt, ← hp]; exact h2
      · have hgt2 : t < inst₂.deadline j := by
          by_contra hle; push Not at hle
          exact hdt ((hd j).1.mpr hle)
        rw [← hp]; omega
    · intro i j ti tj hne hi hj
      rw [← hp]
      exact hval.nonoverlap hne hi hj
  · rw [hsched_eq, inInterval_iff]
    intro j s hs
    rw [← hp]
    exact inInterval_iff.mp hI j s hs

private theorem validSeqsUpTo_indist {n : ℕ} {inst₁ inst₂ : Instance n} {t : ℤ}
    (hind : IndistinguishableUpTo inst₁ inst₂ t) :
    validSeqsUpTo inst₁ t = validSeqsUpTo inst₂ t := by
  have hsub : ∀ {a b : Instance n}, IndistinguishableUpTo a b t →
      validSeqsUpTo a t ⊆ validSeqsUpTo b t := by
    intro a b hab seq hseq
    classical
    unfold validSeqsUpTo at hseq
    have hprops := (Finset.mem_filter.mp hseq).2
    obtain ⟨hnd, hval, hI, hjseq⟩ := hprops
    obtain ⟨heq, hval', hI'⟩ := leftShiftSchedule_eq_of_indist hab hval hI hjseq
    exact mem_validSeqsUpTo_of_nodup hnd hval' hI' (by rw [heq]; exact hjseq)
  have hsym : IndistinguishableUpTo inst₂ inst₁ t := by
    obtain ⟨hp, hr, hd, hord⟩ := hind
    refine ⟨hp.symm, ?_, ?_, ?_⟩
    · intro j
      exact ⟨(hr j).1.symm, fun h2 ↦ ((hr j).2 ((hr j).1.mpr h2)).symm⟩
    · intro j
      exact ⟨(hd j).1.symm, fun h2 ↦ ((hd j).2 ((hd j).1.mpr h2)).symm⟩
    · intro i j hi hj
      have hi1 : t < inst₁.deadline i := by
        by_contra hle; push Not at hle
        exact absurd ((hd i).1.mp hle) (not_le.mpr hi)
      have hj1 : t < inst₁.deadline j := by
        by_contra hle; push Not at hle
        exact absurd ((hd j).1.mp hle) (not_le.mpr hj)
      exact (hord i j hi1 hj1).symm
  exact Finset.Subset.antisymm (hsub hind) (hsub hsym)

private theorem isLTRDerivation_validSeqsUpTo {n : ℕ} (inst : Instance n)
    (hnonneg : ∀ j, 0 ≤ inst.release j) :
    ∀ (seq : List (Fin n)) (t : ℤ), 0 ≤ t → seq ∈ validSeqsUpTo inst t →
      IsLTRDerivation (validSeqsUpTo inst) inst t seq := by
  intro seq
  induction seq using List.reverseRecOn with
  | nil =>
    intro t ht hmem
    have h0 : ([] : List (Fin n)) ∈ validSeqsUpTo inst 0 := by
      refine mem_validSeqsUpTo_of_nodup List.nodup_nil ?_ ?_ ?_
      · rw [leftShiftSchedule_nil]; exact isValid_empty inst
      · rw [leftShiftSchedule_nil]; exact inInterval_empty inst 0 0
      · rw [leftShiftSchedule_nil]; exact jobSequence_empty
    rcases lt_or_eq_of_le ht with hpos | rfl
    · exact IsLTRDerivation.carry hpos hmem (IsLTRDerivation.base h0)
    · exact IsLTRDerivation.base h0
  | append_singleton s j ih =>
    intro t ht hmem
    classical
    unfold validSeqsUpTo at hmem
    obtain ⟨hnd, hval, hI, _⟩ := (Finset.mem_filter.mp hmem).2
    obtain ⟨hval_s, ⟨tj, hj_start, hI_s, htb⟩, hseq_s⟩ :=
      leftShiftSchedule_prefix_of_append hnd hval hI
    have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    have htj_nonneg : 0 ≤ tj := le_trans (hnonneg j) (hval.release_le hj_start)
    have hnd_s : s.Nodup := (List.nodup_append.mp hnd).1
    have hs_mem : s ∈ validSeqsUpTo inst tj :=
      mem_validSeqsUpTo_of_nodup hnd_s hval_s hI_s hseq_s
    have hder_s := ih tj htj_nonneg hs_mem
    have htj_lt : tj + (inst.p : ℤ) ≤ t := htb
    have hdj : tj + (inst.p : ℤ) ≤ inst.deadline j := hval.finish_le_deadline hj_start
    have hsj_at : s ++ [j] ∈ validSeqsUpTo inst (tj + (inst.p : ℤ)) := by
      refine mem_validSeqsUpTo_of_nodup hnd hval ?_ (Finset.mem_filter.mp hmem).2.2.2.2
      rw [inInterval_iff]
      intro k tk hk
      have h1 := (inInterval_iff.mp hI k tk hk).1
      by_cases hkj : k = j
      · subst hkj; rw [hj_start] at hk; cases hk; exact ⟨h1, le_rfl⟩
      · have hk_s : k ∈ s := by
          have : k ∈ (inst.leftShiftSchedule (s ++ [j])).jobSequence :=
            (mem_jobSequence_iff _ k).mpr ((mem_scheduled_iff_exists _ k).mpr ⟨tk, hk⟩)
          rw [(Finset.mem_filter.mp hmem).2.2.2.2] at this
          simp only [List.mem_append, List.mem_singleton] at this
          exact this.resolve_right hkj
        -- `k` finishes `≤ tj < tj + p`.
        have hlt_j : tk < tj := by
          by_contra hge; push Not at hge
          rcases hval.nonoverlap hkj hk hj_start with h | h
          · omega
          · have hpw := jobSequence_pairwise_start_lt hval
            rw [(Finset.mem_filter.mp hmem).2.2.2.2, List.pairwise_append] at hpw
            have := hpw.2.2 k hk_s j List.mem_cons_self tk tj hk hj_start
            omega
        have := hval.lt_add_p_le hk hj_start hlt_j
        omega
    have hder_at : IsLTRDerivation (validSeqsUpTo inst) inst (tj + (inst.p : ℤ)) (s ++ [j]) :=
      IsLTRDerivation.append (by omega) hsj_at hdj hder_s
    rcases lt_or_eq_of_le htj_lt with hlt | heq
    · exact IsLTRDerivation.carry hlt hmem hder_at
    · rwa [← heq]

/-- Non-vacuity witness: there exists a genuine `LeftToRightDP` algorithm satisfying all axioms
of the model, so `ltrDP_exponential_lower_bound` is non-vacuous. -/
theorem leftToRightDP_nonempty : Nonempty LeftToRightDP := by
  classical
  refine ⟨⟨fun inst t ↦ validSeqsUpTo inst t,
    fun inst ↦ (exists_isValid_throughput_eq_optThroughput inst).choose.jobSequence,
    fun inst₁ inst₂ t hind ↦ validSeqsUpTo_indist hind, ?_, ?_⟩⟩
  · intro n inst hnonneg
    set S := (exists_isValid_throughput_eq_optThroughput inst).choose
    have hSval : S.IsValid inst :=
      (exists_isValid_throughput_eq_optThroughput inst).choose_spec.1
    obtain ⟨hval', hsched', hseq'⟩ := leftShiftSchedule_of_isValid hSval
    set tEndNat : ℕ := Finset.univ.sup fun j : Fin n ↦ (inst.deadline j).toNat
    set tEnd : ℤ := (tEndNat : ℤ)
    have htEnd0 : 0 ≤ tEnd := Int.natCast_nonneg tEndNat
    have hI' : (inst.leftShiftSchedule S.jobSequence).InInterval inst 0 tEnd := by
      rw [inInterval_iff]
      intro j t hj
      have h1 : 0 ≤ t := le_trans (hnonneg j) (hval'.release_le hj)
      have h2 : t + (inst.p : ℤ) ≤ inst.deadline j := hval'.finish_le_deadline hj
      have h3 : (inst.deadline j).toNat ≤ tEndNat :=
        Finset.le_sup (f := fun k : Fin n ↦ (inst.deadline k).toNat) (Finset.mem_univ j)
      have h4 : inst.deadline j ≤ tEnd := by
        have hle : ((inst.deadline j).toNat : ℤ) ≤ tEnd := Int.ofNat_le.mpr h3
        omega
      exact ⟨h1, le_trans h2 h4⟩
    have hmem : S.jobSequence ∈ validSeqsUpTo inst tEnd :=
      mem_validSeqsUpTo_of_nodup (jobSequence_nodup S) hval' hI' hseq'
    exact ⟨tEnd, isLTRDerivation_validSeqsUpTo inst hnonneg S.jobSequence tEnd htEnd0 hmem⟩
  · intro n inst _
    set S := (exists_isValid_throughput_eq_optThroughput inst).choose
    have hspec := (exists_isValid_throughput_eq_optThroughput inst).choose_spec
    obtain ⟨hval', hsched', hseq'⟩ := leftShiftSchedule_of_isValid hspec.1
    refine ⟨?_, hseq'⟩
    rw [isOptimal_iff_optThroughput]
    refine ⟨hval', ?_⟩
    rw [throughput_eq_card, hsched', ← throughput_eq_card]
    exact hspec.2

end Papers.arxiv_cs_0410046
