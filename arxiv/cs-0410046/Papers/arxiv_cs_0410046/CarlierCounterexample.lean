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

public import Papers.arxiv_cs_0410046.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Counter-Example to Carlier's Maximization Algorithm

Formalizes Section 3 (`sec: carlier's algorithm`, `main.tex:385-452`) of Chrobak, Dürr, Jawor,
Kowalik, and Kurowski, *"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"*
(`arXiv:cs/0410046`).

## Main definitions

- `carlierMaxTable`, `carlierMaxOutput`: Carlier's proposed maximization algorithm
  (`Algorithm 1`, `main.tex:393-405`).
- `carlierCounterexample`: the 3-job counter-example instance `{A, B, C}` with `p = 2`,
  `(r_A, d_A) = (0, 2)`, `(r_B, d_B) = (3, 5)`, `(r_C, d_C) = (1, 7)` (Figure 1,
  `main.tex:416-452`).

## Main results

- `carlierCounterexample_standing`: `carlierCounterexample` satisfies all Section 2 standing
  assumptions.
- `carlierCounterexample_optThroughput`: the optimal throughput of `carlierCounterexample` is `3`,
  achieved by `(A, B, C)`.
- `carlierMaxTable_counterexample`: verifies every cell of the Figure 1 table (`k = 1, 2, 3`,
  `x = 0, ..., 7`).
- `carlierMaxAlgorithm_not_optimal`: Carlier's Algorithm 1 outputs `[B, C]` of throughput `2 < 3`,
  disproving optimality of Algorithm 1.
-/

public section

namespace Papers.arxiv_cs_0410046

/-- Pick the earliest-deadline job (breaking ties by smaller index) from a nonempty candidate
list. -/
private def earliestDeadlineJob {n : ℕ} (inst : Instance n) : List (Fin n) → Option (Fin n)
  | [] => none
  | j :: rest =>
    match earliestDeadlineJob inst rest with
    | none => some j
    | some m =>
      if inst.deadline j < inst.deadline m ∨ (inst.deadline j = inst.deadline m ∧ j.val ≤ m.val)
      then some j else some m

/-- Dynamic programming table `S_x^k` of Carlier's maximization algorithm
(`Algorithm 1`, `main.tex:393-405`). Returns `none` when `S_x^k` is undefined and `some seq`
giving the job ordering otherwise. -/
def carlierMaxTable {n : ℕ} (inst : Instance n) : ℕ → ℕ → Option (List (Fin n))
  | 0, _ => some []
  | _ + 1, 0 => none
  | k + 1, x + 1 =>
    if inst.p ≤ x + 1 then
      match carlierMaxTable inst k (x + 1 - inst.p) with
      | none => carlierMaxTable inst (k + 1) x
      | some seq =>
        let cand := (List.finRange n).filter fun j ↦
          decide (inst.release j + inst.p ≤ (x + 1 : ℤ) ∧ j ∉ seq ∧
            (x + 1 : ℤ) ≤ inst.deadline j)
        match earliestDeadlineJob inst cand with
        | none => carlierMaxTable inst (k + 1) x
        | some m => some (seq ++ [m])
    else
      none

/-- Helper scanning `k` downward from `kMax` to find the largest `k` with `S_{dMax}^k` defined. -/
private def carlierMaxSelect {n : ℕ} (inst : Instance n) (dMax : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 =>
    match carlierMaxTable inst (k + 1) dMax with
    | some seq => seq
    | none => carlierMaxSelect inst dMax k

/-- Output job sequence of Carlier's Algorithm 1 (`main.tex:404`): `S_{dMax}^k` for the largest
`k ≤ n` such that `S_{dMax}^k` is defined. -/
def carlierMaxOutput {n : ℕ} (inst : Instance n) (dMax : ℕ) : List (Fin n) :=
  carlierMaxSelect inst dMax n

/-- Job `A` in the Figure 1 counter-example (`r_A = 0, d_A = 2`). -/
@[expose] def jobA : Fin 3 := ⟨0, by omega⟩

/-- Job `B` in the Figure 1 counter-example (`r_B = 3, d_B = 5`). -/
@[expose] def jobB : Fin 3 := ⟨1, by omega⟩

/-- Job `C` in the Figure 1 counter-example (`r_C = 1, d_C = 7`). -/
@[expose] def jobC : Fin 3 := ⟨2, by omega⟩

/-- The 3-job counter-example instance `{A, B, C}` of Figure 1 (`main.tex:416-444`):
`p = 2`, `(r_A, d_A) = (0, 2)`, `(r_B, d_B) = (3, 5)`, `(r_C, d_C) = (1, 7)`. -/
@[expose]
def carlierCounterexample : Instance 3 where
  p := 2
  p_pos := by omega
  release
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 3
    | ⟨2, _⟩ => 1
  deadline
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 5
    | ⟨2, _⟩ => 7

/-- The optimal schedule `(A, B, C)` executing `A` on `[0, 2]`, `B` on `[3, 5]`, and `C` on
`[5, 7]`. -/
@[expose]
def carlierCounterexampleOptSchedule : Schedule 3 where
  start
    | ⟨0, _⟩ => some 0
    | ⟨1, _⟩ => some 3
    | ⟨2, _⟩ => some 5

/-- `carlierCounterexample` satisfies all standing assumptions of Section 2. -/
theorem carlierCounterexample_standing : carlierCounterexample.StandingAssumptions := by
  rw [standingAssumptions_iff, isDeadlineOrdered_iff, isFeasiblyBounded_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [carlierCounterexample]
  · intro j
    fin_cases j <;> simp [carlierCounterexample]
  · intro j
    fin_cases j <;> simp [carlierCounterexample]
  · intro _
    exact ⟨jobA, rfl⟩

/-- `carlierCounterexampleOptSchedule` is valid with throughput `3`. -/
theorem carlierCounterexampleOptSchedule_isValid :
    carlierCounterexampleOptSchedule.IsValid carlierCounterexample := by
  rw [isValid_iff]
  refine ⟨?_, ?_⟩
  · intro j t hj
    fin_cases j <;> simp [carlierCounterexampleOptSchedule, carlierCounterexample] at hj ⊢ <;> omega
  · intro i j ti tj hne hi hj
    fin_cases i <;> fin_cases j <;>
      simp [carlierCounterexampleOptSchedule, carlierCounterexample] at hne hi hj ⊢ <;> omega

theorem carlierCounterexampleOptSchedule_throughput :
    carlierCounterexampleOptSchedule.throughput = 3 := by
  decide

/-- The optimal schedule `(A, B, C)` is optimal and `optThroughput = 3`. -/
theorem carlierCounterexampleOptSchedule_isOptimal :
    carlierCounterexampleOptSchedule.IsOptimal carlierCounterexample := by
  rw [isOptimal_iff]
  refine ⟨carlierCounterexampleOptSchedule_isValid, fun S' _ ↦ ?_⟩
  rw [carlierCounterexampleOptSchedule_throughput]
  exact throughput_le S'

theorem carlierCounterexample_optThroughput :
    carlierCounterexample.optThroughput = 3 := by
  have h := (isOptimal_iff_optThroughput.mp carlierCounterexampleOptSchedule_isOptimal).2
  rw [carlierCounterexampleOptSchedule_throughput] at h
  exact h.symm

/-- Exact verification of the Figure 1 table (`main.tex:431-436`) for `k = 1, 2, 3` and
`x = 0, ..., 7`. -/
theorem carlierMaxTable_counterexample :
    (List.range 8).map (carlierMaxTable carlierCounterexample 1) =
      [none, none, some [jobA], some [jobC], some [jobC],
       some [jobB], some [jobC], some [jobC]] ∧
    (List.range 8).map (carlierMaxTable carlierCounterexample 2) =
      [none, none, none, none, some [jobA, jobC],
       some [jobC, jobB], some [jobC, jobB], some [jobB, jobC]] ∧
    (List.range 8).map (carlierMaxTable carlierCounterexample 3) =
      [none, none, none, none, none, none, none, none] := by
  simp [carlierMaxTable, earliestDeadlineJob, carlierCounterexample, jobA, jobB, jobC,
    List.range_succ, List.finRange]

/-- On the Figure 1 counter-example (`d_max = 7`), Carlier's Algorithm 1 outputs `[B, C]`. -/
theorem carlierMaxOutput_counterexample :
    carlierMaxOutput carlierCounterexample 7 = [jobB, jobC] := by
  simp [carlierMaxOutput, carlierMaxSelect, carlierMaxTable, earliestDeadlineJob,
    carlierCounterexample, jobB, jobC, List.finRange]

/-- Refutation of Carlier's maximization algorithm (Section 3, `main.tex:414-452`):
there exists a 3-job instance satisfying all Section 2 standing assumptions (with `d_max = 7`) on
which Carlier's Algorithm 1 outputs a schedule of strictly suboptimal throughput (`2 < 3`). -/
theorem carlierMaxAlgorithm_not_optimal :
    ∃ (n : ℕ) (inst : Instance n) (dMax : ℕ),
      inst.StandingAssumptions ∧
      (∀ j : Fin n, inst.deadline j ≤ dMax) ∧
      (carlierMaxOutput inst dMax).length < inst.optThroughput := by
  refine ⟨3, carlierCounterexample, 7, carlierCounterexample_standing, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [carlierCounterexample]
  · rw [carlierMaxOutput_counterexample, carlierCounterexample_optThroughput]
    decide

end Papers.arxiv_cs_0410046
