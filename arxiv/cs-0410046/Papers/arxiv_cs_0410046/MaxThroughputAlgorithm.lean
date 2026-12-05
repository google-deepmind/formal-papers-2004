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

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_cs_0410046.DPTheory
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_cs_0410046.TimeGrid

/-!
# An `O(n^5)`-Time Algorithm for `1 | r_j; p_j = p | ∑ U_j`

Formalizes Theorem 1 (Section 5, `sec: A Maximization Algorithm`, `main.tex:681-799`) of Chrobak,
Dürr, Jawor, Kowalik, and Kurowski, *"A Note on Scheduling Equal-Length Jobs to Maximize
Throughput"* (`arXiv:cs/0410046`), using the repaired `α ≤ r_k` guard documented in `DPTheory.lean`.

## Main definitions

- `solveMaxThroughput`: computable `Cslib.Algorithms.Lean.TimeM ℕ (Schedule n)` algorithm solving
  $1 \mid r_j; p_j = p \mid \sum U_j$ for any `Instance n` (without assuming pre-sorted deadlines,
  `r_j + p ≤ d_j`, or `min r_i = 0`), by:
  1. sorting jobs by deadline via `Cslib.Algorithms.Lean.TimeM.mergeSort` and computing the
     inverse permutation in `O(n)` steps (`TimeGrid.lean`),
  2. constructing the sorted deduplicated grid `Θ'` (`|Θ'| ≤ n(n + 2)`) and precomputing `O(1)`
     grid-index maps `rIdx` and `nextP`,
  3. running the `n`-phase dynamic programming table with `O(1)` index-based inner lookups, and
  4. reconstructing an optimal schedule from stored backpointers in `O(n^2)` steps.
- `worstCaseSolveTime`: worst-case `TimeM` step count over all `n`-job instances.

## Main results

- `solveMaxThroughput_isOptimal`: for every `n` and `inst : Instance n`,
  `(solveMaxThroughput inst).ret.IsOptimal inst`.
- `solveMaxThroughput_time_le`: for every `n` and `inst : Instance n`,
  `(solveMaxThroughput inst).time ≤ 120 * n ^ 5`.
- `theorem_one_O_n5`: Theorem 1 (`main.tex:681-683`), combining universal optimality with
  `Asymptotics.IsBigO Filter.atTop (fun n ↦ (worstCaseSolveTime n : ℝ)) (fun n ↦ (n : ℝ) ^ 5)`.
- `solveMaxThroughput_nonvacuous_witness`: concrete non-vacuity witness on a 3-job instance.
-/

public section

namespace Papers.arxiv_cs_0410046

open Cslib.Algorithms.Lean

/-! ### Phase 4: The `O(n^5)` Indexed Dynamic Programming Table -/

/-- A cell in the DP table: minimal makespan index in `Fin M` (or `none` for `+∞`), together
with an optional backpointer `(x, γIdx)` recording the job split when job `k` is scheduled. -/
private structure DPCell (M : ℕ) where
  val : Option (Fin M)
  bp : Option (ℕ × Fin M)

/-- Choose the cell with smaller makespan index (`none` represents `+∞`). -/
private def betterCell {M : ℕ} (c₁ c₂ : DPCell M) : DPCell M :=
  match c₁.val, c₂.val with
  | none, _ => c₂
  | some _, none => c₁
  | some b₁, some b₂ => if b₂.val < b₁.val then c₂ else c₁

private theorem betterCell_val_eq_left_or_right {M : ℕ} (c₁ c₂ : DPCell M) :
    betterCell c₁ c₂ = c₁ ∨ betterCell c₁ c₂ = c₂ := by
  unfold betterCell
  cases c₁.val <;> cases c₂.val
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem betterCell_le_left {M : ℕ} (c₁ c₂ : DPCell M) {b₁ : Fin M}
    (h₁ : c₁.val = some b₁) :
    ∃ b : Fin M, (betterCell c₁ c₂).val = some b ∧ b.val ≤ b₁.val := by
  unfold betterCell
  rw [h₁]
  cases h₂ : c₂.val with
  | none => exact ⟨b₁, h₁, le_rfl⟩
  | some b₂ =>
    dsimp only
    split_ifs with hlt
    · exact ⟨b₂, h₂, le_of_lt hlt⟩
    · exact ⟨b₁, h₁, le_rfl⟩

private theorem betterCell_le_right {M : ℕ} (c₁ c₂ : DPCell M) {b₂ : Fin M}
    (h₂ : c₂.val = some b₂) :
    ∃ b : Fin M, (betterCell c₁ c₂).val = some b ∧ b.val ≤ b₂.val := by
  unfold betterCell
  rw [h₂]
  cases h₁ : c₁.val with
  | none => exact ⟨b₂, h₂, le_rfl⟩
  | some b₁ =>
    dsimp only
    split_ifs with hlt
    · exact ⟨b₂, h₂, le_rfl⟩
    · exact ⟨b₁, h₁, by omega⟩

/-- One layer of the DP table: indexed by `(a : Fin M, u : Fin (n + 1))`. -/
private abbrev DPLayer (M n : ℕ) := Vector (Vector (DPCell M) (n + 1)) M

/-- Evaluate a single split `(x, y = u - x)` for scheduling job `k` in `O(1)` time. -/
private def evalSplit {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (prev : DPLayer M n) (rkIdx : Fin M) (dk : ℤ) (a : Fin M) (u : ℕ) (hu : u + 1 ≤ n)
    (x : ℕ) (hx : x ≤ u) : DPCell M :=
  match prev[a.val][x]'(by omega) |>.val with
  | none => ⟨none, none⟩
  | some b1Idx =>
    let γIdx : Fin M := if rkIdx ≤ b1Idx then b1Idx else rkIdx
    if grid[γIdx.val] + (inst.p : ℤ) ≤ dk then
      match prev[γIdx.val][u - x]'(by omega) |>.val with
      | none => ⟨none, none⟩
      | some βIdx => ⟨some βIdx, some (x, γIdx)⟩
    else
      ⟨none, none⟩

/-- Inner `x`-loop (`x = 0, ..., u`) taking `u + 1` ticks. -/
private def bestSplitAuxM {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (prev : DPLayer M n) (rkIdx : Fin M) (dk : ℤ) (a : Fin M) (u : ℕ) (hu : u + 1 ≤ n) :
    (x : ℕ) → x ≤ u → TimeM ℕ (DPCell M)
  | 0, hx => do
    let _ ← TimeM.tick 1
    return evalSplit inst grid prev rkIdx dk a u hu 0 hx
  | x + 1, hx => do
    let _ ← TimeM.tick 1
    let rest ← bestSplitAuxM inst grid prev rkIdx dk a u hu x (by omega)
    let cur := evalSplit inst grid prev rkIdx dk a u hu (x + 1) hx
    return betterCell rest cur

private theorem bestSplitAuxM_time_le {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (prev : DPLayer M n) (rkIdx : Fin M) (dk : ℤ) (a : Fin M) (u : ℕ) (hu : u + 1 ≤ n) :
    ∀ (x : ℕ) (hx : x ≤ u), (bestSplitAuxM inst grid prev rkIdx dk a u hu x hx).time ≤ x + 1
  | 0, _ => by simp [bestSplitAuxM, TimeM.time_tick]
  | x + 1, hx => by
    have ih := bestSplitAuxM_time_le inst grid prev rkIdx dk a u hu x (by omega)
    simp only [bestSplitAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega

private theorem bestSplitAuxM_exists_eq {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (prev : DPLayer M n) (rkIdx : Fin M) (dk : ℤ) (a : Fin M) (u : ℕ) (hu : u + 1 ≤ n) :
    ∀ (x : ℕ) (hx : x ≤ u),
      ∃ x₀ : ℕ, ∃ hx₀ : x₀ ≤ x,
        (bestSplitAuxM inst grid prev rkIdx dk a u hu x hx).ret =
          evalSplit inst grid prev rkIdx dk a u hu x₀ (le_trans hx₀ hx)
  | 0, _ => ⟨0, le_rfl, by simp [bestSplitAuxM]⟩
  | x + 1, hx => by
    simp only [bestSplitAuxM, TimeM.ret_bind, TimeM.ret_pure]
    rcases betterCell_val_eq_left_or_right _ _ with h | h
    · rw [h]
      obtain ⟨x₀, hx₀, heq⟩ := bestSplitAuxM_exists_eq inst grid prev rkIdx dk a u hu x (by omega)
      exact ⟨x₀, Nat.le_succ_of_le hx₀, heq⟩
    · rw [h]
      exact ⟨x + 1, le_rfl, rfl⟩

private theorem bestSplitAuxM_le_evalSplit {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (prev : DPLayer M n) (rkIdx : Fin M) (dk : ℤ) (a : Fin M) (u : ℕ) (hu : u + 1 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ u) (x : ℕ) (hx : x ≤ m) (b : Fin M),
      (evalSplit inst grid prev rkIdx dk a u hu x (le_trans hx hm)).val = some b →
      ∃ b' : Fin M, (bestSplitAuxM inst grid prev rkIdx dk a u hu m hm).ret.val = some b' ∧
        b'.val ≤ b.val
  | 0, hm, x, hx, b, hval => by
    have hx0 : x = 0 := by omega
    subst hx0
    exact ⟨b, by simpa [bestSplitAuxM] using hval, le_rfl⟩
  | m + 1, hm, x, hx, b, hval => by
    simp only [bestSplitAuxM, TimeM.ret_bind, TimeM.ret_pure]
    rcases lt_or_eq_of_le hx with hlt | rfl
    · obtain ⟨b₁, hb₁, hle₁⟩ :=
        bestSplitAuxM_le_evalSplit inst grid prev rkIdx dk a u hu m (by omega) x (by omega) b hval
      obtain ⟨b', hb', hle'⟩ := betterCell_le_left _ _ hb₁
      exact ⟨b', hb', le_trans hle' hle₁⟩
    · exact betterCell_le_right _ _ hval

/-- Phase `0` initialization of the DP table. -/
private def initLayerM (M n : ℕ) (nextP : Vector (Option (Fin M)) M) : TimeM ℕ (DPLayer M n) :=
  vecOfFnM M fun a ↦
    vecOfFnM (n + 1) fun u ↦ do
      let _ ← TimeM.tick 1
      return if u.val = 0 then ⟨nextP[a.val], none⟩ else ⟨none, none⟩

private theorem initLayerM_time_le (M n : ℕ) (nextP : Vector (Option (Fin M)) M) :
    (initLayerM M n nextP).time ≤ M * ((n + 1) * 2 + 1) := by
  unfold initLayerM
  refine vecOfFnM_time_le M _ ((n + 1) * 2) fun a ↦ ?_
  refine vecOfFnM_time_le (n + 1) _ 1 fun u ↦ ?_
  simp [TimeM.time_tick]

/-- One DP phase advancing from layer `k` to layer `k + 1` (incorporating job `k`). -/
private def stepLayerM {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (nextP : Vector (Option (Fin M)) M) (rIdx : Vector (Fin M) n) (k : Fin n)
    (prev : DPLayer M n) : TimeM ℕ (DPLayer M n) :=
  let rkIdx := rIdx[k.val]
  let dk := inst.deadline k
  vecOfFnM M fun a ↦
    vecOfFnM (n + 1) fun u ↦
      match hu_eq : u.val with
      | 0 => do
        let _ ← TimeM.tick 1
        return ⟨nextP[a.val], none⟩
      | u' + 1 =>
        let skipCell : DPCell M := ⟨prev[a.val][u.val].val, none⟩
        if a.val ≤ rkIdx.val then do
          let cand ← bestSplitAuxM inst grid prev rkIdx dk a u' (by omega) u' le_rfl
          let _ ← TimeM.tick 1
          return betterCell skipCell cand
        else do
          let _ ← TimeM.tick 1
          return skipCell

private theorem stepLayerM_time_le {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (nextP : Vector (Option (Fin M)) M) (rIdx : Vector (Fin M) n) (k : Fin n)
    (prev : DPLayer M n) :
    (stepLayerM inst grid nextP rIdx k prev).time ≤ M * ((n + 1) * (n + 3) + 1) := by
  unfold stepLayerM
  dsimp only
  refine vecOfFnM_time_le M _ ((n + 1) * (n + 3)) fun a ↦ ?_
  refine vecOfFnM_time_le (n + 1) _ (n + 2) fun u ↦ ?_
  split
  · simp [TimeM.time_tick]
  · rename_i u' hu'
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have h := bestSplitAuxM_time_le inst grid prev rIdx[k.val] (inst.deadline k) a u'
        (by omega) u' le_rfl
      omega
    · simp [TimeM.time_tick]

/-- Run all `n` phases and collect all `n + 1` DP layers in reverse chronological order. -/
private def runLayersAuxM {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (nextP : Vector (Option (Fin M)) M) (rIdx : Vector (Fin M) n) :
    (k : ℕ) → k ≤ n → TimeM ℕ (List (DPLayer M n))
  | 0, _ => do
    let l0 ← initLayerM M n nextP
    return [l0]
  | k + 1, hk => do
    let prevs ← runLayersAuxM inst grid nextP rIdx k (by omega)
    match prevs with
    | [] => pure []
    | prev :: _ => do
      let next ← stepLayerM inst grid nextP rIdx ⟨k, by omega⟩ prev
      return next :: prevs

private theorem runLayersAuxM_length {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (nextP : Vector (Option (Fin M)) M) (rIdx : Vector (Fin M) n) :
    ∀ (k : ℕ) (hk : k ≤ n), (runLayersAuxM inst grid nextP rIdx k hk).ret.length = k + 1
  | 0, _ => by simp [runLayersAuxM]
  | k + 1, hk => by
    have ih := runLayersAuxM_length inst grid nextP rIdx k (by omega)
    unfold runLayersAuxM
    simp only [TimeM.ret_bind]
    cases h : (runLayersAuxM inst grid nextP rIdx k (by omega)).ret with
    | nil => rw [h] at ih; simp at ih
    | cons prev rest =>
      rw [h] at ih
      simp [ih]

private theorem runLayersAuxM_time_le {n M : ℕ} (inst : Instance n) (grid : Vector ℤ M)
    (nextP : Vector (Option (Fin M)) M) (rIdx : Vector (Fin M) n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (runLayersAuxM inst grid nextP rIdx k hk).time ≤
        M * ((n + 1) * 2 + 1) + k * (M * ((n + 1) * (n + 3) + 1))
  | 0, _ => by
    simp only [runLayersAuxM, TimeM.time_bind, TimeM.time_pure, add_zero, zero_mul]
    exact initLayerM_time_le M n nextP
  | k + 1, hk => by
    have ih := runLayersAuxM_time_le inst grid nextP rIdx k (by omega)
    unfold runLayersAuxM
    simp only [TimeM.time_bind]
    cases h : (runLayersAuxM inst grid nextP rIdx k (by omega)).ret with
    | nil =>
      simp only [TimeM.time_pure, add_zero]
      exact le_trans ih (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _)
    | cons prev rest =>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have hst := stepLayerM_time_le inst grid nextP rIdx ⟨k, by omega⟩ prev
      rw [Nat.add_mul k 1, one_mul]
      omega

/-- Extract layer `k` (`0 ≤ k ≤ n`) from the reverse-chronological vector `layers` of
length `n + 1`. -/
private def getLayer {M n : ℕ} (layers : Vector (DPLayer M n) (n + 1)) (k : ℕ) (hk : k ≤ n) :
    DPLayer M n :=
  layers[n - k]'(by omega)

/-! ### Phase 5: Selecting Optimal `u*` and Reconstructing the Schedule -/

/-- Scan `u = 0, ..., n` to find the largest `u` with finite `B^n_{0, u}`. -/
private def findBestUAuxM {M n : ℕ} (topLayer : DPLayer M n) (hM : 0 < M) :
    (u : ℕ) → u ≤ n → TimeM ℕ ℕ
  | 0, _ => do let _ ← TimeM.tick 1; return 0
  | u + 1, hu => do
    let _ ← TimeM.tick 1
    if (topLayer[0]'hM)[u + 1]'(by omega) |>.val |>.isSome then
      return u + 1
    else
      findBestUAuxM topLayer hM u (by omega)

private theorem findBestUAuxM_time_le {M n : ℕ} (topLayer : DPLayer M n) (hM : 0 < M) :
    ∀ (u : ℕ) (hu : u ≤ n), (findBestUAuxM topLayer hM u hu).time ≤ u + 1
  | 0, _ => by simp [findBestUAuxM, TimeM.time_tick]
  | u + 1, hu => by
    simp only [findBestUAuxM, TimeM.time_bind, TimeM.time_tick]
    split_ifs
    · simp
    · have ih := findBestUAuxM_time_le topLayer hM u (by omega)
      omega

private theorem findBestUAuxM_le {M n : ℕ} (topLayer : DPLayer M n) (hM : 0 < M) :
    ∀ (u : ℕ) (hu : u ≤ n), (findBestUAuxM topLayer hM u hu).ret ≤ u
  | 0, _ => by simp [findBestUAuxM]
  | u + 1, hu => by
    simp only [findBestUAuxM, TimeM.ret_bind]
    split_ifs
    · simp
    · exact Nat.le_succ_of_le (findBestUAuxM_le topLayer hM u (by omega))

private theorem findBestUAuxM_spec {M n : ℕ} (topLayer : DPLayer M n) (hM : 0 < M)
    (h0 : ((topLayer[0]'hM)[0]'(Nat.succ_pos n)).val.isSome = true) :
    ∀ (u : ℕ) (hu : u ≤ n),
      let best := (findBestUAuxM topLayer hM u hu).ret
      have hle : best ≤ u := findBestUAuxM_le topLayer hM u hu
      ((topLayer[0]'hM)[best]'(by omega)).val.isSome = true ∧
      ∀ (v : ℕ) (hv : v ≤ u), ((topLayer[0]'hM)[v]'(by omega)).val.isSome = true → v ≤ best
  | 0, _ => by
    refine ⟨?_, fun v hv _ ↦ by simpa [findBestUAuxM] using hv⟩
    simpa [findBestUAuxM] using h0
  | u + 1, hu => by
    dsimp only
    simp only [findBestUAuxM, TimeM.ret_bind]
    split_ifs with hs
    · refine ⟨?_, fun v hv _ ↦ by simpa using hv⟩
      simpa using hs
    · have ⟨h2, h3⟩ := findBestUAuxM_spec topLayer hM h0 u (by omega)
      refine ⟨h2, fun v hv hv_some ↦ ?_⟩
      rcases lt_or_eq_of_le hv with hlt | rfl
      · exact h3 v (by omega) hv_some
      · exact absurd hv_some hs

/-- Reconstruct a list of `(job, startTime)` pairs from backpointers in `O(u * k) ≤ O(n^2)` time,
using an accumulator `acc` to avoid list appends. -/
private def reconstructAuxM {M n : ℕ} (grid : Vector ℤ M)
    (layers : Vector (DPLayer M n) (n + 1)) :
    (k : ℕ) → k ≤ n → Fin M → (u : ℕ) → u ≤ n → List (Fin n × ℤ) → TimeM ℕ (List (Fin n × ℤ))
  | 0, _, _, _, _, acc => do
    let _ ← TimeM.tick 1
    return acc
  | k + 1, hk, a, u, hu, acc =>
    if hu0 : u = 0 then do
      let _ ← TimeM.tick 1
      return acc
    else
      match (getLayer layers (k + 1) hk)[a.val][u].bp with
      | none => do
        let _ ← TimeM.tick 1
        reconstructAuxM grid layers k (by omega) a u hu acc
      | some (x, γIdx) =>
        if hx : x < u then do
          let _ ← TimeM.tick 1
          let acc₁ ← reconstructAuxM grid layers k (by omega) γIdx (u - 1 - x) (by omega) acc
          reconstructAuxM grid layers k (by omega) a x (by omega)
            ((⟨k, by omega⟩, grid[γIdx.val]) :: acc₁)
        else do
          let _ ← TimeM.tick 1
          return acc

private theorem reconstructAuxM_time_le {M n : ℕ} (grid : Vector ℤ M)
    (layers : Vector (DPLayer M n) (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Fin M) (u : ℕ) (hu : u ≤ n) (acc : List (Fin n × ℤ)),
      (reconstructAuxM grid layers k hk a u hu acc).time ≤ (2 * u + 1) * (k + 1)
  | 0, _, _, u, _, _ => by
    simp only [reconstructAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega
  | k + 1, hk, a, u, hu, acc => by
    unfold reconstructAuxM
    split_ifs with hu0
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      nlinarith
    · cases hbp : (getLayer layers (k + 1) hk)[a.val][u].bp with
      | none =>
        simp only [TimeM.time_bind, TimeM.time_tick]
        have ih := reconstructAuxM_time_le grid layers k (by omega) a u hu acc
        nlinarith
      | some p =>
        rcases p with ⟨x, γIdx⟩
        dsimp only
        split_ifs with hx
        · simp only [TimeM.time_bind, TimeM.time_tick]
          have ih₁ := reconstructAuxM_time_le grid layers k (by omega) γIdx (u - 1 - x)
            (by omega) acc
          have ih₂ := reconstructAuxM_time_le grid layers k (by omega) a x (by omega)
            ((⟨k, by omega⟩, grid[γIdx.val]) ::
              (reconstructAuxM grid layers k (by omega) γIdx (u - 1 - x) (by omega) acc).ret)
          have h1 : 2 * (u - 1 - x) + 1 + (2 * x + 1) = 2 * u := by omega
          have hadd : (2 * (u - 1 - x) + 1) * (k + 1) + (2 * x + 1) * (k + 1) =
              2 * u * (k + 1) := by
            rw [← Nat.add_mul, h1]
          nlinarith only [ih₁, ih₂, hadd]
        · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
          nlinarith

private theorem reconstructAuxM_append {M n : ℕ} (grid : Vector ℤ M)
    (layers : Vector (DPLayer M n) (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Fin M) (u : ℕ) (hu : u ≤ n) (acc : List (Fin n × ℤ)),
      (reconstructAuxM grid layers k hk a u hu acc).ret =
        (reconstructAuxM grid layers k hk a u hu []).ret ++ acc
  | 0, _, _, _, _, acc => by simp [reconstructAuxM]
  | k + 1, hk, a, u, hu, acc => by
    unfold reconstructAuxM
    split_ifs with hu0
    · simp
    · cases hbp : (getLayer layers (k + 1) hk)[a.val][u].bp with
      | none =>
        simp only [TimeM.ret_bind]
        exact reconstructAuxM_append grid layers k (by omega) a u hu acc
      | some p =>
        rcases p with ⟨x, γIdx⟩
        dsimp only
        split_ifs with hx
        · simp only [TimeM.ret_bind]
          rw [reconstructAuxM_append grid layers k (by omega) γIdx (u - 1 - x) (by omega) acc,
              reconstructAuxM_append grid layers k (by omega) a x (by omega),
              reconstructAuxM_append grid layers k (by omega) a x (by omega)
                ((⟨k, by omega⟩, grid[γIdx.val]) :: _)]
          simp [List.append_assoc]
        · simp

/-- Materialize a list of `(job, startTime)` pairs into a `Vector (Option ℤ) n` in `O(n + |l|)`
ticks. -/
private def pairsToVectorM (n : ℕ) : List (Fin n × ℤ) → TimeM ℕ (Vector (Option ℤ) n)
  | [] => do
    let _ ← TimeM.tick n
    return Vector.replicate n none
  | (j, t) :: rest => do
    let v ← pairsToVectorM n rest
    let _ ← TimeM.tick 1
    return v.set j.val (some t)

private theorem pairsToVectorM_time_le (n : ℕ) :
    ∀ l : List (Fin n × ℤ), (pairsToVectorM n l).time ≤ n + l.length
  | [] => by simp [pairsToVectorM, TimeM.time_tick]
  | (j, t) :: rest => by
    have ih := pairsToVectorM_time_le n rest
    simp only [pairsToVectorM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons]
    omega

private theorem pairsToVectorM_getElem (n : ℕ) :
    ∀ (l : List (Fin n × ℤ)) (k : Fin n),
      (pairsToVectorM n l).ret[k.val] = l.lookup k
  | [], k => by simp [pairsToVectorM]
  | (j, t) :: rest, k => by
    simp only [pairsToVectorM, TimeM.ret_bind, TimeM.ret_pure, List.lookup_cons]
    by_cases hkj : k = j
    · subst hkj
      simp [Vector.getElem_set_self]
    · have hne : j.val ≠ k.val := fun hv ↦ hkj (Fin.ext hv.symm)
      simp [beq_false_of_ne hkj, Vector.getElem_set_ne _ _ hne, pairsToVectorM_getElem n rest k]

/-! ### Complete `O(n^5)` Algorithm -/

/-- Solve a deadline-ordered instance via the indexed DP algorithm in `O(n^5)` `TimeM ℕ` steps. -/
private def solveOrderedM {n : ℕ} (inst : Instance n) : TimeM ℕ (Schedule n) := do
  let gridList ← buildGridM inst
  if hM : 0 < gridList.length then
    let M := gridList.length
    let grid : Vector ℤ M := ⟨gridList.toArray, by simp [M]⟩
    let rIdx ← vecOfFnM n fun j ↦ do
      let res ← findIdxM grid (inst.release j)
      return res.getD ⟨0, hM⟩
    let nextP ← vecOfFnM M fun a ↦ findIdxM grid (grid[a.val] + (inst.p : ℤ))
    let revLayers ← runLayersAuxM inst grid nextP rIdx n le_rfl
    if hlen : revLayers.length = n + 1 then
      let layers : Vector (DPLayer M n) (n + 1) := ⟨revLayers.toArray, by simp [hlen]⟩
      let topLayer := getLayer layers n le_rfl
      let uBest ← findBestUAuxM topLayer hM n le_rfl
      if hu : uBest ≤ n then
        let pairs ← reconstructAuxM grid layers n le_rfl ⟨0, hM⟩ uBest hu []
        let vec ← pairsToVectorM n pairs
        return ⟨fun j ↦ vec[j.val]⟩
      else
        return Schedule.empty
    else
      return Schedule.empty
  else
    return Schedule.empty

/-- Computable `O(n^5)`-time algorithm solving the equal-length throughput maximization problem
$1 \mid r_j; p_j = p \mid \sum U_j$ for any instance `inst : Instance n`, instrumented in
`Cslib.Algorithms.Lean.TimeM ℕ` (`Theorem 1`, `main.tex:681-799`). -/
def solveMaxThroughput {n : ℕ} (inst : Instance n) : TimeM ℕ (Schedule n) :=
  if hn : 0 < n then do
    let order ← sortJobsM inst
    let _ ← TimeM.tick n
    if hlen : order.length = n then
      let orderVec : Vector (Fin n) n := ⟨order.toArray, by simp [hlen]⟩
      let invVec ← buildInvVecM hn orderVec
      let sInst : Instance n :=
        ⟨inst.p, inst.p_pos, fun i ↦ inst.release orderVec[i.val],
          fun i ↦ inst.deadline orderVec[i.val]⟩
      let S ← solveOrderedM sInst
      return ⟨fun j ↦ S.start invVec[j.val]⟩
    else
      return Schedule.empty
  else
    pure Schedule.empty

/-! ### Proof of Correctness (Soundness + Optimality) -/

/-- Monotonicity characterization of a strictly increasing `grid : Vector ℤ M`. -/
private theorem grid_le_iff_of_strict {M : ℕ} {grid : Vector ℤ M}
    (hstrict : ∀ i j : Fin M, i < j → grid[i.val] < grid[j.val]) (i j : Fin M) :
    grid[i.val] ≤ grid[j.val] ↔ i.val ≤ j.val := by
  constructor
  · intro hle
    by_contra hgt; push Not at hgt
    exact absurd (hstrict j i hgt) (not_lt.mpr hle)
  · intro hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact le_of_lt (hstrict i j hlt)
    · have : i = j := Fin.ext heq; subst this; exact le_rfl

/-- Single-cell characterization of `stepLayerM`. -/
private theorem stepLayerM_cell {n M : ℕ} {inst : Instance n} {grid : Vector ℤ M}
    {nextP : Vector (Option (Fin M)) M} {rIdx : Vector (Fin M) n}
    (k : Fin n) (prev : DPLayer M n) (a : Fin M) (u : ℕ) (hu : u ≤ n) :
    (stepLayerM inst grid nextP rIdx k prev).ret[a.val][u] =
      match u with
      | 0 => ⟨nextP[a.val], none⟩
      | u' + 1 =>
        let skipCell : DPCell M := ⟨prev[a.val][u' + 1].val, none⟩
        if a.val ≤ (rIdx[k.val]).val then
          betterCell skipCell
            (bestSplitAuxM inst grid prev rIdx[k.val] (inst.deadline k) a u' (by omega)
              u' le_rfl).ret
        else
          skipCell := by
  unfold stepLayerM
  dsimp only
  rw [vecOfFnM_getElem M _ a, vecOfFnM_getElem (n + 1) _ ⟨u, by omega⟩]
  cases u with
  | zero => simp
  | succ u' =>
    dsimp only
    split_ifs <;> simp

/-- Soundness invariant: every finite cell `(a, u)` in layer `k` reconstructs a valid schedule of
`u` jobs from `J^k_{grid[a]}` fitting in `[grid[a] + p, grid[bIdx]]`. -/
private theorem layers_sound {n M : ℕ} {inst : Instance n}
    (grid : Vector ℤ M)
    (hstrict : ∀ i j : Fin M, i < j → grid[i.val] < grid[j.val])
    (nextP : Vector (Option (Fin M)) M)
    (hnextP : ∀ (a b : Fin M),
      nextP[a.val] = some b ↔ grid[b.val] = grid[a.val] + (inst.p : ℤ))
    (rIdx : Vector (Fin M) n)
    (hrIdx : ∀ j : Fin n, grid[(rIdx[j.val]).val] = inst.release j)
    (layers : Vector (DPLayer M n) (n + 1))
    (hL0 : getLayer layers 0 (Nat.zero_le n) = (initLayerM M n nextP).ret)
    (hLstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      getLayer layers (k + 1) hk =
        (stepLayerM inst grid nextP rIdx ⟨k, by omega⟩ (getLayer layers k (by omega))).ret) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Fin M) (u : ℕ) (hu : u ≤ n) (bIdx : Fin M),
      ((getLayer layers k hk)[a.val][u]).val = some bIdx →
      let l := (reconstructAuxM grid layers k hk a u hu []).ret
      let S : Schedule n := ⟨fun j ↦ l.lookup j⟩
      (l.map Prod.fst).Nodup ∧ l.length = u ∧
      grid[a.val] + (inst.p : ℤ) ≤ grid[bIdx.val] ∧
      S.IsValid inst ∧ S.UsesOnly (jobSubinstance inst k grid[a.val]) ∧
      S.InInterval inst (grid[a.val] + (inst.p : ℤ)) grid[bIdx.val] ∧
      S.throughput = u := by
  have hgrid_le_iff : ∀ i j : Fin M, grid[i.val] ≤ grid[j.val] ↔ i.val ≤ j.val :=
    grid_le_iff_of_strict hstrict
  have hlookup_mem : ∀ {l : List (Fin n × ℤ)}, (l.map Prod.fst).Nodup →
      ∀ j t, l.lookup j = some t ↔ (j, t) ∈ l := by
    intro l hnd j t
    induction l with
    | nil => simp
    | cons p rest ihl =>
      rcases p with ⟨a, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
      by_cases hja : j = a
      · subst hja
        simp only [beq_self_eq_true, Option.some.injEq, true_and]
        exact ⟨fun h ↦ Or.inl h.symm, fun h ↦ h.elim Eq.symm fun hm ↦
          absurd (List.mem_map.mpr ⟨(j, t), hm, rfl⟩) hnd.1⟩
      · simp only [beq_false_of_ne hja, hja, false_and, false_or]
        exact ihl hnd.2
  intro k
  induction k with
  | zero =>
    intro hk a u hu bIdx hval
    rw [hL0] at hval
    have hcell : ((initLayerM M n nextP).ret[a.val][u]) =
        if u = 0 then ⟨nextP[a.val], none⟩ else ⟨none, none⟩ := by
      unfold initLayerM
      rw [vecOfFnM_getElem M _ a, vecOfFnM_getElem (n + 1) _ ⟨u, by omega⟩]
      simp
    rw [hcell] at hval
    by_cases hu0 : u = 0
    · subst hu0
      simp only [↓reduceIte] at hval
      have hb : grid[bIdx.val] = grid[a.val] + (inst.p : ℤ) := (hnextP a bIdx).mp hval
      simp only [reconstructAuxM, TimeM.ret_bind, TimeM.ret_pure, List.map_nil, List.nodup_nil,
        List.length_nil, true_and]
      have hS_eq : (⟨fun j ↦ ([] : List (Fin n × ℤ)).lookup j⟩ : Schedule n) = Schedule.empty :=
        rfl
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hS_eq]; exact isValid_empty inst
      · rw [hS_eq, usesOnly_iff, scheduled_empty]; exact Finset.empty_subset _
      · rw [hS_eq]; exact inInterval_empty inst _ _
      · rw [hS_eq]; exact throughput_empty
    · simp only [hu0, ↓reduceIte] at hval
      cases hval
  | succ k ih =>
    intro hk a u hu bIdx hval
    have ih_sound := ih (by omega)
    set jk : Fin n := ⟨k, by omega⟩
    set rkIdx : Fin M := rIdx[k]
    have hrk_eq : grid[rkIdx.val] = inst.release jk := hrIdx jk
    have hc := (congrArg (fun L : DPLayer M n ↦ L[a.val][u]) (hLstep k hk)).trans
      (stepLayerM_cell jk (getLayer layers k (by omega)) a u hu)
    cases u with
    | zero =>
      rw [hc] at hval
      have hb : grid[bIdx.val] = grid[a.val] + (inst.p : ℤ) := (hnextP a bIdx).mp hval
      simp only [reconstructAuxM, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, List.map_nil,
        List.nodup_nil, List.length_nil, true_and]
      have hS_eq : (⟨fun j ↦ ([] : List (Fin n × ℤ)).lookup j⟩ : Schedule n) = Schedule.empty :=
        rfl
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [hS_eq]; exact isValid_empty inst
      · rw [hS_eq, usesOnly_iff, scheduled_empty]; exact Finset.empty_subset _
      · rw [hS_eq]; exact inInterval_empty inst _ _
      · rw [hS_eq]; exact throughput_empty
    | succ u' =>
      set prev := getLayer layers k (by omega)
      set skipCell : DPCell M := ⟨prev[a.val][u' + 1].val, none⟩
      have hcase : (getLayer layers (k + 1) hk)[a.val][u' + 1] = skipCell ∨
          (a.val ≤ rkIdx.val ∧
           ∃ x : ℕ, ∃ hx : x ≤ u',
             (getLayer layers (k + 1) hk)[a.val][u' + 1] =
               evalSplit inst grid prev rkIdx (inst.deadline jk) a u' (by omega) x hx) := by
        have hc' : (getLayer layers (k + 1) hk)[a.val][u' + 1] =
            if a.val ≤ rkIdx.val then
              betterCell skipCell
                (bestSplitAuxM inst grid prev rkIdx (inst.deadline jk) a u' (by omega)
                  u' le_rfl).ret
            else skipCell := hc
        by_cases ha_le : a.val ≤ rkIdx.val
        · simp only [ha_le, ↓reduceIte] at hc'
          rcases betterCell_val_eq_left_or_right skipCell _ with h | h
          · exact Or.inl (hc'.trans h)
          · obtain ⟨x, hx, hfx⟩ := bestSplitAuxM_exists_eq inst grid prev rkIdx
              (inst.deadline jk) a u' (by omega) u' le_rfl
            exact Or.inr ⟨ha_le, x, hx, hc'.trans (h.trans hfx)⟩
        · simp only [ha_le, ↓reduceIte] at hc'
          exact Or.inl hc'
      rcases hcase with hskip | ⟨ha_le, x, hx, huse⟩
      · -- Skip branch: `bp = none`, reconstruct from layer `k`.
        have hprev_val : (prev[a.val][u' + 1]).val = some bIdx := by
          rw [hskip] at hval; exact hval
        have hbp_none : ((getLayer layers (k + 1) hk)[a.val][u' + 1]).bp = none := by
          rw [hskip]
        obtain ⟨hnd, hlen, hge, hvalS, husesS, hIS, hthS⟩ :=
          ih_sound a (u' + 1) hu bIdx hprev_val
        have hrec_eq : (reconstructAuxM grid layers (k + 1) hk a (u' + 1) hu []).ret =
            (reconstructAuxM grid layers k (by omega) a (u' + 1) hu []).ret := by
          conv_lhs => unfold reconstructAuxM
          simp [hbp_none]
        rw [hrec_eq]
        refine ⟨hnd, hlen, hge, hvalS, ?_, hIS, hthS⟩
        rw [usesOnly_iff] at husesS ⊢
        refine husesS.trans fun j hj ↦ ?_
        rw [mem_jobSubinstance_iff] at hj ⊢
        exact ⟨by omega, hj.2⟩
      · -- Use-job branch: `evalSplit` yielded `some bIdx`.
        have hval_ev :
            (evalSplit inst grid prev rkIdx (inst.deadline jk) a u' (by omega) x hx).val =
              some bIdx := by rw [← huse]; exact hval
        unfold evalSplit at hval_ev
        cases hb1 : (prev[a.val][x]'(by omega)).val with
        | none => simp [hb1] at hval_ev
        | some b1Idx =>
          simp only [hb1] at hval_ev
          set γIdx : Fin M := if rkIdx ≤ b1Idx then b1Idx else rkIdx
          have hγ_def : (if rkIdx ≤ b1Idx then b1Idx else rkIdx) = γIdx := rfl
          simp only [hγ_def] at hval_ev
          by_cases hdl : grid[γIdx.val] + (inst.p : ℤ) ≤ inst.deadline jk
          · simp only [hdl, ↓reduceIte] at hval_ev
            cases hb2 : (prev[γIdx.val][u' - x]'(by omega)).val with
            | none => simp [hb2] at hval_ev
            | some βIdx =>
              simp only [hb2, Option.some.injEq] at hval_ev
              subst hval_ev
              have hbp_eq : ((getLayer layers (k + 1) hk)[a.val][u' + 1]).bp =
                  some (x, γIdx) := by
                rw [huse]
                simp only [evalSplit, hb1, hγ_def, hdl, ↓reduceIte, hb2]
              have hγ_ge_rk : inst.release jk ≤ grid[γIdx.val] := by
                rw [← hrk_eq, hgrid_le_iff]
                dsimp only [γIdx]; split_ifs with hle
                · exact hle
                · exact le_rfl
              have hγ_ge_b1 : grid[b1Idx.val] ≤ grid[γIdx.val] := by
                rw [hgrid_le_iff]
                dsimp only [γIdx]; split_ifs with hle
                · exact le_rfl
                · exact le_of_not_ge hle
              have ha_rk : grid[a.val] ≤ inst.release jk := by
                rw [← hrk_eq, hgrid_le_iff]; exact ha_le
              obtain ⟨hnd1, hlen1, hge1, hval1, huses1, hI1, hth1⟩ :=
                ih_sound a x (by omega) b1Idx hb1
              obtain ⟨hnd2, hlen2, hge2, hval2, huses2, hI2, hth2⟩ :=
                ih_sound γIdx (u' - x) (by omega) βIdx hb2
              set l₁ := (reconstructAuxM grid layers k (by omega) a x (by omega) []).ret
              set l₂ := (reconstructAuxM grid layers k (by omega) γIdx (u' - x) (by omega) []).ret
              set S₁ : Schedule n := ⟨fun j ↦ l₁.lookup j⟩
              set S₂ : Schedule n := ⟨fun j ↦ l₂.lookup j⟩
              have hrec_eq : (reconstructAuxM grid layers (k + 1) hk a (u' + 1) hu []).ret =
                  l₁ ++ (jk, grid[γIdx.val]) :: l₂ := by
                conv_lhs => unfold reconstructAuxM
                have hne0 : ¬ (u' + 1 = 0) := by omega
                have hxl : x < u' + 1 := by omega
                simp only [hne0, ↓reduceDIte, hbp_eq, hxl, TimeM.ret_bind]
                have hsub : u' + 1 - 1 - x = u' - x := by omega
                have hacc2 := reconstructAuxM_append grid layers k (by omega) a x (by omega)
                  ((jk, grid[γIdx.val]) :: (reconstructAuxM grid layers k (by omega) γIdx
                    (u' + 1 - 1 - x) (by omega) []).ret)
                have hacc1 : (reconstructAuxM grid layers k (by omega) γIdx
                    (u' + 1 - 1 - x) (by omega) []).ret = l₂ := by
                  simp [l₂]
                rw [hacc1] at hacc2 ⊢
                exact hacc2
              -- Disjointness of `l₁.map fst`, `{jk}`, and `l₂.map fst`.
              have hmem1_iff : ∀ j, j ∈ l₁.map Prod.fst ↔ j ∈ S₁.scheduled := by
                intro j
                rw [mem_scheduled_iff_exists]
                constructor
                · intro hj
                  obtain ⟨⟨j', t⟩, hp, rfl⟩ := List.mem_map.mp hj
                  exact ⟨t, (hlookup_mem hnd1 j' t).mpr hp⟩
                · rintro ⟨t, ht⟩
                  exact List.mem_map.mpr ⟨(j, t), (hlookup_mem hnd1 j t).mp ht, rfl⟩
              have hmem2_iff : ∀ j, j ∈ l₂.map Prod.fst ↔ j ∈ S₂.scheduled := by
                intro j
                rw [mem_scheduled_iff_exists]
                constructor
                · intro hj
                  obtain ⟨⟨j', t⟩, hp, rfl⟩ := List.mem_map.mp hj
                  exact ⟨t, (hlookup_mem hnd2 j' t).mpr hp⟩
                · rintro ⟨t, ht⟩
                  exact List.mem_map.mpr ⟨(j, t), (hlookup_mem hnd2 j t).mp ht, rfl⟩
              have hjk_not1 : jk ∉ l₁.map Prod.fst := by
                rw [hmem1_iff]
                intro hm
                have := mem_jobSubinstance_iff.mp ((usesOnly_iff.mp huses1) hm)
                simp only [jk] at this; omega
              have hjk_not2 : jk ∉ l₂.map Prod.fst := by
                rw [hmem2_iff]
                intro hm
                have := mem_jobSubinstance_iff.mp ((usesOnly_iff.mp huses2) hm)
                simp only [jk] at this; omega
              have hdisj12 : ∀ j, j ∈ l₁.map Prod.fst → j ∉ l₂.map Prod.fst := by
                intro j hj1 hj2
                rw [hmem1_iff] at hj1; rw [hmem2_iff] at hj2
                obtain ⟨t1, ht1⟩ := (mem_scheduled_iff_exists S₁ j).mp hj1
                have hr1 := hval1.release_le ht1
                have hf1 := (inInterval_iff.mp hI1 j t1 ht1).2
                have hr2 := (mem_jobSubinstance_iff.mp ((usesOnly_iff.mp huses2) hj2)).2
                have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
                omega
              have hnd_all : ((l₁ ++ (jk, grid[γIdx.val]) :: l₂).map Prod.fst).Nodup := by
                rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
                refine ⟨hnd1, ⟨hjk_not2, hnd2⟩, fun j hj1 j' hj2 heq ↦ ?_⟩
                subst heq
                simp only [List.mem_cons] at hj2
                rcases hj2 with rfl | hj2'
                · exact hjk_not1 hj1
                · exact hdisj12 j hj1 hj2'
              set l_all := l₁ ++ (jk, grid[γIdx.val]) :: l₂
              set S_all : Schedule n := ⟨fun j ↦ l_all.lookup j⟩
              have hS_start : ∀ j t, S_all.start j = some t ↔
                  S₁.start j = some t ∨ (j = jk ∧ t = grid[γIdx.val]) ∨
                    S₂.start j = some t := by
                intro j t
                change l_all.lookup j = some t ↔ _
                rw [hlookup_mem hnd_all j t]
                simp only [l_all, List.mem_append, List.mem_cons, Prod.mk.injEq,
                  ← hlookup_mem hnd1, ← hlookup_mem hnd2]
                rfl
              have hS_sched : S_all.scheduled =
                  insert jk (S₁.scheduled ∪ S₂.scheduled) := by
                ext j
                simp only [mem_scheduled_iff_exists, hS_start, Finset.mem_insert,
                  Finset.mem_union]
                constructor
                · rintro ⟨t, h1 | ⟨rfl, _⟩ | h2⟩
                  · exact Or.inr (Or.inl ⟨t, h1⟩)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr ⟨t, h2⟩)
                · rintro (rfl | ⟨t, h1⟩ | ⟨t, h2⟩)
                  · exact ⟨grid[γIdx.val], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                  · exact ⟨t, Or.inl h1⟩
                  · exact ⟨t, Or.inr (Or.inr h2)⟩
              have hhp : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
              rw [hrec_eq]
              refine ⟨hnd_all, by simp [l_all, hlen1, hlen2]; omega, by omega, ?_, ?_, ?_, ?_⟩
              · -- Validity
                rw [isValid_iff]
                refine ⟨?_, ?_⟩
                · intro j t ht
                  rcases (hS_start j t).mp ht with h1 | ⟨rfl, rfl⟩ | h2
                  · exact (isValid_iff.mp hval1).1 j t h1
                  · exact ⟨hγ_ge_rk, hdl⟩
                  · exact (isValid_iff.mp hval2).1 j t h2
                · intro i j ti tj hne hi hj
                  rcases (hS_start i ti).mp hi with hi1 | ⟨rfl, rfl⟩ | hi2 <;>
                    rcases (hS_start j tj).mp hj with hj1 | ⟨rfl, rfl⟩ | hj2
                  · exact hval1.nonoverlap hne hi1 hj1
                  · have := (inInterval_iff.mp hI1 i ti hi1).2; exact Or.inl (by omega)
                  · have h1 := (inInterval_iff.mp hI1 i ti hi1).2
                    have h2 := (inInterval_iff.mp hI2 j tj hj2).1
                    exact Or.inl (by omega)
                  · have := (inInterval_iff.mp hI1 j tj hj1).2; exact Or.inr (by omega)
                  · exact absurd rfl hne
                  · have := (inInterval_iff.mp hI2 j tj hj2).1; exact Or.inl (by omega)
                  · have h1 := (inInterval_iff.mp hI1 j tj hj1).2
                    have h2 := (inInterval_iff.mp hI2 i ti hi2).1
                    exact Or.inr (by omega)
                  · have := (inInterval_iff.mp hI2 i ti hi2).1; exact Or.inr (by omega)
                  · exact hval2.nonoverlap hne hi2 hj2
              · -- UsesOnly
                rw [usesOnly_iff, hS_sched]
                intro j hj
                simp only [Finset.mem_insert, Finset.mem_union] at hj
                rw [mem_jobSubinstance_iff]
                rcases hj with rfl | hj1 | hj2
                · exact ⟨by simp [jk], ha_rk⟩
                · have h1 := mem_jobSubinstance_iff.mp ((usesOnly_iff.mp huses1) hj1)
                  exact ⟨by omega, h1.2⟩
                · have h2 := mem_jobSubinstance_iff.mp ((usesOnly_iff.mp huses2) hj2)
                  exact ⟨by omega, by omega⟩
              · -- InInterval
                rw [inInterval_iff]
                intro j t ht
                rcases (hS_start j t).mp ht with h1 | ⟨rfl, rfl⟩ | h2
                · have ⟨ha1, hb1'⟩ := inInterval_iff.mp hI1 j t h1
                  exact ⟨ha1, by omega⟩
                · exact ⟨by omega, hge2⟩
                · have ⟨ha2, hb2'⟩ := inInterval_iff.mp hI2 j t h2
                  exact ⟨by omega, hb2'⟩
              · -- Throughput
                have hdisjS : Disjoint S₁.scheduled S₂.scheduled := by
                  rw [Finset.disjoint_left]
                  intro j hj1 hj2
                  exact hdisj12 j ((hmem1_iff j).mpr hj1) ((hmem2_iff j).mpr hj2)
                have hjk1 : jk ∉ S₁.scheduled := fun h ↦ hjk_not1 ((hmem1_iff jk).mpr h)
                have hjk2 : jk ∉ S₂.scheduled := fun h ↦ hjk_not2 ((hmem2_iff jk).mpr h)
                rw [throughput_eq_card, hS_sched,
                  Finset.card_insert_of_notMem (by simp [hjk1, hjk2]),
                  Finset.card_union_of_disjoint hdisjS,
                  ← throughput_eq_card, ← throughput_eq_card, hth1, hth2]
                omega
          · simp only [hdl, ↓reduceIte] at hval_ev; cases hval_ev

/-- Completeness invariant: every finite grid-bounded `dpVal` cell `(a, u)` with `l + u + 1 ≤ n`
appears with the exact same value in `layers`. -/
private theorem layers_complete {n M : ℕ} {inst : Instance n}
    (hmono : inst.IsDeadlineOrdered)
    (grid : Vector ℤ M)
    (hstrict : ∀ i j : Fin M, i < j → grid[i.val] < grid[j.val])
    (hgrid_mem : ∀ z, (∃ a : Fin M, grid[a.val] = z) ↔ z ∈ rawGridList inst)
    (nextP : Vector (Option (Fin M)) M)
    (hnextP : ∀ (a b : Fin M),
      nextP[a.val] = some b ↔ grid[b.val] = grid[a.val] + (inst.p : ℤ))
    (rIdx : Vector (Fin M) n)
    (hrIdx : ∀ j : Fin n, grid[(rIdx[j.val]).val] = inst.release j)
    (layers : Vector (DPLayer M n) (n + 1))
    (hL0 : getLayer layers 0 (Nat.zero_le n) = (initLayerM M n nextP).ret)
    (hLstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      getLayer layers (k + 1) hk =
        (stepLayerM inst grid nextP rIdx ⟨k, by omega⟩ (getLayer layers k (by omega))).ret) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Fin M) (l : ℤ) (u : ℕ) (hu : u ≤ n) (β : ℤ),
      HasGridLevel inst grid[a.val] l → l + (u : ℤ) + 1 ≤ (n : ℤ) →
      dpVal inst k hk grid[a.val] u = (β : WithTop ℤ) →
      ∃ bIdx : Fin M, ((getLayer layers k hk)[a.val][u]).val = some bIdx ∧
        grid[bIdx.val] = β := by
  have hgrid_le_iff := grid_le_iff_of_strict hstrict
  have hgrid_mono : ∀ i j : Fin M, i.val ≤ j.val → grid[i.val] ≤ grid[j.val] :=
    fun i j hij ↦ (hgrid_le_iff i j).mpr hij
  have hsound_ge_dp : ∀ (k : ℕ) (hk : k ≤ n) (a : Fin M) (u : ℕ) (hu : u ≤ n) (bIdx : Fin M),
      ((getLayer layers k hk)[a.val][u]).val = some bIdx →
      dpVal inst k hk grid[a.val] u ≤ (grid[bIdx.val] : WithTop ℤ) := by
    intro k hk a u hu bIdx hval
    obtain ⟨_, _, hge, hvalS, husesS, hIS, hthS⟩ :=
      layers_sound grid hstrict nextP hnextP rIdx hrIdx layers hL0 hLstep k hk a u hu bIdx hval
    exact dpVal_complete hmono k hk grid[a.val] grid[bIdx.val] u _ hge hvalS husesS hIS hthS
  intro k
  induction k with
  | zero =>
    intro hk a l u hu β hα hbound hdp
    cases u with
    | zero =>
      rw [dpVal_zero_u] at hdp
      have hβ : β = grid[a.val] + (inst.p : ℤ) := (WithTop.coe_inj.mp hdp).symm
      have hβ_lvl := dpVal_grid_level inst 0 hk grid[a.val] l 0 β hα
        (by rw [dpVal_zero_u, hβ])
      obtain ⟨i, m, hm0, hmle, hβ_eq⟩ := hasNonnegGridLevel_iff.mp hβ_lvl
      have hβ_raw : β ∈ rawGridList inst := by
        rw [mem_rawGridList_iff]
        exact ⟨i, m, by omega, by omega, hβ_eq⟩
      obtain ⟨bIdx, hbIdx⟩ := (hgrid_mem β).mpr hβ_raw
      refine ⟨bIdx, ?_, hbIdx⟩
      rw [hL0]
      unfold initLayerM
      rw [vecOfFnM_getElem M _ a, vecOfFnM_getElem (n + 1) _ ⟨0, Nat.succ_pos n⟩]
      simp only [TimeM.ret_bind, TimeM.ret_pure, ↓reduceIte]
      exact (hnextP a bIdx).mpr (hbIdx.trans hβ)
    | succ u =>
      rw [dpVal_zero_succ] at hdp
      exact absurd hdp WithTop.top_ne_coe
  | succ k ih =>
    intro hk a l u hu β hα hbound hdp
    have ih_comp := ih (by omega)
    set jk : Fin n := ⟨k, by omega⟩
    set rkIdx : Fin M := rIdx[k]
    have hrk_eq : grid[rkIdx.val] = inst.release jk := hrIdx jk
    have hstep_cell := fun (a : Fin M) (u : ℕ) (hu : u ≤ n) ↦
      (congrArg (fun L : DPLayer M n ↦ L[a.val][u]) (hLstep k hk)).trans
        (stepLayerM_cell jk (getLayer layers k (by omega)) a u hu)
    cases u with
    | zero =>
      rw [dpVal_zero_u] at hdp
      have hβ : β = grid[a.val] + (inst.p : ℤ) := (WithTop.coe_inj.mp hdp).symm
      have hβ_lvl := dpVal_grid_level inst (k + 1) hk grid[a.val] l 0 β hα
        (by rw [dpVal_zero_u, hβ])
      obtain ⟨i, m, hm0, hmle, hβ_eq⟩ := hasNonnegGridLevel_iff.mp hβ_lvl
      have hβ_raw : β ∈ rawGridList inst := by
        rw [mem_rawGridList_iff]
        exact ⟨i, m, by omega, by omega, hβ_eq⟩
      obtain ⟨bIdx, hbIdx⟩ := (hgrid_mem β).mpr hβ_raw
      refine ⟨bIdx, ?_, hbIdx⟩
      rw [hstep_cell a 0 hu]
      exact (hnextP a bIdx).mpr (hbIdx.trans hβ)
    | succ u' =>
      suffices hex : ∃ bIdx : Fin M,
          ((getLayer layers (k + 1) hk)[a.val][u' + 1]).val = some bIdx ∧
          grid[bIdx.val] ≤ β by
        obtain ⟨bIdx, hbIdx, hle⟩ := hex
        have hge := hsound_ge_dp (k + 1) hk a (u' + 1) hu bIdx hbIdx
        rw [hdp] at hge
        have hge' : β ≤ grid[bIdx.val] := WithTop.coe_le_coe.mp hge
        exact ⟨bIdx, hbIdx, le_antisymm hle hge'⟩
      rw [dpVal_succ_succ] at hdp
      set prev := getLayer layers k (by omega)
      set skipCell : DPCell M := ⟨prev[a.val][u' + 1].val, none⟩
      rcases min_choice (dpVal inst k (by omega) grid[a.val] (u' + 1)) _ with hmin | hmin
      · rw [hmin] at hdp
        obtain ⟨bIdx, hbIdx, hgb⟩ := ih_comp a l (u' + 1) hu β hα hbound hdp
        rw [hstep_cell a (u' + 1) hu]
        dsimp only
        split_ifs with ha_le
        · obtain ⟨b', hb', hle'⟩ := betterCell_le_left skipCell _ hbIdx
          exact ⟨b', hb', le_trans (hgrid_mono b' bIdx hle') (le_of_eq hgb)⟩
        · exact ⟨bIdx, hbIdx, le_of_eq hgb⟩
      · rw [hmin] at hdp
        split_ifs at hdp with ha_rk
        · obtain ⟨x, hx_le, hfx⟩ := exists_eq_foldMinRange _ u'
          rw [hfx] at hdp
          cases hb1 : dpVal inst k (by omega) grid[a.val] x with
          | top => simp [hb1] at hdp
          | coe b1 =>
            simp only [hb1] at hdp
            set γ : ℤ := max (inst.release jk) b1
            split_ifs at hdp with hdl
            · have ha_le : a.val ≤ rkIdx.val := by
                rw [← hgrid_le_iff, hrk_eq]; exact ha_rk
              obtain ⟨b1Idx, hb1Idx, hgb1⟩ :=
                ih_comp a l x (by omega) b1 hα (by omega) hb1
              set γIdx : Fin M := if rkIdx ≤ b1Idx then b1Idx else rkIdx
              have hgγ : grid[γIdx.val] = γ := by
                dsimp only [γIdx, γ]
                split_ifs with hcmp
                · rw [hgb1]
                  have : inst.release jk ≤ b1 := by
                    rw [← hrk_eq, ← hgb1, hgrid_le_iff]; exact hcmp
                  exact (max_eq_right this).symm
                · rw [hrk_eq]
                  have : b1 ≤ inst.release jk := by
                    rw [← hrk_eq, ← hgb1, hgrid_le_iff]; exact le_of_not_ge hcmp
                  exact (max_eq_left this).symm
              have hb1_lvl := dpVal_grid_level inst k (by omega) grid[a.val] l x b1 hα hb1
              obtain ⟨_, l', hl'1, hl'2, _⟩ := hasGridLevel_iff.mp hα
              have hγ_lvl : HasGridLevel inst grid[γIdx.val] (l + (x : ℤ) + 1) := by
                rw [hgγ]
                dsimp only [γ]
                rcases max_choice (inst.release jk) b1 with hmx | hmx
                · rw [hmx]; exact hasGridLevel_of_release inst jk (by omega)
                · rw [hmx]; exact hb1_lvl.toGridLevel
              have hbound_y : (l + (x : ℤ) + 1) + ((u' - x : ℕ) : ℤ) + 1 ≤ (n : ℤ) := by
                have hux : ((u' - x : ℕ) : ℤ) = (u' : ℤ) - (x : ℤ) := Int.ofNat_sub hx_le
                push_cast at hbound ⊢; omega
              have hdp_y :
                  dpVal inst k (by omega) grid[γIdx.val] (u' - x) = (β : WithTop ℤ) := by
                rw [hgγ]; exact hdp
              obtain ⟨βIdx, hβIdx, hgβ⟩ :=
                ih_comp γIdx (l + (x : ℤ) + 1) (u' - x) (by omega) β hγ_lvl hbound_y hdp_y
              have heval : (evalSplit inst grid prev rkIdx (inst.deadline jk) a u' (by omega)
                  x hx_le).val = some βIdx := by
                have hdl' : grid[γIdx.val] + (inst.p : ℤ) ≤ inst.deadline jk := by
                  rw [hgγ]; exact hdl
                have hγ_def : (if rkIdx ≤ b1Idx then b1Idx else rkIdx) = γIdx := rfl
                unfold evalSplit
                simp only [hb1Idx, hγ_def, hdl', ↓reduceIte, hβIdx]
              obtain ⟨bBest, hbBest, hleBest⟩ := bestSplitAuxM_le_evalSplit inst grid prev rkIdx
                (inst.deadline jk) a u' (by omega) u' le_rfl x hx_le βIdx heval
              rw [hstep_cell a (u' + 1) hu]
              dsimp only
              have ha_le' : a.val ≤ (rIdx[jk.val]).val := ha_le
              simp only [ha_le', ↓reduceIte]
              obtain ⟨b', hb', hle'⟩ := betterCell_le_right skipCell _ hbBest
              exact ⟨b', hb', le_trans (hgrid_mono b' βIdx (le_trans hle' hleBest)) (le_of_eq hgβ)⟩
            · exact absurd hdp WithTop.top_ne_coe
        · exact absurd hdp WithTop.top_ne_coe

/-- Correctness of `solveOrderedM` on any deadline-ordered nonempty instance. -/
private theorem solveOrderedM_isOptimal {n : ℕ} (hn : 0 < n) {inst : Instance n}
    (hmono : inst.IsDeadlineOrdered) :
    (solveOrderedM inst).ret.IsOptimal inst := by
  unfold solveOrderedM
  simp only [TimeM.ret_bind]
  have hM : 0 < (buildGridM inst).ret.length := buildGridM_length_pos hn inst
  simp only [hM, ↓reduceDIte, TimeM.ret_bind]
  set gridList := (buildGridM inst).ret
  set M := gridList.length
  set grid : Vector ℤ M := ⟨gridList.toArray, by simp [M]⟩
  have hstrict : ∀ i j : Fin M, i < j → grid[i.val] < grid[j.val] := by
    intro i j hij
    have hpw := List.pairwise_iff_getElem.mp (buildGridM_pairwise_lt inst)
    simpa [grid, gridList] using hpw i.val j.val i.isLt j.isLt hij
  have hgrid_mem : ∀ z, (∃ a : Fin M, grid[a.val] = z) ↔ z ∈ rawGridList inst := by
    intro z
    rw [← buildGridM_mem_iff inst z]
    constructor
    · rintro ⟨a, rfl⟩; exact List.getElem_mem a.isLt
    · intro hz
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
      exact ⟨⟨idx, hidx⟩, rfl⟩
  set rIdx := (vecOfFnM n fun j ↦ do
    let res ← findIdxM grid (inst.release j)
    return res.getD ⟨0, hM⟩).ret
  have hrIdx : ∀ j : Fin n, grid[(rIdx[j.val]).val] = inst.release j := by
    intro j
    have hrel_raw : inst.release j ∈ rawGridList inst := by
      rw [mem_rawGridList_iff]
      exact ⟨j, 0, by omega, by omega, by simp⟩
    obtain ⟨idx, hidx⟩ := (hgrid_mem _).mpr hrel_raw
    have hfind : (findIdxM grid (inst.release j)).ret = some idx :=
      (findIdxM_eq_some_iff grid hstrict _ idx).mpr hidx
    have hget : rIdx[j.val] = idx := by
      dsimp only [rIdx]
      rw [vecOfFnM_getElem]
      simp [hfind]
    exact (congrArg (fun a : Fin M ↦ grid[a.val]) hget).trans hidx
  set nextP := (vecOfFnM M fun a ↦ findIdxM grid (grid[a.val] + (inst.p : ℤ))).ret
  have hnextP : ∀ (a b : Fin M),
      nextP[a.val] = some b ↔ grid[b.val] = grid[a.val] + (inst.p : ℤ) :=
    fun a b ↦ by
      dsimp only [nextP]
      rw [vecOfFnM_getElem]
      exact findIdxM_eq_some_iff grid hstrict _ b
  have hlen : (runLayersAuxM inst grid nextP rIdx n le_rfl).ret.length = n + 1 :=
    runLayersAuxM_length inst grid nextP rIdx n le_rfl
  simp only [hlen, ↓reduceDIte, TimeM.ret_bind]
  set revLayers := (runLayersAuxM inst grid nextP rIdx n le_rfl).ret
  set layers : Vector (DPLayer M n) (n + 1) := ⟨revLayers.toArray, by simp [hlen]⟩
  -- Verify `getLayer layers k` matches `initLayerM` at `0` and `stepLayerM` at `k + 1`.
  have hlayers_inv : ∀ (m : ℕ) (hm : m ≤ n) (k : ℕ) (hk : k ≤ m),
      (runLayersAuxM inst grid nextP rIdx m hm).ret[m - k]'(by rw [runLayersAuxM_length]; omega) =
        match k with
        | 0 => (initLayerM M n nextP).ret
        | k' + 1 =>
          (stepLayerM inst grid nextP rIdx ⟨k', by omega⟩
            ((runLayersAuxM inst grid nextP rIdx m hm).ret[m - k']'(by
              rw [runLayersAuxM_length]; omega))).ret := by
    intro m hm
    induction m with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [runLayersAuxM]
    | succ m ihm =>
      intro k hk
      have hprev_len := runLayersAuxM_length inst grid nextP rIdx m (by omega)
      set prevL := (runLayersAuxM inst grid nextP rIdx m (by omega)).ret
      cases hprev_eq : prevL with
      | nil => rw [hprev_eq] at hprev_len; simp at hprev_len
      | cons head tail =>
        have hstep_eq : (runLayersAuxM inst grid nextP rIdx (m + 1) hm).ret =
            (stepLayerM inst grid nextP rIdx ⟨m, by omega⟩ head).ret :: head :: tail := by
          unfold runLayersAuxM
          simp only [TimeM.ret_bind]
          change (match prevL with
            | [] => (pure [] : TimeM ℕ (List (DPLayer M n)))
            | prev :: _ => do
              let next ← stepLayerM inst grid nextP rIdx ⟨m, by omega⟩ prev
              return next :: prevL).ret = _
          rw [hprev_eq]
          simp
        cases k with
        | zero =>
          have h0 := ihm (by omega) 0 (Nat.zero_le m)
          have hsub : m + 1 - 0 = (m - 0) + 1 := by omega
          simpa [hstep_eq, hsub, ← hprev_eq] using h0
        | succ k' =>
          by_cases hkm : k' = m
          · rcases hkm with rfl
            simp [hstep_eq]
          · have hk'_le : k' + 1 ≤ m := by omega
            have hprev_ih := ihm (by omega) (k' + 1) hk'_le
            have hsub1 : m + 1 - (k' + 1) = (m - (k' + 1)) + 1 := by omega
            have hsub2 : m + 1 - k' = (m - k') + 1 := by omega
            simpa [hstep_eq, hsub1, hsub2, ← hprev_eq] using hprev_ih
  have hL0 : getLayer layers 0 (Nat.zero_le n) = (initLayerM M n nextP).ret := by
    have h := hlayers_inv n le_rfl 0 (Nat.zero_le n)
    simpa [getLayer, layers, revLayers] using h
  have hLstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      getLayer layers (k + 1) hk =
        (stepLayerM inst grid nextP rIdx ⟨k, by omega⟩ (getLayer layers k (by omega))).ret := by
    intro k hk
    have h := hlayers_inv n le_rfl (k + 1) hk
    simpa [getLayer, layers, revLayers] using h
  have hsound_n := layers_sound grid hstrict nextP hnextP rIdx hrIdx layers hL0 hLstep n le_rfl
  have hcomp_n := layers_complete hmono grid hstrict hgrid_mem nextP hnextP rIdx hrIdx layers
    hL0 hLstep n le_rfl
  -- Show `grid[0] = rMin - p` where `rMin` is the minimum release time of `inst`.
  have h0_spec : ∃ i0 : Fin n, grid[0] = inst.release i0 - (inst.p : ℤ) ∧
      ∀ j : Fin n, inst.release i0 ≤ inst.release j := by
    have h0_raw : grid[0] ∈ rawGridList inst := (hgrid_mem _).mp ⟨⟨0, hM⟩, rfl⟩
    obtain ⟨i0, l0, hl01, hl02, hg0⟩ := (mem_rawGridList_iff inst _).mp h0_raw
    have hle_all : ∀ j : Fin n, grid[0] ≤ inst.release j - (inst.p : ℤ) := by
      intro j
      have hj_raw : inst.release j - (inst.p : ℤ) ∈ rawGridList inst := by
        rw [mem_rawGridList_iff]
        exact ⟨j, -1, le_rfl, by omega, by ring⟩
      obtain ⟨aj, haj⟩ := (hgrid_mem _).mpr hj_raw
      rw [← haj]
      by_cases haj0 : aj.val = 0
      · simp [haj0]
      · exact le_of_lt (hstrict ⟨0, hM⟩ aj (Nat.pos_of_ne_zero haj0))
    have h0_le_i0 := hle_all i0
    have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    have hl0_eq : l0 = -1 := by nlinarith
    have hg0_eq : grid[0] = inst.release i0 - (inst.p : ℤ) := by rw [hg0, hl0_eq]; ring
    refine ⟨i0, hg0_eq, fun j ↦ ?_⟩
    have := hle_all j
    omega
  obtain ⟨i0, hg0_eq, hrMin⟩ := h0_spec
  have hg0_lvl : HasGridLevel inst grid[0] (-1) := by
    rw [hg0_eq]; exact hasGridLevel_sub_p inst i0
  -- `u = 0` is finite at `grid[0]`.
  have h0_isSome : ((getLayer layers n le_rfl)[0][0]).val.isSome = true := by
    obtain ⟨b0, hb0, _⟩ := hcomp_n ⟨0, hM⟩ (-1) 0 (Nat.zero_le n) (grid[0] + inst.p)
      hg0_lvl (by omega) (dpVal_zero_u inst n le_rfl _)
    simp [hb0]
  have hu_le : (findBestUAuxM (getLayer layers n le_rfl) hM n le_rfl).ret ≤ n :=
    findBestUAuxM_le (getLayer layers n le_rfl) hM n le_rfl
  have ⟨hu_some, hu_max⟩ := findBestUAuxM_spec (getLayer layers n le_rfl) hM h0_isSome n le_rfl
  simp only [hu_le, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure]
  set uBest := (findBestUAuxM (getLayer layers n le_rfl) hM n le_rfl).ret
  obtain ⟨bBest, hbBest⟩ := Option.isSome_iff_exists.mp hu_some
  obtain ⟨_, _, _, hvalS, _, _, hthS⟩ := hsound_n ⟨0, hM⟩ uBest hu_le bBest hbBest
  -- The materialized schedule equals `⟨fun j ↦ pairs.lookup j⟩`.
  set pairs := (reconstructAuxM grid layers n le_rfl ⟨0, hM⟩ uBest hu_le []).ret
  have hvec_eq : (⟨fun j ↦ (pairsToVectorM n pairs).ret[j.val]⟩ : Schedule n) =
      ⟨fun j ↦ pairs.lookup j⟩ :=
    Schedule.ext (funext fun j ↦ pairsToVectorM_getElem n pairs j)
  rw [hvec_eq, isOptimal_iff_optThroughput]
  refine ⟨hvalS, le_antisymm (throughput_le_optThroughput hvalS) ?_⟩
  -- Show `inst.optThroughput ≤ uBest` using `hcomp_n` and `dpVal_ne_top_iff_exists_schedule`.
  obtain ⟨Sopt, hSopt_val, hSopt_th⟩ := exists_isValid_throughput_eq_optThroughput inst
  have hopt_le_n : inst.optThroughput ≤ n := by rw [← hSopt_th]; exact throughput_le Sopt
  have hdp_ne : dpVal inst n le_rfl (inst.release i0 - (inst.p : ℤ)) inst.optThroughput ≠ ⊤ :=
    (dpVal_ne_top_iff_exists_schedule hmono hrMin inst.optThroughput).mpr
      ⟨Sopt, hSopt_val, hSopt_th⟩
  rw [← hg0_eq] at hdp_ne
  cases hdp_eq : dpVal inst n le_rfl grid[0] inst.optThroughput with
  | top => exact absurd hdp_eq hdp_ne
  | coe β =>
    obtain ⟨bOpt, hbOpt, _⟩ := hcomp_n ⟨0, hM⟩ (-1) inst.optThroughput hopt_le_n β
      hg0_lvl (by omega) hdp_eq
    have hle := hu_max inst.optThroughput hopt_le_n (by simp [hbOpt])
    omega

/-- Optimality of `solveMaxThroughput` for EVERY instance `inst : Instance n` (without any
pre-sorting, window feasibility, or zero-minimum assumptions). -/
theorem solveMaxThroughput_isOptimal {n : ℕ} (inst : Instance n) :
    (solveMaxThroughput inst).ret.IsOptimal inst := by
  unfold solveMaxThroughput
  split_ifs with hn
  · simp only [TimeM.ret_bind]
    have hlen : (sortJobsM inst).ret.length = n := sortJobsM_length inst
    simp only [hlen, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure]
    set orderVec : Vector (Fin n) n := ⟨(sortJobsM inst).ret.toArray, by simp [hlen]⟩
    have hinj : Function.Injective fun i : Fin n ↦ orderVec[i.val] := by
      intro i j hij
      have hnd := List.nodup_iff_injective_getElem.mp (sortJobsM_nodup inst)
      have hij' : (sortJobsM inst).ret[i.val]'(by rw [hlen]; exact i.isLt) =
          (sortJobsM inst).ret[j.val]'(by rw [hlen]; exact j.isLt) := hij
      have hfin := @hnd ⟨i.val, by rw [hlen]; exact i.isLt⟩
        ⟨j.val, by rw [hlen]; exact j.isLt⟩ hij'
      exact Fin.ext (Fin.mk.inj hfin)
    set invVec : Vector (Fin n) n := (buildInvVecM hn orderVec).ret
    let σ : Equiv.Perm (Fin n) :=
      ⟨fun i ↦ orderVec[i.val], fun j ↦ invVec[j.val],
        buildInvVecM_left_inv hn orderVec hinj, buildInvVecM_right_inv hn orderVec hinj⟩
    have hsInst_eq :
        ({ p := inst.p, p_pos := inst.p_pos, release := fun i ↦ inst.release orderVec[i.val],
            deadline := fun i ↦ inst.deadline orderVec[i.val] } : Instance n) =
          inst.reindex σ := by
      ext j
      · exact (Instance.reindex_p inst σ).symm
      · exact (Instance.reindex_release inst σ j).symm
      · exact (Instance.reindex_deadline inst σ j).symm
    have hmono : (inst.reindex σ).IsDeadlineOrdered := by
      rw [isDeadlineOrdered_iff]
      intro i j hij
      rw [Instance.reindex_deadline, Instance.reindex_deadline]
      rcases lt_or_eq_of_le hij with hlt | rfl
      · have hpw := List.pairwise_iff_getElem.mp (sortJobsM_sorted inst)
        exact hpw i.val j.val (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hlt
      · exact le_rfl
    have hopt_s : (solveOrderedM (inst.reindex σ)).ret.IsOptimal (inst.reindex σ) :=
      solveOrderedM_isOptimal hn hmono
    rw [hsInst_eq]
    have hsched_eq :
        ({ start := fun j ↦ (solveOrderedM (inst.reindex σ)).ret.start invVec[j.val] } :
            Schedule n) =
          (solveOrderedM (inst.reindex σ)).ret.reindex σ.symm := by
      refine Schedule.ext (funext fun j ↦ ?_)
      exact (Schedule.reindex_start _ σ.symm j).symm
    rw [hsched_eq, isOptimal_iff_optThroughput]
    rw [isOptimal_iff_optThroughput] at hopt_s
    refine ⟨?_, ?_⟩
    · have h := hopt_s.1.reindex σ.symm
      rwa [Instance.reindex_reindex_symm] at h
    · rw [Schedule.throughput_reindex, hopt_s.2, Instance.optThroughput_reindex]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [TimeM.ret_pure, isOptimal_iff]
    refine ⟨isValid_empty inst, fun S' _ ↦ ?_⟩
    have := throughput_le S'
    rw [throughput_empty]; omega

/-! ### Proof of the `O(n^5)` Running-Time Bound (Theorem 1) -/

private theorem solveOrderedM_time_le {n : ℕ} (hn : 0 < n) (inst : Instance n) :
    (solveOrderedM inst).time ≤ 100 * n ^ 5 := by
  unfold solveOrderedM
  simp only [TimeM.time_bind]
  have hM : 0 < (buildGridM inst).ret.length := buildGridM_length_pos hn inst
  have hM_le : (buildGridM inst).ret.length ≤ n * (n + 2) := buildGridM_length_le inst
  simp only [hM, ↓reduceDIte, TimeM.time_bind]
  set gridList := (buildGridM inst).ret
  set M := gridList.length
  set grid : Vector ℤ M := ⟨gridList.toArray, by simp [M]⟩
  have ht_grid :
      (buildGridM inst).time ≤ 2 * (n * (n + 2)) + (n * (n + 2)) * (n * (n + 2)) :=
    buildGridM_time_le inst
  have ht_rIdx : (vecOfFnM n fun j ↦ do
      let res ← findIdxM grid (inst.release j)
      return res.getD ⟨0, hM⟩).time ≤ n * (M + 1) := by
    refine vecOfFnM_time_le n _ M fun j ↦ ?_
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    exact findIdxM_time_le grid _
  have ht_nextP : (vecOfFnM M fun a ↦ findIdxM grid (grid[a.val] + (inst.p : ℤ))).time ≤
      M * (M + 1) :=
    vecOfFnM_time_le M _ M fun a ↦ findIdxM_time_le grid _
  set rIdx := (vecOfFnM n fun j ↦ do
    let res ← findIdxM grid (inst.release j)
    return res.getD ⟨0, hM⟩).ret
  set nextP := (vecOfFnM M fun a ↦ findIdxM grid (grid[a.val] + (inst.p : ℤ))).ret
  have ht_layers := runLayersAuxM_time_le inst grid nextP rIdx n le_rfl
  have hlen : (runLayersAuxM inst grid nextP rIdx n le_rfl).ret.length = n + 1 :=
    runLayersAuxM_length inst grid nextP rIdx n le_rfl
  simp only [hlen, ↓reduceDIte, TimeM.time_bind]
  set revLayers := (runLayersAuxM inst grid nextP rIdx n le_rfl).ret
  set layers : Vector (DPLayer M n) (n + 1) := ⟨revLayers.toArray, by simp [hlen]⟩
  have ht_bestU := findBestUAuxM_time_le (getLayer layers n le_rfl) hM n le_rfl
  set uBest := (findBestUAuxM (getLayer layers n le_rfl) hM n le_rfl).ret
  -- Bound the reconstruction and vector materialization branch (or `else` branch).
  have ht_tail : (if hu : uBest ≤ n then
      (do
        let pairs ← reconstructAuxM grid layers n le_rfl ⟨0, hM⟩ uBest hu []
        let vec ← pairsToVectorM n pairs
        return ({ start := fun j ↦ vec[j.val] } : Schedule n))
      else pure Schedule.empty).time ≤ (2 * n + 1) * (n + 1) + n + (2 * n + 1) * (n + 1) := by
    split_ifs with hu
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have ht_rec := reconstructAuxM_time_le grid layers n le_rfl ⟨0, hM⟩ uBest hu []
      have hrec_n : (2 * uBest + 1) * (n + 1) ≤ (2 * n + 1) * (n + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      -- Length of `pairs` is bounded by `reconstructAuxM.time`.
      have hlen_pairs : ∀ (k : ℕ) (hk : k ≤ n) (a : Fin M) (u : ℕ) (hu' : u ≤ n)
          (acc : List (Fin n × ℤ)),
          (reconstructAuxM grid layers k hk a u hu' acc).ret.length ≤
            acc.length + (reconstructAuxM grid layers k hk a u hu' acc).time := by
        intro k
        induction k with
        | zero =>
          intro _ _ _ _ acc
          simp [reconstructAuxM, TimeM.time_tick]
        | succ k ihk =>
          intro hk' a u hu' acc
          unfold reconstructAuxM
          split_ifs with hu0
          · simp [TimeM.time_tick]
          · cases hbp : (getLayer layers (k + 1) hk')[a.val][u].bp with
            | none =>
              simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
              have h := ihk (by omega) a u hu' acc
              omega
            | some p =>
              rcases p with ⟨x, γIdx⟩
              dsimp only
              split_ifs with hx
              · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
                have h1 := ihk (by omega) γIdx (u - 1 - x) (by omega) acc
                have h2 := ihk (by omega) a x (by omega)
                  ((⟨k, by omega⟩, grid[γIdx.val]) ::
                    (reconstructAuxM grid layers k (by omega) γIdx (u - 1 - x) (by omega) acc).ret)
                simp only [List.length_cons] at h2
                omega
              · simp [TimeM.time_tick]
      have hp_le := hlen_pairs n le_rfl ⟨0, hM⟩ uBest hu []
      simp only [List.length_nil, zero_add] at hp_le
      have ht_vec := pairsToVectorM_time_le n
        (reconstructAuxM grid layers n le_rfl ⟨0, hM⟩ uBest hu []).ret
      omega
    · simp
  -- Combine all polynomial bounds using `1 ≤ n` (`n + c ≤ (c + 1) * n`, `M ≤ 3 * n^2`).
  have h1 : 1 ≤ n := hn
  have hM3 : M ≤ 3 * n ^ 2 := by nlinarith only [hM_le, h1]
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hpow2 : n ≤ n ^ 2 := by nlinarith only [h1]
  have hpow3 : n ^ 2 ≤ n ^ 3 := by nlinarith only [h1, hpow2]
  have hpow4 : n ^ 3 ≤ n ^ 4 := by nlinarith only [h1, hpow3]
  have hpow5 : n ^ 4 ≤ n ^ 5 := by nlinarith only [h1, hpow4]
  have h_grid5 : (buildGridM inst).time ≤ 15 * n ^ 5 := by
    have hL : n * (n + 2) ≤ 3 * n ^ 2 := by nlinarith only [h1]
    have hL2 : (n * (n + 2)) * (n * (n + 2)) ≤ 9 * n ^ 4 := by nlinarith only [hL]
    nlinarith only [ht_grid, hL, hL2, hpow2, hpow3, hpow4, hpow5]
  have h_rIdx5 : (vecOfFnM n fun j ↦ do
      let res ← findIdxM grid (inst.release j)
      return res.getD ⟨0, hM⟩).time ≤ 4 * n ^ 5 := by
    have hA : n * (M + 1) ≤ 4 * n ^ 3 := by nlinarith only [hM3, h1, hpow2]
    nlinarith only [ht_rIdx, hA, hpow4, hpow5]
  have h_nextP5 : (vecOfFnM M fun a ↦ findIdxM grid (grid[a.val] + (inst.p : ℤ))).time ≤
      12 * n ^ 5 := by
    have hA : M * (M + 1) ≤ 12 * n ^ 4 := by nlinarith only [hM3, h1, hpow2]
    nlinarith only [ht_nextP, hA, hpow5]
  have h_layers5 : (runLayersAuxM inst grid nextP rIdx n le_rfl).time ≤ 42 * n ^ 5 := by
    have hA : (n + 1) * 2 + 1 ≤ 5 * n := by omega
    have hB : (n + 1) * (n + 3) + 1 ≤ 9 * n ^ 2 := by nlinarith only [h1]
    have hC : M * ((n + 1) * 2 + 1) ≤ 15 * n ^ 3 := by nlinarith only [hM3, hA]
    have hD : M * ((n + 1) * (n + 3) + 1) ≤ 27 * n ^ 4 := by nlinarith only [hM3, hB]
    have hE : n * (M * ((n + 1) * (n + 3) + 1)) ≤ 27 * n ^ 5 := by nlinarith only [hD]
    nlinarith only [ht_layers, hC, hE, hpow4, hpow5]
  have h_bestU5 : (findBestUAuxM (getLayer layers n le_rfl) hM n le_rfl).time ≤ 2 * n ^ 5 := by
    nlinarith only [ht_bestU, hn1, hpow2, hpow3, hpow4, hpow5]
  have h_tail5 : (if hu : uBest ≤ n then
      (do
        let pairs ← reconstructAuxM grid layers n le_rfl ⟨0, hM⟩ uBest hu []
        let vec ← pairsToVectorM n pairs
        return ({ start := fun j ↦ vec[j.val] } : Schedule n))
      else pure Schedule.empty).time ≤ 13 * n ^ 5 := by
    have hA : (2 * n + 1) * (n + 1) + n + (2 * n + 1) * (n + 1) ≤ 13 * n ^ 2 := by
      nlinarith only [h1]
    nlinarith only [ht_tail, hA, hpow3, hpow4, hpow5]
  refine le_trans (Nat.add_le_add h_grid5 (Nat.add_le_add h_rIdx5 (Nat.add_le_add h_nextP5
    (Nat.add_le_add h_layers5 (Nat.add_le_add h_bestU5 h_tail5))))) ?_
  omega

/-- Explicit uniform `O(n^5)` step bound for `solveMaxThroughput` over all `n : ℕ` and all
instances `inst : Instance n`. -/
theorem solveMaxThroughput_time_le {n : ℕ} (inst : Instance n) :
    (solveMaxThroughput inst).time ≤ 120 * n ^ 5 := by
  unfold solveMaxThroughput
  split_ifs with hn
  · simp only [TimeM.time_bind, TimeM.time_tick]
    have hlen : (sortJobsM inst).ret.length = n := sortJobsM_length inst
    simp only [hlen, ↓reduceDIte, TimeM.time_bind, TimeM.time_pure, add_zero]
    have h1 := sortJobsM_time_le inst
    set orderVec : Vector (Fin n) n := ⟨(sortJobsM inst).ret.toArray, by simp [hlen]⟩
    have hinv := buildInvVecM_time_le hn orderVec
    have h2 := solveOrderedM_time_le hn
      ⟨inst.p, inst.p_pos, fun i ↦ inst.release orderVec[i.val],
        fun i ↦ inst.deadline orderVec[i.val]⟩
    have hpow2 : n ≤ n ^ 2 := by nlinarith
    have hpow3 : n ^ 2 ≤ n ^ 3 := by nlinarith
    have hpow4 : n ^ 3 ≤ n ^ 4 := by nlinarith
    have hpow5 : n ^ 4 ≤ n ^ 5 := by nlinarith
    nlinarith
  · simp

/-- Worst-case `TimeM ℕ` running time of `solveMaxThroughput` over all `n`-job instances. -/
noncomputable def worstCaseSolveTime (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ inst : Instance n, (solveMaxThroughput inst).time = t}

/-- Every `n`-job instance runs in at most `worstCaseSolveTime n` steps. -/
theorem solveMaxThroughput_time_le_worstCase {n : ℕ} (inst : Instance n) :
    (solveMaxThroughput inst).time ≤ worstCaseSolveTime n := by
  refine le_csSup ?_ ⟨inst, rfl⟩
  refine ⟨120 * n ^ 5, ?_⟩
  rintro t ⟨inst', rfl⟩
  exact solveMaxThroughput_time_le inst'

/-- Uniform upper bound `worstCaseSolveTime n ≤ 120 * n ^ 5` for every `n : ℕ`. -/
theorem worstCaseSolveTime_le (n : ℕ) : worstCaseSolveTime n ≤ 120 * n ^ 5 := by
  refine csSup_le ?_ ?_
  · exact ⟨(solveMaxThroughput ⟨1, Nat.one_pos, fun _ ↦ 0, fun _ ↦ 1⟩).time,
      ⟨⟨1, Nat.one_pos, fun _ ↦ 0, fun _ ↦ 1⟩, rfl⟩⟩
  · rintro t ⟨inst, rfl⟩
    exact solveMaxThroughput_time_le inst

/-- Theorem 1 (`main.tex:681-683`):
The scheduling problem $1 \mid r_j; p_j = p \mid \sum U_j$ can be solved in time $O(n^5)$.
Specifically, `solveMaxThroughput` returns an optimal schedule for every `n`-job instance, runs
in at most `120 * n ^ 5` steps in `Cslib.Algorithms.Lean.TimeM ℕ`, and its worst-case running
time is `O(n^5)` as `n → ∞`. -/
theorem theorem_one_O_n5 :
    (∀ {n : ℕ} (inst : Instance n), (solveMaxThroughput inst).ret.IsOptimal inst) ∧
    (∀ {n : ℕ} (inst : Instance n), (solveMaxThroughput inst).time ≤ 120 * n ^ 5) ∧
    (fun n : ℕ ↦ (worstCaseSolveTime n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 5) := by
  refine ⟨fun inst ↦ solveMaxThroughput_isOptimal inst,
    fun inst ↦ solveMaxThroughput_time_le inst, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨120, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hle : (worstCaseSolveTime n : ℝ) ≤ (120 * n ^ 5 : ℕ) :=
    Nat.cast_le.mpr (worstCaseSolveTime_le n)
  push_cast at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Non-vacuity witness on a concrete nontrivial 3-job instance (the Figure 1 instance):
`solveMaxThroughput` produces an optimal schedule of throughput `3`. -/
theorem solveMaxThroughput_nonvacuous_witness :
    ∃ (inst : Instance 3), inst.StandingAssumptions ∧
      (solveMaxThroughput inst).ret.IsOptimal inst ∧
      (solveMaxThroughput inst).ret.throughput = 3 := by
  let inst : Instance 3 :=
    ⟨2, by omega,
      fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1,
      fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7⟩
  have hstand : inst.StandingAssumptions := by
    rw [standingAssumptions_iff, isDeadlineOrdered_iff, isFeasiblyBounded_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [inst]
    · intro j; fin_cases j <;> simp [inst]
    · intro j; fin_cases j <;> simp [inst]
    · intro _; exact ⟨⟨0, by omega⟩, rfl⟩
  have hopt := solveMaxThroughput_isOptimal inst
  let S3 : Schedule 3 := ⟨fun | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 3 | ⟨2, _⟩ => some 5⟩
  have hS3_val : S3.IsValid inst := by
    rw [isValid_iff]
    refine ⟨?_, ?_⟩
    · intro j t hj; fin_cases j <;> simp [S3, inst] at hj ⊢ <;> omega
    · intro i j ti tj hne hi hj
      fin_cases i <;> fin_cases j <;> simp [S3, inst] at hne hi hj ⊢ <;> omega
  have hS3_th : S3.throughput = 3 := by decide
  have hth : (solveMaxThroughput inst).ret.throughput = 3 := by
    have h1 := (isOptimal_iff.mp hopt).2 S3 hS3_val
    have h2 := throughput_le (solveMaxThroughput inst).ret
    omega
  exact ⟨inst, hstand, hopt, hth⟩

end Papers.arxiv_cs_0410046
