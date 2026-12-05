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
public import Papers.arxiv_cs_0410046.Defs
import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Time Grid `Θ'`, Deadline Sorting, and `O(1)` Index Lookups in `TimeM ℕ`

Preprocessing phases for Theorem 1 (Section 5, `main.tex:681-799`) of Chrobak, Dürr, Jawor,
Kowalik, and Kurowski, *"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"*
(`arXiv:cs/0410046`).

## Main definitions

- `vecOfFnM`: materialize a `Vector α m` from `Fin m → TimeM ℕ α`.
- `sortJobsM`: sort jobs in nondecreasing deadline order via
  `Cslib.Algorithms.Lean.TimeM.mergeSort`.
- `buildInvVecM`: compute the inverse job permutation vector in `2n` ticks.
- `rawGridList` and `buildGridM`: construct the sorted, deduplicated time grid
  `Θ' = {r_i + l p | 0 ≤ i < n, -1 ≤ l ≤ n}` of size at most `n(n + 2)`.
- `findIdxM`: look up the index of an integer in the sorted grid vector.

## Main results

- `sortJobsM_perm`, `sortJobsM_sorted`, `sortJobsM_time_le`: correctness and `O(n^2)` bound
  (via `TimeM.mergeSort_time`) for deadline sorting.
- `buildInvVecM_left_inv`, `buildInvVecM_right_inv`, `buildInvVecM_time_le`: computable inverse
  permutation correctness and `2n` step bound.
- `buildGridM_mem_iff`, `buildGridM_pairwise_lt`, `buildGridM_length_le`, `buildGridM_time_le`:
  exactness, strict monotonicity, size bound `≤ n(n + 2)`, and `O(n^4)` construction time for `Θ'`.
- `findIdxM_eq_some_iff`, `findIdxM_time_le`: exact grid lookup in at most `M` steps.
-/

public section

namespace Papers.arxiv_cs_0410046

open Cslib.Algorithms.Lean

/-! ### General `TimeM ℕ` Helpers -/

/-- Execute `f : Fin m → TimeM ℕ α` sequentially and collect the results into a list. -/
private def listOfFnM {α : Type*} : ∀ m, (Fin m → TimeM ℕ α) → TimeM ℕ (List α)
  | 0, _ => pure []
  | m + 1, f => do
    let x ← f 0
    let xs ← listOfFnM m (fun i ↦ f i.succ)
    return x :: xs

private theorem listOfFnM_length {α : Type*} :
    ∀ (m : ℕ) (f : Fin m → TimeM ℕ α), (listOfFnM m f).ret.length = m
  | 0, _ => rfl
  | m + 1, f => by
    simp [listOfFnM, listOfFnM_length m]

private theorem listOfFnM_getElem {α : Type*} :
    ∀ (m : ℕ) (f : Fin m → TimeM ℕ α) (i : Fin m),
      (listOfFnM m f).ret[i.val]'(by rw [listOfFnM_length]; exact i.isLt) = (f i).ret
  | 0, _, i => i.elim0
  | m + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · simp [listOfFnM]
    · intro j
      simpa [listOfFnM] using listOfFnM_getElem m (fun k ↦ f k.succ) j

private theorem listOfFnM_time_le {α : Type*} :
    ∀ (m : ℕ) (f : Fin m → TimeM ℕ α) (B : ℕ),
      (∀ i, (f i).time ≤ B) → (listOfFnM m f).time ≤ m * B
  | 0, _, _, _ => by simp [listOfFnM]
  | m + 1, f, B, hf => by
    have h1 := hf 0
    have h2 := listOfFnM_time_le m (fun k ↦ f k.succ) B (fun k ↦ hf k.succ)
    simp only [listOfFnM, TimeM.time_bind, TimeM.time_pure, add_zero]
    rw [Nat.add_mul, one_mul]
    omega

/-- Build a length-`m` `Vector` in `TimeM ℕ`, charging `m` ticks for array materialization plus
the cost of computing each entry. -/
def vecOfFnM {α : Type*} (m : ℕ) (f : Fin m → TimeM ℕ α) : TimeM ℕ (Vector α m) :=
  ⟨⟨(listOfFnM m f).ret.toArray, by simp [listOfFnM_length]⟩, (listOfFnM m f).time + m⟩

/-- Entry `i` of `(vecOfFnM m f).ret` equals `(f i).ret`. -/
theorem vecOfFnM_getElem {α : Type*} (m : ℕ) (f : Fin m → TimeM ℕ α) (i : Fin m) :
    (vecOfFnM m f).ret[i.val] = (f i).ret := by
  simpa [vecOfFnM] using listOfFnM_getElem m f i

/-- Step bound for `vecOfFnM`: `m * (B + 1)` when every entry costs at most `B`. -/
theorem vecOfFnM_time_le {α : Type*} (m : ℕ) (f : Fin m → TimeM ℕ α) (B : ℕ)
    (hf : ∀ i, (f i).time ≤ B) : (vecOfFnM m f).time ≤ m * (B + 1) := by
  have h := listOfFnM_time_le m f B hf
  dsimp only [vecOfFnM]
  rw [Nat.mul_add, mul_one]
  omega

private theorem clog_two_le (k : ℕ) : Nat.clog 2 k ≤ k := by
  by_cases hk : k ≤ 1
  · interval_cases k <;> simp
  · have hlt : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
    exact Nat.clog_le_of_le_pow hlt

/-! ### Phase 1: Sorting Jobs by Deadline via `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

/-- Sort jobs `Fin n` in nondecreasing order of `(deadline j, j)` using `Cslib`'s `mergeSort`. -/
def sortJobsM {n : ℕ} (inst : Instance n) : TimeM ℕ (List (Fin n)) := do
  let _ ← TimeM.tick n
  let pairs : List (ℤ ×ₗ Fin n) := (List.finRange n).map fun j ↦ toLex (inst.deadline j, j)
  let sorted ← TimeM.mergeSort pairs
  let _ ← TimeM.tick n
  return sorted.map fun p ↦ (ofLex p).2

/-- The sorted job list returned by `sortJobsM` is a permutation of `List.finRange n`. -/
theorem sortJobsM_perm {n : ℕ} (inst : Instance n) :
    (sortJobsM inst).ret.Perm (List.finRange n) := by
  unfold sortJobsM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hp := TimeM.mergeSort_perm ((List.finRange n).map fun j ↦ toLex (inst.deadline j, j))
  have hmap := hp.map (fun p : ℤ ×ₗ Fin n ↦ (ofLex p).2)
  simpa [Function.comp_def] using hmap

/-- The sorted job list returned by `sortJobsM` has length `n`. -/
theorem sortJobsM_length {n : ℕ} (inst : Instance n) :
    (sortJobsM inst).ret.length = n := by
  rw [(sortJobsM_perm inst).length_eq, List.length_finRange]

/-- The sorted job list returned by `sortJobsM` has no duplicates. -/
theorem sortJobsM_nodup {n : ℕ} (inst : Instance n) :
    (sortJobsM inst).ret.Nodup :=
  (sortJobsM_perm inst).nodup_iff.mpr (List.nodup_finRange n)

/-- The sorted job list returned by `sortJobsM` is sorted by nondecreasing deadlines. -/
theorem sortJobsM_sorted {n : ℕ} (inst : Instance n) :
    (sortJobsM inst).ret.Pairwise fun i j ↦ inst.deadline i ≤ inst.deadline j := by
  unfold sortJobsM
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  set pairs := (List.finRange n).map fun j ↦ toLex (inst.deadline j, j)
  have hpw : (TimeM.mergeSort pairs).ret.Pairwise (· ≤ ·) := TimeM.mergeSort_sorted pairs
  have hperm := TimeM.mergeSort_perm pairs
  have hmem_eq : ∀ p ∈ (TimeM.mergeSort pairs).ret,
      (ofLex p).1 = inst.deadline (ofLex p).2 := by
    intro p hp
    have hmem : p ∈ pairs := hperm.subset hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
    rfl
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle : (TimeM.mergeSort pairs).ret[i] ≤ (TimeM.mergeSort pairs).ret[j] :=
    (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
  have hi_eq := hmem_eq _ (List.getElem_mem hi)
  have hj_eq := hmem_eq _ (List.getElem_mem hj)
  rw [← hi_eq, ← hj_eq]
  rcases (Prod.Lex.le_iff (x := (TimeM.mergeSort pairs).ret[i])
    (y := (TimeM.mergeSort pairs).ret[j])).mp hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Step bound for `sortJobsM`: at most `2n + n^2` ticks. -/
theorem sortJobsM_time_le {n : ℕ} (inst : Instance n) :
    (sortJobsM inst).time ≤ 2 * n + n * n := by
  unfold sortJobsM
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  set pairs := (List.finRange n).map fun j ↦ toLex (inst.deadline j, j)
  have hlen : pairs.length = n := by simp [pairs]
  have ht := TimeM.mergeSort_time pairs
  dsimp only at ht
  rw [hlen] at ht
  have hlog := clog_two_le n
  have hmul : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hlog
  omega

/-- Auxiliary linear-time loop populating the inverse permutation vector for indices `< k`. -/
private def buildInvAuxM {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n) :
    (k : ℕ) → k ≤ n → TimeM ℕ (Vector (Fin n) n)
  | 0, _ => do
    let _ ← TimeM.tick n
    return Vector.replicate n ⟨0, hn⟩
  | k + 1, hk => do
    let v ← buildInvAuxM hn order k (by omega)
    let _ ← TimeM.tick 1
    return v.set (order[k]'(by omega)).val ⟨k, by omega⟩

private theorem buildInvAuxM_time_le {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n) :
    ∀ (k : ℕ) (hk : k ≤ n), (buildInvAuxM hn order k hk).time ≤ n + k
  | 0, _ => by simp [buildInvAuxM, TimeM.time_tick]
  | k + 1, hk => by
    have ih := buildInvAuxM_time_le hn order k (by omega)
    simp only [buildInvAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    omega

private theorem buildInvAuxM_spec {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n)
    (hinj : Function.Injective fun i : Fin n ↦ order[i.val]) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), i.val < k →
      (buildInvAuxM hn order k hk).ret[(order[i.val]).val] = i
  | 0, _, _, hi => by omega
  | k + 1, hk, i, hi => by
    simp only [buildInvAuxM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hik : i.val = k
    · have hget :
          ((buildInvAuxM hn order k (by omega)).ret.set (order[k]'(by omega)).val
            ⟨k, by omega⟩)[(order[i.val]).val] = ⟨k, by omega⟩ := by
        simp [hik, Vector.getElem_set_self]
      exact hget.trans (Fin.ext hik.symm)
    · have hne_fin : i ≠ ⟨k, by omega⟩ := fun h ↦ hik (congrArg Fin.val h)
      have hne_ord : (order[k]'(by omega)).val ≠ (order[i.val]).val := by
        intro hval
        exact hne_fin (hinj (Fin.ext hval)).symm
      simp [Vector.getElem_set_ne _ _ hne_ord,
        buildInvAuxM_spec hn order hinj k (by omega) i (by omega)]

/-- Computably build the inverse permutation vector of a bijective `order : Vector (Fin n) n` in
at most `2n` ticks. -/
def buildInvVecM {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n) : TimeM ℕ (Vector (Fin n) n) :=
  buildInvAuxM hn order n le_rfl

/-- Step bound for `buildInvVecM`: at most `2n` ticks. -/
theorem buildInvVecM_time_le {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n) :
    (buildInvVecM hn order).time ≤ 2 * n := by
  have h := buildInvAuxM_time_le hn order n le_rfl
  dsimp only [buildInvVecM]
  omega

/-- Left-inverse property of `buildInvVecM` when `order` is injective. -/
theorem buildInvVecM_left_inv {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n)
    (hinj : Function.Injective fun i : Fin n ↦ order[i.val]) (i : Fin n) :
    (buildInvVecM hn order).ret[(order[i.val]).val] = i :=
  buildInvAuxM_spec hn order hinj n le_rfl i i.isLt

/-- Right-inverse property of `buildInvVecM` when `order` is injective. -/
theorem buildInvVecM_right_inv {n : ℕ} (hn : 0 < n) (order : Vector (Fin n) n)
    (hinj : Function.Injective fun i : Fin n ↦ order[i.val]) (j : Fin n) :
    order[((buildInvVecM hn order).ret[j.val]).val] = j := by
  have hsurj : Function.Surjective fun i : Fin n ↦ order[i.val] :=
    (Finite.injective_iff_bijective.mp hinj).2
  obtain ⟨i, hi⟩ := hsurj j
  have hleft := buildInvVecM_left_inv hn order hinj i
  have hget : (buildInvVecM hn order).ret[j.val] = i :=
    (congrArg (fun a : Fin n ↦ (buildInvVecM hn order).ret[a.val]) hi.symm).trans hleft
  exact (congrArg (fun a : Fin n ↦ order[a.val]) hget).trans hi

/-! ### Phase 2: Building the Sorted Deduplicated Grid `Θ'` -/

/-- Generate all `r_i + (l - 1) * p` for `i : Fin n` and `l ∈ {0, ..., n + 1}`. -/
def rawGridList {n : ℕ} (inst : Instance n) : List ℤ :=
  (List.finRange n).flatMap fun i ↦
    (List.range (n + 2)).map fun (l : ℕ) ↦ inst.release i + ((l : ℤ) - 1) * (inst.p : ℤ)

private theorem rawGridList_length {n : ℕ} (inst : Instance n) :
    (rawGridList inst).length = n * (n + 2) := by
  simp [rawGridList, List.length_flatMap, List.map_const']

/-- Membership characterization for `rawGridList`: exactly `Θ' = {r_i + l p | -1 ≤ l ≤ n}`. -/
theorem mem_rawGridList_iff {n : ℕ} (inst : Instance n) (z : ℤ) :
    z ∈ rawGridList inst ↔
      ∃ (i : Fin n) (l : ℤ), -1 ≤ l ∧ l ≤ (n : ℤ) ∧ z = inst.release i + l * (inst.p : ℤ) := by
  simp only [rawGridList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨i, l, hl, rfl⟩
    rw [List.mem_range] at hl
    exact ⟨i, (l : ℤ) - 1, by omega, by omega, rfl⟩
  · rintro ⟨i, l, hl1, hl2, rfl⟩
    refine ⟨i, (l + 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have h : (((l + 1).toNat : ℤ) - 1) = l := by omega
    rw [h]

/-- Linear-time deduplication of a nondecreasing list of integers. -/
private def dedupSortedM : List ℤ → TimeM ℕ (List ℤ)
  | [] => pure []
  | [x] => do let _ ← TimeM.tick 1; return [x]
  | x :: y :: rest => do
    let _ ← TimeM.tick 1
    let tail ← dedupSortedM (y :: rest)
    if x = y then return tail else return x :: tail

private theorem dedupSortedM_time_le :
    ∀ l : List ℤ, (dedupSortedM l).time ≤ l.length
  | [] => by simp [dedupSortedM]
  | [_] => by simp [dedupSortedM, TimeM.time_tick]
  | x :: y :: rest => by
    have ih := dedupSortedM_time_le (y :: rest)
    simp only [dedupSortedM, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> simp only [TimeM.time_pure, add_zero, List.length_cons] at ih ⊢ <;> omega

private theorem dedupSortedM_length_le :
    ∀ l : List ℤ, (dedupSortedM l).ret.length ≤ l.length
  | [] => by simp [dedupSortedM]
  | [_] => by simp [dedupSortedM]
  | x :: y :: rest => by
    have ih := dedupSortedM_length_le (y :: rest)
    simp only [dedupSortedM, TimeM.ret_bind]
    split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] at ih ⊢ <;> omega

private theorem dedupSortedM_mem_iff :
    ∀ (l : List ℤ) (z : ℤ), z ∈ (dedupSortedM l).ret ↔ z ∈ l
  | [], z => by simp [dedupSortedM]
  | [x], z => by simp [dedupSortedM]
  | x :: y :: rest, z => by
    have ih := dedupSortedM_mem_iff (y :: rest) z
    simp only [dedupSortedM, TimeM.ret_bind]
    split_ifs with hxy
    · subst hxy
      simp only [TimeM.ret_pure, ih, List.mem_cons]
      tauto
    · simp only [TimeM.ret_pure, List.mem_cons, ih]

private theorem dedupSortedM_pairwise_lt :
    ∀ (l : List ℤ), l.Pairwise (· ≤ ·) → (dedupSortedM l).ret.Pairwise (· < ·)
  | [], _ => by simp [dedupSortedM]
  | [_], _ => by simp [dedupSortedM]
  | x :: y :: rest, hpw => by
    have hcons := List.pairwise_cons.mp hpw
    have ih := dedupSortedM_pairwise_lt (y :: rest) hcons.2
    simp only [dedupSortedM, TimeM.ret_bind]
    split_ifs with hxy
    · simpa using ih
    · simp only [TimeM.ret_pure, List.pairwise_cons]
      refine ⟨fun w hw ↦ ?_, ih⟩
      have hw' : w ∈ y :: rest := (dedupSortedM_mem_iff (y :: rest) w).mp hw
      have hxy_le : x ≤ y := hcons.1 y List.mem_cons_self
      have hxw_le : x ≤ w := hcons.1 w hw'
      have hyw_le : y ≤ w := by
        simp only [List.mem_cons] at hw'
        rcases hw' with rfl | hwr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hcons.2).1 w hwr
      omega

/-- Build the sorted, strictly increasing deduplicated grid `Θ'` in `TimeM ℕ`. -/
def buildGridM {n : ℕ} (inst : Instance n) : TimeM ℕ (List ℤ) := do
  let _ ← TimeM.tick (n * (n + 2))
  let sorted ← TimeM.mergeSort (rawGridList inst)
  dedupSortedM sorted

/-- Membership in `(buildGridM inst).ret` coincides with membership in `rawGridList inst`. -/
theorem buildGridM_mem_iff {n : ℕ} (inst : Instance n) (z : ℤ) :
    z ∈ (buildGridM inst).ret ↔ z ∈ rawGridList inst := by
  unfold buildGridM
  simp only [TimeM.ret_bind]
  rw [dedupSortedM_mem_iff, (TimeM.mergeSort_perm (rawGridList inst)).mem_iff]

/-- The grid returned by `buildGridM` is strictly increasing. -/
theorem buildGridM_pairwise_lt {n : ℕ} (inst : Instance n) :
    (buildGridM inst).ret.Pairwise (· < ·) := by
  unfold buildGridM
  simp only [TimeM.ret_bind]
  exact dedupSortedM_pairwise_lt _ (TimeM.mergeSort_sorted (rawGridList inst))

/-- The deduplicated grid `Θ'` contains at most `n(n + 2)` points. -/
theorem buildGridM_length_le {n : ℕ} (inst : Instance n) :
    (buildGridM inst).ret.length ≤ n * (n + 2) := by
  unfold buildGridM
  simp only [TimeM.ret_bind]
  calc
    (dedupSortedM (TimeM.mergeSort (rawGridList inst)).ret).ret.length
        ≤ (TimeM.mergeSort (rawGridList inst)).ret.length := dedupSortedM_length_le _
    _ = (rawGridList inst).length := (TimeM.mergeSort_perm _).length_eq
    _ = n * (n + 2) := rawGridList_length inst

/-- On any nonempty instance (`0 < n`), the grid `Θ'` is nonempty. -/
theorem buildGridM_length_pos {n : ℕ} (hn : 0 < n) (inst : Instance n) :
    0 < (buildGridM inst).ret.length := by
  have hmem : inst.release ⟨0, hn⟩ ∈ (buildGridM inst).ret := by
    rw [buildGridM_mem_iff, mem_rawGridList_iff]
    exact ⟨⟨0, hn⟩, 0, by omega, by omega, by simp⟩
  exact List.length_pos_of_mem hmem

/-- Step bound for building `Θ'`: `O(n^4)` ticks (specifically `2L + L^2` for `L = n(n + 2)`). -/
theorem buildGridM_time_le {n : ℕ} (inst : Instance n) :
    (buildGridM inst).time ≤ 2 * (n * (n + 2)) + (n * (n + 2)) * (n * (n + 2)) := by
  unfold buildGridM
  simp only [TimeM.time_bind, TimeM.time_tick]
  set raw := rawGridList inst
  have hraw : raw.length = n * (n + 2) := rawGridList_length inst
  have ht1 := TimeM.mergeSort_time raw
  dsimp only at ht1
  rw [hraw] at ht1
  have ht2 := dedupSortedM_time_le (TimeM.mergeSort raw).ret
  rw [(TimeM.mergeSort_perm raw).length_eq, hraw] at ht2
  have hlog := clog_two_le (n * (n + 2))
  have hmul : n * (n + 2) * Nat.clog 2 (n * (n + 2)) ≤ n * (n + 2) * (n * (n + 2)) :=
    Nat.mul_le_mul_left _ hlog
  omega

/-! ### Phase 3: Precomputing Index Lookups `rIdx` and `nextP` -/

/-- Linear scan returning the index of `z` in `grid`, costing at most `k` ticks. -/
private def findIdxAuxM {M : ℕ} (grid : Vector ℤ M) (z : ℤ) :
    (k : ℕ) → k ≤ M → TimeM ℕ (Option (Fin M))
  | 0, _ => pure none
  | k + 1, hk => do
    let _ ← TimeM.tick 1
    if grid[k]'(by omega) == z then
      return some ⟨k, by omega⟩
    else
      findIdxAuxM grid z k (by omega)

private theorem findIdxAuxM_time_le {M : ℕ} (grid : Vector ℤ M) (z : ℤ) :
    ∀ (k : ℕ) (hk : k ≤ M), (findIdxAuxM grid z k hk).time ≤ k
  | 0, _ => by simp [findIdxAuxM]
  | k + 1, hk => by
    simp only [findIdxAuxM, TimeM.time_bind, TimeM.time_tick]
    split_ifs
    · simp
    · have ih := findIdxAuxM_time_le grid z k (by omega)
      omega

private theorem findIdxAuxM_spec {M : ℕ} (grid : Vector ℤ M) (z : ℤ) :
    ∀ (k : ℕ) (hk : k ≤ M),
      (∀ idx : Fin M, (findIdxAuxM grid z k hk).ret = some idx → grid[idx.val] = z) ∧
      ((findIdxAuxM grid z k hk).ret = none → ∀ i : Fin M, i.val < k → grid[i.val] ≠ z)
  | 0, _ => ⟨fun _ h ↦ by simp [findIdxAuxM] at h, fun _ _ hi ↦ by omega⟩
  | k + 1, hk => by
    have ⟨ih1, ih2⟩ := findIdxAuxM_spec grid z k (by omega)
    simp only [findIdxAuxM, TimeM.ret_bind]
    by_cases heq : grid[k] = z
    · have hbeq : (grid[k] == z) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte, TimeM.ret_pure, Option.some.injEq, reduceCtorEq, false_implies,
        and_true]
      rintro idx rfl
      exact heq
    · have hbeq : (grid[k] == z) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih1, fun hnone i hi ↦ ?_⟩
      by_cases hik : i.val = k
      · intro hgz; apply heq; simpa [hik] using hgz
      · exact ih2 hnone i (by omega)

/-- Look up the index of `z` in `grid` in at most `M` ticks. -/
def findIdxM {M : ℕ} (grid : Vector ℤ M) (z : ℤ) : TimeM ℕ (Option (Fin M)) :=
  findIdxAuxM grid z M le_rfl

/-- Step bound for `findIdxM`: at most `M` ticks. -/
theorem findIdxM_time_le {M : ℕ} (grid : Vector ℤ M) (z : ℤ) :
    (findIdxM grid z).time ≤ M :=
  findIdxAuxM_time_le grid z M le_rfl

/-- Exactness of `findIdxM` on any strictly increasing `grid`. -/
theorem findIdxM_eq_some_iff {M : ℕ} (grid : Vector ℤ M)
    (hstrict : ∀ i j : Fin M, i < j → grid[i.val] < grid[j.val]) (z : ℤ) (idx : Fin M) :
    (findIdxM grid z).ret = some idx ↔ grid[idx.val] = z := by
  have ⟨h1, h2⟩ := findIdxAuxM_spec grid z M le_rfl
  constructor
  · exact h1 idx
  · intro hgz
    cases hres : (findIdxM grid z).ret with
    | none => exact absurd hgz (h2 hres idx idx.isLt)
    | some idx' =>
      have hgz' := h1 idx' hres
      have heq : idx' = idx := by
        rcases lt_trichotomy idx' idx with hlt | rfl | hgt
        · exact absurd (hstrict _ _ hlt) (by omega)
        · rfl
        · exact absurd (hstrict _ _ hgt) (by omega)
      subst heq; rfl

end Papers.arxiv_cs_0410046
