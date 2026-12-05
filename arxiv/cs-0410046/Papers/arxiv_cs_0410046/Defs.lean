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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Scheduling Equal-Length Jobs to Maximize Throughput

Formalizes Section 2 (`sec: preliminaries`) of Chrobak, Dürr, Jawor, Kowalik, and Kurowski,
*"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"* (`arXiv:cs/0410046`).

## Main definitions

- `Instance`: a single-machine equal-length scheduling instance `(p, r, d)` on `n` jobs (`p > 0`).
- `Schedule`: a partial non-preemptive schedule assigning optional starting times
  `Fin n → Option ℤ`.
- `Schedule.IsValid`, `Schedule.InInterval`, `Schedule.IsOptimal`, `Instance.optThroughput`:
  validity, interval containment, optimality, and maximum throughput.
- `Schedule.jobSequence`: the list of scheduled jobs ordered by increasing start time.
- `Instance.leftShiftSchedule`, `Instance.leftShiftMakespan`: the left-shifted schedule and
  makespan induced by a job sequence (corresponding to $S \oplus m$ extension).
- `Schedule.IsLeftShifted`, `Schedule.IsEarliestDeadline`, `Schedule.IsCanonical`:
  conditions `(c1)` and `(c2)` defining canonical schedules.

## Main results

- `exists_earliestDeadline_of_isValid`: every valid schedule in `[a, b]` on a deadline-ordered
  instance can be converted to an earliest-deadline `(c2)` schedule with the same job set in
  `[a, b]`.
- `exists_canonical_of_isValid`: every valid schedule on a deadline-ordered instance can be
  converted to a canonical `(c1)+(c2)` schedule with the same scheduled job set and pointwise
  no-later start times.
-/

public section

namespace Papers.arxiv_cs_0410046

/-- An instance of the single-machine equal-length throughput maximization problem
$1 \mid r_j; p_j = p \mid \sum U_j$ on `n` jobs. -/
@[ext]
structure Instance (n : ℕ) where
  /-- Common processing time `p` of all jobs. -/
  p : ℕ
  /-- Positivity of the common processing time (`p > 0`). -/
  p_pos : 0 < p
  /-- Release time `r_j` of job `j`. -/
  release : Fin n → ℤ
  /-- Deadline `d_j` of job `j`. -/
  deadline : Fin n → ℤ

/-- An instance is deadline-ordered when `i ≤ j → d_i ≤ d_j`. -/
def Instance.IsDeadlineOrdered {n : ℕ} (inst : Instance n) : Prop :=
  Monotone inst.deadline

/-- Every job has a feasible window `r_j + p ≤ d_j`. -/
def Instance.IsFeasiblyBounded {n : ℕ} (inst : Instance n) : Prop :=
  ∀ j : Fin n, inst.release j + inst.p ≤ inst.deadline j

/-- Standing conventions from Section 2 of the paper: deadline-ordered, every job satisfies
`r_j + p ≤ d_j`, release times are nonnegative, and (when `n > 0`) `min_i r_i = 0`. -/
def Instance.StandingAssumptions {n : ℕ} (inst : Instance n) : Prop :=
  inst.IsDeadlineOrdered ∧ inst.IsFeasiblyBounded ∧
    (∀ j : Fin n, 0 ≤ inst.release j) ∧ (0 < n → ∃ j : Fin n, inst.release j = 0)

/-- Reindex an instance along a permutation `σ` of `Fin n`. -/
@[expose]
def Instance.reindex {n : ℕ} (inst : Instance n) (σ : Equiv.Perm (Fin n)) : Instance n where
  p := inst.p
  p_pos := inst.p_pos
  release := inst.release ∘ σ
  deadline := inst.deadline ∘ σ

/-- A partial schedule assigning an optional integer starting time to each job. -/
@[ext]
structure Schedule (n : ℕ) where
  /-- Starting time of job `j`, or `none` if `j` is not scheduled. -/
  start : Fin n → Option ℤ

/-- The empty schedule in which no job is executed. -/
@[expose]
def Schedule.empty {n : ℕ} : Schedule n :=
  ⟨fun _ ↦ none⟩

/-- Reindex a schedule along a permutation `σ` of `Fin n`. -/
@[expose]
def Schedule.reindex {n : ℕ} (S : Schedule n) (σ : Equiv.Perm (Fin n)) : Schedule n :=
  ⟨S.start ∘ σ⟩

/-- The finite set of jobs scheduled in `S`. -/
@[expose]
def Schedule.scheduled {n : ℕ} (S : Schedule n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (S.start j).isSome

/-- The throughput of a schedule: the number of completed jobs. -/
@[expose]
def Schedule.throughput {n : ℕ} (S : Schedule n) : ℕ :=
  S.scheduled.card

/-- A schedule is valid for `inst` if every scheduled job runs within `[r_j, d_j]` and
no two distinct scheduled jobs overlap. -/
def Schedule.IsValid {n : ℕ} (inst : Instance n) (S : Schedule n) : Prop :=
  (∀ j t, S.start j = some t → inst.release j ≤ t ∧ t + inst.p ≤ inst.deadline j) ∧
  (∀ i j ti tj, i ≠ j → S.start i = some ti → S.start j = some tj →
    ti + inst.p ≤ tj ∨ tj + inst.p ≤ ti)

/-- All scheduled jobs of `S` are executed inside the time interval `[a, b]`. -/
def Schedule.InInterval {n : ℕ} (inst : Instance n) (S : Schedule n) (a b : ℤ) : Prop :=
  ∀ j t, S.start j = some t → a ≤ t ∧ t + inst.p ≤ b

/-- Every scheduled job of `S` belongs to `A`. -/
def Schedule.UsesOnly {n : ℕ} (S : Schedule n) (A : Finset (Fin n)) : Prop :=
  S.scheduled ⊆ A

/-- A schedule is optimal for `inst` if it is valid and maximizes throughput among all
valid schedules. -/
def Schedule.IsOptimal {n : ℕ} (inst : Instance n) (S : Schedule n) : Prop :=
  S.IsValid inst ∧ ∀ S' : Schedule n, S'.IsValid inst → S'.throughput ≤ S.throughput

/-- The optimal throughput (maximum number of completed jobs) of an instance. -/
noncomputable def Instance.optThroughput {n : ℕ} (inst : Instance n) : ℕ := by
  classical
  exact Nat.findGreatest (fun k ↦ ∃ S : Schedule n, S.IsValid inst ∧ S.throughput = k) n

theorem isDeadlineOrdered_iff {n : ℕ} {inst : Instance n} :
    inst.IsDeadlineOrdered ↔ Monotone inst.deadline :=
  Iff.rfl

theorem isFeasiblyBounded_iff {n : ℕ} {inst : Instance n} :
    inst.IsFeasiblyBounded ↔ ∀ j : Fin n, inst.release j + inst.p ≤ inst.deadline j :=
  Iff.rfl

theorem standingAssumptions_iff {n : ℕ} {inst : Instance n} :
    inst.StandingAssumptions ↔
      inst.IsDeadlineOrdered ∧ inst.IsFeasiblyBounded ∧
        (∀ j : Fin n, 0 ≤ inst.release j) ∧ (0 < n → ∃ j : Fin n, inst.release j = 0) :=
  Iff.rfl

theorem isValid_iff {n : ℕ} {inst : Instance n} {S : Schedule n} :
    S.IsValid inst ↔
      (∀ j t, S.start j = some t → inst.release j ≤ t ∧ t + inst.p ≤ inst.deadline j) ∧
      (∀ i j ti tj, i ≠ j → S.start i = some ti → S.start j = some tj →
        ti + inst.p ≤ tj ∨ tj + inst.p ≤ ti) :=
  Iff.rfl

theorem inInterval_iff {n : ℕ} {inst : Instance n} {S : Schedule n} {a b : ℤ} :
    S.InInterval inst a b ↔ ∀ j t, S.start j = some t → a ≤ t ∧ t + inst.p ≤ b :=
  Iff.rfl

theorem usesOnly_iff {n : ℕ} {S : Schedule n} {A : Finset (Fin n)} :
    S.UsesOnly A ↔ S.scheduled ⊆ A :=
  Iff.rfl

theorem isOptimal_iff {n : ℕ} {inst : Instance n} {S : Schedule n} :
    S.IsOptimal inst ↔ S.IsValid inst ∧ ∀ S' : Schedule n, S'.IsValid inst →
      S'.throughput ≤ S.throughput :=
  Iff.rfl

theorem mem_scheduled_iff {n : ℕ} (S : Schedule n) (j : Fin n) :
    j ∈ S.scheduled ↔ (S.start j).isSome := by
  simp [Schedule.scheduled]

/-- Characterization of schedule throughput as the cardinality of its scheduled job set. -/
theorem throughput_eq_card {n : ℕ} (S : Schedule n) : S.throughput = S.scheduled.card := by
  rfl

/-- Processing time of a reindexed instance. -/
theorem Instance.reindex_p {n : ℕ} (inst : Instance n) (σ : Equiv.Perm (Fin n)) :
    (inst.reindex σ).p = inst.p := by
  rfl

/-- Release time of job `j` in a reindexed instance. -/
theorem Instance.reindex_release {n : ℕ} (inst : Instance n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (inst.reindex σ).release j = inst.release (σ j) := by
  rfl

/-- Deadline of job `j` in a reindexed instance. -/
theorem Instance.reindex_deadline {n : ℕ} (inst : Instance n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (inst.reindex σ).deadline j = inst.deadline (σ j) := by
  rfl

/-- Reindexing an instance by `σ` and then `σ.symm` recovers the original instance. -/
theorem Instance.reindex_reindex_symm {n : ℕ} (inst : Instance n) (σ : Equiv.Perm (Fin n)) :
    (inst.reindex σ).reindex σ.symm = inst := by
  ext <;> simp [Instance.reindex]

/-- Starting time of job `j` in a reindexed schedule. -/
theorem Schedule.reindex_start {n : ℕ} (S : Schedule n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (S.reindex σ).start j = S.start (σ j) := by
  rfl

theorem mem_scheduled_iff_exists {n : ℕ} (S : Schedule n) (j : Fin n) :
    j ∈ S.scheduled ↔ ∃ t, S.start j = some t := by
  simp [Schedule.scheduled, Option.isSome_iff_exists]

@[simp]
theorem scheduled_empty {n : ℕ} : (Schedule.empty (n := n)).scheduled = ∅ := by
  ext j
  simp [Schedule.scheduled, Schedule.empty]

@[simp]
theorem throughput_empty {n : ℕ} : (Schedule.empty (n := n)).throughput = 0 := by
  simp [Schedule.throughput]

theorem throughput_le {n : ℕ} (S : Schedule n) : S.throughput ≤ n := by
  simpa [Schedule.throughput] using Finset.card_le_univ S.scheduled

theorem isValid_empty {n : ℕ} (inst : Instance n) :
    (Schedule.empty (n := n)).IsValid inst := by
  refine ⟨?_, ?_⟩
  · intro j t h
    simp [Schedule.empty] at h
  · intro i j ti tj _ h
    simp [Schedule.empty] at h

theorem inInterval_empty {n : ℕ} (inst : Instance n) (a b : ℤ) :
    (Schedule.empty (n := n)).InInterval inst a b := by
  intro j t h
  simp [Schedule.empty] at h

theorem Schedule.IsValid.release_le {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {j : Fin n} {t : ℤ} (hj : S.start j = some t) :
    inst.release j ≤ t :=
  (hS.1 j t hj).1

theorem Schedule.IsValid.finish_le_deadline {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {j : Fin n} {t : ℤ} (hj : S.start j = some t) :
    t + inst.p ≤ inst.deadline j :=
  (hS.1 j t hj).2

theorem Schedule.IsValid.nonoverlap {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {i j : Fin n} {ti tj : ℤ} (hne : i ≠ j)
    (hi : S.start i = some ti) (hj : S.start j = some tj) :
    ti + inst.p ≤ tj ∨ tj + inst.p ≤ ti :=
  hS.2 i j ti tj hne hi hj

theorem Schedule.IsValid.start_ne {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {i j : Fin n} {ti tj : ℤ} (hne : i ≠ j)
    (hi : S.start i = some ti) (hj : S.start j = some tj) : ti ≠ tj := by
  have hp : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
  rcases hS.nonoverlap hne hi hj with h | h <;> omega

theorem Schedule.IsValid.eq_of_start_eq {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {i j : Fin n} {t : ℤ}
    (hi : S.start i = some t) (hj : S.start j = some t) : i = j := by
  by_contra hne
  exact hS.start_ne hne hi hj rfl

theorem Schedule.IsValid.lt_add_p_le {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {i j : Fin n} {ti tj : ℤ}
    (hi : S.start i = some ti) (hj : S.start j = some tj) (hlt : ti < tj) :
    ti + inst.p ≤ tj := by
  have hne : i ≠ j := by
    intro heq
    subst heq
    rw [hi] at hj
    cases hj
    omega
  have hp : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
  rcases hS.nonoverlap hne hi hj with h | h
  · exact h
  · omega

theorem exists_isValid_throughput_eq_optThroughput {n : ℕ} (inst : Instance n) :
    ∃ S : Schedule n, S.IsValid inst ∧ S.throughput = inst.optThroughput := by
  classical
  have h0 : ∃ S : Schedule n, S.IsValid inst ∧ S.throughput = 0 :=
    ⟨Schedule.empty, isValid_empty inst, throughput_empty⟩
  exact Nat.findGreatest_spec (P := fun k ↦ ∃ S : Schedule n, S.IsValid inst ∧ S.throughput = k)
    (Nat.zero_le n) h0

theorem throughput_le_optThroughput {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) : S.throughput ≤ inst.optThroughput := by
  classical
  exact Nat.le_findGreatest (P := fun k ↦ ∃ S : Schedule n, S.IsValid inst ∧ S.throughput = k)
    (throughput_le S) ⟨S, hS, rfl⟩

theorem isOptimal_iff_optThroughput {n : ℕ} {inst : Instance n} {S : Schedule n} :
    S.IsOptimal inst ↔ S.IsValid inst ∧ S.throughput = inst.optThroughput := by
  constructor
  · rintro ⟨hval, hmax⟩
    refine ⟨hval, le_antisymm (throughput_le_optThroughput hval) ?_⟩
    obtain ⟨S', hS'val, hS'card⟩ := exists_isValid_throughput_eq_optThroughput inst
    rw [← hS'card]
    exact hmax S' hS'val
  · rintro ⟨hval, hcard⟩
    refine ⟨hval, fun S' hS' ↦ ?_⟩
    rw [hcard]
    exact throughput_le_optThroughput hS'

theorem Schedule.IsValid.reindex {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) (σ : Equiv.Perm (Fin n)) :
    (S.reindex σ).IsValid (inst.reindex σ) := by
  refine ⟨?_, ?_⟩
  · intro j t hj
    exact hS.1 (σ j) t hj
  · intro i j ti tj hne hi hj
    exact hS.2 (σ i) (σ j) ti tj (fun h ↦ hne (σ.injective h)) hi hj

theorem Schedule.throughput_reindex {n : ℕ} (S : Schedule n) (σ : Equiv.Perm (Fin n)) :
    (S.reindex σ).throughput = S.throughput := by
  unfold Schedule.throughput Schedule.scheduled Schedule.reindex
  refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simpa using hj

theorem Instance.optThroughput_reindex {n : ℕ} (inst : Instance n) (σ : Equiv.Perm (Fin n)) :
    (inst.reindex σ).optThroughput = inst.optThroughput := by
  obtain ⟨S, hSval, hScard⟩ := exists_isValid_throughput_eq_optThroughput inst
  obtain ⟨T, hTval, hTcard⟩ := exists_isValid_throughput_eq_optThroughput (inst.reindex σ)
  apply le_antisymm
  · rw [← hTcard]
    have hT' : (T.reindex σ.symm).IsValid inst := by
      have h := hTval.reindex σ.symm
      convert h using 1
      ext <;> simp [Instance.reindex]
    simpa [Schedule.throughput_reindex] using throughput_le_optThroughput hT'
  · rw [← hScard]
    simpa [Schedule.throughput_reindex] using throughput_le_optThroughput (hSval.reindex σ)

/-- Auxiliary comparator ordering scheduled jobs by starting time (with index tie-break). -/
private def startLe {n : ℕ} (S : Schedule n) (i j : Fin n) : Bool :=
  let ti := (S.start i).getD 0
  let tj := (S.start j).getD 0
  decide (ti < tj ∨ (ti = tj ∧ i.val ≤ j.val))

private theorem startLe_total {n : ℕ} (S : Schedule n) (i j : Fin n) :
    startLe S i j = true ∨ startLe S j i = true := by
  simp only [startLe, decide_eq_true_eq]
  rcases lt_trichotomy ((S.start i).getD 0) ((S.start j).getD 0) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total i.val j.val with hij | hji
    · exact Or.inl (Or.inr ⟨h, hij⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
  · exact Or.inr (Or.inl h)

private theorem startLe_trans {n : ℕ} (S : Schedule n) {i j k : Fin n}
    (hij : startLe S i j = true) (hjk : startLe S j k = true) :
    startLe S i k = true := by
  simp only [startLe, decide_eq_true_eq] at hij hjk ⊢
  rcases hij with h1 | ⟨h1, h1'⟩ <;> rcases hjk with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩

/-- The ordered sequence of scheduled jobs of `S`, sorted by increasing starting time. -/
def Schedule.jobSequence {n : ℕ} (S : Schedule n) : List (Fin n) :=
  ((List.finRange n).filter fun j ↦ (S.start j).isSome).mergeSort (startLe S)

theorem mem_jobSequence_iff {n : ℕ} (S : Schedule n) (j : Fin n) :
    j ∈ S.jobSequence ↔ j ∈ S.scheduled := by
  have hperm := List.mergeSort_perm ((List.finRange n).filter fun j ↦ (S.start j).isSome)
    (startLe S)
  rw [Schedule.jobSequence, hperm.mem_iff]
  simp [Schedule.scheduled]

theorem jobSequence_nodup {n : ℕ} (S : Schedule n) : S.jobSequence.Nodup := by
  have hperm := List.mergeSort_perm ((List.finRange n).filter fun j ↦ (S.start j).isSome)
    (startLe S)
  exact hperm.nodup_iff.mpr ((List.nodup_finRange n).filter _)

theorem jobSequence_length {n : ℕ} (S : Schedule n) :
    S.jobSequence.length = S.throughput := by
  have hnodup := jobSequence_nodup S
  rw [Schedule.throughput, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp [mem_jobSequence_iff]

theorem jobSequence_pairwise_start_lt {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) :
    S.jobSequence.Pairwise
      (fun i j ↦ ∀ ti tj, S.start i = some ti → S.start j = some tj → ti < tj) := by
  have hpw := List.pairwise_mergeSort (le := startLe S)
    (l := (List.finRange n).filter fun j ↦ (S.start j).isSome)
    (fun a b c hab hbc ↦ startLe_trans S hab hbc)
    (fun a b ↦ Bool.or_eq_true_iff.mpr (startLe_total S a b))
  have hnd := jobSequence_nodup S
  have hne_pw : S.jobSequence.Pairwise (· ≠ ·) := hnd
  have hzip := List.Pairwise.and hpw hne_pw
  refine hzip.imp fun {i j} ⟨hle, hne⟩ ti tj hi hj ↦ ?_
  simp only [startLe, decide_eq_true_eq, hi, hj, Option.getD_some] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact hlt
  · exact absurd heq (hS.start_ne hne hi hj)

theorem jobSequence_pairwise_nonoverlap {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) :
    S.jobSequence.Pairwise
      (fun i j ↦ ∀ ti tj, S.start i = some ti → S.start j = some tj → ti + inst.p ≤ tj) :=
  (jobSequence_pairwise_start_lt hS).imp fun h ti tj hi hj ↦
    hS.lt_add_p_le hi hj (h ti tj hi hj)

/-- Uniqueness of `jobSequence`: any duplicate-free list containing the scheduled jobs in
strictly increasing start-time order equals `S.jobSequence`. -/
theorem jobSequence_eq_of_pairwise {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {L : List (Fin n)} (hnd : L.Nodup)
    (hmem : ∀ j, j ∈ L ↔ j ∈ S.scheduled)
    (hpw : L.Pairwise (fun i j ↦ ∀ ti tj, S.start i = some ti → S.start j = some tj → ti < tj)) :
    S.jobSequence = L := by
  have hperm : S.jobSequence.Perm L := by
    refine (List.perm_ext_iff_of_nodup (jobSequence_nodup S) hnd).mpr fun j ↦ ?_
    rw [mem_jobSequence_iff, hmem]
  have h1 : S.jobSequence.Pairwise (fun i j ↦ (S.start i).getD 0 < (S.start j).getD 0) := by
    have hmemS : ∀ j ∈ S.jobSequence, ∃ t, S.start j = some t := fun j hj ↦
      (mem_scheduled_iff_exists S j).mp ((mem_jobSequence_iff S j).mp hj)
    have hlt := jobSequence_pairwise_start_lt hS
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
    obtain ⟨ti, hi⟩ := hmemS S.jobSequence[a] (List.getElem_mem ha)
    obtain ⟨tj, hj⟩ := hmemS S.jobSequence[b] (List.getElem_mem hb)
    have h := List.pairwise_iff_getElem.mp hlt a b ha hb hab ti tj hi hj
    simpa [hi, hj] using h
  have h2 : L.Pairwise (fun i j ↦ (S.start i).getD 0 < (S.start j).getD 0) := by
    have hmemL : ∀ j ∈ L, ∃ t, S.start j = some t := fun j hj ↦
      (mem_scheduled_iff_exists S j).mp ((hmem j).mp hj)
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
    obtain ⟨ti, hi⟩ := hmemL L[a] (List.getElem_mem ha)
    obtain ⟨tj, hj⟩ := hmemL L[b] (List.getElem_mem hb)
    have h := List.pairwise_iff_getElem.mp hpw a b ha hb hab ti tj hi hj
    simpa [hi, hj] using h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h12 h21 ↦ absurd (lt_trans h12 h21) (lt_irrefl _))
    h1 h2 hperm

/-- Auxiliary left-shifting fold computing `(pairs, completionTime)` from a job sequence. -/
private def leftShiftAux {n : ℕ} (inst : Instance n) :
    Option ℤ → List (Fin n) → List (Fin n × ℤ) × Option ℤ
  | cur, [] => ([], cur)
  | none, j :: rest =>
      let t := inst.release j
      let res := leftShiftAux inst (some (t + inst.p)) rest
      ((j, t) :: res.1, res.2)
  | some c, j :: rest =>
      let t := max c (inst.release j)
      let res := leftShiftAux inst (some (t + inst.p)) rest
      ((j, t) :: res.1, res.2)

/-- The list of `(job, startTime)` pairs produced by left-shifting `seq`. -/
def Instance.leftShiftPairs {n : ℕ} (inst : Instance n) (seq : List (Fin n)) :
    List (Fin n × ℤ) :=
  (leftShiftAux inst none seq).1

/-- The makespan (latest completion time) of the left-shifted schedule of `seq`,
or `none` if `seq` is empty. -/
def Instance.leftShiftMakespan {n : ℕ} (inst : Instance n) (seq : List (Fin n)) : Option ℤ :=
  (leftShiftAux inst none seq).2

/-- The left-shifted schedule associated with a sequence `seq` of jobs. -/
def Instance.leftShiftSchedule {n : ℕ} (inst : Instance n) (seq : List (Fin n)) : Schedule n :=
  ⟨fun j ↦ (inst.leftShiftPairs seq).lookup j⟩

private theorem leftShiftAux_fst_map {n : ℕ} (inst : Instance n)
    (cur : Option ℤ) (seq : List (Fin n)) :
    (leftShiftAux inst cur seq).1.map Prod.fst = seq := by
  induction seq generalizing cur with
  | nil => rfl
  | cons j rest ih =>
    cases cur <;> simp [leftShiftAux, ih]

private theorem leftShiftAux_append {n : ℕ} (inst : Instance n)
    (cur : Option ℤ) (s₁ s₂ : List (Fin n)) :
    leftShiftAux inst cur (s₁ ++ s₂) =
      let r₁ := leftShiftAux inst cur s₁
      let r₂ := leftShiftAux inst r₁.2 s₂
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction s₁ generalizing cur with
  | nil => simp [leftShiftAux]
  | cons j rest ih =>
    cases cur <;> simp [leftShiftAux, ih]

/-- Appending job `m` to a sequence `seq` corresponds to the extension `S ⊕ m`
scheduled at `max C(S) r_m`. -/
theorem leftShiftMakespan_append_singleton {n : ℕ} (inst : Instance n)
    (seq : List (Fin n)) (m : Fin n) :
    inst.leftShiftMakespan (seq ++ [m]) =
      match inst.leftShiftMakespan seq with
      | none => some (inst.release m + inst.p)
      | some c => some (max c (inst.release m) + inst.p) := by
  unfold Instance.leftShiftMakespan
  rw [leftShiftAux_append]
  cases h : (leftShiftAux inst none seq).2 <;> simp [h, leftShiftAux]

private theorem leftShiftAux_congr {n : ℕ} {inst₁ inst₂ : Instance n}
    (hp : inst₁.p = inst₂.p) (cur : Option ℤ) (seq : List (Fin n))
    (hrel : ∀ j ∈ seq, inst₁.release j = inst₂.release j) :
    leftShiftAux inst₁ cur seq = leftShiftAux inst₂ cur seq := by
  induction seq generalizing cur with
  | nil => rfl
  | cons j rest ih =>
    have hj : inst₁.release j = inst₂.release j := hrel j List.mem_cons_self
    have hrest : ∀ k ∈ rest, inst₁.release k = inst₂.release k :=
      fun k hk ↦ hrel k (List.mem_cons_of_mem _ hk)
    cases cur with
    | none => simp only [leftShiftAux, hj, hp, ih _ hrest]
    | some c => simp only [leftShiftAux, hj, hp, ih _ hrest]

/-- Left-shifted schedules depend only on `p` and the release times of jobs in `seq`. -/
theorem leftShiftSchedule_congr {n : ℕ} {inst₁ inst₂ : Instance n}
    (hp : inst₁.p = inst₂.p) {seq : List (Fin n)}
    (hrel : ∀ j ∈ seq, inst₁.release j = inst₂.release j) :
    inst₁.leftShiftSchedule seq = inst₂.leftShiftSchedule seq := by
  ext j
  simp only [Instance.leftShiftSchedule, Instance.leftShiftPairs,
    leftShiftAux_congr hp none seq hrel]

@[simp]
theorem leftShiftSchedule_nil {n : ℕ} (inst : Instance n) :
    inst.leftShiftSchedule [] = Schedule.empty := by
  ext j
  simp [Instance.leftShiftSchedule, Instance.leftShiftPairs, leftShiftAux, Schedule.empty]

@[simp]
theorem jobSequence_empty {n : ℕ} : (Schedule.empty (n := n)).jobSequence = [] := by
  have h := jobSequence_length (Schedule.empty (n := n))
  rw [throughput_empty] at h
  exact List.eq_nil_of_length_eq_zero h

private theorem mem_of_lookup_eq_some' {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    simp only [List.lookup_cons] at h
    by_cases hka : k = a
    · subst hka
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [beq_false_of_ne hka] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_eq_some_of_mem {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} (hm : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => cases hm
  | cons q rest ih =>
    rcases q with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    simp only [List.lookup_cons]
    rcases hm with ⟨rfl, rfl⟩ | hm_rest
    · simp
    · have hne : k ≠ a := fun h ↦ by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨(k, v), hm_rest, rfl⟩)
      simp [beq_false_of_ne hne, ih hnd.2 hm_rest]

private theorem lookup_append_left {α β : Type*} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List (α × β)} (hnd : ((l₁ ++ l₂).map Prod.fst).Nodup) {k : α} :
    k ∈ l₁.map Prod.fst → (l₁ ++ l₂).lookup k = l₁.lookup k := by
  induction l₁ with
  | nil => intro h; cases h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro hk
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    simp only [List.cons_append, List.lookup_cons]
    by_cases hka : k = a
    · subst hka; simp
    · have hbeq : (k == a) = false := beq_false_of_ne hka
      simp only [hbeq]
      simp only [List.map_cons, List.mem_cons] at hk
      exact ih hnd.2 (hk.resolve_left hka)

private theorem lookup_eq_none_of_not_mem_fst {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (hk : k ∉ l.map Prod.fst) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hk
    have hbeq : (k == a) = false := beq_false_of_ne hk.1
    simp [List.lookup_cons, hbeq, ih hk.2]

private theorem leftShiftAux_nonneg_finish {n : ℕ} (inst : Instance n)
    (cur : Option ℤ) (seq : List (Fin n)) :
    (∀ c, (leftShiftAux inst cur seq).2 = some c →
      ∀ p ∈ (leftShiftAux inst cur seq).1, p.2 + (inst.p : ℤ) ≤ c) ∧
    (∀ c, cur = some c → ∀ p ∈ (leftShiftAux inst cur seq).1, c ≤ p.2) := by
  induction seq generalizing cur with
  | nil => simp [leftShiftAux]
  | cons j rest ih =>
    have hp : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    cases cur with
    | none =>
      set t := inst.release j
      obtain ⟨h1, h2⟩ := ih (some (t + inst.p))
      refine ⟨?_, fun _ h ↦ by cases h⟩
      intro c hc p hp_mem
      simp only [leftShiftAux, List.mem_cons] at hc hp_mem
      rcases hp_mem with rfl | hp_rest
      · match hrest : rest with
        | [] => simp only [leftShiftAux, Option.some.injEq] at hc; omega
        | k :: ks =>
          have hk_in : k ∈ (leftShiftAux inst (some (t + inst.p)) (k :: ks)).1.map Prod.fst := by
            rw [leftShiftAux_fst_map]; exact List.mem_cons_self
          obtain ⟨q, hq, _⟩ := List.mem_map.mp hk_in
          have hq1 := h2 (t + inst.p) rfl q hq
          have hq2 := h1 c hc q hq
          omega
      · exact h1 c hc p hp_rest
    | some c0 =>
      set t := max c0 (inst.release j)
      obtain ⟨h1, h2⟩ := ih (some (t + inst.p))
      refine ⟨?_, ?_⟩
      · intro c hc p hp_mem
        simp only [leftShiftAux, List.mem_cons] at hc hp_mem
        rcases hp_mem with rfl | hp_rest
        · match hrest : rest with
          | [] => simp only [leftShiftAux, Option.some.injEq] at hc; omega
          | k :: ks =>
            have hk_in : k ∈ (leftShiftAux inst (some (t + inst.p)) (k :: ks)).1.map Prod.fst := by
              rw [leftShiftAux_fst_map]; exact List.mem_cons_self
            obtain ⟨q, hq, _⟩ := List.mem_map.mp hk_in
            have hq1 := h2 (t + inst.p) rfl q hq
            have hq2 := h1 c hc q hq
            omega
        · exact h1 c hc p hp_rest
      · intro c hc p hp_mem
        cases hc
        simp only [leftShiftAux, List.mem_cons] at hp_mem
        rcases hp_mem with rfl | hp_rest
        · exact le_max_left _ _
        · have := h2 (t + inst.p) rfl p hp_rest
          have : c0 ≤ t := le_max_left _ _
          omega

/-- Removing the last job from a valid left-shifted sequence `s ++ [j]` preserves validity,
leaves start times on `s` unchanged, and strictly decreases the enclosing right endpoint. -/
theorem leftShiftSchedule_prefix_of_append {n : ℕ} {inst : Instance n}
    {s : List (Fin n)} {j : Fin n} {a b : ℤ}
    (hnd : (s ++ [j]).Nodup)
    (hval : (inst.leftShiftSchedule (s ++ [j])).IsValid inst)
    (hI : (inst.leftShiftSchedule (s ++ [j])).InInterval inst a b) :
    (inst.leftShiftSchedule s).IsValid inst ∧
    (∃ tj : ℤ, (inst.leftShiftSchedule (s ++ [j])).start j = some tj ∧
      (inst.leftShiftSchedule s).InInterval inst a tj ∧ tj + inst.p ≤ b) ∧
    (inst.leftShiftSchedule s).jobSequence = s := by
  have hpairs_app : inst.leftShiftPairs (s ++ [j]) =
      inst.leftShiftPairs s ++ (leftShiftAux inst (inst.leftShiftMakespan s) [j]).1 := by
    unfold Instance.leftShiftPairs Instance.leftShiftMakespan
    rw [leftShiftAux_append]
  have hfst_s : (inst.leftShiftPairs s).map Prod.fst = s := leftShiftAux_fst_map inst none s
  have hfst_app : (inst.leftShiftPairs (s ++ [j])).map Prod.fst = s ++ [j] :=
    leftShiftAux_fst_map inst none (s ++ [j])
  have hnd_app_pairs : ((inst.leftShiftPairs (s ++ [j])).map Prod.fst).Nodup := by
    rw [hfst_app]; exact hnd
  have hnd_s : s.Nodup := (List.nodup_append.mp hnd).1
  have hnd_s_pairs : ((inst.leftShiftPairs s).map Prod.fst).Nodup := by
    rw [hfst_s]; exact hnd_s
  have hj_not_s : j ∉ s := fun hj ↦ (List.nodup_append.mp hnd).2.2 j hj j List.mem_cons_self rfl
  have hstart_s : ∀ k, (inst.leftShiftSchedule s).start k =
      if k ∈ s then (inst.leftShiftSchedule (s ++ [j])).start k else none := by
    intro k
    split_ifs with hk
    · dsimp only [Instance.leftShiftSchedule]
      rw [hpairs_app, lookup_append_left]
      · rw [← hpairs_app]; exact hnd_app_pairs
      · rw [hfst_s]; exact hk
    · dsimp only [Instance.leftShiftSchedule]
      exact lookup_eq_none_of_not_mem_fst (by rw [hfst_s]; exact hk)
  have hval_s : (inst.leftShiftSchedule s).IsValid inst := by
    rw [isValid_iff]
    refine ⟨?_, ?_⟩
    · intro k tk hk
      rw [hstart_s] at hk
      split_ifs at hk with hks
      exact hval.1 k tk hk
    · intro u v tu tv hne hu hv
      rw [hstart_s] at hu hv
      split_ifs at hu with hus
      split_ifs at hv with hvs
      exact hval.2 u v tu tv hne hu hv
  have hj_pair : ∃ tj, (j, tj) ∈ inst.leftShiftPairs (s ++ [j]) ∧
      ∀ p ∈ inst.leftShiftPairs s, p.2 + (inst.p : ℤ) ≤ tj := by
    cases hm : inst.leftShiftMakespan s with
    | none =>
      refine ⟨inst.release j, ?_, ?_⟩
      · rw [hpairs_app, hm]; simp [leftShiftAux]
      · intro p hp_mem
        cases hs_eq : s with
        | nil => rw [hs_eq] at hp_mem; simp [Instance.leftShiftPairs, leftShiftAux] at hp_mem
        | cons k ks =>
          have hfin := (leftShiftAux_nonneg_finish inst none s).1
          -- `leftShiftMakespan s = none` implies `s = []`!
          have : ∀ cur l, cur = none → (leftShiftAux inst cur l).2 = none → l = [] := by
            intro cur l
            cases l with
            | nil => intro _ _; rfl
            | cons x xs =>
              intro hc hres
              subst hc
              have hne : ∀ c' l', (leftShiftAux inst (some c') l').2 ≠ none := by
                intro c' l'
                induction l' generalizing c' with
                | nil => simp [leftShiftAux]
                | cons y ys ihy => simp [leftShiftAux, ihy]
              exact absurd hres (hne _ xs)
          have hnil := this none s rfl hm
          rw [hnil] at hs_eq; cases hs_eq
    | some c =>
      refine ⟨max c (inst.release j), ?_, ?_⟩
      · rw [hpairs_app, hm]; simp [leftShiftAux]
      · intro p hp_mem
        have h1 := (leftShiftAux_nonneg_finish inst none s).1 c hm p hp_mem
        exact le_trans h1 (le_max_left _ _)
  obtain ⟨tj, hj_mem_p, hj_after⟩ := hj_pair
  have hj_start : (inst.leftShiftSchedule (s ++ [j])).start j = some tj :=
    lookup_eq_some_of_mem hnd_app_pairs hj_mem_p
  have hI_s : (inst.leftShiftSchedule s).InInterval inst a tj := by
    rw [inInterval_iff]
    intro k tk hk
    have hk_in : k ∈ s := by
      rw [hstart_s] at hk; split_ifs at hk with h; exact h
    have hk_app : (inst.leftShiftSchedule (s ++ [j])).start k = some tk := by
      rw [hstart_s] at hk; simp only [hk_in, ↓reduceIte] at hk; exact hk
    have ha_k : a ≤ tk := (inInterval_iff.mp hI k tk hk_app).1
    have hk_pair : (k, tk) ∈ inst.leftShiftPairs s := by
      dsimp only [Instance.leftShiftSchedule] at hk
      exact mem_of_lookup_eq_some' hk
    exact ⟨ha_k, hj_after (k, tk) hk_pair⟩
  have hj_b : tj + (inst.p : ℤ) ≤ b := (inInterval_iff.mp hI j tj hj_start).2
  have hseq_s : (inst.leftShiftSchedule s).jobSequence = s := by
    refine jobSequence_eq_of_pairwise hval_s hnd_s ?_ ?_
    · intro k
      rw [mem_scheduled_iff_exists, hstart_s]
      constructor
      · intro hk
        simp only [hk, ↓reduceIte]
        have hk_p : k ∈ (inst.leftShiftPairs (s ++ [j])).map Prod.fst := by
          rw [hfst_app]; exact List.mem_append_left _ hk
        obtain ⟨⟨k', tk⟩, hp', hkk'⟩ := List.mem_map.mp hk_p
        dsimp at hkk'; subst hkk'
        exact ⟨tk, lookup_eq_some_of_mem hnd_app_pairs hp'⟩
      · rintro ⟨t, ht⟩
        split_ifs at ht with hk
        exact hk
    · have hpw_p : (inst.leftShiftPairs s).Pairwise (fun u v ↦ u.2 + (inst.p : ℤ) ≤ v.2) := by
        have hgen : ∀ cur l, (leftShiftAux inst cur l).1.Pairwise
            (fun u v ↦ u.2 + (inst.p : ℤ) ≤ v.2) := by
          intro cur l
          induction l generalizing cur with
          | nil => simp [leftShiftAux]
          | cons x xs ihx =>
            cases cur with
            | none =>
              simp only [leftShiftAux, List.pairwise_cons]
              exact ⟨fun p hp ↦ (leftShiftAux_nonneg_finish inst _ xs).2 _ rfl p hp, ihx _⟩
            | some c =>
              simp only [leftShiftAux, List.pairwise_cons]
              exact ⟨fun p hp ↦ (leftShiftAux_nonneg_finish inst _ xs).2 _ rfl p hp, ihx _⟩
        exact hgen none s
      have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
      refine List.pairwise_iff_getElem.mpr fun a b ha hb hab tu tv hu hv ↦ ?_
      have ha' : a < (inst.leftShiftPairs s).length := by
        rw [← List.length_map Prod.fst, hfst_s]; exact ha
      have hb' : b < (inst.leftShiftPairs s).length := by
        rw [← List.length_map Prod.fst, hfst_s]; exact hb
      have hpa := List.getElem_mem ha'
      have hpb := List.getElem_mem hb'
      have hfa : (inst.leftShiftPairs s)[a].1 = s[a] := by
        have : ((inst.leftShiftPairs s).map Prod.fst)[a]'(by simpa) = s[a] := by simp [hfst_s]
        simpa using this
      have hfb : (inst.leftShiftPairs s)[b].1 = s[b] := by
        have : ((inst.leftShiftPairs s).map Prod.fst)[b]'(by simpa) = s[b] := by simp [hfst_s]
        simpa using this
      have hlu : (inst.leftShiftSchedule s).start s[a] = some (inst.leftShiftPairs s)[a].2 := by
        rw [← hfa]; exact lookup_eq_some_of_mem hnd_s_pairs hpa
      have hlv : (inst.leftShiftSchedule s).start s[b] = some (inst.leftShiftPairs s)[b].2 := by
        rw [← hfb]; exact lookup_eq_some_of_mem hnd_s_pairs hpb
      rw [hu] at hlu; cases hlu
      rw [hv] at hlv; cases hlv
      have := List.pairwise_iff_getElem.mp hpw_p a b ha' hb' hab
      omega
  exact ⟨hval_s, ⟨tj, hj_start, hI_s, hj_b⟩, hseq_s⟩

/-- Condition `(c1)` of Section 2: `S` is left-shifted, meaning every scheduled job starts
either at its release time or at the completion time of another scheduled job. -/
def Schedule.IsLeftShifted {n : ℕ} (inst : Instance n) (S : Schedule n) : Prop :=
  ∀ j t, S.start j = some t →
    t = inst.release j ∨ ∃ i ti, S.start i = some ti ∧ ti + inst.p = t

/-- Condition `(c2)` of Section 2: `S` is earliest-deadline, meaning if `i` is scheduled
before `j` in `S`, then either `i` starts before `r_j` or `i < j`. -/
def Schedule.IsEarliestDeadline {n : ℕ} (inst : Instance n) (S : Schedule n) : Prop :=
  ∀ i j ti tj, S.start i = some ti → S.start j = some tj → ti < tj →
    ti < inst.release j ∨ i < j

/-- A schedule is canonical if it is both left-shifted `(c1)` and earliest-deadline `(c2)`. -/
def Schedule.IsCanonical {n : ℕ} (inst : Instance n) (S : Schedule n) : Prop :=
  S.IsLeftShifted inst ∧ S.IsEarliestDeadline inst

theorem isLeftShifted_iff {n : ℕ} {inst : Instance n} {S : Schedule n} :
    S.IsLeftShifted inst ↔
      ∀ j t, S.start j = some t →
        t = inst.release j ∨ ∃ i ti, S.start i = some ti ∧ ti + inst.p = t :=
  Iff.rfl

theorem isEarliestDeadline_iff {n : ℕ} {inst : Instance n} {S : Schedule n} :
    S.IsEarliestDeadline inst ↔
      ∀ i j ti tj, S.start i = some ti → S.start j = some tj → ti < tj →
        ti < inst.release j ∨ i < j :=
  Iff.rfl

theorem isCanonical_iff {n : ℕ} {inst : Instance n} {S : Schedule n} :
    S.IsCanonical inst ↔ S.IsLeftShifted inst ∧ S.IsEarliestDeadline inst :=
  Iff.rfl

/-- Swap the start times of two jobs `a` and `b` in a schedule. -/
private def swapJobs {n : ℕ} (S : Schedule n) (a b : Fin n) : Schedule n :=
  ⟨fun k ↦ if k = a then S.start b else if k = b then S.start a else S.start k⟩

private theorem swapJobs_scheduled {n : ℕ} (S : Schedule n) {a b : Fin n}
    (ha : a ∈ S.scheduled) (hb : b ∈ S.scheduled) :
    (swapJobs S a b).scheduled = S.scheduled := by
  have ha' : (S.start a).isSome = true := (mem_scheduled_iff S a).mp ha
  have hb' : (S.start b).isSome = true := (mem_scheduled_iff S b).mp hb
  ext k
  simp only [mem_scheduled_iff, swapJobs]
  split_ifs with h1 h2
  · subst h1; simp [ha', hb']
  · subst h2; simp [ha', hb']
  · rfl

private theorem swapJobs_inInterval {n : ℕ} {inst : Instance n} {S : Schedule n} {a b : ℤ}
    (hI : S.InInterval inst a b) (i j : Fin n) :
    (swapJobs S i j).InInterval inst a b := by
  intro k t hk
  simp only [swapJobs] at hk
  split_ifs at hk
  · exact hI j t hk
  · exact hI i t hk
  · exact hI k t hk

private theorem swapJobs_isValid {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hmono : inst.IsDeadlineOrdered) (hS : S.IsValid inst)
    {i j : Fin n} {ti tj : ℤ}
    (hi : S.start i = some ti) (hj : S.start j = some tj)
    (hlt : ti < tj) (hrj : inst.release j ≤ ti) (hji : j < i) :
    (swapJobs S i j).IsValid inst := by
  have hij_ne : i ≠ j := ne_of_gt hji
  have hdd : inst.deadline j ≤ inst.deadline i := hmono (le_of_lt hji)
  have hri : inst.release i ≤ ti := hS.release_le hi
  have hdj : tj + inst.p ≤ inst.deadline j := hS.finish_le_deadline hj
  refine ⟨?_, ?_⟩
  · intro k tk hk
    simp only [swapJobs] at hk
    split_ifs at hk with hki hkj
    · subst hki
      rw [hj] at hk
      cases hk
      exact ⟨by omega, by omega⟩
    · subst hkj
      rw [hi] at hk
      cases hk
      exact ⟨hrj, by omega⟩
    · exact hS.1 k tk hk
  · intro u v tu tv huv hu hv
    simp only [swapJobs] at hu hv
    have mapFn : ∀ k tk, (if k = i then S.start j else if k = j then S.start i else S.start k) =
        some tk → S.start (Equiv.swap i j k) = some tk := by
      intro k tk hk
      by_cases hki : k = i
      · subst hki; simpa using hk
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using hk
        · simpa [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
    exact hS.2 _ _ tu tv (fun heq ↦ huv ((Equiv.swap i j).injective heq))
      (mapFn u tu hu) (mapFn v tv hv)

/-- Potential measuring deadline inversions relative to an upper bound `b`. -/
private def invPotential {n : ℕ} (S : Schedule n) (b : ℤ) : ℕ :=
  ∑ k ∈ S.scheduled, k.val * (b - (S.start k).getD b).toNat

private theorem invPotential_swap_lt {n : ℕ} {S : Schedule n} {b : ℤ}
    {i j : Fin n} {ti tj : ℤ}
    (hi : S.start i = some ti) (hj : S.start j = some tj)
    (hlt : ti < tj) (hjb : tj ≤ b) (hji : j < i) :
    invPotential (swapJobs S i j) b < invPotential S b := by
  have hi_mem : i ∈ S.scheduled := (mem_scheduled_iff_exists S i).mpr ⟨ti, hi⟩
  have hj_mem : j ∈ S.scheduled := (mem_scheduled_iff_exists S j).mpr ⟨tj, hj⟩
  have hij_ne : i ≠ j := ne_of_gt hji
  unfold invPotential
  rw [swapJobs_scheduled S hi_mem hj_mem]
  have hsub : {i, j} ⊆ S.scheduled := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
  have hrest :
      ∑ k ∈ S.scheduled \ {i, j}, k.val * (b - ((swapJobs S i j).start k).getD b).toNat =
      ∑ k ∈ S.scheduled \ {i, j}, k.val * (b - (S.start k).getD b).toNat := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ i ∧ k ≠ j := by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hk.2
    simp [swapJobs, hk_ne.1, hk_ne.2]
  rw [hrest]
  refine Nat.add_lt_add_left ?_ _
  rw [Finset.sum_pair hij_ne, Finset.sum_pair hij_ne]
  simp only [swapJobs, ↓reduceIte, hij_ne.symm, hi, hj, Option.getD_some]
  set x : ℕ := (b - ti).toNat
  set y : ℕ := (b - tj).toNat
  have hyx : y < x := by omega
  have hji_nat : j.val < i.val := hji
  nlinarith

/-- Any valid schedule in `[a, b]` of a deadline-ordered instance can be converted into a valid
earliest-deadline `(c2)` schedule in `[a, b]` with the exact same scheduled job set. -/
theorem exists_earliestDeadline_of_isValid {n : ℕ} {inst : Instance n}
    (hmono : inst.IsDeadlineOrdered) {S : Schedule n} {a b : ℤ}
    (hS : S.IsValid inst) (hI : S.InInterval inst a b) :
    ∃ S' : Schedule n, S'.IsValid inst ∧ S'.InInterval inst a b ∧
      S'.scheduled = S.scheduled ∧ S'.IsEarliestDeadline inst := by
  suffices h : ∀ m : ℕ, ∀ T : Schedule n,
      T.IsValid inst → T.InInterval inst a b → invPotential T b = m →
      ∃ S' : Schedule n, S'.IsValid inst ∧ S'.InInterval inst a b ∧
        S'.scheduled = T.scheduled ∧ S'.IsEarliestDeadline inst from
    h (invPotential S b) S hS hI rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hT hTI hm
    by_cases hed : T.IsEarliestDeadline inst
    · exact ⟨T, hT, hTI, rfl, hed⟩
    · unfold Schedule.IsEarliestDeadline at hed
      push Not at hed
      obtain ⟨i, j, ti, tj, hi, hj, hlt, hrj, hij_le⟩ := hed
      have hne : i ≠ j := by
        intro heq
        subst heq
        rw [hi] at hj
        cases hj
        omega
      have hji : j < i := lt_of_le_of_ne hij_le hne.symm
      have hp : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
      have hjb : tj ≤ b := by
        have := (hTI j tj hj).2
        omega
      have hval' : (swapJobs T i j).IsValid inst :=
        swapJobs_isValid hmono hT hi hj hlt hrj hji
      have hI' : (swapJobs T i j).InInterval inst a b :=
        swapJobs_inInterval hTI i j
      have hpot : invPotential (swapJobs T i j) b < m := by
        rw [← hm]
        exact invPotential_swap_lt hi hj hlt hjb hji
      obtain ⟨S', hS'val, hS'I, hS'sched, hS'ed⟩ := ih _ hpot (swapJobs T i j) hval' hI' rfl
      have hi_mem : i ∈ T.scheduled := (mem_scheduled_iff_exists T i).mpr ⟨ti, hi⟩
      have hj_mem : j ∈ T.scheduled := (mem_scheduled_iff_exists T j).mpr ⟨tj, hj⟩
      rw [swapJobs_scheduled T hi_mem hj_mem] at hS'sched
      exact ⟨S', hS'val, hS'I, hS'sched, hS'ed⟩

/-- Core invariant of `leftShiftAux` when applied to a valid ordered sequence of jobs. -/
private theorem leftShiftAux_spec {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) (cur : Option ℤ) (seq : List (Fin n))
    (hnd : seq.Nodup)
    (hmem : ∀ j ∈ seq, j ∈ S.scheduled)
    (hpw : seq.Pairwise
      (fun i j ↦ ∀ ti tj, S.start i = some ti → S.start j = some tj → ti + inst.p ≤ tj))
    (hcur : ∀ c, cur = some c → ∀ j ∈ seq, ∀ tj, S.start j = some tj → c ≤ tj) :
    let res := leftShiftAux inst cur seq
    (∀ j t, (j, t) ∈ res.1 →
      inst.release j ≤ t ∧
      (∀ tj, S.start j = some tj → t ≤ tj) ∧
      (t = inst.release j ∨ (∃ c, cur = some c ∧ t = c) ∨
        ∃ i ti, (i, ti) ∈ res.1 ∧ ti + inst.p = t)) ∧
    res.1.Pairwise (fun a b ↦ a.2 + (inst.p : ℤ) ≤ b.2) ∧
    (∀ c, res.2 = some c → ∀ p ∈ res.1, p.2 + (inst.p : ℤ) ≤ c) ∧
    (∀ c, cur = some c → ∀ p ∈ res.1, c ≤ p.2) := by
  induction seq generalizing cur with
  | nil =>
    simp [leftShiftAux]
  | cons j rest ih =>
    have hj_mem : j ∈ S.scheduled := hmem j (List.mem_cons_self)
    obtain ⟨tj, htj⟩ := (mem_scheduled_iff_exists S j).mp hj_mem
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hmem_rest : ∀ k ∈ rest, k ∈ S.scheduled := fun k hk ↦ hmem k (List.mem_cons_of_mem _ hk)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hpw_rest := hpw_cons.2
    have hrel_j : inst.release j ≤ tj := hS.release_le htj
    have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    cases cur with
    | none =>
      set t : ℤ := inst.release j
      have ht_le : t ≤ tj := hrel_j
      have hcur_rest : ∀ c, some (t + inst.p) = some c → ∀ k ∈ rest, ∀ tk,
          S.start k = some tk → c ≤ tk := by
        intro c hc k hk tk htk
        cases hc
        have := hpw_cons.1 k hk tj tk htj htk
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (some (t + inst.p)) hnd_rest hmem_rest hpw_rest hcur_rest
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k tk hk
        simp only [leftShiftAux, List.mem_cons, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩ | hk_rest
        · refine ⟨le_rfl, fun tj' htj' ↦ ?_, Or.inl rfl⟩
          rw [htj] at htj'; cases htj'; exact ht_le
        · obtain ⟨hrel_k, hle_k, hleft_k⟩ := h1 k tk hk_rest
          refine ⟨hrel_k, hle_k, ?_⟩
          rcases hleft_k with h | ⟨c, hc, rfl⟩ | ⟨i, ti, hi, hit⟩
          · exact Or.inl h
          · cases hc
            exact Or.inr (Or.inr ⟨j, t, List.mem_cons_self, rfl⟩)
          · exact Or.inr (Or.inr ⟨i, ti, List.mem_cons_of_mem _ hi, hit⟩)
      · simp only [leftShiftAux, List.pairwise_cons]
        exact ⟨fun p hp ↦ h4 (t + inst.p) rfl p hp, h2⟩
      · intro c hc p hp
        simp only [leftShiftAux, List.mem_cons] at hc hp
        rcases hp with rfl | hp_rest
        · match hrest_eq : rest with
          | [] =>
            simp only [leftShiftAux, Option.some.injEq] at hc
            omega
          | k :: ks =>
            have hk_in : k ∈ (leftShiftAux inst (some (t + inst.p)) (k :: ks)).1.map Prod.fst := by
              rw [leftShiftAux_fst_map]
              exact List.mem_cons_self
            obtain ⟨q, hq_mem, _⟩ := List.mem_map.mp hk_in
            have hq1 : t + inst.p ≤ q.2 := h4 (t + inst.p) rfl q hq_mem
            have hq2 : q.2 + inst.p ≤ c := h3 c hc q hq_mem
            omega
        · exact h3 c hc p hp_rest
      · intro c hc; cases hc
    | some c0 =>
      set t : ℤ := max c0 (inst.release j)
      have hc0_le : c0 ≤ tj := hcur c0 rfl j List.mem_cons_self tj htj
      have ht_le : t ≤ tj := max_le hc0_le hrel_j
      have hcur_rest : ∀ c, some (t + inst.p) = some c → ∀ k ∈ rest, ∀ tk,
          S.start k = some tk → c ≤ tk := by
        intro c hc k hk tk htk
        cases hc
        have := hpw_cons.1 k hk tj tk htj htk
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (some (t + inst.p)) hnd_rest hmem_rest hpw_rest hcur_rest
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k tk hk
        simp only [leftShiftAux, List.mem_cons, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩ | hk_rest
        · refine ⟨le_max_right _ _, fun tj' htj' ↦ ?_, ?_⟩
          · rw [htj] at htj'; cases htj'; exact ht_le
          · rcases max_choice c0 (inst.release k) with hm | hm
            · exact Or.inr (Or.inl ⟨c0, rfl, hm⟩)
            · exact Or.inl hm
        · obtain ⟨hrel_k, hle_k, hleft_k⟩ := h1 k tk hk_rest
          refine ⟨hrel_k, hle_k, ?_⟩
          rcases hleft_k with h | ⟨c, hc, rfl⟩ | ⟨i, ti, hi, hit⟩
          · exact Or.inl h
          · cases hc
            exact Or.inr (Or.inr ⟨j, t, List.mem_cons_self, rfl⟩)
          · exact Or.inr (Or.inr ⟨i, ti, List.mem_cons_of_mem _ hi, hit⟩)
      · simp only [leftShiftAux, List.pairwise_cons]
        exact ⟨fun p hp ↦ h4 (t + inst.p) rfl p hp, h2⟩
      · intro c hc p hp
        simp only [leftShiftAux, List.mem_cons] at hc hp
        rcases hp with rfl | hp_rest
        · match hrest_eq : rest with
          | [] =>
            simp only [leftShiftAux, Option.some.injEq] at hc
            omega
          | k :: ks =>
            have hk_in : k ∈ (leftShiftAux inst (some (t + inst.p)) (k :: ks)).1.map Prod.fst := by
              rw [leftShiftAux_fst_map]
              exact List.mem_cons_self
            obtain ⟨q, hq_mem, _⟩ := List.mem_map.mp hk_in
            have hq1 : t + inst.p ≤ q.2 := h4 (t + inst.p) rfl q hq_mem
            have hq2 : q.2 + inst.p ≤ c := h3 c hc q hq_mem
            omega
        · exact h3 c hc p hp_rest
      · intro c hc p hp
        cases hc
        simp only [leftShiftAux, List.mem_cons] at hp
        rcases hp with rfl | hp_rest
        · exact le_max_left _ _
        · have := h4 (t + inst.p) rfl p hp_rest
          have : c0 ≤ t := le_max_left _ _
          omega

private theorem lookup_eq_some_iff_mem {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup) {k : α} {v : β} :
    l.lookup k = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup_cons, List.mem_cons, Prod.mk.injEq]
    by_cases hka : k = a
    · subst hka
      simp only [beq_self_eq_true, Option.some.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (rfl | hmem)
        · rfl
        · exact absurd (List.mem_map.mpr ⟨(k, v), hmem, rfl⟩) hnd.1
    · have hbeq : (k == a) = false := beq_false_of_ne hka
      simp only [hbeq, hka, false_and, false_or]
      exact ih hnd.2

/-- Left-shifting a valid earliest-deadline `(c2)` schedule yields a canonical `(c1)+(c2)`
schedule with the same scheduled job set and pointwise no-later starting times. -/
theorem leftShiftSchedule_isCanonical {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) (hed : S.IsEarliestDeadline inst) :
    let S' := inst.leftShiftSchedule S.jobSequence
    S'.IsValid inst ∧ S'.IsCanonical inst ∧ S'.scheduled = S.scheduled ∧
      ∀ j t t', S.start j = some t → S'.start j = some t' → t' ≤ t := by
  have hnd : S.jobSequence.Nodup := jobSequence_nodup S
  have hmem : ∀ j ∈ S.jobSequence, j ∈ S.scheduled := fun j hj ↦ (mem_jobSequence_iff S j).mp hj
  have hpw := jobSequence_pairwise_nonoverlap hS
  obtain ⟨h1, h2, _, _⟩ :=
    leftShiftAux_spec hS none S.jobSequence hnd hmem hpw (fun _ h ↦ by cases h)
  change (inst.leftShiftPairs S.jobSequence).Pairwise
    (fun a b ↦ a.2 + (inst.p : ℤ) ≤ b.2) at h2
  have hmap : (inst.leftShiftPairs S.jobSequence).map Prod.fst = S.jobSequence :=
    leftShiftAux_fst_map inst none S.jobSequence
  have hnd_pairs : ((inst.leftShiftPairs S.jobSequence).map Prod.fst).Nodup := by
    rw [hmap]; exact hnd
  have hstart_iff : ∀ j t, (inst.leftShiftSchedule S.jobSequence).start j = some t ↔
      (j, t) ∈ inst.leftShiftPairs S.jobSequence := fun j t ↦
    lookup_eq_some_iff_mem hnd_pairs
  have hle_orig : ∀ j t t', S.start j = some t →
      (inst.leftShiftSchedule S.jobSequence).start j = some t' → t' ≤ t := by
    intro j t t' hj hj'
    exact (h1 j t' ((hstart_iff j t').mp hj')).2.1 t hj
  have hsched : (inst.leftShiftSchedule S.jobSequence).scheduled = S.scheduled := by
    ext j
    rw [mem_scheduled_iff_exists]
    constructor
    · rintro ⟨t, ht⟩
      have hpair : (j, t) ∈ inst.leftShiftPairs S.jobSequence := (hstart_iff j t).mp ht
      have hj_seq : j ∈ S.jobSequence := by
        rw [← hmap]
        exact List.mem_map.mpr ⟨(j, t), hpair, rfl⟩
      exact hmem j hj_seq
    · intro hj
      have hj_seq : j ∈ S.jobSequence := (mem_jobSequence_iff S j).mpr hj
      rw [← hmap] at hj_seq
      obtain ⟨⟨k, t⟩, hpair, hkj⟩ := List.mem_map.mp hj_seq
      dsimp at hkj
      subst hkj
      exact ⟨t, (hstart_iff k t).mpr hpair⟩
  have hval : (inst.leftShiftSchedule S.jobSequence).IsValid inst := by
    refine ⟨?_, ?_⟩
    · intro j t hj
      have hpair := (hstart_iff j t).mp hj
      have hj_S : j ∈ S.scheduled := by
        rw [← hsched]; exact (mem_scheduled_iff_exists _ j).mpr ⟨t, hj⟩
      obtain ⟨tj, htj⟩ := (mem_scheduled_iff_exists S j).mp hj_S
      have hrel := (h1 j t hpair).1
      have hle := (h1 j t hpair).2.1 tj htj
      have hd := hS.finish_le_deadline htj
      exact ⟨hrel, by omega⟩
    · intro i j ti tj hne hi hj
      have hi_p := (hstart_iff i ti).mp hi
      have hj_p := (hstart_iff j tj).mp hj
      obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hi_p
      obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hj_p
      rcases lt_trichotomy a b with hab | rfl | hba
      · left
        have := List.pairwise_iff_getElem.mp h2 a b ha hb hab
        rw [ha_eq, hb_eq] at this
        exact this
      · rw [ha_eq] at hb_eq
        exact absurd (Prod.mk.inj hb_eq).1 hne
      · right
        have := List.pairwise_iff_getElem.mp h2 b a hb ha hba
        rw [ha_eq, hb_eq] at this
        exact this
  have hleft : (inst.leftShiftSchedule S.jobSequence).IsLeftShifted inst := by
    intro j t hj
    have hpair := (hstart_iff j t).mp hj
    rcases (h1 j t hpair).2.2 with h | ⟨_, hc, _⟩ | ⟨i, ti, hi_p, hit⟩
    · exact Or.inl h
    · cases hc
    · exact Or.inr ⟨i, ti, (hstart_iff i ti).mpr hi_p, hit⟩
  have hed' : (inst.leftShiftSchedule S.jobSequence).IsEarliestDeadline inst := by
    intro i j ti' tj' hi' hj' hlt'
    have hi_p := (hstart_iff i ti').mp hi'
    have hj_p := (hstart_iff j tj').mp hj'
    obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hi_p
    obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hj_p
    have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    have hab : a < b := by
      rcases lt_trichotomy a b with h | rfl | h
      · exact h
      · rw [ha_eq] at hb_eq
        have := (Prod.mk.inj hb_eq).2
        omega
      · have := List.pairwise_iff_getElem.mp h2 b a hb ha h
        rw [ha_eq, hb_eq] at this
        omega
    have ha_seq : a < S.jobSequence.length := by
      rw [← hmap, List.length_map]; exact ha
    have hb_seq : b < S.jobSequence.length := by
      rw [← hmap, List.length_map]; exact hb
    have hia : S.jobSequence[a]'ha_seq = i := by
      have : ((inst.leftShiftPairs S.jobSequence).map Prod.fst)[a]'(by simpa) = i := by
        simp [ha_eq]
      simpa [hmap] using this
    have hjb : S.jobSequence[b]'hb_seq = j := by
      have : ((inst.leftShiftPairs S.jobSequence).map Prod.fst)[b]'(by simpa) = j := by
        simp [hb_eq]
      simpa [hmap] using this
    have hi_S : i ∈ S.scheduled := by
      rw [← hsched]; exact (mem_scheduled_iff_exists _ i).mpr ⟨ti', hi'⟩
    have hj_S : j ∈ S.scheduled := by
      rw [← hsched]; exact (mem_scheduled_iff_exists _ j).mpr ⟨tj', hj'⟩
    obtain ⟨ti, hti⟩ := (mem_scheduled_iff_exists S i).mp hi_S
    obtain ⟨tj, htj⟩ := (mem_scheduled_iff_exists S j).mp hj_S
    have hlt_orig : ti < tj := by
      have hpw_lt := List.pairwise_iff_getElem.mp (jobSequence_pairwise_start_lt hS)
        a b ha_seq hb_seq hab
      rw [hia, hjb] at hpw_lt
      exact hpw_lt ti tj hti htj
    rcases hed i j ti tj hti htj hlt_orig with hrel | hij
    · have hle_i : ti' ≤ ti := hle_orig i ti ti' hti hi'
      exact Or.inl (lt_of_le_of_lt hle_i hrel)
    · exact Or.inr hij
  exact ⟨hval, ⟨hleft, hed'⟩, hsched, hle_orig⟩

/-- Left-shifting any valid schedule `S` yields a valid left-shifted schedule with the exact same
scheduled job set and job sequence. -/
theorem leftShiftSchedule_of_isValid {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) :
    let S' := inst.leftShiftSchedule S.jobSequence
    S'.IsValid inst ∧ S'.scheduled = S.scheduled ∧ S'.jobSequence = S.jobSequence := by
  have hnd : S.jobSequence.Nodup := jobSequence_nodup S
  have hmem : ∀ j ∈ S.jobSequence, j ∈ S.scheduled := fun j hj ↦ (mem_jobSequence_iff S j).mp hj
  have hpw := jobSequence_pairwise_nonoverlap hS
  obtain ⟨h1, h2, _, _⟩ :=
    leftShiftAux_spec hS none S.jobSequence hnd hmem hpw (fun _ h ↦ by cases h)
  change (inst.leftShiftPairs S.jobSequence).Pairwise
    (fun a b ↦ a.2 + (inst.p : ℤ) ≤ b.2) at h2
  have hmap : (inst.leftShiftPairs S.jobSequence).map Prod.fst = S.jobSequence :=
    leftShiftAux_fst_map inst none S.jobSequence
  have hnd_pairs : ((inst.leftShiftPairs S.jobSequence).map Prod.fst).Nodup := by
    rw [hmap]; exact hnd
  have hstart_iff : ∀ j t, (inst.leftShiftSchedule S.jobSequence).start j = some t ↔
      (j, t) ∈ inst.leftShiftPairs S.jobSequence := fun j t ↦
    lookup_eq_some_iff_mem hnd_pairs
  have hsched : (inst.leftShiftSchedule S.jobSequence).scheduled = S.scheduled := by
    ext j
    rw [mem_scheduled_iff_exists]
    constructor
    · rintro ⟨t, ht⟩
      have hpair := (hstart_iff j t).mp ht
      exact hmem j (by rw [← hmap]; exact List.mem_map.mpr ⟨(j, t), hpair, rfl⟩)
    · intro hj
      have hj_seq := (mem_jobSequence_iff S j).mpr hj
      rw [← hmap] at hj_seq
      obtain ⟨⟨k, t⟩, hpair, hkj⟩ := List.mem_map.mp hj_seq
      dsimp at hkj; subst hkj
      exact ⟨t, (hstart_iff k t).mpr hpair⟩
  have hval : (inst.leftShiftSchedule S.jobSequence).IsValid inst := by
    refine ⟨?_, ?_⟩
    · intro j t hj
      have hpair := (hstart_iff j t).mp hj
      have hj_S : j ∈ S.scheduled := by
        rw [← hsched]; exact (mem_scheduled_iff_exists _ j).mpr ⟨t, hj⟩
      obtain ⟨tj, htj⟩ := (mem_scheduled_iff_exists S j).mp hj_S
      have hrel := (h1 j t hpair).1
      have hle := (h1 j t hpair).2.1 tj htj
      have hd := hS.finish_le_deadline htj
      exact ⟨hrel, by omega⟩
    · intro i j ti tj hne hi hj
      have hi_p := (hstart_iff i ti).mp hi
      have hj_p := (hstart_iff j tj).mp hj
      obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hi_p
      obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hj_p
      rcases lt_trichotomy a b with hab | rfl | hba
      · left
        have := List.pairwise_iff_getElem.mp h2 a b ha hb hab
        rw [ha_eq, hb_eq] at this; exact this
      · rw [ha_eq] at hb_eq; exact absurd (Prod.mk.inj hb_eq).1 hne
      · right
        have := List.pairwise_iff_getElem.mp h2 b a hb ha hba
        rw [ha_eq, hb_eq] at this; exact this
  have hseq : (inst.leftShiftSchedule S.jobSequence).jobSequence = S.jobSequence := by
    refine jobSequence_eq_of_pairwise hval hnd (fun j ↦ by rw [hsched, mem_jobSequence_iff]) ?_
    have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ti tj hi hj ↦ ?_
    have ha' : a < (inst.leftShiftPairs S.jobSequence).length := by
      rw [← List.length_map Prod.fst, hmap]; exact ha
    have hb' : b < (inst.leftShiftPairs S.jobSequence).length := by
      rw [← List.length_map Prod.fst, hmap]; exact hb
    have hfa : (inst.leftShiftPairs S.jobSequence)[a].1 = S.jobSequence[a] := by
      have : ((inst.leftShiftPairs S.jobSequence).map Prod.fst)[a]'(by simpa) = S.jobSequence[a] :=
        by simp [hmap]
      simpa using this
    have hfb : (inst.leftShiftPairs S.jobSequence)[b].1 = S.jobSequence[b] := by
      have : ((inst.leftShiftPairs S.jobSequence).map Prod.fst)[b]'(by simpa) = S.jobSequence[b] :=
        by simp [hmap]
      simpa using this
    have hlu : (inst.leftShiftSchedule S.jobSequence).start S.jobSequence[a] =
        some (inst.leftShiftPairs S.jobSequence)[a].2 := by
      rw [← hfa]; exact lookup_eq_some_of_mem hnd_pairs (List.getElem_mem ha')
    have hlv : (inst.leftShiftSchedule S.jobSequence).start S.jobSequence[b] =
        some (inst.leftShiftPairs S.jobSequence)[b].2 := by
      rw [← hfb]; exact lookup_eq_some_of_mem hnd_pairs (List.getElem_mem hb')
    rw [hi] at hlu; cases hlu
    rw [hj] at hlv; cases hlv
    have := List.pairwise_iff_getElem.mp h2 a b ha' hb' hab
    omega
  exact ⟨hval, hsched, hseq⟩

/-- Section 2 conversion claim (`main.tex:314-325`): every valid schedule of a deadline-ordered
instance can be converted into a canonical schedule without changing the set of completed jobs
and without delaying any job's start time. -/
theorem exists_canonical_of_isValid {n : ℕ} {inst : Instance n}
    (hmono : inst.IsDeadlineOrdered) {S : Schedule n} (hS : S.IsValid inst) :
    ∃ S' : Schedule n, S'.IsValid inst ∧ S'.IsCanonical inst ∧ S'.scheduled = S.scheduled := by
  by_cases hne : S.scheduled.Nonempty
  · set a : ℤ := S.scheduled.inf' hne fun j ↦ (S.start j).getD 0
    set b : ℤ := (S.scheduled.sup' hne fun j ↦ (S.start j).getD 0) + inst.p
    have hI : S.InInterval inst a b := by
      intro j t hj
      have hj_mem : j ∈ S.scheduled := (mem_scheduled_iff_exists S j).mpr ⟨t, hj⟩
      have h1 : a ≤ (S.start j).getD 0 := Finset.inf'_le (fun k ↦ (S.start k).getD 0) hj_mem
      have h2 : (S.start j).getD 0 ≤ S.scheduled.sup' hne fun k ↦ (S.start k).getD 0 :=
        Finset.le_sup' (fun k ↦ (S.start k).getD 0) hj_mem
      simp only [hj, Option.getD_some] at h1 h2
      exact ⟨h1, by omega⟩
    obtain ⟨S₁, hS₁_val, _, hS₁_sched, hS₁_ed⟩ :=
      exists_earliestDeadline_of_isValid hmono hS hI
    obtain ⟨hval', hcan', hsched', _⟩ := leftShiftSchedule_isCanonical hS₁_val hS₁_ed
    exact ⟨_, hval', hcan', hsched'.trans hS₁_sched⟩
  · have hemp : S = Schedule.empty := by
      ext j
      simp only [Schedule.empty]
      cases hj : S.start j with
      | none => rfl
      | some t =>
        exfalso
        exact hne ⟨j, (mem_scheduled_iff_exists S j).mpr ⟨t, hj⟩⟩
    subst hemp
    refine ⟨Schedule.empty, isValid_empty inst, ⟨?_, ?_⟩, rfl⟩
    · intro j t hj; simp [Schedule.empty] at hj
    · intro i j ti tj hi; simp [Schedule.empty] at hi

end Papers.arxiv_cs_0410046
