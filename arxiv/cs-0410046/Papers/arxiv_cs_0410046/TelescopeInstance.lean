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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_cs_0410046.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoped Counter-Example Family `J_x` and Lemma 1

Formalizes the telescoped family `J_x`, canonical schedule `R_x`, and Lemma 1
(`\label{lem: opt schedule}`, `main.tex:496-605`) of Chrobak, Dürr, Jawor, Kowalik, and Kurowski,
*"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"* (`arXiv:cs/0410046`).

## Main definitions

- `ltrU`, `ltrV`, `ltrT0`: block boundary timestamps `u_i = i(2p + 1)` and
  `v_i = m(2p + 1) + ∑_{j=i}^{m-1} (p + (p + 1) x_j)`, with `t_0 = u_m = v_m`
  (correcting the summation index slip `x_i` to `x_j` at `main.tex:507`).
- `ltrInstance`: the `4m`-job instance `J_x` for `x : Fin m → Bool` and `p ≥ 2m + 3`.
- `ltrOptSchedule`: the canonical optimal schedule `R_x` of throughput `3m + ∑ x_i`.

## Main results

- `ltrOptSchedule_isOptimal`: `R_x` is optimal for `J_x`.
- `lemma_opt_schedule`: `R_x` is optimal for `J_x`, and every optimal schedule for `J_x` has the
  exact same job sequence as `R_x`.
-/

public section

namespace Papers.arxiv_cs_0410046

/-- Indicator `{0, 1}` value of a Boolean bit. -/
@[expose]
def bitVal (b : Bool) : ℕ :=
  if b then 1 else 0

/-- Job `A_i` in sub-instance `i` of `J_x`. -/
@[expose]
def ltrA {m : ℕ} (i : Fin m) : Fin (4 * m) :=
  ⟨4 * i.val, by omega⟩

/-- Job `B_i` in sub-instance `i` of `J_x`. -/
@[expose]
def ltrB {m : ℕ} (i : Fin m) : Fin (4 * m) :=
  ⟨4 * i.val + 1, by omega⟩

/-- Job `C_i` in sub-instance `i` of `J_x`. -/
@[expose]
def ltrC {m : ℕ} (i : Fin m) : Fin (4 * m) :=
  ⟨4 * i.val + 2, by omega⟩

/-- Job `D_i` in sub-instance `i` of `J_x`. -/
@[expose]
def ltrD {m : ℕ} (i : Fin m) : Fin (4 * m) :=
  ⟨4 * i.val + 3, by omega⟩

/-- Block index `i ∈ {0, ..., m - 1}` of job `j : Fin (4 * m)`. -/
@[expose]
def ltrBlock {m : ℕ} (j : Fin (4 * m)) : Fin m :=
  ⟨j.val / 4, by omega⟩

/-- Left-half boundary `u_i = i(2p + 1)`. -/
@[expose]
def ltrU (p i : ℕ) : ℤ :=
  (i : ℤ) * (2 * (p : ℤ) + 1)

/-- Midpoint timestamp `t_0 = u_m = v_m = m(2p + 1)`. -/
@[expose]
def ltrT0 (m p : ℕ) : ℤ :=
  (m : ℤ) * (2 * (p : ℤ) + 1)

/-- Index value of `ltrA i`. -/
theorem ltrA_val {m : ℕ} (i : Fin m) : (ltrA i).val = 4 * i.val := by rfl

/-- Index value of `ltrB i`. -/
theorem ltrB_val {m : ℕ} (i : Fin m) : (ltrB i).val = 4 * i.val + 1 := by rfl

/-- Index value of `ltrC i`. -/
theorem ltrC_val {m : ℕ} (i : Fin m) : (ltrC i).val = 4 * i.val + 2 := by rfl

/-- Index value of `ltrD i`. -/
theorem ltrD_val {m : ℕ} (i : Fin m) : (ltrD i).val = 4 * i.val + 3 := by rfl

/-- Distinctness of `ltrA i` and `ltrB i`. -/
theorem ltrA_ne_ltrB {m : ℕ} (i : Fin m) : ltrA i ≠ ltrB i := by
  simp [ltrA, ltrB, Fin.ext_iff]

/-- Distinctness of `ltrA i` and `ltrC i`. -/
theorem ltrA_ne_ltrC {m : ℕ} (i : Fin m) : ltrA i ≠ ltrC i := by
  simp [ltrA, ltrC, Fin.ext_iff]

/-- Distinctness of `ltrA i` and `ltrD i`. -/
theorem ltrA_ne_ltrD {m : ℕ} (i : Fin m) : ltrA i ≠ ltrD i := by
  simp [ltrA, ltrD, Fin.ext_iff]

/-- Distinctness of `ltrB i` and `ltrC i`. -/
theorem ltrB_ne_ltrC {m : ℕ} (i : Fin m) : ltrB i ≠ ltrC i := by
  simp [ltrB, ltrC, Fin.ext_iff]

/-- Distinctness of `ltrB i` and `ltrD i`. -/
theorem ltrB_ne_ltrD {m : ℕ} (i : Fin m) : ltrB i ≠ ltrD i := by
  simp [ltrB, ltrD, Fin.ext_iff]

/-- Distinctness of `ltrC i` and `ltrD i`. -/
theorem ltrC_ne_ltrD {m : ℕ} (i : Fin m) : ltrC i ≠ ltrD i := by
  simp [ltrC, ltrD, Fin.ext_iff]

/-- Left boundary at block `0` equals `0`. -/
theorem ltrU_zero (p : ℕ) : ltrU p 0 = 0 := by
  simp [ltrU]

/-- Midpoint timestamp `t_0` is nonnegative. -/
theorem ltrT0_nonneg (m p : ℕ) : 0 ≤ ltrT0 m p := by
  unfold ltrT0; positivity

/-- Every block `i < m` satisfies `u_i + 2p < t_0`. -/
theorem ltrU_add_two_p_lt_ltrT0 {m p : ℕ} (i : Fin m) :
    ltrU p i.val + 2 * (p : ℤ) < ltrT0 m p := by
  unfold ltrU ltrT0
  have : ((i.val + 1 : ℕ) : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr (by omega)
  push_cast at this
  nlinarith

/-- Right-half boundary `v_i = m(2p + 1) + ∑_{j=i}^{m-1} (p + (p + 1) x_j)`. -/
def ltrV (m p : ℕ) (x : Fin m → Bool) (i : ℕ) : ℤ :=
  ltrT0 m p + ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.val),
    ((p : ℤ) + ((p : ℤ) + 1) * (bitVal (x j) : ℤ))

/-- Number of jobs `N_i = ∑_{j=i}^{m-1} (3 + x_j)` scheduled by `R_x` in blocks `≥ i`. -/
def ltrSuffixCount (m : ℕ) (x : Fin m → Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.val), (3 + bitVal (x j))

/-- Total idle time `slack_i = ∑_{j=i}^{m-1} (1 + x_j)` of `R_x` inside `[u_i, v_i]`. -/
def ltrSuffixSlack (m : ℕ) (x : Fin m → Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.val), (1 + bitVal (x j))

private theorem filter_ge_eq_insert {m : ℕ} (i : Fin m) :
    Finset.univ.filter (fun j : Fin m ↦ i.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin m ↦ i.val + 1 ≤ j.val)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    by_cases heq : j = i
    · exact Or.inl heq
    · right
      have : j.val ≠ i.val := fun hval ↦ heq (Fin.ext hval)
      omega
  · rintro (rfl | h)
    · exact le_rfl
    · omega

private theorem not_mem_filter_succ {m : ℕ} (i : Fin m) :
    i ∉ Finset.univ.filter (fun j : Fin m ↦ i.val + 1 ≤ j.val) := by
  simp

theorem ltrV_eq_t0 {m p : ℕ} (x : Fin m → Bool) : ltrV m p x m = ltrT0 m p := by
  unfold ltrV
  have h : Finset.univ.filter (fun j : Fin m ↦ m ≤ j.val) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [h, Finset.sum_empty, add_zero]

theorem ltrV_step {m p : ℕ} (x : Fin m → Bool) (i : Fin m) :
    ltrV m p x i.val = ltrV m p x (i.val + 1) + (p : ℤ) + ((p : ℤ) + 1) * (bitVal (x i) : ℤ) := by
  unfold ltrV
  rw [filter_ge_eq_insert i, Finset.sum_insert (not_mem_filter_succ i)]
  ring

theorem ltrV_antitone {m p : ℕ} (x : Fin m → Bool) {i j : ℕ} (hij : i ≤ j) :
    ltrV m p x j ≤ ltrV m p x i := by
  unfold ltrV
  have hsub : Finset.univ.filter (fun k : Fin m ↦ j ≤ k.val) ⊆
      Finset.univ.filter (fun k : Fin m ↦ i ≤ k.val) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  have hnn : ∀ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k.val),
      (0 : ℤ) ≤ (p : ℤ) + ((p : ℤ) + 1) * (bitVal (x k) : ℤ) := by
    intro k _
    positivity
  linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ ↦ hnn k hk)]

theorem ltrU_le_ltrV {m p : ℕ} (x : Fin m → Bool) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    ltrU p i ≤ ltrV m p x j := by
  have h1 : ltrU p i ≤ ltrT0 m p := by
    unfold ltrU ltrT0
    have : (i : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hi
    nlinarith
  have h2 : ltrT0 m p ≤ ltrV m p x j := by
    rw [← ltrV_eq_t0 (p := p) x]
    exact ltrV_antitone x hj
  omega

theorem ltrSuffixCount_m {m : ℕ} (x : Fin m → Bool) : ltrSuffixCount m x m = 0 := by
  unfold ltrSuffixCount
  have h : Finset.univ.filter (fun j : Fin m ↦ m ≤ j.val) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [h, Finset.sum_empty]

theorem ltrSuffixCount_step {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    ltrSuffixCount m x i.val = ltrSuffixCount m x (i.val + 1) + (3 + bitVal (x i)) := by
  unfold ltrSuffixCount
  rw [filter_ge_eq_insert i, Finset.sum_insert (not_mem_filter_succ i)]
  omega

theorem ltrSuffixCount_zero {m : ℕ} (x : Fin m → Bool) :
    ltrSuffixCount m x 0 = 3 * m + ∑ j : Fin m, bitVal (x j) := by
  unfold ltrSuffixCount
  have h : Finset.univ.filter (fun j : Fin m ↦ 0 ≤ j.val) = Finset.univ := by
    ext j; simp
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_comm]

theorem ltrSuffixSlack_m {m : ℕ} (x : Fin m → Bool) : ltrSuffixSlack m x m = 0 := by
  unfold ltrSuffixSlack
  have h : Finset.univ.filter (fun j : Fin m ↦ m ≤ j.val) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [h, Finset.sum_empty]

theorem ltrSuffixSlack_step {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    ltrSuffixSlack m x i.val = ltrSuffixSlack m x (i.val + 1) + (1 + bitVal (x i)) := by
  unfold ltrSuffixSlack
  rw [filter_ge_eq_insert i, Finset.sum_insert (not_mem_filter_succ i)]
  omega

theorem ltrSuffixSlack_le {m : ℕ} (x : Fin m → Bool) (i : ℕ) :
    ltrSuffixSlack m x i ≤ 2 * m := by
  unfold ltrSuffixSlack
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.val), (1 + bitVal (x j))
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j.val), 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          unfold bitVal; split_ifs <;> omega
    _ ≤ ∑ _j : Fin m, 2 := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ = 2 * m := by simp [mul_comm]

theorem ltrV_sub_ltrU {m p : ℕ} (x : Fin m → Bool) {i : ℕ} (hi : i ≤ m) :
    ltrV m p x i - ltrU p i =
      (ltrSuffixCount m x i : ℤ) * (p : ℤ) + (ltrSuffixSlack m x i : ℤ) := by
  obtain ⟨k, hk⟩ : ∃ k, m = i + k := Nat.exists_eq_add_of_le hi
  induction k generalizing i with
  | zero =>
    have hmi : i = m := by omega
    subst hmi
    rw [ltrV_eq_t0, ltrSuffixCount_m, ltrSuffixSlack_m]
    unfold ltrT0 ltrU
    ring
  | succ k ih =>
    have him : i < m := by omega
    let iFin : Fin m := ⟨i, him⟩
    have hnext := ih (i := i + 1) (by omega) (by omega)
    have hv := ltrV_step (p := p) x iFin
    have hc := ltrSuffixCount_step x iFin
    have hs := ltrSuffixSlack_step x iFin
    have hu : ltrU p (i + 1) = ltrU p i + (2 * (p : ℤ) + 1) := by
      unfold ltrU; push_cast; ring
    change ltrV m p x i = _ at hv
    change ltrSuffixCount m x i = _ at hc
    change ltrSuffixSlack m x i = _ at hs
    rw [hv, hc, hs]
    push_cast
    linarith

/-- The `4m`-job instance `J_x` defined by an `m`-bit string `x` and processing time `p ≥ 2m + 3`
(`main.tex:497-534`). -/
def ltrInstance (m p : ℕ) (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) : Instance (4 * m) where
  p := p
  p_pos := by omega
  release j :=
    let i := j.val / 4
    match j.val % 4 with
    | 0 => ltrU p i
    | 1 => ltrU p i + 1
    | 2 => ltrU p i + (p : ℤ)
    | _ => ltrU p i + (p : ℤ) + 1
  deadline j :=
    let i : Fin m := ⟨j.val / 4, by omega⟩
    let vNext := ltrV m p x (i.val + 1)
    match j.val % 4 with
    | 0 => if x i then vNext + 2 * (p : ℤ) + 1 else vNext + (p : ℤ)
    | 1 => if x i then vNext + 2 * (p : ℤ) else vNext + 2
    | 2 => ltrU p i.val + 2 * (p : ℤ)
    | _ => if x i then vNext + (p : ℤ) else vNext + 1

/-- The canonical optimal schedule `R_x` for `J_x` (`main.tex:542-555`). -/
def ltrOptSchedule (m p : ℕ) (x : Fin m → Bool) : Schedule (4 * m) where
  start j :=
    let i : Fin m := ⟨j.val / 4, by omega⟩
    let vNext := ltrV m p x (i.val + 1)
    match j.val % 4 with
    | 0 => if x i then some (ltrU p i.val) else some vNext
    | 1 => if x i then some (vNext + (p : ℤ)) else some (ltrU p i.val + 1)
    | 2 => if x i then some (ltrU p i.val + (p : ℤ)) else none
    | _ => if x i then some vNext else some (ltrU p i.val + (p : ℤ) + 1)

theorem ltrInstance_release_A {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).release (ltrA i) = ltrU p i.val := by
  simp [ltrInstance, ltrA]

theorem ltrInstance_release_B {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).release (ltrB i) = ltrU p i.val + 1 := by
  simp [ltrInstance, ltrB, Nat.mul_add_div]

theorem ltrInstance_release_C {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).release (ltrC i) = ltrU p i.val + p := by
  simp [ltrInstance, ltrC, Nat.mul_add_div]

theorem ltrInstance_release_D {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).release (ltrD i) = ltrU p i.val + p + 1 := by
  simp [ltrInstance, ltrD, Nat.mul_add_div]

theorem ltrInstance_deadline_A {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).deadline (ltrA i) =
      if x i then ltrV m p x (i.val + 1) + 2 * (p : ℤ) + 1
      else ltrV m p x (i.val + 1) + (p : ℤ) := by
  simp [ltrInstance, ltrA]

theorem ltrInstance_deadline_B {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).deadline (ltrB i) =
      if x i then ltrV m p x (i.val + 1) + 2 * (p : ℤ)
      else ltrV m p x (i.val + 1) + 2 := by
  have h1 : (4 * i.val + 1) / 4 = i.val := by omega
  have h2 : (4 * i.val + 1) % 4 = 1 := by omega
  simp [ltrInstance, ltrB, h1, h2]

theorem ltrInstance_deadline_C {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).deadline (ltrC i) = ltrU p i.val + 2 * (p : ℤ) := by
  have h1 : (4 * i.val + 2) / 4 = i.val := by omega
  have h2 : (4 * i.val + 2) % 4 = 2 := by omega
  simp [ltrInstance, ltrC, h1, h2]

theorem ltrInstance_deadline_D {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) (i : Fin m) :
    (ltrInstance m p hp x).deadline (ltrD i) =
      if x i then ltrV m p x (i.val + 1) + (p : ℤ)
      else ltrV m p x (i.val + 1) + 1 := by
  have h1 : (4 * i.val + 3) / 4 = i.val := by omega
  have h2 : (4 * i.val + 3) % 4 = 3 := by omega
  simp [ltrInstance, ltrD, h1, h2]

theorem ltrOptSchedule_start_A {m p : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (ltrOptSchedule m p x).start (ltrA i) =
      if x i then some (ltrU p i.val) else some (ltrV m p x (i.val + 1)) := by
  simp [ltrOptSchedule, ltrA]

theorem ltrOptSchedule_start_B {m p : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (ltrOptSchedule m p x).start (ltrB i) =
      if x i then some (ltrV m p x (i.val + 1) + (p : ℤ))
      else some (ltrU p i.val + 1) := by
  have h1 : (4 * i.val + 1) / 4 = i.val := by omega
  have h2 : (4 * i.val + 1) % 4 = 1 := by omega
  simp [ltrOptSchedule, ltrB, h1, h2]

theorem ltrOptSchedule_start_C {m p : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (ltrOptSchedule m p x).start (ltrC i) =
      if x i then some (ltrU p i.val + (p : ℤ)) else none := by
  have h1 : (4 * i.val + 2) / 4 = i.val := by omega
  have h2 : (4 * i.val + 2) % 4 = 2 := by omega
  simp [ltrOptSchedule, ltrC, h1, h2]

theorem ltrOptSchedule_start_D {m p : ℕ} (x : Fin m → Bool) (i : Fin m) :
    (ltrOptSchedule m p x).start (ltrD i) =
      if x i then some (ltrV m p x (i.val + 1))
      else some (ltrU p i.val + (p : ℤ) + 1) := by
  have h1 : (4 * i.val + 3) / 4 = i.val := by omega
  have h2 : (4 * i.val + 3) % 4 = 3 := by omega
  simp [ltrOptSchedule, ltrD, h1, h2]

@[simp]
theorem ltrBlock_A {m : ℕ} (i : Fin m) : ltrBlock (ltrA i) = i :=
  Fin.ext (by simp [ltrBlock, ltrA])

@[simp]
theorem ltrBlock_B {m : ℕ} (i : Fin m) : ltrBlock (ltrB i) = i :=
  Fin.ext (by simp [ltrBlock, ltrB]; omega)

@[simp]
theorem ltrBlock_C {m : ℕ} (i : Fin m) : ltrBlock (ltrC i) = i :=
  Fin.ext (by simp [ltrBlock, ltrC]; omega)

@[simp]
theorem ltrBlock_D {m : ℕ} (i : Fin m) : ltrBlock (ltrD i) = i :=
  Fin.ext (by simp [ltrBlock, ltrD]; omega)

@[simp]
theorem ltrInstance_p {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) :
    (ltrInstance m p hp x).p = p := by
  rfl

/-- Every job `j : Fin (4 * m)` is one of `A_i, B_i, C_i, D_i` for `i = ltrBlock j`. -/
theorem ltrJob_cases {m : ℕ} (j : Fin (4 * m)) :
    j = ltrA (ltrBlock j) ∨ j = ltrB (ltrBlock j) ∨
      j = ltrC (ltrBlock j) ∨ j = ltrD (ltrBlock j) := by
  have h := Nat.mod_lt j.val (by omega : 0 < 4)
  interval_cases hm : j.val % 4
  · left; exact Fin.ext (by simp [ltrA, ltrBlock]; omega)
  · right; left; exact Fin.ext (by simp [ltrB, ltrBlock]; omega)
  · right; right; left; exact Fin.ext (by simp [ltrC, ltrBlock]; omega)
  · right; right; right; exact Fin.ext (by simp [ltrD, ltrBlock]; omega)

/-- Existential decomposition of `j : Fin (4 * m)` into its block `i` and job kind. -/
theorem ltrJob_cases_exists {m : ℕ} (j : Fin (4 * m)) :
    ∃ i : Fin m, j = ltrA i ∨ j = ltrB i ∨ j = ltrC i ∨ j = ltrD i :=
  ⟨ltrBlock j, ltrJob_cases j⟩

/-- Every job in block `i` has release time `≥ u_i` and deadline `≤ v_i`. -/
theorem ltrInstance_window_in_block {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    (j : Fin (4 * m)) :
    ltrU p (ltrBlock j).val ≤ (ltrInstance m p hp x).release j ∧
    (ltrInstance m p hp x).deadline j ≤ ltrV m p x (ltrBlock j).val := by
  obtain ⟨i, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
  all_goals
    have hv := ltrV_step (p := p) x i
    have huv : ltrU p (i.val + 1) ≤ ltrV m p x (i.val + 1) :=
      ltrU_le_ltrV x (by omega) (by omega)
    have hu_step : ltrU p (i.val + 1) = ltrU p i.val + (2 * (p : ℤ) + 1) := by
      unfold ltrU; push_cast; ring
    simp only [ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D]
  · rw [ltrInstance_release_A, ltrInstance_deadline_A]
    cases hx : x i <;> simp [bitVal, hx] at hv ⊢ <;> omega
  · rw [ltrInstance_release_B, ltrInstance_deadline_B]
    cases hx : x i <;> simp [bitVal, hx] at hv ⊢ <;> omega
  · rw [ltrInstance_release_C, ltrInstance_deadline_C]
    cases hx : x i <;> simp [bitVal, hx] at hv ⊢ <;> omega
  · rw [ltrInstance_release_D, ltrInstance_deadline_D]
    cases hx : x i <;> simp [bitVal, hx] at hv ⊢ <;> omega

/-- Every job in block `≥ k` has release time `≥ u_k` and deadline `≤ v_k`. -/
theorem ltrInstance_window_suffix {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    {k : ℕ} {j : Fin (4 * m)} (hk : k ≤ (ltrBlock j).val) :
    ltrU p k ≤ (ltrInstance m p hp x).release j ∧
    (ltrInstance m p hp x).deadline j ≤ ltrV m p x k := by
  have ⟨h1, h2⟩ := ltrInstance_window_in_block hp x j
  have hu : ltrU p k ≤ ltrU p (ltrBlock j).val := by
    unfold ltrU
    have : (k : ℤ) ≤ ((ltrBlock j).val : ℤ) := Int.ofNat_le.mpr hk
    nlinarith
  have hv : ltrV m p x (ltrBlock j).val ≤ ltrV m p x k := ltrV_antitone x hk
  exact ⟨le_trans hu h1, le_trans h2 hv⟩

/-- The schedule `R_x` is valid for `J_x`. -/
theorem ltrOptSchedule_isValid {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) :
    (ltrOptSchedule m p x).IsValid (ltrInstance m p hp x) := by
  rw [isValid_iff]
  have hp_pos : (0 : ℤ) < p := by omega
  have hslot : ∀ j t, (ltrOptSchedule m p x).start j = some t →
      let i := ltrBlock j
      (ltrInstance m p hp x).release j ≤ t ∧
      t + (p : ℤ) ≤ (ltrInstance m p hp x).deadline j ∧
      ((ltrU p i.val ≤ t ∧ t + (p : ℤ) ≤ ltrU p (i.val + 1)) ∨
       (ltrV m p x (i.val + 1) ≤ t ∧ t + (p : ℤ) ≤ ltrV m p x i.val)) := by
    intro j t hj
    obtain ⟨i, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
    all_goals
      have hv := ltrV_step (p := p) x i
      have hu_step : ltrU p (i.val + 1) = ltrU p i.val + (2 * (p : ℤ) + 1) := by
        unfold ltrU; push_cast; ring
      have huv : ltrU p (i.val + 1) ≤ ltrV m p x (i.val + 1) :=
        ltrU_le_ltrV x (by omega) (by omega)
      simp only [ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D]
    · rw [ltrOptSchedule_start_A] at hj
      rw [ltrInstance_release_A, ltrInstance_deadline_A]
      cases hx : x i
      · simp only [bitVal, hx, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero,
          add_zero, Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
      · simp only [bitVal, hx, ↓reduceIte, Nat.cast_one, mul_one,
          Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · rw [ltrOptSchedule_start_B] at hj
      rw [ltrInstance_release_B, ltrInstance_deadline_B]
      cases hx : x i
      · simp only [bitVal, hx, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero,
          add_zero, Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · simp only [bitVal, hx, ↓reduceIte, Nat.cast_one, mul_one,
          Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · rw [ltrOptSchedule_start_C] at hj
      rw [ltrInstance_release_C, ltrInstance_deadline_C]
      cases hx : x i
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hj
      · simp only [bitVal, hx, ↓reduceIte, Nat.cast_one, mul_one,
          Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · rw [ltrOptSchedule_start_D] at hj
      rw [ltrInstance_release_D, ltrInstance_deadline_D]
      cases hx : x i
      · simp only [bitVal, hx, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero,
          add_zero, Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · simp only [bitVal, hx, ↓reduceIte, Nat.cast_one, mul_one,
          Option.some.injEq] at hv hj ⊢
        subst hj; exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  refine ⟨fun j t hj ↦ ?_, ?_⟩
  · rw [ltrInstance_p]; exact ⟨(hslot j t hj).1, (hslot j t hj).2.1⟩
  · intro j₁ j₂ t₁ t₂ hne h₁ h₂
    rw [ltrInstance_p]
    set i₁ := ltrBlock j₁
    set i₂ := ltrBlock j₂
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have hu12 : ltrU p (i₁.val + 1) ≤ ltrU p i₂.val := by
        unfold ltrU
        have : ((i₁.val + 1 : ℕ) : ℤ) ≤ (i₂.val : ℤ) := Int.ofNat_le.mpr hlt
        nlinarith
      have hv21 : ltrV m p x i₂.val ≤ ltrV m p x (i₁.val + 1) := ltrV_antitone x hlt
      have huv2 : ltrU p (i₂.val + 1) ≤ ltrV m p x (i₂.val + 1) :=
        ltrU_le_ltrV x (by omega) (by omega)
      have huv1 : ltrU p (i₁.val + 1) ≤ ltrV m p x (i₁.val + 1) :=
        ltrU_le_ltrV x (by omega) (by omega)
      have hv_le : ltrV m p x (i₂.val + 1) ≤ ltrV m p x i₂.val := ltrV_antitone x (by omega)
      have hu2_le : ltrU p i₂.val ≤ ltrU p (i₂.val + 1) := by unfold ltrU; push_cast; nlinarith
      have hs1 := (hslot j₁ t₁ h₁).2.2
      have hs2 := (hslot j₂ t₂ h₂).2.2
      dsimp only [i₁, i₂] at hu12 hv21 huv2 huv1 hv_le hu2_le
      rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hi_eq : i₁ = i₂ := Fin.ext heq
      obtain ⟨a₁, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j₁ <;>
        obtain ⟨a₂, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j₂
      all_goals
        simp only [i₁, i₂, ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D] at hi_eq
        subst hi_eq
        first
        | exact absurd rfl hne
        | (have huv : ltrU p (a₁.val + 1) ≤ ltrV m p x (a₁.val + 1) :=
              ltrU_le_ltrV x (by omega) (by omega);
           have hu_step : ltrU p (a₁.val + 1) = ltrU p a₁.val + (2 * (p : ℤ) + 1) := by
              unfold ltrU; push_cast; ring;
           cases hx : x a₁ <;>
             simp [ltrOptSchedule_start_A, ltrOptSchedule_start_B, ltrOptSchedule_start_C,
               ltrOptSchedule_start_D, hx] at h₁ h₂ <;> omega)
    · have hu21 : ltrU p (i₂.val + 1) ≤ ltrU p i₁.val := by
        unfold ltrU
        have : ((i₂.val + 1 : ℕ) : ℤ) ≤ (i₁.val : ℤ) := Int.ofNat_le.mpr hgt
        nlinarith
      have hv12 : ltrV m p x i₁.val ≤ ltrV m p x (i₂.val + 1) := ltrV_antitone x hgt
      have huv1 : ltrU p (i₁.val + 1) ≤ ltrV m p x (i₁.val + 1) :=
        ltrU_le_ltrV x (by omega) (by omega)
      have huv2 : ltrU p (i₂.val + 1) ≤ ltrV m p x (i₂.val + 1) :=
        ltrU_le_ltrV x (by omega) (by omega)
      have hu1_le : ltrU p i₁.val ≤ ltrU p (i₁.val + 1) := by unfold ltrU; push_cast; nlinarith
      have hv1_le : ltrV m p x (i₁.val + 1) ≤ ltrV m p x i₁.val := ltrV_antitone x (by omega)
      have hs1 := (hslot j₁ t₁ h₁).2.2
      have hs2 := (hslot j₂ t₂ h₂).2.2
      dsimp only [i₁, i₂] at hu21 hv12 huv1 huv2 hu1_le hv1_le
      rcases hs1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hs2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Throughput of `R_x` is `3m + ∑ x_i`. -/
theorem ltrOptSchedule_throughput {m p : ℕ} (x : Fin m → Bool) :
    (ltrOptSchedule m p x).throughput = ltrSuffixCount m x 0 := by
  rw [ltrSuffixCount_zero, throughput_eq_card]
  have hpart : (ltrOptSchedule m p x).scheduled =
      Finset.univ.biUnion fun i : Fin m ↦
        if x i then {ltrA i, ltrB i, ltrC i, ltrD i} else {ltrA i, ltrB i, ltrD i} := by
    ext j
    simp only [mem_scheduled_iff_exists, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨i, rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
      · refine ⟨i, ?_⟩; cases hx : x i <;> simp
      · refine ⟨i, ?_⟩; cases hx : x i <;> simp
      · refine ⟨i, ?_⟩
        rw [ltrOptSchedule_start_C] at ht
        cases hx : x i <;> simp [hx] at ht ⊢
      · refine ⟨i, ?_⟩; cases hx : x i <;> simp
    · rintro ⟨i, hi⟩
      cases hx : x i
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨_, by rw [ltrOptSchedule_start_A, hx]; rfl⟩
        · exact ⟨_, by rw [ltrOptSchedule_start_B, hx]; rfl⟩
        · exact ⟨_, by rw [ltrOptSchedule_start_D, hx]; rfl⟩
      · simp only [hx, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨_, by rw [ltrOptSchedule_start_A, hx]; rfl⟩
        · exact ⟨_, by rw [ltrOptSchedule_start_B, hx]; rfl⟩
        · exact ⟨_, by rw [ltrOptSchedule_start_C, hx]; rfl⟩
        · exact ⟨_, by rw [ltrOptSchedule_start_D, hx]; rfl⟩
  rw [hpart, Finset.card_biUnion]
  · calc
      ∑ i : Fin m, (if x i then ({ltrA i, ltrB i, ltrC i, ltrD i} : Finset (Fin (4 * m)))
          else {ltrA i, ltrB i, ltrD i}).card
        = ∑ i : Fin m, (3 + bitVal (x i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases hx : x i <;> simp [bitVal, ltrA_ne_ltrB i, ltrA_ne_ltrC i, ltrA_ne_ltrD i,
              ltrB_ne_ltrC i, ltrB_ne_ltrD i, ltrC_ne_ltrD i]
      _ = 3 * m + ∑ i : Fin m, bitVal (x i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_id, mul_comm]
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hb : ∀ (i : Fin m), j ∈ (if x i then ({ltrA i, ltrB i, ltrC i, ltrD i} : Finset _)
        else {ltrA i, ltrB i, ltrD i}) → ltrBlock j = i := by
      intro i hi
      cases hx : x i <;> simp only [hx, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hi
      · rcases hi with rfl | rfl | rfl <;> simp
      · rcases hi with rfl | rfl | rfl | rfl <;> simp
    exact hne ((hb i₁ hj₁).symm.trans (hb i₂ hj₂))

/-! ### Integer-Slot Coverage Counting -/

/-- The finite set of integer unit slots `[t, t + p)` occupied by job `j` in schedule `S`. -/
private def jobSlots {n : ℕ} (inst : Instance n) (S : Schedule n) (j : Fin n) : Finset ℤ :=
  match S.start j with
  | none => ∅
  | some t => Finset.Ico t (t + (inst.p : ℤ))

private theorem card_jobSlots {n : ℕ} (inst : Instance n) {S : Schedule n} {j : Fin n} {t : ℤ}
    (hj : S.start j = some t) : (jobSlots inst S j).card = inst.p := by
  simp [jobSlots, hj, Int.card_Ico]

private theorem card_jobSlots_le {n : ℕ} (inst : Instance n) (S : Schedule n) (j : Fin n) :
    (jobSlots inst S j).card ≤ inst.p := by
  cases hj : S.start j with
  | none => simp [jobSlots, hj]
  | some t => rw [card_jobSlots inst hj]

private theorem disjoint_jobSlots {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {i j : Fin n} (hne : i ≠ j) :
    Disjoint (jobSlots inst S i) (jobSlots inst S j) := by
  cases hi : S.start i with
  | none => simp [jobSlots, hi]
  | some ti =>
    cases hj : S.start j with
    | none => simp [jobSlots, hj]
    | some tj =>
      rw [Finset.disjoint_left]
      intro z hzi hzj
      simp only [jobSlots, hi, hj, Finset.mem_Ico] at hzi hzj
      rcases hS.nonoverlap hne hi hj with h | h <;> omega

private theorem card_biUnion_jobSlots {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {T : Finset (Fin n)} (hT : T ⊆ S.scheduled) :
    (T.biUnion (jobSlots inst S)).card = T.card * inst.p := by
  rw [Finset.card_biUnion fun i _ j _ hne ↦ disjoint_jobSlots hS hne]
  calc
    ∑ j ∈ T, (jobSlots inst S j).card = ∑ _j ∈ T, inst.p := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨t, ht⟩ := (mem_scheduled_iff_exists S j).mp (hT hj)
      exact card_jobSlots inst ht
    _ = T.card * inst.p := by simp

private theorem biUnion_jobSlots_subset_Ico {n : ℕ} {inst : Instance n} {S : Schedule n}
    {T : Finset (Fin n)} {a b : ℤ}
    (hI : ∀ j ∈ T, ∀ t, S.start j = some t → a ≤ t ∧ t + (inst.p : ℤ) ≤ b) :
    T.biUnion (jobSlots inst S) ⊆ Finset.Ico a b := by
  intro z hz
  rw [Finset.mem_biUnion] at hz
  obtain ⟨j, hj, hzj⟩ := hz
  cases hst : S.start j with
  | none => simp [jobSlots, hst] at hzj
  | some t =>
    simp only [jobSlots, hst, Finset.mem_Ico] at hzj ⊢
    have ⟨h1, h2⟩ := hI j hj t hst
    omega

/-- Counting bound: if `T ⊆ S.scheduled` executes inside `[a, b]`, then `|T| * p ≤ b - a`. -/
private theorem card_mul_p_le_interval {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {T : Finset (Fin n)} (hT : T ⊆ S.scheduled) {a b : ℤ}
    (hI : ∀ j ∈ T, ∀ t, S.start j = some t → a ≤ t ∧ t + (inst.p : ℤ) ≤ b) :
    T.card * inst.p ≤ (b - a).toNat := by
  rw [← card_biUnion_jobSlots hS hT]
  calc
    (T.biUnion (jobSlots inst S)).card ≤ (Finset.Ico a b).card :=
      Finset.card_le_card (biUnion_jobSlots_subset_Ico hI)
    _ = (b - a).toNat := Int.card_Ico a b

/-- Key slot-coverage inequality: if `T ⊆ S.scheduled` executes in `[a, b]` and `W ⊆ [a, b)`,
then `|W| + |T| * p ≤ (∑_{j ∈ T} |W ∩ slots(j)|) + (b - a)`. -/
private theorem slot_coverage_bound {n : ℕ} {inst : Instance n} {S : Schedule n}
    (hS : S.IsValid inst) {T : Finset (Fin n)} (hT : T ⊆ S.scheduled) {a b : ℤ}
    (hI : ∀ j ∈ T, ∀ t, S.start j = some t → a ≤ t ∧ t + (inst.p : ℤ) ≤ b)
    {W : Finset ℤ} (hW : W ⊆ Finset.Ico a b) :
    W.card + T.card * inst.p ≤ (∑ j ∈ T, (W ∩ jobSlots inst S j).card) + (b - a).toNat := by
  set C := T.biUnion (jobSlots inst S)
  have hCsub : C ⊆ Finset.Ico a b := biUnion_jobSlots_subset_Ico hI
  have hCcard : C.card = T.card * inst.p := card_biUnion_jobSlots hS hT
  have hW_split : W.card = (W ∩ C).card + (W \ C).card := by
    rw [Finset.card_inter_add_card_sdiff]
  have hAB_split : (Finset.Ico a b).card = C.card + (Finset.Ico a b \ C).card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hCsub]
  have hsdiff : (W \ C).card ≤ (Finset.Ico a b \ C).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hW subset_rfl)
  have hW_inter : (W ∩ C).card = ∑ j ∈ T, (W ∩ jobSlots inst S j).card := by
    have heq : W ∩ C = T.biUnion (fun j ↦ W ∩ jobSlots inst S j) := by
      ext z
      simp only [C, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hzW, j, hjT, hzj⟩; exact ⟨j, hjT, hzW, hzj⟩
      · rintro ⟨j, hjT, hzW, hzj⟩; exact ⟨hzW, j, hjT, hzj⟩
    rw [heq, Finset.card_biUnion]
    intro i _ j _ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (disjoint_jobSlots hS hne)
  have hIco : (Finset.Ico a b).card = (b - a).toNat := Int.card_Ico a b
  omega

/-- Optimality of `R_x` (first part of Lemma 1, `main.tex:560-573`). -/
theorem ltrOptSchedule_isOptimal {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) :
    (ltrOptSchedule m p x).IsOptimal (ltrInstance m p hp x) := by
  rw [isOptimal_iff]
  refine ⟨ltrOptSchedule_isValid hp x, fun S hS ↦ ?_⟩
  rw [ltrOptSchedule_throughput]
  have hI : ∀ j ∈ S.scheduled, ∀ t, S.start j = some t →
      ltrU p 0 ≤ t ∧ t + (p : ℤ) ≤ ltrV m p x 0 := by
    intro j _ t ht
    have ⟨hr, hd⟩ := ltrInstance_window_suffix hp x (k := 0) (j := j) (Nat.zero_le _)
    have h1 := hS.release_le ht
    have h2 := hS.finish_le_deadline ht
    exact ⟨le_trans hr h1, le_trans h2 hd⟩
  have hbound := card_mul_p_le_interval hS subset_rfl hI
  have hlen := ltrV_sub_ltrU (p := p) x (i := 0) (Nat.zero_le m)
  have hslack := ltrSuffixSlack_le x 0
  have htoNat : (ltrV m p x 0 - ltrU p 0).toNat =
      ltrSuffixCount m x 0 * p + ltrSuffixSlack m x 0 := by
    rw [hlen]
    exact Int.toNat_natCast _
  rw [htoNat, ltrInstance_p] at hbound
  rw [throughput_eq_card]
  by_contra hgt
  push Not at hgt
  have hge : ltrSuffixCount m x 0 + 1 ≤ S.scheduled.card := hgt
  have hmul : (ltrSuffixCount m x 0 + 1) * p ≤ S.scheduled.card * p := Nat.mul_le_mul_right p hge
  rw [Nat.add_mul, one_mul] at hmul
  omega

/-! ### Exact Job Sequence of `R_x` and Uniqueness (Second Part of Lemma 1) -/

/-- The expected job sequence of `R_x`: left-half jobs for `i = 0, ..., m - 1` followed by
right-half jobs for `i = m - 1, ..., 0`. -/
def ltrExpectedSeq (m : ℕ) (x : Fin m → Bool) : List (Fin (4 * m)) :=
  ((List.finRange m).flatMap fun i ↦ if x i then [ltrA i, ltrC i] else [ltrB i, ltrD i]) ++
  ((List.finRange m).reverse.flatMap fun i ↦ if x i then [ltrD i, ltrB i] else [ltrA i])

/-- Suffix of the optimal schedule's jobs belonging to blocks `≥ k`. -/
private def suffixJobs {m : ℕ} (S : Schedule (4 * m)) (k : ℕ) : Finset (Fin (4 * m)) :=
  S.scheduled.filter fun j ↦ k ≤ (ltrBlock j).val

private theorem suffixJobs_card_le {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    {S : Schedule (4 * m)} (hS : S.IsValid (ltrInstance m p hp x)) (k : ℕ) (hk : k ≤ m) :
    (suffixJobs S k).card ≤ ltrSuffixCount m x k := by
  have hsub : suffixJobs S k ⊆ S.scheduled := Finset.filter_subset _ _
  have hI : ∀ j ∈ suffixJobs S k, ∀ t, S.start j = some t →
      ltrU p k ≤ t ∧ t + (p : ℤ) ≤ ltrV m p x k := by
    intro j hj t ht
    have hkj : k ≤ (ltrBlock j).val := (Finset.mem_filter.mp hj).2
    have ⟨hr, hd⟩ := ltrInstance_window_suffix hp x hkj
    exact ⟨le_trans hr (hS.release_le ht), le_trans (hS.finish_le_deadline ht) hd⟩
  have hbound := card_mul_p_le_interval hS hsub hI
  have hlen := ltrV_sub_ltrU (p := p) x hk
  have hslack := ltrSuffixSlack_le x k
  have htoNat : (ltrV m p x k - ltrU p k).toNat =
      ltrSuffixCount m x k * p + ltrSuffixSlack m x k := by
    rw [hlen]; exact Int.toNat_natCast _
  rw [htoNat, ltrInstance_p] at hbound
  by_contra hgt
  push Not at hgt
  have hmul : (ltrSuffixCount m x k + 1) * p ≤ (suffixJobs S k).card * p :=
    Nat.mul_le_mul_right p hgt
  rw [Nat.add_mul, one_mul] at hmul
  omega

/-- Induction step of Lemma 1: if `|suffixJobs S i| = N_i`, then block `i`'s scheduled jobs,
their relative order, their ordering relative to blocks `≥ i + 1`, and `|suffixJobs S (i + 1)| =
N_{i+1}` are all uniquely forced. -/
private theorem block_forced_of_suffix_card {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    {S : Schedule (4 * m)} (hS : S.IsValid (ltrInstance m p hp x)) (i : Fin m)
    (hcard : (suffixJobs S i.val).card = ltrSuffixCount m x i.val) :
    (suffixJobs S (i.val + 1)).card = ltrSuffixCount m x (i.val + 1) ∧
    (if x i then
      ltrA i ∈ S.scheduled ∧ ltrB i ∈ S.scheduled ∧ ltrC i ∈ S.scheduled ∧ ltrD i ∈ S.scheduled ∧
      (∀ tA tC, S.start (ltrA i) = some tA → S.start (ltrC i) = some tC → tA < tC) ∧
      (∀ tD tB, S.start (ltrD i) = some tD → S.start (ltrB i) = some tB → tD < tB) ∧
      (∀ j ∈ suffixJobs S (i.val + 1), ∀ tj, S.start j = some tj →
        (∀ tA, S.start (ltrA i) = some tA → tA < tj) ∧
        (∀ tC, S.start (ltrC i) = some tC → tC < tj) ∧
        (∀ tD, S.start (ltrD i) = some tD → tj < tD) ∧
        (∀ tB, S.start (ltrB i) = some tB → tj < tB)) ∧
      (∀ tC tD, S.start (ltrC i) = some tC → S.start (ltrD i) = some tD → tC < tD)
    else
      ltrA i ∈ S.scheduled ∧ ltrB i ∈ S.scheduled ∧ ltrC i ∉ S.scheduled ∧ ltrD i ∈ S.scheduled ∧
      (∀ tB tD, S.start (ltrB i) = some tB → S.start (ltrD i) = some tD → tB < tD) ∧
      (∀ j ∈ suffixJobs S (i.val + 1), ∀ tj, S.start j = some tj →
        (∀ tB, S.start (ltrB i) = some tB → tB < tj) ∧
        (∀ tD, S.start (ltrD i) = some tD → tD < tj) ∧
        (∀ tA, S.start (ltrA i) = some tA → tj < tA)) ∧
      (∀ tD tA, S.start (ltrD i) = some tD → S.start (ltrA i) = some tA → tD < tA)) := by
  set inst := ltrInstance m p hp x
  have hinstp : inst.p = p := rfl
  set Ti := suffixJobs S i.val
  set Tnext := suffixJobs S (i.val + 1)
  set ui := ltrU p i.val
  set ui1 := ltrU p (i.val + 1)
  set vi := ltrV m p x i.val
  set vi1 := ltrV m p x (i.val + 1)
  have hu_step : ui1 = ui + (2 * (p : ℤ) + 1) := by unfold ui1 ui ltrU; push_cast; ring
  have hv_step : vi = vi1 + (p : ℤ) + ((p : ℤ) + 1) * (bitVal (x i) : ℤ) :=
    ltrV_step (p := p) x i
  have huv1 : ui1 ≤ vi1 := ltrU_le_ltrV x (by omega) (by omega)
  have hTi_sub : Ti ⊆ S.scheduled := Finset.filter_subset _ _
  have hTi_I : ∀ j ∈ Ti, ∀ t, S.start j = some t → ui ≤ t ∧ t + (p : ℤ) ≤ vi := by
    intro j hj t ht
    have ⟨hr, hd⟩ := ltrInstance_window_suffix hp x (Finset.mem_filter.mp hj).2
    exact ⟨le_trans hr (hS.release_le ht), le_trans (hS.finish_le_deadline ht) hd⟩
  have hTnext_I : ∀ j ∈ Tnext, ∀ t, S.start j = some t → ui1 ≤ t ∧ t + (p : ℤ) ≤ vi1 := by
    intro j hj t ht
    have ⟨hr, hd⟩ := ltrInstance_window_suffix hp x (Finset.mem_filter.mp hj).2
    exact ⟨le_trans hr (hS.release_le ht), le_trans (hS.finish_le_deadline ht) hd⟩
  have hlen : (vi - ui).toNat = ltrSuffixCount m x i.val * p + ltrSuffixSlack m x i.val := by
    rw [ltrV_sub_ltrU (p := p) x (by omega)]
    exact Int.toNat_natCast _
  have hslack : ltrSuffixSlack m x i.val ≤ 2 * m := ltrSuffixSlack_le x i.val
  -- Partition `Ti` into block-`i` jobs and `Tnext`.
  set Bi_set : Finset (Fin (4 * m)) := S.scheduled.filter fun j ↦ ltrBlock j = i
  have hTi_eq : Ti = Bi_set ∪ Tnext := by
    ext j
    simp only [Ti, Bi_set, Tnext, suffixJobs, Finset.mem_union, Finset.mem_filter, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases heq : (ltrBlock j).val = i.val
      · exact Or.inl ⟨h1, heq⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have hdisj_BT : Disjoint Bi_set Tnext := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Bi_set, Tnext, suffixJobs, Finset.mem_filter, Fin.ext_iff] at hj1 hj2
    omega
  have hcard_split : Ti.card = Bi_set.card + Tnext.card := by
    rw [hTi_eq, Finset.card_union_of_disjoint hdisj_BT]
  have hBi_sub : Bi_set ⊆ {ltrA i, ltrB i, ltrC i, ltrD i} := by
    intro j hj
    have hbl : ltrBlock j = i := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases ltrJob_cases j with h | h | h | h <;> rw [h, hbl] <;> simp
  have hTnext_le : Tnext.card ≤ ltrSuffixCount m x (i.val + 1) :=
    suffixJobs_card_le hp x hS (i.val + 1) (by omega)
  have hcount_step := ltrSuffixCount_step x i
  have hBi_ge : 3 + bitVal (x i) ≤ Bi_set.card := by omega
  -- Helper: any subset `W ⊆ [ui, vi)` disjoint from `Tnext` must be covered by `Bi_set`.
  have hcov : ∀ W : Finset ℤ, W ⊆ Finset.Ico ui vi →
      (∀ j ∈ Tnext, Disjoint W (jobSlots inst S j)) →
      W.card ≤ (∑ j ∈ Bi_set, (W ∩ jobSlots inst S j).card) + ltrSuffixSlack m x i.val := by
    intro W hW hWdisj
    have hsb := slot_coverage_bound hS hTi_sub hTi_I hW
    rw [hcard, hlen, ltrInstance_p] at hsb
    have hsum : ∑ j ∈ Ti, (W ∩ jobSlots inst S j).card =
        ∑ j ∈ Bi_set, (W ∩ jobSlots inst S j).card := by
      rw [hTi_eq, Finset.sum_union hdisj_BT]
      have hzero : ∑ j ∈ Tnext, (W ∩ jobSlots inst S j).card = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
        exact hWdisj j hj
      omega
    rw [hsum] at hsb
    omega
  -- Helper: union of left and right intervals `U_i = [ui, ui1) ∪ [vi1, vi)`.
  have hbv_nonneg : (0 : ℤ) ≤ ((p : ℤ) + 1) * (bitVal (x i) : ℤ) := by positivity
  set Ui : Finset ℤ := Finset.Ico ui ui1 ∪ Finset.Ico vi1 vi
  have hUi_sub : Ui ⊆ Finset.Ico ui vi := by
    intro z hz
    simp only [Ui, Finset.mem_union, Finset.mem_Ico] at hz ⊢
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hUi_disj_Tnext : ∀ j ∈ Tnext, Disjoint Ui (jobSlots inst S j) := by
    intro j hj
    cases hst : S.start j with
    | none => simp [jobSlots, hst]
    | some t =>
      have ⟨h1, h2⟩ := hTnext_I j hj t hst
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Ui, jobSlots, hst, hinstp, Finset.mem_union, Finset.mem_Ico] at hz1 hz2
      rcases hz1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hUi_card : Ui.card = (2 * p + 1) + (p + (p + 1) * bitVal (x i)) := by
    have hdisj : Disjoint (Finset.Ico ui ui1) (Finset.Ico vi1 vi) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Ico, Int.card_Ico]
    have h1 : (ui1 - ui).toNat = 2 * p + 1 := by omega
    have h2 : (vi - vi1).toNat = p + (p + 1) * bitVal (x i) := by
      have : vi - vi1 = (p : ℤ) + ((p : ℤ) + 1) * (bitVal (x i) : ℤ) := by omega
      rw [this]
      cases hx : x i
      · simp [bitVal]
      · simp only [bitVal, ↓reduceIte, Nat.cast_one, mul_one, mul_one]
        omega
    omega
  -- Distinctness of the 4 jobs in block `i`.
  have hAB := ltrA_ne_ltrB i
  have hAC := ltrA_ne_ltrC i
  have hAD := ltrA_ne_ltrD i
  have hBC := ltrB_ne_ltrC i
  have hBD := ltrB_ne_ltrD i
  have hCD := ltrC_ne_ltrD i
  cases hx : x i
  · -- Case x_i = false (0)
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [bitVal, hx, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
      at hv_step hBi_ge hUi_card hcount_step
    -- Step 1: `A_i` must be scheduled and finish strictly after `vi1 + 2`.
    have hA_fin : ∃ tA, S.start (ltrA i) = some tA ∧ vi1 + 2 < tA + (p : ℤ) := by
      by_contra hno
      push Not at hno
      set W := Finset.Ico (vi1 + 2) vi
      have hW_sub : W ⊆ Finset.Ico ui vi := by
        intro z hz; simp only [W, Finset.mem_Ico] at hz ⊢; omega
      have hW_Tnext : ∀ j ∈ Tnext, Disjoint W (jobSlots inst S j) := by
        intro j hj
        cases hst : S.start j with
        | none => simp [jobSlots, hst]
        | some t =>
          have ⟨_, h2⟩ := hTnext_I j hj t hst
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [W, jobSlots, hst, hinstp, Finset.mem_Ico] at hz1 hz2
          omega
      have hW_Bi : ∀ j ∈ Bi_set, (W ∩ jobSlots inst S j).card = 0 := by
        intro j hj
        rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
        cases hst : S.start j with
        | none => simp [jobSlots, hst]
        | some t =>
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [W, jobSlots, hst, hinstp, Finset.mem_Ico] at hz1 hz2
          have hj_mem := hBi_sub hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with rfl | rfl | rfl | rfl
          · have := hno t hst; omega
          · have hd := hS.finish_le_deadline hst
            rw [ltrInstance_deadline_B, hx] at hd; simp at hd; omega
          · have hd := hS.finish_le_deadline hst
            rw [ltrInstance_deadline_C] at hd; omega
          · have hd := hS.finish_le_deadline hst
            rw [ltrInstance_deadline_D, hx] at hd; simp at hd; omega
      have hcb := hcov W hW_sub hW_Tnext
      rw [Finset.sum_eq_zero hW_Bi, zero_add] at hcb
      have hWc : W.card = p - 2 := by simp [W, Int.card_Ico]; omega
      omega
    obtain ⟨tA, htA, htA_gt⟩ := hA_fin
    have hA_mem : ltrA i ∈ S.scheduled := (mem_scheduled_iff_exists S _).mpr ⟨tA, htA⟩
    -- Step 2: `C_i` cannot be scheduled.
    have hC_not : ltrC i ∉ S.scheduled := by
      intro hC_mem
      obtain ⟨tC, htC⟩ := (mem_scheduled_iff_exists S _).mp hC_mem
      have hrC := hS.release_le htC
      have hdC := hS.finish_le_deadline htC
      rw [ltrInstance_release_C] at hrC
      rw [ltrInstance_deadline_C, ltrInstance_p] at hdC
      have htC_eq : tC = ui + (p : ℤ) := by omega
      set W := Finset.Ico ui (ui + (p : ℤ))
      have hW_sub : W ⊆ Finset.Ico ui vi := by
        intro z hz; simp only [W, Finset.mem_Ico] at hz ⊢; omega
      have hW_Tnext : ∀ j ∈ Tnext, Disjoint W (jobSlots inst S j) := by
        intro j hj
        cases hst : S.start j with
        | none => simp [jobSlots, hst]
        | some t =>
          have ⟨h1, _⟩ := hTnext_I j hj t hst
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [W, jobSlots, hst, hinstp, Finset.mem_Ico] at hz1 hz2
          omega
      have hW_Bi : ∀ j ∈ Bi_set, (W ∩ jobSlots inst S j).card = 0 := by
        intro j hj
        rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
        cases hst : S.start j with
        | none => simp [jobSlots, hst]
        | some t =>
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [W, jobSlots, hst, hinstp, Finset.mem_Ico] at hz1 hz2
          have hj_mem := hBi_sub hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
          rcases hj_mem with rfl | rfl | rfl | rfl
          · rw [htA] at hst; cases hst; omega
          · have hrB := hS.release_le hst
            rw [ltrInstance_release_B] at hrB
            rcases hS.nonoverlap hBC hst htC with h | h <;> omega
          · rw [htC] at hst; cases hst; omega
          · have hrD := hS.release_le hst
            rw [ltrInstance_release_D] at hrD; omega
      have hcb := hcov W hW_sub hW_Tnext
      rw [Finset.sum_eq_zero hW_Bi, zero_add] at hcb
      have hWc : W.card = p := by simp [W, Int.card_Ico]
      omega
    -- Step 3: `Bi_set = {A_i, B_i, D_i}` and `|Tnext| = N_{i+1}`.
    have hBi_sub3 : Bi_set ⊆ {ltrA i, ltrB i, ltrD i} := by
      intro j hj
      have hj4 := hBi_sub hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj4 ⊢
      rcases hj4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd (Finset.mem_filter.mp hj).1 hC_not
      · exact Or.inr (Or.inr rfl)
    have hcard3 : ({ltrA i, ltrB i, ltrD i} : Finset (Fin (4 * m))).card = 3 := by
      simp [hAB, hAD, hBD]
    have hBi_le3 : Bi_set.card ≤ 3 := le_trans (Finset.card_le_card hBi_sub3) (by omega)
    have hBi_eq3 : Bi_set = {ltrA i, ltrB i, ltrD i} :=
      Finset.eq_of_subset_of_card_le hBi_sub3 (by omega)
    have hTnext_eq : Tnext.card = ltrSuffixCount m x (i.val + 1) := by omega
    have hB_mem : ltrB i ∈ S.scheduled := by
      have : ltrB i ∈ Bi_set := by rw [hBi_eq3]; simp
      exact (Finset.mem_filter.mp this).1
    have hD_mem : ltrD i ∈ S.scheduled := by
      have : ltrD i ∈ Bi_set := by rw [hBi_eq3]; simp
      exact (Finset.mem_filter.mp this).1
    obtain ⟨tB, htB⟩ := (mem_scheduled_iff_exists S _).mp hB_mem
    obtain ⟨tD, htD⟩ := (mem_scheduled_iff_exists S _).mp hD_mem
    -- Step 4: Use `Ui` coverage to force `tB < ui1` and `tD < ui1`.
    have hUi_cov := hcov Ui hUi_sub hUi_disj_Tnext
    rw [hUi_card, hBi_eq3] at hUi_cov
    have hsum3 : ∑ j ∈ ({ltrA i, ltrB i, ltrD i} : Finset _), (Ui ∩ jobSlots inst S j).card =
        (Ui ∩ jobSlots inst S (ltrA i)).card + (Ui ∩ jobSlots inst S (ltrB i)).card +
        (Ui ∩ jobSlots inst S (ltrD i)).card := by
      simp [Finset.sum_insert, hAB, hAD, hBD, add_assoc]
    rw [hsum3] at hUi_cov
    have hA_le : (Ui ∩ jobSlots inst S (ltrA i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hB_le : (Ui ∩ jobSlots inst S (ltrB i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hD_le : (Ui ∩ jobSlots inst S (ltrD i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hB_ge : 4 ≤ (Ui ∩ jobSlots inst S (ltrB i)).card := by omega
    have hD_ge : 4 ≤ (Ui ∩ jobSlots inst S (ltrD i)).card := by omega
    have htB_lt : tB < ui1 := by
      by_contra hge
      push Not at hge
      have hdB := hS.finish_le_deadline htB
      rw [ltrInstance_deadline_B, hx] at hdB; simp at hdB
      have hsubB : Ui ∩ jobSlots inst S (ltrB i) ⊆ Finset.Ico vi1 (vi1 + 2) := by
        intro z hz
        simp only [Ui, jobSlots, htB, Finset.mem_inter, Finset.mem_union, Finset.mem_Ico] at hz ⊢
        omega
      have := Finset.card_le_card hsubB
      simp only [Int.card_Ico] at this
      omega
    have htD_lt : tD < ui1 := by
      by_contra hge
      push Not at hge
      have hdD := hS.finish_le_deadline htD
      rw [ltrInstance_deadline_D, hx] at hdD; simp at hdD
      have hsubD : Ui ∩ jobSlots inst S (ltrD i) ⊆ Finset.Ico vi1 (vi1 + 1) := by
        intro z hz
        simp only [Ui, jobSlots, htD, Finset.mem_inter, Finset.mem_union, Finset.mem_Ico] at hz ⊢
        omega
      have := Finset.card_le_card hsubD
      simp only [Int.card_Ico] at this
      omega
    have htB_lt_tD : tB < tD := by
      have hrD := hS.release_le htD
      rw [ltrInstance_release_D] at hrD
      rcases hS.nonoverlap hBD htB htD with h | h <;> (rw [ltrInstance_p] at h; omega)
    have htD_lt_tA : tD < tA := by
      have hdD := hS.finish_le_deadline htD
      rw [ltrInstance_deadline_D, hx, ltrInstance_p] at hdD; simp at hdD
      rcases hS.nonoverlap hAD htA htD with h | h <;> (rw [ltrInstance_p] at h; omega)
    refine ⟨hTnext_eq, hA_mem, hB_mem, hC_not, hD_mem, ?_, ?_, ?_⟩
    · intro tB' tD' hB' hD'
      rw [htB] at hB'; rw [htD] at hD'; cases hB'; cases hD'; exact htB_lt_tD
    · intro j hj tj htj
      have ⟨h1, h2⟩ := hTnext_I j hj tj htj
      refine ⟨?_, ?_, ?_⟩
      · intro tB' hB'; rw [htB] at hB'; cases hB'; omega
      · intro tD' hD'; rw [htD] at hD'; cases hD'; omega
      · intro tA' hA'; rw [htA] at hA'; cases hA'; omega
    · intro tD' tA' hD' hA'
      rw [htD] at hD'; rw [htA] at hA'; cases hD'; cases hA'; exact htD_lt_tA
  · -- Case x_i = true (1)
    simp only [↓reduceIte]
    simp only [bitVal, hx, ↓reduceIte, Nat.cast_one, mul_one]
      at hv_step hBi_ge hUi_card hcount_step
    have hcard4 : ({ltrA i, ltrB i, ltrC i, ltrD i} : Finset (Fin (4 * m))).card = 4 := by
      simp [hAB, hAC, hAD, hBC, hBD, hCD]
    have hBi_le4 : Bi_set.card ≤ 4 := le_trans (Finset.card_le_card hBi_sub) (by omega)
    have hBi_eq4 : Bi_set = {ltrA i, ltrB i, ltrC i, ltrD i} :=
      Finset.eq_of_subset_of_card_le hBi_sub (by omega)
    have hTnext_eq : Tnext.card = ltrSuffixCount m x (i.val + 1) := by omega
    have hA_mem : ltrA i ∈ S.scheduled := by
      have : ltrA i ∈ Bi_set := by rw [hBi_eq4]; simp
      exact (Finset.mem_filter.mp this).1
    have hB_mem : ltrB i ∈ S.scheduled := by
      have : ltrB i ∈ Bi_set := by rw [hBi_eq4]; simp
      exact (Finset.mem_filter.mp this).1
    have hC_mem : ltrC i ∈ S.scheduled := by
      have : ltrC i ∈ Bi_set := by rw [hBi_eq4]; simp
      exact (Finset.mem_filter.mp this).1
    have hD_mem : ltrD i ∈ S.scheduled := by
      have : ltrD i ∈ Bi_set := by rw [hBi_eq4]; simp
      exact (Finset.mem_filter.mp this).1
    obtain ⟨tA, htA⟩ := (mem_scheduled_iff_exists S _).mp hA_mem
    obtain ⟨tB, htB⟩ := (mem_scheduled_iff_exists S _).mp hB_mem
    obtain ⟨tC, htC⟩ := (mem_scheduled_iff_exists S _).mp hC_mem
    obtain ⟨tD, htD⟩ := (mem_scheduled_iff_exists S _).mp hD_mem
    -- Step 1: `C_i` is tight at `[ui + p, ui + 2p]`.
    have htC_eq : tC = ui + (p : ℤ) := by
      have hrC := hS.release_le htC
      have hdC := hS.finish_le_deadline htC
      rw [ltrInstance_release_C] at hrC
      rw [ltrInstance_deadline_C, ltrInstance_p] at hdC
      omega
    -- Step 2: `B_i` and `D_i` must start `≥ ui + 2p`.
    have htB_ge : ui + 2 * (p : ℤ) ≤ tB := by
      have hrB := hS.release_le htB
      rw [ltrInstance_release_B] at hrB
      rcases hS.nonoverlap hBC htB htC with h | h <;> (rw [ltrInstance_p] at h; omega)
    have htD_ge : ui + 2 * (p : ℤ) ≤ tD := by
      have hrD := hS.release_le htD
      rw [ltrInstance_release_D] at hrD
      rcases hS.nonoverlap hCD htC htD with h | h <;> (rw [ltrInstance_p] at h; omega)
    -- Step 3: `A_i` must run at `[ui, ui + p]`.
    have htA_eq : tA = ui := by
      have hrA := hS.release_le htA
      rw [ltrInstance_release_A] at hrA
      rcases hS.nonoverlap hAC htA htC with h | h
      · rw [ltrInstance_p] at h; omega
      · rw [ltrInstance_p] at h
        exfalso
        set W := Finset.Ico ui (ui + (p : ℤ))
        have hW_sub : W ⊆ Finset.Ico ui vi := by
          intro z hz; simp only [W, Finset.mem_Ico] at hz ⊢; omega
        have hW_Tnext : ∀ j ∈ Tnext, Disjoint W (jobSlots inst S j) := by
          intro j hj
          cases hst : S.start j with
          | none => simp [jobSlots, hst]
          | some t =>
            have ⟨h1, _⟩ := hTnext_I j hj t hst
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            simp only [W, jobSlots, hst, hinstp, Finset.mem_Ico] at hz1 hz2
            omega
        have hW_Bi : ∀ j ∈ Bi_set, (W ∩ jobSlots inst S j).card = 0 := by
          intro j hj
          rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
          cases hst : S.start j with
          | none => simp [jobSlots, hst]
          | some t =>
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            simp only [W, jobSlots, hst, hinstp, Finset.mem_Ico] at hz1 hz2
            have hj4 := hBi_sub hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj4
            rcases hj4 with rfl | rfl | rfl | rfl
            · rw [htA] at hst; cases hst; omega
            · rw [htB] at hst; cases hst; omega
            · rw [htC] at hst; cases hst; omega
            · rw [htD] at hst; cases hst; omega
        have hcb := hcov W hW_sub hW_Tnext
        rw [Finset.sum_eq_zero hW_Bi, zero_add] at hcb
        have hWc : W.card = p := by simp [W, Int.card_Ico]
        omega
    -- Step 4: `Ui` coverage forces both `D_i` and `B_i` to finish `≥ vi1 + 4`.
    have hUi_cov := hcov Ui hUi_sub hUi_disj_Tnext
    rw [hUi_card, hBi_eq4] at hUi_cov
    have hsum4 :
        ∑ j ∈ ({ltrA i, ltrB i, ltrC i, ltrD i} : Finset _), (Ui ∩ jobSlots inst S j).card =
        (Ui ∩ jobSlots inst S (ltrA i)).card + (Ui ∩ jobSlots inst S (ltrB i)).card +
        (Ui ∩ jobSlots inst S (ltrC i)).card + (Ui ∩ jobSlots inst S (ltrD i)).card := by
      simp [Finset.sum_insert, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc]
    rw [hsum4] at hUi_cov
    have hA_le : (Ui ∩ jobSlots inst S (ltrA i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hB_le : (Ui ∩ jobSlots inst S (ltrB i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hC_le : (Ui ∩ jobSlots inst S (ltrC i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hD_le : (Ui ∩ jobSlots inst S (ltrD i)).card ≤ p :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (card_jobSlots_le inst S _)
    have hB_ge : 5 ≤ (Ui ∩ jobSlots inst S (ltrB i)).card := by omega
    have hD_ge : 5 ≤ (Ui ∩ jobSlots inst S (ltrD i)).card := by omega
    have htB_fin : vi1 + 4 ≤ tB + (p : ℤ) := by
      by_contra hlt
      push Not at hlt
      have hsubB : Ui ∩ jobSlots inst S (ltrB i) ⊆
          Finset.Ico (ui1 - 1) ui1 ∪ Finset.Ico vi1 (vi1 + 3) := by
        intro z hz
        simp only [Ui, jobSlots, htB, hinstp, Finset.mem_inter, Finset.mem_union,
          Finset.mem_Ico] at hz ⊢
        rcases hz.1 with ⟨_, _⟩ | ⟨_, _⟩
        · left; omega
        · right; omega
      have hc := le_trans (Finset.card_le_card hsubB) (Finset.card_union_le _ _)
      simp only [Int.card_Ico] at hc
      omega
    have htD_fin : vi1 + 4 ≤ tD + (p : ℤ) := by
      by_contra hlt
      push Not at hlt
      have hsubD : Ui ∩ jobSlots inst S (ltrD i) ⊆
          Finset.Ico (ui1 - 1) ui1 ∪ Finset.Ico vi1 (vi1 + 3) := by
        intro z hz
        simp only [Ui, jobSlots, htD, hinstp, Finset.mem_inter, Finset.mem_union,
          Finset.mem_Ico] at hz ⊢
        rcases hz.1 with ⟨_, _⟩ | ⟨_, _⟩
        · left; omega
        · right; omega
      have hc := le_trans (Finset.card_le_card hsubD) (Finset.card_union_le _ _)
      simp only [Int.card_Ico] at hc
      omega
    have htD_lt_tB : tD < tB := by
      have hdD := hS.finish_le_deadline htD
      rw [ltrInstance_deadline_D, hx, ltrInstance_p] at hdD; simp at hdD
      rcases hS.nonoverlap hBD htB htD with h | h <;> (rw [ltrInstance_p] at h; omega)
    refine ⟨hTnext_eq, hA_mem, hB_mem, hC_mem, hD_mem, ?_, ?_, ?_, ?_⟩
    · intro tA' tC' hA' hC'
      rw [htA] at hA'; rw [htC] at hC'; cases hA'; cases hC'; omega
    · intro tD' tB' hD' hB'
      rw [htD] at hD'; rw [htB] at hB'; cases hD'; cases hB'; exact htD_lt_tB
    · intro j hj tj htj
      have ⟨h1, h2⟩ := hTnext_I j hj tj htj
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro tA' hA'; rw [htA] at hA'; cases hA'; omega
      · intro tC' hC'; rw [htC] at hC'; cases hC'; omega
      · intro tD' hD'; rw [htD] at hD'; cases hD'; omega
      · intro tB' hB'; rw [htB] at hB'; cases hB'; omega
    · intro tC' tD' hC' hD'
      rw [htC] at hC'; rw [htD] at hD'; cases hC'; cases hD'; omega

/-- Suffix of the expected job sequence covering blocks `≥ k`. -/
private def ltrExpectedSuffix (m : ℕ) (x : Fin m → Bool) (k : ℕ) : List (Fin (4 * m)) :=
  (((List.finRange m).drop k).flatMap fun i ↦ if x i then [ltrA i, ltrC i] else [ltrB i, ltrD i]) ++
  ((((List.finRange m).drop k).reverse).flatMap fun i ↦ if x i then [ltrD i, ltrB i] else [ltrA i])

private theorem ltrExpectedSuffix_zero (m : ℕ) (x : Fin m → Bool) :
    ltrExpectedSuffix m x 0 = ltrExpectedSeq m x := by
  simp [ltrExpectedSuffix, ltrExpectedSeq]

private theorem ltrExpectedSuffix_m (m : ℕ) (x : Fin m → Bool) :
    ltrExpectedSuffix m x m = [] := by
  have hdrop : (List.finRange m).drop m = [] := List.drop_eq_nil_of_le (by simp)
  simp [ltrExpectedSuffix, hdrop]

private theorem drop_finRange_eq_cons {m : ℕ} (i : Fin m) :
    (List.finRange m).drop i.val = i :: (List.finRange m).drop (i.val + 1) := by
  have hi : i.val < (List.finRange m).length := by simp
  rw [List.drop_eq_getElem_cons hi]
  simp

private theorem ltrExpectedSuffix_step {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    ltrExpectedSuffix m x i.val =
      (if x i then [ltrA i, ltrC i] else [ltrB i, ltrD i]) ++
      ltrExpectedSuffix m x (i.val + 1) ++
      (if x i then [ltrD i, ltrB i] else [ltrA i]) := by
  unfold ltrExpectedSuffix
  rw [drop_finRange_eq_cons i]
  simp [List.flatMap_cons, List.flatMap_append, List.reverse_cons, List.append_assoc]

private theorem optimal_suffix_spec {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool)
    {S : Schedule (4 * m)} (hS : S.IsValid (ltrInstance m p hp x)) :
    ∀ k ≤ m, (suffixJobs S k).card = ltrSuffixCount m x k →
      (ltrExpectedSuffix m x k).Nodup ∧
      (∀ j, j ∈ ltrExpectedSuffix m x k ↔ j ∈ suffixJobs S k) ∧
      (ltrExpectedSuffix m x k).Pairwise
        (fun a b ↦ ∀ ta tb, S.start a = some ta → S.start b = some tb → ta < tb) := by
  intro k hk hcard
  obtain ⟨r, hr⟩ : ∃ r, m = k + r := Nat.exists_eq_add_of_le hk
  induction r generalizing k with
  | zero =>
    have hkm : k = m := by omega
    subst hkm
    rw [ltrExpectedSuffix_m]
    refine ⟨List.nodup_nil, ?_, List.Pairwise.nil⟩
    intro j
    simp only [List.not_mem_nil, false_iff, suffixJobs, Finset.mem_filter]
    rintro ⟨_, hge⟩
    exact absurd hge (by omega)
  | succ r ih =>
    have hkm : k < m := by omega
    let i : Fin m := ⟨k, hkm⟩
    have hforced := block_forced_of_suffix_card hp x hS i hcard
    have hnext_card : (suffixJobs S (k + 1)).card = ltrSuffixCount m x (k + 1) := hforced.1
    obtain ⟨hnd_next, hmem_next, hpw_next⟩ := ih (k + 1) (by omega) hnext_card (by omega)
    have hstep : ltrExpectedSuffix m x k =
        (if x i then [ltrA i, ltrC i] else [ltrB i, ltrD i]) ++
        ltrExpectedSuffix m x (k + 1) ++
        (if x i then [ltrD i, ltrB i] else [ltrA i]) :=
      ltrExpectedSuffix_step x i
    have hblock_ne_next : ∀ j ∈ ltrExpectedSuffix m x (k + 1), (ltrBlock j).val ≥ k + 1 := by
      intro j hj
      exact (Finset.mem_filter.mp ((hmem_next j).mp hj)).2
    have hnot_in_next : ∀ j, ltrBlock j = i → j ∉ ltrExpectedSuffix m x (k + 1) := by
      intro j hj hmem
      have := hblock_ne_next j hmem
      rw [hj] at this
      simp [i] at this
    have hblA : ltrBlock (ltrA i) = i := Fin.ext (by simp [ltrBlock, ltrA])
    have hblB : ltrBlock (ltrB i) = i := Fin.ext (by simp [ltrBlock, ltrB]; omega)
    have hblC : ltrBlock (ltrC i) = i := Fin.ext (by simp [ltrBlock, ltrC]; omega)
    have hblD : ltrBlock (ltrD i) = i := Fin.ext (by simp [ltrBlock, ltrD]; omega)
    have hAB := ltrA_ne_ltrB i
    have hAC := ltrA_ne_ltrC i
    have hAD := ltrA_ne_ltrD i
    have hBC := ltrB_ne_ltrC i
    have hBD := ltrB_ne_ltrD i
    have hCD := ltrC_ne_ltrD i
    rw [hstep]
    cases hx : x i
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hforced ⊢
      obtain ⟨_, hA_m, hB_m, hC_nm, hD_m, hBD_lt, hmid, hDA_lt⟩ := hforced
      have hB_nn := hnot_in_next (ltrB i) hblB
      have hD_nn := hnot_in_next (ltrD i) hblD
      have hA_nn := hnot_in_next (ltrA i) hblA
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp [hBD], hnd_next, ?_⟩, List.nodup_singleton _, ?_⟩
        · intro a ha b hb heq; subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> contradiction
        · intro a ha b hb heq; subst heq
          simp only [List.mem_singleton] at hb; subst hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with (h1 | h2) | h3
          · exact hAB h1
          · exact hAD h2
          · exact hA_nn h3
      · intro j
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmem_next,
          suffixJobs, Finset.mem_filter]
        constructor
        · rintro (((rfl | rfl) | ⟨hjS, hge⟩) | rfl)
          · exact ⟨hB_m, by rw [hblB]⟩
          · exact ⟨hD_m, by rw [hblD]⟩
          · exact ⟨hjS, by omega⟩
          · exact ⟨hA_m, by rw [hblA]⟩
        · rintro ⟨hjS, hge⟩
          by_cases heq : (ltrBlock j).val = k
          · have hbl : ltrBlock j = i := Fin.ext heq
            obtain ⟨i', rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
            all_goals
              simp only [ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D] at hbl
              subst hbl
            · exact Or.inr rfl
            · exact Or.inl (Or.inl (Or.inl rfl))
            · exact absurd hjS hC_nm
            · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr ⟨hjS, by omega⟩)
      · rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨List.pairwise_pair.mpr hBD_lt, hpw_next, ?_⟩, List.pairwise_singleton _ _, ?_⟩
        · intro a ha b hb ta tb hta htb
          have hb_suf : b ∈ suffixJobs S (k + 1) := (hmem_next b).mp hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact (hmid b hb_suf tb htb).1 ta hta
          · exact (hmid b hb_suf tb htb).2.1 ta hta
        · intro a ha b hb ta tb hta htb
          simp only [List.mem_singleton] at hb
          subst hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with (rfl | rfl) | ha_mid
          · obtain ⟨tD, htD⟩ := (mem_scheduled_iff_exists S _).mp hD_m
            exact lt_trans (hBD_lt ta tD hta htD) (hDA_lt tD tb htD htb)
          · exact hDA_lt ta tb hta htb
          · exact (hmid a ((hmem_next a).mp ha_mid) ta hta).2.2 tb htb
    · simp only [hx, ↓reduceIte] at hforced ⊢
      obtain ⟨_, hA_m, hB_m, hC_m, hD_m, hAC_lt, hDB_lt, hmid, hCD_lt⟩ := hforced
      have hA_nn := hnot_in_next (ltrA i) hblA
      have hB_nn := hnot_in_next (ltrB i) hblB
      have hC_nn := hnot_in_next (ltrC i) hblC
      have hD_nn := hnot_in_next (ltrD i) hblD
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨by simp [hAC], hnd_next, ?_⟩, by simp [hBD.symm], ?_⟩
        · intro a ha b hb heq; subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> contradiction
        · intro a ha b hb heq; subst heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases hb with rfl | rfl
          · rcases ha with (h1 | h2) | h3
            · exact hAD h1.symm
            · exact hCD h2.symm
            · exact hD_nn h3
          · rcases ha with (h1 | h2) | h3
            · exact hAB h1.symm
            · exact hBC h2
            · exact hB_nn h3
      · intro j
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmem_next,
          suffixJobs, Finset.mem_filter]
        constructor
        · rintro (((rfl | rfl) | ⟨hjS, hge⟩) | (rfl | rfl))
          · exact ⟨hA_m, by rw [hblA]⟩
          · exact ⟨hC_m, by rw [hblC]⟩
          · exact ⟨hjS, by omega⟩
          · exact ⟨hD_m, by rw [hblD]⟩
          · exact ⟨hB_m, by rw [hblB]⟩
        · rintro ⟨hjS, hge⟩
          by_cases heq : (ltrBlock j).val = k
          · have hbl : ltrBlock j = i := Fin.ext heq
            obtain ⟨i', rfl | rfl | rfl | rfl⟩ := ltrJob_cases_exists j
            all_goals
              simp only [ltrBlock_A, ltrBlock_B, ltrBlock_C, ltrBlock_D] at hbl
              subst hbl
            · exact Or.inl (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hjS, by omega⟩)
      · rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨List.pairwise_pair.mpr hAC_lt, hpw_next, ?_⟩, List.pairwise_pair.mpr hDB_lt, ?_⟩
        · intro a ha b hb ta tb hta htb
          have hb_suf : b ∈ suffixJobs S (k + 1) := (hmem_next b).mp hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact (hmid b hb_suf tb htb).1 ta hta
          · exact (hmid b hb_suf tb htb).2.1 ta hta
        · intro a ha b hb ta tb hta htb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with (rfl | rfl) | ha_mid
          · obtain ⟨tC, htC⟩ := (mem_scheduled_iff_exists S _).mp hC_m
            obtain ⟨tD, htD⟩ := (mem_scheduled_iff_exists S _).mp hD_m
            rcases hb with rfl | rfl
            · exact lt_trans (hAC_lt ta tC hta htC) (hCD_lt tC tb htC htb)
            · exact lt_trans (lt_trans (hAC_lt ta tC hta htC) (hCD_lt tC tD htC htD))
                (hDB_lt tD tb htD htb)
          · obtain ⟨tD, htD⟩ := (mem_scheduled_iff_exists S _).mp hD_m
            rcases hb with rfl | rfl
            · exact hCD_lt ta tb hta htb
            · exact lt_trans (hCD_lt ta tD hta htD) (hDB_lt tD tb htD htb)
          · have ha_suf : a ∈ suffixJobs S (k + 1) := (hmem_next a).mp ha_mid
            rcases hb with rfl | rfl
            · exact (hmid a ha_suf ta hta).2.2.1 tb htb
            · exact (hmid a ha_suf ta hta).2.2.2 tb htb

/-- Any optimal schedule for `J_x` has `ltrExpectedSeq m x` as its job sequence. -/
theorem jobSequence_eq_ltrExpectedSeq_of_isOptimal {m p : ℕ} (hp : 2 * m + 3 ≤ p)
    (x : Fin m → Bool) {S : Schedule (4 * m)} (hopt : S.IsOptimal (ltrInstance m p hp x)) :
    S.jobSequence = ltrExpectedSeq m x := by
  have hR_opt := ltrOptSchedule_isOptimal hp x
  have hS_val : S.IsValid (ltrInstance m p hp x) := (isOptimal_iff.mp hopt).1
  have hS_card : S.throughput = ltrSuffixCount m x 0 := by
    have h1 := (isOptimal_iff_optThroughput.mp hopt).2
    have h2 := (isOptimal_iff_optThroughput.mp hR_opt).2
    rw [ltrOptSchedule_throughput] at h2
    omega
  have hsuf0 : suffixJobs S 0 = S.scheduled := by
    ext j; simp [suffixJobs]
  have hcard0 : (suffixJobs S 0).card = ltrSuffixCount m x 0 := by
    rw [hsuf0]; exact hS_card
  obtain ⟨hnd, hmem, hpw⟩ := optimal_suffix_spec hp x hS_val 0 (Nat.zero_le m) hcard0
  rw [ltrExpectedSuffix_zero] at hnd hmem hpw
  rw [hsuf0] at hmem
  exact jobSequence_eq_of_pairwise hS_val hnd hmem hpw

/-- Lemma 1 (`\label{lem: opt schedule}`, `main.tex:560-605`):
For any `m`-bit string `x` and `p ≥ 2m + 3`, `R_x` is an optimal schedule for `J_x`, and every
optimal schedule `S` for `J_x` has the exact same job sequence as `R_x`. -/
theorem lemma_opt_schedule {m p : ℕ} (hp : 2 * m + 3 ≤ p) (x : Fin m → Bool) :
    (ltrOptSchedule m p x).IsOptimal (ltrInstance m p hp x) ∧
    ∀ S : Schedule (4 * m), S.IsOptimal (ltrInstance m p hp x) →
      S.jobSequence = (ltrOptSchedule m p x).jobSequence := by
  have hopt := ltrOptSchedule_isOptimal hp x
  refine ⟨hopt, fun S hS ↦ ?_⟩
  rw [jobSequence_eq_ltrExpectedSeq_of_isOptimal hp x hS,
      jobSequence_eq_ltrExpectedSeq_of_isOptimal hp x hopt]


end Papers.arxiv_cs_0410046
