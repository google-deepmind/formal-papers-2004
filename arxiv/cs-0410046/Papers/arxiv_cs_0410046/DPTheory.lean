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

public import Mathlib.Order.WithBot
public import Papers.arxiv_cs_0410046.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Theory for Section 5 and Algorithm 2 Formalization Note

Formalizes the mathematical dynamic programming table `B^k_{α, u}` of Section 5
(`sec: A Maximization Algorithm`, `main.tex:681-799`) of Chrobak, Dürr, Jawor, Kowalik, and
Kurowski, *"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"* (`arXiv:cs/0410046`).

## Main definitions

- `jobSubinstance`: the sub-instance `J^k_α = {j < k | α ≤ r_j}`.
- `dpVal`: the repaired dynamic programming recurrence `B^k_{α, u} ∈ WithTop ℤ` incorporating
  the membership guard `α ≤ r_k` (from `k ∈ J^k_α` in the text of Section 5).
- `HasGridLevel`, `HasNonnegGridLevel`: grid representation `r_i + l * p` tracking the level `l`
  needed to ensure all reachable timestamps stay inside `Θ'`.
- `dpValLiteral`, `alg2Counterexample`: literal Algorithm 2 pseudocode (`main.tex:767-786`,
  without the `α ≤ r_k` guard) and a 4-job standing-assumption instance witnessing that the
  unguarded pseudocode overcounts optimal throughput (`4` vs `3`).

## Main results

- `dpVal_sound`: any finite `dpVal inst k hk α u = ↑β` yields a valid schedule of `u` jobs from
  `J^k_α` executed in `[α + p, β]`.
- `dpVal_complete`: for any deadline-ordered instance and any valid schedule of `u` jobs from
  `J^k_α` in `[α + p, β]`, `dpVal inst k hk α u ≤ ↑β`.
- `dpVal_grid_level`: if `α` has grid level `≤ l` and `dpVal inst k hk α u = ↑β`, then `β` has
  nonnegative grid level `≤ l + u + 1`.
- `dpValLiteral_overcounts`: on `alg2Counterexample` (satisfying `StandingAssumptions`),
  `dpValLiteral` evaluates `B^4_{-3, 4} = 12 < ⊤` whereas `optThroughput = 3`.
-/

public section

namespace Papers.arxiv_cs_0410046

/-- The sub-instance `J^k_α = {j : Fin n | j.val < k ∧ α ≤ r_j}` (`main.tex:695-696`). -/
@[expose]
def jobSubinstance {n : ℕ} (inst : Instance n) (k : ℕ) (α : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j.val < k ∧ α ≤ inst.release j

/-- Membership characterization for `jobSubinstance`. -/
theorem mem_jobSubinstance_iff {n : ℕ} {inst : Instance n} {k : ℕ} {α : ℤ} {j : Fin n} :
    j ∈ jobSubinstance inst k α ↔ j.val < k ∧ α ≤ inst.release j := by
  simp [jobSubinstance]

/-- Minimum of `f x` over `x ∈ {0, ..., m}` in `WithTop ℤ`. -/
def foldMinRange (f : ℕ → WithTop ℤ) : ℕ → WithTop ℤ
  | 0 => f 0
  | m + 1 => min (foldMinRange f m) (f (m + 1))

theorem foldMinRange_le (f : ℕ → WithTop ℤ) {m x : ℕ} (hx : x ≤ m) :
    foldMinRange f m ≤ f x := by
  induction m with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; exact le_rfl
  | succ m ih =>
    unfold foldMinRange
    rcases lt_or_eq_of_le hx with hlt | rfl
    · exact le_trans (min_le_left _ _) (ih (by omega))
    · exact min_le_right _ _

theorem exists_eq_foldMinRange (f : ℕ → WithTop ℤ) (m : ℕ) :
    ∃ x ≤ m, foldMinRange f m = f x := by
  induction m with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    unfold foldMinRange
    rcases min_choice (foldMinRange f m) (f (m + 1)) with h | h
    · obtain ⟨x, hx, hfx⟩ := ih
      exact ⟨x, by omega, h.trans hfx⟩
    · exact ⟨m + 1, le_rfl, h⟩

/-- Repaired dynamic programming recurrence `B^k_{α, u} ∈ WithTop ℤ` (`main.tex:698-785`),
incorporating the guard `α ≤ r_k` ensuring `k ∈ J^k_α`. -/
def dpVal {n : ℕ} (inst : Instance n) : (k : ℕ) → k ≤ n → ℤ → ℕ → WithTop ℤ
  | 0, _, α, 0 => ((α + (inst.p : ℤ) : ℤ) : WithTop ℤ)
  | 0, _, _, _ + 1 => ⊤
  | k + 1, hk, α, 0 => ((α + (inst.p : ℤ) : ℤ) : WithTop ℤ)
  | k + 1, hk, α, u + 1 =>
    let jk : Fin n := ⟨k, by omega⟩
    let skip := dpVal inst k (by omega) α (u + 1)
    let useJob : WithTop ℤ :=
      if α ≤ inst.release jk then
        foldMinRange (fun x ↦
          match dpVal inst k (by omega) α x with
          | ⊤ => ⊤
          | (b1 : ℤ) =>
            let γ := max (inst.release jk) b1
            if γ + (inst.p : ℤ) ≤ inst.deadline jk then
              dpVal inst k (by omega) γ (u - x)
            else
              ⊤) u
      else
        ⊤
    min skip useJob

theorem dpVal_zero_u {n : ℕ} (inst : Instance n) (k : ℕ) (hk : k ≤ n) (α : ℤ) :
    dpVal inst k hk α 0 = ((α + (inst.p : ℤ) : ℤ) : WithTop ℤ) := by
  cases k <;> rfl

theorem dpVal_zero_succ {n : ℕ} (inst : Instance n) (h0 : 0 ≤ n) (α : ℤ) (u : ℕ) :
    dpVal inst 0 h0 α (u + 1) = ⊤ := by
  rfl

theorem dpVal_succ_succ {n : ℕ} (inst : Instance n) (k : ℕ) (hk : k + 1 ≤ n) (α : ℤ) (u : ℕ) :
    dpVal inst (k + 1) hk α (u + 1) =
      min (dpVal inst k (by omega) α (u + 1))
        (if α ≤ inst.release ⟨k, by omega⟩ then
          foldMinRange (fun x ↦
            match dpVal inst k (by omega) α x with
            | ⊤ => ⊤
            | (b1 : ℤ) =>
              let γ := max (inst.release ⟨k, by omega⟩) b1
              if γ + (inst.p : ℤ) ≤ inst.deadline ⟨k, by omega⟩ then
                dpVal inst k (by omega) γ (u - x)
              else
                ⊤) u
        else ⊤) := by
  rfl

/-- Every finite value `dpVal inst k hk α u = ↑β` satisfies `α + p ≤ β`. -/
theorem dpVal_ge_add_p {n : ℕ} (inst : Instance n) :
    ∀ (k : ℕ) (hk : k ≤ n) (α : ℤ) (u : ℕ) (β : ℤ),
      dpVal inst k hk α u = (β : WithTop ℤ) → α + (inst.p : ℤ) ≤ β := by
  intro k
  induction k with
  | zero =>
    intro hk α u β h
    cases u with
    | zero =>
      rw [dpVal_zero_u] at h
      exact le_of_eq (WithTop.coe_inj.mp h)
    | succ u =>
      rw [dpVal_zero_succ] at h
      exact absurd h (WithTop.top_ne_coe)
  | succ k ih =>
    intro hk α u β h
    cases u with
    | zero =>
      rw [dpVal_zero_u] at h
      exact le_of_eq (WithTop.coe_inj.mp h)
    | succ u =>
      rw [dpVal_succ_succ] at h
      rcases min_choice (dpVal inst k (by omega) α (u + 1)) _ with hmin | hmin
      · rw [hmin] at h
        exact ih (by omega) α (u + 1) β h
      · rw [hmin] at h
        split_ifs at h with hα
        · obtain ⟨x, _, hfx⟩ := exists_eq_foldMinRange _ u
          rw [hfx] at h
          cases hb1 : dpVal inst k (by omega) α x with
          | top =>
            simp only [hb1] at h
            exact absurd h WithTop.top_ne_coe
          | coe b1 =>
            simp only [hb1] at h
            split_ifs at h with hdl
            · have hb1_ge := ih (by omega) α x b1 hb1
              have hβ_ge := ih (by omega) (max (inst.release ⟨k, by omega⟩) b1) (u - x) β h
              have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
              have : b1 ≤ max (inst.release ⟨k, by omega⟩) b1 := le_max_right _ _
              omega
            · exact absurd h WithTop.top_ne_coe
        · exact absurd h WithTop.top_ne_coe

/-- Soundness of `dpVal`: if `dpVal inst k hk α u = ↑β`, there exists a valid schedule of `u` jobs
from `J^k_α` executed inside `[α + p, β]`. -/
theorem dpVal_sound {n : ℕ} (inst : Instance n) :
    ∀ (k : ℕ) (hk : k ≤ n) (α : ℤ) (u : ℕ) (β : ℤ),
      dpVal inst k hk α u = (β : WithTop ℤ) →
      ∃ S : Schedule n, S.IsValid inst ∧ S.UsesOnly (jobSubinstance inst k α) ∧
        S.InInterval inst (α + (inst.p : ℤ)) β ∧ S.throughput = u := by
  intro k
  induction k with
  | zero =>
    intro hk α u β h
    cases u with
    | zero =>
      refine ⟨Schedule.empty, isValid_empty inst, ?_, inInterval_empty inst _ _, throughput_empty⟩
      rw [usesOnly_iff, scheduled_empty]
      exact Finset.empty_subset _
    | succ u =>
      rw [dpVal_zero_succ] at h
      exact absurd h WithTop.top_ne_coe
  | succ k ih =>
    intro hk α u β h
    cases u with
    | zero =>
      refine ⟨Schedule.empty, isValid_empty inst, ?_, inInterval_empty inst _ _, throughput_empty⟩
      rw [usesOnly_iff, scheduled_empty]
      exact Finset.empty_subset _
    | succ u =>
      rw [dpVal_succ_succ] at h
      rcases min_choice (dpVal inst k (by omega) α (u + 1)) _ with hmin | hmin
      · rw [hmin] at h
        obtain ⟨S, hval, huses, hI, hth⟩ := ih (by omega) α (u + 1) β h
        refine ⟨S, hval, ?_, hI, hth⟩
        rw [usesOnly_iff] at huses ⊢
        refine huses.trans ?_
        intro j hj
        simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by omega, hj.2⟩
      · rw [hmin] at h
        split_ifs at h with hα
        · obtain ⟨x, hx_le, hfx⟩ := exists_eq_foldMinRange _ u
          rw [hfx] at h
          cases hb1 : dpVal inst k (by omega) α x with
          | top =>
            simp only [hb1] at h
            exact absurd h WithTop.top_ne_coe
          | coe b1 =>
            simp only [hb1] at h
            split_ifs at h with hdl
            · set jk : Fin n := ⟨k, by omega⟩
              set γ : ℤ := max (inst.release jk) b1
              have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
              have hb1_ge : α + (inst.p : ℤ) ≤ b1 := dpVal_ge_add_p inst k (by omega) α x b1 hb1
              have hβ_ge : γ + (inst.p : ℤ) ≤ β := dpVal_ge_add_p inst k (by omega) γ (u - x) β h
              obtain ⟨S₁, hval₁, huses₁, hI₁, hth₁⟩ := ih (by omega) α x b1 hb1
              obtain ⟨S₂, hval₂, huses₂, hI₂, hth₂⟩ := ih (by omega) γ (u - x) β h
              -- Disjointness of `S₁.scheduled`, `{jk}`, and `S₂.scheduled`.
              have hjk_not₁ : jk ∉ S₁.scheduled := by
                intro hmem
                have := (usesOnly_iff.mp huses₁) hmem
                simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and, jk] at this
                omega
              have hjk_not₂ : jk ∉ S₂.scheduled := by
                intro hmem
                have := (usesOnly_iff.mp huses₂) hmem
                simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and, jk] at this
                omega
              have hdisj₁₂ : Disjoint S₁.scheduled S₂.scheduled := by
                rw [Finset.disjoint_left]
                intro j hj₁ hj₂
                obtain ⟨t₁, ht₁⟩ := (mem_scheduled_iff_exists S₁ j).mp hj₁
                have hrel₁ := hval₁.release_le ht₁
                have hfin₁ := (inInterval_iff.mp hI₁ j t₁ ht₁).2
                have hrel₂ := (Finset.mem_filter.mp ((usesOnly_iff.mp huses₂) hj₂)).2.2
                have : b1 ≤ γ := le_max_right _ _
                omega
              -- Combine `S₁`, `(jk, γ)`, and `S₂`.
              let S : Schedule n :=
                ⟨fun j ↦ if j = jk then some γ else if (S₁.start j).isSome then S₁.start j
                  else S₂.start j⟩
              have hS_eq : ∀ j,
                  (j = jk ∧ S.start j = some γ) ∨
                  (j ∈ S₁.scheduled ∧ S.start j = S₁.start j) ∨
                  (j ∈ S₂.scheduled ∧ S.start j = S₂.start j) ∨
                  (j ≠ jk ∧ j ∉ S₁.scheduled ∧ j ∉ S₂.scheduled ∧ S.start j = none) := by
                intro j
                by_cases h1 : j = jk
                · exact Or.inl ⟨h1, by simp [S, h1]⟩
                · by_cases h2 : j ∈ S₁.scheduled
                  · have hs1 : (S₁.start j).isSome = true := (mem_scheduled_iff S₁ j).mp h2
                    exact Or.inr (Or.inl ⟨h2, by simp [S, h1, hs1]⟩)
                  · have hs1 : (S₁.start j).isSome = false := by
                      cases hst : (S₁.start j).isSome
                      · rfl
                      · exact absurd ((mem_scheduled_iff S₁ j).mpr hst) h2
                    by_cases h3 : j ∈ S₂.scheduled
                    · exact Or.inr (Or.inr (Or.inl ⟨h3, by simp [S, h1, hs1]⟩))
                    · have hs2 : S₂.start j = none := by
                        cases hst : S₂.start j with
                        | none => rfl
                        | some t => exact absurd ((mem_scheduled_iff_exists S₂ j).mpr ⟨t, hst⟩) h3
                      exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simp [S, h1, hs1, hs2]⟩))
              have hS_sched : S.scheduled = insert jk (S₁.scheduled ∪ S₂.scheduled) := by
                ext j
                rw [mem_scheduled_iff_exists, Finset.mem_insert, Finset.mem_union]
                rcases hS_eq j with ⟨rfl, hst⟩ | ⟨hj1, hst⟩ | ⟨hj2, hst⟩ | ⟨h1, h2, h3, hst⟩
                · simp [hst]
                · rw [hst, ← mem_scheduled_iff_exists]; simp [hj1]
                · rw [hst, ← mem_scheduled_iff_exists]; simp [hj2]
                · simp [hst, h1, h2, h3]
              have hS_val : S.IsValid inst := by
                rw [isValid_iff]
                refine ⟨?_, ?_⟩
                · intro j t ht
                  rcases hS_eq j with ⟨rfl, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩ | ⟨_, _, _, hst⟩
                  · rw [hst] at ht; cases ht
                    exact ⟨le_max_left _ _, hdl⟩
                  · rw [hst] at ht; exact (isValid_iff.mp hval₁).1 j t ht
                  · rw [hst] at ht; exact (isValid_iff.mp hval₂).1 j t ht
                  · rw [hst] at ht; cases ht
                · intro i j ti tj hne hi hj
                  have hI_of : ∀ a ta, S.start a = some ta →
                      (a = jk ∧ ta = γ) ∨
                      (a ∈ S₁.scheduled ∧ S₁.start a = some ta ∧ ta + (inst.p : ℤ) ≤ γ) ∨
                      (a ∈ S₂.scheduled ∧ S₂.start a = some ta ∧ γ + (inst.p : ℤ) ≤ ta) := by
                    intro a ta ha
                    rcases hS_eq a with ⟨rfl, hst⟩ | ⟨ha1, hst⟩ | ⟨ha2, hst⟩ | ⟨_, _, _, hst⟩
                    · rw [hst] at ha; cases ha; exact Or.inl ⟨rfl, rfl⟩
                    · rw [hst] at ha
                      have hfin := (inInterval_iff.mp hI₁ a ta ha).2
                      have : b1 ≤ γ := le_max_right _ _
                      exact Or.inr (Or.inl ⟨ha1, ha, by omega⟩)
                    · rw [hst] at ha
                      have hst2 := (inInterval_iff.mp hI₂ a ta ha).1
                      exact Or.inr (Or.inr ⟨ha2, ha, hst2⟩)
                    · rw [hst] at ha; cases ha
                  rcases hI_of i ti hi with ⟨rfl, rfl⟩ | ⟨_, hi1, hfin1⟩ | ⟨_, hi2, hst2⟩ <;>
                    rcases hI_of j tj hj with ⟨rfl, rfl⟩ | ⟨_, hj1, hfinj1⟩ | ⟨_, hj2, hstj2⟩
                  · exact absurd rfl hne
                  · exact Or.inr hfinj1
                  · exact Or.inl hstj2
                  · exact Or.inl hfin1
                  · exact hval₁.nonoverlap hne hi1 hj1
                  · exact Or.inl (by omega)
                  · exact Or.inr hst2
                  · exact Or.inr (by omega)
                  · exact hval₂.nonoverlap hne hi2 hj2
              have hS_uses : S.UsesOnly (jobSubinstance inst (k + 1) α) := by
                rw [usesOnly_iff, hS_sched]
                intro j hj
                simp only [Finset.mem_insert, Finset.mem_union] at hj
                simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hj with rfl | hj1 | hj2
                · exact ⟨by simp [jk], hα⟩
                · have h1 := Finset.mem_filter.mp ((usesOnly_iff.mp huses₁) hj1)
                  exact ⟨by omega, h1.2.2⟩
                · have h2 := Finset.mem_filter.mp ((usesOnly_iff.mp huses₂) hj2)
                  have : b1 ≤ γ := le_max_right _ _
                  exact ⟨by omega, by omega⟩
              have hS_I : S.InInterval inst (α + (inst.p : ℤ)) β := by
                rw [inInterval_iff]
                intro j t ht
                rcases hS_eq j with ⟨rfl, hst⟩ | ⟨_, hst⟩ | ⟨_, hst⟩ | ⟨_, _, _, hst⟩
                · rw [hst] at ht; cases ht
                  have : b1 ≤ γ := le_max_right _ _
                  exact ⟨by omega, hβ_ge⟩
                · rw [hst] at ht
                  have ⟨h1, h2⟩ := inInterval_iff.mp hI₁ j t ht
                  have : b1 ≤ γ := le_max_right _ _
                  exact ⟨h1, by omega⟩
                · rw [hst] at ht
                  have ⟨h1, h2⟩ := inInterval_iff.mp hI₂ j t ht
                  have : b1 ≤ γ := le_max_right _ _
                  exact ⟨by omega, h2⟩
                · rw [hst] at ht; cases ht
              have hS_th : S.throughput = u + 1 := by
                rw [throughput_eq_card, hS_sched, Finset.card_insert_of_notMem,
                  Finset.card_union_of_disjoint hdisj₁₂, ← throughput_eq_card, ← throughput_eq_card]
                · rw [hth₁, hth₂]
                  omega
                · simp [hjk_not₁, hjk_not₂]
              exact ⟨S, hS_val, hS_uses, hS_I, hS_th⟩
            · exact absurd h WithTop.top_ne_coe
        · exact absurd h WithTop.top_ne_coe

/-- Completeness of `dpVal`: on any deadline-ordered instance, for any valid schedule `S` of `u`
jobs from `J^k_α` executed in `[α + p, β]` (with `α + p ≤ β`), we have
`dpVal inst k hk α u ≤ ↑β`. -/
theorem dpVal_complete {n : ℕ} {inst : Instance n} (hmono : inst.IsDeadlineOrdered) :
    ∀ (k : ℕ) (hk : k ≤ n) (α β : ℤ) (u : ℕ) (S : Schedule n),
      α + (inst.p : ℤ) ≤ β →
      S.IsValid inst → S.UsesOnly (jobSubinstance inst k α) →
      S.InInterval inst (α + (inst.p : ℤ)) β → S.throughput = u →
      dpVal inst k hk α u ≤ (β : WithTop ℤ) := by
  intro k
  induction k with
  | zero =>
    intro hk α β u S hαβ _ huses _ hth
    have hemp : S.scheduled = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      have := Finset.mem_filter.mp ((usesOnly_iff.mp huses) hj)
      omega
    have hu0 : u = 0 := by
      rw [← hth, throughput_eq_card, hemp, Finset.card_empty]
    subst hu0
    rw [dpVal_zero_u]
    exact WithTop.coe_le_coe.mpr hαβ
  | succ k ih =>
    intro hk α β u S hαβ hval huses hI hth
    cases u with
    | zero =>
      rw [dpVal_zero_u]
      exact WithTop.coe_le_coe.mpr hαβ
    | succ u =>
      -- Convert `S` to an earliest-deadline `(c2)` schedule `S'` with the same scheduled job set.
      obtain ⟨S', hval', hI', hsched', hed'⟩ := exists_earliestDeadline_of_isValid hmono hval hI
      have huses' : S'.UsesOnly (jobSubinstance inst (k + 1) α) := by
        rw [usesOnly_iff, hsched']; exact usesOnly_iff.mp huses
      have hth' : S'.throughput = u + 1 := by
        rw [throughput_eq_card, hsched', ← throughput_eq_card]; exact hth
      set jk : Fin n := ⟨k, by omega⟩
      rw [dpVal_succ_succ]
      by_cases hjk : jk ∈ S'.scheduled
      · -- Case `jk ∈ S'`: split `S' \ {jk}` into jobs before `jk` and jobs after `jk`.
        obtain ⟨tk, htk⟩ := (mem_scheduled_iff_exists S' jk).mp hjk
        have hα_rk : α ≤ inst.release jk :=
          (Finset.mem_filter.mp ((usesOnly_iff.mp huses') hjk)).2.2
        have htk_I := inInterval_iff.mp hI' jk tk htk
        have hrk_tk : inst.release jk ≤ tk := hval'.release_le htk
        have hdk_tk : tk + (inst.p : ℤ) ≤ inst.deadline jk := hval'.finish_le_deadline htk
        let S₁ : Schedule n :=
          ⟨fun j ↦ match S'.start j with
            | some t => if t < tk then some t else none
            | none => none⟩
        let S₂ : Schedule n :=
          ⟨fun j ↦ match S'.start j with
            | some t => if tk < t then some t else none
            | none => none⟩
        have hS₁_start : ∀ j t, S₁.start j = some t ↔ S'.start j = some t ∧ t < tk := by
          intro j t
          dsimp only [S₁]
          cases hst : S'.start j with
          | none => simp
          | some t' =>
            by_cases hlt : t' < tk
            · simp only [hlt, ↓reduceIte, Option.some.injEq]
              exact ⟨fun h ↦ ⟨h, h ▸ hlt⟩, fun h ↦ h.1⟩
            · simp only [hlt, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and]
              rintro rfl; exact hlt
        have hS₂_start : ∀ j t, S₂.start j = some t ↔ S'.start j = some t ∧ tk < t := by
          intro j t
          dsimp only [S₂]
          cases hst : S'.start j with
          | none => simp
          | some t' =>
            by_cases hlt : tk < t'
            · simp only [hlt, ↓reduceIte, Option.some.injEq]
              exact ⟨fun h ↦ ⟨h, h ▸ hlt⟩, fun h ↦ h.1⟩
            · simp only [hlt, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and]
              rintro rfl; exact hlt
        have hS₁_val : S₁.IsValid inst := by
          rw [isValid_iff]
          refine ⟨fun j t hj ↦ (isValid_iff.mp hval').1 j t ((hS₁_start j t).mp hj).1,
            fun i j ti tj hne hi hj ↦
              (isValid_iff.mp hval').2 i j ti tj hne ((hS₁_start i ti).mp hi).1
                ((hS₁_start j tj).mp hj).1⟩
        have hS₂_val : S₂.IsValid inst := by
          rw [isValid_iff]
          refine ⟨fun j t hj ↦ (isValid_iff.mp hval').1 j t ((hS₂_start j t).mp hj).1,
            fun i j ti tj hne hi hj ↦
              (isValid_iff.mp hval').2 i j ti tj hne ((hS₂_start i ti).mp hi).1
                ((hS₂_start j tj).mp hj).1⟩
        have hS₁_uses : S₁.UsesOnly (jobSubinstance inst k α) := by
          rw [usesOnly_iff]
          intro j hj
          obtain ⟨t, ht⟩ := (mem_scheduled_iff_exists S₁ j).mp hj
          obtain ⟨ht', hlt⟩ := (hS₁_start j t).mp ht
          have hmem' : j ∈ jobSubinstance inst (k + 1) α :=
            (usesOnly_iff.mp huses') ((mem_scheduled_iff_exists S' j).mpr ⟨t, ht'⟩)
          have hne : j ≠ jk := by
            intro heq; subst heq; rw [htk] at ht'; cases ht'; omega
          simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and] at hmem' ⊢
          have : j.val ≠ k := fun hv ↦ hne (Fin.ext hv)
          exact ⟨by omega, hmem'.2⟩
        have hS₁_I : S₁.InInterval inst (α + (inst.p : ℤ)) tk := by
          rw [inInterval_iff]
          intro j t ht
          obtain ⟨ht', hlt⟩ := (hS₁_start j t).mp ht
          exact ⟨(inInterval_iff.mp hI' j t ht').1, hval'.lt_add_p_le ht' htk hlt⟩
        have hpart : S'.scheduled = insert jk (S₁.scheduled ∪ S₂.scheduled) := by
          ext j
          simp only [mem_scheduled_iff_exists, Finset.mem_insert, Finset.mem_union,
            hS₁_start, hS₂_start]
          constructor
          · rintro ⟨t, ht⟩
            rcases lt_trichotomy t tk with hlt | rfl | hgt
            · exact Or.inr (Or.inl ⟨t, ht, hlt⟩)
            · exact Or.inl (hval'.eq_of_start_eq ht htk)
            · exact Or.inr (Or.inr ⟨t, ht, hgt⟩)
          · rintro (rfl | ⟨t, ht, _⟩ | ⟨t, ht, _⟩)
            · exact ⟨tk, htk⟩
            · exact ⟨t, ht⟩
            · exact ⟨t, ht⟩
        have hdisj₁₂ : Disjoint S₁.scheduled S₂.scheduled := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          obtain ⟨t1, ht1⟩ := (mem_scheduled_iff_exists S₁ j).mp hj1
          obtain ⟨t2, ht2⟩ := (mem_scheduled_iff_exists S₂ j).mp hj2
          obtain ⟨h1', hlt1⟩ := (hS₁_start j t1).mp ht1
          obtain ⟨h2', hlt2⟩ := (hS₂_start j t2).mp ht2
          rw [h1'] at h2'; cases h2'; omega
        have hjk_not₁ : jk ∉ S₁.scheduled := by
          intro hj1
          obtain ⟨t, ht⟩ := (mem_scheduled_iff_exists S₁ jk).mp hj1
          obtain ⟨ht', hlt⟩ := (hS₁_start jk t).mp ht
          rw [htk] at ht'; cases ht'; omega
        have hjk_not₂ : jk ∉ S₂.scheduled := by
          intro hj2
          obtain ⟨t, ht⟩ := (mem_scheduled_iff_exists S₂ jk).mp hj2
          obtain ⟨ht', hlt⟩ := (hS₂_start jk t).mp ht
          rw [htk] at ht'; cases ht'; omega
        set x : ℕ := S₁.throughput
        set y : ℕ := S₂.throughput
        have hxy : x + y = u := by
          have hcard := hth'
          rw [throughput_eq_card, hpart,
            Finset.card_insert_of_notMem (by simp [hjk_not₁, hjk_not₂]),
            Finset.card_union_of_disjoint hdisj₁₂, ← throughput_eq_card,
            ← throughput_eq_card] at hcard
          omega
        have hx_le : x ≤ u := by omega
        have hy_eq : u - x = y := by omega
        -- Apply IH to `S₁` to bound `dpVal inst k _ α x ≤ ↑tk`.
        have hb1_le : dpVal inst k (by omega) α x ≤ (tk : WithTop ℤ) :=
          ih (by omega) α tk x S₁ htk_I.1 hS₁_val hS₁_uses hS₁_I rfl
        cases hb1 : dpVal inst k (by omega) α x with
        | top =>
          rw [hb1] at hb1_le
          exact absurd hb1_le (not_le_of_gt (WithTop.coe_lt_top tk))
        | coe b1 =>
          rw [hb1] at hb1_le
          have hb1_tk : b1 ≤ tk := WithTop.coe_le_coe.mp hb1_le
          set γ : ℤ := max (inst.release jk) b1
          have hγ_tk : γ ≤ tk := max_le hrk_tk hb1_tk
          have hγ_dl : γ + (inst.p : ℤ) ≤ inst.deadline jk := by omega
          -- Check `S₂` uses only jobs in `J^k_γ` (using earliest-deadline `(c2)`) and fits in
          -- `[γ + p, β]`.
          have hS₂_uses : S₂.UsesOnly (jobSubinstance inst k γ) := by
            rw [usesOnly_iff]
            intro j hj
            obtain ⟨t, ht⟩ := (mem_scheduled_iff_exists S₂ j).mp hj
            obtain ⟨ht', hgt⟩ := (hS₂_start j t).mp ht
            have hmem' : j ∈ jobSubinstance inst (k + 1) α :=
              (usesOnly_iff.mp huses') ((mem_scheduled_iff_exists S' j).mpr ⟨t, ht'⟩)
            have hne : j ≠ jk := by
              intro heq; subst heq; rw [htk] at ht'; cases ht'; omega
            simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and] at hmem' ⊢
            have hj_lt_k : j.val < k := by
              have : j.val ≠ k := fun hv ↦ hne (Fin.ext hv)
              omega
            have hjk_not_lt : ¬ (jk < j) := by
              change ¬ (k < j.val); omega
            have hrel_gt : tk < inst.release j :=
              (isEarliestDeadline_iff.mp hed' jk j tk t htk ht' hgt).resolve_right hjk_not_lt
            exact ⟨hj_lt_k, by omega⟩
          have hS₂_I : S₂.InInterval inst (γ + (inst.p : ℤ)) β := by
            rw [inInterval_iff]
            intro j t ht
            obtain ⟨ht', hgt⟩ := (hS₂_start j t).mp ht
            have hgap := hval'.lt_add_p_le htk ht' hgt
            exact ⟨by omega, (inInterval_iff.mp hI' j t ht').2⟩
          have hγ_β : γ + (inst.p : ℤ) ≤ β := by omega
          have hβ_le : dpVal inst k (by omega) γ y ≤ (β : WithTop ℤ) :=
            ih (by omega) γ β y S₂ hγ_β hS₂_val hS₂_uses hS₂_I rfl
          refine le_trans (min_le_right _ _) ?_
          dsimp only [jk] at hα_rk
          simp only [hα_rk, ↓reduceIte]
          refine le_trans (foldMinRange_le _ hx_le) ?_
          simp only [hb1, hy_eq]
          change (if γ + (inst.p : ℤ) ≤ inst.deadline jk then
            dpVal inst k (by omega) γ y else ⊤) ≤ _
          simp only [hγ_dl, ↓reduceIte]
          exact hβ_le
      · -- Case `jk ∉ S'`: apply IH directly to `S'` on `J^k_α`.
        refine le_trans (min_le_left _ _) ?_
        have huses_prev : S'.UsesOnly (jobSubinstance inst k α) := by
          rw [usesOnly_iff]
          intro j hj
          have hmem := (usesOnly_iff.mp huses') hj
          have hne : j ≠ jk := fun heq ↦ hjk (heq ▸ hj)
          simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
          have : j.val ≠ k := fun hv ↦ hne (Fin.ext hv)
          exact ⟨by omega, hmem.2⟩
        exact ih (by omega) α β (u + 1) S' hαβ hval' huses_prev hI' hth'

/-- Completeness of `dpVal` for positive throughput `0 < u` (where `α + p ≤ β` is automatic). -/
theorem dpVal_complete_pos {n : ℕ} {inst : Instance n} (hmono : inst.IsDeadlineOrdered)
    {k : ℕ} (hk : k ≤ n) {α β : ℤ} {u : ℕ} (hu : 0 < u) {S : Schedule n}
    (hval : S.IsValid inst) (huses : S.UsesOnly (jobSubinstance inst k α))
    (hI : S.InInterval inst (α + (inst.p : ℤ)) β) (hth : S.throughput = u) :
    dpVal inst k hk α u ≤ (β : WithTop ℤ) := by
  have hne : S.scheduled.Nonempty :=
    Finset.card_pos.mp (by rw [← throughput_eq_card, hth]; exact hu)
  obtain ⟨j, hj⟩ := hne
  obtain ⟨t, ht⟩ := (mem_scheduled_iff_exists S j).mp hj
  have ⟨h1, h2⟩ := inInterval_iff.mp hI j t ht
  have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
  exact dpVal_complete hmono k hk α β u S (by omega) hval huses hI hth

/-! ### Grid Representation and Level Invariant -/

/-- `z` has the form `r_i + l * p` with `-1 ≤ l ≤ lMax`. -/
def HasGridLevel {n : ℕ} (inst : Instance n) (z : ℤ) (lMax : ℤ) : Prop :=
  ∃ (i : Fin n) (l : ℤ), -1 ≤ l ∧ l ≤ lMax ∧ z = inst.release i + l * (inst.p : ℤ)

/-- `z` has the form `r_i + l * p` with `0 ≤ l ≤ lMax`. -/
def HasNonnegGridLevel {n : ℕ} (inst : Instance n) (z : ℤ) (lMax : ℤ) : Prop :=
  ∃ (i : Fin n) (l : ℤ), 0 ≤ l ∧ l ≤ lMax ∧ z = inst.release i + l * (inst.p : ℤ)

/-- Unfolded characterization of `HasGridLevel`. -/
theorem hasGridLevel_iff {n : ℕ} {inst : Instance n} {z lMax : ℤ} :
    HasGridLevel inst z lMax ↔
      ∃ (i : Fin n) (l : ℤ), -1 ≤ l ∧ l ≤ lMax ∧ z = inst.release i + l * (inst.p : ℤ) :=
  Iff.rfl

/-- Unfolded characterization of `HasNonnegGridLevel`. -/
theorem hasNonnegGridLevel_iff {n : ℕ} {inst : Instance n} {z lMax : ℤ} :
    HasNonnegGridLevel inst z lMax ↔
      ∃ (i : Fin n) (l : ℤ), 0 ≤ l ∧ l ≤ lMax ∧ z = inst.release i + l * (inst.p : ℤ) :=
  Iff.rfl

/-- Every release time `r_j` has grid level `≤ l` whenever `0 ≤ l`. -/
theorem hasGridLevel_of_release {n : ℕ} (inst : Instance n) (j : Fin n) {l : ℤ} (hl : 0 ≤ l) :
    HasGridLevel inst (inst.release j) l :=
  ⟨j, 0, by omega, hl, by simp⟩

/-- Every shifted release time `r_j - p` has grid level `-1`. -/
theorem hasGridLevel_sub_p {n : ℕ} (inst : Instance n) (j : Fin n) :
    HasGridLevel inst (inst.release j - (inst.p : ℤ)) (-1) :=
  ⟨j, -1, le_rfl, le_rfl, by ring⟩

theorem HasNonnegGridLevel.toGridLevel {n : ℕ} {inst : Instance n} {z lMax : ℤ}
    (h : HasNonnegGridLevel inst z lMax) : HasGridLevel inst z lMax := by
  obtain ⟨i, l, hl0, hle, hz⟩ := h
  exact ⟨i, l, by omega, hle, hz⟩

/-- Level invariant of `dpVal`: whenever `α` has grid level `≤ l` and `dpVal inst k hk α u = ↑β`,
`β` has a nonnegative grid level `≤ l + u + 1`. Consequently, starting from `α₀ = r_min - p`
(level `-1`), every reachable timestamp in the DP lies in `Θ' = {r_i + l p | -1 ≤ l ≤ n}`. -/
theorem dpVal_grid_level {n : ℕ} (inst : Instance n) :
    ∀ (k : ℕ) (hk : k ≤ n) (α : ℤ) (l : ℤ) (u : ℕ) (β : ℤ),
      HasGridLevel inst α l →
      dpVal inst k hk α u = (β : WithTop ℤ) →
      HasNonnegGridLevel inst β (l + (u : ℤ) + 1) := by
  intro k
  induction k with
  | zero =>
    intro hk α l u β ⟨i, l', hl'1, hl'2, hα⟩ hdp
    cases u with
    | zero =>
      rw [dpVal_zero_u] at hdp
      have hβ : β = α + (inst.p : ℤ) := (WithTop.coe_inj.mp hdp).symm
      refine ⟨i, l' + 1, by omega, by omega, ?_⟩
      rw [hβ, hα]; ring
    | succ u =>
      rw [dpVal_zero_succ] at hdp
      exact absurd hdp WithTop.top_ne_coe
  | succ k ih =>
    intro hk α l u β hα hdp
    cases u with
    | zero =>
      obtain ⟨i, l', hl'1, hl'2, hα_eq⟩ := hα
      rw [dpVal_zero_u] at hdp
      have hβ : β = α + (inst.p : ℤ) := (WithTop.coe_inj.mp hdp).symm
      refine ⟨i, l' + 1, by omega, by omega, ?_⟩
      rw [hβ, hα_eq]; ring
    | succ u =>
      rw [dpVal_succ_succ] at hdp
      rcases min_choice (dpVal inst k (by omega) α (u + 1)) _ with hmin | hmin
      · rw [hmin] at hdp
        exact ih (by omega) α l (u + 1) β hα hdp
      · rw [hmin] at hdp
        split_ifs at hdp with hα_rk
        · obtain ⟨x, hx_le, hfx⟩ := exists_eq_foldMinRange _ u
          rw [hfx] at hdp
          cases hb1 : dpVal inst k (by omega) α x with
          | top =>
            simp only [hb1] at hdp
            exact absurd hdp WithTop.top_ne_coe
          | coe b1 =>
            simp only [hb1] at hdp
            split_ifs at hdp with hdl
            · have hb1_lvl : HasNonnegGridLevel inst b1 (l + (x : ℤ) + 1) :=
                ih (by omega) α l x b1 hα hb1
              obtain ⟨_, l', hl'1, hl'2, _⟩ := hα
              set jk : Fin n := ⟨k, by omega⟩
              set γ : ℤ := max (inst.release jk) b1
              have hγ_lvl : HasNonnegGridLevel inst γ (l + (x : ℤ) + 1) := by
                rcases max_choice (inst.release jk) b1 with hmax | hmax
                · refine ⟨jk, 0, le_rfl, by omega, ?_⟩
                  dsimp only [γ]; rw [hmax]; simp
                · dsimp only [γ]; rw [hmax]; exact hb1_lvl
              have hβ_lvl := ih (by omega) γ (l + (x : ℤ) + 1) (u - x) β hγ_lvl.toGridLevel hdp
              obtain ⟨i', l'', hl''0, hl''le, hβ_eq⟩ := hβ_lvl
              refine ⟨i', l'', hl''0, ?_, hβ_eq⟩
              have hux : ((u - x : ℕ) : ℤ) = (u : ℤ) - (x : ℤ) := Int.ofNat_sub hx_le
              push_cast at hl''le ⊢
              omega
            · exact absurd hdp WithTop.top_ne_coe
        · exact absurd hdp WithTop.top_ne_coe

/-- Characterization of optimal throughput via `dpVal` at `α₀ = r_min - p` (`main.tex:790-793`):
for any nonempty deadline-ordered instance and `α₀ = r_min - p` (where `∀ j, r_min ≤ r_j`),
`dpVal inst n le_rfl α₀ u ≠ ⊤` holds iff there exists a valid schedule of throughput `u`. -/
theorem dpVal_ne_top_iff_exists_schedule {n : ℕ} {inst : Instance n}
    (hmono : inst.IsDeadlineOrdered) {rMin : ℤ} (hrMin : ∀ j : Fin n, rMin ≤ inst.release j)
    (u : ℕ) :
    dpVal inst n le_rfl (rMin - (inst.p : ℤ)) u ≠ ⊤ ↔
      ∃ S : Schedule n, S.IsValid inst ∧ S.throughput = u := by
  have hsub_all : jobSubinstance inst n (rMin - (inst.p : ℤ)) = Finset.univ := by
    ext j
    simp only [jobSubinstance, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hp_pos : (0 : ℤ) < inst.p := Int.natCast_pos.mpr inst.p_pos
    exact ⟨j.isLt, by linarith [hrMin j]⟩
  constructor
  · intro hne
    cases hdp : dpVal inst n le_rfl (rMin - (inst.p : ℤ)) u with
    | top => exact absurd hdp hne
    | coe β =>
      obtain ⟨S, hval, _, _, hth⟩ := dpVal_sound inst n le_rfl (rMin - (inst.p : ℤ)) u β hdp
      exact ⟨S, hval, hth⟩
  · rintro ⟨S, hval, hth⟩
    cases u with
    | zero =>
      rw [dpVal_zero_u]
      exact WithTop.coe_ne_top
    | succ u =>
      have hex_b : ∃ β : ℤ, S.InInterval inst ((rMin - (inst.p : ℤ)) + (inst.p : ℤ)) β := by
        by_cases hneS : S.scheduled.Nonempty
        · refine ⟨(S.scheduled.sup' hneS fun j ↦ (S.start j).getD 0) + (inst.p : ℤ), ?_⟩
          rw [inInterval_iff]
          intro j t hj
          have hrel := hval.release_le hj
          have h1 := hrMin j
          have hj_mem : j ∈ S.scheduled := (mem_scheduled_iff_exists S j).mpr ⟨t, hj⟩
          have hsup : (S.start j).getD 0 ≤ S.scheduled.sup' hneS fun k ↦ (S.start k).getD 0 :=
            Finset.le_sup' (fun k ↦ (S.start k).getD 0) hj_mem
          simp only [hj, Option.getD_some] at hsup
          exact ⟨by omega, by omega⟩
        · refine ⟨rMin, ?_⟩
          rw [inInterval_iff]
          intro j t hj
          exact absurd ⟨j, (mem_scheduled_iff_exists S j).mpr ⟨t, hj⟩⟩ hneS
      obtain ⟨β, hI⟩ := hex_b
      have huses : S.UsesOnly (jobSubinstance inst n (rMin - (inst.p : ℤ))) := by
        rw [usesOnly_iff, hsub_all]
        exact Finset.subset_univ _
      have hle := dpVal_complete_pos hmono le_rfl (Nat.succ_pos u) hval huses hI hth
      intro htop
      rw [htop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top β) hle

/-! ### Formalization Note Witness: Literal Algorithm 2 Pseudocode (`main.tex:767-786`) -/

/-- Literal recurrence of Algorithm 2 (`main.tex:767-786`), omitting the membership guard
`α ≤ r_k` (`k ∈ J^k_α`). -/
def dpValLiteral {n : ℕ} (inst : Instance n) : (k : ℕ) → k ≤ n → ℤ → ℕ → WithTop ℤ
  | 0, _, α, 0 => ((α + (inst.p : ℤ) : ℤ) : WithTop ℤ)
  | 0, _, _, _ + 1 => ⊤
  | k + 1, hk, α, 0 => ((α + (inst.p : ℤ) : ℤ) : WithTop ℤ)
  | k + 1, hk, α, u + 1 =>
    let jk : Fin n := ⟨k, by omega⟩
    let skip := dpValLiteral inst k (by omega) α (u + 1)
    let useJob : WithTop ℤ :=
      foldMinRange (fun x ↦
        match dpValLiteral inst k (by omega) α x with
        | ⊤ => ⊤
        | (b1 : ℤ) =>
          let γ := max (inst.release jk) b1
          if γ + (inst.p : ℤ) ≤ inst.deadline jk then
            dpValLiteral inst k (by omega) γ (u - x)
          else
            ⊤) u
    min skip useJob

/-- 4-job standing-assumption instance witnessing that literal Algorithm 2 (`main.tex:767-786`,
without the `α ≤ r_k` guard) overcounts optimal throughput: `p = 3`,
`(r, d) = [(0, 12), (9, 12), (9, 12), (0, 12)]`. -/
@[expose]
def alg2Counterexample : Instance 4 where
  p := 3
  p_pos := by omega
  release
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 9
    | ⟨2, _⟩ => 9
    | ⟨3, _⟩ => 0
  deadline _ := 12

/-- `alg2Counterexample` satisfies all Section 2 standing assumptions. -/
theorem alg2Counterexample_standing : alg2Counterexample.StandingAssumptions := by
  rw [standingAssumptions_iff, isDeadlineOrdered_iff, isFeasiblyBounded_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j _; simp [alg2Counterexample]
  · intro j; fin_cases j <;> simp [alg2Counterexample]
  · intro j; fin_cases j <;> simp [alg2Counterexample]
  · intro _; exact ⟨⟨0, by omega⟩, rfl⟩

/-- The true optimal throughput of `alg2Counterexample` is `3` (jobs `1` and `2` both require the
exact interval `[9, 12]` and cannot both be scheduled). -/
theorem alg2Counterexample_optThroughput : alg2Counterexample.optThroughput = 3 := by
  let S3 : Schedule 4 :=
    ⟨fun
      | ⟨0, _⟩ => some 0
      | ⟨1, _⟩ => some 9
      | ⟨2, _⟩ => none
      | ⟨3, _⟩ => some 3⟩
  have hS3_val : S3.IsValid alg2Counterexample := by
    rw [isValid_iff]
    refine ⟨?_, ?_⟩
    · intro j t hj
      fin_cases j <;> simp [S3, alg2Counterexample] at hj ⊢ <;> omega
    · intro i j ti tj hne hi hj
      fin_cases i <;> fin_cases j <;>
        simp [S3, alg2Counterexample] at hne hi hj ⊢ <;> omega
  have hS3_th : S3.throughput = 3 := by decide
  have hle3 : ∀ S : Schedule 4, S.IsValid alg2Counterexample → S.throughput ≤ 3 := by
    intro S hS
    by_contra hgt
    push Not at hgt
    have h4 : S.scheduled.card = 4 := by
      have := throughput_le S
      rw [throughput_eq_card] at hgt this
      omega
    have hall : S.scheduled = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h4)
    have h1_mem : (⟨1, by omega⟩ : Fin 4) ∈ S.scheduled := by rw [hall]; exact Finset.mem_univ _
    have h2_mem : (⟨2, by omega⟩ : Fin 4) ∈ S.scheduled := by rw [hall]; exact Finset.mem_univ _
    obtain ⟨t1, ht1⟩ := (mem_scheduled_iff_exists S _).mp h1_mem
    obtain ⟨t2, ht2⟩ := (mem_scheduled_iff_exists S _).mp h2_mem
    have hr1 := hS.release_le ht1
    have hd1 := hS.finish_le_deadline ht1
    have hr2 := hS.release_le ht2
    have hd2 := hS.finish_le_deadline ht2
    simp only [alg2Counterexample] at hr1 hd1 hr2 hd2
    have hne : (⟨1, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
    rcases hS.nonoverlap hne ht1 ht2 with h | h <;> (simp only [alg2Counterexample] at h; omega)
  have hopt : S3.IsOptimal alg2Counterexample := by
    rw [isOptimal_iff]
    refine ⟨hS3_val, fun S hS ↦ ?_⟩
    rw [hS3_th]; exact hle3 S hS
  have h := (isOptimal_iff_optThroughput.mp hopt).2
  rw [hS3_th] at h
  exact h.symm

/-- Discrepancy witness (`## Formalization Notes`): without the `α ≤ r_k` guard, literal
Algorithm 2 computes `B^4_{-3, 4} = 12 < ⊤` on `alg2Counterexample` (by reusing job `0` both
before and after job `3`), reporting throughput `4` whereas `optThroughput = 3`. -/
theorem dpValLiteral_overcounts :
    dpValLiteral alg2Counterexample 4 le_rfl (-3) 4 ≤ ((12 : ℤ) : WithTop ℤ) ∧
    alg2Counterexample.optThroughput = 3 := by
  refine ⟨?_, alg2Counterexample_optThroughput⟩
  have h1_m3 : dpValLiteral alg2Counterexample 1 (by omega) (-3) 1 ≤ ((3 : ℤ) : WithTop ℤ) := by
    refine le_trans (min_le_right _ _) ?_
    refine le_trans (foldMinRange_le _ (x := 0) le_rfl) ?_
    simp [dpValLiteral, alg2Counterexample]
  have h1_3 : dpValLiteral alg2Counterexample 1 (by omega) 3 1 ≤ ((9 : ℤ) : WithTop ℤ) := by
    refine le_trans (min_le_right _ _) ?_
    refine le_trans (foldMinRange_le _ (x := 0) le_rfl) ?_
    simp [dpValLiteral, alg2Counterexample]
  have h1_3_eq : ∃ b1 : ℤ, dpValLiteral alg2Counterexample 1 (by omega) 3 1 = (b1 : WithTop ℤ) ∧
      b1 ≤ 9 := by
    cases h : dpValLiteral alg2Counterexample 1 (by omega) 3 1 with
    | top => rw [h] at h1_3; exact absurd h1_3 (not_le_of_gt (WithTop.coe_lt_top 9))
    | coe b1 => rw [h] at h1_3; exact ⟨b1, rfl, WithTop.coe_le_coe.mp h1_3⟩
  obtain ⟨b1, hb1_eq, hb1_le⟩ := h1_3_eq
  have h2_3 : dpValLiteral alg2Counterexample 2 (by omega) 3 2 ≤ ((12 : ℤ) : WithTop ℤ) := by
    refine le_trans (min_le_right _ _) ?_
    refine le_trans (foldMinRange_le _ (x := 1) le_rfl) ?_
    simp only [hb1_eq, Nat.sub_self]
    have hmax : max (alg2Counterexample.release ⟨1, by omega⟩) b1 = 9 := by
      simp only [alg2Counterexample]; exact max_eq_left hb1_le
    rw [hmax]
    simp [dpValLiteral, alg2Counterexample]
  have h3_m3 : dpValLiteral alg2Counterexample 3 (by omega) (-3) 1 ≤ ((3 : ℤ) : WithTop ℤ) :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h1_m3)
  have h3_3 : dpValLiteral alg2Counterexample 3 (by omega) 3 2 ≤ ((12 : ℤ) : WithTop ℤ) :=
    le_trans (min_le_left _ _) h2_3
  have h3_m3_eq : ∃ b0 : ℤ,
      dpValLiteral alg2Counterexample 3 (by omega) (-3) 1 = (b0 : WithTop ℤ) ∧ b0 = 3 := by
    -- Compute exact value `b0 = 3`.
    have hge : ((3 : ℤ) : WithTop ℤ) ≤ dpValLiteral alg2Counterexample 3 (by omega) (-3) 1 := by
      simp only [dpValLiteral, foldMinRange, alg2Counterexample, Nat.sub_zero,
        Int.reduceNeg, Nat.cast_ofNat, le_min_iff, le_top, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        (simp only [WithTop.coe_ofNat, Int.reduceNeg, neg_add_cancel, Nat.ofNat_nonneg,
          sup_of_le_left, Int.reduceAdd, le_refl, ↓reduceIte]; decide)
    have heq : dpValLiteral alg2Counterexample 3 (by omega) (-3) 1 = ((3 : ℤ) : WithTop ℤ) :=
      le_antisymm h3_m3 hge
    exact ⟨3, heq, rfl⟩
  obtain ⟨b0, hb0_eq, rfl⟩ := h3_m3_eq
  refine le_trans (min_le_right _ _) ?_
  refine le_trans (foldMinRange_le _ (m := 3) (x := 1) (by omega)) ?_
  simp only [hb0_eq]
  have hmax : max (alg2Counterexample.release ⟨3, by omega⟩) 3 = 3 := by
    simp [alg2Counterexample]
  rw [hmax]
  have hdl : (3 : ℤ) + (alg2Counterexample.p : ℤ) ≤ alg2Counterexample.deadline ⟨3, by omega⟩ := by
    simp [alg2Counterexample]
  simp only [hdl, ↓reduceIte]
  exact h3_3

end Papers.arxiv_cs_0410046

