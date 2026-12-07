# A Note on Scheduling Equal-Length Jobs to Maximize Throughput (`arXiv:cs/0410046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Note on Scheduling Equal-Length Jobs to Maximize Throughput*
- **Author(s)**: Marek Chrobak, Christoph Durr, Wojciech Jawor, Lukasz Kowalik, Maciej Kurowski
- **Copyright**: Copyright © 2004 Marek Chrobak, Christoph Durr, Wojciech Jawor, Lukasz Kowalik, Maciej Kurowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/cs/0410046 (`arXiv:cs/0410046`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, counterexamples, lemmas, algorithms, and theorems from *"A Note on Scheduling Equal-Length Jobs to Maximize Throughput"* (`arXiv:cs/0410046`) for single-machine throughput maximization of equal-length jobs with release times and deadlines, $1 \mid r_j; p_j = p \mid \sum U_j$:

1. **Canonical schedules (Section 2)**: Every valid schedule can be transformed without reducing throughput or escaping its execution interval into a canonical schedule that is both left-shifted `(c1)` and earliest-deadline `(c2)`.
2. **Failure of Carlier's maximization adaptation (Section 3)**: A concrete 3-job instance (reproducing all 24 entries of Figure 1) shows that Carlier's Algorithm 1 outputs a 2-job schedule whereas optimal throughput is 3.
3. **Exponential lower bound for left-to-right DP (Section 4, Lemma 1)**: On the telescoped $4m$-job family $J_x$ ($x \in \{0,1\}^m$), every optimal schedule has the unique job sequence of $R_x$ (**Lemma 1**), forcing any causal left-to-right dynamic programming algorithm to store at least $2^m$ partial schedules up to $t_0 = m(2p+1)$.
4. **An $O(n^5)$-time algorithm (Section 5, Theorem 1)**: A computable dynamic programming algorithm in `Cslib.Algorithms.Lean.TimeM ℕ` solves $1 \mid r_j; p_j = p \mid \sum U_j$ optimally for every $n$-job instance in at most $120 n^5$ steps (worst-case $O(n^5)$).

## Modules & Formalized Results

All declarations live in `namespace Papers.arxiv_cs_0410046` and are exported by `Papers/arxiv_cs_0410046.lean`.

| Paper item (`main.tex`) | Module | Lean declaration(s) |
| --- | --- | --- |
| §2 Preliminaries, `(c1)` left-shifted & `(c2)` earliest-deadline canonicalization (`main.tex:166-226`) | `Defs.lean` | `Instance`, `Schedule`, `Schedule.IsValid`, `Schedule.IsOptimal`, `Instance.optThroughput`, `Schedule.IsLeftShifted`, `Schedule.IsEarliestDeadline`, `Schedule.IsCanonical`, `exists_canonical_of_isValid`, `exists_earliestDeadline_of_isValid` |
| §3 Algorithm 1 & Figure 1 counterexample (`main.tex:228-445`) | `CarlierCounterexample.lean` | `carlierMaxTable`, `carlierMaxOutput`, `carlierCounterexample`, `carlierCounterexample_standing`, `carlierCounterexample_optThroughput`, `carlierMaxTable_counterexample`, `carlierMaxOutput_counterexample`, `carlierMaxAlgorithm_not_optimal` |
| §4 Telescoped family `J_x`, schedule `R_x`, **Lemma 1** (`\label{lem: opt schedule}`, `main.tex:447-605`) | `TelescopeInstance.lean` | `ltrInstance`, `ltrOptSchedule`, `ltrExpectedSeq`, `ltrOptSchedule_isValid`, `ltrOptSchedule_isOptimal`, `jobSequence_eq_ltrExpectedSeq_of_isOptimal`, `lemma_opt_schedule` |
| §4 Indistinguishability up to `t_0` & exponential `2^m` lower bound for left-to-right DP (`main.tex:607-679`) | `LowerBound.lean` | `IndistinguishableUpTo`, `ltrInstance_indistinguishable`, `IsLTRDerivation`, `LeftToRightDP`, `ltrDP_exponential_lower_bound`, `ltrDP_states_t0_lower_bound`, `leftToRightDP_nonempty` |
| §5 Mathematical DP recurrence `B^k_{α, u}`, soundness, completeness, grid-level invariant & Algorithm 2 guard witness (`main.tex:681-786`) | `DPTheory.lean` | `jobSubinstance`, `dpVal`, `dpVal_sound`, `dpVal_complete`, `dpVal_complete_pos`, `HasGridLevel`, `dpVal_grid_level`, `dpVal_ne_top_iff_exists_schedule`, `dpValLiteral`, `alg2Counterexample`, `dpValLiteral_overcounts` |
| §5 Deadline sorting, inverse permutation, sorted deduplicated time grid `Θ'`, and index tables (`main.tex:681-799`) | `TimeGrid.lean` | `vecOfFnM`, `sortJobsM`, `buildInvVecM`, `rawGridList`, `buildGridM`, `findIdxM` |
| §5 Computable $O(n^5)$ algorithm & **Theorem 1** (`main.tex:681-799`) | `MaxThroughputAlgorithm.lean` | `solveMaxThroughput`, `worstCaseSolveTime`, `solveMaxThroughput_isOptimal`, `solveMaxThroughput_time_le`, `theorem_one_O_n5`, `solveMaxThroughput_nonvacuous_witness` |

## Formalization Notes

- **Guard `α ≤ r_k` in Algorithm 2 (`main.tex:767-786`, `arXiv:cs/0410046`)**:
  In the prose derivation (`main.tex:718-726`), the recurrence considers scheduling job $k$ only when $k \in J^k_\alpha$, i.e., when $\alpha \le r_k$. The Algorithm 2 pseudocode (`main.tex:776-785`) iterates over all $\alpha \in \Theta'$ and $u \in \{1,\dots,k\}$ and checks only `if γ + p ≤ d_k`, omitting the check $\alpha \le r_k$. Without this guard, an earlier job $j < k$ with $r_j < \gamma$ can be accounted for both before and after job $k$, causing the literal recurrence to overcount throughput. This is witnessed under all Section 2 standing assumptions by the 4-job instance `alg2Counterexample` ($p = 3$, $(r_j, d_j) = (0,12), (9,12), (9,12), (0,12)$): `dpValLiteral_overcounts` proves that `dpValLiteral` evaluates $B^4_{-3, 4} = 12 < +\infty$ even though `optThroughput = 3`. Adding the guard `α ≤ r_k` (implemented in `dpVal` and `solveMaxThroughput`) restores exact soundness and completeness with no change to the $O(n^5)$ time bound.
- **Grid closure invariant (`dpVal_grid_level`)**:
  To establish that all reachable recursive lookups stay inside the finite grid $\Theta' = \{r_i + \ell p \mid 0 \le i < n,\ -1 \le \ell \le n\}$ (starting from $\alpha_0 = \min_i r_i - p$ at level $-1$), we track the level invariant `HasGridLevel`: whenever $\alpha$ has level $\le \ell$ and $B^k_{\alpha, u} = \beta < +\infty$, $\beta$ has a nonnegative level $\le \ell + u + 1$.
- **Minor typographical notes in `main.tex` (`arXiv:cs/0410046`)**:
  - In `main.tex:507`, the definition of $v_i$ writes $\sum_{j=i}^{m-1}(p + (p+1) x_i)$ with index $x_i$ instead of $x_j$; the proof at `main.tex:572` uses $x_j$ (interval length $p + (p+1) x_i$ for block $i$), which is what `ltrV` implements.
  - In `main.tex:587,590`, the interval $[u_i, u_{i-1}]$ refers to $[u_i, u_{i+1}]$.
  - The encapsulated graphic `max_counter.eps` referenced at `main.tex:415` is absent from the arXiv tarball, so Figure 1 is reconstructed uniquely from the text and all 24 entries of the Figure 1 table (`main.tex:416-444`): $p = 2$, $A = (0,2)$, $B = (3,5)$, $C = (1,7)$, verified cell-by-cell in `carlierMaxTable_counterexample`.

## Upstream Libraries Reused

- **`Cslib.Algorithms.Lean.TimeM`**: `TimeM ℕ` cost monad (`TimeM.tick`, `TimeM.ret`, `TimeM.time`, `TimeM.ret_bind`, `TimeM.time_bind`, etc.) for instrumenting the $O(n^5)$ algorithm in `TimeGrid.lean` and `MaxThroughputAlgorithm.lean`.
- **`Cslib.Algorithms.Lean.MergeSort.MergeSort`**: verified $O(n \log n)$ `TimeM.mergeSort`, `TimeM.mergeSort_sorted`, `TimeM.mergeSort_perm`, and `TimeM.mergeSort_time` used both for deadline sorting (`sortJobsM`) and sorting the grid $\Theta'$ (`buildGridM`).
- **`Mathlib`**: `Asymptotics.IsBigO`, `Finset`, `Equiv.Perm`, `WithTop ℤ`, `Prod.Lex`, `Nat.clog`, and `Fintype`.
