# A Note on Talagrand's Concentration Inequality for Empirical Processes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Panchenko's paper *A note on Talagrand's concentration inequality
for empirical processes* (`arXiv:math/0405341v2`, January 2001; *Elect. Comm. in Probab.* **6**
(2001), 55–65).

## Source & Attribution

- **Title**: *A note on Talagrand's concentration inequality for empirical processes*
- **Author(s)**: Dmitry Panchenko
- **Copyright**: Copyright © 2004 Dmitry Panchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/math/0405341v2 (`arXiv:math/0405341v2`; submitted 2004-05-17, revised 2021-04-11); 2001 Elect. Comm. in Probab. 6, 55-65
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Staged source**: `arXiv:math/0405341v2` (`main.tex`).
- **Complete compiled coverage** (verified under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`):
  - **Section 1, Lemma 1 (`exists_kernel_inequality`)** and its zero-tail limiting extension
    (`exists_kernel_inequality_zero_tail`) for $L \ge 1.12$.
  - **Section 1, Remark (`not_kernel_inequality_of_le`)**: explicit two-atom counterexample
    refuting the kernel inequality for all $0 < L \le 1.07$.
  - **Section 1, Theorem 1 (`integral_exp_setTalagrandDist_div_le`)**: product-space exponential
    concentration bound for $m(A, x)$ on finite positive-atom probability spaces with $L \ge 1.12$.
  - **Section 2, Theorem 2 (`empiricalSup_median_tail_bounds`,
    `empiricalSup_median_tail_bounds_one_point_one_two`)**: two-sided median concentration bounds
    for countable classes of $[0, 1]$-valued measurable functions on arbitrary measurable spaces,
    proved by quantizing onto finite positive-atom quotient spaces and exhausting countable classes
    by finite subcollections.

## Formalization Notes

- **Theorem 1 non-emptiness convention (`A.Nonempty`)**: In `integral_exp_setTalagrandDist_div_le`,
  we include the explicit hypothesis `hA : A.Nonempty` (equivalent to $P(A) > 0$ under the
  positive-atom hypothesis `hμ_pos`). In the paper, when $A = \emptyset$ the right-hand side
  $1 / P(A) = +\infty$ makes the inequality vacuous, whereas in Lean's real arithmetic `1 / 0 = 0`;
  requiring `A.Nonempty` makes the real-valued statement faithful to the mathematical meaning.
- **Coordinate Radon–Nikodym derivative (`coordRadonNikodym`)**: Following Section 1, eq. (1.1) of
  `main.tex`, `coordRadonNikodym μ ν x i` defines the Radon–Nikodym derivative $d_i$ with respect to
  $\mu$ of the pushforward of $\nu|_{\mathcal{C}_i}$ along $y \mapsto y_i$, where
  $\mathcal{C}_i = \{y \in \Omega^n : y_i \neq x_i\}$, satisfying
  $\int_{\mathcal{C}_i} g(y_i)\,d\nu(y) = \int_\Omega g(y_i) d_i(y_i)\,d\mu(y_i)$.

## Source-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`psi`, Statement) | `Papers/arxiv_math_0405341/KernelRow.lean` | `psi`, `mul_le_sq_add_psi`, `kernelRowObj`, `IsFeasibleKernelRow`, `IsMinimizingKernelRow`, `IsOptimalKernelRow`, `exists_isOptimalKernelRow`, `optimal_kernel_sum_lt_one_iff` |
| Section 1 (Lemma 1) | `Papers/arxiv_math_0405341/KernelInequality.lean` | `exists_kernel_inequality`, `exists_kernel_inequality_zero_tail` |
| Section 1 (Remark) | `Papers/arxiv_math_0405341/KernelCounterexample.lean` | `not_kernel_inequality_of_le`, `kernel_inequality_witness_finTwo` |
| Section 1 (Theorem 1) | `Papers/arxiv_math_0405341/ProductKernelConcentration.lean` | `disagreeSet`, `coordRadonNikodym`, `integral_coordRadonNikodym_mul`, `measureTalagrandDist`, `setTalagrandDist`, `integral_exp_setTalagrandDist_div_le`, `productKernelConcentration_witness_bool_two` |
| Section 2 (Theorem 2) | `Papers/arxiv_math_0405341/EmpiricalProcess.lean` | `empiricalSup`, `uniformSecondMoment`, `measurable_empiricalSup`, `empiricalSup_median_tail_bounds`, `empiricalSup_median_tail_bounds_one_point_one_two`, `empiricalProcess_witness_bool_two` |
| Umbrella re-export | `Papers/arxiv_math_0405341.lean` | Re-exports all five modules above |

## Verification

Build the full formalization with:

```bash
lake build
```
