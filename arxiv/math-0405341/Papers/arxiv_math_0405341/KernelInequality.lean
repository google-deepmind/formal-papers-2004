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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_math_0405341.KernelRow

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Talagrand's Kernel Inequality for Empirical Processes

This module formalizes Panchenko's finite-atom kernel inequality for $L \ge 1.12$ and its zero-tail
limiting variant (`arXiv:math/0405341`), building on `Papers.arxiv_math_0405341.KernelRow`.

## Main declarations

- `exists_kernel_inequality` and `exists_kernel_inequality_zero_tail`: the finite-atom kernel
  inequality for `1.12 ≤ L` and its padded zero-tail extension.

## Source correspondence

- Kernel inequality and proof: Section 1, Lemma 1 (`tal.tex`, lines 182–201, 275–508).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_math_0405341

open scoped Topology

section KernelInequality

private lemma log_div_eq_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / y) = -Real.log (y / x) := by
  rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne', neg_sub]

private lemma exp_bound_25_28 : Real.exp (25 / 28 : ℝ) < 137 / 56 := by
  have h := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 25 / 28) (by norm_num : (25 : ℝ) / 28 ≤ 1)
    (n := 6) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 6, (25 / 28 : ℝ) ^ m / m.factorial) +
      (25 / 28 : ℝ) ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) < 137 / 56 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact h.trans_lt hnum

private lemma exp_sub_one_le_L_half {L t : ℝ} (hL : 1.12 ≤ L) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / L) :
    Real.exp t - 1 ≤ L / 2 * (t ^ 2 + 2 * t) := by
  have hLpos : 0 < L := by linarith
  let eta : ℝ → ℝ := fun x => Real.exp x - 1 - L / 2 * (x ^ 2 + 2 * x)
  let eta' : ℝ → ℝ := fun x => Real.exp x - L * (x + 1)
  have heta_deriv : ∀ x, HasDerivAt eta (eta' x) x := fun x => by
    have h1 := (Real.hasDerivAt_exp x).sub_const 1
    have h2 : HasDerivAt (fun y : ℝ => L / 2 * (y ^ 2 + 2 * y)) (L * (x + 1)) x :=
      (((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 2)).const_mul (L / 2)).congr_deriv
        (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have heta'_deriv : ∀ x, HasDerivAt eta' (Real.exp x - L) x := fun x =>
    ((Real.hasDerivAt_exp x).fun_sub (((hasDerivAt_id' x).add_const 1).const_mul L)).congr_deriv
      (by ring)
  have heta'_conv : ConvexOn ℝ Set.univ eta' :=
    MonotoneOn.convexOn_of_deriv convex_univ (Real.continuous_exp.sub (continuous_const.mul
      (continuous_id.add continuous_const))).continuousOn
      (fun x _ => (heta'_deriv x).differentiableAt.differentiableWithinAt) fun x _ y _ hxy => by
      rw [(heta'_deriv x).deriv, (heta'_deriv y).deriv]
      exact sub_le_sub_right (Real.exp_le_exp.mpr hxy) L
  have heta'_0 : eta' 0 < 0 := by simp [eta']; linarith
  have hanti_of_end : ∀ u : ℝ, 0 < u → eta' u ≤ 0 → AntitoneOn eta (Set.Icc 0 u) :=
    fun u hu0 hu => antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 u)
      (fun x _ => (heta_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (heta_deriv x).hasDerivWithinAt) fun x hx => by
        rw [interior_Icc, Set.mem_Ioo] at hx
        let lam : ℝ := x / u
        have hcv := heta'_conv.2 (Set.mem_univ 0) (Set.mem_univ u)
          (sub_nonneg.mpr ((div_le_one hu0).mpr hx.2.le)) (div_nonneg hx.1.le hu0.le) (by ring)
        rw [show (1 - lam) • (0 : ℝ) + lam • u = x by
          simp [lam, smul_eq_mul, div_mul_cancel₀ _ hu0.ne']] at hcv
        simp only [smul_eq_mul] at hcv
        exact hcv.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr ((div_le_one hu0).mpr hx.2.le)) heta'_0.le)
          (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx.1.le hu0.le) hu))
  let b : ℝ := 1 / L
  have hb_pos : 0 < b := one_div_pos.mpr hLpos
  have heta_0 : eta 0 = 0 := by simp [eta]
  have heta_b : eta b ≤ 0 := by
    let theta : ℝ → ℝ := fun s => Real.exp s - 2 - s / 2
    have htheta_mono : MonotoneOn theta (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => Real.exp s - 1 / 2) (convex_Ici 0)
        ((Real.continuous_exp.sub continuous_const).sub (continuous_id.div_const 2)).continuousOn
        (fun s _ => (((Real.hasDerivAt_exp s).sub_const 2).fun_sub
          ((hasDerivAt_id' s).div_const 2)).congr_deriv (by ring) |>.hasDerivWithinAt)
        fun s hs => by rw [interior_Ici, Set.mem_Ioi] at hs; linarith [Real.one_le_exp hs.le]
    have hb_le : b ≤ 25 / 28 := by
      rw [show (25 : ℝ) / 28 = 1 / 1.12 by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) hL
    have htheta_le := htheta_mono (Set.mem_Ici.mpr hb_pos.le) (Set.mem_Ici.mpr (by norm_num)) hb_le
    have htheta_25_28 : theta (25 / 28) < 0 := by dsimp [theta]; linarith [exp_bound_25_28]
    have heta_eq : eta b = theta b := by dsimp [eta, theta, b]; field_simp; ring
    linarith
  have heta_max : eta t ≤ max (eta 0) (eta b) := by
    by_cases hsign : eta' b ≤ 0
    · exact ((hanti_of_end b hb_pos hsign) (Set.mem_Icc.mpr ⟨le_rfl, hb_pos.le⟩)
        (Set.mem_Icc.mpr ⟨ht0, ht1⟩) ht0).trans (le_max_left _ _)
    · have hcont : ContinuousOn eta' (Set.Icc 0 b) :=
        (Real.continuous_exp.sub (continuous_const.mul
          (continuous_id.add continuous_const))).continuousOn
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        intermediate_value_Icc hb_pos.le hcont ⟨heta'_0.le, (not_le.mp hsign).le⟩
      have hc_pos : 0 < c := by
        rcases eq_or_lt_of_le hc_mem.1 with rfl | h
        · linarith
        · exact h
      by_cases htc : t ≤ c
      · exact ((hanti_of_end c hc_pos hc_eq.le) (Set.mem_Icc.mpr ⟨le_rfl, hc_pos.le⟩)
          (Set.mem_Icc.mpr ⟨ht0, htc⟩) ht0).trans (le_max_left _ _)
      · have hmono : MonotoneOn eta (Set.Icc c b) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c b)
            (fun x _ => (heta_deriv x).continuousAt.continuousWithinAt)
            (fun x _ => (heta_deriv x).hasDerivWithinAt) fun x hx => by
              rw [interior_Icc, Set.mem_Ioo] at hx; by_contra hneg
              have hx_pos : 0 < x := hc_pos.trans hx.1
              have hcv := heta'_conv.2 (Set.mem_univ 0) (Set.mem_univ x)
                (sub_nonneg.mpr ((div_le_one hx_pos).mpr hx.1.le))
                (div_pos hc_pos hx_pos).le (by ring)
              simp only [smul_eq_mul, mul_zero, zero_add,
                show c / x * x = c from div_mul_cancel₀ _ hx_pos.ne', hc_eq] at hcv
              have hneg_rhs : (1 - c / x) * eta' 0 + c / x * eta' x < 0 :=
                add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ((div_lt_one hx_pos).mpr hx.1)) heta'_0)
                  (mul_neg_of_pos_of_neg (div_pos hc_pos hx_pos) (not_le.mp hneg))
              linarith
        exact (hmono (Set.mem_Icc.mpr ⟨(not_le.mp htc).le, ht1⟩)
          (Set.mem_Icc.mpr ⟨hc_mem.2, le_rfl⟩) ht1).trans (le_max_right _ _)
  have hle0 : eta t ≤ 0 := heta_max.trans (max_le heta_0.le heta_b)
  dsimp [eta] at hle0; linarith

private lemma phi_le_one {L p t : ℝ} (hL : 1.12 ≤ L) (hp0 : 0 ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / L) :
    (p * Real.exp t + 1 - p) * Real.exp (-(L / 2 * p * (t ^ 2 + 2 * t))) ≤ 1 := by
  have hexp_sub := exp_sub_one_le_L_half hL ht0 ht1
  have h2 : p * (Real.exp t - 1) + 1 ≤ Real.exp (p * (Real.exp t - 1)) := Real.add_one_le_exp _
  have h3 : Real.exp (p * (Real.exp t - 1)) ≤ Real.exp (L / 2 * p * (t ^ 2 + 2 * t)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hexp_sub hp0])
  have h4 : p * Real.exp t + 1 - p ≤ Real.exp (L / 2 * p * (t ^ 2 + 2 * t)) := by linarith
  calc (p * Real.exp t + 1 - p) * Real.exp (-(L / 2 * p * (t ^ 2 + 2 * t)))
      ≤ Real.exp (L / 2 * p * (t ^ 2 + 2 * t)) * Real.exp (-(L / 2 * p * (t ^ 2 + 2 * t))) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma concaveOn_log_sq_add_two_log :
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun x => (Real.log x) ^ 2 + 2 * Real.log x) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => (2 * Real.log x + 2) / x)
    (f'' := fun x => -2 * Real.log x / x ^ 2) (convex_Ici 1) ?_ ?_ ?_ ?_
  · have hcont : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
      Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    exact (hcont.pow 2).add (continuousOn_const.mul hcont)
  · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 := (zero_lt_one.trans hx).ne'
    have hlog := Real.hasDerivAt_log hx0
    have hsq : HasDerivAt (fun y => Real.log y ^ 2) (2 * Real.log x * x⁻¹) x :=
      (hlog.fun_pow 2).congr_deriv (by simp [pow_one])
    exact ((hsq.fun_add (hlog.const_mul 2)).congr_deriv
      (by field_simp [hx0])).hasDerivWithinAt
  · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
    have hx0 := (zero_lt_one.trans hx).ne'
    have hnum := ((Real.hasDerivAt_log hx0).const_mul 2).add_const 2
    exact ((hnum.fun_div (hasDerivAt_id' x) hx0).congr_deriv
      (by field_simp [hx0]; ring)).hasDerivWithinAt
  · intro x hx; rw [interior_Ici, Set.mem_Ioi] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_nonneg hx.le]) (sq_nonneg x)

private lemma log_sq_add_two_log_convex_comb {z lam : ℝ} (hz : 1 ≤ z)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam * ((Real.log z) ^ 2 + 2 * Real.log z) ≤
      (Real.log (lam * z + (1 - lam))) ^ 2 + 2 * Real.log (lam * z + (1 - lam)) := by
  have hc := concaveOn_log_sq_add_two_log.2 hz (Set.mem_Ici.mpr le_rfl) hlam0
    (sub_nonneg.mpr hlam1) (by ring)
  simp only [smul_eq_mul, mul_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hc
  exact hc

private lemma kernel_last_step_exp_bound {n : ℕ} (hn : 0 < n) {p : Fin (n + 1) → ℝ}
    {g : Fin n → ℝ} {L : ℝ} (hL : 1.12 ≤ L) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    {y : ℝ} (hy_pos : 0 < y) (hy_gn1 : y ≤ g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hy_log0 : Real.log (g ⟨0, hn⟩ / y) ≤ 1 / L) :
    Real.exp (-L * ∑ j : Fin n,
      ((Real.log (g j / y)) ^ 2 + 2 * Real.log (g j / y)) * p j.castSucc) ≤
      (y / (∑ j : Fin n, p j.castSucc * g j + p (Fin.last n) * y)) ^ 2 := by
  let S_pg : ℝ := ∑ j : Fin n, p j.castSucc * g j
  let D : ℝ := S_pg + p (Fin.last n) * y
  have hD_pos : 0 < D := add_pos (Finset.sum_pos (fun j _ =>
    mul_pos (hp_pos j.castSucc) (hg_pos j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    (mul_pos (hp_pos _) hy_pos)
  have hg0_ge : y ≤ g ⟨0, hn⟩ := hy_gn1.trans (hg_anti (Nat.zero_le _))
  rcases eq_or_lt_of_le hg0_ge with hg0_eq | hg0_lt
  · have h_all : ∀ j : Fin n, g j = y := fun j => le_antisymm
      (hg0_eq ▸ hg_anti (Nat.zero_le j))
      (hy_gn1.trans (hg_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))))
    have hD_eq : D = y := by
      dsimp [D, S_pg]
      rw [Finset.sum_congr rfl (fun j _ => by rw [h_all j]), ← Finset.sum_mul]
      have htot : (∑ j : Fin n, p j.castSucc) + p (Fin.last n) = 1 := by
        rw [← Fin.sum_univ_castSucc]; exact hp_sum
      rw [← add_mul, htot, one_mul]
    have hsum_zero : ∑ j : Fin n,
        ((Real.log (g j / y)) ^ 2 + 2 * Real.log (g j / y)) * p j.castSucc = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [h_all j, div_self hy_pos.ne']
    rw [hsum_zero, mul_zero, Real.exp_zero, show S_pg + p (Fin.last n) * y = D from rfl, hD_eq,
      div_self hy_pos.ne', one_pow]
  · let lam : Fin n → ℝ := fun j => (g j - y) / (g ⟨0, hn⟩ - y)
    have hden_pos : 0 < g ⟨0, hn⟩ - y := sub_pos.mpr hg0_lt
    have hlam_range : ∀ j : Fin n, 0 ≤ lam j ∧ lam j ≤ 1 := fun j =>
      ⟨div_nonneg (sub_nonneg.mpr (hy_gn1.trans
        (hg_anti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.2))))) hden_pos.le,
        (div_le_one hden_pos).mpr (sub_le_sub_right (hg_anti (Nat.zero_le j)) y)⟩
    have hgj_comb : ∀ j : Fin n, g j / y = lam j * (g ⟨0, hn⟩ / y) + (1 - lam j) :=
      fun j => by dsimp [lam]; field_simp [hy_pos.ne', hden_pos.ne']; ring
    have hz_ge : 1 ≤ g ⟨0, hn⟩ / y := (one_le_div hy_pos).mpr hg0_ge
    have hcomb_sum :
        ∑ j : Fin n, lam j * p j.castSucc *
            ((Real.log (g ⟨0, hn⟩ / y)) ^ 2 + 2 * Real.log (g ⟨0, hn⟩ / y)) ≤
          ∑ j : Fin n, ((Real.log (g j / y)) ^ 2 + 2 * Real.log (g j / y)) * p j.castSucc :=
      Finset.sum_le_sum fun j _ => by
        have hcc := log_sq_add_two_log_convex_comb hz_ge (hlam_range j).1 (hlam_range j).2
        rw [← hgj_comb j] at hcc
        nlinarith [(hp_pos j.castSucc).le]
    let q : ℝ := ∑ j : Fin n, lam j * p j.castSucc
    have hq0 : 0 ≤ q :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hlam_range j).1 (hp_pos j.castSucc).le
    let t : ℝ := Real.log (g ⟨0, hn⟩ / y)
    have hphi := phi_le_one hL hq0 (Real.log_nonneg hz_ge) hy_log0
    have hD_ratio : D / y = q * Real.exp t + 1 - q := by
      rw [Real.exp_log (div_pos (hg_pos ⟨0, hn⟩) hy_pos)]
      have hS_pg_eq : S_pg = ∑ j : Fin n, p j.castSucc *
          (lam j * g ⟨0, hn⟩ + (1 - lam j) * y) := Finset.sum_congr rfl fun j _ => by
        have := congr_arg (· * y) (hgj_comb j)
        have hgj : g j = lam j * g ⟨0, hn⟩ + (1 - lam j) * y := by
          field_simp [hy_pos.ne'] at this ⊢; linarith
        rw [hgj]
      have htot : (∑ j : Fin n, p j.castSucc) + p (Fin.last n) = 1 := by
        rw [← Fin.sum_univ_castSucc]; exact hp_sum
      dsimp [D, q]; rw [hS_pg_eq]; simp only [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin n, p j.castSucc * (lam j * g ⟨0, hn⟩) =
          (∑ j : Fin n, lam j * p j.castSucc) * g ⟨0, hn⟩ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : ∑ j : Fin n, p j.castSucc * ((1 - lam j) * y) =
          ((∑ j : Fin n, p j.castSucc) - ∑ j : Fin n, lam j * p j.castSucc) * y := by
        rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hy_sum : (∑ j : Fin n, p j.castSucc) * y + p (Fin.last n) * y = y := by
        rw [← add_mul, htot, one_mul]
      rw [h1, h2]; field_simp [hy_pos.ne']; linarith
    have hD_ratio_pos : 0 < D / y := div_pos hD_pos hy_pos
    have hhalf : D / y ≤ Real.exp (L / 2 * q * (t ^ 2 + 2 * t)) := by
      have hsq_le : (D / y) * Real.exp (-(L / 2 * q * (t ^ 2 + 2 * t))) ≤ 1 := by rwa [hD_ratio]
      calc
        D / y = (D / y) * Real.exp (-(L / 2 * q * (t ^ 2 + 2 * t))) *
            Real.exp (L / 2 * q * (t ^ 2 + 2 * t)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ Real.exp (L / 2 * q * (t ^ 2 + 2 * t)) := by
          nlinarith [Real.exp_pos (L / 2 * q * (t ^ 2 + 2 * t))]
    have hsq_step : (D / y) ^ 2 ≤ Real.exp (L * q * (t ^ 2 + 2 * t)) := by
      calc (D / y) ^ 2 ≤ (Real.exp (L / 2 * q * (t ^ 2 + 2 * t))) ^ 2 :=
          pow_le_pow_left₀ hD_ratio_pos.le hhalf 2
        _ = Real.exp (2 * (L / 2 * q * (t ^ 2 + 2 * t))) := by rw [← Real.exp_nat_mul]; simp
        _ = Real.exp (L * q * (t ^ 2 + 2 * t)) := by ring_nf
    have hinv_le : Real.exp (-L * (q * (t ^ 2 + 2 * t))) ≤ (y / D) ^ 2 := by
      rw [show -L * (q * (t ^ 2 + 2 * t)) = -(L * q * (t ^ 2 + 2 * t)) by ring,
        Real.exp_neg, show (y / D) ^ 2 = ((D / y) ^ 2)⁻¹ by rw [← inv_div, inv_pow]]
      exact inv_anti₀ (sq_pos_of_pos hD_ratio_pos) hsq_step
    have hexp_mono : Real.exp (-L * ∑ j : Fin n,
          ((Real.log (g j / y)) ^ 2 + 2 * Real.log (g j / y)) * p j.castSucc) ≤
        Real.exp (-L * (q * (t ^ 2 + 2 * t))) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
      rw [Finset.sum_mul]; exact hcomb_sum
    exact hexp_mono.trans hinv_le

private lemma kernel_last_step_deriv_nonpos {n : ℕ} (hn : 0 < n) {p : Fin (n + 1) → ℝ}
    {g : Fin n → ℝ} {L : ℝ} (hL : 1.12 ≤ L) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    {x y : ℝ} (hx_pos : 0 < x) (hy_gt : x < y)
    (hy_lt : y < g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hlog0 : Real.log (g ⟨0, hn⟩ / x) ≤ 1 / L) :
    -(p (Fin.last n) / (∑ j : Fin n, p j.castSucc * g j + p (Fin.last n) * y) ^ 2) -
      (-(p (Fin.last n) / y ^ 2) *
        Real.exp (-L * ∑ j : Fin n, (Real.log (g j / y)) ^ 2 * p j.castSucc) *
        (1 - 2 * L * ∑ j : Fin n, Real.log (g j / y) * p j.castSucc)) ≤ 0 := by
  have hy_pos : 0 < y := hx_pos.trans hy_gt
  have hD_pos : 0 < ∑ j : Fin n, p j.castSucc * g j + p (Fin.last n) * y :=
    add_pos (Finset.sum_pos (fun j _ => mul_pos (hp_pos j.castSucc) (hg_pos j))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩) (mul_pos (hp_pos _) hy_pos)
  have hy_log0 : Real.log (g ⟨0, hn⟩ / y) ≤ 1 / L :=
    (Real.log_le_log (div_pos (hg_pos ⟨0, hn⟩) hy_pos)
      (div_le_div_of_nonneg_left (hg_pos ⟨0, hn⟩).le hx_pos hy_gt.le)).trans hlog0
  let E := Real.exp (-L * ∑ j : Fin n, (Real.log (g j / y)) ^ 2 * p j.castSucc)
  let u := 2 * L * ∑ j : Fin n, Real.log (g j / y) * p j.castSucc
  have hE_mul : E * (1 - u) ≤
      Real.exp (-L * ∑ j : Fin n,
        ((Real.log (g j / y)) ^ 2 + 2 * Real.log (g j / y)) * p j.castSucc) := by
    calc E * (1 - u) ≤ E * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos _).le
      _ = Real.exp (-L * ∑ j : Fin n,
            ((Real.log (g j / y)) ^ 2 + 2 * Real.log (g j / y)) * p j.castSucc) := by
          rw [← Real.exp_add]; congr 1; dsimp [u]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h_target := kernel_last_step_exp_bound hn hL hp_pos hp_sum hg_anti hg_pos hy_pos hy_lt.le
    hy_log0
  have h_mul := mul_le_mul_of_nonneg_left (hE_mul.trans h_target)
    (div_nonneg (hp_pos (Fin.last n)).le (sq_nonneg y))
  have h_rhs_eq : p (Fin.last n) / y ^ 2 *
      (y / (∑ j : Fin n, p j.castSucc * g j + p (Fin.last n) * y)) ^ 2 =
      p (Fin.last n) / (∑ j : Fin n, p j.castSucc * g j + p (Fin.last n) * y) ^ 2 := by
    field_simp [hy_pos.ne', hD_pos.ne']
  dsimp [E, u] at h_mul; linarith

private lemma kernel_last_step_le {n : ℕ} (hn : 0 < n) {p : Fin (n + 1) → ℝ}
    {g : Fin n → ℝ} {L : ℝ} (hL : 1.12 ≤ L) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    {C : ℝ} {x : ℝ} (hx_pos : 0 < x)
    (hx_le : x ≤ g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hC_base : C + (p (Fin.last n) / g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) *
        Real.exp (-L * ∑ j : Fin n,
          (Real.log (g j / g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ^ 2 * p j.castSucc) ≤
      1 / (∑ j : Fin n, p j.castSucc * g j +
        p (Fin.last n) * g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (hlog0 : Real.log (g ⟨0, hn⟩ / x) ≤ 1 / L) :
    C + (p (Fin.last n) / x) *
        Real.exp (-L * ∑ j : Fin n, (Real.log (g j / x)) ^ 2 * p j.castSucc) ≤
      1 / (∑ j : Fin n, p j.castSucc * g j + p (Fin.last n) * x) := by
  let gn1 := g ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rcases eq_or_lt_of_le hx_le with rfl | _
  · exact hC_base
  let S_pg : ℝ := ∑ j : Fin n, p j.castSucc * g j
  let D : ℝ → ℝ := fun y => S_pg + p (Fin.last n) * y
  let E : ℝ → ℝ := fun y => Real.exp (-L * ∑ j : Fin n, (Real.log (g j / y)) ^ 2 * p j.castSucc)
  let F : ℝ → ℝ := fun y => (p (Fin.last n) / y) * E y
  let H : ℝ → ℝ := fun y => 1 / D y - (C + F y)
  have hD_pos : ∀ y, x ≤ y → 0 < D y := fun y hy => by
    have hS := Finset.sum_pos (fun j _ => mul_pos (hp_pos j.castSucc) (hg_pos j))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have : 0 < p (Fin.last n) * y := mul_pos (hp_pos _) (hx_pos.trans_le hy)
    dsimp [D]; linarith
  have hH_cont : ContinuousOn H (Set.Icc x gn1) := by
    refine ContinuousOn.sub (continuousOn_const.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun y (hy : y ∈ Set.Icc x gn1) => (hD_pos y hy.1).ne') ?_
    refine continuousOn_const.add ((continuousOn_const.div continuousOn_id
      (fun y (hy : y ∈ Set.Icc x gn1) => (hx_pos.trans_le hy.1).ne')).mul ?_)
    refine (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      ContinuousOn.mul ?_ continuousOn_const)).rexp
    refine (Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      (fun y (hy : y ∈ Set.Icc x gn1) => (hx_pos.trans_le hy.1).ne'))
      fun y (hy : y ∈ Set.Icc x gn1) => (div_pos (hg_pos j) (hx_pos.trans_le hy.1)).ne').pow 2
  have hH_anti : AntitoneOn H (Set.Icc x gn1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => -(p (Fin.last n) / D y ^ 2) -
      (-(p (Fin.last n) / y ^ 2) * E y *
        (1 - 2 * L * ∑ j : Fin n, Real.log (g j / y) * p j.castSucc)))
      (convex_Icc x gn1) hH_cont ?_ ?_
    · intro y hy; rw [interior_Icc] at hy
      have hy_pos : 0 < y := hx_pos.trans hy.1
      have hD_deriv : HasDerivAt D (p (Fin.last n)) y := by
        simpa [D] using ((hasDerivAt_id' y).const_mul (p (Fin.last n))).const_add S_pg
      have hinv_deriv : HasDerivAt (fun z => 1 / D z) (-(p (Fin.last n)) / D y ^ 2) y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_div hD_deriv (hD_pos y hy.1.le).ne').congr_deriv
          (by ring)
      have hterm_deriv : ∀ j : Fin n,
          HasDerivAt (fun z => (Real.log (g j / z)) ^ 2 * p j.castSucc)
            (-2 * Real.log (g j / y) / y * p j.castSucc) y := fun j => by
        have hdiv : HasDerivAt (fun z => g j / z) (-g j / y ^ 2) y :=
          ((hasDerivAt_const y (g j)).fun_div (hasDerivAt_id' y) hy_pos.ne').congr_deriv (by ring)
        have hlog : HasDerivAt (fun z => Real.log (g j / z)) (-(1 / y)) y :=
          (hdiv.log (div_pos (hg_pos j) hy_pos).ne').congr_deriv
            (by field_simp [hy_pos.ne', (hg_pos j).ne'])
        exact ((hlog.fun_pow 2).mul_const (p j.castSucc)).congr_deriv
          (by simp [pow_one]; ring)
      have hsum_deriv :
          HasDerivAt (fun z => -L * ∑ j : Fin n, (Real.log (g j / z)) ^ 2 * p j.castSucc)
          (2 * L / y * ∑ j : Fin n, Real.log (g j / y) * p j.castSucc) y := by
        refine ((HasDerivAt.fun_sum fun j _ => hterm_deriv j).const_mul (-L)).congr_deriv ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      have hpy_deriv : HasDerivAt (fun z => p (Fin.last n) / z) (-(p (Fin.last n)) / y ^ 2) y :=
        ((hasDerivAt_const y (p (Fin.last n))).fun_div (hasDerivAt_id' y) hy_pos.ne').congr_deriv
          (by ring)
      have hF_deriv : HasDerivAt F
          (-(p (Fin.last n) / y ^ 2) * E y *
            (1 - 2 * L * ∑ j : Fin n, Real.log (g j / y) * p j.castSucc)) y :=
        (hpy_deriv.fun_mul hsum_deriv.exp).congr_deriv
          (by dsimp [E]; field_simp [hy_pos.ne']; ring)
      exact ((hinv_deriv.fun_sub (hF_deriv.const_add C)).congr_deriv (by ring)).hasDerivWithinAt
    · intro y hy; rw [interior_Icc] at hy
      exact kernel_last_step_deriv_nonpos hn hL hp_pos hp_sum hg_anti hg_pos hx_pos hy.1 hy.2
        hlog0
  exact sub_nonneg.mp ((sub_nonneg.mpr hC_base).trans
    (hH_anti (Set.mem_Icc.mpr ⟨le_rfl, hx_le⟩) (Set.mem_Icc.mpr ⟨hx_le, le_rfl⟩) hx_le))

private lemma sum_Iio_last {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ l ∈ Finset.Iio (Fin.last n), f l = ∑ j : Fin n, f j.castSucc :=
  Finset.sum_bij' (fun l hl => ⟨l.1, Fin.lt_def.mp (Finset.mem_Iio.mp hl)⟩)
    (fun j _ => j.castSucc) (fun _ _ => Finset.mem_univ _)
    (fun j _ => Finset.mem_Iio.mpr (Fin.castSucc_lt_last j))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private lemma sum_Iio_castSucc {n : ℕ} (j : Fin n) (f : Fin (n + 1) → ℝ) :
    ∑ l ∈ Finset.Iio j.castSucc, f l = ∑ l ∈ Finset.Iio j, f l.castSucc :=
  Finset.sum_bij' (fun l hl => ⟨l.1, (Fin.lt_def.mp (Finset.mem_Iio.mp hl)).trans j.2⟩)
    (fun l _ => l.castSucc)
    (fun _ hl => Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hl))))
    (fun _ hl => Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hl)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private lemma kernel_ind_lt_one_prev_obj {n : ℕ} {p' g' : Fin (n + 1) → ℝ} {L : ℝ}
    (hLpos : 0 < L) (hp'_pos : ∀ j, 0 < p' j) (hg'_anti : Antitone g')
    (hg'_pos : ∀ j, 0 < g' j) (k' : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hk' : ∀ j, IsOptimalKernelRow p' g' L j (k' j))
    (hlog_n1 : Real.log (g' 0 / g' (Fin.last n)) < 1 / L)
    (hsum_n1 : ∑ r ∈ Finset.Iio (Fin.last n), 2 * L * Real.log (g' r / g' (Fin.last n)) * p' r < 1)
    (j : Fin (n + 1)) :
    kernelRowObj p' g' L j (k' j) =
      -L * ∑ l ∈ Finset.Iio j, (Real.log (g' l / g' j)) ^ 2 * p' l := by
  have hk'_formula : ∀ l < j, k' j l = 2 * L * Real.log (g' l / g' j) := by
    intro l hlj
    have hlog_j : Real.log (g' 0 / g' j) < 1 / L :=
      (Real.log_le_log (div_pos (hg'_pos 0) (hg'_pos j))
        (div_le_div_of_nonneg_left (hg'_pos 0).le (hg'_pos _)
          (hg'_anti (Fin.le_last j)))).trans_lt hlog_n1
    have hsum_j : ∑ r ∈ Finset.Iio j, 2 * L * Real.log (g' r / g' j) * p' r < 1 := by
      have hle1 : ∑ r ∈ Finset.Iio j, 2 * L * Real.log (g' r / g' j) * p' r ≤
          ∑ r ∈ Finset.Iio j, 2 * L * Real.log (g' r / g' (Fin.last n)) * p' r :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hg'_pos r) (hg'_pos j))
            (div_le_div_of_nonneg_left (hg'_pos r).le (hg'_pos _)
              (hg'_anti (Fin.le_last j)))) (by positivity)) (hp'_pos r).le
      have hle2 : ∑ r ∈ Finset.Iio j, 2 * L * Real.log (g' r / g' (Fin.last n)) * p' r ≤
          ∑ r ∈ Finset.Iio (Fin.last n), 2 * L * Real.log (g' r / g' (Fin.last n)) * p' r :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun r hr =>
          Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hr).trans_le (Fin.le_last j)))
          fun r _ _ => mul_nonneg (mul_nonneg (by positivity)
            (Real.log_nonneg ((one_le_div (hg'_pos _)).mpr (hg'_anti (Fin.le_last r)))))
            (hp'_pos r).le
      exact (hle1.trans hle2).trans_lt hsum_n1
    exact (optimal_kernel_sum_lt_one_iff hLpos hp'_pos hg'_anti hg'_pos (hk' j)).2
      ((optimal_kernel_sum_lt_one_iff hLpos hp'_pos hg'_anti hg'_pos (hk' j)).1.mpr
        ⟨hlog_j, hsum_j⟩) l hlj
  rw [kernelRowObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [hk'_formula l (Finset.mem_Iio.mp hl)]
  have hlog_j : Real.log (g' l / g' j) < 1 / L :=
    ((Real.log_le_log (div_pos (hg'_pos l) (hg'_pos j))
      (div_le_div_of_nonneg_right (hg'_anti (Fin.zero_le l)) (hg'_pos j).le)).trans
      (Real.log_le_log (div_pos (hg'_pos 0) (hg'_pos j))
        (div_le_div_of_nonneg_left (hg'_pos 0).le (hg'_pos _)
          (hg'_anti (Fin.le_last j))))).trans_lt hlog_n1
  have hle2 : 2 * L * Real.log (g' l / g' j) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hlog_j.le (by positivity : 0 ≤ 2 * L)
    rwa [mul_one_div, mul_div_cancel_right₀ _ hLpos.ne'] at this
  rw [psi_of_le_two hle2, log_div_eq_neg (hg'_pos j) (hg'_pos l)]
  field_simp [hLpos.ne']; ring

private lemma kernel_ind_lt_one_ge_gstar {n : ℕ} {p g : Fin (n + 2) → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (hg_anti : Antitone g) (hg_pos : ∀ i, 0 < g i) {L : ℝ} (hL : 1.12 ≤ L)
    (k : Fin (n + 2) → Fin (n + 2) → ℝ) (hk : ∀ i, IsOptimalKernelRow p g L i (k i))
    {g' : Fin (n + 1) → ℝ} (hg'_def : ∀ j : Fin (n + 1), g' j = g j.castSucc)
    (hg'_anti : Antitone g') (hg'_pos : ∀ j, 0 < g' j) {C gstar : ℝ}
    (hgstar_pos : 0 < gstar) (hlog0_star : Real.log (g' 0 / gstar) ≤ 1 / L)
    (hsum2_star : ∑ j : Fin (n + 1), 2 * L * Real.log (g' j / gstar) * p j.castSucc ≤ 1)
    (hC_base : C + (p (Fin.last (n + 1)) / g' (Fin.last n)) *
        Real.exp (-L * ∑ j : Fin (n + 1),
          (Real.log (g' j / g' (Fin.last n))) ^ 2 * p j.castSucc) ≤
      1 / (∑ j : Fin (n + 1), p j.castSucc * g' j +
        p (Fin.last (n + 1)) * g' (Fin.last n)))
    (h_head_le : ∑ j : Fin (n + 1), (p j.castSucc / g' j) *
      Real.exp (kernelRowObj p g L j.castSucc (k j.castSucc)) ≤ C)
    (hgm : gstar ≤ g (Fin.last (n + 1))) :
    ∑ j : Fin (n + 1), (p j.castSucc / g' j) *
        Real.exp (kernelRowObj p g L j.castSucc (k j.castSucc)) +
      (p (Fin.last (n + 1)) / g (Fin.last (n + 1))) *
        Real.exp (kernelRowObj p g L (Fin.last (n + 1)) (k (Fin.last (n + 1)))) ≤
      1 / (∑ j : Fin (n + 1), p j.castSucc * g' j +
        p (Fin.last (n + 1)) * g (Fin.last (n + 1))) := by
  have hLpos : 0 < L := by linarith
  let m1 : ℕ := n + 1
  let w : Fin (n + 2) → ℝ := fun i =>
    if hi : i.1 < m1 then 2 * L * Real.log (g' ⟨i.1, hi⟩ / g (Fin.last m1)) else 0
  have hw_val : ∀ j : Fin m1, w j.castSucc = 2 * L * Real.log (g' j / g (Fin.last m1)) :=
    fun j => by
      dsimp [w]
      split_ifs with h
      · rfl
      · exact absurd j.2 h
  have hlog_m : Real.log (g' 0 / g (Fin.last m1)) ≤ 1 / L :=
    (Real.log_le_log (div_pos (hg'_pos 0) (hg_pos _))
      (div_le_div_of_nonneg_left (hg'_pos 0).le hgstar_pos hgm)).trans hlog0_star
  have hsum_m : ∑ j : Fin m1, 2 * L * Real.log (g' j / g (Fin.last m1)) * p j.castSucc ≤ 1 :=
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hg'_pos j) (hg_pos _))
        (div_le_div_of_nonneg_left (hg'_pos j).le hgstar_pos hgm)) (by positivity))
      (hp_pos _).le).trans hsum2_star
  have hw_feas : IsFeasibleKernelRow p (Fin.last m1) w := ⟨fun l hl => by
    have hlm1 : l.1 < m1 := Fin.lt_def.mp hl
    have hln : 0 ≤ Real.log (g' ⟨l.1, hlm1⟩ / g (Fin.last m1)) := by
      rw [hg'_def ⟨l.1, hlm1⟩]
      exact Real.log_nonneg ((one_le_div (hg_pos _)).mpr (hg_anti hl.le))
    rw [show l = (⟨l.1, hlm1⟩ : Fin m1).castSucc from rfl, hw_val]
    exact mul_nonneg (by positivity) hln, by
    rw [sum_Iio_last, Finset.sum_congr rfl fun j _ => by rw [hw_val j]]; exact hsum_m⟩
  have hw_obj : kernelRowObj p g L (Fin.last m1) w =
      -L * ∑ j : Fin m1, (Real.log (g' j / g (Fin.last m1))) ^ 2 * p j.castSucc := by
    rw [kernelRowObj_def, sum_Iio_last, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlog_l : Real.log (g' j / g (Fin.last m1)) ≤ 1 / L :=
      (Real.log_le_log (div_pos (hg'_pos j) (hg_pos _))
        (div_le_div_of_nonneg_right (hg'_anti (Fin.zero_le j)) (hg_pos _).le)).trans hlog_m
    have hwl_le2 : w j.castSucc ≤ 2 := by
      rw [hw_val j]; have := mul_le_mul_of_nonneg_left hlog_l (by positivity : 0 ≤ 2 * L)
      rwa [mul_one_div, mul_div_cancel_right₀ _ hLpos.ne'] at this
    rw [psi_of_le_two hwl_le2, hw_val j, ← hg'_def j, log_div_eq_neg (hg_pos _) (hg'_pos j)]
    field_simp [hLpos.ne']; ring
  have htail_le : (p (Fin.last m1) / g (Fin.last m1)) *
      Real.exp (kernelRowObj p g L (Fin.last m1) (k (Fin.last m1))) ≤
      (p (Fin.last m1) / g (Fin.last m1)) *
        Real.exp (-L * ∑ j : Fin m1, (Real.log (g' j / g (Fin.last m1))) ^ 2 * p j.castSucc) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (((hk (Fin.last m1)).1.2 w hw_feas).trans_eq
      hw_obj)) (div_nonneg (hp_pos _).le (hg_pos _).le)
  exact (add_le_add h_head_le htail_le).trans (kernel_last_step_le (Nat.succ_pos n) hL hp_pos
    hp_sum hg'_anti hg'_pos (hg_pos (Fin.last m1))
    (hg'_def (Fin.last n) ▸ hg_anti (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _) |>.trans
      (Fin.le_last _))) hC_base hlog_m)

private lemma kernel_ind_lt_one_lt_gstar {n : ℕ} {p g : Fin (n + 2) → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (hg_pos : ∀ i, 0 < g i) {L : ℝ} (hL : 1.12 ≤ L)
    (k : Fin (n + 2) → Fin (n + 2) → ℝ) (hk : ∀ i, IsOptimalKernelRow p g L i (k i))
    {g' : Fin (n + 1) → ℝ} (hg'_def : ∀ j : Fin (n + 1), g' j = g j.castSucc)
    (hg'_anti : Antitone g') (hg'_pos : ∀ j, 0 < g' j)
    {C t1 t2 gstar S_p : ℝ} (hS_p_pos : 0 < S_p)
    (ht1 : t1 = Real.log (g' 0) - 1 / L)
    (ht2 : t2 = (∑ j : Fin (n + 1), 2 * L * Real.log (g' j) * p j.castSucc - 1) / (2 * L * S_p))
    (hgstar_pos : 0 < gstar) (hgstar_log : Real.log gstar = max t1 t2)
    (hsum_split_log : ∀ y : ℝ, 0 < y →
      ∑ j : Fin (n + 1), 2 * L * Real.log (g' j / y) * p j.castSucc =
        (∑ j : Fin (n + 1), 2 * L * Real.log (g' j) * p j.castSucc) - 2 * L * S_p * Real.log y)
    (hgstar_lt : gstar < g' (Fin.last n)) (hlog0_star : Real.log (g' 0 / gstar) ≤ 1 / L)
    (hsum2_star : ∑ j : Fin (n + 1), 2 * L * Real.log (g' j / gstar) * p j.castSucc ≤ 1)
    (hC_base : C + (p (Fin.last (n + 1)) / g' (Fin.last n)) *
        Real.exp (-L * ∑ j : Fin (n + 1),
          (Real.log (g' j / g' (Fin.last n))) ^ 2 * p j.castSucc) ≤
      1 / (∑ j : Fin (n + 1), p j.castSucc * g' j +
        p (Fin.last (n + 1)) * g' (Fin.last n)))
    (h_head_le : ∑ j : Fin (n + 1), (p j.castSucc / g' j) *
      Real.exp (kernelRowObj p g L j.castSucc (k j.castSucc)) ≤ C)
    (hgm : ¬ gstar ≤ g (Fin.last (n + 1))) :
    ∑ j : Fin (n + 1), (p j.castSucc / g' j) *
        Real.exp (kernelRowObj p g L j.castSucc (k j.castSucc)) +
      (p (Fin.last (n + 1)) / g (Fin.last (n + 1))) *
        Real.exp (kernelRowObj p g L (Fin.last (n + 1)) (k (Fin.last (n + 1)))) ≤
      1 / (∑ j : Fin (n + 1), p j.castSucc * g' j +
        p (Fin.last (n + 1)) * g (Fin.last (n + 1))) := by
  have hLpos : 0 < L := by linarith
  let m1 : ℕ := n + 1
  let kbase : Fin m1 → ℝ := fun j => 2 * L * Real.log (g' j / gstar)
  have hkbase_nonneg : ∀ j, 0 ≤ kbase j := fun j => by
    have hlog := Real.log_nonneg ((one_le_div hgstar_pos).mpr
      (hgstar_lt.le.trans (hg'_anti (Fin.le_last j))))
    dsimp [kbase]; positivity
  have hkbase_le2 : ∀ j, kbase j ≤ 2 := fun j => by
    have hlog := (Real.log_le_log (div_pos (hg'_pos j) hgstar_pos)
      (div_le_div_of_nonneg_right (hg'_anti (Fin.zero_le j)) hgstar_pos.le)).trans hlog0_star
    have := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * L)
    dsimp [kbase]; rwa [mul_one_div, mul_div_cancel_right₀ _ hLpos.ne'] at this
  let S_base : ℝ := ∑ j : Fin m1, kbase j * p j.castSucc
  let boost : ℝ := (1 - S_base) / p 0
  let w : Fin (n + 2) → ℝ := fun i =>
    if hi : i.1 < m1 then if i = 0 then kbase 0 + boost else kbase ⟨i.1, hi⟩ else 0
  have hw_val : ∀ j : Fin m1, w j.castSucc = if j = 0 then kbase 0 + boost else kbase j :=
    fun j => by
      by_cases hj0 : j = 0
      · subst hj0; simp [w]
      · have hne : j.castSucc ≠ 0 :=
          fun h => hj0 (Fin.castSucc_injective _ (h.trans Fin.castSucc_zero.symm))
        simp [w, j.2, hne, hj0]
  have hw_sum_one : ∑ l ∈ Finset.Iio (Fin.last m1), w l * p l = 1 := by
    rw [sum_Iio_last, Finset.sum_congr rfl fun j _ => by rw [hw_val j],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m1))]
    have htail : ∑ j ∈ Finset.univ.erase (0 : Fin m1),
          (if j = 0 then kbase 0 + boost else kbase j) * p j.castSucc =
        ∑ j ∈ Finset.univ.erase (0 : Fin m1), kbase j * p j.castSucc :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [htail]; simp only [↓reduceIte, add_mul]
    have hS_split := (Finset.add_sum_erase (Finset.univ : Finset (Fin m1))
      (fun j => kbase j * p j.castSucc) (Finset.mem_univ 0)).symm
    rw [Fin.castSucc_zero] at hS_split ⊢
    have hbp : boost * p 0 = 1 - S_base := div_mul_cancel₀ _ (hp_pos 0).ne'
    linarith
  have hw_feas : IsFeasibleKernelRow p (Fin.last m1) w := ⟨fun l hl => by
    have hlm1 : l.1 < m1 := Fin.lt_def.mp hl
    have hboost : 0 ≤ boost := div_nonneg (sub_nonneg.mpr hsum2_star) (hp_pos 0).le
    rw [show l = (⟨l.1, hlm1⟩ : Fin m1).castSucc from rfl, hw_val]; split_ifs
    · linarith [hkbase_nonneg 0]
    · exact hkbase_nonneg ⟨l.1, hlm1⟩, hw_sum_one.le⟩
  have h_boost_eq : Real.log (gstar / g' 0) * (kbase 0 + boost) + psi (kbase 0 + boost) / L =
      Real.log (gstar / g' 0) * kbase 0 + psi (kbase 0) / L := by
    by_cases hS1 : S_base = 1
    · rw [show boost = 0 by simp [boost, hS1], add_zero]
    · have ht2_lt_star : t2 < Real.log gstar := by
        rw [hgstar_log]; by_contra hge
        have ht2_eq : t2 = max t1 t2 := le_antisymm (le_max_right _ _) (not_lt.mp hge)
        have hS_eq : S_base = 1 := by
          dsimp [S_base, kbase]; rw [hsum_split_log gstar hgstar_pos, hgstar_log, ← ht2_eq, ht2]
          field_simp [hLpos.ne', hS_p_pos.ne']; ring
        exact hS1 hS_eq
      have ht1_eq : t1 = Real.log gstar := by
        rw [hgstar_log] at ht2_lt_star ⊢
        rcases le_total t1 t2 with h12 | h21
        · exfalso; rw [max_eq_right h12] at ht2_lt_star; exact lt_irrefl _ ht2_lt_star
        · exact (max_eq_left h21).symm
      have hlog_eq : Real.log (g' 0 / gstar) = 1 / L := by
        rw [Real.log_div (hg'_pos 0).ne' hgstar_pos.ne', ← ht1_eq, ht1]; ring
      have hkbase0 : kbase 0 = 2 := by dsimp [kbase]; rw [hlog_eq]; field_simp [hLpos.ne']
      have hboost : 0 ≤ boost := div_nonneg (sub_nonneg.mpr hsum2_star) (hp_pos 0).le
      rw [hkbase0, psi_two, psi_of_two_le (by linarith),
        log_div_eq_neg hgstar_pos (hg'_pos 0), hlog_eq]; ring
  have hw_obj : kernelRowObj p g L (Fin.last m1) w =
      Real.log (g (Fin.last m1) / gstar) -
        L * ∑ j : Fin m1, (Real.log (g' j / gstar)) ^ 2 * p j.castSucc := by
    rw [kernelRowObj_def]
    have h1 : ∑ l ∈ Finset.Iio (Fin.last m1),
          (Real.log (g (Fin.last m1) / g l) * w l + psi (w l) / L) * p l =
        Real.log (g (Fin.last m1) / gstar) * (∑ l ∈ Finset.Iio (Fin.last m1), w l * p l) +
          ∑ l ∈ Finset.Iio (Fin.last m1),
            (Real.log (gstar / g l) * w l + psi (w l) / L) * p l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hlog_split : Real.log (g (Fin.last m1) / g l) =
          Real.log (g (Fin.last m1) / gstar) + Real.log (gstar / g l) := by
        rw [← Real.log_mul (div_pos (hg_pos _) hgstar_pos).ne'
          (div_pos hgstar_pos (hg_pos _)).ne', div_mul_div_cancel₀ hgstar_pos.ne']
      rw [hlog_split]; ring
    rw [h1, hw_sum_one, mul_one]; congr 1; rw [sum_Iio_last]
    rw [Finset.sum_congr rfl fun j _ => by rw [hw_val j, ← hg'_def j],
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m1))]
    have htail : ∑ j ∈ Finset.univ.erase (0 : Fin m1),
          (Real.log (gstar / g' j) * (if j = 0 then kbase 0 + boost else kbase j) +
            psi (if j = 0 then kbase 0 + boost else kbase j) / L) * p j.castSucc =
        ∑ j ∈ Finset.univ.erase (0 : Fin m1),
          (Real.log (gstar / g' j) * kbase j + psi (kbase j) / L) * p j.castSucc :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    simp only [↓reduceIte, Fin.castSucc_zero]; rw [h_boost_eq, htail]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin m1))
      (fun j => (Real.log (gstar / g' j) * kbase j + psi (kbase j) / L) * p j.castSucc)
      (Finset.mem_univ 0)
    rw [Fin.castSucc_zero] at hadd
    rw [hadd, show -(L * ∑ j : Fin m1, Real.log (g' j / gstar) ^ 2 * p j.castSucc) =
      ∑ j : Fin m1, -(L * (Real.log (g' j / gstar) ^ 2 * p j.castSucc)) by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [psi_of_le_two (hkbase_le2 j), log_div_eq_neg hgstar_pos (hg'_pos j)]
    dsimp [kbase]; field_simp [hLpos.ne']; ring
  have hk_last_le := ((hk (Fin.last m1)).1.2 w hw_feas).trans_eq hw_obj
  have htail_le : (p (Fin.last m1) / g (Fin.last m1)) *
      Real.exp (kernelRowObj p g L (Fin.last m1) (k (Fin.last m1))) ≤
      (p (Fin.last m1) / gstar) *
        Real.exp (-L * ∑ j : Fin m1, (Real.log (g' j / gstar)) ^ 2 * p j.castSucc) := by
    calc (p (Fin.last m1) / g (Fin.last m1)) *
            Real.exp (kernelRowObj p g L (Fin.last m1) (k (Fin.last m1)))
          ≤ (p (Fin.last m1) / g (Fin.last m1)) * Real.exp (Real.log (g (Fin.last m1) / gstar) -
              L * ∑ j : Fin m1, (Real.log (g' j / gstar)) ^ 2 * p j.castSucc) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_last_le)
              (div_nonneg (hp_pos _).le (hg_pos _).le)
      _ = (p (Fin.last m1) / g (Fin.last m1)) * (g (Fin.last m1) / gstar) *
            Real.exp (-L * ∑ j : Fin m1, (Real.log (g' j / gstar)) ^ 2 * p j.castSucc) := by
          rw [sub_eq_add_neg, Real.exp_add,
            Real.exp_log (div_pos (hg_pos _) hgstar_pos), mul_assoc, neg_mul]
      _ = (p (Fin.last m1) / gstar) *
            Real.exp (-L * ∑ j : Fin m1, (Real.log (g' j / gstar)) ^ 2 * p j.castSucc) := by
          congr 1; field_simp [(hg_pos _).ne', hgstar_pos.ne']
  have h_step := kernel_last_step_le (Nat.succ_pos n) hL hp_pos hp_sum hg'_anti hg'_pos
    hgstar_pos hgstar_lt.le hC_base hlog0_star
  have h_den_le : ∑ j : Fin m1, p j.castSucc * g' j + p (Fin.last m1) * g (Fin.last m1) ≤
      ∑ j : Fin m1, p j.castSucc * g' j + p (Fin.last m1) * gstar := by
    have := mul_le_mul_of_nonneg_left (not_le.mp hgm).le (hp_pos (Fin.last m1)).le; linarith
  have h_den_pos : 0 < ∑ j : Fin m1, p j.castSucc * g' j + p (Fin.last m1) * g (Fin.last m1) :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ => mul_nonneg (hp_pos _).le (hg'_pos j).le)
      (mul_pos (hp_pos _) (hg_pos _))
  exact ((add_le_add h_head_le htail_le).trans h_step).trans
    (one_div_le_one_div_of_le h_den_pos h_den_le)

private lemma kernel_ind_lt_one {n : ℕ} {p g : Fin (n + 2) → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (hg_anti : Antitone g) (hg_pos : ∀ i, 0 < g i) {L : ℝ} (hL : 1.12 ≤ L)
    (k : Fin (n + 2) → Fin (n + 2) → ℝ) (hk : ∀ i, IsOptimalKernelRow p g L i (k i))
    {p' g' : Fin (n + 1) → ℝ} (hp'_def : ∀ j : Fin (n + 1),
      p' j = if j = Fin.last n then p j.castSucc + p (Fin.last (n + 1)) else p j.castSucc)
    (hg'_def : ∀ j : Fin (n + 1), g' j = g j.castSucc)
    (hp'_pos : ∀ j, 0 < p' j) (hg'_anti : Antitone g') (hg'_pos : ∀ j, 0 < g' j)
    (k' : Fin (n + 1) → Fin (n + 1) → ℝ) (hk' : ∀ j, IsOptimalKernelRow p' g' L j (k' j))
    (ih : ∑ i, (p' i / g' i) * Real.exp (kernelRowObj p' g' L i (k' i)) ≤ 1 / ∑ i, p' i * g' i)
    (h_row_eq : ∀ j : Fin (n + 1),
      kernelRowObj p g L j.castSucc (k j.castSucc) ≤ kernelRowObj p' g' L j (k' j))
    (hsum_last : ∑ l ∈ Finset.Iio (Fin.last n), k' (Fin.last n) l * p' l < 1) :
    ∑ i, (p i / g i) * Real.exp (kernelRowObj p g L i (k i)) ≤ 1 / ∑ i, p i * g i := by
  have hLpos : 0 < L := by linarith
  let m1 : ℕ := n + 1
  have hchar := optimal_kernel_sum_lt_one_iff hLpos hp'_pos hg'_anti hg'_pos (hk' (Fin.last n))
  obtain ⟨hlog_n1, hsum_n1⟩ := hchar.1.mp hsum_last
  have hobj'_eq := kernel_ind_lt_one_prev_obj hLpos hp'_pos hg'_anti hg'_pos k' hk' hlog_n1 hsum_n1
  let S_p : ℝ := ∑ j : Fin m1, p j.castSucc
  have hS_p_pos : 0 < S_p := Finset.sum_pos (fun j _ => hp_pos j.castSucc) ⟨0, Finset.mem_univ _⟩
  let t1 : ℝ := Real.log (g' 0) - 1 / L
  let t2 : ℝ := (∑ j : Fin m1, 2 * L * Real.log (g' j) * p j.castSucc - 1) / (2 * L * S_p)
  let gstar : ℝ := Real.exp (max t1 t2)
  have hgstar_pos : 0 < gstar := Real.exp_pos _
  have hgstar_log : Real.log gstar = max t1 t2 := Real.log_exp _
  have hsum_split_log : ∀ y : ℝ, 0 < y →
      ∑ j : Fin m1, 2 * L * Real.log (g' j / y) * p j.castSucc =
        (∑ j : Fin m1, 2 * L * Real.log (g' j) * p j.castSucc) - 2 * L * S_p * Real.log y :=
    fun y hy => by
      have h1 : ∀ j : Fin m1, 2 * L * Real.log (g' j / y) * p j.castSucc =
          2 * L * Real.log (g' j) * p j.castSucc - 2 * L * p j.castSucc * Real.log y :=
        fun j => by rw [Real.log_div (hg'_pos j).ne' hy.ne']; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]; congr 1
      dsimp [S_p]; rw [Finset.mul_sum]
  have ht1_lt : t1 < Real.log (g' (Fin.last n)) := by
    have hlog0' : Real.log (g' 0) - Real.log (g' (Fin.last n)) < 1 / L := by
      rwa [← Real.log_div (hg'_pos 0).ne' (hg'_pos (Fin.last n)).ne']
    dsimp [t1]; linarith
  have ht2_lt : t2 < Real.log (g' (Fin.last n)) := by
    have hsum_all : ∑ j : Fin m1, 2 * L * Real.log (g' j / g' (Fin.last n)) * p j.castSucc < 1 := by
      rw [Fin.sum_univ_castSucc]
      have hlast_zero : 2 * L * Real.log (g' (Fin.last n) / g' (Fin.last n)) *
          p (Fin.last n).castSucc = 0 := by simp [(hg'_pos _).ne']
      rw [hlast_zero, add_zero, ← sum_Iio_last (fun l =>
        2 * L * Real.log (g' l / g' (Fin.last n)) * p l.castSucc)]
      have hhead : ∑ l ∈ Finset.Iio (Fin.last n),
            2 * L * Real.log (g' l / g' (Fin.last n)) * p l.castSucc =
          ∑ l ∈ Finset.Iio (Fin.last n), 2 * L * Real.log (g' l / g' (Fin.last n)) * p' l :=
        Finset.sum_congr rfl fun l hl => by
          simp [hp'_def l, Fin.ne_of_lt (Finset.mem_Iio.mp hl)]
      rw [hhead]; exact hsum_n1
    rw [hsum_split_log _ (hg'_pos (Fin.last n))] at hsum_all
    dsimp [t2]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hgstar_lt : gstar < g' (Fin.last n) := by
    rw [← Real.exp_log (hg'_pos (Fin.last n))]; exact Real.exp_lt_exp.mpr (max_lt ht1_lt ht2_lt)
  have hlog0_star : Real.log (g' 0 / gstar) ≤ 1 / L := by
    rw [Real.log_div (hg'_pos 0).ne' hgstar_pos.ne', hgstar_log]
    have ht1' : Real.log (g' 0) - 1 / L ≤ max t1 t2 := le_max_left _ _
    linarith
  have hsum2_star : ∑ j : Fin m1, 2 * L * Real.log (g' j / gstar) * p j.castSucc ≤ 1 := by
    rw [hsum_split_log gstar hgstar_pos, hgstar_log]
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * L * S_p)).mp (le_max_right t1 t2)
    linarith
  let C : ℝ := ∑ j : Fin m1, (p j.castSucc / g' j) * Real.exp (kernelRowObj p' g' L j (k' j))
  have hC_base : C + (p (Fin.last m1) / g' (Fin.last n)) *
      Real.exp (-L * ∑ j : Fin m1, (Real.log (g' j / g' (Fin.last n))) ^ 2 * p j.castSucc) ≤
      1 / (∑ j : Fin m1, p j.castSucc * g' j + p (Fin.last m1) * g' (Fin.last n)) := by
    have hp_last : p' (Fin.last n) = p (Fin.last n).castSucc + p (Fin.last m1) := by
      simp [hp'_def (Fin.last n), m1]
    have h_lhs : C + (p (Fin.last m1) / g' (Fin.last n)) *
        Real.exp (-L * ∑ j : Fin m1, (Real.log (g' j / g' (Fin.last n))) ^ 2 * p j.castSucc) =
        ∑ j : Fin m1, (p' j / g' j) * Real.exp (kernelRowObj p' g' L j (k' j)) := by
      dsimp [C]
      rw [Fin.sum_univ_castSucc (fun j : Fin m1 =>
        (p' j / g' j) * Real.exp (kernelRowObj p' g' L j (k' j))),
        Fin.sum_univ_castSucc (fun j : Fin m1 =>
        (p j.castSucc / g' j) * Real.exp (kernelRowObj p' g' L j (k' j)))]
      have hhead : ∑ j : Fin n, (p j.castSucc.castSucc / g' j.castSucc) *
            Real.exp (kernelRowObj p' g' L j.castSucc (k' j.castSucc)) =
          ∑ j : Fin n, (p' j.castSucc / g' j.castSucc) *
            Real.exp (kernelRowObj p' g' L j.castSucc (k' j.castSucc)) :=
        Finset.sum_congr rfl fun j _ => by
          simp [hp'_def j.castSucc, (Fin.castSucc_lt_last j).ne]
      have hlast_exp : ∑ j : Fin m1, (Real.log (g' j / g' (Fin.last n))) ^ 2 * p j.castSucc =
          ∑ l ∈ Finset.Iio (Fin.last n), (Real.log (g' l / g' (Fin.last n))) ^ 2 * p' l := by
        rw [Fin.sum_univ_castSucc]
        have h0 : (Real.log (g' (Fin.last n) / g' (Fin.last n))) ^ 2 *
            p (Fin.last n).castSucc = 0 := by simp [(hg'_pos _).ne']
        rw [h0, add_zero, ← sum_Iio_last (fun l =>
          (Real.log (g' l / g' (Fin.last n))) ^ 2 * p l.castSucc)]
        exact Finset.sum_congr rfl fun l hl => by
          simp [hp'_def l, Fin.ne_of_lt (Finset.mem_Iio.mp hl)]
      rw [hobj'_eq (Fin.last n), ← hlast_exp, ← hhead, hp_last]; ring
    have h_rhs : ∑ j : Fin m1, p j.castSucc * g' j + p (Fin.last m1) * g' (Fin.last n) =
        ∑ j : Fin m1, p' j * g' j := by
      rw [Fin.sum_univ_castSucc (fun j : Fin m1 => p j.castSucc * g' j),
        Fin.sum_univ_castSucc (fun j : Fin m1 => p' j * g' j)]
      have hhead : ∑ j : Fin n, p j.castSucc.castSucc * g' j.castSucc =
          ∑ j : Fin n, p' j.castSucc * g' j.castSucc :=
        Finset.sum_congr rfl fun j _ => by
          simp [hp'_def j.castSucc, (Fin.castSucc_lt_last j).ne]
      rw [← hhead, hp_last]; ring
    rw [h_lhs, h_rhs]; exact ih
  have h_head_le : ∑ j : Fin m1, (p j.castSucc / g' j) *
      Real.exp (kernelRowObj p g L j.castSucc (k j.castSucc)) ≤ C :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h_row_eq j))
      (div_nonneg (hp_pos j.castSucc).le (hg'_pos j).le)
  rw [Fin.sum_univ_castSucc (fun i => (p i / g i) * Real.exp (kernelRowObj p g L i (k i))),
    Fin.sum_univ_castSucc (fun i => p i * g i)]
  simp_rw [← hg'_def]
  by_cases hgm : gstar ≤ g (Fin.last m1)
  · exact kernel_ind_lt_one_ge_gstar hp_pos hp_sum hg_anti hg_pos hL k hk hg'_def hg'_anti
      hg'_pos hgstar_pos hlog0_star hsum2_star hC_base h_head_le hgm
  · exact kernel_ind_lt_one_lt_gstar hp_pos hp_sum hg_pos hL k hk hg'_def hg'_anti hg'_pos
      hS_p_pos rfl rfl hgstar_pos hgstar_log hsum_split_log hgstar_lt hlog0_star hsum2_star hC_base
      h_head_le hgm

private lemma kernel_ind_eq_one {n : ℕ} {p g : Fin (n + 2) → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hg_anti : Antitone g) (hg_pos : ∀ i, 0 < g i) {L : ℝ}
    (k : Fin (n + 2) → Fin (n + 2) → ℝ) (hk : ∀ i, IsOptimalKernelRow p g L i (k i))
    {p' g' : Fin (n + 1) → ℝ} (hp'_def : ∀ j : Fin (n + 1),
      p' j = if j = Fin.last n then p j.castSucc + p (Fin.last (n + 1)) else p j.castSucc)
    (hg'_def : ∀ j : Fin (n + 1), g' j = g j.castSucc)
    (hp'_pos : ∀ j, 0 < p' j) (hg'_pos : ∀ j, 0 < g' j)
    (k' : Fin (n + 1) → Fin (n + 1) → ℝ) (hk' : ∀ j, IsOptimalKernelRow p' g' L j (k' j))
    (ih : ∑ i, (p' i / g' i) * Real.exp (kernelRowObj p' g' L i (k' i)) ≤ 1 / ∑ i, p' i * g' i)
    (h_row_eq : ∀ j : Fin (n + 1),
      kernelRowObj p g L j.castSucc (k j.castSucc) ≤ kernelRowObj p' g' L j (k' j))
    (hsum_one : ∑ l ∈ Finset.Iio (Fin.last n), k' (Fin.last n) l * p' l = 1) :
    ∑ i, (p i / g i) * Real.exp (kernelRowObj p g L i (k i)) ≤ 1 / ∑ i, p i * g i := by
  let m1 : ℕ := n + 1
  let i0 : Fin (n + 2) := (Fin.last n).castSucc
  let w : Fin (n + 2) → ℝ := fun l =>
    if hl : l.1 < n then k' (Fin.last n) ⟨l.1, hl.trans (Nat.lt_succ_self n)⟩ else 0
  have hw_lt : ∀ l : Fin n, w l.castSucc.castSucc = k' (Fin.last n) l.castSucc := fun l => by
    dsimp [w]
    split_ifs with h
    · rfl
    · exact absurd l.2 h
  have hw_sum_i0 : ∑ l ∈ Finset.Iio i0, w l * p l = 1 := by
    calc ∑ l ∈ Finset.Iio i0, w l * p l =
          ∑ l ∈ Finset.Iio (Fin.last n), w l.castSucc * p l.castSucc :=
          sum_Iio_castSucc (Fin.last n) (fun l => w l * p l)
      _ = ∑ l : Fin n, w l.castSucc.castSucc * p l.castSucc.castSucc := sum_Iio_last _
      _ = ∑ l : Fin n, k' (Fin.last n) l.castSucc * p' l.castSucc :=
          Finset.sum_congr rfl fun l _ => by
            rw [hw_lt l, hp'_def l.castSucc]; simp [(Fin.castSucc_lt_last l).ne]
      _ = ∑ l ∈ Finset.Iio (Fin.last n), k' (Fin.last n) l * p' l :=
          (sum_Iio_last (fun l => k' (Fin.last n) l * p' l)).symm
      _ = 1 := hsum_one
  have hIio : Finset.Iio (Fin.last m1) = insert i0 (Finset.Iio i0) := by
    ext x
    have hi0 : (i0 : ℕ) = n := by simp [i0]
    have hlast : (Fin.last m1 : ℕ) = n + 1 := by simp [m1]
    rw [Finset.mem_Iio, Finset.mem_insert, Finset.mem_Iio, Fin.lt_def, Fin.lt_def,
      Fin.ext_iff, hi0, hlast]
    omega
  have hw_feas : IsFeasibleKernelRow p (Fin.last m1) w := ⟨fun l _ => by
    dsimp [w]; split_ifs with hln
    · exact (hk' (Fin.last n)).1.1.1 ⟨l.1, hln.trans (Nat.lt_succ_self n)⟩ hln
    · exact le_rfl, by
    have hwi0 : w i0 = 0 := by dsimp [w, i0]; simp
    rw [hIio, Finset.sum_insert (by simp [i0]), hwi0, zero_mul, zero_add, hw_sum_i0]⟩
  have hw_obj : kernelRowObj p g L (Fin.last m1) w =
      Real.log (g (Fin.last m1) / g i0) +
        kernelRowObj p' g' L (Fin.last n) (k' (Fin.last n)) := by
    rw [kernelRowObj_def, hIio, Finset.sum_insert (by simp [i0])]
    have hwi0 : w i0 = 0 := by dsimp [w, i0]; simp
    rw [hwi0, mul_zero, psi_zero, zero_div, add_zero, zero_mul, zero_add]
    have hsplit : ∑ l ∈ Finset.Iio i0,
          (Real.log (g (Fin.last m1) / g l) * w l + psi (w l) / L) * p l =
        Real.log (g (Fin.last m1) / g i0) * (∑ l ∈ Finset.Iio i0, w l * p l) +
          ∑ l ∈ Finset.Iio i0, (Real.log (g i0 / g l) * w l + psi (w l) / L) * p l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hlog_add : Real.log (g (Fin.last m1) / g l) =
          Real.log (g (Fin.last m1) / g i0) + Real.log (g i0 / g l) := by
        rw [← Real.log_mul (div_pos (hg_pos _) (hg_pos _)).ne'
          (div_pos (hg_pos _) (hg_pos _)).ne', div_mul_div_cancel₀ (hg_pos _).ne']
      rw [hlog_add]; ring
    have hobj_i0 : ∑ l ∈ Finset.Iio i0, (Real.log (g i0 / g l) * w l + psi (w l) / L) * p l =
        kernelRowObj p' g' L (Fin.last n) (k' (Fin.last n)) := by
      rw [show i0 = (Fin.last n).castSucc from rfl, sum_Iio_castSucc, kernelRowObj_def,
        sum_Iio_last, sum_Iio_last]
      exact Finset.sum_congr rfl fun l _ => by
        rw [hw_lt l, hp'_def l.castSucc, hg'_def l.castSucc, hg'_def (Fin.last n)]
        simp [(Fin.castSucc_lt_last l).ne]
    rw [hsplit, hw_sum_i0, mul_one, hobj_i0]
  have htail_le : (p (Fin.last m1) / g (Fin.last m1)) *
      Real.exp (kernelRowObj p g L (Fin.last m1) (k (Fin.last m1))) ≤
      (p (Fin.last m1) / g' (Fin.last n)) *
        Real.exp (kernelRowObj p' g' L (Fin.last n) (k' (Fin.last n))) := by
    calc (p (Fin.last m1) / g (Fin.last m1)) *
            Real.exp (kernelRowObj p g L (Fin.last m1) (k (Fin.last m1)))
          ≤ (p (Fin.last m1) / g (Fin.last m1)) *
              Real.exp (kernelRowObj p g L (Fin.last m1) w) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((hk (Fin.last m1)).1.2 w hw_feas))
              (div_nonneg (hp_pos _).le (hg_pos _).le)
      _ = (p (Fin.last m1) / g (Fin.last m1)) * (g (Fin.last m1) / g i0) *
            Real.exp (kernelRowObj p' g' L (Fin.last n) (k' (Fin.last n))) := by
          rw [hw_obj, Real.exp_add, Real.exp_log (div_pos (hg_pos _) (hg_pos _)), mul_assoc]
      _ = (p (Fin.last m1) / g' (Fin.last n)) *
            Real.exp (kernelRowObj p' g' L (Fin.last n) (k' (Fin.last n))) := by
          congr 1
          dsimp [i0]; rw [hg'_def (Fin.last n)]; field_simp [(hg_pos _).ne']
  have hsum_le : ∑ i : Fin (n + 2), (p i / g i) * Real.exp (kernelRowObj p g L i (k i)) ≤
      ∑ j : Fin m1, (p' j / g' j) * Real.exp (kernelRowObj p' g' L j (k' j)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun j : Fin m1 =>
      (p' j / g' j) * Real.exp (kernelRowObj p' g' L j (k' j))),
      Fin.sum_univ_castSucc (fun j : Fin m1 =>
      (p j.castSucc / g j.castSucc) * Real.exp (kernelRowObj p g L j.castSucc (k j.castSucc)))]
    have hhead : ∑ j : Fin n, (p j.castSucc.castSucc / g' j.castSucc) *
            Real.exp (kernelRowObj p g L j.castSucc.castSucc (k j.castSucc.castSucc)) ≤
          ∑ j : Fin n, (p' j.castSucc / g' j.castSucc) *
            Real.exp (kernelRowObj p' g' L j.castSucc (k' j.castSucc)) :=
      Finset.sum_le_sum fun j _ => by
        rw [show p j.castSucc.castSucc = p' j.castSucc by
          rw [hp'_def j.castSucc]; simp [(Fin.castSucc_lt_last j).ne]]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h_row_eq j.castSucc))
          (div_nonneg (hp'_pos _).le (hg'_pos _).le)
    have hmid := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h_row_eq (Fin.last n)))
      (div_nonneg (hp_pos (Fin.last n).castSucc).le (hg'_pos (Fin.last n)).le)
    have hp_last : p' (Fin.last n) = p (Fin.last n).castSucc + p (Fin.last m1) := by
      simp [hp'_def (Fin.last n), m1]
    simp_rw [← hg'_def]
    rw [hp_last, add_div, add_mul]; linarith
  have hden_le : ∑ i : Fin (n + 2), p i * g i ≤ ∑ j : Fin m1, p' j * g' j := by
    rw [Fin.sum_univ_castSucc (fun i => p i * g i),
      Fin.sum_univ_castSucc (fun j : Fin m1 => p' j * g' j),
      Fin.sum_univ_castSucc (fun j : Fin m1 => p j.castSucc * g j.castSucc)]
    have hhead : ∑ j : Fin n, p j.castSucc.castSucc * g' j.castSucc =
        ∑ j : Fin n, p' j.castSucc * g' j.castSucc :=
      Finset.sum_congr rfl fun j _ => by
        rw [hp'_def j.castSucc]; simp [(Fin.castSucc_lt_last j).ne]
    have hp_last : p' (Fin.last n) = p (Fin.last n).castSucc + p (Fin.last m1) := by
      simp [hp'_def (Fin.last n), m1]
    have hmul := mul_le_mul_of_nonneg_left
      (hg_anti (Fin.le_last ((Fin.last n).castSucc))) (hp_pos (Fin.last m1)).le
    simp_rw [← hg'_def] at hmul ⊢
    rw [hhead, hp_last]; linarith
  have hden_pos : 0 < ∑ i : Fin (n + 2), p i * g i :=
    Finset.sum_pos (fun i _ => mul_pos (hp_pos i) (hg_pos i)) ⟨0, Finset.mem_univ _⟩
  exact (hsum_le.trans ih).trans (one_div_le_one_div_of_le hden_pos hden_le)

private lemma optimal_kernel_inequality_aux : ∀ m : ℕ,
    ∀ (p g : Fin m → ℝ), (∀ i, 0 < p i) → ∑ i, p i = 1 →
      Antitone g → (∀ i, 0 < g i) → ∀ {L : ℝ}, 1.12 ≤ L →
      ∀ k : Fin m → Fin m → ℝ, (∀ i, IsOptimalKernelRow p g L i (k i)) →
        ∑ i, (p i / g i) * Real.exp (kernelRowObj p g L i (k i)) ≤ 1 / ∑ i, p i * g i
  | 0, _, _, _, hp_sum, _, _, _, _, _, _ => by simp at hp_sum
  | 1, p, g, _, hp_sum, _, _, _, _, k, _ => by
      have h0 : Finset.Iio (0 : Fin 1) = ∅ := Finset.Iio_bot
      simp only [Fin.sum_univ_one] at hp_sum ⊢
      rw [kernelRowObj_def, h0, Finset.sum_empty, Real.exp_zero, mul_one, hp_sum, one_mul, one_div]
  | n + 2, p, g, hp_pos, hp_sum, hg_anti, hg_pos, L, hL, k, hk => by
      let m1 : ℕ := n + 1
      let i0 : Fin (n + 2) := (Fin.last n).castSucc
      let p' : Fin m1 → ℝ := fun j =>
        if j = Fin.last n then p j.castSucc + p (Fin.last m1) else p j.castSucc
      let g' : Fin m1 → ℝ := fun j => g j.castSucc
      have hp'_pos : ∀ j, 0 < p' j := fun j => by
        dsimp [p']; split_ifs
        · exact add_pos (hp_pos j.castSucc) (hp_pos (Fin.last m1))
        · exact hp_pos j.castSucc
      have hp'_sum : ∑ j : Fin m1, p' j = 1 := by
        rw [Fin.sum_univ_castSucc p']
        have hhead : ∑ j : Fin n, p' j.castSucc = ∑ j : Fin n, p j.castSucc.castSucc :=
          Finset.sum_congr rfl fun j _ => by simp [p', (Fin.castSucc_lt_last j).ne]
        rw [hhead, show p' (Fin.last n) = p i0 + p (Fin.last m1) by simp [p', i0], ← add_assoc,
          ← Fin.sum_univ_castSucc (fun j : Fin m1 => p j.castSucc), ← Fin.sum_univ_castSucc p]
        exact hp_sum
      have hg'_anti : Antitone g' := fun a b hab => hg_anti (Fin.castSucc_le_castSucc_iff.mpr hab)
      have hg'_pos : ∀ j, 0 < g' j := fun j => hg_pos j.castSucc
      have hk'_ex : ∀ j : Fin m1, ∃ row, IsOptimalKernelRow p' g' L j row :=
        fun j => exists_isOptimalKernelRow hp'_pos j
      let k' : Fin m1 → Fin m1 → ℝ := fun j => Classical.choose (hk'_ex j)
      have hk' : ∀ j, IsOptimalKernelRow p' g' L j (k' j) :=
        fun j => Classical.choose_spec (hk'_ex j)
      have ih := optimal_kernel_inequality_aux m1 p' g' hp'_pos hp'_sum hg'_anti hg'_pos hL k' hk'
      have h_row_eq : ∀ j : Fin m1,
          kernelRowObj p g L j.castSucc (k j.castSucc) ≤
            kernelRowObj p' g' L j (k' j) := fun j => by
        let w : Fin (n + 2) → ℝ := fun l => if hl : l.1 < m1 then k' j ⟨l.1, hl⟩ else 0
        have hw_feas : IsFeasibleKernelRow p j.castSucc w := ⟨fun l hl => by
          have hlm1 : l.1 < m1 := (Fin.lt_def.mp hl).trans j.2
          have hlj : (⟨l.1, hlm1⟩ : Fin m1) < j := hl
          simpa [w, hlm1] using (hk' j).1.1.1 ⟨l.1, hlm1⟩ hlj, by
          rw [sum_Iio_castSucc]
          have hsum : ∑ l ∈ Finset.Iio j, w l.castSucc * p l.castSucc =
              ∑ l ∈ Finset.Iio j, k' j l * p' l := Finset.sum_congr rfl fun l hl => by
            simp [w, l.2, p', Fin.ne_of_lt ((Finset.mem_Iio.mp hl).trans_le (Fin.le_last j))]
          rw [hsum]; exact (hk' j).1.1.2⟩
        have hw_obj : kernelRowObj p g L j.castSucc w = kernelRowObj p' g' L j (k' j) := by
          rw [kernelRowObj_def, sum_Iio_castSucc, kernelRowObj_def]
          exact Finset.sum_congr rfl fun l hl => by
            simp [w, l.2, p', g', Fin.ne_of_lt ((Finset.mem_Iio.mp hl).trans_le (Fin.le_last j))]
        exact ((hk j.castSucc).1.2 w hw_feas).trans_eq hw_obj
      by_cases hsum_last : ∑ l ∈ Finset.Iio (Fin.last n), k' (Fin.last n) l * p' l < 1
      · exact kernel_ind_lt_one hp_pos hp_sum hg_anti hg_pos hL k hk
          (fun _ => rfl) (fun _ => rfl) hp'_pos hg'_anti hg'_pos k' hk' ih h_row_eq hsum_last
      · exact kernel_ind_eq_one hp_pos hg_anti hg_pos k hk
          (fun _ => rfl) (fun _ => rfl) hp'_pos hg'_pos k' hk' ih h_row_eq
          (le_antisymm (hk' (Fin.last n)).1.1.2 (not_lt.mp hsum_last))

/-- Panchenko's finite-atom kernel inequality for `1.12 ≤ L`. -/
theorem exists_kernel_inequality {m : ℕ} (p g : Fin m → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hg_anti : Antitone g) (hg_pos : ∀ i, 0 < g i) {L : ℝ} (hL : 1.12 ≤ L) :
    ∃ k : Fin m → Fin m → ℝ,
      (∀ i j, j < i → 0 ≤ k i j) ∧
      (∀ i, ∑ j ∈ Finset.Iio i, k i j * p j ≤ 1) ∧
      ∑ i, (p i / g i) * Real.exp
        (∑ j ∈ Finset.Iio i, (Real.log (g i / g j) * k i j + psi (k i j) / L) * p j) ≤
        1 / ∑ i, p i * g i := by
  have hk_ex : ∀ i : Fin m, ∃ row, IsOptimalKernelRow p g L i row :=
    fun i => exists_isOptimalKernelRow hp_pos i
  let k : Fin m → Fin m → ℝ := fun i => Classical.choose (hk_ex i)
  have hk : ∀ i, IsOptimalKernelRow p g L i (k i) := fun i => Classical.choose_spec (hk_ex i)
  exact ⟨k, fun i j hj => (hk i).1.1.1 j hj, fun i => (hk i).1.1.2,
    optimal_kernel_inequality_aux m p g hp_pos hp_sum hg_anti hg_pos hL k hk⟩

private lemma sum_filter_lt_r {m r : ℕ} (hrm : r ≤ m) (s : Finset (Fin m))
    (hs : ∀ j : Fin r, ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ ∈ s) (f : Fin m → ℝ) :
    ∑ l ∈ s.filter (fun l : Fin m => (l : ℕ) < r), f l =
      ∑ j : Fin r, f ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ :=
  Finset.sum_bij' (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
    (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) (fun _ _ => Finset.mem_univ _)
    (fun j _ => Finset.mem_filter.mpr ⟨hs j, j.2⟩) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

private lemma sum_Iio_lt_r {m r : ℕ} (hrm : r ≤ m) {i : Fin m} (hi : (i : ℕ) < r) (f : Fin m → ℝ) :
    ∑ l ∈ Finset.Iio i, f l =
      ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j : Fin r => (j : ℕ) < (i : ℕ)),
        f ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ :=
  Finset.sum_bij' (fun l hl => ⟨l.1, (Fin.lt_def.mp (Finset.mem_Iio.mp hl)).trans hi⟩)
    (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)
    (fun _ hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp (Finset.mem_Iio.mp hl)⟩)
    (fun _ hj => Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private lemma sum_fin_r_split {r : ℕ} (ir : Fin r) (f : Fin r → ℝ)
    (hf : ∀ j : Fin r, ir.1 < j.1 → f j = 0) :
    ∑ j : Fin r, f j = f ir + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < ir.1), f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ir),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ir) (fun j : Fin r => j.1 < ir.1)]
  have hzero : ∑ j ∈ (Finset.univ.erase ir).filter (fun j : Fin r => ¬ j.1 < ir.1), f j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_filter, Finset.mem_erase] at hj
      exact hf j (lt_of_le_of_ne (not_lt.mp hj.2) fun h => hj.1.1 (Fin.ext h.symm))
  have hfilt : (Finset.univ.erase ir).filter (fun j : Fin r => j.1 < ir.1) =
      Finset.univ.filter (fun j : Fin r => j.1 < ir.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => h.ne (congr_arg Fin.val heq), h⟩⟩
  rw [hzero, add_zero, hfilt]

private lemma zero_tail_decomp {m r : ℕ} (hrm : r ≤ m) (p : Fin m → ℝ) (hp_pos : ∀ i, 0 < p i)
    (g : Fin r → ℝ) (hg_pos : ∀ j, 0 < g j) {L eps : ℝ} (heps_pos : 0 < eps)
    (gPad : Fin m → ℝ) (hgPad_lt : ∀ j : Fin r, gPad ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = g j)
    (k_row : Fin m → ℝ) (mu_row : Fin r → ℝ)
    (hmu_eq : ∀ j : Fin r, mu_row j = k_row ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
      p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)
    {i : Fin m} (hi : ¬ (i : ℕ) < r) (hpad_i : gPad i = eps) :
    ∑ l ∈ Finset.Iio i, (Real.log (gPad i / gPad l) * k_row l + psi (k_row l) / L) * p l =
      (∑ j : Fin r, mu_row j) * Real.log eps + ∑ j : Fin r, mu_row j * Real.log (1 / g j) +
        (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
          psi (mu_row j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L +
        ∑ l ∈ (Finset.Iio i).filter (fun l : Fin m => ¬ (l : ℕ) < r),
          (Real.log (gPad i / gPad l) * k_row l + psi (k_row l) / L) * p l := by
  have hir : r ≤ i.1 := not_lt.mp hi
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iio i) (fun l : Fin m => (l : ℕ) < r),
    sum_filter_lt_r hrm (Finset.Iio i) (fun j => Finset.mem_Iio.mpr (j.2.trans_le hir))]
  have hbij : ∑ j : Fin r, (Real.log (gPad i / gPad ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) *
          k_row ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ +
          psi (k_row ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) / L) * p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ =
      ∑ j : Fin r, (mu_row j * Real.log eps + mu_row j * Real.log (1 / g j) +
        (if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
          psi (mu_row j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) :=
    Finset.sum_congr rfl fun j _ => by
      have hne : (j : ℕ) ≠ (i : ℕ) := (j.2.trans_le hir).ne
      have hlog_id : Real.log (gPad i / gPad ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) =
          Real.log eps + Real.log (1 / g j) := by
        rw [hpad_i, hgPad_lt j, ← Real.log_mul heps_pos.ne' (one_div_pos.mpr (hg_pos j)).ne',
          mul_one_div]
      rw [hmu_eq j, hlog_id, mul_div_cancel_right₀ _ (hp_pos _).ne']
      simp only [hne, ↓reduceIte]; ring
  rw [hbij, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]

private lemma zero_tail_term_le {m r : ℕ} (hrm : r ≤ m) (p : Fin m → ℝ) (hp_pos : ∀ i, 0 < p i)
    (g : Fin r → ℝ) (hg_pos : ∀ j, 0 < g j) {L eps : ℝ} (heps_pos : 0 < eps) (heps_lt : eps < 1)
    (gPad : Fin m → ℝ) (hgPad_pos : ∀ l, 0 < gPad l)
    (hgPad_lt : ∀ j : Fin r, gPad ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = g j)
    (i : Fin m) (hpad_ge : ¬ (i : ℕ) < r → gPad i = eps)
    (k_row : Fin m → ℝ) (mu_row : Fin r → ℝ)
    (hmu_lt : (i : ℕ) < r → ∀ j : Fin r,
      mu_row j = if (j : ℕ) < (i : ℕ) then
          k_row ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩
        else if (j : ℕ) = (i : ℕ) then 1 - ∑ l ∈ Finset.Iio i, k_row l * p l else 0)
    (hmu_ge : ¬ (i : ℕ) < r → ∀ j : Fin r,
      mu_row j = k_row ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)
    (hq_le1 : ¬ (i : ℕ) < r → ∑ j : Fin r, mu_row j ≤ 1)
    (htail_nn : 0 ≤ ∑ l ∈ (Finset.Iio i).filter (fun l : Fin m => ¬ (l : ℕ) < r),
      (Real.log (gPad i / gPad l) * k_row l + psi (k_row l) / L) * p l) :
    p i * Real.exp (∑ j : Fin r, mu_row j * Real.log (1 / g j) +
        (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
          psi (mu_row j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) ≤
      (p i / gPad i) * Real.exp (∑ l ∈ Finset.Iio i,
        (Real.log (gPad i / gPad l) * k_row l + psi (k_row l) / L) * p l) := by
  by_cases hi : (i : ℕ) < r
  · let ir : Fin r := ⟨i.1, hi⟩
    have hpad_i : gPad i = g ir := hgPad_lt ir
    have hlog_eq : ∑ j : Fin r, mu_row j * Real.log (1 / g j) =
        Real.log (1 / g ir) +
          ∑ l ∈ Finset.Iio i, Real.log (gPad i / gPad l) * k_row l * p l := by
      rw [sum_fin_r_split ir _ fun j hj => by
          change (i : ℕ) < (j : ℕ) at hj
          rw [hmu_lt hi j]; split_ifs <;> first | omega | simp,
        show mu_row ir = 1 - ∑ l ∈ Finset.Iio i, k_row l * p l by rw [hmu_lt hi ir]; simp [ir]]
      have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < ir.1),
            mu_row j * Real.log (1 / g j) =
          ∑ l ∈ Finset.Iio i, k_row l * p l * Real.log (1 / gPad l) := by
        rw [sum_Iio_lt_r hrm hi]
        exact Finset.sum_congr rfl fun j hj => by
          have hji : (j : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hj).2
          rw [hmu_lt hi j, hgPad_lt j]; simp only [hji, ↓reduceIte]
      rw [hrest]
      have hdiff : ∑ l ∈ Finset.Iio i, k_row l * p l * Real.log (1 / gPad l) -
            (∑ l ∈ Finset.Iio i, k_row l * p l) * Real.log (1 / g ir) =
          ∑ l ∈ Finset.Iio i, Real.log (gPad i / gPad l) * k_row l * p l := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_; rw [hpad_i]
        have hlog_id : Real.log (1 / gPad l) - Real.log (1 / g ir) =
            Real.log (g ir / gPad l) := by
          rw [Real.log_div one_ne_zero (hgPad_pos l).ne',
            Real.log_div one_ne_zero (hg_pos ir).ne',
            Real.log_div (hg_pos ir).ne' (hgPad_pos l).ne']; ring
        calc k_row l * p l * Real.log (1 / gPad l) - k_row l * p l * Real.log (1 / g ir)
            = (Real.log (1 / gPad l) - Real.log (1 / g ir)) * k_row l * p l := by ring
          _ = Real.log (g ir / gPad l) * k_row l * p l := by rw [hlog_id]
      linarith
    have hpsi_eq : (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
          p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
            psi (mu_row j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L =
        ∑ l ∈ Finset.Iio i, (psi (k_row l) / L) * p l := by
      rw [sum_fin_r_split ir _ fun j hj => by
          change (i : ℕ) < (j : ℕ) at hj
          rw [hmu_lt hi j]; split_ifs <;> first | omega | simp,
        show (if (ir : ℕ) = (i : ℕ) then (0 : ℝ) else _) = 0 by simp [ir],
        zero_add, Finset.sum_div, sum_Iio_lt_r hrm hi]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : (j : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hj).2
      simp only [hji.ne, ↓reduceIte, hmu_lt hi j, hji]
      rw [mul_div_cancel_right₀ _ (hp_pos _).ne']; ring
    rw [hlog_eq, hpsi_eq, hpad_i]
    have hhexp : p i * Real.exp (Real.log (1 / g ir) +
          ∑ l ∈ Finset.Iio i, Real.log (g ir / gPad l) * k_row l * p l +
          ∑ l ∈ Finset.Iio i, (psi (k_row l) / L) * p l) =
        (p i / g ir) * Real.exp (∑ l ∈ Finset.Iio i,
          (Real.log (g ir / gPad l) * k_row l + psi (k_row l) / L) * p l) := by
      rw [add_assoc, Real.exp_add, Real.exp_log (one_div_pos.mpr (hg_pos ir)), ← mul_assoc,
        mul_one_div]
      congr 2; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    exact hhexp.le
  · have hpad_i : gPad i = eps := hpad_ge hi
    have h_eps_pow : 0 ≤ -(1 - ∑ j : Fin r, mu_row j) * Real.log eps :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (hq_le1 hi)))
        (Real.log_neg heps_pos heps_lt).le
    have h_rhs_eq : (p i / gPad i) * Real.exp (∑ l ∈ Finset.Iio i,
          (Real.log (gPad i / gPad l) * k_row l + psi (k_row l) / L) * p l) =
        p i * Real.exp (-(1 - ∑ j : Fin r, mu_row j) * Real.log eps +
          (∑ j : Fin r, mu_row j * Real.log (1 / g j) +
            (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
              psi (mu_row j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) +
          ∑ l ∈ (Finset.Iio i).filter (fun l : Fin m => ¬ (l : ℕ) < r),
            (Real.log (gPad i / gPad l) * k_row l + psi (k_row l) / L) * p l) := by
      rw [zero_tail_decomp hrm p hp_pos g hg_pos heps_pos gPad hgPad_lt k_row mu_row
        (hmu_ge hi) hi hpad_i]
      have h_inv_eps : p i / gPad i = p i * Real.exp (-Real.log eps) := by
        rw [hpad_i, Real.exp_neg, Real.exp_log heps_pos, div_eq_mul_inv]
      rw [h_inv_eps, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h_rhs_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hp_pos i).le

private lemma zero_tail_sum_tendsto_one {m r : ℕ} (hr0 : 0 < r) (hrm : r ≤ m)
    (p : Fin m → ℝ) (hp_pos : ∀ i, 0 < p i) (g : Fin r → ℝ) (hg_anti : Antitone g)
    (hg_pos : ∀ j, 0 < g j) {L eps0 : ℝ} (hLpos : 0 < L) (heps0_pos : 0 < eps0)
    (gPad : ℕ → Fin m → ℝ) (hgPad_pos : ∀ n l, 0 < gPad n l)
    (hgPad_lt : ∀ n (j : Fin r), gPad n ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ = g j)
    (k : ℕ → Fin m → Fin m → ℝ) (mu : ℕ → Fin m → Fin r → ℝ)
    (hmu_ge : ∀ n (i : Fin m), ¬ (i : ℕ) < r → ∀ j : Fin r,
      mu n i j = k n i ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)
    (hmu_box : ∀ n i j, mu n i j ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM : ∀ n, ∑ a : Fin m, (p a / gPad n a) * Real.exp (∑ l ∈ Finset.Iio a,
      (Real.log (gPad n a / gPad n l) * k n a l + psi (k n a l) / L) * p l) ≤ M)
    (htail_nn : ∀ n (i : Fin m),
      0 ≤ ∑ l ∈ (Finset.Iio i).filter (fun l : Fin m => ¬ (l : ℕ) < r),
        (Real.log (gPad n i / gPad n l) * k n i l + psi (k n i l) / L) * p l)
    {i : Fin m} (hi : ¬ (i : ℕ) < r) (hq_le1 : ∀ n, ∑ j : Fin r, mu n i j ≤ 1)
    (hpad_i : ∀ n, gPad n i = eps0 / (n + 1 : ℝ)) :
    Filter.Tendsto (fun n => ∑ j : Fin r, mu n i j) Filter.atTop (𝓝 1) := by
  let eps : ℕ → ℝ := fun n => eps0 / (n + 1 : ℝ)
  have heps_pos : ∀ n, 0 < eps n := fun n => div_pos heps0_pos (by positivity)
  let B : ℝ := |Real.log (g ⟨0, hr0⟩)|
  have hlow_log : ∀ n, -B ≤ ∑ j : Fin r, mu n i j * Real.log (1 / g j) := fun n => by
    have hterm : ∀ j : Fin r, mu n i j * (-B) ≤ mu n i j * Real.log (1 / g j) := fun j =>
      mul_le_mul_of_nonneg_left (by
        have hlog_le : Real.log (g j) ≤ Real.log (g ⟨0, hr0⟩) :=
          Real.log_le_log (hg_pos j) (hg_anti (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))
        have hle_abs : Real.log (g j) ≤ B := hlog_le.trans (le_abs_self _)
        rw [one_div, Real.log_inv]
        exact neg_le_neg hle_abs) (hmu_box n i j).1
    calc -B = 1 * (-B) := by ring
      _ ≤ (∑ j : Fin r, mu n i j) * (-B) :=
          mul_le_mul_of_nonpos_right (hq_le1 n) (neg_nonpos.mpr (abs_nonneg _))
      _ = ∑ j : Fin r, mu n i j * (-B) := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin r, mu n i j * Real.log (1 / g j) := Finset.sum_le_sum fun j _ => hterm j
  have hbound_n : ∀ n, 0 ≤ 1 - ∑ j : Fin r, mu n i j ∧
      (1 - ∑ j : Fin r, mu n i j) * (-Real.log (eps n)) ≤
        Real.log (M / (p i * Real.exp (-B))) := by
    intro n; refine ⟨sub_nonneg.mpr (hq_le1 n), ?_⟩
    let gsum : Fin m → ℝ := fun a => (p a / gPad n a) * Real.exp
      (∑ l ∈ Finset.Iio a, (Real.log (gPad n a / gPad n l) * k n a l + psi (k n a l) / L) * p l)
    have hterm_i : gsum i ≤ M :=
      (Finset.single_le_sum (f := gsum) (fun a _ => mul_nonneg
        (div_nonneg (hp_pos a).le (hgPad_pos n a).le) (Real.exp_pos _).le)
        (Finset.mem_univ i)).trans (hM n)
    have hpsi_nonneg : 0 ≤ (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
        p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
          psi (mu n i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L :=
      div_nonneg (Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (hp_pos _).le (psi_nonneg _)) hLpos.le
    have h_sum_ge : (∑ j : Fin r, mu n i j) * Real.log (eps n) + (-B) ≤
        ∑ l ∈ Finset.Iio i,
          (Real.log (gPad n i / gPad n l) * k n i l + psi (k n i l) / L) * p l := by
      rw [zero_tail_decomp hrm p hp_pos g hg_pos (heps_pos n) (gPad n) (hgPad_lt n)
        (k n i) (mu n i) (hmu_ge n i hi) hi (hpad_i n)]
      linarith [hlow_log n, hpsi_nonneg, htail_nn n i]
    have h_exp_le : p i * Real.exp (-B) *
          Real.exp ((1 - ∑ j : Fin r, mu n i j) * (-Real.log (eps n))) ≤ gsum i := by
      have h_eq : p i * Real.exp (-B) *
            Real.exp ((1 - ∑ j : Fin r, mu n i j) * (-Real.log (eps n))) =
          (p i / gPad n i) * Real.exp ((∑ j : Fin r, mu n i j) * Real.log (eps n) + (-B)) := by
        have h_inv_eps : p i / gPad n i = p i * Real.exp (-Real.log (eps n)) := by
          rw [hpad_i n, Real.exp_neg, Real.exp_log (heps_pos n), div_eq_mul_inv]
        rw [h_inv_eps, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      rw [h_eq]; dsimp [gsum]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_sum_ge)
        (div_nonneg (hp_pos i).le (hgPad_pos n i).le)
    have h_log := Real.log_le_log (Real.exp_pos _)
      ((le_div_iff₀' (mul_pos (hp_pos i) (Real.exp_pos _))).mpr (h_exp_le.trans hterm_i))
    rwa [Real.log_exp] at h_log
  have hlog_tendsto :
      Filter.Tendsto (fun n : ℕ => -Real.log (eps n)) Filter.atTop Filter.atTop := by
    rw [show (fun n : ℕ => -Real.log (eps n)) = fun n : ℕ => Real.log ((n + 1 : ℝ) / eps0) from
      funext fun n => by dsimp [eps]; rw [← Real.log_inv, inv_div]]
    exact Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const heps0_pos)
  have h_diff_tendsto :
      Filter.Tendsto (fun n => 1 - ∑ j : Fin r, mu n i j) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := Real.log (M / (p i * Real.exp (-B))))).div_atTop hlog_tendsto)
      (Filter.Eventually.of_forall fun n => (hbound_n n).1) ?_
    filter_upwards [hlog_tendsto.eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ hn).mpr (hbound_n n).2
  have h1 : Filter.Tendsto (fun n => 1 - (1 - ∑ j : Fin r, mu n i j)) Filter.atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h_diff_tendsto
  simpa using h1

private lemma zero_tail_limit_properties {m r : ℕ} (hrm : r ≤ m) (p : Fin m → ℝ)
    (g : Fin r → ℝ) {L S_r : ℝ} (mu : ℕ → Fin m → Fin r → ℝ) (lam : Fin m → Fin r → ℝ)
    (phi : ℕ → ℕ) (hphi_mono : StrictMono phi)
    (hlam_entry : ∀ i j, Filter.Tendsto (fun n => mu (phi n) i j) Filter.atTop (𝓝 (lam i j)))
    (hmu_sum_lt : ∀ n (i : Fin m), (i : ℕ) < r → ∑ j : Fin r, mu n i j = 1)
    (hmu_zero_lt : ∀ n (i : Fin m), (i : ℕ) < r → ∀ j : Fin r, (i : ℕ) < (j : ℕ) → mu n i j = 0)
    (hq_tendsto : ∀ i : Fin m, ¬ (i : ℕ) < r →
      Filter.Tendsto (fun n => ∑ j : Fin r, mu n i j) Filter.atTop (𝓝 1))
    (hsum_mu_le : ∀ n,
      ∑ i : Fin m, p i * Real.exp (∑ j : Fin r, mu n i j * Real.log (1 / g j) +
          (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
            psi (mu n i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) ≤ 1 / S_r) :
    (∀ i, ∑ j : Fin r, lam i j = 1) ∧
    (∀ i : Fin m, (i : ℕ) < r → ∀ j : Fin r, (i : ℕ) < (j : ℕ) → lam i j = 0) ∧
    ∑ i : Fin m, p i * Real.exp
      (∑ j : Fin r, lam i j * Real.log (1 / g j) +
        (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
          p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
            psi (lam i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) ≤ 1 / S_r := by
  refine ⟨fun i => ?_, fun i hi j hji => ?_, ?_⟩
  · by_cases hi : (i : ℕ) < r
    · exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hlam_entry i j)
        (tendsto_const_nhds.congr fun n => (hmu_sum_lt (phi n) i hi).symm)
    · exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => hlam_entry i j)
        ((hq_tendsto i hi).comp hphi_mono.tendsto_atTop)
  · exact tendsto_nhds_unique (hlam_entry i j)
      (tendsto_const_nhds.congr fun n => (hmu_zero_lt (phi n) i hi j hji).symm)
  · have hlim : Filter.Tendsto
        (fun n => ∑ i : Fin m, p i * Real.exp
          (∑ j : Fin r, mu (phi n) i j * Real.log (1 / g j) +
            (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
              psi (mu (phi n) i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L))
        Filter.atTop
        (𝓝 (∑ i : Fin m, p i * Real.exp
          (∑ j : Fin r, lam i j * Real.log (1 / g j) +
            (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
              psi (lam i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L))) := by
      refine tendsto_finsetSum _ fun i _ =>
        tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ?_)
      refine Filter.Tendsto.add (tendsto_finsetSum _ fun j _ =>
        (hlam_entry i j).mul tendsto_const_nhds) (Filter.Tendsto.div_const (tendsto_finsetSum _
        fun j _ => ?_) L)
      split_ifs
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds.mul
          (continuous_psi.continuousAt.tendsto.comp ((hlam_entry i j).div_const _))
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => hsum_mu_le (phi n))

/-- Zero-tail version of the kernel inequality obtained by padding the remaining `m - r`
coordinates with `ε > 0` and passing to the limit `ε → 0⁺`. -/
theorem exists_kernel_inequality_zero_tail {m r : ℕ} (hr0 : 0 < r) (hrm : r ≤ m)
    (p : Fin m → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (g : Fin r → ℝ) (hg_anti : Antitone g) (hg_pos : ∀ j, 0 < g j)
    {L : ℝ} (hL : 1.12 ≤ L) :
    ∃ lam : Fin m → Fin r → ℝ,
      (∀ i j, 0 ≤ lam i j) ∧
      (∀ i, ∑ j : Fin r, lam i j = 1) ∧
      (∀ i : Fin m, (i : ℕ) < r → ∀ j : Fin r, (i : ℕ) < (j : ℕ) → lam i j = 0) ∧
      ∑ i : Fin m, p i * Real.exp
        (∑ j : Fin r, lam i j * Real.log (1 / g j) +
          (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else
            p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
              psi (lam i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) ≤
        1 / ∑ j : Fin r, p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * g j := by
  have hLpos : 0 < L := by linarith
  let eps0 : ℝ := min (1 / 2) (g ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩)
  have heps0_pos : 0 < eps0 := lt_min (by norm_num) (hg_pos _)
  let eps : ℕ → ℝ := fun n => eps0 / (n + 1 : ℝ)
  have heps_pos : ∀ n, 0 < eps n := fun n => div_pos heps0_pos (by positivity)
  have heps_lt_one : ∀ n, eps n < 1 := fun n =>
    ((div_le_self heps0_pos.le (by linarith : (1 : ℝ) ≤ n + 1)).trans (min_le_left _ _)).trans_lt
      (by norm_num)
  have heps_le_gr1 : ∀ n, eps n ≤ g ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ := fun n =>
    (div_le_self heps0_pos.le (by linarith : (1 : ℝ) ≤ n + 1)).trans (min_le_right _ _)
  let gPad : ℕ → Fin m → ℝ := fun n i => if hi : (i : ℕ) < r then g ⟨i.1, hi⟩ else eps n
  have hgPad_pos : ∀ n i, 0 < gPad n i := fun n i => by
    dsimp [gPad]
    split_ifs
    · exact hg_pos _
    · exact heps_pos n
  have hgPad_anti : ∀ n, Antitone (gPad n) := fun n a b hab => by
    dsimp [gPad]; split_ifs with hbr har1 har2
    · exact hg_anti hab
    · exfalso; exact har1 (lt_of_le_of_lt (Fin.le_def.mp hab) hbr)
    · exact (heps_le_gr1 n).trans (hg_anti (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt har2)))
    · exact le_rfl
  have hk_ex : ∀ n : ℕ, ∃ k : Fin m → Fin m → ℝ,
      (∀ i j, j < i → 0 ≤ k i j) ∧ (∀ i, ∑ j ∈ Finset.Iio i, k i j * p j ≤ 1) ∧
      ∑ i, (p i / gPad n i) * Real.exp
        (∑ j ∈ Finset.Iio i, (Real.log (gPad n i / gPad n j) * k i j + psi (k i j) / L) * p j) ≤
        1 / ∑ i, p i * gPad n i :=
    fun n => exists_kernel_inequality p (gPad n) hp_pos hp_sum (hgPad_anti n) (hgPad_pos n) hL
  let k : ℕ → Fin m → Fin m → ℝ := fun n => Classical.choose (hk_ex n)
  have hk_spec : ∀ n, (∀ i j, j < i → 0 ≤ k n i j) ∧
      (∀ i, ∑ j ∈ Finset.Iio i, k n i j * p j ≤ 1) ∧
      ∑ i, (p i / gPad n i) * Real.exp
        (∑ j ∈ Finset.Iio i,
          (Real.log (gPad n i / gPad n j) * k n i j + psi (k n i j) / L) * p j) ≤
        1 / ∑ i, p i * gPad n i := fun n => Classical.choose_spec (hk_ex n)
  let mu : ℕ → Fin m → Fin r → ℝ := fun n i j =>
    if (i : ℕ) < r then
      if (j : ℕ) < (i : ℕ) then
        k n i ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩
      else if (j : ℕ) = (i : ℕ) then 1 - ∑ l ∈ Finset.Iio i, k n i l * p l else 0
    else k n i ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩
  have hq_le1 : ∀ n (i : Fin m), ¬ (i : ℕ) < r → ∑ j : Fin r, mu n i j ≤ 1 := fun n i hi => by
    have hsum_eq : ∑ j : Fin r, mu n i j =
        ∑ l ∈ (Finset.Iio i).filter (fun l : Fin m => (l : ℕ) < r), k n i l * p l := by
      rw [sum_filter_lt_r hrm (Finset.Iio i)
        (fun j => Finset.mem_Iio.mpr (j.2.trans_le (not_lt.mp hi)))]
      exact Finset.sum_congr rfl fun j _ => by simp [mu, hi]
    rw [hsum_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l hl _ =>
      mul_nonneg ((hk_spec n).1 i l (Finset.mem_Iio.mp hl)) (hp_pos l).le).trans
      ((hk_spec n).2.1 i)
  have hmu_box : ∀ n i j, mu n i j ∈ Set.Icc (0 : ℝ) 1 := fun n i j => by
    dsimp [mu]; split_ifs with hi hji _
    · have hlt : (⟨j.1, lt_of_lt_of_le j.2 hrm⟩ : Fin m) < i := hji
      exact ⟨mul_nonneg ((hk_spec n).1 i _ hlt) (hp_pos _).le,
        (Finset.single_le_sum (fun l hl => mul_nonneg ((hk_spec n).1 i l (Finset.mem_Iio.mp hl))
          (hp_pos l).le) (Finset.mem_Iio.mpr hlt)).trans ((hk_spec n).2.1 i)⟩
    · exact ⟨sub_nonneg.mpr ((hk_spec n).2.1 i), sub_le_self 1 (Finset.sum_nonneg fun l hl =>
        mul_nonneg ((hk_spec n).1 i l (Finset.mem_Iio.mp hl)) (hp_pos l).le)⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · have hlt : (⟨j.1, lt_of_lt_of_le j.2 hrm⟩ : Fin m) < i := j.2.trans_le (not_lt.mp hi)
      exact ⟨mul_nonneg ((hk_spec n).1 i _ hlt) (hp_pos _).le,
        (Finset.single_le_sum (fun l hl => mul_nonneg ((hk_spec n).1 i l (Finset.mem_Iio.mp hl))
          (hp_pos l).le) (Finset.mem_Iio.mpr hlt)).trans ((hk_spec n).2.1 i)⟩
  let S_r : ℝ := ∑ j : Fin r, p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ * g j
  have hS_r_pos : 0 < S_r :=
    Finset.sum_pos (fun j _ => mul_pos (hp_pos _) (hg_pos j)) ⟨⟨0, hr0⟩, Finset.mem_univ _⟩
  have hS_r_le_pad : ∀ n, S_r ≤ ∑ i : Fin m, p i * gPad n i := fun n => by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun i => (i : ℕ) < r)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), p i * gPad n i = S_r := by
      rw [sum_filter_lt_r hrm Finset.univ (fun _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun j _ => by simp [gPad, j.2]
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ (i : ℕ) < r), p i * gPad n i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp_pos i).le (hgPad_pos n i).le
    linarith
  have htail_nonneg : ∀ n (i : Fin m),
      0 ≤ ∑ l ∈ (Finset.Iio i).filter (fun l : Fin m => ¬ (l : ℕ) < r),
        (Real.log (gPad n i / gPad n l) * k n i l + psi (k n i l) / L) * p l := fun n i =>
    Finset.sum_nonneg fun l hl => by
      have hnl := (Finset.mem_filter.mp hl).2
      have hni : ¬ (i : ℕ) < r := fun hi => hnl ((Fin.lt_def.mp (Finset.mem_Iio.mp
        (Finset.mem_filter.mp hl).1)).trans hi)
      have hgi : gPad n i = eps n := by simp [gPad, hni]
      have hgl : gPad n l = eps n := by simp [gPad, hnl]
      rw [hgi, hgl, div_self (heps_pos n).ne', Real.log_one, zero_mul, zero_add]
      exact mul_nonneg (div_nonneg (psi_nonneg _) hLpos.le) (hp_pos l).le
  have hsum_mu_le : ∀ n,
      ∑ i : Fin m, p i * Real.exp (∑ j : Fin r, mu n i j * Real.log (1 / g j) +
          (∑ j : Fin r, if (j : ℕ) = (i : ℕ) then 0 else p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩ *
            psi (mu n i j / p ⟨j.1, lt_of_lt_of_le j.2 hrm⟩)) / L) ≤ 1 / S_r := fun n =>
    ((Finset.sum_le_sum fun i _ => zero_tail_term_le hrm p hp_pos g hg_pos (heps_pos n)
      (heps_lt_one n) (gPad n) (hgPad_pos n) (fun j => by simp [gPad, j.2]) i
      (fun hi => by simp [gPad, hi]) (k n i) (mu n i)
      (fun hi j => by simp [mu, hi]) (fun hi j => by simp [mu, hi])
      (hq_le1 n i) (htail_nonneg n i)).trans (hk_spec n).2.2).trans
      (one_div_le_one_div_of_le hS_r_pos (hS_r_le_pad n))
  have hq_tendsto : ∀ i : Fin m, ¬ (i : ℕ) < r →
      Filter.Tendsto (fun n => ∑ j : Fin r, mu n i j) Filter.atTop (𝓝 1) := fun i hi =>
    zero_tail_sum_tendsto_one hr0 hrm p hp_pos g hg_anti hg_pos hLpos heps0_pos gPad hgPad_pos
      (fun n j => by simp [gPad, j.2]) k mu (fun n i hi j => by simp [mu, hi]) hmu_box
      (fun n => (hk_spec n).2.2.trans (one_div_le_one_div_of_le hS_r_pos (hS_r_le_pad n)))
      htail_nonneg hi (fun n => hq_le1 n i hi) (fun n => by simp [gPad, hi, eps])
  let K : Set (Fin m → Fin r → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 1
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmu_K : ∀ n, mu n ∈ K := fun n i _ j _ => hmu_box n i j
  obtain ⟨lam, hlam_K, phi, hphi_mono, hphi_tendsto⟩ := hK_compact.tendsto_subseq hmu_K
  have hlam_entry : ∀ i j, Filter.Tendsto (fun n => mu (phi n) i j) Filter.atTop (𝓝 (lam i j)) :=
    fun i j => ((continuous_apply j).comp (continuous_apply i) :
      Continuous fun x : Fin m → Fin r → ℝ => x i j).continuousAt.tendsto.comp hphi_tendsto
  have hmu_sum_lt : ∀ n (i : Fin m), (i : ℕ) < r → ∑ j : Fin r, mu n i j = 1 := fun n i hi => by
    let ir : Fin r := ⟨i.1, hi⟩
    rw [sum_fin_r_split ir _ fun j hj => by
        change (i : ℕ) < (j : ℕ) at hj; dsimp [mu]; split_ifs <;> first | omega | rfl,
      show mu n i ir = 1 - ∑ l ∈ Finset.Iio i, k n i l * p l by simp [mu, hi, ir],
      show ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < ir.1), mu n i j =
        ∑ l ∈ Finset.Iio i, k n i l * p l by
        rw [sum_Iio_lt_r hrm hi]
        exact Finset.sum_congr rfl fun j hj => by simp [mu, hi, (Finset.mem_filter.mp hj).2]]
    ring
  have hmu_zero_lt : ∀ n (i : Fin m), (i : ℕ) < r →
      ∀ j : Fin r, (i : ℕ) < (j : ℕ) → mu n i j = 0 := fun n i hi j hji => by
    dsimp [mu]; split_ifs <;> first | rfl | omega
  exact ⟨lam, fun i j => (hlam_K i trivial j trivial).1, zero_tail_limit_properties hrm p g mu
    lam phi hphi_mono hlam_entry hmu_sum_lt hmu_zero_lt hq_tendsto hsum_mu_le⟩

end KernelInequality

end Papers.arxiv_math_0405341
