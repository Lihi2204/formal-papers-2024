module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.SpaceBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Perturbation Error Estimates for Hyperbolic-Cross and Box Truncation Methods

Establishes, in Lean with standard axioms, the exact perturbation error bounds for the
hyperbolic-cross Galerkin truncation method $\mathcal{D}_n^{(r,r)}$ and the standard box
truncation method $\mathcal{D}_{\square_n}^{(r,r)}$ in both the $L_2(Q)$ metric and the uniform
$C(Q)$ metric across the full exponent range $1 \le p \le \infty$:

* `Papers.arxiv_2407_03327.hc_perturbation_error_L2` (Lemma 2.2 / `\label{lemma_BoundPertHC}`):
  $\|\mathcal{D}_n^{(r,r)} f - \mathcal{D}_n^{(r,r)} f^\delta\|_{L_2} \le
    c_2\,\delta\,n^{2r - 1/p + 1/2}\ln^{3/2 - 1/p} n$.
* `Papers.arxiv_2407_03327.hc_perturbation_error_C` and
  `Papers.arxiv_2407_03327.hc_perturbation_error_C_of_cont`
  (Lemma 3.2 / `\label{lemma_BoundPertHCC}`):
  $\|\mathcal{D}_n^{(r,r)} f - \mathcal{D}_n^{(r,r)} f^\delta\|_{C} \le
    c_C\,\delta\,n^{2r + 3/2 - 1/p}\ln^{2 - 1/p} n$.
* `Papers.arxiv_2407_03327.box_perturbation_error_L2` and
  `Papers.arxiv_2407_03327.box_perturbation_error_C` (Remarks 2.5 and 3.6 / `\label{Rem1}`).

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex`:
  - Lemma 2.2: `hc_perturbation_error_L2`.
  - Remark 2.5: `box_perturbation_error_L2`.
  - Lemma 3.2: `hc_perturbation_error_C_of_cont` and
    `hc_perturbation_error_C`.
  - Remark 3.6: `box_perturbation_error_C`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal Nat

namespace Papers.arxiv_2407_03327

/-! ### 1. Exact Kernel Pointwise & Coefficient Bounds inside $\Gamma_n$ and $\square_n$ -/

private lemma boxDomain_subset_range (r n : ℕ) :
    boxDomain r n ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
  intro ⟨k, j⟩ hkj
  rw [mem_boxDomain_iff] at hkj
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

private lemma hyperbolicCross_subset_range (r n : ℕ) :
    hyperbolicCross r n ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) :=
  (hyperbolicCross_subset_boxDomain r n).trans (boxDomain_subset_range r n)

private lemma hyperbolicCross_bound_shift {r n : ℕ} (hr : 1 ≤ r) (kj : ℕ × ℕ)
    (hkj : kj ∈ hyperbolicCross r n) : kj.1 + 1 - r ≤ n ∧ kj.2 + 1 - r ≤ n := by
  have hbox := mem_boxDomain_iff.mp (hyperbolicCross_subset_boxDomain r n hkj)
  omega

private lemma boxDomain_bound_shift {r n : ℕ} (hr : 1 ≤ r) (kj : ℕ × ℕ)
    (hkj : kj ∈ boxDomain r n) : kj.1 + 1 - r ≤ n + 1 ∧ kj.2 + 1 - r ≤ n + 1 := by
  have hbox := mem_boxDomain_iff.mp hkj
  omega

private lemma sqrt_add_half_le (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) + 1 / 2) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (k : ℝ))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt hk_pos.le]
  linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]

/-- Clean pointwise bound on the Müller kernel weight: for $1 \le r \le k, j$,
$\sqrt{k + 1/2}\sqrt{j + 1/2}\,B_{k,j}^{(r)}(l, m) \le 4\,(k j)^{2r - 3/2}$. -/
theorem hc_muller_weight_le {r l m k j : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) (hj : r ≤ j) :
    Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
        chainFactor2D r l m k j ≤
      4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by
  have hk1 : 1 ≤ k := hr.trans hk
  have hj1 : 1 ≤ j := hr.trans hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hsk := sqrt_add_half_le k hk1
  have hsj := sqrt_add_half_le j hj1
  have h2r_eq : 2 * (r - 1) = 2 * r - 2 := by omega
  have hcf1 : chainFactor r l k ≤ (k : ℝ) ^ (2 * r - 2) :=
    h2r_eq ▸ chainFactor_le_pow hr l k
  have hcf2 : chainFactor r m j ≤ (j : ℝ) ^ (2 * r - 2) :=
    h2r_eq ▸ chainFactor_le_pow hr m j
  have hcf : chainFactor2D r l m k j ≤ (k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2) := by
    rw [chainFactor2D_def]
    exact mul_le_mul hcf1 hcf2 (chainFactor_nonneg r m j) (by positivity)
  have hprod_le : Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
      chainFactor2D r l m k j ≤
      (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (j : ℝ)) *
        ((k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2)) :=
    mul_le_mul (mul_le_mul hsk hsj (by positivity) (by positivity)) hcf
      (chainFactor2D_nonneg r l m k j) (by positivity)
  refine hprod_le.trans_eq ?_
  have h2r : 2 ≤ 2 * r := by omega
  have hk_rpow : Real.sqrt (k : ℝ) * (k : ℝ) ^ (2 * r - 2) =
      (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k : ℝ) (2 * r - 2), ← Real.rpow_add hk_pos,
      Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; ring
  have hj_rpow : Real.sqrt (j : ℝ) * (j : ℝ) ^ (2 * r - 2) =
      (j : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (j : ℝ) (2 * r - 2), ← Real.rpow_add hj_pos,
      Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; ring
  calc (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (j : ℝ)) *
        ((k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2))
      = 4 * (Real.sqrt (k : ℝ) * (k : ℝ) ^ (2 * r - 2)) *
          (Real.sqrt (j : ℝ) * (j : ℝ) ^ (2 * r - 2)) := by ring
    _ = 4 * ((k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) := by
        rw [hk_rpow, hj_rpow]; ring
    _ = 4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by
        rw [Real.mul_rpow hk_pos.le hj_pos.le]

/-- Product-upper-bound inside $\Gamma_n$: if $(k, j) \in \Gamma_n$ with $r \ge 1$,
then $k j \le r n$ and therefore $(k j)^{2r - 3/2} \le (r n)^{2r - 3/2}$. -/
theorem hc_kj_rpow_le {r n k j : ℕ} (hr : 1 ≤ r) (hkj : (k, j) ∈ hyperbolicCross r n) :
    ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) ≤ ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by
  have hmem := mem_hyperbolicCross_iff.mp hkj
  have hprod : k * j + 1 ≤ r * n := hmem.2.2.2.2
  have hkj_le : (k : ℝ) * (j : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
    have : k * j ≤ r * n := by omega
    exact_mod_cast this
  have hexp : 0 ≤ 2 * (r : ℝ) - 3 / 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  exact Real.rpow_le_rpow (by positivity) hkj_le hexp

/-- Product-upper-bound inside $\square_n = [r, n]^2$: for $1 \le r$ and $(k, j) \in \square_n$,
$(k j)^{2r - 3/2} \le n^{4r - 3}$. -/
theorem box_kj_rpow_le {r n k j : ℕ} (hr : 1 ≤ r) (hkj : (k, j) ∈ boxDomain r n) :
    ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) ≤ (n : ℝ) ^ (4 * (r : ℝ) - 3) := by
  have hmem := mem_boxDomain_iff.mp hkj
  have hkj_le : (k : ℝ) * (j : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : k * j ≤ n * n := Nat.mul_le_mul hmem.2.1 hmem.2.2.2
    have hcast : ((k * j : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at hcast; linarith [sq (n : ℝ)]
  have hexp : 0 ≤ 2 * (r : ℝ) - 3 / 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  refine (Real.rpow_le_rpow (by positivity) hkj_le hexp).trans ?_
  by_cases hn0 : n = 0
  · subst hn0; simp [show 2 * (r : ℝ) - 3 / 2 ≠ 0 by linarith,
      show 4 * (r : ℝ) - 3 ≠ 0 by linarith]
  · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnpos.le]
    exact (congr_arg ((n : ℝ) ^ ·) (by push_cast; ring)).le

/-- Support inequality for active $(l, m)$ inside $\Gamma_n$: if $(k, j) \in \Gamma_n$ and
`chainFactor2D r l m k j ≠ 0`, then $(l + r)(m + r) \le k j < r n$. -/
theorem hc_lm_mul_le {r n l m k j : ℕ} (hkj : (k, j) ∈ hyperbolicCross r n)
    (hcf : chainFactor2D r l m k j ≠ 0) :
    (l + r) * (m + r) ≤ k * j ∧ k * j < r * n := by
  have hmem := mem_hyperbolicCross_iff.mp hkj
  have hprod : k * j + 1 ≤ r * n := hmem.2.2.2.2
  have hcf1 : chainFactor r l k ≠ 0 := fun h ↦ hcf (by rw [chainFactor2D_def, h, zero_mul])
  have hcf2 : chainFactor r m j ≠ 0 := fun h ↦ hcf (by rw [chainFactor2D_def, h, mul_zero])
  have hkl : l + r ≤ k := by
    by_contra hlt
    exact hcf1 (chainFactor_eq_zero_of_lt (Nat.not_le.mp hlt))
  have hjm : m + r ≤ j := by
    by_contra hlt
    exact hcf2 (chainFactor_eq_zero_of_lt (Nat.not_le.mp hlt))
  exact ⟨Nat.mul_le_mul hkl hjm, by omega⟩

/-- Exact finite-range check for the active $(l, m)$ indices in `hcTruncation`:
if `kj ∈ hyperbolicCross r n` and `chainFactor2D r l m kj.1 kj.2 ≠ 0`, then
$l < n$, $m < n$, and $(l + r)(m + r) < r n$. -/
theorem hc_active_lm_bounds {r n l m k j : ℕ}
    (hkj : (k, j) ∈ hyperbolicCross r n) (hcf : chainFactor2D r l m k j ≠ 0) :
    l < n ∧ m < n ∧ (l + r) * (m + r) < r * n := by
  have hmem := mem_hyperbolicCross_iff.mp hkj
  obtain ⟨hlm, hkrn⟩ := hc_lm_mul_le hkj hcf
  have h1 : l + r ≤ k := by
    by_contra hlt
    exact hcf (by rw [chainFactor2D_def, chainFactor_eq_zero_of_lt (Nat.not_le.mp hlt), zero_mul])
  have h2 : m + r ≤ j := by
    by_contra hlt
    exact hcf (by rw [chainFactor2D_def, chainFactor_eq_zero_of_lt (Nat.not_le.mp hlt), mul_zero])
  exact ⟨by omega, by omega, hlm.trans_lt hkrn⟩

/-- Hyperbolic-cross $(l, m)$ weight sum bound:
$\sum_{l < n} \sum_{m < n,\, (l+r)(m+r) < r n} (l + 1/2)(m + 1/2) \le 3 r^2 n^2 \ln n$. -/
theorem sum_lm_hc_weights_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ∑ l ∈ Finset.range n,
      ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ≤
      3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by
  have hinner : ∀ l ∈ Finset.range n,
      ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ≤
      ((r : ℝ) ^ 2 * (n : ℝ) ^ 2) / ((l : ℝ) + (r : ℝ)) := by
    intro l _
    let M : ℕ := r * n / (l + r)
    have hm_ub : ∀ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
        ((m : ℝ) + 1 / 2) ≤ (r : ℝ) * (n : ℝ) / ((l : ℝ) + (r : ℝ)) := by
      intro m hm
      have hlr_pos : (0 : ℝ) < (l : ℝ) + (r : ℝ) := by positivity
      have hm_le : (m : ℝ) + 1 / 2 ≤ (m : ℝ) + (r : ℝ) := by
        have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
        linarith
      refine hm_le.trans ((le_div_iff₀ hlr_pos).mpr ?_)
      rw [mul_comm]
      exact_mod_cast (Finset.mem_filter.mp hm).2.le
    have hcard_le : (((Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n)).card : ℝ) ≤
        (r : ℝ) * (n : ℝ) / ((l : ℝ) + (r : ℝ)) := by
      have hsub2 : (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n) ⊆
          Finset.range M := by
        intro m hm
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_range]
        have hdiv : m + r ≤ r * n / (l + r) :=
          Nat.le_div_iff_mul_le (by omega : 0 < l + r) |>.mpr (by linarith [hm.2])
        omega
      have hcardM : (((Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n)).card : ℝ) ≤
          (M : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_range M).le
      have hM_le : (M : ℝ) ≤ (r : ℝ) * (n : ℝ) / ((l : ℝ) + (r : ℝ)) := by
        have hlr_pos : (0 : ℝ) < (l : ℝ) + (r : ℝ) := by positivity
        rw [le_div_iff₀ hlr_pos]
        exact_mod_cast Nat.div_mul_le_self (r * n) (l + r)
      exact hcardM.trans hM_le
    have hl_le : (l : ℝ) + 1 / 2 ≤ (l : ℝ) + (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      linarith
    calc ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)
        ≤ ∑ _m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
            ((l : ℝ) + (r : ℝ)) * ((r : ℝ) * (n : ℝ) / ((l : ℝ) + (r : ℝ))) :=
          Finset.sum_le_sum fun m hm ↦
            mul_le_mul hl_le (hm_ub m hm) (by positivity) (by positivity)
      _ = (((Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n)).card : ℝ) *
            ((r : ℝ) * (n : ℝ)) := by
          have hne_lr : (l : ℝ) + (r : ℝ) ≠ 0 := by positivity
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1; field_simp [hne_lr]
      _ ≤ ((r : ℝ) * (n : ℝ) / ((l : ℝ) + (r : ℝ))) * ((r : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((r : ℝ) ^ 2 * (n : ℝ) ^ 2) / ((l : ℝ) + (r : ℝ)) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  have hle_inv : ∑ l ∈ Finset.range n, ((l : ℝ) + (r : ℝ))⁻¹ ≤ 3 * Real.log (n : ℝ) := by
    have hterm : ∀ l ∈ Finset.range n, ((l : ℝ) + (r : ℝ))⁻¹ ≤ 1 / ((l + 1 : ℕ) : ℝ) := by
      intro l _
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      rw [one_div, Nat.cast_add, Nat.cast_one]
      exact inv_anti₀ (by positivity) (by linarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    have hshift : ∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ ↦ (1 / (k : ℝ))) 0 n 1,
        zero_add]
      refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
      simp
    rw [hshift]
    exact sum_Icc_inv_le_three_mul_log le_rfl le_rfl hn
  calc ∑ l ∈ Finset.range n, ((r : ℝ) ^ 2 * (n : ℝ) ^ 2) / ((l : ℝ) + (r : ℝ))
      = ((r : ℝ) ^ 2 * (n : ℝ) ^ 2) * ∑ l ∈ Finset.range n, ((l : ℝ) + (r : ℝ))⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ ≤ ((r : ℝ) ^ 2 * (n : ℝ) ^ 2) * (3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_inv (by positivity)
    _ = 3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) := by ring

private lemma sum_xi_hyperbolicCross_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} {f : L2Square} {fDelta : ℕ × ℕ → ℝ}
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ∑ kj ∈ hyperbolicCross r n, |fourierLegendreCoeff f kj.1 kj.2 - fDelta kj| ≤
      δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
        (1 - (if p = ⊤ then 0 else 1 / p.toReal)) := by
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hcases := sum_perturbation_mul_le_cases hp hpert (hyperbolicCross r n)
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  have hcard_hc := card_hyperbolicCross_le hr hn
  rcases eq_or_ne p ⊤ with rfl | hpinf
  · simp only [↓reduceIte, sub_zero, Real.rpow_one]
    have hT := hcases.1 rfl
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hT
    exact hT.trans (mul_le_mul_of_nonneg_left hcard_hc hδ)
  · rcases eq_or_ne p 1 with rfl | hpne1
    · have h1 := hcases.2.1 rfl 1 (fun _ _ ↦ le_rfl) zero_le_one
      simp only [mul_one, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, div_one,
        sub_self, Real.rpow_zero] at h1 ⊢
      exact h1
    · have hgt := hcases.2.2 hpne1 hpinf
      simp only [mul_one, hpinf, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, Real.one_rpow]
        at hgt ⊢
      have hp_gt : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpinf).mpr (lt_of_le_of_ne hp hpne1.symm)
      have hexp_eq : (p.toReal - 1) / p.toReal = 1 - 1 / p.toReal := by
        have hp0 : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt).ne'
        field_simp [hp0]
      rw [hexp_eq] at hgt
      refine hgt.trans (mul_le_mul_of_nonneg_left ?_ hδ)
      have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
        rw [← hexp_eq]; exact div_nonneg (by linarith) (by linarith)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_hc hexp_nn

private lemma rpow_sq_mul_one {x a : ℝ} (hx : 0 < x) :
    (x ^ a) ^ 2 * x = x ^ (2 * a + 1) := by
  have h2 : (x ^ a) ^ 2 = x ^ (2 * a) := by
    rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
  rw [h2]
  conv_lhs => rhs; rw [h1]
  rw [← Real.rpow_add hx]

private lemma rpow_sq_mul_rpow_sq {x a b : ℝ} (hx : 0 < x) :
    (x ^ a) ^ 2 * (x ^ b) ^ 2 = x ^ (2 * a + 2 * b) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_natCast (x ^ b) 2,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1; push_cast; ring

/-! ### 2. $L_2(Q)$ Perturbation Error Bound (Lemma 2.2) -/

/-- **Lemma 2.2**: Perturbation error of the hyperbolic-cross
Galerkin truncation method $\mathcal{D}_n^{(r,r)}$ in the $L_2(Q)$ metric for $1 \le p \le \infty$:
for all $r \ge 1$, $n \ge 2$, $1 \le p \le \infty$, $f \in L_2(Q)$, and any $\delta$-perturbation
$f^\delta$ satisfying $\| \overline{f} - \overline{f^\delta} \|_{\ell_p} \le \delta$,
$$\|\mathcal{D}_n^{(r,r)} f - \mathcal{D}_n^{(r,r)} f^\delta\|_{L_2} \le
  C\,\delta\, n^{2r - 1/p + 1/2} \ln^{3/2 - 1/p} n.$$ -/
theorem hc_perturbation_error_L2 {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (f : L2Square) (fDelta : ℕ × ℕ → ℝ)
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ‖hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta‖ ≤
      ((4 : ℝ) ^ r * 8 * (3 : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (2 * (r : ℝ) + 1)) *
        δ * (n : ℝ) ^ (2 * (r : ℝ) - (if p = ⊤ then 0 else 1 / p.toReal) + 1 / 2) *
          Real.log (n : ℝ) ^ (3 / 2 - (if p = ⊤ then 0 else 1 / p.toReal)) := by
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn2]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let ξ : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj
  have hdiff : hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta =
      ∑ kj ∈ hyperbolicCross r n, ξ kj • tensorLegendreDerivL2 r kj.1 kj.2 := by
    rw [hcTruncationL2_def, hcTruncationL2_def]
    change (∑ kj ∈ hyperbolicCross r n,
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2) -
      (∑ kj ∈ hyperbolicCross r n,
        fDelta kj • tensorLegendreDerivL2 r kj.1 kj.2) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kj _ ↦ ?_
    rw [← sub_smul]
  have hnorm_sq : ‖hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta‖ ^ 2 =
      (4 : ℝ) ^ (2 * r) * ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range n,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ hyperbolicCross r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 := by
    rw [hdiff]
    exact norm_sq_sum_tensorLegendreDerivL2 hr (hyperbolicCross r n) ξ n
      fun kj hkj ↦ hyperbolicCross_bound_shift hr kj hkj
  have hfilter_eq :
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range n,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ hyperbolicCross r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 =
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (∑ kj ∈ (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                chainFactor2D r l m kj.1 kj.2) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun m ↦ (l + r) * (m + r) < r * n)]
    have hzero_tail : ∑ m ∈ (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) < r * n),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ hyperbolicCross r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hnot_lt : ¬ (l + r) * (m + r) < r * n := (Finset.mem_filter.mp hm).2
      have hsum0 : ∑ kj ∈ hyperbolicCross r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
          Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 = 0 := by
        refine Finset.sum_eq_zero fun kj hkj ↦ ?_
        by_cases hcf : chainFactor2D r l m kj.1 kj.2 = 0
        · rw [hcf, mul_zero]
        · exfalso; exact hnot_lt (hc_active_lm_bounds hkj hcf).2.2
      rw [hsum0, sq, zero_mul, mul_zero]
    rw [hzero_tail, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2
    rw [← Finset.sum_filter_add_sum_filter_not (hyperbolicCross r n)
      (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)]
    have hzero_inner : ∑ kj ∈ (hyperbolicCross r n).filter
        (fun kj ↦ ¬ (l + r ≤ kj.1 ∧ m + r ≤ kj.2)),
        ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
          chainFactor2D r l m kj.1 kj.2 = 0 := by
      refine Finset.sum_eq_zero fun kj hkj ↦ ?_
      have hnot := not_and_or.mp (Finset.mem_filter.mp hkj).2
      have hcf0 : chainFactor2D r l m kj.1 kj.2 = 0 := by
        rw [chainFactor2D_def]
        rcases hnot with h1 | h2
        · rw [chainFactor_eq_zero_of_lt (by omega : kj.1 < l + r), zero_mul]
        · rw [chainFactor_eq_zero_of_lt (by omega : kj.2 < m + r), mul_zero]
      rw [hcf0, mul_zero]
    rw [hzero_inner, add_zero]
  have hinner_abs : ∀ l m : ℕ,
      (∑ kj ∈ (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
        ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
          chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
      (4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
        ∑ kj ∈ (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
          |ξ kj|) ^ 2 := by
    intro l m
    let S := (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)
    have htri : |∑ kj ∈ S, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
        Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2| ≤
        4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) * ∑ kj ∈ S, |ξ kj| := by
      calc |∑ kj ∈ S, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2|
          ≤ ∑ kj ∈ S, |ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ kj ∈ S, |ξ kj| * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) := by
            refine Finset.sum_congr rfl fun kj _ ↦ ?_
            rw [mul_assoc (ξ kj), mul_assoc (ξ kj), abs_mul,
              abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                (chainFactor2D_nonneg r l m kj.1 kj.2))]
        _ ≤ ∑ kj ∈ S, |ξ kj| * (4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)) := by
            refine Finset.sum_le_sum fun kj hkj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hmem_hc : kj ∈ hyperbolicCross r n := Finset.filter_subset _ _ hkj
            have hbox := mem_boxDomain_iff.mp (hyperbolicCross_subset_boxDomain r n hmem_hc)
            exact (hc_muller_weight_le hr hbox.1 hbox.2.2.1).trans
              (mul_le_mul_of_nonneg_left (hc_kj_rpow_le hr hmem_hc) (by norm_num))
        _ = 4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) * ∑ kj ∈ S, |ξ kj| := by
            rw [← Finset.sum_mul, mul_comm]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hsum_xi := sum_xi_hyperbolicCross_le hr hn hp hpert
  have hnorm_sq_le :
      ‖hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta‖ ^ 2 ≤
        ((4 : ℝ) ^ r * 8 * (3 : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (2 * (r : ℝ) + 1) *
          δ * (n : ℝ) ^ (2 * (r : ℝ) - (if p = ⊤ then 0 else 1 / p.toReal) + 1 / 2) *
          Real.log (n : ℝ) ^ (3 / 2 - (if p = ⊤ then 0 else 1 / p.toReal))) ^ 2 := by
    have hinner_sq : ∀ l m : ℕ,
        (∑ kj ∈ (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
          ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
            chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
        (4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
          (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
            (1 - (if p = ⊤ then 0 else 1 / p.toReal)))) ^ 2 := by
      intro l m
      refine (hinner_abs l m).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2) ⊆
          hyperbolicCross r n := Finset.filter_subset _ _
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans hsum_xi
    have hcomb :
        ‖hcTruncationL2 r n (coeffSeq f) - hcTruncationL2 r n fDelta‖ ^ 2 ≤
          (4 : ℝ) ^ (2 * r) *
            ((4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
              (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
                (1 - (if p = ⊤ then 0 else 1 / p.toReal)))) ^ 2 *
            (3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
      rw [hnorm_sq, hfilter_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hstep1 :
          ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
              ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
                (∑ kj ∈ (hyperbolicCross r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
                  ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                    chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
          (∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
              ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) *
            (4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
              (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
                (1 - (if p = ⊤ then 0 else 1 / p.toReal)))) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hinner_sq l m) (by positivity)
      exact hstep1.trans
        (by rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (sum_lm_hc_weights_le hr hn) (by positivity))
    refine hcomb.trans ?_
    let α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
    have hα0 : 0 ≤ α := by
      dsimp [α]; split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one ENNReal.toReal_nonneg
    have h3_pow : ((3 : ℝ) ^ (1 - α)) ^ 2 * (3 : ℝ) ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      have h1 : ((3 : ℝ) ^ (1 - α)) ^ 2 * (3 : ℝ) = (3 : ℝ) ^ (3 - 2 * α) := by
        rw [rpow_sq_mul_one (by norm_num : (0 : ℝ) < 3)]; congr 1; ring
      have h2 : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (3 : ℝ) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hr_pow : ((r : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) ^ 2 * ((r : ℝ) ^ (1 - α)) ^ 2 * (r : ℝ) ^ 2 ≤
        ((r : ℝ) ^ (2 * (r : ℝ) + 1)) ^ 2 := by
      have h1 : ((r : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) ^ 2 * ((r : ℝ) ^ (1 - α)) ^ 2 * (r : ℝ) ^ 2 =
          (r : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α) := by
        rw [rpow_sq_mul_rpow_sq hrpos, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hrpos]
        congr 1; push_cast; ring
      have h2 : ((r : ℝ) ^ (2 * (r : ℝ) + 1)) ^ 2 = (r : ℝ) ^ (4 * (r : ℝ) + 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; congr 1; push_cast; ring
      rw [h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) (by linarith)
    have hn_pow : ((n : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) ^ 2 * ((n : ℝ) ^ (1 - α)) ^ 2 * (n : ℝ) ^ 2 =
        ((n : ℝ) ^ (2 * (r : ℝ) - α + 1 / 2)) ^ 2 := by
      rw [rpow_sq_mul_rpow_sq hnpos, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos,
        ← Real.rpow_natCast ((n : ℝ) ^ (2 * (r : ℝ) - α + 1 / 2)) 2, ← Real.rpow_mul hnpos.le]
      congr 1; push_cast; ring
    have hlog_pow : (Real.log (n : ℝ) ^ (1 - α)) ^ 2 * Real.log (n : ℝ) =
        (Real.log (n : ℝ) ^ (3 / 2 - α)) ^ 2 := by
      rw [rpow_sq_mul_one hlog_pos, ← Real.rpow_natCast (Real.log (n : ℝ) ^ (3 / 2 - α)) 2,
        ← Real.rpow_mul hlog_pos.le]
      congr 1; push_cast; ring
    have h4_eq : (4 : ℝ) ^ (2 * r) = ((4 : ℝ) ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm 2 r]
    have hmain_eq1 :
        (4 : ℝ) ^ (2 * r) *
          ((4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
            (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ (1 - α))) ^ 2 *
          (3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) =
        ((4 : ℝ) ^ r) ^ 2 * (16 : ℝ) * (((3 : ℝ) ^ (1 - α)) ^ 2 * (3 : ℝ)) *
          (((r : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) ^ 2 * ((r : ℝ) ^ (1 - α)) ^ 2 * (r : ℝ) ^ 2) *
          (((n : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) ^ 2 * ((n : ℝ) ^ (1 - α)) ^ 2 * (n : ℝ) ^ 2) *
          ((Real.log (n : ℝ) ^ (1 - α)) ^ 2 * Real.log (n : ℝ)) * δ ^ 2 := by
      rw [h4_eq, Real.mul_rpow hrpos.le hnpos.le,
        Real.mul_rpow (by positivity) hlog_pos.le,
        Real.mul_rpow (by positivity) hnpos.le,
        Real.mul_rpow (by positivity) hrpos.le]
      ring
    have hmain_eq2 :
        (((4 : ℝ) ^ r * 8 * (3 : ℝ) ^ (3 / 2 : ℝ) * (r : ℝ) ^ (2 * (r : ℝ) + 1) *
          δ * (n : ℝ) ^ (2 * (r : ℝ) - α + 1 / 2) *
          Real.log (n : ℝ) ^ (3 / 2 - α))) ^ 2 =
        ((4 : ℝ) ^ r) ^ 2 * (64 : ℝ) * ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 *
          ((r : ℝ) ^ (2 * (r : ℝ) + 1)) ^ 2 *
          ((n : ℝ) ^ (2 * (r : ℝ) - α + 1 / 2)) ^ 2 *
          (Real.log (n : ℝ) ^ (3 / 2 - α)) ^ 2 * δ ^ 2 := by ring
    rw [hmain_eq1, hmain_eq2, hn_pow, hlog_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul ?_ hr_pow (by positivity) (by positivity)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (by norm_num : (16 : ℝ) ≤ 64) (sq_nonneg _))
      h3_pow (by positivity) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-! ### 3. $C(Q)$ Perturbation Error Bound (Lemma 3.2) -/

/-- Pointwise uniform bound on a finite linear combination of `tensorLegendreDerivC r k j`
($r \ge 1$) over `Ω : Finset (ℕ × ℕ)`, expanded via `chainFactor2D`. -/
theorem norm_sum_tensorLegendreDerivC_le {r : ℕ} (hr : 1 ≤ r) (Ω : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → ℝ) (N : ℕ)
    (hbound : ∀ kj ∈ Ω, kj.1 + 1 - r ≤ N ∧ kj.2 + 1 - r ≤ N) :
    ‖∑ kj ∈ Ω, a kj • tensorLegendreDerivC r kj.1 kj.2‖ ≤
      (4 : ℝ) ^ r * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑ kj ∈ Ω, |a kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 := by
  have hrhs_nn : 0 ≤ (4 : ℝ) ^ r * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
      ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
        ∑ kj ∈ Ω, |a kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
          Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun kj _ ↦
        mul_nonneg (by positivity) (chainFactor2D_nonneg r l m kj.1 kj.2)))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun q ↦ ?_
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, tensorLegendreDerivC_apply]
  have hterm_pt : ∀ kj ∈ Ω,
      |a kj * (legendreDerivFun r kj.1 q.1.1 * legendreDerivFun r kj.2 q.2.1)| ≤
      (4 : ℝ) ^ r * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (|a kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) := by
    intro kj hkj
    obtain ⟨hkN, hjN⟩ := hbound kj hkj
    rw [abs_mul, abs_mul, legendreDerivFun_eq_sum hr kj.1 q.1.1,
      legendreDerivFun_eq_sum hr kj.2 q.2.1]
    have h1 : |∑ l ∈ Finset.range (kj.1 + 1 - r),
        ((2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          chainFactor r l kj.1) * (legendreOrthonormalPoly l).eval q.1.1| ≤
        ∑ l ∈ Finset.range N,
          ((2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
            chainFactor r l kj.1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun l _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN) fun _ _ _ ↦
          mul_nonneg (by positivity) (chainFactor_nonneg _ _ _))
      rw [abs_mul]
      have hc_nn : 0 ≤ (2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * chainFactor r l kj.1 :=
        mul_nonneg (by positivity) (chainFactor_nonneg r l kj.1)
      rw [abs_of_nonneg hc_nn]
      refine (mul_le_mul_of_nonneg_left
        (abs_eval_legendreOrthonormalPoly_le l q.1.2) hc_nn).trans_eq ?_
      have hsq : Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) = (l : ℝ) + 1 / 2 :=
        Real.mul_self_sqrt (by positivity)
      calc (2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
            chainFactor r l kj.1 * Real.sqrt ((l : ℝ) + 1 / 2)
          = (2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              (Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) *
              chainFactor r l kj.1 := by ring
        _ = (2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
              chainFactor r l kj.1 := by rw [hsq]
    have h2 : |∑ m ∈ Finset.range (kj.2 + 1 - r),
        ((2 : ℝ) ^ r * Real.sqrt ((kj.2 : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          chainFactor r m kj.2) * (legendreOrthonormalPoly m).eval q.2.1| ≤
        ∑ m ∈ Finset.range N,
          ((2 : ℝ) ^ r * Real.sqrt ((kj.2 : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            chainFactor r m kj.2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjN) fun _ _ _ ↦
          mul_nonneg (by positivity) (chainFactor_nonneg _ _ _))
      rw [abs_mul]
      have hc_nn : 0 ≤ (2 : ℝ) ^ r * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
          Real.sqrt ((m : ℝ) + 1 / 2) * chainFactor r m kj.2 :=
        mul_nonneg (by positivity) (chainFactor_nonneg r m kj.2)
      rw [abs_of_nonneg hc_nn]
      refine (mul_le_mul_of_nonneg_left
        (abs_eval_legendreOrthonormalPoly_le m q.2.2) hc_nn).trans_eq ?_
      have hsq : Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
        Real.mul_self_sqrt (by positivity)
      calc (2 : ℝ) ^ r * Real.sqrt ((kj.2 : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
            chainFactor r m kj.2 * Real.sqrt ((m : ℝ) + 1 / 2)
          = (2 : ℝ) ^ r * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              (Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2)) *
              chainFactor r m kj.2 := by ring
        _ = (2 : ℝ) ^ r * Real.sqrt ((kj.2 : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              chainFactor r m kj.2 := by rw [hsq]
    have h1_nn : 0 ≤ ∑ l ∈ Finset.range N,
        ((2 : ℝ) ^ r * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
          chainFactor r l kj.1) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (chainFactor_nonneg _ _ _)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (abs_nonneg _) h1_nn) (abs_nonneg _)).trans_eq ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [chainFactor2D_def, show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by
      rw [← mul_pow]; norm_num]
    ring
  calc |∑ kj ∈ Ω, a kj * (legendreDerivFun r kj.1 q.1.1 * legendreDerivFun r kj.2 q.2.1)|
      ≤ ∑ kj ∈ Ω, |a kj * (legendreDerivFun r kj.1 q.1.1 * legendreDerivFun r kj.2 q.2.1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ kj ∈ Ω, (4 : ℝ) ^ r * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (|a kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) :=
        Finset.sum_le_sum hterm_pt
    _ = (4 : ℝ) ^ r * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ Ω, |a kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]

/-- **Lemma 3.2**: Perturbation error of the hyperbolic-cross
Galerkin truncation method $\mathcal{D}_n^{(r,r)}$ in the uniform $C(Q)$ metric for
$1 \le p \le \infty$: for all $r \ge 1$, $n \ge 2$, $1 \le p \le \infty$, $f \in L_2(Q)$, and any
$\delta$-perturbation $f^\delta$ satisfying
$\|\overline{f} - \overline{f^\delta}\|_{\ell_p} \le \delta$,
$$\|\mathcal{D}_n^{(r,r)} f - \mathcal{D}_n^{(r,r)} f^\delta\|_{C} \le
  C\,\delta\, n^{2r + 3/2 - 1/p} \ln^{2 - 1/p} n.$$ -/
theorem hc_perturbation_error_C {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (f : L2Square) (fDelta : ℕ × ℕ → ℝ)
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ‖hcTruncationC r n (coeffSeq f) - hcTruncationC r n fDelta‖ ≤
      ((4 : ℝ) ^ (r + 1) * 9 * (r : ℝ) ^ (2 * (r : ℝ) + 3 / 2)) *
        δ * (n : ℝ) ^ (2 * (r : ℝ) + 3 / 2 - (if p = ⊤ then 0 else 1 / p.toReal)) *
          Real.log (n : ℝ) ^ (2 - (if p = ⊤ then 0 else 1 / p.toReal)) := by
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn2]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let ξ : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj
  have hdiff : hcTruncationC r n (coeffSeq f) - hcTruncationC r n fDelta =
      ∑ kj ∈ hyperbolicCross r n, ξ kj • tensorLegendreDerivC r kj.1 kj.2 := by
    rw [hcTruncationC_def, hcTruncationC_def]
    change (∑ kj ∈ hyperbolicCross r n,
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2) -
      (∑ kj ∈ hyperbolicCross r n,
        fDelta kj • tensorLegendreDerivC r kj.1 kj.2) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kj _ ↦ ?_
    rw [← sub_smul]
  have hbase := norm_sum_tensorLegendreDerivC_le hr (hyperbolicCross r n) ξ n
    fun kj hkj ↦ hyperbolicCross_bound_shift hr kj hkj
  rw [← hdiff] at hbase
  have hfilter_eq :
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range n,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 =
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun m ↦ (l + r) * (m + r) < r * n)]
    have hzero_tail : ∑ m ∈ (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) < r * n),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hnot_lt : ¬ (l + r) * (m + r) < r * n := (Finset.mem_filter.mp hm).2
      have hsum0 : ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
          Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 = 0 := by
        refine Finset.sum_eq_zero fun kj hkj ↦ ?_
        by_cases hcf : chainFactor2D r l m kj.1 kj.2 = 0
        · rw [hcf, mul_zero]
        · exfalso; exact hnot_lt (hc_active_lm_bounds hkj hcf).2.2
      rw [hsum0, mul_zero]
    rw [hzero_tail, add_zero]
  have hsum_xi := sum_xi_hyperbolicCross_le hr hn hp hpert
  have hinner_le : ∀ l m : ℕ,
      ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
        Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 ≤
      4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
        (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
          (1 - (if p = ⊤ then 0 else 1 / p.toReal))) := by
    intro l m
    calc ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2
        = ∑ kj ∈ hyperbolicCross r n, |ξ kj| * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) := by
          refine Finset.sum_congr rfl fun kj _ ↦ by ring
      _ ≤ ∑ kj ∈ hyperbolicCross r n,
            |ξ kj| * (4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)) := by
          refine Finset.sum_le_sum fun kj hkj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hbox := mem_boxDomain_iff.mp (hyperbolicCross_subset_boxDomain r n hkj)
          exact (hc_muller_weight_le hr hbox.1 hbox.2.2.1).trans
            (mul_le_mul_of_nonneg_left (hc_kj_rpow_le hr hkj) (by norm_num))
      _ = 4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
            ∑ kj ∈ hyperbolicCross r n, |ξ kj| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
            (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
              (1 - (if p = ⊤ then 0 else 1 / p.toReal))) :=
          mul_le_mul_of_nonneg_left hsum_xi (by positivity)
  rw [hfilter_eq] at hbase
  have hcomb :
      ‖hcTruncationC r n (coeffSeq f) - hcTruncationC r n fDelta‖ ≤
        (4 : ℝ) ^ r *
          ((4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
            (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
              (1 - (if p = ⊤ then 0 else 1 / p.toReal)))) *
          (3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hstep1 :
        ∑ l ∈ Finset.range n,
          ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
            ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              ∑ kj ∈ hyperbolicCross r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
                Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 ≤
        (∑ l ∈ Finset.range n,
          ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) < r * n),
            ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) *
          (4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
            (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^
              (1 - (if p = ⊤ then 0 else 1 / p.toReal)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hinner_le l m) (by positivity)
    exact hstep1.trans
      (by rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (sum_lm_hc_weights_le hr hn) (by positivity))
  refine hcomb.trans ?_
  let α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  have hα0 : 0 ≤ α := by
    dsimp [α]; split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one ENNReal.toReal_nonneg
  have h3_le : (3 : ℝ) ^ (1 - α) * 3 ≤ 9 := by
    have h1 : (3 : ℝ) ^ (1 - α) ≤ (3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hr_le : (r : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (r : ℝ) ^ (1 - α) * (r : ℝ) ^ 2 ≤
      (r : ℝ) ^ (2 * (r : ℝ) + 3 / 2) := by
    have h1 : (r : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (r : ℝ) ^ (1 - α) * (r : ℝ) ^ 2 =
        (r : ℝ) ^ (2 * (r : ℝ) + 3 / 2 - α) := by
      rw [← Real.rpow_add hrpos, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hrpos]
      congr 1; push_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) (by linarith)
  have hn_eq : (n : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (n : ℝ) ^ (1 - α) * (n : ℝ) ^ 2 =
      (n : ℝ) ^ (2 * (r : ℝ) + 3 / 2 - α) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos]
    congr 1; push_cast; ring
  have hlog_eq : Real.log (n : ℝ) ^ (1 - α) * Real.log (n : ℝ) =
      Real.log (n : ℝ) ^ (2 - α) := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have h4_eq : (4 : ℝ) ^ r * 4 = (4 : ℝ) ^ (r + 1) := by rw [pow_succ]
  have hmain_eq :
      (4 : ℝ) ^ r *
        ((4 * ((r : ℝ) * (n : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) *
          (δ * (3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ (1 - α))) *
        (3 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ))) =
      ((4 : ℝ) ^ (r + 1)) * ((3 : ℝ) ^ (1 - α) * 3) *
        ((r : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (r : ℝ) ^ (1 - α) * (r : ℝ) ^ 2) *
        δ * ((n : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (n : ℝ) ^ (1 - α) * (n : ℝ) ^ 2) *
        (Real.log (n : ℝ) ^ (1 - α) * Real.log (n : ℝ)) := by
    rw [← h4_eq, Real.mul_rpow hrpos.le hnpos.le,
      Real.mul_rpow (by positivity) hlog_pos.le,
      Real.mul_rpow (by positivity) hnpos.le,
      Real.mul_rpow (by positivity) hrpos.le]
    ring
  rw [hmain_eq, hn_eq, hlog_eq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hδ
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3_le (by positivity)) hr_le
    (by positivity) (by positivity)

/-- **Lemma 3.2 (`\label{lemma_BoundPertHCC}`, `g ∈ C(Q)` specialization)**: Perturbation error
for any continuous function `g : ContSquare` via `contToL2 g`. -/
theorem hc_perturbation_error_C_of_cont {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (g : ContSquare) (fDelta : ℕ × ℕ → ℝ)
    (hpert : IsDeltaPerturbation p δ (contToL2 g) fDelta) :
    ‖hcTruncationC r n (coeffSeq (contToL2 g)) - hcTruncationC r n fDelta‖ ≤
      ((4 : ℝ) ^ (r + 1) * 9 * (r : ℝ) ^ (2 * (r : ℝ) + 3 / 2)) *
        δ * (n : ℝ) ^ (2 * (r : ℝ) + 3 / 2 - (if p = ⊤ then 0 else 1 / p.toReal)) *
          Real.log (n : ℝ) ^ (2 - (if p = ⊤ then 0 else 1 / p.toReal)) :=
  hc_perturbation_error_C hr hn hp (contToL2 g) fDelta hpert

/-! ### 4. Standard Square-Box Perturbation Bounds (Remarks 2.5 and 3.6) -/

private lemma sum_xi_boxDomain_le (r : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} {f : L2Square} {fDelta : ℕ × ℕ → ℝ}
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ∑ kj ∈ boxDomain r n, |fourierLegendreCoeff f kj.1 kj.2 - fDelta kj| ≤
      δ * (4 * (n : ℝ) ^ 2) ^ (1 - (if p = ⊤ then 0 else 1 / p.toReal)) := by
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hcard_box : ((boxDomain r n).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hsub := Finset.card_le_card (boxDomain_subset_range r n)
    rw [Finset.card_product, Finset.card_range] at hsub
    have hcast : ((boxDomain r n).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsub
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    push_cast at hcast
    nlinarith
  have hcases := sum_perturbation_mul_le_cases hp hpert (boxDomain r n)
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  rcases eq_or_ne p ⊤ with rfl | hpinf
  · simp only [↓reduceIte, sub_zero, Real.rpow_one]
    have hT := hcases.1 rfl
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hT
    exact hT.trans (mul_le_mul_of_nonneg_left hcard_box hδ)
  · rcases eq_or_ne p 1 with rfl | hpne1
    · have h1 := hcases.2.1 rfl 1 (fun _ _ ↦ le_rfl) zero_le_one
      simp only [mul_one, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, div_one,
        sub_self, Real.rpow_zero] at h1 ⊢
      exact h1
    · have hgt := hcases.2.2 hpne1 hpinf
      simp only [mul_one, hpinf, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, Real.one_rpow]
        at hgt ⊢
      have hp_gt : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpinf).mpr (lt_of_le_of_ne hp hpne1.symm)
      have hexp_eq : (p.toReal - 1) / p.toReal = 1 - 1 / p.toReal := by
        have hp0 : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt).ne'
        field_simp [hp0]
      rw [hexp_eq] at hgt
      refine hgt.trans (mul_le_mul_of_nonneg_left ?_ hδ)
      have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
        rw [← hexp_eq]; exact div_nonneg (by linarith) (by linarith)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_box hexp_nn

private lemma sum_box_lm_weights_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ≤ 4 * (n : ℝ) ^ 4 := by
  have h1 : ∑ l ∈ Finset.range (n + 1), ((l : ℝ) + 1 / 2) = (((n + 1 : ℕ) : ℝ)) ^ 2 / 2 :=
    sum_range_add_half (n + 1)
  have hprod : ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) =
      ((((n + 1 : ℕ) : ℝ)) ^ 2 / 2) ^ 2 := by
    simp_rw [← Finset.mul_sum, h1, ← Finset.sum_mul, h1, sq]
  rw [hprod]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2n : (((n + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) := by push_cast; linarith
  have hsq : (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have hdiv : (((n + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ 2 * (n : ℝ) ^ 2 := by linarith
  nlinarith [sq_nonneg (n : ℝ)]

/-- **Remark 2.5 perturbation bound**: for $1 \le r$ and $1 \le n$,
$\|\mathcal{D}_{\square_n}^{(r,r)} f - \mathcal{D}_{\square_n}^{(r,r)} f^\delta\|_{L_2} \le
  4^{r + 3} \delta n^{4r + 1 - 2/p}$. -/
theorem box_perturbation_error_L2 {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (f : L2Square) (fDelta : ℕ × ℕ → ℝ)
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
        truncationMethodL2 r (boxDomain r n) fDelta‖ ≤
      (4 : ℝ) ^ (r + 3) * δ *
        (n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * (if p = ⊤ then 0 else 1 / p.toReal)) := by
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ξ : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj
  have hdiff : truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
      truncationMethodL2 r (boxDomain r n) fDelta =
      ∑ kj ∈ boxDomain r n, ξ kj • tensorLegendreDerivL2 r kj.1 kj.2 := by
    change (∑ kj ∈ boxDomain r n,
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2) -
      (∑ kj ∈ boxDomain r n,
        fDelta kj • tensorLegendreDerivL2 r kj.1 kj.2) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kj _ ↦ ?_
    rw [← sub_smul]
  have hnorm_sq : ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
      truncationMethodL2 r (boxDomain r n) fDelta‖ ^ 2 =
      (4 : ℝ) ^ (2 * r) * ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ boxDomain r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 := by
    rw [hdiff]
    exact norm_sq_sum_tensorLegendreDerivL2 hr (boxDomain r n) ξ (n + 1)
      fun kj hkj ↦ boxDomain_bound_shift hr kj hkj
  have hsum_xi := sum_xi_boxDomain_le r hn hp hpert
  have hinner_sq : ∀ l m : ℕ,
      (∑ kj ∈ boxDomain r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
        Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
      (4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) *
        (δ * (4 * (n : ℝ) ^ 2) ^ (1 - (if p = ⊤ then 0 else 1 / p.toReal)))) ^ 2 := by
    intro l m
    have htri : |∑ kj ∈ boxDomain r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
        Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2| ≤
        4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) *
          (δ * (4 * (n : ℝ) ^ 2) ^ (1 - (if p = ⊤ then 0 else 1 / p.toReal))) := by
      calc |∑ kj ∈ boxDomain r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2|
          ≤ ∑ kj ∈ boxDomain r n, |ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ kj ∈ boxDomain r n, |ξ kj| * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) := by
            refine Finset.sum_congr rfl fun kj _ ↦ ?_
            rw [mul_assoc (ξ kj), mul_assoc (ξ kj), abs_mul,
              abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                (chainFactor2D_nonneg r l m kj.1 kj.2))]
        _ ≤ ∑ kj ∈ boxDomain r n, |ξ kj| * (4 * (n : ℝ) ^ (4 * (r : ℝ) - 3)) := by
            refine Finset.sum_le_sum fun kj hkj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hbox := mem_boxDomain_iff.mp hkj
            exact (hc_muller_weight_le hr hbox.1 hbox.2.2.1).trans
              (mul_le_mul_of_nonneg_left (box_kj_rpow_le hr hkj) (by norm_num))
        _ = 4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * ∑ kj ∈ boxDomain r n, |ξ kj| := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ 4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) *
              (δ * (4 * (n : ℝ) ^ 2) ^ (1 - (if p = ⊤ then 0 else 1 / p.toReal))) :=
            mul_le_mul_of_nonneg_left hsum_xi (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  let α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  have hα0 : 0 ≤ α := by
    dsimp [α]; split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hnorm_sq_le :
      ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
          truncationMethodL2 r (boxDomain r n) fDelta‖ ^ 2 ≤
        ((4 : ℝ) ^ (r + 3) * δ * (n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α)) ^ 2 := by
    have hcomb :
        ‖truncationMethodL2 r (boxDomain r n) (coeffSeq f) -
            truncationMethodL2 r (boxDomain r n) fDelta‖ ^ 2 ≤
          (4 : ℝ) ^ (2 * r) *
            ((4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * (δ * (4 * (n : ℝ) ^ 2) ^ (1 - α))) ^ 2 *
              (4 * (n : ℝ) ^ 4)) := by
      rw [hnorm_sq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hstep :
          ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              (∑ kj ∈ boxDomain r n, ξ kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
                Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
          (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) *
            (4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * (δ * (4 * (n : ℝ) ^ 2) ^ (1 - α))) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hinner_sq l m) (by positivity)
      exact hstep.trans
        (by rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (sum_box_lm_weights_le hn) (by positivity))
    refine hcomb.trans ?_
    have h4_le : ((4 : ℝ) ^ (1 - α)) ^ 2 ≤ 4 ^ 3 :=
      (pow_le_pow_left₀ (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
          (Real.rpow_one 4)) 2).trans (by norm_num)
    have hn_eq : ((n : ℝ) ^ (4 * (r : ℝ) - 3)) ^ 2 * (((n : ℝ) ^ 2) ^ (1 - α)) ^ 2 * (n : ℝ) ^ 4 =
        ((n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α)) ^ 2 := by
      have hsq1 : (((n : ℝ) ^ 2) ^ (1 - α)) = (n : ℝ) ^ (2 - 2 * α) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnpos.le]; congr 1; push_cast; ring
      rw [hsq1, rpow_sq_mul_rpow_sq hnpos, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hnpos,
        ← Real.rpow_natCast ((n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α)) 2, ← Real.rpow_mul hnpos.le]
      congr 1; push_cast; ring
    have h4_pow : (4 : ℝ) ^ (2 * r) * 4 ^ 2 * 4 = ((4 : ℝ) ^ r * 4 ^ 3) ^ 2 / 4 ^ 3 := by
      rw [mul_comm 2 r, pow_mul]; ring
    have h4_split : (4 : ℝ) ^ (r + 3) = (4 : ℝ) ^ r * 4 ^ 3 := by rw [pow_add]
    have hmain_eq :
        (4 : ℝ) ^ (2 * r) *
          ((4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * (δ * (4 * (n : ℝ) ^ 2) ^ (1 - α))) ^ 2 *
            (4 * (n : ℝ) ^ 4)) =
        (((4 : ℝ) ^ r * 4 ^ 3) ^ 2 / 4 ^ 3) * ((4 : ℝ) ^ (1 - α)) ^ 2 *
          (((n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α)) ^ 2 * δ ^ 2) := by
      rw [← hn_eq, ← h4_pow, Real.mul_rpow (by norm_num) (sq_nonneg _)]
      ring
    rw [hmain_eq, h4_split]
    have hrhs_eq : (((4 : ℝ) ^ r * 4 ^ 3) * δ * (n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α)) ^ 2 =
        (((4 : ℝ) ^ r * 4 ^ 3) ^ 2 / 4 ^ 3) * (4 ^ 3) *
          (((n : ℝ) ^ (4 * (r : ℝ) + 1 - 2 * α)) ^ 2 * δ ^ 2) := by ring
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4_le (by positivity)) (by positivity)
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- **Remark 3.6 perturbation bound**: for $1 \le r$ and $1 \le n$,
$\|\mathcal{D}_{\square_n}^{(r,r)} f - \mathcal{D}_{\square_n}^{(r,r)} f^\delta\|_{C} \le
  4^{r + 3} \delta n^{4r + 3 - 2/p}$. -/
theorem box_perturbation_error_C {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (f : L2Square) (fDelta : ℕ × ℕ → ℝ)
    (hpert : IsDeltaPerturbation p δ f fDelta) :
    ‖truncationMethodC r (boxDomain r n) (coeffSeq f) -
        truncationMethodC r (boxDomain r n) fDelta‖ ≤
      (4 : ℝ) ^ (r + 3) * δ *
        (n : ℝ) ^ (4 * (r : ℝ) + 3 - 2 * (if p = ⊤ then 0 else 1 / p.toReal)) := by
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let ξ : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj
  have hdiff : truncationMethodC r (boxDomain r n) (coeffSeq f) -
      truncationMethodC r (boxDomain r n) fDelta =
      ∑ kj ∈ boxDomain r n, ξ kj • tensorLegendreDerivC r kj.1 kj.2 := by
    change (∑ kj ∈ boxDomain r n,
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2) -
      (∑ kj ∈ boxDomain r n,
        fDelta kj • tensorLegendreDerivC r kj.1 kj.2) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kj _ ↦ ?_
    rw [← sub_smul]
  have hbase := norm_sum_tensorLegendreDerivC_le hr (boxDomain r n) ξ (n + 1)
    fun kj hkj ↦ boxDomain_bound_shift hr kj hkj
  rw [← hdiff] at hbase
  have hsum_xi := sum_xi_boxDomain_le r hn hp hpert
  have hinner_le : ∀ l m : ℕ,
      ∑ kj ∈ boxDomain r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
        Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 ≤
      4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) *
        (δ * (4 * (n : ℝ) ^ 2) ^ (1 - (if p = ⊤ then 0 else 1 / p.toReal))) := by
    intro l m
    calc ∑ kj ∈ boxDomain r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2
        = ∑ kj ∈ boxDomain r n, |ξ kj| * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) := by
          refine Finset.sum_congr rfl fun kj _ ↦ by ring
      _ ≤ ∑ kj ∈ boxDomain r n, |ξ kj| * (4 * (n : ℝ) ^ (4 * (r : ℝ) - 3)) := by
          refine Finset.sum_le_sum fun kj hkj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hbox := mem_boxDomain_iff.mp hkj
          exact (hc_muller_weight_le hr hbox.1 hbox.2.2.1).trans
            (mul_le_mul_of_nonneg_left (box_kj_rpow_le hr hkj) (by norm_num))
      _ = 4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * ∑ kj ∈ boxDomain r n, |ξ kj| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) *
            (δ * (4 * (n : ℝ) ^ 2) ^ (1 - (if p = ⊤ then 0 else 1 / p.toReal))) :=
          mul_le_mul_of_nonneg_left hsum_xi (by positivity)
  let α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  have hα0 : 0 ≤ α := by
    dsimp [α]; split_ifs
    · exact le_rfl
    · exact div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hcomb :
      ‖truncationMethodC r (boxDomain r n) (coeffSeq f) -
          truncationMethodC r (boxDomain r n) fDelta‖ ≤
        (4 : ℝ) ^ r *
          ((4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * (δ * (4 * (n : ℝ) ^ 2) ^ (1 - α))) *
            (4 * (n : ℝ) ^ 4)) := by
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hstep :
        ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ boxDomain r n, |ξ kj| * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
              Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2 ≤
        (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2)) *
          (4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * (δ * (4 * (n : ℝ) ^ 2) ^ (1 - α))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hinner_le l m) (by positivity)
    exact hstep.trans
      (by rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (sum_box_lm_weights_le hn) (by positivity))
  refine hcomb.trans ?_
  have h4_le : (4 : ℝ) ^ (1 - α) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 4)
  have hn_eq : (n : ℝ) ^ (4 * (r : ℝ) - 3) * ((n : ℝ) ^ 2) ^ (1 - α) * (n : ℝ) ^ 4 =
      (n : ℝ) ^ (4 * (r : ℝ) + 3 - 2 * α) := by
    have hsq1 : ((n : ℝ) ^ 2) ^ (1 - α) = (n : ℝ) ^ (2 - 2 * α) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hnpos.le]; congr 1; push_cast; ring
    rw [hsq1, ← Real.rpow_add hnpos, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hnpos]
    congr 1; push_cast; ring
  have h4_eq : (4 : ℝ) ^ r * 4 * 4 * 4 = (4 : ℝ) ^ (r + 3) := by
    rw [show (4 : ℝ) ^ (r + 3) = (4 : ℝ) ^ r * 4 ^ 3 by rw [pow_add]]; ring
  have hmain_eq :
      (4 : ℝ) ^ r *
        ((4 * (n : ℝ) ^ (4 * (r : ℝ) - 3) * (δ * (4 * (n : ℝ) ^ 2) ^ (1 - α))) *
          (4 * (n : ℝ) ^ 4)) =
      ((4 : ℝ) ^ r * 4 * 4) * (4 : ℝ) ^ (1 - α) * δ *
        ((n : ℝ) ^ (4 * (r : ℝ) - 3) * ((n : ℝ) ^ 2) ^ (1 - α) * (n : ℝ) ^ 4) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]; ring
  rw [hmain_eq, hn_eq, ← h4_eq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ hδ
  exact mul_le_mul_of_nonneg_left h4_le (by positivity)

end Papers.arxiv_2407_03327
