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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# $L_2(Q)$ Truncation Error Estimates for Hyperbolic-Cross and Box Differentiation Methods

Establishes, in Lean with standard axioms, the unconditional $L_2(Q)$ summability of the mixed
derivative series $f^{(r,r)}$ for functions in the anisotropic smoothness space $L^\mu_{s,2}(Q)$
($1 \le s < \infty$, $\mu > 2r + 1/2 - 1/s$), together with the $L_2(Q)$ truncation error bounds
for both the hyperbolic-cross Galerkin method $\mathcal{D}_n^{(r,r)}$ (Lemma 2.1) and the
standard square-box Galerkin method $\mathcal{D}_{\square_n}^{(r,r)}$ (Remark 2.5):

* `Papers.arxiv_2407_03327.summable_mixedDerivL2_term` and
  `Papers.arxiv_2407_03327.tendsto_boxDomain_sdiff_truncationMethodL2`:
  unconditional $L_2(Q)$ summability of $f^{(r,r)}$ and convergence of box partial sums.
* `Papers.arxiv_2407_03327.hc_truncation_error_L2` (Lemma 2.1 / `\label{lemma_BoundErrHC}`):
  $\|f^{(r,r)} - \mathcal{D}_n^{(r,r)} f\|_{L_2} \le
    C_{\mathrm{HC}}\,\|f\|_{s,\mu}\,n^{-\mu + 2r + 1/2 - 1/s}\ln^{3/2 - 1/s} n$.
* `Papers.arxiv_2407_03327.box_truncation_error_L2` (Remark 2.5 / `\label{Rem1}`):
  $\|f^{(r,r)} - \mathcal{D}_{\square_n}^{(r,r)} f\|_{L_2} \le
    C_{\Box}\,\|f\|_{s,\mu}\,n^{-\mu + 2r + 1/2 - 1/s}$.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`):
  - Section 2, eqs. `(2.2)`–`(2.5)` and Lemma 2.1:
    `summable_mixedDerivL2_term`, `hcTruncationErrConstL2`, `hc_truncation_error_L2`.
  - Section 2, Remark 2.5:
    `boxTruncationErrConstL2`, `box_truncation_error_L2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal Nat

namespace Papers.arxiv_2407_03327

/-! ### 1. Power Helpers, Müller Kernel Bounds, and Tail Decompositions -/

private def kernelWeight2D (r l m k j : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) * chainFactor2D r l m k j

private lemma kernelWeight2D_nonneg (r l m k j : ℕ) : 0 ≤ kernelWeight2D r l m k j :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (chainFactor2D_nonneg r l m k j)

private def weightedTailNormSq (r M : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
    ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
      (∑ kj ∈ S, |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2

private lemma rpow_le_rpow_of_le_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z :=
  Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hz hx (hx.trans_le hxy) hxy

private lemma mul_rpow_self_add {x b c : ℝ} (hx : 0 < x) (hbc : 1 + b = c) :
    x * x ^ b = x ^ c := by
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1

private lemma mul_rpow_neg_sub_one {x a : ℝ} (hx : 0 < x) : x * x ^ (-a - 1) = x ^ (-a) :=
  mul_rpow_self_add hx (by ring)

private lemma rpow_neg_mul_rpow_sub_one {x a : ℝ} (hx : 0 < x) :
    x ^ (-a) * x ^ (a - 1) = 1 / x := by
  rw [← Real.rpow_add hx, show -a + (a - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one, ← one_div]

private lemma log_ge_half {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn2]

private lemma sqrt_add_half_le (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) + 1 / 2) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (k : ℝ))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt hk_pos.le]
  linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]

private lemma kernelWeight2D_le {r l m k j : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) (hj : r ≤ j) :
    kernelWeight2D r l m k j ≤ 4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by
  have hk1 : 1 ≤ k := hr.trans hk; have hj1 : 1 ≤ j := hr.trans hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have h2r_eq : 2 * (r - 1) = 2 * r - 2 := by omega
  have hcf : chainFactor2D r l m k j ≤ (k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2) := by
    rw [chainFactor2D_def]
    exact mul_le_mul (h2r_eq ▸ chainFactor_le_pow hr l k) (h2r_eq ▸ chainFactor_le_pow hr m j)
      (chainFactor_nonneg r m j) (by positivity)
  have hprod_le : kernelWeight2D r l m k j ≤
      (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (j : ℝ)) *
        ((k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2)) :=
    mul_le_mul (mul_le_mul (sqrt_add_half_le k hk1) (sqrt_add_half_le j hj1)
      (by positivity) (by positivity)) hcf (chainFactor2D_nonneg r l m k j) (by positivity)
  refine hprod_le.trans_eq ?_
  have h2r : 2 ≤ 2 * r := by omega
  have h_rpow : ∀ u : ℕ, 0 < (u : ℝ) →
      Real.sqrt (u : ℝ) * (u : ℝ) ^ (2 * r - 2) = (u : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := fun u hu ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (u : ℝ) (2 * r - 2), ← Real.rpow_add hu,
      Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]; congr 1; ring
  calc (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (j : ℝ)) *
        ((k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2))
      = 4 * ((k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) := by
        rw [← h_rpow k hk_pos, ← h_rpow j hj_pos]; ring
    _ = 4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by rw [Real.mul_rpow hk_pos.le hj_pos.le]

private lemma smoothness_muller_weight_le {r l m k j : ℕ} (hr : 1 ≤ r) (hk : r ≤ k)
    (hj : r ≤ j) (μ : ℝ) :
    barNat (k * j) ^ (-μ) * kernelWeight2D r l m k j ≤
      4 * ((k : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2)) * (j : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2))) := by
  have hk1 : 1 ≤ k := hr.trans hk; have hj1 : 1 ≤ j := hr.trans hj
  have hbar : barNat (k * j) = (k : ℝ) * (j : ℝ) := by
    rw [barNat_mul_of_one_le hk1 hj1, barNat_of_one_le hk1, barNat_of_one_le hj1]
  refine (mul_le_mul_of_nonneg_left (kernelWeight2D_le hr hk hj)
    (Real.rpow_nonneg (barNat_pos (k * j)).le (-μ))).trans_eq ?_
  rw [hbar, ← mul_assoc, mul_comm (((k : ℝ) * (j : ℝ)) ^ (-μ)) 4, mul_assoc,
    ← Real.rpow_add (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr hj1)),
    show -μ + (2 * (r : ℝ) - 3 / 2) = -(μ - 2 * (r : ℝ) + 3 / 2) by ring,
    Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg j)]

private def tailSet1 (r n M : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc (max r (n + 1)) M ×ˢ Finset.Icc r M

private def tailSet2 (r n M : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc r n ×ˢ Finset.Icc (max r (n + 1)) M

private def tailSet3 (r n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc r n ×ˢ Finset.Icc r n).filter (fun kj ↦ r * n ≤ kj.1 * kj.2)

private lemma disjoint_tailSet1_tailSet2 (r n M : ℕ) :
    Disjoint (tailSet1 r n M) (tailSet2 r n M) := by
  rw [Finset.disjoint_left]; intro ⟨k, j⟩ h1 h2
  simp only [tailSet1, tailSet2, Finset.mem_product, Finset.mem_Icc, max_le_iff] at h1 h2; omega

private lemma disjoint_tailSet12_tailSet3 (r n M : ℕ) :
    Disjoint (tailSet1 r n M ∪ tailSet2 r n M) (tailSet3 r n) := by
  rw [Finset.disjoint_left]; intro ⟨k, j⟩ h12 h3
  simp only [Finset.mem_union, tailSet1, tailSet2, tailSet3, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, max_le_iff] at h12 h3; omega

private lemma boxDomain_sdiff_boxDomain_eq (r n M : ℕ) :
    boxDomain r M \ boxDomain r n = tailSet1 r n M ∪ tailSet2 r n M := by
  ext ⟨k, j⟩
  simp only [Finset.mem_sdiff, mem_boxDomain_iff, Finset.mem_union, tailSet1, tailSet2,
    Finset.mem_product, Finset.mem_Icc, max_le_iff]; omega

private lemma boxDomain_sdiff_hyperbolicCross_eq {r n M : ℕ} (hnM : n ≤ M) :
    boxDomain r M \ hyperbolicCross r n = (tailSet1 r n M ∪ tailSet2 r n M) ∪ tailSet3 r n := by
  ext ⟨k, j⟩
  simp only [Finset.mem_sdiff, mem_boxDomain_iff, mem_hyperbolicCross_iff, Finset.mem_union,
    tailSet1, tailSet2, tailSet3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨⟨hrk, hkM, hrj, hjM⟩, hnot⟩
    by_cases hkn : n + 1 ≤ k
    · exact Or.inl (Or.inl ⟨⟨⟨hrk, hkn⟩, hkM⟩, hrj, hjM⟩)
    · by_cases hjn : n + 1 ≤ j
      · exact Or.inl (Or.inr ⟨⟨hrk, by omega⟩, ⟨hrj, hjn⟩, hjM⟩)
      · refine Or.inr ⟨⟨⟨hrk, by omega⟩, hrj, by omega⟩, ?_⟩
        by_contra hlt
        have hk_lt : k < n := by
          by_contra hge
          have : r * n ≤ k * j := (Nat.mul_comm r n).le.trans (Nat.mul_le_mul (by omega) hrj)
          omega
        have hj_lt : j < n := by
          by_contra hge; have : r * n ≤ k * j := Nat.mul_le_mul hrk (by omega); omega
        exact hnot ⟨hrk, hk_lt, hrj, hj_lt, by omega⟩
  · rintro ((⟨⟨⟨hrk, hkn⟩, hkM⟩, hrj, hjM⟩ | ⟨⟨hrk, hkn⟩, ⟨hrj, hjn⟩, hjM⟩) |
      ⟨⟨⟨hrk, hkn⟩, hrj, hjn⟩, hprod⟩) <;> refine ⟨⟨hrk, ?_, hrj, ?_⟩, fun h ↦ by omega⟩ <;> omega

private lemma filter_kernelWeight_sum_sq_le (r l m : ℕ) (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    (∑ kj ∈ S, c kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
        chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
      (∑ kj ∈ S.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
        |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)]
  have hz : ∑ kj ∈ S.filter (fun kj ↦ ¬ (l + r ≤ kj.1 ∧ m + r ≤ kj.2)),
      c kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
        chainFactor2D r l m kj.1 kj.2 = 0 := by
    refine Finset.sum_eq_zero fun kj hkj ↦ ?_
    rw [chainFactor2D_def]
    rcases not_and_or.mp (Finset.mem_filter.mp hkj).2 with h1 | h2
    · rw [chainFactor_eq_zero_of_lt (l := l) (k := kj.1) (by omega), zero_mul, mul_zero]
    · rw [chainFactor_eq_zero_of_lt (l := m) (k := kj.2) (by omega), mul_zero, mul_zero]
  rw [hz, add_zero, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) 2
  refine Finset.sum_congr rfl fun kj _ ↦ ?_
  rw [mul_assoc (c kj), mul_assoc (c kj), abs_mul, ← kernelWeight2D,
    abs_of_nonneg (kernelWeight2D_nonneg r l m kj.1 kj.2)]

/-! ### 2. Reusable Discrete Series Bounds -/

private lemma sum_Icc_rpow_neg_le {α : ℝ} (hα : 1 < α) {a M : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a M, (k : ℝ) ^ (-α) ≤ (α / (α - 1)) * (a : ℝ) ^ (1 - α) := by
  have h1 : ∑ k ∈ Finset.Icc a M, (k : ℝ) ^ (-α) ≤
      ∑ k ∈ Finset.range (M + 1), if a ≤ k then (k : ℝ) ^ (-α) else 0 := by
    rw [Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.mpr fun hnot ↦
      absurd (Finset.mem_Icc.mp hk).1 hnot).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      fun _ _ _ ↦ by split_ifs <;> positivity
  have hsumm : Summable fun k : ℕ ↦ if a ≤ k then (k : ℝ) ^ (-α) else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_nat_rpow_neg hα)
  exact (h1.trans (hsumm.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity)).trans
    (tsum_rpow_neg_of_le hα ha)

private lemma sum_rpow_of_lt_add_r {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {β : ℝ} (hβ : 1 < β) :
    ∑ l ∈ (Finset.range (M + 1)).filter (fun l ↦ n + 1 < l + r), ((l : ℝ) + 1 / 2) ^ (-β) ≤
      (2 * (r : ℝ)) ^ β * (β / (β - 1)) * (n : ℝ) ^ (1 - β) := by
  let F := (Finset.range (M + 1)).filter (fun l ↦ n + 1 < l + r)
  have hterm : ∀ l : ℕ,
      ((l : ℝ) + 1 / 2) ^ (-β) ≤ (2 * (r : ℝ)) ^ β * ((l + r : ℕ) : ℝ) ^ (-β) := by
    intro l
    have hle : ((l + r : ℕ) : ℝ) ≤ (2 * (r : ℝ)) * ((l : ℝ) + 1 / 2) := by
      push_cast; have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; nlinarith
    have hpow := rpow_le_rpow_of_le_of_nonpos (by positivity : (0 : ℝ) < ((l + r : ℕ) : ℝ))
      hle (by linarith : -β ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have hinv : (2 * (r : ℝ)) ^ β * ((2 * (r : ℝ)) ^ (-β) * ((l : ℝ) + 1 / 2) ^ (-β)) =
        ((l : ℝ) + 1 / 2) ^ (-β) := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [← hinv]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have himg : F.image (fun l ↦ l + r) ⊆ Finset.range (M + 1 + r) := by
    intro u hu; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1; omega)
  have h1 : ∑ u ∈ F.image (fun l ↦ l + r), (u : ℝ) ^ (-β) = ∑ l ∈ F, ((l + r : ℕ) : ℝ) ^ (-β) :=
    Finset.sum_image fun a _ b _ hab ↦ by omega
  have h2 : ∑ u ∈ F.image (fun l ↦ l + r), (u : ℝ) ^ (-β) ≤
      ∑ u ∈ Finset.range (M + 1 + r), if n ≤ u then (u : ℝ) ^ (-β) else 0 := by
    rw [Finset.sum_congr rfl fun u hu ↦ ?_]
    · exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by split_ifs <;> positivity
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hu
      have hgt := (Finset.mem_filter.mp hl).2
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : n ≤ l + r) hnot).symm
  have hsumm : Summable fun u : ℕ ↦ if n ≤ u then (u : ℝ) ^ (-β) else 0 :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_nat_rpow_neg hβ)
  have hsum_shift := (h1 ▸ h2).trans (hsumm.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity)
  calc ∑ l ∈ F, ((l : ℝ) + 1 / 2) ^ (-β)
      ≤ ∑ l ∈ F, (2 * (r : ℝ)) ^ β * ((l + r : ℕ) : ℝ) ^ (-β) := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = (2 * (r : ℝ)) ^ β * ∑ l ∈ F, ((l + r : ℕ) : ℝ) ^ (-β) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (r : ℝ)) ^ β * ((β / (β - 1)) * (n : ℝ) ^ (1 - β)) :=
        mul_le_mul_of_nonneg_left
          (hsum_shift.trans (tsum_rpow_neg_of_le hβ (by omega : 1 ≤ n))) (by positivity)
    _ = (2 * (r : ℝ)) ^ β * (β / (β - 1)) * (n : ℝ) ^ (1 - β) := by ring

private lemma sum_T32_rpow_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {β : ℝ} (hβ : 1 < β) :
    ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
          ((l : ℝ) + 1 / 2) ^ (-β) * ((m : ℝ) + 1 / 2) ^ (-β) ≤
      7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) * (β / (β - 1)) *
        (n : ℝ) ^ (1 - β) * Real.log (n : ℝ) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinner : ∀ l ∈ Finset.range n,
      ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
        ((l : ℝ) + 1 / 2) ^ (-β) * ((m : ℝ) + 1 / 2) ^ (-β) ≤
      ((2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) * (β / (β - 1)) * (n : ℝ) ^ (1 - β)) *
        (1 / ((l : ℝ) + 1 / 2)) := by
    intro l _; rw [← Finset.mul_sum]
    let d : ℕ := r * (l + 1)
    have hd_pos : 0 < d := Nat.mul_pos hr (Nat.succ_pos l)
    let Ml : ℕ := max 1 (n / d)
    have hMl1 : 1 ≤ Ml := le_max_left 1 _
    have hMl_pos : (0 : ℝ) < Ml := Nat.cast_pos.mpr hMl1
    have hterm_m : ∀ m : ℕ, ((m : ℝ) + 1 / 2) ^ (-β) ≤ (2 : ℝ) ^ β * ((m + 1 : ℕ) : ℝ) ^ (-β) := by
      intro m; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hle2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 1 / 2) := by push_cast; linarith
      have hnonpos : -β ≤ 0 := by linarith
      have hpow := rpow_le_rpow_of_le_of_nonpos
        (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hle2 hnonpos
      rw [Real.mul_rpow zero_le_two (by positivity)] at hpow
      have hinv : (2 : ℝ) ^ β * ((2 : ℝ) ^ (-β) * ((m : ℝ) + 1 / 2) ^ (-β)) =
          ((m : ℝ) + 1 / 2) ^ (-β) := by
        rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [← hinv]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    let Fm := (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r))
    have himg : Fm.image (fun m ↦ m + 1) ⊆ Finset.range (n + 1) := by
      intro u hu; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega)
    have h1 : ∑ u ∈ Fm.image (fun m : ℕ ↦ m + 1), (u : ℝ) ^ (-β) =
        ∑ m ∈ Fm, ((m + 1 : ℕ) : ℝ) ^ (-β) :=
      Finset.sum_image fun a _ b _ hab ↦ by omega
    have h2 : ∑ m ∈ Fm, ((m + 1 : ℕ) : ℝ) ^ (-β) ≤
        ∑ u ∈ Finset.range (n + 1), if Ml ≤ u then (u : ℝ) ^ (-β) else 0 := by
      rw [← h1, Finset.sum_congr rfl fun u hu ↦ ?_]
      · exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by split_ifs <;> positivity
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        have hprod := (Finset.mem_filter.mp hm).2
        have hlr : l + r ≤ r * (l + 1) := by nlinarith
        have hmr : m + r ≤ r * (m + 1) := by nlinarith
        have hle_mul : n ≤ d * (m + 1) :=
          Nat.le_of_mul_le_mul_left
            (hprod.trans ((Nat.mul_le_mul hlr hmr).trans_eq (by dsimp [d]; ring))) hr
        exact (ite_eq_left_iff.mpr fun hnot ↦
          absurd (max_le (Nat.succ_pos m) (Nat.div_le_of_le_mul hle_mul)) hnot).symm
    have hsumm : Summable fun u : ℕ ↦ if Ml ≤ u then (u : ℝ) ^ (-β) else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_nat_rpow_neg hβ)
    have hsum_m := h2.trans
      ((hsumm.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity).trans
        (tsum_rpow_neg_of_le hβ hMl1))
    have hMl_lower : (n : ℝ) / (4 * (r : ℝ) * ((l : ℝ) + 1 / 2)) ≤ (Ml : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : n ≤ d * (2 * Ml) := (Nat.le_of_lt (Nat.lt_mul_div_succ n hd_pos)).trans
        (Nat.mul_le_mul_left d (by have := le_max_right 1 (n / d); omega))
      have hcast : (n : ℝ) ≤ ((d * (2 * Ml) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      dsimp [d] at hcast; push_cast at hcast; have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l; nlinarith
    have hMl_pow : (Ml : ℝ) ^ (1 - β) ≤
        (4 * (r : ℝ)) ^ (β - 1) * (n : ℝ) ^ (1 - β) * ((l : ℝ) + 1 / 2) ^ (β - 1) := by
      refine (rpow_le_rpow_of_le_of_nonpos
        (by positivity : (0 : ℝ) < (n : ℝ) / (4 * (r : ℝ) * ((l : ℝ) + 1 / 2)))
        hMl_lower (by linarith)).trans_eq ?_
      rw [Real.div_rpow hnpos.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ)),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1 / 2), neg_sub]; ring
    have hinner_m : ∑ m ∈ Fm, ((m : ℝ) + 1 / 2) ^ (-β) ≤
        (2 : ℝ) ^ β * ((β / (β - 1)) *
          ((4 * (r : ℝ)) ^ (β - 1) * (n : ℝ) ^ (1 - β) * ((l : ℝ) + 1 / 2) ^ (β - 1))) :=
      ((Finset.sum_le_sum fun m _ ↦ hterm_m m).trans_eq (Finset.mul_sum _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left (hsum_m.trans (mul_le_mul_of_nonneg_left hMl_pow
          (div_nonneg (by linarith) (by linarith)))) (by positivity))
    refine (mul_le_mul_of_nonneg_left hinner_m (by positivity)).trans_eq ?_
    calc ((l : ℝ) + 1 / 2) ^ (-β) * ((2 : ℝ) ^ β * ((β / (β - 1)) *
          ((4 * (r : ℝ)) ^ (β - 1) * (n : ℝ) ^ (1 - β) * ((l : ℝ) + 1 / 2) ^ (β - 1))))
        = ((2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) * (β / (β - 1)) * (n : ℝ) ^ (1 - β)) *
            (((l : ℝ) + 1 / 2) ^ (-β) * ((l : ℝ) + 1 / 2) ^ (β - 1)) := by ring
      _ = _ := by rw [rpow_neg_mul_rpow_sub_one (by positivity : (0 : ℝ) < (l : ℝ) + 1 / 2)]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (sum_range_inv_add_half_le_log hn) (by positivity)).trans_eq (by ring)

/-! ### 3. Explicit Error Constants and Unit-Ball Tail Estimates -/

/-- Explicit positive constant $C_{\Box}(r, s, \mu)$ in the square-box $L_2(Q)$ truncation
error bound (Remark 2.5). -/
noncomputable def boxTruncationErrConstL2 (r : ℕ) (s μ : ℝ) : ℝ :=
  let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
  let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
  let tf : ℝ :=
    if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
  Real.sqrt ((4 : ℝ) ^ (2 * r) * 64 * tf *
    ((2 : ℝ) ^ β + β / (β - 1)) * (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))))

/-- Explicit positive constant $C_{\mathrm{HC}}(r, s, \mu)$ in the hyperbolic-cross $L_2(Q)$
truncation error bound (Lemma 2.1). -/
noncomputable def hcTruncationErrConstL2 (r : ℕ) (s μ : ℝ) : ℝ :=
  let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
  let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
  let tf : ℝ :=
    if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
  let lf : ℝ :=
    if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (2 - 2 / s)
  Real.sqrt (16 * boxTruncationErrConstL2 r s μ ^ 2 +
    2 * (4 : ℝ) ^ (2 * r) *
      (16 * lf * 9 * ((7 / 2 : ℝ) * (r : ℝ) ^ 2) +
        16 * tf * 7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) *
          (β / (β - 1)) * (2 : ℝ) ^ (2 - 2 / s)))

private lemma smoothness_param_facts {r : ℕ} {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
    0 < α ∧ 1 < β ∧ 1 - β = 2 * (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s) ∧
      (s = 1 → 1 < α ∧ 2 * α - 1 = β) ∧
      (1 < s → 1 < (s / (s - 1)) * α ∧
        2 * (1 - (s / (s - 1)) * α) / (s / (s - 1)) + 1 = -β) := by
  intro α β
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hs_inv : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
  have hβ : 1 < β := by
    dsimp [β]; have : 2 * (2 * (r : ℝ) + 1 / 2 - 1 / s) < 2 * μ := by linarith
    have : 2 * (2 * (r : ℝ) + 1 / 2 - 1 / s) = 4 * (r : ℝ) + 1 - 2 / s := by ring
    linarith
  refine ⟨by dsimp [α]; linarith, hβ, by dsimp [β]; ring, ?_, ?_⟩
  · intro hs1; subst hs1; refine ⟨by dsimp [α]; linarith, by dsimp [α, β]; ring⟩
  · intro hsgt
    have hs1 : s - 1 ≠ 0 := by linarith
    have hqα : 1 < (s / (s - 1)) * α := by
      rw [div_mul_eq_mul_div, one_lt_div (by linarith : 0 < s - 1)]; dsimp [α]
      have : s * (2 * (r : ℝ) + 1 / 2 - 1 / s) < s * μ := mul_lt_mul_of_pos_left hμ hs0
      have : s * (1 / s) = 1 := mul_one_div_cancel hs0.ne'; linarith
    have hexp : 2 * (1 - (s / (s - 1)) * α) / (s / (s - 1)) + 1 = -β := by
      have hq0 : s / (s - 1) ≠ 0 := div_ne_zero hs0.ne' hs1
      dsimp [α, β]; field_simp [hq0, hs1, hs0.ne']; ring
    exact ⟨hqα, hexp⟩

private lemma tail_log_factors_nonneg {r : ℕ} {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let tf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
    let lf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (2 - 2 / s)
    0 < tf ∧ 0 ≤ lf := by
  intro α tf lf
  obtain ⟨_, _, _, _, hgt⟩ := smoothness_param_facts hs hμ
  refine ⟨?_, ?_⟩
  · dsimp [tf]; split_ifs with hs1
    · exact zero_lt_one
    · obtain ⟨hqα, _⟩ := hgt (lt_of_le_of_ne hs (Ne.symm hs1))
      change 1 < s / (s - 1) * α at hqα
      exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  · dsimp [lf]; split_ifs with hs1
    · exact zero_le_one
    · obtain ⟨hqα, _⟩ := hgt (lt_of_le_of_ne hs (Ne.symm hs1))
      change 1 < s / (s - 1) * α at hqα
      exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _

/-- Strict positivity of `boxTruncationErrConstL2 r s μ` under the standard parameter
conditions. -/
theorem boxTruncationErrConstL2_pos {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) :
    0 < boxTruncationErrConstL2 r s μ := by
  obtain ⟨_, hβ, _, _, _⟩ := smoothness_param_facts hs hμ
  obtain ⟨htf, _⟩ := tail_log_factors_nonneg hs hμ
  rw [boxTruncationErrConstL2]; refine Real.sqrt_pos.mpr ?_
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact mul_pos (mul_pos (mul_pos (by positivity) htf)
    (add_pos (by positivity) (div_pos (by linarith) (by linarith))))
    (add_pos zero_lt_two (mul_pos (by positivity) (div_pos (by linarith) (by linarith))))

/-- Strict positivity of `hcTruncationErrConstL2 r s μ` under the standard parameter
conditions. -/
theorem hcTruncationErrConstL2_pos {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) :
    0 < hcTruncationErrConstL2 r s μ := by
  have hbox := boxTruncationErrConstL2_pos hr hs hμ
  obtain ⟨_, hβ, _, _, _⟩ := smoothness_param_facts hs hμ
  obtain ⟨htf, hlf⟩ := tail_log_factors_nonneg hs hμ
  have htf0 := htf.le
  have hdiv : 0 ≤ (2 * μ - 4 * (r : ℝ) + 2 / s) / (2 * μ - 4 * (r : ℝ) + 2 / s - 1) :=
    div_nonneg (by linarith) (by linarith)
  rw [hcTruncationErrConstL2]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (sq_pos_of_pos hbox))
    (mul_nonneg (by positivity) (add_nonneg (by positivity) (by positivity))))

private def IsSmoothnessBallSeq (s μ : ℝ) (c : ℕ × ℕ → ℝ) : Prop :=
  Summable (fun kj : ℕ × ℕ ↦ barNat (kj.1 * kj.2) ^ (s * μ) * |c kj| ^ s) ∧
    (∑' kj : ℕ × ℕ, barNat (kj.1 * kj.2) ^ (s * μ) * |c kj| ^ s) ^ (1 / s) ≤ 1

private lemma isSmoothnessBallSeq_swap {s μ : ℝ} {c : ℕ × ℕ → ℝ}
    (hc : IsSmoothnessBallSeq s μ c) :
    IsSmoothnessBallSeq s μ (fun kj : ℕ × ℕ ↦ c (kj.2, kj.1)) := by
  let e := Equiv.prodComm ℕ ℕ
  let f : ℕ × ℕ → ℝ := fun kj ↦ barNat (kj.1 * kj.2) ^ (s * μ) * |c kj| ^ s
  have hcomp :
      (fun kj : ℕ × ℕ ↦ barNat (kj.1 * kj.2) ^ (s * μ) * |c (kj.2, kj.1)| ^ s) = f ∘ e := by
    ext ⟨k, j⟩; simp [f, e, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact e.summable_iff.mpr hc.1
  · rw [hcomp]; change (∑' kj : ℕ × ℕ, f (e kj)) ^ (1 / s) ≤ 1; rw [e.tsum_eq f]; exact hc.2

private lemma inner_sum_ball_le_of_gt {r l m : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 < s)
    {c : ℕ × ℕ → ℝ} (hc : IsSmoothnessBallSeq s μ c) {S : Finset (ℕ × ℕ)}
    (hS : ∀ kj ∈ S, r ≤ kj.1 ∧ r ≤ kj.2) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let q : ℝ := s / (s - 1)
    (∑ kj ∈ S, |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
      16 * (∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α)) ^ (2 / q) := by
  intro α q
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hq_pos : 0 < q := div_pos hs0 (by linarith)
  have hbar_nn : ∀ (n : ℕ) (x : ℝ), 0 ≤ barNat n ^ x :=
    fun n x ↦ Real.rpow_nonneg (barNat_pos n).le x
  have hrew : ∀ kj : ℕ × ℕ, |c kj| * kernelWeight2D r l m kj.1 kj.2 =
      (barNat (kj.1 * kj.2) ^ μ * |c kj|) *
        (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) := by
    intro kj; have hb := barNat_pos (kj.1 * kj.2); rw [Real.rpow_neg hb.le]
    have hne : barNat (kj.1 * kj.2) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hb μ).ne'; field_simp [hne]
  simp_rw [hrew]
  have hhold := holder_finset_sum_le S (fun kj ↦ barNat (kj.1 * kj.2) ^ μ * |c kj|)
    (fun kj ↦ barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2)
    (fun kj _ ↦ mul_nonneg (hbar_nn _ _) (abs_nonneg _))
    (fun kj _ ↦ mul_nonneg (hbar_nn (kj.1 * kj.2) (-μ)) (kernelWeight2D_nonneg r l m kj.1 kj.2)) hs
  have hball : (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ μ * |c kj|) ^ s) ^ (1 / s) ≤ 1 := by
    have ht : ∀ kj : ℕ × ℕ, (barNat (kj.1 * kj.2) ^ μ * |c kj|) ^ s =
        barNat (kj.1 * kj.2) ^ (s * μ) * |c kj| ^ s := fun kj ↦ by
      rw [Real.mul_rpow (hbar_nn _ _) (abs_nonneg _), ← Real.rpow_mul (barNat_pos _).le,
        mul_comm μ s]
    simp_rw [ht]
    exact (Real.rpow_le_rpow
      (Finset.sum_nonneg fun kj _ ↦ mul_nonneg (hbar_nn _ _) (by positivity))
      (hc.1.sum_le_tsum S fun kj _ ↦ mul_nonneg (hbar_nn _ _) (by positivity))
      (one_div_nonneg.mpr hs0.le)).trans hc.2
  have hterm_w : ∀ kj ∈ S,
      0 ≤ (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) ^ q := fun kj _ ↦
    Real.rpow_nonneg (mul_nonneg (hbar_nn _ _) (kernelWeight2D_nonneg r l m kj.1 kj.2)) q
  have hw_le : (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) ^ q) ^
      ((s - 1) / s) ≤
      4 * (∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α)) ^ (1 / q) := by
    rw [show (s - 1) / s = 1 / q by dsimp [q]; field_simp [hs0.ne', (by linarith : s - 1 ≠ 0)]]
    have hsum_w : ∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) ^ q ≤
        (4 : ℝ) ^ q * ∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun kj hkj ↦ ?_
      obtain ⟨hk, hj⟩ := hS kj hkj
      have hk_pos : (0 : ℝ) < kj.1 := Nat.cast_pos.mpr (hr.trans hk)
      have hj_pos : (0 : ℝ) < kj.2 := Nat.cast_pos.mpr (hr.trans hj)
      refine (Real.rpow_le_rpow
        (mul_nonneg (hbar_nn _ _) (kernelWeight2D_nonneg r l m kj.1 kj.2))
        (smoothness_muller_weight_le (l := l) (m := m) hr hk hj μ) hq_pos.le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hj_pos.le]
      congr 2 <;> congr 1 <;> ring
    refine (Real.rpow_le_rpow (Finset.sum_nonneg hterm_w) hsum_w
      (one_div_nonneg.mpr hq_pos.le)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have h1 := hhold.trans ((mul_le_mul_of_nonneg_right hball
    (Real.rpow_nonneg (Finset.sum_nonneg hterm_w) _)).trans ((one_mul _).trans_le hw_le))
  have hnonneg_sum : 0 ≤ ∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ μ * |c kj|) *
      (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) :=
    Finset.sum_nonneg fun kj _ ↦ mul_nonneg (mul_nonneg (hbar_nn _ _) (abs_nonneg _))
      (mul_nonneg (hbar_nn _ _) (kernelWeight2D_nonneg r l m kj.1 kj.2))
  refine (pow_le_pow_left₀ hnonneg_sum h1 2).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / q)) 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / q) * (2 : ℕ) = 2 / q by push_cast; ring]
  norm_num

private lemma inner_sum_ball_le_of_one {r l m : ℕ} (hr : 1 ≤ r) {μ : ℝ}
    {c : ℕ × ℕ → ℝ} (hc : IsSmoothnessBallSeq 1 μ c) {S : Finset (ℕ × ℕ)}
    (hS : ∀ kj ∈ S, r ≤ kj.1 ∧ r ≤ kj.2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ kj ∈ S, (kj.1 : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2)) *
      (kj.2 : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2)) ≤ B) :
    (∑ kj ∈ S, |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤ 16 * B ^ 2 := by
  have hbar_nn : ∀ (n : ℕ) (x : ℝ), 0 ≤ barNat n ^ x :=
    fun n x ↦ Real.rpow_nonneg (barNat_pos n).le x
  have hrew : ∀ kj : ℕ × ℕ, |c kj| * kernelWeight2D r l m kj.1 kj.2 =
      (barNat (kj.1 * kj.2) ^ μ * |c kj|) *
        (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) := by
    intro kj; have hb := barNat_pos (kj.1 * kj.2); rw [Real.rpow_neg hb.le]
    have hne : barNat (kj.1 * kj.2) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hb μ).ne'; field_simp [hne]
  simp_rw [hrew]
  have hhold := holder_finset_sum_le_one S (fun kj ↦ barNat (kj.1 * kj.2) ^ μ * |c kj|)
    (fun kj ↦ barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2)
    (fun kj _ ↦ mul_nonneg (hbar_nn (kj.1 * kj.2) μ) (abs_nonneg _))
    (fun kj hkj ↦ (smoothness_muller_weight_le hr (hS kj hkj).1 (hS kj hkj).2 μ).trans
      (mul_le_mul_of_nonneg_left (hB kj hkj) (by norm_num)))
  have hball : ∑ kj ∈ S, barNat (kj.1 * kj.2) ^ μ * |c kj| ≤ 1 := by
    have ht : ∀ kj : ℕ × ℕ, barNat (kj.1 * kj.2) ^ μ * |c kj| =
        barNat (kj.1 * kj.2) ^ (1 * μ) * |c kj| ^ (1 : ℝ) := fun _ ↦ by rw [one_mul, Real.rpow_one]
    simp_rw [ht]
    have hnorm := hc.2; rw [div_one, Real.rpow_one] at hnorm
    exact (hc.1.sum_le_tsum S fun kj _ ↦ mul_nonneg (hbar_nn _ _) (by positivity)).trans hnorm
  have h1 := hhold.trans ((mul_le_mul_of_nonneg_right hball (by positivity)).trans_eq (one_mul _))
  have hnonneg_sum : 0 ≤ ∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ μ * |c kj|) *
      (barNat (kj.1 * kj.2) ^ (-μ) * kernelWeight2D r l m kj.1 kj.2) :=
    Finset.sum_nonneg fun kj _ ↦ mul_nonneg (mul_nonneg (hbar_nn _ _) (abs_nonneg _))
      (mul_nonneg (hbar_nn _ _) (kernelWeight2D_nonneg r l m kj.1 kj.2))
  refine (pow_le_pow_left₀ hnonneg_sum h1 2).trans_eq ?_; ring

private lemma inner_sum_rect_le {r l m a b M : ℕ} (hr : 1 ≤ r) (ha : r ≤ a) (hb : r ≤ b)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {c : ℕ × ℕ → ℝ}
    (hc : IsSmoothnessBallSeq s μ c) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.Icc a M ×ˢ Finset.Icc b M) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxa : x ≤ (a : ℝ)) (hyb : y ≤ (b : ℝ)) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
    let tf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
    (∑ kj ∈ S, |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
      16 * tf * x ^ (-β - 1) * y ^ (-β - 1) := by
  intro α β tf
  obtain ⟨_, _, _, hs1_facts, hsgt_facts⟩ := smoothness_param_facts hs hμ
  have hS_rj : ∀ kj ∈ S, r ≤ kj.1 ∧ r ≤ kj.2 := fun kj hkj ↦ by
    have hmem := Finset.mem_product.mp (hS hkj)
    exact ⟨ha.trans (Finset.mem_Icc.mp hmem.1).1, hb.trans (Finset.mem_Icc.mp hmem.2).1⟩
  rcases eq_or_ne s 1 with rfl | hsne1
  · obtain ⟨hα1, _⟩ := hs1_facts rfl
    change 1 < α at hα1
    rw [show tf = 1 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    have hB : ∀ kj ∈ S, (kj.1 : ℝ) ^ (-α) * (kj.2 : ℝ) ^ (-α) ≤ x ^ (-α) * y ^ (-α) := by
      intro kj hkj; have hmem := Finset.mem_product.mp (hS hkj)
      exact mul_le_mul
        (rpow_le_rpow_of_le_of_nonpos hx
          (hxa.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.1).1)) (by linarith))
        (rpow_le_rpow_of_le_of_nonpos hy
          (hyb.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hmem.2).1)) (by linarith))
        (by positivity) (by positivity)
    refine (inner_sum_ball_le_of_one hr hc hS_rj (by positivity) hB).trans_eq ?_
    have h_sq : ∀ z : ℝ, 0 < z → (z ^ (-α)) ^ 2 = z ^ (-β - 1) := fun z hz ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz.le]; congr 1; push_cast
      dsimp [α, β] at *; linarith
    rw [mul_pow, h_sq x hx, h_sq y hy]; ring
  · have hsgt : 1 < s := lt_of_le_of_ne hs (Ne.symm hsne1)
    obtain ⟨hqα, hexp_q⟩ := hsgt_facts hsgt
    let q : ℝ := s / (s - 1)
    have hq_pos : 0 < q := div_pos (zero_lt_one.trans hsgt) (by linarith)
    have h4q : 4 - 4 / s = 4 / q := by
      dsimp [q]; field_simp [(zero_lt_one.trans hsgt).ne', (by linarith : s - 1 ≠ 0)]
    rw [show tf = (q * α / (q * α - 1)) ^ (4 / q) by
      dsimp [tf]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsne1, h4q]]
    have h_ic : ∀ {u : ℕ} {z : ℝ}, r ≤ u → 0 < z → z ≤ (u : ℝ) →
        ∑ k ∈ Finset.Icc u M, (k : ℝ) ^ (-q * α) ≤ (q * α / (q * α - 1)) * z ^ (1 - q * α) := by
      intro u z hu hz hzu
      simpa only [neg_mul] using (sum_Icc_rpow_neg_le hqα (hr.trans hu)).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_of_nonpos hz hzu (by linarith))
          (div_nonneg (by linarith) (by linarith)))
    have hprod : ∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α) ≤
        (q * α / (q * α - 1)) ^ 2 * x ^ (1 - q * α) * y ^ (1 - q * α) := by
      calc ∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α)
          ≤ ∑ kj ∈ Finset.Icc a M ×ˢ Finset.Icc b M,
              (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
        _ = (∑ k ∈ Finset.Icc a M, (k : ℝ) ^ (-q * α)) *
              (∑ j ∈ Finset.Icc b M, (j : ℝ) ^ (-q * α)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
        _ ≤ ((q * α / (q * α - 1)) * x ^ (1 - q * α)) * ((q * α / (q * α - 1)) * y ^ (1 - q * α)) :=
            mul_le_mul (h_ic ha hx hxa) (h_ic hb hy hyb)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = _ := by ring
    have hpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hprod
      (by positivity : 0 ≤ 2 / q)
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (_ / _) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le] at hpow
    have h2mul : (2 : ℕ) * (2 / q) = 4 / q := by push_cast; ring
    have hexp_n : (1 - q * α) * (2 / q) = -β - 1 := by
      have : 2 * (1 - q * α) / q = -β - 1 := by dsimp [q, α, β] at *; linarith [hexp_q]
      linarith [show (1 - q * α) * (2 / q) = 2 * (1 - q * α) / q by ring]
    rw [h2mul, hexp_n] at hpow
    refine (inner_sum_ball_le_of_gt (l := l) (m := m) hr hsgt hc hS_rj).trans
      ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq ?_); ring

private lemma tailSet1_double_sum_le {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {c : ℕ × ℕ → ℝ}
    (hc : IsSmoothnessBallSeq s μ c) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
    let tf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
    weightedTailNormSq r (M + 1) (tailSet1 r n M) c ≤
      16 * tf * ((2 : ℝ) ^ β + β / (β - 1)) *
        (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β) := by
  intro α β tf
  obtain ⟨_, hβ, _, _, _⟩ := smoothness_param_facts hs hμ
  obtain ⟨htf_pos, _⟩ := tail_log_factors_nonneg hs hμ
  have htf_nn : 0 ≤ tf := htf_pos.le
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbound_lm : ∀ l m : ℕ,
      ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ tailSet1 r n M, |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
        16 * tf * ((m : ℝ) + 1 / 2) ^ (-β) *
          (if l + r ≤ n + 1 then ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)
           else ((l : ℝ) + 1 / 2) ^ (-β)) := by
    intro l m
    have hfilt : (∑ kj ∈ tailSet1 r n M, |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
        (∑ kj ∈ (tailSet1 r n M).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
          |c kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 := by
      simpa only [abs_abs, kernelWeight2D, mul_assoc] using
        filter_kernelWeight_sum_sq_le r l m (tailSet1 r n M) (fun kj ↦ |c kj|)
    let S := (tailSet1 r n M).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)
    have hym : (m : ℝ) + 1 / 2 ≤ ((m + r : ℕ) : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith
    refine (mul_le_mul_of_nonneg_left hfilt (by positivity)).trans ?_
    split_ifs with hlr
    · have hS_sub : S ⊆ Finset.Icc (max r n) M ×ˢ Finset.Icc (m + r) M := fun ⟨k, j⟩ hkj ↦ by
        have hmem := Finset.mem_filter.mp hkj
        simp only [tailSet1, Finset.mem_product, Finset.mem_Icc, max_le_iff] at hmem ⊢
        exact ⟨⟨⟨hmem.1.1.1.1, by omega⟩, hmem.1.1.2⟩, hmem.2.2, hmem.1.2.2⟩
      have hsq := inner_sum_rect_le (a := max r n) (l := l) (m := m) hr (le_max_left r n)
        (Nat.le_add_left r m) hs hμ hc hS_sub hnpos (by positivity)
        (Nat.cast_le.mpr (le_max_right r n)) hym
      refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
      calc ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (16 * tf * (n : ℝ) ^ (-β - 1) * ((m : ℝ) + 1 / 2) ^ (-β - 1))
          = 16 * tf * (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-β - 1)) *
              (((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)) := by ring
        _ = _ := by rw [mul_rpow_neg_sub_one (by positivity)]
    · have hS_sub : S ⊆ Finset.Icc (l + r) M ×ˢ Finset.Icc (m + r) M := fun ⟨k, j⟩ hkj ↦ by
        have hmem := Finset.mem_filter.mp hkj
        simp only [tailSet1, Finset.mem_product, Finset.mem_Icc] at hmem ⊢
        exact ⟨⟨hmem.2.1, hmem.1.1.2⟩, hmem.2.2, hmem.1.2.2⟩
      have hxl : (l : ℝ) + 1 / 2 ≤ ((l + r : ℕ) : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith
      have hsq := inner_sum_rect_le (l := l) (m := m) hr (Nat.le_add_left r l)
        (Nat.le_add_left r m) hs hμ hc hS_sub (by positivity) (by positivity) hxl hym
      refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
      calc ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (16 * tf * ((l : ℝ) + 1 / 2) ^ (-β - 1) * ((m : ℝ) + 1 / 2) ^ (-β - 1))
          = 16 * tf * (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-β - 1)) *
              (((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-β - 1)) := by ring
        _ = _ := by rw [mul_rpow_neg_sub_one (by positivity), mul_rpow_neg_sub_one (by positivity)]
  have hm_sum : ∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1 / 2) ^ (-β) ≤
      (2 : ℝ) ^ β + β / (β - 1) :=
    ((summable_add_half_rpow_neg hβ).sum_le_tsum (Finset.range (M + 1)) fun _ _ ↦
      by positivity).trans (tsum_add_half_rpow_neg_le hβ)
  have hl_sum : ∑ l ∈ Finset.range (M + 1),
      (if l + r ≤ n + 1 then ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)
       else ((l : ℝ) + 1 / 2) ^ (-β)) ≤
      (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun l ↦ l + r ≤ n + 1)]
    have h1 : ∑ l ∈ (Finset.range (M + 1)).filter (fun l ↦ l + r ≤ n + 1),
        (if l + r ≤ n + 1 then ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)
         else ((l : ℝ) + 1 / 2) ^ (-β)) ≤ 2 * (n : ℝ) ^ (1 - β) := by
      rw [Finset.sum_congr rfl fun l hl ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_filter.mp hl).2 hnot, ← Finset.sum_mul]
      have hsub_n : (Finset.range (M + 1)).filter (fun l ↦ l + r ≤ n + 1) ⊆
          Finset.range (n + 1) := fun l hl ↦
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hl).2; omega)
      have hsq_n : ∑ l ∈ Finset.range (n + 1), ((l : ℝ) + 1 / 2) ≤ 2 * (n : ℝ) ^ 2 := by
        rw [sum_range_add_half]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          push_cast; have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
        linarith [pow_le_pow_left₀ (by positivity) hn1 2]
      refine (mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun _ _ _ ↦ by positivity).trans hsq_n)
        (by positivity)).trans_eq ?_
      calc 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (-β - 1)
          = 2 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-β - 1)) := by rw [Real.rpow_two]; ring
        _ = 2 * (n : ℝ) ^ (1 - β) := by rw [← Real.rpow_add hnpos]; congr 2; ring
    have h2 : ∑ l ∈ (Finset.range (M + 1)).filter (fun l ↦ ¬ l + r ≤ n + 1),
        (if l + r ≤ n + 1 then ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)
         else ((l : ℝ) + 1 / 2) ^ (-β)) ≤
        (2 * (r : ℝ)) ^ β * (β / (β - 1)) * (n : ℝ) ^ (1 - β) := by
      rw [Finset.filter_congr (fun _ _ ↦ not_le : ∀ l ∈ Finset.range (M + 1), _),
        Finset.sum_congr rfl fun l hl ↦
          ite_eq_right_iff.mpr fun hle ↦ absurd (Finset.mem_filter.mp hl).2 (not_lt.mpr hle)]
      exact sum_rpow_of_lt_add_r hr hn hβ
    linarith
  calc weightedTailNormSq r (M + 1) (tailSet1 r n M) c
      ≤ ∑ l ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
          16 * tf * ((m : ℝ) + 1 / 2) ^ (-β) *
            (if l + r ≤ n + 1 then ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)
             else ((l : ℝ) + 1 / 2) ^ (-β)) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ hbound_lm l m
    _ = 16 * tf * (∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 1 / 2) ^ (-β)) *
          (∑ l ∈ Finset.range (M + 1),
            (if l + r ≤ n + 1 then ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-β - 1)
             else ((l : ℝ) + 1 / 2) ^ (-β))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 16 * tf * ((2 : ℝ) ^ β + β / (β - 1)) *
          ((2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm_sum (by positivity)) hl_sum
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (by positivity)
    _ = _ := by ring

private lemma tailSet2_double_sum_le {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {c : ℕ × ℕ → ℝ}
    (hc : IsSmoothnessBallSeq s μ c) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
    let tf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
    weightedTailNormSq r (M + 1) (tailSet2 r n M) c ≤
      16 * tf * ((2 : ℝ) ^ β + β / (β - 1)) *
        (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β) := by
  let c' : ℕ × ℕ → ℝ := fun kj ↦ c (kj.2, kj.1)
  have hswap_inner : ∀ l m : ℕ,
      ∑ kj ∈ tailSet2 r n M, |c kj| * kernelWeight2D r l m kj.1 kj.2 ≤
        ∑ kj ∈ tailSet1 r n M, |c' kj| * kernelWeight2D r m l kj.1 kj.2 := by
    intro l m
    have hsub : tailSet2 r n M ⊆ (tailSet1 r n M).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
      intro ⟨k, j⟩ hkj
      simp only [tailSet2, tailSet1, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, Finset.mem_product, Finset.mem_Icc,
        max_le_iff] at hkj ⊢
      exact ⟨j, k, ⟨⟨⟨hkj.2.1.1, hkj.2.1.2⟩, hkj.2.2⟩, hkj.1.1, by omega⟩, rfl, rfl⟩
    calc ∑ kj ∈ tailSet2 r n M, |c kj| * kernelWeight2D r l m kj.1 kj.2
        ≤ ∑ kj ∈ (tailSet1 r n M).map (Equiv.prodComm ℕ ℕ).toEmbedding,
            |c kj| * kernelWeight2D r l m kj.1 kj.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (abs_nonneg _) (kernelWeight2D_nonneg _ _ _ _ _)
      _ = ∑ kj ∈ tailSet1 r n M, |c' kj| * kernelWeight2D r m l kj.1 kj.2 := by
          rw [Finset.sum_map]; refine Finset.sum_congr rfl fun ⟨k, j⟩ _ ↦ ?_
          simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap_prod_mk, c',
            kernelWeight2D, chainFactor2D_def]; ring
  have hrew : weightedTailNormSq r (M + 1) (tailSet2 r n M) c ≤
      weightedTailNormSq r (M + 1) (tailSet1 r n M) c' := by
    dsimp [weightedTailNormSq]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (kernelWeight2D_nonneg _ _ _ _ _)) (hswap_inner l m) 2
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  exact hrew.trans (tailSet1_double_sum_le hr hn hs hμ (isSmoothnessBallSeq_swap hc))

private lemma box_subset_norm_sq_le {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ boxDomain r M \ boxDomain r n) :
    ‖∑ kj ∈ S, fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2‖ ^ 2 ≤
      boxTruncationErrConstL2 r s μ ^ 2 *
        ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 := by
  obtain ⟨_, hβ, h1β, _, _⟩ := smoothness_param_facts hs hμ
  obtain ⟨htf_pos, _⟩ := tail_log_factors_nonneg hs hμ
  let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
  let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
  let tf : ℝ :=
    if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
  have htf_nn : 0 ≤ tf := htf_pos.le
  have hdiv : 0 ≤ β / (β - 1) := div_nonneg (by linarith) (by linarith)
  have hbase := norm_sq_sum_tensorLegendreDerivL2 hr S (coeffSeq f) (M + 1) fun kj hkj ↦ by
    have hb := mem_boxDomain_iff.mp ((hS.trans Finset.sdiff_subset) hkj); omega
  have hmono :
      ∑ l ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ S, coeffSeq f kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
      weightedTailNormSq r (M + 1) (tailSet1 r n M ∪ tailSet2 r n M) (coeffSeq f) := by
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (filter_kernelWeight_sum_sq_le r l m S (coeffSeq f)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (kernelWeight2D_nonneg _ _ _ _ _)) ?_ 2)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (boxDomain_sdiff_boxDomain_eq r n M ▸ hS))
      fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (kernelWeight2D_nonneg _ _ _ _ _)
  have hsplit12 :
      weightedTailNormSq r (M + 1) (tailSet1 r n M ∪ tailSet2 r n M) (coeffSeq f) ≤
      4 * (16 * tf * ((2 : ℝ) ^ β + β / (β - 1)) *
        (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β)) := by
    have hpt : ∀ l m : ℕ,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ tailSet1 r n M ∪ tailSet2 r n M,
            |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
        2 * (((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ tailSet1 r n M, |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2) +
        2 * (((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ tailSet2 r n M, |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2) := by
      intro l m; rw [Finset.sum_union (disjoint_tailSet1_tailSet2 r n M)]
      have h2sq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      have hmul := mul_le_mul_of_nonneg_left
        (h2sq (∑ kj ∈ tailSet1 r n M, |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2)
          (∑ kj ∈ tailSet2 r n M, |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1 / 2)
          (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2))
      linarith
    have hsum_le : weightedTailNormSq r (M + 1) (tailSet1 r n M ∪ tailSet2 r n M) (coeffSeq f) ≤
        2 * weightedTailNormSq r (M + 1) (tailSet1 r n M) (coeffSeq f) +
        2 * weightedTailNormSq r (M + 1) (tailSet2 r n M) (coeffSeq f) := by
      dsimp [weightedTailNormSq]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ hpt l m
    have ht1 : weightedTailNormSq r (M + 1) (tailSet1 r n M) (coeffSeq f) ≤
        16 * tf * ((2 : ℝ) ^ β + β / (β - 1)) *
          (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β) :=
      tailSet1_double_sum_le (M := M) hr hn hs hμ ⟨hf.1, hf.2⟩
    have ht2 : weightedTailNormSq r (M + 1) (tailSet2 r n M) (coeffSeq f) ≤
        16 * tf * ((2 : ℝ) ^ β + β / (β - 1)) *
          (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) * (n : ℝ) ^ (1 - β) :=
      tailSet2_double_sum_le (M := M) hr hn hs hμ ⟨hf.1, hf.2⟩
    linarith
  have hconst_sq : boxTruncationErrConstL2 r s μ ^ 2 =
      (4 : ℝ) ^ (2 * r) * 64 * tf *
        ((2 : ℝ) ^ β + β / (β - 1)) * (2 + (2 * (r : ℝ)) ^ β * (β / (β - 1))) := by
    rw [boxTruncationErrConstL2, Real.sq_sqrt (by positivity)]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_sq : ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 = (n : ℝ) ^ (1 - β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le, h1β]; congr 1; push_cast; ring
  have hcomb := hbase.trans_le
    (mul_le_mul_of_nonneg_left (hmono.trans hsplit12) (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * r)))
  rw [hconst_sq, hn_sq]; refine hcomb.trans_eq ?_; ring

/-! ### 4. Tail Set $T_3$ Estimate and $L_2(Q)$ Convergence Theorems -/

private lemma inner_sum_t31_le {r n l m : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
    let lf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (2 - 2 / s)
    (∑ kj ∈ (tailSet3 r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
        |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
      16 * lf * 9 * (n : ℝ) ^ (-β - 1) * Real.log (n : ℝ) ^ (2 - 2 / s) := by
  intro α β lf
  obtain ⟨_, _, _, hs1_facts, hsgt_facts⟩ := smoothness_param_facts hs hμ
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_half hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let S := (tailSet3 r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)
  have hS_rj : ∀ kj ∈ S, r ≤ kj.1 ∧ r ≤ kj.2 := fun kj hkj ↦ by
    have := Finset.mem_filter.mp hkj
    simp only [tailSet3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at this
    exact ⟨this.1.1.1.1, this.1.1.2.1⟩
  rcases eq_or_ne s 1 with rfl | hsne1
  · obtain ⟨hα1, _⟩ := hs1_facts rfl
    change 1 < α at hα1
    rw [show lf = 1 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    have hB : ∀ kj ∈ S, (kj.1 : ℝ) ^ (-α) * (kj.2 : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-α) := by
      intro kj hkj; have hmem := Finset.mem_filter.mp hkj
      simp only [tailSet3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
      have hprod : (n : ℝ) ≤ (kj.1 : ℝ) * (kj.2 : ℝ) := by
        have : n ≤ kj.1 * kj.2 := by nlinarith
        exact_mod_cast this
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact rpow_le_rpow_of_le_of_nonpos hnpos hprod (by linarith)
    refine (inner_sum_ball_le_of_one (l := l) (m := m) hr ⟨hf.1, hf.2⟩ hS_rj
      (by positivity) hB).trans ?_
    have hn_sq : ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (-β - 1) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le]; congr 1; push_cast
      dsimp [α, β] at *; linarith
    have hlog0 : Real.log (n : ℝ) ^ (2 - 2 / (1 : ℝ)) = 1 := by norm_num
    rw [hn_sq, hlog0, mul_one]
    have h9 : 16 * (n : ℝ) ^ (-β - 1) ≤ 16 * 9 * (n : ℝ) ^ (-β - 1) := by
      nlinarith [Real.rpow_nonneg hnpos.le (-β - 1)]
    exact h9
  · have hsgt : 1 < s := lt_of_le_of_ne hs (Ne.symm hsne1)
    obtain ⟨hqα, hexp_q⟩ := hsgt_facts hsgt
    let q : ℝ := s / (s - 1)
    have hqα' : 1 < q * α := hqα
    have h2q : 2 - 2 / s = 2 / q := by
      dsimp [q]; field_simp [(zero_lt_one.trans hsgt).ne', (by linarith : s - 1 ≠ 0)]
    rw [show lf = (q * α / (q * α - 1)) ^ (2 / q) by
      dsimp [lf]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsne1, h2q], h2q]
    have hsq0 := inner_sum_ball_le_of_gt (l := l) (m := m) hr hsgt ⟨hf.1, hf.2⟩ hS_rj
    have hS_sub : S ⊆ (Finset.Icc (l + r) n ×ˢ Finset.Icc 1 n).filter
        (fun kj ↦ r * n ≤ kj.1 * kj.2) := by
      intro ⟨k, j⟩ hkj; have hmem := Finset.mem_filter.mp hkj
      simp only [tailSet3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem ⊢
      exact ⟨⟨⟨hmem.2.1, hmem.1.1.1.2⟩, by omega, hmem.1.1.2.2⟩, hmem.1.2⟩
    have hkj_sum : ∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α) ≤
        (3 * (q * α / (q * α - 1))) * ((r : ℝ) * (n : ℝ)) ^ (1 - q * α) * Real.log (n : ℝ) := by
      calc ∑ kj ∈ S, (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α)
          ≤ ∑ kj ∈ (Finset.Icc (l + r) n ×ˢ Finset.Icc 1 n).filter (fun kj ↦ r * n ≤ kj.1 * kj.2),
              (kj.1 : ℝ) ^ (-q * α) * (kj.2 : ℝ) ^ (-q * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
        _ = ∑ k ∈ Finset.Icc (l + r) n, (k : ℝ) ^ (-q * α) *
              ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ r * n ≤ k * j), (j : ℝ) ^ (-q * α) := by
            rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        _ ≤ ∑ k ∈ Finset.Icc (l + r) n,
              (q * α / (q * α - 1)) * ((r : ℝ) * (n : ℝ)) ^ (1 - q * α) * (1 / (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_bounds := Finset.mem_Icc.mp hk
            have hk1 : 1 ≤ k := by omega
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            let Jk : ℕ := max 1 ((r * n + k - 1) / k)
            have hj_sum : ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ r * n ≤ k * j),
                (j : ℝ) ^ (-q * α) ≤ (q * α / (q * α - 1)) * (Jk : ℝ) ^ (1 - q * α) := by
              have hsub_jk : (Finset.Icc 1 n).filter (fun j ↦ r * n ≤ k * j) ⊆
                  Finset.Icc Jk n := fun j hj ↦ by
                have hmem := Finset.mem_filter.mp hj
                have hj_ic := Finset.mem_Icc.mp hmem.1
                have hsub1 : r * n + k - 1 + 1 = r * n + k := Nat.sub_add_cancel (by omega)
                have hlt_mul : r * n + k - 1 < (j + 1) * k := by nlinarith
                have hdiv : (r * n + k - 1) / k ≤ j :=
                  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk1).mpr hlt_mul)
                exact Finset.mem_Icc.mpr ⟨max_le hj_ic.1 hdiv, hj_ic.2⟩
              simpa only [neg_mul] using
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_jk fun _ _ _ ↦ by positivity).trans
                  (sum_Icc_rpow_neg_le hqα' (le_max_left 1 _))
            have hJk_lower : ((r : ℝ) * (n : ℝ)) / (k : ℝ) ≤ (Jk : ℝ) := by
              rw [div_le_iff₀ hk_pos]
              have hnat : r * n ≤ Jk * k := by
                have hlt := Nat.lt_mul_div_succ (r * n + k - 1) hk1
                have hdiv_le : (r * n + k - 1) / k ≤ Jk := le_max_right 1 _
                have h1 : r * n + k - 1 < Jk * k + k := by nlinarith
                omega
              exact_mod_cast hnat
            have hJk_pow : (Jk : ℝ) ^ (1 - q * α) ≤
                ((r : ℝ) * (n : ℝ)) ^ (1 - q * α) * (k : ℝ) ^ (q * α - 1) := by
              refine (rpow_le_rpow_of_le_of_nonpos
                (by positivity : (0 : ℝ) < ((r : ℝ) * (n : ℝ)) / (k : ℝ))
                hJk_lower (by linarith)).trans_eq ?_
              rw [Real.div_rpow (by positivity) hk_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hk_pos.le, neg_sub]
            calc (k : ℝ) ^ (-q * α) *
                    ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ r * n ≤ k * j), (j : ℝ) ^ (-q * α)
                ≤ (k : ℝ) ^ (-q * α) * ((q * α / (q * α - 1)) *
                    (((r : ℝ) * (n : ℝ)) ^ (1 - q * α) * (k : ℝ) ^ (q * α - 1))) :=
                  mul_le_mul_of_nonneg_left
                    (hj_sum.trans (mul_le_mul_of_nonneg_left hJk_pow
                      (div_nonneg (by linarith) (by linarith)))) (by positivity)
              _ = (q * α / (q * α - 1)) * ((r : ℝ) * (n : ℝ)) ^ (1 - q * α) *
                    ((k : ℝ) ^ (-q * α) * (k : ℝ) ^ (q * α - 1)) := by ring
              _ = _ := by
                  congr 1; rw [neg_mul]; exact rpow_neg_mul_rpow_sub_one (a := q * α) hk_pos
        _ = (q * α / (q * α - 1)) * ((r : ℝ) * (n : ℝ)) ^ (1 - q * α) *
              ∑ k ∈ Finset.Icc (l + r) n, (1 / (k : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (q * α / (q * α - 1)) * ((r : ℝ) * (n : ℝ)) ^ (1 - q * α) * (3 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sum_Icc_inv_le_three_mul_log (by omega : 1 ≤ l + r) le_rfl hn) (by positivity)
        _ = _ := by ring
    have hpow_2q := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hkj_sum
      (by positivity : 0 ≤ 2 / q)
    rw [Real.mul_rpow (by positivity) hlog_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hrpos.le, ← Real.rpow_mul hnpos.le] at hpow_2q
    have hr_le1 : (r : ℝ) ^ ((1 - q * α) * (2 / q)) ≤ 1 :=
      (rpow_le_rpow_of_le_of_nonpos zero_lt_one (Nat.one_le_cast.mpr hr)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))).trans_eq (Real.one_rpow _)
    have h2s_nn : 0 ≤ 2 / s := by positivity
    have h3_le9 : (3 : ℝ) ^ (2 / q) ≤ 9 := by
      have h2q_le2 : 2 / q ≤ 2 := by rw [← h2q]; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h2q_le2).trans_eq (by norm_num)
    have hexp_n : (1 - q * α) * (2 / q) = -β - 1 := by
      have : 2 * (1 - q * α) / q = -β - 1 := by dsimp [q, α, β] at *; linarith [hexp_q]
      linarith [show (1 - q * α) * (2 / q) = 2 * (1 - q * α) / q by ring]
    rw [hexp_n] at hpow_2q hr_le1
    have hstep_9 : (3 : ℝ) ^ (2 / q) * (q * α / (q * α - 1)) ^ (2 / q) *
        ((r : ℝ) ^ (-β - 1) * (n : ℝ) ^ (-β - 1)) * Real.log (n : ℝ) ^ (2 / q) ≤
        9 * (q * α / (q * α - 1)) ^ (2 / q) * (1 * (n : ℝ) ^ (-β - 1)) *
          Real.log (n : ℝ) ^ (2 / q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right h3_le9 (by positivity))
        (mul_le_mul_of_nonneg_right hr_le1 (by positivity))
        (by positivity) (by positivity)) (by positivity)
    refine hsq0.trans ((mul_le_mul_of_nonneg_left
      (hpow_2q.trans hstep_9) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring))

private lemma tailSet3_norm_sq_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ}
    (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
    let β : ℝ := 2 * μ - 4 * (r : ℝ) + 2 / s
    let tf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (4 - 4 / s)
    let lf : ℝ :=
      if s = 1 then 1 else (((s / (s - 1)) * α) / ((s / (s - 1)) * α - 1)) ^ (2 - 2 / s)
    ‖∑ kj ∈ tailSet3 r n,
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2‖ ^ 2 ≤
      (4 : ℝ) ^ (2 * r) *
        (16 * lf * 9 * ((7 / 2 : ℝ) * (r : ℝ) ^ 2) +
          16 * tf * 7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) *
            (β / (β - 1)) * (2 : ℝ) ^ (2 - 2 / s)) *
        ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 *
        (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 := by
  intro α β tf lf
  obtain ⟨_, hβ, h1β, _, _⟩ := smoothness_param_facts hs hμ
  obtain ⟨htf_pos, hlf_nn⟩ := tail_log_factors_nonneg hs hμ
  have htf_nn : 0 ≤ tf := htf_pos.le
  have hdiv_nn : 0 ≤ β / (β - 1) := div_nonneg (by linarith) (by linarith)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_half hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hbase := norm_sq_sum_tensorLegendreDerivL2 hr (tailSet3 r n) (coeffSeq f) n fun kj hkj ↦ by
    simp only [tailSet3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hkj; omega
  let inner3 (l m : ℕ) : ℝ :=
    ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
      (∑ kj ∈ (tailSet3 r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
        |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2
  have ht31_bound :
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n), inner3 l m ≤
      16 * lf * 9 * ((7 / 2 : ℝ) * (r : ℝ) ^ 2) *
        (n : ℝ) ^ (1 - β) * Real.log (n : ℝ) ^ (3 - 2 / s) := by
    calc ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n), inner3 l m
        ≤ ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
              ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
                (16 * lf * 9 * (n : ℝ) ^ (-β - 1) * Real.log (n : ℝ) ^ (2 - 2 / s)) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (inner_sum_t31_le hr hn hs hμ hf) (by positivity)
      _ = (∑ l ∈ Finset.range n, ((l : ℝ) + 1 / 2) *
            ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
              ((m : ℝ) + 1 / 2)) *
            (16 * lf * 9 * (n : ℝ) ^ (-β - 1) * Real.log (n : ℝ) ^ (2 - 2 / s)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ((7 / 2 : ℝ) * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
            (16 * lf * 9 * (n : ℝ) ^ (-β - 1) * Real.log (n : ℝ) ^ (2 - 2 / s)) :=
          mul_le_mul_of_nonneg_right (sum_hc_weights_le_sq_mul_log hr hn) (by positivity)
      _ = 16 * lf * 9 * ((7 / 2 : ℝ) * (r : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-β - 1)) *
            (Real.log (n : ℝ) * Real.log (n : ℝ) ^ (2 - 2 / s)) := by ring
      _ = _ := by
          have hn_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (-β - 1) = (n : ℝ) ^ (1 - β) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos]; congr 1; push_cast; ring
          rw [hn_eq, mul_rpow_self_add hlog_pos (by ring : 1 + (2 - 2 / s) = 3 - 2 / s)]
  have ht32_bound :
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) + 1 ≤ r * n), inner3 l m ≤
      16 * tf * 7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) *
        (β / (β - 1)) * (2 : ℝ) ^ (2 - 2 / s) *
        (n : ℝ) ^ (1 - β) * Real.log (n : ℝ) ^ (3 - 2 / s) := by
    simp_rw [show ∀ l : ℕ, (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) + 1 ≤ r * n) =
        (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)) from
      fun _ ↦ Finset.filter_congr fun _ _ ↦ by omega]
    have hpt : ∀ l m : ℕ,
        inner3 l m ≤ 16 * tf * ((l : ℝ) + 1 / 2) ^ (-β) * ((m : ℝ) + 1 / 2) ^ (-β) := by
      intro l m
      let S := (tailSet3 r n).filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)
      have hS_sub : S ⊆ Finset.Icc (l + r) n ×ˢ Finset.Icc (m + r) n := fun ⟨k, j⟩ hkj ↦ by
        have hmem := Finset.mem_filter.mp hkj
        simp only [tailSet3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem ⊢
        exact ⟨⟨hmem.2.1, hmem.1.1.1.2⟩, hmem.2.2, hmem.1.1.2.2⟩
      have hxl : (l : ℝ) + 1 / 2 ≤ ((l + r : ℕ) : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith
      have hym : (m : ℝ) + 1 / 2 ≤ ((m + r : ℕ) : ℝ) := by
        push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith
      have hsq := inner_sum_rect_le (l := l) (m := m) hr (Nat.le_add_left r l)
        (Nat.le_add_left r m) hs hμ ⟨hf.1, hf.2⟩ hS_sub (by positivity) (by positivity) hxl hym
      change (∑ kj ∈ S, |coeffSeq f kj| * kernelWeight2D r l m kj.1 kj.2) ^ 2 ≤
        16 * tf * ((l : ℝ) + 1 / 2) ^ (-β - 1) * ((m : ℝ) + 1 / 2) ^ (-β - 1) at hsq
      refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
      calc ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (16 * tf * ((l : ℝ) + 1 / 2) ^ (-β - 1) * ((m : ℝ) + 1 / 2) ^ (-β - 1))
          = 16 * tf * (((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-β - 1)) *
              (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-β - 1)) := by ring
        _ = _ := by rw [mul_rpow_neg_sub_one (by positivity), mul_rpow_neg_sub_one (by positivity)]
    have hlog_lift : Real.log (n : ℝ) ≤ (2 : ℝ) ^ (2 - 2 / s) * Real.log (n : ℝ) ^ (3 - 2 / s) := by
      have hexp_nn : 0 ≤ 2 - 2 / s := by
        have : 2 / s ≤ 2 := by rw [div_le_iff₀ (zero_lt_one.trans_le hs)]; linarith
        linarith
      calc Real.log (n : ℝ) = Real.log (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) ^ (2 - 2 / s) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith) hexp_nn) hlog_pos.le
        _ = (2 : ℝ) ^ (2 - 2 / s) * (Real.log (n : ℝ) * Real.log (n : ℝ) ^ (2 - 2 / s)) := by
            rw [Real.mul_rpow zero_le_two hlog_pos.le]; ring
        _ = _ := by rw [mul_rpow_self_add hlog_pos (by ring : 1 + (2 - 2 / s) = 3 - 2 / s)]
    calc ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)), inner3 l m
        ≤ ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
              16 * tf * ((l : ℝ) + 1 / 2) ^ (-β) * ((m : ℝ) + 1 / 2) ^ (-β) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ hpt l m
      _ = 16 * tf * ∑ l ∈ Finset.range n,
              ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
                ((l : ℝ) + 1 / 2) ^ (-β) * ((m : ℝ) + 1 / 2) ^ (-β) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 16 * tf * (7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) * (β / (β - 1)) *
              (n : ℝ) ^ (1 - β) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_T32_rpow_le hr hn hβ) (by positivity)
      _ ≤ 16 * tf * (7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) * (β / (β - 1)) *
              (n : ℝ) ^ (1 - β) * ((2 : ℝ) ^ (2 - 2 / s) * Real.log (n : ℝ) ^ (3 - 2 / s))) := by
          gcongr
      _ = _ := by ring
  have hsplit_outer :
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range n,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ tailSet3 r n, coeffSeq f kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 ≤
      (16 * lf * 9 * ((7 / 2 : ℝ) * (r : ℝ) ^ 2) +
        16 * tf * 7 * (2 : ℝ) ^ β * (4 * (r : ℝ)) ^ (β - 1) *
          (β / (β - 1)) * (2 : ℝ) ^ (2 - 2 / s)) *
        (n : ℝ) ^ (1 - β) * Real.log (n : ℝ) ^ (3 - 2 / s) := by
    refine (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (filter_kernelWeight_sum_sq_le r l m _ _) (by positivity)).trans ?_
    rw [Finset.sum_congr rfl fun l _ ↦
      (Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n) (inner3 l)).symm, Finset.sum_add_distrib]
    linarith [ht31_bound, ht32_bound]
  have hn_sq : ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 = (n : ℝ) ^ (1 - β) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le, h1β]; congr 1; push_cast; ring
  have hlog_sq : (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 = Real.log (n : ℝ) ^ (3 - 2 / s) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring
  rw [hn_sq, hlog_sq]
  refine hbase.trans_le
    ((mul_le_mul_of_nonneg_left hsplit_outer
      (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * r))).trans_eq ?_); ring

private lemma fourierLegendreCoeff_eq_zero_of_smoothnessNorm_eq_zero {s μ : ℝ} (hs : 1 ≤ s)
    {f : L2Square} (hf : MemSmoothnessSpace s μ f) (h0 : smoothnessNorm s μ f = 0)
    (k j : ℕ) : fourierLegendreCoeff f k j = 0 := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsum0 : ∑' p : ℕ × ℕ,
      barNat (p.1 * p.2) ^ (s * μ) * |fourierLegendreCoeff f p.1 p.2| ^ s = 0 := by
    rw [← smoothnessNorm_rpow_s hs0 μ f, h0, Real.zero_rpow hs0.ne']
  have hnonneg : ∀ p : ℕ × ℕ,
      0 ≤ barNat (p.1 * p.2) ^ (s * μ) * |fourierLegendreCoeff f p.1 p.2| ^ s := fun p ↦
    mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (by positivity)
  have hterm0 : barNat (k * j) ^ (s * μ) * |fourierLegendreCoeff f k j| ^ s = 0 :=
    le_antisymm ((hf.le_tsum (k, j) fun p _ ↦ hnonneg p).trans_eq hsum0) (hnonneg (k, j))
  have habs0 : |fourierLegendreCoeff f k j| ^ s = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left (Real.rpow_pos_of_pos (barNat_pos _) _).ne'
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hs0.ne').mp habs0)

/-- Unconditional $L_2(Q)$ summability of the mixed derivative expansion
$\sum_{(k,j) \in \mathbb{N}^2} \langle f, \varphi_{k,j}\rangle\,\varphi_{k,j}^{(r,r)}$ for
every $f \in L^\mu_{s,2}(Q)$ with $r \ge 1$, $s \ge 1$, and $\mu > 2r + 1/2 - 1/s$. -/
theorem summable_mixedDerivL2_term {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f) :
    Summable fun kj : ℕ × ℕ ↦
      fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2 := by
  have hball_sum : ∀ (c : ℝ) {g : L2Square}, InSmoothnessUnitBall s μ g →
      Summable fun kj : ℕ × ℕ ↦
        (c * fourierLegendreCoeff g kj.1 kj.2) • tensorLegendreDerivL2 r kj.1 kj.2 := by
    intro c g hg
    rw [summable_iff_vanishing_norm]
    intro ε hε
    let γ : ℝ := μ - 2 * (r : ℝ) - 1 / 2 + 1 / s
    have hγ : 0 < γ := by dsimp [γ]; linarith
    have hC : 0 < boxTruncationErrConstL2 r s μ := boxTruncationErrConstL2_pos hr hs hμ
    have hc1 : 0 < |c| + 1 := by positivity
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (|c| + 1) * boxTruncationErrConstL2 r s μ * (n : ℝ) ^ (-γ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-γ)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (|c| + 1) * boxTruncationErrConstL2 r s μ)).mul h1
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    let n : ℕ := max 2 N₀
    refine ⟨boxDomain r n, fun t hdisj ↦ ?_⟩
    let t' := t.filter (fun kj ↦ r ≤ kj.1 ∧ r ≤ kj.2)
    have hsum_eq :
        ∑ kj ∈ t, (c * fourierLegendreCoeff g kj.1 kj.2) • tensorLegendreDerivL2 r kj.1 kj.2 =
        c • ∑ kj ∈ t', fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not t (fun kj ↦ r ≤ kj.1 ∧ r ≤ kj.2)]
      have hz : ∑ kj ∈ t.filter (fun kj ↦ ¬ (r ≤ kj.1 ∧ r ≤ kj.2)),
          (c * fourierLegendreCoeff g kj.1 kj.2) • tensorLegendreDerivL2 r kj.1 kj.2 = 0 := by
        refine Finset.sum_eq_zero fun kj hkj ↦ ?_
        rcases not_and_or.mp (Finset.mem_filter.mp hkj).2 with hk | hj
        · simp [tensorLegendreDerivL2_eq_zero_of_lt_left (Nat.lt_of_not_ge hk)]
        · simp [tensorLegendreDerivL2_eq_zero_of_lt_right kj.1 (Nat.lt_of_not_ge hj)]
      rw [hz, add_zero, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
    let M : ℕ := max n (t'.sup fun kj ↦ max kj.1 kj.2)
    have ht'_sub : t' ⊆ boxDomain r M \ boxDomain r n := by
      intro kj hkj; rw [Finset.mem_sdiff, mem_boxDomain_iff]
      have hfilt := Finset.mem_filter.mp hkj
      have hsup : max kj.1 kj.2 ≤ M :=
        (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hkj).trans (le_max_right _ _)
      exact ⟨⟨hfilt.2.1, (le_max_left _ _).trans hsup, hfilt.2.2, (le_max_right _ _).trans hsup⟩,
        Finset.disjoint_left.mp hdisj hfilt.1⟩
    have hnorm_sq := box_subset_norm_sq_le (M := M) hr (le_max_left 2 N₀) hs hμ hg ht'_sub
    have hnorm_le :
        ‖∑ kj ∈ t', fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2‖ ≤
        boxTruncationErrConstL2 r s μ * (n : ℝ) ^ (-γ) := by
      rw [show -μ + 2 * (r : ℝ) + 1 / 2 - 1 / s = -γ by dsimp [γ]; ring] at hnorm_sq
      have hsqrt := Real.sqrt_le_sqrt hnorm_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _) _,
        Real.sqrt_sq hC.le, Real.sqrt_sq (by positivity)] at hsqrt
      exact hsqrt
    rw [hsum_eq, norm_smul, Real.norm_eq_abs]
    have hmul_le : |c| * ‖∑ kj ∈ t',
        fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2‖ ≤
        (|c| + 1) * boxTruncationErrConstL2 r s μ * (n : ℝ) ^ (-γ) :=
      (mul_le_mul (by linarith) hnorm_le (norm_nonneg _) hc1.le).trans_eq (by ring)
    exact hmul_le.trans_lt (hN₀ n (le_max_right 2 N₀))
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases eq_or_lt_of_le (smoothnessNorm_nonneg s μ f) with h0 | hpos
  · have hzero : (fun kj : ℕ × ℕ ↦
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2) = fun _ ↦ 0 := by
      ext kj; simp [fourierLegendreCoeff_eq_zero_of_smoothnessNorm_eq_zero hs hf h0.symm]
    rw [hzero]; exact summable_zero
  · let Nf := smoothnessNorm s μ f
    obtain ⟨g, hg_eq, hg⟩ : ∃ g : L2Square, g = Nf⁻¹ • f ∧ InSmoothnessUnitBall s μ g := by
      refine ⟨Nf⁻¹ • f, rfl, memSmoothnessSpace_smul s μ Nf⁻¹ hf, ?_⟩
      rw [smoothnessNorm_smul hs0 μ Nf⁻¹ f, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hu_eq : (fun kj : ℕ × ℕ ↦
        fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2) =
        fun kj : ℕ × ℕ ↦
          (Nf * fourierLegendreCoeff g kj.1 kj.2) • tensorLegendreDerivL2 r kj.1 kj.2 := by
      ext kj; rw [hg_eq, fourierLegendreCoeff_smul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    rw [hu_eq]; exact hball_sum Nf hg

private lemma truncationMethodL2_eq_sum (r : ℕ) (Ω : Finset (ℕ × ℕ)) (fDelta : ℕ × ℕ → ℝ) :
    truncationMethodL2 r Ω fDelta = ∑ kj ∈ Ω, fDelta kj • tensorLegendreDerivL2 r kj.1 kj.2 := rfl

/-- Convergence of the box-remainder partial sums over $\square_M \setminus \Omega$ to
$f^{(r,r)} - \mathcal{D}_\Omega^{(r,r)} f$ in $L_2(Q)$ as $M \to \infty$, for any admissible
domain $\Omega \subset [r, \infty)^2$. -/
theorem tendsto_boxDomain_sdiff_truncationMethodL2 {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f) {Ω : Finset (ℕ × ℕ)} (hΩ : AdmissibleDomain r Ω) :
    Filter.Tendsto
      (fun M : ℕ ↦
        ∑ kj ∈ boxDomain r M \ Ω,
          fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2)
      Filter.atTop (nhds (mixedDerivL2 r f - truncationMethodL2 r Ω (coeffSeq f))) := by
  let P : ℕ × ℕ → Prop := fun p ↦ r ≤ p.1 ∧ r ≤ p.2
  let u : ℕ × ℕ → L2Square := fun kj ↦
    fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2
  have hsum_sub : Summable (fun x : Subtype P ↦ u x.1) :=
    (summable_mixedDerivL2_term hr hs hμ hf).subtype P
  have hhas : HasSum (fun x : Subtype P ↦ u x.1) (mixedDerivL2 r f) := by
    rw [mixedDerivL2_eq_tsum_subtype]; exact hsum_sub.hasSum
  let boxSub (M : ℕ) : Finset (Subtype P) := (boxDomain r M).subtype P
  have hbox_cofinal : Filter.Tendsto boxSub Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro F
    refine ⟨r + F.sup fun x : Subtype P ↦ max x.1.1 x.1.2, fun M hM x hx ↦ ?_⟩
    rw [Finset.mem_subtype, mem_boxDomain_iff]
    have hsup : max x.1.1 x.1.2 ≤ F.sup fun y : Subtype P ↦ max y.1.1 y.1.2 :=
      Finset.le_sup (f := fun y : Subtype P ↦ max y.1.1 y.1.2) hx
    exact ⟨x.2.1, (le_max_left _ _).trans (hsup.trans (by omega)),
      x.2.2, (le_max_right _ _).trans (hsup.trans (by omega))⟩
  have hbox_tendsto : Filter.Tendsto (fun M : ℕ ↦ ∑ kj ∈ boxDomain r M, u kj)
      Filter.atTop (nhds (mixedDerivL2 r f)) := by
    refine (hhas.comp hbox_cofinal).congr fun M ↦ ?_
    refine Finset.sum_bij (fun (x : Subtype P) _ ↦ x.1)
      (fun _ hx ↦ Finset.mem_subtype.mp hx) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun kj hkj ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hk1, _, hj1, _⟩ := mem_boxDomain_iff.mp hkj
    exact ⟨⟨kj, hk1, hj1⟩, Finset.mem_subtype.mpr hkj, rfl⟩
  have hev : ∀ᶠ M in Filter.atTop,
      (∑ kj ∈ boxDomain r M, u kj) - truncationMethodL2 r Ω (coeffSeq f) =
      ∑ kj ∈ boxDomain r M \ Ω, u kj := by
    refine Filter.eventually_atTop.mpr ⟨r + Ω.sup fun kj ↦ max kj.1 kj.2, fun M hM ↦ ?_⟩
    have hsub : Ω ⊆ boxDomain r M := by
      intro kj hkj; rw [mem_boxDomain_iff]
      have hsup : max kj.1 kj.2 ≤ Ω.sup fun p ↦ max p.1 p.2 :=
        Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hkj
      exact ⟨(hΩ kj hkj).1, (le_max_left _ _).trans (hsup.trans (by omega)),
        (hΩ kj hkj).2, (le_max_right _ _).trans (hsup.trans (by omega))⟩
    rw [← Finset.sum_sdiff hsub]; simp only [truncationMethodL2_eq_sum, coeffSeq_apply, u]; abel
  exact (hbox_tendsto.sub tendsto_const_nhds).congr' hev

private lemma scale_truncation_error_L2 {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square} (hf : MemSmoothnessSpace s μ f)
    (Ω : Finset (ℕ × ℕ)) {B : ℝ}
    (hunit : ∀ {g : L2Square}, InSmoothnessUnitBall s μ g →
      ‖mixedDerivL2 r g - truncationMethodL2 r Ω (coeffSeq g)‖ ≤ B) :
    ‖mixedDerivL2 r f - truncationMethodL2 r Ω (coeffSeq f)‖ ≤ smoothnessNorm s μ f * B := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases eq_or_lt_of_le (smoothnessNorm_nonneg s μ f) with h0 | hpos
  · rw [← h0, zero_mul]
    have hcoeff0 := fourierLegendreCoeff_eq_zero_of_smoothnessNorm_eq_zero hs hf h0.symm
    have hmd0 : mixedDerivL2 r f = 0 := by rw [mixedDerivL2_def]; simp [hcoeff0]
    have htr0 : truncationMethodL2 r Ω (coeffSeq f) = 0 := by
      rw [truncationMethodL2_eq_sum]; simp [hcoeff0]
    rw [hmd0, htr0, sub_zero, norm_zero]
  · let Nf := smoothnessNorm s μ f
    obtain ⟨g, hg_eq, hg⟩ : ∃ g : L2Square, g = Nf⁻¹ • f ∧ InSmoothnessUnitBall s μ g := by
      refine ⟨Nf⁻¹ • f, rfl, memSmoothnessSpace_smul s μ Nf⁻¹ hf, ?_⟩
      rw [smoothnessNorm_smul hs0 μ Nf⁻¹ f, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hsum_g := summable_mixedDerivL2_term hr hs hμ hg.1
    have hlin : mixedDerivL2 r f - truncationMethodL2 r Ω (coeffSeq f) =
        Nf • (mixedDerivL2 r g - truncationMethodL2 r Ω (coeffSeq g)) := by
      have hf_eq : f = Nf • g := by rw [hg_eq, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hmd_eq : mixedDerivL2 r f = Nf • mixedDerivL2 r g := by
        rw [hf_eq, mixedDerivL2_def, mixedDerivL2_def, ← hsum_g.tsum_const_smul]
        exact tsum_congr fun kj ↦ by rw [fourierLegendreCoeff_smul, smul_smul]
      have htr_eq : truncationMethodL2 r Ω (coeffSeq f) =
          Nf • truncationMethodL2 r Ω (coeffSeq g) := by
        rw [hf_eq, truncationMethodL2_eq_sum, truncationMethodL2_eq_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun kj _ ↦ ?_
        rw [coeffSeq_apply, coeffSeq_apply, fourierLegendreCoeff_smul, smul_smul]
      rw [hmd_eq, htr_eq, smul_sub]
    rw [hlin, norm_smul, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (hunit hg) hpos.le

/-- **Remark 2.5: $L_2(Q)$ Error Bound for Square-Box Truncation**.
For $r \ge 1$, $n \ge 2$, $1 \le s < \infty$, $\mu > 2r + 1/2 - 1/s$, and $f \in L^\mu_{s,2}(Q)$,
$$\|f^{(r,r)} - \mathcal{D}_{\square_n}^{(r,r)} f\|_{L_2} \le
  C_{\Box}(r, s, \mu)\,\|f\|_{s,\mu}\,n^{-\mu + 2r + 1/2 - 1/s}.$$ -/
theorem box_truncation_error_L2 {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square} (hf : MemSmoothnessSpace s μ f) :
    ‖mixedDerivL2 r f - truncationMethodL2 r (boxDomain r n) (coeffSeq f)‖ ≤
      boxTruncationErrConstL2 r s μ * smoothnessNorm s μ f *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s) := by
  have hC := boxTruncationErrConstL2_pos hr hs hμ
  refine (scale_truncation_error_L2 (B := boxTruncationErrConstL2 r s μ *
    (n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) hr hs hμ hf (boxDomain r n)
    fun {g} hg ↦ ?_).trans_eq (by ring)
  have htend := (tendsto_boxDomain_sdiff_truncationMethodL2 hr hs hμ hg.1
    (admissibleDomain_boxDomain r n)).norm
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, fun M _ ↦ ?_⟩)
  have hsqrt := Real.sqrt_le_sqrt
    (box_subset_norm_sq_le (M := M) hr hn hs hμ hg (Finset.Subset.refl _))
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _) _,
    Real.sqrt_sq hC.le, Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- **Lemma 2.1: $L_2(Q)$ Error Bound for Hyperbolic-Cross
Truncation**.
For $r \ge 1$, $n \ge 2$, $1 \le s < \infty$, $\mu > 2r + 1/2 - 1/s$, and $f \in L^\mu_{s,2}(Q)$,
$$\|f^{(r,r)} - \mathcal{D}_n^{(r,r)} f\|_{L_2} \le
  C_{\mathrm{HC}}(r, s, \mu)\,\|f\|_{s,\mu}\,n^{-\mu + 2r + 1/2 - 1/s}\ln^{3/2 - 1/s} n.$$ -/
theorem hc_truncation_error_L2 {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) + 1 / 2 - 1 / s < μ) {f : L2Square} (hf : MemSmoothnessSpace s μ f) :
    ‖mixedDerivL2 r f - hcTruncationL2 r n (coeffSeq f)‖ ≤
      hcTruncationErrConstL2 r s μ * smoothnessNorm s μ f *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s) *
        Real.log (n : ℝ) ^ (3 / 2 - 1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hC := hcTruncationErrConstL2_pos hr hs hμ
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := log_ge_half hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  rw [hcTruncationL2_def]
  refine (scale_truncation_error_L2 (B := hcTruncationErrConstL2 r s μ *
    (n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s) * Real.log (n : ℝ) ^ (3 / 2 - 1 / s))
    hr hs hμ hf (hyperbolicCross r n) fun {g} hg ↦ ?_).trans_eq (by ring)
  have htend := (tendsto_boxDomain_sdiff_truncationMethodL2 hr hs hμ hg.1
    (admissibleDomain_hyperbolicCross r n)).norm
  refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, fun M hM ↦ ?_⟩)
  rw [boxDomain_sdiff_hyperbolicCross_eq hM,
    Finset.sum_union (disjoint_tailSet12_tailSet3 r n M),
    ← boxDomain_sdiff_boxDomain_eq r n M]
  let u1 := ∑ kj ∈ boxDomain r M \ boxDomain r n,
    fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2
  let u3 := ∑ kj ∈ tailSet3 r n,
    fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivL2 r kj.1 kj.2
  have hnorm12_sq : ‖u1‖ ^ 2 ≤ boxTruncationErrConstL2 r s μ ^ 2 *
      ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 :=
    box_subset_norm_sq_le (M := M) hr hn hs hμ hg (Finset.Subset.refl _)
  have hnorm3_sq := tailSet3_norm_sq_le hr hn hs hμ hg
  dsimp only at hnorm3_sq
  have htri : ‖u1 + u3‖ ^ 2 ≤ 2 * ‖u1‖ ^ 2 + 2 * ‖u3‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u1 u3) 2
    nlinarith [sq_nonneg (‖u1‖ - ‖u3‖)]
  have hlog_pow_ge : 1 ≤ 8 * (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 := by
    have hexp_nn : 0 ≤ 3 - 2 / s := by
      have : 2 / s ≤ 2 := by rw [div_le_iff₀ hs0]; linarith
      linarith
    have h2s_nn : 0 ≤ 2 / s := by positivity
    have hexp_le : 3 - 2 / s ≤ 3 := by linarith
    have hlog_sq : (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 = Real.log (n : ℝ) ^ (3 - 2 / s) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring
    have h2mul := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 2 * Real.log (n : ℝ)) hexp_nn
    rw [Real.mul_rpow zero_le_two hlog_pos.le] at h2mul
    have h2_le8 : (2 : ℝ) ^ (3 - 2 / s) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans_eq (by norm_num)
    rw [hlog_sq]; nlinarith [Real.rpow_nonneg hlog_pos.le (3 - 2 / s)]
  have h12_with_log :
      2 * (boxTruncationErrConstL2 r s μ ^ 2 *
        ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2) ≤
      16 * boxTruncationErrConstL2 r s μ ^ 2 *
        ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 *
        (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 := by
    calc 2 * (boxTruncationErrConstL2 r s μ ^ 2 *
            ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2)
        = 2 * (boxTruncationErrConstL2 r s μ ^ 2 *
            ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2) * 1 := (mul_one _).symm
      _ ≤ 2 * (boxTruncationErrConstL2 r s μ ^ 2 *
            ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2) *
            (8 * (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_pow_ge (by positivity)
      _ = _ := by ring
  obtain ⟨_, hβ, _, _, _⟩ := smoothness_param_facts hs hμ
  obtain ⟨htf_pos, hlf_nn⟩ := tail_log_factors_nonneg hs hμ
  have htf_nn := htf_pos.le
  have hdiv_nn : 0 ≤ (2 * μ - 4 * (r : ℝ) + 2 / s) / (2 * μ - 4 * (r : ℝ) + 2 / s - 1) :=
    div_nonneg (by linarith) (by linarith)
  let C3 : ℝ :=
    2 * (4 : ℝ) ^ (2 * r) *
      (16 * (if s = 1 then 1
          else (((s / (s - 1)) * (μ - 2 * (r : ℝ) + 3 / 2)) /
            ((s / (s - 1)) * (μ - 2 * (r : ℝ) + 3 / 2) - 1)) ^ (2 - 2 / s)) *
        9 * ((7 / 2 : ℝ) * (r : ℝ) ^ 2) +
      16 * (if s = 1 then 1
          else (((s / (s - 1)) * (μ - 2 * (r : ℝ) + 3 / 2)) /
            ((s / (s - 1)) * (μ - 2 * (r : ℝ) + 3 / 2) - 1)) ^ (4 - 4 / s)) *
        7 * (2 : ℝ) ^ (2 * μ - 4 * (r : ℝ) + 2 / s) *
        (4 * (r : ℝ)) ^ ((2 * μ - 4 * (r : ℝ) + 2 / s) - 1) *
        ((2 * μ - 4 * (r : ℝ) + 2 / s) / ((2 * μ - 4 * (r : ℝ) + 2 / s) - 1)) *
        (2 : ℝ) ^ (2 - 2 / s))
  have hhc_sq : hcTruncationErrConstL2 r s μ ^ 2 = 16 * boxTruncationErrConstL2 r s μ ^ 2 + C3 := by
    rw [hcTruncationErrConstL2, Real.sq_sqrt (by positivity)]
  have htot_sq : ‖u1 + u3‖ ^ 2 ≤
      (hcTruncationErrConstL2 r s μ *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s) *
        Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 := by
    have h2 : 2 * ‖u1‖ ^ 2 + 2 * ‖u3‖ ^ 2 ≤
        (16 * boxTruncationErrConstL2 r s μ ^ 2 + C3) *
          ((n : ℝ) ^ (-μ + 2 * (r : ℝ) + 1 / 2 - 1 / s)) ^ 2 *
          (Real.log (n : ℝ) ^ (3 / 2 - 1 / s)) ^ 2 := by
      have h12' := (mul_le_mul_of_nonneg_left hnorm12_sq zero_le_two).trans h12_with_log
      have h3' := mul_le_mul_of_nonneg_left hnorm3_sq zero_le_two
      exact (add_le_add h12' h3').trans_eq (by dsimp [C3]; ring)
    refine htri.trans (h2.trans_eq ?_); rw [← hhc_sq]; ring
  have hsqrt := Real.sqrt_le_sqrt htot_sq
  rw [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (mul_nonneg hC.le (by positivity)) (by positivity))] at hsqrt
  exact hsqrt

end Papers.arxiv_2407_03327
