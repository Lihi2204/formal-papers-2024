module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kyla Pohl and Ben Young,
"Jack combinatorics of the equivariant edge measure", arXiv:2410.03912 (v1),
https://arxiv.org/abs/2410.03912v1. Original paper copyright (c) 2024 Kyla Pohl and Ben Young,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2410_03912/README.md.
-/

public import Papers.arxiv_2410_03912.Preliminaries

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Single-Box Corner Ratio for the Equivariant Edge Measure

This module formalizes the single-box corner-removal ratio formula in Section 3.2 of Kyla Pohl
and Ben Young, *Jack combinatorics of the equivariant edge measure* (`arXiv:2410.03912v1`,
`maincopy.tex`):

1. **Equivariant edge corner-product ratio (`edgeRatioFactorWith`, `edgeRatioFactor`)**:
   expansion of the character difference $F(\lambda) - F(\mu)$ as six signed sums of Laurent
   monomials plus $r^{-1} + s^{-1}$, evaluation of $\mathrm{swap}(F(\lambda) - F(\mu))$ as an
   unsplit corner product, and factorization of $w_{\mathrm{MNOP}}(\lambda) /
   w_{\mathrm{MNOP}}(\mu)$ as $\prod_{k=1}^m B(k)$.
2. **Comparison with the printed $k = \ell$ factor (`printedEdgeRatioFactorWith`,
   `printedEdgeRatioFactor`)**:
   explicit evaluation on $\lambda = (2, 1)$ and $\mu = (2)$ certifying that the true ratio is
   $-3/20$ at $(u, v) = (2, 1)$, whereas substituting $\rho_{m+1} = 0$ and $\gamma_0 = 0$ in
   place of $\rho_{m+1} = \gamma_0 = -1$ in the displayed $k = \ell$ formula yields $1/2$ (with
   all denominators nonzero), and similarly differs in `EdgeParamField`.

## Main declarations

- `edgeRatioFactorWith`, `edgeRatioFactor`, `edgeRatioFactorWith_of_lt`,
  `edgeRatioFactorWith_of_gt`, `edgeRatioFactorWith_of_eq`, `edgeRatioFactor_of_lt`,
  `edgeRatioFactor_of_gt`, `edgeRatioFactor_of_eq`, `edgeRatioFactorWith_ne_zero`,
  `edgeRatioFactor_ne_zero`, `edgeCharacterLaurent_sub_eq_sum`,
  `edgeCharacterLaurent_sub_ne_printed_sum_one_two`,
  `laurentSwapWith_edgeCharacterLaurent_sub_eq_prod`,
  `laurentSwap_edgeCharacterLaurent_sub_eq_prod`,
  `equivariantEdgeMeasureWith_div_eq_prod`, `equivariantEdgeMeasure_div_eq_prod`.
- `printedEdgeRatioFactorWith`, `printedEdgeRatioFactor`,
  `edgeCharacterLaurent_sub_ne_printed_sum`, `edgeCharacterLaurent_ofRowLens_two`,
  `edgeCharacterLaurent_ofRowLens_two_one`, `equivariantEdgeMeasureWith_two_one_ofRowLens_two`,
  `equivariantEdgeMeasureWith_two_one_ofRowLens_two_one`,
  `equivariantEdgeMeasureWith_div_ne_prod_printed_two_one`,
  `equivariantEdgeMeasure_div_ne_prod_printed_two_one`,
  `counterexample_mnopwr_printed_character_sum`,
  `counterexample_mnopwr_printed_formula`.

## Source correspondence

Source file: `maincopy.tex` (`arXiv:2410.03912v1`):
- `\label{MNOPWR}` (`maincopy.tex` lines 570–624):
  `edgeRatioFactorWith`, `edgeRatioFactor`, `edgeRatioFactorWith_ne_zero`,
  `edgeRatioFactor_ne_zero`, `edgeCharacterLaurent_sub_eq_sum`,
  `edgeCharacterLaurent_sub_ne_printed_sum_one_two`,
  `laurentSwapWith_edgeCharacterLaurent_sub_eq_prod`,
  `laurentSwap_edgeCharacterLaurent_sub_eq_prod`,
  `equivariantEdgeMeasureWith_div_eq_prod`, `equivariantEdgeMeasure_div_eq_prod`,
  `printedEdgeRatioFactorWith`, `printedEdgeRatioFactor`,
  `equivariantEdgeMeasureWith_div_ne_prod_printed_two_one`,
  `equivariantEdgeMeasure_div_ne_prod_printed_two_one`,
  `counterexample_mnopwr_printed_character_sum`,
  `counterexample_mnopwr_printed_formula`.

## Formalization notes

See `Papers/arxiv_2410_03912/README.md` (`## Formalization Notes`, item 1):
1. In `maincopy.tex` (proof of Proposition `\label{MNOPWR}`,
   lines 609–615), the surviving boundary terms $+r^{-1} + s^{-1}$ from cancelling the constant
   and $k = \ell$ diagonal contributions are omitted in the displayed expansion of
   $F(\lambda) - F(\mu)$, although their swap image $-u v$ reappears in line 621.
   `edgeCharacterLaurent_sub_eq_sum` includes $+r^{-1} + s^{-1}$, and
   `edgeCharacterLaurent_sub_ne_printed_sum_one_two` witnesses the omission on
   $\mu = (1) \subseteq \lambda = (2)$.
2. In `maincopy.tex` (`\label{MNOPWR}`, line 583), the displayed
   $k = \ell$ formula for $B(k)$ writes
   $$\frac{-u v}{(\gamma_\ell - \gamma_{\ell-1}) v \cdot ((\rho_\ell - \rho_{\ell+1} - 1) u + v)}
     \cdot \frac{1}{((\rho_\ell) u - (\gamma_\ell - \gamma_m) v)
       ((\rho_\ell - \rho_1 - 1) u - (\gamma_\ell - 1) v)},$$
   which uses $\rho_{m+1} = 0$, $\gamma_0 = 0$, and $-u v$, whereas substituting the defined
   sentinels $\rho_{m+1} = \gamma_0 = -1$ (`maincopy.tex` line 236) into line 621 and pulling the
   minus sign out of $((\rho_{m+1} - \rho_\ell) u - (\gamma_m - \gamma_\ell) v)^{-1}$ gives
   $$\frac{u v}{(\gamma_\ell - \gamma_{\ell-1}) v \cdot ((\rho_\ell - \rho_{\ell+1} - 1) u + v)}
     \cdot \frac{1}{((\rho_\ell + 1) u - (\gamma_\ell - \gamma_m) v)
       ((\rho_\ell - \rho_1 - 1) u - \gamma_\ell v)}.$$
   `edgeRatioFactorWith` and `edgeRatioFactor` use this repaired formula, for which
   `equivariantEdgeMeasure_div_eq_prod` holds; the verbatim line 583 expression is recorded
   separately as `printedEdgeRatioFactorWith` and `printedEdgeRatioFactor` and refuted on
   $\lambda = (2, 1)$, $\mu = (2)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_03912

open YoungDiagram PaperLib.YoungDiagram PaperLib.JackPlancherel

/-! ### 1. Character Difference Expansion $F(\lambda) - F(\mu)$ -/

section CharacterDifference

private lemma sum_Icc_split_remove {M : Type*} [AddCommMonoid M] {m ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ m) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 m, f k =
      (∑ k ∈ Finset.Icc 1 (ℓ - 1), f k) + f ℓ + (∑ k ∈ Finset.Icc (ℓ + 1) m, f k) := by
  have h1 : Finset.Icc 1 m = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) m := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) m) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have h2 : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : ℓ ∉ Finset.Icc 1 (ℓ - 1) := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_insert hnot, add_comm (f ℓ)]

private lemma sum_Icc_one_succ_split {M : Type*} [AddCommMonoid M] {m ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ m) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k =
      (∑ k ∈ Finset.Icc 1 (ℓ - 1), f k) + f ℓ +
        (∑ k ∈ Finset.Icc (ℓ + 1) m, f k) + f (m + 1) := by
  have htop : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  rw [htop, Finset.sum_insert hnot, sum_Icc_split_remove hℓ1 hℓ2 f]
  abel

private lemma sum_Icc_zero_split {M : Type*} [AddCommMonoid M] {m ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ m) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 0 m, f k =
      f 0 + (∑ k ∈ Finset.Icc 1 (ℓ - 1), f k) + f ℓ +
        (∑ k ∈ Finset.Icc (ℓ + 1) m, f k) := by
  have hbot : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 0 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
  rw [hbot, Finset.sum_insert hnot, sum_Icc_split_remove hℓ1 hℓ2 f]
  abel

/-- **Equivariant edge character corner-sum expansion**: for Young diagrams `μ ≤ lam` with
`μ.card + 1 = lam.card` and removed corner index `ℓ = removedCornerIdx μ lam`, the character
difference $F(\lambda) - F(\mu)$ expands as the six signed corner-indexed Laurent sums from
`maincopy.tex` lines 609–615 together with the surviving boundary term $r^{-1} + s^{-1}$:
$$F(\lambda) - F(\mu) =
  \sum_{k=1}^{\ell-1} r^{\rho_k - \rho_\ell} s^{\gamma_k - \gamma_\ell}
  + \sum_{k=\ell+1}^m r^{\rho_k - \rho_\ell} s^{\gamma_k - \gamma_\ell}
  - \sum_{k=1}^{m+1} r^{\rho_k - \rho_\ell} s^{\gamma_{k-1} - \gamma_\ell}
  + \sum_{k=1}^{\ell-1} r^{\rho_\ell - \rho_k - 1} s^{\gamma_\ell - \gamma_k - 1}
  + \sum_{k=\ell+1}^m r^{\rho_\ell - \rho_k - 1} s^{\gamma_\ell - \gamma_k - 1}
  - \sum_{k=0}^m r^{\rho_\ell - \rho_{k+1} - 1} s^{\gamma_\ell - \gamma_k - 1}
  + r^{-1} + s^{-1}.$$ -/
theorem edgeCharacterLaurent_sub_eq_sum {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    edgeCharacterLaurent lam - edgeCharacterLaurent μ =
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) -
      (∑ k ∈ Finset.Icc 1 (cornerCount lam + 1),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam (k - 1) - cornerColZ lam (removedCornerIdx μ lam))) +
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) -
      (∑ k ∈ Finset.Icc 0 (cornerCount lam),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) +
      laurentMonomial (-1) 0 + laurentMonomial 0 (-1) := by
  set c := removedCornerCell μ lam
  set ℓ := removedCornerIdx μ lam
  set m := cornerCount lam
  have hc : lam.IsCorner c := isCorner_removedCornerCell hcard hle
  have herase : lam.erase c = μ := erase_removedCornerCell hcard hle
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  have hc1 : (c.1 : ℤ) = cornerRowZ lam ℓ := fst_removedCornerCell_cast hcard hle
  have hc2 : (c.2 : ℤ) = cornerColZ lam ℓ := snd_removedCornerCell_cast hcard hle
  set rℓ := cornerRowZ lam ℓ
  set gℓ := cornerColZ lam ℓ
  have h1 : laurentMonomial (-rℓ - 1) (-gℓ - 1) * cornerPoly lam =
      laurentMonomial (-rℓ - 1) (-gℓ - 1) +
        (∑ k ∈ Finset.Icc 1 m, laurentMonomial (cornerRowZ lam k - rℓ) (cornerColZ lam k - gℓ)) -
        (∑ k ∈ Finset.Icc 1 (m + 1),
          laurentMonomial (cornerRowZ lam k - rℓ) (cornerColZ lam (k - 1) - gℓ)) := by
    rw [cornerPoly_eq_sum_Icc lam, mul_sub, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← laurentMonomial_add]
      congr 1 <;> ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← laurentMonomial_add]
      congr 1 <;> ring
  have h2 : laurentMonomial rℓ gℓ * dualCornerPoly lam =
      laurentMonomial rℓ gℓ +
        (∑ k ∈ Finset.Icc 1 m,
          laurentMonomial (rℓ - cornerRowZ lam k - 1) (gℓ - cornerColZ lam k - 1)) -
        (∑ k ∈ Finset.Icc 0 m,
          laurentMonomial (rℓ - cornerRowZ lam (k + 1) - 1) (gℓ - cornerColZ lam k - 1)) := by
    rw [dualCornerPoly_eq_sum_Icc lam, mul_sub, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
    have hshift :
        (∑ k ∈ Finset.Icc 1 (m + 1),
          laurentMonomial rℓ gℓ *
            laurentMonomial (-(cornerRowZ lam k + 1)) (-(cornerColZ lam (k - 1) + 1))) =
        ∑ k ∈ Finset.Icc 0 m,
          laurentMonomial (rℓ - cornerRowZ lam (k + 1) - 1) (gℓ - cornerColZ lam k - 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          obtain ⟨hk₁1, _⟩ := Finset.mem_Icc.mp hk₁
          obtain ⟨hk₂1, _⟩ := Finset.mem_Icc.mp hk₂
          omega)
        (fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk ↦ ?_)
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      rw [show k - 1 + 1 = k by omega, ← laurentMonomial_add]
      congr 1 <;> ring
    rw [hshift]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← laurentMonomial_add]
    congr 1 <;> ring
  have hconst : (1 : AddMonoidAlgebra ℤ (ℤ × ℤ)) + laurentMonomial (-1) (-1) -
      (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) * laurentMonomial (-1) (-1) =
      laurentMonomial (-1) 0 + laurentMonomial 0 (-1) := by
    have h10 : laurentMonomial 1 0 * laurentMonomial (-1) (-1) = laurentMonomial 0 (-1) := by
      simpa using (laurentMonomial_add 1 (-1) 0 (-1)).symm
    have h01 : laurentMonomial 0 1 * laurentMonomial (-1) (-1) = laurentMonomial (-1) 0 := by
      simpa using (laurentMonomial_add 0 (-1) 1 (-1)).symm
    have h11 : laurentMonomial 1 0 * laurentMonomial 0 1 = laurentMonomial 1 1 := by
      simpa using (laurentMonomial_add 1 0 0 1).symm
    linear_combination h10 + h01 - h11 * laurentMonomial (-1) (-1) -
      laurentMonomial_one_one_mul_inv
  have hsplit1 := sum_Icc_split_remove hℓ1 hℓ2
    (fun k ↦ laurentMonomial (cornerRowZ lam k - rℓ) (cornerColZ lam k - gℓ))
  have hsplit2 := sum_Icc_split_remove hℓ1 hℓ2
    (fun k ↦ laurentMonomial (rℓ - cornerRowZ lam k - 1) (gℓ - cornerColZ lam k - 1))
  have hdiag1 : laurentMonomial (rℓ - rℓ) (gℓ - gℓ) = 1 := by simp
  have hdiag2 : laurentMonomial (rℓ - rℓ - 1) (gℓ - gℓ - 1) = laurentMonomial (-1) (-1) := by
    congr 1 <;> ring
  rw [← herase, IsCorner.edgeCharacterLaurent_sub_erase_cornerPoly hc, hc1, hc2]
  change -laurentMonomial rℓ gℓ - laurentMonomial (-rℓ - 1) (-gℓ - 1) +
      laurentMonomial (-rℓ - 1) (-gℓ - 1) * cornerPoly lam +
      laurentMonomial rℓ gℓ * dualCornerPoly lam -
      (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) * laurentMonomial (-1) (-1) = _
  rw [h1, h2, hsplit1, hsplit2, hdiag1, hdiag2]
  linear_combination hconst

/-- Expanded corner-by-corner decomposition of $F(\lambda) - F(\mu)$ into $k < \ell$,
$k > \ell$, and six $k = \ell$ boundary monomials. -/
theorem edgeCharacterLaurent_sub_eq_corners_add_boundary {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    edgeCharacterLaurent lam - edgeCharacterLaurent μ =
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        (laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
            (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam)) +
          laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
            (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1) -
          laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
            (cornerColZ lam (k - 1) - cornerColZ lam (removedCornerIdx μ lam)) -
          laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1)
            (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1))) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        (laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
            (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam)) +
          laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
            (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1) -
          laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
            (cornerColZ lam (k - 1) - cornerColZ lam (removedCornerIdx μ lam)) -
          laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1)
            (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1))) +
      (laurentMonomial (-1) 0 + laurentMonomial 0 (-1) -
        laurentMonomial 0
          (cornerColZ lam (removedCornerIdx μ lam - 1) -
            cornerColZ lam (removedCornerIdx μ lam)) -
        laurentMonomial
          (cornerRowZ lam (removedCornerIdx μ lam) -
            cornerRowZ lam (removedCornerIdx μ lam + 1) - 1) (-1) -
        laurentMonomial
          (cornerRowZ lam (cornerCount lam + 1) - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam (cornerCount lam) - cornerColZ lam (removedCornerIdx μ lam)) -
        laurentMonomial
          (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam 1 - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam 0 - 1)) := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  set ℓ := removedCornerIdx μ lam
  set m := cornerCount lam
  set rℓ := cornerRowZ lam ℓ
  set gℓ := cornerColZ lam ℓ
  have hsub1 := sum_Icc_one_succ_split hℓ1 hℓ2
    (fun k ↦ laurentMonomial (cornerRowZ lam k - rℓ) (cornerColZ lam (k - 1) - gℓ))
  have hsub2 := sum_Icc_zero_split hℓ1 hℓ2
    (fun k ↦ laurentMonomial (rℓ - cornerRowZ lam (k + 1) - 1) (gℓ - cornerColZ lam k - 1))
  have hm_succ : (m + 1) - 1 = m := by omega
  have hd0 : (0 : ℕ) + 1 = 1 := rfl
  have hd1 : cornerRowZ lam ℓ - rℓ = 0 := sub_self _
  have hd2 : gℓ - gℓ - 1 = -1 := by ring
  rw [hm_succ, hd1] at hsub1
  rw [hd0, hd2] at hsub2
  rw [edgeCharacterLaurent_sub_eq_sum hcard hle]
  change _ - (∑ k ∈ Finset.Icc 1 (m + 1), _) + _ + _ - (∑ k ∈ Finset.Icc 0 m, _) + _ + _ = _
  rw [hsub1, hsub2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

end CharacterDifference

/-! ### 2. Corner-Product Ratio Formula for $w_{\mathrm{MNOP}}(\lambda) / w_{\mathrm{MNOP}}(\mu)$ -/

section EdgeRatio

section EdgeRatioParametric

variable {K : Type*} [Field K]

/-- Parametric corner-indexed factor $B(k)$ in the single-box equivariant edge ratio formula for
a Young diagram `lam`, removed corner index `ℓ`, and corner index `k` (using the sentinel-consistent
boundary formula $\rho_{m+1} = \gamma_0 = -1$ from `maincopy.tex` line 621). -/
noncomputable def edgeRatioFactorWith (u v : K) (lam : YoungDiagram) (ℓ k : ℕ) : K :=
  if k = ℓ then
    (u * v) /
      ((((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v) *
        ((((cornerRowZ lam ℓ + 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (cornerCount lam) : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
            (cornerColZ lam ℓ : K) * v)))
  else
    (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
      (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
      ((((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v))

/-- Defining equation for `edgeRatioFactorWith`. -/
theorem edgeRatioFactorWith_def (u v : K) (lam : YoungDiagram) (ℓ k : ℕ) :
    edgeRatioFactorWith u v lam ℓ k =
      if k = ℓ then
        (u * v) /
          ((((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v) *
            ((((cornerRowZ lam ℓ + 1 : ℤ) : K) * u -
                ((cornerColZ lam ℓ - cornerColZ lam (cornerCount lam) : ℤ) : K) * v) *
              (((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
                (cornerColZ lam ℓ : K) * v)))
      else
        (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
          ((((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v)) := by
  rfl

/-- Evaluation of `edgeRatioFactorWith` when `k < ℓ`. -/
theorem edgeRatioFactorWith_of_lt (u v : K) (lam : YoungDiagram) {ℓ k : ℕ} (h : k < ℓ) :
    edgeRatioFactorWith u v lam ℓ k =
      (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
        ((((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v)) := by
  rw [edgeRatioFactorWith_def, ite_eq_right (Nat.ne_of_lt h)]

/-- Evaluation of `edgeRatioFactorWith` when `ℓ < k`. -/
theorem edgeRatioFactorWith_of_gt (u v : K) (lam : YoungDiagram) {ℓ k : ℕ} (h : ℓ < k) :
    edgeRatioFactorWith u v lam ℓ k =
      (((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam k - 1 : ℤ) : K) * u -
          ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v) /
        ((((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v)) := by
  rw [edgeRatioFactorWith_def, ite_eq_right (Nat.ne_of_gt h)]

/-- Evaluation of `edgeRatioFactorWith` at `k = ℓ`. -/
@[simp, grind =]
theorem edgeRatioFactorWith_of_eq (u v : K) (lam : YoungDiagram) (ℓ : ℕ) :
    edgeRatioFactorWith u v lam ℓ ℓ =
      (u * v) /
        ((((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v) *
          ((((cornerRowZ lam ℓ + 1 : ℤ) : K) * u -
              ((cornerColZ lam ℓ - cornerColZ lam (cornerCount lam) : ℤ) : K) * v) *
            (((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
              (cornerColZ lam ℓ : K) * v))) := by
  rw [edgeRatioFactorWith_def, ite_eq_left rfl]

private lemma linear_ne_zero_fst {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {a : ℤ} (ha : a ≠ 0) (b : ℤ) : (a : K) * u - (b : K) * v ≠ 0 :=
  huv a b fun h ↦ ha (congrArg Prod.fst h)

private lemma linear_ne_zero_snd {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (a : ℤ) {b : ℤ} (hb : b ≠ 0) : (a : K) * u - (b : K) * v ≠ 0 :=
  huv a b fun h ↦ hb (congrArg Prod.snd h)

/-- Under $\mathbb{Z}$-linear independence of `u` and `v`, every factor
`edgeRatioFactorWith u v lam ℓ k` with `ℓ, k ∈ Finset.Icc 1 lam.cornerCount` is nonzero. -/
theorem edgeRatioFactorWith_ne_zero {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {lam : YoungDiagram} {ℓ k : ℕ}
    (hℓ : ℓ ∈ Finset.Icc 1 (cornerCount lam)) (hk : k ∈ Finset.Icc 1 (cornerCount lam)) :
    edgeRatioFactorWith u v lam ℓ k ≠ 0 := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rcases lt_trichotomy k ℓ with hlt | rfl | hgt
  · have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 hlt (by omega)
    have hrow2 :=
      cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := k + 1) (k₂ := ℓ) (by omega) (by omega) (by omega)
    rw [edgeRatioFactorWith_of_lt u v lam hlt]
    exact div_ne_zero
      (mul_ne_zero (linear_ne_zero_fst huv (by omega) _)
        (linear_ne_zero_fst huv (by omega) _))
      (mul_ne_zero (linear_ne_zero_fst huv (by omega) _)
        (linear_ne_zero_fst huv (by omega) _))
  · have hu : u ≠ 0 := by simpa using huv 1 0 (by decide)
    have hv : v ≠ 0 := by simpa using huv 0 (-1) (by decide)
    have hrow_k1 := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 (show k < k + 1 by omega) (by omega)
    have hcol_km1 := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := k - 1) (k₂ := k) (by omega) hk2
    have hrow_nn := cornerRowZ_nonneg (μ := lam) hk1 hk2
    have hcol_nn := cornerColZ_nonneg (μ := lam) hk1 hk2
    have hd1 : ((cornerColZ lam k - cornerColZ lam (k - 1) : ℤ) : K) * v ≠ 0 := by
      convert linear_ne_zero_snd huv 0 (b := -(cornerColZ lam k - cornerColZ lam (k - 1)))
        (by omega) using 1
      push_cast; ring
    have hd2 : ((cornerRowZ lam k - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u + v ≠ 0 := by
      convert linear_ne_zero_snd huv (cornerRowZ lam k - cornerRowZ lam (k + 1) - 1)
        (b := -1) (by omega) using 1
      push_cast; ring
    have hd3 : ((cornerRowZ lam k + 1 : ℤ) : K) * u -
        ((cornerColZ lam k - cornerColZ lam (cornerCount lam) : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_fst huv (by omega) _
    have hd4 : ((cornerRowZ lam k - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
        (cornerColZ lam k : K) * v ≠ 0 := by
      have h1_le := cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := 1) (k₂ := k) le_rfl hk1 (by omega)
      exact linear_ne_zero_fst huv (by omega) _
    rw [edgeRatioFactorWith_of_eq]
    exact div_ne_zero (mul_ne_zero hu hv)
      (mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero hd3 hd4))
  · have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 hgt (by omega)
    have hcol := cornerColZ_lt_cornerColZ (μ := lam) hgt hk2
    rw [edgeRatioFactorWith_of_gt u v lam hgt]
    exact div_ne_zero
      (mul_ne_zero (linear_ne_zero_fst huv (by omega) _)
        (linear_ne_zero_snd huv _ (by omega)))
      (mul_ne_zero (linear_ne_zero_fst huv (by omega) _)
        (linear_ne_zero_snd huv _ (by omega)))

private lemma swap_corner_pair {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (lam : YoungDiagram) {ℓ k : ℕ} (hne_row : cornerRowZ lam ℓ ≠ cornerRowZ lam k)
    (hne_shift : (cornerRowZ lam ℓ - cornerRowZ lam k - 1,
      cornerColZ lam ℓ - cornerColZ lam k - 1) ≠ (0, 0))
    (hne_sub1 : cornerRowZ lam ℓ ≠ cornerRowZ lam k)
    (hne_sub2 : (cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1,
      cornerColZ lam ℓ - cornerColZ lam k - 1) ≠ (0, 0))
    (hne_k : k ≠ ℓ) :
    laurentSwapWith u v
      (laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
          (cornerColZ lam k - cornerColZ lam ℓ) +
        laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam k - 1)
          (cornerColZ lam ℓ - cornerColZ lam k - 1) -
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
          (cornerColZ lam (k - 1) - cornerColZ lam ℓ) -
        laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1)
          (cornerColZ lam ℓ - cornerColZ lam k - 1)) =
      edgeRatioFactorWith u v lam ℓ k := by
  have h10 : (laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
      (cornerColZ lam k - cornerColZ lam ℓ)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne fun h ↦ hne_row (by
      have := congrArg Prod.fst h; dsimp only at this; omega)
  have h20 : (laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam k - 1)
      (cornerColZ lam ℓ - cornerColZ lam k - 1)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne hne_shift
  have h30 : (laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
      (cornerColZ lam (k - 1) - cornerColZ lam ℓ)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne fun h ↦ hne_sub1 (by
      have := congrArg Prod.fst h; dsimp only at this; omega)
  have h40 : (laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1)
      (cornerColZ lam ℓ - cornerColZ lam k - 1)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne hne_sub2
  have h120 : (laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
        (cornerColZ lam k - cornerColZ lam ℓ) +
      laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam k - 1)
        (cornerColZ lam ℓ - cornerColZ lam k - 1)).coeff (0, 0) = 0 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h10, h20, add_zero]
  have h1230 : (laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
        (cornerColZ lam k - cornerColZ lam ℓ) +
      laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam k - 1)
        (cornerColZ lam ℓ - cornerColZ lam k - 1) -
      laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
        (cornerColZ lam (k - 1) - cornerColZ lam ℓ)).coeff (0, 0) = 0 := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h120, h30, sub_self]
  rw [laurentSwapWith_sub huv h1230 h40, laurentSwapWith_sub huv h120 h30,
    laurentSwapWith_add huv h10 h20, laurentSwapWith_laurentMonomial,
    laurentSwapWith_laurentMonomial, laurentSwapWith_laurentMonomial,
    laurentSwapWith_laurentMonomial, edgeRatioFactorWith_def, ite_eq_right hne_k]
  simp only [div_div]
  have hd1 : ((cornerRowZ lam k - cornerRowZ lam ℓ : ℤ) : K) * u -
      ((cornerColZ lam (k - 1) - cornerColZ lam ℓ : ℤ) : K) * v ≠ 0 :=
    linear_ne_zero_fst huv (sub_ne_zero.mpr hne_row.symm) _
  have hd2 : ((cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1 : ℤ) : K) * u -
      ((cornerColZ lam ℓ - cornerColZ lam k - 1 : ℤ) : K) * v ≠ 0 :=
    huv _ _ hne_sub2
  have hd3 : ((cornerRowZ lam ℓ - cornerRowZ lam k : ℤ) : K) * u -
      ((cornerColZ lam ℓ - cornerColZ lam (k - 1) : ℤ) : K) * v ≠ 0 :=
    linear_ne_zero_fst huv (sub_ne_zero.mpr hne_row) _
  rw [div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd3 hd2)]
  push_cast
  ring

private lemma prod_Icc_split_at_edge {M : Type*} [CommMonoid M] {m ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ m) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc 1 m, f k =
      (∏ k ∈ Finset.Icc 1 (ℓ - 1), f k) * f ℓ * (∏ k ∈ Finset.Icc (ℓ + 1) m, f k) := by
  have h1 : Finset.Icc 1 m = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) m := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) m) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have h2 : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : ℓ ∉ Finset.Icc 1 (ℓ - 1) := by simp only [Finset.mem_Icc]; omega
  rw [h1, Finset.prod_union hd1, h2, Finset.prod_insert hnot, mul_comm (f ℓ)]

/-- **Unsplit swap product for $F(\lambda) - F(\mu)$ (parametric field form)**: under
$\mathbb{Z}$-linear independence of `u` and `v`, `laurentSwapWith u v (F(lam) - F(μ))` equals the
corner-indexed product $\prod_{k=1}^m B(k)$. -/
theorem laurentSwapWith_edgeCharacterLaurent_sub_eq_prod {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    laurentSwapWith u v (edgeCharacterLaurent lam - edgeCharacterLaurent μ) =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        edgeRatioFactorWith u v lam (removedCornerIdx μ lam) k := by
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  set ℓ := removedCornerIdx μ lam
  set m := cornerCount lam
  let fLt : ℕ → AddMonoidAlgebra ℤ (ℤ × ℤ) := fun k ↦
    laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
        (cornerColZ lam k - cornerColZ lam ℓ) +
      laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam k - 1)
        (cornerColZ lam ℓ - cornerColZ lam k - 1) -
      laurentMonomial (cornerRowZ lam k - cornerRowZ lam ℓ)
        (cornerColZ lam (k - 1) - cornerColZ lam ℓ) -
      laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1)
        (cornerColZ lam ℓ - cornerColZ lam k - 1)
  let fBnd : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
    laurentMonomial (-1) 0 + laurentMonomial 0 (-1) -
      laurentMonomial 0 (cornerColZ lam (ℓ - 1) - cornerColZ lam ℓ) -
      laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1) (-1) -
      laurentMonomial (cornerRowZ lam (m + 1) - cornerRowZ lam ℓ)
        (cornerColZ lam m - cornerColZ lam ℓ) -
      laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam 1 - 1)
        (cornerColZ lam ℓ - cornerColZ lam 0 - 1)
  have hfLt0 : ∀ k ∈ Finset.Icc 1 (ℓ - 1), (fLt k).coeff (0, 0) = 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 (show k < ℓ by omega) (by omega)
    have h1 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam k - cornerRowZ lam ℓ)
      (j := cornerColZ lam k - cornerColZ lam ℓ)
      (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    have h2 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam ℓ - cornerRowZ lam k - 1)
      (j := cornerColZ lam ℓ - cornerColZ lam k - 1)
      (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    have h3 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam k - cornerRowZ lam ℓ)
      (j := cornerColZ lam (k - 1) - cornerColZ lam ℓ)
      (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    have h4 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1)
      (j := cornerColZ lam ℓ - cornerColZ lam k - 1) (by
        have :=
          cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := k + 1) (k₂ := ℓ)
            (by omega) (by omega) (by omega)
        intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    simp [fLt, h1, h2, h3, h4]
  have hfGt0 : ∀ k ∈ Finset.Icc (ℓ + 1) m, (fLt k).coeff (0, 0) = 0 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < k by omega) (by omega)
    have hcol := cornerColZ_lt_cornerColZ (μ := lam) (show ℓ < k by omega) hk2
    have h1 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam k - cornerRowZ lam ℓ)
      (j := cornerColZ lam k - cornerColZ lam ℓ)
      (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    have h2 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam ℓ - cornerRowZ lam k - 1)
      (j := cornerColZ lam ℓ - cornerColZ lam k - 1)
      (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
    have h3 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam k - cornerRowZ lam ℓ)
      (j := cornerColZ lam (k - 1) - cornerColZ lam ℓ)
      (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)
    have h4 := coeff_zero_zero_laurentMonomial_of_ne
      (i := cornerRowZ lam ℓ - cornerRowZ lam (k + 1) - 1)
      (j := cornerColZ lam ℓ - cornerColZ lam k - 1)
      (by intro h; have := congrArg Prod.snd h; dsimp at this; omega)
    simp [fLt, h1, h2, h3, h4]
  have hb10 : (laurentMonomial (-1) 0).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne (by decide)
  have hb20 : (laurentMonomial 0 (-1)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne (by decide)
  have hb30 : (laurentMonomial 0
      (cornerColZ lam (ℓ - 1) - cornerColZ lam ℓ)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne fun h ↦ by
      have := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := ℓ - 1) (k₂ := ℓ) (by omega) hℓ2
      have := congrArg Prod.snd h; dsimp at this; omega
  have hb40 : (laurentMonomial
      (cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1) (-1)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne (by
      intro h; have := congrArg Prod.snd h; dsimp at this; omega)
  have hb50 : (laurentMonomial (cornerRowZ lam (m + 1) - cornerRowZ lam ℓ)
      (cornerColZ lam m - cornerColZ lam ℓ)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne fun h ↦ by
      have := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < m + 1 by omega) (by omega)
      have := congrArg Prod.fst h; dsimp at this; omega
  have hb60 : (laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam 1 - 1)
      (cornerColZ lam ℓ - cornerColZ lam 0 - 1)).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne fun h ↦ by
      have := cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := 1) (k₂ := ℓ) le_rfl hℓ1 (by omega)
      have := congrArg Prod.fst h; dsimp at this; omega
  have hfBnd0 : fBnd.coeff (0, 0) = 0 := by
    dsimp only [fBnd]
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hb10, hb20, hb30, hb40, hb50, hb60]
    ring
  have hsumLt0 : (∑ k ∈ Finset.Icc 1 (ℓ - 1), fLt k).coeff (0, 0) = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; exact Finset.sum_eq_zero hfLt0
  have hsumGt0 : (∑ k ∈ Finset.Icc (ℓ + 1) m, fLt k).coeff (0, 0) = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; exact Finset.sum_eq_zero hfGt0
  have hsumBoth0 :
      ((∑ k ∈ Finset.Icc 1 (ℓ - 1), fLt k) +
        ∑ k ∈ Finset.Icc (ℓ + 1) m, fLt k).coeff (0, 0) = 0 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hsumLt0, hsumGt0, add_zero]
  have hswapLt :
      laurentSwapWith u v (∑ k ∈ Finset.Icc 1 (ℓ - 1), fLt k) =
        ∏ k ∈ Finset.Icc 1 (ℓ - 1), edgeRatioFactorWith u v lam ℓ k := by
    rw [laurentSwapWith_sum huv _ fLt hfLt0]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hk1 (show k < ℓ by omega) (by omega)
    have hrow2 :=
      cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := k + 1) (k₂ := ℓ) (by omega) (by omega) (by omega)
    exact swap_corner_pair huv lam (by omega)
      (fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega) (by omega)
      (fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega) (by omega)
  have hswapGt :
      laurentSwapWith u v (∑ k ∈ Finset.Icc (ℓ + 1) m, fLt k) =
        ∏ k ∈ Finset.Icc (ℓ + 1) m, edgeRatioFactorWith u v lam ℓ k := by
    rw [laurentSwapWith_sum huv _ fLt hfGt0]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hrow := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 (show ℓ < k by omega) (by omega)
    have hcol := cornerColZ_lt_cornerColZ (μ := lam) (show ℓ < k by omega) hk2
    exact swap_corner_pair huv lam (by omega)
      (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega) (by omega)
      (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega) (by omega)
  have hswapBnd : laurentSwapWith u v fBnd = edgeRatioFactorWith u v lam ℓ ℓ := by
    have hb120 : (laurentMonomial (-1) 0 + laurentMonomial 0 (-1)).coeff (0, 0) = 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hb10, hb20, add_zero]
    have hb1230 : (laurentMonomial (-1) 0 + laurentMonomial 0 (-1) -
        laurentMonomial 0 (cornerColZ lam (ℓ - 1) - cornerColZ lam ℓ)).coeff (0, 0) = 0 := by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hb120, hb30, sub_self]
    have hb12340 : (laurentMonomial (-1) 0 + laurentMonomial 0 (-1) -
        laurentMonomial 0 (cornerColZ lam (ℓ - 1) - cornerColZ lam ℓ) -
        laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1) (-1)).coeff (0, 0) = 0 := by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hb1230, hb40, sub_self]
    have hb123450 : (laurentMonomial (-1) 0 + laurentMonomial 0 (-1) -
        laurentMonomial 0 (cornerColZ lam (ℓ - 1) - cornerColZ lam ℓ) -
        laurentMonomial (cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1) (-1) -
        laurentMonomial (cornerRowZ lam (m + 1) - cornerRowZ lam ℓ)
          (cornerColZ lam m - cornerColZ lam ℓ)).coeff (0, 0) = 0 := by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hb12340, hb50, sub_self]
    have hcol_km1 := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := ℓ - 1) (k₂ := ℓ) (by omega) hℓ2
    have hrow_nn := cornerRowZ_nonneg (μ := lam) hℓ1 hℓ2
    have h1_le := cornerRowZ_le_cornerRowZ (μ := lam) (k₁ := 1) (k₂ := ℓ) le_rfl hℓ1 (by omega)
    have hdl1 : ((0 : ℤ) : K) * u - ((cornerColZ lam (ℓ - 1) - cornerColZ lam ℓ : ℤ) : K) * v ≠
        0 := linear_ne_zero_snd huv 0 (by omega)
    have hdl2 : ((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u - ((-1 : ℤ) : K) *
        v ≠ 0 := linear_ne_zero_snd huv _ (by decide)
    have hdl3 : ((-1 - cornerRowZ lam ℓ : ℤ) : K) * u -
        ((cornerColZ lam m - cornerColZ lam ℓ : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_fst huv (by omega) _
    have hdl4 : ((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ : ℤ) : K) * v ≠ 0 := linear_ne_zero_fst huv (by omega) _
    have hdr1 : ((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v ≠ 0 := by
      convert linear_ne_zero_snd huv 0 (b := -(cornerColZ lam ℓ - cornerColZ lam (ℓ - 1)))
        (by omega) using 1
      push_cast; ring
    have hdr2 : ((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v ≠ 0 := by
      convert linear_ne_zero_snd huv (cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1)
        (b := -1) (by decide) using 1
      push_cast; ring
    have hdr3 : ((cornerRowZ lam ℓ + 1 : ℤ) : K) * u -
        ((cornerColZ lam ℓ - cornerColZ lam m : ℤ) : K) * v ≠ 0 :=
      linear_ne_zero_fst huv (by omega) _
    dsimp only [fBnd]
    rw [laurentSwapWith_sub huv hb123450 hb60, laurentSwapWith_sub huv hb12340 hb50,
      laurentSwapWith_sub huv hb1230 hb40, laurentSwapWith_sub huv hb120 hb30,
      laurentSwapWith_add huv hb10 hb20, laurentSwapWith_laurentMonomial,
      laurentSwapWith_laurentMonomial, laurentSwapWith_laurentMonomial,
      laurentSwapWith_laurentMonomial, laurentSwapWith_laurentMonomial,
      laurentSwapWith_laurentMonomial, edgeRatioFactorWith_of_eq,
      cornerRowZ_succ_cornerCount lam, cornerColZ_zero lam]
    simp only [div_div]
    rw [show cornerColZ lam ℓ - (-1 : ℤ) - 1 = cornerColZ lam ℓ by ring]
    rw [div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hdl1 hdl2) hdl3) hdl4)
      (mul_ne_zero (mul_ne_zero hdr1 hdr2) (mul_ne_zero hdr3 hdl4))]
    push_cast
    ring
  rw [edgeCharacterLaurent_sub_eq_corners_add_boundary hcard hle]
  change laurentSwapWith u v
      ((∑ k ∈ Finset.Icc 1 (ℓ - 1), fLt k) + (∑ k ∈ Finset.Icc (ℓ + 1) m, fLt k) + fBnd) = _
  rw [laurentSwapWith_add huv hsumBoth0 hfBnd0, laurentSwapWith_add huv hsumLt0 hsumGt0,
    hswapLt, hswapGt, hswapBnd, prod_Icc_split_at_edge hℓ1 hℓ2]
  ring

/-- **Ratio of equivariant edge measures (parametric field form)**: for Young diagrams `μ ≤ lam`
with `μ.card + 1 = lam.card` and $\mathbb{Z}$-linearly independent parameters `u, v ∈ K`,
$$\frac{w_{\mathrm{MNOP}}(u, v; \lambda)}{w_{\mathrm{MNOP}}(u, v; \mu)} =
  \prod_{k=1}^{\mathrm{cornerCount}(\lambda)} B(k).$$ -/
theorem equivariantEdgeMeasureWith_div_eq_prod {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {μ lam : YoungDiagram} (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        edgeRatioFactorWith u v lam (removedCornerIdx μ lam) k := by
  rw [equivariantEdgeMeasureWith_div huv lam μ,
    laurentSwapWith_edgeCharacterLaurent_sub_eq_prod huv hcard hle]

end EdgeRatioParametric

/-- Canonical corner-indexed factor $B(k) \in \mathbb{Q}(u, v)$ in the equivariant edge ratio
formula for `μ ≤ lam` with removed corner index `ℓ = removedCornerIdx μ lam`. -/
noncomputable def edgeRatioFactor (μ lam : YoungDiagram) (k : ℕ) : EdgeParamField :=
  edgeRatioFactorWith edgeParamU edgeParamV lam (removedCornerIdx μ lam) k

/-- Defining equation for `edgeRatioFactor`. -/
theorem edgeRatioFactor_def (μ lam : YoungDiagram) (k : ℕ) :
    edgeRatioFactor μ lam k =
      edgeRatioFactorWith edgeParamU edgeParamV lam (removedCornerIdx μ lam) k := by
  rfl

/-- Evaluation of `edgeRatioFactor μ lam k` when `k < removedCornerIdx μ lam`. -/
theorem edgeRatioFactor_of_lt (μ lam : YoungDiagram) {k : ℕ} (h : k < removedCornerIdx μ lam) :
    edgeRatioFactor μ lam k =
      (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k : ℤ) : EdgeParamField) *
            edgeParamV) *
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamV) /
        ((((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
              edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam (k - 1) : ℤ) :
                EdgeParamField) * edgeParamV) *
          (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1 : ℤ) :
                EdgeParamField) * edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) :
                EdgeParamField) * edgeParamV)) :=
  edgeRatioFactorWith_of_lt edgeParamU edgeParamV lam h

/-- Evaluation of `edgeRatioFactor μ lam k` when `removedCornerIdx μ lam < k`. -/
theorem edgeRatioFactor_of_gt (μ lam : YoungDiagram) {k : ℕ} (h : removedCornerIdx μ lam < k) :
    edgeRatioFactor μ lam k =
      (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k : ℤ) : EdgeParamField) *
            edgeParamV) *
        (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamU -
          ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) : EdgeParamField) *
            edgeParamV) /
        ((((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k : ℤ) : EdgeParamField) *
              edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam (k - 1) : ℤ) :
                EdgeParamField) * edgeParamV) *
          (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1 : ℤ) :
                EdgeParamField) * edgeParamU -
            ((cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1 : ℤ) :
                EdgeParamField) * edgeParamV)) :=
  edgeRatioFactorWith_of_gt edgeParamU edgeParamV lam h

/-- Evaluation of `edgeRatioFactor μ lam` at `k = removedCornerIdx μ lam`. -/
@[simp, grind =]
theorem edgeRatioFactor_of_eq (μ lam : YoungDiagram) :
    edgeRatioFactor μ lam (removedCornerIdx μ lam) =
      (edgeParamU * edgeParamV) /
        ((((cornerColZ lam (removedCornerIdx μ lam) -
                cornerColZ lam (removedCornerIdx μ lam - 1) : ℤ) : EdgeParamField) * edgeParamV) *
          (((cornerRowZ lam (removedCornerIdx μ lam) -
              cornerRowZ lam (removedCornerIdx μ lam + 1) - 1 : ℤ) : EdgeParamField) * edgeParamU +
            edgeParamV) *
          ((((cornerRowZ lam (removedCornerIdx μ lam) + 1 : ℤ) : EdgeParamField) * edgeParamU -
              ((cornerColZ lam (removedCornerIdx μ lam) -
                  cornerColZ lam (cornerCount lam) : ℤ) : EdgeParamField) * edgeParamV) *
            (((cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam 1 - 1 : ℤ) :
                EdgeParamField) * edgeParamU -
              (cornerColZ lam (removedCornerIdx μ lam) : EdgeParamField) * edgeParamV))) :=
  edgeRatioFactorWith_of_eq edgeParamU edgeParamV lam (removedCornerIdx μ lam)

/-- For `μ ≤ lam` with `μ.card + 1 = lam.card`, every corner factor `edgeRatioFactor μ lam k`
(`1 ≤ k ≤ lam.cornerCount`) is nonzero in `EdgeParamField`. -/
theorem edgeRatioFactor_ne_zero {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (cornerCount lam)) :
    edgeRatioFactor μ lam k ≠ 0 :=
  edgeRatioFactorWith_ne_zero (fun _ _ h ↦ edgeParam_linear_ne_zero h)
    (removedCornerIdx_mem_Icc hcard hle) hk

/-- Canonical swap of $F(\lambda) - F(\mu)$ in `EdgeParamField` as a corner product. -/
theorem laurentSwap_edgeCharacterLaurent_sub_eq_prod {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    laurentSwap (edgeCharacterLaurent lam - edgeCharacterLaurent μ) =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam), edgeRatioFactor μ lam k := by
  rw [laurentSwap_def,
    laurentSwapWith_edgeCharacterLaurent_sub_eq_prod (fun _ _ h ↦ edgeParam_linear_ne_zero h)
      hcard hle]
  rfl

/-- **Ratio of equivariant edge measures**: for Young diagrams `μ` and `lam` such that
`μ.card + 1 = lam.card` and `μ ≤ lam`, with $m = \mathrm{cornerCount}(\lambda)$ non-artificial
inside corners,
$$\frac{w_{\mathrm{MNOP}}(\lambda)}{w_{\mathrm{MNOP}}(\mu)} = \prod_{k=1}^m B(k).$$ -/
theorem equivariantEdgeMeasure_div_eq_prod {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    equivariantEdgeMeasure lam / equivariantEdgeMeasure μ =
      ∏ k ∈ Finset.Icc 1 (cornerCount lam), edgeRatioFactor μ lam k := by
  rw [equivariantEdgeMeasure_div, laurentSwap_edgeCharacterLaurent_sub_eq_prod hcard hle]

end EdgeRatio

/-! ### 3. Counterexamples to the Printed Proof (Lines 609–615) and $k = \ell$ Formula (Line 583) -/

section PrintedErratumCounterexample

/-- Counterexample witnessing the omitted $+r^{-1} + s^{-1}$ boundary terms in the printed
expansion of $F(\lambda) - F(\mu)$ in `maincopy.tex` lines 609–615: for every covering pair
`μ ≤ lam` with `μ.card + 1 = lam.card`, the printed six-sum expression differs from
`edgeCharacterLaurent lam - edgeCharacterLaurent μ`. -/
theorem edgeCharacterLaurent_sub_ne_printed_sum {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    edgeCharacterLaurent lam - edgeCharacterLaurent μ ≠
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) -
      (∑ k ∈ Finset.Icc 1 (cornerCount lam + 1),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam (k - 1) - cornerColZ lam (removedCornerIdx μ lam))) +
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) -
      (∑ k ∈ Finset.Icc 0 (cornerCount lam),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) := by
  intro h
  have hsum := edgeCharacterLaurent_sub_eq_sum hcard hle
  rw [h] at hsum
  have hrem : laurentMonomial (-1) 0 + laurentMonomial 0 (-1) = 0 := by
    linear_combination -hsum
  have hcoeff := congrArg (fun p : AddMonoidAlgebra ℤ (ℤ × ℤ) ↦ p.coeff (-1, 0)) hrem
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, coeff_laurentMonomial, coeff_laurentMonomial] at hcoeff
  simp at hcoeff

/-- Concrete instance on $\mu = (1) \subseteq \lambda = (2)$ witnessing the omitted $+r^{-1} +
s^{-1}$ terms in `maincopy.tex` lines 609–615. -/
theorem edgeCharacterLaurent_sub_ne_printed_sum_one_two :
    let μ := ofRowLens [1] (by decide)
    let lam := ofRowLens [2] (by decide)
    edgeCharacterLaurent lam - edgeCharacterLaurent μ ≠
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) -
      (∑ k ∈ Finset.Icc 1 (cornerCount lam + 1),
        laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
          (cornerColZ lam (k - 1) - cornerColZ lam (removedCornerIdx μ lam))) +
      (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) +
      (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) -
      (∑ k ∈ Finset.Icc 0 (cornerCount lam),
        laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1)
          (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) := by
  dsimp only
  refine edgeCharacterLaurent_sub_ne_printed_sum ?_ ?_
  · have h1 : (ofRowLens [1] (by decide)).cells = {(0, 0)} := by
      ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
      rcases r with _ | r <;> simp
    have h2 : (ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by
      ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
      rcases r with _ | r <;> simp; omega
    change (ofRowLens [1] (by decide)).cells.card + 1 = (ofRowLens [2] (by decide)).cells.card
    rw [h1, h2]; decide
  · intro ⟨r, c⟩ h
    rw [mem_ofRowLens] at h ⊢
    rcases r with _ | r <;> simp at h ⊢; omega

/-- Verbatim printed $k = \ell$ factor from `maincopy.tex` line
583, where $\rho_{m+1} = 0$ and $\gamma_0 = 0$ were substituted instead of
$\rho_{m+1} = \gamma_0 = -1$. -/
noncomputable def printedEdgeRatioFactorWith {K : Type*} [Field K] (u v : K) (lam : YoungDiagram)
    (ℓ k : ℕ) : K :=
  if k = ℓ then
    (-u * v) /
      ((((cornerColZ lam ℓ - cornerColZ lam (ℓ - 1) : ℤ) : K) * v) *
        (((cornerRowZ lam ℓ - cornerRowZ lam (ℓ + 1) - 1 : ℤ) : K) * u + v) *
        ((((cornerRowZ lam ℓ : ℤ) : K) * u -
            ((cornerColZ lam ℓ - cornerColZ lam (cornerCount lam) : ℤ) : K) * v) *
          (((cornerRowZ lam ℓ - cornerRowZ lam 1 - 1 : ℤ) : K) * u -
            ((cornerColZ lam ℓ - 1 : ℤ) : K) * v)))
  else
    edgeRatioFactorWith u v lam ℓ k

/-- Canonical `EdgeParamField` version of `printedEdgeRatioFactorWith`. -/
noncomputable def printedEdgeRatioFactor (μ lam : YoungDiagram) (k : ℕ) : EdgeParamField :=
  printedEdgeRatioFactorWith edgeParamU edgeParamV lam (removedCornerIdx μ lam) k

private lemma two_one_corners :
    (ofRowLens [2, 1] (by decide)).corners = {(1, 0), (0, 1)} := by
  ext ⟨i, j⟩
  rw [mem_corners, isCorner_def, Finset.mem_insert, Finset.mem_singleton]
  have hmem : ∀ r c : ℕ, (r, c) ∈ ofRowLens [2, 1] (by decide) ↔
      (r = 0 ∧ c < 2) ∨ (r = 1 ∧ c < 1) := fun r c ↦ by
    rw [mem_ofRowLens]; rcases r with _ | _ | r <;> simp
  simp only [hmem, Prod.mk.injEq]; omega

private lemma two_one_cornerCount : cornerCount (ofRowLens [2, 1] (by decide)) = 2 := by
  rw [cornerCount_def, two_one_corners]; decide

private lemma two_one_corner_one :
    (cornerRowZ (ofRowLens [2, 1] (by decide)) 1,
      cornerColZ (ofRowLens [2, 1] (by decide)) 1) = (1, 0) := by
  set lam := ofRowLens [2, 1] (by decide)
  have hm : cornerCount lam = 2 := two_one_cornerCount
  have hmem1 :
      ((cornerRowZ lam 1).toNat, (cornerColZ lam 1).toNat) ∈ ({(1, 0), (0, 1)} : Finset _) :=
    two_one_corners ▸
      mem_corners.mpr (isCorner_toNat_cornerRowZ_cornerColZ (μ := lam) (k := 1) le_rfl (by omega))
  have hmem2 :
      ((cornerRowZ lam 2).toNat, (cornerColZ lam 2).toNat) ∈ ({(1, 0), (0, 1)} : Finset _) :=
    two_one_corners ▸
      mem_corners.mpr
        (isCorner_toNat_cornerRowZ_cornerColZ (μ := lam) (k := 2) (by omega) (by omega))
  have := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := 1) (k₂ := 2) (by omega) (by omega)
  have := toNat_cornerRowZ_cast (μ := lam) (k := 1) le_rfl (by omega)
  have := toNat_cornerColZ_cast (μ := lam) (k := 1) le_rfl (by omega)
  have := toNat_cornerColZ_cast (μ := lam) (k := 2) (by omega) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem1 hmem2
  exact Prod.ext (by omega) (by omega)

private lemma two_one_corner_two :
    (cornerRowZ (ofRowLens [2, 1] (by decide)) 2,
      cornerColZ (ofRowLens [2, 1] (by decide)) 2) = (0, 1) := by
  set lam := ofRowLens [2, 1] (by decide)
  have hm : cornerCount lam = 2 := two_one_cornerCount
  have hmem2 :
      ((cornerRowZ lam 2).toNat, (cornerColZ lam 2).toNat) ∈ ({(1, 0), (0, 1)} : Finset _) :=
    two_one_corners ▸
      mem_corners.mpr
        (isCorner_toNat_cornerRowZ_cornerColZ (μ := lam) (k := 2) (by omega) (by omega))
  have := cornerColZ_lt_cornerColZ (μ := lam) (k₁ := 1) (k₂ := 2) (by omega) (by omega)
  have : cornerColZ lam 1 = 0 := congrArg Prod.snd two_one_corner_one
  have := toNat_cornerRowZ_cast (μ := lam) (k := 2) (by omega) (by omega)
  have := toNat_cornerColZ_cast (μ := lam) (k := 2) (by omega) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem2
  exact Prod.ext (by omega) (by omega)

private lemma two_le_two_one : ofRowLens [2] (by decide) ≤ ofRowLens [2, 1] (by decide) := by
  intro ⟨r, c⟩ h
  rw [mem_ofRowLens] at h ⊢
  rcases r with _ | _ | r <;> simp at h ⊢; omega

private lemma card_two_add_one_eq_two_one :
    (ofRowLens [2] (by decide)).card + 1 = (ofRowLens [2, 1] (by decide)).card := by
  have h2 : (ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | r <;> simp; omega
  have h21 : (ofRowLens [2, 1] (by decide)).cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | r <;> simp; omega
  change (ofRowLens [2] (by decide)).cells.card + 1 = (ofRowLens [2, 1] (by decide)).cells.card
  rw [h2, h21]; decide

private lemma removedCornerIdx_two_two_one :
    removedCornerIdx (ofRowLens [2] (by decide)) (ofRowLens [2, 1] (by decide)) = 1 := by
  have hcard := card_two_add_one_eq_two_one
  have hle := two_le_two_one
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
  have hm : cornerCount (ofRowLens [2, 1] (by decide)) = 2 := two_one_cornerCount
  have h2' : removedCornerIdx (ofRowLens [2] (by decide)) (ofRowLens [2, 1] (by decide)) ≤ 2 := by
    simpa [hm] using h2
  have hc1 := fst_removedCornerCell_cast hcard hle
  have hnot := notMem_removedCornerCell hcard hle
  have hmem := (isCorner_removedCornerCell hcard hle).mem
  have hne2 : removedCornerIdx (ofRowLens [2] (by decide)) (ofRowLens [2, 1] (by decide)) ≠ 2 := by
    intro heq
    have hr2 : cornerRowZ (ofRowLens [2, 1] (by decide)) 2 = 0 :=
      congrArg Prod.fst two_one_corner_two
    rw [heq, hr2] at hc1
    have hc1_0 :
        (removedCornerCell (ofRowLens [2] (by decide)) (ofRowLens [2, 1] (by decide))).1 = 0 := by
      omega
    rw [_root_.YoungDiagram.mem_ofRowLens, hc1_0] at hmem hnot
    obtain ⟨_, hlt⟩ := hmem
    exact hnot ⟨by decide, hlt⟩
  omega

private lemma laurentSwapWith_sum_single {ι : Type*} {K : Type*} [Field K] {u v : K}
    (s : Finset ι) (p : ι → ℤ × ℤ) (c : ι → ℤ)
    (hp : ∀ x ∈ s, ∀ y ∈ s, p x = p y → x = y) (hc : ∀ x ∈ s, c x ≠ 0) :
    laurentSwapWith u v (∑ x ∈ s, AddMonoidAlgebra.single (p x) (c x)) =
      ∏ x ∈ s, (((p x).1 : K) * u - ((p x).2 : K) * v) ^ (c x) := by
  classical
  set G : AddMonoidAlgebra ℤ (ℤ × ℤ) := ∑ x ∈ s, AddMonoidAlgebra.single (p x) (c x)
  have hcoeff : ∀ q : ℤ × ℤ, G.coeff q = ∑ x ∈ s, if p x = q then c x else 0 := by
    intro q
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hcoeff_at : ∀ x ∈ s, G.coeff (p x) = c x := by
    intro x hx
    rw [hcoeff (p x), Finset.sum_eq_single x
      (fun y hy hne ↦ ite_eq_right fun hpeq ↦ hne (hp y hy x hx hpeq))
      (fun hnot ↦ False.elim (hnot hx)), ite_eq_left rfl]
  have hsupp : G.coeff.support = s.image p := by
    ext q
    rw [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      have hzero : G.coeff q = 0 := by
        rw [hcoeff q]
        exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right (hnot x hx)
      exact hne hzero
    · rintro ⟨x, hx, rfl⟩
      rw [hcoeff_at x hx]
      exact hc x hx
  rw [laurentSwapWith_def, hsupp, Finset.prod_image (fun x hx y hy h ↦ hp x hx y hy h)]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [hcoeff_at x hx]

private lemma laurentSwapWith_four_single {K : Type*} [Field K] (u v : K)
    (p0 p1 p2 p3 : ℤ × ℤ) (c0 c1 c2 c3 : ℤ)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    laurentSwapWith u v
        (AddMonoidAlgebra.single p0 c0 + AddMonoidAlgebra.single p1 c1 +
          AddMonoidAlgebra.single p2 c2 + AddMonoidAlgebra.single p3 c3) =
      ((p0.1 : K) * u - (p0.2 : K) * v) ^ c0 * ((p1.1 : K) * u - (p1.2 : K) * v) ^ c1 *
        ((p2.1 : K) * u - (p2.2 : K) * v) ^ c2 * ((p3.1 : K) * u - (p3.2 : K) * v) ^ c3 := by
  let p : ℕ → ℤ × ℤ := fun k ↦
    if k = 0 then p0 else if k = 1 then p1 else if k = 2 then p2 else p3
  let c : ℕ → ℤ := fun k ↦
    if k = 0 then c0 else if k = 1 then c1 else if k = 2 then c2 else c3
  have hp : ∀ x ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ y ∈ ({0, 1, 2, 3} : Finset ℕ),
      p x = p y → x = y := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      dsimp only [p] at hxy <;>
      simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ite_false] at hxy <;>
      first | rfl | exact False.elim (h01 hxy) | exact False.elim (h02 hxy) |
        exact False.elim (h03 hxy) | exact False.elim (h01 hxy.symm) |
        exact False.elim (h12 hxy) | exact False.elim (h13 hxy) |
        exact False.elim (h02 hxy.symm) | exact False.elim (h12 hxy.symm) |
        exact False.elim (h23 hxy) | exact False.elim (h03 hxy.symm) |
        exact False.elim (h13 hxy.symm) | exact False.elim (h23 hxy.symm)
  have hc : ∀ x ∈ ({0, 1, 2, 3} : Finset ℕ), c x ≠ 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [c, hc0, hc1, hc2, hc3]
  have hsum :
      AddMonoidAlgebra.single p0 c0 + AddMonoidAlgebra.single p1 c1 +
          AddMonoidAlgebra.single p2 c2 + AddMonoidAlgebra.single p3 c3 =
        ∑ x ∈ ({0, 1, 2, 3} : Finset ℕ), AddMonoidAlgebra.single (p x) (c x) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [p, c]
    simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ite_false]
    abel
  rw [hsum, laurentSwapWith_sum_single ({0, 1, 2, 3} : Finset ℕ) p c hp hc,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  dsimp only [p, c]
  simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, ite_false]
  ring

private lemma neg_laurentMonomial_eq_single (i j : ℤ) :
    -laurentMonomial i j = AddMonoidAlgebra.single (i, j) (-1) := by
  rw [laurentMonomial_def]
  ext q
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma neg_two_laurentMonomial_eq_single (i j : ℤ) :
    -laurentMonomial i j - laurentMonomial i j = AddMonoidAlgebra.single (i, j) (-2) := by
  rw [laurentMonomial_def]
  ext q
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_neg,
    Finsupp.neg_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma corner_kernel_expanded :
    (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) * laurentMonomial (-1) (-1) =
      laurentMonomial (-1) (-1) - laurentMonomial 0 (-1) - laurentMonomial (-1) 0 +
        laurentMonomial 0 0 := by
  have h10 : laurentMonomial 1 0 * laurentMonomial (-1) (-1) = laurentMonomial 0 (-1) := by
    simpa using (laurentMonomial_add 1 (-1) 0 (-1)).symm
  have h01 : laurentMonomial 0 1 * laurentMonomial (-1) (-1) = laurentMonomial (-1) 0 := by
    simpa using (laurentMonomial_add 0 (-1) 1 (-1)).symm
  have h11 : laurentMonomial 1 0 * laurentMonomial 0 1 = laurentMonomial 1 1 := by
    simpa using (laurentMonomial_add 1 0 0 1).symm
  rw [laurentMonomial_zero_zero]
  linear_combination -h10 - h01 + h11 * laurentMonomial (-1) (-1) + laurentMonomial_one_one_mul_inv

/-- Equivariant edge character of the two-box partition $\mu = (2)$:
$F((2)) = -r^{-1} s - r^{-1} - s^{-1} - s^{-2}$. -/
theorem edgeCharacterLaurent_ofRowLens_two :
    edgeCharacterLaurent (ofRowLens [2] (by decide)) =
      AddMonoidAlgebra.single (-1, 1) (-1) + AddMonoidAlgebra.single (-1, 0) (-1) +
        AddMonoidAlgebra.single (0, -1) (-1) + AddMonoidAlgebra.single (0, -2) (-1) := by
  have hcells : (ofRowLens [2] (by decide)).cells = {(0, 0), (0, 1)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | r <;> simp; omega
  have hQ : boxPoly (ofRowLens [2] (by decide)) = laurentMonomial 0 0 + laurentMonomial 0 1 := by
    rw [boxPoly_def, hcells, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
  have hQb : dualBoxPoly (ofRowLens [2] (by decide)) =
      laurentMonomial 0 0 + laurentMonomial 0 (-1) := by
    rw [dualBoxPoly_def, hcells, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
  have hmul : ∀ a b c d : ℤ,
      laurentMonomial a b * laurentMonomial c d = laurentMonomial (a + c) (b + d) :=
    fun a b c d ↦ (laurentMonomial_add a c b d).symm
  rw [← neg_laurentMonomial_eq_single, ← neg_laurentMonomial_eq_single,
    ← neg_laurentMonomial_eq_single, ← neg_laurentMonomial_eq_single, edgeCharacterLaurent_def,
    mul_assoc (boxPoly _ * dualBoxPoly _), mul_assoc (boxPoly _ * dualBoxPoly _),
    corner_kernel_expanded, hQ, hQb]
  simp only [mul_add, add_mul, sub_eq_add_neg, neg_add, mul_neg, hmul]
  simp only [Int.reduceAdd, Int.reduceNeg]
  abel

/-- Equivariant edge character of $\lambda = (2, 1)$:
$F((2, 1)) = -r s^{-2} - 2 s^{-1} - 2 r^{-1} - r^{-2} s$. -/
theorem edgeCharacterLaurent_ofRowLens_two_one :
    edgeCharacterLaurent (ofRowLens [2, 1] (by decide)) =
      AddMonoidAlgebra.single (1, -2) (-1) + AddMonoidAlgebra.single (0, -1) (-2) +
        AddMonoidAlgebra.single (-1, 0) (-2) + AddMonoidAlgebra.single (-2, 1) (-1) := by
  have hcells : (ofRowLens [2, 1] (by decide)).cells = {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨r, c⟩; rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
    rcases r with _ | _ | r <;> simp; omega
  have hQ : boxPoly (ofRowLens [2, 1] (by decide)) =
      laurentMonomial 0 0 + laurentMonomial 0 1 + laurentMonomial 1 0 := by
    rw [boxPoly_def, hcells, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [add_assoc]
  have hQb : dualBoxPoly (ofRowLens [2, 1] (by decide)) =
      laurentMonomial 0 0 + laurentMonomial 0 (-1) + laurentMonomial (-1) 0 := by
    rw [dualBoxPoly_def, hcells, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [add_assoc]
  have hmul : ∀ a b c d : ℤ,
      laurentMonomial a b * laurentMonomial c d = laurentMonomial (a + c) (b + d) :=
    fun a b c d ↦ (laurentMonomial_add a c b d).symm
  rw [← neg_laurentMonomial_eq_single, ← neg_two_laurentMonomial_eq_single,
    ← neg_two_laurentMonomial_eq_single, ← neg_laurentMonomial_eq_single, edgeCharacterLaurent_def,
    mul_assoc (boxPoly _ * dualBoxPoly _), mul_assoc (boxPoly _ * dualBoxPoly _),
    corner_kernel_expanded, hQ, hQb]
  simp only [mul_add, add_mul, sub_eq_add_neg, neg_add, mul_neg, hmul]
  simp only [Int.reduceAdd, Int.reduceNeg]
  abel

/-- Explicit evaluation $w_{\mathrm{MNOP}}((2, 1); (2)) = 1/12 \in \mathbb{Q}$. -/
theorem equivariantEdgeMeasureWith_two_one_ofRowLens_two :
    equivariantEdgeMeasureWith (2 : ℚ) 1 (ofRowLens [2] (by decide)) = 1 / 12 := by
  rw [equivariantEdgeMeasureWith_def, edgeCharacterLaurent_ofRowLens_two,
    laurentSwapWith_four_single (2 : ℚ) 1 (-1, 1) (-1, 0) (0, -1) (0, -2) (-1) (-1) (-1) (-1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Explicit evaluation $w_{\mathrm{MNOP}}((2, 1); (2, 1)) = -1/80 \in \mathbb{Q}$. -/
theorem equivariantEdgeMeasureWith_two_one_ofRowLens_two_one :
    equivariantEdgeMeasureWith (2 : ℚ) 1 (ofRowLens [2, 1] (by decide)) = -1 / 80 := by
  rw [equivariantEdgeMeasureWith_def, edgeCharacterLaurent_ofRowLens_two_one,
    laurentSwapWith_four_single (2 : ℚ) 1 (1, -2) (0, -1) (-1, 0) (-2, 1) (-1) (-2) (-2) (-1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
  norm_num

/-- Counterexample in $\mathbb{Q}$ at $(u, v) = (2, 1)$ for $\lambda = (2, 1)$ and $\mu = (2)$:
the actual ratio $w_{\mathrm{MNOP}}(\lambda) / w_{\mathrm{MNOP}}(\mu)$ equals $-3/20$, whereas
the product of `printedEdgeRatioFactorWith` (from line 583 of `maincopy.tex`) evaluates to
$1/2 \neq -3/20$ (with all denominators nonzero). -/
theorem equivariantEdgeMeasureWith_div_ne_prod_printed_two_one :
    let lam := ofRowLens [2, 1] (by decide)
    let μ := ofRowLens [2] (by decide)
    equivariantEdgeMeasureWith (2 : ℚ) 1 lam / equivariantEdgeMeasureWith (2 : ℚ) 1 μ ≠
      ∏ k ∈ Finset.Icc 1 (cornerCount lam),
        printedEdgeRatioFactorWith (2 : ℚ) 1 lam (removedCornerIdx μ lam) k := by
  dsimp only
  have hm := two_one_cornerCount
  have hℓ := removedCornerIdx_two_two_one
  have hr1 : cornerRowZ (ofRowLens [2, 1] (by decide)) 1 = 1 :=
    congrArg Prod.fst two_one_corner_one
  have hc1 : cornerColZ (ofRowLens [2, 1] (by decide)) 1 = 0 :=
    congrArg Prod.snd two_one_corner_one
  have hr2 : cornerRowZ (ofRowLens [2, 1] (by decide)) 2 = 0 :=
    congrArg Prod.fst two_one_corner_two
  have hc2 : cornerColZ (ofRowLens [2, 1] (by decide)) 2 = 1 :=
    congrArg Prod.snd two_one_corner_two
  have hr3 : cornerRowZ (ofRowLens [2, 1] (by decide)) 3 = -1 := by
    simpa [hm] using cornerRowZ_succ_cornerCount (ofRowLens [2, 1] (by decide))
  rw [equivariantEdgeMeasureWith_two_one_ofRowLens_two,
    equivariantEdgeMeasureWith_two_one_ofRowLens_two_one, hm,
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [printedEdgeRatioFactorWith, edgeRatioFactorWith_def, hℓ, ite_true,
    show (2 : ℕ) ≠ 1 by decide, ite_false, hm, hr1, hc1, hr2, hc2, hr3]
  norm_num

/-- Counterexample in `EdgeParamField` $\mathbb{Q}(u, v)$ for $\lambda = (2, 1)$ and $\mu = (2)$:
$w_{\mathrm{MNOP}}(\lambda) / w_{\mathrm{MNOP}}(\mu)$ differs from the product of the verbatim
line 583 printed factors `printedEdgeRatioFactor`. -/
theorem equivariantEdgeMeasure_div_ne_prod_printed_two_one :
    let lam := ofRowLens [2, 1] (by decide)
    let μ := ofRowLens [2] (by decide)
    equivariantEdgeMeasure lam / equivariantEdgeMeasure μ ≠
      ∏ k ∈ Finset.Icc 1 (cornerCount lam), printedEdgeRatioFactor μ lam k := by
  dsimp only
  have hcard := card_two_add_one_eq_two_one
  have hle := two_le_two_one
  have hm := two_one_cornerCount
  have hℓ := removedCornerIdx_two_two_one
  have hr1 : cornerRowZ (ofRowLens [2, 1] (by decide)) 1 = 1 :=
    congrArg Prod.fst two_one_corner_one
  have hc1 : cornerColZ (ofRowLens [2, 1] (by decide)) 1 = 0 :=
    congrArg Prod.snd two_one_corner_one
  have hr2 : cornerRowZ (ofRowLens [2, 1] (by decide)) 2 = 0 :=
    congrArg Prod.fst two_one_corner_two
  have hc2 : cornerColZ (ofRowLens [2, 1] (by decide)) 2 = 1 :=
    congrArg Prod.snd two_one_corner_two
  have hr3 : cornerRowZ (ofRowLens [2, 1] (by decide)) 3 = -1 := by
    simpa [hm] using cornerRowZ_succ_cornerCount (ofRowLens [2, 1] (by decide))
  rw [equivariantEdgeMeasure_div_eq_prod hcard hle, hm,
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [edgeRatioFactor_def, printedEdgeRatioFactor, hℓ, edgeRatioFactorWith_def,
    printedEdgeRatioFactorWith, ite_true, show (2 : ℕ) ≠ 1 by decide, ite_false,
    hm, hr1, hc1, hr2, hc2, hr3]
  push_cast
  have hu : edgeParamU ≠ 0 := edgeParamU_ne_zero
  have hv : edgeParamV ≠ 0 := edgeParamV_ne_zero
  have huv1 : edgeParamU + edgeParamV ≠ 0 := by
    convert edgeParam_linear_ne_zero (a := 1) (b := -1) (by decide) using 1
    push_cast; ring
  have huv2 : edgeParamU + edgeParamV * 2 ≠ 0 := by
    convert edgeParam_linear_ne_zero (a := 1) (b := -2) (by decide) using 1
    push_cast; ring
  have huv3 : edgeParamU * 2 + edgeParamV ≠ 0 := by
    convert edgeParam_linear_ne_zero (a := 2) (b := -1) (by decide) using 1
    push_cast; ring
  have huv4 : edgeParamU - edgeParamV ≠ 0 := by
    convert edgeParam_linear_ne_zero (a := 1) (b := 1) (by decide) using 1
    push_cast; ring
  have huv5 : -edgeParamU + edgeParamV ≠ 0 := by
    convert edgeParam_linear_ne_zero (a := -1) (b := -1) (by decide) using 1
    push_cast; ring
  intro heq
  field_simp [hu, hv, huv1, huv2, huv3, huv4, huv5] at heq
  have hpoly2 :
      (2 : EdgeParamField) *
        (edgeParamV * (3 * edgeParamU ^ 2 + edgeParamU * edgeParamV - edgeParamV ^ 2)) = 0 := by
    linear_combination -heq
  have h2 : (2 : EdgeParamField) ≠ 0 := fun h ↦ by
    have h2u := edgeParam_linear_ne_zero (a := 2) (b := 0) (by decide)
    simp [h] at h2u
  have hpoly :
      edgeParamV * (3 * edgeParamU ^ 2 + edgeParamU * edgeParamV - edgeParamV ^ 2) = 0 :=
    (mul_eq_zero.mp hpoly2).resolve_left h2
  rcases mul_eq_zero.mp hpoly with hv0 | hquad
  · exact hv hv0
  · rw [edgeParamU_def, edgeParamV_def] at hquad
    let P : MvPolynomial (Fin 2) ℚ :=
      3 * MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 2
    have hmap : algebraMap (MvPolynomial (Fin 2) ℚ) EdgeParamField P = 0 := by
      dsimp only [P]
      rw [map_sub, map_add, map_mul, map_pow, map_pow, map_mul, map_ofNat]
      exact hquad
    have hP0 : P = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) EdgeParamField (by simpa using hmap)
    have heval :=
      congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (2 : ℚ) else 1)) hP0
    dsimp only [P] at heval
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, ite_true,
      Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false] at heval
    norm_num at heval

/-- Shared-carrier existential counterexample witnessing the omitted $+r^{-1} + s^{-1}$ terms in
`maincopy.tex` lines 609–615 on $\mu = (2) \subseteq \lambda = (2, 1)$. -/
theorem counterexample_mnopwr_printed_character_sum :
    ∃ μ lam : YoungDiagram,
      μ ≠ ⊥ ∧ μ.card + 1 = lam.card ∧ μ ≤ lam ∧
        edgeCharacterLaurent lam - edgeCharacterLaurent μ ≠
          (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
            laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
              (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) +
          (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
            laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
              (cornerColZ lam k - cornerColZ lam (removedCornerIdx μ lam))) -
          (∑ k ∈ Finset.Icc 1 (cornerCount lam + 1),
            laurentMonomial (cornerRowZ lam k - cornerRowZ lam (removedCornerIdx μ lam))
              (cornerColZ lam (k - 1) - cornerColZ lam (removedCornerIdx μ lam))) +
          (∑ k ∈ Finset.Icc 1 (removedCornerIdx μ lam - 1),
            laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
              (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) +
          (∑ k ∈ Finset.Icc (removedCornerIdx μ lam + 1) (cornerCount lam),
            laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam k - 1)
              (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) -
          (∑ k ∈ Finset.Icc 0 (cornerCount lam),
            laurentMonomial (cornerRowZ lam (removedCornerIdx μ lam) - cornerRowZ lam (k + 1) - 1)
              (cornerColZ lam (removedCornerIdx μ lam) - cornerColZ lam k - 1)) := by
  refine ⟨ofRowLens [2] (by decide), ofRowLens [2, 1] (by decide), ?_,
    card_two_add_one_eq_two_one, two_le_two_one,
    edgeCharacterLaurent_sub_ne_printed_sum card_two_add_one_eq_two_one two_le_two_one⟩
  intro hemp
  have hmem : (0, 0) ∈ ofRowLens [2] (by decide) := by
    rw [_root_.YoungDiagram.mem_ofRowLens]
    decide
  rw [hemp] at hmem
  exact _root_.YoungDiagram.notMem_bot _ hmem

/-- Shared-carrier existential counterexample witnessing directly on `equivariantEdgeMeasure` and
`edgeRatioFactor` that the printed $k = \ell$ formula in Proposition 5 (`maincopy.tex` line 583,
using $\rho_{m+1} = 0$, $\gamma_0 = 0$, and $-u v$) fails on $\mu = (2) \subseteq \lambda = (2, 1)$.
-/
theorem counterexample_mnopwr_printed_formula :
    ∃ μ lam : YoungDiagram,
      μ ≠ ⊥ ∧ μ.card + 1 = lam.card ∧ μ ≤ lam ∧
        equivariantEdgeMeasure lam / equivariantEdgeMeasure μ ≠
          ∏ k ∈ Finset.Icc 1 (cornerCount lam),
            if k = removedCornerIdx μ lam then
              (-edgeParamU * edgeParamV) /
                ((((cornerColZ lam k - cornerColZ lam (k - 1) : ℤ) : EdgeParamField) *
                    edgeParamV) *
                  (((cornerRowZ lam k - cornerRowZ lam (k + 1) - 1 : ℤ) : EdgeParamField) *
                      edgeParamU + edgeParamV) *
                  ((((cornerRowZ lam k : ℤ) : EdgeParamField) * edgeParamU -
                      ((cornerColZ lam k - cornerColZ lam (cornerCount lam) : ℤ) :
                          EdgeParamField) * edgeParamV) *
                    (((cornerRowZ lam k - cornerRowZ lam 1 - 1 : ℤ) : EdgeParamField) *
                        edgeParamU -
                      ((cornerColZ lam k - 1 : ℤ) : EdgeParamField) * edgeParamV)))
            else
              edgeRatioFactor μ lam k := by
  refine ⟨ofRowLens [2] (by decide), ofRowLens [2, 1] (by decide), ?_,
    card_two_add_one_eq_two_one, two_le_two_one, ?_⟩
  · intro hemp
    have hmem : (0, 0) ∈ ofRowLens [2] (by decide) := by
      rw [_root_.YoungDiagram.mem_ofRowLens]
      decide
    rw [hemp] at hmem
    exact _root_.YoungDiagram.notMem_bot _ hmem
  · intro heq
    apply equivariantEdgeMeasure_div_ne_prod_printed_two_one
    rw [heq]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [printedEdgeRatioFactor, printedEdgeRatioFactorWith, edgeRatioFactor_def]
    split_ifs with hk
    · subst hk
      rfl
    · rfl

end PrintedErratumCounterexample

end Papers.arxiv_2410_03912
