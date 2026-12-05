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

public import PaperLib.Combinatorics.SymmetricFunction.JackPlancherel.CornerInterlacing
public import PaperLib.Combinatorics.SymmetricFunction.JackPlancherel.Hooks

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Preliminaries on the Equivariant Edge Measure and Jack–Plancherel Measure

This module formalizes the definitions, algebraic preliminaries, and worked examples of the first
two sections of Kyla Pohl and Ben Young, *Jack combinatorics of the equivariant edge measure*
(`arXiv:2410.03912v1`, `maincopy.tex`):

1. **Canonical rational function parameters (`EdgeParamField`, `edgeParamU`, `edgeParamV`)**:
   the field $\mathbb{Q}(u, v) = \mathrm{Frac}(\mathbb{Q}[u, v])$ of rational functions in two
   formal torus parameters $u, v$, together with $\mathbb{Z}$-linear independence of $u$ and $v$.
2. **Corner Laurent polynomial and equivariant edge character (`edgeCharacterLaurent`)**:
   the corner polynomial expansion for $Q(\lambda)(1 - r)(1 - s)$, the bivariate Laurent character
   $$F(\lambda) = -Q(\lambda) - \frac{\overline{Q}(\lambda)}{r s}
     + \frac{Q(\lambda)\overline{Q}(\lambda)(1 - r)(1 - s)}{r s}$$
   in $\mathrm{AddMonoidAlgebra}\;\mathbb{Z}\;(\mathbb{Z} \times \mathbb{Z})$, the verification
   that $F(\lambda)$ has zero constant term for every Young diagram $\lambda$, and its single-box
   corner-erasure difference in terms of $C(\lambda)$ and $\overline{C}(\lambda)$.
3. **Swap operation and difference-to-quotient homomorphism (`laurentSwapWith`, `laurentSwap`)**:
   the formal multiplicative swap sending $\sum_{(i, j)} c_{i, j} r^i s^j$ to
   $\prod_{(i, j)} (i u - j v)^{c_{i, j}}$, nonvanishing on zero-constant-term Laurent polynomials,
   and the quotient identity $\mathrm{swap}(F - G) = \mathrm{swap}(F) / \mathrm{swap}(G)$ for
   Laurent polynomials $F, G$ without constant terms.
4. **Equivariant edge measure and Jack–Plancherel measure (`equivariantEdgeMeasure`,
   `jackPlancherelMeasure`)**:
   both parametric (`equivariantEdgeMeasureWith`, `jackPlancherelWeight`) and canonical
   $\mathbb{Q}(u, v)$-valued definitions of $w_{\mathrm{MNOP}}(\lambda) = \mathrm{swap}(F(\lambda))$
   and $w_{\mathrm{Jack}}(\lambda) = \bigl(\prod_{\square \in \lambda}
   h^*_\lambda(\square) h_*^\lambda(\square)\bigr)^{-1}$, their nonvanishing, and explicit
   evaluations on $\lambda = (3, 3, 1)$, $\mu = (3, 2)$, and $\nu = (1)$.

## Main declarations

- `EdgeParamField`, `edgeParamU`, `edgeParamV`,
  `edgeParam_linear_eq_zero_iff`, `edgeParam_linear_ne_zero`,
  `edgeParamU_ne_zero`, `edgeParamV_ne_zero`.
- `laurentMonomial_mul_inv`, `laurentMonomial_one_one_mul_inv`,
  `cornerPoly_eq_one_add_corners_sub_addables`,
  `cornerPoly_eq_one_add_sum_Icc_sub`.
- `edgeCharacterLaurent`, `edgeCharacterLaurent_bot`,
  `edgeCharacterLaurent_eq_mul_dualCornerPoly`,
  `edgeCharacterLaurent_eq_cornerPoly_mul`,
  `coeff_zero_zero_edgeCharacterLaurent`,
  `edgeCharacterLaurent_sub_erase_cornerPoly`.
- `laurentSwapWith`, `laurentSwapWith_zero`,
  `laurentSwapWith_single`, `laurentSwapWith_laurentMonomial`,
  `laurentSwapWith_neg`, `laurentSwapWith_ne_zero`,
  `laurentSwapWith_add`, `laurentSwapWith_sub`,
  `laurentSwapWith_sum`, `laurentSwapWith_sum_zsmul_laurentMonomial`,
  `laurentSwap`, `laurentSwap_zero`,
  `laurentSwap_laurentMonomial`, `laurentSwap_neg`,
  `laurentSwap_ne_zero`, `laurentSwap_add`,
  `laurentSwap_sub`, `laurentSwap_sum`,
  `laurentSwap_sum_zsmul_laurentMonomial`.
- `upperHookLength_eq_mul_jackParam`, `lowerHookLength_eq_mul_jackParam`,
  `jackPlancherelWeight_one_one_eq`,
  `isAddable_iff_outsideCornerCases`, `addables_eq_image_outsideCornerAt`,
  `existsUnique_removedCorner`, `existsUnique_removedCornerIdx`.
- `equivariantEdgeMeasureWith`, `equivariantEdgeMeasureWith_bot`,
  `equivariantEdgeMeasureWith_ne_zero`, `equivariantEdgeMeasureWith_div`,
  `equivariantEdgeMeasure`, `equivariantEdgeMeasure_bot`,
  `equivariantEdgeMeasure_ne_zero`, `equivariantEdgeMeasure_div`,
  `jackPlancherelMeasure`, `jackPlancherelMeasure_bot`,
  `jackPlancherelMeasure_ne_zero`.
- `cells_ofRowLens_three_three_one`,
  `corners_and_outsideCorners_ofRowLens_three_two`,
  `cornerPoly_ofRowLens_three_two`,
  `jackPlancherelMeasure_ofRowLens_three_two`,
  `edgeCharacterLaurent_ofRowLens_one`,
  `jackPlancherelMeasure_ofRowLens_one`,
  `equivariantEdgeMeasure_ofRowLens_one`.

## Source correspondence

Source file: `maincopy.tex` (`arXiv:2410.03912v1`):
- `\label{introductionmotivation}`, `\label{eq:jackplancherel}`:
  `EdgeParamField`, `edgeParamU`, `edgeParamV`,
  `edgeCharacterLaurent`, `coeff_zero_zero_edgeCharacterLaurent`,
  `laurentSwapWith`, `laurentSwapWith_sum_zsmul_laurentMonomial`,
  `laurentSwap`, `laurentSwap_sum_zsmul_laurentMonomial`,
  `equivariantEdgeMeasureWith`, `equivariantEdgeMeasure`,
  `jackPlancherelMeasure`.
- `\label{backgroundinfoandnotation}`, `\label{fig:exampleupperlowerhooklength}`:
  `upperHookLength_eq_mul_jackParam`, `lowerHookLength_eq_mul_jackParam`,
  `jackPlancherelWeight_one_one_eq`, `cells_ofRowLens_three_three_one`,
  `jackPlancherelMeasure_ofRowLens_three_two` (building on
  `YoungDiagram.upperHookLength`, `YoungDiagram.lowerHookLength`, and
  `YoungDiagram.jackPlancherelWeight`).
- `\label{corners}`, `\label{fig:examplecorners}`:
  `isAddable_iff_outsideCornerCases`, `addables_eq_image_outsideCornerAt`,
  `existsUnique_removedCorner`, `existsUnique_removedCornerIdx`, and
  `corners_and_outsideCorners_ofRowLens_three_two` (on ordered inside corners
  `YoungDiagram.cornerRowZ`, `YoungDiagram.cornerColZ` and outside corners
  `YoungDiagram.outsideCornerAt`).
- `\label{MNOPpreliminaries}`,
  `\label{fig:examplecornerpolycontributions}`:
  `cornerPoly_eq_one_add_corners_sub_addables`,
  `cornerPoly_eq_one_add_sum_Icc_sub`,
  `cornerPoly_ofRowLens_three_two`.
- `\label{quotientofswapsisswapofdifference}`:
  `laurentSwapWith_sub`, `laurentSwap_sub`.
- Single-box base case $\nu = (1)$ (`maincopy.tex` lines 682–689):
  `edgeCharacterLaurent_ofRowLens_one`,
  `jackPlancherelMeasure_ofRowLens_one`,
  `equivariantEdgeMeasure_ofRowLens_one`.

## Formalization notes

None in Sections 1.2–1.3 and Section 2; see `Papers/arxiv_2410_03912/README.md`
(`## Formalization Notes`) for Section 3 and Theorem 1.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_03912

open YoungDiagram PaperLib.YoungDiagram PaperLib.JackPlancherel

/-! ### 1. Canonical Rational Function Parameters $(u, v)$ -/

section EdgeParameters

/-- The canonical rational function field $\mathbb{Q}(u, v) = \mathrm{Frac}(\mathbb{Q}[u, v])$ in
the two formal equivariant torus parameters $u, v$. -/
abbrev EdgeParamField : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- First formal torus parameter $u = X_0$ in `EdgeParamField`. -/
noncomputable def edgeParamU : EdgeParamField :=
  algebraMap (MvPolynomial (Fin 2) ℚ) EdgeParamField (MvPolynomial.X 0)

/-- Second formal torus parameter $v = X_1$ in `EdgeParamField`. -/
noncomputable def edgeParamV : EdgeParamField :=
  algebraMap (MvPolynomial (Fin 2) ℚ) EdgeParamField (MvPolynomial.X 1)

/-- Defining equation for `edgeParamU`. -/
theorem edgeParamU_def :
    edgeParamU = algebraMap (MvPolynomial (Fin 2) ℚ) EdgeParamField (MvPolynomial.X 0) := by
  rfl

/-- Defining equation for `edgeParamV`. -/
theorem edgeParamV_def :
    edgeParamV = algebraMap (MvPolynomial (Fin 2) ℚ) EdgeParamField (MvPolynomial.X 1) := by
  rfl

/-- Over $\mathbb{Q}(u, v)$, an integer linear combination $a u - b v$ vanishes if and only if
$(a, b) = (0, 0)$. -/
@[simp, grind =]
theorem edgeParam_linear_eq_zero_iff (a b : ℤ) :
    (a : EdgeParamField) * edgeParamU - (b : EdgeParamField) * edgeParamV = 0 ↔
      (a, b) = (0, 0) := by
  rw [edgeParamU_def, edgeParamV_def]
  exact fractionRing_mvPolynomial_intCast_mul_X_sub_eq_zero_iff (K := ℚ) a b

/-- Every nonzero integer pair $(a, b) \neq (0, 0)$ yields a nonzero linear factor
$a u - b v \neq 0$ in `EdgeParamField`. -/
theorem edgeParam_linear_ne_zero {a b : ℤ} (h : (a, b) ≠ (0, 0)) :
    (a : EdgeParamField) * edgeParamU - (b : EdgeParamField) * edgeParamV ≠ 0 :=
  mt (edgeParam_linear_eq_zero_iff a b).mp h

/-- The formal parameter `edgeParamU` is nonzero in `EdgeParamField`. -/
@[simp]
theorem edgeParamU_ne_zero : edgeParamU ≠ 0 := by
  simpa using edgeParam_linear_ne_zero (a := 1) (b := 0) (by decide)

/-- The formal parameter `edgeParamV` is nonzero in `EdgeParamField`. -/
@[simp]
theorem edgeParamV_ne_zero : edgeParamV ≠ 0 := by
  simpa using edgeParam_linear_ne_zero (a := 0) (b := 1) (by decide)

end EdgeParameters

/-! ### 2. Corner Laurent Polynomial and Equivariant Edge Character $F(\lambda)$ -/

section EdgeCharacter

/-- Multiplicative inverse law $(r^i s^j)(r^{-i} s^{-j}) = 1$ in
`AddMonoidAlgebra ℤ (ℤ × ℤ)`. -/
theorem laurentMonomial_mul_inv (i j : ℤ) :
    laurentMonomial i j * laurentMonomial (-i) (-j) = 1 := by
  rw [← laurentMonomial_add, add_neg_cancel, add_neg_cancel, laurentMonomial_zero_zero]

/-- `laurentMonomial (-1) (-1)` is the exact multiplicative inverse $(r s)^{-1}$ of
`laurentMonomial 1 1` in `AddMonoidAlgebra ℤ (ℤ × ℤ)`. -/
theorem laurentMonomial_one_one_mul_inv :
    laurentMonomial 1 1 * laurentMonomial (-1) (-1) = 1 :=
  laurentMonomial_mul_inv 1 1

/-- Paper-level corner Laurent polynomial expansion over `lam.corners` and `lam.addables`:
$$Q(\lambda)(1 - r)(1 - s) = 1 + \sum_{(i, j) \in \mathcal{C}(\lambda)} r^{i+1} s^{j+1}
  - \sum_{(i, j) \in \mathcal{A}(\lambda)} r^i s^j.$$ -/
theorem cornerPoly_eq_one_add_corners_sub_addables (lam : YoungDiagram) :
    boxPoly lam * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) =
      1 + (∑ c ∈ lam.corners, laurentMonomial ((c.1 : ℤ) + 1) ((c.2 : ℤ) + 1)) -
        (∑ c ∈ lam.addables, laurentMonomial (c.1 : ℤ) (c.2 : ℤ)) := by
  rw [← cornerPoly_def, cornerPoly_eq_corners_sub_addables]

/-- Paper-level corner Laurent polynomial expansion indexed by ordered corners
$(\rho_1, \gamma_1), \dots, (\rho_m, \gamma_m)$ with sentinels $\rho_{m+1} = \gamma_0 = -1$:
$$Q(\lambda)(1 - r)(1 - s) = 1 + \sum_{k=1}^m r^{\rho_k + 1} s^{\gamma_k + 1}
  - \sum_{k=1}^{m+1} r^{\rho_k + 1} s^{\gamma_{k-1} + 1}.$$ -/
theorem cornerPoly_eq_one_add_sum_Icc_sub (lam : YoungDiagram) :
    boxPoly lam * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) =
      1 + (∑ k ∈ Finset.Icc 1 (cornerCount lam),
          laurentMonomial (cornerRowZ lam k + 1) (cornerColZ lam k + 1)) -
        (∑ k ∈ Finset.Icc 1 (cornerCount lam + 1),
          laurentMonomial (cornerRowZ lam k + 1) (cornerColZ lam (k - 1) + 1)) := by
  rw [← cornerPoly_def, cornerPoly_eq_sum_Icc]

/-- The **equivariant edge character** Laurent polynomial
$$F(\mu) = -Q(\mu) - \frac{\overline{Q}(\mu)}{r s}
  + \frac{Q(\mu)\overline{Q}(\mu)(1 - r)(1 - s)}{r s}$$
of a Young diagram `μ` in `AddMonoidAlgebra ℤ (ℤ × ℤ)`. -/
noncomputable def edgeCharacterLaurent (μ : YoungDiagram) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  -boxPoly μ - dualBoxPoly μ * laurentMonomial (-1) (-1) +
    boxPoly μ * dualBoxPoly μ * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) *
      laurentMonomial (-1) (-1)

/-- Defining equation for `edgeCharacterLaurent`. -/
theorem edgeCharacterLaurent_def (μ : YoungDiagram) :
    edgeCharacterLaurent μ =
      -boxPoly μ - dualBoxPoly μ * laurentMonomial (-1) (-1) +
        boxPoly μ * dualBoxPoly μ * (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) *
          laurentMonomial (-1) (-1) := by
  rfl

/-- The equivariant edge character of the empty Young diagram `⊥` is `0`. -/
@[simp, grind =]
theorem edgeCharacterLaurent_bot : edgeCharacterLaurent ⊥ = 0 := by
  simp [edgeCharacterLaurent_def]

/-- Rewriting $F(\mu) = -Q(\mu) - \overline{Q}(\mu)(rs)^{-1} + Q(\mu)\overline{C}(\mu)$. -/
theorem edgeCharacterLaurent_eq_mul_dualCornerPoly (μ : YoungDiagram) :
    edgeCharacterLaurent μ =
      -boxPoly μ - dualBoxPoly μ * laurentMonomial (-1) (-1) + boxPoly μ * dualCornerPoly μ := by
  rw [edgeCharacterLaurent_def, dualCornerPoly_eq_mul_inv]
  ring

/-- Rewriting $F(\mu) = -Q(\mu) - \overline{Q}(\mu)(rs)^{-1} + C(\mu)\overline{Q}(\mu)(rs)^{-1}$. -/
theorem edgeCharacterLaurent_eq_cornerPoly_mul (μ : YoungDiagram) :
    edgeCharacterLaurent μ =
      -boxPoly μ - dualBoxPoly μ * laurentMonomial (-1) (-1) +
        cornerPoly μ * dualBoxPoly μ * laurentMonomial (-1) (-1) := by
  rw [edgeCharacterLaurent_def, cornerPoly_def]
  ring

/-- Every Young diagram `μ` has zero constant term `(0, 0)` in its equivariant edge character
`edgeCharacterLaurent μ`, ensuring that the multiplicative swap operation is well-defined on
$F(\mu)$. -/
@[simp, grind =]
theorem coeff_zero_zero_edgeCharacterLaurent (μ : YoungDiagram) :
    (edgeCharacterLaurent μ).coeff (0, 0) = 0 := by
  have halg : edgeCharacterLaurent μ =
      -dualBoxPoly μ * laurentMonomial (-1) (-1) + boxPoly μ * (dualCornerPoly μ - 1) := by
    rw [edgeCharacterLaurent_eq_mul_dualCornerPoly]; ring
  have h1 : (dualBoxPoly μ * laurentMonomial (-1) (-1)).coeff (0, 0) = 0 := by
    rw [dualBoxPoly_def, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [← laurentMonomial_add, coeff_laurentMonomial]
    exact ite_eq_right fun h ↦ by have := congrArg Prod.fst h; dsimp only at this; omega
  have h2 : (boxPoly μ * (dualCornerPoly μ - 1)).coeff (0, 0) = 0 := by
    have hdc : dualCornerPoly μ - 1 =
        (∑ d ∈ μ.corners, laurentMonomial (-((d.1 : ℤ) + 1)) (-((d.2 : ℤ) + 1))) -
          (∑ a ∈ μ.addables, laurentMonomial (-(a.1 : ℤ)) (-(a.2 : ℤ))) := by
      rw [dualCornerPoly_eq_corners_sub_addables]; ring
    rw [hdc, mul_sub, boxPoly_def, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hcorners :
        ((∑ c ∈ μ.cells, laurentMonomial (c.1 : ℤ) (c.2 : ℤ)) *
          ∑ d ∈ μ.corners, laurentMonomial (-((d.1 : ℤ) + 1)) (-((d.2 : ℤ) + 1))).coeff (0, 0) =
          0 := by
      rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [← laurentMonomial_add, coeff_laurentMonomial]
      refine ite_eq_right fun heq ↦ (mem_corners.mp hd).below_notMem ?_
      have h1' := congrArg Prod.fst heq
      have h2' := congrArg Prod.snd heq
      dsimp only at h1' h2'
      rw [_root_.YoungDiagram.mem_cells] at hc
      exact μ.up_left_mem (by omega) (by omega) hc
    have haddables :
        ((∑ c ∈ μ.cells, laurentMonomial (c.1 : ℤ) (c.2 : ℤ)) *
          ∑ a ∈ μ.addables, laurentMonomial (-(a.1 : ℤ)) (-(a.2 : ℤ))).coeff (0, 0) = 0 := by
      rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [← laurentMonomial_add, coeff_laurentMonomial]
      refine ite_eq_right fun heq ↦ (mem_addables.mp ha).notMem ?_
      have h1' := congrArg Prod.fst heq
      have h2' := congrArg Prod.snd heq
      dsimp only at h1' h2'
      have hca : c = a := Prod.ext (by omega) (by omega)
      rw [_root_.YoungDiagram.mem_cells] at hc
      exact hca ▸ hc
    rw [hcorners, haddables, sub_self]
  rw [halg, neg_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply, Finsupp.neg_apply, h1, h2, neg_zero, add_zero]

/-- Single-corner erasure formula for the equivariant edge character in terms of the corner
polynomials $C(\mu)$ and $\overline{C}(\mu)$: for any inside corner `c` of `μ`,
$$F(\mu) - F(\mu \setminus \{c\}) =
  -r^{c_1} s^{c_2} - r^{-c_1 - 1} s^{-c_2 - 1}
  + r^{-c_1 - 1} s^{-c_2 - 1} C(\mu) + r^{c_1} s^{c_2} \overline{C}(\mu)
  - \frac{(1 - r)(1 - s)}{r s}.$$ -/
theorem IsCorner.edgeCharacterLaurent_sub_erase_cornerPoly {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : μ.IsCorner c) :
    edgeCharacterLaurent μ - edgeCharacterLaurent (μ.erase c) =
      -laurentMonomial (c.1 : ℤ) (c.2 : ℤ) -
        laurentMonomial (-(c.1 : ℤ) - 1) (-(c.2 : ℤ) - 1) +
        laurentMonomial (-(c.1 : ℤ) - 1) (-(c.2 : ℤ) - 1) * cornerPoly μ +
        laurentMonomial (c.1 : ℤ) (c.2 : ℤ) * dualCornerPoly μ -
        (1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) * laurentMonomial (-1) (-1) := by
  have hQ : boxPoly μ = boxPoly (μ.erase c) + laurentMonomial (c.1 : ℤ) (c.2 : ℤ) := by
    rw [boxPoly_def, boxPoly_def, hc.cells_erase, add_comm, ← Finset.add_sum_erase _ _ hc.mem]
  have hQb : dualBoxPoly μ =
      dualBoxPoly (μ.erase c) + laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ)) := by
    rw [dualBoxPoly_def, dualBoxPoly_def, hc.cells_erase, add_comm,
      ← Finset.add_sum_erase _ _ hc.mem]
  have hRinv :
      laurentMonomial (c.1 : ℤ) (c.2 : ℤ) * laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ)) = 1 :=
    laurentMonomial_mul_inv (c.1 : ℤ) (c.2 : ℤ)
  have hshift :
      laurentMonomial (-(c.1 : ℤ) - 1) (-(c.2 : ℤ) - 1) =
        laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ)) * laurentMonomial (-1) (-1) := by
    simpa [sub_eq_add_neg] using laurentMonomial_add (-(c.1 : ℤ)) (-1) (-(c.2 : ℤ)) (-1)
  rw [edgeCharacterLaurent_def, edgeCharacterLaurent_def, cornerPoly_def,
    dualCornerPoly_eq_mul_inv, hshift]
  have hQe : boxPoly (μ.erase c) = boxPoly μ - laurentMonomial (c.1 : ℤ) (c.2 : ℤ) :=
    eq_sub_of_add_eq hQ.symm
  have hQbe : dualBoxPoly (μ.erase c) =
      dualBoxPoly μ - laurentMonomial (-(c.1 : ℤ)) (-(c.2 : ℤ)) :=
    eq_sub_of_add_eq hQb.symm
  rw [hQe, hQbe]
  linear_combination
    -(1 - laurentMonomial 1 0) * (1 - laurentMonomial 0 1) * laurentMonomial (-1) (-1) * hRinv

end EdgeCharacter

/-! ### 3. Swap Operation and Difference-to-Quotient Identity -/

section SwapOperation

/-- A Laurent monomial `laurentMonomial i j` has zero constant term whenever `(i, j) ≠ (0, 0)`. -/
theorem coeff_zero_zero_laurentMonomial_of_ne {i j : ℤ} (h : (i, j) ≠ (0, 0)) :
    (laurentMonomial i j).coeff (0, 0) = 0 := by
  rw [coeff_laurentMonomial]
  exact ite_eq_right h.symm

/-- A finite sum of Laurent monomials with nonzero exponent pairs has zero constant term. -/
theorem coeff_zero_zero_sum_laurentMonomial {ι : Type*} {s : Finset ι} {f g : ι → ℤ}
    (h : ∀ x ∈ s, (f x, g x) ≠ (0, 0)) :
    (∑ x ∈ s, laurentMonomial (f x) (g x)).coeff (0, 0) = 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_eq_zero fun x hx ↦ coeff_zero_zero_laurentMonomial_of_ne (h x hx)

section ParametricSwap

variable {K : Type*} [Field K]

/-- Parametric multiplicative **swap** operation sending a bivariate Laurent polynomial
$G = \sum_{(i, j)} c_{i, j} r^i s^j$ to
$$\mathrm{laurentSwapWith}\;u\;v\;G = \prod_{p \in \mathrm{supp}(G)} (p_1 u - p_2 v)^{c_p}$$
in a field `K`. -/
noncomputable def laurentSwapWith (u v : K) (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) : K :=
  ∏ p ∈ G.coeff.support, ((p.1 : K) * u - (p.2 : K) * v) ^ (G.coeff p)

/-- Defining equation for `laurentSwapWith`. -/
theorem laurentSwapWith_def (u v : K) (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentSwapWith u v G =
      ∏ p ∈ G.coeff.support, ((p.1 : K) * u - (p.2 : K) * v) ^ (G.coeff p) := by
  rfl

private lemma laurentSwapWith_eq_finsuppProd (u v : K) (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentSwapWith u v G =
      G.coeff.prod (fun p c ↦ ((p.1 : K) * u - (p.2 : K) * v) ^ c) := rfl

/-- The parametric swap of the zero Laurent polynomial is `1`. -/
@[simp, grind =]
theorem laurentSwapWith_zero (u v : K) : laurentSwapWith u v 0 = 1 := by
  simp [laurentSwapWith_def]

/-- Parametric swap of a single term `AddMonoidAlgebra.single p c`. -/
theorem laurentSwapWith_single (u v : K) (p : ℤ × ℤ) (c : ℤ) :
    laurentSwapWith u v (AddMonoidAlgebra.single p c) =
      ((p.1 : K) * u - (p.2 : K) * v) ^ c := by
  rw [laurentSwapWith_eq_finsuppProd, AddMonoidAlgebra.coeff_single]
  exact Finsupp.prod_single_index (zpow_zero _)

/-- Parametric swap of a bivariate Laurent monomial `laurentMonomial i j`. -/
theorem laurentSwapWith_laurentMonomial (u v : K) (i j : ℤ) :
    laurentSwapWith u v (laurentMonomial i j) = (i : K) * u - (j : K) * v := by
  rw [laurentMonomial_def, laurentSwapWith_single, zpow_one]

/-- Parametric swap of `-G` equals the multiplicative inverse of the swap of `G`. -/
@[simp, grind =]
theorem laurentSwapWith_neg (u v : K) (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentSwapWith u v (-G) = (laurentSwapWith u v G)⁻¹ := by
  rw [laurentSwapWith_eq_finsuppProd, AddMonoidAlgebra.coeff_neg,
    Finsupp.prod_neg_index (fun _ ↦ zpow_zero _), laurentSwapWith_def, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ zpow_neg _ _

/-- Under $\mathbb{Z}$-linear independence of `u` and `v`, the parametric swap of any Laurent
polynomial `G` with zero constant term is nonzero. -/
theorem laurentSwapWith_ne_zero {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {G : AddMonoidAlgebra ℤ (ℤ × ℤ)} (hG : G.coeff (0, 0) = 0) :
    laurentSwapWith u v G ≠ 0 := by
  rw [laurentSwapWith_def]
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ zpow_ne_zero _ (huv p.1 p.2 ?_)
  intro hp0
  have hp' : p = (0, 0) := by cases p; exact hp0
  exact Finsupp.mem_support_iff.mp hp (hp' ▸ hG)

/-- Under $\mathbb{Z}$-linear independence of `u` and `v`, `laurentSwapWith u v` sends sums of
zero-constant-term Laurent polynomials to products. -/
theorem laurentSwapWith_add {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {F G : AddMonoidAlgebra ℤ (ℤ × ℤ)} (hF : F.coeff (0, 0) = 0) (hG : G.coeff (0, 0) = 0) :
    laurentSwapWith u v (F + G) = laurentSwapWith u v F * laurentSwapWith u v G := by
  rw [laurentSwapWith_eq_finsuppProd, laurentSwapWith_eq_finsuppProd,
    laurentSwapWith_eq_finsuppProd, AddMonoidAlgebra.coeff_add]
  refine Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) fun p hp b₁ b₂ ↦ zpow_add₀ (huv p.1 p.2 ?_)
    b₁ b₂
  intro hp0
  have hp' : p = (0, 0) := by cases p; exact hp0
  subst hp'
  rcases Finset.mem_union.mp hp with hpF | hpG
  · exact Finsupp.mem_support_iff.mp hpF hF
  · exact Finsupp.mem_support_iff.mp hpG hG

/-- **Quotient of swaps is swap of difference (parametric field form)**: under
$\mathbb{Z}$-linear independence of `u` and `v`, for any bivariate Laurent polynomials `F` and `G`
with zero constant terms,
$$\mathrm{swap}_{u, v}(F - G) = \frac{\mathrm{swap}_{u, v}(F)}{\mathrm{swap}_{u, v}(G)}.$$ -/
theorem laurentSwapWith_sub {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    {F G : AddMonoidAlgebra ℤ (ℤ × ℤ)} (hF : F.coeff (0, 0) = 0) (hG : G.coeff (0, 0) = 0) :
    laurentSwapWith u v (F - G) = laurentSwapWith u v F / laurentSwapWith u v G := by
  have hGneg : (-G).coeff (0, 0) = 0 := by simp [hG]
  rw [sub_eq_add_neg, laurentSwapWith_add huv hF hGneg, laurentSwapWith_neg, div_eq_mul_inv]

/-- Finite-sum multiplicativity of `laurentSwapWith` on families of zero-constant-term Laurent
polynomials. -/
theorem laurentSwapWith_sum {ι : Type*} {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (s : Finset ι) (f : ι → AddMonoidAlgebra ℤ (ℤ × ℤ))
    (hf : ∀ x ∈ s, (f x).coeff (0, 0) = 0) :
    laurentSwapWith u v (∑ x ∈ s, f x) = ∏ x ∈ s, laurentSwapWith u v (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfa : (f a).coeff (0, 0) = 0 := hf a (Finset.mem_insert_self a t)
    have hft : ∀ x ∈ t, (f x).coeff (0, 0) = 0 :=
      fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hsum0 : (∑ x ∈ t, f x).coeff (0, 0) = 0 := by
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      exact Finset.sum_eq_zero hft
    rw [Finset.sum_insert hat, Finset.prod_insert hat, laurentSwapWith_add huv hfa hsum0, ih hft]

/-- Parametric swap of a finite sum of Laurent monomials with nonzero exponent pairs. -/
theorem laurentSwapWith_sum_laurentMonomial {ι : Type*} {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (s : Finset ι) (f g : ι → ℤ) (h : ∀ x ∈ s, (f x, g x) ≠ (0, 0)) :
    laurentSwapWith u v (∑ x ∈ s, laurentMonomial (f x) (g x)) =
      ∏ x ∈ s, ((f x : K) * u - (g x : K) * v) := by
  rw [laurentSwapWith_sum huv s _ (fun x hx ↦ coeff_zero_zero_laurentMonomial_of_ne (h x hx))]
  exact Finset.prod_congr rfl fun _ _ ↦ laurentSwapWith_laurentMonomial u v _ _

/-- **Swap formula over an arbitrary finite index set (`\label{eqn:swaperation}`, parametric field
form)**: for any finite exponent set `A : Finset (ℤ × ℤ)` and integer coefficients
`c : ℤ × ℤ → ℤ`,
$$\mathrm{swap}_{u, v}\!\left(\sum_{(i, j) \in A} c_{i, j} r^i s^j\right) =
  \prod_{(i, j) \in A} (i u - j v)^{c_{i, j}}.$$ -/
theorem laurentSwapWith_sum_zsmul_laurentMonomial (u v : K)
    (A : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℤ) :
    laurentSwapWith u v (∑ p ∈ A, c p • laurentMonomial p.1 p.2) =
      ∏ p ∈ A, ((p.1 : K) * u - (p.2 : K) * v) ^ (c p) := by
  set G : AddMonoidAlgebra ℤ (ℤ × ℤ) := ∑ p ∈ A, c p • laurentMonomial p.1 p.2
  have hcoeff : ∀ q : ℤ × ℤ, G.coeff q = if q ∈ A then c q else 0 := by
    intro q
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    have hterm : ∀ p : ℤ × ℤ,
        (c p • laurentMonomial p.1 p.2).coeff q = if q = p then c p else 0 := by
      intro p
      let coeffAtQ : AddMonoidAlgebra ℤ (ℤ × ℤ) →+ ℤ :=
        { toFun := fun x ↦ x.coeff q
          map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      have hsmul :
          (c p • laurentMonomial p.1 p.2).coeff q =
            c p • (laurentMonomial p.1 p.2).coeff (q.1, q.2) :=
        map_zsmul coeffAtQ (c p) (laurentMonomial p.1 p.2)
      rw [hsmul, coeff_laurentMonomial]
      by_cases hqp : q = p <;> simp [hqp]
    simp_rw [hterm]
    by_cases hq : q ∈ A
    · rw [ite_eq_left hq, Finset.sum_eq_single q
        (fun p _ hpq ↦ ite_eq_right (Ne.symm hpq))
        (fun hnot ↦ False.elim (hnot hq)), ite_eq_left rfl]
    · rw [ite_eq_right hq]
      exact Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun (hqp : q = p) ↦ hq (hqp ▸ hp)
  have hsub : G.coeff.support ⊆ A := by
    intro q hq
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hq (by rw [hcoeff q, ite_eq_right hnot])
  rw [laurentSwapWith_def, Finset.prod_subset hsub (fun p _ hpnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hpnot, zpow_zero])]
  exact Finset.prod_congr rfl fun p hp ↦ by rw [hcoeff p, ite_eq_left hp]

end ParametricSwap

/-- Canonical multiplicative **swap** operation in $\mathbb{Q}(u, v)$ sending
$G = \sum_{(i, j)} c_{i, j} r^i s^j$ to $\prod_{(i, j)} (i u - j v)^{c_{i, j}}$. -/
noncomputable def laurentSwap (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) : EdgeParamField :=
  laurentSwapWith edgeParamU edgeParamV G

/-- Defining equation for `laurentSwap`. -/
theorem laurentSwap_def (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentSwap G = laurentSwapWith edgeParamU edgeParamV G := by
  rfl

/-- The canonical swap of the zero Laurent polynomial is `1`. -/
@[simp, grind =]
theorem laurentSwap_zero : laurentSwap 0 = 1 := by
  simp [laurentSwap_def]

/-- Canonical swap of a single term `AddMonoidAlgebra.single p c`. -/
theorem laurentSwap_single (p : ℤ × ℤ) (c : ℤ) :
    laurentSwap (AddMonoidAlgebra.single p c) =
      ((p.1 : EdgeParamField) * edgeParamU - (p.2 : EdgeParamField) * edgeParamV) ^ c :=
  laurentSwapWith_single edgeParamU edgeParamV p c

/-- Canonical swap of a bivariate Laurent monomial `laurentMonomial i j`. -/
theorem laurentSwap_laurentMonomial (i j : ℤ) :
    laurentSwap (laurentMonomial i j) =
      (i : EdgeParamField) * edgeParamU - (j : EdgeParamField) * edgeParamV :=
  laurentSwapWith_laurentMonomial edgeParamU edgeParamV i j

/-- Canonical swap of `-G` equals `(laurentSwap G)⁻¹`. -/
@[simp, grind =]
theorem laurentSwap_neg (G : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentSwap (-G) = (laurentSwap G)⁻¹ :=
  laurentSwapWith_neg edgeParamU edgeParamV G

/-- Every Laurent polynomial `G` with zero constant term has nonzero swap in `EdgeParamField`. -/
theorem laurentSwap_ne_zero {G : AddMonoidAlgebra ℤ (ℤ × ℤ)} (hG : G.coeff (0, 0) = 0) :
    laurentSwap G ≠ 0 :=
  laurentSwapWith_ne_zero (fun _ _ h ↦ edgeParam_linear_ne_zero h) hG

/-- Multiplicativity of `laurentSwap` on sums of zero-constant-term Laurent polynomials. -/
theorem laurentSwap_add {F G : AddMonoidAlgebra ℤ (ℤ × ℤ)}
    (hF : F.coeff (0, 0) = 0) (hG : G.coeff (0, 0) = 0) :
    laurentSwap (F + G) = laurentSwap F * laurentSwap G :=
  laurentSwapWith_add (fun _ _ h ↦ edgeParam_linear_ne_zero h) hF hG

/-- **Quotient of swaps is swap of difference**: for bivariate Laurent polynomials `F` and `G`
with no constant terms,
$$\mathrm{swap}(F - G) = \frac{\mathrm{swap}(F)}{\mathrm{swap}(G)}.$$ -/
theorem laurentSwap_sub {F G : AddMonoidAlgebra ℤ (ℤ × ℤ)}
    (hF : F.coeff (0, 0) = 0) (hG : G.coeff (0, 0) = 0) :
    laurentSwap (F - G) = laurentSwap F / laurentSwap G :=
  laurentSwapWith_sub (fun _ _ h ↦ edgeParam_linear_ne_zero h) hF hG

/-- Finite-sum multiplicativity of `laurentSwap` on families of zero-constant-term Laurent
polynomials. -/
theorem laurentSwap_sum {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra ℤ (ℤ × ℤ))
    (hf : ∀ x ∈ s, (f x).coeff (0, 0) = 0) :
    laurentSwap (∑ x ∈ s, f x) = ∏ x ∈ s, laurentSwap (f x) :=
  laurentSwapWith_sum (fun _ _ h ↦ edgeParam_linear_ne_zero h) s f hf

/-- Canonical swap of a finite sum of Laurent monomials with nonzero exponent pairs. -/
theorem laurentSwap_sum_laurentMonomial {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ x ∈ s, (f x, g x) ≠ (0, 0)) :
    laurentSwap (∑ x ∈ s, laurentMonomial (f x) (g x)) =
      ∏ x ∈ s, ((f x : EdgeParamField) * edgeParamU - (g x : EdgeParamField) * edgeParamV) :=
  laurentSwapWith_sum_laurentMonomial (fun _ _ hne ↦ edgeParam_linear_ne_zero hne) s f g h

/-- **Swap formula over an arbitrary finite index set**: for any
`A : Finset (ℤ × ℤ)` and `c : ℤ × ℤ → ℤ`,
$$\mathrm{swap}\!\left(\sum_{(i, j) \in A} c_{i, j} r^i s^j\right) =
  \prod_{(i, j) \in A} (i u - j v)^{c_{i, j}}.$$ -/
theorem laurentSwap_sum_zsmul_laurentMonomial
    (A : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℤ) :
    laurentSwap (∑ p ∈ A, c p • laurentMonomial p.1 p.2) =
      ∏ p ∈ A, ((p.1 : EdgeParamField) * edgeParamU -
        (p.2 : EdgeParamField) * edgeParamV) ^ (c p) :=
  laurentSwapWith_sum_zsmul_laurentMonomial edgeParamU edgeParamV A c

end SwapOperation

/-! ### 4. Hook Homogenization, Outside Corners, and Unique Corner Removal -/

section HookAndCornerProperties

/-- Homogenization of Stanley's upper Jack hook length (`maincopy.tex` line 194) with Jack
parameter $\alpha = v / u$: when `u ≠ 0`,
$$h^*_\mu(\square) = u \bigl(\ell_\mu(\square) + (v / u)(a_\mu(\square) + 1)\bigr).$$ -/
theorem upperHookLength_eq_mul_jackParam {K : Type*} [Field K] {u v : K} (hu : u ≠ 0)
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    upperHookLength u v μ c =
      u * ((μ.legLength c : K) + (v / u) * ((μ.armLength c + 1 : ℕ) : K)) := by
  rw [upperHookLength_def, mul_add, ← mul_assoc, mul_div_cancel₀ _ hu]

/-- Homogenization of Stanley's lower Jack hook length (`maincopy.tex` line 194) with Jack
parameter $\alpha = v / u$: when `u ≠ 0`,
$$h_*^\mu(\square) = u \bigl((1 + \ell_\mu(\square)) + (v / u) a_\mu(\square)\bigr).$$ -/
theorem lowerHookLength_eq_mul_jackParam {K : Type*} [Field K] {u v : K} (hu : u ≠ 0)
    (μ : YoungDiagram) (c : ℕ × ℕ) :
    lowerHookLength u v μ c =
      u * (((μ.legLength c + 1 : ℕ) : K) + (v / u) * (μ.armLength c : K)) := by
  rw [lowerHookLength_def, mul_add, ← mul_assoc, mul_div_cancel₀ _ hu]

/-- Specialization of `jackPlancherelWeight` at `(1, 1)` to ordinary Plancherel weight
$\bigl(\prod_{\square \in \mu} h_\mu(\square)^2\bigr)^{-1}$ (`maincopy.tex` line 194). -/
theorem jackPlancherelWeight_one_one_eq {F : Type*} [Semifield F] (μ : YoungDiagram) :
    jackPlancherelWeight (1 : F) 1 μ = ((∏ c ∈ μ.cells, (μ.hookLength c : F)) ^ 2)⁻¹ :=
  jackPlancherelWeight_one_one μ

/-- Zero-indexed three-case characterization of outside corners (`maincopy.tex` lines 225–230):
a cell `(i, j)` is an outside (addable) corner of `lam` if and only if `(i, j) ∉ lam` and either
both `(i - 1, j)` and `(i, j - 1)` lie in `lam` (with `1 ≤ i` and `1 ≤ j`), or
`(i, j) = (0, lam.rowLen 0)`, or `(i, j) = (lam.colLen 0, 0)`. -/
theorem isAddable_iff_outsideCornerCases (lam : YoungDiagram) (i j : ℕ) :
    lam.IsAddable (i, j) ↔
      (i, j) ∉ lam ∧
        ((1 ≤ i ∧ 1 ≤ j ∧ (i - 1, j) ∈ lam ∧ (i, j - 1) ∈ lam) ∨
          (i, j) = (0, lam.rowLen 0) ∨
          (i, j) = (lam.colLen 0, 0)) := by
  constructor
  · intro h
    refine ⟨h.notMem, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inr (Or.inl (Prod.ext rfl h.snd_eq_rowLen))
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact Or.inr (Or.inr (Prod.ext h.fst_eq_colLen rfl))
      · exact Or.inl ⟨hi, hj,
          h.mem_above (i := i - 1) (by omega),
          h.mem_left (j := j - 1) (by omega)⟩
  · rintro ⟨hnot, hcases⟩
    rw [isAddable_def]
    refine ⟨hnot, fun d hd ↦ ?_⟩
    rcases hcases with ⟨hi, hj, habove, hleft⟩ | heq0 | heqc0
    · rcases Prod.lt_iff.mp hd with ⟨hlt1, hle2⟩ | ⟨hle1, hlt2⟩
      · exact lam.up_left_mem (by omega) hle2 habove
      · exact lam.up_left_mem hle1 (by omega) hleft
    · rw [heq0] at hd
      have hd0 : d.1 = 0 ∧ d.2 < lam.rowLen 0 := by
        rcases Prod.lt_iff.mp hd with ⟨hlt1, _⟩ | ⟨hle1, hlt2⟩
        · omega
        · dsimp only at hle1 hlt2
          exact ⟨by omega, hlt2⟩
      have hmem0 : (0, d.2) ∈ lam := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hd0.2
      have hd_eq : (0, d.2) = d := Prod.ext hd0.1.symm rfl
      exact hd_eq ▸ hmem0
    · rw [heqc0] at hd
      have hd0 : d.1 < lam.colLen 0 ∧ d.2 = 0 := by
        rcases Prod.lt_iff.mp hd with ⟨hlt1, hle2⟩ | ⟨_, hlt2⟩
        · dsimp only at hlt1 hle2
          exact ⟨hlt1, by omega⟩
        · omega
      have hmem0 : (d.1, 0) ∈ lam := _root_.YoungDiagram.mem_iff_lt_colLen.mpr hd0.1
      have hd_eq : (d.1, 0) = d := Prod.ext rfl hd0.2.symm
      exact hd_eq ▸ hmem0

/-- Parametrization of all outside corners of `lam` as
$(\rho_1 + 1, 0), (\rho_2 + 1, \gamma_1 + 1), \dots, (0, \gamma_m + 1)$ (`maincopy.tex` line 238).
-/
theorem addables_eq_image_outsideCornerAt (lam : YoungDiagram) :
    (Finset.Icc 1 (cornerCount lam + 1)).image (outsideCornerAt lam) = lam.addables :=
  image_outsideCornerAt_Icc lam

/-- **Unique single-box corner removal (`∃!`, cell form)**: for Young diagrams `μ ≤ lam` with
`μ.card + 1 = lam.card`, there exists a unique inside corner `c` of `lam` whose removal yields
`μ`. -/
theorem existsUnique_removedCorner {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ∃! c : ℕ × ℕ, lam.IsCorner c ∧ lam.erase c = μ := by
  refine ⟨removedCornerCell μ lam,
    ⟨isCorner_removedCornerCell hcard hle, erase_removedCornerCell hcard hle⟩, ?_⟩
  rintro c ⟨hc, herase⟩
  have hc_mem : c ∈ lam.cells := hc.mem
  rw [cells_eq_insert_removedCornerCell hcard hle, Finset.mem_insert] at hc_mem
  refine hc_mem.resolve_right fun hc_μ ↦ ?_
  rw [← herase, hc.cells_erase] at hc_μ
  exact (Finset.mem_erase.mp hc_μ).1 rfl

/-- **Unique single-box corner removal (`∃!`, ordered-corner index form)**: for Young diagrams
`μ ≤ lam` with `μ.card + 1 = lam.card`, there exists a unique corner index
`ℓ ∈ Finset.Icc 1 lam.cornerCount` such that removing `(ρ_ℓ, γ_ℓ)` from `lam` yields `μ`. -/
theorem existsUnique_removedCornerIdx {μ lam : YoungDiagram}
    (hcard : μ.card + 1 = lam.card) (hle : μ ≤ lam) :
    ∃! ℓ : ℕ, ℓ ∈ Finset.Icc 1 (cornerCount lam) ∧
      lam.erase ((cornerRowZ lam ℓ).toNat, (cornerColZ lam ℓ).toNat) = μ := by
  refine ⟨removedCornerIdx μ lam, ⟨removedCornerIdx_mem_Icc hcard hle, ?_⟩, ?_⟩
  · rw [← removedCornerCell_eq hcard hle]
    exact erase_removedCornerCell hcard hle
  · rintro ℓ ⟨hℓ_mem, herase⟩
    obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ_mem
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp (removedCornerIdx_mem_Icc hcard hle)
    have hc_eq :
        ((cornerRowZ lam ℓ).toNat, (cornerColZ lam ℓ).toNat) = removedCornerCell μ lam :=
      (existsUnique_removedCorner hcard hle).unique
        ⟨isCorner_toNat_cornerRowZ_cornerColZ hℓ1 hℓ2, herase⟩
        ⟨isCorner_removedCornerCell hcard hle, erase_removedCornerCell hcard hle⟩
    rw [removedCornerCell_eq hcard hle] at hc_eq
    have hfst : (cornerRowZ lam ℓ).toNat = (cornerRowZ lam (removedCornerIdx μ lam)).toNat :=
      congrArg Prod.fst hc_eq
    have hrow_eq : cornerRowZ lam ℓ = cornerRowZ lam (removedCornerIdx μ lam) := by
      rw [← toNat_cornerRowZ_cast hℓ1 hℓ2, ← toNat_cornerRowZ_cast hr1 hr2, hfst]
    rcases lt_trichotomy ℓ (removedCornerIdx μ lam) with hlt | heq | hgt
    · exfalso
      have := cornerRowZ_lt_cornerRowZ (μ := lam) hℓ1 hlt (by omega)
      omega
    · exact heq
    · exfalso
      have := cornerRowZ_lt_cornerRowZ (μ := lam) hr1 hgt (by omega)
      omega

end HookAndCornerProperties

/-! ### 5. Equivariant Edge Measure and Jack–Plancherel Measure -/

section Measures

/-- Parametric **equivariant edge measure**
$w_{\mathrm{MNOP}}(u, v; \mu) = \mathrm{swap}_{u,v}(F(\mu))$ over a field `K`. -/
noncomputable def equivariantEdgeMeasureWith {K : Type*} [Field K] (u v : K)
    (μ : YoungDiagram) : K :=
  laurentSwapWith u v (edgeCharacterLaurent μ)

/-- Defining equation for `equivariantEdgeMeasureWith`. -/
theorem equivariantEdgeMeasureWith_def {K : Type*} [Field K] (u v : K) (μ : YoungDiagram) :
    equivariantEdgeMeasureWith u v μ = laurentSwapWith u v (edgeCharacterLaurent μ) := by
  rfl

/-- The parametric equivariant edge measure of the empty Young diagram `⊥` is `1`. -/
@[simp, grind =]
theorem equivariantEdgeMeasureWith_bot {K : Type*} [Field K] (u v : K) :
    equivariantEdgeMeasureWith u v ⊥ = 1 := by
  simp [equivariantEdgeMeasureWith_def]

/-- Under $\mathbb{Z}$-linear independence of `u` and `v`, `equivariantEdgeMeasureWith u v μ ≠ 0`
for every Young diagram `μ`. -/
theorem equivariantEdgeMeasureWith_ne_zero {K : Type*} [Field K] {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0) (μ : YoungDiagram) :
    equivariantEdgeMeasureWith u v μ ≠ 0 :=
  laurentSwapWith_ne_zero huv (coeff_zero_zero_edgeCharacterLaurent μ)

/-- Ratio of parametric equivariant edge measures rewritten as the swap of the character
difference $F(\lambda) - F(\mu)$. -/
theorem equivariantEdgeMeasureWith_div {K : Type*} [Field K] {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0)
    (lam μ : YoungDiagram) :
    equivariantEdgeMeasureWith u v lam / equivariantEdgeMeasureWith u v μ =
      laurentSwapWith u v (edgeCharacterLaurent lam - edgeCharacterLaurent μ) := by
  rw [equivariantEdgeMeasureWith_def, equivariantEdgeMeasureWith_def,
    ← laurentSwapWith_sub huv (coeff_zero_zero_edgeCharacterLaurent lam)
      (coeff_zero_zero_edgeCharacterLaurent μ)]

/-- Canonical **equivariant edge measure** $w_{\mathrm{MNOP}}(\mu) = \mathrm{swap}(F(\mu))$ in
`EdgeParamField`. -/
noncomputable def equivariantEdgeMeasure (μ : YoungDiagram) : EdgeParamField :=
  laurentSwap (edgeCharacterLaurent μ)

/-- Defining equation for `equivariantEdgeMeasure`. -/
theorem equivariantEdgeMeasure_def (μ : YoungDiagram) :
    equivariantEdgeMeasure μ = laurentSwap (edgeCharacterLaurent μ) := by
  rfl

/-- Relation between `equivariantEdgeMeasure` and `equivariantEdgeMeasureWith` at
`(edgeParamU, edgeParamV)`. -/
theorem equivariantEdgeMeasure_eq_with (μ : YoungDiagram) :
    equivariantEdgeMeasure μ = equivariantEdgeMeasureWith edgeParamU edgeParamV μ := by
  rfl

/-- The equivariant edge measure of the empty Young diagram `⊥` is `1`. -/
@[simp, grind =]
theorem equivariantEdgeMeasure_bot : equivariantEdgeMeasure ⊥ = 1 := by
  simp [equivariantEdgeMeasure_def]

/-- For every Young diagram `μ`, `equivariantEdgeMeasure μ` is nonzero in `EdgeParamField`. -/
theorem equivariantEdgeMeasure_ne_zero (μ : YoungDiagram) :
    equivariantEdgeMeasure μ ≠ 0 :=
  laurentSwap_ne_zero (coeff_zero_zero_edgeCharacterLaurent μ)

/-- Ratio of canonical equivariant edge measures as the swap of $F(\lambda) - F(\mu)$. -/
theorem equivariantEdgeMeasure_div (lam μ : YoungDiagram) :
    equivariantEdgeMeasure lam / equivariantEdgeMeasure μ =
      laurentSwap (edgeCharacterLaurent lam - edgeCharacterLaurent μ) := by
  rw [equivariantEdgeMeasure_def, equivariantEdgeMeasure_def,
    ← laurentSwap_sub (coeff_zero_zero_edgeCharacterLaurent lam)
      (coeff_zero_zero_edgeCharacterLaurent μ)]

/-- Canonical homogenized **Jack–Plancherel measure**
$$w_{\mathrm{Jack}}(\mu) = \frac{1}{\prod_{\square \in \mu} h^*_\mu(\square) h_*^\mu(\square)}$$
in `EdgeParamField`. -/
noncomputable def jackPlancherelMeasure (μ : YoungDiagram) : EdgeParamField :=
  jackPlancherelWeight edgeParamU edgeParamV μ

/-- Defining equation for `jackPlancherelMeasure`. -/
theorem jackPlancherelMeasure_def (μ : YoungDiagram) :
    jackPlancherelMeasure μ = jackPlancherelWeight edgeParamU edgeParamV μ := by
  rfl

/-- The Jack–Plancherel measure of the empty Young diagram `⊥` is `1`. -/
@[simp, grind =]
theorem jackPlancherelMeasure_bot : jackPlancherelMeasure ⊥ = 1 := by
  simp [jackPlancherelMeasure_def]

/-- For every Young diagram `μ`, `jackPlancherelMeasure μ` is nonzero in `EdgeParamField`. -/
theorem jackPlancherelMeasure_ne_zero (μ : YoungDiagram) :
    jackPlancherelMeasure μ ≠ 0 := by
  rw [jackPlancherelMeasure_def, edgeParamU_def, edgeParamV_def]
  exact jackPlancherelWeight_fractionRing_mvPolynomial_ne_zero (K := ℚ) μ

end Measures

/-! ### 6. Worked Benchmark Evaluations -/

section Benchmarks

/-- Zero-indexed cell set of the Young diagram $\lambda = (3, 3, 1)$:
`{(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)}`. -/
theorem cells_ofRowLens_three_three_one :
    (ofRowLens [3, 3, 1] (by decide)).cells =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)} := by
  ext ⟨i, j⟩
  rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
  rcases i with _ | _ | _ | i <;> simp <;> omega

private lemma cells_ofRowLens_three_two :
    (ofRowLens [3, 2] (by decide)).cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
  ext ⟨i, j⟩
  rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
  rcases i with _ | _ | i <;> simp <;> omega

/-- Explicit ordered inside corners, sentinels, and outside corners of $\mu = (3, 2)$
(`\label{fig:examplecorners}`, `maincopy.tex` lines 241–284):
$m = 2$, $(\rho_1, \gamma_1) = (1, 1)$, $(\rho_2, \gamma_2) = (0, 2)$, $\rho_3 = -1$,
$\gamma_0 = -1$, and outside corners $((2, 0), (1, 2), (0, 3))$. -/
theorem corners_and_outsideCorners_ofRowLens_three_two :
    let μ := ofRowLens [3, 2] (by decide)
    cornerCount μ = 2 ∧
      (cornerRowZ μ 1, cornerColZ μ 1) = (1, 1) ∧
      (cornerRowZ μ 2, cornerColZ μ 2) = (0, 2) ∧
      cornerRowZ μ 3 = -1 ∧
      cornerColZ μ 0 = -1 ∧
      (outsideCornerAt μ 1, outsideCornerAt μ 2, outsideCornerAt μ 3) =
        ((2, 0), (1, 2), (0, 3)) := by
  dsimp only
  set μ := ofRowLens [3, 2] (by decide)
  have hm : cornerCount μ = 2 := cornerCount_ofRowLens_three_two
  have hc1 : (cornerRowZ μ 1, cornerColZ μ 1) = (1, 1) :=
    cornerRowZ_cornerColZ_one_ofRowLens_three_two
  have hc2 : (cornerRowZ μ 2, cornerColZ μ 2) = (0, 2) :=
    cornerRowZ_cornerColZ_two_ofRowLens_three_two
  have hr3 : cornerRowZ μ 3 = -1 := cornerRowZ_of_gt (by rw [hm]; omega)
  have hg0 : cornerColZ μ 0 = -1 := cornerColZ_zero μ
  refine ⟨hm, hc1, hc2, hr3, hg0, ?_⟩
  have hr1 : cornerRowZ μ 1 = 1 := congrArg Prod.fst hc1
  have hg1 : cornerColZ μ 1 = 1 := congrArg Prod.snd hc1
  have hr2 : cornerRowZ μ 2 = 0 := congrArg Prod.fst hc2
  have hg2 : cornerColZ μ 2 = 2 := congrArg Prod.snd hc2
  simp [outsideCornerAt_def, hr1, hg1, hr2, hg2, hr3]

/-- Explicit corner Laurent polynomial of $\lambda = (3, 2)$, displaying the six signed cell
contributions $1 + r^2 s^2 + r s^3 - r^2 - r s^2 - s^3$. -/
theorem cornerPoly_ofRowLens_three_two :
    cornerPoly (ofRowLens [3, 2] (by decide)) =
      1 + laurentMonomial 2 2 + laurentMonomial 1 3 -
        laurentMonomial 2 0 - laurentMonomial 1 2 - laurentMonomial 0 3 := by
  rw [cornerPoly_eq_corners_sub_addables, corners_ofRowLens_three_two,
    addables_ofRowLens_three_two, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  push_cast
  ring

/-- Explicit Jack–Plancherel measure of $\mu = (3, 2)$ as the inverse product of the ten upper and
lower hook lengths across the five boxes of $(3, 2)$. -/
theorem jackPlancherelMeasure_ofRowLens_three_two :
    jackPlancherelMeasure (ofRowLens [3, 2] (by decide)) =
      ((edgeParamU + 3 * edgeParamV) * (2 * edgeParamU + 2 * edgeParamV) *
        (edgeParamU + 2 * edgeParamV) * (2 * edgeParamU + edgeParamV) *
        (edgeParamV * edgeParamU) *
        (2 * edgeParamV * (edgeParamU + edgeParamV)) *
        (edgeParamV * edgeParamU))⁻¹ := by
  obtain ⟨hu00, hu01, hu02, hu10, hu11⟩ := upperHookLength_three_two edgeParamU edgeParamV
  obtain ⟨hl00, hl01, hl02, hl10, hl11⟩ := lowerHookLength_three_two edgeParamU edgeParamV
  rw [jackPlancherelMeasure_def, jackPlancherelWeight_def]
  refine congrArg Inv.inv ?_
  rw [cells_ofRowLens_three_two, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    hu00, hl00, hu01, hl01, hu02, hl02, hu10, hl10, hu11, hl11]
  ring

private lemma cells_ofRowLens_one : (ofRowLens [1] (by decide)).cells = {(0, 0)} := by
  ext ⟨i, j⟩
  rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_ofRowLens]
  rcases i with _ | i <;> simp

/-- Equivariant edge character of the single-box partition $\nu = (1)$:
$F((1)) = -s^{-1} - r^{-1}$. -/
theorem edgeCharacterLaurent_ofRowLens_one :
    edgeCharacterLaurent (ofRowLens [1] (by decide)) =
      -laurentMonomial 0 (-1) - laurentMonomial (-1) 0 := by
  have hQ : boxPoly (ofRowLens [1] (by decide)) = 1 := by
    rw [boxPoly_def, cells_ofRowLens_one, Finset.sum_singleton]
    simp
  have hQb : dualBoxPoly (ofRowLens [1] (by decide)) = 1 := by
    rw [dualBoxPoly_def, cells_ofRowLens_one, Finset.sum_singleton]
    simp
  have h10 : laurentMonomial 1 0 * laurentMonomial (-1) (-1) = laurentMonomial 0 (-1) := by
    simpa using (laurentMonomial_add 1 (-1) 0 (-1)).symm
  have h01 : laurentMonomial 0 1 * laurentMonomial (-1) (-1) = laurentMonomial (-1) 0 := by
    simpa using (laurentMonomial_add 0 (-1) 1 (-1)).symm
  have h11 : laurentMonomial 1 0 * laurentMonomial 0 1 = laurentMonomial 1 1 := by
    simpa using (laurentMonomial_add 1 0 0 1).symm
  rw [edgeCharacterLaurent_def, hQ, hQb]
  linear_combination
    -h10 - h01 + h11 * laurentMonomial (-1) (-1) + laurentMonomial_one_one_mul_inv

/-- Parametric Jack–Plancherel weight of the single-box partition $\nu = (1)$:
$w_{\mathrm{Jack}}(u, v; (1)) = (u v)^{-1}$. -/
theorem jackPlancherelWeight_ofRowLens_one {F : Type*} [Semifield F] (u v : F) :
    jackPlancherelWeight u v (ofRowLens [1] (by decide)) = (u * v)⁻¹ := by
  have hc : (ofRowLens [1] (by decide)).IsCorner (0, 0) := by
    rw [isCorner_def, ← _root_.YoungDiagram.mem_cells, ← _root_.YoungDiagram.mem_cells,
      ← _root_.YoungDiagram.mem_cells, cells_ofRowLens_one]
    decide
  rw [jackPlancherelWeight_def, cells_ofRowLens_one, Finset.prod_singleton,
    PaperLib.YoungDiagram.IsCorner.upperHookLength_eq hc,
    PaperLib.YoungDiagram.IsCorner.lowerHookLength_eq hc, mul_comm]

/-- Canonical Jack–Plancherel measure of the single-box partition $\nu = (1)$:
$w_{\mathrm{Jack}}((1)) = (u v)^{-1}$. -/
@[simp, grind =]
theorem jackPlancherelMeasure_ofRowLens_one :
    jackPlancherelMeasure (ofRowLens [1] (by decide)) = (edgeParamU * edgeParamV)⁻¹ :=
  jackPlancherelWeight_ofRowLens_one edgeParamU edgeParamV

/-- Parametric equivariant edge measure of the single-box partition $\nu = (1)$:
under $\mathbb{Z}$-linear independence of `u` and `v`,
$w_{\mathrm{MNOP}}(u, v; (1)) = -(u v)^{-1}$. -/
theorem equivariantEdgeMeasureWith_ofRowLens_one {K : Type*} [Field K] {u v : K}
    (huv : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (a : K) * u - (b : K) * v ≠ 0) :
    equivariantEdgeMeasureWith u v (ofRowLens [1] (by decide)) = -(u * v)⁻¹ := by
  have h0m1 : (-laurentMonomial 0 (-1)).coeff (0, 0) = 0 := by
    simp [coeff_zero_zero_laurentMonomial_of_ne (by decide : ((0 : ℤ), (-1 : ℤ)) ≠ (0, 0))]
  have hm10 : (laurentMonomial (-1) 0).coeff (0, 0) = 0 :=
    coeff_zero_zero_laurentMonomial_of_ne (by decide)
  rw [equivariantEdgeMeasureWith_def, edgeCharacterLaurent_ofRowLens_one,
    laurentSwapWith_sub huv h0m1 hm10, laurentSwapWith_neg,
    laurentSwapWith_laurentMonomial, laurentSwapWith_laurentMonomial]
  push_cast
  rw [show (0 : K) * u - -1 * v = v by ring, show -1 * u - (0 : K) * v = -u by ring,
    div_eq_mul_inv, inv_neg, mul_neg, ← mul_inv, mul_comm v u]

/-- Canonical equivariant edge measure of the single-box partition $\nu = (1)$:
$w_{\mathrm{MNOP}}((1)) = -(u v)^{-1}$. -/
@[simp, grind =]
theorem equivariantEdgeMeasure_ofRowLens_one :
    equivariantEdgeMeasure (ofRowLens [1] (by decide)) = -(edgeParamU * edgeParamV)⁻¹ :=
  equivariantEdgeMeasureWith_ofRowLens_one fun _ _ h ↦ edgeParam_linear_ne_zero h

end Benchmarks

end Papers.arxiv_2410_03912
