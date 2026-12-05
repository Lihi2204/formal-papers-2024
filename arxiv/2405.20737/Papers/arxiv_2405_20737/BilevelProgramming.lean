module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Phuoc Hai, Felipe Lara, Boris S.
   Mordukhovich, "Regular Subgradients of Marginal Functions with Applications to Calculus and
   Bilevel Programming", arXiv:2405.20737, https://arxiv.org/abs/2405.20737. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20737/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2405_20737.AsplundCalculus
public import Papers.arxiv_2405_20737.Preliminaries

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Optimistic Bilevel Programming in Asplund Spaces

This module formalizes Section 6 of Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich,
*Regular Subgradients of Marginal Functions with Applications to Calculus and Bilevel Programming*
(`arXiv:2405.20737`), under standard Lean axioms. It develops the optimistic bilevel model and its
marginal-function reformulation, partial calmness and exact penalization, the repaired regular
subdifferential inclusion for difference functions (with a 1D counterexample to `(6.9)`), necessary
optimality conditions in Banach Asplund spaces under basic and metric qualification conditions,
sufficient conditions for $\widehat{\partial} \mu(\bar{x}) \ne \emptyset$, smooth KKT systems under
strict differentiability and MFCQ, and infinite-dimensional nonsmooth and smooth witnesses on
`lp (fun _ : ℕ ↦ ℝ) 2 × ℝ`.

## Main declarations

- `inequalityConstraintMap`, `optimisticBilevelFun`, `bilevelFeasibleSet`,
  `mem_bilevelFeasibleSet_iff_mem_solutionMap`,
  `isMinOn_bilevelFeasibleSet_iff_optimisticBilevelFun`.
- `IsPartiallyCalmAtWith`, `IsPartiallyCalmAt`, `isLocalMinOn_penalized_of_isPartiallyCalmAtWith`.
- `frechetSubdiff_subset_of_isLocalMin_erealDomSub`,
  `exists_mem_frechetSubdiff_of_isLocalMin_erealDomSub`,
  `not_frechetSubdiff_subset_reverse_lemma64`.
- `mordukhovichNormalCone_inter_subset_of_mqc2`, `bilevel_necessary_optimality_asplund`,
  `bilevel_necessary_optimality_asplund_of_lsc_differentiableAt`,
  `exists_bilevel_necessary_optimality_asplund`.
- `nonempty_subdifferential_of_convexOn_continuousAt`,
  `nonempty_frechetSubdiff_of_convexOn_continuousAt`,
  `nonempty_frechetSubdiff_of_lowerRegular_of_lipschitzOnWith`.
- `StrictDifferentiableAt`, `bilevel_necessary_optimality_hasStrictFDerivAt`,
  `bilevel_necessary_optimality_smooth`.
- `not_finiteDimensional_l2`, `bilevel_asplund_infiniteDim_nonsmooth_witness`,
  `bilevel_asplund_infiniteDim_smooth_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2405.20737v2`, Section 6):

- Equations `(6.4)`–`(6.8)`: `inequalityConstraintMap`,
  `graph_inequalityConstraintMap`, `optimisticBilevelFun`, `bilevelFeasibleSet`,
  `mem_bilevelFeasibleSet_iff_mem_solutionMap`,
  `isMinOn_bilevelFeasibleSet_iff_optimisticBilevelFun`.
- Definition 6.2 (`\label{par-calm}`): `IsPartiallyCalmAtWith`,
  `IsPartiallyCalmAt`, `erealDomSub_add_coe_eq_zero_iff`.
- Lemma 6.3 (`\label{PP}`): `isLocalMinOn_penalized_of_isPartiallyCalmAtWith`.
- Lemma 6.4 (`\label{DR}`, equation `(6.9)` `\label{NC_DR}`):
  `frechetSubdiff_subset_of_isLocalMin_erealDomSub`,
  `exists_mem_frechetSubdiff_of_isLocalMin_erealDomSub`,
  `not_frechetSubdiff_subset_reverse_lemma64`.
- Theorem 6.6 (`\label{NOC:Asplund}`):
  `mordukhovichNormalCone_inter_subset_of_mqc2`, `bilevel_necessary_optimality_asplund`,
  `bilevel_necessary_optimality_asplund_of_lsc_differentiableAt`,
  `exists_bilevel_necessary_optimality_asplund`.
- Remark 6.8(ii) (`\label{assump}`):
  `nonempty_frechetSubdiff_of_convexOn_continuousAt`,
  `nonempty_frechetSubdiff_of_lowerRegular_of_lipschitzOnWith`.
- Corollary 6.9 (`\label{cor:smooth}`): `StrictDifferentiableAt`,
  `bilevel_necessary_optimality_hasStrictFDerivAt`, `bilevel_necessary_optimality_smooth`.

## Formalization notes

- **Lemma 6.4 (`\label{DR}`, equation `(6.9)` `\label{NC_DR}`)**:
  In `arXiv:2405.20737v2`, Lemma 6.4 states $\widehat{\partial} \varphi_1(\bar{x}) \subseteq
  \widehat{\partial} \varphi_2(\bar{x})$ at a finite local minimizer $\bar{x}$ of $\varphi_1 -
  \varphi_2$ with $\widehat{\partial} \varphi_2(\bar{x}) \ne \emptyset$. The indices in `(6.9)` are
  transposed relative to Proposition 4.1 of Mordukhovich, Nam, and Yen (`Optimization` 55 (2006),
  685–708) and equation `(6.15)` in the proof of Theorem 6.6, where $\widehat{\partial}
  \varphi_2(\bar{x}) \subseteq \widehat{\partial} \varphi_1(\bar{x})$ is applied. On $X =
  \mathbb{R}$ with $\varphi_1(x) = |x|$, $\varphi_2(x) = 0$, and $\bar{x} = 0$, all hypotheses hold
  yet $\mathrm{id}_{\mathbb{R}} \in \widehat{\partial} \varphi_1(0) \setminus \widehat{\partial}
  \varphi_2(0)$ (`not_frechetSubdiff_subset_reverse_lemma64`). The repaired inclusion
  $\widehat{\partial} \varphi_2(\bar{x}) \subseteq \widehat{\partial} \varphi_1(\bar{x})$ is proved
  in `frechetSubdiff_subset_of_isLocalMin_erealDomSub`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal ENNReal Pointwise lp

namespace Papers.arxiv_2405_20737

/-! ### Section 1: Optimistic Bilevel Programming Model -/

section BilevelModel
variable {X Y : Type*} {p : ℕ}

/-- Parametric inequality-constraint multifunction $G(x) := \{y \in Y \mid \forall i,\, g_i(x, y)
\le 0\}$. -/
def inequalityConstraintMap (g : Fin p → X × Y → ℝ) (x : X) : Set Y :=
  {y : Y | ∀ i : Fin p, g i (x, y) ≤ 0}
theorem inequalityConstraintMap_def (g : Fin p → X × Y → ℝ) (x : X) :
    inequalityConstraintMap g x = {y : Y | ∀ i : Fin p, g i (x, y) ≤ 0} := rfl
@[simp, grind =]
theorem mem_inequalityConstraintMap_iff {g : Fin p → X × Y → ℝ} {x : X} {y : Y} :
    y ∈ inequalityConstraintMap g x ↔ ∀ i : Fin p, g i (x, y) ≤ 0 := Iff.rfl

/-- Membership in `SetValuedMap.graph (inequalityConstraintMap g)` is $\forall i,\, g_i(z) \le 0$.
-/
@[grind =]
theorem mem_graph_inequalityConstraintMap_iff {g : Fin p → X × Y → ℝ} {z : X × Y} :
    z ∈ SetValuedMap.graph (inequalityConstraintMap g) ↔ ∀ i : Fin p, g i z ≤ 0 := by
  rw [SetValuedMap.mem_graph_iff, mem_inequalityConstraintMap_iff]

/-- The graph of `inequalityConstraintMap g` is $\bigcap_i \{z \mid g_i(z) \le 0\}$. -/
theorem graph_inequalityConstraintMap (g : Fin p → X × Y → ℝ) :
    SetValuedMap.graph (inequalityConstraintMap g) = ⋂ i : Fin p, {z : X × Y | g i z ≤ 0} := by
  ext z; simp only [mem_graph_inequalityConstraintMap_iff, mem_iInter, Set.mem_ofPred_eq]

/-- Optimistic bilevel upper-level value function
$\vartheta(x) := \inf \{\psi(x, y) \mid y \in M(x)\}$ over `solutionMap φ G`. -/
noncomputable def optimisticBilevelFun (φ : X × Y → EReal) (G : X → Set Y) (ψ : X × Y → ℝ)
    (x : X) : EReal := ⨅ y ∈ solutionMap φ G x, (ψ (x, y) : EReal)
theorem optimisticBilevelFun_def (φ : X × Y → EReal) (G : X → Set Y) (ψ : X × Y → ℝ) (x : X) :
    optimisticBilevelFun φ G ψ x = ⨅ y ∈ solutionMap φ G x, (ψ (x, y) : EReal) := rfl
@[simp]
theorem optimisticBilevelFun_of_solutionMap_empty {φ : X × Y → EReal} {G : X → Set Y}
    (ψ : X × Y → ℝ) {x : X} (hM : solutionMap φ G x = ∅) :
    optimisticBilevelFun φ G ψ x = ⊤ := by simp [optimisticBilevelFun_def, hM]

/-- Any lower-level optimal solution $y \in M(x)$ gives $\vartheta(x) \le \psi(x, y)$. -/
theorem optimisticBilevelFun_le_of_mem_solutionMap {φ : X × Y → EReal} {G : X → Set Y}
    {ψ : X × Y → ℝ} {x : X} {y : Y} (hy : y ∈ solutionMap φ G x) :
    optimisticBilevelFun φ G ψ x ≤ (ψ (x, y) : EReal) := by
  rw [optimisticBilevelFun_def]; exact biInf_le _ hy

/-- Lower-bound characterization of `optimisticBilevelFun`. -/
theorem le_optimisticBilevelFun_iff {φ : X × Y → EReal} {G : X → Set Y} {ψ : X × Y → ℝ}
    {x : X} {a : EReal} :
    a ≤ optimisticBilevelFun φ G ψ x ↔ ∀ y ∈ solutionMap φ G x, a ≤ (ψ (x, y) : EReal) := by
  rw [optimisticBilevelFun_def]; exact le_iInf₂_iff

/-- Whenever `solutionMap φ G x` is nonempty, `optimisticBilevelFun φ G ψ x` is `< +\infty`. -/
theorem optimisticBilevelFun_ne_top_of_nonempty {φ : X × Y → EReal} {G : X → Set Y}
    (ψ : X × Y → ℝ) {x : X} (hM : (solutionMap φ G x).Nonempty) :
    optimisticBilevelFun φ G ψ x ≠ ⊤ :=
  let ⟨_, hy⟩ := hM
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (optimisticBilevelFun_le_of_mem_solutionMap hy)

/-- Single-level marginal-function feasible set
$\{(x, y) \in X \times Y \mid (\forall i,\, g_i(x, y) \le 0) \wedge \varphi(x, y) \le \mu(x)\}$. -/
def bilevelFeasibleSet (φ : X × Y → EReal) (g : Fin p → X × Y → ℝ) : Set (X × Y) :=
  {z : X × Y | (∀ i : Fin p, g i z ≤ 0) ∧ φ z ≤ marginalFun φ (inequalityConstraintMap g) z.1}
theorem bilevelFeasibleSet_def (φ : X × Y → EReal) (g : Fin p → X × Y → ℝ) :
    bilevelFeasibleSet φ g = {z : X × Y | (∀ i : Fin p, g i z ≤ 0) ∧
      φ z ≤ marginalFun φ (inequalityConstraintMap g) z.1} := rfl
@[simp, grind =]
theorem mem_bilevelFeasibleSet_iff {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {z : X × Y} :
    z ∈ bilevelFeasibleSet φ g ↔
      (∀ i : Fin p, g i z ≤ 0) ∧ φ z ≤ marginalFun φ (inequalityConstraintMap g) z.1 := Iff.rfl

/-- Equivalence between `bilevelFeasibleSet φ g` and the graph of
`solutionMap φ (inequalityConstraintMap g)`. -/
theorem mem_bilevelFeasibleSet_iff_mem_solutionMap {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ}
    {z : X × Y} :
    z ∈ bilevelFeasibleSet φ g ↔ z.2 ∈ solutionMap φ (inequalityConstraintMap g) z.1 := by
  rw [mem_bilevelFeasibleSet_iff, mem_solutionMap_iff_le, mem_inequalityConstraintMap_iff]

/-- Every $z \in \mathrm{bilevelFeasibleSet}\, \varphi\, g$ satisfies $\varphi(z) = \mu(z_1)$. -/
theorem apply_eq_marginalFun_of_mem_bilevelFeasibleSet {φ : X × Y → EReal}
    {g : Fin p → X × Y → ℝ} {z : X × Y} (hz : z ∈ bilevelFeasibleSet φ g) :
    φ z = marginalFun φ (inequalityConstraintMap g) z.1 :=
  apply_eq_marginalFun_of_mem_solutionMap (mem_bilevelFeasibleSet_iff_mem_solutionMap.1 hz)

/-- Global optimality equivalence between minimizing $\psi$ on `bilevelFeasibleSet φ g` at a
feasible pair $(\bar{x}, \bar{y})$ and attaining the global minimum of `optimisticBilevelFun`. -/
theorem isMinOn_bilevelFeasibleSet_iff_optimisticBilevelFun {φ : X × Y → EReal}
    {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ} {xBar : X} {yBar : Y}
    (hfeas : (xBar, yBar) ∈ bilevelFeasibleSet φ g) :
    IsMinOn ψ (bilevelFeasibleSet φ g) (xBar, yBar) ↔
      (ψ (xBar, yBar) : EReal) = optimisticBilevelFun φ (inequalityConstraintMap g) ψ xBar ∧
        ∀ x : X, (ψ (xBar, yBar) : EReal) ≤
          optimisticBilevelFun φ (inequalityConstraintMap g) ψ x := by
  rw [isMinOn_iff]
  have hyBar := mem_bilevelFeasibleSet_iff_mem_solutionMap.1 hfeas
  refine ⟨fun hmin ↦ ?_, fun ⟨_, hglobal⟩ ⟨x, y⟩ hxy ↦ ?_⟩
  · have hglobal : ∀ x : X, (ψ (xBar, yBar) : EReal) ≤
        optimisticBilevelFun φ (inequalityConstraintMap g) ψ x := fun x ↦
      le_optimisticBilevelFun_iff.2 fun y hy ↦ EReal.coe_le_coe_iff.2 <|
        hmin (x, y) (mem_bilevelFeasibleSet_iff_mem_solutionMap.2 hy)
    exact ⟨le_antisymm (hglobal xBar) (optimisticBilevelFun_le_of_mem_solutionMap hyBar), hglobal⟩
  · exact EReal.coe_le_coe_iff.1 <| (hglobal x).trans <|
      optimisticBilevelFun_le_of_mem_solutionMap (mem_bilevelFeasibleSet_iff_mem_solutionMap.1 hxy)
end BilevelModel

/-! ### Section 2: Partial Calmness and Exact Penalization -/

section PartialCalmness

/-- Finiteness and real-value characterization of $(u \mathbin{\dot{-}} v) + \nu = 0$. -/
theorem erealDomSub_add_coe_eq_zero_iff {u v : EReal} {ν : ℝ} :
    VariationalAnalysis.erealDomSub u v + (ν : EReal) = 0 ↔
      u ≠ ⊥ ∧ u ≠ ⊤ ∧ v ≠ ⊥ ∧ v ≠ ⊤ ∧ u.toReal - v.toReal + ν = 0 := by
  induction u using EReal.rec with
  | bot =>
    rw [VariationalAnalysis.erealDomSub_of_ne_top bot_ne_top]
    induction v using EReal.rec <;> simp [sub_eq_add_neg]
  | top => simp
  | coe r =>
    rw [VariationalAnalysis.erealDomSub_coe_left]
    induction v using EReal.rec with
    | bot => simp [sub_eq_add_neg]
    | top => simp [sub_eq_add_neg]
    | coe s =>
      simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, EReal.toReal_coe,
        ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_zero, true_and]

/-- Under $v \le u$, $(u \mathbin{\dot{-}} v) + \nu = 0$ forces $u$ and $v$ to be finite with
$\nu = -(u.\mathrm{toReal} - v.\mathrm{toReal})$ and $|\nu| = u.\mathrm{toReal} -
v.\mathrm{toReal}$. -/
theorem erealDomSub_add_coe_eq_zero_iff_of_le {u v : EReal} {ν : ℝ} (hvu : v ≤ u) :
    VariationalAnalysis.erealDomSub u v + (ν : EReal) = 0 ↔
      u ≠ ⊥ ∧ u ≠ ⊤ ∧ v ≠ ⊥ ∧ v ≠ ⊤ ∧ ν = -(u.toReal - v.toReal) ∧
        |ν| = u.toReal - v.toReal := by
  rw [erealDomSub_add_coe_eq_zero_iff]
  refine and_congr_right fun hub ↦ and_congr_right fun hut ↦
    and_congr_right fun hvb ↦ and_congr_right fun hvt ↦ ?_
  have hle_real : v.toReal ≤ u.toReal := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hvt hvb, EReal.coe_toReal hut hub]
  refine ⟨fun h ↦ ?_, fun ⟨hν, _⟩ ↦ by linarith⟩
  have hν : ν = -(u.toReal - v.toReal) := by linarith
  exact ⟨hν, by rw [hν, abs_neg, abs_of_nonneg (by linarith)]⟩

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {p : ℕ}

/-- Partial calmness of `bilevelFeasibleSet φ g` at $(\bar{x}, \bar{y})$ with modulus $\kappa > 0$.
-/
def IsPartiallyCalmAtWith (φ : X × Y → EReal) (g : Fin p → X × Y → ℝ) (ψ : X × Y → ℝ)
    (xBar : X) (yBar : Y) (κ : ℝ) : Prop :=
  (xBar, yBar) ∈ bilevelFeasibleSet φ g ∧
    IsLocalMinOn ψ (bilevelFeasibleSet φ g) (xBar, yBar) ∧ 0 < κ ∧
    ∃ U ∈ 𝓝 ((xBar, yBar), (0 : ℝ)), ∀ q ∈ U, (∀ i, g i q.1 ≤ 0) →
      VariationalAnalysis.erealDomSub (φ q.1)
        (marginalFun φ (inequalityConstraintMap g) q.1.1) + (q.2 : EReal) = 0 →
      0 ≤ ψ q.1 - ψ (xBar, yBar) + κ * |q.2|
theorem isPartiallyCalmAtWith_def (φ : X × Y → EReal) (g : Fin p → X × Y → ℝ) (ψ : X × Y → ℝ)
    (xBar : X) (yBar : Y) (κ : ℝ) :
    IsPartiallyCalmAtWith φ g ψ xBar yBar κ =
      ((xBar, yBar) ∈ bilevelFeasibleSet φ g ∧
        IsLocalMinOn ψ (bilevelFeasibleSet φ g) (xBar, yBar) ∧ 0 < κ ∧
        ∃ U ∈ 𝓝 ((xBar, yBar), (0 : ℝ)), ∀ q ∈ U, (∀ i, g i q.1 ≤ 0) →
          VariationalAnalysis.erealDomSub (φ q.1)
            (marginalFun φ (inequalityConstraintMap g) q.1.1) + (q.2 : EReal) = 0 →
          0 ≤ ψ q.1 - ψ (xBar, yBar) + κ * |q.2|) := rfl
@[simp, grind =]
theorem isPartiallyCalmAtWith_iff {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ}
    {xBar : X} {yBar : Y} {κ : ℝ} :
    IsPartiallyCalmAtWith φ g ψ xBar yBar κ ↔
      (xBar, yBar) ∈ bilevelFeasibleSet φ g ∧
        IsLocalMinOn ψ (bilevelFeasibleSet φ g) (xBar, yBar) ∧ 0 < κ ∧
        ∃ U ∈ 𝓝 ((xBar, yBar), (0 : ℝ)), ∀ q ∈ U, (∀ i, g i q.1 ≤ 0) →
          VariationalAnalysis.erealDomSub (φ q.1)
            (marginalFun φ (inequalityConstraintMap g) q.1.1) + (q.2 : EReal) = 0 →
          0 ≤ ψ q.1 - ψ (xBar, yBar) + κ * |q.2| := Iff.rfl

/-- Increasing the penalty modulus preserves `IsPartiallyCalmAtWith`. -/
theorem IsPartiallyCalmAtWith.mono {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ}
    {xBar : X} {yBar : Y} {κ₁ κ₂ : ℝ} (h : IsPartiallyCalmAtWith φ g ψ xBar yBar κ₁)
    (hκ : κ₁ ≤ κ₂) : IsPartiallyCalmAtWith φ g ψ xBar yBar κ₂ := by
  rcases isPartiallyCalmAtWith_iff.1 h with ⟨hfeas, hmin, hκ₁, U, hU, hcalm⟩
  refine isPartiallyCalmAtWith_iff.2 ⟨hfeas, hmin, hκ₁.trans_le hκ, U, hU, fun q hq hg heq ↦ ?_⟩
  linarith [hcalm q hq hg heq, mul_le_mul_of_nonneg_right hκ (abs_nonneg q.2)]

/-- Partial calmness of `bilevelFeasibleSet φ g` at $(\bar{x}, \bar{y})$ for some $\kappa > 0$. -/
def IsPartiallyCalmAt (φ : X × Y → EReal) (g : Fin p → X × Y → ℝ) (ψ : X × Y → ℝ)
    (xBar : X) (yBar : Y) : Prop :=
  ∃ κ > (0 : ℝ), IsPartiallyCalmAtWith φ g ψ xBar yBar κ
theorem isPartiallyCalmAt_def (φ : X × Y → EReal) (g : Fin p → X × Y → ℝ) (ψ : X × Y → ℝ)
    (xBar : X) (yBar : Y) :
    IsPartiallyCalmAt φ g ψ xBar yBar = ∃ κ > (0 : ℝ), IsPartiallyCalmAtWith φ g ψ xBar yBar κ :=
  rfl
@[simp, grind =]
theorem isPartiallyCalmAt_iff {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ}
    {xBar : X} {yBar : Y} :
    IsPartiallyCalmAt φ g ψ xBar yBar ↔ ∃ κ > (0 : ℝ), IsPartiallyCalmAtWith φ g ψ xBar yBar κ :=
  Iff.rfl

/-- **Exact penalization under partial calmness**: if the optimistic bilevel reformulation is
partially calm at $(\bar{x}, \bar{y})$ with modulus $\kappa > 0$, $\varphi$ avoids $-\infty$,
$\varphi(\bar{x}, \bar{y}) < +\infty$, and $\psi$ is continuous at $(\bar{x}, \bar{y})$, then
$(\bar{x}, \bar{y})$ locally minimizes $z \mapsto \psi(z) + \kappa (\varphi(z) \mathbin{\dot{-}}
\mu(z_1))$ on $\{z \mid \forall i,\, g_i(z) \le 0\}$. -/
theorem isLocalMinOn_penalized_of_isPartiallyCalmAtWith {φ : X × Y → EReal}
    {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ} {xBar : X} {yBar : Y} {κ : ℝ}
    (hφ_bot : ∀ z, φ z ≠ ⊥) (hφ_top : φ (xBar, yBar) ≠ ⊤)
    (hcalm : IsPartiallyCalmAtWith φ g ψ xBar yBar κ) (hψ_cont : ContinuousAt ψ (xBar, yBar)) :
    IsLocalMinOn (fun z : X × Y ↦ (ψ z : EReal) + (κ : EReal) *
      VariationalAnalysis.erealDomSub (φ z) (marginalFun φ (inequalityConstraintMap g) z.1))
      {z : X × Y | ∀ i : Fin p, g i z ≤ 0} (xBar, yBar) := by
  rcases isPartiallyCalmAtWith_iff.1 hcalm with ⟨hfeas, _, hκ, U, hU, hU_ineq⟩
  have hval_bar : (ψ (xBar, yBar) : EReal) + (κ : EReal) *
      VariationalAnalysis.erealDomSub (φ (xBar, yBar))
        (marginalFun φ (inequalityConstraintMap g) xBar) = (ψ (xBar, yBar) : EReal) := by
    rw [← apply_eq_marginalFun_of_mem_bilevelFeasibleSet hfeas,
      ← EReal.coe_toReal hφ_top (hφ_bot (xBar, yBar)),
      VariationalAnalysis.erealDomSub_coe_coe, sub_self, EReal.coe_zero, mul_zero, add_zero]
  obtain ⟨r, hr, hball_U⟩ := Metric.nhds_basis_ball.mem_iff.1 hU
  obtain ⟨δ₁, hδ₁, hball_ψ⟩ :=
    Metric.continuousAt_iff.1 hψ_cont (κ * (r / 2)) (mul_pos hκ (half_pos hr))
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (xBar, yBar) (lt_min hr hδ₁)] with z hz_ball hg_z
  rw [hval_bar]
  have hz_r : dist z (xBar, yBar) < r := (Metric.mem_ball.1 hz_ball).trans_le (min_le_left _ _)
  have hz_δ₁ : dist z (xBar, yBar) < δ₁ := (Metric.mem_ball.1 hz_ball).trans_le (min_le_right _ _)
  have hμ_le := marginalFun_le_of_mem (φ := φ) (mem_inequalityConstraintMap_iff.2 hg_z)
  rcases eq_or_ne (φ z) ⊤ with hφz_top | hφz_top
  · rw [hφz_top, VariationalAnalysis.erealDomSub_top_left, EReal.coe_mul_top_of_pos hκ,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hμ_top := ne_top_of_le_ne_top hφz_top hμ_le
    rcases eq_or_ne (marginalFun φ (inequalityConstraintMap g) z.1) ⊥ with hμ_bot | hμ_bot
    · rw [← EReal.coe_toReal hφz_top (hφ_bot z), hμ_bot, VariationalAnalysis.erealDomSub_coe_left,
        sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.coe_mul_top_of_pos hκ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · let Δ : ℝ := (φ z).toReal - (marginalFun φ (inequalityConstraintMap g) z.1).toReal
      have hΔ_nn : 0 ≤ Δ := by
        have hle : ((marginalFun φ (inequalityConstraintMap g) z.1).toReal : EReal) ≤
            ((φ z).toReal : EReal) := by
          rwa [EReal.coe_toReal hμ_top hμ_bot, EReal.coe_toReal hφz_top (hφ_bot z)]
        dsimp [Δ]; linarith [EReal.coe_le_coe_iff.1 hle]
      have hdom_eq : VariationalAnalysis.erealDomSub (φ z)
          (marginalFun φ (inequalityConstraintMap g) z.1) = (Δ : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal hφz_top (hφ_bot z), ← EReal.coe_toReal hμ_top hμ_bot,
          VariationalAnalysis.erealDomSub_coe_coe]
      rw [hdom_eq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      by_cases hΔ_lt : Δ < r
      · have hmem_U : (z, -Δ) ∈ U := hball_U <| Metric.mem_ball.2 <| by
          change max (dist z (xBar, yBar)) (dist (-Δ) 0) < r
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hΔ_nn]; exact max_lt hz_r hΔ_lt
        have hineq := hU_ineq (z, -Δ) hmem_U hg_z
          (by rw [hdom_eq, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero])
        rw [abs_neg, abs_of_nonneg hΔ_nn] at hineq; linarith
      · have hψ_diff := (abs_lt.1 (Real.dist_eq _ _ ▸ hball_ψ hz_δ₁)).1
        have hκΔ : κ * r ≤ κ * Δ := mul_le_mul_of_nonneg_left (not_lt.1 hΔ_lt) hκ.le
        nlinarith [mul_pos hκ hr]
end PartialCalmness

/-! ### Section 3: Difference Functions — Repaired Optimality Condition and Counterexample -/

section DifferenceOptimality

/-- **Necessary optimality condition for difference functions**: if $\varphi_1, \varphi_2 : Z \to
\overline{\mathbb{R}}$ on a real seminormed space are finite at $\bar{z}$ and $\bar{z}$ locally
minimizes $z \mapsto \varphi_1(z) \mathbin{\dot{-}} \varphi_2(z)$, then
$\widehat{\partial} \varphi_2(\bar{z}) \subseteq \widehat{\partial} \varphi_1(\bar{z})$. -/
theorem frechetSubdiff_subset_of_isLocalMin_erealDomSub {Z : Type*}
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {φ₁ φ₂ : Z → EReal} {zBar : Z}
    (h₁_bot : φ₁ zBar ≠ ⊥) (h₁_top : φ₁ zBar ≠ ⊤) (h₂_bot : φ₂ zBar ≠ ⊥) (h₂_top : φ₂ zBar ≠ ⊤)
    (hmin : IsLocalMin (fun z ↦ VariationalAnalysis.erealDomSub (φ₁ z) (φ₂ z)) zBar) :
    VariationalAnalysis.frechetSubdiff φ₂ zBar ⊆ VariationalAnalysis.frechetSubdiff φ₁ zBar := by
  intro zStar hzStar; rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hzStar ⊢
  refine ⟨h₁_bot, h₁_top, fun ε hε ↦ ?_⟩
  filter_upwards [hmin, hzStar.2.2 ε hε] with z hz_min hz_sub
  change VariationalAnalysis.erealDomSub (φ₁ zBar) (φ₂ zBar) ≤
    VariationalAnalysis.erealDomSub (φ₁ z) (φ₂ z) at hz_min
  rw [show VariationalAnalysis.erealDomSub (φ₁ zBar) (φ₂ zBar) =
      (((φ₁ zBar).toReal - (φ₂ zBar).toReal : ℝ) : EReal) by
    conv_lhs => rw [← EReal.coe_toReal h₁_top h₁_bot, ← EReal.coe_toReal h₂_top h₂_bot,
      VariationalAnalysis.erealDomSub_coe_coe]] at hz_min
  have hφ₂_ne_bot : φ₂ z ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hb ▸ hz_sub))
  cases hφ₁ : φ₁ z using EReal.rec with
  | top => exact le_top
  | bot =>
    rw [hφ₁, VariationalAnalysis.erealDomSub_of_ne_top bot_ne_top, EReal.bot_sub] at hz_min
    exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hz_min))
  | coe s₁ =>
    rw [hφ₁, VariationalAnalysis.erealDomSub_coe_left] at hz_min
    cases hφ₂ : φ₂ z using EReal.rec with
    | bot => exact False.elim (hφ₂_ne_bot hφ₂)
    | top =>
      rw [hφ₂, EReal.sub_top] at hz_min
      exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hz_min))
    | coe s₂ =>
      rw [hφ₂, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz_min
      rw [hφ₂, EReal.coe_le_coe_iff] at hz_sub; rw [EReal.coe_le_coe_iff]; linarith

/-- Nonempty regular subdifferential propagation for difference functions when
$\widehat{\partial} \varphi_2(\bar{z}) \ne \emptyset$. -/
theorem exists_mem_frechetSubdiff_of_isLocalMin_erealDomSub {Z : Type*}
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {φ₁ φ₂ : Z → EReal} {zBar : Z}
    (h₁_bot : φ₁ zBar ≠ ⊥) (h₁_top : φ₁ zBar ≠ ⊤) (h₂_bot : φ₂ zBar ≠ ⊥) (h₂_top : φ₂ zBar ≠ ⊤)
    (h₂_ne : (VariationalAnalysis.frechetSubdiff φ₂ zBar).Nonempty)
    (hmin : IsLocalMin (fun z ↦ VariationalAnalysis.erealDomSub (φ₁ z) (φ₂ z)) zBar) :
    (VariationalAnalysis.frechetSubdiff φ₁ zBar).Nonempty ∧
      VariationalAnalysis.frechetSubdiff φ₂ zBar ⊆ VariationalAnalysis.frechetSubdiff φ₁ zBar :=
  let hsub := frechetSubdiff_subset_of_isLocalMin_erealDomSub h₁_bot h₁_top h₂_bot h₂_top hmin
  ⟨h₂_ne.mono hsub, hsub⟩

/-- Counterexample showing that the reversed regular subdifferential inclusion
$\widehat{\partial} \varphi_1(\bar{z}) \subseteq \widehat{\partial} \varphi_2(\bar{z})$ fails at a
local minimizer of $\varphi_1 \mathbin{\dot{-}} \varphi_2$ on $Z = \mathbb{R}$. -/
theorem not_frechetSubdiff_subset_reverse_lemma64 :
    let φ₁ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let φ₂ : ℝ → EReal := fun _ ↦ ((0 : ℝ) : EReal)
    φ₁ 0 ≠ ⊥ ∧ φ₁ 0 ≠ ⊤ ∧ φ₂ 0 ≠ ⊥ ∧ φ₂ 0 ≠ ⊤ ∧
      (VariationalAnalysis.frechetSubdiff φ₂ 0).Nonempty ∧
      IsLocalMin (fun x ↦ VariationalAnalysis.erealDomSub (φ₁ x) (φ₂ x)) 0 ∧
      ¬ (VariationalAnalysis.frechetSubdiff φ₁ 0 ⊆ VariationalAnalysis.frechetSubdiff φ₂ 0) := by
  dsimp only
  have hsub₂ : VariationalAnalysis.frechetSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0 = {0} :=
    (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).frechetSubdiff_coe_eq_singleton
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _,
    ⟨0, by rw [hsub₂]; exact mem_singleton 0⟩, Filter.Eventually.of_forall fun x ↦ ?_,
    fun hinc ↦ ?_⟩
  · change VariationalAnalysis.erealDomSub ((|0| : ℝ) : EReal) ((0 : ℝ) : EReal) ≤
      VariationalAnalysis.erealDomSub ((|x| : ℝ) : EReal) ((0 : ℝ) : EReal)
    simp [abs_nonneg x]
  · have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈
        VariationalAnalysis.frechetSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) 0 := by
      rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
      refine fun ε hε ↦ Filter.Eventually.of_forall fun y ↦ ?_
      rw [abs_zero, zero_add, sub_zero, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
      linarith [le_abs_self y, mul_nonneg hε.le (abs_nonneg y)]
    have h := hinc hid_mem; rw [hsub₂, mem_singleton_iff] at h
    exact one_ne_zero (DFunLike.congr_fun h (1 : ℝ))
end DifferenceOptimality

/-! ### Section 4: Necessary Optimality Conditions in Asplund Spaces -/

section AsplundBilevelOptimality

private lemma ereal_pos_mul_ne_bot {κ : ℝ} (hκ : 0 < κ) {u : EReal} (hu : u ≠ ⊥) :
    (κ : EReal) * u ≠ ⊥ := by
  cases u using EReal.rec with
  | bot => exact False.elim (hu rfl)
  | top => rw [EReal.coe_mul_top_of_pos hκ]; exact top_ne_bot
  | coe a => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

private lemma ereal_pen_diff_eq {κ : ℝ} (hκ : 0 < κ) (c : ℝ) {u v : EReal}
    (hu_bot : u ≠ ⊥) (hvu : v ≤ u) :
    (c : EReal) + (κ : EReal) * VariationalAnalysis.erealDomSub u v =
      VariationalAnalysis.erealDomSub ((κ : EReal) * u + (c : EReal)) ((κ : EReal) * v) := by
  cases u using EReal.rec with
  | bot => exact False.elim (hu_bot rfl)
  | top =>
    rw [VariationalAnalysis.erealDomSub_top_left, EReal.coe_mul_top_of_pos hκ,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      VariationalAnalysis.erealDomSub_top_left]
  | coe a =>
    cases v using EReal.rec with
    | top => exact False.elim (EReal.coe_ne_top a (top_le_iff.1 hvu))
    | bot =>
      rw [VariationalAnalysis.erealDomSub_coe_left, sub_eq_add_neg, EReal.neg_bot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos hκ,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_mul_bot_of_pos hκ, VariationalAnalysis.erealDomSub_coe_left, sub_eq_add_neg,
        EReal.neg_bot, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    | coe b =>
      rw [VariationalAnalysis.erealDomSub_coe_coe, ← EReal.coe_mul, ← EReal.coe_add,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul,
        VariationalAnalysis.erealDomSub_coe_coe, EReal.coe_eq_coe_iff]; ring

/-- Limiting normal-cone intersection rule under
`SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff` for locally closed sets $C, D$ in a real
Banach space. -/
theorem mordukhovichNormalCone_inter_subset_of_mqc2
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {C D : Set Z} {zBar : Z}
    (hC_cl : ∃ r > (0 : ℝ), IsClosed (C ∩ Metric.closedBall zBar r))
    (hD_cl : ∃ r > (0 : ℝ), IsClosed (D ∩ Metric.closedBall zBar r))
    (hQ2 : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff C D zBar) :
    VariationalAnalysis.mordukhovichNormalCone (C ∩ D) zBar ⊆
      VariationalAnalysis.mordukhovichNormalCone C zBar +
        VariationalAnalysis.mordukhovichNormalCone D zBar := by
  rcases satisfiesMQC2_iff.1 hQ2 with ⟨⟨hzC, hzD⟩, a, ha, hsub⟩
  refine mordukhovichNormalCone_inter_subset_of_dist_subdiff hzC hzD hC_cl hD_cl ha ?_
  simpa only [VariationalAnalysis.mordukhovichSubdiffReal_def] using hsub

private lemma isClosed_epigraphSet_inter_closedBall_of_eventually_lsc
    {Z : Type*} [PseudoMetricSpace Z] {φ : Z → EReal} {zBar : Z} (rBar : ℝ)
    (hφ_lsc : ∀ᶠ z in 𝓝 zBar, LowerSemicontinuousAt φ z) :
    ∃ r > (0 : ℝ),
      IsClosed (VariationalAnalysis.epigraphSet φ ∩ Metric.closedBall (zBar, rBar) r) := by
  obtain ⟨R, hR, hball_lsc⟩ := Metric.eventually_nhds_iff.1 hφ_lsc
  refine ⟨R / 2, half_pos hR, isSeqClosed_iff_isClosed.1 fun q qLim hq_mem hq_lim ↦ ?_⟩
  have hqLim_cb := Metric.isClosed_closedBall.mem_of_tendsto hq_lim
    (Eventually.of_forall fun n ↦ (hq_mem n).2)
  refine ⟨VariationalAnalysis.mem_epigraphSet_iff.2 ?_, hqLim_cb⟩
  have hzLim_lsc := hball_lsc <|
    ((le_max_left _ _).trans (Metric.mem_closedBall.1 hqLim_cb)).trans_lt (half_lt_self hR)
  by_contra! hgt
  obtain ⟨s, hts, hs_lt⟩ : ∃ s : ℝ, qLim.2 < s ∧ (s : EReal) < φ qLim.1 := by
    cases hval : φ qLim.1 using EReal.rec with
    | bot => rw [hval] at hgt; exact False.elim (not_lt_bot hgt)
    | top => exact ⟨qLim.2 + 1, lt_add_one _, EReal.coe_lt_top _⟩
    | coe c =>
      rw [hval, EReal.coe_lt_coe_iff] at hgt
      exact ⟨(qLim.2 + c) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  obtain ⟨n, hn1, hn2⟩ := (((continuous_fst.continuousAt.tendsto.comp hq_lim).eventually
    (hzLim_lsc s hs_lt)).and ((continuous_snd.continuousAt.tendsto.comp hq_lim).eventually
      (Iio_mem_nhds hts))).exists
  exact not_lt_of_ge (VariationalAnalysis.mem_epigraphSet_iff.1 (hq_mem n).1)
    ((EReal.coe_lt_coe_iff.2 hn2).trans hn1)

private lemma exists_closedBall_graph_inequalityConstraintMap_isClosed
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {p : ℕ}
    {g : Fin p → X × Y → ℝ} {zBar : X × Y}
    (hg_lip : ∀ i, ∃ (K : ℝ≥0) (s : Set (X × Y)), s ∈ 𝓝 zBar ∧ LipschitzOnWith K (g i) s) :
    ∃ r > (0 : ℝ),
      IsClosed (SetValuedMap.graph (inequalityConstraintMap g) ∩ Metric.closedBall zBar r) := by
  choose K s hs hLip using hg_lip
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1
    (Filter.iInter_mem.2 fun i ↦ interior_mem_nhds.2 (hs i))
  let r : ℝ := R / 2; refine ⟨r, half_pos hR, ?_⟩
  have hsub_s : ∀ i : Fin p, Metric.closedBall zBar r ⊆ s i := fun i z hz ↦
    interior_subset <| Set.mem_iInter.1
      (hball ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hR))) i
  rw [show SetValuedMap.graph (inequalityConstraintMap g) ∩ Metric.closedBall zBar r =
      Metric.closedBall zBar r ∩ ⋂ i, {z : X × Y | z ∈ Metric.closedBall zBar r ∧ g i z ≤ 0} by
    ext z; simp only [mem_inter_iff, mem_graph_inequalityConstraintMap_iff, mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hg, hcb⟩ ↦ ⟨hcb, fun i ↦ ⟨hcb, hg i⟩⟩, fun ⟨hcb, hg⟩ ↦ ⟨fun i ↦ (hg i).2, hcb⟩⟩]
  refine Metric.isClosed_closedBall.inter (isClosed_iInter fun i ↦ ?_)
  exact (((hLip i).mono (hsub_s i)).continuousOn.prodMk continuousOn_const
    ).preimage_isClosed_of_isClosed Metric.isClosed_closedBall OrderClosedTopology.isClosed_le'

private lemma isClosed_prod_univ_inter_closedBall {Z : Type*} [PseudoMetricSpace Z] {S : Set Z}
    {zBar : Z} (rBar : ℝ) (hS_cl : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall zBar r)) :
    ∃ r > (0 : ℝ), IsClosed ((S ×ˢ (Set.univ : Set ℝ)) ∩ Metric.closedBall (zBar, rBar) r) := by
  obtain ⟨r, hr, hcl⟩ := hS_cl; refine ⟨r, hr, ?_⟩
  rw [show (S ×ˢ (Set.univ : Set ℝ)) ∩ Metric.closedBall (zBar, rBar) r =
      (S ∩ Metric.closedBall zBar r) ×ˢ Metric.closedBall rBar r by
    ext ⟨z, t⟩; simp only [mem_inter_iff, mem_prod, mem_univ, and_true, Metric.mem_closedBall,
      Prod.dist_eq, max_le_iff]; tauto]
  exact hcl.prod Metric.isClosed_closedBall

private lemma eventually_lsc_add_charIndicator_of_locally_closed {Z : Type*} [PseudoMetricSpace Z]
    {φ : Z → EReal} {S : Set Z} {zBar : Z} (hφ_bot : ∀ z, φ z ≠ ⊥)
    (hφ_lsc : ∀ᶠ z in 𝓝 zBar, LowerSemicontinuousAt φ z)
    (hS_cl : ∃ r > (0 : ℝ), IsClosed (S ∩ Metric.closedBall zBar r)) :
    ∀ᶠ z in 𝓝 zBar,
      LowerSemicontinuousAt (fun w ↦ φ w + VariationalAnalysis.charIndicator S w) z := by
  obtain ⟨r, hr, hcl⟩ := hS_cl
  filter_upwards [hφ_lsc, Metric.ball_mem_nhds zBar hr] with z hz_lsc hz_ball a ha
  change a < φ z + VariationalAnalysis.charIndicator S z at ha
  by_cases hzS : z ∈ S
  · rw [VariationalAnalysis.charIndicator_of_mem hzS, add_zero] at ha
    filter_upwards [hz_lsc a ha] with w hw
    change a < φ w + VariationalAnalysis.charIndicator S w
    by_cases hwS : w ∈ S
    · rwa [VariationalAnalysis.charIndicator_of_mem hwS, add_zero]
    · rw [VariationalAnalysis.charIndicator_of_notMem hwS, EReal.add_top_of_ne_bot (hφ_bot w)]
      exact hw.trans_le le_top
  · rw [VariationalAnalysis.charIndicator_of_notMem hzS, EReal.add_top_of_ne_bot (hφ_bot z)] at ha
    filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz_ball)
      (hcl.isOpen_compl.mem_nhds fun h : z ∈ S ∩ Metric.closedBall zBar r ↦ hzS h.1)]
      with w ⟨hw_ball, hw_not_cl⟩
    change a < φ w + VariationalAnalysis.charIndicator S w
    have hw_notS : w ∉ S := fun hwS ↦ hw_not_cl ⟨hwS, Metric.ball_subset_closedBall hw_ball⟩
    rwa [VariationalAnalysis.charIndicator_of_notMem hw_notS, EReal.add_top_of_ne_bot (hφ_bot w)]

private lemma mem_frechetSubdiff_const_mul_comp_fst
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : X → EReal} {xBar : X} (yBar : Y)
    {κ : ℝ} (hκ : 0 < κ) {uStar : StrongDual ℝ X}
    (huStar : uStar ∈ VariationalAnalysis.frechetSubdiff μ xBar) :
    prodDual (κ • uStar) (0 : StrongDual ℝ Y) ∈
      VariationalAnalysis.frechetSubdiff (fun z : X × Y ↦ (κ : EReal) * μ z.1) (xBar, yBar) := by
  rcases VariationalAnalysis.mem_frechetSubdiff_iff.1 huStar with ⟨hμ_bot, hμ_top, hineq⟩
  have hval : (κ : EReal) * μ xBar = ((κ * (μ xBar).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hμ_top hμ_bot, ← EReal.coe_mul]
  rw [VariationalAnalysis.mem_frechetSubdiff_iff]
  refine ⟨by dsimp only; rw [hval]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hval]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  filter_upwards [(continuous_fst.continuousAt (x := (xBar, yBar))).eventually
    (hineq (ε / κ) (div_pos hε hκ))] with z hz
  change ((((κ : EReal) * μ xBar).toReal +
    prodDual (κ • uStar) 0 (z - (xBar, yBar)) - ε * ‖z - (xBar, yBar)‖ : ℝ) : EReal) ≤
      (κ : EReal) * μ z.1
  rw [hval, EReal.toReal_coe]
  cases hμz : μ z.1 using EReal.rec with
  | bot => rw [hμz] at hz; exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hz))
  | top => rw [EReal.coe_mul_top_of_pos hκ]; exact le_top
  | coe b =>
    rw [hμz, EReal.coe_le_coe_iff] at hz; rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hz hκ.le
    have hlin : κ * ((μ xBar).toReal + uStar (z.1 - xBar) - (ε / κ) * ‖z.1 - xBar‖) =
        κ * (μ xBar).toReal + κ * uStar (z.1 - xBar) - ε * ‖z.1 - xBar‖ := by field_simp [hκ.ne']
    have hfst : ‖z.1 - xBar‖ ≤ ‖z - (xBar, yBar)‖ := norm_fst_le (z - (xBar, yBar))
    rw [show prodDual (κ • uStar) (0 : StrongDual ℝ Y) (z - (xBar, yBar)) = κ * uStar (z.1 - xBar)
      by simp [prodDual_apply]]; linarith [mul_le_mul_of_nonneg_left hfst hε.le]

private lemma prodDual_zero_mem_frechetSubdiff_add_charIndicator
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {φ : X × Y → EReal} {G : X → Set Y}
    {xBar : X} {yBar : Y} {uStar : StrongDual ℝ X} (hφ_bot : ∀ z, φ z ≠ ⊥) (hyBar : yBar ∈ G xBar)
    (hφ_eq_μ : φ (xBar, yBar) = marginalFun φ G xBar)
    (huStar : uStar ∈ VariationalAnalysis.frechetSubdiff (marginalFun φ G) xBar) :
    prodDual uStar (0 : StrongDual ℝ Y) ∈ VariationalAnalysis.frechetSubdiff
      (fun z : X × Y ↦ φ z + VariationalAnalysis.charIndicator (SetValuedMap.graph G) z)
      (xBar, yBar) := by
  rcases VariationalAnalysis.mem_frechetSubdiff_iff.1 huStar with ⟨hμ_bot, hμ_top, hineq⟩
  have hbar_val : φ (xBar, yBar) +
      VariationalAnalysis.charIndicator (SetValuedMap.graph G) (xBar, yBar) =
      marginalFun φ G xBar := by
    rw [VariationalAnalysis.charIndicator_of_mem (SetValuedMap.mem_graph_iff.2 hyBar), add_zero,
      hφ_eq_μ]
  rw [VariationalAnalysis.mem_frechetSubdiff_iff]
  refine ⟨by rw [hbar_val]; exact hμ_bot, by rw [hbar_val]; exact hμ_top, fun ε hε ↦ ?_⟩
  filter_upwards [(continuous_fst.continuousAt (x := (xBar, yBar))).eventually (hineq ε hε)]
    with z hz
  rw [hbar_val]
  by_cases hzG : z ∈ SetValuedMap.graph G
  · rw [VariationalAnalysis.charIndicator_of_mem hzG, add_zero]
    refine le_trans ?_ (hz.trans (marginalFun_le_of_mem (SetValuedMap.mem_graph_iff.1 hzG)))
    rw [EReal.coe_le_coe_iff, show prodDual uStar (0 : StrongDual ℝ Y) (z - (xBar, yBar)) =
      uStar (z.1 - xBar) by simp [prodDual_apply]]
    have hfst : ‖z.1 - xBar‖ ≤ ‖z - (xBar, yBar)‖ := norm_fst_le (z - (xBar, yBar))
    linarith [mul_le_mul_of_nonneg_left hfst hε.le]
  · rw [VariationalAnalysis.charIndicator_of_notMem hzG, EReal.add_top_of_ne_bot (hφ_bot z)]
    exact le_top

section BanachAsplund
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {p : ℕ}

private lemma mordukhovichSubdiff_add_charIndicator_subset
    {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {xBar : X} {yBar : Y}
    (hφ_bot : ∀ z, φ z ≠ ⊥) (hφ_top : φ (xBar, yBar) ≠ ⊤) (hg_bar : ∀ i, g i (xBar, yBar) ≤ 0)
    (hφ_lsc : ∀ᶠ z in 𝓝 (xBar, yBar), LowerSemicontinuousAt φ z)
    (hg_lip : ∀ i, ∃ (K : ℝ≥0) (s : Set (X × Y)), s ∈ 𝓝 (xBar, yBar) ∧ LipschitzOnWith K (g i) s)
    (hA : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal)) :
    VariationalAnalysis.mordukhovichSubdiff (fun z : X × Y ↦ φ z +
      VariationalAnalysis.charIndicator (SetValuedMap.graph (inequalityConstraintMap g)) z)
      (xBar, yBar) ⊆
      VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) +
        VariationalAnalysis.mordukhovichNormalCone
          (SetValuedMap.graph (inequalityConstraintMap g)) (xBar, yBar) := by
  intro w hw; let G := inequalityConstraintMap g; let rBar : ℝ := (φ (xBar, yBar)).toReal
  have hsum_bot : ∀ z : X × Y,
      φ z + VariationalAnalysis.charIndicator (SetValuedMap.graph G) z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hφ_bot z, VariationalAnalysis.charIndicator_ne_bot _ z⟩
  have hsum_bar : φ (xBar, yBar) +
      VariationalAnalysis.charIndicator (SetValuedMap.graph G) (xBar, yBar) = φ (xBar, yBar) := by
    rw [VariationalAnalysis.charIndicator_of_mem (mem_graph_inequalityConstraintMap_iff.2 hg_bar),
      add_zero]
  have hG_cl := exists_closedBall_graph_inequalityConstraintMap_isClosed hg_lip
  have hepi_norm : VariationalAnalysis.epigraphLinear w ∈
      VariationalAnalysis.mordukhovichNormalCone
        (VariationalAnalysis.epigraphSet φ ∩ (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ)))
        ((xBar, yBar), rBar) := by
    rw [← show VariationalAnalysis.epigraphSet
        (fun z ↦ φ z + VariationalAnalysis.charIndicator (SetValuedMap.graph G) z) =
        VariationalAnalysis.epigraphSet φ ∩ (SetValuedMap.graph G ×ˢ (Set.univ : Set ℝ)) by
      rw [epigraphSet_add_charIndicator_graph G hφ_bot]; ext ⟨z, t⟩; simp]
    simpa only [hsum_bar] using (mem_mordukhovichSubdiff_iff_epigraphSet_normal hsum_bot
      (by rw [hsum_bar]; exact hφ_top)
      (eventually_lsc_add_charIndicator_of_locally_closed hφ_bot hφ_lsc hG_cl)).1 hw
  obtain ⟨η₁, hη₁, η₂, hη₂, hη_sum⟩ := Set.mem_add.1 <|
    mordukhovichNormalCone_inter_subset_of_mqc2
      (isClosed_epigraphSet_inter_closedBall_of_eventually_lsc rBar hφ_lsc)
      (isClosed_prod_univ_inter_closedBall rBar hG_cl) hA hepi_norm
  obtain ⟨ν, hν, rfl⟩ := mem_mordukhovichNormalCone_prod_univ_iff.1 hη₂
  rw [show η₁ = VariationalAnalysis.epigraphLinear (w - ν) by
    rw [eq_sub_of_add_eq hη_sum]; refine ContinuousLinearMap.ext fun ⟨z, t⟩ ↦ ?_
    change (w z - t) - ν z = (w - ν) z - t; rw [sub_apply]; ring] at hη₁
  exact ⟨w - ν, (mem_mordukhovichSubdiff_iff_epigraphSet_normal hφ_bot hφ_top hφ_lsc).2 hη₁,
    ν, hν, sub_add_cancel w ν⟩

private lemma exists_padded_multipliers_of_mem_normalCone_graph
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {g : Fin p → X × Y → ℝ} {zBar : X × Y} (hg_bar : ∀ i, g i zBar ≤ 0)
    (hg_lip : ∀ i, ∃ (K : ℝ≥0) (s : Set (X × Y)), s ∈ 𝓝 zBar ∧ LipschitzOnWith K (g i) s)
    (hbcq : SatisfiesBCQ g zBar) {ν : StrongDual ℝ (X × Y)}
    (hν : ν ∈ VariationalAnalysis.mordukhovichNormalCone
      (SetValuedMap.graph (inequalityConstraintMap g)) zBar) :
    ∃ (c : Fin p → ℝ) (ξ : Fin p → StrongDual ℝ (X × Y)),
      (∀ i, ξ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) zBar) ∧
      (∀ i, 0 ≤ c i ∧ c i * g i zBar = 0) ∧ ν = ∑ i, c i • ξ i := by
  classical
  have hXY := isAsplundSpace_prod hX hY
  choose ξ₀ hξ₀ using fun i : Fin p ↦
    let ⟨_, _, hs, hLip⟩ := hg_lip i
    nonempty_mordukhovichSubdiffReal_of_lipschitzOnWith hXY hs hLip
  rw [graph_inequalityConstraintMap] at hν
  obtain ⟨c₀, ξ_act, hact, hν_eq⟩ :=
    mem_mordukhovichNormalCone_iInter_le_zero_of_bcq hXY hg_bar hg_lip hbcq hν
  let c : Fin p → ℝ := fun i ↦ if i ∈ activeSet g zBar then c₀ i else 0
  let ξ : Fin p → StrongDual ℝ (X × Y) := fun i ↦ if i ∈ activeSet g zBar then ξ_act i else ξ₀ i
  refine ⟨c, ξ, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp [ξ]; split_ifs with hi; · exact (hact i hi).2
    · exact hξ₀ i
  · dsimp [c]; split_ifs with hi
    · exact ⟨(hact i hi).1, by rw [mem_activeSet_iff.1 hi, mul_zero]⟩
    · exact ⟨le_rfl, zero_mul _⟩
  · rw [hν_eq, show ∑ i ∈ activeSet g zBar, c₀ i • ξ_act i = ∑ i ∈ activeSet g zBar, c i • ξ i from
      Finset.sum_congr rfl fun i hi ↦ by simp only [c, ξ, hi, ↓reduceIte]]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [c, hi, ↓reduceIte, zero_smul]

/-- **Necessary optimality conditions for optimistic bilevel programs in Asplund spaces**:
under partial calmness with modulus $\kappa > 0$, local lower semicontinuity of $\varphi$, local
Lipschitz continuity of $g_i$, Fréchet differentiability of $\psi$ at $(\bar{x}, \bar{y})$,
`SatisfiesBCQ`, and `SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff` for $\mathrm{epi}\,
\varphi$ and $\mathrm{gph}\, G \times \mathbb{R}$, every $u^* \in \widehat{\partial} \mu(\bar{x})$
admits multipliers $\lambda, \beta \ge 0$ satisfying both limiting-subgradient stationarity
inclusions and complementary slackness. -/
theorem bilevel_necessary_optimality_asplund
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ} {ψ' : StrongDual ℝ (X × Y)}
    {xBar : X} {yBar : Y} {κ : ℝ} {uStar : StrongDual ℝ X}
    (hφ_bot : ∀ z, φ z ≠ ⊥) (hcalm : IsPartiallyCalmAtWith φ g ψ xBar yBar κ)
    (hφ_lsc : ∀ᶠ z in 𝓝 (xBar, yBar), LowerSemicontinuousAt φ z)
    (hg_lip : ∀ i, ∃ (K : ℝ≥0) (s : Set (X × Y)), s ∈ 𝓝 (xBar, yBar) ∧ LipschitzOnWith K (g i) s)
    (hψ_diff : HasFDerivAt ψ ψ' (xBar, yBar)) (hbcq : SatisfiesBCQ g (xBar, yBar))
    (hA : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (huStar : uStar ∈ VariationalAnalysis.frechetSubdiff
      (marginalFun φ (inequalityConstraintMap g)) xBar) :
    ∃ (lam β : Fin p → ℝ) (ζ₁ ζ₂ : StrongDual ℝ (X × Y)) (ξ₁ ξ₂ : Fin p → StrongDual ℝ (X × Y)),
      ζ₁ ∈ VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) ∧
      ζ₂ ∈ VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) ∧
      (∀ i, ξ₁ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
      (∀ i, ξ₂ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
      prodDual uStar 0 = ζ₁ + ∑ i, β i • ξ₁ i ∧
      prodDual uStar 0 = κ⁻¹ • ψ' + ζ₂ + ∑ i, lam i • ξ₂ i ∧
      ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (xBar, yBar) = 0 ∧ β i * g i (xBar, yBar) = 0 := by
  let G := inequalityConstraintMap g; let μ := marginalFun φ G; let zBar : X × Y := (xBar, yBar)
  rcases isPartiallyCalmAtWith_iff.1 hcalm with ⟨hfeas, _, hκ, _⟩
  have hg_bar : ∀ i : Fin p, g i zBar ≤ 0 := (mem_bilevelFeasibleSet_iff.1 hfeas).1
  have hzBar_G : zBar ∈ SetValuedMap.graph G := mem_graph_inequalityConstraintMap_iff.2 hg_bar
  have hφ_eq_μ : φ zBar = μ xBar := apply_eq_marginalFun_of_mem_bilevelFeasibleSet hfeas
  have hφ_top : φ zBar ≠ ⊤ := hφ_eq_μ ▸ (VariationalAnalysis.mem_frechetSubdiff_iff.1 huStar).2.1
  have hpen_min := isLocalMinOn_penalized_of_isPartiallyCalmAtWith hφ_bot hφ_top hcalm
    hψ_diff.continuousAt
  let φ₁ : X × Y → EReal := fun z ↦
    ((κ : EReal) * φ z + VariationalAnalysis.charIndicator (SetValuedMap.graph G) z) + (ψ z : EReal)
  let φ₂ : X × Y → EReal := fun z ↦ (κ : EReal) * μ z.1
  have hφ₁_bar : φ₁ zBar = (((κ * (φ zBar).toReal + ψ zBar) : ℝ) : EReal) := by
    dsimp [φ₁]; rw [VariationalAnalysis.charIndicator_of_mem hzBar_G, add_zero]
    conv_lhs => rw [← EReal.coe_toReal hφ_top (hφ_bot zBar)]
  have hφ₂_bar : φ₂ zBar = ((κ * (φ zBar).toReal : ℝ) : EReal) := by
    dsimp [φ₂]; rw [← hφ_eq_μ]; conv_lhs => rw [← EReal.coe_toReal hφ_top (hφ_bot zBar)]
  have hpen_bar : (ψ zBar : EReal) +
      (κ : EReal) * VariationalAnalysis.erealDomSub (φ zBar) (μ xBar) = (ψ zBar : EReal) := by
    rw [← hφ_eq_μ, ← EReal.coe_toReal hφ_top (hφ_bot zBar),
      VariationalAnalysis.erealDomSub_coe_coe, sub_self, EReal.coe_zero, mul_zero, add_zero]
  have hmin_diff : IsLocalMin (fun z ↦ VariationalAnalysis.erealDomSub (φ₁ z) (φ₂ z)) zBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hpen_min
    filter_upwards [hpen_min] with z hz_pen
    rw [hφ₁_bar, hφ₂_bar, VariationalAnalysis.erealDomSub_coe_coe,
      show κ * (φ zBar).toReal + ψ zBar - κ * (φ zBar).toReal = ψ zBar by ring]
    by_cases hzG : z ∈ SetValuedMap.graph G
    · refine (show (ψ zBar : EReal) ≤
          (ψ z : EReal) + (κ : EReal) * VariationalAnalysis.erealDomSub (φ z) (μ z.1) by
        have h := hz_pen (mem_graph_inequalityConstraintMap_iff.1 hzG); rwa [hpen_bar] at h
      ).trans_eq ?_
      dsimp [φ₁, φ₂]; rw [VariationalAnalysis.charIndicator_of_mem hzG, add_zero]
      exact ereal_pen_diff_eq hκ (ψ z) (hφ_bot z)
        (marginalFun_le_of_mem (SetValuedMap.mem_graph_iff.1 hzG))
    · dsimp [φ₁]
      rw [VariationalAnalysis.charIndicator_of_notMem hzG,
        EReal.add_top_of_ne_bot (ereal_pos_mul_ne_bot hκ (hφ_bot z)),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), VariationalAnalysis.erealDomSub_top_left]
      exact le_top
  have hsub_pen := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hψ_diff).1 <|
    frechetSubdiff_subset_of_isLocalMin_erealDomSub
      (by rw [hφ₁_bar]; exact EReal.coe_ne_bot _) (by rw [hφ₁_bar]; exact EReal.coe_ne_top _)
      (by rw [hφ₂_bar]; exact EReal.coe_ne_bot _) (by rw [hφ₂_bar]; exact EReal.coe_ne_top _)
      hmin_diff (mem_frechetSubdiff_const_mul_comp_fst yBar hκ huStar)
  have hmord_scaled : prodDual (κ • uStar) (0 : StrongDual ℝ Y) - ψ' ∈
      κ • VariationalAnalysis.mordukhovichSubdiff
        (fun z : X × Y ↦ φ z + VariationalAnalysis.charIndicator (SetValuedMap.graph G) z)
        zBar := by
    rw [← mordukhovichSubdiff_const_mul hκ
      (fun z ↦ EReal.add_ne_bot_iff.2
        ⟨hφ_bot z, VariationalAnalysis.charIndicator_ne_bot _ z⟩) zBar,
      ← show (fun z : X × Y ↦ (κ : EReal) * φ z +
          VariationalAnalysis.charIndicator (SetValuedMap.graph G) z) =
        fun z : X × Y ↦ (κ : EReal) *
          (φ z + VariationalAnalysis.charIndicator (SetValuedMap.graph G) z) by
      ext z; by_cases hzG : z ∈ SetValuedMap.graph G
      · rw [VariationalAnalysis.charIndicator_of_mem hzG, add_zero, add_zero]
      · rw [VariationalAnalysis.charIndicator_of_notMem hzG,
          EReal.add_top_of_ne_bot (ereal_pos_mul_ne_bot hκ (hφ_bot z)),
          EReal.add_top_of_ne_bot (hφ_bot z), EReal.coe_mul_top_of_pos hκ]]
    exact VariationalAnalysis.frechetSubdiff_subset_mordukhovichSubdiff _ _ hsub_pen
  obtain ⟨w₂, hw₂_mem, hw₂_eq⟩ := hmord_scaled
  rw [show w₂ = prodDual uStar 0 - κ⁻¹ • ψ' by
    have hsmul := congrArg (fun η : StrongDual ℝ (X × Y) ↦ κ⁻¹ • η) hw₂_eq
    dsimp only at hsmul; rw [inv_smul_smul₀ hκ.ne', smul_sub] at hsmul; rw [hsmul]; congr 1
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [prodDual_apply, inv_mul_cancel_left₀ hκ.ne']] at hw₂_mem
  have hw₁_mem := VariationalAnalysis.frechetSubdiff_subset_mordukhovichSubdiff _ _
    (prodDual_zero_mem_frechetSubdiff_add_charIndicator hφ_bot
      (mem_inequalityConstraintMap_iff.2 hg_bar) hφ_eq_μ huStar)
  obtain ⟨ζ₁, hζ₁, ν₁, hν₁, hsum₁⟩ := Set.mem_add.1 <|
    mordukhovichSubdiff_add_charIndicator_subset hφ_bot hφ_top hg_bar hφ_lsc hg_lip hA hw₁_mem
  obtain ⟨ζ₂, hζ₂, ν₂, hν₂, hsum₂⟩ := Set.mem_add.1 <|
    mordukhovichSubdiff_add_charIndicator_subset hφ_bot hφ_top hg_bar hφ_lsc hg_lip hA hw₂_mem
  obtain ⟨β, ξ₁, hξ₁, hβ_comp, hν₁_eq⟩ :=
    exists_padded_multipliers_of_mem_normalCone_graph hX hY hg_bar hg_lip hbcq hν₁
  obtain ⟨lam, ξ₂, hξ₂, hlam_comp, hν₂_eq⟩ :=
    exists_padded_multipliers_of_mem_normalCone_graph hX hY hg_bar hg_lip hbcq hν₂
  refine ⟨lam, β, ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, by rw [← hsum₁, hν₁_eq], ?_, fun i ↦
    ⟨(hlam_comp i).1, (hβ_comp i).1, (hlam_comp i).2, (hβ_comp i).2⟩⟩
  rw [show prodDual uStar 0 = κ⁻¹ • ψ' + (ζ₂ + ν₂) by rw [hsum₂]; abel, hν₂_eq, add_assoc]

/-- Global lower-semicontinuity and `DifferentiableAt` version of
`bilevel_necessary_optimality_asplund`. -/
theorem bilevel_necessary_optimality_asplund_of_lsc_differentiableAt
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ} {xBar : X} {yBar : Y} {κ : ℝ}
    {uStar : StrongDual ℝ X} (hφ_bot : ∀ z, φ z ≠ ⊥)
    (hcalm : IsPartiallyCalmAtWith φ g ψ xBar yBar κ) (hφ_lsc : LowerSemicontinuous φ)
    (hg_lip : ∀ i, ∃ (K : ℝ≥0) (s : Set (X × Y)), s ∈ 𝓝 (xBar, yBar) ∧ LipschitzOnWith K (g i) s)
    (hψ_diff : DifferentiableAt ℝ ψ (xBar, yBar)) (hbcq : SatisfiesBCQ g (xBar, yBar))
    (hA : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (huStar : uStar ∈ VariationalAnalysis.frechetSubdiff
      (marginalFun φ (inequalityConstraintMap g)) xBar) :
    ∃ (lam β : Fin p → ℝ) (ζ₁ ζ₂ : StrongDual ℝ (X × Y)) (ξ₁ ξ₂ : Fin p → StrongDual ℝ (X × Y)),
      ζ₁ ∈ VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) ∧
      ζ₂ ∈ VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) ∧
      (∀ i, ξ₁ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
      (∀ i, ξ₂ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
      prodDual uStar 0 = ζ₁ + ∑ i, β i • ξ₁ i ∧
      prodDual uStar 0 = κ⁻¹ • fderiv ℝ ψ (xBar, yBar) + ζ₂ + ∑ i, lam i • ξ₂ i ∧
      ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (xBar, yBar) = 0 ∧ β i * g i (xBar, yBar) = 0 :=
  bilevel_necessary_optimality_asplund hX hY hφ_bot hcalm
    (Eventually.of_forall fun z ↦ hφ_lsc.lowerSemicontinuousAt z)
    hg_lip hψ_diff.hasFDerivAt hbcq hA huStar

/-- Existential corollary of `bilevel_necessary_optimality_asplund` under
$\widehat{\partial} \mu(\bar{x}) \ne \emptyset$. -/
theorem exists_bilevel_necessary_optimality_asplund
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {φ : X × Y → EReal} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ} {xBar : X} {yBar : Y} {κ : ℝ}
    (hφ_bot : ∀ z, φ z ≠ ⊥) (hcalm : IsPartiallyCalmAtWith φ g ψ xBar yBar κ)
    (hφ_lsc : LowerSemicontinuous φ)
    (hg_lip : ∀ i, ∃ (K : ℝ≥0) (s : Set (X × Y)), s ∈ 𝓝 (xBar, yBar) ∧ LipschitzOnWith K (g i) s)
    (hψ_diff : DifferentiableAt ℝ ψ (xBar, yBar)) (hbcq : SatisfiesBCQ g (xBar, yBar))
    (hA : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), (φ (xBar, yBar)).toReal))
    (hμ_ne : (VariationalAnalysis.frechetSubdiff
      (marginalFun φ (inequalityConstraintMap g)) xBar).Nonempty) :
    ∃ uStar ∈ VariationalAnalysis.frechetSubdiff (marginalFun φ (inequalityConstraintMap g)) xBar,
      ∃ (lam β : Fin p → ℝ) (ζ₁ ζ₂ : StrongDual ℝ (X × Y)) (ξ₁ ξ₂ : Fin p → StrongDual ℝ (X × Y)),
        ζ₁ ∈ VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) ∧
        ζ₂ ∈ VariationalAnalysis.mordukhovichSubdiff φ (xBar, yBar) ∧
        (∀ i, ξ₁ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
        (∀ i, ξ₂ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (xBar, yBar)) ∧
        prodDual uStar 0 = ζ₁ + ∑ i, β i • ξ₁ i ∧
        prodDual uStar 0 = κ⁻¹ • fderiv ℝ ψ (xBar, yBar) + ζ₂ + ∑ i, lam i • ξ₂ i ∧
        ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (xBar, yBar) = 0 ∧ β i * g i (xBar, yBar) = 0 :=
  let ⟨uStar, huStar⟩ := hμ_ne
  ⟨uStar, huStar, bilevel_necessary_optimality_asplund_of_lsc_differentiableAt hX hY hφ_bot
    hcalm hφ_lsc hg_lip hψ_diff hbcq hA huStar⟩
end BanachAsplund
end AsplundBilevelOptimality

/-! ### Section 5: Sufficient Conditions for Nonempty Regular Subdifferentials -/

section NonemptyFrechetSubdiff

/-- Every real-valued convex function $\mu : X \to \mathbb{R}$ on a real seminormed space that is
continuous at $\bar{x}$ admits a continuous convex subgradient at $\bar{x}$. -/
theorem nonempty_subdifferential_of_convexOn_continuousAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {μ : X → ℝ} {xBar : X}
    (hconv : ConvexOn ℝ Set.univ μ) (hcont : ContinuousAt μ xBar) :
    (TauCeti.subdifferential (VariationalAnalysis.evalPairing X)
      (fun x ↦ (μ x : EReal)) xBar).Nonempty := by
  let C : Set (X × ℝ) := {p : X × ℝ | μ p.1 ≤ p.2}
  have hC_conv : Convex ℝ C := by simpa [C] using hconv.convex_epigraph
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
  let U : Set (X × ℝ) := Metric.ball xBar δ ×ˢ Set.Ioi (μ xBar + 1)
  have hU_open : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have hU_sub : U ⊆ C := fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ by
    have hx_dist := abs_lt.1 (Real.dist_eq _ _ ▸ hball hx)
    have ht' : μ xBar + 1 < t := ht; change μ x ≤ t; linarith [hx_dist.2]
  let q₀ : X × ℝ := (xBar, μ xBar + 2)
  have hq₀_U : q₀ ∈ U := ⟨Metric.mem_ball_self hδ, by change μ xBar + 1 < μ xBar + 2; linarith⟩
  have hbar_not_int : (xBar, μ xBar) ∉ interior C := fun hmem ↦ by
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.1 (isOpen_interior.mem_nhds hmem)
    have htest : (xBar, μ xBar - r / 2) ∈ C := interior_subset <| hr_ball <| by
      change max (dist xBar xBar) (dist (μ xBar - r / 2) (μ xBar)) < r
      rw [dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr),
        max_eq_right (half_pos hr).le]; exact half_lt_self hr
    change μ xBar ≤ μ xBar - r / 2 at htest; linarith
  obtain ⟨f, u, hf_int, hu_bar⟩ := geometric_hahn_banach_open hC_conv.interior isOpen_interior
    (convex_singleton (xBar, μ xBar)) (Set.disjoint_singleton_right.2 hbar_not_int)
  have hu_le : u ≤ f (xBar, μ xBar) := hu_bar (xBar, μ xBar) (mem_singleton _)
  have hf_C : ∀ p ∈ C, f p ≤ f (xBar, μ xBar) := fun p hp ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      let t : ℝ := min (1 / 2) (ε / (|f p - f q₀| + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      let V : Set (X × ℝ) := (fun z : X × ℝ ↦ t⁻¹ • (z - (1 - t) • p)) ⁻¹' U
      have hV_sub : V ⊆ C := fun z hz ↦ by
        rw [← show (1 - t) • p + t • (t⁻¹ • (z - (1 - t) • p)) = z by
          rw [smul_inv_smul₀ ht_pos.ne']; abel]
        exact hC_conv hp (hU_sub hz) (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num)))
          ht_pos.le (by ring)
      have hpt_V : (1 - t) • p + t • q₀ ∈ V := by
        change t⁻¹ • (((1 - t) • p + t • q₀) - (1 - t) • p) ∈ U
        rw [add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne']; exact hq₀_U
      have hlt := (hf_int _ (interior_maximal hV_sub (hU_open.preimage (by fun_prop)) hpt_V)
        ).trans_le hu_le
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlt
      have ht_bd : t * (f p - f q₀) ≤ ε :=
        (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (f p - f q₀)] :
            f p - f q₀ ≤ |f p - f q₀| + 1) ht_pos.le).trans
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity)))
      linarith
  have hf_vert_neg : f (0, 1) < 0 := by
    have hlt := (hf_int q₀ (interior_maximal hU_sub hU_open hq₀_U)).trans_le hu_le
    rw [show q₀ = (xBar, μ xBar) + (2 : ℝ) • ((0 : X), (1 : ℝ)) by ext <;> simp [q₀],
      map_add, map_smul, smul_eq_mul] at hlt; linarith
  let lam : ℝ := -f (0, 1); have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  refine ⟨lam⁻¹ • f.comp (.inl ℝ X ℝ), (TauCeti.mem_subdifferential_coe_iff _ μ).2 fun x ↦ ?_⟩
  rw [VariationalAnalysis.evalPairing_apply]
  have hsub_le : f ((x, μ x) - (xBar, μ xBar)) ≤ 0 := by
    rw [map_sub]; linarith [hf_C (x, μ x) (le_rfl : μ x ≤ μ x)]
  rw [show (x, μ x) - (xBar, μ xBar) =
      (x - xBar, (0 : ℝ)) + (μ x - μ xBar) • ((0 : X), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, smul_eq_mul] at hsub_le
  have hdiv := (mul_le_mul_iff_right₀ (inv_pos.2 hlam_pos)).2
    (show f (x - xBar, 0) ≤ lam * (μ x - μ xBar) by dsimp [lam]; linarith)
  rw [inv_mul_cancel_left₀ hlam_pos.ne'] at hdiv
  change μ xBar + lam⁻¹ * f (x - xBar, 0) ≤ μ x; linarith

/-- First sufficient condition for $\widehat{\partial} \mu(\bar{x}) \ne \emptyset$: convexity and
continuity of $\mu : X \to \mathbb{R}$ at $\bar{x}$. -/
theorem nonempty_frechetSubdiff_of_convexOn_continuousAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] {μ : X → ℝ} {xBar : X}
    (hconv : ConvexOn ℝ Set.univ μ) (hcont : ContinuousAt μ xBar) :
    (VariationalAnalysis.frechetSubdiff (fun x ↦ (μ x : EReal)) xBar).Nonempty :=
  (nonempty_subdifferential_of_convexOn_continuousAt hconv hcont).mono
    VariationalAnalysis.subdifferential_subset_frechetSubdiff

/-- Second sufficient condition for $\widehat{\partial} \mu(\bar{x}) \ne \emptyset$: lower
regularity and local Lipschitzness of $\mu : X \to \mathbb{R}$ on a Banach Asplund space. -/
theorem nonempty_frechetSubdiff_of_lowerRegular_of_lipschitzOnWith
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : VariationalAnalysis.IsAsplundSpace X) {μ : X → ℝ} {K : ℝ≥0} {s : Set X} {xBar : X}
    (hreg : VariationalAnalysis.frechetSubdiff (fun x ↦ (μ x : EReal)) xBar =
      VariationalAnalysis.mordukhovichSubdiffReal μ xBar)
    (hs : s ∈ 𝓝 xBar) (hLip : LipschitzOnWith K μ s) :
    (VariationalAnalysis.frechetSubdiff (fun x ↦ (μ x : EReal)) xBar).Nonempty :=
  hreg ▸ nonempty_mordukhovichSubdiffReal_of_lipschitzOnWith hX hs hLip
end NonemptyFrechetSubdiff

/-! ### Section 6: Smooth Bilevel Programs under Strict Differentiability and MFCQ -/

section SmoothBilevelOptimality
section StrictDiffDef
variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A map $f : E \to F$ over $\mathbb{k}$ is strictly differentiable at $x \in E$ if it admits a
strict Fréchet derivative `HasStrictFDerivAt f f' x`. -/
def StrictDifferentiableAt (f : E → F) (x : E) : Prop :=
  ∃ f' : E →L[𝕜] F, HasStrictFDerivAt f f' x
theorem strictDifferentiableAt_def (f : E → F) (x : E) :
    StrictDifferentiableAt 𝕜 f x = ∃ f' : E →L[𝕜] F, HasStrictFDerivAt f f' x := rfl

variable {𝕜}
@[simp, grind =]
theorem strictDifferentiableAt_iff {f : E → F} {x : E} :
    StrictDifferentiableAt 𝕜 f x ↔ ∃ f' : E →L[𝕜] F, HasStrictFDerivAt f f' x := Iff.rfl

/-- Any map with `HasStrictFDerivAt f f' x` satisfies `StrictDifferentiableAt 𝕜 f x`. -/
theorem strictDifferentiableAt_of_hasStrictFDerivAt {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasStrictFDerivAt f f' x) : StrictDifferentiableAt 𝕜 f x := ⟨f', hf⟩

/-- Strict differentiability at $x$ implies Fréchet differentiability at $x$. -/
theorem StrictDifferentiableAt.differentiableAt {f : E → F} {x : E}
    (hf : StrictDifferentiableAt 𝕜 f x) : DifferentiableAt 𝕜 f x :=
  let ⟨_, hf'⟩ := hf; hf'.differentiableAt
end StrictDiffDef

/-- On normed spaces, `StrictDifferentiableAt 𝕜 f x` implies `HasStrictFDerivAt f (fderiv 𝕜 f x) x`.
-/
theorem StrictDifferentiableAt.hasStrictFDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (hf : StrictDifferentiableAt 𝕜 f x) : HasStrictFDerivAt f (fderiv 𝕜 f x) x := by
  rcases hf with ⟨f', hf'⟩; rwa [hf'.hasFDerivAt.fderiv]

/-- Any strictly differentiable map between normed spaces is locally Lipschitz around $x$. -/
theorem StrictDifferentiableAt.exists_lipschitzOnWith {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E}
    (hf : StrictDifferentiableAt 𝕜 f x) :
    ∃ (K : ℝ≥0) (s : Set E), s ∈ 𝓝 x ∧ LipschitzOnWith K f s :=
  hf.hasStrictFDerivAt.exists_lipschitzOnWith

section SmoothKKT
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {p : ℕ}

/-- **Necessary optimality conditions for bilevel programs with strictly differentiable lower-level
data (explicit derivative form)**. -/
theorem bilevel_necessary_optimality_hasStrictFDerivAt
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {φ : X × Y → ℝ} {φ' : StrongDual ℝ (X × Y)}
    {g : Fin p → X × Y → ℝ} {g' : Fin p → StrongDual ℝ (X × Y)}
    {ψ : X × Y → ℝ} {ψ' : StrongDual ℝ (X × Y)} {xBar : X} {yBar : Y} {κ : ℝ}
    (hcalm : IsPartiallyCalmAtWith (fun z ↦ (φ z : EReal)) g ψ xBar yBar κ)
    (hA : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff
      (VariationalAnalysis.epigraphSet (fun z ↦ (φ z : EReal)))
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), φ (xBar, yBar)))
    (hg_strict : ∀ i : Fin p, HasStrictFDerivAt (g i) (g' i) (xBar, yBar))
    (hφ_strict : HasStrictFDerivAt φ φ' (xBar, yBar)) (hψ_diff : HasFDerivAt ψ ψ' (xBar, yBar))
    (hmfcq : SatisfiesMFCQ g g' (xBar, yBar))
    (hμ_ne : (VariationalAnalysis.frechetSubdiff
      (marginalFun (fun z ↦ (φ z : EReal)) (inequalityConstraintMap g)) xBar).Nonempty) :
    ∃ lam β : Fin p → ℝ,
      ψ'.comp (.inl ℝ X Y) + ∑ i, (κ * (lam i - β i)) • (g' i).comp (.inl ℝ X Y) = 0 ∧
      ψ'.comp (.inr ℝ X Y) + ∑ i, (κ * (lam i - β i)) • (g' i).comp (.inr ℝ X Y) = 0 ∧
      κ⁻¹ • ψ'.comp (.inr ℝ X Y) + φ'.comp (.inr ℝ X Y) +
        ∑ i, lam i • (g' i).comp (.inr ℝ X Y) = 0 ∧
      φ'.comp (.inr ℝ X Y) + ∑ i, β i • (g' i).comp (.inr ℝ X Y) = 0 ∧
      ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (xBar, yBar) = 0 ∧ β i * g i (xBar, yBar) = 0 := by
  obtain ⟨uStar, huStar⟩ := hμ_ne
  have hκ : 0 < κ := (isPartiallyCalmAtWith_iff.1 hcalm).2.2.1
  obtain ⟨Kφ, sφ, hsφ, hLipφ⟩ := hφ_strict.exists_lipschitzOnWith
  have hφ_lsc : ∀ᶠ z in 𝓝 (xBar, yBar), LowerSemicontinuousAt (fun w ↦ (φ w : EReal)) z := by
    filter_upwards [interior_mem_nhds.2 hsφ] with z hz a ha
    cases a using EReal.rec with
    | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact False.elim (not_top_lt ha)
    | coe a₀ =>
      have hcont_z : ContinuousAt φ z := hLipφ.continuousOn.continuousAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
      exact (hcont_z.lowerSemicontinuousAt a₀ (EReal.coe_lt_coe_iff.1 ha)).mono
        fun _ hw ↦ EReal.coe_lt_coe_iff.2 hw
  have hbcq : SatisfiesBCQ g (xBar, yBar) :=
    (satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt (fun i _ ↦ hg_strict i)).2 hmfcq
  have hA' : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff
      (VariationalAnalysis.epigraphSet (fun z ↦ (φ z : EReal)))
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), ((fun z ↦ (φ z : EReal)) (xBar, yBar)).toReal) := by
    simpa only [EReal.toReal_coe] using hA
  obtain ⟨lam, β, ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, heq₁, heq₂, hcomp⟩ :=
    bilevel_necessary_optimality_asplund hX hY (fun _ ↦ EReal.coe_ne_bot _) hcalm hφ_lsc
      (fun i ↦ (hg_strict i).exists_lipschitzOnWith) hψ_diff hbcq hA' huStar
  have hφ_sing : VariationalAnalysis.mordukhovichSubdiff (fun z ↦ (φ z : EReal)) (xBar, yBar) =
      {φ'} := by
    rw [← VariationalAnalysis.mordukhovichSubdiffReal_def]
    exact mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt hφ_strict
  rcases Set.mem_singleton_iff.1 (hφ_sing ▸ hζ₁) with rfl
  rcases Set.mem_singleton_iff.1 (hφ_sing ▸ hζ₂) with rfl
  have hξ₁_eq : ∀ i : Fin p, ξ₁ i = g' i := fun i ↦ Set.mem_singleton_iff.1 <|
    (mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt (hg_strict i)) ▸ hξ₁ i
  have hξ₂_eq : ∀ i : Fin p, ξ₂ i = g' i := fun i ↦ Set.mem_singleton_iff.1 <|
    (mordukhovichSubdiffReal_eq_singleton_of_hasStrictFDerivAt (hg_strict i)) ▸ hξ₂ i
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hξ₁_eq i]] at heq₁
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hξ₂_eq i]] at heq₂
  have hfull_zero : ψ' + ∑ i : Fin p, (κ * (lam i - β i)) • g' i = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := DFunLike.congr_fun heq₁ v; have h2 := DFunLike.congr_fun heq₂ v
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at h1 h2 ⊢
    have hmul := congrArg (fun r : ℝ ↦ κ * r)
      (show κ⁻¹ * ψ' v + (∑ i, lam i * g' i v - ∑ i, β i * g' i v) = 0 by linarith)
    rw [mul_zero, mul_add, mul_inv_cancel_left₀ hκ.ne', ← Finset.sum_sub_distrib,
      Finset.mul_sum] at hmul
    have hsum_eq : ∑ i : Fin p, κ * (lam i - β i) * g' i v =
        ∑ i : Fin p, κ * (lam i * g' i v - β i * g' i v) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  refine ⟨lam, β, ?_, ?_, ?_, ?_, hcomp⟩
  · ext x; simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] using
      DFunLike.congr_fun hfull_zero (x, 0)
  · ext y; simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, zero_apply] using
      DFunLike.congr_fun hfull_zero (0, y)
  · ext y; simpa only [prodDual_apply, map_zero, zero_add, zero_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul] using (DFunLike.congr_fun heq₂ (0, y)).symm
  · ext y; simpa only [prodDual_apply, map_zero, zero_add, zero_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul] using (DFunLike.congr_fun heq₁ (0, y)).symm

/-- **Necessary optimality conditions for bilevel programs with differentiable data**:
under `StrictDifferentiableAt` of $g_i$ and $\varphi$ at $(\bar{x}, \bar{y})$, Fréchet
differentiability of $\psi$ at $(\bar{x}, \bar{y})$, partial calmness with modulus $\kappa > 0$,
`SatisfiesMFCQ`, the metric qualification condition, and $\widehat{\partial} \mu(\bar{x}) \ne
\emptyset$, there exist multipliers $\lambda, \beta \ge 0$ satisfying all four partial-derivative
KKT equations and complementary slackness. -/
theorem bilevel_necessary_optimality_smooth
    (hX : VariationalAnalysis.IsAsplundSpace X) (hY : VariationalAnalysis.IsAsplundSpace Y)
    {φ : X × Y → ℝ} {g : Fin p → X × Y → ℝ} {ψ : X × Y → ℝ} {xBar : X} {yBar : Y} {κ : ℝ}
    (hcalm : IsPartiallyCalmAtWith (fun z ↦ (φ z : EReal)) g ψ xBar yBar κ)
    (hA : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff
      (VariationalAnalysis.epigraphSet (fun z ↦ (φ z : EReal)))
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((xBar, yBar), φ (xBar, yBar)))
    (hg_strict : ∀ i : Fin p, StrictDifferentiableAt ℝ (g i) (xBar, yBar))
    (hφ_strict : StrictDifferentiableAt ℝ φ (xBar, yBar))
    (hψ_diff : DifferentiableAt ℝ ψ (xBar, yBar))
    (hmfcq : SatisfiesMFCQ g (fun i ↦ fderiv ℝ (g i) (xBar, yBar)) (xBar, yBar))
    (hμ_ne : (VariationalAnalysis.frechetSubdiff
      (marginalFun (fun z ↦ (φ z : EReal)) (inequalityConstraintMap g)) xBar).Nonempty) :
    ∃ lam β : Fin p → ℝ,
      (fderiv ℝ ψ (xBar, yBar)).comp (.inl ℝ X Y) +
        ∑ i, (κ * (lam i - β i)) • (fderiv ℝ (g i) (xBar, yBar)).comp (.inl ℝ X Y) = 0 ∧
      (fderiv ℝ ψ (xBar, yBar)).comp (.inr ℝ X Y) +
        ∑ i, (κ * (lam i - β i)) • (fderiv ℝ (g i) (xBar, yBar)).comp (.inr ℝ X Y) = 0 ∧
      κ⁻¹ • (fderiv ℝ ψ (xBar, yBar)).comp (.inr ℝ X Y) +
        (fderiv ℝ φ (xBar, yBar)).comp (.inr ℝ X Y) +
        ∑ i, lam i • (fderiv ℝ (g i) (xBar, yBar)).comp (.inr ℝ X Y) = 0 ∧
      (fderiv ℝ φ (xBar, yBar)).comp (.inr ℝ X Y) +
        ∑ i, β i • (fderiv ℝ (g i) (xBar, yBar)).comp (.inr ℝ X Y) = 0 ∧
      ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (xBar, yBar) = 0 ∧ β i * g i (xBar, yBar) = 0 :=
  bilevel_necessary_optimality_hasStrictFDerivAt hX hY hcalm hA
    (fun i ↦ (hg_strict i).hasStrictFDerivAt) hφ_strict.hasStrictFDerivAt hψ_diff.hasFDerivAt
    hmfcq hμ_ne

end SmoothKKT
end SmoothBilevelOptimality

/-! ### Section 7: Infinite-Dimensional Intended-Domain Witnesses on `ℓ²(ℕ) × ℝ` -/

section InfiniteDimWitnesses

private abbrev l2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2
private abbrev l2Epi : Type := (l2Seq × ℝ) × ℝ

/-- The real sequence Hilbert space $\ell^2(\mathbb{N}) = \mathrm{lp}\, (\lambda \_ : \mathbb{N},\,
\mathbb{R})\, 2$ is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have : ProperSpace l2Seq := FiniteDimensional.proper ℝ l2Seq
  let e : ℕ → l2Seq := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_mem : ∀ n : ℕ, e n ∈ Metric.closedBall (0 : l2Seq) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [e]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, abs_one]
  obtain ⟨x, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : l2Seq) 1).tendsto_subseq he_mem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_lim (1 / 2) (by norm_num)
  have hd1 : dist (e (φ N)) x < 1 / 2 := hN N le_rfl
  have hd2 : dist (e (φ (N + 1))) x < 1 / 2 := hN (N + 1) (Nat.le_succ N)
  have hlt1 : dist (e (φ N)) (e (φ (N + 1))) < 1 := by
    linarith [dist_triangle_right (e (φ N)) (e (φ (N + 1))) x]
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (e (φ N) - e (φ (N + 1))) (φ N)
  have hval : ‖(e (φ N) - e (φ (N + 1))) (φ N)‖ = 1 := by
    change ‖(e (φ N)) (φ N) - (e (φ (N + 1))) (φ N)‖ = 1
    simp [e, lp.single_apply, hne]
  rw [hval, ← dist_eq_norm] at hcoord; linarith

private lemma not_differentiableAt_abs_zero_aux : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro hd
  let L := fderiv ℝ (abs : ℝ → ℝ) 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hd.hasFDerivAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
  have hp := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hδ)
  have hn := hball (y := -t)
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]; exact half_lt_self hδ)
  simp only [abs_zero, sub_zero, Real.norm_eq_abs, abs_of_pos ht, abs_neg] at hp hn
  have hLp : L t = t * L 1 := by simpa using L.map_smul t (1 : ℝ)
  rw [show L (-t) = -(t * L 1) by rw [map_neg, hLp]] at hn; rw [hLp] at hp
  linarith [(le_abs_self _).trans hp, (le_abs_self _).trans hn]

private lemma opNorm_le_one_of_mem_mordukhovichSubdiffReal_lipschitzOne
    {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → ℝ} {zBar : Z}
    (hf : LipschitzWith 1 f) {ζ : StrongDual ℝ Z}
    (hζ : ζ ∈ VariationalAnalysis.mordukhovichSubdiffReal f zBar) : ‖ζ‖ ≤ 1 := by
  rcases VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.1 hζ with
    ⟨u, ε, η, _, hε, _, _, hmem, hweak⟩
  have h_le : ∀ v : Z, ζ v ≤ 1 * ‖v‖ := fun v ↦ by
    rw [one_mul]
    by_cases hv : ‖v‖ = 0
    · rw [show ζ v = 0 from norm_le_zero_iff.1 (by simpa [hv] using ζ.le_opNorm v), hv]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      have hη_le : ∀ n : ℕ, η n v ≤ (1 + ε n) * ‖v‖ := fun n ↦
        le_of_forall_pos_le_add fun τ hτ ↦ by
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 <|
            (VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff.1 (hmem n)).2
              (τ / ‖v‖) (div_pos hτ hv_pos)
          let t : ℝ := δ / (2 * ‖v‖); have ht : 0 < t := div_pos hδ (by positivity)
          let y : Z := u n + t • v; have hy_sub : y - u n = t • v := by simp [y]
          have hy_nrm : ‖y - u n‖ = t * ‖v‖ := by
            rw [hy_sub, norm_smul, Real.norm_of_nonneg ht.le]
          have htest := hball (y := y) <| by
            rw [dist_eq_norm, hy_nrm, show t * ‖v‖ = δ / 2 by dsimp [t]; field_simp [hv_pos.ne']]
            exact half_lt_self hδ
          have hflip : f y - f (u n) ≤ t * ‖v‖ := by
            have h1 := hf.dist_le_mul y (u n)
            rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hy_nrm] at h1
            exact (le_abs_self _).trans h1
          rw [hy_nrm, hy_sub, map_smul, smul_eq_mul] at htest
          refine (mul_le_mul_iff_right₀ ht).1 ?_
          have hc : (ε n + τ / ‖v‖) * (t * ‖v‖) = t * (ε n * ‖v‖ + τ) := by
            field_simp [hv_pos.ne']
          linarith
      exact le_of_tendsto_of_tendsto
        (((WeakDual.eval_continuous v).tendsto (WeakDual.toStrongDual.symm ζ)).comp hweak)
        (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hε).mul_const ‖v‖)
        (Eventually.of_forall hη_le)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by have h := h_le (-v); rw [map_neg, norm_neg] at h; linarith, h_le v⟩

private lemma hasFDerivAt_l2_quad_add_snd :
    HasFDerivAt (fun z : l2Seq × ℝ ↦ (1 / 2 : ℝ) * ‖z.1‖ ^ 2 + z.2) (.snd ℝ l2Seq ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : l2Seq × ℝ) (mul_pos two_pos hε)] with z hz
  have hz_nrm : ‖z‖ < 2 * ε := by simpa [dist_zero_right] using Metric.mem_ball.1 hz
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  rw [show (1 / 2 : ℝ) * ‖z.1‖ ^ 2 + z.2 -
      ((1 / 2 : ℝ) * ‖(0 : l2Seq × ℝ).1‖ ^ 2 + (0 : l2Seq × ℝ).2) -
      (ContinuousLinearMap.snd ℝ l2Seq ℝ) (z - 0) = (1 / 2 : ℝ) * ‖z.1‖ ^ 2 by simp,
    sub_zero, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖z.1‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖z‖ * ‖z‖) := by rw [sq]; gcongr
    _ ≤ (1 / 2 : ℝ) * ((2 * ε) * ‖z‖) := by gcongr
    _ = ε * ‖z‖ := by ring

private lemma abs_apply_le_norm_of_opNorm_le_one {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {ζ : StrongDual ℝ Z} (hζ : ‖ζ‖ ≤ 1) (v : Z) : |ζ v| ≤ ‖v‖ :=
  ((Real.norm_eq_abs _).symm.le.trans (ζ.le_opNorm v)).trans
    (mul_le_of_le_one_left (norm_nonneg v) hζ)

private lemma bilevel_l2_model_props (θ : l2Seq → ℝ) (hθ0 : θ 0 = 0) (hθ_nn : ∀ x, 0 ≤ θ x)
    (hθ_conv : ConvexOn ℝ Set.univ θ) (hθ_cont : Continuous θ) :
    let φ : l2Seq × ℝ → EReal := fun z ↦ ((θ z.1 + z.2 : ℝ) : EReal)
    let g : Fin 1 → l2Seq × ℝ → ℝ := fun _ z ↦ -z.2
    let ψ : l2Seq × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.1‖ ^ 2 + z.2
    IsPartiallyCalmAtWith φ g ψ 0 0 1 ∧
    ((0 : StrongDual ℝ l2Seq) ∈
      VariationalAnalysis.frechetSubdiff (marginalFun φ (inequalityConstraintMap g)) 0) ∧
    SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ)) ((0, 0), 0) := by
  intro φ g ψ
  have hμ_eq : marginalFun φ (inequalityConstraintMap g) = fun x ↦ (θ x : EReal) := by
    ext x; refine le_antisymm ?_ (le_marginalFun_iff.2 fun y hy ↦ ?_)
    · exact (marginalFun_le_of_mem (y := (0 : ℝ))
        (mem_inequalityConstraintMap_iff.2 fun _ ↦ by simp [g])).trans_eq (by simp [φ])
    · have h := (mem_inequalityConstraintMap_iff.1 hy) 0; dsimp [g] at h
      exact EReal.coe_le_coe_iff.2 (by dsimp [φ]; linarith)
  have hfeas_set : bilevelFeasibleSet φ g = {z | z.2 = 0} := by
    ext ⟨x, y⟩; rw [mem_bilevelFeasibleSet_iff, hμ_eq]
    simp only [Fin.forall_fin_one, g, φ, EReal.coe_le_coe_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun hy ↦ ⟨by linarith, by linarith⟩⟩
  have hcalm : IsPartiallyCalmAtWith φ g ψ 0 0 1 := by
    rw [isPartiallyCalmAtWith_iff]
    refine ⟨by rw [hfeas_set]; rfl, ?_, zero_lt_one, Set.univ, Filter.univ_mem,
      fun ⟨⟨x, y⟩, ν⟩ _ hg_q heq ↦ ?_⟩
    · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun ⟨x, y⟩ hxy ↦ ?_
      have hy0 : y = 0 := by simpa [hfeas_set] using hxy
      subst hy0; dsimp [ψ]; simp
    · have hy0 : 0 ≤ y := by have h := hg_q 0; dsimp [g] at h; linarith
      rw [hμ_eq] at heq; dsimp only [φ] at heq
      rw [VariationalAnalysis.erealDomSub_coe_coe, ← EReal.coe_add, EReal.coe_eq_zero] at heq
      rw [show ν = -y by linarith, abs_neg, abs_of_nonneg hy0]; dsimp [ψ]; simp
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 by positivity]
  have h0_sub : (0 : StrongDual ℝ l2Seq) ∈
      VariationalAnalysis.frechetSubdiff (marginalFun φ (inequalityConstraintMap g)) 0 := by
    rw [hμ_eq, VariationalAnalysis.mem_frechetSubdiff_coe_iff]
    refine fun ε hε ↦ Filter.Eventually.of_forall fun x ↦ ?_
    rw [hθ0, zero_add, zero_apply, zero_sub]
    linarith [hθ_nn x, mul_nonneg hε.le (norm_nonneg (x - 0))]
  let C : Set l2Epi := VariationalAnalysis.epigraphSet φ
  let D : Set l2Epi := SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ)
  have h0C : (0 : l2Epi) ∈ C := by
    rw [VariationalAnalysis.mem_epigraphSet_iff]
    change ((θ 0 + 0 : ℝ) : EReal) ≤ (0 : EReal); simp [hθ0]
  have h0D : (0 : l2Epi) ∈ D := ⟨by simp [g], trivial⟩
  have hC_eq : C = {q : l2Epi | θ q.1.1 + q.1.2 ≤ q.2} := by
    ext q; change ((θ q.1.1 + q.1.2 : ℝ) : EReal) ≤ (q.2 : EReal) ↔ _; exact EReal.coe_le_coe_iff
  have hD_eq : D = {q : l2Epi | 0 ≤ q.1.2} := by
    ext q; change (∀ _ : Fin 1, -q.1.2 ≤ 0) ∧ q.2 ∈ Set.univ ↔ 0 ≤ q.1.2; simp
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]; intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    have hconv_x := hθ_conv.2 (mem_univ q₁.1.1) (mem_univ q₂.1.1) ha hb hab
    simp only [smul_eq_mul] at hconv_x
    change θ (a • q₁.1.1 + b • q₂.1.1) + (a * q₁.1.2 + b * q₂.1.2) ≤ a * q₁.2 + b * q₂.2
    linarith [mul_le_mul_of_nonneg_left hq₁ ha, mul_le_mul_of_nonneg_left hq₂ hb]
  have hD_conv : Convex ℝ D := by
    rw [hD_eq]; intro q₁ (hq₁ : 0 ≤ q₁.1.2) q₂ (hq₂ : 0 ≤ q₂.1.2) a b ha hb _
    change 0 ≤ a * q₁.1.2 + b * q₂.1.2; positivity
  have hCD_cl : IsClosed (C ∩ D) := by
    rw [hC_eq, hD_eq]
    exact (isClosed_le ((hθ_cont.comp (continuous_fst.comp continuous_fst)).add
        (continuous_snd.comp continuous_fst)) continuous_snd).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_fst))
  refine ⟨hcalm, h0_sub, satisfiesMQC2_iff.2 ⟨⟨h0C, h0D⟩, 2, by norm_num, fun ζ hζ ↦ ?_⟩⟩
  have hζ_real : ζ ∈ VariationalAnalysis.mordukhovichSubdiffReal
      (fun q : l2Epi ↦ Metric.infDist q (C ∩ D)) (0 : l2Epi) := by
    rwa [VariationalAnalysis.mordukhovichSubdiffReal_def]
  have hζ_norm1 : ‖ζ‖ ≤ 1 := opNorm_le_one_of_mem_mordukhovichSubdiffReal_lipschitzOne
    (Metric.lipschitz_infDist_pt (C ∩ D)) hζ_real
  have hζ_cone : ζ ∈ VariationalAnalysis.frechetNormalCone (C ∩ D) (0 : l2Epi) := by
    rw [← VariationalAnalysis.mordukhovichNormalCone_eq_frechetNormalCone_of_convex
      (hC_conv.inter hD_conv) ⟨h0C, h0D⟩]
    exact mordukhovichSubdiffReal_infDist_subset_mordukhovichNormalCone (S := C ∩ D) ⟨h0C, h0D⟩
      ⟨1, zero_lt_one, hCD_cl.inter Metric.isClosed_closedBall⟩ hζ_real
  have hζ_ineq := (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
    (hC_conv.inter hD_conv) ⟨h0C, h0D⟩).1 hζ_cone
  let pY : l2Epi →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ l2Seq ℝ).comp (ContinuousLinearMap.fst ℝ (l2Seq × ℝ) ℝ)
  have hpY_nrm : ‖pY‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul]; exact (norm_snd_le q.1).trans (norm_fst_le q)
  let d : ℝ := ζ ((0, 1), 1)
  have hd_nonpos : d ≤ 0 := by
    have h := hζ_ineq ((0, 1), 1) ⟨by rw [hC_eq]; simp [hθ0], by rw [hD_eq]; simp⟩
    rwa [sub_zero] at h
  have hd_abs : |d| ≤ 1 := by
    simpa [show ‖(((0 : l2Seq), (1 : ℝ)), (1 : ℝ))‖ = 1 by
      change max (max ‖(0 : l2Seq)‖ ‖(1 : ℝ)‖) ‖(1 : ℝ)‖ = 1; simp] using
      abs_apply_le_norm_of_opNorm_le_one hζ_norm1 ((0, 1), 1)
  let ζD : StrongDual ℝ l2Epi := d • pY; let ζC : StrongDual ℝ l2Epi := ζ - ζD
  have hζD_nrm1 : ‖ζD‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg pY]
  have hζD_cone : (2 : ℝ)⁻¹ • ζD ∈ VariationalAnalysis.frechetNormalCone D 0 := by
    refine VariationalAnalysis.smul_mem_frechetNormalCone (by norm_num) ?_
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hD_conv h0D]
    intro q hq; rw [sub_zero]; rw [hD_eq] at hq
    change d * q.1.2 ≤ 0; exact mul_nonpos_of_nonpos_of_nonneg hd_nonpos hq
  have hζC_cone : (2 : ℝ)⁻¹ • ζC ∈ VariationalAnalysis.frechetNormalCone C 0 := by
    refine VariationalAnalysis.smul_mem_frechetNormalCone (by norm_num) ?_
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hC_conv h0C]
    intro ⟨⟨x, y⟩, r⟩ hq; rw [sub_zero]; rw [hC_eq] at hq
    have hx0 : ζ ((x, 0), θ x) ≤ 0 := by
      simpa using hζ_ineq ((x, 0), θ x) ⟨by rw [hC_eq]; simp, by rw [hD_eq]; simp⟩
    have hr0 : ζ ((0, 0), 1) ≤ 0 := by
      simpa using hζ_ineq ((0, 0), 1) ⟨by rw [hC_eq]; simp [hθ0], by rw [hD_eq]; simp⟩
    have hsplit_q : (((x, y), r) : l2Epi) = ((x, 0), θ x) +
        (r - θ x - y) • (((0 : l2Seq), (0 : ℝ)), (1 : ℝ)) +
        y • (((0 : l2Seq), (1 : ℝ)), (1 : ℝ)) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp; ring
    change ζ ((x, y), r) - d * y ≤ 0
    conv_lhs => rw [hsplit_q, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hq' : θ x + y ≤ r := hq
    have hm := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ r - θ x - y) hr0
    dsimp [d]; linarith
  have hmem_C : (2 : ℝ)⁻¹ • ζC ∈
      VariationalAnalysis.mordukhovichSubdiff (fun q : l2Epi ↦ (Metric.infDist q C : EReal)) 0 := by
    refine VariationalAnalysis.frechetSubdiff_subset_mordukhovichSubdiff _ _ ?_
    rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone h0C]
    refine ⟨?_, hζC_cone⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_sub_le ζ ζD]
  have hmem_D : (2 : ℝ)⁻¹ • ζD ∈
      VariationalAnalysis.mordukhovichSubdiff (fun q : l2Epi ↦ (Metric.infDist q D : EReal)) 0 := by
    refine VariationalAnalysis.frechetSubdiff_subset_mordukhovichSubdiff _ _ ?_
    rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone h0D]
    refine ⟨?_, hζD_cone⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  exact ⟨ζC, ⟨(2 : ℝ)⁻¹ • ζC, hmem_C, by simp⟩, ζD, ⟨(2 : ℝ)⁻¹ • ζD, hmem_D, by simp⟩,
    sub_add_cancel ζ ζD⟩

/-- **Infinite-dimensional nonsmooth bilevel witness**: on $X = \ell^2(\mathbb{N})$ and $Y =
\mathbb{R}$ with $\varphi(x, y) = \|x\| + y$, $g_0(x, y) = -y$, and $\psi(x, y) =
\frac{1}{2}\|x\|^2 + y$ at $(0, 0)$, $\varphi$ is nonsmooth at $(0, 0)$ and all hypotheses and
conclusions of `bilevel_necessary_optimality_asplund` hold jointly. -/
theorem bilevel_asplund_infiniteDim_nonsmooth_witness :
    let X : Type := lp (fun _ : ℕ ↦ ℝ) 2; let φReal : X × ℝ → ℝ := fun z ↦ ‖z.1‖ + z.2
    let φ : X × ℝ → EReal := fun z ↦ (φReal z : EReal); let g : Fin 1 → X × ℝ → ℝ := fun _ z ↦ -z.2
    let ψ : X × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.1‖ ^ 2 + z.2
    ¬ FiniteDimensional ℝ X ∧ VariationalAnalysis.IsAsplundSpace X ∧
    VariationalAnalysis.IsAsplundSpace ℝ ∧ ¬ DifferentiableAt ℝ φReal (0, 0) ∧
    IsPartiallyCalmAtWith φ g ψ 0 0 1 ∧ LowerSemicontinuous φ ∧ SatisfiesBCQ g (0, 0) ∧
    ((0 : StrongDual ℝ X) ∈
      VariationalAnalysis.frechetSubdiff (marginalFun φ (inequalityConstraintMap g)) 0) ∧
    SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((0, 0), (φ (0, 0)).toReal) ∧
    ∃ (lam β : Fin 1 → ℝ) (ζ₁ ζ₂ : StrongDual ℝ (X × ℝ)) (ξ₁ ξ₂ : Fin 1 → StrongDual ℝ (X × ℝ)),
      ζ₁ ∈ VariationalAnalysis.mordukhovichSubdiff φ (0, 0) ∧
      ζ₂ ∈ VariationalAnalysis.mordukhovichSubdiff φ (0, 0) ∧
      (∀ i, ξ₁ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (0, 0)) ∧
      (∀ i, ξ₂ i ∈ VariationalAnalysis.mordukhovichSubdiffReal (g i) (0, 0)) ∧
      prodDual (0 : StrongDual ℝ X) 0 = ζ₁ + ∑ i, β i • ξ₁ i ∧
      prodDual (0 : StrongDual ℝ X) 0 =
        (1 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ X ℝ + ζ₂ + ∑ i, lam i • ξ₂ i ∧
      ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (0, 0) = 0 ∧ β i * g i (0, 0) = 0 := by
  intro X φReal φ g ψ
  have hX : VariationalAnalysis.IsAsplundSpace X := VariationalAnalysis.isAsplundSpace_of_hilbert
  have hY : VariationalAnalysis.IsAsplundSpace ℝ := VariationalAnalysis.isAsplundSpace_real
  obtain ⟨hcalm, h0_sub, hMQC2_0⟩ := bilevel_l2_model_props (fun x : X ↦ ‖x‖) norm_zero
    norm_nonneg convexOn_univ_norm continuous_norm
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp ((continuous_fst.norm).add continuous_snd)).lowerSemicontinuous
  have hg_strict : ∀ i : Fin 1, HasStrictFDerivAt (g i) (-ContinuousLinearMap.snd ℝ X ℝ) (0, 0) :=
    fun _ ↦ (-ContinuousLinearMap.snd ℝ X ℝ).hasStrictFDerivAt
  have hbcq : SatisfiesBCQ g (0, 0) :=
    (satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt (fun i _ ↦ hg_strict i)).2
      ⟨(0, 1), fun _ _ ↦ by simp⟩
  have hMQC2 : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff
      (VariationalAnalysis.epigraphSet φ)
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((0, 0), (φ (0, 0)).toReal) := by
    rw [show (φ (0, 0)).toReal = 0 by simp [φ, φReal]]; exact hMQC2_0
  have hnot_diff : ¬ DifferentiableAt ℝ φReal (0, 0) := fun hdiff ↦ by
    let e₀ : X := lp.single 2 0 (1 : ℝ)
    have he₀_nrm : ‖e₀‖ = 1 := by
      dsimp [e₀]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs, abs_one]
    let emb : ℝ →L[ℝ] X × ℝ :=
      (ContinuousLinearMap.inl ℝ X ℝ).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀)
    have hcomp_diff := ((show emb 0 = (0, 0) by simp [emb]) ▸ hdiff).comp 0 emb.differentiableAt
    rw [show φReal ∘ emb = abs by ext t; simp [Function.comp_apply, emb, φReal, norm_smul, he₀_nrm]]
      at hcomp_diff
    exact not_differentiableAt_abs_zero_aux hcomp_diff
  exact ⟨not_finiteDimensional_l2, hX, hY, hnot_diff, hcalm, hφ_lsc, hbcq, h0_sub, hMQC2,
    bilevel_necessary_optimality_asplund hX hY (fun _ ↦ EReal.coe_ne_bot _) hcalm
      (Eventually.of_forall fun z ↦ hφ_lsc.lowerSemicontinuousAt z)
      (fun i ↦ (hg_strict i).exists_lipschitzOnWith) hasFDerivAt_l2_quad_add_snd hbcq hMQC2 h0_sub⟩

/-- **Infinite-dimensional smooth bilevel witness**: on $X = \ell^2(\mathbb{N})$ and $Y =
\mathbb{R}$ with $\varphi(x, y) = y$, $g_0(x, y) = -y$, and $\psi(x, y) = \frac{1}{2}\|x\|^2 + y$
at $(0, 0)$, all hypotheses and KKT conclusions of `bilevel_necessary_optimality_smooth` hold. -/
theorem bilevel_asplund_infiniteDim_smooth_witness :
    let X : Type := lp (fun _ : ℕ ↦ ℝ) 2; let φ : X × ℝ → ℝ := fun z ↦ z.2
    let g : Fin 1 → X × ℝ → ℝ := fun _ z ↦ -z.2
    let ψ : X × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.1‖ ^ 2 + z.2
    ¬ FiniteDimensional ℝ X ∧ VariationalAnalysis.IsAsplundSpace X ∧
    VariationalAnalysis.IsAsplundSpace ℝ ∧
    IsPartiallyCalmAtWith (fun z ↦ (φ z : EReal)) g ψ 0 0 1 ∧
    SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff
      (VariationalAnalysis.epigraphSet (fun z ↦ (φ z : EReal)))
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ)) ((0, 0), φ (0, 0)) ∧
    (∀ i, StrictDifferentiableAt ℝ (g i) (0, 0)) ∧ StrictDifferentiableAt ℝ φ (0, 0) ∧
    DifferentiableAt ℝ ψ (0, 0) ∧ SatisfiesMFCQ g (fun i ↦ fderiv ℝ (g i) (0, 0)) (0, 0) ∧
    (VariationalAnalysis.frechetSubdiff
      (marginalFun (fun z ↦ (φ z : EReal)) (inequalityConstraintMap g)) 0).Nonempty ∧
    ∃ lam β : Fin 1 → ℝ,
      (fderiv ℝ ψ (0, 0)).comp (.inl ℝ X ℝ) +
        ∑ i, ((1 : ℝ) * (lam i - β i)) • (fderiv ℝ (g i) (0, 0)).comp (.inl ℝ X ℝ) = 0 ∧
      (fderiv ℝ ψ (0, 0)).comp (.inr ℝ X ℝ) +
        ∑ i, ((1 : ℝ) * (lam i - β i)) • (fderiv ℝ (g i) (0, 0)).comp (.inr ℝ X ℝ) = 0 ∧
      (1 : ℝ)⁻¹ • (fderiv ℝ ψ (0, 0)).comp (.inr ℝ X ℝ) + (fderiv ℝ φ (0, 0)).comp (.inr ℝ X ℝ) +
        ∑ i, lam i • (fderiv ℝ (g i) (0, 0)).comp (.inr ℝ X ℝ) = 0 ∧
      (fderiv ℝ φ (0, 0)).comp (.inr ℝ X ℝ) +
        ∑ i, β i • (fderiv ℝ (g i) (0, 0)).comp (.inr ℝ X ℝ) = 0 ∧
      ∀ i, 0 ≤ lam i ∧ 0 ≤ β i ∧ lam i * g i (0, 0) = 0 ∧ β i * g i (0, 0) = 0 := by
  intro X φ g ψ
  have hX : VariationalAnalysis.IsAsplundSpace X := VariationalAnalysis.isAsplundSpace_of_hilbert
  have hY : VariationalAnalysis.IsAsplundSpace ℝ := VariationalAnalysis.isAsplundSpace_real
  obtain ⟨hcalm0, h0_sub0, hMQC2_0⟩ := bilevel_l2_model_props (fun _ : X ↦ (0 : ℝ)) rfl
    (fun _ ↦ le_rfl) (convexOn_const 0 convex_univ) continuous_const
  have hφ_eq : (fun z : X × ℝ ↦ (((0 : ℝ) + z.2 : ℝ) : EReal)) = fun z ↦ (φ z : EReal) := by
    ext z; simp [φ]
  have hcalm : IsPartiallyCalmAtWith (fun z ↦ (φ z : EReal)) g ψ 0 0 1 := hφ_eq ▸ hcalm0
  have hMQC2 : SatisfiesMQC2 VariationalAnalysis.mordukhovichSubdiff
      (VariationalAnalysis.epigraphSet (fun z ↦ (φ z : EReal)))
      (SetValuedMap.graph (inequalityConstraintMap g) ×ˢ (Set.univ : Set ℝ))
      ((0, 0), φ (0, 0)) := hφ_eq ▸ hMQC2_0
  have hμ_ne : (VariationalAnalysis.frechetSubdiff
      (marginalFun (fun z ↦ (φ z : EReal)) (inequalityConstraintMap g)) 0).Nonempty :=
    ⟨0, hφ_eq ▸ h0_sub0⟩
  have hg_has : ∀ i : Fin 1, HasStrictFDerivAt (g i) (-ContinuousLinearMap.snd ℝ X ℝ) (0, 0) :=
    fun _ ↦ (-ContinuousLinearMap.snd ℝ X ℝ).hasStrictFDerivAt
  have hg_strict : ∀ i : Fin 1, StrictDifferentiableAt ℝ (g i) (0, 0) :=
    fun i ↦ strictDifferentiableAt_of_hasStrictFDerivAt (hg_has i)
  have hφ_strict : StrictDifferentiableAt ℝ φ (0, 0) :=
    strictDifferentiableAt_of_hasStrictFDerivAt (ContinuousLinearMap.snd ℝ X ℝ).hasStrictFDerivAt
  have hψ_diff : DifferentiableAt ℝ ψ (0, 0) := hasFDerivAt_l2_quad_add_snd.differentiableAt
  have hmfcq : SatisfiesMFCQ g (fun i ↦ fderiv ℝ (g i) (0, 0)) (0, 0) :=
    ⟨(0, 1), fun i _ ↦ by dsimp only; rw [(hg_has i).hasFDerivAt.fderiv]; simp⟩
  exact ⟨not_finiteDimensional_l2, hX, hY, hcalm, hMQC2, hg_strict, hφ_strict, hψ_diff, hmfcq,
    hμ_ne, bilevel_necessary_optimality_smooth hX hY hcalm hMQC2 hg_strict hφ_strict hψ_diff
      hmfcq hμ_ne⟩
end InfiniteDimWitnesses
end Papers.arxiv_2405_20737
