module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muchen Ju, Junjie Ni, Kaixin Wang, Yihan
   Xiao, "Arborescences of Random Covering Graphs", arXiv:2412.12633,
   https://arxiv.org/abs/2412.12633. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Voltage Matrices, Shifted Permutation Moments, and Expected Determinant

Formalizes the random voltage matrix algebra and expected-determinant theorem from Section 4.2 of
Muchen Ju, Junjie Ni, Kaixin Wang, and Yihan Xiao, *Arborescences of Random Covering Graphs*
(`arXiv:2412.12633`), under standard Lean axioms:

1. **Non-base sheets, permutation indicators, and voltage matrices**: models sheet $1$ of a
   $k$-fold cover as `(0 : Fin k)` (`[NeZero k]`), non-base sheets $\{2, \ldots, k\}$ as
   `NonZeroSheet k`, matrix index pairs `VoltageIndex V k`, raw and shifted permutation indicator
   variables $X_{e,a,b}$ (`permIndicator`) and $Y_{e,a,b} = X_{e,a,b} - X_{e,a,1}$
   (`shiftedPermIndicator`), the deterministic voltage degree matrix $D$ (`voltageDegreeMatrix`)
   with $\det(D) = \prod_{w \in V} (\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k-1}$, and the
   voltage adjacency and Laplacian matrices $\mathcal{A}, \mathcal{L} = D - \mathcal{A}$
   (`voltageAdjMatrix`, `voltageLaplacianMatrix`) together with ring-homomorphism functoriality.
2. **Product moments of $X$ and $Y$**: proves the exact factorial sum and uniform-measure
   expectation of $\prod_{l=1}^t X_{\sigma, i_l, g(l)}$ (`sum_prod_permIndicator`,
   `integral_prod_permIndicator_uniformMeasure`) and the universal ring-sum and uniform-measure
   expectation formula
   $\mathbb{E}[\prod_{l=1}^t Y_{\sigma, i_l, j_l}] = (1 - t)(k - t)! / k!$
   (`sum_prod_shiftedPermIndicator`, `integral_prod_shiftedPermIndicator_uniformMeasure`,
   `integral_prod_shiftedPermIndicator_finset_bij`), including vanishing at $t = 1$ and invariance
   under permuting target sheets.
3. **Expected determinant $\mathbb{E}[\det(D - \mathcal{A})] = \det(D)$**: proves the universal
   commutative-ring sum identity
   $\sum_{\nu : E \to \mathfrak{S}_k} \det(\mathcal{L}(\nu)) = (k!)^{|E|} \det(D)$
   (`sum_det_voltageLaplacianMatrix`, `sum_det_voltageLaplacianMatrix_eq_prod`) via multilinearity
   of the determinant, single-edge factorization at $n_{e_0} = 1$, and transposition involution at
   $n_{e_0} \ge 2$, and deduces both the `uniformOn` expectation
   (`integral_det_voltageLaplacianMatrix_uniformOn`) and the general probability-space expectation
   for independent uniform edge voltages (`integral_det_voltageLaplacianMatrix_of_iIndepFun`).
4. **Two-loop $n = 1, k = 3$ examples**: formalizes `twoLoopDigraph` and `twoLoopWeight`, verifies
   all $2 \times 2$ voltage Laplacian entries on non-base sheets, proves vanishing of cross-edge
   quadratic expectations, proves that individual same-edge quadratic moments equal $-1/6 \ne 0$
   while their signed determinant contribution cancels to $0$, and evaluates the total expected
   determinant $(a + b)^2$.

## Main declarations

- `Papers.arxiv_2412_12633.NonZeroSheet`, `Papers.arxiv_2412_12633.card_nonZeroSheet`,
  `Papers.arxiv_2412_12633.VoltageIndex`, `Papers.arxiv_2412_12633.card_voltageIndex`
- `Papers.arxiv_2412_12633.permIndicator`, `Papers.arxiv_2412_12633.shiftedPermIndicator`
- `Papers.arxiv_2412_12633.voltageDegreeMatrix`,
  `Papers.arxiv_2412_12633.det_voltageDegreeMatrix`,
  `Papers.arxiv_2412_12633.voltageAdjMatrix`,
  `Papers.arxiv_2412_12633.voltageAdjMatrix_apply_eq_sum_shiftedPermIndicator`,
  `Papers.arxiv_2412_12633.voltageAdjMatrix_apply_eq_sum_outEdges`,
  `Papers.arxiv_2412_12633.voltageLaplacianMatrix`
- `Papers.arxiv_2412_12633.sum_prod_permIndicator`,
  `Papers.arxiv_2412_12633.integral_prod_permIndicator_uniformMeasure`,
  `Papers.arxiv_2412_12633.sum_prod_shiftedPermIndicator`,
  `Papers.arxiv_2412_12633.integral_prod_shiftedPermIndicator_uniformMeasure`,
  `Papers.arxiv_2412_12633.integral_prod_shiftedPermIndicator_one_eq_zero`,
  `Papers.arxiv_2412_12633.integral_prod_shiftedPermIndicator_comp_perm`,
  `Papers.arxiv_2412_12633.integral_prod_shiftedPermIndicator_finset_bij`
- `Papers.arxiv_2412_12633.sum_det_voltageLaplacianMatrix`,
  `Papers.arxiv_2412_12633.sum_det_voltageLaplacianMatrix_eq_prod`,
  `Papers.arxiv_2412_12633.integral_det_voltageLaplacianMatrix_uniformOn`,
  `Papers.arxiv_2412_12633.integral_det_voltageLaplacianMatrix_of_iIndepFun`
- `Papers.arxiv_2412_12633.twoLoopDigraph`, `Papers.arxiv_2412_12633.twoLoopWeight`,
  `Papers.arxiv_2412_12633.sheetTwo`, `Papers.arxiv_2412_12633.sheetThree`,
  `Papers.arxiv_2412_12633.integral_twoLoop_cross_edge_eq_zero`,
  `Papers.arxiv_2412_12633.integral_shiftedPermIndicator_three_diag_eq`,
  `Papers.arxiv_2412_12633.integral_shiftedPermIndicator_three_diag_ne_zero`,
  `Papers.arxiv_2412_12633.integral_shiftedPermIndicator_three_offDiag_eq`,
  `Papers.arxiv_2412_12633.integral_shiftedPermIndicator_three_offDiag_ne_zero`,
  `Papers.arxiv_2412_12633.integral_twoLoop_same_edge_sub_eq_zero`,
  `Papers.arxiv_2412_12633.integral_det_voltageLaplacianMatrix_twoLoopDigraph`,
  `Papers.arxiv_2412_12633.integral_det_voltageLaplacianMatrix_twoLoopDigraph_three`

## Source correspondence

Source file: `main.tex` (Section 4.2, lines 370–464):

- Definition 3.6 & Section 4.2 setup (lines 311–318, 371–397): `NonZeroSheet`, `VoltageIndex`,
  `permIndicator`, `shiftedPermIndicator`, `voltageDegreeMatrix`, `det_voltageDegreeMatrix`,
  `voltageAdjMatrix`, `voltageAdjMatrix_apply_eq_sum_shiftedPermIndicator`,
  `voltageAdjMatrix_apply_eq_sum_outEdges`, `voltageLaplacianMatrix`.
- Example 4.2 (lines 398–410): `twoLoopDigraph`, `twoLoopWeight`, `sheetTwo`, `sheetThree`,
  `voltageLaplacianMatrix_twoLoopDigraph_apply_two_two`,
  `voltageLaplacianMatrix_twoLoopDigraph_apply_two_three`,
  `voltageLaplacianMatrix_twoLoopDigraph_apply_three_two`,
  `voltageLaplacianMatrix_twoLoopDigraph_apply_three_three`, and raw `permIndicator` expansions.
- Proposition 4.3 (lines 420–441): `sum_prod_permIndicator`,
  `integral_prod_permIndicator_uniformMeasure`, `sum_prod_shiftedPermIndicator`,
  `integral_prod_shiftedPermIndicator_uniformMeasure`,
  `integral_prod_shiftedPermIndicator_one_eq_zero`,
  `integral_prod_shiftedPermIndicator_comp_perm`,
  `integral_prod_shiftedPermIndicator_finset_bij`,
  `integral_prod_shiftedPermIndicator_finset_bij_card_one_eq_zero`.
- Proof of Theorem 1.1 via $\mathbb{E}[\det(D - \mathcal{A})] = \det(D)$ (lines 387, 412–449):
  `sum_det_voltageLaplacianMatrix`, `sum_det_voltageLaplacianMatrix_eq_prod`,
  `integral_det_voltageLaplacianMatrix_uniformOn_eq_det`,
  `integral_det_voltageLaplacianMatrix_uniformOn`,
  `integral_det_voltageLaplacianMatrix_of_iIndepFun`.
- Example 4.4 (lines 450–463): `integral_twoLoop_cross_edge_eq_zero`,
  `integral_shiftedPermIndicator_three_diag_eq`,
  `integral_shiftedPermIndicator_three_diag_ne_zero`,
  `integral_shiftedPermIndicator_three_offDiag_eq`,
  `integral_shiftedPermIndicator_three_offDiag_ne_zero`,
  `integral_twoLoop_same_edge_sub_eq_zero`,
  `integral_twoLoop_same_edge_sub_uniformOn_eq_zero`,
  `integral_det_voltageLaplacianMatrix_twoLoopDigraph`,
  `integral_det_voltageLaplacianMatrix_twoLoopDigraph_three`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2412_12633

/-! ### 1. Non-Base Sheets, Permutation Indicators, and Voltage Matrices -/

section VoltageMatrices

/-- Non-base sheet indices $\{t \in \mathrm{Fin}\,k \mid t \ne 0\}$, modeling sheets
$\{2, \ldots, k\}$ of a $k$-fold covering graph when sheet $1$ is represented by `0 : Fin k`. -/
abbrev NonZeroSheet (k : ℕ) [NeZero k] : Type := {t : Fin k // t ≠ 0}

/-- A non-base sheet in `NonZeroSheet k` is distinct from `0 : Fin k`. -/
@[simp]
theorem NonZeroSheet.coe_ne_zero {k : ℕ} [NeZero k] (t : NonZeroSheet k) :
    (t : Fin k) ≠ 0 :=
  t.2

/-- For $k \ne 0$, there are exactly $k - 1$ non-base sheets in `NonZeroSheet k`. -/
theorem card_nonZeroSheet {k : ℕ} [NeZero k] : Fintype.card (NonZeroSheet k) = k - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase (0 : Fin k)) (by simp),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Row and column index type $V \times \mathrm{NonZeroSheet}\,k$ for the reduced $n(k - 1) \times
n(k - 1)$ voltage degree, adjacency, and Laplacian matrices. -/
abbrev VoltageIndex (V : Type*) (k : ℕ) [NeZero k] : Type _ := V × NonZeroSheet k

/-- For $k \ne 0$, `VoltageIndex V k` has cardinality $|V|(k - 1)$. -/
theorem card_voltageIndex {V : Type*} [Fintype V] (k : ℕ) [NeZero k] :
    Fintype.card (VoltageIndex V k) = Fintype.card V * (k - 1) := by
  rw [Fintype.card_prod, card_nonZeroSheet]

/-- Raw permutation indicator $X_{\sigma, a, b} = \mathbf{1}\{\sigma(a) = b\}$ valued in `R`. -/
def permIndicator {k : ℕ} (R : Type*) [Zero R] [One R] (σ : Equiv.Perm (Fin k))
    (a b : Fin k) : R :=
  if σ a = b then 1 else 0

/-- Definitional expansion of `permIndicator`. -/
theorem permIndicator_def {k : ℕ} (R : Type*) [Zero R] [One R] (σ : Equiv.Perm (Fin k))
    (a b : Fin k) :
    permIndicator R σ a b = if σ a = b then 1 else 0 := rfl

/-- Pointwise evaluation of `permIndicator`. -/
@[simp, grind =]
theorem permIndicator_apply {k : ℕ} (R : Type*) [Zero R] [One R] (σ : Equiv.Perm (Fin k))
    (a b : Fin k) :
    permIndicator R σ a b = if σ a = b then 1 else 0 := rfl

/-- Ring homomorphisms preserve `permIndicator`. -/
theorem permIndicator_map {k : ℕ} {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
    f (permIndicator R σ a b) = permIndicator S σ a b := by
  rw [permIndicator_def, permIndicator_def]
  split_ifs <;> simp

/-- Shifted permutation indicator $Y_{\sigma, a, b} = X_{\sigma, a, b} - X_{\sigma, a, 0}$
comparing sheet $b$ against the base sheet $0 \in \mathrm{Fin}\,k$. -/
def shiftedPermIndicator {k : ℕ} [NeZero k] (R : Type*) [Ring R] (σ : Equiv.Perm (Fin k))
    (a b : Fin k) : R :=
  permIndicator R σ a b - permIndicator R σ a 0

/-- Definitional expansion of `shiftedPermIndicator`. -/
theorem shiftedPermIndicator_def {k : ℕ} [NeZero k] (R : Type*) [Ring R]
    (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
    shiftedPermIndicator R σ a b = permIndicator R σ a b - permIndicator R σ a 0 := rfl

/-- Pointwise expansion of `shiftedPermIndicator` in terms of `permIndicator`. -/
@[simp, grind =]
theorem shiftedPermIndicator_apply {k : ℕ} [NeZero k] (R : Type*) [Ring R]
    (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
    shiftedPermIndicator R σ a b = permIndicator R σ a b - permIndicator R σ a 0 := rfl

/-- Ring homomorphisms preserve `shiftedPermIndicator`. -/
theorem shiftedPermIndicator_map {k : ℕ} [NeZero k] {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (σ : Equiv.Perm (Fin k)) (a b : Fin k) :
    f (shiftedPermIndicator R σ a b) = shiftedPermIndicator S σ a b := by
  rw [shiftedPermIndicator_def, shiftedPermIndicator_def, map_sub, permIndicator_map,
    permIndicator_map]

/-- At the base sheet $b = 0$, `shiftedPermIndicator R σ a 0` vanishes identically. -/
theorem shiftedPermIndicator_zero_right {k : ℕ} [NeZero k] (R : Type*) [Ring R]
    (σ : Equiv.Perm (Fin k)) (a : Fin k) :
    shiftedPermIndicator R σ a 0 = 0 := by
  rw [shiftedPermIndicator_def, sub_self]

/-- Deterministic diagonal voltage degree matrix $D$ on `VoltageIndex V k`, whose diagonal entry
at $(v, t)$ is the total outgoing edge weight $\sum_{e \in E_s(v)} \mathrm{wt}(e)$. -/
def voltageDegreeMatrix {V E R : Type*} [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (Γ : DirectedMultigraph V E) (wt : E → R) (k : ℕ) [NeZero k] :
    Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
  Matrix.diagonal fun p ↦ ∑ e ∈ Γ.outEdges p.1, wt e

/-- Definitional expansion of `voltageDegreeMatrix`. -/
theorem voltageDegreeMatrix_def {V E R : Type*} [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (Γ : DirectedMultigraph V E) (wt : E → R) (k : ℕ) [NeZero k] :
    voltageDegreeMatrix Γ wt k = Matrix.diagonal fun p ↦ ∑ e ∈ Γ.outEdges p.1, wt e := rfl

/-- Entrywise formula for `voltageDegreeMatrix`. -/
@[simp, grind =]
theorem voltageDegreeMatrix_apply {V E R : Type*} [Fintype E] [DecidableEq V] [AddCommMonoid R]
    (Γ : DirectedMultigraph V E) (wt : E → R) (k : ℕ) [NeZero k] (p q : VoltageIndex V k) :
    voltageDegreeMatrix Γ wt k p q = if p = q then ∑ e ∈ Γ.outEdges p.1, wt e else 0 := by
  rw [voltageDegreeMatrix_def, Matrix.diagonal_apply]

/-- Ring-homomorphism functoriality of `voltageDegreeMatrix`. -/
theorem voltageDegreeMatrix_map {V E R S : Type*} [Fintype E] [DecidableEq V]
    [Semiring R] [Semiring S] (f : R →+* S) (Γ : DirectedMultigraph V E) (wt : E → R)
    (k : ℕ) [NeZero k] :
    (voltageDegreeMatrix Γ wt k).map f = voltageDegreeMatrix Γ (f ∘ wt) k := by
  ext p q
  rw [Matrix.map_apply, voltageDegreeMatrix_apply, voltageDegreeMatrix_apply]
  split_ifs <;> simp [map_sum]

/-- Determinant of the deterministic voltage degree matrix $D$: each vertex $w \in V$ appears on
$k - 1$ non-base sheets, contributing $(\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k - 1}$. -/
theorem det_voltageDegreeMatrix {V E R : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [CommRing R] (Γ : DirectedMultigraph V E) (wt : E → R) (k : ℕ) [NeZero k] :
    (voltageDegreeMatrix Γ wt k).det = ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  rw [voltageDegreeMatrix_def, Matrix.det_diagonal, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, card_nonZeroSheet]

/-- Reduced voltage adjacency matrix $\mathcal{A}$ on `VoltageIndex V k` associated to a
permutation voltage assignment $\nu : E \to \mathfrak{S}_k$, with entry at $((v_i, t), (v_j, r))$
equal to $\sum_{e : v_i \to v_j,\, \nu_e(t) = r} \mathrm{wt}(e) -
\sum_{e : v_i \to v_j,\, \nu_e(t) = 0} \mathrm{wt}(e)$. -/
def voltageAdjMatrix {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) : Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
  Matrix.of fun p q ↦
    (∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = q.2.1), wt e) -
      (∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = 0), wt e)

/-- Definitional expansion of `voltageAdjMatrix`. -/
theorem voltageAdjMatrix_def {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) :
    voltageAdjMatrix Γ wt ν = Matrix.of fun p q ↦
      (∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = q.2.1), wt e) -
        (∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = 0), wt e) := rfl

/-- Entrywise evaluation of `voltageAdjMatrix`. -/
@[simp, grind =]
theorem voltageAdjMatrix_apply {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (p q : VoltageIndex V k) :
    voltageAdjMatrix Γ wt ν p q =
      (∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = q.2.1), wt e) -
        (∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = 0), wt e) := rfl

/-- Expansion of `voltageAdjMatrix Γ wt ν p q` as a sum over edges $p_1 \to q_1$ weighted by
`shiftedPermIndicator`. -/
theorem voltageAdjMatrix_apply_eq_sum_shiftedPermIndicator {V E R : Type*} [Fintype E]
    [DecidableEq V] [CommRing R] {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (p q : VoltageIndex V k) :
    voltageAdjMatrix Γ wt ν p q =
      ∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1),
        wt e * shiftedPermIndicator R (ν e) p.2.1 q.2.1 := by
  let s : Finset E := (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1)
  have hf1 : ∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = q.2.1), wt e =
      ∑ e ∈ s, if ν e p.2.1 = q.2.1 then wt e else 0 := by
    rw [← Finset.filter_filter, ← Finset.sum_filter]
  have hf2 : ∑ e ∈ (Γ.outEdges p.1).filter (fun e ↦ Γ.tgt e = q.1 ∧ ν e p.2.1 = 0), wt e =
      ∑ e ∈ s, if ν e p.2.1 = 0 then wt e else 0 := by
    rw [← Finset.filter_filter, ← Finset.sum_filter]
  rw [voltageAdjMatrix_apply, hf1, hf2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [shiftedPermIndicator_def, permIndicator_def, permIndicator_def, mul_sub]
  congr 1 <;> split_ifs <;> simp

/-- Expansion of `voltageAdjMatrix Γ wt ν p q` as a sum over all outgoing edges `Γ.outEdges p.1`. -/
theorem voltageAdjMatrix_apply_eq_sum_outEdges {V E R : Type*} [Fintype E]
    [DecidableEq V] [CommRing R] {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (p q : VoltageIndex V k) :
    voltageAdjMatrix Γ wt ν p q =
      ∑ e ∈ Γ.outEdges p.1,
        wt e * (if Γ.tgt e = q.1 then shiftedPermIndicator R (ν e) p.2.1 q.2.1 else 0) := by
  rw [voltageAdjMatrix_apply_eq_sum_shiftedPermIndicator, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- Ring-homomorphism functoriality of `voltageAdjMatrix`. -/
theorem voltageAdjMatrix_map {V E R S : Type*} [Fintype E] [DecidableEq V]
    [CommRing R] [CommRing S] {k : ℕ} [NeZero k] (f : R →+* S)
    (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k)) :
    (voltageAdjMatrix Γ wt ν).map f = voltageAdjMatrix Γ (f ∘ wt) ν := by
  ext p q
  simp only [Matrix.map_apply, voltageAdjMatrix_apply_eq_sum_shiftedPermIndicator, map_sum,
    map_mul, shiftedPermIndicator_map, Function.comp_apply]

/-- Reduced voltage Laplacian matrix $\mathcal{L} = D - \mathcal{A}$ on `VoltageIndex V k`. -/
def voltageLaplacianMatrix {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) : Matrix (VoltageIndex V k) (VoltageIndex V k) R :=
  voltageDegreeMatrix Γ wt k - voltageAdjMatrix Γ wt ν

/-- Definitional expansion of `voltageLaplacianMatrix`. -/
theorem voltageLaplacianMatrix_def {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) :
    voltageLaplacianMatrix Γ wt ν = voltageDegreeMatrix Γ wt k - voltageAdjMatrix Γ wt ν := rfl

/-- Entrywise decomposition of `voltageLaplacianMatrix` into `voltageDegreeMatrix` minus
`voltageAdjMatrix`. -/
@[simp, grind =]
theorem voltageLaplacianMatrix_apply {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (p q : VoltageIndex V k) :
    voltageLaplacianMatrix Γ wt ν p q =
      voltageDegreeMatrix Γ wt k p q - voltageAdjMatrix Γ wt ν p q := rfl

/-- Entrywise expansion of `voltageLaplacianMatrix` over outgoing edges `Γ.outEdges p.1`. -/
theorem voltageLaplacianMatrix_apply_eq_sum_outEdges {V E R : Type*} [Fintype E] [DecidableEq V]
    [CommRing R] {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (p q : VoltageIndex V k) :
    voltageLaplacianMatrix Γ wt ν p q =
      voltageDegreeMatrix Γ wt k p q +
        ∑ e ∈ Γ.outEdges p.1,
          (-wt e) * (if Γ.tgt e = q.1 then shiftedPermIndicator R (ν e) p.2.1 q.2.1 else 0) := by
  rw [voltageLaplacianMatrix_apply, voltageAdjMatrix_apply_eq_sum_outEdges, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Ring-homomorphism functoriality of `voltageLaplacianMatrix`. -/
theorem voltageLaplacianMatrix_map {V E R S : Type*} [Fintype E] [DecidableEq V]
    [CommRing R] [CommRing S] {k : ℕ} [NeZero k] (f : R →+* S)
    (Γ : DirectedMultigraph V E) (wt : E → R) (ν : E → Equiv.Perm (Fin k)) :
    (voltageLaplacianMatrix Γ wt ν).map f = voltageLaplacianMatrix Γ (f ∘ wt) ν := by
  rw [voltageLaplacianMatrix_def, voltageLaplacianMatrix_def, Matrix.map_sub f (map_sub f),
    voltageDegreeMatrix_map, voltageAdjMatrix_map]

end VoltageMatrices

/-! ### 2. Exact Product Moments of $X$ and $Y$ -/

section ProductMoments

private lemma prod_permIndicator_eq_ite {k t : ℕ} (R : Type*) [CommSemiring R]
    (σ : Equiv.Perm (Fin k)) (i : Fin t ↪ Fin k) (g : Fin t → Fin k) :
    (∏ l : Fin t, permIndicator R σ (i l) (g l)) =
      if ∀ l : Fin t, σ (i l) = g l then 1 else 0 := by
  by_cases h : ∀ l : Fin t, σ (i l) = g l
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun l _ ↦ by simp [h l]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨l₀, hl₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) (by simp [hl₀])

/-- Over any commutative semiring `R`, summing $\prod_{l=1}^t X_{\sigma, i_l, g(l)}$ over all
permutations $\sigma \in \mathfrak{S}_k$ yields $(k - t)!$ when $g$ is injective and $0$
otherwise. -/
theorem sum_prod_permIndicator {k t : ℕ} (R : Type*) [CommSemiring R]
    (i : Fin t ↪ Fin k) (g : Fin t → Fin k) :
    ∑ σ : Equiv.Perm (Fin k), ∏ l : Fin t, permIndicator R σ (i l) (g l) =
      if Function.Injective g then ((k - t).factorial : R) else 0 := by
  simp_rw [prod_permIndicator_eq_ite, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
  by_cases hg : Function.Injective g
  · rw [ite_eq_left hg]
    let s : Finset (Fin k) := Finset.univ.map i
    let f : Fin k → Fin k := fun x ↦
      if hx : x ∈ s then g (Finset.mem_map.mp hx).choose else x
    have hfi : ∀ l : Fin t, f (i l) = g l := fun l ↦ by
      have him : i l ∈ s := Finset.mem_map_of_mem i (Finset.mem_univ l)
      simp only [f, dite_eq_left him]
      exact congrArg g (i.injective (Finset.mem_map.mp him).choose_spec.2)
    have hinj : Set.InjOn f s := fun x₁ hx₁ x₂ hx₂ hfx ↦ by
      obtain ⟨l₁, -, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨l₂, -, rfl⟩ := Finset.mem_map.mp hx₂
      rw [hfi, hfi] at hfx
      exact congrArg i (hg hfx)
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ l : Fin t, σ (i l) = g l) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ ∀ x ∈ s, σ x = f x) := by
      ext σ
      simp [s, hfi]
    have hcard := Equiv.Perm.card_filter_eqOn_finset s f hinj
    simp only [Fintype.card_fin, s, Finset.card_map, Finset.card_univ] at hcard
    rw [hfilt]
    exact congrArg Nat.cast hcard
  · rw [ite_eq_right hg]
    have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ ∀ l : Fin t, σ (i l) = g l) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      exact hg fun l₁ l₂ hgl ↦ i.injective (σ.injective ((hσ l₁).trans (hgl.trans (hσ l₂).symm)))
    rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- Under `Equiv.Perm.uniformMeasure (Fin k)`, the expectation of
$\prod_{l=1}^t X_{\sigma, i_l, g(l)}$ equals $(k - t)! / k!$ when $g$ is injective and $0$
otherwise. -/
theorem integral_prod_permIndicator_uniformMeasure {k t : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (i : Fin t ↪ Fin k) (g : Fin t → Fin k) :
    ∫ σ, (∏ l : Fin t, permIndicator ℝ σ (i l) (g l)) ∂Equiv.Perm.uniformMeasure (Fin k) =
      if Function.Injective g then ((k - t).factorial : ℝ) / (k.factorial : ℝ) else 0 := by
  rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul,
    sum_prod_permIndicator ℝ i g]
  split_ifs
  · rw [div_eq_inv_mul]
  · rw [mul_zero]

/-- Universal ring-sum product moment for shifted permutation indicators: for distinct domain
sheets $i : \mathrm{Fin}\,t \hookrightarrow \mathrm{Fin}\,k$ and distinct non-base target sheets
$j : \mathrm{Fin}\,t \hookrightarrow \mathrm{NonZeroSheet}\,k$,
$\sum_{\sigma \in \mathfrak{S}_k} \prod_{l=1}^t Y_{\sigma, i_l, j_l} = (1 - t)(k - t)!$ in `R`. -/
theorem sum_prod_shiftedPermIndicator {k t : ℕ} [NeZero k] (R : Type*) [CommRing R]
    (i : Fin t ↪ Fin k) (j : Fin t ↪ NonZeroSheet k) :
    ∑ σ : Equiv.Perm (Fin k), ∏ l : Fin t, shiftedPermIndicator R σ (i l) (j l).1 =
      ((1 - (t : ℤ)) : R) * ((k - t).factorial : R) := by
  let gZ : Finset (Fin t) → Fin t → Fin k := fun Z l ↦ if l ∈ Z then 0 else (j l).1
  have hexpand : ∀ σ : Equiv.Perm (Fin k),
      (∏ l : Fin t, shiftedPermIndicator R σ (i l) (j l).1) =
        ∑ Z : Finset (Fin t), (-1 : R) ^ Z.card *
          ∏ l : Fin t, permIndicator R σ (i l) (gZ Z l) := fun σ ↦ by
    simp only [shiftedPermIndicator_def]
    rw [Finset.prod_sub]
    have hpow : (Finset.univ : Finset (Fin t)).powerset = Finset.univ := by
      ext Z
      simp
    rw [hpow]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [mul_assoc]
    congr 1
    have h1 : (∏ l ∈ Finset.univ \ Z, permIndicator R σ (i l) (j l).1) =
        ∏ l ∈ Finset.univ \ Z, permIndicator R σ (i l) (gZ Z l) :=
      Finset.prod_congr rfl fun l hl ↦ by simp [gZ, (Finset.mem_sdiff.mp hl).2]
    have h2 : (∏ l ∈ Z, permIndicator R σ (i l) 0) =
        ∏ l ∈ Z, permIndicator R σ (i l) (gZ Z l) :=
      Finset.prod_congr rfl fun l hl ↦ by simp [gZ, hl]
    rw [h1, h2, Finset.prod_sdiff (Finset.subset_univ Z)]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_prod_permIndicator R i]
  let S₁ : Finset (Finset (Fin t)) :=
    insert ∅ (Finset.univ.image fun z : Fin t ↦ ({z} : Finset (Fin t)))
  have hzero : ∀ Z ∈ (Finset.univ : Finset (Finset (Fin t))), Z ∉ S₁ →
      (-1 : R) ^ Z.card *
        (if Function.Injective (gZ Z) then ((k - t).factorial : R) else 0) = 0 := by
    intro Z _ hZ
    have hne_emp : Z ≠ ∅ := fun h ↦ hZ (by simp [S₁, h])
    have hne_sing : ∀ z : Fin t, Z ≠ {z} := fun z h ↦ hZ (by simp [S₁, h])
    have hpos : 0 < Z.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne_emp)
    have hne1 : Z.card ≠ 1 := fun h1 ↦ by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      exact hne_sing z hz
    have hgt1 : 1 < Z.card := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hgt1
    have hnot : ¬ Function.Injective (gZ Z) := fun hinj ↦ hab (hinj (by simp [gZ, ha, hb]))
    rw [ite_eq_right hnot, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ S₁) hzero]
  have hemp_not_mem : (∅ : Finset (Fin t)) ∉
      Finset.univ.image (fun z : Fin t ↦ ({z} : Finset (Fin t))) := by simp
  rw [Finset.sum_insert hemp_not_mem]
  have hinj_emp : Function.Injective (gZ ∅) := fun a b hab ↦ by
    have hab' : (j a).1 = (j b).1 := by simpa only [gZ, Finset.notMem_empty, ↓reduceIte] using hab
    exact j.injective (Subtype.ext hab')
  have hinj_sing : ∀ z : Fin t, Function.Injective (gZ {z}) := fun z a b hab ↦ by
    dsimp only [gZ] at hab
    by_cases haz : a = z <;> by_cases hbz : b = z
    · exact haz.trans hbz.symm
    · rw [ite_eq_left (Finset.mem_singleton.mpr haz),
        ite_eq_right (mt Finset.mem_singleton.mp hbz)] at hab
      exact absurd hab.symm (j b).coe_ne_zero
    · rw [ite_eq_right (mt Finset.mem_singleton.mp haz),
        ite_eq_left (Finset.mem_singleton.mpr hbz)] at hab
      exact absurd hab (j a).coe_ne_zero
    · rw [ite_eq_right (mt Finset.mem_singleton.mp haz),
        ite_eq_right (mt Finset.mem_singleton.mp hbz)] at hab
      exact j.injective (Subtype.ext hab)
  rw [Finset.card_empty, pow_zero, one_mul, ite_eq_left hinj_emp,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  have hsing_sum : (∑ z : Fin t, (-1 : R) ^ ({z} : Finset (Fin t)).card *
      (if Function.Injective (gZ {z}) then ((k - t).factorial : R) else 0)) =
      -(t : R) * ((k - t).factorial : R) := by
    have hcongr : ∀ z ∈ (Finset.univ : Finset (Fin t)),
        (-1 : R) ^ ({z} : Finset (Fin t)).card *
          (if Function.Injective (gZ {z}) then ((k - t).factorial : R) else 0) =
          -((k - t).factorial : R) := fun z _ ↦ by
      rw [Finset.card_singleton, pow_one, ite_eq_left (hinj_sing z), neg_one_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsing_sum]
  push_cast
  ring

/-- Summing a single shifted permutation indicator $Y_{\sigma, a, b}$ ($b \ne 0$) over all
$\sigma \in \mathfrak{S}_k$ gives $0$ in any commutative ring `R`. -/
theorem sum_shiftedPermIndicator_eq_zero {k : ℕ} [NeZero k] (R : Type*) [CommRing R]
    (a : Fin k) (b : NonZeroSheet k) :
    ∑ σ : Equiv.Perm (Fin k), shiftedPermIndicator R σ a b.1 = 0 := by
  let i : Fin 1 ↪ Fin k := ⟨fun _ ↦ a, fun x y _ ↦ Subsingleton.elim x y⟩
  let j : Fin 1 ↪ NonZeroSheet k := ⟨fun _ ↦ b, fun x y _ ↦ Subsingleton.elim x y⟩
  have h := sum_prod_shiftedPermIndicator R i j
  simp_rw [Fin.prod_univ_one] at h
  change ∑ σ : Equiv.Perm (Fin k), shiftedPermIndicator R σ a b.1 =
    ((1 - ((1 : ℕ) : ℤ)) : R) * ((k - 1).factorial : R) at h
  rw [h]
  norm_num

/-- Under `Equiv.Perm.uniformMeasure (Fin k)`, the product moment of $t$ shifted permutation
indicators at distinct domain sheets $i$ and distinct non-base target sheets $j$ equals
$(1 - t)(k - t)! / k!$. -/
theorem integral_prod_shiftedPermIndicator_uniformMeasure {k t : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (i : Fin t ↪ Fin k) (j : Fin t ↪ NonZeroSheet k) :
    ∫ σ, (∏ l : Fin t, shiftedPermIndicator ℝ σ (i l) (j l).1)
        ∂Equiv.Perm.uniformMeasure (Fin k) =
      (1 - (t : ℝ)) * ((k - t).factorial : ℝ) / (k.factorial : ℝ) := by
  rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul,
    sum_prod_shiftedPermIndicator ℝ i j]
  push_cast
  ring

/-- When $t = 1$, the expected shifted permutation indicator product vanishes. -/
theorem integral_prod_shiftedPermIndicator_one_eq_zero {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (i : Fin 1 ↪ Fin k) (j : Fin 1 ↪ NonZeroSheet k) :
    ∫ σ, (∏ l : Fin 1, shiftedPermIndicator ℝ σ (i l) (j l).1)
        ∂Equiv.Perm.uniformMeasure (Fin k) = 0 := by
  rw [integral_prod_shiftedPermIndicator_uniformMeasure i j]
  norm_num

/-- A single shifted permutation indicator $Y_{\sigma, a, b}$ ($b \ne 0$) has mean zero under
`Equiv.Perm.uniformMeasure (Fin k)`. -/
theorem integral_shiftedPermIndicator_uniformMeasure_eq_zero {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (a : Fin k) (b : NonZeroSheet k) :
    ∫ σ, shiftedPermIndicator ℝ σ a b.1 ∂Equiv.Perm.uniformMeasure (Fin k) = 0 := by
  rw [Equiv.Perm.integral_uniformMeasure, sum_shiftedPermIndicator_eq_zero ℝ a b, smul_zero]

/-- Permuting the target non-base sheets by $\pi \in \mathfrak{S}_t$ leaves the expected product
of shifted permutation indicators invariant. -/
theorem integral_prod_shiftedPermIndicator_comp_perm {k t : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (i : Fin t ↪ Fin k) (j : Fin t ↪ NonZeroSheet k) (π : Equiv.Perm (Fin t)) :
    ∫ σ, (∏ l : Fin t, shiftedPermIndicator ℝ σ (i l) (j (π l)).1)
        ∂Equiv.Perm.uniformMeasure (Fin k) =
      ∫ σ, (∏ l : Fin t, shiftedPermIndicator ℝ σ (i l) (j l).1)
        ∂Equiv.Perm.uniformMeasure (Fin k) := by
  let j' : Fin t ↪ NonZeroSheet k := π.toEmbedding.trans j
  change ∫ σ, (∏ l : Fin t, shiftedPermIndicator ℝ σ (i l) (j' l).1)
      ∂Equiv.Perm.uniformMeasure (Fin k) = _
  rw [integral_prod_shiftedPermIndicator_uniformMeasure i j',
    integral_prod_shiftedPermIndicator_uniformMeasure i j]

/-- Finset-bijection form of the shifted permutation moment formula: for any finsets
$I \subseteq \mathrm{Fin}\,k$ and $J \subseteq \mathrm{NonZeroSheet}\,k$ and any bijection
$\pi : I \simeq J$, the uniform-measure expectation of $\prod_{x \in I} Y_{\sigma, x, \pi(x)}$
depends only on $k$ and $|I|$, equaling $(1 - |I|)(k - |I|)! / k!$. -/
theorem integral_prod_shiftedPermIndicator_finset_bij {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (I : Finset (Fin k)) (J : Finset (NonZeroSheet k)) (π : I ≃ J) :
    ∫ σ, (∏ x : I, shiftedPermIndicator ℝ σ x.1 (π x).1.1)
        ∂Equiv.Perm.uniformMeasure (Fin k) =
      (1 - (I.card : ℝ)) * ((k - I.card).factorial : ℝ) / (k.factorial : ℝ) := by
  let e : Fin I.card ≃ I :=
    Fintype.equivOfCardEq ((Fintype.card_fin I.card).trans (Fintype.card_coe I).symm)
  let iEmb : Fin I.card ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
  let jEmb : Fin I.card ↪ NonZeroSheet k :=
    (e.trans π).toEmbedding.trans (Function.Embedding.subtype _)
  have hprod : ∀ σ : Equiv.Perm (Fin k),
      (∏ x : I, shiftedPermIndicator ℝ σ x.1 (π x).1.1) =
        ∏ l : Fin I.card, shiftedPermIndicator ℝ σ (iEmb l) (jEmb l).1 := fun σ ↦ by
    rw [← Equiv.prod_comp e]
    rfl
  simp_rw [hprod]
  exact integral_prod_shiftedPermIndicator_uniformMeasure iEmb jEmb

/-- When $|I| = 1$, the Finset-bijection shifted permutation moment vanishes. -/
theorem integral_prod_shiftedPermIndicator_finset_bij_card_one_eq_zero {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (I : Finset (Fin k)) (J : Finset (NonZeroSheet k)) (π : I ≃ J) (hI : I.card = 1) :
    ∫ σ, (∏ x : I, shiftedPermIndicator ℝ σ x.1 (π x).1.1)
        ∂Equiv.Perm.uniformMeasure (Fin k) = 0 := by
  rw [integral_prod_shiftedPermIndicator_finset_bij I J π, hI]
  norm_num

end ProductMoments

/-! ### 3. Core Determinant Expectation Theorem $\mathbb{E}[\det(D - \mathcal{A})] = \det(D)$ -/

section ExpectedDeterminant

private def voltageRowTerm {V E R : Type*} [Fintype E] [DecidableEq V] [CommRing R]
    {k : ℕ} [NeZero k] (Γ : DirectedMultigraph V E) (wt : E → R)
    (ν : E → Equiv.Perm (Fin k)) (p : VoltageIndex V k) : Option E → VoltageIndex V k → R
  | none, q => voltageDegreeMatrix Γ wt k p q
  | some e, q => -wt e * (if Γ.tgt e = q.1 then shiftedPermIndicator R (ν e) p.2.1 q.2.1 else 0)

private lemma sum_det_voltageRowTerm_eq_zero_of_ne_none {V E R : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [CommRing R] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → R)
    {c : VoltageIndex V k → Option E}
    (hc_mem : ∀ p, c p ∈ insert (none : Option E) ((Γ.outEdges p.1).image Option.some))
    (hc_ne : c ≠ fun _ ↦ none) :
    ∑ ν : E → Equiv.Perm (Fin k),
      (Matrix.of fun p q : VoltageIndex V k ↦ voltageRowTerm Γ wt ν p (c p) q).det = 0 := by
  have hex : ∃ p₀ : VoltageIndex V k, c p₀ ≠ none := by
    by_contra h
    push Not at h
    exact hc_ne (funext h)
  obtain ⟨p₀, hp₀_ne⟩ := hex
  obtain ⟨e₀, hp₀_eq⟩ := Option.ne_none_iff_exists'.mp hp₀_ne
  let U₀ : Finset (VoltageIndex V k) := Finset.univ.filter fun p ↦ c p = some e₀
  have hp₀_mem : p₀ ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_eq⟩
  have hsrc_U₀ : ∀ p ∈ U₀, p.1 = Γ.src e₀ := fun p hp ↦ by
    have hcp : c p = some e₀ := (Finset.mem_filter.mp hp).2
    have hm := hc_mem p
    rw [hcp] at hm
    simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
      exists_eq_right, false_or, DirectedMultigraph.mem_outEdges] at hm
    exact hm.symm
  have hdet_tr : ∀ ν : E → Equiv.Perm (Fin k),
      (Matrix.of fun p q : VoltageIndex V k ↦ voltageRowTerm Γ wt ν p (c p) q).det =
        ∑ ρ : Equiv.Perm (VoltageIndex V k),
          Equiv.Perm.sign ρ • ∏ p : VoltageIndex V k, voltageRowTerm Γ wt ν p (c p) (ρ p) :=
    fun ν ↦ by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      rfl
  simp_rw [hdet_tr]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum]
  let splitEquiv : (E → Equiv.Perm (Fin k)) ≃
      Equiv.Perm (Fin k) × ({e : E // e ≠ e₀} → Equiv.Perm (Fin k)) :=
    Equiv.piSplitAt e₀ (fun _ ↦ Equiv.Perm (Fin k))
  let edgeTerm : Equiv.Perm (VoltageIndex V k) → R := fun ρ ↦
    if ∀ p ∈ U₀, (ρ p).1 = Γ.tgt e₀ then
      (-wt e₀) ^ U₀.card * (((1 - (U₀.card : ℤ)) : R) * ((k - U₀.card).factorial : R))
    else 0
  let restFactor :
      ({e : E // e ≠ e₀} → Equiv.Perm (Fin k)) → VoltageIndex V k → VoltageIndex V k → R :=
    fun μ p q ↦
      match c p with
      | none => voltageDegreeMatrix Γ wt k p q
      | some e =>
          if he : e = e₀ then 0
          else
            -wt e * (if Γ.tgt e = q.1 then shiftedPermIndicator R (μ ⟨e, he⟩) p.2.1 q.2.1 else 0)
  let restTerm : Equiv.Perm (VoltageIndex V k) → R := fun ρ ↦
    ∑ μ : {e : E // e ≠ e₀} → Equiv.Perm (Fin k), ∏ p ∈ U₀ᶜ, restFactor μ p (ρ p)
  have hunsigned : ∀ ρ : Equiv.Perm (VoltageIndex V k),
      (∑ ν : E → Equiv.Perm (Fin k), ∏ p : VoltageIndex V k, voltageRowTerm Γ wt ν p (c p) (ρ p)) =
        edgeTerm ρ * restTerm ρ := fun ρ ↦ by
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type]
    have hsplit_prod : ∀ (τ : Equiv.Perm (Fin k)) (μ : {e : E // e ≠ e₀} → Equiv.Perm (Fin k)),
        (∏ p : VoltageIndex V k, voltageRowTerm Γ wt (splitEquiv.symm (τ, μ)) p (c p) (ρ p)) =
          (∏ p ∈ U₀, -wt e₀ *
            (if Γ.tgt e₀ = (ρ p).1 then shiftedPermIndicator R τ p.2.1 (ρ p).2.1 else 0)) *
            (∏ p ∈ U₀ᶜ, restFactor μ p (ρ p)) := fun τ μ ↦ by
      rw [← Finset.prod_compl_mul_prod U₀, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hcp : c p = some e₀ := (Finset.mem_filter.mp hp).2
        simp [voltageRowTerm, hcp, splitEquiv]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hne_e0 : c p ≠ some e₀ := by simpa [U₀] using hp
        cases hcp : c p with
        | none => simp [voltageRowTerm, restFactor, hcp]
        | some e =>
          have he : e ≠ e₀ := fun h ↦ hne_e0 (hcp.trans (congrArg Option.some h))
          simp [voltageRowTerm, restFactor, hcp, he, splitEquiv]
    simp_rw [hsplit_prod]
    have hpull : ∀ τ : Equiv.Perm (Fin k),
        (∑ μ : {e : E // e ≠ e₀} → Equiv.Perm (Fin k),
          (∏ p ∈ U₀, -wt e₀ *
            (if Γ.tgt e₀ = (ρ p).1 then shiftedPermIndicator R τ p.2.1 (ρ p).2.1 else 0)) *
            (∏ p ∈ U₀ᶜ, restFactor μ p (ρ p))) =
        (∏ p ∈ U₀, -wt e₀ *
          (if Γ.tgt e₀ = (ρ p).1 then shiftedPermIndicator R τ p.2.1 (ρ p).2.1 else 0)) *
          restTerm ρ := fun τ ↦ (Finset.mul_sum _ _ _).symm
    simp_rw [hpull]
    rw [← Finset.sum_mul]
    congr 1
    by_cases htgt : ∀ p ∈ U₀, (ρ p).1 = Γ.tgt e₀
    · dsimp only [edgeTerm]
      rw [ite_eq_left htgt]
      have hterm_eq : ∀ τ : Equiv.Perm (Fin k),
          (∏ p ∈ U₀, -wt e₀ *
            (if Γ.tgt e₀ = (ρ p).1 then shiftedPermIndicator R τ p.2.1 (ρ p).2.1 else 0)) =
            (-wt e₀) ^ U₀.card * ∏ p ∈ U₀, shiftedPermIndicator R τ p.2.1 (ρ p).2.1 := fun τ ↦ by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p hp ↦ by rw [ite_eq_left (htgt p hp).symm]
      simp_rw [hterm_eq, ← Finset.mul_sum]
      congr 1
      let eU : Fin U₀.card ≃ U₀ :=
        Fintype.equivOfCardEq ((Fintype.card_fin U₀.card).trans (Fintype.card_coe U₀).symm)
      let iEmb : Fin U₀.card ↪ Fin k :=
        { toFun := fun l ↦ (eU l).1.2.1
          inj' := fun l₁ l₂ hl ↦ eU.injective (Subtype.ext (Prod.ext
            ((hsrc_U₀ _ (eU l₁).2).trans (hsrc_U₀ _ (eU l₂).2).symm) (Subtype.ext hl))) }
      let jEmb : Fin U₀.card ↪ NonZeroSheet k :=
        { toFun := fun l ↦ (ρ (eU l).1).2
          inj' := fun l₁ l₂ hl ↦ eU.injective (Subtype.ext (ρ.injective (Prod.ext
            ((htgt _ (eU l₁).2).trans (htgt _ (eU l₂).2).symm) hl))) }
      have hprod_reidx : ∀ τ : Equiv.Perm (Fin k),
          (∏ p ∈ U₀, shiftedPermIndicator R τ p.2.1 (ρ p).2.1) =
            ∏ l : Fin U₀.card, shiftedPermIndicator R τ (iEmb l) (jEmb l).1 := fun τ ↦ by
        rw [← Finset.prod_coe_sort U₀, ← Equiv.prod_comp eU]
        rfl
      simp_rw [hprod_reidx]
      exact sum_prod_shiftedPermIndicator R iEmb jEmb
    · dsimp only [edgeTerm]
      rw [ite_eq_right htgt]
      push Not at htgt
      obtain ⟨p₁, hp₁, hne₁⟩ := htgt
      refine Finset.sum_eq_zero fun τ _ ↦ Finset.prod_eq_zero hp₁ ?_
      rw [ite_eq_right hne₁.symm, mul_zero]
  simp_rw [hunsigned]
  have hpos_U₀ : 1 ≤ U₀.card := Finset.one_le_card.mpr ⟨p₀, hp₀_mem⟩
  rcases eq_or_lt_of_le hpos_U₀ with hcard1 | hcard_gt1
  · refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    have he0 : edgeTerm ρ = 0 := by simp [edgeTerm, ← hcard1]
    rw [he0, zero_mul, smul_zero]
  · obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ := Finset.one_lt_card_iff.mp hcard_gt1
    refine Finset.sum_ninvolution (fun ρ ↦ ρ * Equiv.swap p₁ p₂) (fun ρ ↦ ?_) (fun ρ _ hfp ↦ ?_)
      (fun _ ↦ Finset.mem_univ _) (fun ρ ↦ by simp)
    · have hsw_mem : ∀ p ∈ U₀, Equiv.swap p₁ p₂ p ∈ U₀ := fun p hp ↦ by
        by_cases h1 : p = p₁
        · rwa [h1, Equiv.swap_apply_left]
        · by_cases h2 : p = p₂
          · rwa [h2, Equiv.swap_apply_right]
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hedge : edgeTerm (ρ * Equiv.swap p₁ p₂) = edgeTerm ρ := by
        have hiff : (∀ p ∈ U₀, ((ρ * Equiv.swap p₁ p₂) p).1 = Γ.tgt e₀) ↔
            (∀ p ∈ U₀, (ρ p).1 = Γ.tgt e₀) :=
          ⟨fun h p hp ↦ by simpa [Equiv.Perm.mul_apply] using h _ (hsw_mem p hp),
           fun h p hp ↦ h _ (hsw_mem p hp)⟩
        dsimp only [edgeTerm]
        by_cases ht : ∀ p ∈ U₀, (ρ p).1 = Γ.tgt e₀
        · rw [ite_eq_left (hiff.mpr ht), ite_eq_left ht]
        · rw [ite_eq_right (mt hiff.mp ht), ite_eq_right ht]
      have hrest : restTerm (ρ * Equiv.swap p₁ p₂) = restTerm ρ :=
        Finset.sum_congr rfl fun μ _ ↦ Finset.prod_congr rfl fun p hp ↦ by
          have hp_not : p ∉ U₀ := Finset.mem_compl.mp hp
          have h1 : p ≠ p₁ := fun h ↦ hp_not (h ▸ hp₁)
          have h2 : p ≠ p₂ := fun h ↦ hp_not (h ▸ hp₂)
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hedge, hrest, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hp₁₂]
      simp [Units.smul_def]
    · have hat := congrArg (fun τ ↦ τ p₁) hfp
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hat
      exact hp₁₂ (ρ.injective hat).symm

/-- Universal commutative-ring determinant sum identity: summing $\det(D - \mathcal{A}(\nu))$ over
all permutation voltage assignments $\nu : E \to \mathfrak{S}_k$ equals $(k!)^{|E|} \det(D)$. -/
theorem sum_det_voltageLaplacianMatrix {V E R : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [CommRing R] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → R) :
    ∑ ν : E → Equiv.Perm (Fin k), (voltageLaplacianMatrix Γ wt ν).det =
      (k.factorial ^ Fintype.card E : R) * (voltageDegreeMatrix Γ wt k).det := by
  let choices : VoltageIndex V k → Finset (Option E) := fun p ↦
    insert none ((Γ.outEdges p.1).image Option.some)
  have hrow : ∀ (ν : E → Equiv.Perm (Fin k)) (p : VoltageIndex V k),
      voltageLaplacianMatrix Γ wt ν p = ∑ o ∈ choices p, voltageRowTerm Γ wt ν p o := fun ν p ↦ by
    ext q
    rw [voltageLaplacianMatrix_apply_eq_sum_outEdges, Finset.sum_apply,
      Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    rfl
  have hdet_expand : ∀ ν : E → Equiv.Perm (Fin k),
      (voltageLaplacianMatrix Γ wt ν).det =
        ∑ c ∈ Fintype.piFinset choices,
          (Matrix.of fun p q : VoltageIndex V k ↦ voltageRowTerm Γ wt ν p (c p) q).det := fun ν ↦ by
    change (Matrix.detRowAlternating :
        (VoltageIndex V k → R) [⋀^VoltageIndex V k]→ₗ[R] R).toMultilinearMap
      (voltageLaplacianMatrix Γ wt ν : VoltageIndex V k → VoltageIndex V k → R) = _
    rw [funext (hrow ν), MultilinearMap.map_sum_finset]
    rfl
  simp_rw [hdet_expand]
  rw [Finset.sum_comm]
  let c₀ : VoltageIndex V k → Option E := fun _ ↦ none
  rw [Finset.sum_eq_single_of_mem c₀ (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_insert_self _ _)
    (fun c hc hne ↦ sum_det_voltageRowTerm_eq_zero_of_ne_none Γ wt (Fintype.mem_piFinset.mp hc)
      hne)]
  have hc₀_mat : ∀ ν : E → Equiv.Perm (Fin k),
      (Matrix.of fun p q : VoltageIndex V k ↦ voltageRowTerm Γ wt ν p (c₀ p) q) =
        voltageDegreeMatrix Γ wt k := fun _ ↦ Matrix.ext fun _ _ ↦ rfl
  simp_rw [hc₀_mat, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- Explicit out-degree product form of `sum_det_voltageLaplacianMatrix` over any commutative
ring `R`. -/
theorem sum_det_voltageLaplacianMatrix_eq_prod {V E R : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [CommRing R] {k : ℕ} [NeZero k]
    (Γ : DirectedMultigraph V E) (wt : E → R) :
    ∑ ν : E → Equiv.Perm (Fin k), (voltageLaplacianMatrix Γ wt ν).det =
      (k.factorial ^ Fintype.card E : R) *
        ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  rw [sum_det_voltageLaplacianMatrix, det_voltageDegreeMatrix]

/-- Under the uniform probability measure on `E → Equiv.Perm (Fin k)`, the expected determinant of
the voltage Laplacian equals $\det(D)$. -/
theorem integral_det_voltageLaplacianMatrix_uniformOn_eq_det {V E : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) :
    ∫ ν, (voltageLaplacianMatrix Γ wt ν).det
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      (voltageDegreeMatrix Γ wt k).det := by
  classical
  rw [TauCeti.Probability.integral_uniformOn_univ, sum_det_voltageLaplacianMatrix, smul_eq_mul,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Nat.cast_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))), one_mul]

/-- Under the uniform probability measure on `E → Equiv.Perm (Fin k)`, the expected determinant of
the voltage Laplacian equals $\prod_{w \in V} (\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k-1}$.
-/
theorem integral_det_voltageLaplacianMatrix_uniformOn {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) :
    ∫ ν, (voltageLaplacianMatrix Γ wt ν).det
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) =
      ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  rw [integral_det_voltageLaplacianMatrix_uniformOn_eq_det, det_voltageDegreeMatrix]

/-- On any probability space $(\Omega, P)$, if the random edge voltages
$\sigma_e : \Omega \to \mathfrak{S}_k$ are mutually independent and each has law
`Equiv.Perm.uniformMeasure (Fin k)`, then
$\mathbb{E}[\det(\mathcal{L}(\sigma))] =
\prod_{w \in V} (\sum_{\alpha \in E_s(w)} \mathrm{wt}(\alpha))^{k-1}$. -/
theorem integral_det_voltageLaplacianMatrix_of_iIndepFun {V E Ω : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : DirectedMultigraph V E) (wt : E → ℝ) (σ : E → Ω → Equiv.Perm (Fin k))
    (hIndep : ProbabilityTheory.iIndepFun σ P)
    (hUnif : ∀ e, ProbabilityTheory.HasLaw (σ e) (Equiv.Perm.uniformMeasure (Fin k)) P) :
    ∫ ω, (voltageLaplacianMatrix Γ wt (fun e ↦ σ e ω)).det ∂P =
      ∏ w : V, (∑ α ∈ Γ.outEdges w, wt α) ^ (k - 1) := by
  have hLawPi : ProbabilityTheory.HasLaw (fun ω e ↦ σ e ω)
      (ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k)))) P := by
    have hPiEq : (Measure.pi fun _ : E ↦ Equiv.Perm.uniformMeasure (Fin k)) =
        ProbabilityTheory.uniformOn (Set.univ : Set (E → Equiv.Perm (Fin k))) := by
      simp only [Equiv.Perm.uniformMeasure_def, ← ProbabilityTheory.uniformOn_pi, Set.pi_univ]
    exact hPiEq ▸ (ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi hUnif).mp hIndep
  let f : (E → Equiv.Perm (Fin k)) → ℝ := fun ν ↦ (voltageLaplacianMatrix Γ wt ν).det
  change ∫ ω, (f ∘ fun ω e ↦ σ e ω) ω ∂P = _
  rw [hLawPi.integral_comp (measurable_of_finite f).aestronglyMeasurable,
    integral_det_voltageLaplacianMatrix_uniformOn]

end ExpectedDeterminant

/-! ### 4. Two-Loop $n = 1, k = 3$ Digraph and Explicit Moment Cancellation -/

section TwoLoopExample

/-- Single-vertex directed multigraph with two loops indexed by `Fin 2`. -/
def twoLoopDigraph : DirectedMultigraph Unit (Fin 2) := ⟨fun _ ↦ (), fun _ ↦ ()⟩

/-- Definitional expansion of `twoLoopDigraph`. -/
theorem twoLoopDigraph_def :
    twoLoopDigraph = (⟨fun _ ↦ (), fun _ ↦ ()⟩ : DirectedMultigraph Unit (Fin 2)) := rfl

/-- Source vertex of any edge in `twoLoopDigraph`. -/
@[simp, grind =]
theorem twoLoopDigraph_src (e : Fin 2) : twoLoopDigraph.src e = () := rfl

/-- Target vertex of any edge in `twoLoopDigraph`. -/
@[simp, grind =]
theorem twoLoopDigraph_tgt (e : Fin 2) : twoLoopDigraph.tgt e = () := rfl

/-- Every edge of `twoLoopDigraph` leaves the unique vertex `()`. -/
@[simp, grind =]
theorem outEdges_twoLoopDigraph (u : Unit) : twoLoopDigraph.outEdges u = Finset.univ := by
  ext e; simp

/-- Edge-weight assignment `![a, b]` on the two loops `0, 1 : Fin 2`. -/
def twoLoopWeight {R : Type*} (a b : R) : Fin 2 → R := ![a, b]

/-- Definitional expansion of `twoLoopWeight`. -/
theorem twoLoopWeight_def {R : Type*} (a b : R) : twoLoopWeight a b = ![a, b] := rfl

/-- Weight of the first loop `0 : Fin 2`. -/
@[simp, grind =]
theorem twoLoopWeight_zero {R : Type*} (a b : R) : twoLoopWeight a b 0 = a := rfl

/-- Weight of the second loop `1 : Fin 2`. -/
@[simp, grind =]
theorem twoLoopWeight_one {R : Type*} (a b : R) : twoLoopWeight a b 1 = b := rfl

/-- First non-base sheet `1 : Fin 3` in `NonZeroSheet 3`, representing sheet $2$ of $\{1, 2, 3\}$.
-/
def sheetTwo : NonZeroSheet 3 := ⟨1, by decide⟩

/-- Definitional expansion of `sheetTwo`. -/
theorem sheetTwo_def : sheetTwo = (⟨1, by decide⟩ : NonZeroSheet 3) := rfl

/-- Underlying `Fin 3` value of `sheetTwo`. -/
@[simp, grind =]
theorem sheetTwo_val : sheetTwo.1 = 1 := rfl

/-- Second non-base sheet `2 : Fin 3` in `NonZeroSheet 3`, representing sheet $3$ of $\{1, 2, 3\}$.
-/
def sheetThree : NonZeroSheet 3 := ⟨2, by decide⟩

/-- Definitional expansion of `sheetThree`. -/
theorem sheetThree_def : sheetThree = (⟨2, by decide⟩ : NonZeroSheet 3) := rfl

/-- Underlying `Fin 3` value of `sheetThree`. -/
@[simp, grind =]
theorem sheetThree_val : sheetThree.1 = 2 := rfl

/-- The two non-base sheets `sheetTwo` and `sheetThree` of `NonZeroSheet 3` are distinct. -/
theorem sheetTwo_ne_sheetThree : sheetTwo ≠ sheetThree := by decide

/-- General entry formula for `voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν` on
non-base sheets `s, r : NonZeroSheet 3`. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply {R : Type*} [CommRing R] (a b : R)
    (ν : Fin 2 → Equiv.Perm (Fin 3)) (s r : NonZeroSheet 3) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), s) ((), r) =
      (if s = r then a + b else 0) - a * shiftedPermIndicator R (ν 0) s.1 r.1 -
        b * shiftedPermIndicator R (ν 1) s.1 r.1 := by
  rw [voltageLaplacianMatrix_apply, voltageDegreeMatrix_apply,
    voltageAdjMatrix_apply_eq_sum_outEdges]
  have hprod : (((), s) : VoltageIndex Unit 3) = ((), r) ↔ s = r := by simp
  simp only [hprod, outEdges_twoLoopDigraph, Fin.sum_univ_two, twoLoopWeight_zero,
    twoLoopWeight_one, twoLoopDigraph_tgt, ↓reduceIte]
  ring

/-- Top-left `(sheetTwo, sheetTwo)` entry of the $2 \times 2$ voltage Laplacian of
`twoLoopDigraph` in terms of `shiftedPermIndicator`. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_two_two {R : Type*} [CommRing R] (a b : R)
    (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetTwo) ((), sheetTwo) =
      a + b - a * shiftedPermIndicator R (ν 0) 1 1 - b * shiftedPermIndicator R (ν 1) 1 1 := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply, ite_eq_left rfl, sheetTwo_val]

/-- Top-left `(sheetTwo, sheetTwo)` entry in terms of raw `permIndicator` differences. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_two_two_permIndicator {R : Type*} [CommRing R]
    (a b : R) (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetTwo) ((), sheetTwo) =
      a + b - a * (permIndicator R (ν 0) 1 1 - permIndicator R (ν 0) 1 0) -
        b * (permIndicator R (ν 1) 1 1 - permIndicator R (ν 1) 1 0) := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply_two_two, shiftedPermIndicator_def,
    shiftedPermIndicator_def]

/-- Top-right `(sheetTwo, sheetThree)` entry of the $2 \times 2$ voltage Laplacian of
`twoLoopDigraph` in terms of `shiftedPermIndicator`. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_two_three {R : Type*} [CommRing R] (a b : R)
    (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetTwo) ((), sheetThree) =
      -a * shiftedPermIndicator R (ν 0) 1 2 - b * shiftedPermIndicator R (ν 1) 1 2 := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply, ite_eq_right sheetTwo_ne_sheetThree,
    sheetTwo_val, sheetThree_val]; ring

/-- Top-right `(sheetTwo, sheetThree)` entry in terms of raw `permIndicator` differences. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_two_three_permIndicator {R : Type*}
    [CommRing R] (a b : R) (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetTwo) ((), sheetThree) =
      -a * (permIndicator R (ν 0) 1 2 - permIndicator R (ν 0) 1 0) -
        b * (permIndicator R (ν 1) 1 2 - permIndicator R (ν 1) 1 0) := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply_two_three, shiftedPermIndicator_def,
    shiftedPermIndicator_def]

/-- Bottom-left `(sheetThree, sheetTwo)` entry of the $2 \times 2$ voltage Laplacian of
`twoLoopDigraph` in terms of `shiftedPermIndicator`. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_three_two {R : Type*} [CommRing R] (a b : R)
    (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetThree) ((), sheetTwo) =
      -a * shiftedPermIndicator R (ν 0) 2 1 - b * shiftedPermIndicator R (ν 1) 2 1 := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply, ite_eq_right sheetTwo_ne_sheetThree.symm,
    sheetTwo_val, sheetThree_val]; ring

/-- Bottom-left `(sheetThree, sheetTwo)` entry in terms of raw `permIndicator` differences. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_three_two_permIndicator {R : Type*}
    [CommRing R] (a b : R) (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetThree) ((), sheetTwo) =
      -a * (permIndicator R (ν 0) 2 1 - permIndicator R (ν 0) 2 0) -
        b * (permIndicator R (ν 1) 2 1 - permIndicator R (ν 1) 2 0) := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply_three_two, shiftedPermIndicator_def,
    shiftedPermIndicator_def]

/-- Bottom-right `(sheetThree, sheetThree)` entry of the $2 \times 2$ voltage Laplacian of
`twoLoopDigraph` in terms of `shiftedPermIndicator`. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_three_three {R : Type*} [CommRing R] (a b : R)
    (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetThree) ((), sheetThree) =
      a + b - a * shiftedPermIndicator R (ν 0) 2 2 - b * shiftedPermIndicator R (ν 1) 2 2 := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply, ite_eq_left rfl, sheetThree_val]

/-- Bottom-right `(sheetThree, sheetThree)` entry in terms of raw `permIndicator` differences. -/
theorem voltageLaplacianMatrix_twoLoopDigraph_apply_three_three_permIndicator {R : Type*}
    [CommRing R] (a b : R) (ν : Fin 2 → Equiv.Perm (Fin 3)) :
    voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν ((), sheetThree) ((), sheetThree) =
      a + b - a * (permIndicator R (ν 0) 2 2 - permIndicator R (ν 0) 2 0) -
        b * (permIndicator R (ν 1) 2 2 - permIndicator R (ν 1) 2 0) := by
  rw [voltageLaplacianMatrix_twoLoopDigraph_apply_three_three, shiftedPermIndicator_def,
    shiftedPermIndicator_def]

/-- Every cross-edge quadratic monomial $(-a Y_{\nu_0, i, j})(-b Y_{\nu_1, i', j'})$ on non-base
sheets $i, j, i', j' \in \mathrm{NonZeroSheet}\,k$ has expectation $0$ under the uniform voltage
measure on `Fin 2 → Equiv.Perm (Fin k)`. -/
theorem integral_twoLoop_cross_edge_eq_zero {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (a b : ℝ) (i j i' j' : NonZeroSheet k) :
    ∫ ν, (-a * shiftedPermIndicator ℝ (ν 0) i.1 j.1) *
        (-b * shiftedPermIndicator ℝ (ν 1) i'.1 j'.1)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Equiv.Perm (Fin k))) = 0 := by
  rw [TauCeti.Probability.integral_uniformOn_univ]
  let e2 := finTwoArrowEquiv (Equiv.Perm (Fin k))
  have hsum : (∑ ν : Fin 2 → Equiv.Perm (Fin k),
      (-a * shiftedPermIndicator ℝ (ν 0) i.1 j.1) *
        (-b * shiftedPermIndicator ℝ (ν 1) i'.1 j'.1)) = 0 := by
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hpair : ∀ σ₀ σ₁ : Equiv.Perm (Fin k),
        (-a * shiftedPermIndicator ℝ (e2.symm (σ₀, σ₁) 0) i.1 j.1) *
          (-b * shiftedPermIndicator ℝ (e2.symm (σ₀, σ₁) 1) i'.1 j'.1) =
        (-a * shiftedPermIndicator ℝ σ₀ i.1 j.1) * (-b * shiftedPermIndicator ℝ σ₁ i'.1 j'.1) :=
      fun _ _ ↦ rfl
    simp_rw [hpair, ← Finset.mul_sum, sum_shiftedPermIndicator_eq_zero ℝ i'.1 j', mul_zero,
      Finset.sum_const_zero]
  rw [hsum, smul_zero]

/-- On $\mathfrak{S}_3$, the diagonal quadratic shifted-indicator moment
$\mathbb{E}[Y_{\sigma, 1, 1} Y_{\sigma, 2, 2}]$ equals $-1/6$. -/
theorem integral_shiftedPermIndicator_three_diag_eq
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] :
    ∫ σ, shiftedPermIndicator ℝ σ 1 1 * shiftedPermIndicator ℝ σ 2 2
        ∂Equiv.Perm.uniformMeasure (Fin 3) = -1 / 6 := by
  let i : Fin 2 ↪ Fin 3 := ⟨![1, 2], fun x y _ ↦ by revert x y; decide⟩
  let j : Fin 2 ↪ NonZeroSheet 3 := ⟨![sheetTwo, sheetThree], fun x y _ ↦ by revert x y; decide⟩
  have hprod : ∀ σ : Equiv.Perm (Fin 3),
      shiftedPermIndicator ℝ σ 1 1 * shiftedPermIndicator ℝ σ 2 2 =
        ∏ l : Fin 2, shiftedPermIndicator ℝ σ (i l) (j l).1 := fun _ ↦ by
    rw [Fin.prod_univ_two]; rfl
  simp_rw [hprod]
  rw [integral_prod_shiftedPermIndicator_uniformMeasure i j]; norm_num

/-- On $\mathfrak{S}_3$, the diagonal quadratic shifted-indicator moment
$\mathbb{E}[Y_{\sigma, 1, 1} Y_{\sigma, 2, 2}]$ is nonzero. -/
theorem integral_shiftedPermIndicator_three_diag_ne_zero
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] :
    ∫ σ, shiftedPermIndicator ℝ σ 1 1 * shiftedPermIndicator ℝ σ 2 2
        ∂Equiv.Perm.uniformMeasure (Fin 3) ≠ 0 := by
  rw [integral_shiftedPermIndicator_three_diag_eq]; norm_num

/-- On $\mathfrak{S}_3$, the off-diagonal quadratic shifted-indicator moment
$\mathbb{E}[Y_{\sigma, 1, 2} Y_{\sigma, 2, 1}]$ equals $-1/6$. -/
theorem integral_shiftedPermIndicator_three_offDiag_eq
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] :
    ∫ σ, shiftedPermIndicator ℝ σ 1 2 * shiftedPermIndicator ℝ σ 2 1
        ∂Equiv.Perm.uniformMeasure (Fin 3) = -1 / 6 := by
  let i : Fin 2 ↪ Fin 3 := ⟨![1, 2], fun x y _ ↦ by revert x y; decide⟩
  let j : Fin 2 ↪ NonZeroSheet 3 := ⟨![sheetThree, sheetTwo], fun x y _ ↦ by revert x y; decide⟩
  have hprod : ∀ σ : Equiv.Perm (Fin 3),
      shiftedPermIndicator ℝ σ 1 2 * shiftedPermIndicator ℝ σ 2 1 =
        ∏ l : Fin 2, shiftedPermIndicator ℝ σ (i l) (j l).1 := fun _ ↦ by
    rw [Fin.prod_univ_two]; rfl
  simp_rw [hprod]
  rw [integral_prod_shiftedPermIndicator_uniformMeasure i j]; norm_num

/-- On $\mathfrak{S}_3$, the off-diagonal quadratic shifted-indicator moment
$\mathbb{E}[Y_{\sigma, 1, 2} Y_{\sigma, 2, 1}]$ is nonzero. -/
theorem integral_shiftedPermIndicator_three_offDiag_ne_zero
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] :
    ∫ σ, shiftedPermIndicator ℝ σ 1 2 * shiftedPermIndicator ℝ σ 2 1
        ∂Equiv.Perm.uniformMeasure (Fin 3) ≠ 0 := by
  rw [integral_shiftedPermIndicator_three_offDiag_eq]; norm_num

/-- Although each individual quadratic moment equals $-1/6 \ne 0$, their signed $2 \times 2$
determinant contribution
$(-a Y_{\sigma, 1, 1})(-a Y_{\sigma, 2, 2}) - (-a Y_{\sigma, 1, 2})(-a Y_{\sigma, 2, 1})$ cancels
in expectation under `Equiv.Perm.uniformMeasure (Fin 3)`. -/
theorem integral_twoLoop_same_edge_sub_eq_zero
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] (a : ℝ) :
    ∫ σ, ((-a * shiftedPermIndicator ℝ σ 1 1) * (-a * shiftedPermIndicator ℝ σ 2 2) -
        (-a * shiftedPermIndicator ℝ σ 1 2) * (-a * shiftedPermIndicator ℝ σ 2 1))
        ∂Equiv.Perm.uniformMeasure (Fin 3) = 0 := by
  have halg : ∀ σ : Equiv.Perm (Fin 3),
      ((-a * shiftedPermIndicator ℝ σ 1 1) * (-a * shiftedPermIndicator ℝ σ 2 2) -
        (-a * shiftedPermIndicator ℝ σ 1 2) * (-a * shiftedPermIndicator ℝ σ 2 1)) =
      a ^ 2 * (shiftedPermIndicator ℝ σ 1 1 * shiftedPermIndicator ℝ σ 2 2) -
        a ^ 2 * (shiftedPermIndicator ℝ σ 1 2 * shiftedPermIndicator ℝ σ 2 1) := fun _ ↦ by ring
  simp_rw [halg]
  rw [integral_sub (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _), integral_const_mul, integral_const_mul,
    integral_shiftedPermIndicator_three_diag_eq, integral_shiftedPermIndicator_three_offDiag_eq,
    sub_self]

/-- Joint-voltage version of `integral_twoLoop_same_edge_sub_eq_zero` on
`Fin 2 → Equiv.Perm (Fin 3)` for the first loop `0 : Fin 2`. -/
theorem integral_twoLoop_same_edge_sub_uniformOn_eq_zero
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] (a : ℝ) :
    ∫ ν, ((-a * shiftedPermIndicator ℝ (ν 0) 1 1) * (-a * shiftedPermIndicator ℝ (ν 0) 2 2) -
        (-a * shiftedPermIndicator ℝ (ν 0) 1 2) * (-a * shiftedPermIndicator ℝ (ν 0) 2 1))
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Equiv.Perm (Fin 3))) = 0 := by
  rw [TauCeti.Probability.integral_uniformOn_univ]
  let e2 := finTwoArrowEquiv (Equiv.Perm (Fin 3))
  have hsum : (∑ ν : Fin 2 → Equiv.Perm (Fin 3),
      ((-a * shiftedPermIndicator ℝ (ν 0) 1 1) * (-a * shiftedPermIndicator ℝ (ν 0) 2 2) -
        (-a * shiftedPermIndicator ℝ (ν 0) 1 2) * (-a * shiftedPermIndicator ℝ (ν 0) 2 1))) =
      (6 : ℝ) * ∑ σ : Equiv.Perm (Fin 3),
        ((-a * shiftedPermIndicator ℝ σ 1 1) * (-a * shiftedPermIndicator ℝ σ 2 2) -
          (-a * shiftedPermIndicator ℝ σ 1 2) * (-a * shiftedPermIndicator ℝ σ 2 1)) := by
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hfst : ∀ σ₀ σ₁ : Equiv.Perm (Fin 3), e2.symm (σ₀, σ₁) 0 = σ₀ := fun _ _ ↦ rfl
    simp_rw [hfst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; norm_num
  have hzero_perm : (∑ σ : Equiv.Perm (Fin 3),
      ((-a * shiftedPermIndicator ℝ σ 1 1) * (-a * shiftedPermIndicator ℝ σ 2 2) -
        (-a * shiftedPermIndicator ℝ σ 1 2) * (-a * shiftedPermIndicator ℝ σ 2 1))) = 0 := by
    have hint := integral_twoLoop_same_edge_sub_eq_zero (m := m) a
    rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul] at hint
    exact (mul_eq_zero.mp hint).resolve_left (by norm_num)
  rw [hsum, hzero_perm, mul_zero, smul_zero]

/-- Determinant of the deterministic voltage degree matrix of `twoLoopDigraph` at $k$ sheets
equals $(a + b)^{k - 1}$. -/
theorem det_voltageDegreeMatrix_twoLoopDigraph {R : Type*} [CommRing R] (a b : R)
    (k : ℕ) [NeZero k] :
    (voltageDegreeMatrix twoLoopDigraph (twoLoopWeight a b) k).det = (a + b) ^ (k - 1) := by
  rw [det_voltageDegreeMatrix, Fintype.prod_unique, outEdges_twoLoopDigraph, Fin.sum_univ_two,
    twoLoopWeight_zero, twoLoopWeight_one]

/-- Expected determinant of the $k$-sheeted voltage Laplacian of `twoLoopDigraph` with loop weights
`a, b` under uniform edge voltages equals $(a + b)^{k - 1}$ (in particular $(a + b)^2$ for
$k = 3$). -/
theorem integral_det_voltageLaplacianMatrix_twoLoopDigraph {k : ℕ} [NeZero k]
    [MeasurableSpace (Equiv.Perm (Fin k))] [MeasurableSingletonClass (Equiv.Perm (Fin k))]
    (a b : ℝ) :
    ∫ ν, (voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν).det
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Equiv.Perm (Fin k))) =
      (a + b) ^ (k - 1) := by
  rw [integral_det_voltageLaplacianMatrix_uniformOn_eq_det twoLoopDigraph (twoLoopWeight a b),
    det_voltageDegreeMatrix_twoLoopDigraph]

/-- Specialization of `integral_det_voltageLaplacianMatrix_twoLoopDigraph` to $k = 3$: the
expected determinant of the $3$-sheeted voltage Laplacian of `twoLoopDigraph` equals $(a + b)^2$.
-/
theorem integral_det_voltageLaplacianMatrix_twoLoopDigraph_three
    {m : MeasurableSpace (Equiv.Perm (Fin 3))} [@MeasurableSingletonClass _ m] (a b : ℝ) :
    ∫ ν, (voltageLaplacianMatrix twoLoopDigraph (twoLoopWeight a b) ν).det
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 → Equiv.Perm (Fin 3))) =
      (a + b) ^ 2 := by
  simpa using integral_det_voltageLaplacianMatrix_twoLoopDigraph (k := 3) a b

end TwoLoopExample

end Papers.arxiv_2412_12633
