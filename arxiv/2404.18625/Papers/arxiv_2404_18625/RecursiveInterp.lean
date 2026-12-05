module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théodore Cherrière, "Towards topology
   optimization of a hybrid-excited machine using recursive material interpolation",
   arXiv:2404.18625, https://arxiv.org/abs/2404.18625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Wachspress.Basic
public import Papers.arxiv_2404_18625.NeveuTree
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Recursive Material Interpolation and Sensitivity Analysis (`arXiv:2404.18625`)

This module formalizes Section 1 and Section 2 (`Cherriere_SCEE24.tex`, lines 117–189) of
Théodore Cherrière's preprint on recursive multimaterial interpolation for topology optimization:

1. **Single-polytope barycentric interpolation (Eq. (2)) and hypercubic non-monotonicity**:
   `singlePolytopeInterp`, its specialization `wachspressPolytopeInterp` to strictly positively
   convex planar polygons via `Polygon.wachspressCoord`, and the hypercubic $[0,1]^2$ bilinear
   interpolation `hypercubeBilinearInterp` proving failure of diagonal affinity whenever
   $\kappa_{00} + \kappa_{11} \ne \kappa_{10} + \kappa_{01}$.
2. **Recursive tree interpolation (Eq. (3))**: `recursiveInterp`, path product weights
   `neveuPathWeight`, leaf-sum expansion `recursiveInterp_eq_sum_leaves`, partition of unity
   `sum_neveuPathWeight_leaves`, convex-hull containment `recursiveInterp_mem_convexHull`,
   pure-material vertex path reproduction `recursiveInterp_eq_leaf_of_vertex_path`, and depth-1
   reduction `recursiveInterp_depth_one_eq_singlePolytopeInterp`.
3. **State and design sensitivities (`drhoK`, Algorithm 1)**: state Fréchet derivative
   `hasFDerivAt_recursiveInterp_state`, repaired top-down sensitivity evaluator `drhoK`,
   path-weight closed form `drhoK_eq_pathWeight_smul`, single-node and joint `PiLp 2` Fréchet
   derivatives (`hasFDerivAt_recursiveInterp_node`, `hasFDerivAt_recursiveInterp_joint`), and
   chain-rule total design sensitivity `hasFDerivAt_stateObjective_recursiveInterp` for
   state-dependent objectives $f(a(\rho))$ (Eq. (1)).
4. **Algorithm 1 statement discrepancy and concrete witnesses**: proof that the printed Algorithm 1
   node update `printedAlgo1NodeStep` vanishes identically under local partition of unity, a
   concrete depth-1 counterexample `erratum1_printedAlgo1Step_counterexample`, and a depth-2
   hierarchical witness `depthTwoTree_witness`.

## Main declarations

- `Papers.arxiv_2404_18625.singlePolytopeInterp`,
  `Papers.arxiv_2404_18625.wachspressPolytopeInterp`,
  `Papers.arxiv_2404_18625.hypercubeBilinearInterp`,
  `Papers.arxiv_2404_18625.hypercubeBilinearInterp_nonaffine_diagonal`:
  single-polytope barycentric interpolation (Eq. (2)) and $[0,1]^2$ bilinear non-monotonicity.
- `Papers.arxiv_2404_18625.recursiveInterp`, `Papers.arxiv_2404_18625.neveuPathWeight`,
  `Papers.arxiv_2404_18625.recursiveInterp_eq_sum_leaves`,
  `Papers.arxiv_2404_18625.sum_neveuPathWeight_root_leaves`,
  `Papers.arxiv_2404_18625.recursiveInterp_mem_convexHull`,
  `Papers.arxiv_2404_18625.recursiveInterp_eq_leaf_of_vertex_path`,
  `Papers.arxiv_2404_18625.recursiveInterp_depth_one_eq_singlePolytopeInterp`:
  Eq. (3) recursive interpolation and convex-hull / vertex properties.
- `Papers.arxiv_2404_18625.hasFDerivAt_recursiveInterp_state`,
  `Papers.arxiv_2404_18625.drhoK`, `Papers.arxiv_2404_18625.drhoK_eq_pathWeight_smul`,
  `Papers.arxiv_2404_18625.hasFDerivAt_recursiveInterp_node`,
  `Papers.arxiv_2404_18625.hasFDerivAt_recursiveInterp_joint`,
  `Papers.arxiv_2404_18625.hasFDerivAt_stateObjective_recursiveInterp`:
  state sensitivity, repaired Algorithm 1, and total objective design sensitivity.
- `Papers.arxiv_2404_18625.printedAlgo1NodeStep`,
  `Papers.arxiv_2404_18625.printedAlgo1NodeStep_eq_zero`,
  `Papers.arxiv_2404_18625.erratum1_printedAlgo1Step_counterexample`,
  `Papers.arxiv_2404_18625.depthTwoTree_witness`:
  Algorithm 1 discrepancy analysis and concrete witnesses.

## Source correspondence

- Section 1 (`Cherriere_SCEE24.tex`, lines 117–132): `hypercubeBilinearInterp`,
  `hypercubeBilinearInterp_nonaffine_diagonal`, `hasFDerivAt_stateObjective_recursiveInterp`.
- Section 2 (`Cherriere_SCEE24.tex`, lines 138–186):
  - Eq. (2) (`\label{eq:Cherriere:interp}`, lines 138–142): `singlePolytopeInterp`,
    `wachspressPolytopeInterp`.
  - Eq. (3) (`\label{eq:Cherriere:recursiveInterp}`, lines 159–167): `recursiveInterp`,
    `recursiveInterp_leaf`, `recursiveInterp_internal`, `recursiveInterp_eq_sum_leaves`,
    `recursiveInterp_mem_convexHull`.
  - State derivative (`lines 169–170`): `hasFDerivAt_recursiveInterp_state`.
  - Algorithm 1 (`\label{algo:Cherriere:RhoDerivative}`, lines 172–186): `drhoK`,
    `hasFDerivAt_recursiveInterp_node`, `hasFDerivAt_recursiveInterp_joint`.

## Formalization Notes

- Algorithm 1 (`Cherriere_SCEE24.tex`, line 181): the
  printed node assignment writes
  $k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_l(a, \rho)\, \mathrm{d}\omega_i / \mathrm{d}\rho_l$
  with the parent interpolation $\tilde{\kappa}_l(a, \rho)$ in place of the child interpolation
  $\tilde{\kappa}_i(a, \rho)$. Since $\tilde{\kappa}_l(a, \rho)$ is independent of $i$ and the
  shape functions $\omega_i$ partition unity ($\sum_{i \in \mathcal{C}(l)} \omega_i = 1$), the
  sum of their derivatives vanishes, making the printed assignment identically zero
  (`printedAlgo1NodeStep_eq_zero`, witnessed on a concrete two-material tree in
  `erratum1_printedAlgo1Step_counterexample`). Replacing $\tilde{\kappa}_l$ by $\tilde{\kappa}_i$
  yields `drhoK`, which computes the true partial and joint Fréchet derivatives.
-/

@[expose] public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2404_18625

open Finset

/-! ### 1. Single-polytope interpolation (Eq. (2)) and hypercubic non-monotonicity -/

section SinglePolytopeSection

/-- Single-polytope material interpolation (Eq. (2) of Cherrière):
$\tilde{\kappa}(\rho, a) = \sum_{i \in C} \omega_i(\rho)\,\kappa_i(a)$. -/
def singlePolytopeInterp {ι A E V : Type*} [AddCommMonoid V] [Module ℝ V]
    (C : Finset ι) (κ : ι → A → V) (ω : ι → E → ℝ) (a : A) (ρ : E) : V :=
  ∑ i ∈ C, ω i ρ • κ i a

/-- Definitional unfolding of `singlePolytopeInterp`. -/
theorem singlePolytopeInterp_def {ι A E V : Type*} [AddCommMonoid V] [Module ℝ V]
    (C : Finset ι) (κ : ι → A → V) (ω : ι → E → ℝ) (a : A) (ρ : E) :
    singlePolytopeInterp C κ ω a ρ = ∑ i ∈ C, ω i ρ • κ i a := rfl

@[simp, grind =]
theorem singlePolytopeInterp_empty {ι A E V : Type*} [AddCommMonoid V] [Module ℝ V]
    (κ : ι → A → V) (ω : ι → E → ℝ) (a : A) (ρ : E) :
    singlePolytopeInterp (∅ : Finset ι) κ ω a ρ = 0 := by
  simp [singlePolytopeInterp_def]

/-- Single-polytope interpolation (Eq. (2)) instantiated on an oriented convex planar polygon via
Wachspress generalized barycentric coordinates `Polygon.wachspressCoord`. -/
noncomputable def wachspressPolytopeInterp {E A V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    [AddCommMonoid V] [Module ℝ V]
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (poly : Polygon E n)
    (κ : Fin n → A → V) (a : A) (ρ : E) : V :=
  singlePolytopeInterp Finset.univ κ (fun i x ↦ poly.wachspressCoord o i x) a ρ

/-- Definitional unfolding of `wachspressPolytopeInterp`. -/
theorem wachspressPolytopeInterp_def {E A V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    [AddCommMonoid V] [Module ℝ V]
    (o : Orientation ℝ E (Fin 2)) {n : ℕ} (poly : Polygon E n)
    (κ : Fin n → A → V) (a : A) (ρ : E) :
    wachspressPolytopeInterp o poly κ a ρ =
      ∑ i : Fin n, poly.wachspressCoord o i ρ • κ i a := rfl

/-- On a strictly positively convex planar polygon, `wachspressPolytopeInterp` reproduces the
exact candidate material property $\kappa_j(a)$ at every vertex $p_j$. -/
theorem wachspressPolytopeInterp_vertex {E A V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    [AddCommMonoid V] [Module ℝ V]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) (κ : Fin n → A → V) (a : A) (j : Fin n) :
    wachspressPolytopeInterp o poly κ a (poly j) = κ j a := by
  classical
  rw [wachspressPolytopeInterp_def, Finset.sum_eq_single j]
  · rw [poly.wachspressCoord_vertex hconv j j, ite_eq_left rfl, one_smul]
  · intro i _ hij
    rw [poly.wachspressCoord_vertex hconv i j, ite_eq_right hij, zero_smul]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- On a strictly positively convex planar polygon, `wachspressPolytopeInterp` lies in the convex
hull of the vertex material properties $\{\kappa_i(a)\}$ for every $\rho \in \mathrm{conv}(P)$. -/
theorem wachspressPolytopeInterp_mem_convexHull {E A V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    [AddCommGroup V] [Module ℝ V]
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {poly : Polygon E n}
    (hconv : poly.IsStrictlyPosConvex o) (κ : Fin n → A → V) (a : A)
    {ρ : E} (hρ : ρ ∈ poly.hull ℝ) :
    wachspressPolytopeInterp o poly κ a ρ ∈ convexHull ℝ (Set.range fun i ↦ κ i a) := by
  rw [wachspressPolytopeInterp_def]
  have h1 : ∑ i : Fin n, poly.wachspressCoord o i ρ = 1 :=
    poly.sum_wachspressCoord_of_mem_hull hconv hρ
  rw [← Finset.centerMass_eq_of_sum_1 Finset.univ (fun i ↦ κ i a) h1]
  refine Finset.centerMass_mem_convexHull Finset.univ ?_ ?_ ?_
  · intro i _
    exact poly.wachspressCoord_nonneg_of_mem_hull hconv i hρ
  · linarith
  · intro i _
    exact ⟨i, rfl⟩

/-- Standard bilinear interpolation on the two-dimensional hypercube $\mathcal{D} = [0,1]^2$
(Section 1, line 117 and Figure 1): interpolates four corner properties
$\kappa_{00}, \kappa_{10}, \kappa_{01}, \kappa_{11}$ via tensor-product weights
$(1-\rho_1)(1-\rho_2), \rho_1(1-\rho_2), (1-\rho_1)\rho_2, \rho_1\rho_2$. -/
def hypercubeBilinearInterp (κ₀₀ κ₁₀ κ₀₁ κ₁₁ : ℝ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (1 - ρ₁) * (1 - ρ₂) * κ₀₀ + ρ₁ * (1 - ρ₂) * κ₁₀ +
    (1 - ρ₁) * ρ₂ * κ₀₁ + ρ₁ * ρ₂ * κ₁₁

/-- Definitional unfolding of `hypercubeBilinearInterp`. -/
theorem hypercubeBilinearInterp_def (κ₀₀ κ₁₀ κ₀₁ κ₁₁ ρ₁ ρ₂ : ℝ) :
    hypercubeBilinearInterp κ₀₀ κ₁₀ κ₀₁ κ₁₁ ρ₁ ρ₂ =
      (1 - ρ₁) * (1 - ρ₂) * κ₀₀ + ρ₁ * (1 - ρ₂) * κ₁₀ +
        (1 - ρ₁) * ρ₂ * κ₀₁ + ρ₁ * ρ₂ * κ₁₁ := rfl

/-- Along the diagonal $t \mapsto (t, t)$ of $[0,1]^2$, bilinear interpolation introduces the
quadratic curvature term $t(1 - t)(\kappa_{00} + \kappa_{11} - \kappa_{10} - \kappa_{01})$, so
it fails to be affine (and can create non-monotonic interior extrema, Figure 1) whenever
$\kappa_{00} + \kappa_{11} \ne \kappa_{10} + \kappa_{01}$. -/
theorem hypercubeBilinearInterp_nonaffine_diagonal (κ₀₀ κ₁₀ κ₀₁ κ₁₁ t : ℝ) :
    hypercubeBilinearInterp κ₀₀ κ₁₀ κ₀₁ κ₁₁ t t - ((1 - t) * κ₀₀ + t * κ₁₁) =
      -t * (1 - t) * (κ₀₀ + κ₁₁ - κ₁₀ - κ₀₁) := by
  rw [hypercubeBilinearInterp_def]
  ring

end SinglePolytopeSection

/-! ### 2. Recursive material interpolation (Eq. (3)) -/

section RecursiveInterpSection

/-- Fuel-indexed auxiliary recursion for Eq. (3) material interpolation on a Neveu tree. -/
def recursiveInterpAux {A V : Type*} [AddCommMonoid V] [Module ℝ V] {E : List ℕ+ → Type*}
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l) :
    ℕ → List ℕ+ → V
  | 0, l => κ l a
  | fuel + 1, l =>
    if (neveuChildren T l).Nonempty then
      ∑ i ∈ neveuChildren T l, ω l i (ρ l) • recursiveInterpAux T κ ω a ρ fuel i
    else
      κ l a

/-- Recursive material interpolation $\tilde{\kappa}_l(a, \rho)$ at node $l$ (Eq. (3) of
Cherrière): equals $\kappa_l(a)$ at a leaf and $\sum_{i \in \mathcal{C}(l)} \omega_i(\rho_l)\,
\tilde{\kappa}_i(a, \rho)$ at an internal node. -/
def recursiveInterp {A V : Type*} [AddCommMonoid V] [Module ℝ V] {E : List ℕ+ → Type*}
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    (l : List ℕ+) : V :=
  recursiveInterpAux T κ ω a ρ (maxNodeLength T + 1 - l.length) l

/-- Definitional unfolding of `recursiveInterp`. -/
theorem recursiveInterp_def {A V : Type*} [AddCommMonoid V] [Module ℝ V] {E : List ℕ+ → Type*}
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    (l : List ℕ+) :
    recursiveInterp T κ ω a ρ l =
      recursiveInterpAux T κ ω a ρ (maxNodeLength T + 1 - l.length) l := rfl

/-- Leaf case of Eq. (3): when $\mathcal{C}(l) = \emptyset$, $\tilde{\kappa}_l(a, \rho) =
\kappa_l(a)$. -/
@[simp, grind =]
theorem recursiveInterp_leaf {A V : Type*} [AddCommMonoid V] [Module ℝ V] {E : List ℕ+ → Type*}
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    {l : List ℕ+} (hleaf : neveuChildren T l = ∅) :
    recursiveInterp T κ ω a ρ l = κ l a := by
  rw [recursiveInterp_def]
  cases h : maxNodeLength T + 1 - l.length with
  | zero => rfl
  | succ fuel => simp [recursiveInterpAux, hleaf]

/-- Internal-node recurrence of Eq. (3): when $\mathcal{C}(l)$ is nonempty,
$\tilde{\kappa}_l(a, \rho) = \sum_{i \in \mathcal{C}(l)} \omega_i(\rho_l)\,
\tilde{\kappa}_i(a, \rho)$. -/
theorem recursiveInterp_internal {A V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : List ℕ+ → Type*} (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    {l : List ℕ+} (hint : (neveuChildren T l).Nonempty) :
    recursiveInterp T κ ω a ρ l =
      ∑ i ∈ neveuChildren T l, ω l i (ρ l) • recursiveInterp T κ ω a ρ i := by
  have hlt : l.length < maxNodeLength T := length_lt_maxNodeLength_of_nonempty hint
  have hfuel : maxNodeLength T + 1 - l.length = (maxNodeLength T - l.length) + 1 := by omega
  rw [recursiveInterp_def, hfuel, recursiveInterpAux, ite_eq_left hint]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlen : i.length = l.length + 1 := length_mem_neveuChildren hi
  have hfuel_i : maxNodeLength T + 1 - i.length = maxNodeLength T - l.length := by omega
  rw [recursiveInterp_def, hfuel_i]

/-- At any internal node, Eq. (3) is Eq. (2) applied to the child interpolations. -/
theorem recursiveInterp_internal_eq_singlePolytopeInterp {A V : Type*} [AddCommMonoid V]
    [Module ℝ V] {E : List ℕ+ → Type*} (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    {l : List ℕ+} (hint : (neveuChildren T l).Nonempty) :
    recursiveInterp T κ ω a ρ l =
      singlePolytopeInterp (neveuChildren T l) (fun i a' ↦ recursiveInterp T κ ω a' ρ i)
        (ω l) a (ρ l) :=
  recursiveInterp_internal T κ ω a ρ hint

/-- In a Neveu tree, `recursiveInterp` depends only on the variables $\rho_m$ at internal nodes
$m \in \mathrm{neveuInternalNodes}\;\mathcal{T}$. -/
theorem recursiveInterp_congr_internal {A V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A)
    {ρ₁ ρ₂ : ∀ l : List ℕ+, E l}
    (hcongr : ∀ m ∈ neveuInternalNodes T, ρ₁ m = ρ₂ m) (l : List ℕ+) :
    recursiveInterp T κ ω a ρ₁ l = recursiveInterp T κ ω a ρ₂ l := by
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hint : (neveuChildren T l).Nonempty
    · rw [recursiveInterp_internal T κ ω a ρ₁ hint, recursiveInterp_internal T κ ω a ρ₂ hint]
      have hl_int : l ∈ neveuInternalNodes T := mem_neveuInternalNodes_of_nonempty hT hint
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hcongr l hl_int, ih i hi]
    · rw [Finset.not_nonempty_iff_eq_empty] at hint
      rw [recursiveInterp_leaf T κ ω a ρ₁ hint, recursiveInterp_leaf T κ ω a ρ₂ hint]

/-- Updating $\rho$ at a node $m$ that is not a descendant of $l$ leaves $\tilde{\kappa}_l(a, \rho)$
unchanged. -/
theorem recursiveInterp_update_of_not_prefix {A V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : List ℕ+ → Type*} (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    {m l : List ℕ+} (x : E m) (hnp : ¬ l <+: m) :
    recursiveInterp T κ ω a (Function.update ρ m x) l = recursiveInterp T κ ω a ρ l := by
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hint : (neveuChildren T l).Nonempty
    · rw [recursiveInterp_internal T κ ω a (Function.update ρ m x) hint,
        recursiveInterp_internal T κ ω a ρ hint]
      have hne : l ≠ m := fun heq ↦ hnp (heq ▸ List.prefix_refl l)
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnp_i : ¬ i <+: m := fun hip ↦ hnp ((prefix_of_mem_neveuChildren hi).trans hip)
      rw [Function.update_of_ne hne, ih i hi hnp_i]
    · rw [Finset.not_nonempty_iff_eq_empty] at hint
      rw [recursiveInterp_leaf T κ ω a (Function.update ρ m x) hint,
        recursiveInterp_leaf T κ ω a ρ hint]

/-- Product of edge weights along a suffix $s$ starting from ancestor $l$ in $\mathcal{T}$. -/
def neveuSuffixWeight {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) :
    List ℕ+ → ℝ
  | [] => 1
  | n :: rest =>
    if l ++ [n] ∈ neveuChildren T l then
      ω l (l ++ [n]) (ρ l) * neveuSuffixWeight T ω ρ (l ++ [n]) rest
    else
      0

/-- Path product weight from ancestor node $l$ to descendant node $u$ in $\mathcal{T}$:
equals $1$ if $l = u$, $0$ if $l$ is not a prefix of $u$, and the product of child shape weights
$\omega_i(\rho_m)$ along the unique tree path from $l$ to $u$ otherwise. -/
def neveuPathWeight {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) (l u : List ℕ+) : ℝ :=
  if l <+: u then neveuSuffixWeight T ω ρ l (u.drop l.length) else 0

/-- Definitional unfolding of `neveuPathWeight`. -/
theorem neveuPathWeight_def {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) (l u : List ℕ+) :
    neveuPathWeight T ω ρ l u =
      if l <+: u then neveuSuffixWeight T ω ρ l (u.drop l.length) else 0 := rfl

@[simp, grind =]
theorem neveuPathWeight_self {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) :
    neveuPathWeight T ω ρ l l = 1 := by
  simp [neveuPathWeight_def, neveuSuffixWeight]

/-- If $l$ is not a prefix of $u$, then `neveuPathWeight T ω ρ l u = 0`. -/
theorem neveuPathWeight_of_not_prefix {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) {l u : List ℕ+}
    (hnp : ¬ l <+: u) :
    neveuPathWeight T ω ρ l u = 0 := by
  rw [neveuPathWeight_def, ite_eq_right hnp]

private lemma neveuPathWeight_append_eq {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) (l s : List ℕ+) :
    neveuPathWeight T ω ρ l (l ++ s) = neveuSuffixWeight T ω ρ l s := by
  rw [neveuPathWeight_def, ite_eq_left ⟨s, rfl⟩, List.drop_left]

private lemma neveuSuffixWeight_append {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) (l s t : List ℕ+) :
    neveuSuffixWeight T ω ρ l (s ++ t) =
      neveuSuffixWeight T ω ρ l s * neveuSuffixWeight T ω ρ (l ++ s) t := by
  induction s generalizing l with
  | nil => simp [neveuSuffixWeight]
  | cons n rest ih =>
    simp only [List.cons_append, neveuSuffixWeight]
    split_ifs with hmem
    · rw [ih (l ++ [n]), mul_assoc, List.append_assoc, List.singleton_append]
    · simp

/-- Multiplicativity of `neveuPathWeight` along prefix chains $l \preceq m \preceq u$. -/
theorem neveuPathWeight_mul {E : List ℕ+ → Type*} (T : Finset (List ℕ+))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) {l m u : List ℕ+}
    (hlm : l <+: m) (hmu : m <+: u) :
    neveuPathWeight T ω ρ l u = neveuPathWeight T ω ρ l m * neveuPathWeight T ω ρ m u := by
  rcases hlm with ⟨s, rfl⟩
  rcases hmu with ⟨t, rfl⟩
  rw [neveuPathWeight_append_eq, neveuPathWeight_append_eq, List.append_assoc,
    neveuPathWeight_append_eq, neveuSuffixWeight_append]

private lemma neveuPathWeight_step_of_mem_neveuChildren {E : List ℕ+ → Type*}
    (T : Finset (List ℕ+)) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l)
    {l i u : List ℕ+} (hi : i ∈ neveuChildren T l) (hiu : i <+: u) :
    neveuPathWeight T ω ρ l u = ω l i (ρ l) * neveuPathWeight T ω ρ i u := by
  rcases mem_neveuChildren_iff.mp hi with ⟨_, n, rfl⟩
  rcases hiu with ⟨rest, rfl⟩
  conv_rhs => rw [neveuPathWeight_append_eq]
  rw [List.append_assoc, List.singleton_append, neveuPathWeight_append_eq,
    neveuSuffixWeight, ite_eq_left hi]

private lemma eq_of_mem_neveuChildren_of_prefix {T : Finset (List ℕ+)} {l i j u : List ℕ+}
    (hi : i ∈ neveuChildren T l) (hj : j ∈ neveuChildren T l)
    (hiu : i <+: u) (hju : j <+: u) : i = j := by
  rcases hiu with ⟨si, rfl⟩
  rcases hju with ⟨sj, hEq⟩
  have hlen : i.length = j.length := by
    rw [length_mem_neveuChildren hi, length_mem_neveuChildren hj]
  have htake := congrArg (List.take i.length) hEq
  rw [List.take_left, hlen, List.take_left] at htake
  exact htake.symm

/-- Recursive expansion of `neveuPathWeight T ω ρ l u` over children of $l$ for any $u \in
\mathcal{T}$ distinct from $l$. -/
theorem neveuPathWeight_eq_sum_children {E : List ℕ+ → Type*} {T : Finset (List ℕ+)}
    (hT : IsNeveuTree T) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l)
    {l u : List ℕ+} (hu : u ∈ T) (hne : u ≠ l) :
    neveuPathWeight T ω ρ l u =
      ∑ i ∈ neveuChildren T l, ω l i (ρ l) * neveuPathWeight T ω ρ i u := by
  by_cases hlu : l <+: u
  · rcases hlu with ⟨s, rfl⟩
    cases s with
    | nil => exact (hne (List.append_nil l)).elim
    | cons n rest =>
      let i₀ : List ℕ+ := l ++ [n]
      have hi₀_mem : i₀ ∈ neveuChildren T l := by
        refine mem_neveuChildren_iff.mpr ⟨?_, ⟨n, rfl⟩⟩
        exact hT.prefix_mem ⟨rest, by simp [i₀]⟩ hu
      have hi₀_pref : i₀ <+: l ++ n :: rest := ⟨rest, by simp [i₀]⟩
      rw [Finset.sum_eq_single i₀]
      · exact neveuPathWeight_step_of_mem_neveuChildren T ω ρ hi₀_mem hi₀_pref
      · intro i hi hne_i
        have hnp : ¬ i <+: l ++ n :: rest := fun hip ↦
          hne_i (eq_of_mem_neveuChildren_of_prefix hi hi₀_mem hip hi₀_pref)
        rw [neveuPathWeight_of_not_prefix T ω ρ hnp, mul_zero]
      · intro hnot
        exact (hnot hi₀_mem).elim
  · rw [neveuPathWeight_of_not_prefix T ω ρ hlu]
    refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
    have hnp : ¬ i <+: u := fun hip ↦ hlu ((prefix_of_mem_neveuChildren hi).trans hip)
    rw [neveuPathWeight_of_not_prefix T ω ρ hnp, mul_zero]

/-- Nonnegativity of `neveuPathWeight` when child weights are nonnegative at every internal
node. -/
theorem neveuPathWeight_nonneg {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l)
    (hnonneg : ∀ m ∈ neveuInternalNodes T, ∀ i ∈ neveuChildren T m, 0 ≤ ω m i (ρ m))
    (l u : List ℕ+) :
    0 ≤ neveuPathWeight T ω ρ l u := by
  rw [neveuPathWeight_def]
  split_ifs with hlu
  · generalize hs : u.drop l.length = s
    clear hs hlu u
    induction s generalizing l with
    | nil => simp [neveuSuffixWeight]
    | cons n rest ih =>
      simp only [neveuSuffixWeight]
      split_ifs with hmem
      · have hl_int : l ∈ neveuInternalNodes T :=
          mem_neveuInternalNodes_of_nonempty hT ⟨l ++ [n], hmem⟩
        exact mul_nonneg (hnonneg l hl_int _ hmem) (ih (l ++ [n]))
      · exact le_rfl
  · exact le_rfl

/-- Leaf expansion of recursive interpolation (Eq. (3)): for any node $l \in \mathcal{T}$ of a
Neveu tree, $\tilde{\kappa}_l(a, \rho)$ equals the path-weighted sum over leaves descending
from $l$. -/
theorem recursiveInterp_eq_sum_leaves {A V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A)
    (ρ : ∀ l : List ℕ+, E l) {l : List ℕ+} (hl : l ∈ T) :
    recursiveInterp T κ ω a ρ l =
      ∑ L ∈ (neveuLeaves T).filter (l <+: ·), neveuPathWeight T ω ρ l L • κ L a := by
  have hsum_all : ∀ l ∈ T, recursiveInterp T κ ω a ρ l =
      ∑ L ∈ neveuLeaves T, neveuPathWeight T ω ρ l L • κ L a := by
    intro l hl
    induction l using neveuInduction T with
    | hstep l ih =>
      by_cases hint : (neveuChildren T l).Nonempty
      · rw [recursiveInterp_internal T κ ω a ρ hint]
        calc
          ∑ i ∈ neveuChildren T l, ω l i (ρ l) • recursiveInterp T κ ω a ρ i
              = ∑ i ∈ neveuChildren T l, ω l i (ρ l) •
                  ∑ L ∈ neveuLeaves T, neveuPathWeight T ω ρ i L • κ L a := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [ih i hi (neveuChildren_subset T l hi)]
          _ = ∑ i ∈ neveuChildren T l, ∑ L ∈ neveuLeaves T,
                  (ω l i (ρ l) * neveuPathWeight T ω ρ i L) • κ L a := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun L _ ↦ ?_
                rw [mul_smul]
          _ = ∑ L ∈ neveuLeaves T,
                  (∑ i ∈ neveuChildren T l, ω l i (ρ l) * neveuPathWeight T ω ρ i L) • κ L a := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun L _ ↦ ?_
                rw [Finset.sum_smul]
          _ = ∑ L ∈ neveuLeaves T, neveuPathWeight T ω ρ l L • κ L a := by
                refine Finset.sum_congr rfl fun L hL ↦ ?_
                have hLT : L ∈ T := neveuLeaves_subset T hL
                have hne : L ≠ l := fun heq ↦ by
                  rcases mem_neveuLeaves_iff.mp hL with ⟨_, hempty⟩
                  rw [heq] at hempty
                  rw [hempty] at hint
                  exact Finset.not_nonempty_empty hint
                rw [← neveuPathWeight_eq_sum_children hT ω ρ hLT hne]
      · rw [Finset.not_nonempty_iff_eq_empty] at hint
        have hl_leaf : l ∈ neveuLeaves T := mem_neveuLeaves_iff.mpr ⟨hl, hint⟩
        rw [recursiveInterp_leaf T κ ω a ρ hint, Finset.sum_eq_single l]
        · simp
        · intro L hL hne
          have hnp : ¬ l <+: L := by
            intro hpref
            rcases hpref with ⟨s, rfl⟩
            cases s with
            | nil => exact hne (List.append_nil l)
            | cons n rest =>
              have hmem : l ++ [n] ∈ neveuChildren T l :=
                mem_neveuChildren_iff.mpr ⟨hT.prefix_mem ⟨rest, by simp⟩ (neveuLeaves_subset T hL),
                  ⟨n, rfl⟩⟩
              rw [hint] at hmem
              exact Finset.notMem_empty _ hmem
          rw [neveuPathWeight_of_not_prefix T ω ρ hnp, zero_smul]
        · intro hnot
          exact (hnot hl_leaf).elim
  rw [hsum_all l hl]
  symm
  refine Finset.sum_filter_of_ne fun L _ hne ↦ ?_
  by_contra hnp
  exact hne (by rw [neveuPathWeight_of_not_prefix T ω ρ hnp, zero_smul])

/-- Root leaf expansion: $\tilde{\kappa}_{\emptyset}(a, \rho) =
\sum_{L \in \mathrm{Leaves}(\mathcal{T})} \mathrm{pathWeight}(\emptyset, L)\,\kappa_L(a)$. -/
theorem recursiveInterp_root_eq_sum_leaves {A V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A)
    (ρ : ∀ l : List ℕ+, E l) :
    recursiveInterp T κ ω a ρ [] =
      ∑ L ∈ neveuLeaves T, neveuPathWeight T ω ρ [] L • κ L a := by
  rw [recursiveInterp_eq_sum_leaves hT κ ω a ρ hT.nil_mem]
  simp

/-- Partition of unity for path weights over leaves descending from any $l \in \mathcal{T}$. -/
theorem sum_neveuPathWeight_leaves {E : List ℕ+ → Type*} {T : Finset (List ℕ+)}
    (hT : IsNeveuTree T) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l)
    (hsum : ∀ m ∈ neveuInternalNodes T, ∑ i ∈ neveuChildren T m, ω m i (ρ m) = 1)
    {l : List ℕ+} (hl : l ∈ T) :
    ∑ L ∈ (neveuLeaves T).filter (l <+: ·), neveuPathWeight T ω ρ l L = 1 := by
  have hone : ∀ u, recursiveInterp T (fun _ (_ : Unit) ↦ (1 : ℝ)) ω () ρ u = 1 := by
    intro u
    induction u using neveuInduction T with
    | hstep u ih =>
      by_cases hint : (neveuChildren T u).Nonempty
      · rw [recursiveInterp_internal T _ ω () ρ hint]
        calc
          ∑ i ∈ neveuChildren T u, ω u i (ρ u) •
              recursiveInterp T (fun _ (_ : Unit) ↦ (1 : ℝ)) ω () ρ i
              = ∑ i ∈ neveuChildren T u, ω u i (ρ u) := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [ih i hi, smul_eq_mul, mul_one]
          _ = 1 := hsum u (mem_neveuInternalNodes_of_nonempty hT hint)
      · rw [Finset.not_nonempty_iff_eq_empty] at hint
        rw [recursiveInterp_leaf T _ ω () ρ hint]
  have hexp := recursiveInterp_eq_sum_leaves hT (fun _ (_ : Unit) ↦ (1 : ℝ)) ω () ρ hl
  rw [hone l] at hexp
  simpa only [smul_eq_mul, mul_one] using hexp.symm

/-- Partition of unity for root-to-leaf path weights across all leaves of $\mathcal{T}$. -/
theorem sum_neveuPathWeight_root_leaves {E : List ℕ+ → Type*} {T : Finset (List ℕ+)}
    (hT : IsNeveuTree T) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l)
    (hsum : ∀ m ∈ neveuInternalNodes T, ∑ i ∈ neveuChildren T m, ω m i (ρ m) = 1) :
    ∑ L ∈ neveuLeaves T, neveuPathWeight T ω ρ [] L = 1 := by
  simpa using sum_neveuPathWeight_leaves hT ω ρ hsum hT.nil_mem

/-- Convex hull containment: whenever internal-node weights are nonnegative and sum to $1$, the
root interpolation $\tilde{\kappa}_{\emptyset}(a, \rho)$ lies in the convex hull of the leaf
material properties $\{\kappa_L(a) \mid L \in \mathrm{Leaves}(\mathcal{T})\}$. -/
theorem recursiveInterp_mem_convexHull {A V : Type*} [AddCommGroup V] [Module ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A)
    (ρ : ∀ l : List ℕ+, E l)
    (hnonneg : ∀ m ∈ neveuInternalNodes T, ∀ i ∈ neveuChildren T m, 0 ≤ ω m i (ρ m))
    (hsum : ∀ m ∈ neveuInternalNodes T, ∑ i ∈ neveuChildren T m, ω m i (ρ m) = 1) :
    recursiveInterp T κ ω a ρ [] ∈
      convexHull ℝ ((fun L ↦ κ L a) '' (neveuLeaves T : Set (List ℕ+))) := by
  rw [recursiveInterp_root_eq_sum_leaves hT κ ω a ρ]
  have h1 : ∑ L ∈ neveuLeaves T, neveuPathWeight T ω ρ [] L = 1 :=
    sum_neveuPathWeight_root_leaves hT ω ρ hsum
  rw [← Finset.centerMass_eq_of_sum_1 (neveuLeaves T) (fun L ↦ κ L a) h1]
  refine Finset.centerMass_mem_convexHull (neveuLeaves T) ?_ ?_ ?_
  · intro L _
    exact neveuPathWeight_nonneg hT ω ρ hnonneg [] L
  · rw [h1]
    exact zero_lt_one
  · intro L hL
    exact ⟨L, Finset.mem_coe.mpr hL, rfl⟩

/-- Pure-material vertex property: if at every ancestor along the path from $l$ to a leaf $L$,
the child weight along $L$ is $1$ and all sibling weights vanish, then $\tilde{\kappa}_l(a, \rho) =
\kappa_L(a)$. -/
theorem recursiveInterp_eq_leaf_of_vertex_path {A V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A)
    (ρ : ∀ l : List ℕ+, E l) {L l : List ℕ+} (hL : L ∈ neveuLeaves T) (hlL : l <+: L)
    (hpath : ∀ ⦃m i : List ℕ+⦄, l <+: m → i ∈ neveuChildren T m → i <+: L → ω m i (ρ m) = 1)
    (hoff : ∀ ⦃m j : List ℕ+⦄, l <+: m → j ∈ neveuChildren T m → ¬ j <+: L → ω m j (ρ m) = 0) :
    recursiveInterp T κ ω a ρ l = κ L a := by
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hint : (neveuChildren T l).Nonempty
    · have hne : l ≠ L := fun heq ↦ by
        rcases mem_neveuLeaves_iff.mp hL with ⟨_, hempty⟩
        rw [heq, hempty] at hint
        exact Finset.not_nonempty_empty hint
      rcases hlL with ⟨s, hs⟩
      cases s with
      | nil => exact (hne (by simpa using hs)).elim
      | cons n rest =>
        let i₀ : List ℕ+ := l ++ [n]
        have hi₀_mem : i₀ ∈ neveuChildren T l :=
          mem_neveuChildren_iff.mpr
            ⟨hT.prefix_mem ⟨rest, by simpa [i₀] using hs⟩ (neveuLeaves_subset T hL), ⟨n, rfl⟩⟩
        have hi₀_pref : i₀ <+: L := ⟨rest, by simpa [i₀] using hs⟩
        rw [recursiveInterp_internal T κ ω a ρ hint, Finset.sum_eq_single i₀]
        · rw [hpath (List.prefix_refl l) hi₀_mem hi₀_pref, one_smul]
          exact ih i₀ hi₀_mem hi₀_pref
            (fun m i hm hi hip ↦ hpath ((prefix_of_mem_neveuChildren hi₀_mem).trans hm) hi hip)
            (fun m j hm hj hnp ↦ hoff ((prefix_of_mem_neveuChildren hi₀_mem).trans hm) hj hnp)
        · intro j hj hne_j
          have hnp : ¬ j <+: L := fun hjp ↦
            hne_j (eq_of_mem_neveuChildren_of_prefix hj hi₀_mem hjp hi₀_pref)
          rw [hoff (List.prefix_refl l) hj hnp, zero_smul]
        · intro hnot
          exact (hnot hi₀_mem).elim
    · rw [Finset.not_nonempty_iff_eq_empty] at hint
      have heq : l = L := by
        rcases hlL with ⟨s, hs⟩
        cases s with
        | nil => simpa using hs
        | cons n rest =>
          have hmem : l ++ [n] ∈ neveuChildren T l :=
            mem_neveuChildren_iff.mpr
              ⟨hT.prefix_mem ⟨rest, by simpa using hs⟩ (neveuLeaves_subset T hL), ⟨n, rfl⟩⟩
          rw [hint] at hmem
          exact (Finset.notMem_empty _ hmem).elim
      rw [recursiveInterp_leaf T κ ω a ρ hint, heq]

/-- Depth-one specialization: if the root has at least one child and every child of the root is a
leaf, then recursive interpolation Eq. (3) at the root reduces to single-polytope interpolation
Eq. (2). -/
theorem recursiveInterp_depth_one_eq_singlePolytopeInterp {A V : Type*} [AddCommMonoid V]
    [Module ℝ V] {E : List ℕ+ → Type*} (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (a : A) (ρ : ∀ l : List ℕ+, E l)
    (hroot : (neveuChildren T []).Nonempty)
    (hdepth1 : ∀ i ∈ neveuChildren T [], neveuChildren T i = ∅) :
    recursiveInterp T κ ω a ρ [] =
      singlePolytopeInterp (neveuChildren T []) κ (ω []) a (ρ []) := by
  rw [recursiveInterp_internal T κ ω a ρ hroot, singlePolytopeInterp_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [recursiveInterp_leaf T κ ω a ρ (hdepth1 i hi)]

end RecursiveInterpSection

/-! ### 3. State derivative, repaired Algorithm 1 (`drhoK`), and objective sensitivity -/

section Derivatives

/-- State Fréchet derivative $\partial_a \tilde{\kappa}_l(a, \rho)$ (Cherrière, line 169):
obtained directly by replacing $\kappa$ with $\partial_a \kappa$ in Eq. (3). -/
theorem hasFDerivAt_recursiveInterp_state {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)}
    (κ : List ℕ+ → A → V) (Dκ : List ℕ+ → (A →L[ℝ] V))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) {a₀ : A}
    (hleaf : ∀ L ∈ neveuLeaves T, HasFDerivAt (fun a ↦ κ L a) (Dκ L) a₀)
    {l : List ℕ+} (hl : l ∈ T) :
    HasFDerivAt (fun a ↦ recursiveInterp T κ ω a ρ l)
      (recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω a₀ ρ l) a₀ := by
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hint : (neveuChildren T l).Nonempty
    · have hsum : HasFDerivAt
          (fun a ↦ ∑ i ∈ neveuChildren T l, ω l i (ρ l) • recursiveInterp T κ ω a ρ i)
          (∑ i ∈ neveuChildren T l,
            ω l i (ρ l) • recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω a₀ ρ i) a₀ :=
        HasFDerivAt.fun_sum fun i hi ↦
          (ih i hi (neveuChildren_subset T l hi)).const_smul (ω l i (ρ l))
      rw [← recursiveInterp_internal T (fun m (_ : A) ↦ Dκ m) ω a₀ ρ hint] at hsum
      refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦ ?_)
      exact recursiveInterp_internal T κ ω a ρ hint
    · rw [Finset.not_nonempty_iff_eq_empty] at hint
      have hL : HasFDerivAt (fun a ↦ κ l a) (Dκ l) a₀ :=
        hleaf l (mem_neveuLeaves_iff.mpr ⟨hl, hint⟩)
      rw [← recursiveInterp_leaf T (fun m (_ : A) ↦ Dκ m) ω a₀ ρ hint] at hL
      refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦ ?_)
      exact recursiveInterp_leaf T κ ω a ρ hint

/-- Leaf-sum formula for the state Fréchet derivative $\partial_a \tilde{\kappa}_l(a, \rho)$. -/
theorem hasFDerivAt_recursiveInterp_state_sum_leaves {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (Dκ : List ℕ+ → (A →L[ℝ] V))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (ρ : ∀ l : List ℕ+, E l) {a₀ : A}
    (hleaf : ∀ L ∈ neveuLeaves T, HasFDerivAt (fun a ↦ κ L a) (Dκ L) a₀)
    {l : List ℕ+} (hl : l ∈ T) :
    HasFDerivAt (fun a ↦ recursiveInterp T κ ω a ρ l)
      (∑ L ∈ (neveuLeaves T).filter (l <+: ·), neveuPathWeight T ω ρ l L • Dκ L) a₀ := by
  simpa only [recursiveInterp_eq_sum_leaves hT (fun m (_ : A) ↦ Dκ m) ω a₀ ρ hl] using
    hasFDerivAt_recursiveInterp_state κ Dκ ω ρ hleaf hl

/-- Fuel-indexed auxiliary recursion for the repaired Algorithm 1 sensitivity evaluator `drhoK`. -/
def drhoKAux {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) :
    ℕ → List ℕ+ → ℝ → ∀ m : List ℕ+, E m →L[ℝ] V
  | 0, l, k, m =>
    if hml : m = l then
      hml ▸ (k • ∑ i ∈ neveuChildren T l, (Dω l i).smulRight (recursiveInterp T κ ω a ρ i))
    else
      0
  | fuel + 1, l, k, m =>
    if hml : m = l then
      hml ▸ (k • ∑ i ∈ neveuChildren T l, (Dω l i).smulRight (recursiveInterp T κ ω a ρ i))
    else
      ∑ i ∈ neveuChildren T l, drhoKAux T κ ω Dω a ρ fuel i (k * ω l i (ρ l)) m

/-- Repaired Algorithm 1 (`drho_k(l, k)` of Cherrière): evaluates the Fréchet derivative operator
$E_m \to_L V$ of $k\,\tilde{\kappa}_l(a, \rho)$ with respect to $\rho_m$, using the child
interpolations $\tilde{\kappa}_i(a, \rho)$ ($i \in \mathcal{C}(l)$) in place of
$\tilde{\kappa}_l$. -/
def drhoK {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) (k : ℝ) (m : List ℕ+) : E m →L[ℝ] V :=
  drhoKAux T κ ω Dω a ρ (maxNodeLength T + 1 - l.length) l k m

/-- Definitional unfolding of `drhoK`. -/
theorem drhoK_def {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) (k : ℝ) (m : List ℕ+) :
    drhoK T κ ω Dω a ρ l k m =
      drhoKAux T κ ω Dω a ρ (maxNodeLength T + 1 - l.length) l k m := rfl

/-- Node evaluation of `drhoK` at the root node `l` of the recursive call. -/
@[simp, grind =]
theorem drhoK_self {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) (k : ℝ) :
    drhoK T κ ω Dω a ρ l k l =
      k • ∑ i ∈ neveuChildren T l, (Dω l i).smulRight (recursiveInterp T κ ω a ρ i) := by
  rw [drhoK_def]
  cases maxNodeLength T + 1 - l.length with
  | zero => simp [drhoKAux]
  | succ fuel => simp [drhoKAux]

/-- Off-node recurrence of `drhoK`: for `m ≠ l`, `drhoK` recurses across all children
`i ∈ neveuChildren T l` with updated weight `k * ω l i (ρ l)`. -/
theorem drhoK_ne {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) {l m : List ℕ+} (k : ℝ) (hne : m ≠ l) :
    drhoK T κ ω Dω a ρ l k m =
      ∑ i ∈ neveuChildren T l, drhoK T κ ω Dω a ρ i (k * ω l i (ρ l)) m := by
  by_cases hint : (neveuChildren T l).Nonempty
  · have hlt : l.length < maxNodeLength T := length_lt_maxNodeLength_of_nonempty hint
    have hfuel : maxNodeLength T + 1 - l.length = (maxNodeLength T - l.length) + 1 := by omega
    rw [drhoK_def, hfuel, drhoKAux, dite_eq_right hne]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlen : i.length = l.length + 1 := length_mem_neveuChildren hi
    have hfuel_i : maxNodeLength T + 1 - i.length = maxNodeLength T - l.length := by omega
    rw [drhoK_def, hfuel_i]
  · rw [Finset.not_nonempty_iff_eq_empty] at hint
    rw [hint, Finset.sum_empty, drhoK_def]
    cases maxNodeLength T + 1 - l.length with
    | zero => simp [drhoKAux, hne]
    | succ fuel => simp [drhoKAux, hne, hint]

/-- Closed-form path-weight representation of repaired Algorithm 1:
`drhoK` at `(l, k, m)` equals `(k * neveuPathWeight T ω ρ l m)` times the local child sum at `m`. -/
theorem drhoK_eq_pathWeight_smul {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) (k : ℝ) (m : List ℕ+) :
    drhoK T κ ω Dω a ρ l k m =
      (k * neveuPathWeight T ω ρ l m) •
        ∑ j ∈ neveuChildren T m, (Dω m j).smulRight (recursiveInterp T κ ω a ρ j) := by
  induction l using neveuInduction T generalizing k with
  | hstep l ih =>
    by_cases hml : m = l
    · subst hml
      simp [drhoK_self]
    · rw [drhoK_ne T κ ω Dω a ρ k hml]
      calc
        ∑ i ∈ neveuChildren T l, drhoK T κ ω Dω a ρ i (k * ω l i (ρ l)) m
            = ∑ i ∈ neveuChildren T l,
                ((k * ω l i (ρ l)) * neveuPathWeight T ω ρ i m) •
                  ∑ j ∈ neveuChildren T m,
                    (Dω m j).smulRight (recursiveInterp T κ ω a ρ j) := by
              refine Finset.sum_congr rfl fun i hi ↦ ih i hi (k * ω l i (ρ l))
        _ = (k * ∑ i ∈ neveuChildren T l, ω l i (ρ l) * neveuPathWeight T ω ρ i m) •
              ∑ j ∈ neveuChildren T m,
                (Dω m j).smulRight (recursiveInterp T κ ω a ρ j) := by
              rw [← Finset.sum_smul]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (k * neveuPathWeight T ω ρ l m) •
              ∑ j ∈ neveuChildren T m,
                (Dω m j).smulRight (recursiveInterp T κ ω a ρ j) := by
              congr 2
              by_cases hlm : l <+: m
              · rcases hlm with ⟨s, rfl⟩
                cases s with
                | nil => exact (hml (List.append_nil l)).elim
                | cons n rest =>
                  let i₀ : List ℕ+ := l ++ [n]
                  have hi₀_pref : i₀ <+: l ++ n :: rest := ⟨rest, by simp [i₀]⟩
                  by_cases hi₀ : i₀ ∈ neveuChildren T l
                  · rw [Finset.sum_eq_single i₀]
                    · exact (neveuPathWeight_step_of_mem_neveuChildren T ω ρ hi₀ hi₀_pref).symm
                    · intro i hi hne_i
                      have hnp : ¬ i <+: l ++ n :: rest := fun hip ↦
                        hne_i (eq_of_mem_neveuChildren_of_prefix hi hi₀ hip hi₀_pref)
                      rw [neveuPathWeight_of_not_prefix T ω ρ hnp, mul_zero]
                    · intro hnot; exact (hnot hi₀).elim
                  · have hpw : neveuPathWeight T ω ρ l (l ++ n :: rest) = 0 := by
                      rw [neveuPathWeight_append_eq, neveuSuffixWeight, ite_eq_right hi₀]
                    rw [hpw]
                    refine Finset.sum_eq_zero fun i hi ↦ ?_
                    have hnp : ¬ i <+: l ++ n :: rest := by
                      intro hip
                      have heq : i = i₀ := by
                        rcases hip with ⟨si, hsi⟩
                        have hlen : i.length = i₀.length := by
                          rw [length_mem_neveuChildren hi]
                          simp [i₀]
                        have htake := congrArg (List.take i.length) hsi
                        rw [List.take_left, hlen, show l ++ n :: rest = i₀ ++ rest by simp [i₀],
                          List.take_left] at htake
                        exact htake
                      exact hi₀ (heq ▸ hi)
                    rw [neveuPathWeight_of_not_prefix T ω ρ hnp, mul_zero]
              · rw [neveuPathWeight_of_not_prefix T ω ρ hlm]
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                have hnp : ¬ i <+: m := fun hip ↦ hlm ((prefix_of_mem_neveuChildren hi).trans hip)
                rw [neveuPathWeight_of_not_prefix T ω ρ hnp, mul_zero]

/-- Scalar homogeneity of `drhoK` in the accumulator weight $k$. -/
theorem drhoK_smul_k {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) (l : List ℕ+) (c k : ℝ) (m : List ℕ+) :
    drhoK T κ ω Dω a ρ l (c * k) m = c • drhoK T κ ω Dω a ρ l k m := by
  rw [drhoK_eq_pathWeight_smul, drhoK_eq_pathWeight_smul, mul_assoc, mul_smul]

/-- Single-node Fréchet derivative of $\tilde{\kappa}_l(a, \rho)$ with respect to $\rho_m$,
computed by repaired Algorithm 1 `drhoK T κ ω Dω a ρ l 1 m`. -/
theorem hasFDerivAt_recursiveInterp_node {A V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    (T : Finset (List ℕ+)) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (ρ : ∀ l : List ℕ+, E l) {m : List ℕ+}
    (hω : ∀ i ∈ neveuChildren T m, HasFDerivAt (ω m i) (Dω m i) (ρ m)) (l : List ℕ+) :
    HasFDerivAt (fun x : E m ↦ recursiveInterp T κ ω a (Function.update ρ m x) l)
      (drhoK T κ ω Dω a ρ l 1 m) (ρ m) := by
  classical
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hint : (neveuChildren T l).Nonempty
    · by_cases hlm : l = m
      · subst hlm
        have hsum : HasFDerivAt
            (fun x ↦ ∑ i ∈ neveuChildren T l,
              ω l i x • recursiveInterp T κ ω a ρ i)
            (∑ i ∈ neveuChildren T l,
              (Dω l i).smulRight (recursiveInterp T κ ω a ρ i)) (ρ l) :=
          HasFDerivAt.fun_sum fun i hi ↦
            (hω i hi).smul_const (recursiveInterp T κ ω a ρ i)
        rw [← one_smul ℝ (∑ i ∈ neveuChildren T l, _), ← drhoK_self T κ ω Dω a ρ l 1] at hsum
        refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [recursiveInterp_internal T κ ω a (Function.update ρ l x) hint]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hnp : ¬ i <+: l := not_prefix_of_mem_neveuChildren hi
        rw [Function.update_self, recursiveInterp_update_of_not_prefix T κ ω a ρ x hnp]
      · have hne : m ≠ l := Ne.symm hlm
        have hsum : HasFDerivAt
            (fun x ↦ ∑ i ∈ neveuChildren T l,
              ω l i (ρ l) • recursiveInterp T κ ω a (Function.update ρ m x) i)
            (∑ i ∈ neveuChildren T l,
              ω l i (ρ l) • drhoK T κ ω Dω a ρ i 1 m) (ρ m) :=
          HasFDerivAt.fun_sum fun i hi ↦ (ih i hi).const_smul (ω l i (ρ l))
        have hderiv : (∑ i ∈ neveuChildren T l, ω l i (ρ l) • drhoK T κ ω Dω a ρ i 1 m) =
            drhoK T κ ω Dω a ρ l 1 m := by
          rw [drhoK_ne T κ ω Dω a ρ 1 hne]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← drhoK_smul_k T κ ω Dω a ρ i (ω l i (ρ l)) 1 m, mul_one, one_mul]
        rw [hderiv] at hsum
        refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [recursiveInterp_internal T κ ω a (Function.update ρ m x) hint]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Function.update_of_ne hlm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hint
      have hderiv : drhoK T κ ω Dω a ρ l 1 m = 0 := by
        by_cases hml : m = l
        · subst hml; simp [drhoK_self, hint]
        · rw [drhoK_ne T κ ω Dω a ρ 1 hml, hint, Finset.sum_empty]
      rw [hderiv]
      refine (hasFDerivAt_const (κ l a) (ρ m)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)
      exact recursiveInterp_leaf T κ ω a (Function.update ρ m x) hint

/-- Joint Fréchet derivative of $\tilde{\kappa}_l(a, \rho)$ with respect to the disassociated
`PiLp 2` optimization vector across all internal nodes of $\mathcal{T}$. -/
theorem hasFDerivAt_recursiveInterp_joint {A V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    {T : Finset (List ℕ+)} (hT : IsNeveuTree T) (κ : List ℕ+ → A → V)
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : A) (x₀ : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1))
    (hω : ∀ m : neveuInternalNodes T, ∀ i ∈ neveuChildren T m.1,
      HasFDerivAt (ω m.1 i) (Dω m.1 i) (x₀ m))
    (l : List ℕ+) :
    HasFDerivAt (fun x ↦ recursiveInterp T κ ω a (expandNeveuVars T x) l)
      (∑ m : neveuInternalNodes T,
        (drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1).comp
          (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))
      x₀ := by
  classical
  induction l using neveuInduction T with
  | hstep l ih =>
    by_cases hint : (neveuChildren T l).Nonempty
    · have hl_int : l ∈ neveuInternalNodes T := mem_neveuInternalNodes_of_nonempty hT hint
      let l₀ : neveuInternalNodes T := ⟨l, hl_int⟩
      have hterm : ∀ i ∈ neveuChildren T l,
          HasFDerivAt
            (fun x ↦ ω l i (x l₀) • recursiveInterp T κ ω a (expandNeveuVars T x) i)
            (ω l i (x₀ l₀) •
              (∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω a (expandNeveuVars T x₀) i 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) +
              ((Dω l i).comp (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀)).smulRight
                (recursiveInterp T κ ω a (expandNeveuVars T x₀) i))
            x₀ := by
        intro i hi
        have hproj : HasFDerivAt (fun x : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) ↦ x l₀)
            (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀) x₀ :=
          PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ l₀
        exact ((hω l₀ i hi).comp x₀ hproj).fun_smul (ih i hi)
      have hsum := HasFDerivAt.fun_sum hterm
      have hfun_eq : (fun x ↦ recursiveInterp T κ ω a (expandNeveuVars T x) l) =
          (fun x ↦ ∑ i ∈ neveuChildren T l,
            ω l i (x l₀) • recursiveInterp T κ ω a (expandNeveuVars T x) i) := by
        funext x
        rw [recursiveInterp_internal T κ ω a (expandNeveuVars T x) hint]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [expandNeveuVars_of_mem x hl_int]
      have hderiv_eq :
          (∑ i ∈ neveuChildren T l,
            (ω l i (x₀ l₀) •
              (∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω a (expandNeveuVars T x₀) i 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) +
              ((Dω l i).comp (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀)).smulRight
                (recursiveInterp T κ ω a (expandNeveuVars T x₀) i))) =
          ∑ m : neveuInternalNodes T,
            (drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1).comp
              (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m) := by
        ext dx
        simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, Finset.sum_add_distrib]
        have hpart1 :
            (∑ i ∈ neveuChildren T l, ω l i (x₀ l₀) •
              ∑ m : neveuInternalNodes T,
                drhoK T κ ω Dω a (expandNeveuVars T x₀) i 1 m.1 (dx m)) =
            ∑ m : neveuInternalNodes T,
              (if m = l₀ then (0 : V) else
                drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1 (dx m)) := by
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : m = l₀
          · subst hm
            rw [ite_eq_left rfl]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hnp : ¬ i <+: l₀.1 := not_prefix_of_mem_neveuChildren hi
            rw [drhoK_eq_pathWeight_smul, neveuPathWeight_of_not_prefix T ω _ hnp, mul_zero,
              zero_smul, zero_apply, smul_zero]
          · rw [ite_eq_right hm]
            have hne : m.1 ≠ l := fun h ↦ hm (Subtype.ext h)
            rw [drhoK_ne T κ ω Dω a (expandNeveuVars T x₀) 1 hne, sum_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [expandNeveuVars_of_mem x₀ hl_int, one_mul, ← smul_apply,
              ← drhoK_smul_k T κ ω Dω a (expandNeveuVars T x₀) i (ω l i (x₀ l₀)) 1 m.1,
              mul_one]
        have hpart2 :
            (∑ i ∈ neveuChildren T l, Dω l i (dx l₀) •
              recursiveInterp T κ ω a (expandNeveuVars T x₀) i) =
            drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 l₀.1 (dx l₀) := by
          rw [drhoK_self, one_smul, sum_apply]
          rfl
        rw [hpart1, hpart2, ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
        have herase :
            (∑ m ∈ Finset.univ.erase l₀,
              if m = l₀ then (0 : V) else
                drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1 (dx m)) =
            ∑ m ∈ Finset.univ.erase l₀,
              drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1 (dx m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hm)]
        rw [ite_eq_left rfl, zero_add, herase, add_comm]
        exact Finset.add_sum_erase Finset.univ
          (fun m : neveuInternalNodes T ↦
            drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1 (dx m))
          (Finset.mem_univ l₀)
      rw [← hfun_eq, hderiv_eq] at hsum
      exact hsum
    · rw [Finset.not_nonempty_iff_eq_empty] at hint
      have hfun_const : (fun x ↦ recursiveInterp T κ ω a (expandNeveuVars T x) l) =
          fun _ ↦ κ l a := by
        funext x
        exact recursiveInterp_leaf T κ ω a (expandNeveuVars T x) hint
      have hderiv_zero :
          (∑ m : neveuInternalNodes T,
            (drhoK T κ ω Dω a (expandNeveuVars T x₀) l 1 m.1).comp
              (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : m.1 ≠ l := fun heq ↦ by
          rcases mem_neveuInternalNodes_iff.mp m.2 with ⟨_, hmne⟩
          rw [heq, hint] at hmne
          exact Finset.not_nonempty_empty hmne
        rw [drhoK_ne T κ ω Dω a (expandNeveuVars T x₀) 1 hne, hint, Finset.sum_empty,
          ContinuousLinearMap.zero_comp]
      rw [hfun_const, hderiv_zero]
      exact hasFDerivAt_const (κ l a) x₀

/-- Chain-rule design sensitivity for a topology-optimization objective $x \mapsto f(a(x))$
(Eq. (1), line 128) mediated through the root recursive material property
$\tilde{\kappa}_{\emptyset}(a(x), \rho(x))$: composes the state Fréchet derivative
`hasFDerivAt_recursiveInterp_state` and the design Fréchet derivative
`hasFDerivAt_recursiveInterp_joint` via `drhoK`. -/
theorem hasFDerivAt_stateObjective_recursiveInterp {A V W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {E : List ℕ+ → Type*} [∀ l, NormedAddCommGroup (E l)] [∀ l, NormedSpace ℝ (E l)]
    {T : Finset (List ℕ+)} (hT : IsNeveuTree T)
    (κ : List ℕ+ → A → V) (Dκ : List ℕ+ → (A →L[ℝ] V))
    (ω : ∀ l : List ℕ+, List ℕ+ → E l → ℝ) (Dω : ∀ l : List ℕ+, List ℕ+ → (E l →L[ℝ] ℝ))
    (a : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) → A)
    (Da : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) →L[ℝ] A)
    (Φ : V → W) (DΦ : V →L[ℝ] W)
    (x₀ : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1))
    (ha : HasFDerivAt a Da x₀)
    (hleaf : ∀ L ∈ neveuLeaves T, HasFDerivAt (fun s ↦ κ L s) (Dκ L) (a x₀))
    (hω : ∀ m : neveuInternalNodes T, ∀ i ∈ neveuChildren T m.1,
      HasFDerivAt (ω m.1 i) (Dω m.1 i) (x₀ m))
    (hΦ : HasFDerivAt Φ DΦ (recursiveInterp T κ ω (a x₀) (expandNeveuVars T x₀) [])) :
    HasFDerivAt (fun x ↦ Φ (recursiveInterp T κ ω (a x) (expandNeveuVars T x) []))
      (DΦ.comp
        ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) []).comp Da +
          ∑ m : neveuInternalNodes T,
            (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) [] 1 m.1).comp
              (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)))
      x₀ := by
  have hmain : ∀ l ∈ T,
      HasFDerivAt (fun x ↦ recursiveInterp T κ ω (a x) (expandNeveuVars T x) l)
        ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) l).comp Da +
          ∑ m : neveuInternalNodes T,
            (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) l 1 m.1).comp
              (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))
        x₀ := by
    intro l hl
    induction l using neveuInduction T with
    | hstep l ih =>
      by_cases hint : (neveuChildren T l).Nonempty
      · have hl_int : l ∈ neveuInternalNodes T := mem_neveuInternalNodes_of_nonempty hT hint
        let l₀ : neveuInternalNodes T := ⟨l, hl_int⟩
        have hterm : ∀ i ∈ neveuChildren T l,
            HasFDerivAt
              (fun x ↦ ω l i (x l₀) • recursiveInterp T κ ω (a x) (expandNeveuVars T x) i)
              (ω l i (x₀ l₀) •
                ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) i).comp
                    Da +
                  ∑ m : neveuInternalNodes T,
                    (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) i 1 m.1).comp
                      (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) +
                ((Dω l i).comp (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀)).smulRight
                  (recursiveInterp T κ ω (a x₀) (expandNeveuVars T x₀) i))
              x₀ := by
          intro i hi
          have hproj : HasFDerivAt
              (fun x : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) ↦ x l₀)
              (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀) x₀ :=
            PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ l₀
          exact ((hω l₀ i hi).comp x₀ hproj).fun_smul (ih i hi (neveuChildren_subset T l hi))
        have hsum := HasFDerivAt.fun_sum hterm
        have hfun_eq : (fun x ↦ recursiveInterp T κ ω (a x) (expandNeveuVars T x) l) =
            (fun x ↦ ∑ i ∈ neveuChildren T l,
              ω l i (x l₀) • recursiveInterp T κ ω (a x) (expandNeveuVars T x) i) := by
          funext x
          rw [recursiveInterp_internal T κ ω (a x) (expandNeveuVars T x) hint]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [expandNeveuVars_of_mem x hl_int]
        have hjoint_l := hasFDerivAt_recursiveInterp_joint hT κ ω Dω (a x₀) x₀ hω l
        have hjoint_i : ∀ i ∈ neveuChildren T l,
            HasFDerivAt (fun x ↦ recursiveInterp T κ ω (a x₀) (expandNeveuVars T x) i)
              (∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) i 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m))
              x₀ :=
          fun i _ ↦ hasFDerivAt_recursiveInterp_joint hT κ ω Dω (a x₀) x₀ hω i
        have hjoint_sum : HasFDerivAt
            (fun x ↦ ∑ i ∈ neveuChildren T l,
              ω l i (x l₀) • recursiveInterp T κ ω (a x₀) (expandNeveuVars T x) i)
            (∑ i ∈ neveuChildren T l,
              (ω l i (x₀ l₀) •
                (∑ m : neveuInternalNodes T,
                  (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) i 1 m.1).comp
                    (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) +
                ((Dω l i).comp (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀)).smulRight
                  (recursiveInterp T κ ω (a x₀) (expandNeveuVars T x₀) i)))
            x₀ := by
          refine HasFDerivAt.fun_sum fun i hi ↦ ?_
          have hproj : HasFDerivAt
              (fun x : PiLp 2 (fun m : neveuInternalNodes T ↦ E m.1) ↦ x l₀)
              (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀) x₀ :=
            PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ l₀
          exact ((hω l₀ i hi).comp x₀ hproj).fun_smul (hjoint_i i hi)
        have hjoint_fun : (fun x ↦ recursiveInterp T κ ω (a x₀) (expandNeveuVars T x) l) =
            (fun x ↦ ∑ i ∈ neveuChildren T l,
              ω l i (x l₀) • recursiveInterp T κ ω (a x₀) (expandNeveuVars T x) i) := by
          funext x
          rw [recursiveInterp_internal T κ ω (a x₀) (expandNeveuVars T x) hint]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [expandNeveuVars_of_mem x hl_int]
        rw [hjoint_fun] at hjoint_l
        have hdesign_eq := hjoint_sum.unique hjoint_l
        have hstate_eq :
            (∑ i ∈ neveuChildren T l,
              ω l i (x₀ l₀) •
                ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) i).comp
                  Da)) =
            (recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) l).comp
              Da := by
          ext dx
          simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
          rw [recursiveInterp_internal T (fun m (_ : A) ↦ Dκ m) ω (a x₀)
              (expandNeveuVars T x₀) hint, sum_apply, expandNeveuVars_of_mem x₀ hl_int]
          rfl
        have hderiv_all :
            (∑ i ∈ neveuChildren T l,
              (ω l i (x₀ l₀) •
                ((recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) i).comp
                    Da +
                  ∑ m : neveuInternalNodes T,
                    (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) i 1 m.1).comp
                      (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) +
                ((Dω l i).comp (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) l₀)).smulRight
                  (recursiveInterp T κ ω (a x₀) (expandNeveuVars T x₀) i))) =
            (recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) l).comp Da +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) l 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m) := by
          simp_rw [smul_add, Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib] at hdesign_eq
          rw [add_assoc, hdesign_eq, hstate_eq]
        rw [← hfun_eq, hderiv_all] at hsum
        exact hsum
      · rw [Finset.not_nonempty_iff_eq_empty] at hint
        have hfun_leaf : (fun x ↦ recursiveInterp T κ ω (a x) (expandNeveuVars T x) l) =
            fun x ↦ κ l (a x) := by
          funext x
          exact recursiveInterp_leaf T κ ω (a x) (expandNeveuVars T x) hint
        have hderiv_leaf :
            (recursiveInterp T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) l).comp Da +
              ∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) l 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m) =
            (Dκ l).comp Da := by
          rw [recursiveInterp_leaf T (fun m (_ : A) ↦ Dκ m) ω (a x₀) (expandNeveuVars T x₀) hint]
          have hzero :
              (∑ m : neveuInternalNodes T,
                (drhoK T κ ω Dω (a x₀) (expandNeveuVars T x₀) l 1 m.1).comp
                  (PiLp.proj 2 (fun m : neveuInternalNodes T ↦ E m.1) m)) = 0 := by
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            have hne : m.1 ≠ l := fun heq ↦ by
              rcases mem_neveuInternalNodes_iff.mp m.2 with ⟨_, hmne⟩
              rw [heq, hint] at hmne
              exact Finset.not_nonempty_empty hmne
            rw [drhoK_ne T κ ω Dω (a x₀) (expandNeveuVars T x₀) 1 hne, hint, Finset.sum_empty,
              ContinuousLinearMap.zero_comp]
          rw [hzero, add_zero]
        rw [hfun_leaf, hderiv_leaf]
        exact (hleaf l (mem_neveuLeaves_iff.mpr ⟨hl, hint⟩)).comp x₀ ha
  exact hΦ.comp x₀ (hmain [] hT.nil_mem)

end Derivatives

end Papers.arxiv_2404_18625
