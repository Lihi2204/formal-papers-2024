module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar, "When are
   Lossy Energy Storage Optimization Models Convex?", arXiv:2403.14010 (v2),
   https://arxiv.org/abs/2403.14010. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14010.Defs
public import Papers.arxiv_2403_14010.Dynamics
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.IntegerProgramming.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Topology.Order.Basic

/-!
# Polyhedral Characterization of Feasible Energy Profiles and Problem Reformulation

Formalization of Theorem 2 (`thm:xset`) and the exact optimization equivalence between the
original power-profile formulation and the energy-profile reformulation from Section III of
Al Taha and Bitar (`arXiv:2403.14010v2`).

## Main declarations

* `Papers.«arxiv-2403.14010».feasibleEnergySet_eq_halfspaceEnergySet`: equivalence of the
  feasible energy profile set $\mathbb{X}$ and its linear half-space representation (Eq. `(8)`).
* `Papers.«arxiv-2403.14010».halfspaceEnergySet_eq_matrixHalfspacePolyhedron`,
  `Papers.«arxiv-2403.14010».isConvexPolyhedron_halfspaceEnergySet`,
  `Papers.«arxiv-2403.14010».isConvexPolyhedron_feasibleEnergySet`,
  `Papers.«arxiv-2403.14010».convex_feasibleEnergySet`,
  `Papers.«arxiv-2403.14010».isCompact_feasibleEnergySet`,
  `Papers.«arxiv-2403.14010».isCompactPolyhedron_feasibleEnergySet`,
  `Papers.«arxiv-2403.14010».isPolytope_feasibleEnergySet`: convex polyhedron, convexity,
  compactness, and polytope structure of $\mathbb{X}$ (Theorem 2).
* `Papers.«arxiv-2403.14010».mem_feasiblePowerSet_iff_mem_feasibleEnergySet`,
  `Papers.«arxiv-2403.14010».mem_feasibleEnergySet_iff_mem_feasiblePowerSet`,
  `Papers.«arxiv-2403.14010».image_feasiblePowerSet_eq`,
  `Papers.«arxiv-2403.14010».image_feasibleEnergySet_eq`,
  `Papers.«arxiv-2403.14010».feasiblePowerEnergyEquiv`: bijection $\mathbb{U} \simeq \mathbb{X}$
  induced by $\phi$ and $\phi^{-1}$.
* `Papers.«arxiv-2403.14010».sInf_image_feasiblePowerSet_eq`,
  `Papers.«arxiv-2403.14010».isMinOn_feasiblePowerSet_iff`,
  `Papers.«arxiv-2403.14010».isMinOn_feasibleEnergySet_iff`: equality of optimal values and
  bijective correspondence of global minimizers between Eqs. `(4)` and `(9)`.
* `Papers.«arxiv-2403.14010».isCompactPolyhedron_feasibleEnergySet_fig1`: non-vacuity and
  compact polyhedron witness on the two-period Figure 1 benchmark parameters.

## Source correspondence

* Source: Feras Al Taha and Eilyan Bitar, *When are Lossy Energy Storage Optimization Models
  Convex?*, `arXiv:2403.14010v2`, Section III (`Reformulation.tex`, lines `33`–`64`).
* Equations `(4)`, `(7)`–`(9)` (`eq:opt`, `eq:xset`, `eq:xset_cvx`, `eq:opt_reform`), Theorem 2
  (`thm:xset`), and Figure 1(b) (`fig:xset`).
-/

public section

namespace Papers.arxiv_2403_14010

open scoped Matrix

noncomputable section

/-! ### Scalar efficiency inequality equivalences -/

private theorem scalarEffInv_le_iff {ηc ηd v uMax : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (huMax : 0 ≤ uMax) :
    (1 / ηc) * max 0 v + ηd * min 0 v ≤ uMax ↔ v ≤ ηc * uMax := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_right hv, min_eq_left hv, mul_zero, add_zero, one_div_mul_eq_div,
      div_le_iff₀ hηc, mul_comm]
  · rw [max_eq_left hv, min_eq_right hv, mul_zero, zero_add]
    have h1 : ηd * v ≤ uMax :=
      le_trans (mul_nonpos_of_nonneg_of_nonpos hηd.le hv) huMax
    have h2 : v ≤ ηc * uMax :=
      le_trans hv (mul_nonneg hηc.le huMax)
    exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩

private theorem le_scalarEffInv_iff {ηc ηd v uMin : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) (huMin : 0 ≤ uMin) :
    -uMin ≤ (1 / ηc) * max 0 v + ηd * min 0 v ↔ -(1 / ηd) * uMin ≤ v := by
  rcases le_total 0 v with hv | hv
  · rw [max_eq_right hv, min_eq_left hv, mul_zero, add_zero]
    have h1 : -uMin ≤ (1 / ηc) * v :=
      le_trans (neg_nonpos.mpr huMin) (mul_nonneg (one_div_nonneg.mpr hηc.le) hv)
    have h2 : -(1 / ηd) * uMin ≤ v :=
      le_trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hηd.le)) huMin) hv
    exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · rw [max_eq_left hv, min_eq_right hv, mul_zero, zero_add]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hηd.le)
      calc
        -(1 / ηd) * uMin = (1 / ηd) * -uMin := by ring
        _ ≤ (1 / ηd) * (ηd * v) := hmul
        _ = v := by rw [← mul_assoc, one_div_mul_cancel hηd.ne', one_mul]
    · have hmul := mul_le_mul_of_nonneg_left h hηd.le
      calc
        -uMin = ηd * (-(1 / ηd) * uMin) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_one_div_cancel hηd.ne', one_mul]
        _ ≤ ηd * v := hmul

/-! ### Half-space and polyhedral characterization of $\mathbb{X}$ (Theorem 2) -/

/-- Equivalence between the feasible energy profile set $\mathbb{X}$ and its linear
half-space representation (Theorem 2, Eq. `(8)`):
$$\mathbb{X} = \left\{x \in \mathbb{R}^T \,\middle|\,
-\frac{1}{\eta^d}\underline{u} \preceq A^{-1}(x - b) \preceq \eta^c\overline{u},\
\underline{x} \preceq x \preceq \overline{x}\right\}.$$ -/
theorem feasibleEnergySet_eq_halfspaceEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax) :
    feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax =
      halfspaceEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax := by
  ext x
  simp only [mem_feasibleEnergySet_iff, mem_halfspaceEnergySet_iff, Pi.le_def, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, energyToPower_apply]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact forall_congr' fun i ↦ le_scalarEffInv_iff hηc hηd (huMin i)
  · exact forall_congr' fun i ↦ scalarEffInv_le_iff hηc hηd (huMax i)

private def energyHalfspaceMatrix {T : ℕ} (Δ lam : ℝ) : Matrix (Fin 4 × Fin T) (Fin T) ℝ :=
  Matrix.of fun p j ↦
    match p.1 with
    | 0 => -storageMatrixInv T Δ lam p.2 j
    | 1 => storageMatrixInv T Δ lam p.2 j
    | 2 => -(1 : Matrix (Fin T) (Fin T) ℝ) p.2 j
    | 3 => (1 : Matrix (Fin T) (Fin T) ℝ) p.2 j

private def energyHalfspaceRhs {T : ℕ} (Δ ηc ηd lam x0 : ℝ)
    (xMin xMax uMin uMax : Fin T → ℝ) : Fin 4 × Fin T → ℝ :=
  fun p ↦
    match p.1 with
    | 0 => (1 / ηd) * uMin p.2 - (storageMatrixInv T Δ lam *ᵥ storageOffset T lam x0) p.2
    | 1 => ηc * uMax p.2 + (storageMatrixInv T Δ lam *ᵥ storageOffset T lam x0) p.2
    | 2 => -xMin p.2
    | 3 => xMax p.2

/-- Explicit matrix half-space presentation $\{x \in \mathbb{R}^T \mid M x \le d\}$ of
`halfspaceEnergySet` with $4T$ linear inequalities. -/
theorem halfspaceEnergySet_eq_matrixHalfspacePolyhedron {T : ℕ}
    (Δ ηc ηd lam x0 : ℝ) (xMin xMax uMin uMax : Fin T → ℝ) :
    ∃ (M : Matrix (Fin 4 × Fin T) (Fin T) ℝ) (rhs : Fin 4 × Fin T → ℝ),
      halfspaceEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax = M.halfspacePolyhedron rhs := by
  refine ⟨energyHalfspaceMatrix Δ lam, energyHalfspaceRhs Δ ηc ηd lam x0 xMin xMax uMin uMax, ?_⟩
  ext x
  rw [mem_halfspaceEnergySet_iff, Matrix.mem_halfspacePolyhedron_iff]
  simp only [Pi.le_def, Prod.forall, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_sub, Pi.sub_apply]
  have hrow0 (i : Fin T) :
      (energyHalfspaceMatrix Δ lam *ᵥ x) (0, i) =
        -(storageMatrixInv T Δ lam *ᵥ x) i := by
    simp [energyHalfspaceMatrix, Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  have hrow1 (i : Fin T) :
      (energyHalfspaceMatrix Δ lam *ᵥ x) (1, i) =
        (storageMatrixInv T Δ lam *ᵥ x) i := by
    simp [energyHalfspaceMatrix, Matrix.mulVec, dotProduct]
  have hrow2 (i : Fin T) :
      (energyHalfspaceMatrix Δ lam *ᵥ x) (2, i) = -x i := by
    have hmul : (-(1 : Matrix (Fin T) (Fin T) ℝ) *ᵥ x) i = -x i := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
    simpa [energyHalfspaceMatrix, Matrix.mulVec, dotProduct] using hmul
  have hrow3 (i : Fin T) :
      (energyHalfspaceMatrix Δ lam *ᵥ x) (3, i) = x i := by
    have hmul : ((1 : Matrix (Fin T) (Fin T) ℝ) *ᵥ x) i = x i := by
      rw [Matrix.one_mulVec]
    simpa [energyHalfspaceMatrix, Matrix.mulVec, dotProduct] using hmul
  refine ⟨fun ⟨h1, h2, h3, h4⟩ k i ↦ ?_,
    fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · match k with
    | 0 => have hk := h1 i; simp only [hrow0, energyHalfspaceRhs]; linarith
    | 1 => have hk := h2 i; simp only [hrow1, energyHalfspaceRhs]; linarith
    | 2 => have hk := h3 i; simp only [hrow2, energyHalfspaceRhs]; linarith
    | 3 => have hk := h4 i; simp only [hrow3, energyHalfspaceRhs]; linarith
  · have hk := h 0 i; simp only [hrow0, energyHalfspaceRhs] at hk; linarith
  · have hk := h 1 i; simp only [hrow1, energyHalfspaceRhs] at hk; linarith
  · have hk := h 2 i; simp only [hrow2, energyHalfspaceRhs] at hk; linarith
  · have hk := h 3 i; simp only [hrow3, energyHalfspaceRhs] at hk; linarith

private theorem isConvexPolyhedron_matrixHalfspacePolyhedron {m n : Type*}
    [Finite m] [Fintype n] (M : Matrix m n ℝ) (rhs : m → ℝ) :
    TauCeti.IsConvexPolyhedron (M.halfspacePolyhedron rhs) := by
  let ℓ (i : m) : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, M i j • ContinuousLinearMap.proj j
  let g (i : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
    (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) (rhs i)
  have heq : M.halfspacePolyhedron rhs = {x : n → ℝ | ∀ i : m, g i x ≤ 0} := by
    ext x
    simp [g, ℓ, Pi.le_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The half-space energy set is a convex polyhedron in $\mathbb{R}^T$. -/
theorem isConvexPolyhedron_halfspaceEnergySet {T : ℕ}
    (Δ ηc ηd lam x0 : ℝ) (xMin xMax uMin uMax : Fin T → ℝ) :
    TauCeti.IsConvexPolyhedron (halfspaceEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) := by
  obtain ⟨M, rhs, hM⟩ :=
    halfspaceEnergySet_eq_matrixHalfspacePolyhedron Δ ηc ηd lam x0 xMin xMax uMin uMax
  rw [hM]
  exact isConvexPolyhedron_matrixHalfspacePolyhedron M rhs

/-- The feasible energy profile set $\mathbb{X}$ is a convex polyhedron whenever
$\eta^c, \eta^d > 0$ and $\underline{u}, \overline{u} \succeq 0$ (Theorem 2). -/
theorem isConvexPolyhedron_feasibleEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax) :
    TauCeti.IsConvexPolyhedron (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) := by
  rw [feasibleEnergySet_eq_halfspaceEnergySet hηc hηd huMin huMax]
  exact isConvexPolyhedron_halfspaceEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax

/-- Convexity of the feasible energy profile set $\mathbb{X}$ whenever $\eta^c, \eta^d > 0$ and
$\underline{u}, \overline{u} \succeq 0$ (Theorem 2). -/
theorem convex_feasibleEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax) :
    Convex ℝ (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) :=
  (isConvexPolyhedron_feasibleEnergySet hηc hηd huMin huMax).convex

/-- Compactness of the feasible energy profile set $\mathbb{X}$ whenever $\eta^c, \eta^d > 0$ and
$\underline{u}, \overline{u} \succeq 0$. -/
theorem isCompact_feasibleEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax) :
    IsCompact (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) := by
  have hclosed : IsClosed (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) :=
    (isConvexPolyhedron_feasibleEnergySet hηc hηd huMin huMax).isClosed
  have hsub : feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax ⊆ Set.Icc xMin xMax := by
    intro x hx
    rw [mem_feasibleEnergySet_iff] at hx
    exact ⟨hx.2.2.1, hx.2.2.2⟩
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub

/-- When nonempty, the feasible energy profile set $\mathbb{X}$ is a compact convex polyhedron
whenever $\eta^c, \eta^d > 0$ and $\underline{u}, \overline{u} \succeq 0$. -/
theorem isCompactPolyhedron_feasibleEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax)
    (hne : (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax).Nonempty) :
    Convex.IsCompactPolyhedron (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) :=
  ⟨hne, isCompact_feasibleEnergySet hηc hηd huMin huMax,
    isConvexPolyhedron_feasibleEnergySet hηc hηd huMin huMax⟩

/-- The feasible energy profile set $\mathbb{X}$ is a convex polytope (the convex hull of a
finite set of vertices) whenever $\eta^c, \eta^d > 0$ and $\underline{u}, \overline{u} \succeq 0$
(Theorem 2). -/
theorem isPolytope_feasibleEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    (huMin : 0 ≤ uMin) (huMax : 0 ≤ uMax) :
    Convex.IsPolytope (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) := by
  rcases (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax).eq_empty_or_nonempty with
    hempty | hne
  · rw [hempty]
    exact ⟨∅, by simp⟩
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_feasibleEnergySet hηc hηd huMin huMax hne)).2

/-! ### Exact equivalence of Optimization Problems Eq. `(4)` and Eq. `(9)` -/

/-- A power profile $u$ belongs to $\mathbb{U}$ if and only if $\phi(u)$ belongs to $\mathbb{X}$
when $\Delta \neq 0$ and $\eta^c, \eta^d > 0$. -/
theorem mem_feasiblePowerSet_iff_mem_feasibleEnergySet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax u : Fin T → ℝ} :
    u ∈ feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax ↔
      powerToEnergy Δ ηc ηd lam x0 u ∈ feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax := by
  rw [mem_feasiblePowerSet_iff, mem_feasibleEnergySet_iff,
    energyToPower_left_inv hΔ hηc hηd u]

/-- An energy profile $x$ belongs to $\mathbb{X}$ if and only if $\phi^{-1}(x)$ belongs to
$\mathbb{U}$ when $\Delta \neq 0$ and $\eta^c, \eta^d > 0$. -/
theorem mem_feasibleEnergySet_iff_mem_feasiblePowerSet {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax x : Fin T → ℝ} :
    x ∈ feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax ↔
      energyToPower Δ ηc ηd lam x0 x ∈ feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax := by
  rw [mem_feasibleEnergySet_iff, mem_feasiblePowerSet_iff,
    energyToPower_right_inv hΔ hηc hηd x]

/-- Image identity $\phi(\mathbb{U}) = \mathbb{X}$ when $\Delta \neq 0$ and
$\eta^c, \eta^d > 0$. -/
theorem image_feasiblePowerSet_eq {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (xMin xMax uMin uMax : Fin T → ℝ) :
    powerToEnergy Δ ηc ηd lam x0 '' feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax =
      feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_feasiblePowerSet_iff_mem_feasibleEnergySet hΔ hηc hηd).mp hu
  · exact ⟨energyToPower Δ ηc ηd lam x0 x,
      (mem_feasibleEnergySet_iff_mem_feasiblePowerSet hΔ hηc hηd).mp hx,
      energyToPower_right_inv hΔ hηc hηd x⟩

/-- Inverse image identity $\phi^{-1}(\mathbb{X}) = \mathbb{U}$ when $\Delta \neq 0$ and
$\eta^c, \eta^d > 0$. -/
theorem image_feasibleEnergySet_eq {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (xMin xMax uMin uMax : Fin T → ℝ) :
    energyToPower Δ ηc ηd lam x0 '' feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax =
      feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (mem_feasibleEnergySet_iff_mem_feasiblePowerSet hΔ hηc hηd).mp hx
  · exact ⟨powerToEnergy Δ ηc ηd lam x0 u,
      (mem_feasiblePowerSet_iff_mem_feasibleEnergySet hΔ hηc hηd).mp hu,
      energyToPower_left_inv hΔ hηc hηd u⟩

/-- Bijection $\mathbb{U} \simeq \mathbb{X}$ induced by $\phi$ and $\phi^{-1}$ when
$\Delta \neq 0$ and $\eta^c, \eta^d > 0$. -/
def feasiblePowerEnergyEquiv {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (xMin xMax uMin uMax : Fin T → ℝ) :
    feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax ≃
      feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax where
  toFun u := ⟨powerToEnergy Δ ηc ηd lam x0 u.1,
    (mem_feasiblePowerSet_iff_mem_feasibleEnergySet hΔ hηc hηd).mp u.2⟩
  invFun x := ⟨energyToPower Δ ηc ηd lam x0 x.1,
    (mem_feasibleEnergySet_iff_mem_feasiblePowerSet hΔ hηc hηd).mp x.2⟩
  left_inv u := Subtype.ext (energyToPower_left_inv hΔ hηc hηd u.1)
  right_inv x := Subtype.ext (energyToPower_right_inv hΔ hηc hηd x.1)

@[simp]
theorem feasiblePowerEnergyEquiv_apply {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (xMin xMax uMin uMax : Fin T → ℝ)
    (u : feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax) :
    (feasiblePowerEnergyEquiv hΔ hηc hηd xMin xMax uMin uMax u : Fin T → ℝ) =
      powerToEnergy Δ ηc ηd lam x0 u.1 := by
  simp [feasiblePowerEnergyEquiv]

@[simp]
theorem feasiblePowerEnergyEquiv_symm_apply {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (xMin xMax uMin uMax : Fin T → ℝ)
    (x : feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) :
    ((feasiblePowerEnergyEquiv hΔ hηc hηd xMin xMax uMin uMax).symm x : Fin T → ℝ) =
      energyToPower Δ ηc ηd lam x0 x.1 := by
  simp [feasiblePowerEnergyEquiv]

/-- Equality of optimal values $\inf_{u \in \mathbb{U}} c(u) =
\inf_{x \in \mathbb{X}} (c \circ \phi^{-1})(x)$ between Problems `(4)` and `(9)`. -/
theorem sInf_image_feasiblePowerSet_eq {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) (xMin xMax uMin uMax : Fin T → ℝ)
    (c : (Fin T → ℝ) → ℝ) :
    sInf (c '' feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax) =
      sInf ((c ∘ energyToPower Δ ηc ηd lam x0) ''
        feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) := by
  rw [Set.image_comp, image_feasibleEnergySet_eq hΔ hηc hηd xMin xMax uMin uMax]

/-- A power profile $u$ is a global minimizer of $c$ over $\mathbb{U}$ (Problem `(4)`) if and
only if $\phi(u)$ is a global minimizer of $c \circ \phi^{-1}$ over $\mathbb{X}$
(Problem `(9)`). -/
theorem isMinOn_feasiblePowerSet_iff {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    {c : (Fin T → ℝ) → ℝ} {u : Fin T → ℝ} :
    IsMinOn c (feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax) u ↔
      IsMinOn (c ∘ energyToPower Δ ηc ηd lam x0)
        (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax)
        (powerToEnergy Δ ηc ηd lam x0 u) := by
  refine ⟨fun hmin x hx ↦ ?_, fun hmin u' hu' ↦ ?_⟩
  · simp only [Function.comp_apply, energyToPower_left_inv hΔ hηc hηd u]
    exact hmin ((mem_feasibleEnergySet_iff_mem_feasiblePowerSet hΔ hηc hηd).mp hx)
  · have hstep :
        (c ∘ energyToPower Δ ηc ηd lam x0) (powerToEnergy Δ ηc ηd lam x0 u) ≤
          (c ∘ energyToPower Δ ηc ηd lam x0) (powerToEnergy Δ ηc ηd lam x0 u') :=
      hmin ((mem_feasiblePowerSet_iff_mem_feasibleEnergySet hΔ hηc hηd).mp hu')
    simp only [Function.comp_apply, energyToPower_left_inv hΔ hηc hηd] at hstep
    exact hstep

/-- An energy profile $x$ is a global minimizer of $c \circ \phi^{-1}$ over $\mathbb{X}$
(Problem `(9)`) if and only if $\phi^{-1}(x)$ is a global minimizer of $c$ over $\mathbb{U}$
(Problem `(4)`). -/
theorem isMinOn_feasibleEnergySet_iff {T : ℕ} {Δ ηc ηd lam x0 : ℝ}
    (hΔ : Δ ≠ 0) (hηc : 0 < ηc) (hηd : 0 < ηd) {xMin xMax uMin uMax : Fin T → ℝ}
    {c : (Fin T → ℝ) → ℝ} {x : Fin T → ℝ} :
    IsMinOn (c ∘ energyToPower Δ ηc ηd lam x0)
        (feasibleEnergySet Δ ηc ηd lam x0 xMin xMax uMin uMax) x ↔
      IsMinOn c (feasiblePowerSet Δ ηc ηd lam x0 xMin xMax uMin uMax)
        (energyToPower Δ ηc ηd lam x0 x) := by
  rw [isMinOn_feasiblePowerSet_iff hΔ hηc hηd, energyToPower_right_inv hΔ hηc hηd x]

/-! ### Intended-domain non-vacuity sanity check on Figure 1 parameters -/

/-- The constant energy profile $x = (3/4, 3/4)$ (corresponding to zero power $u = (0, 0)$) is
feasible for the two-period Figure 1 benchmark parameters ($\Delta = 1$, $\eta^c = \eta^d = 1/2$,
$\lambda = 1$, $x_0 = 3/4$, $\underline{x} = (0, 0)$, $\overline{x} = (1, 1)$,
$\underline{u} = \overline{u} = (1, 1)$). -/
theorem mem_feasibleEnergySet_fig1 :
    (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∈
      feasibleEnergySet 1 (1 / 2) (1 / 2) 1 (3 / 4)
        (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) := by
  rw [mem_feasibleEnergySet_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;>
    simp [energyToPower_apply, Matrix.mulVec, dotProduct, storageMatrixInv_apply,
      storageOffset_apply] <;>
    norm_num

/-- Non-vacuity and compact convex polyhedron witness on the Figure 1 benchmark parameters
(Fig. `1(b)`). -/
theorem isCompactPolyhedron_feasibleEnergySet_fig1 :
    Convex.IsCompactPolyhedron (feasibleEnergySet 1 (1 / 2) (1 / 2) 1 (3 / 4)
      (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)) :=
  isCompactPolyhedron_feasibleEnergySet (by norm_num) (by norm_num)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) ⟨![3 / 4, 3 / 4], mem_feasibleEnergySet_fig1⟩

/-- Convex polytope witness on the Figure 1 benchmark parameters (Fig. `1(b)`). -/
theorem isPolytope_feasibleEnergySet_fig1 :
    Convex.IsPolytope (feasibleEnergySet 1 (1 / 2) (1 / 2) 1 (3 / 4)
      (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)) :=
  isPolytope_feasibleEnergySet (by norm_num) (by norm_num)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)

end

end Papers.arxiv_2403_14010
