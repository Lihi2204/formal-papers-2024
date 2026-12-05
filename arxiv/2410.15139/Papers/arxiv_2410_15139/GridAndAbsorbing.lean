module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-!
# $\delta$-Grids, Roundoff Maps, and Minimal Absorbing Sets

Formalization of Section 4 of Tomasz Martyn, *"The discrete charm of
iterated function systems. A computer scientist's perspective on approximation of IFS invariant
sets and measures"*, `arXiv:2410.15139v1`:
1. Regular $\delta$-grids $\mathcal{G}^n(\delta)$, the lattice $\mathcal{D}^n(\delta)$,
   half-open cubes $C_\delta(m)$, the half-diameter constant $\theta = \mathrm{diam}_d(C_\delta)/2$,
   and the $\delta$-roundoff operator on points and self-maps of norm-induced
   $\mathbb{R}^n$.
2. Abstract absorbing sets, their algebraic closure properties, the intersection
   characterization via periodic points $\mathcal{M} = \bigcap_\alpha \Lambda_\alpha$, minimal
   components, basins of attraction, boundedness existence, and domain inheritance.
3. Orbit shadowing and contraction ball absorption for $\delta$-roundoffs of strict contractions.

## Main declarations

* `gridPoint`, `discretizationLattice`, `gridCube`, `halfCubeDiam`, `roundCoord`, `roundoff`,
  `roundoffMap`, `roundoffRestrict`: $\delta$-grid, cubes, and roundoff operators.
* `IsAbsorbingSet`, `periodicCore`, `OrbRel`, `HasMinimalAbsorbingSet`,
  `minimalAbsorbingComponents`, `componentBasin`: absorbing sets and minimal absorbing structures.
* `periodicCore_eq_sInter_isAbsorbingSet`, `periodicCore_dilation_gt_three_halves`,
  `counterexample_rem_m_nonabsor_le_three_halves`, `hasMinimalAbsorbingSet_of_isBounded`,
  `hasMinimalAbsorbingSet_inherit`: minimal absorbing set theory and dilation counterexample.
* `dist_iterate_roundoffMap_le`, `isAbsorbingSet_closedBall_inter_lattice`,
  `counterexample_thm_alpha_eps_proof_radius`, `hasMinimalAbsorbingSet_contraction`: contraction
  shadowing, minimal absorbing set bounds, and proof-step radius counterexample.

## Source correspondence

* `main.tex` (`arXiv:2410.15139v1`, Sec. 4 `sec_minabset`):
  * Def. 4.1: `gridPoint`, `discretizationLattice`, `gridCube`,
    `halfCubeDiam`.
  * Def. 4.2: `roundCoord`, `roundoff`, `roundoffMap`, `roundoffRestrict`.
  * Def. 4.3: `IsAbsorbingSet`.
  * Thm. 4.1: `IsAbsorbingSet.nonempty`, `isAbsorbingSet_self`,
    `isAbsorbingSet_iInter`, `IsAbsorbingSet.image`, `IsAbsorbingSet.exists_invariant_subset`,
    `IsAbsorbingSet.trans`.
  * Thm. 4.2: `periodicCore`, `periodicCore_eq_sInter_isAbsorbingSet`,
    `image_periodicCore`.
  * Rem. 4.1: `periodicCore_dilation_gt_three_halves`,
    `counterexample_rem_m_nonabsor_le_three_halves`.
  * Def. 4.4: `OrbRel`, `HasMinimalAbsorbingSet`,
    `minimalAbsorbingComponents`, `componentBasin`.
  * Cor. 4.3: `eq_orbit_of_mem_minimalAbsorbingComponents`,
    `finite_of_mem_minimalAbsorbingComponents`, `image_eq_of_mem_minimalAbsorbingComponents`.
  * Thm. 4.4: `hasMinimalAbsorbingSet_of_finite`,
    `hasMinimalAbsorbingSet_of_isBounded`.
  * Thm. 4.5: `hasMinimalAbsorbingSet_inherit`,
    `periodicCore_eq_of_isAbsorbingSet`.
  * Lem. 4.6: `dist_iterate_roundoffMap_le`.
  * Thm. 4.7: `mapsTo_closedBall_inter_lattice`,
    `isAbsorbingSet_closedBall_inter_lattice`, `counterexample_thm_alpha_eps_proof_radius`.
  * Cor. 4.8: `hasMinimalAbsorbingSet_contraction`,
    `finite_periodicCore_contraction`, `ncard_periodicCore_contraction_le`.

## Formalization Notes

* Remark 4.1 (`main.tex` line 223, `arXiv:2410.15139v1`): the example states that for
  $w(x) = \lambda x$ with $\lambda > 1$, $\mathbf{0}$ is the only periodic point of $\tilde{w}$
  in $\mathcal{D}^n(\delta)$ (so $\mathcal{M} = \{\mathbf{0}\}$). Under the roundoff definition
  (Def. 4.2, $C_\delta(m)$ having left-closed intervals $[(m_i - 1/2)\delta, (m_i + 1/2)\delta)$),
  for $1 < \lambda \le 3/2$ the nonzero lattice point $\delta(-1, \dots, -1)$ is fixed by
  $\tilde{w}$ (`counterexample_rem_m_nonabsor_le_three_halves`). The stated conclusion
  $\mathcal{M} = \{\mathbf{0}\}$ with infinitely many unbounded absorbing sets fails to make
  $\{\mathbf{0}\}$ absorbing holds for $\lambda > 3/2$ (`periodicCore_dilation_gt_three_halves`).
* Proof of Theorem 4.7 (`main.tex` line 307, `arXiv:2410.15139v1`): taking $\varepsilon =
  \min\{d(\tilde{y}, x_f) : \tilde{y} \in \Lambda^C(x_f, r_0)\} > r_0$, the text writes
  $\Lambda(x_f, r_0 + \varepsilon/2) = \Lambda(x_f, r_0)$, whereas the intended midpoint radius is
  $r_0 + (\varepsilon - r_0)/2 = (r_0 + \varepsilon)/2$ (and minimum existence follows from local
  finiteness rather than countability alone). Theorem 4.7 itself holds and is proved via the
  corrected radius in `isAbsorbingSet_closedBall_inter_lattice`; see
  `counterexample_thm_alpha_eps_proof_radius` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open Filter Function Metric Set
open scoped NNReal Pointwise Topology

/-! ### Section 4.1: Regular $\delta$-Grids and Roundoff Operators -/

section GridAndRoundoff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $\delta$-grid point $\delta m$ with integer coordinates $m : \mathrm{Fin}\,n \to \mathbb{Z}$
with respect to a basis `b` of `E`. -/
noncomputable def gridPoint (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) : E :=
  δ • b.equivFun.symm (fun i ↦ (m i : ℝ))

lemma gridPoint_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    gridPoint b δ m = δ • b.equivFun.symm (fun i ↦ (m i : ℝ)) := rfl

lemma equivFun_gridPoint (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) (i : Fin n) :
    b.equivFun (gridPoint b δ m) i = δ * (m i : ℝ) := by
  have h : b.equivFun (gridPoint b δ m) = δ • (fun j ↦ (m j : ℝ)) := by
    rw [gridPoint_def, map_smul, LinearEquiv.apply_symm_apply]
  exact congr_fun h i

@[simp, grind =]
lemma repr_gridPoint (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) (i : Fin n) :
    b.repr (gridPoint b δ m) i = δ * (m i : ℝ) := by
  rw [← Module.Basis.equivFun_apply, equivFun_gridPoint]

lemma gridPoint_zero (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) : gridPoint b δ 0 = 0 := by
  simp [gridPoint]

lemma gridPoint_add (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m₁ m₂ : Fin n → ℤ) :
    gridPoint b δ (m₁ + m₂) = gridPoint b δ m₁ + gridPoint b δ m₂ := by
  apply b.equivFun.injective
  ext i
  simp [mul_add]

lemma gridPoint_sub (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m₁ m₂ : Fin n → ℤ) :
    gridPoint b δ (m₁ - m₂) = gridPoint b δ m₁ - gridPoint b δ m₂ := by
  apply b.equivFun.injective
  ext i
  simp [mul_sub]

lemma gridPoint_neg (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    gridPoint b δ (-m) = -gridPoint b δ m := by
  apply b.equivFun.injective
  ext i
  simp

lemma gridPoint_smul_real (b : Module.Basis (Fin n) ℝ E) (α δ : ℝ) (m : Fin n → ℤ) :
    α • gridPoint b δ m = gridPoint b (α * δ) m := by
  simp [gridPoint, smul_smul]

lemma gridPoint_injective (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (gridPoint b δ) := by
  intro m₁ m₂ h
  ext i
  have hi := congr_arg (fun x ↦ b.repr x i) h
  simp only [repr_gridPoint] at hi
  exact_mod_cast mul_left_cancel₀ hδ hi

/-- The $\delta$-discretization lattice $\mathcal{D}^n(\delta) = \{\delta m : m \in \mathbb{Z}^n\}$
in `E` relative to basis `b`. -/
noncomputable def discretizationLattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) : Set E :=
  Set.range (gridPoint b δ)

lemma discretizationLattice_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) :
    discretizationLattice b δ = Set.range (gridPoint b δ) := rfl

@[simp, grind =]
lemma mem_discretizationLattice_iff {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {x : E} :
    x ∈ discretizationLattice b δ ↔ ∃ m : Fin n → ℤ, gridPoint b δ m = x :=
  Iff.rfl

lemma gridPoint_mem_lattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    gridPoint b δ m ∈ discretizationLattice b δ :=
  ⟨m, rfl⟩

lemma zero_mem_discretizationLattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) :
    (0 : E) ∈ discretizationLattice b δ :=
  ⟨0, gridPoint_zero b δ⟩

lemma countable_discretizationLattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) :
    (discretizationLattice b δ).Countable :=
  Set.countable_range (gridPoint b δ)

/-- The half-open $\delta$-cube $C_\delta(m) = \prod_{i=1}^n [(m_i - 1/2)\delta, (m_i + 1/2)\delta)$
with respect to basis `b`. -/
def gridCube (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) : Set E :=
  {x : E | ∀ i : Fin n,
    b.repr x i ∈ Set.Ico (((m i : ℝ) - 1 / 2) * δ) (((m i : ℝ) + 1 / 2) * δ)}

lemma gridCube_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    gridCube b δ m = {x : E | ∀ i : Fin n,
      b.repr x i ∈ Set.Ico (((m i : ℝ) - 1 / 2) * δ) (((m i : ℝ) + 1 / 2) * δ)} :=
  rfl

@[simp, grind =]
lemma mem_gridCube_iff {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {m : Fin n → ℤ} {x : E} :
    x ∈ gridCube b δ m ↔
      ∀ i : Fin n, ((m i : ℝ) - 1 / 2) * δ ≤ b.repr x i ∧
        b.repr x i < ((m i : ℝ) + 1 / 2) * δ :=
  Iff.rfl

lemma gridPoint_mem_gridCube (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (m : Fin n → ℤ) : gridPoint b δ m ∈ gridCube b δ m := by
  intro i
  rw [repr_gridPoint]
  constructor <;> nlinarith

lemma gridCube_eq_vadd (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    gridCube b δ m = (fun x ↦ x + gridPoint b δ m) '' gridCube b δ 0 := by
  ext x
  simp only [mem_gridCube_iff, mem_image, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]
  constructor
  · intro hx
    refine ⟨x - gridPoint b δ m, fun i ↦ ?_, sub_add_cancel x _⟩
    have hxi := hx i
    simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_gridPoint]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, repr_gridPoint]
    exact ⟨by linarith, by linarith⟩

lemma gridCube_scale_eq (b : Module.Basis (Fin n) ℝ E) {α δ : ℝ} (hα : 0 < α)
    (m : Fin n → ℤ) :
    gridCube b (α * δ) m = (fun x ↦ α • x) '' gridCube b δ m := by
  ext x
  simp only [mem_gridCube_iff, mem_image]
  constructor
  · intro hx
    refine ⟨α⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hα.ne' x⟩
    have hxi := hx i
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_eq_div, le_div_iff₀ hα, div_lt_iff₀ hα]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · rintro ⟨y, hy, rfl⟩ i
    have hyi := hy i
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩

lemma pairwise_disjoint_gridCube (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    Pairwise fun m₁ m₂ : Fin n → ℤ ↦ Disjoint (gridCube b δ m₁) (gridCube b δ m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt12 : (m₁ i : ℝ) < (m₂ i : ℝ) + 1 := by
    have : ((m₁ i : ℝ) - 1 / 2) * δ < ((m₂ i : ℝ) + 1 / 2) * δ := h1.1.trans_lt h2.2
    nlinarith
  have hlt21 : (m₂ i : ℝ) < (m₁ i : ℝ) + 1 := by
    have : ((m₂ i : ℝ) - 1 / 2) * δ < ((m₁ i : ℝ) + 1 / 2) * δ := h2.1.trans_lt h1.2
    nlinarith
  have hi12 : m₁ i < m₂ i + 1 := by exact_mod_cast hlt12
  have hi21 : m₂ i < m₁ i + 1 := by exact_mod_cast hlt21
  omega

/-- Half-cube diameter constant $\theta = \mathrm{diam}_d(C_\delta)/2$ of a $\delta$-cube
with respect to the norm-induced metric on `E`. -/
noncomputable def halfCubeDiam (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) : ℝ :=
  Metric.diam (gridCube b δ 0) / 2

lemma halfCubeDiam_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) :
    halfCubeDiam b δ = Metric.diam (gridCube b δ 0) / 2 := rfl

lemma diam_gridCube_eq (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    Metric.diam (gridCube b δ m) = Metric.diam (gridCube b δ 0) := by
  rw [gridCube_eq_vadd]
  exact (isometry_add_right (gridPoint b δ m)).diam_image (gridCube b δ 0)

lemma isBounded_gridCube (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    Bornology.IsBounded (gridCube b δ m) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let fSym : (Fin n → ℝ) →L[ℝ] E := b.equivFunL.symm.toContinuousLinearMap
  let R : ℝ := ∑ i : Fin n, (|(m i : ℝ) - 1 / 2| + |(m i : ℝ) + 1 / 2|) * |δ|
  have hsub : gridCube b δ m ⊆ Metric.closedBall 0 (‖fSym‖ * R) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_eq : x = fSym (b.equivFun x) := (b.equivFunL.symm_apply_apply x).symm
    have hnorm : ‖b.equivFun x‖ ≤ R := by
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)]
      intro i
      have hxi := hx i
      rw [Module.Basis.equivFun_apply]
      have hbd : |b.repr x i| ≤ (|(m i : ℝ) - 1 / 2| + |(m i : ℝ) + 1 / 2|) * |δ| := by
        rw [add_mul, ← abs_mul, ← abs_mul, abs_le]
        constructor
        · linarith [hxi.1, neg_abs_le (((m i : ℝ) - 1 / 2) * δ),
            abs_nonneg (((m i : ℝ) + 1 / 2) * δ)]
        · linarith [hxi.2, le_abs_self (((m i : ℝ) + 1 / 2) * δ),
            abs_nonneg (((m i : ℝ) - 1 / 2) * δ)]
      exact hbd.trans (Finset.single_le_sum (f := fun j ↦
        (|(m j : ℝ) - 1 / 2| + |(m j : ℝ) + 1 / 2|) * |δ|)
        (fun j _ ↦ by positivity) (Finset.mem_univ i))
    calc ‖x‖
        = ‖fSym (b.equivFun x)‖ := by rw [← hx_eq]
      _ ≤ ‖fSym‖ * ‖b.equivFun x‖ := fSym.le_opNorm _
      _ ≤ ‖fSym‖ * R := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  exact Metric.isBounded_closedBall.subset hsub

lemma halfCubeDiam_nonneg (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) : 0 ≤ halfCubeDiam b δ :=
  div_nonneg Metric.diam_nonneg zero_le_two

lemma halfCubeDiam_eq_mul (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    halfCubeDiam b δ = δ * halfCubeDiam b 1 := by
  have hsc : gridCube b δ 0 = δ • gridCube b 1 0 := by
    rw [← Set.image_smul]
    simpa only [mul_one] using gridCube_scale_eq b hδ (δ := 1) 0
  have hdiam : Metric.diam (gridCube b δ 0) = δ * Metric.diam (gridCube b 1 0) := by
    rw [hsc, _root_.diam_smul₀ δ (gridCube b 1 0), Real.norm_of_nonneg hδ.le]
  rw [halfCubeDiam_def, hdiam, halfCubeDiam_def]
  ring

lemma tendsto_halfCubeDiam_zero (b : Module.Basis (Fin n) ℝ E) :
    Tendsto (halfCubeDiam b) (𝓝[>] 0) (𝓝 0) := by
  have hfun : Tendsto (fun δ : ℝ ↦ δ * halfCubeDiam b 1) (𝓝[>] 0) (𝓝 (0 * halfCubeDiam b 1)) :=
    ((continuous_id.mul continuous_const).tendsto' 0 (0 * halfCubeDiam b 1) rfl).mono_left
      nhdsWithin_le_nhds
  rw [zero_mul] at hfun
  exact hfun.congr' (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (halfCubeDiam_eq_mul b hδ).symm)

lemma dist_le_halfCubeDiam_of_mem_gridCube (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {m : Fin n → ℤ} {x : E} (hx : x ∈ gridCube b δ m) :
    dist x (gridPoint b δ m) ≤ halfCubeDiam b δ := by
  set z : E := x - gridPoint b δ m
  have hz : z ∈ gridCube b δ 0 := by
    intro i
    have hxi := hx i
    simp only [z, map_sub, Finsupp.coe_sub, Pi.sub_apply, repr_gridPoint,
      Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hdist : dist x (gridPoint b δ m) = ‖z‖ := dist_eq_norm x (gridPoint b δ m)
  rw [hdist, halfCubeDiam_def]
  have hy_mem : ∀ k : ℕ, (-(1 - 1 / ((k : ℝ) + 2))) • z ∈ gridCube b δ 0 := by
    intro k i
    have hzi := hz i
    simp only [Pi.zero_apply, Int.cast_zero, zero_sub, zero_add] at hzi
    set c : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have hc0 : 0 < c := by
      have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith
      dsimp only [c]
      rw [sub_pos, div_lt_one (by positivity)]
      exact hk2
    have hc1 : c < 1 := by
      dsimp only [c]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]
    have h1 : (-(1 / 2 : ℝ)) * δ ≤ (-c) * b.repr z i := by
      have : b.repr z i ≤ (1 / 2) * δ := hzi.2.le
      nlinarith
    have h2 : (-c) * b.repr z i < (1 / 2 : ℝ) * δ := by
      have : (-c) * b.repr z i ≤ c * (1 / 2 * δ) := by nlinarith [hzi.1]
      linarith [show c * (1 / 2 * δ) < 1 / 2 * δ by nlinarith]
    rw [Set.mem_Ico]
    exact ⟨by linarith [h1], h2⟩
  have hbound : ∀ k : ℕ, (2 - 1 / ((k : ℝ) + 2)) * ‖z‖ ≤ Metric.diam (gridCube b δ 0) := by
    intro k
    have h2 : (0 : ℝ) ≤ 2 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hnorm : dist z ((-(1 - 1 / ((k : ℝ) + 2))) • z) = (2 - 1 / ((k : ℝ) + 2)) * ‖z‖ := by
      rw [dist_eq_norm, sub_eq_add_neg, ← neg_smul, neg_neg]
      conv_lhs => arg 1; arg 1; rw [← one_smul ℝ z]
      rw [← add_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
      ring_nf
    rw [← hnorm]
    exact Metric.dist_le_diam_of_mem (isBounded_gridCube b δ 0) hz (hy_mem k)
  have htend : Tendsto (fun k : ℕ ↦ (2 - 1 / ((k : ℝ) + 2)) * ‖z‖) atTop (𝓝 (2 * ‖z‖)) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa using ((tendsto_const_nhds.sub ht).mul_const ‖z‖)
  have hle : 2 * ‖z‖ ≤ Metric.diam (gridCube b δ 0) :=
    le_of_tendsto htend (Eventually.of_forall hbound)
  linarith

/-- Integer $\delta$-grid coordinates $\lfloor x_i / \delta + 1/2 \rfloor$ of `x : E`. -/
noncomputable def roundCoord (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (x : E) : Fin n → ℤ :=
  fun i ↦ ⌊b.repr x i / δ + 1 / 2⌋

lemma roundCoord_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (x : E) :
    roundCoord b δ x = fun i ↦ ⌊b.repr x i / δ + 1 / 2⌋ := rfl

lemma mem_gridCube_roundCoord (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    x ∈ gridCube b δ (roundCoord b δ x) := by
  intro i
  have h1 : ((⌊b.repr x i / δ + 1 / 2⌋ : ℤ) : ℝ) ≤ b.repr x i / δ + 1 / 2 :=
    Int.floor_le _
  have h2 : b.repr x i / δ + 1 / 2 < ((⌊b.repr x i / δ + 1 / 2⌋ : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [roundCoord_def]
  constructor
  · have : ((⌊b.repr x i / δ + 1 / 2⌋ : ℤ) : ℝ) - 1 / 2 ≤ b.repr x i / δ := by linarith
    exact (le_div_iff₀ hδ).mp this
  · have : b.repr x i / δ < ((⌊b.repr x i / δ + 1 / 2⌋ : ℤ) : ℝ) + 1 / 2 := by linarith
    exact (div_lt_iff₀ hδ).mp this

lemma roundCoord_eq_iff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (x : E) (m : Fin n → ℤ) : roundCoord b δ x = m ↔ x ∈ gridCube b δ m := by
  constructor
  · rintro rfl; exact mem_gridCube_roundCoord b hδ x
  · intro hx
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_gridCube b hδ hne)
      (mem_gridCube_roundCoord b hδ x) hx

lemma iUnion_gridCube (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    (⋃ m : Fin n → ℤ, gridCube b δ m) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨roundCoord b δ x, mem_gridCube_roundCoord b hδ x⟩

/-- The $\delta$-roundoff operator $\tilde{x} \in \mathcal{D}^n(\delta)$ sending `x : E` to the
center of the unique $\delta$-cube containing `x`. -/
noncomputable def roundoff (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (x : E) : E :=
  gridPoint b δ (roundCoord b δ x)

lemma roundoff_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (x : E) :
    roundoff b δ x = gridPoint b δ (roundCoord b δ x) := rfl

lemma roundoff_mem_lattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (x : E) :
    roundoff b δ x ∈ discretizationLattice b δ :=
  gridPoint_mem_lattice b δ (roundCoord b δ x)

lemma roundoff_eq_gridPoint_iff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (x : E) (m : Fin n → ℤ) : roundoff b δ x = gridPoint b δ m ↔ x ∈ gridCube b δ m := by
  rw [roundoff_def, (gridPoint_injective b hδ.ne').eq_iff, roundCoord_eq_iff b hδ]

@[simp]
lemma roundCoord_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (m : Fin n → ℤ) :
    roundCoord b δ (gridPoint b δ m) = m :=
  (roundCoord_eq_iff b hδ _ _).mpr (gridPoint_mem_gridCube b hδ m)

@[simp]
lemma roundoff_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (m : Fin n → ℤ) :
    roundoff b δ (gridPoint b δ m) = gridPoint b δ m := by
  rw [roundoff_def, roundCoord_gridPoint b hδ]

lemma roundoff_eq_self_of_mem_lattice (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {x : E} (hx : x ∈ discretizationLattice b δ) : roundoff b δ x = x := by
  rcases hx with ⟨m, rfl⟩
  exact roundoff_gridPoint b hδ m

@[simp]
lemma roundoff_roundoff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    roundoff b δ (roundoff b δ x) = roundoff b δ x :=
  roundoff_eq_self_of_mem_lattice b hδ (roundoff_mem_lattice b δ x)

lemma roundoff_add_gridPoint (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (x : E)
    (m : Fin n → ℤ) : roundoff b δ (x + gridPoint b δ m) = roundoff b δ x + gridPoint b δ m := by
  rw [roundoff_def, roundoff_def, ← gridPoint_add, (gridPoint_injective b hδ.ne').eq_iff,
    roundCoord_eq_iff b hδ]
  intro i
  have hxi := mem_gridCube_roundCoord b hδ x i
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, repr_gridPoint, Int.cast_add]
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

lemma dist_roundoff_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    dist (roundoff b δ x) x ≤ halfCubeDiam b δ := by
  rw [dist_comm]
  exact dist_le_halfCubeDiam_of_mem_gridCube b hδ (mem_gridCube_roundCoord b hδ x)

lemma dist_self_roundoff_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (x : E) :
    dist x (roundoff b δ x) ≤ halfCubeDiam b δ :=
  dist_comm (roundoff b δ x) x ▸ dist_roundoff_le b hδ x

/-- The $\delta$-roundoff $\tilde{w}(x) = \widetilde{w(x)}$ of a mapping `w : E → E`. -/
noncomputable def roundoffMap (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (w : E → E) : E → E :=
  fun x ↦ roundoff b δ (w x)

lemma roundoffMap_def (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (w : E → E) (x : E) :
    roundoffMap b δ w x = roundoff b δ (w x) := rfl

lemma roundoffMap_mem_lattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (w : E → E) (x : E) :
    roundoffMap b δ w x ∈ discretizationLattice b δ :=
  roundoff_mem_lattice b δ (w x)

lemma mapsTo_roundoffMap_lattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (w : E → E) :
    MapsTo (roundoffMap b δ w) (discretizationLattice b δ) (discretizationLattice b δ) :=
  fun x _ ↦ roundoffMap_mem_lattice b δ w x

lemma dist_roundoffMap_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ) (w : E → E)
    (x : E) : dist (roundoffMap b δ w x) (w x) ≤ halfCubeDiam b δ :=
  dist_roundoff_le b hδ (w x)

/-- Restriction of the $\delta$-roundoff map $\tilde{w}$ to the discrete subtype
`discretizationLattice b δ`. -/
noncomputable def roundoffRestrict (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (w : E → E) :
    discretizationLattice b δ → discretizationLattice b δ :=
  fun x ↦ ⟨roundoffMap b δ w x.1, roundoffMap_mem_lattice b δ w x.1⟩

lemma roundoffRestrict_apply (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (w : E → E)
    (x : discretizationLattice b δ) : (roundoffRestrict b δ w x : E) = roundoffMap b δ w x.1 :=
  rfl

lemma finite_closedBall_inter_lattice (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (x₀ : E) (r : ℝ) : (Metric.closedBall x₀ r ∩ discretizationLattice b δ).Finite := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let fFun : E →L[ℝ] Fin n → ℝ := b.equivFunL.toContinuousLinearMap
  let R : ℝ := ‖fFun‖ * (‖x₀‖ + max r 0)
  let M : ℤ := ⌈R / δ⌉
  let box : Set (Fin n → ℤ) := Set.pi Set.univ fun _ ↦ Set.Icc (-M) M
  have hbox_fin : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M
  have hsub : Metric.closedBall x₀ r ∩ discretizationLattice b δ ⊆ gridPoint b δ '' box := by
    rintro x ⟨hx_ball, ⟨m, rfl⟩⟩
    refine ⟨m, fun i _ ↦ ?_, rfl⟩
    have hx_norm : ‖gridPoint b δ m‖ ≤ ‖x₀‖ + max r 0 := by
      have hdist : dist (gridPoint b δ m) x₀ ≤ max r 0 :=
        (Metric.mem_closedBall.mp hx_ball).trans (le_max_left r 0)
      calc ‖gridPoint b δ m‖
          = ‖gridPoint b δ m - x₀ + x₀‖ := by abel_nf
        _ ≤ ‖gridPoint b δ m - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ max r 0 + ‖x₀‖ := by rw [← dist_eq_norm]; linarith
        _ = ‖x₀‖ + max r 0 := add_comm _ _
    have hcoord : |δ * (m i : ℝ)| ≤ R := by
      calc |δ * (m i : ℝ)|
          = |b.repr (gridPoint b δ m) i| := by rw [repr_gridPoint]
        _ = |fFun (gridPoint b δ m) i| := by simp [fFun]
        _ ≤ ‖fFun (gridPoint b δ m)‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fFun (gridPoint b δ m)) i
        _ ≤ ‖fFun‖ * ‖gridPoint b δ m‖ := fFun.le_opNorm _
        _ ≤ R := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
    rw [abs_mul, abs_of_pos hδ] at hcoord
    have hm_abs : |(m i : ℝ)| ≤ R / δ := (le_div_iff₀' hδ).mpr hcoord
    have hM_le : R / δ ≤ (M : ℝ) := Int.le_ceil (R / δ)
    have hlo : (-M : ℝ) ≤ (m i : ℝ) := by linarith [(abs_le.mp (hm_abs.trans hM_le)).1]
    have hhi : (m i : ℝ) ≤ (M : ℝ) := (abs_le.mp (hm_abs.trans hM_le)).2
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact (hbox_fin.image (gridPoint b δ)).subset hsub

lemma isBounded_inter_lattice_finite (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {s : Set E} (hs : Bornology.IsBounded s) : (s ∩ discretizationLattice b δ).Finite := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall (0 : E)
  exact (finite_closedBall_inter_lattice b hδ 0 r).subset (Set.inter_subset_inter_left _ hr)

end GridAndRoundoff

/-! ### Section 4.2: Abstract Absorbing Sets, Minimal Absorbing Sets, Components, and Basins -/

section AbsorbingSets

variable {α : Type*}

/-- A subset $\Lambda \subseteq C$ is an **absorbing set** for `f : α → α` in `C` if `C` is
nonempty and `f`-invariant and every orbit starting in `C` eventually remains in $\Lambda$. -/
def IsAbsorbingSet (f : α → α) (C Λ : Set α) : Prop :=
  C.Nonempty ∧ MapsTo f C C ∧ Λ ⊆ C ∧ ∀ x ∈ C, ∃ N : ℕ, ∀ i ≥ N, f^[i] x ∈ Λ

lemma isAbsorbingSet_def (f : α → α) (C Λ : Set α) :
    IsAbsorbingSet f C Λ =
      (C.Nonempty ∧ MapsTo f C C ∧ Λ ⊆ C ∧ ∀ x ∈ C, ∃ N : ℕ, ∀ i ≥ N, f^[i] x ∈ Λ) := rfl

@[simp, grind =]
lemma isAbsorbingSet_iff {f : α → α} {C Λ : Set α} :
    IsAbsorbingSet f C Λ ↔
      C.Nonempty ∧ MapsTo f C C ∧ Λ ⊆ C ∧ ∀ x ∈ C, ∃ N : ℕ, ∀ i ≥ N, f^[i] x ∈ Λ :=
  Iff.rfl

/-- Theorem 4.1 (a): every absorbing set is nonempty. -/
theorem IsAbsorbingSet.nonempty {f : α → α} {C Λ : Set α} (h : IsAbsorbingSet f C Λ) :
    Λ.Nonempty := by
  obtain ⟨x, hx⟩ := h.1
  obtain ⟨N, hN⟩ := h.2.2.2 x hx
  exact ⟨f^[N] x, hN N le_rfl⟩

/-- Theorem 4.1 (b): any nonempty `f`-invariant set `C` is an absorbing set in `C`. -/
theorem isAbsorbingSet_self {f : α → α} {C : Set α} (hC : C.Nonempty) (hf : MapsTo f C C) :
    IsAbsorbingSet f C C :=
  ⟨hC, hf, Subset.rfl, fun _ hx ↦ ⟨0, fun i _ ↦ hf.iterate i hx⟩⟩

/-- Theorem 4.1 (c): a nonempty finite intersection of absorbing sets in `C` is absorbing in
`C`. -/
theorem isAbsorbingSet_iInter {ι : Type*} [Finite ι] [Nonempty ι] {f : α → α} {C : Set α}
    {Λ : ι → Set α} (hΛ : ∀ i : ι, IsAbsorbingSet f C (Λ i)) :
    IsAbsorbingSet f C (⋂ i : ι, Λ i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hC := (hΛ i₀).1
  have hmap := (hΛ i₀).2.1
  refine ⟨hC, hmap, (iInter_subset Λ i₀).trans (hΛ i₀).2.2.1, fun x hx ↦ ?_⟩
  choose N hN using fun i ↦ (hΛ i).2.2.2 x hx
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup N, fun k hk ↦ mem_iInter.mpr fun i ↦ ?_⟩
  exact hN i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)

/-- Theorem 4.1 (d): the image `f '' Λ` of an absorbing set `Λ` in `C` is absorbing in `C`. -/
theorem IsAbsorbingSet.image {f : α → α} {C Λ : Set α} (h : IsAbsorbingSet f C Λ) :
    IsAbsorbingSet f C (f '' Λ) := by
  refine ⟨h.1, h.2.1, (image_mono h.2.2.1).trans h.2.1.image_subset, fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := h.2.2.2 x hx
  refine ⟨N + 1, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [show k + (N + 1) = (k + N) + 1 by omega, iterate_succ_apply']
  exact mem_image_of_mem f (hN (k + N) (Nat.le_add_left N k))

/-- Theorem 4.1 (e): every absorbing set `Λ` in `C` contains a forward-invariant absorbing subset
`B ⊆ Λ` (`MapsTo f B B`). -/
theorem IsAbsorbingSet.exists_invariant_subset {f : α → α} {C Λ : Set α}
    (h : IsAbsorbingSet f C Λ) :
    ∃ B ⊆ Λ, MapsTo f B B ∧ IsAbsorbingSet f C B := by
  let B : Set α := {y ∈ Λ | ∀ n : ℕ, f^[n] y ∈ Λ}
  have hBΛ : B ⊆ Λ := fun _ hy ↦ hy.1
  have hBmap : MapsTo f B B := fun y hy ↦ by
    refine ⟨by simpa only [iterate_one] using hy.2 1, fun n ↦ ?_⟩
    rw [← iterate_succ_apply f n y]
    exact hy.2 (n + 1)
  refine ⟨B, hBΛ, hBmap, h.1, h.2.1, hBΛ.trans h.2.2.1, fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ := h.2.2.2 x hx
  refine ⟨N, fun i hi ↦ ⟨hN i hi, fun n ↦ ?_⟩⟩
  rw [← iterate_add_apply f n i x]
  exact hN (n + i) (hi.trans (Nat.le_add_left i n))

/-- Theorem 4.1 (f): if `Λ` is absorbing in `C` and `C` is absorbing in `D`, then `Λ` is
absorbing in `D`. -/
theorem IsAbsorbingSet.trans {f : α → α} {C D Λ : Set α} (hΛC : IsAbsorbingSet f C Λ)
    (hCD : IsAbsorbingSet f D C) : IsAbsorbingSet f D Λ := by
  refine ⟨hCD.1, hCD.2.1, hΛC.2.2.1.trans hCD.2.2.1, fun x hx ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hCD.2.2.2 x hx
  obtain ⟨N₂, hN₂⟩ := hΛC.2.2.2 (f^[N₁] x) (hN₁ N₁ le_rfl)
  refine ⟨N₁ + N₂, fun i hi ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi
  have hi_eq : i = (k + N₂) + N₁ := by omega
  rw [hi_eq, iterate_add_apply]
  exact hN₂ (k + N₂) (Nat.le_add_left N₂ k)

/-- The periodic core $\mathcal{M} = C \cap \mathrm{periodicPts}(f)$ of `f` in `C`. -/
def periodicCore (f : α → α) (C : Set α) : Set α :=
  C ∩ Function.periodicPts f

lemma periodicCore_def (f : α → α) (C : Set α) :
    periodicCore f C = C ∩ Function.periodicPts f := rfl

@[simp, grind =]
lemma mem_periodicCore_iff {f : α → α} {C : Set α} {x : α} :
    x ∈ periodicCore f C ↔ x ∈ C ∧ x ∈ Function.periodicPts f := Iff.rfl

/-- Theorem 4.2 (equality part): for any nonempty `f`-invariant set `C`, the intersection of all
absorbing sets for `f` in `C` equals `periodicCore f C`. -/
theorem periodicCore_eq_sInter_isAbsorbingSet {f : α → α} {C : Set α} (hC : C.Nonempty)
    (hf : MapsTo f C C) :
    periodicCore f C = ⋂₀ {Λ : Set α | IsAbsorbingSet f C Λ} := by
  ext x
  simp only [mem_periodicCore_iff, mem_sInter, mem_ofPred_eq]
  constructor
  · rintro ⟨hxC, p, hp0, hpx⟩ Λ hΛ
    obtain ⟨N, hN⟩ := hΛ.2.2.2 x hxC
    have hmul : f^[((N + 1) * p)] x = x := (hpx.const_mul (N + 1)).eq
    have hle : N ≤ (N + 1) * p :=
      le_trans (Nat.le_add_right N 1) (Nat.le_mul_of_pos_right (N + 1) hp0)
    simpa only [hmul] using hN ((N + 1) * p) hle
  · intro hx
    have hxC : x ∈ C := hx C (isAbsorbingSet_self hC hf)
    refine ⟨hxC, ?_⟩
    by_contra hx_not_per
    have habs : IsAbsorbingSet f C (C \ {x}) := by
      refine ⟨hC, hf, sdiff_subset, fun y hy ↦ ?_⟩
      by_cases hhit : ∃ k : ℕ, f^[k] y = x
      · obtain ⟨k, hk⟩ := hhit
        refine ⟨k + 1, fun i hi ↦ ⟨hf.iterate i hy, fun hix ↦ ?_⟩⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [show m + (k + 1) = (m + 1) + k by omega, iterate_add_apply, hk] at hix
        exact hx_not_per ⟨m + 1, Nat.succ_pos m, hix⟩
      · push Not at hhit
        exact ⟨0, fun i _ ↦ ⟨hf.iterate i hy, hhit i⟩⟩
    exact (hx (C \ {x}) habs).2 rfl

/-- Theorem 4.2 (invariance part): `f '' periodicCore f C = periodicCore f C` whenever
`MapsTo f C C`. -/
theorem image_periodicCore {f : α → α} {C : Set α} (hf : MapsTo f C C) :
    f '' periodicCore f C = periodicCore f C := by
  ext x
  simp only [mem_image, mem_periodicCore_iff]
  constructor
  · rintro ⟨y, ⟨hyC, k, hk0, hky⟩, rfl⟩
    refine ⟨hf hyC, k, hk0, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← iterate_succ_apply,
      iterate_succ_apply', hky.eq]
  · rintro ⟨hxC, k, hk0, hkx⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    refine ⟨f^[m] x, ⟨hf.iterate m hxC, m + 1, hk0, ?_⟩, ?_⟩
    · rw [Function.IsPeriodicPt, Function.IsFixedPt, ← iterate_add_apply, add_comm,
        iterate_add_apply, hkx.eq]
    · rw [← iterate_succ_apply' f m x]; exact hkx.eq

lemma mapsTo_periodicCore {f : α → α} {C : Set α} (hf : MapsTo f C C) :
    MapsTo f (periodicCore f C) (periodicCore f C) :=
  mapsTo_iff_image_subset.mpr (image_periodicCore hf).subset

/-- Remark 4.1: for any dimension $n > 0$, step $\delta > 0$, and
dilation $\lambda > 3/2$, the $\delta$-roundoff $\tilde{w}$ of $w(x) = \lambda x$ on
$\mathcal{D}^n(\delta)$ has periodic core $\mathcal{M} = \{0\}$, admits infinitely many pairwise
distinct unbounded absorbing sets each containing $0$, and fails to have $\{0\}$ as an absorbing
set. -/
theorem periodicCore_dilation_gt_three_halves {n : ℕ} (hn : 0 < n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ} (hlam : 3 / 2 < lam) :
    let f := roundoffMap b δ (fun x : E ↦ lam • x)
    let C := discretizationLattice b δ
    periodicCore f C = {(0 : E)} ∧
      ¬ IsAbsorbingSet f C {(0 : E)} ∧
      ∃ Λ : ℕ → Set E, Pairwise (fun k l ↦ Λ k ≠ Λ l) ∧
        ∀ k : ℕ, IsAbsorbingSet f C (Λ k) ∧ (0 : E) ∈ Λ k ∧ ¬ Bornology.IsBounded (Λ k) := by
  let f := roundoffMap b δ (fun x : E ↦ lam • x)
  let C := discretizationLattice b δ
  change periodicCore f C = {(0 : E)} ∧
    ¬ IsAbsorbingSet f C {(0 : E)} ∧
    ∃ Λ : ℕ → Set E, Pairwise (fun k l ↦ Λ k ≠ Λ l) ∧
      ∀ k : ℕ, IsAbsorbingSet f C (Λ k) ∧ (0 : E) ∈ Λ k ∧ ¬ Bornology.IsBounded (Λ k)
  have hf_def : ∀ x : E, f x = roundoff b δ (lam • x) := fun _ ↦ rfl
  have hstep : ∀ (m : Fin n → ℤ) (i : Fin n),
      ∃ m' : Fin n → ℤ, f (gridPoint b δ m) = gridPoint b δ m' ∧
        m' i = ⌊lam * (m i : ℝ) + 1 / 2⌋ := by
    intro m i
    refine ⟨roundCoord b δ (lam • gridPoint b δ m), rfl, ?_⟩
    rw [roundCoord_def]
    dsimp only
    have hrepr : b.repr (lam • gridPoint b δ m) i = lam * (δ * (m i : ℝ)) := by
      simp [repr_gridPoint]
    rw [hrepr]
    congr 1
    field_simp [hδ.ne']
  have hstep_abs : ∀ (m : Fin n → ℤ) (i : Fin n), m i ≠ 0 →
      |m i| + 1 ≤ |roundCoord b δ (lam • gridPoint b δ m) i| := by
    intro m i hmi
    obtain ⟨m', hm'_eq, hm'_coord⟩ := hstep m i
    have hm'_round : m' = roundCoord b δ (lam • gridPoint b δ m) :=
      gridPoint_injective b hδ.ne' hm'_eq.symm
    rw [← hm'_round, hm'_coord]
    set k : ℤ := ⌊lam * (m i : ℝ) + 1 / 2⌋
    rcases Int.lt_trichotomy (m i) 0 with hneg | hzero | hpos
    · have hm_int : m i ≤ -1 := by omega
      have hm_le : (m i : ℝ) ≤ -1 := by exact_mod_cast hm_int
      have hlam_lt : lam * (m i : ℝ) < (3 / 2 : ℝ) * (m i : ℝ) :=
        mul_lt_mul_of_neg_right hlam (by exact_mod_cast hneg)
      have hfloor_lt : (k : ℝ) < (m i : ℝ) :=
        (Int.floor_le _).trans_lt (by linarith)
      have hk_lt : k < m i := by exact_mod_cast hfloor_lt
      rw [abs_of_neg hneg, abs_of_neg (hk_lt.trans hneg)]
      omega
    · exact (hmi hzero).elim
    · have hm_int : (1 : ℤ) ≤ m i := by omega
      have hm_ge : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm_int
      have hlam_gt : (3 / 2 : ℝ) * (m i : ℝ) < lam * (m i : ℝ) :=
        mul_lt_mul_of_pos_right hlam (by exact_mod_cast hpos)
      have hle_floor : m i + 1 ≤ k := Int.le_floor.mpr (by push_cast; linarith)
      rw [abs_of_pos hpos, abs_of_pos (by omega : 0 < k)]
      omega
  have hf_zero : f 0 = 0 := by
    have h0 : (0 : E) = gridPoint b δ 0 := (gridPoint_zero b δ).symm
    rw [hf_def, smul_zero, h0, roundoff_gridPoint b hδ 0]
  have hf_zero_iter : ∀ t : ℕ, f^[t] 0 = 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t iht => rw [iterate_succ_apply', iht, hf_zero]
  have hcoord_grow : ∀ (t : ℕ) (m : Fin n → ℤ) (i : Fin n), m i ≠ 0 →
      ∃ m' : Fin n → ℤ, f^[t] (gridPoint b δ m) = gridPoint b δ m' ∧
        |m i| + (t : ℤ) ≤ |m' i| := by
    intro t
    induction t with
    | zero => intro m _ _; exact ⟨m, rfl, by simp⟩
    | succ t ih =>
      intro m i hmi
      obtain ⟨m', hm'_eq, hm'_le⟩ := ih m i hmi
      have hmi_pos : 0 < |m i| := abs_pos.mpr hmi
      have hm'_pos : 0 < |m' i| := by linarith
      have hm'_ne : m' i ≠ 0 := fun h ↦ by rw [h, abs_zero] at hm'_pos; exact hm'_pos.false
      rw [iterate_succ_apply', hm'_eq]
      refine ⟨roundCoord b δ (lam • gridPoint b δ m'), rfl, ?_⟩
      have hinc := hstep_abs m' i hm'_ne
      push_cast
      linarith
  have hcore : periodicCore f C = {(0 : E)} := by
    ext x
    rw [mem_periodicCore_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨m, rfl⟩, p, hp0, hpx⟩
      by_contra hne
      have hm_ne : m ≠ 0 := fun hm0 ↦ hne (by rw [hm0, gridPoint_zero])
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hm_ne
      obtain ⟨m', hm'_eq, hm'_le⟩ := hcoord_grow p m i hi
      rw [hpx.eq] at hm'_eq
      have hmeq : m = m' := gridPoint_injective b hδ.ne' hm'_eq
      rw [← hmeq] at hm'_le
      have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp0
      linarith
    · rintro rfl
      exact ⟨zero_mem_discretizationLattice b δ, 1, one_pos, by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hf_zero⟩
  have hnot_abs : ¬ IsAbsorbingSet f C {(0 : E)} := by
    intro habs
    let x₁ : E := gridPoint b δ (fun _ ↦ 1)
    obtain ⟨N, hN⟩ := habs.2.2.2 x₁ (gridPoint_mem_lattice b δ _)
    have hmem0 := hN N le_rfl
    rw [Set.mem_singleton_iff] at hmem0
    have h1ne : (fun _ : Fin n ↦ (1 : ℤ)) ⟨0, hn⟩ ≠ 0 := by simp
    obtain ⟨m', hm'_eq, hm'_le⟩ := hcoord_grow N (fun _ ↦ 1) ⟨0, hn⟩ h1ne
    rw [hmem0, ← gridPoint_zero b δ] at hm'_eq
    have hm'0 := gridPoint_injective b hδ.ne' hm'_eq.symm
    rw [hm'0, Pi.zero_apply, abs_zero] at hm'_le
    have h1abs : |(fun _ : Fin n ↦ (1 : ℤ)) ⟨0, hn⟩| = 1 := rfl
    have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    linarith
  let Λ : ℕ → Set E := fun k ↦
    insert (0 : E) {x ∈ C | ∃ i : Fin n, ((k + 1 : ℕ) : ℝ) * δ ≤ |b.repr x i|}
  have hΛ_lt : ∀ a c : ℕ, a < c → Λ a ≠ Λ c := by
    intro a c hac heq
    let y : E := gridPoint b δ (fun _ ↦ (a + 1 : ℤ))
    have hya : y ∈ Λ a := Or.inr ⟨gridPoint_mem_lattice b δ _, ⟨0, hn⟩, by
      rw [repr_gridPoint, abs_mul, abs_of_pos hδ]
      have habs : |((a + 1 : ℤ) : ℝ)| = ((a + 1 : ℕ) : ℝ) := by
        push_cast; exact abs_of_nonneg (by positivity)
      rw [habs, mul_comm]⟩
    rw [heq] at hya
    rcases hya with hy0 | ⟨_, i, hi⟩
    · have hy0' : gridPoint b δ (fun _ ↦ (a + 1 : ℤ)) = gridPoint b δ 0 :=
        hy0.trans (gridPoint_zero b δ).symm
      have hm := congrFun (gridPoint_injective b hδ.ne' hy0') ⟨0, hn⟩
      simp only [Pi.zero_apply] at hm
      omega
    · rw [repr_gridPoint, abs_mul, abs_of_pos hδ] at hi
      have habs : |((a + 1 : ℤ) : ℝ)| = ((a + 1 : ℕ) : ℝ) := by
        push_cast; exact abs_of_nonneg (by positivity)
      rw [habs, mul_comm] at hi
      have hlt : ((a + 1 : ℕ) : ℝ) * δ < ((c + 1 : ℕ) : ℝ) * δ := by gcongr
      linarith
  refine ⟨hcore, hnot_abs, Λ, fun k l hkl ↦ ?_, fun k ↦ ?_⟩
  · rcases lt_trichotomy k l with hlt | rfl | hgt
    · exact hΛ_lt k l hlt
    · exact (hkl rfl).elim
    · exact (hΛ_lt l k hgt).symm
  · refine ⟨⟨⟨0, zero_mem_discretizationLattice b δ⟩, mapsTo_roundoffMap_lattice b δ _, ?_, ?_⟩,
      Or.inl rfl, ?_⟩
    · intro x hx
      rcases hx with rfl | ⟨hxC, _⟩
      · exact zero_mem_discretizationLattice b δ
      · exact hxC
    · rintro x ⟨m, rfl⟩
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨0, fun t _ ↦ Or.inl ?_⟩
        rw [gridPoint_zero]
        exact hf_zero_iter t
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm0
        refine ⟨k + 1, fun t ht ↦ Or.inr ⟨(mapsTo_roundoffMap_lattice b δ _).iterate t
          (gridPoint_mem_lattice b δ m), i₀, ?_⟩⟩
        obtain ⟨m', hm'_eq, hm'_le⟩ := hcoord_grow t m i₀ hi₀
        rw [hm'_eq, repr_gridPoint, abs_mul, abs_of_pos hδ]
        have hmi_pos : 1 ≤ |m i₀| := Int.add_one_le_of_lt (abs_pos.mpr hi₀)
        have ht_le : (k : ℤ) + 1 ≤ t := by exact_mod_cast ht
        have hm'_ge_int : ((k + 1 : ℕ) : ℤ) ≤ |m' i₀| := by push_cast; linarith
        have hm'_ge : ((k + 1 : ℕ) : ℝ) ≤ |(m' i₀ : ℝ)| := by exact_mod_cast hm'_ge_int
        calc ((k + 1 : ℕ) : ℝ) * δ = δ * ((k + 1 : ℕ) : ℝ) := mul_comm _ _
          _ ≤ δ * |(m' i₀ : ℝ)| := mul_le_mul_of_nonneg_left hm'_ge hδ.le
    · intro hbdd
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
      let u : E := gridPoint b δ (fun _ ↦ 1)
      have hu_ne : u ≠ 0 := by
        intro hu0
        have hm := congrFun (gridPoint_injective b hδ.ne' (hu0.trans (gridPoint_zero b δ).symm))
          ⟨0, hn⟩
        simp at hm
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max R 0 / ‖u‖)
      let M : ℕ := max M₀ (k + 1)
      let y : E := gridPoint b δ (fun _ ↦ (M : ℤ))
      have hy_smul : y = (M : ℝ) • u := by
        apply b.equivFun.injective
        ext i
        simp [y, u, repr_gridPoint, mul_comm]
      have hy_mem : y ∈ Λ k := Or.inr ⟨gridPoint_mem_lattice b δ _, ⟨0, hn⟩, by
        rw [repr_gridPoint, abs_mul, abs_of_pos hδ]
        have hM_ge : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right M₀ (k + 1)
        have habs : |((M : ℤ) : ℝ)| = (M : ℝ) := by
          push_cast; exact abs_of_nonneg (Nat.cast_nonneg M)
        rw [habs]
        calc ((k + 1 : ℕ) : ℝ) * δ = δ * ((k + 1 : ℕ) : ℝ) := mul_comm _ _
          _ ≤ δ * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge hδ.le⟩
      have hnorm_le : ‖y‖ ≤ R := by
        have := Metric.mem_closedBall.mp (hR hy_mem)
        rwa [dist_zero_right] at this
      have hM_gt : max R 0 / ‖u‖ < (M : ℝ) :=
        hM₀.trans_le (by exact_mod_cast le_max_left M₀ (k + 1))
      have hnorm_gt : R < ‖y‖ := by
        rw [hy_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg M)]
        have hlt := (div_lt_iff₀ hu_pos).mp hM_gt
        linarith [le_max_left R 0]
      linarith

/-- Counterexample to the unrestricted $\lambda > 1$ claim in Remark 4.1 (`\label{rem_m_nonabsor}`,
`main.tex` line 223, `arXiv:2410.15139v1`): for every $n > 0$, $\delta > 0$, and
$1 < \lambda \le 3/2$, the nonzero grid point $\delta(-1, \dots, -1)$ is fixed by
$\tilde{w}$ for $w(x) = \lambda x$, so $\mathcal{M} \ne \{0\}$. -/
theorem counterexample_rem_m_nonabsor_le_three_halves {n : ℕ} (hn : 0 < n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ} (hlam_gt : 1 < lam) (hlam_le : lam ≤ 3 / 2) :
    let f := roundoffMap b δ (fun x : E ↦ lam • x)
    let C := discretizationLattice b δ
    let x := gridPoint b δ (fun _ ↦ (-1 : ℤ))
    x ≠ 0 ∧ x ∈ periodicCore f C ∧ periodicCore f C ≠ {(0 : E)} := by
  let f := roundoffMap b δ (fun x : E ↦ lam • x)
  let C := discretizationLattice b δ
  let x := gridPoint b δ (fun _ ↦ (-1 : ℤ))
  change x ≠ 0 ∧ x ∈ periodicCore f C ∧ periodicCore f C ≠ {(0 : E)}
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hm := congrFun (gridPoint_injective b hδ.ne' (hx0.trans (gridPoint_zero b δ).symm))
      ⟨0, hn⟩
    simp at hm
  have hx_fix : f x = x := by
    change roundoffMap b δ (fun y : E ↦ lam • y) x = x
    rw [roundoffMap_def, roundoff_eq_gridPoint_iff b hδ]
    intro i
    simp only [x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_gridPoint,
      Int.cast_neg, Int.cast_one, mul_neg, mul_one]
    constructor <;> nlinarith
  have hx_mem : x ∈ periodicCore f C :=
    ⟨gridPoint_mem_lattice b δ _, 1, one_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  refine ⟨hx_ne, hx_mem, fun heq ↦ hx_ne ?_⟩
  rw [heq, Set.mem_singleton_iff] at hx_mem
  exact hx_mem

/-- Orbit coincidence equivalence relation $x \sim_{\mathrm{orb}} y \iff \exists j, k,\,
f^j(x) = f^k(y)$ (Def. 4.4). -/
def OrbRel (f : α → α) (x y : α) : Prop :=
  ∃ j k : ℕ, f^[j] x = f^[k] y

lemma orbRel_def (f : α → α) (x y : α) : OrbRel f x y = ∃ j k : ℕ, f^[j] x = f^[k] y := rfl

lemma orbRel_equivalence (f : α → α) : Equivalence (OrbRel f) where
  refl x := ⟨0, 0, rfl⟩
  symm := fun ⟨j, k, h⟩ ↦ ⟨k, j, h.symm⟩
  trans := by
    rintro x y z ⟨j₁, k₁, h₁⟩ ⟨j₂, k₂, h₂⟩
    refine ⟨j₂ + j₁, k₁ + k₂, ?_⟩
    rw [iterate_add_apply, h₁, ← iterate_add_apply, add_comm j₂ k₁, iterate_add_apply, h₂,
      ← iterate_add_apply]

/-- A set `C` admits a **minimal absorbing set** for `f` if its periodic core `periodicCore f C`
is itself an absorbing set for `f` in `C` (Def. 4.4). -/
def HasMinimalAbsorbingSet (f : α → α) (C : Set α) : Prop :=
  IsAbsorbingSet f C (periodicCore f C)

lemma hasMinimalAbsorbingSet_def (f : α → α) (C : Set α) :
    HasMinimalAbsorbingSet f C = IsAbsorbingSet f C (periodicCore f C) := rfl

@[simp, grind =]
lemma hasMinimalAbsorbingSet_iff {f : α → α} {C : Set α} :
    HasMinimalAbsorbingSet f C ↔ IsAbsorbingSet f C (periodicCore f C) := Iff.rfl

lemma HasMinimalAbsorbingSet.subset_isAbsorbingSet {f : α → α} {C Λ : Set α}
    (hmin : HasMinimalAbsorbingSet f C) (hΛ : IsAbsorbingSet f C Λ) :
    periodicCore f C ⊆ Λ := by
  rw [periodicCore_eq_sInter_isAbsorbingSet hmin.1 hmin.2.1]
  exact sInter_subset_of_mem hΛ

lemma HasMinimalAbsorbingSet.nonempty {f : α → α} {C : Set α}
    (hmin : HasMinimalAbsorbingSet f C) : (periodicCore f C).Nonempty :=
  IsAbsorbingSet.nonempty hmin

/-- The components $\mathcal{M}_i[\tilde{w}, C]$ of the minimal absorbing set, defined as the
equivalence classes of `OrbRel f` inside `periodicCore f C` (Def. 4.4). -/
def minimalAbsorbingComponents (f : α → α) (C : Set α) : Set (Set α) :=
  {K : Set α | ∃ x ∈ periodicCore f C, K = {y ∈ periodicCore f C | OrbRel f x y}}

lemma minimalAbsorbingComponents_def (f : α → α) (C : Set α) :
    minimalAbsorbingComponents f C =
      {K : Set α | ∃ x ∈ periodicCore f C, K = {y ∈ periodicCore f C | OrbRel f x y}} := rfl

/-- The basin of attraction $\mathcal{B}[K] = \{x \in C : \exists i \in \mathbb{N},\,
f^i(x) \in K\}$ of a component $K$ in `C` (Def. 4.4). -/
def componentBasin (f : α → α) (C K : Set α) : Set α :=
  {x ∈ C | ∃ i : ℕ, f^[i] x ∈ K}

lemma componentBasin_def (f : α → α) (C K : Set α) :
    componentBasin f C K = {x ∈ C | ∃ i : ℕ, f^[i] x ∈ K} := rfl

@[simp, grind =]
lemma mem_componentBasin_iff {f : α → α} {C K : Set α} {x : α} :
    x ∈ componentBasin f C K ↔ x ∈ C ∧ ∃ i : ℕ, f^[i] x ∈ K := Iff.rfl

lemma eq_forwardOrbit_of_mem_periodicCore {f : α → α} {C : Set α} (hf : MapsTo f C C)
    {x : α} (hx : x ∈ periodicCore f C) :
    {y ∈ periodicCore f C | OrbRel f x y} = {y : α | ∃ k : ℕ, f^[k] x = y} := by
  ext y
  simp only [mem_ofPred_eq, mem_periodicCore_iff]
  constructor
  · rintro ⟨⟨_, hy_per⟩, j, k, hjk⟩
    obtain ⟨p, hp0, hpy⟩ := hy_per
    obtain ⟨m, hm⟩ := exists_nat_gt k
    have hmul : f^[m * p] y = y := (hpy.const_mul m).eq
    have hk_le : k ≤ m * p := (hm.le).trans (Nat.le_mul_of_pos_right m hp0)
    refine ⟨(m * p - k) + j, ?_⟩
    rw [iterate_add_apply, hjk, ← iterate_add_apply, Nat.sub_add_cancel hk_le, hmul]
  · rintro ⟨k, rfl⟩
    obtain ⟨p, hp0, hpx⟩ := hx.2
    refine ⟨⟨hf.iterate k hx.1, p, hp0, ?_⟩, k, 0, rfl⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← iterate_add_apply, add_comm p k,
      iterate_add_apply, hpx.eq]

/-- Corollary 4.3 (orbit identification): each component of the minimal absorbing set equals the
periodic forward orbit of any of its members. -/
theorem eq_orbit_of_mem_minimalAbsorbingComponents {f : α → α} {C K : Set α}
    (hf : MapsTo f C C) (hK : K ∈ minimalAbsorbingComponents f C) :
    ∃ x ∈ periodicCore f C, K = {y : α | ∃ k : ℕ, f^[k] x = y} := by
  rcases hK with ⟨x, hx, rfl⟩
  exact ⟨x, hx, eq_forwardOrbit_of_mem_periodicCore hf hx⟩

/-- Corollary 4.3 (finiteness & nonemptiness): every component in `minimalAbsorbingComponents f C`
is finite and nonempty. -/
theorem finite_of_mem_minimalAbsorbingComponents {f : α → α} {C K : Set α}
    (hf : MapsTo f C C) (hK : K ∈ minimalAbsorbingComponents f C) :
    K.Finite ∧ K.Nonempty := by
  obtain ⟨x, ⟨_, p, hp0, hpx⟩, rfl⟩ := eq_orbit_of_mem_minimalAbsorbingComponents hf hK
  refine ⟨?_, ⟨x, 0, rfl⟩⟩
  have hsub : {y : α | ∃ k : ℕ, f^[k] x = y} ⊆ (fun k : Fin p ↦ f^[k.1] x) '' Set.univ := by
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨k % p, Nat.mod_lt k hp0⟩, mem_univ _, ?_⟩
    have hdiv : k = k % p + (k / p) * p := by
      rw [Nat.mul_comm, add_comm, Nat.div_add_mod]
    conv_rhs => rw [hdiv, iterate_add_apply, (hpx.const_mul (k / p)).eq]
  exact ((Set.finite_univ : (Set.univ : Set (Fin p)).Finite).image _).subset hsub

/-- Corollary 4.3 ($f$-invariance): each component satisfies `f '' K = K`. -/
theorem image_eq_of_mem_minimalAbsorbingComponents {f : α → α} {C K : Set α}
    (hf : MapsTo f C C) (hK : K ∈ minimalAbsorbingComponents f C) :
    f '' K = K := by
  obtain ⟨x, ⟨_, p, hp0, hpx⟩, rfl⟩ := eq_orbit_of_mem_minimalAbsorbingComponents hf hK
  ext y
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k + 1, iterate_succ_apply' f k x⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | zero =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
      refine ⟨f^[m] x, ⟨m, rfl⟩, ?_⟩
      rw [← iterate_succ_apply' f m x, hpx.eq]
      rfl
    | succ k => exact ⟨f^[k] x, ⟨k, rfl⟩, (iterate_succ_apply' f k x).symm⟩

lemma subset_periodicCore_of_mem_minimalAbsorbingComponents {f : α → α} {C K : Set α}
    (hK : K ∈ minimalAbsorbingComponents f C) : K ⊆ periodicCore f C := by
  rcases hK with ⟨x, _, rfl⟩
  exact fun _ hy ↦ hy.1

lemma sUnion_minimalAbsorbingComponents {f : α → α} {C : Set α} :
    ⋃₀ minimalAbsorbingComponents f C = periodicCore f C := by
  ext x
  simp only [mem_sUnion, minimalAbsorbingComponents, mem_ofPred_eq]
  constructor
  · rintro ⟨K, ⟨y, _, rfl⟩, hyK⟩; exact hyK.1
  · intro hx
    exact ⟨{z ∈ periodicCore f C | OrbRel f x z}, ⟨x, hx, rfl⟩, hx, (orbRel_equivalence f).refl x⟩

lemma pairwiseDisjoint_minimalAbsorbingComponents {f : α → α} {C : Set α} :
    (minimalAbsorbingComponents f C).PairwiseDisjoint id := by
  rintro K₁ ⟨x₁, hx₁, rfl⟩ K₂ ⟨x₂, hx₂, rfl⟩ hne
  change Disjoint _ _
  rw [disjoint_left]
  intro y hy₁ hy₂
  apply hne
  ext z
  have hrel : OrbRel f x₁ x₂ :=
    (orbRel_equivalence f).trans hy₁.2 ((orbRel_equivalence f).symm hy₂.2)
  exact ⟨fun hz ↦ ⟨hz.1, (orbRel_equivalence f).trans ((orbRel_equivalence f).symm hrel) hz.2⟩,
    fun hz ↦ ⟨hz.1, (orbRel_equivalence f).trans hrel hz.2⟩⟩

lemma iUnion_componentBasin_eq {f : α → α} {C : Set α} (hmin : HasMinimalAbsorbingSet f C) :
    (⋃ K ∈ minimalAbsorbingComponents f C, componentBasin f C K) = C := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_componentBasin_iff]
  refine ⟨fun ⟨_, _, hxC, _⟩ ↦ hxC, fun hxC ↦ ?_⟩
  obtain ⟨N, hN⟩ := hmin.2.2.2 x hxC
  have hz : f^[N] x ∈ periodicCore f C := hN N le_rfl
  refine ⟨{y ∈ periodicCore f C | OrbRel f (f^[N] x) y}, ⟨f^[N] x, hz, rfl⟩, hxC, N, ?_⟩
  exact ⟨hz, (orbRel_equivalence f).refl (f^[N] x)⟩

lemma componentBasin_disjoint {f : α → α} {C K₁ K₂ : Set α} (hf : MapsTo f C C)
    (hK₁ : K₁ ∈ minimalAbsorbingComponents f C) (hK₂ : K₂ ∈ minimalAbsorbingComponents f C)
    (hne : K₁ ≠ K₂) : Disjoint (componentBasin f C K₁) (componentBasin f C K₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i₁, hi₁⟩ := hx₁.2
  obtain ⟨i₂, hi₂⟩ := hx₂.2
  have himap₁ : MapsTo f K₁ K₁ :=
    mapsTo_iff_image_subset.mpr (image_eq_of_mem_minimalAbsorbingComponents hf hK₁).subset
  have himap₂ : MapsTo f K₂ K₂ :=
    mapsTo_iff_image_subset.mpr (image_eq_of_mem_minimalAbsorbingComponents hf hK₂).subset
  let m := max i₁ i₂
  have hm₁ : f^[m] x ∈ K₁ := by
    have : f^[m - i₁] (f^[i₁] x) ∈ K₁ := himap₁.iterate (m - i₁) hi₁
    rwa [← iterate_add_apply, Nat.sub_add_cancel (le_max_left i₁ i₂)] at this
  have hm₂ : f^[m] x ∈ K₂ := by
    have : f^[m - i₂] (f^[i₂] x) ∈ K₂ := himap₂.iterate (m - i₂) hi₂
    rwa [← iterate_add_apply, Nat.sub_add_cancel (le_max_right i₁ i₂)] at this
  exact Set.disjoint_left.mp (pairwiseDisjoint_minimalAbsorbingComponents hK₁ hK₂ hne) hm₁ hm₂

/-- Theorem 4.4 (abstract finite form): every nonempty finite `f`-invariant set `C` admits a
minimal absorbing set. -/
theorem hasMinimalAbsorbingSet_of_finite {f : α → α} {C : Set α} (hC_ne : C.Nonempty)
    (hC_fin : C.Finite) (hf : MapsTo f C C) : HasMinimalAbsorbingSet f C := by
  have _ : Finite C := hC_fin
  let Abs : Type _ := {Λ : Set α // IsAbsorbingSet f C Λ}
  have _ : Nonempty Abs := ⟨⟨C, isAbsorbingSet_self hC_ne hf⟩⟩
  have hAbs_sub : Function.Injective (fun a : Abs ↦ ({x : C | x.1 ∈ a.1} : Set C)) := by
    intro a b h
    apply Subtype.ext
    ext x
    constructor
    · intro hx; exact (Set.ext_iff.mp h ⟨x, a.2.2.2.1 hx⟩).mp hx
    · intro hx; exact (Set.ext_iff.mp h ⟨x, b.2.2.2.1 hx⟩).mpr hx
  have _ : Finite Abs := Finite.of_injective _ hAbs_sub
  have hinter : IsAbsorbingSet f C (⋂ a : Abs, a.1) := isAbsorbingSet_iInter fun a ↦ a.2
  have heq : (⋂ a : Abs, a.1) = ⋂₀ {Λ : Set α | IsAbsorbingSet f C Λ} := by
    ext x; simp [Abs]
  rw [hasMinimalAbsorbingSet_iff, periodicCore_eq_sInter_isAbsorbingSet hC_ne hf, ← heq]
  exact hinter

/-- Theorem 4.4 (bounded subset of $\mathcal{D}^n(\delta)$): any nonempty bounded
$\tilde{w}$-invariant subset $C \subseteq \mathcal{D}^n(\delta)$ admits a minimal absorbing
set. -/
theorem hasMinimalAbsorbingSet_of_isBounded {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} (hδ : 0 < δ)
    {f : E → E} {C : Set E} (hCD : C ⊆ discretizationLattice b δ) (hC_ne : C.Nonempty)
    (hC_bdd : Bornology.IsBounded C) (hf : MapsTo f C C) : HasMinimalAbsorbingSet f C :=
  hasMinimalAbsorbingSet_of_finite hC_ne
    ((isBounded_inter_lattice_finite b hδ hC_bdd).subset (subset_inter Subset.rfl hCD)) hf

/-- Theorem 4.5 (domain inheritance of minimality): if `C` has a minimal absorbing set for `f`
and `C` is absorbing for `f` in `D`, then `D` also has a minimal absorbing set and the two
minimal absorbing sets coincide (`M[f, C] = M[f, D]`). -/
theorem hasMinimalAbsorbingSet_inherit {f : α → α} {C D : Set α}
    (hmin : HasMinimalAbsorbingSet f C) (hCD : IsAbsorbingSet f D C) :
    HasMinimalAbsorbingSet f D ∧ periodicCore f C = periodicCore f D := by
  have heq : periodicCore f C = periodicCore f D := by
    refine Subset.antisymm (fun x ⟨hxC, hx_per⟩ ↦ ⟨hCD.2.2.1 hxC, hx_per⟩) ?_
    rw [periodicCore_eq_sInter_isAbsorbingSet hCD.1 hCD.2.1]
    exact sInter_subset_of_mem (hmin.trans hCD)
  refine ⟨?_, heq⟩
  rw [hasMinimalAbsorbingSet_iff, ← heq]
  exact hmin.trans hCD

theorem periodicCore_eq_of_isAbsorbingSet {f : α → α} {C D : Set α}
    (hmin : HasMinimalAbsorbingSet f C) (hCD : IsAbsorbingSet f D C) :
    periodicCore f C = periodicCore f D :=
  (hasMinimalAbsorbingSet_inherit hmin hCD).2

end AbsorbingSets

/-! ### Section 4.3: Contraction Shadowing and Minimal Absorbing Sets of Contractions -/

section ContractionRoundoff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Existence and uniqueness of the fixed point of any contraction on finite-dimensional `E`. -/
theorem contraction_existsUnique_fixedPoint (b : Module.Basis (Fin n) ℝ E) {r : ℝ≥0} {w : E → E}
    (hw : ContractingWith r w) : ∃! x_f : E, w x_f = x_f := by
  have _ : Nonempty E := ⟨0⟩
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact ⟨hw.fixedPoint w, hw.fixedPoint_isFixedPt.eq, fun y hy ↦ hw.fixedPoint_unique hy⟩

/-- Lemma 4.6: for any contraction `w` on `E` with factor `r < 1`, the
iterates of its $\delta$-roundoff stay within $\theta(1 - r)^{-1}$ of the exact iterates for all
`i : ℕ`. -/
theorem dist_iterate_roundoffMap_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) (x : E) (i : ℕ) :
    dist ((roundoffMap b δ w)^[i] x) (w^[i] x) ≤ halfCubeDiam b δ / (1 - (r : ℝ)) := by
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hw.1
  have hr_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr_lt
  have hθ : 0 ≤ halfCubeDiam b δ := halfCubeDiam_nonneg b δ
  induction i with
  | zero => simp [div_nonneg hθ hr_pos.le]
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    calc dist (roundoffMap b δ w ((roundoffMap b δ w)^[i] x)) (w (w^[i] x))
        ≤ dist (roundoffMap b δ w ((roundoffMap b δ w)^[i] x)) (w ((roundoffMap b δ w)^[i] x)) +
            dist (w ((roundoffMap b δ w)^[i] x)) (w (w^[i] x)) := dist_triangle _ _ _
      _ ≤ halfCubeDiam b δ + (r : ℝ) * dist ((roundoffMap b δ w)^[i] x) (w^[i] x) :=
          add_le_add (dist_roundoffMap_le b hδ w _) (hw.2.dist_le_mul _ _)
      _ ≤ halfCubeDiam b δ + (r : ℝ) * (halfCubeDiam b δ / (1 - (r : ℝ))) := by
          gcongr
      _ = halfCubeDiam b δ / (1 - (r : ℝ)) := by
          field_simp [hr_pos.ne']
          ring

/-- Theorem 4.7 (forward invariance): $\tilde{w}$ maps
$\Lambda(x_f, r_0) = \overline{B}(x_f, \theta(1-r)^{-1}) \cap \mathcal{D}^n(\delta)$ into
itself. -/
theorem mapsTo_closedBall_inter_lattice (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) {x_f : E} (hx_f : w x_f = x_f) :
    MapsTo (roundoffMap b δ w)
      (Metric.closedBall x_f (halfCubeDiam b δ / (1 - (r : ℝ))) ∩ discretizationLattice b δ)
      (Metric.closedBall x_f (halfCubeDiam b δ / (1 - (r : ℝ))) ∩ discretizationLattice b δ) := by
  intro x ⟨hx_ball, _⟩
  refine ⟨?_, roundoffMap_mem_lattice b δ w x⟩
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hw.1
  have hr_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr_lt
  rw [Metric.mem_closedBall] at hx_ball ⊢
  calc dist (roundoffMap b δ w x) x_f
      ≤ dist (roundoffMap b δ w x) (w x) + dist (w x) x_f := dist_triangle _ _ _
    _ = dist (roundoffMap b δ w x) (w x) + dist (w x) (w x_f) := by rw [hx_f]
    _ ≤ halfCubeDiam b δ + (r : ℝ) * dist x x_f :=
        add_le_add (dist_roundoffMap_le b hδ w x) (hw.2.dist_le_mul x x_f)
    _ ≤ halfCubeDiam b δ + (r : ℝ) * (halfCubeDiam b δ / (1 - (r : ℝ))) := by gcongr
    _ = halfCubeDiam b δ / (1 - (r : ℝ)) := by
        field_simp [hr_pos.ne']
        ring

/-- Theorem 4.7: for the $\delta$-roundoff of a contraction `w` on `E`
with fixed point `x_f` and contraction factor `r < 1`,
$\Lambda(x_f, r_0) = \overline{B}(x_f, \theta(1-r)^{-1}) \cap \mathcal{D}^n(\delta)$ is an
absorbing set for $\tilde{w}$ in $\mathcal{D}^n(\delta)$. -/
theorem isAbsorbingSet_closedBall_inter_lattice (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) {x_f : E} (hx_f : w x_f = x_f) :
    IsAbsorbingSet (roundoffMap b δ w) (discretizationLattice b δ)
      (Metric.closedBall x_f (halfCubeDiam b δ / (1 - (r : ℝ))) ∩ discretizationLattice b δ) := by
  let r₀ := halfCubeDiam b δ / (1 - (r : ℝ))
  refine ⟨⟨0, zero_mem_discretizationLattice b δ⟩, mapsTo_roundoffMap_lattice b δ w,
    Set.inter_subset_right, fun x hx ↦ ?_⟩
  let S : Set E := (Metric.closedBall x_f (r₀ + 1) ∩ discretizationLattice b δ) \
    Metric.closedBall x_f r₀
  have hS_fin : S.Finite := (finite_closedBall_inter_lattice b hδ x_f (r₀ + 1)).subset sdiff_subset
  obtain ⟨ε, hε0, hε_eq⟩ : ∃ ε > 0,
      ∀ y ∈ discretizationLattice b δ, dist y x_f < r₀ + ε → y ∈ Metric.closedBall x_f r₀ := by
    by_cases hS_ne : S.Nonempty
    · let Sfin := hS_fin.toFinset
      have hSfin_ne : Sfin.Nonempty := (Set.Finite.toFinset_nonempty hS_fin).mpr hS_ne
      let dmin : ℝ := Sfin.inf' hSfin_ne (fun y ↦ dist y x_f)
      have hdmin_gt : r₀ < dmin := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        have hyS : y ∈ S := (hS_fin.mem_toFinset).mp hy
        exact lt_of_not_ge (by simpa [Metric.mem_closedBall] using hyS.2)
      refine ⟨min ((dmin - r₀) / 2) (1 / 2), lt_min (half_pos (sub_pos.mpr hdmin_gt)) (by norm_num),
        fun y hyD hy_lt ↦ ?_⟩
      by_contra hy_not
      have hyS : y ∈ S := by
        refine ⟨⟨Metric.mem_closedBall.mpr ?_, hyD⟩, hy_not⟩
        linarith [hy_lt, min_le_right ((dmin - r₀) / 2) (1 / 2)]
      have hle : dmin ≤ dist y x_f :=
        Finset.inf'_le (fun z ↦ dist z x_f) (hS_fin.mem_toFinset.mpr hyS)
      linarith [hy_lt, min_le_left ((dmin - r₀) / 2) (1 / 2), sub_pos.mpr hdmin_gt]
    · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
      refine ⟨1 / 2, by norm_num, fun y hyD hy_lt ↦ ?_⟩
      by_contra hy_not
      have hyS : y ∈ S :=
        ⟨⟨Metric.mem_closedBall.mpr (hy_lt.le.trans (by linarith)), hyD⟩, hy_not⟩
      rw [hS_ne] at hyS
      exact hyS
  have htend_iter : Tendsto (fun i : ℕ ↦ w^[i] x) atTop (𝓝 x_f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hpow : Tendsto (fun i : ℕ ↦ (r : ℝ) ^ i * dist x x_f) atTop (𝓝 (0 * dist x x_f)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg (NNReal.coe_lt_one.mpr hw.1)).mul_const _
    rw [zero_mul] at hpow
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) hpow
    have hfix : w^[i] x_f = x_f := Function.IsFixedPt.iterate hx_f i
    conv_lhs => rw [← hfix]
    simpa only [NNReal.coe_pow] using (hw.2.iterate i).dist_le_mul x x_f
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_iter ε hε0
  refine ⟨N, fun i hi ↦ ?_⟩
  have hiD : (roundoffMap b δ w)^[i] x ∈ discretizationLattice b δ :=
    (mapsTo_roundoffMap_lattice b δ w).iterate i hx
  have hdist_exact : dist (w^[i] x) x_f < ε := hN i hi
  have hdist_shadow : dist ((roundoffMap b δ w)^[i] x) (w^[i] x) ≤ r₀ :=
    dist_iterate_roundoffMap_le b hδ hw x i
  have hlt_sum : dist ((roundoffMap b δ w)^[i] x) x_f < r₀ + ε :=
    (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt hdist_shadow hdist_exact)
  exact ⟨hε_eq _ hiD hlt_sum, hiD⟩

/-- Concrete counterexample to the proof-step radius assertion in `main.tex` line 307
(`arXiv:2410.15139v1`, proof of Theorem 4.7 `\label{thm_alpha_eps}`): on `ℝ` with standard basis
`Module.Basis.singleton (Fin 1) ℝ`, $\delta = 1$, and contraction $w(x) = \frac{2}{3}x$
($r = 2/3$, fixed point $x_f = 0$, $r_0 = \theta(1-r)^{-1} = 3/2$), the minimum distance from $x_f$
on $\Lambda^C(x_f, r_0) = \mathcal{D}^1(1) \setminus \Lambda(x_f, r_0)$ is $\varepsilon = 2 > r_0$,
yet $\Lambda(x_f, r_0 + \varepsilon/2) \ne \Lambda(x_f, r_0)$ (since $r_0 + \varepsilon/2 = 5/2$
captures $2 \in \Lambda^C$), whereas the repaired radius $(r_0 + \varepsilon)/2 =
r_0 + (\varepsilon - r_0)/2 = 7/4$ satisfies $\Lambda(x_f, (r_0 + \varepsilon)/2) =
\Lambda(x_f, r_0)$. -/
theorem counterexample_thm_alpha_eps_proof_radius :
    let b := Module.Basis.singleton (Fin 1) ℝ
    let δ : ℝ := 1
    let w : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * x
    let r : ℝ≥0 := 2 / 3
    let x_f : ℝ := 0
    let r₀ : ℝ := halfCubeDiam b δ / (1 - (r : ℝ))
    let Λ₀ : Set ℝ := Metric.closedBall x_f r₀ ∩ discretizationLattice b δ
    let ε : ℝ := 2
    ContractingWith r w ∧
    w x_f = x_f ∧
    r₀ = 3 / 2 ∧
    r₀ < ε ∧
    IsLeast {d : ℝ | ∃ y ∈ discretizationLattice b δ \ Λ₀, dist y x_f = d} ε ∧
    Metric.closedBall x_f (r₀ + ε / 2) ∩ discretizationLattice b δ ≠ Λ₀ ∧
    Metric.closedBall x_f (r₀ + (ε - r₀) / 2) ∩ discretizationLattice b δ = Λ₀ := by
  let b := Module.Basis.singleton (Fin 1) ℝ
  let δ : ℝ := 1
  let w : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * x
  let r : ℝ≥0 := 2 / 3
  let x_f : ℝ := 0
  let r₀ : ℝ := halfCubeDiam b δ / (1 - (r : ℝ))
  let Λ₀ : Set ℝ := Metric.closedBall x_f r₀ ∩ discretizationLattice b δ
  let ε : ℝ := 2
  change ContractingWith r w ∧ w x_f = x_f ∧ r₀ = 3 / 2 ∧ r₀ < ε ∧
    IsLeast {d : ℝ | ∃ y ∈ discretizationLattice b δ \ Λ₀, dist y x_f = d} ε ∧
    Metric.closedBall x_f (r₀ + ε / 2) ∩ discretizationLattice b δ ≠ Λ₀ ∧
    Metric.closedBall x_f (r₀ + (ε - r₀) / 2) ∩ discretizationLattice b δ = Λ₀
  have hdiam_eq : Metric.diam (gridCube b δ 0) = 1 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
      rw [mem_gridCube_iff] at hx hy
      have hx0 := hx 0
      have hy0 := hy 0
      simp only [b, Module.Basis.singleton_repr, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add,
        δ, mul_one] at hx0 hy0
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hx0 : (-1 / 2 : ℝ) ∈ gridCube b δ 0 := by
        rw [mem_gridCube_iff]
        intro i
        simp only [b, Module.Basis.singleton_repr, Pi.zero_apply, Int.cast_zero, zero_sub,
          zero_add, δ, mul_one]
        constructor <;> norm_num
      have hyk : ∀ k : ℕ, (1 / 2 - 1 / ((k : ℝ) + 3) : ℝ) ∈ gridCube b δ 0 := fun k ↦ by
        rw [mem_gridCube_iff]
        intro i
        simp only [b, Module.Basis.singleton_repr, Pi.zero_apply, Int.cast_zero, zero_sub,
          zero_add, δ, mul_one]
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
        have hk1 : 1 / ((k : ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact ⟨by linarith, by linarith⟩
      have hdist_le : ∀ k : ℕ,
          (1 - 1 / ((k : ℝ) + 3) : ℝ) ≤ Metric.diam (gridCube b δ 0) := fun k ↦ by
        have hdk : dist (-1 / 2 : ℝ) (1 / 2 - 1 / ((k : ℝ) + 3)) = 1 - 1 / ((k : ℝ) + 3) := by
          rw [Real.dist_eq, abs_of_nonpos]
          · ring
          · have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 3) := by positivity
            have : 1 / ((k : ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            linarith
        rw [← hdk]
        exact Metric.dist_le_diam_of_mem (isBounded_gridCube b δ 0) hx0 (hyk k)
      have htend : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 3) : ℝ)) atTop (𝓝 1) := by
        have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
      exact le_of_tendsto htend (Eventually.of_forall hdist_le)
  have hr₀_eq : r₀ = 3 / 2 := by
    have hθ : halfCubeDiam b δ = 1 / 2 := by rw [halfCubeDiam_def, hdiam_eq]
    rw [show r₀ = halfCubeDiam b δ / (1 - (r : ℝ)) from rfl, hθ]
    norm_num [r]
  have hlat_iff : ∀ y : ℝ, y ∈ discretizationLattice b δ ↔ ∃ k : ℤ, (k : ℝ) = y := fun y ↦ by
    rw [mem_discretizationLattice_iff]
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m 0, ?_⟩
      have hr := repr_gridPoint b δ m 0
      simpa [b, Module.Basis.singleton_repr, δ] using hr.symm
    · rintro ⟨k, rfl⟩
      refine ⟨fun _ ↦ k, ?_⟩
      have hr := repr_gridPoint b δ (fun _ ↦ k) 0
      simpa [b, Module.Basis.singleton_repr, δ] using hr
  have hw_contr : ContractingWith r w := by
    refine ⟨by norm_num [r], LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, show w x - w y = (2 / 3 : ℝ) * (x - y) by ring,
      abs_mul, abs_of_nonneg (by norm_num)]
    rfl
  refine ⟨hw_contr, by norm_num [w, x_f], hr₀_eq, by norm_num [hr₀_eq, ε], ?_, ?_, ?_⟩
  · refine ⟨⟨2, ⟨(hlat_iff 2).mpr ⟨2, by norm_num⟩, fun hmem ↦ ?_⟩, ?_⟩, ?_⟩
    · have hball := Metric.mem_closedBall.mp hmem.1
      rw [Real.dist_eq, hr₀_eq] at hball
      norm_num [x_f] at hball
    · norm_num [Real.dist_eq, x_f, ε]
    · rintro d ⟨y, ⟨hy_lat, hy_not⟩, rfl⟩
      obtain ⟨k, rfl⟩ := (hlat_iff y).mp hy_lat
      have hk_gt : (3 / 2 : ℝ) < |(k : ℝ)| := by
        by_contra hle
        push Not at hle
        exact hy_not ⟨Metric.mem_closedBall.mpr (by
          dsimp only [x_f]
          rw [Real.dist_eq, hr₀_eq, sub_zero]
          exact hle), hy_lat⟩
      have hk_int : 2 ≤ |k| := by
        by_contra hk_lt
        have hk_bound : |k| ≤ 1 := by omega
        have hk_real : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk_bound
        linarith
      have hge : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk_int
      simpa only [Real.dist_eq, x_f, sub_zero, ε] using hge
  · intro heq
    have h2_mem : (2 : ℝ) ∈ Metric.closedBall x_f (r₀ + ε / 2) ∩ discretizationLattice b δ := by
      refine ⟨Metric.mem_closedBall.mpr ?_, (hlat_iff 2).mpr ⟨2, by norm_num⟩⟩
      rw [Real.dist_eq, hr₀_eq]
      norm_num [x_f, ε]
    rw [heq] at h2_mem
    have hball := Metric.mem_closedBall.mp h2_mem.1
    rw [Real.dist_eq, hr₀_eq] at hball
    norm_num [x_f] at hball
  · ext y
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, Λ₀, Real.dist_eq, x_f, sub_zero, hr₀_eq, ε]
    refine ⟨fun ⟨hy_le, hy_lat⟩ ↦ ⟨?_, hy_lat⟩, fun ⟨hy_le, hy_lat⟩ ↦ ⟨by linarith, hy_lat⟩⟩
    obtain ⟨k, rfl⟩ := (hlat_iff y).mp hy_lat
    have hk_le : |(k : ℝ)| < 2 := by linarith
    have hk_int : |k| < 2 := by exact_mod_cast hk_le
    have hk_one : |k| ≤ 1 := by omega
    have hk_real : |(k : ℝ)| ≤ 1 := by exact_mod_cast hk_one
    linarith

/-- Helper: $\Lambda(x_f, r_0)$ is nonempty because $\widetilde{x_f} \in \Lambda(x_f, r_0)$. -/
lemma roundoff_fixedPoint_mem_closedBall_inter_lattice (b : Module.Basis (Fin n) ℝ E)
    {δ : ℝ} (hδ : 0 < δ) {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) (x_f : E) :
    roundoff b δ x_f ∈
      Metric.closedBall x_f (halfCubeDiam b δ / (1 - (r : ℝ))) ∩ discretizationLattice b δ := by
  refine ⟨Metric.mem_closedBall.mpr ?_, roundoff_mem_lattice b δ x_f⟩
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hw.1
  have hr_pos : 0 < 1 - (r : ℝ) := sub_pos.mpr hr_lt
  have hr_le : 1 - (r : ℝ) ≤ 1 := sub_le_self 1 r.coe_nonneg
  calc dist (roundoff b δ x_f) x_f
      ≤ halfCubeDiam b δ := dist_roundoff_le b hδ x_f
    _ ≤ halfCubeDiam b δ / (1 - (r : ℝ)) :=
        le_div_self (halfCubeDiam_nonneg b δ) hr_pos hr_le

/-- Corollary 4.8: for any contraction `w` on `E`, the
$\delta$-roundoff $\tilde{w}$ admits a minimal absorbing set $\mathcal{M}[\tilde{w}]$ on
$\mathcal{D}^n(\delta)$. -/
theorem hasMinimalAbsorbingSet_contraction (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) :
    HasMinimalAbsorbingSet (roundoffMap b δ w) (discretizationLattice b δ) := by
  obtain ⟨x_f, hx_f, _⟩ := contraction_existsUnique_fixedPoint b hw
  let r₀ := halfCubeDiam b δ / (1 - (r : ℝ))
  let Λ := Metric.closedBall x_f r₀ ∩ discretizationLattice b δ
  have hΛ_ne : Λ.Nonempty := ⟨_, roundoff_fixedPoint_mem_closedBall_inter_lattice b hδ hw x_f⟩
  have hΛ_fin : Λ.Finite := finite_closedBall_inter_lattice b hδ x_f r₀
  have hΛ_map : MapsTo (roundoffMap b δ w) Λ Λ := mapsTo_closedBall_inter_lattice b hδ hw hx_f
  have hΛ_min : HasMinimalAbsorbingSet (roundoffMap b δ w) Λ :=
    hasMinimalAbsorbingSet_of_finite hΛ_ne hΛ_fin hΛ_map
  have hΛ_abs : IsAbsorbingSet (roundoffMap b δ w) (discretizationLattice b δ) Λ :=
    isAbsorbingSet_closedBall_inter_lattice b hδ hw hx_f
  exact (hasMinimalAbsorbingSet_inherit hΛ_min hΛ_abs).1

/-- Corollary 4.8 (containment in $\Lambda(x_f, r_0)$): every point of $\mathcal{M}[\tilde{w}]$
lies in $\Lambda(x_f, \theta(1-r)^{-1})$. -/
theorem periodicCore_contraction_subset (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) {x_f : E} (hx_f : w x_f = x_f) :
    periodicCore (roundoffMap b δ w) (discretizationLattice b δ) ⊆
      Metric.closedBall x_f (halfCubeDiam b δ / (1 - (r : ℝ))) ∩ discretizationLattice b δ := by
  have hmin := hasMinimalAbsorbingSet_contraction b hδ hw
  have habs := isAbsorbingSet_closedBall_inter_lattice b hδ hw hx_f
  exact hmin.subset_isAbsorbingSet habs

/-- Corollary 4.8 (finiteness): $\mathcal{M}[\tilde{w}]$ is finite for the $\delta$-roundoff of
any contraction `w`. -/
theorem finite_periodicCore_contraction (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) :
    (periodicCore (roundoffMap b δ w) (discretizationLattice b δ)).Finite := by
  obtain ⟨x_f, hx_f, _⟩ := contraction_existsUnique_fixedPoint b hw
  exact (finite_closedBall_inter_lattice b hδ x_f
    (halfCubeDiam b δ / (1 - (r : ℝ)))).subset (periodicCore_contraction_subset b hδ hw hx_f)

/-- Corollary 4.8 (cardinality bound): $|\mathcal{M}[\tilde{w}]| \le |\Lambda(x_f, r_0)|$. -/
theorem ncard_periodicCore_contraction_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} {w : E → E} (hw : ContractingWith r w) {x_f : E} (hx_f : w x_f = x_f) :
    (periodicCore (roundoffMap b δ w) (discretizationLattice b δ)).ncard ≤
      (Metric.closedBall x_f (halfCubeDiam b δ / (1 - (r : ℝ))) ∩
        discretizationLattice b δ).ncard :=
  Set.ncard_le_ncard (periodicCore_contraction_subset b hδ hw hx_f)
    (finite_closedBall_inter_lattice b hδ _ _)

end ContractionRoundoff

end Papers.arxiv_2410_15139

