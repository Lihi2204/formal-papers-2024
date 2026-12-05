module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of Kansa collocation for elliptic equations by polyharmonic splines
   with random fictitious centers", arXiv:2410.03279, https://arxiv.org/abs/2410.03279. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03279.Main

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Numerical Test Problems and Concrete Domain Witnesses (`arXiv:2410.03279`)

This module formalizes the two numerical PDE test setups of Section 3 (`elliptic4.tex`,
lines 293–460) of Mohammadi, Sommariva, and Vianello, *"Unisolvence of Kansa collocation for
elliptic equations by polyharmonic splines with random fictitious centers"* (`arXiv:2410.03279`),
together with concrete non-degenerate intended-domain witnesses for the main theorem, under
standard Lean axioms:

1. **Unit square domain $\Omega = (0, 1)^2$ and boundary geometry**:
   * `unitSquare`, `isOpen_unitSquare`, `isBounded_unitSquare`, `isConnected_unitSquare`,
     `closure_unitSquare`, and `frontier_unitSquare`.
   * `dirichletSides`, `neumannSides`, `unitSquareNormal`,
     `isBoundaryPartition_pureDirichlet_unitSquare`, `isBoundaryPartition_testProblem2`, and
     `unitSquareNormal_ne_zero`.
2. **Uniform box-perturbation law $A_j = Y_j + \mathrm{Unif}((-\delta, \delta)^2)$**:
   * `unifInterval`, `boxPerturbProbMeasure`, and `perturbedCenter`.
   * `isProbabilityMeasure_boxPerturbProbMeasure`, `iIndepFun_perturbedCenter`, and
     `hasPDF_perturbedCenter`.
3. **Test problems 1 and 2, RMSE, uniform tensorial grids, and `5 × 5` witnesses**:
   * `collocationRMSE`, `collocationRMSE_nonneg`, `collocationRMSE_eq_zero_iff`, and
     `collocationRMSE_pureDirichlet_boundary_eq_zero`.
   * `exactTestSolution`, `identityPrincipalMatrix`, `unitDriftField`,
     `isEllipticOn_identityPrincipalMatrix`, `ellipticOp_testProblem1_exactTestSolution`, and
     `ellipticOp_testProblem2_exactTestSolution`.
   * General-grid probability-1 nonsingularity theorems: `testProblem1_nonsingular`,
     `testProblem1_tps4_nonsingular`, `testProblem1_tps6_nonsingular`,
     `testProblem1_rp3_nonsingular`, `testProblem1_rp5_nonsingular`, `testProblem2_nonsingular`,
     `testProblem2_tps4_nonsingular`, `testProblem2_tps6_nonsingular`,
     `testProblem2_rp3_nonsingular`, and `testProblem2_rp5_nonsingular`.
   * Uniform $(n + 2) \times (n + 2)$ discretization tensorial grid on $[0, 1]^2$:
     `tensorInteriorNodes`, `tensorBoundaryNodes`, `tensorGridTargets`, `tensorGrid_card_tables`,
     `testProblem1_tensorGrid_nonsingular`, and `testProblem2_tensorGrid_nonsingular` (covering
     $N = 121, 441, 961, 1681$ for $n = 9, 19, 29, 39$ in Tables 1–4).
   * Concrete `5 × 5` (`N_I = 1`, `N_B = 4`, $\delta = 1/100$) collocation witnesses and joint
     non-vacuity theorem `nonvacuity_kansaMatrix_ae_isUnit`.

## Source correspondence

`elliptic4.tex` (Section 3, lines 293–460):
* Unit square domain $\Omega = (0, 1)^2$ and random perturbation
  $X = Y + (2\,\mathrm{rand} - 1)\delta$ (lines 295–300): `unitSquare`, `unifInterval`,
  `boxPerturbProbMeasure`, `perturbedCenter`, `isProbabilityMeasure_boxPerturbProbMeasure`,
  `iIndepFun_perturbedCenter`, `hasPDF_perturbedCenter`.
* Test problem 1 (Poisson with pure Dirichlet boundary conditions, lines 310–384):
  `isBoundaryPartition_pureDirichlet_unitSquare`, `exactTestSolution`, `identityPrincipalMatrix`,
  `ellipticOp_testProblem1_exactTestSolution`, `testProblem1_nonsingular`,
  `testProblem1_tps4_nonsingular`, `testProblem1_rp3_nonsingular`,
  `testProblem1WitnessMatrix`.
* Test problem 2 (convection-diffusion with $\vec{b} = (1, 1)$ and mixed Dirichlet–Neumann
  boundary conditions, lines 398–460): `dirichletSides`, `neumannSides`, `unitSquareNormal`,
  `isBoundaryPartition_testProblem2`, `unitDriftField`, `ellipticOp_testProblem2_exactTestSolution`,
  `testProblem2_nonsingular`, `testProblem2_tps4_nonsingular`, `testProblem2_rp3_nonsingular`,
  `testProblem2WitnessMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2410_03279

/-! ### 1. Unit Square Domain $\Omega = (0, 1)^2$ and Boundary Geometry -/

/-- The open unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional characterization of `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquare ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- The open unit square is nonempty, containing the midpoint `(1 / 2, 1 / 2)`. -/
theorem nonempty_unitSquare : unitSquare.Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_⟩
  rw [mem_unitSquare_iff]
  constructor <;> norm_num

/-- The open unit square is convex in $\mathbb{R}^2$. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitSquare_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · simpa using (convex_Ioo (0 : ℝ) 1) hx.1 hy.1 ha hb hab
  · simpa using (convex_Ioo (0 : ℝ) 1) hx.2 hy.2 ha hb hab

/-- The unit square $\Omega = (0, 1)^2$ is open in $\mathbb{R}^2$. -/
theorem isOpen_unitSquare : IsOpen unitSquare := by
  have heq : unitSquare =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Ioo 0 1 ∩
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Set.Ioo 0 1 := by
    ext x
    simp [mem_unitSquare_iff]
  rw [heq]
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

/-- The unit square $\Omega = (0, 1)^2$ is bounded in $\mathbb{R}^2$. -/
theorem isBounded_unitSquare : Bornology.IsBounded unitSquare := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_unitSquare_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1.1, hx.1.2]
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
    linarith
  nlinarith [norm_nonneg x]

/-- The unit square $\Omega = (0, 1)^2$ is connected in $\mathbb{R}^2$. -/
theorem isConnected_unitSquare : IsConnected unitSquare :=
  convex_unitSquare.isConnected nonempty_unitSquare

/-- The topological closure of $\Omega = (0, 1)^2$ is the closed unit square $[0, 1]^2$. -/
theorem closure_unitSquare :
    closure unitSquare =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := by
  let h : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := WithLp.toLp_ofLp 2
      right_inv := WithLp.ofLp_toLp 2
      continuous_toFun := PiLp.continuous_ofLp 2 _
      continuous_invFun := PiLp.continuous_toLp 2 _ }
  have hpre : unitSquare = h ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [h, mem_unitSquare_iff, Fin.forall_fin_two]
  rw [hpre, ← h.preimage_closure, closure_pi_set, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  ext x
  change (h x ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) ↔
    (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ 0 ≤ x 1 ∧ x 1 ≤ 1
  rw [Set.mem_univ_pi]
  exact Fin.forall_fin_two

/-- The topological boundary of $\Omega = (0, 1)^2$ is $[0, 1]^2 \setminus (0, 1)^2$. -/
theorem frontier_unitSquare :
    frontier unitSquare =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} \
        unitSquare := by
  rw [frontier, closure_unitSquare, isOpen_unitSquare.interior_eq]

/-- Dirichlet boundary portion for Test problem 2: the vertical sides
$\Gamma_1 = (\{0\} \times [0, 1]) \cup (\{1\} \times [0, 1])$. -/
def dirichletSides : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional characterization of `dirichletSides`. -/
theorem dirichletSides_def :
    dirichletSides =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `dirichletSides`. -/
@[simp, grind =]
theorem mem_dirichletSides_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ dirichletSides ↔ (x 0 = 0 ∨ x 0 = 1) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Neumann boundary portion for Test problem 2: the open horizontal sides
$\Gamma_2 = ((0, 1) \times \{0\}) \cup ((0, 1) \times \{1\})$. -/
def neumannSides : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x 1 = 0 ∨ x 1 = 1)}

/-- Definitional characterization of `neumannSides`. -/
theorem neumannSides_def :
    neumannSides =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x 1 = 0 ∨ x 1 = 1)} :=
  rfl

/-- Membership characterization for `neumannSides`. -/
@[simp, grind =]
theorem mem_neumannSides_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ neumannSides ↔ x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ (x 1 = 0 ∨ x 1 = 1) :=
  Iff.rfl

/-- Outward unit normal vector field on the horizontal sides `neumannSides` of `(0, 1)²`:
`(0, -1)` along `x₁ = 0` and `(0, 1)` along `x₁ = 1`. -/
noncomputable def unitSquareNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if x 1 = 0 then EuclideanSpace.single 1 (-1) else EuclideanSpace.single 1 1

/-- Definitional formula for `unitSquareNormal`. -/
theorem unitSquareNormal_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareNormal x =
      if x 1 = 0 then EuclideanSpace.single 1 (-1) else EuclideanSpace.single 1 1 :=
  rfl

/-- Along the bottom side `x₁ = 0`, `unitSquareNormal` equals `(0, -1)`. -/
theorem unitSquareNormal_apply_bottom {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) :
    unitSquareNormal x = EuclideanSpace.single 1 (-1) := by
  simp [unitSquareNormal_def, hx]

/-- Along the top side `x₁ = 1`, `unitSquareNormal` equals `(0, 1)`. -/
theorem unitSquareNormal_apply_top {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 1) :
    unitSquareNormal x = EuclideanSpace.single 1 1 := by
  simp [unitSquareNormal_def, hx]

/-- The outward unit normal `unitSquareNormal` is nonzero at every point of `neumannSides`. -/
theorem unitSquareNormal_ne_zero : ∀ Q ∈ neumannSides, unitSquareNormal Q ≠ 0 := by
  rintro Q ⟨_, h0 | h1⟩
  · rw [unitSquareNormal_apply_bottom h0]
    intro hzero
    have hval := congrFun (congrArg WithLp.ofLp hzero) 1
    simp at hval
  · rw [unitSquareNormal_apply_top h1]
    intro hzero
    have hval := congrFun (congrArg WithLp.ofLp hzero) 1
    simp at hval

/-- Pure Dirichlet boundary partition of `(0, 1)²`, with $\Gamma_1 = \partial \Omega$ and
$\Gamma_2 = \emptyset$. -/
theorem isBoundaryPartition_pureDirichlet_unitSquare :
    IsBoundaryPartition unitSquare (frontier unitSquare) ∅ :=
  ⟨(Set.union_empty _).symm, disjoint_empty _⟩

/-- Mixed Dirichlet–Neumann boundary partition of `(0, 1)²` into `dirichletSides` and
`neumannSides`. -/
theorem isBoundaryPartition_testProblem2 :
    IsBoundaryPartition unitSquare dirichletSides neumannSides := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [frontier_unitSquare, Set.mem_sdiff, Set.mem_ofPred_eq, mem_unitSquare_iff, Set.mem_union,
      mem_dirichletSides_iff, mem_neumannSides_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hnot⟩
      by_cases hx0_end : x 0 = 0 ∨ x 0 = 1
      · exact Or.inl ⟨hx0_end, hx1⟩
      · have hx0_open : x 0 ∈ Set.Ioo (0 : ℝ) 1 := by
          push Not at hx0_end
          exact ⟨lt_of_le_of_ne hx0.1 hx0_end.1.symm, lt_of_le_of_ne hx0.2 hx0_end.2⟩
        right
        refine ⟨hx0_open, ?_⟩
        by_contra hnot_end
        push Not at hnot_end
        exact hnot ⟨hx0_open, ⟨lt_of_le_of_ne hx1.1 hnot_end.1.symm,
          lt_of_le_of_ne hx1.2 hnot_end.2⟩⟩
    · rintro (⟨h0 | h0, hx1⟩ | ⟨hx0, h1 | h1⟩)
      · refine ⟨⟨?_, hx1⟩, fun h ↦ by linarith [h.1.1]⟩
        rw [h0]
        norm_num
      · refine ⟨⟨?_, hx1⟩, fun h ↦ by linarith [h.1.2]⟩
        rw [h0]
        norm_num
      · refine ⟨⟨⟨hx0.1.le, hx0.2.le⟩, ?_⟩, fun h ↦ by linarith [h.2.1]⟩
        rw [h1]
        norm_num
      · refine ⟨⟨⟨hx0.1.le, hx0.2.le⟩, ?_⟩, fun h ↦ by linarith [h.2.2]⟩
        rw [h1]
        norm_num
  · rw [Set.disjoint_left]
    rintro x ⟨hx0 | hx0, _⟩ ⟨hx0_open, _⟩
    · linarith [hx0_open.1]
    · linarith [hx0_open.2]

/-! ### 2. Uniform Box Perturbation Measure $A_j = Y_j + \mathrm{Unif}((-\delta, \delta)^2)$ -/

/-- One-dimensional uniform probability measure on the open interval `(a, b)`. -/
noncomputable def unifInterval (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • (volume : Measure ℝ).restrict (Set.Ioo a b)

/-- Definitional formula for `unifInterval`. -/
theorem unifInterval_def (a b : ℝ) :
    unifInterval a b = (ENNReal.ofReal (b - a))⁻¹ • (volume : Measure ℝ).restrict (Set.Ioo a b) :=
  rfl

/-- Whenever `a < b`, `unifInterval a b` is a probability measure. -/
theorem isProbabilityMeasure_unifInterval {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (unifInterval a b) := by
  refine ⟨?_⟩
  rw [unifInterval_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top

/-- For all endpoints `a, b : ℝ`, `unifInterval a b` is absolutely continuous with respect to
1-dimensional Lebesgue measure `volume`. -/
theorem unifInterval_absolutelyContinuous (a b : ℝ) :
    unifInterval a b ≪ (volume : Measure ℝ) :=
  (Measure.restrict_le_self.absolutelyContinuous).smul_left _

/-- Product probability measure on `Fin N → Fin 2 → ℝ` modeling independent uniform perturbations
`A_j ~ Y_j + Unif((-δ, δ)²)` around deterministic grid nodes `Y_j`. -/
noncomputable def boxPerturbProbMeasure {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) : Measure (Fin N → Fin 2 → ℝ) :=
  Measure.pi fun j ↦ Measure.pi fun c ↦ unifInterval (Y j c - δ) (Y j c + δ)

/-- Definitional formula for `boxPerturbProbMeasure`. -/
theorem boxPerturbProbMeasure_def {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    boxPerturbProbMeasure Y δ =
      Measure.pi fun j ↦ Measure.pi fun c ↦ unifInterval (Y j c - δ) (Y j c + δ) :=
  rfl

/-- The `j`-th random fictitious center extracted from a sample `ω : Fin N → Fin 2 → ℝ`. -/
def perturbedCenter {N : ℕ} (j : Fin N) (ω : Fin N → Fin 2 → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (ω j)

/-- Definitional formula for `perturbedCenter`. -/
theorem perturbedCenter_def {N : ℕ} (j : Fin N) (ω : Fin N → Fin 2 → ℝ) :
    perturbedCenter j ω = WithLp.toLp 2 (ω j) :=
  rfl

/-- Coordinate evaluation of `perturbedCenter`. -/
@[simp, grind =]
theorem perturbedCenter_apply {N : ℕ} (j : Fin N) (ω : Fin N → Fin 2 → ℝ) (c : Fin 2) :
    perturbedCenter j ω c = ω j c :=
  rfl

/-- Measurability of each random center map `perturbedCenter j`. -/
theorem measurable_perturbedCenter {N : ℕ} (j : Fin N) :
    Measurable (perturbedCenter (N := N) j) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_apply j)

/-- For every perturbation radius `δ > 0`, `boxPerturbProbMeasure Y δ` is a probability measure. -/
theorem isProbabilityMeasure_boxPerturbProbMeasure {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (boxPerturbProbMeasure Y δ) := by
  have (j : Fin N) (c : Fin 2) :
      IsProbabilityMeasure (unifInterval (Y j c - δ) (Y j c + δ)) :=
    isProbabilityMeasure_unifInterval (by linarith)
  have (j : Fin N) :
      IsProbabilityMeasure (Measure.pi fun c ↦ unifInterval (Y j c - δ) (Y j c + δ)) :=
    Measure.pi.instIsProbabilityMeasure _
  rw [boxPerturbProbMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- For every `δ > 0`, the perturbed centers `perturbedCenter j` are mutually independent under
`boxPerturbProbMeasure Y δ`. -/
theorem iIndepFun_perturbedCenter {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    ProbabilityTheory.iIndepFun (perturbedCenter (N := N)) (boxPerturbProbMeasure Y δ) := by
  have (j : Fin N) (c : Fin 2) :
      IsProbabilityMeasure (unifInterval (Y j c - δ) (Y j c + δ)) :=
    isProbabilityMeasure_unifInterval (by linarith)
  have (j : Fin N) :
      IsProbabilityMeasure (Measure.pi fun c ↦ unifInterval (Y j c - δ) (Y j c + δ)) :=
    Measure.pi.instIsProbabilityMeasure _
  rw [boxPerturbProbMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin N ↦ WithLp.toLp 2)
    fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable

/-- For every `δ > 0`, each perturbed center `perturbedCenter j` has a probability density
function with respect to 2-dimensional Lebesgue measure `volume`. -/
theorem hasPDF_perturbedCenter {N : ℕ}
    (Y : Fin N → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ j, HasPDF (perturbedCenter j) (boxPerturbProbMeasure Y δ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  intro j
  let μj : Fin N → Measure (Fin 2 → ℝ) := fun i ↦
    Measure.pi fun c ↦ unifInterval (Y i c - δ) (Y i c + δ)
  have (i : Fin N) (c : Fin 2) :
      IsProbabilityMeasure (unifInterval (Y i c - δ) (Y i c + δ)) :=
    isProbabilityMeasure_unifInterval (by linarith)
  have (i : Fin N) : IsProbabilityMeasure (μj i) :=
    Measure.pi.instIsProbabilityMeasure _
  have hprob : IsProbabilityMeasure (boxPerturbProbMeasure Y δ) :=
    isProbabilityMeasure_boxPerturbProbMeasure Y hδ
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hmap_j :
      (boxPerturbProbMeasure Y δ).map (perturbedCenter j) = (μj j).map (WithLp.toLp 2) := by
    have hcomp : perturbedCenter (N := N) j = (WithLp.toLp 2) ∘ Function.eval j := rfl
    rw [hcomp, ← Measure.map_map hmeas_toLp (measurable_pi_apply j), boxPerturbProbMeasure_def,
      (measurePreserving_eval μj j).map_eq]
  have hac_pi : μj j ≪ (volume : Measure (Fin 2 → ℝ)) :=
    Measure.AbsolutelyContinuous.pi fun c ↦ unifInterval_absolutelyContinuous _ _
  have hac_euc : (boxPerturbProbMeasure Y δ).map (perturbedCenter j) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [hmap_j, ← (PiLp.volume_preserving_toLp (Fin 2)).map_eq]
    exact hac_pi.map hmeas_toLp
  rw [hasPDF_iff]
  exact ⟨(measurable_perturbedCenter j).aemeasurable, inferInstance, hac_euc⟩

/-! ### 3. Test Problems 1 & 2 PDE Setups, Nonsingularity, and Concrete `5 × 5` Witnesses -/

/-- Exact analytical solution $u(x_1, x_2) = \sin(2\pi x_1) + \cos(2\pi x_2)$ used in both
numerical test problems. -/
noncomputable def exactTestSolution (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)

/-- Definitional formula for `exactTestSolution`. -/
theorem exactTestSolution_def (x : EuclideanSpace ℝ (Fin 2)) :
    exactTestSolution x = Real.sin (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1) :=
  rfl

/-- Pointwise evaluation formula for `exactTestSolution`. -/
@[simp, grind =]
theorem exactTestSolution_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exactTestSolution x = Real.sin (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1) :=
  rfl

/-- Constant identity principal diffusion matrix $c(x) \equiv I_2$, corresponding to the
Laplacian $\Delta$ in the principal part. -/
def identityPrincipalMatrix : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ 1

/-- Definitional formula for `identityPrincipalMatrix`. -/
theorem identityPrincipalMatrix_def :
    identityPrincipalMatrix = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

/-- Pointwise evaluation formula for `identityPrincipalMatrix`. -/
@[simp, grind =]
theorem identityPrincipalMatrix_apply (x : EuclideanSpace ℝ (Fin 2)) :
    identityPrincipalMatrix x = 1 :=
  rfl

/-- Constant drift field $\vec{b}(x) \equiv (1, 1)$ used in Test problem 2. -/
def unitDriftField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 1]

/-- Definitional formula for `unitDriftField`. -/
theorem unitDriftField_def :
    unitDriftField = fun _ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![1, 1] :=
  rfl

/-- Pointwise evaluation formula for `unitDriftField`. -/
@[simp, grind =]
theorem unitDriftField_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitDriftField x = WithLp.toLp 2 ![1, 1] :=
  rfl

/-- The constant identity principal matrix is pointwise elliptic on `unitSquare`. -/
theorem isEllipticOn_identityPrincipalMatrix :
    IsEllipticOn identityPrincipalMatrix unitSquare := by
  rw [isEllipticOn_iff]
  intro P _ ξ hξ
  simp only [identityPrincipalMatrix_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    one_mul, zero_mul, add_zero, zero_add]
  have hne : ξ 0 ≠ 0 ∨ ξ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hξ
    ext i
    fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _))
  · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1))

/-- Smoothness of `exactTestSolution` to every order $n \in \mathbb{N}^\infty$. -/
theorem contDiff_exactTestSolution {n : ℕ∞} : ContDiff ℝ n exactTestSolution := by
  have hp0 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi) * x 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 * Real.pi) * x 1) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (Real.contDiff_sin.comp hp0).add (Real.contDiff_cos.comp hp1)

private noncomputable def exactTestSolutionFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 * Real.pi * Real.cos (2 * Real.pi * x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (-(2 * Real.pi) * Real.sin (2 * Real.pi * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

private lemma hasFDerivAt_exactTestSolution (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exactTestSolution (exactTestSolutionFDeriv x) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * z 0)
      ((2 * Real.pi) • p0) x := ((2 * Real.pi) • p0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * z 1)
      ((2 * Real.pi) • p1) x := ((2 * Real.pi) • p1).hasFDerivAt
  have hsin : HasFDerivAt (fun z ↦ Real.sin (2 * Real.pi * z 0))
      ((2 * Real.pi * Real.cos (2 * Real.pi * x 0)) • p0) x := by
    convert h0.sin using 1
    rw [smul_smul, mul_comm]
  have hcos : HasFDerivAt (fun z ↦ Real.cos (2 * Real.pi * z 1))
      ((-(2 * Real.pi) * Real.sin (2 * Real.pi * x 1)) • p1) x := by
    convert h1.cos using 1
    rw [smul_smul]
    congr 1
    ring
  exact hsin.add hcos

private lemma fderiv_exactTestSolution :
    fderiv ℝ exactTestSolution = exactTestSolutionFDeriv :=
  funext fun x ↦ (hasFDerivAt_exactTestSolution x).fderiv

private noncomputable def exactTestSolutionSecondFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ((-(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x 0)) •
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    ((-(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x 1)) •
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

private lemma hasFDerivAt_fderiv_exactTestSolution (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ exactTestSolution) (exactTestSolutionSecondFDeriv x) x := by
  rw [fderiv_exactTestSolution]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * z 0)
      ((2 * Real.pi) • p0) x := ((2 * Real.pi) • p0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * z 1)
      ((2 * Real.pi) • p1) x := ((2 * Real.pi) • p1).hasFDerivAt
  have hg0 : HasFDerivAt (fun z ↦ 2 * Real.pi * Real.cos (2 * Real.pi * z 0))
      ((-(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * x 0)) • p0) x := by
    convert (h0.cos.const_mul (2 * Real.pi)) using 1
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have hg1 : HasFDerivAt (fun z ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * z 1))
      ((-(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x 1)) • p1) x := by
    convert (h1.sin.const_mul (-(2 * Real.pi))) using 1
    rw [smul_smul, smul_smul]
    congr 1
    ring
  exact (hg0.smul_const p0).add (hg1.smul_const p1)

private lemma fderiv_fderiv_exactTestSolution (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ exactTestSolution) x = exactTestSolutionSecondFDeriv x :=
  (hasFDerivAt_fderiv_exactTestSolution x).fderiv

/-- Test problem 1 Poisson equation evaluation:
$\Delta u(x) = -(2\pi)^2 u(x)$ for $u(x_1, x_2) = \sin(2\pi x_1) + \cos(2\pi x_2)$. -/
theorem ellipticOp_testProblem1_exactTestSolution (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticOp identityPrincipalMatrix 0 0 exactTestSolution x =
      -(2 * Real.pi) ^ 2 * exactTestSolution x := by
  rw [ellipticOp_apply, fderiv_fderiv_exactTestSolution, fderiv_exactTestSolution]
  simp only [identityPrincipalMatrix_apply, Pi.zero_apply, map_zero, zero_mul, add_zero,
    Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_add]
  simp only [exactTestSolutionSecondFDeriv, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul,
    exactTestSolution_apply]
  norm_num
  ring

/-- Test problem 2 convection-diffusion evaluation:
$\Delta u(x) + \langle \nabla u(x), (1, 1) \rangle = -(2\pi)^2 u(x) +
2\pi(\cos(2\pi x_1) - \sin(2\pi x_2))$. -/
theorem ellipticOp_testProblem2_exactTestSolution (x : EuclideanSpace ℝ (Fin 2)) :
    ellipticOp identityPrincipalMatrix unitDriftField 0 exactTestSolution x =
      -(2 * Real.pi) ^ 2 * exactTestSolution x +
        2 * Real.pi * (Real.cos (2 * Real.pi * x 0) - Real.sin (2 * Real.pi * x 1)) := by
  rw [ellipticOp_apply, fderiv_fderiv_exactTestSolution, fderiv_exactTestSolution]
  simp only [identityPrincipalMatrix_apply, unitDriftField_apply, Pi.zero_apply, zero_mul,
    add_zero, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_add]
  simp only [exactTestSolutionSecondFDeriv, exactTestSolutionFDeriv,
    add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, EuclideanSpace.coe_proj,
    PiLp.single_apply, smul_eq_mul, exactTestSolution_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  ring

/-- On the horizontal Neumann sides `neumannSides`, the exact solution `exactTestSolution` has
vanishing outward normal derivative. -/
theorem normalDeriv_unitSquareNormal_exactTestSolution {Q : EuclideanSpace ℝ (Fin 2)}
    (hQ : Q ∈ neumannSides) :
    normalDeriv unitSquareNormal exactTestSolution Q = 0 := by
  rw [normalDeriv_def, inner_gradient_left, fderiv_exactTestSolution]
  rcases hQ with ⟨_, h0 | h1⟩
  · rw [unitSquareNormal_apply_bottom h0]
    simp [exactTestSolutionFDeriv, h0]
  · rw [unitSquareNormal_apply_top h1]
    simp [exactTestSolutionFDeriv, h1, Real.sin_two_pi]

/-- General-grid probability-1 nonsingularity for Test problem 1 (Poisson equation with pure
Dirichlet boundary conditions on $\Omega = (0, 1)^2$ and $\delta$-perturbed centers). -/
theorem testProblem1_nonsingular {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k) {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix k (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0 P Q
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 := by
  have := hasPDF_perturbedCenter Y hδ
  exact kansaMatrix_prob_det_ne_zero_succ_hasPDF (by norm_num : 2 ≤ 2) hk isOpen_unitSquare
    isBoundaryPartition_pureDirichlet_unitSquare isEllipticOn_identityPrincipalMatrix
    (fun q hq ↦ (Set.notMem_empty q hq).elim) hP_mem hP_inj hQ_mem hQ_inj
    (iIndepFun_perturbedCenter Y hδ)

/-- Test problem 1 probability-1 nonsingularity for Thin-Plate Splines with $k = 4$. -/
theorem testProblem1_tps4_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 4 (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0 P Q
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem1_nonsingular (Or.inl ⟨⟨2, rfl⟩, le_rfl⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Test problem 1 probability-1 nonsingularity for Thin-Plate Splines with $k = 6$
(Table 1 of `elliptic4.tex`). -/
theorem testProblem1_tps6_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 6 (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0 P Q
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem1_nonsingular (Or.inl ⟨⟨3, rfl⟩, by norm_num⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Test problem 1 probability-1 nonsingularity for Radial Powers with $k = 3$. -/
theorem testProblem1_rp3_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 3 (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0 P Q
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem1_nonsingular (Or.inr ⟨⟨1, rfl⟩, by norm_num⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Test problem 1 probability-1 nonsingularity for Radial Powers with $k = 5$
(Table 2 of `elliptic4.tex`). -/
theorem testProblem1_rp5_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 5 (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0 P Q
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem1_nonsingular (Or.inr ⟨⟨2, rfl⟩, by norm_num⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- General-grid probability-1 nonsingularity for Test problem 2 (convection-diffusion with
$\vec{b} = (1, 1)$ and mixed Dirichlet–Neumann boundary conditions on $\Omega = (0, 1)^2$). -/
theorem testProblem2_nonsingular {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k) {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix k dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal P Q (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 := by
  have := hasPDF_perturbedCenter Y hδ
  exact kansaMatrix_prob_det_ne_zero_succ_hasPDF (by norm_num : 2 ≤ 2) hk isOpen_unitSquare
    isBoundaryPartition_testProblem2 isEllipticOn_identityPrincipalMatrix
    unitSquareNormal_ne_zero hP_mem hP_inj hQ_mem hQ_inj (iIndepFun_perturbedCenter Y hδ)

/-- Test problem 2 probability-1 nonsingularity for Thin-Plate Splines with $k = 4$. -/
theorem testProblem2_tps4_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 4 dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal P Q (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem2_nonsingular (Or.inl ⟨⟨2, rfl⟩, le_rfl⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Test problem 2 probability-1 nonsingularity for Thin-Plate Splines with $k = 6$
(Table 3 of `elliptic4.tex`). -/
theorem testProblem2_tps6_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 6 dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal P Q (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem2_nonsingular (Or.inl ⟨⟨3, rfl⟩, by norm_num⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Test problem 2 probability-1 nonsingularity for Radial Powers with $k = 3$. -/
theorem testProblem2_rp3_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 3 dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal P Q (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem2_nonsingular (Or.inr ⟨⟨1, rfl⟩, by norm_num⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Test problem 2 probability-1 nonsingularity for Radial Powers with $k = 5$
(Table 4 of `elliptic4.tex`). -/
theorem testProblem2_rp5_nonsingular {N_I N_B : ℕ}
    {P : Fin N_I → EuclideanSpace ℝ (Fin 2)} {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hP_mem : ∀ h, P h ∈ unitSquare) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier unitSquare) (hQ_inj : Function.Injective Q)
    (Y : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure Y δ
      {ω | (kansaMatrix 5 dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal P Q (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem2_nonsingular (Or.inr ⟨⟨2, rfl⟩, by norm_num⟩) hP_mem hP_inj hQ_mem hQ_inj Y hδ

/-- Concrete single interior collocation point `![(1 / 2, 1 / 2)]` in `(0, 1)²`. -/
noncomputable def witnessInteriorNodes : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / 2, 1 / 2]]

/-- Definitional formula for `witnessInteriorNodes`. -/
theorem witnessInteriorNodes_def :
    witnessInteriorNodes = ![WithLp.toLp 2 ![1 / 2, 1 / 2]] :=
  rfl

/-- Concrete 4 boundary collocation points lying on all four sides of `(0, 1)²`:
`(0, 1/2)` and `(1, 1/2)` on `dirichletSides`, and `(1/2, 0)` and `(1/2, 1)` on `neumannSides`. -/
noncomputable def witnessBoundaryNodes : Fin (3 + 1) → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1, 1 / 2],
    WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![1 / 2, 1]]

/-- Definitional formula for `witnessBoundaryNodes`. -/
theorem witnessBoundaryNodes_def :
    witnessBoundaryNodes =
      ![WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1, 1 / 2],
        WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![1 / 2, 1]] :=
  rfl

/-- Combined deterministic 5-point node array `Y` used as perturbation targets for the concrete
`5 × 5` witness. -/
noncomputable def witnessCenterTargets : Fin (1 + (3 + 1)) → EuclideanSpace ℝ (Fin 2) :=
  Fin.append witnessInteriorNodes witnessBoundaryNodes

/-- Definitional formula for `witnessCenterTargets`. -/
theorem witnessCenterTargets_def :
    witnessCenterTargets = Fin.append witnessInteriorNodes witnessBoundaryNodes :=
  rfl

/-- Every node in `witnessInteriorNodes` lies in `unitSquare`. -/
theorem witnessInteriorNodes_mem : ∀ h, witnessInteriorNodes h ∈ unitSquare := by
  intro h
  fin_cases h
  rw [witnessInteriorNodes_def, mem_unitSquare_iff]
  norm_num

/-- The interior witness array `witnessInteriorNodes` is injective. -/
theorem witnessInteriorNodes_injective : Function.Injective witnessInteriorNodes := by
  intro i j _
  fin_cases i; fin_cases j; rfl

/-- The first two boundary witness nodes `(0, 1/2)` and `(1, 1/2)` lie in `dirichletSides`. -/
theorem witnessBoundaryNodes_mem_dirichlet :
    witnessBoundaryNodes 0 ∈ dirichletSides ∧ witnessBoundaryNodes 1 ∈ dirichletSides := by
  rw [witnessBoundaryNodes_def]
  constructor <;> simp [mem_dirichletSides_iff] <;> norm_num

/-- The last two boundary witness nodes `(1/2, 0)` and `(1/2, 1)` lie in `neumannSides`. -/
theorem witnessBoundaryNodes_mem_neumann :
    witnessBoundaryNodes 2 ∈ neumannSides ∧ witnessBoundaryNodes 3 ∈ neumannSides := by
  rw [witnessBoundaryNodes_def]
  constructor <;> simp [mem_neumannSides_iff] <;> norm_num

/-- Every boundary witness node lies in `frontier unitSquare`. -/
theorem witnessBoundaryNodes_mem_frontier :
    ∀ m, witnessBoundaryNodes m ∈ frontier unitSquare := by
  intro m
  have hpart := isBoundaryPartition_testProblem2.frontier_eq
  rw [hpart]
  fin_cases m
  · exact Or.inl witnessBoundaryNodes_mem_dirichlet.1
  · exact Or.inl witnessBoundaryNodes_mem_dirichlet.2
  · exact Or.inr witnessBoundaryNodes_mem_neumann.1
  · exact Or.inr witnessBoundaryNodes_mem_neumann.2

/-- The 4 boundary witness nodes are pairwise distinct. -/
theorem witnessBoundaryNodes_injective : Function.Injective witnessBoundaryNodes := by
  intro i j hij
  have h0 : witnessBoundaryNodes i 0 = witnessBoundaryNodes j 0 := congrArg (· 0) hij
  have h1 : witnessBoundaryNodes i 1 = witnessBoundaryNodes j 1 := congrArg (· 1) hij
  fin_cases i <;> fin_cases j
  all_goals
    try rfl
  all_goals
    simp [witnessBoundaryNodes_def] at h0 h1

/-- Concrete `5 × 5` Kansa collocation matrix for Test problem 1 (`N_I = 1`, `N_B = 4`) at a
sample `ω : Fin 5 → Fin 2 → ℝ`. -/
noncomputable def testProblem1WitnessMatrix (k : ℕ)
    (ω : Fin (1 + (3 + 1)) → Fin 2 → ℝ) :
    Matrix (Fin (1 + (3 + 1))) (Fin (1 + (3 + 1))) ℝ :=
  kansaMatrix k (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0
    witnessInteriorNodes witnessBoundaryNodes (fun j ↦ perturbedCenter j ω)

/-- Definitional formula for `testProblem1WitnessMatrix`. -/
theorem testProblem1WitnessMatrix_def (k : ℕ)
    (ω : Fin (1 + (3 + 1)) → Fin 2 → ℝ) :
    testProblem1WitnessMatrix k ω =
      kansaMatrix k (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0
        witnessInteriorNodes witnessBoundaryNodes (fun j ↦ perturbedCenter j ω) :=
  rfl

/-- Concrete `5 × 5` Kansa collocation matrix for Test problem 2 (`N_I = 1`, `N_B = 4`, mixed
Dirichlet–Neumann boundary conditions) at a sample `ω : Fin 5 → Fin 2 → ℝ`. -/
noncomputable def testProblem2WitnessMatrix (k : ℕ)
    (ω : Fin (1 + (3 + 1)) → Fin 2 → ℝ) :
    Matrix (Fin (1 + (3 + 1))) (Fin (1 + (3 + 1))) ℝ :=
  kansaMatrix k dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
    unitSquareNormal witnessInteriorNodes witnessBoundaryNodes (fun j ↦ perturbedCenter j ω)

/-- Definitional formula for `testProblem2WitnessMatrix`. -/
theorem testProblem2WitnessMatrix_def (k : ℕ)
    (ω : Fin (1 + (3 + 1)) → Fin 2 → ℝ) :
    testProblem2WitnessMatrix k ω =
      kansaMatrix k dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal witnessInteriorNodes witnessBoundaryNodes (fun j ↦ perturbedCenter j ω) :=
  rfl

/-- Probability-1 nonsingularity of the concrete `5 × 5` Test problem 1 Kansa matrix under
`δ = 1 / 100` uniform box perturbations. -/
theorem testProblem1_witness_nonsingular {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k) :
    boxPerturbProbMeasure witnessCenterTargets (1 / 100)
      {ω | (testProblem1WitnessMatrix k ω).det ≠ 0} = 1 :=
  testProblem1_nonsingular hk witnessInteriorNodes_mem witnessInteriorNodes_injective
    witnessBoundaryNodes_mem_frontier witnessBoundaryNodes_injective
    witnessCenterTargets (by norm_num : (0 : ℝ) < 1 / 100)

/-- Concrete `5 × 5` Test problem 1 nonsingularity for TPS with $k = 4$ and $\delta = 1 / 100$. -/
theorem testProblem1_witness_tps4_nonsingular :
    boxPerturbProbMeasure witnessCenterTargets (1 / 100)
      {ω | (testProblem1WitnessMatrix 4 ω).det ≠ 0} = 1 :=
  testProblem1_witness_nonsingular (Or.inl ⟨⟨2, rfl⟩, le_rfl⟩)

/-- Concrete `5 × 5` Test problem 1 nonsingularity for RP with $k = 3$ and $\delta = 1 / 100$. -/
theorem testProblem1_witness_rp3_nonsingular :
    boxPerturbProbMeasure witnessCenterTargets (1 / 100)
      {ω | (testProblem1WitnessMatrix 3 ω).det ≠ 0} = 1 :=
  testProblem1_witness_nonsingular (Or.inr ⟨⟨1, rfl⟩, by norm_num⟩)

/-- Probability-1 nonsingularity of the concrete `5 × 5` Test problem 2 Kansa matrix under
`δ = 1 / 100` uniform box perturbations. -/
theorem testProblem2_witness_nonsingular {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k) :
    boxPerturbProbMeasure witnessCenterTargets (1 / 100)
      {ω | (testProblem2WitnessMatrix k ω).det ≠ 0} = 1 :=
  testProblem2_nonsingular hk witnessInteriorNodes_mem witnessInteriorNodes_injective
    witnessBoundaryNodes_mem_frontier witnessBoundaryNodes_injective
    witnessCenterTargets (by norm_num : (0 : ℝ) < 1 / 100)

/-- Concrete `5 × 5` Test problem 2 nonsingularity for TPS with $k = 4$ and $\delta = 1 / 100$. -/
theorem testProblem2_witness_tps4_nonsingular :
    boxPerturbProbMeasure witnessCenterTargets (1 / 100)
      {ω | (testProblem2WitnessMatrix 4 ω).det ≠ 0} = 1 :=
  testProblem2_witness_nonsingular (Or.inl ⟨⟨2, rfl⟩, le_rfl⟩)

/-- Concrete `5 × 5` Test problem 2 nonsingularity for RP with $k = 3$ and $\delta = 1 / 100$. -/
theorem testProblem2_witness_rp3_nonsingular :
    boxPerturbProbMeasure witnessCenterTargets (1 / 100)
      {ω | (testProblem2WitnessMatrix 3 ω).det ≠ 0} = 1 :=
  testProblem2_witness_nonsingular (Or.inr ⟨⟨1, rfl⟩, by norm_num⟩)

/-- Almost-sure unique collocation solvability for `exactTestSolution` on the concrete `5 × 5`
Test problem 1 witness with $\delta = 1 / 100$. -/
theorem testProblem1_witness_ae_solves_exactTestSolution {k : ℕ}
    (hk : IsTPSOrder k ∨ IsRPOrder k) :
    ∀ᵐ ω ∂boxPerturbProbMeasure witnessCenterTargets (1 / 100),
      ∃! lam : Fin (1 + (3 + 1)) → ℝ,
        testProblem1WitnessMatrix k ω *ᵥ lam =
          Fin.addCases
            (fun h ↦ -(2 * Real.pi) ^ 2 * exactTestSolution (witnessInteriorNodes h))
            (fun m ↦ exactTestSolution (witnessBoundaryNodes m)) ∧
        ContDiff ℝ 2 (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) ∧
        (∀ h, ellipticOp identityPrincipalMatrix 0 0
            (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) (witnessInteriorNodes h) =
          ellipticOp identityPrincipalMatrix 0 0 exactTestSolution (witnessInteriorNodes h)) ∧
        (∀ m, boundaryOp (frontier unitSquare) ∅ 0
            (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) (witnessBoundaryNodes m) =
          boundaryOp (frontier unitSquare) ∅ 0 exactTestSolution
            (witnessBoundaryNodes m)) := by
  have hk3 : 3 ≤ k := (isTPSOrder_or_isRPOrder_iff k).mp hk
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have := hasPDF_perturbedCenter witnessCenterTargets hδ
  have hae := kansaMatrix_ae_existsUnique_sol (b := 0) (ρ := 0) (ν := 0)
    (by norm_num : 2 ≤ 2) hk isOpen_unitSquare
    isBoundaryPartition_pureDirichlet_unitSquare isEllipticOn_identityPrincipalMatrix
    (fun q hq ↦ (Set.notMem_empty q hq).elim) witnessInteriorNodes_mem
    witnessInteriorNodes_injective witnessBoundaryNodes_mem_frontier
    witnessBoundaryNodes_injective
    (fun j ↦ (measurable_perturbedCenter j).aemeasurable)
    (iIndepFun_perturbedCenter witnessCenterTargets hδ)
    (fun j ↦ HasPDF.absolutelyContinuous (X := perturbedCenter j)
      (ℙ := boxPerturbProbMeasure witnessCenterTargets (1 / 100))
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
  filter_upwards [hae] with ω hω
  let f : Fin 1 → ℝ := fun h ↦ -(2 * Real.pi) ^ 2 * exactTestSolution (witnessInteriorNodes h)
  let g : Fin (3 + 1) → ℝ := fun m ↦ exactTestSolution (witnessBoundaryNodes m)
  obtain ⟨lam, hlam, huniq⟩ := hω (Fin.addCases f g)
  have hsol : (∀ h, ellipticOp identityPrincipalMatrix 0 0
        (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) (witnessInteriorNodes h) =
        f h) ∧
      (∀ m, boundaryOp (frontier unitSquare) ∅ 0
        (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) (witnessBoundaryNodes m) =
        g m) :=
    kansaInterpolant_solves_bvp hk3 (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0
      witnessInteriorNodes witnessBoundaryNodes (fun j ↦ perturbedCenter j ω) lam f g hlam
  refine ⟨lam, ⟨hlam, contDiff_kansaInterpolant hk3 _ lam, fun h ↦ ?_, fun m ↦ ?_⟩, ?_⟩
  · rw [hsol.1 h, ellipticOp_testProblem1_exactTestSolution]
  · rw [hsol.2 m, boundaryOp_of_pure_dirichlet isBoundaryPartition_pureDirichlet_unitSquare 0
      exactTestSolution (witnessBoundaryNodes_mem_frontier m)]
  · rintro lam' ⟨hlam', _⟩
    exact huniq lam' hlam'

/-- Almost-sure unique collocation solvability for `exactTestSolution` on the concrete `5 × 5`
Test problem 2 witness with $\delta = 1 / 100$. -/
theorem testProblem2_witness_ae_solves_exactTestSolution {k : ℕ}
    (hk : IsTPSOrder k ∨ IsRPOrder k) :
    ∀ᵐ ω ∂boxPerturbProbMeasure witnessCenterTargets (1 / 100),
      ∃! lam : Fin (1 + (3 + 1)) → ℝ,
        testProblem2WitnessMatrix k ω *ᵥ lam =
          Fin.addCases
            (fun h ↦ -(2 * Real.pi) ^ 2 * exactTestSolution (witnessInteriorNodes h) +
              2 * Real.pi * (Real.cos (2 * Real.pi * witnessInteriorNodes h 0) -
                Real.sin (2 * Real.pi * witnessInteriorNodes h 1)))
            (fun m ↦ boundaryOp dirichletSides neumannSides unitSquareNormal
              exactTestSolution (witnessBoundaryNodes m)) ∧
        ContDiff ℝ 2 (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) ∧
        (∀ h, ellipticOp identityPrincipalMatrix unitDriftField 0
            (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) (witnessInteriorNodes h) =
          ellipticOp identityPrincipalMatrix unitDriftField 0 exactTestSolution
            (witnessInteriorNodes h)) ∧
        (∀ m, boundaryOp dirichletSides neumannSides unitSquareNormal
            (kansaInterpolant k (fun j ↦ perturbedCenter j ω) lam) (witnessBoundaryNodes m) =
          boundaryOp dirichletSides neumannSides unitSquareNormal exactTestSolution
            (witnessBoundaryNodes m)) := by
  have hk3 : 3 ≤ k := (isTPSOrder_or_isRPOrder_iff k).mp hk
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hae := kansaMatrix_ae_existsUnique_sol (b := unitDriftField) (ρ := 0)
    (ν := unitSquareNormal) (by norm_num : 2 ≤ 2) hk isOpen_unitSquare
    isBoundaryPartition_testProblem2 isEllipticOn_identityPrincipalMatrix unitSquareNormal_ne_zero
    witnessInteriorNodes_mem witnessInteriorNodes_injective witnessBoundaryNodes_mem_frontier
    witnessBoundaryNodes_injective
    (fun j ↦ (measurable_perturbedCenter j).aemeasurable)
    (iIndepFun_perturbedCenter witnessCenterTargets hδ)
    (fun j ↦
      have := hasPDF_perturbedCenter witnessCenterTargets hδ j
      HasPDF.absolutelyContinuous (X := perturbedCenter j)
        (ℙ := boxPerturbProbMeasure witnessCenterTargets (1 / 100))
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
  filter_upwards [hae] with ω hω
  let f : Fin 1 → ℝ := fun h ↦
    -(2 * Real.pi) ^ 2 * exactTestSolution (witnessInteriorNodes h) +
      2 * Real.pi * (Real.cos (2 * Real.pi * witnessInteriorNodes h 0) -
        Real.sin (2 * Real.pi * witnessInteriorNodes h 1))
  let g : Fin (3 + 1) → ℝ := fun m ↦
    boundaryOp dirichletSides neumannSides unitSquareNormal
      exactTestSolution (witnessBoundaryNodes m)
  obtain ⟨lam, hlam, huniq⟩ := hω (Fin.addCases f g)
  have hsol := kansaInterpolant_solves_bvp hk3 dirichletSides neumannSides
    identityPrincipalMatrix unitDriftField 0 unitSquareNormal witnessInteriorNodes
    witnessBoundaryNodes (fun j ↦ perturbedCenter j ω) lam f g hlam
  refine ⟨lam, ⟨hlam, contDiff_kansaInterpolant hk3 _ lam, fun h ↦ ?_, fun m ↦ ?_⟩, ?_⟩
  · rw [hsol.1 h, ellipticOp_testProblem2_exactTestSolution]
  · exact hsol.2 m
  · rintro lam' ⟨hlam', _⟩
    exact huniq lam' hlam'

/-- Simultaneous non-degenerate realization: inside the `5 × 5` perturbation box of radius
`δ = 1 / 100` around `witnessCenterTargets`, there exists a concrete center sample `ω` making both
`testProblem1WitnessMatrix k ω` and `testProblem2WitnessMatrix k ω` nonsingular. -/
theorem exists_nonsingular_witness_in_box {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k) :
    ∃ ω : Fin (1 + (3 + 1)) → Fin 2 → ℝ,
      (∀ j c, ω j c ∈
        Set.Ioo (witnessCenterTargets j c - 1 / 100) (witnessCenterTargets j c + 1 / 100)) ∧
      (testProblem1WitnessMatrix k ω).det ≠ 0 ∧
      (testProblem2WitnessMatrix k ω).det ≠ 0 := by
  let ℙ := boxPerturbProbMeasure witnessCenterTargets (1 / 100)
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hprob : IsProbabilityMeasure ℙ :=
    isProbabilityMeasure_boxPerturbProbMeasure witnessCenterTargets hδ
  let B : Set (Fin (1 + (3 + 1)) → Fin 2 → ℝ) :=
    Set.univ.pi fun j ↦ Set.univ.pi fun c ↦
      Set.Ioo (witnessCenterTargets j c - 1 / 100) (witnessCenterTargets j c + 1 / 100)
  have (j : Fin (1 + (3 + 1))) (c : Fin 2) :
      IsProbabilityMeasure
        (unifInterval (witnessCenterTargets j c - 1 / 100)
          (witnessCenterTargets j c + 1 / 100)) :=
    isProbabilityMeasure_unifInterval (by linarith)
  have (j : Fin (1 + (3 + 1))) :
      IsProbabilityMeasure (Measure.pi fun c ↦
        unifInterval (witnessCenterTargets j c - 1 / 100)
          (witnessCenterTargets j c + 1 / 100)) :=
    Measure.pi.instIsProbabilityMeasure _
  have hB : ℙ B = 1 := by
    simp only [ℙ, B, boxPerturbProbMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun c _ ↦ ?_
    rw [unifInterval_def, smul_apply, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_self, Real.volume_Ioo, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (by ring_nf; norm_num)).ne' ENNReal.ofReal_ne_top
  have hB_ae : ∀ᵐ ω ∂ℙ, ω ∈ B := by
    rw [ae_iff]
    change ℙ Bᶜ = 0
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun j ↦
      MeasurableSet.univ_pi fun c ↦ measurableSet_Ioo)]
    exact hB
  have := hasPDF_perturbedCenter witnessCenterTargets hδ
  have h1_ae : ∀ᵐ ω ∂ℙ, (testProblem1WitnessMatrix k ω).det ≠ 0 := by
    filter_upwards [kansaMatrix_ae_isUnit_hasPDF (by norm_num : 2 ≤ 2) hk isOpen_unitSquare
      isBoundaryPartition_pureDirichlet_unitSquare isEllipticOn_identityPrincipalMatrix
      (fun q hq ↦ (Set.notMem_empty q hq).elim) witnessInteriorNodes_mem
      witnessInteriorNodes_injective witnessBoundaryNodes_mem_frontier
      witnessBoundaryNodes_injective (iIndepFun_perturbedCenter witnessCenterTargets hδ)]
      with ω hω
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hω).ne_zero
  have h2_ae : ∀ᵐ ω ∂ℙ, (testProblem2WitnessMatrix k ω).det ≠ 0 := by
    filter_upwards [kansaMatrix_ae_isUnit_hasPDF (by norm_num : 2 ≤ 2) hk isOpen_unitSquare
      isBoundaryPartition_testProblem2 isEllipticOn_identityPrincipalMatrix
      unitSquareNormal_ne_zero witnessInteriorNodes_mem witnessInteriorNodes_injective
      witnessBoundaryNodes_mem_frontier witnessBoundaryNodes_injective
      (iIndepFun_perturbedCenter witnessCenterTargets hδ)] with ω hω
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hω).ne_zero
  obtain ⟨ω, hωB, hω1, hω2⟩ := (hB_ae.and (h1_ae.and h2_ae)).exists
  exact ⟨ω, fun j c ↦ (Set.mem_univ_pi.mp hωB j) c trivial, hω1, hω2⟩

/-! ### 4. Root Mean Square Error, Uniform Tensorial Grids, and Joint Non-Vacuity -/

/-- Root mean square error $\mathrm{RMSE} = \sqrt{\frac{1}{N}\sum_{j=1}^N (u_j - \tilde{u}_j)^2}$
between `u` and `uApprox` at an `N`-point node array `Z` (`elliptic4.tex` line 304). -/
noncomputable def collocationRMSE {d N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (u uApprox : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt ((1 / (N : ℝ)) * ∑ j : Fin N, (u (Z j) - uApprox (Z j)) ^ 2)

/-- Definitional formula for `collocationRMSE`. -/
theorem collocationRMSE_def {d N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (u uApprox : EuclideanSpace ℝ (Fin d) → ℝ) :
    collocationRMSE Z u uApprox =
      Real.sqrt ((1 / (N : ℝ)) * ∑ j : Fin N, (u (Z j) - uApprox (Z j)) ^ 2) :=
  rfl

/-- Nonnegativity of `collocationRMSE`. -/
theorem collocationRMSE_nonneg {d N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (u uApprox : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ collocationRMSE Z u uApprox :=
  Real.sqrt_nonneg _

/-- Exact vanishing characterization of `collocationRMSE` for $N > 0$: the root mean square error
vanishes if and only if `uApprox` agrees with `u` at every node `Z j`. -/
theorem collocationRMSE_eq_zero_iff {d N : ℕ} (hN : 0 < N)
    (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (u uApprox : EuclideanSpace ℝ (Fin d) → ℝ) :
    collocationRMSE Z u uApprox = 0 ↔ ∀ j : Fin N, uApprox (Z j) = u (Z j) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_nn : 0 ≤ ∑ j : Fin N, (u (Z j) - uApprox (Z j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [collocationRMSE_def, Real.sqrt_eq_zero (by positivity), mul_eq_zero]
  have hinv_ne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero hN_pos.ne'
  constructor
  · rintro (hbad | hsum)
    · exact (hinv_ne hbad).elim
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
      intro j
      have hj := sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
      linarith
  · intro heq
    right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [heq j, sub_self, sq]
    ring

/-- Under pure Dirichlet boundary conditions on $\Omega = (0, 1)^2$, any collocation solution
`kansaInterpolant k A lam` matching boundary data `u ∘ Q` achieves zero boundary RMSE at `Q`. -/
theorem collocationRMSE_pureDirichlet_boundary_eq_zero {N_I N_B k : ℕ} (hk : 3 ≤ k)
    (c : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P : Fin N_I → EuclideanSpace ℝ (Fin 2))
    {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin 2)}
    (hQ : ∀ m, Q m ∈ frontier unitSquare)
    (A : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin 2))
    (lam : Fin (N_I + (N_B + 1)) → ℝ)
    (f : Fin N_I → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hsol : kansaMatrix k (frontier unitSquare) ∅ c b ρ ν P Q A *ᵥ lam =
      Fin.addCases f (fun m ↦ u (Q m))) :
    collocationRMSE Q u (kansaInterpolant k A lam) = 0 := by
  rw [collocationRMSE_eq_zero_iff (Nat.succ_pos N_B)]
  have hbvp := kansaInterpolant_solves_bvp hk (frontier unitSquare) ∅ c b ρ ν P Q A lam
    f (fun m ↦ u (Q m)) hsol
  intro m
  have hm := hbvp.2 m
  rwa [boundaryOp_of_pure_dirichlet isBoundaryPartition_pureDirichlet_unitSquare ν _ (hQ m)] at hm

/-- Equispaced grid coordinate $t / (n + 1) \in [0, 1]$ for the $(n + 2) \times (n + 2)$ uniform
discretization of $[0, 1]^2$ (`elliptic4.tex` line 296). -/
noncomputable def tensorStep (n t : ℕ) : ℝ :=
  (t : ℝ) / ((n : ℝ) + 1)

/-- Definitional formula for `tensorStep`. -/
@[simp, grind =]
theorem tensorStep_def (n t : ℕ) :
    tensorStep n t = (t : ℝ) / ((n : ℝ) + 1) :=
  rfl

private lemma tensorStep_succ_mem_Ioo {n : ℕ} (a : Fin n) :
    tensorStep n ((a : ℕ) + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha_pos : (0 : ℝ) < (((a : ℕ) + 1 : ℕ) : ℝ) := by positivity
  have ha_lt : (((a : ℕ) + 1 : ℕ) : ℝ) < (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_lt_succ a.isLt
  rw [tensorStep_def]
  exact ⟨div_pos ha_pos hn, (div_lt_one hn).mpr ha_lt⟩

private lemma tensorStep_nonneg_lt_one {n : ℕ} (t : Fin (n + 1)) :
    0 ≤ tensorStep n t ∧ tensorStep n t < 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ht_lt : ((t : ℕ) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast t.isLt
  rw [tensorStep_def]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_lt_one hn).mpr ht_lt⟩

private lemma tensorStep_inj {n a b : ℕ} (h : tensorStep n a = tensorStep n b) :
    a = b := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [tensorStep_def, tensorStep_def, div_eq_div_iff hn hn] at h
  exact Nat.cast_injective (mul_right_cancel₀ hn h)

/-- Lexicographically indexed $n^2$ interior nodes $((a + 1)/(n + 1), (b + 1)/(n + 1)) \in (0, 1)^2$
of the $(n + 2) \times (n + 2)$ uniform tensorial grid (`elliptic4.tex` line 296). -/
noncomputable def tensorInteriorNodes (n : ℕ) : Fin (n * n) → EuclideanSpace ℝ (Fin 2) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    WithLp.toLp 2 ![tensorStep n ((p.1 : ℕ) + 1), tensorStep n ((p.2 : ℕ) + 1)]

/-- Every node in `tensorInteriorNodes n` lies in `unitSquare`. -/
theorem tensorInteriorNodes_mem (n : ℕ) :
    ∀ h : Fin (n * n), tensorInteriorNodes n h ∈ unitSquare := by
  intro h
  rw [mem_unitSquare_iff]
  exact ⟨tensorStep_succ_mem_Ioo _, tensorStep_succ_mem_Ioo _⟩

/-- The $n^2$ interior nodes `tensorInteriorNodes n` are pairwise distinct. -/
theorem tensorInteriorNodes_injective (n : ℕ) :
    Function.Injective (tensorInteriorNodes n) := by
  intro i j hij
  have h0 : tensorStep n (((finProdFinEquiv.symm i).1 : ℕ) + 1) =
      tensorStep n (((finProdFinEquiv.symm j).1 : ℕ) + 1) := by
    simpa [tensorInteriorNodes] using congrArg (· 0) hij
  have h1 : tensorStep n (((finProdFinEquiv.symm i).2 : ℕ) + 1) =
      tensorStep n (((finProdFinEquiv.symm j).2 : ℕ) + 1) := by
    simpa [tensorInteriorNodes] using congrArg (· 1) hij
  have hp1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 :=
    Fin.ext (Nat.succ.inj (tensorStep_inj h0))
  have hp2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 :=
    Fin.ext (Nat.succ.inj (tensorStep_inj h1))
  exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)

/-- Half-open edge parameterization of the $4(n + 1)$ boundary grid nodes of $[0, 1]^2$. -/
noncomputable def tensorEdgeNode (n : ℕ) (edge : Fin 4) (t : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  match edge with
  | ⟨0, _⟩ => WithLp.toLp 2 ![tensorStep n t, 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![1, tensorStep n t]
  | ⟨2, _⟩ => WithLp.toLp 2 ![1 - tensorStep n t, 1]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, 1 - tensorStep n t]

/-- The $4(n + 1) = 3(n + 1) + n + 1$ boundary nodes of the $(n + 2) \times (n + 2)$ uniform
discretization grid of $[0, 1]^2$. -/
noncomputable def tensorBoundaryNodes (n : ℕ) :
    Fin (3 * (n + 1) + n + 1) → EuclideanSpace ℝ (Fin 2) :=
  fun m ↦
    let p := finProdFinEquiv.symm
      (finCongr (by omega : 3 * (n + 1) + n + 1 = 4 * (n + 1)) m)
    tensorEdgeNode n p.1 p.2

/-- Every node in `tensorBoundaryNodes n` lies on `frontier unitSquare`. -/
theorem tensorBoundaryNodes_mem_frontier (n : ℕ) :
    ∀ m, tensorBoundaryNodes n m ∈ frontier unitSquare := by
  intro m
  dsimp only [tensorBoundaryNodes]
  set p := finProdFinEquiv.symm (finCongr (by omega : 3 * (n + 1) + n + 1 = 4 * (n + 1)) m)
  rcases p with ⟨edge, t⟩
  obtain ⟨hs0, hs1⟩ := tensorStep_nonneg_lt_one t
  rw [frontier_unitSquare, Set.mem_sdiff, Set.mem_ofPred_eq, mem_unitSquare_iff]
  fin_cases edge
  all_goals
    simp only [tensorEdgeNode, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_Icc, Set.mem_Ioo]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    linarith

/-- The $4(n + 1)$ boundary grid nodes `tensorBoundaryNodes n` are pairwise distinct. -/
theorem tensorBoundaryNodes_injective (n : ℕ) :
    Function.Injective (tensorBoundaryNodes n) := by
  have hedge_inj : Function.Injective (fun p : Fin 4 × Fin (n + 1) ↦ tensorEdgeNode n p.1 p.2) := by
    rintro ⟨e₁, t₁⟩ ⟨e₂, t₂⟩ h
    obtain ⟨hs₁0, hs₁1⟩ := tensorStep_nonneg_lt_one t₁
    obtain ⟨hs₂0, hs₂1⟩ := tensorStep_nonneg_lt_one t₂
    have h0 : tensorEdgeNode n e₁ t₁ 0 = tensorEdgeNode n e₂ t₂ 0 := congrArg (· 0) h
    have h1 : tensorEdgeNode n e₁ t₁ 1 = tensorEdgeNode n e₂ t₂ 1 := congrArg (· 1) h
    fin_cases e₁ <;> fin_cases e₂
    all_goals
      simp only [tensorEdgeNode, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
    · exact Prod.ext rfl (Fin.ext (tensorStep_inj h0))
    · linarith
    · linarith
    · linarith
    · linarith
    · exact Prod.ext rfl (Fin.ext (tensorStep_inj h1))
    · linarith
    · linarith
    · linarith
    · linarith
    · exact Prod.ext rfl (Fin.ext (tensorStep_inj (by linarith)))
    · linarith
    · linarith
    · linarith
    · linarith
    · exact Prod.ext rfl (Fin.ext (tensorStep_inj (by linarith)))
  intro i j hij
  exact (finCongr (by omega : 3 * (n + 1) + n + 1 = 4 * (n + 1))).injective
    (finProdFinEquiv.symm.injective (hedge_inj hij))

/-- Combined $(n + 2)^2$-node array $Y$ for uniform box perturbations on the tensorial grid
(`N = 121, 441, 961, 1681` for `n = 9, 19, 29, 39` in Tables 1–4 of `elliptic4.tex`). -/
noncomputable def tensorGridTargets (n : ℕ) :
    Fin (n * n + (3 * (n + 1) + n + 1)) → EuclideanSpace ℝ (Fin 2) :=
  Fin.append (tensorInteriorNodes n) (tensorBoundaryNodes n)

/-- Verification of the exact grid cardinalities $N = 121, 441, 961, 1681$ tested in Tables 1–4
of `elliptic4.tex` (`n = 9, 19, 29, 39`, i.e. $11^2, 21^2, 31^2, 41^2$ grids). -/
theorem tensorGrid_card_tables :
    (9 * 9 + (3 * (9 + 1) + 9 + 1) = 121) ∧
    (19 * 19 + (3 * (19 + 1) + 19 + 1) = 441) ∧
    (29 * 29 + (3 * (29 + 1) + 29 + 1) = 961) ∧
    (39 * 39 + (3 * (39 + 1) + 39 + 1) = 1681) := by
  decide

/-- Probability-1 nonsingularity of Test problem 1 on the full $(n + 2) \times (n + 2)$ uniform
tensorial grid of $[0, 1]^2$ for every $n \in \mathbb{N}$, valid TPS/RP order $k$, and
perturbation radius $\delta > 0$ (`elliptic4.tex` Section 3.1, Tables 1–2). -/
theorem testProblem1_tensorGrid_nonsingular (n : ℕ) {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k)
    {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure (tensorGridTargets n) δ
      {ω | (kansaMatrix k (frontier unitSquare) ∅ identityPrincipalMatrix 0 0 0
        (tensorInteriorNodes n) (tensorBoundaryNodes n)
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem1_nonsingular hk (tensorInteriorNodes_mem n) (tensorInteriorNodes_injective n)
    (tensorBoundaryNodes_mem_frontier n) (tensorBoundaryNodes_injective n)
    (tensorGridTargets n) hδ

/-- Probability-1 nonsingularity of Test problem 2 on the full $(n + 2) \times (n + 2)$ uniform
tensorial grid of $[0, 1]^2$ for every $n \in \mathbb{N}$, valid TPS/RP order $k$, and
perturbation radius $\delta > 0$ (`elliptic4.tex` Section 3.2, Tables 3–4). -/
theorem testProblem2_tensorGrid_nonsingular (n : ℕ) {k : ℕ} (hk : IsTPSOrder k ∨ IsRPOrder k)
    {δ : ℝ} (hδ : 0 < δ) :
    boxPerturbProbMeasure (tensorGridTargets n) δ
      {ω | (kansaMatrix k dirichletSides neumannSides identityPrincipalMatrix unitDriftField 0
        unitSquareNormal (tensorInteriorNodes n) (tensorBoundaryNodes n)
        (fun j ↦ perturbedCenter j ω)).det ≠ 0} = 1 :=
  testProblem2_nonsingular hk (tensorInteriorNodes_mem n) (tensorInteriorNodes_injective n)
    (tensorBoundaryNodes_mem_frontier n) (tensorBoundaryNodes_injective n)
    (tensorGridTargets n) hδ

/-- Joint-hypothesis non-vacuity witness for `kansaMatrix_ae_isUnit`: exhibits a concrete bounded
connected open domain $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ with genuinely mixed boundary
partition ($\Gamma_1 \neq \emptyset$ and $\Gamma_2 \neq \emptyset$), elliptic convection-diffusion
operator, nonzero outward normals on $\Gamma_2$, distinct interior and mixed boundary collocation
nodes, and independent `HasPDF` random centers satisfying almost-sure invertibility. -/
theorem nonvacuity_kansaMatrix_ae_isUnit :
    IsOpen unitSquare ∧
    Bornology.IsBounded unitSquare ∧
    IsConnected unitSquare ∧
    IsBoundaryPartition unitSquare dirichletSides neumannSides ∧
    dirichletSides.Nonempty ∧
    neumannSides.Nonempty ∧
    IsEllipticOn identityPrincipalMatrix unitSquare ∧
    (∀ q ∈ neumannSides, unitSquareNormal q ≠ 0) ∧
    IsTPSOrder 4 ∧
    IsRPOrder 3 ∧
    IsProbabilityMeasure (boxPerturbProbMeasure witnessCenterTargets (1 / 100)) ∧
    ProbabilityTheory.iIndepFun (perturbedCenter (N := 1 + (3 + 1)))
      (boxPerturbProbMeasure witnessCenterTargets (1 / 100)) ∧
    (∀ j, HasPDF (perturbedCenter j)
      (boxPerturbProbMeasure witnessCenterTargets (1 / 100))
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ᵐ ω ∂boxPerturbProbMeasure witnessCenterTargets (1 / 100),
      IsUnit (testProblem2WitnessMatrix 4 ω) ∧ IsUnit (testProblem2WitnessMatrix 3 ω)) := by
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hpdf := hasPDF_perturbedCenter witnessCenterTargets hδ
  have htps4 : IsTPSOrder 4 := ⟨⟨2, rfl⟩, le_rfl⟩
  have hrp3 : IsRPOrder 3 := ⟨⟨1, rfl⟩, by norm_num⟩
  have hae4 := kansaMatrix_ae_isUnit_hasPDF (b := unitDriftField) (ρ := 0)
    (by norm_num : 2 ≤ 2) (Or.inl htps4) isOpen_unitSquare
    isBoundaryPartition_testProblem2 isEllipticOn_identityPrincipalMatrix
    unitSquareNormal_ne_zero witnessInteriorNodes_mem witnessInteriorNodes_injective
    witnessBoundaryNodes_mem_frontier witnessBoundaryNodes_injective
    (iIndepFun_perturbedCenter witnessCenterTargets hδ)
  have hae3 := kansaMatrix_ae_isUnit_hasPDF (b := unitDriftField) (ρ := 0)
    (by norm_num : 2 ≤ 2) (Or.inr hrp3) isOpen_unitSquare
    isBoundaryPartition_testProblem2 isEllipticOn_identityPrincipalMatrix
    unitSquareNormal_ne_zero witnessInteriorNodes_mem witnessInteriorNodes_injective
    witnessBoundaryNodes_mem_frontier witnessBoundaryNodes_injective
    (iIndepFun_perturbedCenter witnessCenterTargets hδ)
  refine ⟨isOpen_unitSquare, isBounded_unitSquare, isConnected_unitSquare,
    isBoundaryPartition_testProblem2,
    ⟨witnessBoundaryNodes 0, witnessBoundaryNodes_mem_dirichlet.1⟩,
    ⟨witnessBoundaryNodes 2, witnessBoundaryNodes_mem_neumann.1⟩,
    isEllipticOn_identityPrincipalMatrix, unitSquareNormal_ne_zero, htps4, hrp3,
    isProbabilityMeasure_boxPerturbProbMeasure witnessCenterTargets hδ,
    iIndepFun_perturbedCenter witnessCenterTargets hδ, hpdf, ?_⟩
  filter_upwards [hae4, hae3] with ω h4 h3
  exact ⟨h4, h3⟩

end Papers.arxiv_2410_03279
