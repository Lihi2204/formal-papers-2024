module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison M. Carson, Jeffrey W. Banks,
   William D. Henshaw, Donald W. Schwendeman, "High-order Accurate Implicit-Explicit
   Time-Stepping Schemes for Wave Equations on Overset Grids", arXiv:2404.14592,
   https://arxiv.org/abs/2404.14592. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14592.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.SchurVonNeumann

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatially Partitioned Implicit-Explicit (SPIE) Formulation and GKS Overset Stability

This module formalizes the spatially partitioned implicit-explicit (SPIE) multi-grid scheme and
its Gustafsson–Kreiss–Sundström (GKS) normal-mode stability analysis on a one-dimensional
infinite-domain overset grid for `arXiv:2404.14592v1`, proved under standard Lean axioms:

1. **Partitioned three-stage SPIE formulation**: explicit grid partition `explicitGridSet`
   ($\mathcal{G}_{\mathrm{e}}$) and implicit grid partition `implicitGridSet`
   ($\mathcal{G}_{\mathrm{i}}$), Stage 1 explicit predictor, Stage 2 implicit predictor, Stage 3
   multi-stage predictor-corrector upwind dissipation `spieUpwindStep`, amplification operator
   `spieAmplificationOp`, and closed-form $n_u$-stage polynomial compression
   $U_g^{n + 2} = R_g^{n_u} U_g^{(0)} + (I - R_g^{n_u}) U_g^n$.
2. **One-dimensional infinite-domain overset grid geometry and SPIE2 model problem**: physical grid
   coordinates `leftOversetCoord` ($x_{L, j} = (j + 1) h$) and `rightOversetCoord`
   ($x_{R, j} = j h$), exact overlap interpolation identities $x_{L, 0} = x_{R, 1}$,
   $x_{R, 0} = x_{L, -1}$, overlap width $x_{L, 0} - x_{R, 0} = h$, and the coupled Cauchy-overset
   difference system `SatisfiesOversetSPIE2`.
3. **Cauchy dispersion stability lemma**: the rational quadratic coefficient `gksQuadraticCoeff`,
   non-vanishing denominator on the unit circle, and unit-modulus root theorem `gks_lemma_ime2`
   (together with sharpened regime lemmas for $|\lambda| \le 1$, $\alpha_2 \ge 0$ and for arbitrary
   $\lambda \in \mathbb{R}$ when $\alpha_2 \ge 1 / 4$).
4. **GKS normal-mode stability of overset SPIE2**: `gks_spie_no_unstable_modes` proving that for
   $c, \Delta t, h > 0$, $\lambda = c \Delta t / h < 1$, and $\alpha_2 \ge 0$, no unstable mode
   with $|a| > 1$ exists (covering both $w = 0$ and $w \ne 0$ temporal implicit symbol branches).
5. **Intended-domain non-vacuity witnesses**: non-degenerate affine-in-time modes, a non-constant
   oscillatory traveling wave at $\alpha_2 = 0$, and a reflected-and-transmitted oscillatory
   scattering wave across a strictly implicit ($\alpha_2 = 1$) overset interface.

## Main declarations

* `Papers.arxiv_2404_14592.explicitGridSet`, `Papers.arxiv_2404_14592.implicitGridSet`,
  `Papers.arxiv_2404_14592.spieUpwindStep`, `Papers.arxiv_2404_14592.spieAmplificationOp`,
  `Papers.arxiv_2404_14592.SatisfiesPartitionedSPIE`,
  `Papers.arxiv_2404_14592.satisfiesPartitionedSPIE_compressed_iff`.
* `Papers.arxiv_2404_14592.leftOversetCoord`, `Papers.arxiv_2404_14592.rightOversetCoord`,
  `Papers.arxiv_2404_14592.leftOversetCoord_zero_eq_rightOversetCoord_one`,
  `Papers.arxiv_2404_14592.rightOversetCoord_zero_eq_leftOversetCoord_neg_one`,
  `Papers.arxiv_2404_14592.overset_overlap_width`,
  `Papers.arxiv_2404_14592.SatisfiesOversetSPIE2`.
* `Papers.arxiv_2404_14592.gksQuadraticCoeff`,
  `Papers.arxiv_2404_14592.gksQuadraticCoeff_denom_ne_zero`,
  `Papers.arxiv_2404_14592.gks_lemma_ime2`.
* `Papers.arxiv_2404_14592.gks_spie_no_unstable_modes`,
  `Papers.arxiv_2404_14592.gks_spie_unstable_mode_traj_eq_zero`.
* `Papers.arxiv_2404_14592.satisfiesOversetSPIE2_affine_witness`,
  `Papers.arxiv_2404_14592.satisfiesOversetSPIE2_travelingWave_witness`,
  `Papers.arxiv_2404_14592.satisfiesOversetSPIE2_scatteringWave_witness`.

## Source correspondence

* `implicitExplicitPartitionedSchemes.tex` (`arXiv:2404.14592v1`):
  - `\label{eq:SPIEscheme}`: `explicitGridSet`, `implicitGridSet`, `spieUpwindStep`,
    `spieAmplificationOp`, `SatisfiesSPIEStage1`, `SatisfiesSPIEStage2`, `SatisfiesSPIEStage3`,
    `SatisfiesPartitionedSPIE`, `iterate_spieUpwindStep_eq`,
    `satisfiesPartitionedSPIE_compressed_iff`.
  - `\label{eq:pieGKS}` (`\label{eq:pieGKSa}`–`\label{eq:pieGKSf}`): `SatisfiesOversetSPIE2`.
  - `\label{thm:gksLemmaIME2}`:
    `gksQuadraticCoeff`, `gksQuadraticCoeff_denom_ne_zero`, `gks_lemma_ime2_of_abs_le_one`,
    `gks_lemma_ime2_of_quarter_le`, `gks_lemma_ime2`.
  - `\label{thm:gksSPIE}`:
    `gks_spie_no_unstable_modes`, `gks_spie_unstable_mode_traj_eq_zero`,
    `satisfiesOversetSPIE2_affine_witness`, `satisfiesOversetSPIE2_travelingWave_witness`,
    `satisfiesOversetSPIE2_scatteringWave_witness`.
* `oversetGrid1dCartoon.tex` `\label{fig:oversetGrid1d}`:
  `leftOversetCoord`, `rightOversetCoord`, `leftOversetCoord_zero_eq_rightOversetCoord_one`,
  `rightOversetCoord_zero_eq_leftOversetCoord_neg_one`, `overset_overlap_width`.
* `stabilityProofs.tex` `\label{sec:GKSlemma}`:
  `gksQuadraticCoeffReal`, `gksQuadraticCoeff_eq_ofReal_of_norm_eq_one`, `gks_lemma_ime2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14592

/-! ### 1. Partitioned 3-Stage SPIE Formulation -/

section PartitionedSPIE

/-- Subset $\mathcal{G}_{\mathrm{e}}$ of component grids updated with explicit time-stepping. -/
def explicitGridSet {G : Type*} (isImplicitGrid : G → Bool) : Set G :=
  {g | isImplicitGrid g = false}
theorem explicitGridSet_def {G : Type*} (isImplicitGrid : G → Bool) :
    explicitGridSet isImplicitGrid = {g | isImplicitGrid g = false} := by rfl
@[simp, grind =] theorem mem_explicitGridSet_iff {G : Type*} (isImplicitGrid : G → Bool) (g : G) :
    g ∈ explicitGridSet isImplicitGrid ↔ isImplicitGrid g = false := by rfl

/-- Subset $\mathcal{G}_{\mathrm{i}}$ of component grids updated with implicit time-stepping. -/
def implicitGridSet {G : Type*} (isImplicitGrid : G → Bool) : Set G :=
  {g | isImplicitGrid g = true}
theorem implicitGridSet_def {G : Type*} (isImplicitGrid : G → Bool) :
    implicitGridSet isImplicitGrid = {g | isImplicitGrid g = true} := by rfl
@[simp, grind =] theorem mem_implicitGridSet_iff {G : Type*} (isImplicitGrid : G → Bool) (g : G) :
    g ∈ implicitGridSet isImplicitGrid ↔ isImplicitGrid g = true := by rfl

/-- The explicit and implicit grid sets exhaust the full multi-grid collection. -/
@[simp] theorem explicitGridSet_union_implicitGridSet {G : Type*} (isImplicitGrid : G → Bool) :
    explicitGridSet isImplicitGrid ∪ implicitGridSet isImplicitGrid = Set.univ := by
  ext g
  simp only [Set.mem_union, mem_explicitGridSet_iff, mem_implicitGridSet_iff, Set.mem_univ,
    iff_true]
  cases isImplicitGrid g <;> simp

/-- The explicit and implicit grid sets are disjoint. -/
theorem disjoint_explicitGridSet_implicitGridSet {G : Type*} (isImplicitGrid : G → Bool) :
    Disjoint (explicitGridSet isImplicitGrid) (implicitGridSet isImplicitGrid) := by
  rw [Set.disjoint_iff]
  rintro g ⟨he, hi⟩
  rw [mem_explicitGridSet_iff] at he
  rw [mem_implicitGridSet_iff, he] at hi
  exact Bool.false_ne_true hi

/-- Single explicit upwind dissipation correction step on a $\mathbb{C}$-module state space:
$u^{(k)} = u^{(k - 1)} - \nu \Delta t^2 Q ((u^{(k - 1)} - u_{\mathrm{prev}}) / (2 \Delta t))$. -/
noncomputable def spieUpwindStep {W : Type*} [AddCommGroup W] [Module ℂ W]
    (dt ν : ℝ) (Q : W →ₗ[ℂ] W) (uPrev uStage : W) : W :=
  uStage - ((ν * dt ^ 2 : ℝ) : ℂ) • Q (((2 * dt : ℝ) : ℂ)⁻¹ • (uStage - uPrev))
theorem spieUpwindStep_def {W : Type*} [AddCommGroup W] [Module ℂ W]
    (dt ν : ℝ) (Q : W →ₗ[ℂ] W) (uPrev uStage : W) :
    spieUpwindStep dt ν Q uPrev uStage =
      uStage - ((ν * dt ^ 2 : ℝ) : ℂ) • Q (((2 * dt : ℝ) : ℂ)⁻¹ • (uStage - uPrev)) := by rfl

/-- Single-stage upwind amplification operator $R = I - (\nu \Delta t / 2) Q$ on a
$\mathbb{C}$-module state space. -/
noncomputable def spieAmplificationOp {W : Type*} [AddCommGroup W] [Module ℂ W]
    (dt ν : ℝ) (Q : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  LinearMap.id - ((ν * dt / 2 : ℝ) : ℂ) • Q
theorem spieAmplificationOp_def {W : Type*} [AddCommGroup W] [Module ℂ W]
    (dt ν : ℝ) (Q : W →ₗ[ℂ] W) :
    spieAmplificationOp dt ν Q = LinearMap.id - ((ν * dt / 2 : ℝ) : ℂ) • Q := by rfl
@[simp, grind =] theorem spieAmplificationOp_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (dt ν : ℝ) (Q : W →ₗ[ℂ] W) (u : W) :
    spieAmplificationOp dt ν Q u = u - ((ν * dt / 2 : ℝ) : ℂ) • Q u := by rfl

/-- On `PeriodicGrid nd N`, `spieUpwindStep` with `periodicUpwindOp` coincides with
`upwindCorrectorStep`. -/
@[simp] theorem spieUpwindStep_periodicUpwindOp {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ) (p : ℕ)
    (ν : ℝ) : spieUpwindStep dt ν (periodicUpwindOp N c p) = upwindCorrectorStep N c dt p ν := by
  ext uPrev uStage j
  rw [spieUpwindStep_def, upwindCorrectorStep_def]
  have harg : (((2 * dt : ℝ) : ℂ)⁻¹ • (uStage - uPrev)) = (2 * dt)⁻¹ • (uStage - uPrev) := by
    ext i; simp [Complex.real_smul]
  rw [harg]
  simp [Complex.real_smul]

/-- On `PeriodicGrid nd N`, `spieAmplificationOp` with `periodicUpwindOp` coincides with
`upwindAmplificationOp`. -/
@[simp] theorem spieAmplificationOp_periodicUpwindOp {nd : ℕ} (N : Fin nd → ℕ) (c dt : ℝ)
    (p : ℕ) (ν : ℝ) :
    spieAmplificationOp dt ν (periodicUpwindOp N c p) = upwindAmplificationOp N c dt p ν := by
  rw [spieAmplificationOp_def, upwindAmplificationOp_def]

/-- Single-stage increment identity: for $\Delta t \ne 0$, subtracting $u_{\mathrm{prev}}$ from
`spieUpwindStep` applies `spieAmplificationOp` to $u_{\mathrm{stage}} - u_{\mathrm{prev}}$. -/
theorem spieUpwindStep_sub_prev {W : Type*} [AddCommGroup W] [Module ℂ W]
    {dt : ℝ} (hdt : dt ≠ 0) (ν : ℝ) (Q : W →ₗ[ℂ] W) (uPrev uStage : W) :
    spieUpwindStep dt ν Q uPrev uStage - uPrev =
      spieAmplificationOp dt ν Q (uStage - uPrev) := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hscalar : ((ν * dt ^ 2 : ℝ) : ℂ) * ((2 * dt : ℝ) : ℂ)⁻¹ = ((ν * dt / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hdtC]
  rw [spieUpwindStep_def, spieAmplificationOp_apply, map_smul, smul_smul, hscalar]
  abel

/-- Iterated $n_u$-stage increment identity for `spieUpwindStep` when $\Delta t \ne 0$. -/
theorem iterate_spieUpwindStep_sub_prev {W : Type*} [AddCommGroup W] [Module ℂ W]
    {dt : ℝ} (hdt : dt ≠ 0) (ν : ℝ) (Q : W →ₗ[ℂ] W) (n_u : ℕ) (uPrev uPred : W) :
    (spieUpwindStep dt ν Q uPrev)^[n_u] uPred - uPrev =
      (spieAmplificationOp dt ν Q ^ n_u) (uPred - uPrev) := by
  induction n_u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', spieUpwindStep_sub_prev hdt, ih, pow_succ']
    rfl

/-- Closed-form $n_u$-stage upwind predictor-corrector compression:
$(S_{u_{\mathrm{prev}}})^{n_u}(u_{\mathrm{pred}}) = R^{n_u} u_{\mathrm{pred}} +
(1 - R^{n_u}) u_{\mathrm{prev}}$ when $\Delta t \ne 0$. -/
theorem iterate_spieUpwindStep_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {dt : ℝ} (hdt : dt ≠ 0) (ν : ℝ) (Q : W →ₗ[ℂ] W) (n_u : ℕ) (uPrev uPred : W) :
    (spieUpwindStep dt ν Q uPrev)^[n_u] uPred =
      (spieAmplificationOp dt ν Q ^ n_u) uPred +
        (1 - spieAmplificationOp dt ν Q ^ n_u) uPrev := by
  have hsub := eq_add_of_sub_eq (iterate_spieUpwindStep_sub_prev hdt ν Q n_u uPrev uPred)
  have hone : (1 : W →ₗ[ℂ] W) uPrev = uPrev := rfl
  rw [hsub, map_sub, LinearMap.sub_apply, hone]
  abel

/-- Explicit predictor update on all explicit component grids $g \in \mathcal{G}_{\mathrm{e}}$. -/
def SatisfiesSPIEStage1 {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt : ℝ) (L_e : ∀ g, V g →ₗ[ℂ] V g)
    (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) : Prop :=
  ∀ g ∈ explicitGridSet isImplicitGrid,
    ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (uPred g - (2 : ℂ) • U (n + 1) g + U n g) = L_e g (U (n + 1) g)
theorem satisfiesSPIEStage1_def {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt : ℝ) (L_e : ∀ g, V g →ₗ[ℂ] V g)
    (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) :
    SatisfiesSPIEStage1 isImplicitGrid dt L_e U n uPred =
      (∀ g ∈ explicitGridSet isImplicitGrid,
        ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (uPred g - (2 : ℂ) • U (n + 1) g + U n g) =
          L_e g (U (n + 1) g)) := by rfl
@[simp, grind =] theorem satisfiesSPIEStage1_iff {G : Type*} {V : G → Type*}
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt : ℝ)
    (L_e : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) :
    SatisfiesSPIEStage1 isImplicitGrid dt L_e U n uPred ↔
      ∀ g : G, isImplicitGrid g = false →
        ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (uPred g - (2 : ℂ) • U (n + 1) g + U n g) =
          L_e g (U (n + 1) g) := by rfl

/-- Implicit predictor update on all implicit component grids $g \in \mathcal{G}_{\mathrm{i}}$. -/
def SatisfiesSPIEStage2 {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt : ℝ)
    (L_i : ∀ g, V g → V g → V g → V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) : Prop :=
  ∀ g ∈ implicitGridSet isImplicitGrid,
    ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (uPred g - (2 : ℂ) • U (n + 1) g + U n g) =
      L_i g (uPred g) (U (n + 1) g) (U n g)
theorem satisfiesSPIEStage2_def {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt : ℝ)
    (L_i : ∀ g, V g → V g → V g → V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) :
    SatisfiesSPIEStage2 isImplicitGrid dt L_i U n uPred =
      (∀ g ∈ implicitGridSet isImplicitGrid,
        ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (uPred g - (2 : ℂ) • U (n + 1) g + U n g) =
          L_i g (uPred g) (U (n + 1) g) (U n g)) := by rfl
@[simp, grind =] theorem satisfiesSPIEStage2_iff {G : Type*} {V : G → Type*}
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt : ℝ)
    (L_i : ∀ g, V g → V g → V g → V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) :
    SatisfiesSPIEStage2 isImplicitGrid dt L_i U n uPred ↔
      ∀ g : G, isImplicitGrid g = true →
        ((dt ^ 2 : ℝ) : ℂ)⁻¹ • (uPred g - (2 : ℂ) • U (n + 1) g + U n g) =
          L_i g (uPred g) (U (n + 1) g) (U n g) := by rfl

/-- Upwind dissipation corrector update across all grids
$g \in \mathcal{G}_{\mathrm{e}} \cup \mathcal{G}_{\mathrm{i}}$. -/
def SatisfiesSPIEStage3 {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt ν : ℝ) (n_u : ℕ)
    (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) : Prop :=
  ∀ g ∈ explicitGridSet isImplicitGrid ∪ implicitGridSet isImplicitGrid,
    U (n + 2) g = (spieUpwindStep dt ν (Q g) (U n g))^[n_u] (uPred g)
theorem satisfiesSPIEStage3_def {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt ν : ℝ) (n_u : ℕ)
    (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) :
    SatisfiesSPIEStage3 isImplicitGrid dt ν n_u Q U n uPred =
      (∀ g ∈ explicitGridSet isImplicitGrid ∪ implicitGridSet isImplicitGrid,
        U (n + 2) g = (spieUpwindStep dt ν (Q g) (U n g))^[n_u] (uPred g)) := by rfl
@[simp, grind =] theorem satisfiesSPIEStage3_iff {G : Type*} {V : G → Type*}
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt ν : ℝ)
    (n_u : ℕ) (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) (n : ℕ) (uPred : ∀ g, V g) :
    SatisfiesSPIEStage3 isImplicitGrid dt ν n_u Q U n uPred ↔
      ∀ g : G, U (n + 2) g = (spieUpwindStep dt ν (Q g) (U n g))^[n_u] (uPred g) := by
  rw [satisfiesSPIEStage3_def, explicitGridSet_union_implicitGridSet]; simp

/-- Full three-stage spatially partitioned implicit-explicit (SPIE) trajectory predicate on a
multi-grid collection partitioned by `isImplicitGrid`. -/
def SatisfiesPartitionedSPIE {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt ν : ℝ) (n_u : ℕ)
    (L_e : ∀ g, V g →ₗ[ℂ] V g) (L_i : ∀ g, V g → V g → V g → V g)
    (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) : Prop :=
  ∀ n : ℕ, ∃ uPred : ∀ g, V g,
    SatisfiesSPIEStage1 isImplicitGrid dt L_e U n uPred ∧
      SatisfiesSPIEStage2 isImplicitGrid dt L_i U n uPred ∧
      SatisfiesSPIEStage3 isImplicitGrid dt ν n_u Q U n uPred
theorem satisfiesPartitionedSPIE_def {G : Type*} {V : G → Type*} [∀ g, AddCommGroup (V g)]
    [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt ν : ℝ) (n_u : ℕ)
    (L_e : ∀ g, V g →ₗ[ℂ] V g) (L_i : ∀ g, V g → V g → V g → V g)
    (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) :
    SatisfiesPartitionedSPIE isImplicitGrid dt ν n_u L_e L_i Q U =
      (∀ n : ℕ, ∃ uPred : ∀ g, V g,
        SatisfiesSPIEStage1 isImplicitGrid dt L_e U n uPred ∧
          SatisfiesSPIEStage2 isImplicitGrid dt L_i U n uPred ∧
          SatisfiesSPIEStage3 isImplicitGrid dt ν n_u Q U n uPred) := by rfl
@[simp, grind =] theorem satisfiesPartitionedSPIE_iff {G : Type*} {V : G → Type*}
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool) (dt ν : ℝ)
    (n_u : ℕ) (L_e : ∀ g, V g →ₗ[ℂ] V g) (L_i : ∀ g, V g → V g → V g → V g)
    (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) :
    SatisfiesPartitionedSPIE isImplicitGrid dt ν n_u L_e L_i Q U ↔
      ∀ n : ℕ, ∃ uPred : ∀ g, V g,
        SatisfiesSPIEStage1 isImplicitGrid dt L_e U n uPred ∧
          SatisfiesSPIEStage2 isImplicitGrid dt L_i U n uPred ∧
          SatisfiesSPIEStage3 isImplicitGrid dt ν n_u Q U n uPred := by rfl

/-- Equivalent compressed characterization of `SatisfiesPartitionedSPIE` when $\Delta t \ne 0$:
the $n_u$-stage dissipation corrector compresses on every grid $g : G$ to
$U_g^{n + 2} = R_g^{n_u} u_{\mathrm{pred}, g} + (1 - R_g^{n_u}) U_g^n$ where
$R_g = \mathrm{spieAmplificationOp}\;\Delta t\;\nu\;(Q_g)$. -/
theorem satisfiesPartitionedSPIE_compressed_iff {G : Type*} {V : G → Type*}
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℂ (V g)] (isImplicitGrid : G → Bool)
    {dt : ℝ} (hdt : dt ≠ 0) (ν : ℝ) (n_u : ℕ) (L_e : ∀ g, V g →ₗ[ℂ] V g)
    (L_i : ∀ g, V g → V g → V g → V g) (Q : ∀ g, V g →ₗ[ℂ] V g) (U : ℕ → ∀ g, V g) :
    SatisfiesPartitionedSPIE isImplicitGrid dt ν n_u L_e L_i Q U ↔
      ∀ n : ℕ, ∃ uPred : ∀ g, V g,
        SatisfiesSPIEStage1 isImplicitGrid dt L_e U n uPred ∧
          SatisfiesSPIEStage2 isImplicitGrid dt L_i U n uPred ∧
          ∀ g : G, U (n + 2) g = (spieAmplificationOp dt ν (Q g) ^ n_u) (uPred g) +
            (1 - spieAmplificationOp dt ν (Q g) ^ n_u) (U n g) := by
  rw [satisfiesPartitionedSPIE_iff]
  refine forall_congr' fun n ↦ exists_congr fun uPred ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [satisfiesSPIEStage3_iff]
  exact forall_congr' fun g ↦ by rw [iterate_spieUpwindStep_eq hdt ν (Q g) n_u (U n g) (uPred g)]

end PartitionedSPIE

/-! ### 2. 1D Infinite-Domain Overset Grid Geometry & SPIE2 Model -/

section OversetModel

/-- Physical coordinate $x_{L, j} = (j + 1) h$ of index $j \in \mathbb{Z}$ on the left overset
half-grid. -/
noncomputable def leftOversetCoord (h : ℝ) (j : ℤ) : ℝ := ((j : ℝ) + 1) * h
theorem leftOversetCoord_def (h : ℝ) (j : ℤ) :
    leftOversetCoord h j = ((j : ℝ) + 1) * h := by rfl

/-- Physical coordinate $x_{R, j} = j h$ of index $j \in \mathbb{Z}$ on the right overset
half-grid. -/
noncomputable def rightOversetCoord (h : ℝ) (j : ℤ) : ℝ := (j : ℝ) * h
theorem rightOversetCoord_def (h : ℝ) (j : ℤ) :
    rightOversetCoord h j = (j : ℝ) * h := by rfl

/-- Uniform index-shift alignment $x_{L, j} = x_{R, j + 1}$ between the left and right overset
grids. -/
theorem leftOversetCoord_eq_rightOversetCoord_add_one (h : ℝ) (j : ℤ) :
    leftOversetCoord h j = rightOversetCoord h (j + 1) := by
  rw [leftOversetCoord_def, rightOversetCoord_def]; push_cast; ring

/-- Coincidence of the left interpolation point $x_{L, 0}$ with the interior right grid point
$x_{R, 1}$, underlying the direct injection condition $U_{L, 0}^n = U_{R, 1}^n$. -/
theorem leftOversetCoord_zero_eq_rightOversetCoord_one (h : ℝ) :
    leftOversetCoord h 0 = rightOversetCoord h 1 := by
  rw [leftOversetCoord_def, rightOversetCoord_def]; push_cast; ring

/-- Coincidence of the right interpolation point $x_{R, 0}$ with the interior left grid point
$x_{L, -1}$, underlying the direct injection condition $U_{R, 0}^n = U_{L, -1}^n$. -/
theorem rightOversetCoord_zero_eq_leftOversetCoord_neg_one (h : ℝ) :
    rightOversetCoord h 0 = leftOversetCoord h (-1) := by
  rw [rightOversetCoord_def, leftOversetCoord_def]; push_cast; ring

/-- The left and right overset half-grids overlap by the physical distance
$x_{L, 0} - x_{R, 0} = h$. -/
theorem overset_overlap_width (h : ℝ) :
    leftOversetCoord h 0 - rightOversetCoord h 0 = h := by
  rw [leftOversetCoord_def, rightOversetCoord_def]; push_cast; ring

/-- Coupled one-dimensional infinite-domain overset SPIE2 wave discretization:
explicit EME2 on the left half-grid $j < 0$, implicit IME2 with parameter $\alpha_2$ on the right
half-grid $j > 0$, spatial boundedness at each time level on $j \le 0$ and $j \ge 0$, and exact
collocated overlap interpolation $U_{L, 0}^n = U_{R, 1}^n$ and $U_{R, 0}^n = U_{L, -1}^n$. -/
def SatisfiesOversetSPIE2 (c dt h α₂ : ℝ) (U_L U_R : ℤ → ℤ → ℂ) : Prop :=
  (∀ n j : ℤ, j < 0 →
    NumericalAnalysis.centralSecondDiff dt (fun m ↦ U_L m j) n =
      ((c ^ 2 / h ^ 2 : ℝ) : ℂ) * NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ) (U_L n) j) ∧
  (∀ n j : ℤ, 0 < j →
    NumericalAnalysis.centralSecondDiff dt (fun m ↦ U_R m j) n =
      ((c ^ 2 / h ^ 2 : ℝ) : ℂ) * NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ)
        (fun k ↦ (α₂ : ℂ) * U_R (n + 1) k + ((1 - 2 * α₂ : ℝ) : ℂ) * U_R n k +
          (α₂ : ℂ) * U_R (n - 1) k) j) ∧
  (∀ n : ℤ, ∃ M_L : ℝ, ∀ j : ℤ, j ≤ 0 → ‖U_L n j‖ ≤ M_L) ∧
  (∀ n : ℤ, ∃ M_R : ℝ, ∀ j : ℤ, 0 ≤ j → ‖U_R n j‖ ≤ M_R) ∧
  (∀ n : ℤ, U_L n 0 = U_R n 1) ∧
  (∀ n : ℤ, U_R n 0 = U_L n (-1))
theorem satisfiesOversetSPIE2_def (c dt h α₂ : ℝ) (U_L U_R : ℤ → ℤ → ℂ) :
    SatisfiesOversetSPIE2 c dt h α₂ U_L U_R =
      ((∀ n j : ℤ, j < 0 →
        NumericalAnalysis.centralSecondDiff dt (fun m ↦ U_L m j) n =
          ((c ^ 2 / h ^ 2 : ℝ) : ℂ) * NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ) (U_L n) j) ∧
      (∀ n j : ℤ, 0 < j →
        NumericalAnalysis.centralSecondDiff dt (fun m ↦ U_R m j) n =
          ((c ^ 2 / h ^ 2 : ℝ) : ℂ) * NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ)
            (fun k ↦ (α₂ : ℂ) * U_R (n + 1) k + ((1 - 2 * α₂ : ℝ) : ℂ) * U_R n k +
              (α₂ : ℂ) * U_R (n - 1) k) j) ∧
      (∀ n : ℤ, ∃ M_L : ℝ, ∀ j : ℤ, j ≤ 0 → ‖U_L n j‖ ≤ M_L) ∧
      (∀ n : ℤ, ∃ M_R : ℝ, ∀ j : ℤ, 0 ≤ j → ‖U_R n j‖ ≤ M_R) ∧
      (∀ n : ℤ, U_L n 0 = U_R n 1) ∧
      (∀ n : ℤ, U_R n 0 = U_L n (-1))) := by rfl
@[simp, grind =] theorem satisfiesOversetSPIE2_iff (c dt h α₂ : ℝ) (U_L U_R : ℤ → ℤ → ℂ) :
    SatisfiesOversetSPIE2 c dt h α₂ U_L U_R ↔
      (∀ n j : ℤ, j < 0 →
        NumericalAnalysis.centralSecondDiff dt (fun m ↦ U_L m j) n =
          ((c ^ 2 / h ^ 2 : ℝ) : ℂ) * NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ) (U_L n) j) ∧
      (∀ n j : ℤ, 0 < j →
        NumericalAnalysis.centralSecondDiff dt (fun m ↦ U_R m j) n =
          ((c ^ 2 / h ^ 2 : ℝ) : ℂ) * NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ)
            (fun k ↦ (α₂ : ℂ) * U_R (n + 1) k + ((1 - 2 * α₂ : ℝ) : ℂ) * U_R n k +
              (α₂ : ℂ) * U_R (n - 1) k) j) ∧
      (∀ n : ℤ, ∃ M_L : ℝ, ∀ j : ℤ, j ≤ 0 → ‖U_L n j‖ ≤ M_L) ∧
      (∀ n : ℤ, ∃ M_R : ℝ, ∀ j : ℤ, 0 ≤ j → ‖U_R n j‖ ≤ M_R) ∧
      (∀ n : ℤ, U_L n 0 = U_R n 1) ∧
      (∀ n : ℤ, U_R n 0 = U_L n (-1)) := by rfl

end OversetModel

/-! ### 3. Cauchy Dispersion Lemma for EME2 and IME2 -/

section GKSLemma

/-- Rational quadratic half-trace coefficient
$b = \frac{1 + (1 / 2 - \alpha_2) \lambda^2 (\kappa - 2 + \kappa^{-1})}
{1 - \alpha_2 \lambda^2 (\kappa - 2 + \kappa^{-1})}$ governing Cauchy amplification roots of
$a^2 - 2 b a + 1 = 0$ for the three-level IME2 / EME2 wave discretization. -/
noncomputable def gksQuadraticCoeff (α₂ lam : ℝ) (κ : ℂ) : ℂ :=
  (1 + ((1 / 2 - α₂ : ℝ) : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹)) /
    (1 - (α₂ : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹))
theorem gksQuadraticCoeff_def (α₂ lam : ℝ) (κ : ℂ) :
    gksQuadraticCoeff α₂ lam κ =
      (1 + ((1 / 2 - α₂ : ℝ) : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹)) /
        (1 - (α₂ : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹)) := by rfl

private lemma unit_circle_laurent_eq {κ : ℂ} (hκ : ‖κ‖ = 1) :
    κ - 2 + κ⁻¹ = ((-(2 - 2 * κ.re) : ℝ) : ℂ) := by
  have hmul : κ * star κ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hκ, one_pow,
      Complex.ofReal_one]
  rw [inv_eq_of_mul_eq_one_right hmul]
  apply Complex.ext
  · simp; ring
  · simp

private lemma two_sub_two_re_bounds {κ : ℂ} (hκ : ‖κ‖ = 1) :
    0 ≤ 2 - 2 * κ.re ∧ 2 - 2 * κ.re ≤ 4 := by
  have hre : |κ.re| ≤ 1 := hκ ▸ Complex.abs_re_le_norm κ
  obtain ⟨hlo, hhi⟩ := abs_le.mp hre
  exact ⟨by linarith, by linarith⟩

/-- For $\alpha_2 \ge 0$ and $|\kappa| = 1$, the denominator
$1 - \alpha_2 \lambda^2 (\kappa - 2 + \kappa^{-1})$ of `gksQuadraticCoeff` is strictly positive
and hence nonzero in $\mathbb{C}$. -/
theorem gksQuadraticCoeff_denom_ne_zero {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (lam : ℝ) {κ : ℂ}
    (hκ : ‖κ‖ = 1) :
    1 - (α₂ : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) ≠ 0 := by
  obtain ⟨hs0, _⟩ := two_sub_two_re_bounds hκ
  have hrew : 1 - (α₂ : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) =
      ((1 + α₂ * lam ^ 2 * (2 - 2 * κ.re) : ℝ) : ℂ) := by
    rw [unit_circle_laurent_eq hκ]; push_cast; ring
  rw [hrew]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Real-valued expression of `gksQuadraticCoeff` on the unit circle $|\kappa| = 1$ in terms of
$s = 2 - 2 \mathrm{Re}\,\kappa \in [0, 4]$. -/
noncomputable def gksQuadraticCoeffReal (α₂ lam s : ℝ) : ℝ :=
  (1 - (1 / 2 - α₂) * lam ^ 2 * s) / (1 + α₂ * lam ^ 2 * s)
theorem gksQuadraticCoeffReal_def (α₂ lam s : ℝ) :
    gksQuadraticCoeffReal α₂ lam s =
      (1 - (1 / 2 - α₂) * lam ^ 2 * s) / (1 + α₂ * lam ^ 2 * s) := by rfl

/-- When $|\kappa| = 1$, `gksQuadraticCoeff α₂ lam κ` is the real cast of
`gksQuadraticCoeffReal α₂ lam (2 - 2 * κ.re)`. -/
theorem gksQuadraticCoeff_eq_ofReal_of_norm_eq_one (α₂ lam : ℝ) {κ : ℂ} (hκ : ‖κ‖ = 1) :
    gksQuadraticCoeff α₂ lam κ =
      (gksQuadraticCoeffReal α₂ lam (2 - 2 * κ.re) : ℂ) := by
  rw [gksQuadraticCoeff_def, gksQuadraticCoeffReal_def, unit_circle_laurent_eq hκ]
  push_cast
  congr 1 <;> ring

private lemma abs_gksQuadraticCoeffReal_le_one_of_abs_le_one {α₂ lam s : ℝ}
    (hlam : |lam| ≤ 1) (hα₂ : 0 ≤ α₂) (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    |gksQuadraticCoeffReal α₂ lam s| ≤ 1 := by
  rw [gksQuadraticCoeffReal_def]
  have hden : 0 < 1 + α₂ * lam ^ 2 * s := by positivity
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlam
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
  have hprod_le : lam ^ 2 * s ≤ 4 := by nlinarith [sq_nonneg lam]
  have hkey : (1 - 4 * α₂) * (lam ^ 2 * s) ≤ 4 := by
    calc (1 - 4 * α₂) * (lam ^ 2 * s)
        ≤ 1 * (lam ^ 2 * s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 4 := by linarith
  exact ⟨by linarith, by nlinarith [sq_nonneg lam]⟩

private lemma abs_gksQuadraticCoeffReal_le_one_of_quarter_le {α₂ : ℝ} (hα₂ : 1 / 4 ≤ α₂)
    (lam : ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    |gksQuadraticCoeffReal α₂ lam s| ≤ 1 := by
  rw [gksQuadraticCoeffReal_def]
  have hα₂0 : 0 ≤ α₂ := by linarith
  have hden : 0 < 1 + α₂ * lam ^ 2 * s := by positivity
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  have hnonpos : (1 - 4 * α₂) * (lam ^ 2 * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact ⟨by linarith, by nlinarith [sq_nonneg lam]⟩

/-- Sharpened CFL-regime Cauchy root theorem: whenever $|\lambda| \le 1$, $\alpha_2 \ge 0$, and
$|\kappa| = 1$, every root $a \in \mathbb{C}$ of
$a^2 - 2\,\mathrm{gksQuadraticCoeff}(\alpha_2, \lambda, \kappa)\,a + 1 = 0$ satisfies $|a| = 1$. -/
theorem gks_lemma_ime2_of_abs_le_one {α₂ lam : ℝ} {a κ : ℂ} (hlam : |lam| ≤ 1) (hα₂ : 0 ≤ α₂)
    (hκ : ‖κ‖ = 1) (ha : a ^ 2 - 2 * gksQuadraticCoeff α₂ lam κ * a + 1 = 0) : ‖a‖ = 1 := by
  obtain ⟨hs0, hs4⟩ := two_sub_two_re_bounds hκ
  rw [gksQuadraticCoeff_eq_ofReal_of_norm_eq_one α₂ lam hκ] at ha
  exact LinearMultistep.norm_eq_one_of_quadratic_one
    (abs_gksQuadraticCoeffReal_le_one_of_abs_le_one hlam hα₂ hs0 hs4) ha

/-- Unconditional implicit-regime Cauchy root theorem: whenever $\alpha_2 \ge 1 / 4$ and
$|\kappa| = 1$, for every $\lambda \in \mathbb{R}$, every root $a \in \mathbb{C}$ of
$a^2 - 2\,\mathrm{gksQuadraticCoeff}(\alpha_2, \lambda, \kappa)\,a + 1 = 0$ satisfies $|a| = 1$. -/
theorem gks_lemma_ime2_of_quarter_le {α₂ lam : ℝ} {a κ : ℂ} (hα₂ : 1 / 4 ≤ α₂)
    (hκ : ‖κ‖ = 1) (ha : a ^ 2 - 2 * gksQuadraticCoeff α₂ lam κ * a + 1 = 0) : ‖a‖ = 1 := by
  obtain ⟨hs0, _⟩ := two_sub_two_re_bounds hκ
  rw [gksQuadraticCoeff_eq_ofReal_of_norm_eq_one α₂ lam hκ] at ha
  exact LinearMultistep.norm_eq_one_of_quadratic_one
    (abs_gksQuadraticCoeffReal_le_one_of_quarter_le hα₂ lam hs0) ha

/-- Cauchy dispersion stability lemma for EME2 and IME2: if $|\kappa| = 1$ and $a \in \mathbb{C}$
satisfies $a^2 - 2\,\mathrm{gksQuadraticCoeff}(\alpha_2, \lambda, \kappa)\,a + 1 = 0$, then
$|a| = 1$ whenever either $0 \le \lambda < 1$ and $\alpha_2 \ge 0$, or $\lambda > 0$ and
$\alpha_2 \ge 1 / 4$. -/
theorem gks_lemma_ime2 {α₂ lam : ℝ} {a κ : ℂ}
    (hcond : (0 ≤ lam ∧ lam < 1 ∧ 0 ≤ α₂) ∨ (0 < lam ∧ 1 / 4 ≤ α₂))
    (hκ : ‖κ‖ = 1)
    (ha : a ^ 2 - 2 * gksQuadraticCoeff α₂ lam κ * a + 1 = 0) : ‖a‖ = 1 := by
  rcases hcond with ⟨hlam0, hlam1, hα₂⟩ | ⟨_, hα₂⟩
  · exact gks_lemma_ime2_of_abs_le_one (abs_le.mpr ⟨by linarith, hlam1.le⟩) hα₂ hκ ha
  · exact gks_lemma_ime2_of_quarter_le hα₂ hκ ha

end GKSLemma

/-! ### 4. GKS Normal-Mode Stability of Overset SPIE2 -/

section GKSSPIEStability

private lemma laurent_ne_zero_of_one_lt_norm {a : ℂ} (ha : 1 < ‖a‖) :
    a - 2 + a⁻¹ ≠ 0 := by
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have ha1 : a ≠ 1 := by rintro rfl; norm_num at ha
  intro h0
  have hsq : (a - 1) * (a - 1) = 0 := by
    calc (a - 1) * (a - 1) = a * (a - 2 + a⁻¹) + (1 - a * a⁻¹) := by ring
      _ = 0 := by rw [h0, mul_inv_cancel₀ ha0]; ring
  rcases mul_eq_zero.mp hsq with h | h <;> exact ha1 (sub_eq_zero.mp h)

private lemma centralSecondDiff_zero_zpow_mul (dt : ℝ) (a z : ℂ) :
    NumericalAnalysis.centralSecondDiff dt (fun m : ℤ ↦ a ^ m * z) 0 =
      ((dt ^ 2 : ℝ) : ℂ)⁻¹ * ((a - 2 + a⁻¹) * z) := by
  rw [NumericalAnalysis.centralSecondDiff_def]
  simp only [zero_add, zpow_one, zpow_zero, one_mul, zero_sub, zpow_neg, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private lemma gks_quadratic_eq_zero_of_implicit_dispersion {α₂ lam : ℝ} (hα₂ : 0 ≤ α₂)
    {a κ : ℂ} (ha0 : a ≠ 0) (hκ : ‖κ‖ = 1)
    (hdisp : a - 2 + a⁻¹ =
      (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) * (1 + (α₂ : ℂ) * (a - 2 + a⁻¹))) :
    a ^ 2 - 2 * gksQuadraticCoeff α₂ lam κ * a + 1 = 0 := by
  set D : ℂ := 1 - (α₂ : ℂ) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹)
  have hD : D ≠ 0 := gksQuadraticCoeff_denom_ne_zero hα₂ lam hκ
  have hrel : D * (a - 2 + a⁻¹) = (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) := by
    simp only [D]; linear_combination hdisp
  have hcoeff : 2 * gksQuadraticCoeff α₂ lam κ = a + a⁻¹ := by
    rw [gksQuadraticCoeff_def, mul_div_assoc', div_eq_iff hD]
    push_cast
    calc 2 * (1 + (1 / 2 - (α₂ : ℂ)) * (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹))
        = 2 * D + (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) := by simp only [D]; ring
      _ = 2 * D + D * (a - 2 + a⁻¹) := by rw [← hrel]
      _ = (a + a⁻¹) * D := by ring
  rw [hcoeff]
  calc a ^ 2 - (a + a⁻¹) * a + 1 = 1 - a⁻¹ * a := by ring
    _ = 0 := by rw [inv_mul_cancel₀ ha0, sub_self]

/-- Normal-mode (GKS) stability of the one-dimensional infinite-domain overset SPIE2 scheme:
for $c > 0$, $\Delta t > 0$, $h > 0$, CFL ratio $\lambda = c \Delta t / h < 1$, and
$\alpha_2 \ge 0$, any separable mode solution $(U_L^n, U_R^n) = (a^n \varphi_L, a^n \varphi_R)$ of
`SatisfiesOversetSPIE2` with $|a| > 1$ vanishes identically on both active half-grids
($\varphi_L(j) = 0$ for all $j \le 0$ and $\varphi_R(j) = 0$ for all $j \ge 0$). -/
theorem gks_spie_no_unstable_modes {c dt h α₂ : ℝ} (hc : 0 < c) (hdt : 0 < dt) (hh : 0 < h)
    (hlam : c * dt / h < 1) (hα₂ : 0 ≤ α₂) {a : ℂ} (ha : 1 < ‖a‖) {φ_L φ_R : ℤ → ℂ}
    (hsol : SatisfiesOversetSPIE2 c dt h α₂ (fun n j ↦ a ^ n * φ_L j)
      (fun n j ↦ a ^ n * φ_R j)) :
    (∀ j : ℤ, j ≤ 0 → φ_L j = 0) ∧ (∀ j : ℤ, 0 ≤ j → φ_R j = 0) := by
  obtain ⟨hL_pde, hR_pde, hL_bdd, hR_bdd, h_interpL, h_interpR⟩ :=
    (satisfiesOversetSPIE2_iff c dt h α₂ _ _).mp hsol
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hμ_ne : a - 2 + a⁻¹ ≠ 0 := laurent_ne_zero_of_one_lt_norm ha
  set lam : ℝ := c * dt / h
  have hlam_pos : 0 < lam := div_pos (mul_pos hc hdt) hh
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.ne'
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hlam2_ne : (lam : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hlamC
  have hlam_sq : ((dt ^ 2 : ℝ) : ℂ) * ((c ^ 2 / h ^ 2 : ℝ) : ℂ) = (lam : ℂ) ^ 2 := by
    simp only [lam]; push_cast; field_simp [hhC]
  have h_matchL : φ_L 0 = φ_R 1 := by simpa using h_interpL 0
  have h_matchR : φ_R 0 = φ_L (-1) := by simpa using h_interpR 0
  have hL_bdd0 : ∃ M_L : ℝ, ∀ m : ℕ, ‖φ_L (-(m : ℤ))‖ ≤ M_L := by
    obtain ⟨M_L, hM⟩ := hL_bdd 0
    exact ⟨M_L, fun m ↦ by simpa using hM (-(m : ℤ)) (by omega)⟩
  have hR_bdd0 : ∃ M_R : ℝ, ∀ m : ℕ, ‖φ_R (m : ℤ)‖ ≤ M_R := by
    obtain ⟨M_R, hM⟩ := hR_bdd 0
    exact ⟨M_R, fun m ↦ by simpa using hM (m : ℤ) (by omega)⟩
  -- Left half-grid: explicit EME2 spatial recurrence
  set b_L : ℂ := 1 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2)
  have h2lam2 : 2 * (lam : ℂ) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hlam2_ne
  have hL_rec : ∀ j : ℤ, j < 0 → φ_L (j + 1) - 2 * b_L * φ_L j + φ_L (j - 1) = 0 := by
    intro j hj
    have hpde := hL_pde 0 j hj
    rw [centralSecondDiff_zero_zpow_mul, NumericalAnalysis.evenCenteredDiff_one] at hpde
    simp only [zpow_zero, one_mul, nsmul_eq_mul, Nat.cast_ofNat] at hpde
    have hmul := congr_arg (((dt ^ 2 : ℝ) : ℂ) * ·) hpde
    have hdt2_ne : ((dt ^ 2 : ℝ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hdtC
    rw [← mul_assoc, mul_inv_cancel₀ hdt2_ne, one_mul, ← mul_assoc, hlam_sq] at hmul
    have hbL : (lam : ℂ) ^ 2 * (2 * b_L) = 2 * (lam : ℂ) ^ 2 + (a - 2 + a⁻¹) := by
      simp only [b_L]
      calc (lam : ℂ) ^ 2 * (2 * (1 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2)))
          = 2 * (lam : ℂ) ^ 2 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2) * (2 * (lam : ℂ) ^ 2) := by
              ring
        _ = 2 * (lam : ℂ) ^ 2 + (a - 2 + a⁻¹) := by rw [div_mul_cancel₀ _ h2lam2]
    have hprod0 : (lam : ℂ) ^ 2 * (φ_L (j + 1) - 2 * b_L * φ_L j + φ_L (j - 1)) = 0 := by
      calc (lam : ℂ) ^ 2 * (φ_L (j + 1) - 2 * b_L * φ_L j + φ_L (j - 1))
          = (lam : ℂ) ^ 2 * (φ_L (j + 1) - 2 * φ_L j + φ_L (j - 1)) -
              (a - 2 + a⁻¹) * φ_L j := by linear_combination -φ_L j * hbL
        _ = 0 := sub_eq_zero.mpr hmul.symm
    exact (mul_eq_zero.mp hprod0).resolve_left hlam2_ne
  have hL_no_unit : ∀ κ : ℂ, κ ^ 2 - 2 * b_L * κ + 1 = 0 → ‖κ‖ ≠ 1 := by
    intro κ hκ_root hκ_norm
    have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ_norm
    have hdisp : a - 2 + a⁻¹ =
        (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) * (1 + ((0 : ℝ) : ℂ) * (a - 2 + a⁻¹)) := by
      have hdivProd : κ * (κ - 2 * b_L + κ⁻¹) = 0 := by
        calc κ * (κ - 2 * b_L + κ⁻¹) = κ ^ 2 - 2 * b_L * κ + κ * κ⁻¹ := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hκ0]; exact hκ_root
      have hdiv : κ - 2 * b_L + κ⁻¹ = 0 := (mul_eq_zero.mp hdivProd).resolve_left hκ0
      have hκ_mul : (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) = a - 2 + a⁻¹ := by
        have hκ_eq : κ - 2 + κ⁻¹ = 2 * (b_L - 1) := by linear_combination hdiv
        rw [hκ_eq]; simp only [b_L]
        calc (lam : ℂ) ^ 2 * (2 * (1 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2) - 1))
            = (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2) * (2 * (lam : ℂ) ^ 2) := by ring
          _ = a - 2 + a⁻¹ := div_mul_cancel₀ _ h2lam2
      simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one, hκ_mul]
    have ha_quad := gks_quadratic_eq_zero_of_implicit_dispersion
      (le_refl (0 : ℝ)) ha0 hκ_norm hdisp
    exact ha.ne' (gks_lemma_ime2 (Or.inl ⟨hlam_pos.le, hlam, le_rfl⟩) hκ_norm ha_quad)
  obtain ⟨κ_L, hκL_root, _, hκL_lt, _⟩ :=
    LinearMultistep.exists_subUnit_root_of_no_unit_root hL_no_unit
  have hφL_pow : ∀ m : ℕ, φ_L (-(m : ℤ)) = φ_L 0 * κ_L ^ m :=
    LinearMultistep.eq_pow_of_bounded_left_twoStep hκL_root hκL_lt hL_rec hL_bdd0
  have hφL_neg1 : φ_L (-1) = φ_L 0 * κ_L := by simpa using hφL_pow 1
  -- Right half-grid: implicit IME2 spatial equation
  set w : ℂ := (α₂ : ℂ) * a + ((1 - 2 * α₂ : ℝ) : ℂ) + (α₂ : ℂ) * a⁻¹
  have hw_eq : w = 1 + (α₂ : ℂ) * (a - 2 + a⁻¹) := by simp only [w]; push_cast; ring
  have hR_eq : ∀ j : ℤ, 0 < j →
      (a - 2 + a⁻¹) * φ_R j = (lam : ℂ) ^ 2 * w * (φ_R (j + 1) - 2 * φ_R j + φ_R (j - 1)) := by
    intro j hj
    have hpde := hR_pde 0 j hj
    have hinner : (fun k : ℤ ↦ (α₂ : ℂ) * (a ^ ((0 : ℤ) + 1) * φ_R k) +
        ((1 - 2 * α₂ : ℝ) : ℂ) * (a ^ (0 : ℤ) * φ_R k) +
        (α₂ : ℂ) * (a ^ ((0 : ℤ) - 1) * φ_R k)) = fun k ↦ w * φ_R k := by
      ext k; simp only [zero_add, zpow_one, zpow_zero, one_mul, zero_sub, zpow_neg, w]; ring
    rw [centralSecondDiff_zero_zpow_mul, hinner, NumericalAnalysis.evenCenteredDiff_one] at hpde
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hpde
    have hmul := congr_arg (((dt ^ 2 : ℝ) : ℂ) * ·) hpde
    have hdt2_ne : ((dt ^ 2 : ℝ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hdtC
    rw [← mul_assoc, mul_inv_cancel₀ hdt2_ne, one_mul, ← mul_assoc, hlam_sq] at hmul
    linear_combination hmul
  by_cases hw0 : w = 0
  · -- Degenerate temporal implicit symbol w = 0
    have hR_pos_zero : ∀ j : ℤ, 0 < j → φ_R j = 0 := fun j hj ↦ by
      have h0 := hR_eq j hj
      rw [hw0, mul_zero, zero_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hμ_ne
    have hφL0 : φ_L 0 = 0 := h_matchL.trans (hR_pos_zero 1 (by omega))
    have hL_all_zero : ∀ j : ℤ, j ≤ 0 → φ_L j = 0 := fun j hj ↦ by
      have hj_eq : j = -((-j).toNat : ℤ) := by omega
      rw [hj_eq, hφL_pow, hφL0, zero_mul]
    have hφR0 : φ_R 0 = 0 := h_matchR.trans (hL_all_zero (-1) (by omega))
    refine ⟨hL_all_zero, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj_pos
    · exact hφR0
    · exact hR_pos_zero j hj_pos
  · -- Non-degenerate temporal implicit symbol w ≠ 0
    set b_R : ℂ := 1 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2 * w)
    have hlam2w_ne : (lam : ℂ) ^ 2 * w ≠ 0 := mul_ne_zero hlam2_ne hw0
    have h2lam2w : 2 * (lam : ℂ) ^ 2 * w ≠ 0 := mul_ne_zero h2lam2 hw0
    have hR_rec : ∀ j : ℤ, 0 < j → φ_R (j + 1) - 2 * b_R * φ_R j + φ_R (j - 1) = 0 := by
      intro j hj
      have hbR : (lam : ℂ) ^ 2 * w * (2 * b_R) = 2 * (lam : ℂ) ^ 2 * w + (a - 2 + a⁻¹) := by
        simp only [b_R]
        calc (lam : ℂ) ^ 2 * w * (2 * (1 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2 * w)))
            = 2 * (lam : ℂ) ^ 2 * w +
                (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2 * w) * (2 * (lam : ℂ) ^ 2 * w) := by ring
          _ = 2 * (lam : ℂ) ^ 2 * w + (a - 2 + a⁻¹) := by rw [div_mul_cancel₀ _ h2lam2w]
      have hprod0 : (lam : ℂ) ^ 2 * w * (φ_R (j + 1) - 2 * b_R * φ_R j + φ_R (j - 1)) = 0 := by
        calc (lam : ℂ) ^ 2 * w * (φ_R (j + 1) - 2 * b_R * φ_R j + φ_R (j - 1))
            = (lam : ℂ) ^ 2 * w * (φ_R (j + 1) - 2 * φ_R j + φ_R (j - 1)) -
                (a - 2 + a⁻¹) * φ_R j := by linear_combination -φ_R j * hbR
          _ = 0 := sub_eq_zero.mpr (hR_eq j hj).symm
      exact (mul_eq_zero.mp hprod0).resolve_left hlam2w_ne
    have hR_no_unit : ∀ κ : ℂ, κ ^ 2 - 2 * b_R * κ + 1 = 0 → ‖κ‖ ≠ 1 := by
      intro κ hκ_root hκ_norm
      have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ_norm
      have hdisp : a - 2 + a⁻¹ =
          (lam : ℂ) ^ 2 * (κ - 2 + κ⁻¹) * (1 + (α₂ : ℂ) * (a - 2 + a⁻¹)) := by
        have hdivProd : κ * (κ - 2 * b_R + κ⁻¹) = 0 := by
          calc κ * (κ - 2 * b_R + κ⁻¹) = κ ^ 2 - 2 * b_R * κ + κ * κ⁻¹ := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hκ0]; exact hκ_root
        have hdiv : κ - 2 * b_R + κ⁻¹ = 0 := (mul_eq_zero.mp hdivProd).resolve_left hκ0
        have hκ_eq : κ - 2 + κ⁻¹ = 2 * (b_R - 1) := by linear_combination hdiv
        rw [← hw_eq, hκ_eq]; simp only [b_R]
        calc a - 2 + a⁻¹
            = (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2 * w) * (2 * (lam : ℂ) ^ 2 * w) :=
                (div_mul_cancel₀ _ h2lam2w).symm
          _ = (lam : ℂ) ^ 2 * (2 * (1 + (a - 2 + a⁻¹) / (2 * (lam : ℂ) ^ 2 * w) - 1)) * w := by
                ring
      have ha_quad := gks_quadratic_eq_zero_of_implicit_dispersion hα₂ ha0 hκ_norm hdisp
      exact ha.ne' (gks_lemma_ime2 (Or.inl ⟨hlam_pos.le, hlam, hα₂⟩) hκ_norm ha_quad)
    obtain ⟨κ_R, hκR_root, _, hκR_lt, _⟩ :=
      LinearMultistep.exists_subUnit_root_of_no_unit_root hR_no_unit
    have hφR_pow : ∀ m : ℕ, φ_R (m : ℤ) = φ_R 0 * κ_R ^ m :=
      LinearMultistep.eq_pow_of_bounded_right_twoStep hκR_root hκR_lt hR_rec hR_bdd0
    have hφR1 : φ_R 1 = φ_R 0 * κ_R := by simpa using hφR_pow 1
    have hprod_lt : ‖κ_L * κ_R‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg κ_L, norm_nonneg κ_R]
    have hone_sub_ne : 1 - κ_L * κ_R ≠ 0 := fun h0 ↦ by
      have heq : κ_L * κ_R = 1 := (sub_eq_zero.mp h0).symm
      rw [heq, norm_one] at hprod_lt
      exact lt_irrefl _ hprod_lt
    have hφL0_mul : φ_L 0 * (1 - κ_L * κ_R) = 0 := by
      have hchain : φ_L 0 = φ_L 0 * κ_L * κ_R := by
        rw [← hφL_neg1, ← h_matchR, ← hφR1, ← h_matchL]
      linear_combination hchain
    have hφL0 : φ_L 0 = 0 := (mul_eq_zero.mp hφL0_mul).resolve_right hone_sub_ne
    have hφR0 : φ_R 0 = 0 := by rw [h_matchR, hφL_neg1, hφL0, zero_mul]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hj_eq : j = -((-j).toNat : ℤ) := by omega
      rw [hj_eq, hφL_pow, hφL0, zero_mul]
    · have hj_eq : j = (j.toNat : ℤ) := by omega
      rw [hj_eq, hφR_pow, hφR0, zero_mul]

/-- Trajectory-level corollary of `gks_spie_no_unstable_modes`: every unstable separable trajectory
$(U_L(n, j), U_R(n, j)) = (a^n \varphi_L(j), a^n \varphi_R(j))$ with $|a| > 1$ vanishes at all
time levels $n \in \mathbb{Z}$ across both active half-grids. -/
theorem gks_spie_unstable_mode_traj_eq_zero {c dt h α₂ : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (hh : 0 < h) (hlam : c * dt / h < 1) (hα₂ : 0 ≤ α₂) {a : ℂ} (ha : 1 < ‖a‖)
    {φ_L φ_R : ℤ → ℂ}
    (hsol : SatisfiesOversetSPIE2 c dt h α₂ (fun n j ↦ a ^ n * φ_L j)
      (fun n j ↦ a ^ n * φ_R j)) (n : ℤ) :
    (∀ j : ℤ, j ≤ 0 → a ^ n * φ_L j = 0) ∧ (∀ j : ℤ, 0 ≤ j → a ^ n * φ_R j = 0) := by
  obtain ⟨hL, hR⟩ := gks_spie_no_unstable_modes hc hdt hh hlam hα₂ ha hsol
  exact ⟨fun j hj ↦ by rw [hL j hj, mul_zero], fun j hj ↦ by rw [hR j hj, mul_zero]⟩

end GKSSPIEStability

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma centralSecondDiff_zpow_mul (dt : ℝ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) (n : ℤ) :
    NumericalAnalysis.centralSecondDiff dt (fun m : ℤ ↦ a ^ m * z) n =
      ((dt ^ 2 : ℝ) : ℂ)⁻¹ * (a - 2 + a⁻¹) * a ^ n * z := by
  have hadd : a ^ (n + 1) = a ^ n * a := by rw [zpow_add₀ ha, zpow_one]
  have hsub : a ^ (n - 1) = a ^ n * a⁻¹ := by rw [sub_eq_add_neg, zpow_add₀ ha, zpow_neg_one]
  rw [NumericalAnalysis.centralSecondDiff_def, hadd, hsub]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private lemma evenCenteredDiff_one_zpow (z : ℂ) {κ : ℂ} (hκ : κ ≠ 0) (j : ℤ) :
    NumericalAnalysis.evenCenteredDiff 1 (1 : ℤ) (fun k : ℤ ↦ z * κ ^ k) j =
      z * (κ - 2 + κ⁻¹) * κ ^ j := by
  have hadd : κ ^ (j + 1) = κ ^ j * κ := by rw [zpow_add₀ hκ, zpow_one]
  have hsub : κ ^ (j - 1) = κ ^ j * κ⁻¹ := by rw [sub_eq_add_neg, zpow_add₀ hκ, zpow_neg_one]
  rw [NumericalAnalysis.evenCenteredDiff_one, hadd, hsub]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Non-degenerate spatially uniform affine-in-time modes
$U_L(n, j) = U_R(n, j) = c_0 + c_1 (n / 2)$ satisfy `SatisfiesOversetSPIE2` at
$(c, \Delta t, h, \alpha_2) = (1, 1 / 2, 1, 1 / 4)$ ($\lambda = 1 / 2 < 1$). -/
theorem satisfiesOversetSPIE2_affine_witness (c₀ c₁ : ℂ) :
    SatisfiesOversetSPIE2 1 (1 / 2) 1 (1 / 4)
      (fun n _ ↦ c₀ + c₁ * ((n : ℂ) / 2)) (fun n _ ↦ c₀ + c₁ * ((n : ℂ) / 2)) := by
  rw [satisfiesOversetSPIE2_iff]
  refine ⟨fun n j _ ↦ ?_, fun n j _ ↦ ?_,
    fun n ↦ ⟨‖c₀ + c₁ * ((n : ℂ) / 2)‖, fun _ _ ↦ le_rfl⟩,
    fun n ↦ ⟨‖c₀ + c₁ * ((n : ℂ) / 2)‖, fun _ _ ↦ le_rfl⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [NumericalAnalysis.centralSecondDiff_def,
      NumericalAnalysis.evenCenteredDiff_const (by omega), mul_zero]
    simp only [Complex.real_smul]; push_cast; ring
  · rw [NumericalAnalysis.centralSecondDiff_def,
      NumericalAnalysis.evenCenteredDiff_const (by omega), mul_zero]
    simp only [Complex.real_smul]; push_cast; ring

/-- Unit-modulus temporal amplification factor $a = \frac{1}{2} + i \frac{\sqrt{3}}{2}$
($|a| = 1$, $a - 2 + a^{-1} = -1$) of the oscillatory overset traveling-wave witness. -/
noncomputable def travelingWaveAmp : ℂ :=
  1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
theorem travelingWaveAmp_def :
    travelingWaveAmp = 1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- `travelingWaveAmp` lies on the complex unit circle. -/
@[simp] theorem norm_travelingWaveAmp : ‖travelingWaveAmp‖ = 1 := by
  have hsq : ‖travelingWaveAmp‖ ^ 2 = 1 := by
    rw [travelingWaveAmp_def, Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).re = 1 / 2 := by simp
    have him : (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).im = Real.sqrt 3 / 2 := by simp
    rw [hre, him]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg travelingWaveAmp]

private lemma travelingWaveAmp_ne_zero : travelingWaveAmp ≠ 0 := by
  intro h0; have h1 := norm_travelingWaveAmp; rw [h0, norm_zero] at h1; norm_num at h1

private lemma travelingWaveAmp_laurent :
    travelingWaveAmp - 2 + travelingWaveAmp⁻¹ = -1 := by
  have hsq : travelingWaveAmp ^ 2 - travelingWaveAmp + 1 = 0 := by
    rw [travelingWaveAmp_def]
    have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 -
          (1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) + 1
        = (1 / 4 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 + 3) := by push_cast; ring
      _ = 0 := by rw [hs3, Complex.I_sq]; ring
  have hmul : travelingWaveAmp * (1 - travelingWaveAmp) = 1 := by linear_combination -hsq
  rw [inv_eq_of_mul_eq_one_right hmul]; ring

/-- Non-constant oscillatory traveling-wave witness on the overset grid: at $c = 1$,
$\Delta t = 1 / \sqrt{2} < 1$, $h = 1$, and $\alpha_2 = 0$, the mode
$U_L(n, j) = a^n i^j$, $U_R(n, j) = a^n i^{j - 1}$ with $a = \mathrm{travelingWaveAmp}$ satisfies
all CFL, positivity, PDE, boundedness, and overlap hypotheses while varying non-trivially in both
space and time. -/
theorem satisfiesOversetSPIE2_travelingWave_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / Real.sqrt 2 ∧ (0 : ℝ) < 1 ∧
      1 * (1 / Real.sqrt 2) / 1 < 1 ∧ (0 : ℝ) ≤ 0 ∧
      SatisfiesOversetSPIE2 1 (1 / Real.sqrt 2) 1 0
        (fun n j ↦ travelingWaveAmp ^ n * Complex.I ^ j)
        (fun n j ↦ travelingWaveAmp ^ n * Complex.I ^ (j - 1)) ∧
      travelingWaveAmp ^ (0 : ℤ) * Complex.I ^ (0 : ℤ) ≠
        travelingWaveAmp ^ (0 : ℤ) * Complex.I ^ (-1 : ℤ) ∧
      travelingWaveAmp ^ (0 : ℤ) * Complex.I ^ (0 : ℤ) ≠
        travelingWaveAmp ^ (1 : ℤ) * Complex.I ^ (0 : ℤ) := by
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdt_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hdt_lt1 : 1 * (1 / Real.sqrt 2) / 1 < 1 := by
    simpa using (div_lt_one (by positivity)).mpr hsqrt2_gt1
  have hdt_sq : (((1 / Real.sqrt 2) ^ 2 : ℝ) : ℂ)⁻¹ = 2 := by
    have hs2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hs2]; norm_num
  have hI_laurent : Complex.I - 2 + Complex.I⁻¹ = -2 := by rw [Complex.inv_I]; ring
  refine ⟨by norm_num, hdt_pos, by norm_num, hdt_lt1, le_rfl, ?_, ?_, ?_⟩
  · rw [satisfiesOversetSPIE2_iff]
    refine ⟨fun n j _ ↦ ?_, fun n j _ ↦ ?_,
      fun n ↦ ⟨1, fun j _ ↦ by simp⟩, fun n ↦ ⟨1, fun j _ ↦ by simp⟩,
      fun n ↦ by simp, fun n ↦ by simp⟩
    · rw [centralSecondDiff_zpow_mul _ travelingWaveAmp_ne_zero, hdt_sq, travelingWaveAmp_laurent,
        evenCenteredDiff_one_zpow _ Complex.I_ne_zero, hI_laurent]
      push_cast; ring
    · have hinner : (fun k : ℤ ↦ ((0 : ℝ) : ℂ) * (travelingWaveAmp ^ (n + 1) * Complex.I ^ (k - 1))
          + ((1 - 2 * (0 : ℝ) : ℝ) : ℂ) * (travelingWaveAmp ^ n * Complex.I ^ (k - 1)) +
          ((0 : ℝ) : ℂ) * (travelingWaveAmp ^ (n - 1) * Complex.I ^ (k - 1))) =
          fun k ↦ (travelingWaveAmp ^ n * Complex.I⁻¹) * Complex.I ^ k := by
        ext k
        rw [sub_eq_add_neg (k : ℤ) 1, zpow_add₀ Complex.I_ne_zero, zpow_neg_one]
        push_cast; ring
      rw [centralSecondDiff_zpow_mul _ travelingWaveAmp_ne_zero, hdt_sq, travelingWaveAmp_laurent,
        hinner, evenCenteredDiff_one_zpow _ Complex.I_ne_zero, hI_laurent,
        sub_eq_add_neg (j : ℤ) 1, zpow_add₀ Complex.I_ne_zero, zpow_neg_one]
      push_cast; ring
  · simp only [zpow_zero, one_mul, zpow_neg, zpow_one, Complex.inv_I]
    intro h1
    have him := congr_arg Complex.im h1
    simp at him
  · simp only [zpow_zero, zpow_one, mul_one]
    intro h1
    have hre : (1 : ℂ).re = travelingWaveAmp.re := congr_arg Complex.re h1
    simp [travelingWaveAmp_def] at hre

/-- Unit-modulus temporal amplification factor $a = \frac{3}{4} + i \frac{\sqrt{7}}{4}$
($|a| = 1$, $a - 2 + a^{-1} = -1 / 2$) for strictly implicit ($\alpha_2 = 1$) overset scattering. -/
noncomputable def scatteringWaveAmp : ℂ :=
  3 / 4 + ((Real.sqrt 7 / 4 : ℝ) : ℂ) * Complex.I
theorem scatteringWaveAmp_def :
    scatteringWaveAmp = 3 / 4 + ((Real.sqrt 7 / 4 : ℝ) : ℂ) * Complex.I := by rfl

/-- `scatteringWaveAmp` lies on the complex unit circle. -/
@[simp] theorem norm_scatteringWaveAmp : ‖scatteringWaveAmp‖ = 1 := by
  have hsq : ‖scatteringWaveAmp‖ ^ 2 = 1 := by
    rw [scatteringWaveAmp_def, Complex.sq_norm, Complex.normSq_apply]
    have hre : (3 / 4 + ((Real.sqrt 7 / 4 : ℝ) : ℂ) * Complex.I).re = 3 / 4 := by simp
    have him : (3 / 4 + ((Real.sqrt 7 / 4 : ℝ) : ℂ) * Complex.I).im = Real.sqrt 7 / 4 := by simp
    rw [hre, him]
    have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg scatteringWaveAmp]

private lemma scatteringWaveAmp_ne_zero : scatteringWaveAmp ≠ 0 := by
  intro h0; have h1 := norm_scatteringWaveAmp; rw [h0, norm_zero] at h1; norm_num at h1

private lemma scatteringWaveAmp_laurent :
    scatteringWaveAmp - 2 + scatteringWaveAmp⁻¹ = -(1 / 2 : ℂ) := by
  have hsq : scatteringWaveAmp ^ 2 - (3 / 2 : ℂ) * scatteringWaveAmp + 1 = 0 := by
    rw [scatteringWaveAmp_def]
    have hs7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    calc (3 / 4 + ((Real.sqrt 7 / 4 : ℝ) : ℂ) * Complex.I) ^ 2 -
          (3 / 2 : ℂ) * (3 / 4 + ((Real.sqrt 7 / 4 : ℝ) : ℂ) * Complex.I) + 1
        = (1 / 16 : ℂ) * (((Real.sqrt 7 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 + 7) := by push_cast; ring
      _ = 0 := by rw [hs7, Complex.I_sq]; ring
  have hmul : scatteringWaveAmp * (3 / 2 - scatteringWaveAmp) = 1 := by linear_combination -hsq
  rw [inv_eq_of_mul_eq_one_right hmul]; ring

/-- Strictly implicit ($\alpha_2 = 1 > 0$) reflected-and-transmitted oscillatory scattering wave
witness at $(c, \Delta t, h, \alpha_2) = (1, 1 / 2, 1, 1)$ ($\lambda = 1 / 2 < 1$):
$U_L(n, j) = a^n ((-1 + i) i^j + (-1 - i) (-i)^j)$ and $U_R(n, j) = 2 a^n (-1)^j$ with
$a = \mathrm{scatteringWaveAmp}$ satisfy `SatisfiesOversetSPIE2` and vary non-trivially in both
space and time. -/
theorem satisfiesOversetSPIE2_scatteringWave_witness :
    SatisfiesOversetSPIE2 1 (1 / 2) 1 1
      (fun n j ↦ scatteringWaveAmp ^ n *
        ((-1 + Complex.I) * Complex.I ^ j + (-1 - Complex.I) * (-Complex.I) ^ j))
      (fun n j ↦ scatteringWaveAmp ^ n * (2 * (-1 : ℂ) ^ j)) ∧
      ((-1 + Complex.I) * Complex.I ^ (0 : ℤ) + (-1 - Complex.I) * (-Complex.I) ^ (0 : ℤ)) ≠
        ((-1 + Complex.I) * Complex.I ^ (-1 : ℤ) + (-1 - Complex.I) * (-Complex.I) ^ (-1 : ℤ)) := by
  have hnegI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hI_laurent : Complex.I - 2 + Complex.I⁻¹ = -2 := by rw [Complex.inv_I]; ring
  have hnegI_laurent : (-Complex.I) - 2 + (-Complex.I)⁻¹ = -2 := by
    rw [inv_neg, Complex.inv_I]; ring
  have hneg1_laurent : (-1 : ℂ) - 2 + (-1 : ℂ)⁻¹ = -4 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [satisfiesOversetSPIE2_iff]
    refine ⟨fun n j _ ↦ ?_, fun n j _ ↦ ?_,
      fun n ↦ ⟨‖-1 + Complex.I‖ + ‖-1 - Complex.I‖, fun j _ ↦ ?_⟩,
      fun n ↦ ⟨2, fun j _ ↦ ?_⟩,
      fun n ↦ ?_, fun n ↦ ?_⟩
    · have hlin : (fun k : ℤ ↦ scatteringWaveAmp ^ n *
          ((-1 + Complex.I) * Complex.I ^ k + (-1 - Complex.I) * (-Complex.I) ^ k)) =
          fun k ↦ (scatteringWaveAmp ^ n * (-1 + Complex.I)) * Complex.I ^ k +
            (scatteringWaveAmp ^ n * (-1 - Complex.I)) * (-Complex.I) ^ k := by ext k; ring
      rw [centralSecondDiff_zpow_mul _ scatteringWaveAmp_ne_zero, scatteringWaveAmp_laurent,
        hlin, NumericalAnalysis.evenCenteredDiff_add,
        evenCenteredDiff_one_zpow _ Complex.I_ne_zero,
        evenCenteredDiff_one_zpow _ hnegI_ne, hI_laurent, hnegI_laurent]
      push_cast; ring
    · have ha_add : scatteringWaveAmp ^ (n + 1) = scatteringWaveAmp ^ n * scatteringWaveAmp := by
        rw [zpow_add₀ scatteringWaveAmp_ne_zero, zpow_one]
      have ha_sub : scatteringWaveAmp ^ (n - 1) = scatteringWaveAmp ^ n * scatteringWaveAmp⁻¹ := by
        rw [sub_eq_add_neg, zpow_add₀ scatteringWaveAmp_ne_zero, zpow_neg_one]
      have hw : scatteringWaveAmp - 1 + scatteringWaveAmp⁻¹ = (1 / 2 : ℂ) := by
        linear_combination scatteringWaveAmp_laurent
      have hinner : (fun k : ℤ ↦ ((1 : ℝ) : ℂ) * (scatteringWaveAmp ^ (n + 1) * (2 * (-1 : ℂ) ^ k))
          + ((1 - 2 * (1 : ℝ) : ℝ) : ℂ) * (scatteringWaveAmp ^ n * (2 * (-1 : ℂ) ^ k)) +
          ((1 : ℝ) : ℂ) * (scatteringWaveAmp ^ (n - 1) * (2 * (-1 : ℂ) ^ k))) =
          fun k ↦ scatteringWaveAmp ^ n * (-1 : ℂ) ^ k := by
        ext k; rw [ha_add, ha_sub]; push_cast
        linear_combination 2 * scatteringWaveAmp ^ n * (-1 : ℂ) ^ k * hw
      rw [centralSecondDiff_zpow_mul _ scatteringWaveAmp_ne_zero, scatteringWaveAmp_laurent,
        hinner, evenCenteredDiff_one_zpow _ (by norm_num : (-1 : ℂ) ≠ 0), hneg1_laurent]
      push_cast; ring
    · rw [norm_mul, norm_zpow, norm_scatteringWaveAmp, one_zpow, one_mul]
      refine le_trans (norm_add_le _ _) ?_
      simp
    · simp
    · simp only [zpow_zero, zpow_one, mul_one]; ring
    · simp only [zpow_zero, zpow_neg, zpow_one, inv_neg, Complex.inv_I, neg_neg]
      rw [show (-1 + Complex.I) * -Complex.I + (-1 - Complex.I) * Complex.I =
        -2 * Complex.I ^ 2 by ring, Complex.I_sq]
      ring
  · simp only [zpow_zero, mul_one, zpow_neg, zpow_one, inv_neg, Complex.inv_I, neg_neg]
    rw [show (-1 + Complex.I) * -Complex.I + (-1 - Complex.I) * Complex.I =
      -2 * Complex.I ^ 2 by ring, Complex.I_sq]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2404_14592
