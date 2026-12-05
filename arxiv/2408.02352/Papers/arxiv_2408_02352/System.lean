module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Energy-Preserving Coupled Pendula on Simple Graphs

Formalization of the Hamiltonian network of diffusively coupled pendula, its symmetries, energy
conservation, and bounded motion at low energy from Section 2 (`sections/system.tex`) of
Bonetto, Jardón-Kojakhmetov, and Kuehn, *Networks of Pendula with Diffusive Interactions*
(`arXiv:2408.02352v1`).

## Main declarations

- `Papers.arxiv_2408_02352.DiffusiveInteraction`: everywhere-analytic, separately even, nonnegative
  diffusive interaction potential $G(x, y) \ge 0$ with partial derivatives `partialX`, `partialY`,
  `partialXX`, `partialXY`, `partialYX`, `partialYY`, and Taylor coefficients `c10`, `c01`, `c20`,
  `c02`, `c11`.
- `Papers.arxiv_2408_02352.doubleWellInteraction`,
  `Papers.arxiv_2408_02352.doubleWellMomentumInteraction`,
  `Papers.arxiv_2408_02352.harmonicInteraction`: concrete intended-domain interaction potentials.
- `Papers.arxiv_2408_02352.critKappa`, `Papers.arxiv_2408_02352.critKappa_def`,
  `Papers.arxiv_2408_02352.critKappa_pos`,
  `Papers.arxiv_2408_02352.one_add_two_mul_critKappa`: canonical critical coupling constant
  $\kappa^{\mathrm{crit}}(c, \lambda) = -1 / (2 c \lambda)$.
- `Papers.arxiv_2408_02352.kineticEnergy`, `Papers.arxiv_2408_02352.potentialEnergy`,
  `Papers.arxiv_2408_02352.interactionEnergy`, `Papers.arxiv_2408_02352.hamiltonian`,
  `Papers.arxiv_2408_02352.vectorFieldQ`, `Papers.arxiv_2408_02352.vectorFieldP`,
  `Papers.arxiv_2408_02352.vectorField`, `Papers.arxiv_2408_02352.IsOrbit`: the Hamiltonian
  system, its equations of motion, `_def`/`@[simp]` APIs, and energy conservation
  (`IsOrbit.hamiltonian_eq`).
- `Papers.arxiv_2408_02352.symmAction`, `Papers.arxiv_2408_02352.hamiltonian_symmAction`,
  `Papers.arxiv_2408_02352.vectorField_symmAction`: $\mathbb{Z}_2 \times \mathrm{Aut}(\mathcal{G})$
  invariance of the Hamiltonian and equivariance of the induced vector field.
- `Papers.arxiv_2408_02352.momenta_bounded_of_hamiltonian_le`,
  `Papers.arxiv_2408_02352.sum_cos_ge_of_hamiltonian_le`,
  `Papers.arxiv_2408_02352.eq_facet_point_and_equilibrium_of_odd_pi`,
  `Papers.arxiv_2408_02352.locallyLipschitz_vectorField`,
  `Papers.arxiv_2408_02352.bounded_motion_of_hamiltonian_le`: low-energy boundedness of orbits for
  $H \le 2 - N$.

## Source correspondence

From `sections/system.tex`:
- `\label{eq:analytical_expansion}`: `Papers.arxiv_2408_02352.DiffusiveInteraction`, Taylor
  coefficients `c10`, `c01`, `c20`, `c02`, `c11`, and concrete potentials
  `doubleWellInteraction`, `doubleWellMomentumInteraction`, `harmonicInteraction`.
- `\label{eq:H__N_pendula}`: `Papers.arxiv_2408_02352.hamiltonian`,
  `Papers.arxiv_2408_02352.interactionEnergy`,
  `Papers.arxiv_2408_02352.interactionEnergy_eq_sum_edgeFinset`.
- `\label{eq:equations_motion}`: `Papers.arxiv_2408_02352.vectorField`,
  `Papers.arxiv_2408_02352.vectorFieldQ`, `Papers.arxiv_2408_02352.vectorFieldP`,
  `Papers.arxiv_2408_02352.vectorField_eq_hamiltonian_partials`,
  `Papers.arxiv_2408_02352.IsOrbit.hamiltonian_eq`.
- `\label{lm:symmetry}`: `Papers.arxiv_2408_02352.symmAction`,
  `Papers.arxiv_2408_02352.hamiltonian_symmAction`,
  `Papers.arxiv_2408_02352.vectorField_symmAction`.
- `\label{prop:bounded_motion}`: `Papers.arxiv_2408_02352.momenta_bounded_of_hamiltonian_le`,
  `Papers.arxiv_2408_02352.sum_cos_ge_of_hamiltonian_le`,
  `Papers.arxiv_2408_02352.eq_facet_point_and_equilibrium_of_odd_pi`,
  `Papers.arxiv_2408_02352.bounded_motion_of_hamiltonian_le`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02352

open scoped Topology

/-! ### Even analytic diffusive interaction potentials -/

/-- An everywhere-analytic, separately even, nonnegative diffusive interaction function
$G : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, representing convergent even power series
$G(x, y) = \sum_{l, m \ge 0} c_{lm} x^{2l} y^{2m} \ge 0$. -/
@[ext]
structure DiffusiveInteraction where
  /-- The underlying real-valued interaction function $G(x, y)$. -/
  toFun : ℝ × ℝ → ℝ
  /-- Global real analyticity of $G$ on $\mathbb{R} \times \mathbb{R}$. -/
  analytic : AnalyticOnNhd ℝ toFun Set.univ
  /-- Evenness in the position-difference variable: $G(-x, y) = G(x, y)$. -/
  even_fst : ∀ x y, toFun (-x, y) = toFun (x, y)
  /-- Evenness in the momentum-difference variable: $G(x, -y) = G(x, y)$. -/
  even_snd : ∀ x y, toFun (x, -y) = toFun (x, y)
  /-- Nonnegativity of the interaction potential: $G(x, y) \ge 0$. -/
  nonneg : ∀ x y, 0 ≤ toFun (x, y)

namespace DiffusiveInteraction

/-- First partial derivative $G_{10}(x, y) = \partial_x G(x, y)$. -/
noncomputable def partialX (G : DiffusiveInteraction) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ G.toFun (u, y)) x

/-- First partial derivative $G_{01}(x, y) = \partial_y G(x, y)$. -/
noncomputable def partialY (G : DiffusiveInteraction) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ G.toFun (x, v)) y

/-- Second partial derivative $G_{20}(x, y) = \partial_x^2 G(x, y)$. -/
noncomputable def partialXX (G : DiffusiveInteraction) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ G.partialX u y) x

/-- Mixed second partial derivative $G_{11}(x, y) = \partial_y \partial_x G(x, y)$. -/
noncomputable def partialXY (G : DiffusiveInteraction) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ G.partialX x v) y

/-- Mixed second partial derivative $\partial_x \partial_y G(x, y)$. -/
noncomputable def partialYX (G : DiffusiveInteraction) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ G.partialY u y) x

/-- Second partial derivative $G_{02}(x, y) = \partial_y^2 G(x, y)$. -/
noncomputable def partialYY (G : DiffusiveInteraction) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ G.partialY x v) y

/-- Quadratic Taylor coefficient $c_{10} = \frac{1}{2} G_{20}(0, 0)$ of $x^2$. -/
noncomputable def c10 (G : DiffusiveInteraction) : ℝ := G.partialXX 0 0 / 2

/-- Quadratic Taylor coefficient $c_{01} = \frac{1}{2} G_{02}(0, 0)$ of $y^2$. -/
noncomputable def c01 (G : DiffusiveInteraction) : ℝ := G.partialYY 0 0 / 2

/-- Quartic Taylor coefficient $c_{20} = \frac{1}{24} \partial_x^4 G(0, 0)$ of $x^4$. -/
noncomputable def c20 (G : DiffusiveInteraction) : ℝ :=
  iteratedDeriv 4 (fun u ↦ G.toFun (u, 0)) 0 / 24

/-- Quartic Taylor coefficient $c_{02} = \frac{1}{24} \partial_y^4 G(0, 0)$ of $y^4$. -/
noncomputable def c02 (G : DiffusiveInteraction) : ℝ :=
  iteratedDeriv 4 (fun v ↦ G.toFun (0, v)) 0 / 24

/-- Mixed quartic Taylor coefficient $c_{11} = \frac{1}{4} \partial_x^2 \partial_y^2 G(0, 0)$. -/
noncomputable def c11 (G : DiffusiveInteraction) : ℝ :=
  deriv (deriv (fun u ↦ G.partialYY u 0)) 0 / 4

lemma partialX_def (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialX x y = deriv (fun u ↦ G.toFun (u, y)) x := rfl

lemma partialY_def (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialY x y = deriv (fun v ↦ G.toFun (x, v)) y := rfl

lemma partialXX_def (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialXX x y = deriv (fun u ↦ G.partialX u y) x := rfl

lemma partialXY_def (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialXY x y = deriv (fun v ↦ G.partialX x v) y := rfl

lemma partialYX_def (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialYX x y = deriv (fun u ↦ G.partialY u y) x := rfl

lemma partialYY_def (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialYY x y = deriv (fun v ↦ G.partialY x v) y := rfl

lemma c10_def (G : DiffusiveInteraction) : G.c10 = G.partialXX 0 0 / 2 := rfl
lemma c01_def (G : DiffusiveInteraction) : G.c01 = G.partialYY 0 0 / 2 := rfl

lemma c20_def (G : DiffusiveInteraction) :
    G.c20 = iteratedDeriv 4 (fun u ↦ G.toFun (u, 0)) 0 / 24 := rfl

lemma c02_def (G : DiffusiveInteraction) :
    G.c02 = iteratedDeriv 4 (fun v ↦ G.toFun (0, v)) 0 / 24 := rfl

lemma c11_def (G : DiffusiveInteraction) :
    G.c11 = deriv (deriv (fun u ↦ G.partialYY u 0)) 0 / 4 := rfl

/-- Every diffusive interaction potential is $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff (G : DiffusiveInteraction) : ContDiff ℝ ⊤ G.toFun := G.analytic.contDiff

/-- Simultaneous sign reflection leaves $G$ invariant: $G(-x, -y) = G(x, y)$. -/
@[simp]
theorem even_neg (G : DiffusiveInteraction) (x y : ℝ) :
    G.toFun (-x, -y) = G.toFun (x, y) := by
  rw [G.even_fst, G.even_snd]

/-- The partial derivative in the first argument is the Fréchet derivative along `(1, 0)`. -/
theorem partialX_eq_fderiv (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialX x y = fderiv ℝ G.toFun (x, y) (1, 0) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
    HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y)
  exact (((G.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
    h1).deriv

/-- The partial derivative in the second argument is the Fréchet derivative along `(0, 1)`. -/
theorem partialY_eq_fderiv (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialY x y = fderiv ℝ G.toFun (x, y) (0, 1) := by
  have h2 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
    HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y)
  exact (((G.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y
    h2).deriv

/-- The map $u \mapsto G(u, y)$ has derivative $G_{10}(x, y)$ at $x$. -/
theorem hasDerivAt_fst (G : DiffusiveInteraction) (x y : ℝ) :
    HasDerivAt (fun u ↦ G.toFun (u, y)) (G.partialX x y) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
    HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y)
  rw [G.partialX_eq_fderiv]
  exact ((G.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x h1

/-- The map $v \mapsto G(x, v)$ has derivative $G_{01}(x, y)$ at $y$. -/
theorem hasDerivAt_snd (G : DiffusiveInteraction) (x y : ℝ) :
    HasDerivAt (fun v ↦ G.toFun (x, v)) (G.partialY x y) y := by
  have h2 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
    HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y)
  rw [G.partialY_eq_fderiv]
  exact ((G.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt y h2

/-- The total Fréchet derivative of $G$ at $(x, y)$ acts as
$(dx, dy) \mapsto G_{10}(x, y)\,dx + G_{01}(x, y)\,dy$. -/
theorem hasFDerivAt_toFun (G : DiffusiveInteraction) (x y : ℝ) :
    HasFDerivAt G.toFun
      (G.partialX x y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        G.partialY x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  convert (G.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have huv : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
  conv_rhs => rw [huv]
  rw [map_add, map_smul, map_smul, ← G.partialX_eq_fderiv, ← G.partialY_eq_fderiv]
  simp [smul_eq_mul, mul_comm]

/-- $G_{10}$ is smooth on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_partialX (G : DiffusiveInteraction) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ G.partialX z.1 z.2) := by
  have h : (fun z : ℝ × ℝ ↦ G.partialX z.1 z.2) = fun z ↦ fderiv ℝ G.toFun z (1, 0) := by
    ext ⟨x, y⟩; exact G.partialX_eq_fderiv x y
  rw [h]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp (G.contDiff.fderiv_right (by simp))

/-- $G_{01}$ is smooth on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_partialY (G : DiffusiveInteraction) :
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ ↦ G.partialY z.1 z.2) := by
  have h : (fun z : ℝ × ℝ ↦ G.partialY z.1 z.2) = fun z ↦ fderiv ℝ G.toFun z (0, 1) := by
    ext ⟨x, y⟩; exact G.partialY_eq_fderiv x y
  rw [h]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (G.contDiff.fderiv_right (by simp))

/-- $G_{10}$ is odd in its first argument: $G_{10}(-x, y) = -G_{10}(x, y)$. -/
@[simp]
theorem partialX_neg_fst (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialX (-x) y = -G.partialX x y := by
  have hcomp : HasDerivAt (fun u ↦ G.toFun (-u, y)) (G.partialX (-x) y * (-1)) x :=
    (G.hasDerivAt_fst (-x) y).comp x (hasDerivAt_neg x)
  have heq : (fun u ↦ G.toFun (-u, y)) = (fun u ↦ G.toFun (u, y)) := by
    ext u; exact G.even_fst u y
  rw [heq] at hcomp
  linarith [hcomp.unique (G.hasDerivAt_fst x y)]

/-- $G_{10}$ is even in its second argument: $G_{10}(x, -y) = G_{10}(x, y)$. -/
@[simp]
theorem partialX_neg_snd (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialX x (-y) = G.partialX x y := by
  simp only [partialX]; congr 1; ext u; exact G.even_snd u y

/-- $G_{10}$ is odd under simultaneous negation: $G_{10}(-x, -y) = -G_{10}(x, y)$. -/
theorem partialX_neg (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialX (-x) (-y) = -G.partialX x y := by
  rw [G.partialX_neg_fst, G.partialX_neg_snd]

/-- $G_{01}$ is even in its first argument: $G_{01}(-x, y) = G_{01}(x, y)$. -/
@[simp]
theorem partialY_neg_fst (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialY (-x) y = G.partialY x y := by
  simp only [partialY]; congr 1; ext v; exact G.even_fst x v

/-- $G_{01}$ is odd in its second argument: $G_{01}(x, -y) = -G_{01}(x, y)$. -/
@[simp]
theorem partialY_neg_snd (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialY x (-y) = -G.partialY x y := by
  have hcomp : HasDerivAt (fun v ↦ G.toFun (x, -v)) (G.partialY x (-y) * (-1)) y :=
    (G.hasDerivAt_snd x (-y)).comp y (hasDerivAt_neg y)
  have heq : (fun v ↦ G.toFun (x, -v)) = (fun v ↦ G.toFun (x, v)) := by
    ext v; exact G.even_snd x v
  rw [heq] at hcomp
  linarith [hcomp.unique (G.hasDerivAt_snd x y)]

/-- $G_{01}$ is odd under simultaneous negation: $G_{01}(-x, -y) = -G_{01}(x, y)$. -/
theorem partialY_neg (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialY (-x) (-y) = -G.partialY x y := by
  rw [G.partialY_neg_fst, G.partialY_neg_snd]

/-- $G_{10}(0, y) = 0$ for all $y \in \mathbb{R}$. -/
@[simp]
theorem partialX_zero_fst (G : DiffusiveInteraction) (y : ℝ) : G.partialX 0 y = 0 := by
  have h := G.partialX_neg_fst 0 y; simp only [neg_zero] at h; linarith

/-- $G_{01}(x, 0) = 0$ for all $x \in \mathbb{R}$. -/
@[simp]
theorem partialY_zero_snd (G : DiffusiveInteraction) (x : ℝ) : G.partialY x 0 = 0 := by
  have h := G.partialY_neg_snd x 0; simp only [neg_zero] at h; linarith

private theorem hasDerivAt_partialX_fst (G : DiffusiveInteraction) (x y : ℝ) :
    HasDerivAt (fun u ↦ G.partialX u y) (G.partialXX x y) x :=
  (((G.contDiff_partialX.differentiable (by simp)).comp
    (differentiable_id.prodMk (differentiable_const y))).differentiableAt).hasDerivAt

private theorem hasDerivAt_partialX_snd (G : DiffusiveInteraction) (x y : ℝ) :
    HasDerivAt (fun v ↦ G.partialX x v) (G.partialXY x y) y :=
  (((G.contDiff_partialX.differentiable (by simp)).comp
    ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt

private theorem hasDerivAt_partialY_snd (G : DiffusiveInteraction) (x y : ℝ) :
    HasDerivAt (fun v ↦ G.partialY x v) (G.partialYY x y) y :=
  (((G.contDiff_partialY.differentiable (by simp)).comp
    ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt

/-- $G_{11}(0, 0) = 0$. -/
@[simp]
theorem partialXY_zero_zero (G : DiffusiveInteraction) : G.partialXY 0 0 = 0 := by
  simp only [partialXY, partialX_zero_fst, deriv_const]

/-- $\partial_x \partial_y G(0, 0) = 0$. -/
@[simp]
theorem partialYX_zero_zero (G : DiffusiveInteraction) : G.partialYX 0 0 = 0 := by
  simp only [partialYX, partialY_zero_snd, deriv_const]

/-- $G_{20}(0, 0) = 2 c_{10}$. -/
theorem partialXX_zero_zero (G : DiffusiveInteraction) : G.partialXX 0 0 = 2 * G.c10 := by
  rw [c10_def]; ring

/-- $G_{02}(0, 0) = 2 c_{01}$. -/
theorem partialYY_zero_zero (G : DiffusiveInteraction) : G.partialYY 0 0 = 2 * G.c01 := by
  rw [c01_def]; ring

/-- $G_{20}$ is even under simultaneous negation: $G_{20}(-x, -y) = G_{20}(x, y)$. -/
@[simp]
theorem partialXX_neg (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialXX (-x) (-y) = G.partialXX x y := by
  have hcomp : HasDerivAt (fun u ↦ G.partialX (-u) (-y)) (G.partialXX (-x) (-y) * (-1)) x :=
    (G.hasDerivAt_partialX_fst (-x) (-y)).comp x (hasDerivAt_neg x)
  have heq : (fun u ↦ G.partialX (-u) (-y)) = (fun u ↦ -G.partialX u y) := by
    ext u; exact G.partialX_neg u y
  rw [heq] at hcomp
  linarith [hcomp.unique (G.hasDerivAt_partialX_fst x y).neg]

/-- $G_{02}$ is even under simultaneous negation: $G_{02}(-x, -y) = G_{02}(x, y)$. -/
@[simp]
theorem partialYY_neg (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialYY (-x) (-y) = G.partialYY x y := by
  have hcomp : HasDerivAt (fun v ↦ G.partialY (-x) (-v)) (G.partialYY (-x) (-y) * (-1)) y :=
    (G.hasDerivAt_partialY_snd (-x) (-y)).comp y (hasDerivAt_neg y)
  have heq : (fun v ↦ G.partialY (-x) (-v)) = (fun v ↦ -G.partialY x v) := by
    ext v; exact G.partialY_neg x v
  rw [heq] at hcomp
  linarith [hcomp.unique (G.hasDerivAt_partialY_snd x y).neg]

/-- $G_{11}$ is even under simultaneous negation: $G_{11}(-x, -y) = G_{11}(x, y)$. -/
@[simp]
theorem partialXY_neg (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialXY (-x) (-y) = G.partialXY x y := by
  have hcomp : HasDerivAt (fun v ↦ G.partialX (-x) (-v)) (G.partialXY (-x) (-y) * (-1)) y :=
    (G.hasDerivAt_partialX_snd (-x) (-y)).comp y (hasDerivAt_neg y)
  have heq : (fun v ↦ G.partialX (-x) (-v)) = (fun v ↦ -G.partialX x v) := by
    ext v; exact G.partialX_neg x v
  rw [heq] at hcomp
  linarith [hcomp.unique (G.hasDerivAt_partialX_snd x y).neg]

/-- Schwarz symmetry of mixed second partial derivatives: $G_{11} = \partial_x \partial_y G$. -/
theorem partialXY_eq_partialYX (G : DiffusiveInteraction) (x y : ℝ) :
    G.partialXY x y = G.partialYX x y := by
  have hsymm : fderiv ℝ (fderiv ℝ G.toFun) (x, y) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ G.toFun) (x, y) (1, 0) (0, 1) :=
    (G.contDiff.contDiffAt (x := (x, y)).isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
  have hfd : HasFDerivAt (fderiv ℝ G.toFun) (fderiv ℝ (fderiv ℝ G.toFun) (x, y)) (x, y) :=
    ((G.contDiff.fderiv_right (m := 1) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have hXY : G.partialXY x y = fderiv ℝ (fderiv ℝ G.toFun) (x, y) (0, 1) (1, 0) := by
    have h1 := hfd.comp_hasDerivAt y
      (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y))
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt y h1
    have heq : (fun v ↦ G.partialX x v) = (fun v ↦ fderiv ℝ G.toFun (x, v) (1, 0)) := by
      ext v; exact G.partialX_eq_fderiv x v
    rw [partialXY, heq]; exact h2.deriv
  have hYX : G.partialYX x y = fderiv ℝ (fderiv ℝ G.toFun) (x, y) (1, 0) (0, 1) := by
    have h1 := hfd.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y))
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt x h1
    have heq : (fun u ↦ G.partialY u y) = (fun u ↦ fderiv ℝ G.toFun (u, y) (0, 1)) := by
      ext u; exact G.partialY_eq_fderiv u y
    rw [partialYX, heq]; exact h2.deriv
  rw [hXY, hYX, hsymm]

/-- Any zero of the nonnegative interaction $G$ is a critical point in the first variable. -/
theorem partialX_eq_zero_of_toFun_eq_zero (G : DiffusiveInteraction) {x y : ℝ}
    (h : G.toFun (x, y) = 0) : G.partialX x y = 0 := by
  have hmin : IsLocalMin (fun u ↦ G.toFun (u, y)) x :=
    Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [h]; exact G.nonneg u y
  exact hmin.deriv_eq_zero

/-- Any zero of the nonnegative interaction $G$ is a critical point in the second variable. -/
theorem partialY_eq_zero_of_toFun_eq_zero (G : DiffusiveInteraction) {x y : ℝ}
    (h : G.toFun (x, y) = 0) : G.partialY x y = 0 := by
  have hmin : IsLocalMin (fun v ↦ G.toFun (x, v)) y :=
    Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [h]; exact G.nonneg x v
  exact hmin.deriv_eq_zero

end DiffusiveInteraction

/-! ### Critical coupling constant $\kappa^{\mathrm{crit}}$ -/

section CriticalCoupling

/-- Critical coupling $\kappa^{\mathrm{crit}}(c, \lambda) = -\frac{1}{2 c \lambda}$ associated to a
quadratic interaction coefficient $c \in \{c_{10}, c_{01}\}$ and a nonzero Laplacian eigenvalue
$\lambda$. -/
noncomputable def critKappa (c lam : ℝ) : ℝ := -1 / (2 * c * lam)

/-- Definitional unfolding of `Papers.arxiv_2408_02352.critKappa`. -/
lemma critKappa_def (c lam : ℝ) : critKappa c lam = -1 / (2 * c * lam) := rfl

/-- When $c < 0$ and $\lambda > 0$, the critical coupling $\kappa^{\mathrm{crit}}(c, \lambda)$ is
strictly positive. -/
theorem critKappa_pos {c lam : ℝ} (hc : c < 0) (hlam : 0 < lam) : 0 < critKappa c lam := by
  rw [critKappa_def]
  exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by linarith) hlam)

/-- Defining cancellation identity $1 + 2 \kappa^{\mathrm{crit}}(c, \lambda) c \lambda = 0$ for
nonzero $c$ and $\lambda$. -/
theorem one_add_two_mul_critKappa {c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0) :
    1 + 2 * critKappa c lam * c * lam = 0 := by
  rw [critKappa_def]; field_simp; ring

end CriticalCoupling

/-! ### Concrete intended-domain interaction potentials -/

private lemma hasDerivAt_doubleWellPoly (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c - u ^ 2 + u ^ 4) (-2 * x + 4 * x ^ 3) x := by
  have h := ((hasDerivAt_const x c).sub (hasDerivAt_pow 2 x)).add (hasDerivAt_pow 4 x)
  convert h using 1; ring

private lemma hasDerivAt_doubleWellDeriv (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -2 * u + 4 * u ^ 3) (-2 + 12 * x ^ 2) x := by
  have h := ((hasDerivAt_id' x).const_mul (-2 : ℝ)).add ((hasDerivAt_pow 3 x).const_mul (4 : ℝ))
  have hf : (fun u : ℝ ↦ -2 * u + 4 * u ^ 3) =
      (fun u : ℝ ↦ -2 * u) + (fun u : ℝ ↦ 4 * u ^ 3) := rfl
  rw [hf]
  convert h using 1; ring

private lemma iteratedDeriv_four_doubleWellPoly (c : ℝ) :
    iteratedDeriv 4 (fun u : ℝ ↦ c - u ^ 2 + u ^ 4) 0 = 24 := by
  have h1 : deriv (fun u : ℝ ↦ c - u ^ 2 + u ^ 4) = fun u ↦ -2 * u + 4 * u ^ 3 := by
    ext u; exact (hasDerivAt_doubleWellPoly c u).deriv
  have h2 : deriv (fun u : ℝ ↦ -2 * u + 4 * u ^ 3) = fun u ↦ -2 + 12 * u ^ 2 := by
    ext u; exact (hasDerivAt_doubleWellDeriv u).deriv
  have h3 : deriv (fun u : ℝ ↦ (-2 : ℝ) + 12 * u ^ 2) = fun u ↦ 24 * u := by
    ext u
    have hd : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) + 12 * t ^ 2) (24 * u) u := by
      have h := (hasDerivAt_const u (-2 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul (12 : ℝ))
      have hf : (fun t : ℝ ↦ (-2 : ℝ) + 12 * t ^ 2) =
          (fun _ : ℝ ↦ (-2 : ℝ)) + (fun t : ℝ ↦ 12 * t ^ 2) := rfl
      rw [hf]
      convert h using 1; ring
    exact hd.deriv
  have h4 : deriv (fun u : ℝ ↦ (24 : ℝ) * u) 0 = 24 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_mul (24 : ℝ)
    convert h.deriv using 1; ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    h1, h2, h3, h4]

/-- The double-well position potential $G(x, y) = \frac{1}{4} - x^2 + x^4 = (x^2 - \frac{1}{2})^2$
used in the paper's bifurcation and simulation examples. -/
noncomputable def doubleWellInteraction : DiffusiveInteraction where
  toFun z := (1 / 4 : ℝ) - z.1 ^ 2 + z.1 ^ 4
  analytic := by
    have hfst : AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ z.1) Set.univ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ
    exact ((analyticOnNhd_const.sub (hfst.pow 2)).add (hfst.pow 4))
  even_fst _ _ := by ring
  even_snd _ _ := rfl
  nonneg x _ := by
    have h : (1 / 4 : ℝ) - x ^ 2 + x ^ 4 = (x ^ 2 - 1 / 2) ^ 2 := by ring
    rw [h]; exact sq_nonneg _

@[simp]
lemma doubleWellInteraction_toFun (x y : ℝ) :
    doubleWellInteraction.toFun (x, y) = 1 / 4 - x ^ 2 + x ^ 4 := rfl

/-- First $x$-partial derivative of `doubleWellInteraction`. -/
lemma doubleWellInteraction_partialX (x y : ℝ) :
    doubleWellInteraction.partialX x y = -2 * x + 4 * x ^ 3 :=
  (hasDerivAt_doubleWellPoly (1 / 4) x).deriv

/-- First $y$-partial derivative of `doubleWellInteraction` (identically zero). -/
lemma doubleWellInteraction_partialY (x y : ℝ) :
    doubleWellInteraction.partialY x y = 0 := by
  simp [DiffusiveInteraction.partialY, doubleWellInteraction]

/-- Second $x$-partial derivative of `doubleWellInteraction`. -/
lemma doubleWellInteraction_partialXX (x y : ℝ) :
    doubleWellInteraction.partialXX x y = -2 + 12 * x ^ 2 := by
  have heq : (fun u ↦ doubleWellInteraction.partialX u y) = (fun u ↦ -2 * u + 4 * u ^ 3) := by
    ext u; exact doubleWellInteraction_partialX u y
  rw [DiffusiveInteraction.partialXX, heq]
  exact (hasDerivAt_doubleWellDeriv x).deriv

/-- Second $y$-partial derivative of `doubleWellInteraction` (identically zero). -/
lemma doubleWellInteraction_partialYY (x y : ℝ) :
    doubleWellInteraction.partialYY x y = 0 := by
  have heq : (fun v ↦ doubleWellInteraction.partialY x v) = (fun _ ↦ 0) := by
    ext v; exact doubleWellInteraction_partialY x v
  rw [DiffusiveInteraction.partialYY, heq]; simp

/-- The quadratic position Taylor coefficient of `doubleWellInteraction` is $c_{10} = -1$. -/
theorem doubleWellInteraction_c10 : doubleWellInteraction.c10 = -1 := by
  rw [DiffusiveInteraction.c10_def, doubleWellInteraction_partialXX]; norm_num

/-- The quadratic momentum Taylor coefficient of `doubleWellInteraction` is $c_{01} = 0$. -/
theorem doubleWellInteraction_c01 : doubleWellInteraction.c01 = 0 := by
  rw [DiffusiveInteraction.c01_def, doubleWellInteraction_partialYY]; norm_num

/-- The quartic position Taylor coefficient of `doubleWellInteraction` is $c_{20} = 1$. -/
theorem doubleWellInteraction_c20 : doubleWellInteraction.c20 = 1 := by
  rw [DiffusiveInteraction.c20_def]
  change iteratedDeriv 4 (fun u : ℝ ↦ (1 / 4 : ℝ) - u ^ 2 + u ^ 4) 0 / 24 = 1
  rw [iteratedDeriv_four_doubleWellPoly]; norm_num

/-- The quartic momentum Taylor coefficient of `doubleWellInteraction` is $c_{02} = 0$. -/
theorem doubleWellInteraction_c02 : doubleWellInteraction.c02 = 0 := by
  rw [DiffusiveInteraction.c02_def]
  change iteratedDeriv 4 (fun _ : ℝ ↦ (1 / 4 : ℝ) - 0 ^ 2 + 0 ^ 4) 0 / 24 = 0
  rw [iteratedDeriv_const]; norm_num

/-- The mixed quartic Taylor coefficient of `doubleWellInteraction` is $c_{11} = 0$. -/
theorem doubleWellInteraction_c11 : doubleWellInteraction.c11 = 0 := by
  rw [DiffusiveInteraction.c11_def]
  have heq : (fun u ↦ doubleWellInteraction.partialYY u 0) = fun _ ↦ 0 := by
    ext u; exact doubleWellInteraction_partialYY u 0
  rw [heq]; simp

/-- A position-and-momentum double-well interaction potential
$G(x, y) = (x^2 - \frac{1}{2})^2 + (y^2 - \frac{1}{2})^2$. -/
noncomputable def doubleWellMomentumInteraction : DiffusiveInteraction where
  toFun z := (z.1 ^ 2 - 1 / 2) ^ 2 + (z.2 ^ 2 - 1 / 2) ^ 2
  analytic := by
    have hfst : AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ z.1) Set.univ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ
    have hsnd : AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ z.2) Set.univ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticOnNhd Set.univ
    exact (((hfst.pow 2).sub analyticOnNhd_const).pow 2).add
      (((hsnd.pow 2).sub analyticOnNhd_const).pow 2)
  even_fst _ _ := by ring
  even_snd _ _ := by ring
  nonneg _ _ := add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp]
lemma doubleWellMomentumInteraction_toFun (x y : ℝ) :
    doubleWellMomentumInteraction.toFun (x, y) = (x ^ 2 - 1 / 2) ^ 2 + (y ^ 2 - 1 / 2) ^ 2 := rfl

/-- First $x$-partial derivative of `doubleWellMomentumInteraction`. -/
lemma doubleWellMomentumInteraction_partialX (x y : ℝ) :
    doubleWellMomentumInteraction.partialX x y = -2 * x + 4 * x ^ 3 := by
  have heq : (fun u : ℝ ↦ (u ^ 2 - 1 / 2) ^ 2 + (y ^ 2 - 1 / 2) ^ 2) =
      (fun u : ℝ ↦ ((1 / 4 : ℝ) + (y ^ 2 - 1 / 2) ^ 2) - u ^ 2 + u ^ 4) := by
    ext u; ring
  rw [DiffusiveInteraction.partialX, doubleWellMomentumInteraction, heq]
  exact (hasDerivAt_doubleWellPoly _ x).deriv

/-- First $y$-partial derivative of `doubleWellMomentumInteraction`. -/
lemma doubleWellMomentumInteraction_partialY (x y : ℝ) :
    doubleWellMomentumInteraction.partialY x y = -2 * y + 4 * y ^ 3 := by
  have heq : (fun v : ℝ ↦ (x ^ 2 - 1 / 2) ^ 2 + (v ^ 2 - 1 / 2) ^ 2) =
      (fun v : ℝ ↦ ((x ^ 2 - 1 / 2) ^ 2 + 1 / 4) - v ^ 2 + v ^ 4) := by
    ext v; ring
  rw [DiffusiveInteraction.partialY, doubleWellMomentumInteraction, heq]
  exact (hasDerivAt_doubleWellPoly _ y).deriv

/-- Second $x$-partial derivative of `doubleWellMomentumInteraction`. -/
lemma doubleWellMomentumInteraction_partialXX (x y : ℝ) :
    doubleWellMomentumInteraction.partialXX x y = -2 + 12 * x ^ 2 := by
  have heq : (fun u ↦ doubleWellMomentumInteraction.partialX u y) =
      (fun u ↦ -2 * u + 4 * u ^ 3) := by
    ext u; exact doubleWellMomentumInteraction_partialX u y
  rw [DiffusiveInteraction.partialXX, heq]
  exact (hasDerivAt_doubleWellDeriv x).deriv

/-- Second $y$-partial derivative of `doubleWellMomentumInteraction`. -/
lemma doubleWellMomentumInteraction_partialYY (x y : ℝ) :
    doubleWellMomentumInteraction.partialYY x y = -2 + 12 * y ^ 2 := by
  have heq : (fun v ↦ doubleWellMomentumInteraction.partialY x v) =
      (fun v ↦ -2 * v + 4 * v ^ 3) := by
    ext v; exact doubleWellMomentumInteraction_partialY x v
  rw [DiffusiveInteraction.partialYY, heq]
  exact (hasDerivAt_doubleWellDeriv y).deriv

/-- The quadratic position Taylor coefficient of `doubleWellMomentumInteraction` is
$c_{10} = -1$. -/
theorem doubleWellMomentumInteraction_c10 : doubleWellMomentumInteraction.c10 = -1 := by
  rw [DiffusiveInteraction.c10_def, doubleWellMomentumInteraction_partialXX]; norm_num

/-- The quadratic momentum Taylor coefficient of `doubleWellMomentumInteraction` is
$c_{01} = -1$. -/
theorem doubleWellMomentumInteraction_c01 : doubleWellMomentumInteraction.c01 = -1 := by
  rw [DiffusiveInteraction.c01_def, doubleWellMomentumInteraction_partialYY]; norm_num

/-- The quartic position Taylor coefficient of `doubleWellMomentumInteraction` is $c_{20} = 1$. -/
theorem doubleWellMomentumInteraction_c20 : doubleWellMomentumInteraction.c20 = 1 := by
  rw [DiffusiveInteraction.c20_def]
  have h0 : (fun u : ℝ ↦ doubleWellMomentumInteraction.toFun (u, 0)) =
      fun u : ℝ ↦ (1 / 2 : ℝ) - u ^ 2 + u ^ 4 := by
    ext u; simp [doubleWellMomentumInteraction]; ring
  rw [h0, iteratedDeriv_four_doubleWellPoly]; norm_num

/-- The quartic momentum Taylor coefficient of `doubleWellMomentumInteraction` is $c_{02} = 1$. -/
theorem doubleWellMomentumInteraction_c02 : doubleWellMomentumInteraction.c02 = 1 := by
  rw [DiffusiveInteraction.c02_def]
  have h0 : (fun v : ℝ ↦ doubleWellMomentumInteraction.toFun (0, v)) =
      fun v : ℝ ↦ (1 / 2 : ℝ) - v ^ 2 + v ^ 4 := by
    ext v; simp [doubleWellMomentumInteraction]; ring
  rw [h0, iteratedDeriv_four_doubleWellPoly]; norm_num

/-- The mixed quartic Taylor coefficient of `doubleWellMomentumInteraction` is $c_{11} = 0$. -/
theorem doubleWellMomentumInteraction_c11 : doubleWellMomentumInteraction.c11 = 0 := by
  rw [DiffusiveInteraction.c11_def]
  have heq : (fun u ↦ doubleWellMomentumInteraction.partialYY u 0) = fun _ ↦ (-2 : ℝ) := by
    ext u; rw [doubleWellMomentumInteraction_partialYY]; norm_num
  rw [heq]; simp

/-- The harmonic diffusive interaction potential $G(x, y) = \frac{1}{2} x^2$. -/
noncomputable def harmonicInteraction : DiffusiveInteraction where
  toFun z := z.1 ^ 2 / 2
  analytic := by
    have hfst : AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ z.1) Set.univ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticOnNhd Set.univ
    exact (hfst.pow 2).div analyticOnNhd_const (fun _ _ ↦ by norm_num)
  even_fst _ _ := by ring
  even_snd _ _ := rfl
  nonneg _ _ := div_nonneg (sq_nonneg _) (by norm_num)

@[simp]
lemma harmonicInteraction_toFun (x y : ℝ) : harmonicInteraction.toFun (x, y) = x ^ 2 / 2 := rfl

/-- First $x$-partial derivative of `harmonicInteraction`. -/
lemma harmonicInteraction_partialX (x y : ℝ) : harmonicInteraction.partialX x y = x := by
  have h : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
    have h1 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    convert h1 using 1; ring
  exact h.deriv

/-- Second $x$-partial derivative of `harmonicInteraction`. -/
lemma harmonicInteraction_partialXX (x y : ℝ) : harmonicInteraction.partialXX x y = 1 := by
  have heq : (fun u ↦ harmonicInteraction.partialX u y) = fun u ↦ u := by
    ext u; exact harmonicInteraction_partialX u y
  rw [DiffusiveInteraction.partialXX, heq]
  exact (hasDerivAt_id' x).deriv

/-- The quadratic position Taylor coefficient of `harmonicInteraction` is $c_{10} = \frac{1}{2}$. -/
theorem harmonicInteraction_c10 : harmonicInteraction.c10 = 1 / 2 := by
  rw [DiffusiveInteraction.c10_def, harmonicInteraction_partialXX]

/-! ### Symmetry action -/

section SymmetryAction

variable {V : Type*}

/-- The natural action of $\mathbb{Z}_2 \times \mathrm{Aut}(\mathcal{G})$ (realized via
$\mathbb{Z}^\times \times (\Gamma \simeq_g \Gamma)$) on phase space:
$(\varepsilon, \sigma) \cdot (q, p)_i = (\varepsilon q_{\sigma^{-1}(i)},
\varepsilon p_{\sigma^{-1}(i)})$. -/
def symmAction {Γ : SimpleGraph V} (g : ℤˣ × (Γ ≃g Γ)) (z : (V → ℝ) × (V → ℝ)) :
    (V → ℝ) × (V → ℝ) :=
  (fun i ↦ (g.1 : ℝ) * z.1 (g.2.symm i), fun i ↦ (g.1 : ℝ) * z.2 (g.2.symm i))

/-- `MulAction` instance for $\mathbb{Z}^\times \times (\Gamma \simeq_g \Gamma)$ on phase space. -/
instance instMulActionSymm (Γ : SimpleGraph V) :
    MulAction (ℤˣ × (Γ ≃g Γ)) ((V → ℝ) × (V → ℝ)) where
  smul := symmAction
  one_smul z := by
    apply Prod.ext <;> funext i <;>
      change ((1 : ℤˣ) : ℝ) * _ = _ <;>
      simp [RelIso.one_def]
  mul_smul g₁ g₂ z := by
    apply Prod.ext <;> funext i <;>
      change (((g₁.1 * g₂.1 : ℤˣ) : ℝ) * _) = ((g₁.1 : ℝ) * ((g₂.1 : ℝ) * _)) <;>
      simp [RelIso.mul_def, mul_assoc]

lemma symmAction_fst {Γ : SimpleGraph V} (g : ℤˣ × (Γ ≃g Γ)) (z : (V → ℝ) × (V → ℝ)) (i : V) :
    (symmAction g z).1 i = (g.1 : ℝ) * z.1 (g.2.symm i) := rfl

lemma symmAction_snd {Γ : SimpleGraph V} (g : ℤˣ × (Γ ≃g Γ)) (z : (V → ℝ) × (V → ℝ)) (i : V) :
    (symmAction g z).2 i = (g.1 : ℝ) * z.2 (g.2.symm i) := rfl

end SymmetryAction

/-! ### Hamiltonian, equations of motion, and energy conservation -/

section HamiltonianSystem

variable {V : Type*} [Fintype V]

/-- Total kinetic energy $K(p) = \sum_{i \in V} \frac{1}{2} p_i^2$. -/
noncomputable def kineticEnergy (p : V → ℝ) : ℝ :=
  ∑ i : V, p i ^ 2 / 2

/-- Total uncoupled pendulum potential energy $-\sum_{i \in V} \cos q_i$. -/
noncomputable def potentialEnergy (q : V → ℝ) : ℝ :=
  ∑ i : V, (-Real.cos (q i))

/-- Total diffusive interaction energy $\sum_{\{i, j\} \in E} G(q_i - q_j, p_i - p_j)$, written as
half the sum over ordered adjacent pairs $(i, j)$. -/
noncomputable def interactionEnergy (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (q p : V → ℝ) : ℝ :=
  (∑ i : V, ∑ j : V, if Γ.Adj i j then G.toFun (q i - q j, p i - p j) else 0) / 2

/-- The coupled-pendula Hamiltonian
$H(q, p) = \sum_i \left(\frac{1}{2} p_i^2 - \cos q_i\right)
+ \kappa \sum_{\{i, j\} \in E} G(q_i - q_j, p_i - p_j)$. -/
noncomputable def hamiltonian (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) : ℝ :=
  kineticEnergy z.2 + potentialEnergy z.1 + κ * interactionEnergy Γ G z.1 z.2

/-- Position component $\dot{q}_i = p_i + \kappa \sum_{j} a_{ij} G_{01}(q_i - q_j, p_i - p_j)$
of the Hamiltonian vector field. -/
noncomputable def vectorFieldQ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) (i : V) : ℝ :=
  z.2 i + κ * ∑ j : V, if Γ.Adj i j then G.partialY (z.1 i - z.1 j) (z.2 i - z.2 j) else 0

/-- Momentum component $\dot{p}_i = -\sin q_i - \kappa \sum_{j} a_{ij} G_{10}(q_i - q_j, p_i - p_j)$
of the Hamiltonian vector field. -/
noncomputable def vectorFieldP (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) (i : V) : ℝ :=
  -Real.sin (z.1 i) -
    κ * ∑ j : V, if Γ.Adj i j then G.partialX (z.1 i - z.1 j) (z.2 i - z.2 j) else 0

/-- Full Hamiltonian vector field on phase space $(V \to \mathbb{R}) \times (V \to \mathbb{R})$. -/
noncomputable def vectorField (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (vectorFieldQ Γ G κ z, vectorFieldP Γ G κ z)

/-- Predicate stating that $\gamma : \mathbb{R} \to (V \to \mathbb{R}) \times (V \to \mathbb{R})$
is a global solution (orbit) of the coupled-pendula equations of motion. -/
def IsOrbit (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ)
    (γ : ℝ → (V → ℝ) × (V → ℝ)) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (vectorField Γ G κ (γ t)) t

/-- Definitional unfolding of `Papers.arxiv_2408_02352.kineticEnergy`. -/
lemma kineticEnergy_def (p : V → ℝ) : kineticEnergy p = ∑ i : V, p i ^ 2 / 2 := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.potentialEnergy`. -/
lemma potentialEnergy_def (q : V → ℝ) : potentialEnergy q = ∑ i : V, (-Real.cos (q i)) := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.interactionEnergy`. -/
lemma interactionEnergy_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (q p : V → ℝ) :
    interactionEnergy Γ G q p =
      (∑ i : V, ∑ j : V, if Γ.Adj i j then G.toFun (q i - q j, p i - p j) else 0) / 2 := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.hamiltonian`. -/
lemma hamiltonian_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ)
    (z : (V → ℝ) × (V → ℝ)) :
    hamiltonian Γ G κ z =
      kineticEnergy z.2 + potentialEnergy z.1 + κ * interactionEnergy Γ G z.1 z.2 := rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.vectorFieldQ`. -/
lemma vectorFieldQ_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) (i : V) :
    vectorFieldQ Γ G κ z i =
      z.2 i + κ * ∑ j : V, if Γ.Adj i j then G.partialY (z.1 i - z.1 j) (z.2 i - z.2 j) else 0 :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.vectorFieldP`. -/
lemma vectorFieldP_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) (i : V) :
    vectorFieldP Γ G κ z i =
      -Real.sin (z.1 i) -
        κ * ∑ j : V, if Γ.Adj i j then G.partialX (z.1 i - z.1 j) (z.2 i - z.2 j) else 0 :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2408_02352.vectorField`. -/
lemma vectorField_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ)
    (z : (V → ℝ) × (V → ℝ)) :
    vectorField Γ G κ z = (vectorFieldQ Γ G κ z, vectorFieldP Γ G κ z) := rfl

@[simp]
lemma vectorField_fst (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) : (vectorField Γ G κ z).1 = vectorFieldQ Γ G κ z := rfl

@[simp]
lemma vectorField_snd (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction)
    (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) : (vectorField Γ G κ z).2 = vectorFieldP Γ G κ z := rfl

@[simp]
lemma isOrbit_iff (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ)
    (γ : ℝ → (V → ℝ) × (V → ℝ)) :
    IsOrbit Γ G κ γ ↔ ∀ t : ℝ, HasDerivAt γ (vectorField Γ G κ (γ t)) t := Iff.rfl

/-- Nonnegativity of `kineticEnergy`. -/
lemma kineticEnergy_nonneg (p : V → ℝ) : 0 ≤ kineticEnergy p :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg (p i)) (by norm_num)

/-- Nonnegativity of `interactionEnergy`. -/
lemma interactionEnergy_nonneg (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (q p : V → ℝ) : 0 ≤ interactionEnergy Γ G q p := by
  rw [interactionEnergy_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) (by norm_num)
  split_ifs
  · exact G.nonneg _ _
  · exact le_rfl

/-- The ordered-pair definition of `interactionEnergy` agrees with the sum over undirected edges
$\sum_{\{i, j\} \in E} G(q_i - q_j, p_i - p_j)$. -/
theorem interactionEnergy_eq_sum_edgeFinset (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (q p : V → ℝ) :
    interactionEnergy Γ G q p =
      ∑ e ∈ Γ.edgeFinset,
        Sym2.lift ⟨fun i j ↦ G.toFun (q i - q j, p i - p j), fun i j ↦ by
          simpa [neg_sub] using (G.even_neg (q i - q j) (p i - p j)).symm⟩ e := by
  classical
  set f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun i j ↦ G.toFun (q i - q j, p i - p j), fun i j ↦ by
      simpa [neg_sub] using (G.even_neg (q i - q j) (p i - p j)).symm⟩
  suffices h2 :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then G.toFun (q i - q j, p i - p j) else 0) =
        2 * ∑ e ∈ Γ.edgeFinset, f e by
    rw [interactionEnergy_def, h2]; ring
  have hdart :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then G.toFun (q i - q j, p i - p j) else 0) =
        ∑ d : Γ.Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter (p := fun xy : V × V ↦ Γ.Adj xy.1 xy.2)]
    refine Finset.sum_bij' (fun xy h ↦ ⟨xy, (Finset.mem_filter.mp h).2⟩)
      (fun d _ ↦ (d.fst, d.snd)) (fun _ _ ↦ Finset.mem_univ _)
      (fun d _ ↦ by simp [d.adj]) (fun _ _ ↦ rfl) (fun d _ ↦ by cases d; rfl) (fun _ _ ↦ rfl)
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Γ.edgeFinset)
    (g := SimpleGraph.Dart.edge) (f := fun d : Γ.Dart ↦ f d.edge)
    (fun d _ ↦ SimpleGraph.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hconst : ∑ d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ d.edge = e), f d.edge =
      ∑ _d ∈ Finset.univ.filter (fun d : Γ.Dart ↦ d.edge = e), f e :=
    Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul,
    Γ.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)]
  norm_num

/-- Algebraic symmetrization identity for antisymmetric edge weights `F j i = -F i j`. -/
private lemma sum_adj_antisymm_mul_sub (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (F : V → V → ℝ) (v : V → ℝ) (hanti : ∀ i j, F j i = -F i j) :
    (∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * (v i - v j) else 0) / 2 =
      ∑ i : V, v i * ∑ j : V, if Γ.Adj i j then F i j else 0 := by
  have hsplit :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * (v i - v j) else 0) =
      (∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * v i else 0) -
      (∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * v j else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hswap :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * v j else 0) =
      -(∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * v i else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : Γ.Adj i j
    · have hji : Γ.Adj j i := Γ.adj_symm hij
      simp only [hij, hji, ↓reduceIte, hanti i j]; ring
    · have hji : ¬Γ.Adj j i := fun h ↦ hij (Γ.adj_symm h)
      simp [hij, hji]
  have hfac :
      (∑ i : V, ∑ j : V, if Γ.Adj i j then F i j * v i else 0) =
      ∑ i : V, v i * ∑ j : V, if Γ.Adj i j then F i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit, hswap, hfac]; ring

/-- Directional derivative of `interactionEnergy` along any differentiable curve `(q(t), p(t))`. -/
private theorem hasDerivAt_interactionEnergy_comp (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {q p : ℝ → V → ℝ} {dq dp : V → ℝ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (dq i) t)
    (hp : ∀ i, HasDerivAt (fun s ↦ p s i) (dp i) t) :
    HasDerivAt (fun s ↦ interactionEnergy Γ G (q s) (p s))
      ((∑ i : V, dq i * ∑ j : V, if Γ.Adj i j then
          G.partialX (q t i - q t j) (p t i - p t j) else 0) +
       (∑ i : V, dp i * ∑ j : V, if Γ.Adj i j then
          G.partialY (q t i - q t j) (p t i - p t j) else 0)) t := by
  have hterm : ∀ i j : V,
      HasDerivAt (fun s ↦ if Γ.Adj i j then G.toFun (q s i - q s j, p s i - p s j) else 0)
        (if Γ.Adj i j then
          G.partialX (q t i - q t j) (p t i - p t j) * (dq i - dq j) +
          G.partialY (q t i - q t j) (p t i - p t j) * (dp i - dp j)
        else 0) t := by
    intro i j
    by_cases hij : Γ.Adj i j
    · simp only [hij, ↓reduceIte]
      have hsubq : HasDerivAt (fun s ↦ q s i - q s j) (dq i - dq j) t :=
        (hq i).sub (hq j)
      have hsubp : HasDerivAt (fun s ↦ p s i - p s j) (dp i - dp j) t :=
        (hp i).sub (hp j)
      have hpair : HasDerivAt (fun s ↦ (q s i - q s j, p s i - p s j))
          (dq i - dq j, dp i - dp j) t :=
        HasDerivAt.prodMk hsubq hsubp
      have hcomp :=
        (G.hasFDerivAt_toFun (q t i - q t j) (p t i - p t j)).comp_hasDerivAt t hpair
      simpa [Function.comp_def, smul_eq_mul] using hcomp
    · simp only [hij, ↓reduceIte]; exact hasDerivAt_const t 0
  have hsum : HasDerivAt (fun s ↦ interactionEnergy Γ G (q s) (p s))
      ((∑ i : V, ∑ j : V,
        if Γ.Adj i j then
          G.partialX (q t i - q t j) (p t i - p t j) * (dq i - dq j) +
          G.partialY (q t i - q t j) (p t i - p t j) * (dp i - dp j)
        else 0) / 2) t :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j).div_const 2
  have hval :
      (∑ i : V, ∑ j : V,
        if Γ.Adj i j then
          G.partialX (q t i - q t j) (p t i - p t j) * (dq i - dq j) +
          G.partialY (q t i - q t j) (p t i - p t j) * (dp i - dp j)
        else 0) / 2 =
      (∑ i : V, dq i * ∑ j : V, if Γ.Adj i j then
          G.partialX (q t i - q t j) (p t i - p t j) else 0) +
      (∑ i : V, dp i * ∑ j : V, if Γ.Adj i j then
          G.partialY (q t i - q t j) (p t i - p t j) else 0) := by
    have hadd :
        (∑ i : V, ∑ j : V,
          if Γ.Adj i j then
            G.partialX (q t i - q t j) (p t i - p t j) * (dq i - dq j) +
            G.partialY (q t i - q t j) (p t i - p t j) * (dp i - dp j)
          else 0) =
        (∑ i : V, ∑ j : V,
          if Γ.Adj i j then G.partialX (q t i - q t j) (p t i - p t j) * (dq i - dq j) else 0) +
        (∑ i : V, ∑ j : V,
          if Γ.Adj i j then G.partialY (q t i - q t j) (p t i - p t j) * (dp i - dp j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hadd, add_div]
    congr 1
    · exact sum_adj_antisymm_mul_sub Γ (fun i j ↦ G.partialX (q t i - q t j) (p t i - p t j)) dq
        fun i j ↦ by simpa [neg_sub] using G.partialX_neg (q t i - q t j) (p t i - p t j)
    · exact sum_adj_antisymm_mul_sub Γ (fun i j ↦ G.partialY (q t i - q t j) (p t i - p t j)) dp
        fun i j ↦ by simpa [neg_sub] using G.partialY_neg (q t i - q t j) (p t i - p t j)
  rwa [hval] at hsum

/-- Hamilton's equations: the components of `vectorField` equal $\partial_{p_i} H$ and
$-\partial_{q_i} H$. -/
theorem vectorField_eq_hamiltonian_partials [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) (i : V) :
    deriv (fun u ↦ hamiltonian Γ G κ (z.1, Function.update z.2 i u)) (z.2 i) =
      vectorFieldQ Γ G κ z i ∧
    -deriv (fun u ↦ hamiltonian Γ G κ (Function.update z.1 i u, z.2)) (z.1 i) =
      vectorFieldP Γ G κ z i := by
  have hupd : ∀ (x : V → ℝ) (j : V),
      HasDerivAt (fun u ↦ Function.update x i u j) (if j = i then (1 : ℝ) else 0) (x i) := by
    intro x j
    by_cases hj : j = i
    · subst hj; simpa using hasDerivAt_id' (x j)
    · have heq : (fun u ↦ Function.update x i u j) = fun _ ↦ x j := by ext u; simp [hj]
      rw [heq]; simpa [hj] using hasDerivAt_const (x i) (x j)
  constructor
  · have hkin : HasDerivAt (fun u ↦ kineticEnergy (Function.update z.2 i u)) (z.2 i) (z.2 i) := by
      have ht : ∀ j : V, HasDerivAt (fun u ↦ Function.update z.2 i u j ^ 2 / 2)
          (if j = i then z.2 i else 0) (z.2 i) := fun j ↦ by
        have h1 : HasDerivAt (fun u ↦ Function.update z.2 i u j ^ 2 / 2)
            (2 * Function.update z.2 i (z.2 i) j ^ (2 - 1) * (if j = i then (1 : ℝ) else 0) / 2)
            (z.2 i) := ((hupd z.2 j).pow 2).div_const (2 : ℝ)
        have hv : 2 * Function.update z.2 i (z.2 i) j ^ (2 - 1) *
            (if j = i then (1 : ℝ) else 0) / 2 = if j = i then z.2 i else 0 := by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rwa [hv] at h1
      have hs : HasDerivAt (fun u ↦ ∑ j : V, Function.update z.2 i u j ^ 2 / 2)
          (∑ j : V, if j = i then z.2 i else 0) (z.2 i) :=
        HasDerivAt.fun_sum fun j _ ↦ ht j
      simpa [kineticEnergy] using hs
    have hint : HasDerivAt (fun u ↦ κ * interactionEnergy Γ G z.1 (Function.update z.2 i u))
        (κ * ∑ j : V, if Γ.Adj i j then G.partialY (z.1 i - z.1 j) (z.2 i - z.2 j) else 0)
        (z.2 i) := by
      have h1 := (hasDerivAt_interactionEnergy_comp Γ G
        (q := fun _ ↦ z.1) (p := fun u ↦ Function.update z.2 i u) (dq := 0)
        (dp := fun j ↦ if j = i then 1 else 0) (t := z.2 i)
        (fun j ↦ hasDerivAt_const (z.2 i) (z.1 j)) (hupd z.2)).const_mul κ
      simpa using h1
    have hH : HasDerivAt (fun u ↦ hamiltonian Γ G κ (z.1, Function.update z.2 i u))
        (z.2 i + 0 +
          κ * ∑ j : V, if Γ.Adj i j then G.partialY (z.1 i - z.1 j) (z.2 i - z.2 j) else 0)
        (z.2 i) :=
      (hkin.add (hasDerivAt_const (z.2 i) (potentialEnergy z.1))).add hint
    simpa [vectorFieldQ] using hH.deriv
  · have hpot : HasDerivAt (fun u ↦ potentialEnergy (Function.update z.1 i u))
        (Real.sin (z.1 i)) (z.1 i) := by
      have ht : ∀ j : V, HasDerivAt (fun u ↦ -Real.cos (Function.update z.1 i u j))
          (if j = i then Real.sin (z.1 i) else 0) (z.1 i) := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simpa using (Real.hasDerivAt_cos (z.1 j)).fun_neg
        · simp only [hj, ↓reduceIte]
          have heq : (fun u ↦ -Real.cos (Function.update z.1 i u j)) =
              fun _ ↦ -Real.cos (z.1 j) := by ext u; simp [hj]
          rw [heq]; exact hasDerivAt_const (z.1 i) _
      have hs : HasDerivAt (fun u ↦ ∑ j : V, -Real.cos (Function.update z.1 i u j))
          (∑ j : V, if j = i then Real.sin (z.1 i) else 0) (z.1 i) :=
        HasDerivAt.fun_sum fun j _ ↦ ht j
      simpa [potentialEnergy] using hs
    have hint : HasDerivAt (fun u ↦ κ * interactionEnergy Γ G (Function.update z.1 i u) z.2)
        (κ * ∑ j : V, if Γ.Adj i j then G.partialX (z.1 i - z.1 j) (z.2 i - z.2 j) else 0)
        (z.1 i) := by
      have h1 := (hasDerivAt_interactionEnergy_comp Γ G
        (q := fun u ↦ Function.update z.1 i u) (p := fun _ ↦ z.2)
        (dq := fun j ↦ if j = i then 1 else 0) (dp := 0) (t := z.1 i)
        (hupd z.1) (fun j ↦ hasDerivAt_const (z.1 i) (z.2 j))).const_mul κ
      simpa using h1
    have hH : HasDerivAt (fun u ↦ hamiltonian Γ G κ (Function.update z.1 i u, z.2))
        (0 + Real.sin (z.1 i) +
          κ * ∑ j : V, if Γ.Adj i j then G.partialX (z.1 i - z.1 j) (z.2 i - z.2 j) else 0)
        (z.1 i) :=
      ((hasDerivAt_const (z.1 i) (kineticEnergy z.2)).add hpot).add hint
    rw [hH.deriv, vectorFieldP]; ring

/-- Along any orbit of `vectorField`, the time derivative of the Hamiltonian vanishes. -/
theorem hasDerivAt_hamiltonian_comp (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) {γ : ℝ → (V → ℝ) × (V → ℝ)}
    (hγ : IsOrbit Γ G κ γ) (t : ℝ) :
    HasDerivAt (fun s ↦ hamiltonian Γ G κ (γ s)) 0 t := by
  have hq : ∀ i : V, HasDerivAt (fun s ↦ (γ s).1 i) (vectorFieldQ Γ G κ (γ t) i) t := fun i ↦
    (hasDerivAt_pi.mp (hγ t).fst) i
  have hp : ∀ i : V, HasDerivAt (fun s ↦ (γ s).2 i) (vectorFieldP Γ G κ (γ t) i) t := fun i ↦
    (hasDerivAt_pi.mp (hγ t).snd) i
  have hkin : HasDerivAt (fun s ↦ kineticEnergy (γ s).2)
      (∑ i : V, (γ t).2 i * vectorFieldP Γ G κ (γ t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have h1 : HasDerivAt (fun s ↦ (γ s).2 i ^ 2 / 2)
          (2 * (γ t).2 i ^ (2 - 1) * vectorFieldP Γ G κ (γ t) i / 2) t :=
        ((hp i).pow 2).div_const (2 : ℝ)
      have hv : 2 * (γ t).2 i ^ (2 - 1) * vectorFieldP Γ G κ (γ t) i / 2 =
          (γ t).2 i * vectorFieldP Γ G κ (γ t) i := by ring
      rwa [hv] at h1
  have hpot : HasDerivAt (fun s ↦ potentialEnergy (γ s).1)
      (∑ i : V, Real.sin ((γ t).1 i) * vectorFieldQ Γ G κ (γ t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have h1 := ((Real.hasDerivAt_cos ((γ t).1 i)).comp t (hq i)).fun_neg
      have hv : -(-Real.sin ((γ t).1 i) * vectorFieldQ Γ G κ (γ t) i) =
          Real.sin ((γ t).1 i) * vectorFieldQ Γ G κ (γ t) i := by ring
      simpa [Function.comp_def, hv] using h1
  have hint := (hasDerivAt_interactionEnergy_comp Γ G hq hp).const_mul κ
  have hH : HasDerivAt (fun s ↦ hamiltonian Γ G κ (γ s))
      ((∑ i : V, (γ t).2 i * vectorFieldP Γ G κ (γ t) i) +
       (∑ i : V, Real.sin ((γ t).1 i) * vectorFieldQ Γ G κ (γ t) i) +
       κ * ((∑ i : V, vectorFieldQ Γ G κ (γ t) i * ∑ j : V,
              if Γ.Adj i j then G.partialX ((γ t).1 i - (γ t).1 j) ((γ t).2 i - (γ t).2 j)
              else 0) +
            (∑ i : V, vectorFieldP Γ G κ (γ t) i * ∑ j : V,
              if Γ.Adj i j then G.partialY ((γ t).1 i - (γ t).1 j) ((γ t).2 i - (γ t).2 j)
              else 0))) t :=
    (hkin.add hpot).add hint
  have hzero :
      (∑ i : V, (γ t).2 i * vectorFieldP Γ G κ (γ t) i) +
      (∑ i : V, Real.sin ((γ t).1 i) * vectorFieldQ Γ G κ (γ t) i) +
      κ * ((∑ i : V, vectorFieldQ Γ G κ (γ t) i * ∑ j : V,
             if Γ.Adj i j then G.partialX ((γ t).1 i - (γ t).1 j) ((γ t).2 i - (γ t).2 j)
             else 0) +
           (∑ i : V, vectorFieldP Γ G κ (γ t) i * ∑ j : V,
             if Γ.Adj i j then G.partialY ((γ t).1 i - (γ t).1 j) ((γ t).2 i - (γ t).2 j)
             else 0)) = 0 := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdq : vectorFieldQ Γ G κ (γ t) i = (γ t).2 i + κ * ∑ j : V,
        if Γ.Adj i j then G.partialY ((γ t).1 i - (γ t).1 j) ((γ t).2 i - (γ t).2 j) else 0 := rfl
    have hdp : vectorFieldP Γ G κ (γ t) i = -Real.sin ((γ t).1 i) - κ * ∑ j : V,
        if Γ.Adj i j then G.partialX ((γ t).1 i - (γ t).1 j) ((γ t).2 i - (γ t).2 j) else 0 := rfl
    rw [hdq, hdp]; ring
  rwa [hzero] at hH

/-- Conservation of energy: the Hamiltonian is constant along every orbit. -/
theorem IsOrbit.hamiltonian_eq {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {G : DiffusiveInteraction} {κ : ℝ} {γ : ℝ → (V → ℝ) × (V → ℝ)}
    (hγ : IsOrbit Γ G κ γ) (t : ℝ) :
    hamiltonian Γ G κ (γ t) = hamiltonian Γ G κ (γ 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_hamiltonian_comp Γ G κ hγ s).differentiableAt)
    (fun s ↦ (hasDerivAt_hamiltonian_comp Γ G κ hγ s).deriv) t 0

/-! ### $\mathbb{Z}_2 \times \mathrm{Aut}(\mathcal{G})$ symmetry -/

private lemma odd_adj_sum_symm (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (F : ℝ → ℝ → ℝ) (hodd : ∀ x y, F (-x) (-y) = -F x y) (ε : ℤˣ) (σ : Γ ≃g Γ)
    (z : (V → ℝ) × (V → ℝ)) (i : V) :
    (∑ j : V, if Γ.Adj i j then
        F ((ε : ℝ) * z.1 (σ.symm i) - (ε : ℝ) * z.1 (σ.symm j))
          ((ε : ℝ) * z.2 (σ.symm i) - (ε : ℝ) * z.2 (σ.symm j)) else 0) =
      (ε : ℝ) * ∑ j : V, if Γ.Adj (σ.symm i) j then
        F (z.1 (σ.symm i) - z.1 j) (z.2 (σ.symm i) - z.2 j) else 0 := by
  rw [Finset.mul_sum]
  have h1 :
      (∑ j : V, if Γ.Adj i j then
          F ((ε : ℝ) * z.1 (σ.symm i) - (ε : ℝ) * z.1 (σ.symm j))
            ((ε : ℝ) * z.2 (σ.symm i) - (ε : ℝ) * z.2 (σ.symm j)) else 0) =
      ∑ j : V, if Γ.Adj (σ.symm i) (σ.symm j) then
          (ε : ℝ) * F (z.1 (σ.symm i) - z.1 (σ.symm j)) (z.2 (σ.symm i) - z.2 (σ.symm j))
        else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj : Γ.Adj i j ↔ Γ.Adj (σ.symm i) (σ.symm j) := σ.symm.map_rel_iff.symm
    simp only [hadj]
    split_ifs
    · rcases Int.units_eq_one_or ε with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
          sub_neg_eq_add]
        simpa [neg_sub, sub_eq_add_neg, add_comm] using
          hodd (z.1 (σ.symm i) - z.1 (σ.symm j)) (z.2 (σ.symm i) - z.2 (σ.symm j))
    · rfl
  rw [h1]
  have h2 := Equiv.sum_comp σ.symm.toEquiv (fun j ↦ if Γ.Adj (σ.symm i) j then
    (ε : ℝ) * F (z.1 (σ.symm i) - z.1 j) (z.2 (σ.symm i) - z.2 j) else 0)
  change (∑ j : V, if Γ.Adj (σ.symm i) (σ.symm.toEquiv j) then
    (ε : ℝ) * F (z.1 (σ.symm i) - z.1 (σ.symm.toEquiv j))
      (z.2 (σ.symm i) - z.2 (σ.symm.toEquiv j)) else 0) = _
  rw [h2]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

/-- The Hamiltonian is invariant under $\mathbb{Z}_2 \times \mathrm{Aut}(\mathcal{G})$. -/
theorem hamiltonian_symmAction (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (g : ℤˣ × (Γ ≃g Γ)) (z : (V → ℝ) × (V → ℝ)) :
    hamiltonian Γ G κ (symmAction g z) = hamiltonian Γ G κ z := by
  obtain ⟨ε, σ⟩ := g
  have hε_sq : ((ε : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  have hkin : kineticEnergy (symmAction (ε, σ) z).2 = kineticEnergy z.2 := by
    rw [kineticEnergy_def, kineticEnergy_def]
    calc
      ∑ i : V, ((ε : ℝ) * z.2 (σ.symm i)) ^ 2 / 2 = ∑ i : V, z.2 (σ.symm i) ^ 2 / 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, hε_sq, one_mul]
      _ = ∑ i : V, z.2 i ^ 2 / 2 := Equiv.sum_comp σ.symm.toEquiv (fun i ↦ z.2 i ^ 2 / 2)
  have hpot : potentialEnergy (symmAction (ε, σ) z).1 = potentialEnergy z.1 := by
    rw [potentialEnergy_def, potentialEnergy_def]
    calc
      ∑ i : V, (-Real.cos ((ε : ℝ) * z.1 (σ.symm i))) = ∑ i : V, (-Real.cos (z.1 (σ.symm i))) :=
        Finset.sum_congr rfl fun i _ ↦ by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
      _ = ∑ i : V, (-Real.cos (z.1 i)) :=
        Equiv.sum_comp σ.symm.toEquiv (fun i ↦ -Real.cos (z.1 i))
  have hint : interactionEnergy Γ G (symmAction (ε, σ) z).1 (symmAction (ε, σ) z).2 =
      interactionEnergy Γ G z.1 z.2 := by
    rw [interactionEnergy_def, interactionEnergy_def]
    congr 1
    have h1 :
        (∑ i : V, ∑ j : V, if Γ.Adj i j then
            G.toFun ((ε : ℝ) * z.1 (σ.symm i) - (ε : ℝ) * z.1 (σ.symm j),
              (ε : ℝ) * z.2 (σ.symm i) - (ε : ℝ) * z.2 (σ.symm j)) else 0) =
        ∑ i : V, ∑ j : V, if Γ.Adj (σ.symm i) (σ.symm j) then
            G.toFun (z.1 (σ.symm i) - z.1 (σ.symm j), z.2 (σ.symm i) - z.2 (σ.symm j))
          else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hadj : Γ.Adj i j ↔ Γ.Adj (σ.symm i) (σ.symm j) := σ.symm.map_rel_iff.symm
      simp only [hadj]
      split_ifs
      · rcases Int.units_eq_one_or ε with rfl | rfl
        · simp
        · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
            one_mul, sub_neg_eq_add]
          simpa [neg_sub, sub_eq_add_neg, add_comm] using
            G.even_neg (z.1 (σ.symm i) - z.1 (σ.symm j)) (z.2 (σ.symm i) - z.2 (σ.symm j))
      · rfl
    change (∑ i : V, ∑ j : V, if Γ.Adj i j then
        G.toFun ((ε : ℝ) * z.1 (σ.symm i) - (ε : ℝ) * z.1 (σ.symm j),
          (ε : ℝ) * z.2 (σ.symm i) - (ε : ℝ) * z.2 (σ.symm j)) else 0) = _
    rw [h1]
    have h2 := Equiv.sum_comp σ.symm.toEquiv (fun i ↦ ∑ j : V, if Γ.Adj i (σ.symm j) then
      G.toFun (z.1 i - z.1 (σ.symm j), z.2 i - z.2 (σ.symm j)) else 0)
    change (∑ i : V, ∑ j : V, if Γ.Adj (σ.symm.toEquiv i) (σ.symm j) then
      G.toFun (z.1 (σ.symm.toEquiv i) - z.1 (σ.symm j),
        z.2 (σ.symm.toEquiv i) - z.2 (σ.symm j)) else 0) = _
    rw [h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Equiv.sum_comp σ.symm.toEquiv
      (fun j ↦ if Γ.Adj i j then G.toFun (z.1 i - z.1 j, z.2 i - z.2 j) else 0)
  rw [hamiltonian_def, hamiltonian_def, hkin, hpot, hint]

/-- The Hamiltonian vector field is $\mathbb{Z}_2 \times \mathrm{Aut}(\mathcal{G})$-equivariant. -/
theorem vectorField_symmAction (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (g : ℤˣ × (Γ ≃g Γ)) (z : (V → ℝ) × (V → ℝ)) :
    vectorField Γ G κ (symmAction g z) = symmAction g (vectorField Γ G κ z) := by
  obtain ⟨ε, σ⟩ := g
  ext i
  · simp only [vectorField_fst, vectorFieldQ_def, symmAction_fst, symmAction_snd]
    rw [odd_adj_sum_symm Γ G.partialY G.partialY_neg ε σ z i]; ring
  · simp only [vectorField_snd, vectorFieldP_def, symmAction_fst, symmAction_snd]
    have hsin : -Real.sin ((ε : ℝ) * z.1 (σ.symm i)) = (ε : ℝ) * (-Real.sin (z.1 (σ.symm i))) := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    rw [hsin, odd_adj_sum_symm Γ G.partialX G.partialX_neg ε σ z i]; ring

/-! ### Bounded motion at low energy -/

/-- For $\kappa \ge 0$ and $H(z) \le E$, the kinetic energy satisfies $K(p) \le E + |V|$,
so all momenta are uniformly bounded. -/
theorem momenta_bounded_of_hamiltonian_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {κ E : ℝ} (hκ : 0 ≤ κ) {z : (V → ℝ) × (V → ℝ)}
    (hH : hamiltonian Γ G κ z ≤ E) :
    kineticEnergy z.2 ≤ E + (Fintype.card V : ℝ) := by
  have hcos : ∑ i : V, Real.cos (z.1 i) ≤ (Fintype.card V : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ Real.cos_le_one (z.1 i)).trans_eq (by simp)
  have hint : 0 ≤ κ * interactionEnergy Γ G z.1 z.2 :=
    mul_nonneg hκ (interactionEnergy_nonneg Γ G z.1 z.2)
  have hpot : potentialEnergy z.1 = -∑ i : V, Real.cos (z.1 i) := by
    simp [potentialEnergy, Finset.sum_neg_distrib]
  rw [hamiltonian_def, hpot] at hH; linarith

/-- At energy $H(z) \le 2 - |V|$ with $\kappa \ge 0$, every momentum satisfies $|p_i| \le 2$. -/
theorem abs_momentum_le_two_of_hamiltonian_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {κ : ℝ} (hκ : 0 ≤ κ) {z : (V → ℝ) × (V → ℝ)}
    (hH : hamiltonian Γ G κ z ≤ 2 - (Fintype.card V : ℝ)) (i : V) :
    |z.2 i| ≤ 2 := by
  have hk := momenta_bounded_of_hamiltonian_le Γ G hκ hH
  have hi : z.2 i ^ 2 / 2 ≤ kineticEnergy z.2 :=
    Finset.single_le_sum (fun j _ ↦ div_nonneg (sq_nonneg (z.2 j)) (by norm_num))
      (Finset.mem_univ i)
  nlinarith [sq_abs (z.2 i), abs_nonneg (z.2 i)]

/-- At energy $H(z) \le 2 - |V|$ with $\kappa \ge 0$, the positions satisfy
$\sum_{i \in V} \cos q_i \ge |V| - 2$. -/
theorem sum_cos_ge_of_hamiltonian_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {κ : ℝ} (hκ : 0 ≤ κ) {z : (V → ℝ) × (V → ℝ)}
    (hH : hamiltonian Γ G κ z ≤ 2 - (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) - 2 ≤ ∑ i : V, Real.cos (z.1 i) := by
  have hkin := kineticEnergy_nonneg z.2
  have hint := mul_nonneg hκ (interactionEnergy_nonneg Γ G z.1 z.2)
  have hpot : potentialEnergy z.1 = -∑ i : V, Real.cos (z.1 i) := by
    simp [potentialEnergy, Finset.sum_neg_distrib]
  rw [hamiltonian_def, hpot] at hH; linarith

/-- If a phase-space point $z$ with $H(z) \le 2 - |V|$ ($\kappa \ge 0$) reaches an odd multiple
of $\pi$ in some coordinate $q_{i_0} = (2 k_0 + 1)\pi$, then every other coordinate satisfies
$q_j \in 2\pi\mathbb{Z}$, all momenta vanish ($p = 0$), every adjacent pair satisfies
$G(q_u - q_v, 0) = 0$ when $\kappa > 0$, and $z$ is an equilibrium of the vector field. -/
theorem eq_facet_point_and_equilibrium_of_odd_pi (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {κ : ℝ} (hκ : 0 ≤ κ) {z : (V → ℝ) × (V → ℝ)}
    (hH : hamiltonian Γ G κ z ≤ 2 - (Fintype.card V : ℝ))
    {i₀ : V} {k₀ : ℤ} (hqi₀ : z.1 i₀ = (2 * k₀ + 1 : ℝ) * Real.pi) :
    (∀ j : V, j ≠ i₀ → ∃ k : ℤ, z.1 j = 2 * k * Real.pi) ∧
    z.2 = 0 ∧
    (0 < κ → ∀ u v : V, Γ.Adj u v → G.toFun (z.1 u - z.1 v, 0) = 0) ∧
    vectorField Γ G κ z = 0 := by
  classical
  have hcos_i₀ : Real.cos (z.1 i₀) = -1 := by
    rw [hqi₀]
    have hcast : ((2 * k₀ + 1 : ℤ) : ℝ) * Real.pi = (2 * (k₀ : ℝ) + 1) * Real.pi := by
      push_cast; rfl
    rw [← hcast, Real.cos_int_mul_pi]
    have hodd : Odd (2 * k₀ + 1) := ⟨k₀, by ring⟩
    exact hodd.neg_one_zpow
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩)]
    simp
  have hsum_erase_le : ∑ j ∈ Finset.univ.erase i₀, Real.cos (z.1 j) ≤ (Fintype.card V : ℝ) - 1 :=
    (Finset.sum_le_sum fun j _ ↦ Real.cos_le_one (z.1 j)).trans_eq (by simpa using hcard_erase)
  have hsum_split : ∑ j : V, Real.cos (z.1 j) =
      Real.cos (z.1 i₀) + ∑ j ∈ Finset.univ.erase i₀, Real.cos (z.1 j) :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ Real.cos (z.1 j)) (Finset.mem_univ i₀)).symm
  have hsum_ge := sum_cos_ge_of_hamiltonian_le Γ G hκ hH
  have hsum_erase_eq : ∑ j ∈ Finset.univ.erase i₀, Real.cos (z.1 j) = (Fintype.card V : ℝ) - 1 := by
    linarith
  have hcos_sum_eq : ∑ j : V, Real.cos (z.1 j) = (Fintype.card V : ℝ) - 2 := by linarith
  have hothers : ∀ j : V, j ≠ i₀ → ∃ k : ℤ, z.1 j = 2 * k * Real.pi := by
    intro j hj
    have hdiff : ∑ u ∈ Finset.univ.erase i₀, (1 - Real.cos (z.1 u)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_erase_eq]
      have h1 : ∑ _u ∈ Finset.univ.erase i₀, (1 : ℝ) = (Fintype.card V : ℝ) - 1 := by
        simpa using hcard_erase
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      sub_nonneg.mpr (Real.cos_le_one (z.1 u))).mp hdiff j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (z.1 j)).mp (by linarith)
    exact ⟨k, by linarith⟩
  have hpot : potentialEnergy z.1 = -((Fintype.card V : ℝ) - 2) := by
    simp [potentialEnergy, Finset.sum_neg_distrib, hcos_sum_eq]
  have hkin_le : kineticEnergy z.2 + κ * interactionEnergy Γ G z.1 z.2 ≤ 0 := by
    rw [hamiltonian_def, hpot] at hH; linarith
  have hkin_zero : kineticEnergy z.2 = 0 :=
    le_antisymm (by linarith [mul_nonneg hκ (interactionEnergy_nonneg Γ G z.1 z.2)])
      (kineticEnergy_nonneg z.2)
  have hint_zero : κ * interactionEnergy Γ G z.1 z.2 = 0 :=
    le_antisymm (by linarith [kineticEnergy_nonneg z.2])
      (mul_nonneg hκ (interactionEnergy_nonneg Γ G z.1 z.2))
  have hp_zero : z.2 = 0 := by
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      div_nonneg (sq_nonneg (z.2 u)) (by norm_num)).mp hkin_zero j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp (by linarith)
  have hG_zero : 0 < κ → ∀ u v : V, Γ.Adj u v → G.toFun (z.1 u - z.1 v, 0) = 0 := by
    intro hκ_pos u v huv
    have hI : interactionEnergy Γ G z.1 z.2 = 0 :=
      (mul_eq_zero.mp hint_zero).resolve_left (ne_of_gt hκ_pos)
    rw [interactionEnergy_def] at hI
    have hsum0 : (∑ a : V, ∑ b : V,
        if Γ.Adj a b then G.toFun (z.1 a - z.1 b, z.2 a - z.2 b) else 0) = 0 := by linarith
    have hterm_nn : ∀ a b : V,
        0 ≤ if Γ.Adj a b then G.toFun (z.1 a - z.1 b, z.2 a - z.2 b) else 0 := fun a b ↦ by
      split_ifs
      · exact G.nonneg _ _
      · exact le_rfl
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hterm_nn a b).mp hsum0 u (Finset.mem_univ u)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm_nn u b).mp ha v (Finset.mem_univ v)
    simpa [huv, hp_zero] using hb
  have hsin_zero : ∀ j : V, Real.sin (z.1 j) = 0 := by
    intro j
    by_cases hj : j = i₀
    · subst hj; rw [hqi₀]
      have hcast : ((2 * k₀ + 1 : ℤ) : ℝ) * Real.pi = (2 * (k₀ : ℝ) + 1) * Real.pi := by
        push_cast; rfl
      rw [← hcast]; exact Real.sin_int_mul_pi (2 * k₀ + 1)
    · obtain ⟨k, hk⟩ := hothers j hj; rw [hk]
      have hcast : ((2 * k : ℤ) : ℝ) * Real.pi = 2 * (k : ℝ) * Real.pi := by push_cast; rfl
      rw [← hcast]; exact Real.sin_int_mul_pi (2 * k)
  have hvf_zero : vectorField Γ G κ z = 0 := by
    ext i
    · simp only [vectorField_fst, vectorFieldQ_def, hp_zero, Pi.zero_apply, sub_zero, zero_add,
        Prod.fst_zero]
      have hsum : (∑ j : V, if Γ.Adj i j then G.partialY (z.1 i - z.1 j) 0 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
      rw [hsum, mul_zero]
    · simp only [vectorField_snd, vectorFieldP_def, hp_zero, Pi.zero_apply, sub_zero, hsin_zero i,
        neg_zero, zero_sub, Prod.snd_zero, neg_eq_zero]
      rcases eq_or_lt_of_le hκ with rfl | hκ_pos
      · simp
      · have hsum : (∑ j : V, if Γ.Adj i j then G.partialX (z.1 i - z.1 j) 0 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hij
            · exact G.partialX_eq_zero_of_toFun_eq_zero (hG_zero hκ_pos i j hij)
            · rfl
        rw [hsum, mul_zero]
  exact ⟨hothers, hp_zero, hG_zero, hvf_zero⟩

/-- The coupled-pendula vector field is smooth ($C^\infty$) on phase space. -/
theorem contDiff_vectorField (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) :
    ContDiff ℝ ⊤ (vectorField Γ G κ) := by
  have hq : ∀ i : V, ContDiff ℝ ⊤ (fun z : (V → ℝ) × (V → ℝ) ↦ z.1 i) := fun i ↦
    (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).comp contDiff_fst
  have hp : ∀ i : V, ContDiff ℝ ⊤ (fun z : (V → ℝ) × (V → ℝ) ↦ z.2 i) := fun i ↦
    (contDiff_apply ℝ (fun _ : V ↦ ℝ) i).comp contDiff_snd
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun i ↦ ?_)
  · refine (hp i).add (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
    by_cases hij : Γ.Adj i j
    · simp only [hij, ↓reduceIte]
      exact G.contDiff_partialY.comp (((hq i).sub (hq j)).prodMk ((hp i).sub (hp j)))
    · simp only [hij, ↓reduceIte]; exact contDiff_const
  · refine (Real.contDiff_sin.comp (hq i)).neg.sub
      (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
    by_cases hij : Γ.Adj i j
    · simp only [hij, ↓reduceIte]
      exact G.contDiff_partialX.comp (((hq i).sub (hq j)).prodMk ((hp i).sub (hp j)))
    · simp only [hij, ↓reduceIte]; exact contDiff_const

/-- The coupled-pendula vector field is locally Lipschitz on phase space. -/
theorem locallyLipschitz_vectorField (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) :
    LocallyLipschitz (vectorField Γ G κ) :=
  ((contDiff_vectorField Γ G κ).of_le (by simp)).locallyLipschitz

/-- Any orbit that passes through an equilibrium of `vectorField` is constant for all time. -/
theorem IsOrbit.eq_const_of_vectorField_eq_zero {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {G : DiffusiveInteraction} {κ : ℝ} {γ : ℝ → (V → ℝ) × (V → ℝ)}
    (hγ : IsOrbit Γ G κ γ) {t₀ : ℝ} (heq : vectorField Γ G κ (γ t₀) = 0) :
    ∀ t : ℝ, γ t = γ t₀ := by
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  intro t
  set a : ℝ := min t t₀ - 1
  set b : ℝ := max t t₀ + 1
  have ht_mem : t ∈ Set.Icc a b := ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩
  have ht₀_mem : t₀ ∈ Set.Ioo a b :=
    ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩
  have hlocOn : LocallyLipschitzOn (γ '' Set.Icc a b) (vectorField Γ G κ) :=
    (locallyLipschitz_vectorField Γ G κ).locallyLipschitzOn
  obtain ⟨K, hK⟩ := hlocOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.image hcont)
  have huniq := ODE_solution_unique_of_mem_Icc
    (v := fun _ z ↦ vectorField Γ G κ z) (s := fun _ ↦ γ '' Set.Icc a b) (K := K)
    (fun _ _ ↦ hK) ht₀_mem hcont.continuousOn (fun s _ ↦ hγ s)
    (fun s hs ↦ Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self hs))
    continuousOn_const (fun s _ ↦ by rw [heq]; exact hasDerivAt_const s (γ t₀))
    (fun _ _ ↦ Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self ht₀_mem)) rfl
  exact huniq ht_mem

/-- For coupled pendula on a finite simple graph with $\kappa \ge 0$, every orbit with energy
$H(\gamma(0)) \le 2 - |V|$ is bounded in phase space: the momenta satisfy $|p_i(t)| \le 2$ for
all $t, i$, and the positions remain within a fixed hypercube
$\prod_i [(2k_i - 1)\pi, (2k_i + 1)\pi]$. -/
theorem bounded_motion_of_hamiltonian_le (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {κ : ℝ} (hκ : 0 ≤ κ)
    {γ : ℝ → (V → ℝ) × (V → ℝ)} (hγ : IsOrbit Γ G κ γ)
    (hH₀ : hamiltonian Γ G κ (γ 0) ≤ 2 - (Fintype.card V : ℝ)) :
    Bornology.IsBounded (Set.range γ) ∧
    (∀ t : ℝ, ∀ i : V, |(γ t).2 i| ≤ 2) ∧
    (∃ k : V → ℤ, ∀ t : ℝ, ∀ i : V, |(γ t).1 i - 2 * k i * Real.pi| ≤ Real.pi) := by
  have hHt : ∀ t : ℝ, hamiltonian Γ G κ (γ t) ≤ 2 - (Fintype.card V : ℝ) := fun t ↦ by
    rw [hγ.hamiltonian_eq t]; exact hH₀
  have hp_bound : ∀ t : ℝ, ∀ i : V, |(γ t).2 i| ≤ 2 := fun t i ↦
    abs_momentum_le_two_of_hamiltonian_le Γ G hκ (hHt t) i
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hpos_bound : ∃ k : V → ℤ, ∀ t : ℝ, ∀ i : V, |(γ t).1 i - 2 * k i * Real.pi| ≤ Real.pi := by
    have hex_k : ∀ i : V, ∃ k : ℤ, |(γ 0).1 i - 2 * k * Real.pi| ≤ Real.pi := by
      intro i
      refine ⟨⌊((γ 0).1 i + Real.pi) / (2 * Real.pi)⌋, ?_⟩
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 := (le_div_iff₀ h2pi).mp (Int.floor_le (((γ 0).1 i + Real.pi) / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi).mp
        (Int.lt_floor_add_one (((γ 0).1 i + Real.pi) / (2 * Real.pi)))
      rw [abs_le]; constructor <;> linarith
    choose k hk0 using hex_k
    refine ⟨k, fun t i ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hcont_i : Continuous (fun s ↦ (γ s).1 i) := (continuous_apply i).comp hcont.fst
    have hreach : ∃ s : ℝ, ∃ m : ℤ, (γ s).1 i = (2 * m + 1 : ℝ) * Real.pi := by
      rcases le_total 0 ((γ t).1 i - 2 * k i * Real.pi) with hge | hle
      · rw [abs_of_nonneg hge] at hnot
        have hmem : (2 * (k i : ℝ) + 1) * Real.pi ∈ Set.Icc ((γ 0).1 i) ((γ t).1 i) :=
          ⟨by linarith [(abs_le.mp (hk0 i)).2], by linarith⟩
        rcases le_total 0 t with h0t | ht0
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc h0t hcont_i.continuousOn hmem
          exact ⟨s, k i, hs⟩
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hcont_i.continuousOn hmem
          exact ⟨s, k i, hs⟩
      · rw [abs_of_nonpos hle] at hnot
        have hmem : (2 * ((k i - 1 : ℤ) : ℝ) + 1) * Real.pi ∈
            Set.Icc ((γ t).1 i) ((γ 0).1 i) := by
          push_cast; exact ⟨by linarith, by linarith [(abs_le.mp (hk0 i)).1]⟩
        rcases le_total 0 t with h0t | ht0
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h0t hcont_i.continuousOn hmem
          exact ⟨s, k i - 1, hs⟩
        · obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont_i.continuousOn hmem
          exact ⟨s, k i - 1, hs⟩
    obtain ⟨s, m, hs⟩ := hreach
    have heq := (eq_facet_point_and_equilibrium_of_odd_pi Γ G hκ (hHt s) hs).2.2.2
    have hconst := hγ.eq_const_of_vectorField_eq_zero heq
    have hγt : γ t = γ 0 := by rw [hconst t, hconst 0]
    rw [hγt] at hnot
    exact not_lt.mpr (hk0 i) hnot
  obtain ⟨k, hk⟩ := hpos_bound
  refine ⟨?_, hp_bound, ⟨k, hk⟩⟩
  set R : ℝ := max 2 (Real.pi + ∑ i : V, |2 * (k i : ℝ) * Real.pi|)
  rw [Metric.isBounded_iff_subset_closedBall (0 : (V → ℝ) × (V → ℝ))]
  refine ⟨R, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_trans (by norm_num) (le_max_left _ _))]
    intro i
    have h1 : |(γ t).1 i| ≤ |(γ t).1 i - 2 * k i * Real.pi| + |2 * (k i : ℝ) * Real.pi| := by
      simpa using abs_add_le ((γ t).1 i - 2 * k i * Real.pi) (2 * (k i : ℝ) * Real.pi)
    have h2 : |2 * (k i : ℝ) * Real.pi| ≤ ∑ j : V, |2 * (k j : ℝ) * Real.pi| :=
      Finset.single_le_sum (f := fun j : V ↦ |2 * (k j : ℝ) * Real.pi|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact le_trans (le_trans h1 (add_le_add (hk t i) h2)) (le_max_right _ _)
  · rw [pi_norm_le_iff_of_nonneg (le_trans (by norm_num) (le_max_left _ _))]
    intro i
    exact le_trans (hp_bound t i) (le_max_left _ _)

end HamiltonianSystem

end Papers.arxiv_2408_02352
