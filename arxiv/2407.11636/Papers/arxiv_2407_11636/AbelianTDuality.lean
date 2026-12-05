module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bielli, Christian Ferko, Liam
   Smith, Gabriele Tartaglino-Mazzucchelli, "T-Duality and $T \overline{T}$-like Deformations of
   Sigma Models", arXiv:2407.11636 (v2), https://arxiv.org/abs/2407.11636. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Abelian T-Duality and $T\overline{T}$ Gravitational Dressing

Formalization of Section II of Bielli, Ferko, Smith, and Tartaglino-Mazzucchelli
(`arXiv:2407.11636v2`, `arxiv_v2.tex`), verified under standard
Lean axioms: 2D sigma model (`sigmaModelLagrangian`), repaired Buscher rules (`buscherMetric`,
`buscherKalbRamond`) and Case-1 disproof of literal Eq. (2c) (`arxiv_v2.tex:760–766`,
`literalBuscherKalbRamond_not_skew`, `literalBuscherKalbRamond_not_involutive`), $U(1)$ gauging
derivation (`abelianGauging_eq_buscher`), gravitational dressing and $T\overline{T}$ flow Eq. (5)
(`hasFDerivAt_dressedSigmaLagrangian_gravDressingSol`,
`hasDerivAt_dressedOnShellLagrangian_eq_neg_det_stress`), and commutativity with witness
(`generalDressed_commutes_with_abelianTDuality`, `ttbar_commutes_with_abelianTDuality`,
`exists_nondegenerate_abelianTDuality_ttbar_witness`).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2407_11636

/-! ### 1. Worldsheet Geometry and 2D Sigma Model -/

section WorldsheetSigmaModel

/-- The 2D Minkowski frame metric $\eta = \mathrm{diag}(-1, 1)$. -/
def minkowskiEta : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun a : Fin 2 ↦ if a = 0 then (-1 : ℝ) else 1)
/-- Definitional formula for `minkowskiEta`. -/
theorem minkowskiEta_def :
    minkowskiEta = Matrix.diagonal (fun a : Fin 2 ↦ if a = 0 then (-1 : ℝ) else 1) := by rfl
/-- `(0, 0)` entry of `minkowskiEta`. -/
@[simp, grind =] theorem minkowskiEta_apply_zero_zero : minkowskiEta 0 0 = -1 := by rfl
/-- `(0, 1)` entry of `minkowskiEta`. -/
@[simp, grind =] theorem minkowskiEta_apply_zero_one : minkowskiEta 0 1 = 0 := by rfl
/-- `(1, 0)` entry of `minkowskiEta`. -/
@[simp, grind =] theorem minkowskiEta_apply_one_zero : minkowskiEta 1 0 = 0 := by rfl
/-- `(1, 1)` entry of `minkowskiEta`. -/
@[simp, grind =] theorem minkowskiEta_apply_one_one : minkowskiEta 1 1 = 1 := by rfl
/-- Symmetry of `minkowskiEta`. -/
@[simp, grind =] theorem minkowskiEta_transpose : minkowskiEtaᵀ = minkowskiEta := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- `minkowskiEta` squares to the identity matrix. -/
@[simp, grind =] theorem minkowskiEta_mul_self : minkowskiEta * minkowskiEta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Determinant of `minkowskiEta` is `-1`. -/
@[simp, grind =] theorem det_minkowskiEta : minkowskiEta.det = -1 := by simp [Matrix.det_fin_two]
/-- `minkowskiEta` is its own inverse. -/
@[simp, grind =] theorem inv_minkowskiEta : minkowskiEta⁻¹ = minkowskiEta :=
  Matrix.inv_eq_right_inv minkowskiEta_mul_self

/-- The 2D Levi-Civita symbol $\varepsilon^{\mu\nu}$ with $\varepsilon^{01}=1$,
$\varepsilon^{10}=-1$. -/
def leviCivita2 (μ ν : Fin 2) : ℝ :=
  if μ = 0 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 0 then -1 else 0
/-- Definitional formula for `leviCivita2`. -/
theorem leviCivita2_def (μ ν : Fin 2) :
    leviCivita2 μ ν = if μ = 0 ∧ ν = 1 then 1 else if μ = 1 ∧ ν = 0 then -1 else 0 := by rfl
/-- Evaluation of `leviCivita2` at `(0, 0)`. -/
@[simp, grind =] theorem leviCivita2_apply_zero_zero : leviCivita2 0 0 = 0 := by rfl
/-- Evaluation of `leviCivita2` at `(0, 1)`. -/
@[simp, grind =] theorem leviCivita2_apply_zero_one : leviCivita2 0 1 = 1 := by rfl
/-- Evaluation of `leviCivita2` at `(1, 0)`. -/
@[simp, grind =] theorem leviCivita2_apply_one_zero : leviCivita2 1 0 = -1 := by rfl
/-- Evaluation of `leviCivita2` at `(1, 1)`. -/
@[simp, grind =] theorem leviCivita2_apply_one_one : leviCivita2 1 1 = 0 := by rfl
/-- Skew-symmetry of `leviCivita2`. -/
theorem leviCivita2_skew (μ ν : Fin 2) : leviCivita2 ν μ = -leviCivita2 μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp

/-- Matrix representation of `leviCivita2`. -/
def leviCivitaMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of leviCivita2
/-- Definitional formula for `leviCivitaMatrix`. -/
theorem leviCivitaMatrix_def : leviCivitaMatrix = Matrix.of leviCivita2 := by rfl
/-- Entrywise evaluation of `leviCivitaMatrix`. -/
@[simp, grind =] theorem leviCivitaMatrix_apply (μ ν : Fin 2) :
    leviCivitaMatrix μ ν = leviCivita2 μ ν := by rfl

/-- Standard coordinate basis vectors on the 2D worldsheet `ℝ × ℝ`. -/
def worldsheetBasis (μ : Fin 2) : ℝ × ℝ := if μ = 0 then (1, 0) else (0, 1)
/-- Definitional formula for `worldsheetBasis`. -/
theorem worldsheetBasis_def (μ : Fin 2) :
    worldsheetBasis μ = if μ = 0 then (1, 0) else (0, 1) := by rfl
/-- First coordinate basis vector `(1, 0)` on `ℝ × ℝ`. -/
@[simp, grind =] theorem worldsheetBasis_zero : worldsheetBasis 0 = (1, 0) := by rfl
/-- Second coordinate basis vector `(0, 1)` on `ℝ × ℝ`. -/
@[simp, grind =] theorem worldsheetBasis_one : worldsheetBasis 1 = (0, 1) := by rfl

/-- Worldsheet coordinate partial derivative $\partial_\mu u(x)$ via Fréchet derivative. -/
def partialDeriv (μ : Fin 2) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ u x (worldsheetBasis μ)
/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def (μ : Fin 2) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialDeriv μ u x = fderiv ℝ u x (worldsheetBasis μ) := by rfl

/-- Worldsheet metric $g_{\mu\nu} = (e \eta e^{\mathsf{T}})_{\mu\nu}$ induced by zweibein `e`. -/
def worldsheetMetric (e : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  e * minkowskiEta * eᵀ
/-- Definitional formula for `worldsheetMetric`. -/
theorem worldsheetMetric_def (e : Matrix (Fin 2) (Fin 2) ℝ) :
    worldsheetMetric e = e * minkowskiEta * eᵀ := by rfl
/-- Symmetry of the worldsheet metric `worldsheetMetric e`. -/
theorem isSymm_worldsheetMetric (e : Matrix (Fin 2) (Fin 2) ℝ) : (worldsheetMetric e).IsSymm := by
  rw [Matrix.IsSymm, worldsheetMetric_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, minkowskiEta_transpose, Matrix.mul_assoc]
/-- Determinant of `worldsheetMetric e`: $\det(e \eta e^{\mathsf{T}}) = -(\det e)^2$. -/
@[simp, grind =] theorem det_worldsheetMetric (e : Matrix (Fin 2) (Fin 2) ℝ) :
    (worldsheetMetric e).det = -(e.det ^ 2) := by
  rw [worldsheetMetric_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_minkowskiEta]; ring
/-- Invertibility of `e` implies invertibility of `worldsheetMetric e`. -/
theorem det_worldsheetMetric_ne_zero {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    (worldsheetMetric e).det ≠ 0 := det_worldsheetMetric e ▸ neg_ne_zero.mpr (pow_ne_zero 2 he)
/-- Symmetry of the inverse worldsheet metric `(worldsheetMetric e)⁻¹`. -/
theorem isSymm_inv_worldsheetMetric (e : Matrix (Fin 2) (Fin 2) ℝ) :
    (worldsheetMetric e)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_worldsheetMetric e).eq]

/-- Pullback metric $\Phi_{\mu\nu} = \sum_{I,J} G_{IJ}\partial_\mu \phi^I\partial_\nu \phi^J$. -/
def pullbackMetricFromDeriv {α : Type*} [Fintype α] (G : α → α → ℝ)
    (dφ : Fin 2 → α → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun μ ν ↦ ∑ I, ∑ J, G I J * dφ μ I * dφ ν J
/-- Definitional formula for `pullbackMetricFromDeriv`. -/
theorem pullbackMetricFromDeriv_def {α : Type*} [Fintype α] (G : α → α → ℝ)
    (dφ : Fin 2 → α → ℝ) : pullbackMetricFromDeriv G dφ =
      Matrix.of fun μ ν ↦ ∑ I, ∑ J, G I J * dφ μ I * dφ ν J := by rfl
/-- Entrywise evaluation of `pullbackMetricFromDeriv`. -/
@[simp, grind =] theorem pullbackMetricFromDeriv_apply {α : Type*} [Fintype α] (G : α → α → ℝ)
    (dφ : Fin 2 → α → ℝ) (μ ν : Fin 2) :
    pullbackMetricFromDeriv G dφ μ ν = ∑ I, ∑ J, G I J * dφ μ I * dφ ν J := by
  rw [pullbackMetricFromDeriv_def, Matrix.of_apply]
/-- Symmetry of `pullbackMetricFromDeriv G dφ` when `G` is symmetric. -/
theorem isSymm_pullbackMetricFromDeriv {α : Type*} [Fintype α] {G : α → α → ℝ}
    (hG : ∀ I J, G I J = G J I) (dφ : Fin 2 → α → ℝ) : (pullbackMetricFromDeriv G dφ).IsSymm := by
  ext μ ν; rw [Matrix.transpose_apply, pullbackMetricFromDeriv_apply,
    pullbackMetricFromDeriv_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ by rw [hG J I]; ring

/-- Pullback worldsheet metric $\Phi_{\mu\nu}(x)$ of target-space fields `φ`. -/
def pullbackMetric {α : Type*} [Fintype α] (G : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pullbackMetricFromDeriv G fun μ I ↦ partialDeriv μ (fun y ↦ φ y I) x
/-- Definitional formula for `pullbackMetric`. -/
theorem pullbackMetric_def {α : Type*} [Fintype α] (G : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) : pullbackMetric G φ x =
      pullbackMetricFromDeriv G fun μ I ↦ partialDeriv μ (fun y ↦ φ y I) x := by rfl
/-- Entrywise evaluation of `pullbackMetric`. -/
@[simp, grind =] theorem pullbackMetric_apply {α : Type*} [Fintype α] (G : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) (μ ν : Fin 2) : pullbackMetric G φ x μ ν =
      ∑ I, ∑ J, G I J * partialDeriv μ (fun y ↦ φ y I) x *
        partialDeriv ν (fun y ↦ φ y J) x := by
  rw [pullbackMetric_def, pullbackMetricFromDeriv_apply]
/-- Symmetry of `pullbackMetric G φ x` when `G` is symmetric. -/
theorem isSymm_pullbackMetric {α : Type*} [Fintype α] {G : α → α → ℝ}
    (hG : ∀ I J, G I J = G J I) (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) :
    (pullbackMetric G φ x).IsSymm := isSymm_pullbackMetricFromDeriv hG _

/-- Topological Kalb-Ramond term $\mathcal{T}$ from derivative values `dφ`. -/
def topologicalTermFromDeriv {α : Type*} [Fintype α] (B : α → α → ℝ) (dφ : Fin 2 → α → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ I, ∑ J, leviCivita2 μ ν * B I J * dφ μ I * dφ ν J
/-- Definitional formula for `topologicalTermFromDeriv`. -/
theorem topologicalTermFromDeriv_def {α : Type*} [Fintype α] (B : α → α → ℝ)
    (dφ : Fin 2 → α → ℝ) : topologicalTermFromDeriv B dφ =
      ∑ μ, ∑ ν, ∑ I, ∑ J, leviCivita2 μ ν * B I J * dφ μ I * dφ ν J := by rfl
/-- Topological Kalb-Ramond term $\mathcal{T}(x)$ of target-space fields `φ`. -/
def topologicalTerm {α : Type*} [Fintype α] (B : α → α → ℝ) (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) : ℝ :=
  topologicalTermFromDeriv B fun μ I ↦ partialDeriv μ (fun y ↦ φ y I) x
/-- Definitional formula for `topologicalTerm`. -/
theorem topologicalTerm_def {α : Type*} [Fintype α] (B : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) : topologicalTerm B φ x =
      topologicalTermFromDeriv B fun μ I ↦ partialDeriv μ (fun y ↦ φ y I) x := by rfl
/-- `topologicalTerm B φ x` has zero Fréchet derivative with respect to zweibein `e`. -/
theorem hasFDerivAt_topologicalTerm_const_zweibein {α : Type*} [Fintype α] (B : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) (e : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun _ : Matrix (Fin 2) (Fin 2) ℝ ↦ topologicalTerm B φ x)
      (0 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ) e := hasFDerivAt_const (topologicalTerm B φ x) e
/-- Vanishing of the Fréchet derivative of `topologicalTerm B φ x` with respect to `e`. -/
theorem fderiv_topologicalTerm_zweibein {α : Type*} [Fintype α] (B : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (x : ℝ × ℝ) (e : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ (fun _ : Matrix (Fin 2) (Fin 2) ℝ ↦ topologicalTerm B φ x) e = 0 :=
  (hasFDerivAt_topologicalTerm_const_zweibein B φ x e).fderiv

/-- Undeformed 2D sigma model Lagrangian density
$-\frac{1}{2} ((\det e)\,\mathrm{tr}(g^{-1}\Phi) + \mathcal{T})$ (Eq. (1)). -/
def sigmaModelLagrangian (e Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (e.det * ((worldsheetMetric e)⁻¹ * Φ).trace + T)
/-- Definitional formula for `sigmaModelLagrangian`. -/
theorem sigmaModelLagrangian_def (e Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    sigmaModelLagrangian e Φ T =
      -(1 / 2 : ℝ) * (e.det * ((worldsheetMetric e)⁻¹ * Φ).trace + T) := by rfl
/-- Undeformed 2D sigma model Lagrangian evaluated on fields `φ` at worldsheet point `x`. -/
def sigmaModelFieldLagrangian {α : Type*} [Fintype α] (G B : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (e : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) : ℝ :=
  sigmaModelLagrangian e (pullbackMetric G φ x) (topologicalTerm B φ x)
/-- Definitional formula for `sigmaModelFieldLagrangian`. -/
theorem sigmaModelFieldLagrangian_def {α : Type*} [Fintype α] (G B : α → α → ℝ)
    (φ : ℝ × ℝ → α → ℝ) (e : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    sigmaModelFieldLagrangian G B φ e x =
      sigmaModelLagrangian e (pullbackMetric G φ x) (topologicalTerm B φ x) := by rfl
/-- The zweibein Fréchet derivative of `sigmaModelFieldLagrangian` is independent of `B`. -/
theorem fderiv_sigmaModelFieldLagrangian_eq_zero_topological {α : Type*} [Fintype α]
    (G B : α → α → ℝ) (φ : ℝ × ℝ → α → ℝ) (e : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    fderiv ℝ (fun e' ↦ sigmaModelFieldLagrangian G B φ e' x) e =
      fderiv ℝ (fun e' ↦ sigmaModelLagrangian e' (pullbackMetric G φ x) 0) e := by
  rw [show (fun e' ↦ sigmaModelFieldLagrangian G B φ e' x) = fun e' ↦
      sigmaModelLagrangian e' (pullbackMetric G φ x) 0 + -(1 / 2 : ℝ) * topologicalTerm B φ x from
    funext fun e' ↦ by simp only [sigmaModelFieldLagrangian_def, sigmaModelLagrangian_def]; ring]
  exact fderiv_add_const _

end WorldsheetSigmaModel

/-! ### 2. Repaired Abelian Buscher Rules and Case-1 Erratum Disproof -/

section BuscherRules

/-- Abelian Buscher dual metric $\tilde{G}_{IJ}$ along shift `none` and transverse `some i`
(Eqs. (2a)–(2b)). -/
def buscherMetric {ι : Type*} (G B : Option ι → Option ι → ℝ) : Option ι → Option ι → ℝ
  | none, none => (G none none)⁻¹ | some i, none => (G none none)⁻¹ * B (some i) none
  | none, some j => (G none none)⁻¹ * B (some j) none
  | some i, some j => G (some i) (some j) -
      (G none none)⁻¹ * (G none (some i) * G none (some j) - B none (some i) * B none (some j))
/-- `(none, none)` entry of `buscherMetric`. -/
@[simp, grind =] theorem buscherMetric_none_none {ι : Type*} (G B : Option ι → Option ι → ℝ) :
    buscherMetric G B none none = (G none none)⁻¹ := by rfl
/-- `(some i, none)` entry of `buscherMetric`. -/
@[simp, grind =] theorem buscherMetric_some_none {ι : Type*} (G B : Option ι → Option ι → ℝ)
    (i : ι) : buscherMetric G B (some i) none = (G none none)⁻¹ * B (some i) none := by rfl
/-- `(none, some j)` entry of `buscherMetric`. -/
@[simp, grind =] theorem buscherMetric_none_some {ι : Type*} (G B : Option ι → Option ι → ℝ)
    (j : ι) : buscherMetric G B none (some j) = (G none none)⁻¹ * B (some j) none := by rfl
/-- `(some i, some j)` entry of `buscherMetric`. -/
@[simp, grind =] theorem buscherMetric_some_some {ι : Type*} (G B : Option ι → Option ι → ℝ)
    (i j : ι) : buscherMetric G B (some i) (some j) = G (some i) (some j) - (G none none)⁻¹ *
      (G none (some i) * G none (some j) - B none (some i) * B none (some j)) := by rfl

/-- Repaired Abelian Buscher dual 2-form $\tilde{B}_{IJ}$, correcting printed Eq. (2c) to
$B_{\hat{i}\hat{j}} - G_{\varphi\varphi}^{-1}(G_{\varphi\hat{i}}B_{\varphi\hat{j}} -
B_{\varphi\hat{i}}G_{\varphi\hat{j}})$. -/
def buscherKalbRamond {ι : Type*} (G B : Option ι → Option ι → ℝ) : Option ι → Option ι → ℝ
  | none, none => 0 | some i, none => (G none none)⁻¹ * G (some i) none
  | none, some j => -((G none none)⁻¹ * G (some j) none)
  | some i, some j => B (some i) (some j) -
      (G none none)⁻¹ * (G none (some i) * B none (some j) - B none (some i) * G none (some j))
/-- `(none, none)` entry of `buscherKalbRamond`. -/
@[simp, grind =] theorem buscherKalbRamond_none_none {ι : Type*} (G B : Option ι → Option ι → ℝ) :
    buscherKalbRamond G B none none = 0 := by rfl
/-- `(some i, none)` entry of `buscherKalbRamond`. -/
@[simp, grind =] theorem buscherKalbRamond_some_none {ι : Type*} (G B : Option ι → Option ι → ℝ)
    (i : ι) : buscherKalbRamond G B (some i) none = (G none none)⁻¹ * G (some i) none := by rfl
/-- `(none, some j)` entry of `buscherKalbRamond`. -/
@[simp, grind =] theorem buscherKalbRamond_none_some {ι : Type*} (G B : Option ι → Option ι → ℝ)
    (j : ι) : buscherKalbRamond G B none (some j) = -((G none none)⁻¹ * G (some j) none) := by rfl
/-- `(some i, some j)` entry of `buscherKalbRamond`. -/
@[simp, grind =] theorem buscherKalbRamond_some_some {ι : Type*} (G B : Option ι → Option ι → ℝ)
    (i j : ι) : buscherKalbRamond G B (some i) (some j) = B (some i) (some j) - (G none none)⁻¹ *
      (G none (some i) * B none (some j) - B none (some i) * G none (some j)) := by rfl

/-- Symmetry of `buscherMetric G B`. -/
theorem buscherMetric_symm {ι : Type*} {G B : Option ι → Option ι → ℝ}
    (hG : ∀ I J, G I J = G J I) (I J : Option ι) :
    buscherMetric G B I J = buscherMetric G B J I := by
  rcases I with _ | i <;> rcases J with _ | j <;> try rfl
  simp only [buscherMetric_some_some, hG (some i) (some j)]; ring

/-- Skew-symmetry of the repaired `buscherKalbRamond G B`. -/
theorem buscherKalbRamond_skew {ι : Type*} {G B : Option ι → Option ι → ℝ}
    (hB : ∀ I J, B I J = -B J I) (I J : Option ι) :
    buscherKalbRamond G B I J = -buscherKalbRamond G B J I := by
  rcases I with _ | i <;> rcases J with _ | j <;> try (simp; done)
  simp [hB (some i) (some j)]; ring

/-- Involutivity of `buscherMetric` under non-vanishing $G_{\varphi\varphi}$. -/
theorem buscherMetric_involutive {ι : Type*} {G B : Option ι → Option ι → ℝ}
    (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I) (hB : ∀ I J, B I J = -B J I)
    (I J : Option ι) : buscherMetric (buscherMetric G B) (buscherKalbRamond G B) I J = G I J := by
  rcases I with _ | i <;> rcases J with _ | j <;>
    simp only [buscherMetric_none_none, buscherMetric_some_none, buscherMetric_none_some,
      buscherMetric_some_some, buscherKalbRamond_some_none, buscherKalbRamond_none_some,
      inv_inv, mul_neg, neg_mul, neg_neg, hG _ none, hB _ none] <;> field_simp [hg0]
  ring

/-- Involutivity of `buscherKalbRamond` under non-vanishing $G_{\varphi\varphi}$. -/
theorem buscherKalbRamond_involutive {ι : Type*} {G B : Option ι → Option ι → ℝ}
    (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I) (hB : ∀ I J, B I J = -B J I)
    (I J : Option ι) :
    buscherKalbRamond (buscherMetric G B) (buscherKalbRamond G B) I J = B I J := by
  have hB0 : B none none = 0 := by linarith [hB none none]
  rcases I with _ | i <;> rcases J with _ | j <;>
    simp only [buscherKalbRamond_none_none, buscherKalbRamond_some_none,
      buscherKalbRamond_none_some, buscherKalbRamond_some_some, buscherMetric_none_none,
      buscherMetric_some_none, buscherMetric_none_some, hB0, hG _ none, hB _ none,
      mul_neg, neg_mul, neg_neg] <;> field_simp [hg0]
  ring

/-- Literal printed Eq. (2c) from `arxiv_v2.tex:760–766`:
$G_{\hat{i}\hat{j}} - G_{\varphi\varphi}^{-1}(G_{\varphi\hat{i}}G_{\varphi\hat{j}} -
G_{\varphi\hat{i}}B_{\varphi\hat{j}})$. -/
def literalBuscherKalbRamond {ι : Type*} (G B : Option ι → Option ι → ℝ) : Option ι → Option ι → ℝ
  | none, none => 0 | some i, none => (G none none)⁻¹ * G (some i) none
  | none, some j => -((G none none)⁻¹ * G (some j) none)
  | some i, some j => G (some i) (some j) -
      (G none none)⁻¹ * (G none (some i) * G none (some j) - G none (some i) * B none (some j))
/-- Evaluation of `literalBuscherKalbRamond` on `(some i, some j)`. -/
@[simp, grind =] theorem literalBuscherKalbRamond_some_some {ι : Type*}
    (G B : Option ι → Option ι → ℝ) (i j : ι) :
    literalBuscherKalbRamond G B (some i) (some j) = G (some i) (some j) - (G none none)⁻¹ *
      (G none (some i) * G none (some j) - G none (some i) * B none (some j)) := by rfl

private def errataMetric : Option (Fin 2) → Option (Fin 2) → ℝ
  | none, none => 1 | none, some 0 => 1 / 2 | some 0, none => 1 / 2
  | none, some 1 => 0 | some 1, none => 0 | some 0, some 0 => 2
  | some 0, some 1 => 1 / 2 | some 1, some 0 => 1 / 2 | some 1, some 1 => 3
private def errataKalbRamond : Option (Fin 2) → Option (Fin 2) → ℝ
  | none, some 0 => 1 | some 0, none => -1 | none, some 1 => 1 / 2
  | some 1, none => -1 / 2 | some 0, some 1 => 1 / 3 | some 1, some 0 => -1 / 3 | _, _ => 0
private lemma errataMetric_posDef : (Matrix.of errataMetric).PosDef := by
  refine ⟨by ext I J; fin_cases I <;> fin_cases J <;> rfl, fun x hx ↦ ?_⟩
  have hsum : (x.sum fun I xi ↦ x.sum fun J xj ↦ xi * errataMetric I J * xj) =
      (x none + x (some 0) / 2) ^ 2 + (x (some 0) + x (some 1) / 2) ^ 2 +
        (3 / 4 : ℝ) * x (some 0) ^ 2 + (11 / 4 : ℝ) * x (some 1) ^ 2 := by
    simp only [Finsupp.sum_fintype, mul_zero, zero_mul, add_zero, implies_true,
      Fintype.sum_option, Fin.sum_univ_two, Fin.isValue, errataMetric]; ring
  simp only [Matrix.of_apply, star_trivial, hsum]; by_contra hle; push Not at hle
  have h1 : x (some 1) = 0 := by
    nlinarith [sq_nonneg (x none + x (some 0) / 2),
      sq_nonneg (x (some 0) + x (some 1) / 2), sq_nonneg (x (some 0))]
  have h0 : x (some 0) = 0 := by nlinarith [sq_nonneg (x none + x (some 0) / 2), h1]
  have hn : x none = 0 := by nlinarith [h0, h1]
  exact hx <| Finsupp.ext fun | none => hn | some i => by fin_cases i <;> assumption
private lemma errataKalbRamond_skew (I J : Option (Fin 2)) :
    errataKalbRamond I J = -errataKalbRamond J I := by
  fin_cases I <;> fin_cases J <;> norm_num [errataKalbRamond]
private lemma errataKalbRamond_ne_zero : errataKalbRamond ≠ 0 := fun h ↦ by
  simpa [errataKalbRamond] using congrArg (fun f ↦ f none (some 0)) h

/-- **Case-1 disproof (skew-symmetry failure of literal Eq. (2c))**: on a positive-definite 3D
target-space `(G, B)` with `B ≠ 0`, `literalBuscherKalbRamond G B` fails skew-symmetry. -/
theorem literalBuscherKalbRamond_not_skew :
    ∃ (G B : Option (Fin 2) → Option (Fin 2) → ℝ), (Matrix.of G).PosDef ∧ G none none ≠ 0 ∧
      (∀ I J, B I J = -B J I) ∧ B ≠ 0 ∧
        ∃ I J, literalBuscherKalbRamond G B I J ≠ -literalBuscherKalbRamond G B J I :=
  ⟨errataMetric, errataKalbRamond, errataMetric_posDef, by norm_num [errataMetric],
    errataKalbRamond_skew, errataKalbRamond_ne_zero, some 0, some 1,
    by norm_num [literalBuscherKalbRamond, errataMetric, errataKalbRamond]⟩

/-- **Case-1 disproof (involution failure of literal Eq. (2c))**: on a positive-definite 3D
target-space `(G, B)` with `B ≠ 0`, applying `literalBuscherKalbRamond` twice fails. -/
theorem literalBuscherKalbRamond_not_involutive :
    ∃ (G B : Option (Fin 2) → Option (Fin 2) → ℝ), (Matrix.of G).PosDef ∧ G none none ≠ 0 ∧
      (∀ I J, B I J = -B J I) ∧ B ≠ 0 ∧ ∃ I J, literalBuscherKalbRamond (buscherMetric G B)
        (literalBuscherKalbRamond G B) I J ≠ B I J :=
  ⟨errataMetric, errataKalbRamond, errataMetric_posDef, by norm_num [errataMetric],
    errataKalbRamond_skew, errataKalbRamond_ne_zero, some 0, some 0,
    by norm_num [literalBuscherKalbRamond, buscherMetric, errataMetric, errataKalbRamond]⟩

end BuscherRules

/-! ### 3. U(1) Gauging Derivation of the Abelian Buscher Rules -/

section AbelianGauging

/-- Covariant derivative $D_\mu \phi^I$ replacing shift $\partial_\mu \varphi$ by `A μ`. -/
def gaugedDeriv {ι : Type*} (dphiTrans : Fin 2 → ι → ℝ) (A : Fin 2 → ℝ) : Fin 2 → Option ι → ℝ
  | μ, none => A μ | μ, some i => dphiTrans μ i
/-- Definitional evaluation of `gaugedDeriv` on `none`. -/
@[simp, grind =] theorem gaugedDeriv_none {ι : Type*} (dphiTrans : Fin 2 → ι → ℝ)
    (A : Fin 2 → ℝ) (μ : Fin 2) : gaugedDeriv dphiTrans A μ none = A μ := by rfl
/-- Definitional evaluation of `gaugedDeriv` on `some i`. -/
@[simp, grind =] theorem gaugedDeriv_some {ι : Type*} (dphiTrans : Fin 2 → ι → ℝ)
    (A : Fin 2 → ℝ) (μ : Fin 2) (i : ι) :
    gaugedDeriv dphiTrans A μ (some i) = dphiTrans μ i := by rfl

/-- Dual field derivatives $\partial_\mu \tilde{\phi}^I$ with shift coordinate `dphiTilde`. -/
def dualDeriv {ι : Type*} (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    Fin 2 → Option ι → ℝ | μ, none => dphiTilde μ | μ, some i => dphiTrans μ i
/-- Definitional evaluation of `dualDeriv` on `none`. -/
@[simp, grind =] theorem dualDeriv_none {ι : Type*} (dphiTrans : Fin 2 → ι → ℝ)
    (dphiTilde : Fin 2 → ℝ) (μ : Fin 2) :
    dualDeriv dphiTrans dphiTilde μ none = dphiTilde μ := by rfl
/-- Definitional evaluation of `dualDeriv` on `some i`. -/
@[simp, grind =] theorem dualDeriv_some {ι : Type*} (dphiTrans : Fin 2 → ι → ℝ)
    (dphiTilde : Fin 2 → ℝ) (μ : Fin 2) (i : ι) :
    dualDeriv dphiTrans dphiTilde μ (some i) = dphiTrans μ i := by rfl

/-- Continuous linear functional `v ↦ v ⬝ᵥ w` on `Fin 2 → ℝ`. -/
def dotVecCLM (w : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ v ⬝ᵥ w, map_add' := fun u v ↦ add_dotProduct u v w
    map_smul' := fun c v ↦ by simp [smul_dotProduct] }
/-- Pointwise evaluation of `dotVecCLM`. -/
@[simp, grind =] theorem dotVecCLM_apply (w v : Fin 2 → ℝ) : dotVecCLM w v = v ⬝ᵥ w := by rfl

/-- The $U(1)$-gauged 2D sigma model Lagrangian with gauge field `A` and Lagrange multiplier
gradient `dphiTilde`. -/
def gaugedSigmaLagrangian {ι : Type*} [Fintype ι] (G B : Option ι → Option ι → ℝ)
    (e : Matrix (Fin 2) (Fin 2) ℝ) (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) : ℝ :=
  sigmaModelLagrangian e (pullbackMetricFromDeriv G (gaugedDeriv dphiTrans A))
    (topologicalTermFromDeriv B (gaugedDeriv dphiTrans A)) +
    ∑ μ, ∑ ν, leviCivita2 μ ν * A μ * dphiTilde ν
/-- Definitional formula for `gaugedSigmaLagrangian`. -/
theorem gaugedSigmaLagrangian_def {ι : Type*} [Fintype ι] (G B : Option ι → Option ι → ℝ)
    (e : Matrix (Fin 2) (Fin 2) ℝ) (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) :
    gaugedSigmaLagrangian G B e dphiTrans dphiTilde A =
      sigmaModelLagrangian e (pullbackMetricFromDeriv G (gaugedDeriv dphiTrans A))
        (topologicalTermFromDeriv B (gaugedDeriv dphiTrans A)) +
        ∑ μ, ∑ ν, leviCivita2 μ ν * A μ * dphiTilde ν := by rfl

/-- Unique on-shell $U(1)$ gauge field solution $A^*$ obtained by integrating out `A` in
`gaugedSigmaLagrangian` for an arbitrary invertible worldsheet zweibein `e`. -/
def gaugedGaugeFieldSol {ι : Type*} [Fintype ι] (G B : Option ι → Option ι → ℝ)
    (e : Matrix (Fin 2) (Fin 2) ℝ) (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  -(G none none)⁻¹ • (fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i) + (G none none)⁻¹ •
    (leviCivitaMatrix *ᵥ ((e.det • (worldsheetMetric e)⁻¹) *ᵥ
      (fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ)))
/-- Definitional formula for `gaugedGaugeFieldSol`. -/
theorem gaugedGaugeFieldSol_def {ι : Type*} [Fintype ι] (G B : Option ι → Option ι → ℝ)
    (e : Matrix (Fin 2) (Fin 2) ℝ) (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    gaugedGaugeFieldSol G B e dphiTrans dphiTilde =
      -(G none none)⁻¹ • (fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i) + (G none none)⁻¹ •
        (leviCivitaMatrix *ᵥ ((e.det • (worldsheetMetric e)⁻¹) *ᵥ
          (fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ))) := by rfl

private lemma leviCivitaMatrix_transpose : leviCivitaMatrixᵀ = -leviCivitaMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma leviCivitaMatrix_mul_self : leviCivitaMatrix * leviCivitaMatrix = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma det_smul_inv_worldsheetMetric {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    (e.det • (worldsheetMetric e)⁻¹).det = -1 := by
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, det_worldsheetMetric,
    Ring.inverse_eq_inv]; field_simp [he]
private lemma isSymm_smul_inv_worldsheetMetric (e : Matrix (Fin 2) (Fin 2) ℝ) :
    (e.det • (worldsheetMetric e)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, (isSymm_inv_worldsheetMetric e).eq]
private lemma symm_mul_leviCivita_mul_symm {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.IsSymm) (hdet : K.det = -1) : K * leviCivitaMatrix * K = -leviCivitaMatrix := by
  have h01 : K 1 0 = K 0 1 := congrFun (congrFun hK.eq 0) 1
  have hdet' : K 0 0 * K 1 1 - K 0 1 * K 0 1 = -1 := by simpa [Matrix.det_fin_two, h01] using hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01] <;> linarith [hdet']
private lemma K_levi_K_mulVec {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.IsSymm) (hdet : K.det = -1)
    (v : Fin 2 → ℝ) : K *ᵥ (leviCivitaMatrix *ᵥ (K *ᵥ v)) = -(leviCivitaMatrix *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc K, ← Matrix.mul_assoc,
    symm_mul_leviCivita_mul_symm hK hdet, Matrix.neg_mulVec]
private lemma dotProduct_mulVec_symm {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.IsSymm)
    (v w : Fin 2 → ℝ) : (K *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (K *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]
private lemma dotProduct_mulVec_eq_sum (K : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    u ⬝ᵥ (K *ᵥ v) = ∑ μ, ∑ ν, K μ ν * (u μ * v ν) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
private lemma dot_levi_skew (v w : Fin 2 → ℝ) :
    v ⬝ᵥ (leviCivitaMatrix *ᵥ w) = -(w ⬝ᵥ (leviCivitaMatrix *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, leviCivitaMatrix_transpose,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
private lemma levi_mulVec_dot_levi {K : Matrix (Fin 2) (Fin 2) ℝ} (v w : Fin 2 → ℝ) :
    (leviCivitaMatrix *ᵥ (K *ᵥ v)) ⬝ᵥ (leviCivitaMatrix *ᵥ w) = (K *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    leviCivitaMatrix_transpose, neg_mul, leviCivitaMatrix_mul_self, neg_neg, Matrix.one_mulVec]
private lemma sum_bilinear_prod {ι : Type*} [Fintype ι] (W : Matrix (Fin 2) (Fin 2) ℝ)
    (a b : ι → ℝ) (d : Fin 2 → ι → ℝ) : (∑ μ, ∑ ν, W μ ν * ∑ i, ∑ j, a i * b j * d μ i * d ν j) =
      (fun μ ↦ ∑ i, a i * d μ i) ⬝ᵥ (W *ᵥ fun ν ↦ ∑ j, b j * d ν j) := by
  rw [dotProduct_mulVec_eq_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private lemma sum_rank2_split {ι : Type*} [Fintype ι] (W : Matrix (Fin 2) (Fin 2) ℝ)
    (C : ι → ι → ℝ) (g0 : ℝ) (a₁ b₁ a₂ b₂ : ι → ℝ) (d : Fin 2 → ι → ℝ) :
    (∑ μ, ∑ ν, W μ ν * ∑ i, ∑ j, (C i j - g0⁻¹ * (a₁ i * b₁ j - a₂ i * b₂ j)) * d μ i * d ν j) =
      (∑ μ, ∑ ν, W μ ν * ∑ i, ∑ j, C i j * d μ i * d ν j) -
        g0⁻¹ * ((fun μ ↦ ∑ i, a₁ i * d μ i) ⬝ᵥ (W *ᵥ fun ν ↦ ∑ j, b₁ j * d ν j)) +
        g0⁻¹ * ((fun μ ↦ ∑ i, a₂ i * d μ i) ⬝ᵥ (W *ᵥ fun ν ↦ ∑ j, b₂ j * d ν j)) := by
  simp_rw [show ∀ (μ ν : Fin 2) (i j : ι),
        (C i j - g0⁻¹ * (a₁ i * b₁ j - a₂ i * b₂ j)) * d μ i * d ν j =
      C i j * d μ i * d ν j - g0⁻¹ * (a₁ i * b₁ j * d μ i * d ν j) +
        g0⁻¹ * (a₂ i * b₂ j * d μ i * d ν j) from fun _ _ _ _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (W _ _) g0⁻¹,
    mul_assoc g0⁻¹, ← Finset.mul_sum, sum_bilinear_prod]
private lemma sigmaModel_quad_expansion {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) (e : Matrix (Fin 2) (Fin 2) ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (A : Fin 2 → ℝ) :
    let K := e.det • (worldsheetMetric e)⁻¹
    let P : Fin 2 → ℝ := fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i
    let Q : Fin 2 → ℝ := fun μ ↦ ∑ i, B none (some i) * dphiTrans μ i
    sigmaModelLagrangian e (pullbackMetricFromDeriv G (gaugedDeriv dphiTrans A))
        (topologicalTermFromDeriv B (gaugedDeriv dphiTrans A)) = -(1 / 2 : ℝ) *
        (G none none * (A ⬝ᵥ (K *ᵥ A)) + 2 * (A ⬝ᵥ (K *ᵥ P + leviCivitaMatrix *ᵥ Q)) +
          ∑ μ, ∑ ν, K μ ν * ∑ i, ∑ j, G (some i) (some j) * dphiTrans μ i * dphiTrans ν j +
          ∑ μ, ∑ ν, leviCivita2 μ ν *
            ∑ i, ∑ j, B (some i) (some j) * dphiTrans μ i * dphiTrans ν j) := by
  intro K P Q; have hK_eq (μ ν : Fin 2) : K ν μ = K μ ν :=
    congrFun (congrFun (isSymm_smul_inv_worldsheetMetric e).eq μ) ν
  have hB00 : B none none = 0 := by linarith [hB none none]
  rw [sigmaModelLagrangian_def]; congr 1; have hkin : e.det * ((worldsheetMetric e)⁻¹ *
      pullbackMetricFromDeriv G (gaugedDeriv dphiTrans A)).trace =
      G none none * (A ⬝ᵥ (K *ᵥ A)) + 2 * (A ⬝ᵥ (K *ᵥ P)) +
        ∑ μ, ∑ ν, K μ ν * ∑ i, ∑ j, G (some i) (some j) * dphiTrans μ i * dphiTrans ν j := by
    trans ∑ μ, ∑ ν, K μ ν * (G none none * (A μ * A ν) + A μ * P ν + P μ * A ν +
        ∑ i, ∑ j, G (some i) (some j) * dphiTrans μ i * dphiTrans ν j)
    · conv_lhs =>
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← mul_assoc, show e.det * (worldsheetMetric e)⁻¹ ν μ = K μ ν from hK_eq μ ν,
        pullbackMetricFromDeriv_apply]; congr 1
      simp_rw [Fintype.sum_option, gaugedDeriv_none, gaugedDeriv_some, hG _ none,
        Finset.sum_add_distrib, P, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm (A μ)]
      ring
    · simp_rw [mul_add, Finset.sum_add_distrib, show (∑ μ, ∑ ν, K μ ν * (P μ * A ν)) =
          A ⬝ᵥ (K *ᵥ P) by
        rw [dotProduct_mulVec_eq_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [hK_eq μ ν]; ring,
        ← dotProduct_mulVec_eq_sum K A P, show (∑ μ, ∑ ν, K μ ν * (G none none * (A μ * A ν))) =
          G none none * (A ⬝ᵥ (K *ᵥ A)) by
        rw [dotProduct_mulVec_eq_sum]; simp_rw [Finset.mul_sum, mul_left_comm (G none none)]]; ring
  have htop : topologicalTermFromDeriv B (gaugedDeriv dphiTrans A) =
      2 * (A ⬝ᵥ (leviCivitaMatrix *ᵥ Q)) + ∑ μ, ∑ ν, leviCivita2 μ ν *
        ∑ i, ∑ j, B (some i) (some j) * dphiTrans μ i * dphiTrans ν j := by
    rw [topologicalTermFromDeriv_def]
    simp_rw [Fintype.sum_option, gaugedDeriv_none, gaugedDeriv_some, hB00, hB _ none]
    simp only [zero_mul, mul_zero, zero_add, neg_mul, mul_neg, Finset.sum_add_distrib,
      Finset.mul_sum, ← mul_assoc]
    rw [show (∑ μ, ∑ ν, ∑ i, -(leviCivita2 μ ν * B none (some i) * dphiTrans μ i * A ν)) =
        ∑ μ, ∑ ν, ∑ i, leviCivita2 μ ν * B none (some i) * A μ * dphiTrans ν i by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [leviCivita2_skew μ ν]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      show (∑ μ, ∑ ν, ∑ i, leviCivita2 μ ν * B none (some i) * A μ * dphiTrans ν i) =
        A ⬝ᵥ (leviCivitaMatrix *ᵥ Q) by
      rw [dotProduct_mulVec_eq_sum]; simp_rw [Q, Finset.mul_sum, leviCivitaMatrix_apply]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun i _ ↦ by ring]; ring
  rw [hkin, htop, dotProduct_add]; ring
private lemma gaugedSigmaLagrangian_eq_quad {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) (e : Matrix (Fin 2) (Fin 2) ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) :
    gaugedSigmaLagrangian G B e dphiTrans dphiTilde A = -(1 / 2 : ℝ) *
      (G none none * (A ⬝ᵥ ((e.det • (worldsheetMetric e)⁻¹) *ᵥ A)) +
        2 * (A ⬝ᵥ ((e.det • (worldsheetMetric e)⁻¹) *ᵥ
            (fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i) +
          leviCivitaMatrix *ᵥ (fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ))) +
        ∑ μ, ∑ ν, (e.det • (worldsheetMetric e)⁻¹) μ ν *
          ∑ i, ∑ j, G (some i) (some j) * dphiTrans μ i * dphiTrans ν j +
        ∑ μ, ∑ ν, leviCivita2 μ ν *
          ∑ i, ∑ j, B (some i) (some j) * dphiTrans μ i * dphiTrans ν j) := by
  rw [gaugedSigmaLagrangian_def, sigmaModel_quad_expansion hG hB e dphiTrans A,
    show (∑ μ, ∑ ν, leviCivita2 μ ν * A μ * dphiTilde ν) = A ⬝ᵥ (leviCivitaMatrix *ᵥ dphiTilde) by
      rw [dotProduct_mulVec_eq_sum]; simp_rw [leviCivitaMatrix_apply]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring,
    show (fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ) =
      (fun μ ↦ ∑ i, B none (some i) * dphiTrans μ i) - dphiTilde from rfl,
    Matrix.mulVec_sub, dotProduct_add, dotProduct_add, dotProduct_sub]; ring
private lemma hasFDerivAt_dotProduct_symm (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.IsSymm)
    (A : Fin 2 → ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ x ⬝ᵥ (K *ᵥ x)) ((2 : ℝ) • dotVecCLM (K *ᵥ A)) A := by
  rw [show (fun x : Fin 2 → ℝ ↦ x ⬝ᵥ (K *ᵥ x)) =
      fun x ↦ x 0 * dotVecCLM (K 0) x + x 1 * dotVecCLM (K 1) x from
    funext fun x ↦ by simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have hp (μ : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) μ).hasFDerivAt (x := A)
  have hK01 : K 1 0 = K 0 1 := congrFun (congrFun hK.eq 0) 1
  refine (((hp 0).mul (dotVecCLM (K 0)).hasFDerivAt).add
    ((hp 1).mul (dotVecCLM (K 1)).hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hK01]; ring

/-- Fréchet derivative of `gaugedSigmaLagrangian` with respect to gauge field `A`. -/
theorem hasFDerivAt_gaugedSigmaLagrangian {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) (e : Matrix (Fin 2) (Fin 2) ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) :
    HasFDerivAt (gaugedSigmaLagrangian G B e dphiTrans dphiTilde)
      ((-1 : ℝ) • dotVecCLM (G none none • ((e.det • (worldsheetMetric e)⁻¹) *ᵥ A) +
        ((e.det • (worldsheetMetric e)⁻¹) *ᵥ (fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i) +
          leviCivitaMatrix *ᵥ
            (fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ)))) A := by
  let K := e.det • (worldsheetMetric e)⁻¹
  let V := K *ᵥ (fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i) +
    leviCivitaMatrix *ᵥ (fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ)
  let C : ℝ := ∑ μ, ∑ ν, K μ ν * ∑ i, ∑ j, G (some i) (some j) * dphiTrans μ i * dphiTrans ν j +
    ∑ μ, ∑ ν, leviCivita2 μ ν * ∑ i, ∑ j, B (some i) (some j) * dphiTrans μ i * dphiTrans ν j
  rw [show gaugedSigmaLagrangian G B e dphiTrans dphiTilde =
      fun x ↦ -(1 / 2 : ℝ) * (G none none * (x ⬝ᵥ (K *ᵥ x)) + 2 * (x ⬝ᵥ V) + C) from
    funext fun x ↦ by rw [gaugedSigmaLagrangian_eq_quad hG hB]; dsimp only [K, V, C]; ring]
  refine (((((hasFDerivAt_dotProduct_symm K (isSymm_smul_inv_worldsheetMetric e) A).const_mul
    (G none none)).add (((dotVecCLM V).hasFDerivAt (x := A)).const_mul (2 : ℝ))).add_const
    C).const_mul (-(1 / 2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  dsimp only [K, V]
  simp only [smul_apply, add_apply, dotVecCLM_apply, smul_eq_mul, dotProduct_add, dotProduct_smul]
  ring

/-- Stationarity of `gaugedSigmaLagrangian` wrt `A` holds iff `A = gaugedGaugeFieldSol`. -/
theorem fderiv_gaugedSigmaLagrangian_eq_zero_iff {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) :
    fderiv ℝ (gaugedSigmaLagrangian G B e dphiTrans dphiTilde) A = 0 ↔
      A = gaugedGaugeFieldSol G B e dphiTrans dphiTilde := by
  let K := e.det • (worldsheetMetric e)⁻¹
  let W : Fin 2 → ℝ := fun μ ↦ (∑ i, B none (some i) * dphiTrans μ i) - dphiTilde μ
  let V := K *ᵥ (fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i) + leviCivitaMatrix *ᵥ W
  have hK : K.IsSymm := isSymm_smul_inv_worldsheetMetric e
  have hdetK : K.det = -1 := det_smul_inv_worldsheetMetric he
  rw [(hasFDerivAt_gaugedSigmaLagrangian hG hB e dphiTrans dphiTilde A).fderiv]
  have hKAstar : G none none • (K *ᵥ gaugedGaugeFieldSol G B e dphiTrans dphiTilde) + V = 0 := by
    rw [gaugedGaugeFieldSol_def]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, neg_smul, Matrix.mulVec_neg, smul_add,
      smul_neg, smul_smul, mul_inv_cancel₀ hg0, one_smul]
    rw [K_levi_K_mulVec hK hdetK]; ext μ; simp [V, W]; ring
  refine ⟨fun hzero ↦ ?_, fun hA ↦ ?_⟩
  · have hu0 : (G none none • (K *ᵥ A) + V) ⬝ᵥ (G none none • (K *ᵥ A) + V) = 0 := by
      simpa only [smul_apply, dotVecCLM_apply, smul_eq_mul, zero_apply, neg_one_mul, neg_eq_zero,
        K, V, W] using congrArg
          (fun f : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ f (G none none • (K *ᵥ A) + V)) hzero
    have hu : G none none • (K *ᵥ A) + V = 0 := funext fun μ ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ sq_nonneg _).mp
        (by simpa only [dotProduct, sq] using hu0) μ (Finset.mem_univ μ)
    have hKdiff : K *ᵥ (A - gaugedGaugeFieldSol G B e dphiTrans dphiTilde) = 0 :=
      (smul_eq_zero_iff_right hg0).mp <| by rw [Matrix.mulVec_sub, smul_sub,
        eq_neg_of_add_eq_zero_left hu, eq_neg_of_add_eq_zero_left hKAstar, sub_self]
    have hinv : IsUnit K.det := isUnit_iff_ne_zero.mpr (by rw [hdetK]; norm_num)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hinv, sub_eq_zero] using
      congrArg (K⁻¹ *ᵥ ·) hKdiff
  · rw [hA]; ext h; simp only [smul_apply, dotVecCLM_apply, smul_eq_mul, zero_apply]
    change (-1 : ℝ) * (h ⬝ᵥ (G none none • (K *ᵥ gaugedGaugeFieldSol G B e dphiTrans dphiTilde) +
      V)) = 0
    rw [hKAstar, dotProduct_zero, mul_zero]

/-- **$U(1)$ gauging equivalence (`Eqs. (1)-(2)`)**: integrating out `A` gives the Buscher
dual. -/
theorem abelianGauging_eq_buscher {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    gaugedSigmaLagrangian G B e dphiTrans dphiTilde
        (gaugedGaugeFieldSol G B e dphiTrans dphiTilde) = sigmaModelLagrangian e
        (pullbackMetricFromDeriv (buscherMetric G B) (dualDeriv dphiTrans dphiTilde))
        (topologicalTermFromDeriv (buscherKalbRamond G B) (dualDeriv dphiTrans dphiTilde)) := by
  let g0 := G none none; let K := e.det • (worldsheetMetric e)⁻¹
  let P : Fin 2 → ℝ := fun μ ↦ ∑ i, G none (some i) * dphiTrans μ i
  let Q : Fin 2 → ℝ := fun μ ↦ ∑ i, B none (some i) * dphiTrans μ i
  let W : Fin 2 → ℝ := fun μ ↦ Q μ - dphiTilde μ
  let Astar := gaugedGaugeFieldSol G B e dphiTrans dphiTilde; have hg0' : g0 ≠ 0 := hg0
  have hK : K.IsSymm := isSymm_smul_inv_worldsheetMetric e
  have hdetK : K.det = -1 := det_smul_inv_worldsheetMetric he
  have hquad_A : g0 * (Astar ⬝ᵥ (K *ᵥ Astar)) + 2 * (Astar ⬝ᵥ (K *ᵥ P + leviCivitaMatrix *ᵥ W)) =
      -(g0⁻¹ * (P ⬝ᵥ (K *ᵥ P))) - 2 * (g0⁻¹ * (P ⬝ᵥ (leviCivitaMatrix *ᵥ W))) +
        g0⁻¹ * (W ⬝ᵥ (K *ᵥ W)) := by
    have hA_eq : Astar = -(g0⁻¹ • P) + g0⁻¹ • (leviCivitaMatrix *ᵥ (K *ᵥ W)) := by
      dsimp only [Astar]; rw [gaugedGaugeFieldSol_def, neg_smul]
    have h1 : g0 * (Astar ⬝ᵥ (K *ᵥ Astar)) = -(Astar ⬝ᵥ (K *ᵥ P + leviCivitaMatrix *ᵥ W)) := by
      rw [← smul_eq_mul, ← dotProduct_smul, show g0 • (K *ᵥ Astar) =
          -(K *ᵥ P + leviCivitaMatrix *ᵥ W) by
        simp only [hA_eq, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
          smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hg0', one_smul]
        rw [K_levi_K_mulVec hK hdetK, neg_add], dotProduct_neg]
    rw [h1, show -(Astar ⬝ᵥ _) + 2 * (Astar ⬝ᵥ (K *ᵥ P + leviCivitaMatrix *ᵥ W)) =
        Astar ⬝ᵥ (K *ᵥ P + leviCivitaMatrix *ᵥ W) by ring, hA_eq]
    simp only [add_dotProduct, neg_dotProduct, smul_dotProduct, dotProduct_add, smul_eq_mul]
    rw [show (leviCivitaMatrix *ᵥ (K *ᵥ W)) ⬝ᵥ (K *ᵥ P) = -(P ⬝ᵥ (leviCivitaMatrix *ᵥ W)) by
        rw [dotProduct_comm _ (K *ᵥ P), dotProduct_mulVec_symm hK, K_levi_K_mulVec hK hdetK,
          dotProduct_neg], levi_mulVec_dot_levi, dotProduct_comm (K *ᵥ W) W]; ring
  rw [gaugedSigmaLagrangian_eq_quad hG hB e dphiTrans dphiTilde Astar]
  have hdual := sigmaModel_quad_expansion (buscherMetric_symm (B := B) hG)
    (buscherKalbRamond_skew (G := G) hB) e dphiTrans dphiTilde
  rw [show gaugedDeriv dphiTrans dphiTilde = dualDeriv dphiTrans dphiTilde by
    ext μ I; cases I <;> rfl] at hdual
  rw [hdual]; dsimp only [g0, K, P, Q, W, Astar] at hquad_A; rw [hquad_A]; congr 1
  have hP_K : (fun μ ↦ ∑ i, buscherMetric G B none (some i) * dphiTrans μ i) = -(g0⁻¹ • Q) := by
    ext μ; simp [buscherMetric_none_some, hB _ none, Q, g0, Finset.mul_sum]; ring
  have hB_K : (fun μ ↦ ∑ i, buscherKalbRamond G B none (some i) * dphiTrans μ i) =
      -(g0⁻¹ • P) := by
    ext μ; simp [buscherKalbRamond_none_some, hG _ none, P, g0, Finset.mul_sum]; ring
  have hK_ii : (∑ μ, ∑ ν, K μ ν * ∑ i, ∑ j,
        buscherMetric G B (some i) (some j) * dphiTrans μ i * dphiTrans ν j) =
      (∑ μ, ∑ ν, K μ ν * ∑ i, ∑ j, G (some i) (some j) * dphiTrans μ i * dphiTrans ν j) -
        g0⁻¹ * (P ⬝ᵥ (K *ᵥ P)) + g0⁻¹ * (Q ⬝ᵥ (K *ᵥ Q)) := by
    simpa only [buscherMetric_some_some] using sum_rank2_split K (fun i j ↦ G (some i) (some j))
      g0 (G none <| some ·) (G none <| some ·) (B none <| some ·) (B none <| some ·) dphiTrans
  have hB_ii : (∑ μ, ∑ ν, leviCivita2 μ ν * ∑ i, ∑ j,
        buscherKalbRamond G B (some i) (some j) * dphiTrans μ i * dphiTrans ν j) =
      (∑ μ, ∑ ν, leviCivita2 μ ν * ∑ i, ∑ j,
          B (some i) (some j) * dphiTrans μ i * dphiTrans ν j) -
        2 * (g0⁻¹ * (P ⬝ᵥ (leviCivitaMatrix *ᵥ Q))) := by
    have h := sum_rank2_split leviCivitaMatrix (fun i j ↦ B (some i) (some j)) g0
      (G none <| some ·) (B none <| some ·) (B none <| some ·) (G none <| some ·) dphiTrans
    dsimp only [g0] at h; simp only [buscherKalbRamond_some_some, leviCivitaMatrix_apply] at h ⊢
    rw [h, dot_levi_skew Q P]; ring
  have hWK : W ⬝ᵥ (K *ᵥ W) =
      Q ⬝ᵥ (K *ᵥ Q) - 2 * (dphiTilde ⬝ᵥ (K *ᵥ Q)) + dphiTilde ⬝ᵥ (K *ᵥ dphiTilde) := by
    rw [show W = Q - dphiTilde from rfl, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, ← dotProduct_mulVec_symm hK Q dphiTilde, dotProduct_comm _ dphiTilde]; ring
  dsimp only [g0, K, P, Q, W] at hP_K hB_K hK_ii hB_ii hWK
  rw [hP_K, hB_K, hK_ii, hB_ii, hWK, show (fun μ ↦ ∑ i, B none (some i) * dphiTrans μ i -
      dphiTilde μ) = (fun μ ↦ ∑ i, B none (some i) * dphiTrans μ i) - dphiTilde from rfl,
    Matrix.mulVec_sub, dotProduct_sub]
  simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_add, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, buscherMetric_none_none]; rw [dot_levi_skew dphiTilde P]; ring

/-- Field-level version of `abelianGauging_eq_buscher` at worldsheet point `x`. -/
theorem abelianGauging_field_eq_buscher {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0)
    (φ : ℝ × ℝ → Option ι → ℝ) (φTilde : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    let dphiTrans : Fin 2 → ι → ℝ := fun μ i ↦ partialDeriv μ (fun y ↦ φ y (some i)) x
    let dphiTilde : Fin 2 → ℝ := fun μ ↦ partialDeriv μ φTilde x
    gaugedSigmaLagrangian G B e dphiTrans dphiTilde
        (gaugedGaugeFieldSol G B e dphiTrans dphiTilde) = sigmaModelLagrangian e
        (pullbackMetricFromDeriv (buscherMetric G B) (dualDeriv dphiTrans dphiTilde))
        (topologicalTermFromDeriv (buscherKalbRamond G B) (dualDeriv dphiTrans dphiTilde)) :=
  abelianGauging_eq_buscher hg0 hG hB he _ _

end AbelianGauging

/-! ### 4. Gravitational Dressing, On-Shell Branches, and $T\overline{T}$ Flow -/

section GravitationalDressing

/-- Gravitational dressing $\mathcal{L}_G = \frac{1}{2\lambda}\varepsilon^{\mu\nu}
\varepsilon_{ab}(e_\mu{}^a - f_\mu{}^a)(e_\nu{}^b - f_\nu{}^b)$ (Eq. (4)). -/
def gravDressingLagrangian (lam : ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (1 / (2 * lam)) *
    ∑ μ, ∑ ν, ∑ a, ∑ b, leviCivita2 μ ν * leviCivita2 a b * (e μ a - f μ a) * (e ν b - f ν b)
/-- Definitional formula for `gravDressingLagrangian`. -/
theorem gravDressingLagrangian_def (lam : ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) :
    gravDressingLagrangian lam e f = (1 / (2 * lam)) * ∑ μ, ∑ ν, ∑ a, ∑ b,
      leviCivita2 μ ν * leviCivita2 a b * (e μ a - f μ a) * (e ν b - f ν b) := by rfl

/-- Exact determinant identity `gravDressingLagrangian lam e f = lam⁻¹ * (e - f).det`. -/
theorem gravDressingLagrangian_eq_det (lam : ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) :
    gravDressingLagrangian lam e f = lam⁻¹ * (e - f).det := by
  rw [gravDressingLagrangian_def, show (∑ μ, ∑ ν, ∑ a, ∑ b,
      leviCivita2 μ ν * leviCivita2 a b * (e μ a - f μ a) * (e ν b - f ν b)) = 2 * (e - f).det by
    simp [Fin.sum_univ_two, Matrix.det_fin_two]; ring]; ring

/-- The $T\overline{T}$ gravitationally dressed sigma model Lagrangian density (Eq. (3)). -/
def dressedSigmaLagrangian (lam : ℝ) (e f Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ :=
  sigmaModelLagrangian e Φ T + gravDressingLagrangian lam e f
/-- Definitional formula for `dressedSigmaLagrangian`. -/
theorem dressedSigmaLagrangian_def (lam : ℝ) (e f Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    dressedSigmaLagrangian lam e f Φ T =
      sigmaModelLagrangian e Φ T + gravDressingLagrangian lam e f := by rfl

/-- Discriminant factor $(\det \gamma)^{-1}\det(\gamma + 2\lambda \Phi)$ in Eq. (6). -/
def gammaDisc (lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((worldsheetMetric f).det)⁻¹ * (worldsheetMetric f + (2 * lam) • Φ).det
/-- Definitional formula for `gammaDisc`. -/
theorem gammaDisc_def (lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) : gammaDisc lam f Φ =
      ((worldsheetMetric f).det)⁻¹ * (worldsheetMetric f + (2 * lam) • Φ).det := by rfl

/-- Equivalent determinant `(1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)).det`
for `f.det ≠ 0`. -/
theorem gammaDisc_eq_det_one_add {lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ} (hf : f.det ≠ 0) :
    gammaDisc lam f Φ = (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)).det := by
  have hg := isUnit_iff_ne_zero.mpr (det_worldsheetMetric_ne_zero hf)
  rw [gammaDisc_def, show worldsheetMetric f + (2 * lam) • Φ =
      worldsheetMetric f * (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)) by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hg, Matrix.one_mul],
    Matrix.det_mul, ← mul_assoc, inv_mul_cancel₀ (det_worldsheetMetric_ne_zero hf), one_mul]

/-- Closed-form zweibein branch solution $e^*_\pm$ from Eq. (6), parameterized by sign `s`. -/
def gravDressingSol (s lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • f + (s / (2 * Real.sqrt (gammaDisc lam f Φ))) •
      (f + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹ * f))
/-- Definitional formula for `gravDressingSol`. -/
theorem gravDressingSol_def (s lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    gravDressingSol s lam f Φ = (1 / 2 : ℝ) • f + (s / (2 * Real.sqrt (gammaDisc lam f Φ))) •
        (f + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹ * f)) := by rfl

private lemma inv_worldsheetMetric_mul {f : Matrix (Fin 2) (Fin 2) ℝ} (hf : f.det ≠ 0) :
    (worldsheetMetric f)⁻¹ * f = (f⁻¹)ᵀ * minkowskiEta := by
  have hg := isUnit_iff_ne_zero.mpr (det_worldsheetMetric_ne_zero hf)
  have hft : IsUnit fᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hf
  nth_rw 2 [← show worldsheetMetric f * ((f⁻¹)ᵀ * minkowskiEta) = f by
    rw [worldsheetMetric_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc fᵀ,
      Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv _ hft, Matrix.one_mul,
      minkowskiEta_mul_self, Matrix.mul_one]]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hg, Matrix.one_mul]

/-- Index form $f_\mu{}^a + 2\lambda \Phi_{\mu\nu}(f^{-1})^{\mathsf{T}\nu b}\eta_{ba}$ (Eq. 6). -/
theorem gravDressingSol_apply {s lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ} (hf : f.det ≠ 0) :
    gravDressingSol s lam f Φ = (1 / 2 : ℝ) • f + (s / (2 * Real.sqrt (gammaDisc lam f Φ))) •
        (f + (2 * lam) • (Φ * (f⁻¹)ᵀ * minkowskiEta)) := by
  rw [gravDressingSol_def, Matrix.mul_assoc Φ _ f, inv_worldsheetMetric_mul hf, ← Matrix.mul_assoc]

private lemma adjugate_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.adjugate = M.trace • 1 - M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
private lemma cayley_hamilton_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * M = M.trace • M - M.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
private lemma det_smul_one_add_smul_fin_two (a b : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (a • 1 + b • M).det = a ^ 2 + a * b * M.trace + b ^ 2 * M.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.trace_fin_two]; norm_num; ring
private lemma det_one_add_smul_fin_two (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + c • M).det = 1 + c * M.trace + c ^ 2 * M.det := by
  simpa using det_smul_one_add_smul_fin_two 1 c M
private lemma trace_one_add_smul_fin_two (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + c • M).trace = 2 + c * M.trace := by simp
private lemma det_one_add_mul_inv_eq_gammaDisc {lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hf : f.det ≠ 0) :
    (1 + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹)).det = gammaDisc lam f Φ := by
  rw [gammaDisc_eq_det_one_add hf, det_one_add_smul_fin_two, det_one_add_smul_fin_two,
    Matrix.trace_mul_comm Φ, Matrix.det_mul, Matrix.det_mul, mul_comm Φ.det]
private def gravDressingFactor (s lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1 +
  (s / (2 * Real.sqrt (gammaDisc lam f Φ))) • (1 + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹))
private lemma gravDressingSol_eq_factor_mul (s lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    gravDressingSol s lam f Φ = gravDressingFactor s lam f Φ * f := by
  rw [gravDressingSol_def, gravDressingFactor, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
private lemma gravDressingFactor_eq {s lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hD : 0 < gammaDisc lam f Φ) :
    gravDressingFactor s lam f Φ = (1 / (2 * Real.sqrt (gammaDisc lam f Φ))) •
      (Real.sqrt (gammaDisc lam f Φ) • 1 + s • (1 + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹))) := by
  have hrt : Real.sqrt (gammaDisc lam f Φ) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  ext i j; simp only [gravDressingFactor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hrt]
private lemma det_gravDressingFactor {s lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : s = 1 ∨ s = -1) (hf : f.det ≠ 0) (hD : 0 < gammaDisc lam f Φ) :
    (gravDressingFactor s lam f Φ).det = (2 * Real.sqrt (gammaDisc lam f Φ) +
        s * (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)).trace) /
        (4 * Real.sqrt (gammaDisc lam f Φ)) := by
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [gravDressingFactor, det_smul_one_add_smul_fin_two, trace_one_add_smul_fin_two,
    Matrix.trace_mul_comm Φ, ← trace_one_add_smul_fin_two, det_one_add_mul_inv_eq_gammaDisc hf]
  simp_rw [div_pow, hsq, mul_pow, Real.sq_sqrt hD.le]
  field_simp [ne_of_gt hD, ne_of_gt (Real.sqrt_pos.mpr hD)]; ring

/-- Closed-form determinant of the branch solution `gravDressingSol s lam f Φ`. -/
theorem det_gravDressingSol {s lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : s = 1 ∨ s = -1) (hf : f.det ≠ 0) (hD : 0 < gammaDisc lam f Φ) :
    (gravDressingSol s lam f Φ).det = ((2 * Real.sqrt (gammaDisc lam f Φ) +
        s * (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)).trace) /
        (4 * Real.sqrt (gammaDisc lam f Φ))) * f.det := by
  rw [gravDressingSol_eq_factor_mul, Matrix.det_mul, det_gravDressingFactor hs hf hD]
/-- Necessary and sufficient condition for invertibility of `gravDressingSol s lam f Φ`. -/
theorem det_gravDressingSol_ne_zero_iff {s lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : s = 1 ∨ s = -1) (hf : f.det ≠ 0) (hD : 0 < gammaDisc lam f Φ) :
    (gravDressingSol s lam f Φ).det ≠ 0 ↔ 2 * Real.sqrt (gammaDisc lam f Φ) +
        s * (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)).trace ≠ 0 := by
  rw [det_gravDressingSol hs hf hD, mul_ne_zero_iff, div_ne_zero_iff]
  exact ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, by positivity⟩, hf⟩⟩
/-- Automatic invertibility of $e^*_+$ when `0 < gammaDisc` and `2√D + tr(1 + 2λ γ⁻¹ Φ) ≠ 0`. -/
theorem det_gravDressingSol_posBranch_ne_zero {lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hf : f.det ≠ 0) (hD : 0 < gammaDisc lam f Φ) (htr : 2 * Real.sqrt (gammaDisc lam f Φ) +
      (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ)).trace ≠ 0) :
    (gravDressingSol 1 lam f Φ).det ≠ 0 := by
  rw [det_gravDressingSol_ne_zero_iff (Or.inl rfl) hf hD, one_mul]; exact htr

/-- For invertible `f` and any `Φ`, near `λ = 0` we have `0 < gammaDisc` and `(e^*_+).det ≠ 0`. -/
theorem exists_pos_det_gravDressingSol_near_zero (f Φ : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : f.det ≠ 0) :
    ∃ δ > 0, ∀ lam, |lam| < δ → 0 < gammaDisc lam f Φ ∧ (gravDressingSol 1 lam f Φ).det ≠ 0 := by
  let X := (worldsheetMetric f)⁻¹ * Φ; let C : ℝ := |X.trace| + |X.det| + 1
  refine ⟨1 / (8 * C), by positivity, fun lam hlam ↦ ?_⟩
  have h8C : |lam| * (8 * (|X.trace| + |X.det| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hlam
  have h1 : 2 * |lam| ≤ 1 / 4 := by
    nlinarith [abs_nonneg lam, abs_nonneg X.trace, abs_nonneg X.det]
  have htr_abs : |(2 * lam) * X.trace| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg lam, abs_nonneg X.det]
  have hdet_abs : |(2 * lam) ^ 2 * X.det| ≤ 1 / 16 := by
    rw [abs_mul, abs_pow, abs_mul, abs_two]; have h2 : 2 * |lam| * |X.det| ≤ 1 / 4 := by
      nlinarith [abs_nonneg lam, abs_nonneg X.trace, abs_nonneg X.det]
    linarith [mul_le_mul h1 h2 (by positivity) (by norm_num)]
  have hD : 0 < gammaDisc lam f Φ := by
    rw [gammaDisc_eq_det_one_add hf, det_one_add_smul_fin_two]
    linarith [neg_abs_le ((2 * lam) * X.trace), neg_abs_le ((2 * lam) ^ 2 * X.det)]
  exact ⟨hD, det_gravDressingSol_posBranch_ne_zero hf hD (by
    rw [trace_one_add_smul_fin_two]
    linarith [neg_abs_le ((2 * lam) * X.trace), Real.sqrt_pos.mpr hD])⟩

/-- Continuous linear functional `H ↦ (A * H).trace` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def matrixTraceCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  { toFun := fun H ↦ (A * H).trace
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl
    cont := (continuous_const.matrix_mul continuous_id).matrix_trace }
/-- Evaluation of `matrixTraceCLM`. -/
@[simp, grind =] theorem matrixTraceCLM_apply (A H : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixTraceCLM A H = (A * H).trace := by rfl

private def worldsheetMetricFDeriv (e : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  { toFun := fun H ↦ e * minkowskiEta * Hᵀ + H * minkowskiEta * eᵀ
    map_add' := fun X Y ↦ by simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel
    map_smul' := fun c X ↦ by
      simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
        smul_add]
    cont := (continuous_const.matrix_mul continuous_id.matrix_transpose).add
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const) }
private lemma hasFDerivAt_worldsheetMetric (e : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt worldsheetMetric (worldsheetMetricFDeriv e) e := by
  let L1 := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip minkowskiEta
  let L2 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul, cont := continuous_id.matrix_transpose }
  exact ((L1.hasFDerivAt (x := e)).mul' (L2.hasFDerivAt (x := e))).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)
private lemma worldsheetMetricFDeriv_eq {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0)
    (H : Matrix (Fin 2) (Fin 2) ℝ) : worldsheetMetricFDeriv e H =
      (H * e⁻¹) * worldsheetMetric e + ((H * e⁻¹) * worldsheetMetric e)ᵀ := by
  have hZe : (H * e⁻¹) * e = H := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he), Matrix.mul_one]
  have h1 : H * minkowskiEta * eᵀ = (H * e⁻¹) * worldsheetMetric e := by
    nth_rw 1 [← hZe]; rw [worldsheetMetric_def]; simp only [Matrix.mul_assoc]
  change e * minkowskiEta * Hᵀ + H * minkowskiEta * eᵀ = _
  rw [← h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    minkowskiEta_transpose, Matrix.mul_assoc, add_comm]
private lemma hasFDerivAt_det_inv {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) :
    HasFDerivAt (fun e' : Matrix (Fin 2) (Fin 2) ℝ ↦ (e'.det)⁻¹)
      ((-(e.det)⁻¹) • matrixTraceCLM e⁻¹) e := by
  refine ((hasDerivAt_inv he).comp_hasFDerivAt e
    (Matrix.differentiable_det e).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change -(e.det ^ 2)⁻¹ * fderiv ℝ Matrix.det e H = -(e.det)⁻¹ * (e⁻¹ * H).trace
  rw [Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr he) H]; field_simp [he]
private lemma trace_adjugate_mul (X Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    (X.adjugate * Φ).trace = X.trace * Φ.trace - (X * Φ).trace := by
  simp only [adjugate_fin_two_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
private lemma trace_symm_mul_add_transpose {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : (S * (X + Xᵀ)).trace = 2 * (S * X).trace := by
  rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.trace_transpose (S * Xᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq, Matrix.trace_mul_comm]; ring
private def adjugateTraceCLM (Φ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  Φ.trace • matrixTraceCLM 1 - matrixTraceCLM Φ
private lemma adjugateTraceCLM_apply (Φ M : Matrix (Fin 2) (Fin 2) ℝ) :
    adjugateTraceCLM Φ M = (M.adjugate * Φ).trace := by
  change Φ.trace * (1 * M).trace - (Φ * M).trace = (M.adjugate * Φ).trace
  rw [Matrix.one_mul, trace_adjugate_mul, Matrix.trace_mul_comm Φ M, mul_comm M.trace]
private lemma sigmaModelLagrangian_eq_adjugate (e Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    sigmaModelLagrangian e Φ T = (1 / 2 : ℝ) *
      ((e.det)⁻¹ * ((worldsheetMetric e).adjugate * Φ).trace) - (1 / 2 : ℝ) * T := by
  rw [sigmaModelLagrangian_def]; by_cases he : e.det = 0
  · rw [he, Matrix.nonsing_inv_apply_not_isUnit _ (by rw [det_worldsheetMetric, he]; simp),
      Matrix.zero_mul, Matrix.trace_zero, inv_zero]; ring
  · rw [Matrix.inv_def, Ring.inverse_eq_inv, det_worldsheetMetric, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]; field_simp [he]; ring

/-- Fréchet derivative of `sigmaModelLagrangian e Φ T` with respect to invertible zweibein `e`. -/
theorem hasFDerivAt_sigmaModelLagrangian {e Φ : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0)
    (hΦ : Φ.IsSymm) (T : ℝ) : HasFDerivAt (fun e' ↦ sigmaModelLagrangian e' Φ T)
      (matrixTraceCLM (e.det • (e⁻¹ * Φ * (worldsheetMetric e)⁻¹ -
        ((1 / 2 : ℝ) * ((worldsheetMetric e)⁻¹ * Φ).trace) • e⁻¹))) e := by
  rw [show (fun e' ↦ sigmaModelLagrangian e' Φ T) = fun e' ↦
      (1 / 2 : ℝ) * ((e'.det)⁻¹ * adjugateTraceCLM Φ (worldsheetMetric e')) - (1 / 2 : ℝ) * T from
    funext fun e' ↦ by rw [sigmaModelLagrangian_eq_adjugate, adjugateTraceCLM_apply]]
  refine ((((hasFDerivAt_det_inv he).mul ((adjugateTraceCLM Φ).hasFDerivAt.comp e
      (hasFDerivAt_worldsheetMetric e))).const_mul (1 / 2 : ℝ)).sub_const
    ((1 / 2 : ℝ) * T)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  let g := worldsheetMetric e; let Z := H * e⁻¹
  have hZg_phi : ((Z * g + (Z * g)ᵀ).adjugate * Φ).trace =
      2 * ((Z * g).trace * Φ.trace - (Z * g * Φ).trace) := by
    rw [trace_adjugate_mul, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_mul_comm _ Φ,
      trace_symm_mul_add_transpose hΦ, Matrix.trace_mul_comm Φ]; ring
  have hginv : g⁻¹ = (-(e.det ^ 2))⁻¹ • (g.trace • 1 - g) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, det_worldsheetMetric, adjugate_fin_two_eq]
  have hginv_Φ : (g⁻¹ * Φ).trace = (-(e.det ^ 2))⁻¹ * (g.trace * Φ.trace - (g * Φ).trace) := by
    rw [hginv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← adjugate_fin_two_eq,
      trace_adjugate_mul]
  have hRHS_tr : ((e⁻¹ * Φ * g⁻¹) * H).trace =
      (-(e.det ^ 2))⁻¹ * (g.trace * (Z * Φ).trace - (Z * (Φ * g)).trace) := by
    rw [Matrix.mul_assoc e⁻¹, Matrix.mul_assoc e⁻¹, Matrix.trace_mul_comm e⁻¹, Matrix.mul_assoc,
      show H * e⁻¹ = Z from rfl, Matrix.trace_mul_comm, hginv]
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul]
  have hpol_tr : (Z * (g * Φ)).trace + (Z * (Φ * g)).trace =
      g.trace * (Z * Φ).trace + Φ.trace * (Z * g).trace -
        (g.trace * Φ.trace - (g * Φ).trace) * Z.trace := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring
  change (1 / 2 : ℝ) * ((e.det)⁻¹ * adjugateTraceCLM Φ (worldsheetMetricFDeriv e H) +
      adjugateTraceCLM Φ g * (-(e.det)⁻¹ * (e⁻¹ * H).trace)) =
    ((e.det • (e⁻¹ * Φ * g⁻¹ - ((1 / 2 : ℝ) * (g⁻¹ * Φ).trace) • e⁻¹)) * H).trace
  rw [adjugateTraceCLM_apply, adjugateTraceCLM_apply, worldsheetMetricFDeriv_eq he H,
    show H * e⁻¹ = Z from rfl, show worldsheetMetric e = g from rfl, hZg_phi,
    trace_adjugate_mul g, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm e⁻¹ H,
    show (H * e⁻¹).trace = Z.trace from rfl, hRHS_tr, hginv_Φ, Matrix.mul_assoc Z g Φ,
    eq_sub_of_add_eq' hpol_tr]; field_simp [he]; ring

/-- Fréchet derivative of `gravDressingLagrangian lam e f` with respect to `e`. -/
theorem hasFDerivAt_gravDressingLagrangian (lam : ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) :
    HasFDerivAt (fun e' ↦ gravDressingLagrangian lam e' f)
      (matrixTraceCLM (lam⁻¹ • (e - f).adjugate)) e := by
  rw [show (fun e' ↦ gravDressingLagrangian lam e' f) = fun e' ↦ lam⁻¹ * (e' - f).det from
    funext fun e' ↦ gravDressingLagrangian_eq_det lam e' f]
  refine (((Matrix.differentiable_det (e - f)).hasFDerivAt.comp e
    ((hasFDerivAt_id e).sub_const f)).const_mul lam⁻¹).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change lam⁻¹ * fderiv ℝ Matrix.det (e - f) H = ((lam⁻¹ • (e - f).adjugate) * H).trace
  rw [Matrix.fderiv_det_apply_adjugate, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma m_inv_mul_phi_gamma {lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hlam : lam ≠ 0) (hD : 0 < gammaDisc lam f Φ)
    (hMdet : (1 + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹)).det = gammaDisc lam f Φ) :
    let γ := worldsheetMetric f; let M := 1 + (2 * lam) • (Φ * γ⁻¹); let D := gammaDisc lam f Φ
    M⁻¹ = D⁻¹ • (M.trace • 1 - M) ∧ Φ * γ⁻¹ * M⁻¹ = (2 * lam)⁻¹ • (1 - M⁻¹) ∧
      ((γ⁻¹ * M⁻¹) * Φ).trace = (2 * lam)⁻¹ * (2 - M.trace / D) := by
  intro γ M D; have hMunit := isUnit_iff_ne_zero.mpr (hMdet ▸ ne_of_gt hD)
  have hMinv : M⁻¹ = D⁻¹ • (M.trace • 1 - M) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, hMdet, adjugate_fin_two_eq]
  have hΦγ : Φ * γ⁻¹ * M⁻¹ = (2 * lam)⁻¹ • (1 - M⁻¹) := by
    rw [show Φ * γ⁻¹ = (2 * lam)⁻¹ • (M - 1) by dsimp only [M]; rw [add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hlam), one_smul],
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hMunit]
  refine ⟨hMinv, hΦγ, ?_⟩
  rw [Matrix.trace_mul_comm (γ⁻¹ * M⁻¹) Φ, ← Matrix.mul_assoc, hΦγ, hMinv]
  simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]; ring

private lemma gravDressingSol_inv_metric {s lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (hs : s = 1 ∨ s = -1) (hf : f.det ≠ 0) (hΦ : Φ.IsSymm)
    (hD : 0 < gammaDisc lam f Φ) (he : (gravDressingSol s lam f Φ).det ≠ 0) :
    let K := gravDressingFactor s lam f Φ; let γ := worldsheetMetric f
    let M := 1 + (2 * lam) • (Φ * γ⁻¹); let D := gammaDisc lam f Φ
    K.det ≠ 0 ∧ M.det = D ∧ K.det = (2 * Real.sqrt D + s * M.trace) / (4 * Real.sqrt D) ∧
      (worldsheetMetric (gravDressingSol s lam f Φ))⁻¹ =
        ((s * Real.sqrt D) / K.det) • (γ⁻¹ * M⁻¹) := by
  intro K γ M D; have he_eq := gravDressingSol_eq_factor_mul s lam f Φ
  have hKdet : K.det ≠ 0 := fun h0 ↦ he (by rw [he_eq, Matrix.det_mul, h0, zero_mul])
  have hγunit := isUnit_iff_ne_zero.mpr (det_worldsheetMetric_ne_zero hf)
  have hMdet : M.det = D := det_one_add_mul_inv_eq_gammaDisc hf
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hMdet ▸ hD.ne')
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrt : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq_rt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hKdet_eq : K.det = (2 * Real.sqrt D + s * M.trace) / (4 * Real.sqrt D) := by
    dsimp only [K, D]; rw [det_gravDressingFactor hs hf hD]
    simp only [M, γ, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm Φ]
  have hKK : K * K = ((s * K.det) / Real.sqrt D) • M := by
    have hmul : (Real.sqrt D • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • M) *
        (Real.sqrt D • 1 + s • M) = (2 * s * Real.sqrt D + M.trace) • M := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.one_mul, cayley_hamilton_fin_two M, hMdet]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]; ring_nf; simp only [hsq_rt, hsq]; ring
    conv_lhs => dsimp only [K]; rw [gravDressingFactor_eq hD]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, smul_smul, hKdet_eq]
    congr 1; field_simp [hrt]; ring_nf; simp only [hsq]; ring
  have hγK : γ * Kᵀ = K * γ := by
    have h1 : γ * (Φ * γ⁻¹)ᵀ = Φ * γ⁻¹ * γ := by
      rw [Matrix.transpose_mul, (isSymm_inv_worldsheetMetric f).eq, hΦ.eq, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hγunit, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hγunit, Matrix.mul_one]
    change γ * ((1 / 2 : ℝ) • 1 + (s / (2 * Real.sqrt D)) • (1 + (2 * lam) • (Φ * γ⁻¹)))ᵀ =
      ((1 / 2 : ℝ) • 1 + (s / (2 * Real.sqrt D)) • (1 + (2 * lam) • (Φ * γ⁻¹))) * γ
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, h1]
  have hg_eq : worldsheetMetric (gravDressingSol s lam f Φ) =
      ((s * K.det) / Real.sqrt D) • (M * γ) := by
    rw [he_eq, worldsheetMetric_def, Matrix.transpose_mul,
      show (K * f) * minkowskiEta * (fᵀ * Kᵀ) = K * (γ * Kᵀ) by
        dsimp only [γ, worldsheetMetric]; simp only [Matrix.mul_assoc],
      hγK, ← Matrix.mul_assoc, hKK, Matrix.smul_mul]
  refine ⟨hKdet, hMdet, hKdet_eq, Matrix.inv_eq_right_inv ?_⟩
  rw [hg_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show ((s * K.det) / Real.sqrt D) * ((s * Real.sqrt D) / K.det) = 1 by
      field_simp [hrt, hKdet]; rw [hsq],
    one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc γ, Matrix.mul_nonsing_inv _ hγunit,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hMunit]

/-- Stationarity of `dressedSigmaLagrangian` at `gravDressingSol s lam f Φ` (`s ∈ {1, -1}`). -/
theorem hasFDerivAt_dressedSigmaLagrangian_gravDressingSol {s lam : ℝ}
    {f Φ : Matrix (Fin 2) (Fin 2) ℝ} (T : ℝ) (hs : s = 1 ∨ s = -1) (hlam : lam ≠ 0)
    (hf : f.det ≠ 0) (hΦ : Φ.IsSymm) (hD : 0 < gammaDisc lam f Φ)
    (he : (gravDressingSol s lam f Φ).det ≠ 0) :
    HasFDerivAt (fun e' ↦ dressedSigmaLagrangian lam e' f Φ T)
      (0 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ) (gravDressingSol s lam f Φ) := by
  let e := gravDressingSol s lam f Φ; let K := gravDressingFactor s lam f Φ
  let γ := worldsheetMetric f; let M := 1 + (2 * lam) • (Φ * γ⁻¹); let D := gammaDisc lam f Φ
  let E1 := e.det • (e⁻¹ * Φ * (worldsheetMetric e)⁻¹ -
    ((1 / 2 : ℝ) * ((worldsheetMetric e)⁻¹ * Φ).trace) • e⁻¹); let E2 := lam⁻¹ • (e - f).adjugate
  obtain ⟨hKdet, hMdet, _, hginv⟩ := gravDressingSol_inv_metric hs hf hΦ hD he
  obtain ⟨hMinv, hΦγ, htr⟩ := m_inv_mul_phi_gamma hlam hD hMdet
  have he_eq : e = K * f := gravDressingSol_eq_factor_mul s lam f Φ
  have heunit : IsUnit e.det := isUnit_iff_ne_zero.mpr he
  have hrt : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'; have hD_ne : D ≠ 0 := hD.ne'
  have hsq_rt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hsq_rt' : Real.sqrt (gammaDisc lam f Φ) ^ 2 = gammaDisc lam f Φ := Real.sq_sqrt hD.le
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hterm1 : e * E1 = ((s * f.det) / (2 * lam * Real.sqrt D)) • (M - (M.trace / 2) • 1) := by
    have hKdet' : K.det ≠ 0 := hKdet; dsimp only [E1]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ heunit, Matrix.one_mul, hginv, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc Φ γ⁻¹, hΦγ, Matrix.trace_smul, smul_eq_mul, htr,
      show (gravDressingSol s lam f Φ).det = K.det * f.det by
        rw [gravDressingSol_eq_factor_mul, Matrix.det_mul], hMinv]
    ext i j; dsimp only [K, D, M, γ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hKdet', hlam, hrt, hD_ne]; ring_nf; simp only [hsq_rt']; ring
  have hterm2 : e * E2 = -((s * f.det) / (2 * lam * Real.sqrt D)) • (M - (M.trace / 2) • 1) := by
    have hKeq : K = (1 / (2 * Real.sqrt D)) • (Real.sqrt D • 1 + s • M) := gravDressingFactor_eq hD
    dsimp only [E2]; rw [Matrix.mul_smul, show e - f = (K - 1) * f by
        rw [he_eq, Matrix.sub_mul, Matrix.one_mul], Matrix.adjugate_mul_distrib, he_eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc f, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, smul_smul, adjugate_fin_two_eq, hKeq]
    simp only [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
      cayley_hamilton_fin_two M]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; field_simp [hlam, hrt]; rw [show M.det = D from hMdet]
    ring_nf; simp only [hsq_rt, hsq]; ring
  have hsum_zero : E1 + E2 = 0 := by
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ heunit] using
      congrArg (e⁻¹ * ·) (by rw [Matrix.mul_add, hterm1, hterm2]; module : e * (E1 + E2) = 0)
  refine ((hasFDerivAt_sigmaModelLagrangian he hΦ T).add
    (hasFDerivAt_gravDressingLagrangian lam e f)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change (E1 * H).trace + (E2 * H).trace = 0
  rw [← Matrix.trace_add, ← Matrix.add_mul, hsum_zero, Matrix.zero_mul, Matrix.trace_zero]
/-- Vanishing of `fderiv` of `dressedSigmaLagrangian` at `gravDressingSol s lam f Φ`. -/
theorem fderiv_dressedSigmaLagrangian_gravDressingSol {s lam : ℝ}
    {f Φ : Matrix (Fin 2) (Fin 2) ℝ} (T : ℝ) (hs : s = 1 ∨ s = -1) (hlam : lam ≠ 0)
    (hf : f.det ≠ 0) (hΦ : Φ.IsSymm) (hD : 0 < gammaDisc lam f Φ)
    (he : (gravDressingSol s lam f Φ).det ≠ 0) :
    fderiv ℝ (fun e' ↦ dressedSigmaLagrangian lam e' f Φ T) (gravDressingSol s lam f Φ) = 0 :=
  (hasFDerivAt_dressedSigmaLagrangian_gravDressingSol T hs hlam hf hΦ hD he).fderiv

/-- On-shell $T\overline{T}$-deformed Lagrangian $\mathcal{L}^{(\lambda)}$ on $e^*_+$. -/
def dressedOnShellLagrangian (lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ :=
  (f.det / (2 * lam)) * (1 - Real.sqrt (gammaDisc lam f Φ)) - (1 / 2 : ℝ) * T
/-- Definitional formula for `dressedOnShellLagrangian`. -/
theorem dressedOnShellLagrangian_def (lam : ℝ) (f Φ : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) :
    dressedOnShellLagrangian lam f Φ T =
      (f.det / (2 * lam)) * (1 - Real.sqrt (gammaDisc lam f Φ)) - (1 / 2 : ℝ) * T := by rfl
/-- Evaluating `dressedSigmaLagrangian` on $e^*_+$ yields `dressedOnShellLagrangian`. -/
theorem dressedSigmaLagrangian_gravDressingSol_posBranch {lam : ℝ}
    {f Φ : Matrix (Fin 2) (Fin 2) ℝ} (T : ℝ) (hlam : lam ≠ 0) (hf : f.det ≠ 0)
    (hΦ : Φ.IsSymm) (hD : 0 < gammaDisc lam f Φ) (he : (gravDressingSol 1 lam f Φ).det ≠ 0) :
    dressedSigmaLagrangian lam (gravDressingSol 1 lam f Φ) f Φ T =
      dressedOnShellLagrangian lam f Φ T := by
  let e := gravDressingSol 1 lam f Φ; let K := gravDressingFactor 1 lam f Φ
  let γ := worldsheetMetric f; let M := 1 + (2 * lam) • (Φ * γ⁻¹); let D := gammaDisc lam f Φ
  obtain ⟨hKdet, hMdet, _, hginv⟩ := gravDressingSol_inv_metric (Or.inl rfl) hf hΦ hD he
  obtain ⟨_, _, htr_sub⟩ := m_inv_mul_phi_gamma hlam hD hMdet
  have hKdet' : K.det ≠ 0 := hKdet; have hD_ne : D ≠ 0 := hD.ne'
  have hrt : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq_rt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  rw [dressedSigmaLagrangian_def, sigmaModelLagrangian_def, gravDressingLagrangian_eq_det,
    dressedOnShellLagrangian_def, show e.det = K.det * f.det by
      dsimp only [e]; rw [gravDressingSol_eq_factor_mul, Matrix.det_mul],
    show (e - f).det = (K - 1).det * f.det by
      dsimp only [e]; rw [gravDressingSol_eq_factor_mul, ← Matrix.det_mul, Matrix.sub_mul,
        Matrix.one_mul], show (K - 1).det = 1 / 2 - M.trace / (4 * Real.sqrt D) by
      rw [show K - 1 = (-1 / 2 : ℝ) • 1 + (1 / (2 * Real.sqrt D)) • M by
          dsimp only [K, gravDressingFactor, M, D, γ]; ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul]; field_simp [hrt]; ring,
        det_smul_one_add_smul_fin_two, hMdet, show gammaDisc lam f Φ = D from rfl]
      field_simp [hrt, hD_ne]; ring_nf; simp only [hsq_rt]; ring,
    show ((worldsheetMetric e)⁻¹ * Φ).trace = (Real.sqrt D / K.det) * (2 * lam)⁻¹ *
        (2 - M.trace / D) by
      rw [hginv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_sub, one_mul, mul_assoc],
    show gammaDisc lam f Φ = D from rfl]
  field_simp [hlam, hKdet', hrt, hD_ne]; ring_nf; simp only [hsq_rt]; ring

/-- Hilbert stress-energy tensor $T^\mu{}_\nu = (\det f)^{-1} f_\nu{}^a
\partial L / \partial f_\mu{}^a$ wrt `f`. -/
def hilbertStressTensor (L : Matrix (Fin 2) (Fin 2) ℝ → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun μ ν ↦ (f.det)⁻¹ * fderiv ℝ L f (Matrix.single μ ν 1 * f)
/-- Definitional formula for `hilbertStressTensor`. -/
theorem hilbertStressTensor_def (L : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
    (f : Matrix (Fin 2) (Fin 2) ℝ) : hilbertStressTensor L f =
      Matrix.of fun μ ν ↦ (f.det)⁻¹ * fderiv ℝ L f (Matrix.single μ ν 1 * f) := by rfl

private lemma trace_mul_single (X : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : Fin 2) :
    (X * Matrix.single μ ν 1).trace = X ν μ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single ν (fun i _ hi ↦ by simp [Ne.symm hi])
    (fun h ↦ (h (Finset.mem_univ ν)).elim)]; simp
private lemma hasFDerivAt_dressedOnShellLagrangian {lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (T : ℝ) (hlam : lam ≠ 0) (hf : f.det ≠ 0) (hΦ : Φ.IsSymm) (hD : 0 < gammaDisc lam f Φ) :
    HasFDerivAt (fun f' ↦ dressedOnShellLagrangian lam f' Φ T)
      (matrixTraceCLM (f⁻¹ * ((f.det / (2 * lam)) • (1 - Real.sqrt (gammaDisc lam f Φ) •
        (1 + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹))⁻¹)))) f := by
  let γ := worldsheetMetric f; let P := γ + (2 * lam) • Φ; let D := gammaDisc lam f Φ
  have hγdet : γ.det ≠ 0 := det_worldsheetMetric_ne_zero hf
  have hγunit := isUnit_iff_ne_zero.mpr hγdet
  have hPdet : P.det = γ.det * D := by dsimp only [D, gammaDisc, P, γ]; field_simp [hγdet]
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr (hPdet ▸ mul_ne_zero hγdet hD.ne')
  have hdet_fd {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
      HasFDerivAt Matrix.det (A.det • matrixTraceCLM A⁻¹) A :=
    (Matrix.differentiable_det A).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun H ↦ by
      change fderiv ℝ Matrix.det A H = A.det * (A⁻¹ * H).trace
      rw [Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr hA)])
  have hD_fd : HasFDerivAt (fun f' ↦ gammaDisc lam f' Φ)
      ((2 * D) • (matrixTraceCLM (f⁻¹ * (γ * P⁻¹ - 1)))) f := by
    refine (((hasFDerivAt_det_inv hγdet).comp f (hasFDerivAt_worldsheetMetric f)).mul
      ((hdet_fd (hPdet ▸ mul_ne_zero hγdet hD.ne')).comp f
        ((hasFDerivAt_worldsheetMetric f).add_const _))).congr_fderiv
      (ContinuousLinearMap.ext fun H ↦ ?_)
    let Z := H * f⁻¹; have hPinv_symm : P⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]; dsimp only [P]
      rw [Matrix.transpose_add, Matrix.transpose_smul, (isSymm_worldsheetMetric f).eq, hΦ.eq]
    change (γ.det)⁻¹ * (P.det * (P⁻¹ * worldsheetMetricFDeriv f H).trace) +
        P.det * (-(γ.det)⁻¹ * (γ⁻¹ * worldsheetMetricFDeriv f H).trace) =
      (2 * D) * ((f⁻¹ * (γ * P⁻¹ - 1)) * H).trace
    rw [worldsheetMetricFDeriv_eq hf H, show H * f⁻¹ = Z from rfl,
      show worldsheetMetric f = γ from rfl,
      trace_symm_mul_add_transpose (isSymm_inv_worldsheetMetric f), Matrix.trace_mul_comm γ⁻¹,
      Matrix.mul_assoc Z, Matrix.mul_nonsing_inv _ hγunit, Matrix.mul_one,
      trace_symm_mul_add_transpose hPinv_symm, ← Matrix.mul_assoc P⁻¹, Matrix.trace_mul_comm _ γ,
      ← Matrix.mul_assoc γ, hPdet, show ((f⁻¹ * (γ * P⁻¹ - 1)) * H).trace =
        (γ * P⁻¹ * Z).trace - Z.trace by
        rw [Matrix.mul_assoc f⁻¹ _ H, Matrix.trace_mul_comm f⁻¹, Matrix.mul_assoc, Matrix.sub_mul,
          Matrix.one_mul, Matrix.trace_sub]]
    field_simp [hγdet]; ring
  have hγP : γ * P⁻¹ = (1 + (2 * lam) • (Φ * γ⁻¹))⁻¹ := (Matrix.inv_eq_right_inv <| by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_assoc (Φ * γ⁻¹) γ P⁻¹,
      Matrix.mul_assoc Φ γ⁻¹ γ, Matrix.nonsing_inv_mul _ hγunit, Matrix.mul_one,
      ← Matrix.smul_mul, ← Matrix.add_mul, Matrix.mul_nonsing_inv _ hPunit]).symm
  rw [show (fun f' ↦ dressedOnShellLagrangian lam f' Φ T) = fun f' ↦ ((1 / (2 * lam)) * f'.det) *
      (1 - Real.sqrt (gammaDisc lam f' Φ)) - (1 / 2 : ℝ) * T from
    funext fun f' ↦ by rw [dressedOnShellLagrangian_def]; ring]
  refine ((((hdet_fd hf).const_mul (1 / (2 * lam))).mul ((hasFDerivAt_const (1 : ℝ) f).sub
    (hD_fd.sqrt hD.ne'))).sub_const ((1 / 2 : ℝ) * T)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  have hrt : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq_rt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  change ((1 / (2 * lam)) * f.det) * (0 - (1 / (2 * Real.sqrt D)) *
        ((2 * D) * ((f⁻¹ * (γ * P⁻¹ - 1)) * H).trace)) +
      (1 - Real.sqrt D) * ((1 / (2 * lam)) * (f.det * (f⁻¹ * H).trace)) =
    ((f⁻¹ * ((f.det / (2 * lam)) • (1 - Real.sqrt D • (1 + (2 * lam) • (Φ * γ⁻¹))⁻¹))) * H).trace
  rw [← hγP]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  field_simp [hrt]; ring_nf; simp only [hsq_rt]; ring

/-- Closed-form Hilbert stress-energy tensor of `dressedOnShellLagrangian`. -/
theorem hilbertStressTensor_dressedOnShell {lam : ℝ} {f Φ : Matrix (Fin 2) (Fin 2) ℝ}
    (T : ℝ) (hlam : lam ≠ 0) (hf : f.det ≠ 0) (hΦ : Φ.IsSymm) (hD : 0 < gammaDisc lam f Φ) :
    hilbertStressTensor (fun f' ↦ dressedOnShellLagrangian lam f' Φ T) f =
      (1 / (2 * lam)) • (1 - Real.sqrt (gammaDisc lam f Φ) •
        (1 + (2 * lam) • ((worldsheetMetric f)⁻¹ * Φ))⁻¹) := by
  let X := (f.det / (2 * lam)) • (1 - Real.sqrt (gammaDisc lam f Φ) •
    (1 + (2 * lam) • (Φ * (worldsheetMetric f)⁻¹))⁻¹)
  ext μ ν; rw [hilbertStressTensor_def, Matrix.of_apply,
    (hasFDerivAt_dressedOnShellLagrangian T hlam hf hΦ hD).fderiv, matrixTraceCLM_apply]
  change (f.det)⁻¹ * (f⁻¹ * X * (Matrix.single μ ν 1 * f)).trace = _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm f⁻¹, ← Matrix.mul_assoc,
    Matrix.mul_assoc (X * Matrix.single μ ν 1) f f⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf), Matrix.mul_one, trace_mul_single,
    ← Matrix.transpose_apply X μ ν]
  simp only [X, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_mul,
    (isSymm_inv_worldsheetMetric f).eq, hΦ.eq, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]; field_simp [hf]

/-- **$T\overline{T}$ flow equation (`Eq. (5)`)**: `d/dλ L^(λ) = -(det f) det[T^\mu{}_\nu]`. -/
theorem hasDerivAt_dressedOnShellLagrangian_eq_neg_det_stress {lam : ℝ}
    {f Φ : Matrix (Fin 2) (Fin 2) ℝ} (T : ℝ) (hlam : lam ≠ 0) (hf : f.det ≠ 0)
    (hΦ : Φ.IsSymm) (hD : 0 < gammaDisc lam f Φ) :
    HasDerivAt (fun l ↦ dressedOnShellLagrangian l f Φ T)
      (-f.det * (hilbertStressTensor (fun f' ↦ dressedOnShellLagrangian lam f' Φ T) f).det)
      lam := by
  let X := (worldsheetMetric f)⁻¹ * Φ; let D := gammaDisc lam f Φ; let M := 1 + (2 * lam) • X
  have hD_poly (l : ℝ) : gammaDisc l f Φ = 1 + (2 * l) * X.trace + (2 * l) ^ 2 * X.det := by
    rw [gammaDisc_eq_det_one_add hf, det_one_add_smul_fin_two]
  have h2l : HasDerivAt (fun l : ℝ ↦ 2 * l) 2 lam := by simpa using (hasDerivAt_id lam).const_mul 2
  have hD_deriv : HasDerivAt (fun l ↦ gammaDisc l f Φ) (2 * X.trace + 8 * lam * X.det) lam := by
    rw [show (fun l ↦ gammaDisc l f Φ) = _ from funext hD_poly]
    exact ((hasDerivAt_const lam (1 : ℝ)).fun_add (h2l.mul_const X.trace) |>.fun_add
      ((h2l.pow 2).mul_const X.det)).congr_deriv (by ring)
  have htot : HasDerivAt (fun l ↦ dressedOnShellLagrangian l f Φ T)
      (-(f.det / (2 * lam ^ 2)) * (1 - Real.sqrt D) +
        (f.det / (2 * lam)) * (0 - (2 * X.trace + 8 * lam * X.det) / (2 * Real.sqrt D))) lam := by
    have hpref : HasDerivAt (fun l ↦ f.det / (2 * l)) (-(f.det / (2 * lam ^ 2))) lam := by
      rw [show (fun l ↦ f.det / (2 * l)) = fun l ↦ (f.det / 2) * l⁻¹ from funext fun l ↦ by ring]
      exact (HasDerivAt.const_mul (f.det / 2) (hasDerivAt_inv hlam)).congr_deriv
        (by field_simp [hlam])
    simpa only [dressedOnShellLagrangian_def, sub_zero] using
      (hpref.fun_mul ((hasDerivAt_const lam (1 : ℝ)).fun_sub (hD_deriv.sqrt hD.ne'))).fun_sub
        (hasDerivAt_const lam ((1 / 2 : ℝ) * T))
  refine htot.congr_deriv ?_
  rw [hilbertStressTensor_dressedOnShell T hlam hf hΦ hD, Matrix.det_smul, Fintype.card_fin]
  have hMdet : M.det = D := (gammaDisc_eq_det_one_add hf).symm
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hMdet ▸ hD.ne')
  have hD_ne : D ≠ 0 := hD.ne'; have hrt : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq_rt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  rw [show (1 - Real.sqrt D • M⁻¹).det = (2 * Real.sqrt D - M.trace) / Real.sqrt D by
      rw [show 1 - Real.sqrt D • M⁻¹ = M⁻¹ * (M - Real.sqrt D • 1) by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hMunit, Matrix.mul_smul, Matrix.mul_one],
        Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hMdet,
        show M - Real.sqrt D • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (-Real.sqrt D) • 1 + (1 : ℝ) • M by
          ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring,
        det_smul_one_add_smul_fin_two, hMdet]
      have hcube : Real.sqrt D ^ 3 = D * Real.sqrt D := by rw [pow_succ, hsq_rt]
      field_simp [hD_ne]; ring_nf; simp only [hsq_rt, hcube]; ring,
    show M.trace = 2 + 2 * lam * X.trace by rw [trace_one_add_smul_fin_two]]
  field_simp [hlam, hrt]; ring_nf; simp only [hsq_rt]
  rw [show D = 1 + 2 * lam * X.trace + 4 * lam ^ 2 * X.det by
    rw [show D = gammaDisc lam f Φ from rfl, hD_poly lam]; ring]; ring

end GravitationalDressing

/-! ### 5. Commutativity of Abelian T-Duality and Gravitational Dressing -/

section CommutativityAndWitness

/-- Matter-independent gravitational dressing $S^{(0)}[\phi, e] + S_G[e, f, \lambda]$. -/
def generalDressedLagrangian {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    (G B : Option ι → Option ι → ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (dphi : Fin 2 → Option ι → ℝ) : ℝ :=
  sigmaModelLagrangian e (pullbackMetricFromDeriv G dphi) (topologicalTermFromDeriv B dphi) +
    S_G e f lam
/-- Definitional formula for `generalDressedLagrangian`. -/
theorem generalDressedLagrangian_def {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    (G B : Option ι → Option ι → ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (dphi : Fin 2 → Option ι → ℝ) : generalDressedLagrangian S_G G B e f lam dphi =
      sigmaModelLagrangian e (pullbackMetricFromDeriv G dphi) (topologicalTermFromDeriv B dphi) +
        S_G e f lam := by rfl
/-- $U(1)$-gauged gravitationally dressed sigma model Lagrangian with gauge field `A`. -/
def gaugedGeneralDressedLagrangian {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    (G B : Option ι → Option ι → ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) : ℝ :=
  gaugedSigmaLagrangian G B e dphiTrans dphiTilde A + S_G e f lam
/-- Definitional formula for `gaugedGeneralDressedLagrangian`. -/
theorem gaugedGeneralDressedLagrangian_def {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    (G B : Option ι → Option ι → ℝ) (e f : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) :
    gaugedGeneralDressedLagrangian S_G G B e f lam dphiTrans dphiTilde A =
      gaugedSigmaLagrangian G B e dphiTrans dphiTilde A + S_G e f lam := by rfl
/-- Integrating out `A` in `gaugedGeneralDressedLagrangian` leaves `A`-stationarity unchanged. -/
theorem fderiv_gaugedGeneralDressedLagrangian_eq_zero_iff {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e f : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) (lam : ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde A : Fin 2 → ℝ) :
    fderiv ℝ (gaugedGeneralDressedLagrangian S_G G B e f lam dphiTrans dphiTilde) A = 0 ↔
      A = gaugedGaugeFieldSol G B e dphiTrans dphiTilde := by
  rw [show gaugedGeneralDressedLagrangian S_G G B e f lam dphiTrans dphiTilde =
      fun x ↦ gaugedSigmaLagrangian G B e dphiTrans dphiTilde x + S_G e f lam from rfl,
    fderiv_add_const, fderiv_gaugedSigmaLagrangian_eq_zero_iff hg0 hG hB he]
/-- Dualizing the dressed sigma model equals dressing the Buscher T-dual sigma model. -/
theorem generalDressed_commutes_with_abelianTDuality {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e f : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) (lam : ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    gaugedGeneralDressedLagrangian S_G G B e f lam dphiTrans dphiTilde
        (gaugedGaugeFieldSol G B e dphiTrans dphiTilde) =
      generalDressedLagrangian S_G (buscherMetric G B) (buscherKalbRamond G B) e f lam
        (dualDeriv dphiTrans dphiTilde) := by
  rw [gaugedGeneralDressedLagrangian_def, generalDressedLagrangian_def,
    abelianGauging_eq_buscher hg0 hG hB he]
/-- On `{e | e.det ≠ 0}`, `fderiv` wrt `e` commutes with Abelian T-duality for any `S_G`. -/
theorem generalDressed_eom_commutes {ι : Type*} [Fintype ι]
    (S_G : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ → ℝ)
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e f : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) (lam : ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    fderiv ℝ (fun e' ↦ gaugedGeneralDressedLagrangian S_G G B e' f lam dphiTrans dphiTilde
        (gaugedGaugeFieldSol G B e' dphiTrans dphiTilde)) e =
      fderiv ℝ (fun e' ↦ generalDressedLagrangian S_G (buscherMetric G B) (buscherKalbRamond G B)
        e' f lam (dualDeriv dphiTrans dphiTilde)) e := by
  refine Filter.EventuallyEq.fderiv_eq <| Filter.Eventually.mono
    ((isOpen_ne.preimage Matrix.differentiable_det.continuous).mem_nhds he) fun e' he' ↦
      generalDressed_commutes_with_abelianTDuality S_G hg0 hG hB he' lam dphiTrans dphiTilde
/-- Commutativity of Abelian T-duality and $T\overline{T}$ gravitational dressing. -/
theorem ttbar_commutes_with_abelianTDuality {ι : Type*} [Fintype ι]
    {G B : Option ι → Option ι → ℝ} (hg0 : G none none ≠ 0) (hG : ∀ I J, G I J = G J I)
    (hB : ∀ I J, B I J = -B J I) {e f : Matrix (Fin 2) (Fin 2) ℝ} (he : e.det ≠ 0) (lam : ℝ)
    (dphiTrans : Fin 2 → ι → ℝ) (dphiTilde : Fin 2 → ℝ) :
    let Φ_dual := pullbackMetricFromDeriv (buscherMetric G B) (dualDeriv dphiTrans dphiTilde)
    let T_dual := topologicalTermFromDeriv (buscherKalbRamond G B) (dualDeriv dphiTrans dphiTilde)
    gaugedGeneralDressedLagrangian (fun e' f' l ↦ gravDressingLagrangian l e' f') G B e f lam
        dphiTrans dphiTilde (gaugedGaugeFieldSol G B e dphiTrans dphiTilde) =
      dressedSigmaLagrangian lam e f Φ_dual T_dual := by
  intro Φ_dual T_dual; rw [generalDressed_commutes_with_abelianTDuality _ hg0 hG hB he,
    generalDressedLagrangian_def, dressedSigmaLagrangian_def]
/-- Concrete non-degenerate 3D witness for Abelian T-duality and $T\overline{T}$ dressing. -/
theorem exists_nondegenerate_abelianTDuality_ttbar_witness :
    ∃ (G B : Option (Fin 2) → Option (Fin 2) → ℝ)
      (f : Matrix (Fin 2) (Fin 2) ℝ) (dphiTrans : Fin 2 → Fin 2 → ℝ)
      (dphiTilde : Fin 2 → ℝ) (lam : ℝ),
      (Matrix.of G).PosDef ∧ G none none ≠ 0 ∧ (∀ I J, B I J = -B J I) ∧ B ≠ 0 ∧
        f.det ≠ 0 ∧ lam ≠ 0 ∧
        let Φ := pullbackMetricFromDeriv (buscherMetric G B) (dualDeriv dphiTrans dphiTilde)
        Φ 0 1 ≠ 0 ∧ Φ.IsSymm ∧ 0 < gammaDisc lam f Φ ∧ (gravDressingSol 1 lam f Φ).det ≠ 0 ∧
        fderiv ℝ (fun e' ↦ dressedSigmaLagrangian lam e' f Φ
          (topologicalTermFromDeriv (buscherKalbRamond G B) (dualDeriv dphiTrans dphiTilde)))
          (gravDressingSol 1 lam f Φ) = 0 ∧
        dressedSigmaLagrangian lam (gravDressingSol 1 lam f Φ) f Φ
          (topologicalTermFromDeriv (buscherKalbRamond G B) (dualDeriv dphiTrans dphiTilde)) =
          dressedOnShellLagrangian lam f Φ (topologicalTermFromDeriv
            (buscherKalbRamond G B) (dualDeriv dphiTrans dphiTilde)) := by
  let dphiTrans0 : Fin 2 → Fin 2 → ℝ := fun μ i ↦ if μ = i then 1 else 0
  let dphiTilde0 : Fin 2 → ℝ := fun μ ↦ if μ = 0 then 1 else 0; let lam0 : ℝ := 1 / 10
  let Φ0 := pullbackMetricFromDeriv (buscherMetric errataMetric errataKalbRamond)
    (dualDeriv dphiTrans0 dphiTilde0)
  have hΦ_symm : Φ0.IsSymm := isSymm_pullbackMetricFromDeriv
    (buscherMetric_symm fun I J ↦ (congrFun (congrFun errataMetric_posDef.1.eq J) I).symm) _
  have hΦ_vals : Φ0 0 0 = 7 / 4 ∧ Φ0 0 1 = 1 / 2 ∧ Φ0 1 0 = 1 / 2 ∧ Φ0 1 1 = 13 / 4 := by
    simp only [Φ0, pullbackMetricFromDeriv_apply, Fintype.sum_option, Fin.sum_univ_two,
      Fin.isValue, dualDeriv_none, dualDeriv_some, dphiTrans0, dphiTilde0, buscherMetric,
      errataMetric, errataKalbRamond]; norm_num
  have hM : 1 + (2 * lam0) • ((worldsheetMetric (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Φ0) =
      !![13 / 20, -(1 / 10); 1 / 10, 33 / 20] := by
    rw [show (worldsheetMetric (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = minkowskiEta by
      simp [worldsheetMetric]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      hΦ_vals.1, hΦ_vals.2.1, hΦ_vals.2.2.1, hΦ_vals.2.2.2, lam0] <;> norm_num
  have hDpos : 0 < gammaDisc lam0 1 Φ0 := by
    rw [gammaDisc_eq_det_one_add (by norm_num), hM, Matrix.det_fin_two]; norm_num
  have he_det : (gravDressingSol 1 lam0 1 Φ0).det ≠ 0 :=
    det_gravDressingSol_posBranch_ne_zero (by norm_num) hDpos
      (by rw [hM, Matrix.trace_fin_two]; simp; linarith [Real.sqrt_pos.mpr hDpos])
  have hlam0 : lam0 ≠ 0 := by norm_num [lam0]
  refine ⟨errataMetric, errataKalbRamond, 1, dphiTrans0, dphiTilde0, lam0, errataMetric_posDef,
    by norm_num [errataMetric], errataKalbRamond_skew, errataKalbRamond_ne_zero, by norm_num,
    hlam0, by change Φ0 0 1 ≠ 0; rw [hΦ_vals.2.1]; norm_num, hΦ_symm, hDpos, he_det,
    fderiv_dressedSigmaLagrangian_gravDressingSol _ (Or.inl rfl) hlam0 (by norm_num) hΦ_symm
      hDpos he_det, dressedSigmaLagrangian_gravDressingSol_posBranch _ hlam0 (by norm_num) hΦ_symm
      hDpos he_det⟩

end CommutativityAndWitness

end Papers.arxiv_2407_11636
