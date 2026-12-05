module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Shared Definitions for `arXiv:2403.18242`

Core definitions, canonical $O(N) \times O(\overbar{N})$ invariants, Lorentz-invariance PDE
predicates, Hilbert/vielbein stress-tensor operators, and non-chiral Modified Scalar invariants
used across the formalization of *Flows in the Space of Interacting Chiral Boson Theories*
(`arXiv:2403.18242v3`).

## Main declarations

- `Papers.«arxiv-2403.18242».minkowskiMetric2D`,
  `Papers.«arxiv-2403.18242».lightConeMetricLor`,
  `Papers.«arxiv-2403.18242».lightConeMetricEucl`,
  `Papers.«arxiv-2403.18242».flatVielbeinLor`,
  `Papers.«arxiv-2403.18242».flatVielbeinEucl`,
  `Papers.«arxiv-2403.18242».wwbarMetric`,
  `Papers.«arxiv-2403.18242».wwbarInvMetric`:
  2D Lorentzian, Euclidean light-cone, and complex $(w, \overbar{w})$ metrics and flat frame
  fields.
- `Papers.«arxiv-2403.18242».chiralInvS`,
  `Papers.«arxiv-2403.18242».chiralInvP`:
  $O(N) \times O(\overbar{N})$-invariant quadratic combinations $S$ and $P$ of chiral and
  anti-chiral spatial gradients on `EuclideanSpace ℝ (Fin N)` and
  `EuclideanSpace ℝ (Fin NBar)`.
- `Papers.«arxiv-2403.18242».IsLorentzInvariantPDE`,
  `Papers.«arxiv-2403.18242».IsLorentzInvariantObsPDE`:
  the partial differential equation for Lorentz-invariant interaction functions $V(S, P)$ and
  Lorentz-invariant observables $\mathcal{O}(S, P)$.
- `Papers.«arxiv-2403.18242».chiralStressTensor`,
  `Papers.«arxiv-2403.18242».chiralStressTrace`,
  `Papers.«arxiv-2403.18242».chiralStressTraceSq`,
  `Papers.«arxiv-2403.18242».opTTbar`,
  `Papers.«arxiv-2403.18242».opRootTT`,
  `Papers.«arxiv-2403.18242».modMaxBornInfeldV`,
  `Papers.«arxiv-2403.18242».rootTTFlowV`:
  stress tensor components, traces, $\TT$ and root-$\TT$ operators, and closed-form solutions.
- `Papers.«arxiv-2403.18242».nonChiralS`,
  `Papers.«arxiv-2403.18242».nonChiralP2`,
  `Papers.«arxiv-2403.18242».modifiedScalarLagrangian`:
  non-chiral invariants and Modified Scalar Lagrangian density for $N = \overbar{N}$.
-/

public section

open Matrix

namespace Papers.arxiv_2403_18242

/-! ### 2D Spacetime Metrics and Flat Frame Fields -/

/-- The 2D Minkowski metric $\eta_{\alpha\beta} = \mathrm{diag}(-1, 1)$ in $(t, \theta)$
coordinates. -/
def minkowskiMetric2D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]

theorem minkowskiMetric2D_def :
    minkowskiMetric2D = Matrix.of ![![(-1 : ℝ), 0], ![0, 1]] := by
  unfold minkowskiMetric2D
  rfl

@[simp]
theorem minkowskiMetric2D_apply (i j : Fin 2) :
    minkowskiMetric2D i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiMetric2D_def]

/-- The 2D Lorentzian tangent-space light-cone metric $\eta_{ab}$ with
$\eta_{+-} = \eta_{-+} = -1$. -/
def lightConeMetricLor : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (-1 : ℝ)], ![(-1 : ℝ), 0]]

theorem lightConeMetricLor_def :
    lightConeMetricLor = Matrix.of ![![0, (-1 : ℝ)], ![(-1 : ℝ), 0]] := by
  unfold lightConeMetricLor
  rfl

@[simp]
theorem lightConeMetricLor_apply (i j : Fin 2) :
    lightConeMetricLor i j = if i = j then 0 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [lightConeMetricLor_def]

/-- The 2D Euclidean tangent-space light-cone metric $\eta_{ab}$ with
$\eta_{+-} = \eta_{-+} = 1$. -/
def lightConeMetricEucl : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (1 : ℝ)], ![(1 : ℝ), 0]]

theorem lightConeMetricEucl_def :
    lightConeMetricEucl = Matrix.of ![![0, (1 : ℝ)], ![(1 : ℝ), 0]] := by
  unfold lightConeMetricEucl
  rfl

@[simp]
theorem lightConeMetricEucl_apply (i j : Fin 2) :
    lightConeMetricEucl i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [lightConeMetricEucl_def]

/-- Flat Lorentzian light-cone vielbein $E^a_\alpha$ with
$E^+_t = -E^+_\theta = E^-_t = E^-_\theta = 1/\sqrt{2}$. -/
noncomputable def flatVielbeinLor : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹],
      ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]]

theorem flatVielbeinLor_def :
    flatVielbeinLor = Matrix.of
      ![![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹],
        ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]] := by
  unfold flatVielbeinLor
  rfl

@[simp]
theorem flatVielbeinLor_apply (a α : Fin 2) :
    flatVielbeinLor a α =
      if a = 0 ∧ α = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by
  fin_cases a <;> fin_cases α <;> simp [flatVielbeinLor_def]

/-- Flat Euclidean light-cone vielbein $E^a_\alpha$ in $(w, \overbar{w})$ coordinates with
$E^+_w = E^-_{\overbar{w}} = 1/\sqrt{2}$ and off-diagonals zero. -/
noncomputable def flatVielbeinEucl : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(Real.sqrt 2)⁻¹, 0], ![0, (Real.sqrt 2)⁻¹]]

theorem flatVielbeinEucl_def :
    flatVielbeinEucl =
      Matrix.of ![![(Real.sqrt 2)⁻¹, 0], ![0, (Real.sqrt 2)⁻¹]] := by
  unfold flatVielbeinEucl
  rfl

@[simp]
theorem flatVielbeinEucl_apply (a α : Fin 2) :
    flatVielbeinEucl a α = if a = α then (Real.sqrt 2)⁻¹ else 0 := by
  fin_cases a <;> fin_cases α <;> simp [flatVielbeinEucl_def]

/-- Boundary Euclidean metric in $(w, \overbar{w})$ coordinates:
$g_{w\overbar{w}} = g_{\overbar{w}w} = 1/2$. -/
noncomputable def wwbarMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]

theorem wwbarMetric_def :
    wwbarMetric = Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]] := by
  unfold wwbarMetric
  rfl

@[simp]
theorem wwbarMetric_apply (i j : Fin 2) :
    wwbarMetric i j = if i = j then 0 else 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [wwbarMetric_def]

/-- Inverse boundary Euclidean metric $g^{\alpha\beta}$ in $(w, \overbar{w})$ coordinates:
$g^{w\overbar{w}} = g^{\overbar{w}w} = 2$. -/
def wwbarInvMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (2 : ℝ)], ![(2 : ℝ), 0]]

theorem wwbarInvMetric_def :
    wwbarInvMetric = Matrix.of ![![0, (2 : ℝ)], ![(2 : ℝ), 0]] := by
  unfold wwbarInvMetric
  rfl

@[simp]
theorem wwbarInvMetric_apply (i j : Fin 2) :
    wwbarInvMetric i j = if i = j then 0 else 2 := by
  fin_cases i <;> fin_cases j <;> simp [wwbarInvMetric_def]

lemma flatVielbeinLor_det : flatVielbeinLor.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [flatVielbeinLor_apply, Fin.isValue, zero_ne_one, and_self, ↓reduceIte,
    one_ne_zero, true_and, false_and]
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linarith

lemma flatVielbeinLor_metric :
    flatVielbeinLorᵀ * lightConeMetricLor * flatVielbeinLor = minkowskiMetric2D := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      lightConeMetricLor_apply, flatVielbeinLor_apply, minkowskiMetric2D_apply,
      zero_ne_one, one_ne_zero, true_and, false_and, ↓reduceIte] <;>
    norm_num <;> linarith

lemma flatVielbeinEucl_det : flatVielbeinEucl.det = 1 / 2 := by
  rw [Matrix.det_fin_two]
  simp only [flatVielbeinEucl_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    mul_zero, sub_zero]
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma flatVielbeinEucl_metric :
    flatVielbeinEuclᵀ * lightConeMetricEucl * flatVielbeinEucl = wwbarMetric := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      lightConeMetricEucl_apply, flatVielbeinEucl_apply, wwbarMetric_apply,
      zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    norm_num <;> linarith

lemma wwbarMetric_mul_inv : wwbarMetric * wwbarInvMetric = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Chiral/Anti-Chiral Spatial Gradient Invariants -/

/-- The $O(N) \times O(\overbar{N})$-invariant sum $S = \frac{1}{2}(\|u\|^2 + \|v\|^2)$ of
squared chiral and anti-chiral spatial gradients. -/
noncomputable def chiralInvS {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) : ℝ :=
  (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2

theorem chiralInvS_def {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    chiralInvS u v = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  unfold chiralInvS
  rfl

/-- The $O(N) \times O(\overbar{N})$-invariant difference $P = \frac{1}{2}(\|u\|^2 - \|v\|^2)$
of squared chiral and anti-chiral spatial gradients. -/
noncomputable def chiralInvP {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) : ℝ :=
  (‖u‖ ^ 2 - ‖v‖ ^ 2) / 2

theorem chiralInvP_def {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    chiralInvP u v = (‖u‖ ^ 2 - ‖v‖ ^ 2) / 2 := by
  unfold chiralInvP
  rfl

lemma chiralInvS_nonneg {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    0 ≤ chiralInvS u v := by
  rw [chiralInvS_def]
  positivity

lemma abs_chiralInvP_le_chiralInvS {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    |chiralInvP u v| ≤ chiralInvS u v := by
  rw [chiralInvP_def, chiralInvS_def, abs_le]
  constructor <;> linarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]

lemma chiralInvS_sq_sub_chiralInvP_sq {N NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    chiralInvS u v ^ 2 - chiralInvP u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [chiralInvS_def, chiralInvP_def]
  ring

@[simp]
lemma chiralInvS_isometry {N NBar : ℕ}
    (T : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (TBar : EuclideanSpace ℝ (Fin NBar) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin NBar))
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    chiralInvS (T u) (TBar v) = chiralInvS u v := by
  simp [chiralInvS_def]

@[simp]
lemma chiralInvP_isometry {N NBar : ℕ}
    (T : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (TBar : EuclideanSpace ℝ (Fin NBar) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin NBar))
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    chiralInvP (T u) (TBar v) = chiralInvP u v := by
  simp [chiralInvP_def]

lemma chiralInvS_eq_chiralInvP_of_zero_right {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin 0)) :
    chiralInvS u v = chiralInvP u v := by
  have hv : v = 0 := Subsingleton.elim v 0
  simp [chiralInvS_def, chiralInvP_def, hv]

lemma chiralInvS_eq_neg_chiralInvP_of_zero_left {NBar : ℕ}
    (u : EuclideanSpace ℝ (Fin 0)) (v : EuclideanSpace ℝ (Fin NBar)) :
    chiralInvS u v = -chiralInvP u v := by
  have hu : u = 0 := Subsingleton.elim u 0
  simp [chiralInvS_def, chiralInvP_def, hu]
  ring

/-! ### Partial Derivatives and Lorentz-Invariance PDEs -/

/-- Partial derivative $\partial V / \partial S$ of a function $V(S, P)$. -/
noncomputable def partialS (V : ℝ → ℝ → ℝ) (s p : ℝ) : ℝ :=
  deriv (fun x ↦ V x p) s

theorem partialS_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    partialS V s p = deriv (fun x ↦ V x p) s := by
  unfold partialS
  rfl

/-- Partial derivative $\partial V / \partial P$ of a function $V(S, P)$. -/
noncomputable def partialP (V : ℝ → ℝ → ℝ) (s p : ℝ) : ℝ :=
  deriv (fun y ↦ V s y) p

theorem partialP_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    partialP V s p = deriv (fun y ↦ V s y) p := by
  unfold partialP
  rfl

/-- Cleared-denominator Lorentz-invariance PDE for an interaction function $V(S, P)$:
$V$ has partial derivatives at $(S, P)$ and satisfies
$P(V_S^2 + V_P^2) + 2 S V_S V_P = P$. When $P \neq 0$, this is equivalent to
$V_S^2 + \frac{2S}{P} V_S V_P + V_P^2 = 1$. -/
def IsLorentzInvariantPDE (V : ℝ → ℝ → ℝ) (s p : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x ↦ V x p) s ∧
  DifferentiableAt ℝ (fun y ↦ V s y) p ∧
  p * (partialS V s p ^ 2 + partialP V s p ^ 2) +
    2 * s * partialS V s p * partialP V s p = p

theorem isLorentzInvariantPDE_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    IsLorentzInvariantPDE V s p ↔
      DifferentiableAt ℝ (fun x ↦ V x p) s ∧
      DifferentiableAt ℝ (fun y ↦ V s y) p ∧
      p * (partialS V s p ^ 2 + partialP V s p ^ 2) +
        2 * s * partialS V s p * partialP V s p = p := by
  unfold IsLorentzInvariantPDE
  rfl

lemma isLorentzInvariantPDE_iff_div {V : ℝ → ℝ → ℝ} {s p : ℝ} (hp : p ≠ 0) :
    IsLorentzInvariantPDE V s p ↔
      DifferentiableAt ℝ (fun x ↦ V x p) s ∧
      DifferentiableAt ℝ (fun y ↦ V s y) p ∧
      partialS V s p ^ 2 + 2 * s / p * partialS V s p * partialP V s p +
        partialP V s p ^ 2 = 1 := by
  rw [isLorentzInvariantPDE_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h
  · have h1 : p * (partialS V s p ^ 2 + 2 * s / p * partialS V s p * partialP V s p +
        partialP V s p ^ 2) = p * 1 := by
      calc
        p * (partialS V s p ^ 2 + 2 * s / p * partialS V s p * partialP V s p +
            partialP V s p ^ 2)
          = p * (partialS V s p ^ 2 + partialP V s p ^ 2) +
              2 * s * partialS V s p * partialP V s p := by
            field_simp [hp]
            ring
        _ = p := h
        _ = p * 1 := (mul_one p).symm
    exact mul_left_cancel₀ hp h1
  · calc
      p * (partialS V s p ^ 2 + partialP V s p ^ 2) +
          2 * s * partialS V s p * partialP V s p
        = p * (partialS V s p ^ 2 + 2 * s / p * partialS V s p * partialP V s p +
            partialP V s p ^ 2) := by
          field_simp [hp]
          ring
      _ = p * 1 := by rw [h]
      _ = p := mul_one p

/-- Cleared-denominator PDE characterizing Lorentz-invariant observables $\mathcal{O}(S, P)$:
$V$ and $\mathcal{O}$ have partial derivatives at $(S, P)$ and satisfy
$P(V_S \mathcal{O}_S + V_P \mathcal{O}_P) + S(V_S \mathcal{O}_P + V_P \mathcal{O}_S) = 0$. -/
def IsLorentzInvariantObsPDE (V O : ℝ → ℝ → ℝ) (s p : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x ↦ V x p) s ∧
  DifferentiableAt ℝ (fun y ↦ V s y) p ∧
  DifferentiableAt ℝ (fun x ↦ O x p) s ∧
  DifferentiableAt ℝ (fun y ↦ O s y) p ∧
  p * (partialS V s p * partialS O s p + partialP V s p * partialP O s p) +
    s * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) = 0

theorem isLorentzInvariantObsPDE_def (V O : ℝ → ℝ → ℝ) (s p : ℝ) :
    IsLorentzInvariantObsPDE V O s p ↔
      DifferentiableAt ℝ (fun x ↦ V x p) s ∧
      DifferentiableAt ℝ (fun y ↦ V s y) p ∧
      DifferentiableAt ℝ (fun x ↦ O x p) s ∧
      DifferentiableAt ℝ (fun y ↦ O s y) p ∧
      p * (partialS V s p * partialS O s p + partialP V s p * partialP O s p) +
        s * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) = 0 := by
  unfold IsLorentzInvariantObsPDE
  rfl

lemma isLorentzInvariantObsPDE_iff_div {V O : ℝ → ℝ → ℝ} {s p : ℝ} (hp : p ≠ 0) :
    IsLorentzInvariantObsPDE V O s p ↔
      DifferentiableAt ℝ (fun x ↦ V x p) s ∧
      DifferentiableAt ℝ (fun y ↦ V s y) p ∧
      DifferentiableAt ℝ (fun x ↦ O x p) s ∧
      DifferentiableAt ℝ (fun y ↦ O s y) p ∧
      partialS V s p * partialS O s p +
        s / p * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) +
        partialP V s p * partialP O s p = 0 := by
  rw [isLorentzInvariantObsPDE_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h
  · have h1 : p * (partialS V s p * partialS O s p +
        s / p * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) +
        partialP V s p * partialP O s p) = p * 0 := by
      calc
        p * (partialS V s p * partialS O s p +
            s / p * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) +
            partialP V s p * partialP O s p)
          = p * (partialS V s p * partialS O s p + partialP V s p * partialP O s p) +
              s * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) := by
            field_simp [hp]
            ring
        _ = 0 := h
        _ = p * 0 := (mul_zero p).symm
    exact mul_left_cancel₀ hp h1
  · calc
      p * (partialS V s p * partialS O s p + partialP V s p * partialP O s p) +
          s * (partialS V s p * partialP O s p + partialP V s p * partialS O s p)
        = p * (partialS V s p * partialS O s p +
            s / p * (partialS V s p * partialP O s p + partialP V s p * partialS O s p) +
            partialP V s p * partialP O s p) := by
          field_simp [hp]
          ring
      _ = p * 0 := by rw [h]
      _ = 0 := mul_zero p

/-! ### Stress Tensor, Flow Operators, and Closed-Form Solutions -/

/-- The 2D Hilbert/vielbein stress tensor $T_{\alpha\beta}$ of a chiral boson theory with
interaction function $V(S, P)$:
$T_{tt} = V$, $T_{t\theta} = T_{\theta t} = -P$, $T_{\theta\theta} = -V + 2(S V_S + P V_P)$. -/
noncomputable def chiralStressTensor (V : ℝ → ℝ → ℝ) (s p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![V s p, -p],
      ![-p, -V s p + 2 * (s * partialS V s p + p * partialP V s p)]]

theorem chiralStressTensor_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTensor V s p = Matrix.of
      ![![V s p, -p],
        ![-p, -V s p + 2 * (s * partialS V s p + p * partialP V s p)]] := by
  unfold chiralStressTensor
  rfl

@[simp]
lemma chiralStressTensor_00 (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTensor V s p 0 0 = V s p := by
  simp [chiralStressTensor_def]

@[simp]
lemma chiralStressTensor_01 (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTensor V s p 0 1 = -p := by
  simp [chiralStressTensor_def]

@[simp]
lemma chiralStressTensor_10 (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTensor V s p 1 0 = -p := by
  simp [chiralStressTensor_def]

@[simp]
lemma chiralStressTensor_11 (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTensor V s p 1 1 =
      -V s p + 2 * (s * partialS V s p + p * partialP V s p) := by
  simp [chiralStressTensor_def]

/-- Trace $T^\alpha{}_\alpha = -2(V - S V_S - P V_P)$ of the chiral boson stress tensor. -/
noncomputable def chiralStressTrace (V : ℝ → ℝ → ℝ) (s p : ℝ) : ℝ :=
  -2 * (V s p - s * partialS V s p - p * partialP V s p)

theorem chiralStressTrace_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTrace V s p = -2 * (V s p - s * partialS V s p - p * partialP V s p) := by
  unfold chiralStressTrace
  rfl

/-- Contraction $T^{\alpha\beta} T_{\alpha\beta}$ of the chiral boson stress tensor. -/
noncomputable def chiralStressTraceSq (V : ℝ → ℝ → ℝ) (s p : ℝ) : ℝ :=
  V s p ^ 2 - 2 * p ^ 2 + (V s p - 2 * (s * partialS V s p + p * partialP V s p)) ^ 2

theorem chiralStressTraceSq_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    chiralStressTraceSq V s p =
      V s p ^ 2 - 2 * p ^ 2 +
        (V s p - 2 * (s * partialS V s p + p * partialP V s p)) ^ 2 := by
  unfold chiralStressTraceSq
  rfl

lemma chiralStressTensor_trace_eq (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    (minkowskiMetric2D * chiralStressTensor V s p).trace = chiralStressTrace V s p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    minkowskiMetric2D_apply, ↓reduceIte, zero_ne_one, one_ne_zero, neg_mul, one_mul, zero_mul,
    add_zero, zero_add, chiralStressTensor_00, chiralStressTensor_11, chiralStressTrace_def]
  ring

lemma chiralStressTensor_traceSq_eq (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    (minkowskiMetric2D * chiralStressTensor V s p *
      minkowskiMetric2D * chiralStressTensor V s p).trace = chiralStressTraceSq V s p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    minkowskiMetric2D_apply, ↓reduceIte, zero_ne_one, one_ne_zero, neg_mul, one_mul, zero_mul,
    add_zero, zero_add, chiralStressTensor_00, chiralStressTensor_01, chiralStressTensor_10,
    chiralStressTensor_11, chiralStressTraceSq_def]
  ring

/-- The two-dimensional $\TT$ operator $\mathcal{O}_{\TT} =
\frac{1}{4}(T^{\alpha\beta} T_{\alpha\beta} - (T^\alpha{}_\alpha)^2)$ for an arbitrary
inverse metric $g^{\alpha\beta}$ and stress tensor $T_{\alpha\beta}$. -/
noncomputable def opTTbar (T gInv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((gInv * T * gInv * T).trace - (gInv * T).trace ^ 2) / 4

theorem opTTbar_def (T gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    opTTbar T gInv = ((gInv * T * gInv * T).trace - (gInv * T).trace ^ 2) / 4 := by
  unfold opTTbar
  rfl

/-- The two-dimensional root-$\TT$ operator $\mathcal{R} =
\frac{1}{\sqrt{2}} \sqrt{T^{\alpha\beta} T_{\alpha\beta} - \frac{1}{2}(T^\alpha{}_\alpha)^2}$. -/
noncomputable def opRootTT (T gInv : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt ((gInv * T * gInv * T).trace - (gInv * T).trace ^ 2 / 2) / Real.sqrt 2

theorem opRootTT_def (T gInv : Matrix (Fin 2) (Fin 2) ℝ) :
    opRootTT T gInv =
      Real.sqrt ((gInv * T * gInv * T).trace - (gInv * T).trace ^ 2 / 2) / Real.sqrt 2 := by
  unfold opRootTT
  rfl

/-- The two-parameter ModMax-Born-Infeld chiral boson interaction function
$V(S, P; \gamma, \lambda)$, including its $\lambda = 0$ Modified Scalar limit. -/
noncomputable def modMaxBornInfeldV (γ lam s p : ℝ) : ℝ :=
  let a := Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)
  if lam = 0 then a
  else (Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2) - 1) / lam

theorem modMaxBornInfeldV_def (γ lam s p : ℝ) :
    modMaxBornInfeldV γ lam s p =
      let a := Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)
      if lam = 0 then a
      else (Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2) - 1) / lam := by
  unfold modMaxBornInfeldV
  rfl

@[simp]
lemma modMaxBornInfeldV_zero_lam (γ s p : ℝ) :
    modMaxBornInfeldV γ 0 s p =
      Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2) := by
  simp [modMaxBornInfeldV_def]

lemma modMaxBornInfeldV_zero_gamma_zero_lam (s p : ℝ) :
    modMaxBornInfeldV 0 0 s p = s := by
  simp [modMaxBornInfeldV_def]

/-- General root-$\TT$ flow solution $V(\gamma, S, P) =
V_0(\cosh(\gamma) S + \sinh(\gamma)\sqrt{S^2 - P^2}, P)$. -/
noncomputable def rootTTFlowV (V₀ : ℝ → ℝ → ℝ) (γ s p : ℝ) : ℝ :=
  V₀ (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) p

theorem rootTTFlowV_def (V₀ : ℝ → ℝ → ℝ) (γ s p : ℝ) :
    rootTTFlowV V₀ γ s p =
      V₀ (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) p := by
  unfold rootTTFlowV
  rfl

@[simp]
lemma rootTTFlowV_zero (V₀ : ℝ → ℝ → ℝ) (s p : ℝ) :
    rootTTFlowV V₀ 0 s p = V₀ s p := by
  simp [rootTTFlowV_def]

/-! ### Non-Chiral Modified Scalar Invariants -/

/-- The Lorentz-invariant kinetic scalar $S = \partial_\mu \varphi^i \partial^\mu \varphi^i =
-\|\dot{\varphi}\|^2 + \|\varphi'\|^2$ for $N$ non-chiral bosons. -/
noncomputable def nonChiralS {N : ℕ}
    (φdot φprime : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -‖φdot‖ ^ 2 + ‖φprime‖ ^ 2

theorem nonChiralS_def {N : ℕ} (φdot φprime : EuclideanSpace ℝ (Fin N)) :
    nonChiralS φdot φprime = -‖φdot‖ ^ 2 + ‖φprime‖ ^ 2 := by
  unfold nonChiralS
  rfl

/-- The second Lorentz-invariant scalar $P^2 =
(\partial_\mu \varphi^i \partial^\nu \varphi^i)(\partial_\nu \varphi^j \partial^\mu \varphi^j)
= \|\dot{\varphi}\|^4 + \|\varphi'\|^4 - 2\langle \dot{\varphi}, \varphi' \rangle^2$. -/
noncomputable def nonChiralP2 {N : ℕ}
    (φdot φprime : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖φdot‖ ^ 4 + ‖φprime‖ ^ 4 - 2 * (@inner ℝ _ _ φdot φprime) ^ 2

theorem nonChiralP2_def {N : ℕ} (φdot φprime : EuclideanSpace ℝ (Fin N)) :
    nonChiralP2 φdot φprime =
      ‖φdot‖ ^ 4 + ‖φprime‖ ^ 4 - 2 * (@inner ℝ _ _ φdot φprime) ^ 2 := by
  unfold nonChiralP2
  rfl

lemma two_mul_nonChiralP2_sub_sq {N : ℕ}
    (φdot φprime : EuclideanSpace ℝ (Fin N)) :
    2 * nonChiralP2 φdot φprime - nonChiralS φdot φprime ^ 2 =
      ‖φdot - φprime‖ ^ 2 * ‖φdot + φprime‖ ^ 2 := by
  rw [nonChiralP2_def, nonChiralS_def]
  have h1 : ‖φdot - φprime‖ ^ 2 =
      ‖φdot‖ ^ 2 - 2 * @inner ℝ _ _ φdot φprime + ‖φprime‖ ^ 2 :=
    norm_sub_sq_real φdot φprime
  have h2 : ‖φdot + φprime‖ ^ 2 =
      ‖φdot‖ ^ 2 + 2 * @inner ℝ _ _ φdot φprime + ‖φprime‖ ^ 2 :=
    norm_add_sq_real φdot φprime
  rw [h1, h2]
  ring

/-- The Modified Scalar Lagrangian $\mathcal{L} = \frac{1}{2}(\cosh(\gamma) S +
\sinh(\gamma) \sqrt{2 P^2 - S^2})$ for $N$ non-chiral bosons. -/
noncomputable def modifiedScalarLagrangian {N : ℕ}
    (γ : ℝ) (φdot φprime : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (Real.cosh γ * nonChiralS φdot φprime +
    Real.sinh γ * Real.sqrt (2 * nonChiralP2 φdot φprime - nonChiralS φdot φprime ^ 2)) / 2

theorem modifiedScalarLagrangian_def {N : ℕ}
    (γ : ℝ) (φdot φprime : EuclideanSpace ℝ (Fin N)) :
    modifiedScalarLagrangian γ φdot φprime =
      (Real.cosh γ * nonChiralS φdot φprime +
        Real.sinh γ *
          Real.sqrt (2 * nonChiralP2 φdot φprime - nonChiralS φdot φprime ^ 2)) / 2 := by
  unfold modifiedScalarLagrangian
  rfl

end Papers.arxiv_2403_18242
