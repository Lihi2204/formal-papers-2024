module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.Domain
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak

/-!
# Section 3: Temporal Semi-Discretisation

This module formalizes Section 3 (`sec:semi-disc`) of Barrenechea, Pryer, and Trenam
(`arXiv:2410.05040`), studying the implicit backward Euler temporal semi-discretisation of the
drift-diffusion problem on `H¹₀(Ω)`:

* Energy-weighted semi-discrete norm `semiDiscreteNormSq` and `semiDiscreteNorm` together with
  equivalence to the `H¹₀(Ω)` norm for `0 < τ`.
* Semi-discrete bilinear form `cA` and bundled continuous bilinear form `cAL` on
  `H¹₀(Ω) × H¹₀(Ω)`, plus its energy-form bridge `cA_eq_inner_add_energyFormH1`.
* Coercivity (`lem:time-disc-coerc`) under either `Δψ ≤ 0` a.e.
  (`time_disc_coerc_of_laplacian_nonpos`, `isCoercive_cAL_of_laplacian_nonpos`) or a time-step
  restriction using `H¹₀(Ω) ↪ L⁶(Ω)` for `1 ≤ d ≤ 3` (`time_disc_coerc_of_timestep`,
  `time_disc_coerc_of_timestep_div`, `exists_sobolevL6_timestep_coercive`).
* Boundedness (`lem:dd-semi-boundedness`) via Poincaré (`abs_cA_le`,
  `cA_le_mul_semiDiscreteNorm`, `exists_poincare_cA_bound`).
* Stepwise existence and uniqueness via Lax–Milgram (`existsUnique_semiDiscreteStep`,
  `semiDiscreteStep`, `semiDiscreteSeq`, `semiDiscreteSeqH1`).
* Discrete energy stability (`semiDiscrete_stability`, `semiDiscrete_sum_sq_grad_le`).
* Repaired two-sided semi-discrete maximum principle `0 ≤ uⁿ ≤ M` a.e.
  (`lem:semi-discrete-maximum-principle`, `semiDiscreteSeq_nonneg_ae`,
  `semiDiscreteSeq_le_ae`, `semiDiscreteSeq_nonneg_le_ae`).

## Source correspondence

Anchored to `BAIL_proceedings_clean.tex`:
* `\label{sec:semi-disc}` and `\label{eq:dd-semi}`: `semiDiscreteNorm`, `cA`, `cAL`,
  `semiDiscreteStep`, `semiDiscreteSeq`, `semiDiscreteSeqH1`.
* `\label{lem:time-disc-coerc}`: `time_disc_coerc_of_laplacian_nonpos`,
  `isCoercive_cAL_of_laplacian_nonpos`, `abs_integral_laplacian_mul_sq_le`,
  `time_disc_coerc_of_timestep`, `time_disc_coerc_of_timestep_div`,
  `exists_sobolevL6_timestep_coercive`.
* `\label{lem:dd-semi-boundedness}`: `abs_cA_le`, `cA_le_mul_semiDiscreteNorm`,
  `exists_poincare_cA_bound`.
* Existence and uniqueness corollary, stability lemma, and
  `\label{lem:semi-discrete-maximum-principle}`:
  `existsUnique_semiDiscreteStep`, `semiDiscrete_stability`, `semiDiscrete_sum_sq_grad_le`,
  `semiDiscreteSeq_nonneg_ae`, `semiDiscreteSeq_le_ae`, `semiDiscreteSeq_nonneg_le_ae`.

## Source clarifications

In Lemma `lem:semi-discrete-maximum-principle` (`BAIL_proceedings_clean.tex`, lines 547–553), the
lower bound `inf_Ω u⁰ ≤ inf_Ω uⁿ` does not hold in general under homogeneous Dirichlet boundary
conditions `uⁿ ∈ H¹₀(Ω)` (for example on `Ω = (0, 1)` with `u₀ ≡ 1`, vanishing boundary trace
forces `essInf uⁿ = 0 < 1 = essInf u₀`). The formalization proves the sharp two-sided a.e. bound
`0 ≤ uⁿ ≤ M` from `0 ≤ u₀ ≤ M` a.e. (`M ≥ 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_05040

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section SemiDiscreteNorm

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Squared energy-weighted semi-discrete norm `‖w‖²_{L²(Ω)} + τ ‖∇w‖²_{L²(Ω)}`. -/
def semiDiscreteNormSq (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
    τ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2

/-- Definitional unfolding of `semiDiscreteNormSq`. -/
theorem semiDiscreteNormSq_def (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    semiDiscreteNormSq τ w =
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
        τ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by rfl

/-- Nonnegativity of `semiDiscreteNormSq τ w` for `0 ≤ τ`. -/
theorem semiDiscreteNormSq_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (w : TauCeti.W1p0 volume Ω 2) :
    0 ≤ semiDiscreteNormSq τ w := by
  rw [semiDiscreteNormSq_def]
  positivity

/-- Energy-weighted semi-discrete norm `(‖w‖²_{L²(Ω)} + τ ‖∇w‖²_{L²(Ω)})^{1/2}`. -/
def semiDiscreteNorm (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) : ℝ :=
  Real.sqrt (semiDiscreteNormSq τ w)

/-- Definitional unfolding of `semiDiscreteNorm`. -/
theorem semiDiscreteNorm_def (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    semiDiscreteNorm τ w = Real.sqrt (semiDiscreteNormSq τ w) := by rfl

/-- Nonnegativity of `semiDiscreteNorm τ w`. -/
theorem semiDiscreteNorm_nonneg (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    0 ≤ semiDiscreteNorm τ w :=
  Real.sqrt_nonneg _

/-- Squaring `semiDiscreteNorm τ w` recovers `semiDiscreteNormSq τ w` for `0 ≤ τ`. -/
theorem semiDiscreteNorm_sq {τ : ℝ} (hτ : 0 ≤ τ) (w : TauCeti.W1p0 volume Ω 2) :
    semiDiscreteNorm τ w ^ 2 = semiDiscreteNormSq τ w :=
  Real.sq_sqrt (semiDiscreteNormSq_nonneg hτ w)

/-- Lower norm equivalence `min 1 τ * ‖w‖² ≤ semiDiscreteNormSq τ w` in `H¹₀(Ω)`. -/
theorem min_mul_norm_sq_le_semiDiscreteNormSq (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    min 1 τ * ‖w‖ ^ 2 ≤ semiDiscreteNormSq τ w := by
  rw [semiDiscreteNormSq_def, ← Submodule.norm_coe w,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (min_le_right 1 τ) (sq_nonneg _))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 τ) (sq_nonneg _)

/-- Upper norm equivalence `semiDiscreteNormSq τ w ≤ max 1 τ * ‖w‖²` in `H¹₀(Ω)`. -/
theorem semiDiscreteNormSq_le_max_mul_norm_sq (τ : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    semiDiscreteNormSq τ w ≤ max 1 τ * ‖w‖ ^ 2 := by
  rw [semiDiscreteNormSq_def, ← Submodule.norm_coe w,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 τ) (sq_nonneg _))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 τ) (sq_nonneg _)

end SemiDiscreteNorm

section SemiDiscreteBilinearForm

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The backward-Euler semi-discrete bilinear form
`𝒜(w, v) = ⟨w, v⟩_{L²(Ω)} + τ (a(w, v) + b(w, v))` on `H¹₀(Ω) × H¹₀(Ω)`. -/
def cA (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ) (w v : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
    TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ + τ * (formA w v + formB ψ w v)

/-- Definitional unfolding of `cA`. -/
theorem cA_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ) (w v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ w v = ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ + τ * (formA w v + formB ψ w v) := by rfl

private lemma formA_eq_inner (w v : TauCeti.W1p0 volume Ω 2) :
    formA w v = ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  rw [formA_def, L2.inner_def]

private lemma value_coe_add (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p.value ((w₁ + w₂ : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.value (w₁ : TauCeti.W1p volume Ω 2) +
        TauCeti.W1p.value (w₂ : TauCeti.W1p volume Ω 2) := by
  rw [← TauCeti.W1p0.valueL_apply, map_add, TauCeti.W1p0.valueL_apply,
    TauCeti.W1p0.valueL_apply]

private lemma value_coe_smul (c : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p.value ((c • w : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) := by
  rw [← TauCeti.W1p0.valueL_apply, map_smul, TauCeti.W1p0.valueL_apply]

private lemma gradient_coe_add (w₁ w₂ : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p.gradient ((w₁ + w₂ : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume Ω 2) +
        TauCeti.W1p.gradient (w₂ : TauCeti.W1p volume Ω 2) := by
  rw [Submodule.coe_add, TauCeti.W1p.gradient_add]

private lemma gradient_coe_smul (c : ℝ) (w : TauCeti.W1p0 volume Ω 2) :
    TauCeti.W1p.gradient ((c • w : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
  rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

private lemma formA_add_left (w₁ w₂ v : TauCeti.W1p0 volume Ω 2) :
    formA (w₁ + w₂) v = formA w₁ v + formA w₂ v := by
  simp only [formA_eq_inner, gradient_coe_add, inner_add_left]

private lemma formA_smul_left (c : ℝ) (w v : TauCeti.W1p0 volume Ω 2) :
    formA (c • w) v = c * formA w v := by
  simp only [formA_eq_inner, gradient_coe_smul, real_inner_smul_left]

private lemma formA_add_right (w v₁ v₂ : TauCeti.W1p0 volume Ω 2) :
    formA w (v₁ + v₂) = formA w v₁ + formA w v₂ := by
  simp only [formA_eq_inner, gradient_coe_add, inner_add_right]

private lemma formA_smul_right (c : ℝ) (w v : TauCeti.W1p0 volume Ω 2) :
    formA w (c • v) = c * formA w v := by
  simp only [formA_eq_inner, gradient_coe_smul, real_inner_smul_right]

private lemma formB_eq_formBL2 (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p0 volume Ω 2) :
    formB ψ w v = formBL2 ψ (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) v := by
  rw [formB_def, formBL2_def]

/-- Additivity of `cA ψ τ` in its first `H¹₀(Ω)` argument. -/
theorem cA_add_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ)
    (w₁ w₂ v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ (w₁ + w₂) v = cA ψ τ w₁ v + cA ψ τ w₂ v := by
  simp only [cA_def, value_coe_add, inner_add_left, formA_add_left, formB_eq_formBL2,
    formBL2_add_left]
  ring

/-- Scalar homogeneity of `cA ψ τ` in its first `H¹₀(Ω)` argument. -/
theorem cA_smul_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ c : ℝ)
    (w v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ (c • w) v = c * cA ψ τ w v := by
  simp only [cA_def, value_coe_smul, real_inner_smul_left, formA_smul_left, formB_eq_formBL2,
    formBL2_smul_left]
  ring

/-- Negation of the first `H¹₀(Ω)` argument negates `cA ψ τ`. -/
theorem cA_neg_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ) (w v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ (-w) v = -cA ψ τ w v := by
  rw [← neg_one_smul ℝ w, cA_smul_left, neg_one_mul]

/-- Additivity of `cA ψ τ` in its second `H¹₀(Ω)` argument. -/
theorem cA_add_right (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ)
    (w v₁ v₂ : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ w (v₁ + v₂) = cA ψ τ w v₁ + cA ψ τ w v₂ := by
  simp only [cA_def, value_coe_add, inner_add_right, formA_add_right, formB_eq_formBL2,
    formBL2_add_right]
  ring

/-- Scalar homogeneity of `cA ψ τ` in its second `H¹₀(Ω)` argument. -/
theorem cA_smul_right (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ c : ℝ)
    (w v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ w (c • v) = c * cA ψ τ w v := by
  simp only [cA_def, value_coe_smul, real_inner_smul_right, formA_smul_right, formB_eq_formBL2,
    formBL2_smul_right]
  ring

private lemma norm_value_coe_le (w : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤ ‖w‖ :=
  (Submodule.norm_coe w).symm ▸ TauCeti.W1p.norm_value_le _

private lemma norm_gradient_coe_le (w : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ≤ ‖w‖ :=
  (Submodule.norm_coe w).symm ▸ TauCeti.W1p.norm_gradient_le _

private lemma abs_cA_le_norm_mul (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ)
    (w v : TauCeti.W1p0 volume Ω 2) :
    |cA ψ τ w v| ≤ (1 + |τ| * (1 + ‖gradWkp ψ‖)) * ‖w‖ * ‖v‖ := by
  have h1 : |⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ| ≤ ‖w‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_value_coe_le w) (norm_value_coe_le v) (norm_nonneg _) (norm_nonneg _))
  have hA : |formA w v| ≤ ‖w‖ * ‖v‖ := (abs_formA_le w v).trans
    (mul_le_mul (norm_gradient_coe_le w) (norm_gradient_coe_le v) (norm_nonneg _) (norm_nonneg _))
  have hB : |formB ψ w v| ≤ ‖gradWkp ψ‖ * (‖w‖ * ‖v‖) := by
    rw [formB_def, ← formBL2_def]
    refine (abs_formBL2_le ψ _ v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_value_coe_le w) (norm_gradient_coe_le v)
      (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  rw [cA_def]
  calc |⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ + τ * (formA w v + formB ψ w v)|
      ≤ ‖w‖ * ‖v‖ + |τ| * (‖w‖ * ‖v‖ + ‖gradWkp ψ‖ * (‖w‖ * ‖v‖)) :=
        (abs_add_le _ _).trans (add_le_add h1 (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add hA hB)) (abs_nonneg _)))
    _ = (1 + |τ| * (1 + ‖gradWkp ψ‖)) * ‖w‖ * ‖v‖ := by ring

/-- The semi-discrete bilinear form `cA ψ τ` bundled as a continuous bilinear map on `H¹₀(Ω)`. -/
def cAL (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun v ↦ cA ψ τ w v
          map_add' := fun v₁ v₂ ↦ cA_add_right ψ τ w v₁ v₂
          map_smul' := fun c v ↦ by simpa using cA_smul_right ψ τ c w v }
      map_add' := fun w₁ w₂ ↦ by ext v; exact cA_add_left ψ τ w₁ w₂ v
      map_smul' := fun c w ↦ by ext v; simpa using cA_smul_left ψ τ c w v }
    (1 + |τ| * (1 + ‖gradWkp ψ‖))
    fun w v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      exact abs_cA_le_norm_mul ψ τ w v

@[simp]
theorem cAL_apply (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ) (w v : TauCeti.W1p0 volume Ω 2) :
    cAL ψ τ w v = cA ψ τ w v := by rfl

/-- Bridge expressing `cA ψ τ w v` via the `L²` pairing and `TauCeti.PDE.energyFormH1`. -/
theorem cA_eq_inner_add_energyFormH1 (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ : ℝ)
    (w v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ w v =
      ⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
        τ * TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
          (fun x ↦ -clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ)
          (w : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) := by
  rw [cA_def, formA_add_formB_eq_energyFormH1]

end SemiDiscreteBilinearForm

section CoercivityAndBoundedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Lemma `lem:time-disc-coerc` (Sign case)**: if `Δψ ≤ 0` a.e. on `Ω` and `0 ≤ τ`, then
`cA ψ τ w w ≥ ‖w‖²_{L²(Ω)} + τ ‖∇w‖²_{L²(Ω)}` for all `w ∈ H¹₀(Ω)`. -/
theorem time_disc_coerc_of_laplacian_nonpos {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (w : TauCeti.W1p0 volume Ω 2) :
    semiDiscreteNormSq τ w ≤ cA ψ τ w w := by
  have hnonpos : ∫ x in Ω, laplacianWkp ψ x *
      (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 ≤ 0 :=
    integral_nonpos_of_ae (hΔ.mono fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _))
  have hgrad : ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      formA w w + formB ψ w w := by
    rw [laplacian_sign]
    linarith
  rw [semiDiscreteNormSq_def, cA_def, real_inner_self_eq_norm_sq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad hτ)

/-- Bundled coercivity `IsCoercive (cAL ψ τ)` when `Δψ ≤ 0` a.e. on `Ω` and `0 < τ`. -/
theorem isCoercive_cAL_of_laplacian_nonpos {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    IsCoercive (cAL ψ τ) := by
  refine ⟨min 1 τ, lt_min zero_lt_one hτ, fun w ↦ ?_⟩
  rw [cAL_apply, mul_assoc, ← sq]
  exact (min_mul_norm_sq_le_semiDiscreteNormSq τ w).trans
    (time_disc_coerc_of_laplacian_nonpos hΔ hτ.le w)

private lemma holderTriple_three_six_two : ENNReal.HolderTriple 3 6 2 := by
  refine ⟨?_⟩
  rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
  exact NNReal.coe_inj.mp (by push_cast; norm_num)

private lemma rpow_two_one_half_eq_toReal_eLpNorm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 μ).toReal := by
  have he := hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hto := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)] at hto
  rw [one_div]
  exact hto.symm

/-- Hölder estimate `|∫_Ω (Δψ) w²| ≤ ‖Δψ‖_{L³(Ω)} ‖w‖_{L⁶(Ω)} ‖w‖_{L²(Ω)}` on bounded `Ω`. -/
theorem abs_integral_laplacian_mul_sq_le
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : TauCeti.W1p0 volume Ω 2)
    (hw6 : MemLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    |∫ x in Ω, laplacianWkp ψ x *
        (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2| ≤
      laplacianL3Norm ψ *
        (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) :
            EuclideanSpace ℝ (Fin d) → ℝ) 6
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ := by
  have : ENNReal.HolderTriple 3 6 2 := holderTriple_three_six_two
  have hlap3 : MemLp (laplacianWkp ψ) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_three_laplacianWkp hbdd ψ
  have hval2 : MemLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))
  have hprod2 : MemLp (fun x ↦ laplacianWkp ψ x *
      TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hlap3.fun_mul hw6
  have hnorm_le : |∫ x in Ω, laplacianWkp ψ x *
        (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2| ≤
      ∫ x in Ω, ‖laplacianWkp ψ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x‖ *
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq, ← mul_assoc, abs_mul]
  have hholder22 : ∫ x in Ω, ‖laplacianWkp ψ x *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x‖ *
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x‖ ≤
      (eLpNorm (fun x ↦ laplacianWkp ψ x *
          TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ := by
    have hp2 : MemLp (fun x ↦ laplacianWkp ψ x *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hprod2
    have hv2 : MemLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hval2
    have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hp2 hv2
    rw [rpow_two_one_half_eq_toReal_eLpNorm hprod2, rpow_two_one_half_eq_toReal_eLpNorm hval2,
      ← Lp.norm_def] at hmul
    exact hmul
  have heLp : (eLpNorm (fun x ↦ laplacianWkp ψ x *
        TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      laplacianL3Norm ψ * (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (· * ·) 1 continuous_mul
      hlap3.aestronglyMeasurable hw6.aestronglyMeasurable (p := 3) (q := 6) (r := 2)
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [NNReal.coe_one, one_mul, norm_mul, le_refl])
    simp only [ENNReal.coe_one, one_mul] at hle
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hlap3.eLpNorm_ne_top hw6.eLpNorm_ne_top) hle
    rw [ENNReal.toReal_mul] at hto
    exact hto
  exact hnorm_le.trans (hholder22.trans (mul_le_mul_of_nonneg_right heLp (norm_nonneg _)))

private lemma real_timestep_algebra {I L3 nw ng τ C_Sob : ℝ}
    (hτ : 0 ≤ τ) (hI : I ≤ L3 * (C_Sob * ng) * nw) (hstep : τ * (C_Sob ^ 2 * L3 ^ 2) < 4) :
    (1 / 2 : ℝ) * (nw ^ 2 + τ * ng ^ 2) ≤ nw ^ 2 + τ * ng ^ 2 - (τ / 2) * I := by
  have hyoung : (τ / 2) * I ≤
      (1 / 8 : ℝ) * τ ^ 2 * C_Sob ^ 2 * L3 ^ 2 * ng ^ 2 + (1 / 2 : ℝ) * nw ^ 2 := by
    have hmul : (τ / 2) * I ≤ (τ / 2 * (L3 * (C_Sob * ng))) * nw :=
      (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by ring)
    have hs : 0 ≤ (1 / 2 : ℝ) * (τ / 2 * (L3 * (C_Sob * ng)) - nw) ^ 2 := by positivity
    have hid : (1 / 2 : ℝ) * (τ / 2 * (L3 * (C_Sob * ng))) ^ 2 + (1 / 2 : ℝ) * nw ^ 2 -
        (τ / 2 * (L3 * (C_Sob * ng))) * nw =
        (1 / 2 : ℝ) * (τ / 2 * (L3 * (C_Sob * ng)) - nw) ^ 2 := by ring
    have hsq : (τ / 2 * (L3 * (C_Sob * ng))) * nw ≤
        (1 / 8 : ℝ) * τ ^ 2 * C_Sob ^ 2 * L3 ^ 2 * ng ^ 2 + (1 / 2 : ℝ) * nw ^ 2 := by linarith
    exact hmul.trans hsq
  have hcoeff : 0 ≤ (1 / 8 : ℝ) * (τ * (4 - τ * (C_Sob ^ 2 * L3 ^ 2))) * ng ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hτ (sub_nonneg.mpr hstep.le)))
      (sq_nonneg ng)
  have hid : (τ * ng ^ 2 - (1 / 8 : ℝ) * τ ^ 2 * C_Sob ^ 2 * L3 ^ 2 * ng ^ 2) -
      (1 / 2 : ℝ) * τ * ng ^ 2 =
      (1 / 8 : ℝ) * (τ * (4 - τ * (C_Sob ^ 2 * L3 ^ 2))) * ng ^ 2 := by ring
  linarith

/-- **Lemma `lem:time-disc-coerc` (Time-step case, multiplicative form)**: under the Sobolev
embedding `H¹₀(Ω) ↪ L⁶(Ω)` and `τ * (C_Sob ^ 2 * ‖Δψ‖_{L³(Ω)} ^ 2) < 4`, we have
`(1/2) * (‖w‖²_{L²(Ω)} + τ ‖∇w‖²_{L²(Ω)}) ≤ cA ψ τ w w`. -/
theorem time_disc_coerc_of_timestep
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ C_Sob : ℝ} (hτ : 0 ≤ τ)
    (hSob : ∀ u : TauCeti.W1p0 volume Ω 2,
      MemLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C_Sob * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)
    (hstep : τ * (C_Sob ^ 2 * laplacianL3Norm ψ ^ 2) < 4)
    (w : TauCeti.W1p0 volume Ω 2) :
    (1 / 2 : ℝ) * semiDiscreteNormSq τ w ≤ cA ψ τ w w := by
  obtain ⟨hw6, hwSob⟩ := hSob w
  have hhol := abs_integral_laplacian_mul_sq_le hbdd ψ w hw6
  have hI_le : ∫ x in Ω, laplacianWkp ψ x *
        (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 ≤
      laplacianL3Norm ψ * (C_Sob * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖) *
        ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ :=
    (le_abs_self _).trans (hhol.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwSob (laplacianL3Norm_nonneg ψ)) (norm_nonneg _)))
  have halg := real_timestep_algebra hτ hI_le hstep
  rw [semiDiscreteNormSq_def, cA_def, real_inner_self_eq_norm_sq, laplacian_sign]
  exact halg.trans_eq (by ring)

/-- **Lemma `lem:time-disc-coerc` (Time-step case, reciprocal form)**: when `0 < C_Sob` and
`0 < ‖Δψ‖_{L³(Ω)}`, the condition `τ < 4 / (C_Sob ^ 2 * ‖Δψ‖_{L³(Ω)} ^ 2)` gives
`(1/2) * (‖w‖²_{L²(Ω)} + τ ‖∇w‖²_{L²(Ω)}) ≤ cA ψ τ w w`. -/
theorem time_disc_coerc_of_timestep_div
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ C_Sob : ℝ} (hτ : 0 ≤ τ)
    (hC : 0 < C_Sob) (hΔpos : 0 < laplacianL3Norm ψ)
    (hSob : ∀ u : TauCeti.W1p0 volume Ω 2,
      MemLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C_Sob * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)
    (hstep : τ < 4 / (C_Sob ^ 2 * laplacianL3Norm ψ ^ 2))
    (w : TauCeti.W1p0 volume Ω 2) :
    (1 / 2 : ℝ) * semiDiscreteNormSq τ w ≤ cA ψ τ w w := by
  have hden : 0 < C_Sob ^ 2 * laplacianL3Norm ψ ^ 2 := by positivity
  exact time_disc_coerc_of_timestep hbdd ψ hτ hSob ((lt_div_iff₀ hden).mp hstep) w

/-- Bundled coercivity `IsCoercive (cAL ψ τ)` from an explicit `H¹₀(Ω) ↪ L⁶(Ω)` bound and
`τ * (C_Sob ^ 2 * ‖Δψ‖_{L³(Ω)} ^ 2) < 4`. -/
theorem isCoercive_cAL_of_timestep
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ C_Sob : ℝ} (hτ : 0 < τ)
    (hSob : ∀ u : TauCeti.W1p0 volume Ω 2,
      MemLp (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C_Sob * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)
    (hstep : τ * (C_Sob ^ 2 * laplacianL3Norm ψ ^ 2) < 4) :
    IsCoercive (cAL ψ τ) := by
  refine ⟨(1 / 2 : ℝ) * min 1 τ, mul_pos (by norm_num) (lt_min zero_lt_one hτ), fun w ↦ ?_⟩
  rw [cAL_apply, mul_assoc, ← sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left
      (min_mul_norm_sq_le_semiDiscreteNormSq τ w) (by norm_num)).trans
    (time_disc_coerc_of_timestep hbdd ψ hτ.le hSob hstep w)

/-- Existential time-step coercivity on bounded domains `Ω ⊂ ℝ^d` (`1 ≤ d ≤ 3`) via
`exists_sobolevL6_const`. -/
theorem exists_sobolevL6_timestep_coercive (hd₁ : 1 ≤ d) (hd₃ : d ≤ 3)
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    ∃ C_Sob : ℝ, 0 < C_Sob ∧ ∀ {τ : ℝ}, 0 < τ →
      τ * (C_Sob ^ 2 * laplacianL3Norm ψ ^ 2) < 4 → IsCoercive (cAL ψ τ) := by
  obtain ⟨C_Sob, hC_pos, hSob⟩ := exists_sobolevL6_const hd₁ hd₃ hbdd
  exact ⟨C_Sob, hC_pos, fun hτ hstep ↦ isCoercive_cAL_of_timestep hbdd ψ hτ hSob hstep⟩

/-- **Lemma `lem:dd-semi-boundedness`**: `|cA ψ τ w v|` is bounded by
`(1 + C_P ‖∇ψ‖_{L^∞(Ω)}) * semiDiscreteNorm τ w * semiDiscreteNorm τ v` for `0 ≤ τ`. -/
theorem abs_cA_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {C_P : ℝ} (hP : 0 ≤ C_P)
    (hPoin : ∀ u : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        C_P * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)
    (w v : TauCeti.W1p0 volume Ω 2) :
    |cA ψ τ w v| ≤ (1 + C_P * ‖gradWkp ψ‖) * semiDiscreteNorm τ w * semiDiscreteNorm τ v := by
  set nw := ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖
  set nv := ‖TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)‖
  set ngw := ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖
  set ngv := ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖
  have h1 : |⟪TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2),
      TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ| ≤ nw * nv :=
    abs_real_inner_le_norm _ _
  have hA : |formA w v| ≤ ngw * ngv := abs_formA_le w v
  have hB : |formB ψ w v| ≤ (C_P * ‖gradWkp ψ‖) * (ngw * ngv) := by
    rw [formB_def, ← formBL2_def]
    exact ((abs_formBL2_le ψ _ v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hPoin w) (norm_nonneg _)) (norm_nonneg _))).trans_eq (by ring)
  have hstep1 : |cA ψ τ w v| ≤ nw * nv + τ * (1 + C_P * ‖gradWkp ψ‖) * (ngw * ngv) := by
    have hAB : |formA w v + formB ψ w v| ≤ (1 + C_P * ‖gradWkp ψ‖) * (ngw * ngv) :=
      ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq (by ring)
    rw [cA_def]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonneg hτ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hAB hτ
  have hC_ge : 1 ≤ 1 + C_P * ‖gradWkp ψ‖ :=
    le_add_of_nonneg_right (mul_nonneg hP (norm_nonneg _))
  have hstep2 : nw * nv + τ * (1 + C_P * ‖gradWkp ψ‖) * (ngw * ngv) ≤
      (1 + C_P * ‖gradWkp ψ‖) * (nw * nv + τ * (ngw * ngv)) := by
    have hval : nw * nv ≤ (1 + C_P * ‖gradWkp ψ‖) * (nw * nv) :=
      le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC_ge
    linarith
  have hcs : nw * nv + τ * (ngw * ngv) ≤ semiDiscreteNorm τ w * semiDiscreteNorm τ v := by
    rw [semiDiscreteNorm_def, semiDiscreteNorm_def,
      ← Real.sqrt_mul (semiDiscreteNormSq_nonneg hτ w)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [semiDiscreteNormSq_def, semiDiscreteNormSq_def]
    nlinarith [mul_nonneg hτ (sq_nonneg (nw * ngv - ngw * nv))]
  exact (hstep1.trans hstep2).trans
    ((mul_le_mul_of_nonneg_left hcs (zero_le_one.trans hC_ge)).trans_eq (mul_assoc _ _ _).symm)

/-- Signed upper bound `cA ψ τ w v ≤ (1 + C_P ‖∇ψ‖_{L^∞}) * |||w||| * |||v|||`. -/
theorem cA_le_mul_semiDiscreteNorm (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ : ℝ} (hτ : 0 ≤ τ)
    {C_P : ℝ} (hP : 0 ≤ C_P)
    (hPoin : ∀ u : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        C_P * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖)
    (w v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ w v ≤ (1 + C_P * ‖gradWkp ψ‖) * semiDiscreteNorm τ w * semiDiscreteNorm τ v :=
  (le_abs_self _).trans (abs_cA_le ψ hτ hP hPoin w v)

/-- Existential boundedness of `cA ψ τ` on bounded domains `Ω ⊂ ℝ^d` (`1 ≤ d`) via
`exists_poincare_const`. -/
theorem exists_poincare_cA_bound (hd : 1 ≤ d)
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ (ψ : TauCeti.Wkp volume Ω ⊤ 2) {τ : ℝ}, 0 ≤ τ →
      ∀ w v : TauCeti.W1p0 volume Ω 2,
        |cA ψ τ w v| ≤
          (1 + C_P * ‖gradWkp ψ‖) * semiDiscreteNorm τ w * semiDiscreteNorm τ v := by
  obtain ⟨C_P, hC_pos, hPoin⟩ := exists_poincare_const hd hbdd
  exact ⟨C_P, hC_pos, fun ψ _ hτ w v ↦ abs_cA_le ψ hτ hC_pos.le hPoin w v⟩

end CoercivityAndBoundedness

section ExistenceUniquenessAndStability

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma innerSL_comp_valueL_apply
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    ((innerSL ℝ u_prev).comp TauCeti.W1p0.valueL) v =
      ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, TauCeti.W1p0.valueL_apply]

/-- **Existence and uniqueness for one step of `\eqref{eq:dd-semi}`**: for any coercive `cAL ψ τ`
and previous-step data `u_prev ∈ L²(Ω)`, there exists a unique `u_next ∈ H¹₀(Ω)` solving
`cA ψ τ u_next v = ⟨u_prev, v⟩_{L²(Ω)}` for all `v ∈ H¹₀(Ω)`. -/
theorem existsUnique_semiDiscreteStep {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! u_next : TauCeti.W1p0 volume Ω 2,
      ∀ v : TauCeti.W1p0 volume Ω 2,
        cA ψ τ u_next v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  simpa only [cAL_apply, innerSL_comp_valueL_apply] using
    hcoerc.existsUnique_forall_eq ((innerSL ℝ u_prev).comp TauCeti.W1p0.valueL)

/-- The unique Lax–Milgram solution `u_next ∈ H¹₀(Ω)` of one semi-discrete step
`\eqref{eq:dd-semi}` from previous-step data `u_prev ∈ L²(Ω)`. -/
def semiDiscreteStep {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p0 volume Ω 2 :=
  hcoerc.solutionOfFunctional ((innerSL ℝ u_prev).comp TauCeti.W1p0.valueL)

/-- Definitional unfolding of `semiDiscreteStep`. -/
theorem semiDiscreteStep_def {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    semiDiscreteStep hcoerc u_prev =
      hcoerc.solutionOfFunctional ((innerSL ℝ u_prev).comp TauCeti.W1p0.valueL) := by rfl

/-- `semiDiscreteStep hcoerc u_prev` satisfies the semi-discrete variational equation
`\eqref{eq:dd-semi}`. -/
theorem semiDiscreteStep_spec {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ (semiDiscreteStep hcoerc u_prev) v =
      ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
  rw [semiDiscreteStep_def, ← cAL_apply, hcoerc.apply_solutionOfFunctional_eq,
    innerSL_comp_valueL_apply]

/-- Uniqueness characterization of `semiDiscreteStep hcoerc u_prev`. -/
theorem eq_semiDiscreteStep {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    {u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_next : TauCeti.W1p0 volume Ω 2}
    (hu : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ u_next v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    u_next = semiDiscreteStep hcoerc u_prev :=
  (existsUnique_semiDiscreteStep hcoerc u_prev).unique hu (semiDiscreteStep_spec hcoerc u_prev)

/-- Iterated backward-Euler semi-discrete sequence `(uⁿ)_{n ≥ 0}` in `L²(Ω)` defined via `Nat.rec`
from initial datum `u₀ ∈ L²(Ω)`. -/
def semiDiscreteSeq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  Nat.rec u₀ fun _ u_prev ↦
    TauCeti.W1p.value ((semiDiscreteStep hcoerc u_prev : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2)

/-- The `H¹₀(Ω)` solution `u^{n+1}` at step `n + 1` corresponding to `semiDiscreteSeq`. -/
def semiDiscreteSeqH1 {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (n : ℕ) : TauCeti.W1p0 volume Ω 2 :=
  semiDiscreteStep hcoerc (semiDiscreteSeq hcoerc u₀ n)

/-- Definitional unfolding of `semiDiscreteSeqH1`. -/
theorem semiDiscreteSeqH1_def {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (n : ℕ) :
    semiDiscreteSeqH1 hcoerc u₀ n = semiDiscreteStep hcoerc (semiDiscreteSeq hcoerc u₀ n) := by
  rfl

/-- At `n = 0`, `semiDiscreteSeq` equals the initial datum `u₀`. -/
@[simp]
theorem semiDiscreteSeq_zero {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    semiDiscreteSeq hcoerc u₀ 0 = u₀ := by rfl

/-- At `n + 1`, `semiDiscreteSeq` is the `L²(Ω)` value of `semiDiscreteSeqH1 hcoerc u₀ n`. -/
theorem semiDiscreteSeq_succ {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (n : ℕ) :
    semiDiscreteSeq hcoerc u₀ (n + 1) =
      TauCeti.W1p.value (semiDiscreteSeqH1 hcoerc u₀ n : TauCeti.W1p volume Ω 2) := by rfl

/-- Variational characterization of each step `semiDiscreteSeqH1 hcoerc u₀ n` solving
`\eqref{eq:dd-semi}`. -/
theorem semiDiscreteSeq_spec {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (n : ℕ) (v : TauCeti.W1p0 volume Ω 2) :
    cA ψ τ (semiDiscreteSeqH1 hcoerc u₀ n) v =
      ⟪semiDiscreteSeq hcoerc u₀ n, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ :=
  semiDiscreteStep_spec hcoerc (semiDiscreteSeq hcoerc u₀ n) v

/-- Single-step semi-discrete stability estimate for any solution `u_next ∈ H¹₀(Ω)` of
`\eqref{eq:dd-semi}` when `Δψ ≤ 0` a.e. and `0 ≤ τ`. -/
theorem semiDiscrete_stability_of_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u_next : TauCeti.W1p0 volume Ω 2}
    (hu : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ u_next v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u_prev‖ ^ 2 -
        τ * ‖TauCeti.W1p.gradient (u_next : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  have hcoerc := (time_disc_coerc_of_laplacian_nonpos hΔ hτ u_next).trans_eq (hu u_next)
  rw [semiDiscreteNormSq_def] at hcoerc
  have hcs : ⟪u_prev, TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖u_prev‖ ^ 2 +
        (1 / 2 : ℝ) * ‖TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm u_prev
      (TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2)))
    nlinarith [sq_nonneg (‖u_prev‖ - ‖TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2)‖)]
  linarith

/-- **Semi-discrete stability**: for `Δψ ≤ 0` a.e. and `0 ≤ τ`,
`(1/2) ‖u^{n+1}‖²_{L²(Ω)} ≤ (1/2) ‖u^n‖²_{L²(Ω)} - τ ‖∇u^{n+1}‖²_{L²(Ω)}`. -/
theorem semiDiscrete_stability {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    (hτ : 0 ≤ τ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    (1 / 2 : ℝ) * ‖semiDiscreteSeq hcoerc u₀ (n + 1)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖semiDiscreteSeq hcoerc u₀ n‖ ^ 2 -
        τ * ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ n :
          TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  rw [semiDiscreteSeq_succ]
  exact semiDiscrete_stability_of_eq hΔ hτ (semiDiscreteSeq_spec hcoerc u₀ n)

/-- Telescoped semi-discrete stability sum over `k ∈ Finset.range n`:
`(1/2) ‖u^n‖²_{L²(Ω)} + τ ∑_{k < n} ‖∇u^{k+1}‖²_{L²(Ω)} ≤ (1/2) ‖u₀‖²_{L²(Ω)}`. -/
theorem semiDiscrete_sum_sq_grad_le {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    (hτ : 0 ≤ τ)
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    (1 / 2 : ℝ) * ‖semiDiscreteSeq hcoerc u₀ n‖ ^ 2 +
        τ * ∑ k ∈ Finset.range n,
          ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ k :
            TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u₀‖ ^ 2 := by
  induction n with
  | zero => simp only [semiDiscreteSeq_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero, le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [semiDiscrete_stability hcoerc hΔ hτ u₀ n]

end ExistenceUniquenessAndStability

section MaximumPrinciple

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma value_eq_zero_of_semiDiscreteNormSq_nonpos {τ : ℝ} (hτ : 0 ≤ τ)
    {v : TauCeti.W1p0 volume Ω 2} (hv : semiDiscreteNormSq τ v ≤ 0) :
    TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) = 0 := by
  rw [semiDiscreteNormSq_def] at hv
  have hsq : ‖TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg hτ (sq_nonneg ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma integral_value_mul_posPart_eq_norm_sq
    (u : TauCeti.W1p volume Ω 2) :
    ⟪TauCeti.W1p.value u,
      TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num : (2 : ENNReal) ≠ ⊤) u)⟫_ℝ =
      ‖TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num : (2 : ENNReal) ≠ ⊤) u)‖ ^ 2 := by
  set pos := TauCeti.W1p.posPart (by norm_num : (2 : ENNReal) ≠ ⊤) u
  have hpos_ae :
      ⇑(TauCeti.W1p.value pos) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ max (TauCeti.W1p.value u x) 0 := by
    change ⇑(TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) u)) =ᵐ[_] _
    rw [TauCeti.W1p.value_posPart]
    exact Lp.coeFn_posPart (TauCeti.W1p.value u)
  rw [TauCeti.W1p.inner_value_eq_setIntegral,
    ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq pos]
  refine integral_congr_ae (hpos_ae.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]
  rcases le_or_gt 0 (TauCeti.W1p.value u x) with h | h
  · rw [max_eq_left h, sq]
  · rw [max_eq_right h.le, mul_zero, sq, mul_zero]

private lemma l2_inner_eq_setIntegral
    (f g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪f, g⟫_ℝ = ∫ x in Ω, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_posPartAbove_sq_le_inner_sub {M : ℝ} (hM : 0 ≤ M)
    (u : TauCeti.W1p volume Ω 2)
    (u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hprev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u_prev x ≤ M) :
    ‖TauCeti.W1p.value (TauCeti.W1p.posPartAbove (by norm_num : (2 : ENNReal) ≠ ⊤) hM u)‖ ^ 2 ≤
      ⟪TauCeti.W1p.value u, TauCeti.W1p.value
          (TauCeti.W1p.posPartAbove (by norm_num : (2 : ENNReal) ≠ ⊤) hM u)⟫_ℝ -
        ⟪u_prev, TauCeti.W1p.value
          (TauCeti.W1p.posPartAbove (by norm_num : (2 : ENNReal) ≠ ⊤) hM u)⟫_ℝ := by
  set pos := TauCeti.W1p.posPartAbove (by norm_num : (2 : ENNReal) ≠ ⊤) hM u
  have hv_ae := TauCeti.W1p.value_posPartAbove_ae (by norm_num : (2 : ENNReal) ≠ ⊤) hM u
  have hmv := Lp.memLp (TauCeti.W1p.value pos)
  have hiu : Integrable (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value pos x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_mul hmv
  have hip : Integrable (fun x ↦ u_prev x * TauCeti.W1p.value pos x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp u_prev).integrable_mul hmv
  have hiv : Integrable (fun x ↦ (TauCeti.W1p.value pos x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hmv.integrable_mul hmv).congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    TauCeti.W1p.inner_value_eq_setIntegral, l2_inner_eq_setIntegral, ← integral_sub hiu hip]
  refine integral_mono_ae hiv (hiu.sub hip) ?_
  filter_upwards [hv_ae, hprev] with x hvx hpx
  dsimp only [pos] at hvx ⊢
  rw [hvx]
  rcases le_or_gt (TauCeti.W1p.value u x) M with h | h
  · simp only [max_eq_right (sub_nonpos.mpr h), sq, mul_zero, sub_self, le_refl]
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    have hmul : 0 ≤ (TauCeti.W1p.value u x - M) * (M - u_prev x) :=
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hpx)
    have hid : TauCeti.W1p.value u x * (TauCeti.W1p.value u x - M) -
        u_prev x * (TauCeti.W1p.value u x - M) - (TauCeti.W1p.value u x - M) ^ 2 =
        (TauCeti.W1p.value u x - M) * (M - u_prev x) := by ring
    linarith

/-- Single-step non-negativity for `\eqref{eq:dd-semi}`: if `Δψ ≤ 0` a.e., `0 ≤ τ`, and
`0 ≤ u_prev` a.e., then `0 ≤ u_next` a.e. -/
theorem semiDiscreteStep_nonneg_ae_of_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ)
    {u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hprev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u_prev x)
    {u_next : TauCeti.W1p0 volume Ω 2}
    (hu : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ u_next v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2) x := by
  let u : TauCeti.W1p volume Ω 2 := (u_next : TauCeti.W1p volume Ω 2)
  let neg_w1p := TauCeti.W1p.negPart (by norm_num : (2 : ENNReal) ≠ ⊤) u
  let v : TauCeti.W1p0 volume Ω 2 :=
    ⟨neg_w1p, TauCeti.W1p.negPart_mem_w1p0Submodule (by norm_num) u_next.2⟩
  have hv_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x = max (-TauCeti.W1p.value u x) 0 :=
    TauCeti.W1p.value_negPart_ae (by norm_num) u
  have hv_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x :=
    hv_ae.mono fun _ hx ↦ hx.symm ▸ le_max_right _ _
  have hrhs : 0 ≤ ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ := by
    rw [l2_inner_eq_setIntegral]
    exact integral_nonneg_of_ae (hprev.and hv_nonneg |>.mono fun x ⟨h1, h2⟩ ↦ mul_nonneg h1 h2)
  have hvv_eq : cA ψ τ (-u_next) v = cA ψ τ v v := by
    have hv_eq : (v : TauCeti.W1p volume Ω 2) =
        TauCeti.W1p.posPart (by norm_num : (2 : ENNReal) ≠ ⊤) (-u) :=
      TauCeti.W1p.negPart_def (by norm_num) u
    rw [cA_eq_inner_add_energyFormH1, cA_eq_inner_add_energyFormH1, Submodule.coe_neg]
    change ⟪TauCeti.W1p.value (-u), TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ +
        τ * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) (fun x ↦ -clampedGradWkp ψ x)
          (clampedNegLaplacianWkp ψ) (-u) (v : TauCeti.W1p volume Ω 2) = _
    rw [hv_eq, integral_value_mul_posPart_eq_norm_sq (-u), real_inner_self_eq_norm_sq,
      TauCeti.PDE.energyFormH1_posPart_right (-u)]
  have hcoerc : semiDiscreteNormSq τ v ≤ 0 := by
    refine (time_disc_coerc_of_laplacian_nonpos hΔ hτ v).trans ?_
    rw [← hvv_eq, cA_neg_left, hu v]
    linarith
  have hv_val_zero := value_eq_zero_of_semiDiscreteNormSq_nonpos hτ hcoerc
  filter_upwards [hv_ae, hv_val_zero ▸ Lp.coeFn_zero ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz
  rw [hz, Pi.zero_apply] at hx
  linarith [le_max_left (-TauCeti.W1p.value u x) 0]

/-- Single-step upper bound for `\eqref{eq:dd-semi}`: if `Δψ ≤ 0` a.e., `0 ≤ τ`, `0 ≤ M`, and
`u_prev ≤ M` a.e., then `u_next ≤ M` a.e. -/
theorem semiDiscreteStep_le_ae_of_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {M : ℝ} (hM : 0 ≤ M)
    {u_prev : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hprev : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u_prev x ≤ M)
    {u_next : TauCeti.W1p0 volume Ω 2}
    (hu : ∀ v : TauCeti.W1p0 volume Ω 2,
      cA ψ τ u_next v = ⟪u_prev, TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2) x ≤ M := by
  let pos_w1p := TauCeti.W1p.posPartAbove (by norm_num : (2 : ENNReal) ≠ ⊤) hM
    (u_next : TauCeti.W1p volume Ω 2)
  let v : TauCeti.W1p0 volume Ω 2 :=
    ⟨pos_w1p, TauCeti.W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hM u_next.2⟩
  have hv_coe : (v : TauCeti.W1p volume Ω 2) = pos_w1p := rfl
  have hv_ae := TauCeti.W1p.value_posPartAbove_ae (by norm_num : (2 : ENNReal) ≠ ⊤) hM
    (u_next : TauCeti.W1p volume Ω 2)
  have hv_inner_le :=
    norm_posPartAbove_sq_le_inner_sub hM (u_next : TauCeti.W1p volume Ω 2) u_prev hprev
  have hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ clampedNegLaplacianWkp ψ x := by
    filter_upwards [clampedNegLaplacianWkp_ae_eq ψ, hΔ] with x hcl hx
    rw [hcl]
    exact neg_nonneg.mpr hx
  have henergy_le := TauCeti.PDE.energyFormH1_posPartAbove_self_le
    (memLp_driftDiffusionIntegrand ψ) hc_nonneg hM (u_next : TauCeti.W1p volume Ω 2)
  have hsq_le : semiDiscreteNormSq τ v ≤ 0 := by
    have h1 := hu v
    rw [cA_eq_inner_add_energyFormH1, hv_coe] at h1
    dsimp only [pos_w1p] at h1
    have h2 := cA_eq_inner_add_energyFormH1 ψ τ v v
    rw [real_inner_self_eq_norm_sq (TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)),
      hv_coe] at h2
    dsimp only [pos_w1p] at h2
    have hle := time_disc_coerc_of_laplacian_nonpos hΔ hτ v
    have hmul := mul_le_mul_of_nonneg_left henergy_le hτ
    linarith
  have hv_val_zero := value_eq_zero_of_semiDiscreteNormSq_nonpos hτ hsq_le
  rw [hv_coe] at hv_val_zero
  filter_upwards [hv_ae, hv_val_zero ▸ Lp.coeFn_zero ℝ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz
  rw [hz, Pi.zero_apply] at hx
  linarith [le_max_left (TauCeti.W1p.value (u_next : TauCeti.W1p volume Ω 2) x - M) 0]

/-- **Lemma `lem:semi-discrete-maximum-principle` (Lower bound)**: when `Δψ ≤ 0` a.e., `0 ≤ τ`,
and `0 ≤ u₀` a.e., every iterate satisfies `0 ≤ uⁿ` a.e. on `Ω`. -/
theorem semiDiscreteSeq_nonneg_ae {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    (hτ : 0 ≤ τ)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u₀ x)
    (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ semiDiscreteSeq hcoerc u₀ n x := by
  induction n with
  | zero => simpa only [semiDiscreteSeq_zero] using h₀
  | succ n ih =>
    rw [semiDiscreteSeq_succ]
    exact semiDiscreteStep_nonneg_ae_of_eq hΔ hτ ih (semiDiscreteSeq_spec hcoerc u₀ n)

/-- **Lemma `lem:semi-discrete-maximum-principle` (Upper bound)**: when `Δψ ≤ 0` a.e., `0 ≤ τ`,
`0 ≤ M`, and `u₀ ≤ M` a.e., every iterate satisfies `uⁿ ≤ M` a.e. on `Ω`. -/
theorem semiDiscreteSeq_le_ae {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ))
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    (hτ : 0 ≤ τ) {M : ℝ} (hM : 0 ≤ M)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u₀ x ≤ M)
    (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      semiDiscreteSeq hcoerc u₀ n x ≤ M := by
  induction n with
  | zero => simpa only [semiDiscreteSeq_zero] using h₀
  | succ n ih =>
    rw [semiDiscreteSeq_succ]
    exact semiDiscreteStep_le_ae_of_eq hΔ hτ hM ih (semiDiscreteSeq_spec hcoerc u₀ n)

/-- **Lemma `lem:semi-discrete-maximum-principle` (Repaired two-sided bound)**: when `Δψ ≤ 0`
a.e., `0 < τ`, and `0 ≤ u₀ ≤ M` a.e. (`0 ≤ M`), every backward-Euler iterate satisfies
`0 ≤ uⁿ ≤ M` a.e. on `Ω`. -/
theorem semiDiscreteSeq_nonneg_le_ae {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    (hτ : 0 < τ) {M : ℝ} (hM : 0 ≤ M)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₀_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u₀ x)
    (h₀_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u₀ x ≤ M)
    (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ semiDiscreteSeq (isCoercive_cAL_of_laplacian_nonpos hΔ hτ) u₀ n x ∧
        semiDiscreteSeq (isCoercive_cAL_of_laplacian_nonpos hΔ hτ) u₀ n x ≤ M :=
  (semiDiscreteSeq_nonneg_ae (isCoercive_cAL_of_laplacian_nonpos hΔ hτ) hΔ hτ.le h₀_nonneg n).and
    (semiDiscreteSeq_le_ae (isCoercive_cAL_of_laplacian_nonpos hΔ hτ) hΔ hτ.le hM h₀_le n)

end MaximumPrinciple

end Papers.arxiv_2410_05040

end
