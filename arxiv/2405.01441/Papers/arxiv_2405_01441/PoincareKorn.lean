module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Poincaré--Korn Inequality, Optimal Constant, and Antisymmetric $L^2(\mu)$ Projection

Admissible vector-field space $\mathcal{C}(\mu)$, Poincaré--Korn inequality and sharp constant
$C_{PK}(\mu)$, orthogonal projection $a_u \in \mathcal{A}$ in $L^2(\mu)$, and the Gaussian
counterexample to the minus-sign symmetrized-gradient typo for Thomas A. Courtade and Max Fathi,
*Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- Admissible fields $\mathcal{C}(\mu)$, Poincaré--Korn inequality, and optimal constant:
  `Papers.arxiv_2405_01441.IsAdmissiblePKField`,
  `Papers.arxiv_2405_01441.isAdmissiblePKField_of_mem_antisymCLMSubmodule`,
  `Papers.arxiv_2405_01441.PoincareKornInequality`,
  `Papers.arxiv_2405_01441.poincareKornInequality_iff_of_memLp_id`,
  `Papers.arxiv_2405_01441.poincareKornConstant`.
- Orthogonal projection $a_u \in \mathcal{A}$ in $L^2(\mu)$:
  `Papers.arxiv_2405_01441.antisymProj`,
  `Papers.arxiv_2405_01441.antisymProj_mem`,
  `Papers.arxiv_2405_01441.antisymProj_orthogonal`,
  `Papers.arxiv_2405_01441.integral_norm_sub_antisymProj_sq_eq_iInf`,
  `Papers.arxiv_2405_01441.antisymProj_ae_eq_self_of_mem`,
  `Papers.arxiv_2405_01441.eq_antisymProj_of_isProbIsotropicMeasure`,
  `Papers.arxiv_2405_01441.antisymProj_eq_self_of_isProbIsotropicMeasure`.
- Source discrepancy counterexample:
  `Papers.arxiv_2405_01441.exists_counterexample_antisymGrad_stdGaussian`.

## Source correspondence

- Section 1 (`main.tex` lines 80--91): admissible space $\mathcal{C}$,
  Poincaré--Korn inequality, and sharp constant $C_{PK}(\mu)$.
- Section 2.3 (`main.tex` lines 231--236): $L^2(\mu)$ projection $a_u$ onto $\mathcal{A}$ and
  $\mathcal{C} \subset L^2(\mu)$.

## Formalization Notes

- `main.tex` line 83 writes $\nabla_s u := \frac{1}{2}((\nabla u) - (\nabla u)^T)$ while naming
  $\nabla_s u$ the symmetrized gradient, whereas lines 93, 264 ($\mathcal{A} \subset
  \ker(\nabla_s)$), and 356 ($2[\nabla_s u]_{k\ell} = \partial_k u_\ell + \partial_\ell u_k$) use
  $\frac{1}{2}((\nabla u) + (\nabla u)^T)$. Under the minus sign (`antisymGrad`),
  `exists_counterexample_antisymGrad_stdGaussian` exhibits $u(x) = (x_0^2 - 1) e_0$ on
  $\mathbb{R}^n$ ($n \ge 2$) with $\int u\,d\gamma = 0$, `antisymGrad u = 0` everywhere, and
  $\inf_{a \in \mathcal{A}} \|u - a\|_{L^2(\gamma)}^2 = 2 > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Admissible Space $\mathcal{C}(\mu)$ -/

section AdmissiblePKField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- A vector field $u \colon E \to E$ belongs to the **admissible Poincaré--Korn class**
$\mathcal{C}(\mu)$ if $u$ is differentiable on $E$, square-integrable with mean zero under $\mu$,
and has square-integrable symmetrized gradient $\nabla_s u \in L^2(\mu)$. -/
def IsAdmissiblePKField (μ : Measure E) (u : E → E) : Prop :=
  Differentiable ℝ u ∧ MemLp u 2 μ ∧ ∫ x, u x ∂μ = 0 ∧ MemLp (symGrad u) 2 μ

/-- Definitional unfolding of `IsAdmissiblePKField`. -/
theorem isAdmissiblePKField_def (μ : Measure E) (u : E → E) :
    IsAdmissiblePKField μ u ↔
      Differentiable ℝ u ∧ MemLp u 2 μ ∧ ∫ x, u x ∂μ = 0 ∧ MemLp (symGrad u) 2 μ :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissiblePKField_iff {μ : Measure E} {u : E → E} :
    IsAdmissiblePKField μ u ↔
      Differentiable ℝ u ∧ MemLp u 2 μ ∧ ∫ x, u x ∂μ = 0 ∧ MemLp (symGrad u) 2 μ :=
  Iff.rfl

theorem IsAdmissiblePKField.differentiable {μ : Measure E} {u : E → E}
    (hu : IsAdmissiblePKField μ u) : Differentiable ℝ u := hu.1

theorem IsAdmissiblePKField.memLp {μ : Measure E} {u : E → E}
    (hu : IsAdmissiblePKField μ u) : MemLp u 2 μ := hu.2.1

theorem IsAdmissiblePKField.integral_eq_zero {μ : Measure E} {u : E → E}
    (hu : IsAdmissiblePKField μ u) : ∫ x, u x ∂μ = 0 := hu.2.2.1

theorem IsAdmissiblePKField.memLp_symGrad {μ : Measure E} {u : E → E}
    (hu : IsAdmissiblePKField μ u) : MemLp (symGrad u) 2 μ := hu.2.2.2

theorem IsAdmissiblePKField.integrable {μ : Measure E} [IsFiniteMeasure μ] {u : E → E}
    (hu : IsAdmissiblePKField μ u) : Integrable u μ :=
  hu.memLp.integrable one_le_two

/-- The zero vector field is admissible for every measure $\mu$. -/
theorem IsAdmissiblePKField.zero (μ : Measure E) : IsAdmissiblePKField μ 0 := by
  refine ⟨differentiable_const 0, MemLp.zero, integral_zero E E, ?_⟩
  rw [show symGrad (0 : E → E) = 0 from funext symGrad_zero]
  exact MemLp.zero

/-- Scalar multiples preserve `IsAdmissiblePKField`. -/
theorem IsAdmissiblePKField.smul {μ : Measure E} (c : ℝ) {u : E → E}
    (hu : IsAdmissiblePKField μ u) : IsAdmissiblePKField μ (c • u) := by
  refine ⟨hu.differentiable.const_smul c, hu.memLp.const_smul c, ?_, ?_⟩
  · simp [Pi.smul_apply, integral_smul, hu.integral_eq_zero]
  · rw [show symGrad (c • u) = c • symGrad u from funext (symGrad_smul c u)]
    exact hu.memLp_symGrad.const_smul c

/-- Negation preserves `IsAdmissiblePKField`. -/
theorem IsAdmissiblePKField.neg {μ : Measure E} {u : E → E}
    (hu : IsAdmissiblePKField μ u) : IsAdmissiblePKField μ (-u) := by
  simpa using hu.smul (-1 : ℝ)

/-- Addition preserves `IsAdmissiblePKField` under any finite measure. -/
theorem IsAdmissiblePKField.add {μ : Measure E} [IsFiniteMeasure μ] {u v : E → E}
    (hu : IsAdmissiblePKField μ u) (hv : IsAdmissiblePKField μ v) :
    IsAdmissiblePKField μ (u + v) := by
  refine ⟨hu.differentiable.add hv.differentiable, hu.memLp.add hv.memLp, ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [integral_add hu.integrable hv.integrable, hu.integral_eq_zero, hv.integral_eq_zero,
      add_zero]
  · rw [show symGrad (u + v) = symGrad u + symGrad v from
      funext fun x ↦ symGrad_add (hu.differentiable x) (hv.differentiable x)]
    exact hu.memLp_symGrad.add hv.memLp_symGrad

/-- Subtraction preserves `IsAdmissiblePKField` under any finite measure. -/
theorem IsAdmissiblePKField.sub {μ : Measure E} [IsFiniteMeasure μ] {u v : E → E}
    (hu : IsAdmissiblePKField μ u) (hv : IsAdmissiblePKField μ v) :
    IsAdmissiblePKField μ (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

/-- Under a centered measure with finite second moment, every antisymmetric continuous linear map
$A \in \mathcal{A}$ defines an admissible Poincaré--Korn field
($\mathcal{A} \subset \mathcal{C}$). -/
theorem isAdmissiblePKField_of_mem_antisymCLMSubmodule {μ : Measure E}
    (hμc : IsCenteredMeasure μ) (hμ2 : MemLp (id : E → E) 2 μ)
    {A : E →L[ℝ] E} (hA : A ∈ antisymCLMSubmodule E) :
    IsAdmissiblePKField μ A := by
  refine ⟨A.differentiable, hμ2.continuousLinearMap_comp A, ?_, ?_⟩
  · simpa [hμc.integral_id] using A.integral_comp_comm hμc.integrable_id
  · rw [show symGrad (A : E → E) = 0 from funext (symGrad_eq_zero_of_mem_antisymCLMSubmodule hA)]
    exact MemLp.zero

/-- Non-tautology witness: for any probability measure on a nontrivial space, a nonzero constant
field fails `IsAdmissiblePKField`. -/
theorem exists_not_isAdmissiblePKField [Nontrivial E] (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ u : E → E, ¬ IsAdmissiblePKField μ u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ v, fun h ↦ hv (by simpa using h.integral_eq_zero)⟩

end AdmissiblePKField

/-! ### 2. `PoincareKornInequality` and `poincareKornConstant` -/

section PoincareKornConstant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A measure $\mu$ on $E$ satisfies a **Poincaré--Korn inequality** with constant
$C \in \mathbb{R}$ if for every admissible vector field $u \in \mathcal{C}(\mu)$,
$\inf_{A \in \mathcal{A} \cap L^2(\mu)} \int \|u(x) - A x\|^2 \, d\mu(x) \le
2 C \int \|\nabla_s u(x)\|_{\mathrm{HS}}^2 \, d\mu(x)$. -/
def PoincareKornInequality (μ : Measure E) (C : ℝ) : Prop :=
  ∀ u : E → E, IsAdmissiblePKField μ u →
    (⨅ A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ},
      ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) ≤
      2 * C * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ

/-- Definitional unfolding of `PoincareKornInequality`. -/
theorem poincareKornInequality_def (μ : Measure E) (C : ℝ) :
    PoincareKornInequality μ C ↔
      ∀ u : E → E, IsAdmissiblePKField μ u →
        (⨅ A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ},
          ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) ≤
          2 * C * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ :=
  Iff.rfl

theorem PoincareKornInequality.apply {μ : Measure E} {C : ℝ} (h : PoincareKornInequality μ C)
    (u : E → E) (hu : IsAdmissiblePKField μ u) :
    (⨅ A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ},
      ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) ≤
      2 * C * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ :=
  h u hu

/-- When $\mu$ has finite second moment (`MemLp id 2 μ`), every $A \in \mathcal{A}$ belongs to
$L^2(\mu)$, so the infimum in `PoincareKornInequality` ranges over all of
`antisymCLMSubmodule E`. -/
theorem poincareKornInequality_iff_of_memLp_id {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    {C : ℝ} :
    PoincareKornInequality μ C ↔
      ∀ u : E → E, IsAdmissiblePKField μ u →
        (⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ) ≤
          2 * C * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ := by
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ ?_
  have heq :
      (⨅ A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ},
        ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) =
        ⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ := by
    have hbdd₁ : BddBelow
        (Set.range fun A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ} ↦
          ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
    have hbdd₂ : BddBelow
        (Set.range fun A : antisymCLMSubmodule E ↦ ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun A ↦ ciInf_le hbdd₁ ⟨A, hμ.continuousLinearMap_comp A.1⟩
    · have : Nonempty {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ} :=
        ⟨⟨0, MemLp.zero⟩⟩
      exact le_ciInf fun A ↦ ciInf_le hbdd₂ A.1
  rw [heq]

/-- Monotonicity of `PoincareKornInequality` in the constant $C$. -/
theorem PoincareKornInequality.mono {μ : Measure E} {C₁ C₂ : ℝ}
    (h : PoincareKornInequality μ C₁) (hle : C₁ ≤ C₂) :
    PoincareKornInequality μ C₂ := fun u hu ↦
  (h u hu).trans <| mul_le_mul_of_nonneg_right (by linarith)
    (integral_nonneg fun x ↦ TauCeti.PDE.eucHsSq_nonneg (symGrad u x))

/-- The optimal nonnegative **Poincaré--Korn constant** $C_{PK}(\mu) \in [0, \infty]$ of a measure
$\mu$, equal to $\infty$ when no finite nonnegative constant is valid. -/
def poincareKornConstant (μ : Measure E) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // PoincareKornInequality μ C}, (C.1 : ℝ≥0∞)

/-- Definitional unfolding of `poincareKornConstant`. -/
theorem poincareKornConstant_def (μ : Measure E) :
    poincareKornConstant μ = ⨅ C : {C : ℝ≥0 // PoincareKornInequality μ C}, (C.1 : ℝ≥0∞) := by
  rfl

/-- Any valid nonnegative Poincaré--Korn constant bounds `poincareKornConstant μ` from above. -/
theorem PoincareKornInequality.poincareKornConstant_le {μ : Measure E} {C : ℝ≥0}
    (h : PoincareKornInequality μ C) : poincareKornConstant μ ≤ (C : ℝ≥0∞) :=
  iInf_le_of_le ⟨C, h⟩ le_rfl

/-- Lower bound criterion for `poincareKornConstant μ`: bound every finite valid constant from
below. -/
theorem le_poincareKornConstant {μ : Measure E} {r : ℝ≥0∞}
    (h : ∀ C : ℝ≥0, PoincareKornInequality μ C → r ≤ (C : ℝ≥0∞)) :
    r ≤ poincareKornConstant μ :=
  le_iInf fun C ↦ h C.1 C.2

/-- Strict upper bound characterization of `poincareKornConstant μ`. -/
theorem poincareKornConstant_lt_iff {μ : Measure E} {r : ℝ≥0∞} :
    poincareKornConstant μ < r ↔
      ∃ C : ℝ≥0, PoincareKornInequality μ C ∧ (C : ℝ≥0∞) < r := by
  rw [poincareKornConstant_def, iInf_lt_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.1, C.2, hC⟩, fun ⟨C, hC, hr⟩ ↦ ⟨⟨C, hC⟩, hr⟩⟩

/-- Every finite upper bound on `poincareKornConstant μ` is itself a valid Poincaré--Korn
constant. -/
theorem poincareKornConstant_le_iff {μ : Measure E} {C : ℝ≥0} :
    poincareKornConstant μ ≤ (C : ℝ≥0∞) ↔ PoincareKornInequality μ C := by
  refine ⟨fun h u hu ↦ ?_, PoincareKornInequality.poincareKornConstant_le⟩
  have hbound : Set.Ioi (C : ℝ) ⊆
      {D : ℝ | (⨅ A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ},
        ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) ≤
        2 * D * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ} := by
    intro D hCD
    let D' : ℝ≥0 := ⟨D, C.coe_nonneg.trans (Set.mem_Ioi.mp hCD).le⟩
    have hCD' : C < D' := Set.mem_Ioi.mp hCD
    obtain ⟨B, hB, hBD⟩ := poincareKornConstant_lt_iff.mp (h.trans_lt (ENNReal.coe_lt_coe.mpr hCD'))
    exact (hB.mono (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hBD).le)) u hu
  have hclosed : IsClosed
      {D : ℝ | (⨅ A : {A : antisymCLMSubmodule E // MemLp (fun x ↦ A.1 x) 2 μ},
        ∫ x, ‖u x - A.1.1 x‖ ^ 2 ∂μ) ≤
        2 * D * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂μ} :=
    isClosed_le continuous_const ((continuous_const.mul continuous_id).mul continuous_const)
  exact closure_minimal hbound hclosed (by simp)

/-- `poincareKornConstant μ` is infinite if and only if no finite nonnegative constant holds. -/
theorem poincareKornConstant_eq_top_iff {μ : Measure E} :
    poincareKornConstant μ = ⊤ ↔ ∀ C : ℝ≥0, ¬ PoincareKornInequality μ C :=
  ⟨fun h _ hC ↦ ENNReal.coe_ne_top (top_unique (h ▸ hC.poincareKornConstant_le)),
    fun h ↦ top_unique (le_poincareKornConstant fun C hC ↦ (h C hC).elim)⟩

/-- When `poincareKornConstant μ ≠ ⊤`, $\mu$ satisfies the Poincaré--Korn inequality with its
sharp real constant `(poincareKornConstant μ).toReal`. -/
theorem poincareKornInequality_toReal_poincareKornConstant {μ : Measure E}
    (hfin : poincareKornConstant μ ≠ ⊤) :
    PoincareKornInequality μ (poincareKornConstant μ).toReal := by
  have hle : poincareKornConstant μ ≤ ((poincareKornConstant μ).toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal hfin]
  have hpk := poincareKornConstant_le_iff.mp hle
  rwa [← ENNReal.coe_toNNReal hfin, ENNReal.coe_toReal]

/-- Non-vacuity witness: a Dirac mass at the origin satisfies `PoincareKornInequality` with
constant $0$. -/
theorem poincareKornInequality_dirac_zero [BorelSpace E] :
    PoincareKornInequality (Measure.dirac (0 : E)) 0 := by
  intro u hu
  have hu0 : u 0 = 0 := by simpa using hu.integral_eq_zero
  simp [hu0]

end PoincareKornConstant

/-! ### 3. Orthogonal Projection $a_u \in \mathcal{A}$ in $L^2(\mu)$ -/

private lemma integrable_inner_of_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
  rw [hx1, hx2]

section AntisymProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Linear map embedding `antisymCLMSubmodule E` into `Lp E 2 μ` when $\mu$ has finite second
moment. -/
def antisymToLpLinear {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ) :
    antisymCLMSubmodule E →ₗ[ℝ] Lp E 2 μ where
  toFun A := (hμ.continuousLinearMap_comp A.1).toLp (fun x ↦ A.1 x)
  map_add' A B := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)
  map_smul' c A := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x ↦ by simp)

/-- Linear map assigning to each $f \in L^2(\mu)$ a representative in `antisymCLMSubmodule E` of
its orthogonal projection onto the image of `antisymToLpLinear hμ`. -/
def antisymProjLpLinear {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ) :
    Lp E 2 μ →ₗ[ℝ] antisymCLMSubmodule E := by
  classical
  let J := antisymToLpLinear hμ
  let K : Submodule ℝ (Lp E 2 μ) := LinearMap.range J
  have : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range J
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let R : K →ₗ[ℝ] antisymCLMSubmodule E :=
    Classical.choose (J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict)
  exact R.comp K.orthogonalProjectionOnto.toLinearMap

private lemma antisymToLpLinear_antisymProjLpLinear {μ : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) (f : Lp E 2 μ) :
    antisymToLpLinear hμ (antisymProjLpLinear hμ f) =
      have : FiniteDimensional ℝ (LinearMap.range (antisymToLpLinear hμ)) :=
        LinearMap.finiteDimensional_range _
      have : CompleteSpace (LinearMap.range (antisymToLpLinear hμ)) :=
        FiniteDimensional.completeSpace ℝ _
      (LinearMap.range (antisymToLpLinear hμ)).starProjection f := by
  classical
  let J := antisymToLpLinear hμ
  let K : Submodule ℝ (Lp E 2 μ) := LinearMap.range J
  have : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range J
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hR :=
    Classical.choose_spec (J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict)
  exact congrArg Subtype.val (LinearMap.congr_fun hR (K.orthogonalProjectionOnto f))

/-- The $L^2(\mu)$-orthogonal projection $a_u \in \mathcal{A}$ of a vector field $u \colon E \to E$
onto `antisymCLMSubmodule E` when $\mu$ has finite second moment and $u \in L^2(\mu)$
(and $0$ otherwise). -/
def antisymProj (μ : Measure E) (u : E → E) : E →L[ℝ] E := by
  classical
  exact if hμ : MemLp (id : E → E) 2 μ then
    if hu : MemLp u 2 μ then (antisymProjLpLinear hμ (hu.toLp u)).1 else 0
  else 0

/-- Definitional unfolding of `antisymProj`. -/
theorem antisymProj_def (μ : Measure E) (u : E → E) :
    antisymProj μ u =
      by
        classical
        exact if hμ : MemLp (id : E → E) 2 μ then
          if hu : MemLp u 2 μ then (antisymProjLpLinear hμ (hu.toLp u)).1 else 0
        else 0 := by
  rfl

/-- `antisymProj μ u` always belongs to `antisymCLMSubmodule E`. -/
theorem antisymProj_mem (μ : Measure E) (u : E → E) :
    antisymProj μ u ∈ antisymCLMSubmodule E := by
  classical
  rw [antisymProj_def]
  split_ifs with hμ hu
  · exact (antisymProjLpLinear hμ (hu.toLp u)).2
  · exact (antisymCLMSubmodule E).zero_mem
  · exact (antisymCLMSubmodule E).zero_mem

@[simp, grind =]
theorem antisymProj_zero (μ : Measure E) : antisymProj μ 0 = 0 := by
  classical
  rw [antisymProj_def]
  split_ifs with hμ hu
  · rw [show hu.toLp (0 : E → E) = 0 by simp, map_zero, Submodule.coe_zero]
  · rfl
  · rfl

private lemma toLp_antisymProj_eq_starProjection {μ : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) {u : E → E} (hu : MemLp u 2 μ) :
    (hμ.continuousLinearMap_comp (antisymProj μ u)).toLp (fun x ↦ antisymProj μ u x) =
      have : FiniteDimensional ℝ (LinearMap.range (antisymToLpLinear hμ)) :=
        LinearMap.finiteDimensional_range _
      have : CompleteSpace (LinearMap.range (antisymToLpLinear hμ)) :=
        FiniteDimensional.completeSpace ℝ _
      (LinearMap.range (antisymToLpLinear hμ)).starProjection (hu.toLp u) := by
  classical
  have hdef : antisymProj μ u = (antisymProjLpLinear hμ (hu.toLp u)).1 := by
    simp [antisymProj_def, hμ, hu]
  have heq : (hμ.continuousLinearMap_comp (antisymProj μ u)).toLp (fun x ↦ antisymProj μ u x) =
      antisymToLpLinear hμ (antisymProjLpLinear hμ (hu.toLp u)) :=
    MemLp.toLp_congr (hμ.continuousLinearMap_comp (antisymProj μ u))
      (hμ.continuousLinearMap_comp (antisymProjLpLinear hμ (hu.toLp u)).1)
      (ae_of_all _ fun x ↦ by rw [hdef])
  rw [heq, antisymToLpLinear_antisymProjLpLinear]

/-- Almost-everywhere congruence of `antisymProj`. -/
theorem antisymProj_congr_ae {μ : Measure E} {u v : E → E} (huv : u =ᵐ[μ] v) :
    antisymProj μ u = antisymProj μ v := by
  classical
  rw [antisymProj_def, antisymProj_def]
  by_cases hμ : MemLp (id : E → E) 2 μ
  · by_cases hu : MemLp u 2 μ
    · have hv : MemLp v 2 μ := hu.ae_eq huv
      simp only [hμ, hu, hv, ↓reduceDIte]
      rw [MemLp.toLp_congr hu hv huv]
    · have hv : ¬ MemLp v 2 μ := fun hv' ↦ hu (hv'.ae_eq huv.symm)
      simp [hμ, hu, hv]
  · simp [hμ]

/-- Additivity of `antisymProj` on $L^2(\mu)$ when $\mu$ has finite second moment. -/
theorem antisymProj_add {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    {u v : E → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    antisymProj μ (u + v) = antisymProj μ u + antisymProj μ v := by
  classical
  have huv : MemLp (u + v) 2 μ := hu.add hv
  simp only [antisymProj_def, hμ, hu, hv, huv, ↓reduceDIte]
  rw [MemLp.toLp_add hu hv, map_add, Submodule.coe_add]

/-- Scalar linearity of `antisymProj`. -/
theorem antisymProj_smul (μ : Measure E) (c : ℝ) (u : E → E) :
    antisymProj μ (c • u) = c • antisymProj μ u := by
  classical
  by_cases hμ : MemLp (id : E → E) 2 μ
  · by_cases hc : c = 0
    · subst hc; simp
    · by_cases hu : MemLp u 2 μ
      · have hcu : MemLp (c • u) 2 μ := hu.const_smul c
        simp only [antisymProj_def, hμ, hu, hcu, ↓reduceDIte]
        rw [MemLp.toLp_const_smul c hu, map_smul, SetLike.val_smul]
      · have hcu : ¬ MemLp (c • u) 2 μ := fun hcu' ↦ hu (by
          simpa [smul_smul, inv_mul_cancel₀ hc] using hcu'.const_smul c⁻¹)
        simp [antisymProj_def, hμ, hu, hcu]
  · simp [antisymProj_def, hμ]

/-- Negation commutes with `antisymProj`. -/
theorem antisymProj_neg (μ : Measure E) (u : E → E) :
    antisymProj μ (-u) = -antisymProj μ u := by
  simpa using antisymProj_smul μ (-1 : ℝ) u

/-- Subtractivity of `antisymProj` on $L^2(\mu)$ when $\mu$ has finite second moment. -/
theorem antisymProj_sub {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    {u v : E → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    antisymProj μ (u - v) = antisymProj μ u - antisymProj μ v := by
  rw [sub_eq_add_neg, antisymProj_add hμ hu hv.neg, antisymProj_neg, sub_eq_add_neg]

/-- $L^2(\mu)$-orthogonality of $u - a_u$ to every antisymmetric continuous linear map
$A \in \mathcal{A}$. -/
theorem antisymProj_orthogonal {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    {u : E → E} (hu : MemLp u 2 μ) (A : E →L[ℝ] E) (hA : A ∈ antisymCLMSubmodule E) :
    ∫ x, ⟪u x - antisymProj μ u x, A x⟫_ℝ ∂μ = 0 := by
  let J := antisymToLpLinear hμ
  let K : Submodule ℝ (Lp E 2 μ) := LinearMap.range J
  have : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range J
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have horth : ⟪hu.toLp u - K.starProjection (hu.toLp u), J ⟨A, hA⟩⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (hu.toLp u) (J ⟨A, hA⟩)
      (LinearMap.mem_range_self J ⟨A, hA⟩)
  rw [← toLp_antisymProj_eq_starProjection hμ hu, L2.inner_def] at horth
  rw [← horth]
  have hP_lp : MemLp (fun x ↦ antisymProj μ u x) 2 μ :=
    hμ.continuousLinearMap_comp (antisymProj μ u)
  have hA_lp : MemLp (fun y ↦ A y) 2 μ := hμ.continuousLinearMap_comp A
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hu.toLp u) (hP_lp.toLp (fun x ↦ antisymProj μ u x)),
    hu.coeFn_toLp, hP_lp.coeFn_toLp, hA_lp.coeFn_toLp] with x hsub hu_x hP_x hA_x
  have hJA_eq : J ⟨A, hA⟩ = hA_lp.toLp (fun y ↦ A y) := rfl
  rw [hJA_eq, hsub, Pi.sub_apply, hu_x, hP_x, hA_x]

/-- `antisymProj μ u` minimizes $\int \|u(x) - A x\|^2 \, d\mu(x)$ over all
$A \in \text{antisymCLMSubmodule } E$. -/
theorem integral_norm_sub_antisymProj_sq_eq_iInf {μ : Measure E}
    (hμ : MemLp (id : E → E) 2 μ) {u : E → E} (hu : MemLp u 2 μ) :
    ∫ x, ‖u x - antisymProj μ u x‖ ^ 2 ∂μ =
      ⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ := by
  have hbdd : BddBelow
      (Set.range fun A : antisymCLMSubmodule E ↦ ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun A ↦ ?_
    let P := antisymProj μ u
    let D : E →L[ℝ] E := P - A.1
    have hD : D ∈ antisymCLMSubmodule E :=
      (antisymCLMSubmodule E).sub_mem (antisymProj_mem μ u) A.2
    have hrem_lp : MemLp (fun x ↦ u x - P x) 2 μ := hu.sub (hμ.continuousLinearMap_comp P)
    have hD_lp : MemLp (fun x ↦ D x) 2 μ := hμ.continuousLinearMap_comp D
    have hrem_sq : Integrable (fun x ↦ ‖u x - P x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hrem_lp.aestronglyMeasurable).mp hrem_lp
    have hD_sq : Integrable (fun x ↦ ‖D x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hD_lp.aestronglyMeasurable).mp hD_lp
    have hcross_int : Integrable (fun x ↦ 2 * ⟪u x - P x, D x⟫_ℝ) μ :=
      (integrable_inner_of_memLp hrem_lp hD_lp).const_mul 2
    have hrem_cross : Integrable (fun x ↦ ‖u x - P x‖ ^ 2 + 2 * ⟪u x - P x, D x⟫_ℝ) μ :=
      hrem_sq.add hcross_int
    have hcross_zero : ∫ x, 2 * ⟪u x - P x, D x⟫_ℝ ∂μ = 0 := by
      rw [integral_const_mul, antisymProj_orthogonal hμ hu D hD, mul_zero]
    have hexp : ∫ x, ‖u x - A.1 x‖ ^ 2 ∂μ =
        (∫ x, ‖u x - P x‖ ^ 2 ∂μ) + (∫ x, 2 * ⟪u x - P x, D x⟫_ℝ ∂μ) + ∫ x, ‖D x‖ ^ 2 ∂μ := by
      have hpt : (fun x ↦ ‖u x - A.1 x‖ ^ 2) =
          fun x ↦ (‖u x - P x‖ ^ 2 + 2 * ⟪u x - P x, D x⟫_ℝ) + ‖D x‖ ^ 2 := by
        ext x
        rw [show u x - A.1 x = (u x - P x) + D x by simp [D], norm_add_sq_real]
      rw [hpt, integral_add hrem_cross hD_sq, integral_add hrem_sq hcross_int]
    linarith [integral_nonneg (μ := μ) fun x : E ↦ sq_nonneg ‖D x‖]
  · exact ciInf_le hbdd ⟨antisymProj μ u, antisymProj_mem μ u⟩

/-- On any measure with finite second moment, `antisymProj μ` reproduces every
$A \in \mathcal{A}$ $\mu$-almost everywhere. -/
theorem antisymProj_ae_eq_self_of_mem {μ : Measure E} (hμ : MemLp (id : E → E) 2 μ)
    {A : E →L[ℝ] E} (hA : A ∈ antisymCLMSubmodule E) :
    (fun x ↦ antisymProj μ (fun y ↦ A y) x) =ᵐ[μ] (fun x ↦ A x) := by
  let J := antisymToLpLinear hμ
  let K : Submodule ℝ (Lp E 2 μ) := LinearMap.range J
  have : FiniteDimensional ℝ K := LinearMap.finiteDimensional_range J
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have hu : MemLp (fun y ↦ A y) 2 μ := hμ.continuousLinearMap_comp A
  have hproj := toLp_antisymProj_eq_starProjection hμ hu
  have hself : K.starProjection (hu.toLp (fun y ↦ A y)) = hu.toLp (fun y ↦ A y) :=
    Submodule.starProjection_eq_self_iff.mpr ⟨⟨A, hA⟩, rfl⟩
  rw [hself] at hproj
  exact (hμ.continuousLinearMap_comp (antisymProj μ (fun y ↦ A y))).coeFn_toLp.symm.trans
    (hproj ▸ hu.coeFn_toLp)

section AntisymProjIsotropic

variable [BorelSpace E]

/-- Uniqueness of `antisymProj` under a probabilistically isotropic measure $\mu$: if
$B \in \mathcal{A}$ satisfies $\int \langle u(x) - B x, A x \rangle \, d\mu(x) = 0$ for all
$A \in \mathcal{A}$, then $B = \text{antisymProj } \mu\ u$. -/
theorem eq_antisymProj_of_isProbIsotropicMeasure {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) {u : E → E} (hu : MemLp u 2 μ)
    {B : E →L[ℝ] E} (hB : B ∈ antisymCLMSubmodule E)
    (horth : ∀ A ∈ antisymCLMSubmodule E, ∫ x, ⟪u x - B x, A x⟫_ℝ ∂μ = 0) :
    B = antisymProj μ u := by
  let D : E →L[ℝ] E := antisymProj μ u - B
  have hD : D ∈ antisymCLMSubmodule E :=
    (antisymCLMSubmodule E).sub_mem (antisymProj_mem μ u) hB
  have hD_lp : MemLp (fun x ↦ D x) 2 μ := hμ.memLp_two_id.continuousLinearMap_comp D
  have hintB : Integrable (fun x ↦ ⟪u x - B x, D x⟫_ℝ) μ :=
    integrable_inner_of_memLp (hu.sub (hμ.memLp_two_id.continuousLinearMap_comp B)) hD_lp
  have hintP : Integrable (fun x ↦ ⟪u x - antisymProj μ u x, D x⟫_ℝ) μ :=
    integrable_inner_of_memLp
      (hu.sub (hμ.memLp_two_id.continuousLinearMap_comp (antisymProj μ u))) hD_lp
  have hD_sq_zero : ∫ x, ‖D x‖ ^ 2 ∂μ = 0 := by
    have hdiff : (fun x ↦ ‖D x‖ ^ 2) =
        fun x ↦ ⟪u x - B x, D x⟫_ℝ - ⟪u x - antisymProj μ u x, D x⟫_ℝ := by
      ext x
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left,
        show D x = (u x - B x) - (u x - antisymProj μ u x) by simp [D]]
    rw [hdiff, integral_sub hintB hintP, horth D hD,
      antisymProj_orthogonal hμ.memLp_two_id hu D hD, sub_self]
  rw [integral_norm_sq_clm_eq_eucHsSq hμ D] at hD_sq_zero
  have hop : ‖D‖ ^ 2 ≤ 0 := hD_sq_zero ▸ TauCeti.PDE.opNorm_sq_le_eucHsSq D
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hop (sq_nonneg _))))).symm

/-- Under a probabilistically isotropic measure $\mu$, `antisymProj μ` acts as the exact identity
on `antisymCLMSubmodule E`. -/
theorem antisymProj_eq_self_of_isProbIsotropicMeasure {μ : Measure E}
    (hμ : IsProbIsotropicMeasure μ) {A : E →L[ℝ] E} (hA : A ∈ antisymCLMSubmodule E) :
    antisymProj μ A = A :=
  (eq_antisymProj_of_isProbIsotropicMeasure hμ (hμ.memLp_two_id.continuousLinearMap_comp A) hA
    fun _ _ ↦ by simp).symm

end AntisymProjIsotropic

/-- Subtracting `antisymProj μ u` leaves `symGrad` unchanged. -/
theorem symGrad_sub_antisymProj (μ : Measure E) {u : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) :
    symGrad (fun y ↦ u y - antisymProj μ u y) x = symGrad u x := by
  change symGrad (u - ⇑(antisymProj μ u)) x = symGrad u x
  rw [symGrad_sub hu (antisymProj μ u).differentiableAt,
    symGrad_eq_zero_of_mem_antisymCLMSubmodule (antisymProj_mem μ u) x, sub_zero]

/-- Under a centered measure with finite second moment, $u - a_u$ belongs to $\mathcal{C}(\mu)$
whenever $u \in \mathcal{C}(\mu)$. -/
theorem IsAdmissiblePKField.sub_antisymProj {μ : Measure E}
    (hμc : IsCenteredMeasure μ) (hμ2 : MemLp (id : E → E) 2 μ)
    {u : E → E} (hu : IsAdmissiblePKField μ u) :
    IsAdmissiblePKField μ (fun x ↦ u x - antisymProj μ u x) := by
  have : IsProbabilityMeasure μ := hμc.isProbabilityMeasure
  exact hu.sub (isAdmissiblePKField_of_mem_antisymCLMSubmodule hμc hμ2 (antisymProj_mem μ u))

end AntisymProj

/-! ### 4. Antisymmetric-Gradient Counterexample and Non-Tautology Witnesses -/

section ErratumCounterexample

private lemma map_proj_stdGaussian_eq_gaussianReal {n : ℕ} (i : Fin n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (EuclideanSpace.proj (𝕜 := ℝ) i) =
      gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map (EuclideanSpace.proj (𝕜 := ℝ) i).measurable (WithLp.measurable_toLp 2 _)]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq

private lemma erratumField_properties {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsAdmissiblePKField (stdGaussian (EuclideanSpace ℝ (Fin n))) u ∧
      (∀ x, antisymGrad u x = 0) ∧
      (⨅ A : antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)),
        ∫ x, ‖u x - A.1 x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) = 2 := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i₀
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ((x i₀) ^ 2 - 1) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hp₀_apply (x : EuclideanSpace ℝ (Fin n)) : p₀ x = x i₀ := rfl
  have hu_fderiv (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt u (((2 * x i₀) • p₀).smulRight e₀) x := by
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (p₀ y) ^ 2 - 1)
        ((2 * p₀ x) • p₀) x := by
      refine (((p₀.hasFDerivAt (x := x)).pow 2).sub_const (1 : ℝ)).congr_fderiv ?_
      ext v
      simp only [two_nsmul, smul_apply, smul_eq_mul]
      ring
    simpa [u, hp₀_apply] using hsq.smul_const e₀
  have hu_diff : Differentiable ℝ u := fun x ↦ (hu_fderiv x).differentiableAt
  have hanti (x : EuclideanSpace ℝ (Fin n)) : antisymGrad u x = 0 := by
    let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((2 * x i₀) • p₀).smulRight e₀
    have hadj : ContinuousLinearMap.adjoint T = T := by
      refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [T, ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_eq_mul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hp₀_apply, e₀,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, one_mul]
      ring
    rw [antisymGrad_def, (hu_fderiv x).fderiv, hadj, sub_self, smul_zero]
  have hmap : γ.map p₀ = gaussianReal 0 1 := map_proj_stdGaussian_eq_gaussianReal i₀
  have hmem_std : MemLp (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 γ :=
    (isProbIsotropicMeasure_stdGaussian _).memLp_two_id
  have ht2_int : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
  have ht4_int : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
    have h4 := (integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by simp)).mpr
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp))
    refine h4.congr (ae_of_all _ fun t ↦ ?_)
    dsimp
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]
    ring
  have ht2_val : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have ht4_val : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hpoly_int : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
    ((ht4_int.sub (ht2_int.const_mul 2)).add (integrable_const 1)).congr
      (ae_of_all _ fun t ↦ by dsimp; ring)
  have hpoly_val : ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have ht42_int : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (gaussianReal 0 1) :=
      ht4_int.sub (ht2_int.const_mul 2)
    have hpt : (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 := by
      ext t; ring
    rw [hpt, integral_add ht42_int (integrable_const 1),
      integral_sub ht4_int (ht2_int.const_mul 2), integral_const_mul, integral_const,
      ht4_val, ht2_val]
    norm_num
  have hu_norm_sq (x : EuclideanSpace ℝ (Fin n)) : ‖u x‖ ^ 2 = (p₀ x ^ 2 - 1) ^ 2 := by
    simp [u, hp₀_apply, norm_smul, he₀_norm, sq_abs]
  have hpoly_map : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (γ.map p₀) := hmap.symm ▸ hpoly_int
  have hu_memLp : MemLp u 2 γ :=
    (memLp_two_iff_integrable_sq_norm hu_diff.continuous.aestronglyMeasurable).mpr <| by
      simp_rw [hu_norm_sq]
      exact (integrable_map_measure hpoly_map.aestronglyMeasurable p₀.measurable.aemeasurable).mp
        hpoly_map
  have hu_sq_val : ∫ x, ‖u x‖ ^ 2 ∂γ = 2 := by
    simp_rw [hu_norm_sq]
    exact (integral_map p₀.measurable.aemeasurable hpoly_map.aestronglyMeasurable).symm.trans
      (by rw [hmap, hpoly_val])
  have hu_mean : ∫ x, u x ∂γ = 0 := by
    have h1_int : Integrable (fun t : ℝ ↦ t ^ 2 - 1) (gaussianReal 0 1) :=
      ht2_int.sub (integrable_const 1)
    have h1_val : ∫ t : ℝ, (t ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
      rw [integral_sub ht2_int (integrable_const 1), ht2_val, integral_const]; simp
    have h1_map : Integrable (fun t : ℝ ↦ t ^ 2 - 1) (γ.map p₀) := hmap.symm ▸ h1_int
    have hcomp_val : ∫ x, ((x i₀) ^ 2 - 1) ∂γ = 0 :=
      (integral_map p₀.measurable.aemeasurable h1_map.aestronglyMeasurable).symm.trans
        (by rw [hmap, h1_val])
    simp [u, integral_smul_const, hcomp_val]
  have hu_symGrad_lp : MemLp (symGrad u) 2 γ := by
    rw [memLp_symGrad_two_iff_integrable_eucHsSq]
    have hid_sq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 4 * ‖x‖ ^ 2) γ :=
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hmem_std).const_mul 4
    refine hid_sq.mono'
      (TauCeti.PDE.continuous_eucHsSq.measurable.comp (measurable_symGrad u)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (TauCeti.PDE.eucHsSq_nonneg _)]
    calc
      TauCeti.PDE.eucHsSq (symGrad u x)
        ≤ TauCeti.PDE.eucHsSq (fderiv ℝ u x) := eucHsSq_symGrad_le u x
      _ = TauCeti.PDE.eucHsSq (((2 * x i₀) • p₀).smulRight e₀) := by rw [(hu_fderiv x).fderiv]
      _ ≤ 4 * ‖x‖ ^ 2 := by
        have hsmul : ((2 * x i₀) • p₀).smulRight e₀ =
            (2 * x i₀) • ((innerSL ℝ e₀).smulRight e₀) := by
          ext v; simp [p₀, e₀, EuclideanSpace.inner_single_left, mul_smul]
        rw [hsmul, TauCeti.PDE.hsNormSq_smul, TauCeti.PDE.hsNormSq_smulRight_innerSL, he₀_norm]
        have hxi : |x i₀| ≤ ‖x‖ := PiLp.norm_apply_le x i₀
        have hsq : (x i₀) ^ 2 ≤ ‖x‖ ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxi 2
        nlinarith
  have hproj_zero : antisymProj γ u = 0 := by
    symm
    refine eq_antisymProj_of_isProbIsotropicMeasure (isProbIsotropicMeasure_stdGaussian _)
      hu_memLp (antisymCLMSubmodule _).zero_mem fun A _ ↦ ?_
    simp only [zero_apply, sub_zero]
    have hneg_map : γ.map (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) = γ :=
      stdGaussian_map (LinearIsometryEquiv.neg ℝ)
    have hint_inner : Integrable (fun x ↦ ⟪u x, A x⟫_ℝ) γ :=
      integrable_inner_of_memLp hu_memLp (hmem_std.continuousLinearMap_comp A)
    have hflip : ∫ x, ⟪u x, A x⟫_ℝ ∂γ = -∫ x, ⟪u x, A x⟫_ℝ ∂γ := by
      calc
        ∫ x, ⟪u x, A x⟫_ℝ ∂γ
          = ∫ x, ⟪u x, A x⟫_ℝ ∂γ.map (LinearIsometryEquiv.neg ℝ) := by rw [hneg_map]
        _ = ∫ x, ⟪u (-x), A (-x)⟫_ℝ ∂γ := by
          rw [integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
            (hneg_map.symm ▸ hint_inner.aestronglyMeasurable)]; rfl
        _ = ∫ x, -⟪u x, A x⟫_ℝ ∂γ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by simp [u, map_neg, inner_neg_right])
        _ = -∫ x, ⟪u x, A x⟫_ℝ ∂γ := integral_neg _
    linarith
  have hiInf :
      (⨅ A : antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)), ∫ x, ‖u x - A.1 x‖ ^ 2 ∂γ) = 2 := by
    rw [← integral_norm_sub_antisymProj_sq_eq_iInf hmem_std hu_memLp, hproj_zero]
    simpa using hu_sq_val
  exact ⟨u, ⟨hu_diff, hu_memLp, hu_mean, hu_symGrad_lp⟩, hanti, hiInf⟩

/-- In any dimension $n \ge 2$, the vector field $u(x) = (x_0^2 - 1) e_0$ on
`EuclideanSpace ℝ (Fin n)` is differentiable, belongs to $L^2(\gamma)$ with $\int u \, d\gamma = 0$,
satisfies `antisymGrad u x = 0` everywhere, and yet satisfies
$\inf_{A \in \mathcal{A}} \int \|u(x) - A x\|^2 \, d\gamma(x) = 2 > 0$. Consequently, replacing
`symGrad` ($+$) by `antisymGrad` ($-$) refutes the Poincaré--Korn inequality on standard Gaussian
space for every finite constant. -/
theorem exists_counterexample_antisymGrad_stdGaussian {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Differentiable ℝ u ∧
      MemLp u 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      ∫ x, u x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 ∧
      (∀ x, antisymGrad u x = 0) ∧
      (⨅ A : antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)),
        ∫ x, ‖u x - A.1 x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) = 2 := by
  obtain ⟨u, hu, hanti, hiInf⟩ := erratumField_properties hn
  exact ⟨u, hu.differentiable, hu.memLp, hu.integral_eq_zero, hanti, hiInf⟩

/-- Non-vacuity witness: for $n \ge 2$, `stdGaussian (EuclideanSpace ℝ (Fin n))` admits a nonzero
admissible Poincaré--Korn field. -/
theorem exists_isAdmissiblePKField_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsAdmissiblePKField (stdGaussian (EuclideanSpace ℝ (Fin n))) u ∧ u ≠ 0 := by
  obtain ⟨A, hA, hne⟩ := exists_mem_antisymCLMSubmodule_ne_zero hn
  refine ⟨A, isAdmissiblePKField_of_mem_antisymCLMSubmodule
    (isCenteredMeasure_stdGaussian _) (isProbIsotropicMeasure_stdGaussian _).memLp_two_id hA,
    fun h0 ↦ hne (ContinuousLinearMap.ext (congrFun h0))⟩

/-- Non-tautology witness: for $n \ge 2$, `stdGaussian (EuclideanSpace ℝ (Fin n))` does not satisfy
`PoincareKornInequality` with constant $0$. -/
theorem not_poincareKornInequality_zero_stdGaussian {n : ℕ} (hn : 2 ≤ n) :
    ¬ PoincareKornInequality (stdGaussian (EuclideanSpace ℝ (Fin n))) 0 := by
  intro h0
  obtain ⟨u, hu_adm, _, hiInf⟩ := erratumField_properties hn
  have hpk := (poincareKornInequality_iff_of_memLp_id
    (isProbIsotropicMeasure_stdGaussian _).memLp_two_id).mp h0 u hu_adm
  rw [hiInf, mul_zero, zero_mul] at hpk
  linarith

end ErratumCounterexample

end Papers.arxiv_2405_01441
