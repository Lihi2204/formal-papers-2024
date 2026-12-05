module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.ReducedGeometryDiffusion

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem

/-!
# One-Dimensional Slab $P_N$ Model and $P_1$/$P_3$ Specializations

Formalizes the 1D slab $P_N$ reduction (`\eqref{eq:PN_1D}`, Appendix A.1), the $P_1$ and $P_3$
models (`\eqref{eq:p1-1d}`, `\eqref{eq:p3-1d}`, Sections 5.1–5.2), and the 1D Appendix A
discrepancy witnesses of `arXiv:2404.10159v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Galerkin Matrices & Expansion**: tridiagonal flux matrix `slabFluxMatB`, scattering
   projection `slabMatR` ($1 - \delta_{\ell,0}$), Legendre expansion `slabLegendreExpansion`, and
   exact moment recovery.
2. **Steady-State & Time-Dependent Equivalences**: Galerkin equivalence
   `isSteady1DPNGalerkin_iff`, projection `isRepaired1DSlabRTESolution_imp_isSteady1DPNSolution`,
   and explicit $P_1$ and $P_3$ PDE equivalences.
3. **1D Appendix A Discrepancy Witnesses**: `literalAppendixA_R_inverted` (inverted $R_\ell$ at
   `appendix.tex:59`) and `literalAppendixA_B_missing_mu` (missing $\mu$ factor at
   `appendix.tex:62`).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

/-! ### Section 1: 1D Slab Flux and Scattering Projection Matrices -/

/-- One-dimensional slab $P_N$ flux matrix defined via the Galerkin integral
$\mathbf{B}_{\ell,\ell'} = \frac{2\ell' + 1}{2}\int_{-1}^1 \mu P_\ell(\mu) P_{\ell'}(\mu)\,
\mathrm{d}\mu$. -/
def slabFluxMatB (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun ℓ ℓ' ↦
    ((2 * (ℓ'.1 : ℝ) + 1) / 2) *
      ∫ μ in (-1 : ℝ)..1,
        μ * (Polynomial.legendre ℓ.1).eval μ * (Polynomial.legendre ℓ'.1).eval μ

lemma slabFluxMatB_def (N : ℕ) :
    slabFluxMatB N = Matrix.of fun ℓ ℓ' ↦
      ((2 * (ℓ'.1 : ℝ) + 1) / 2) *
        ∫ μ in (-1 : ℝ)..1,
          μ * (Polynomial.legendre ℓ.1).eval μ * (Polynomial.legendre ℓ'.1).eval μ := by rfl

private lemma X_mul_legendre_eval (ℓ : ℕ) (μ : ℝ) :
    μ * (Polynomial.legendre ℓ).eval μ =
      (((ℓ : ℝ) + 1) / (2 * (ℓ : ℝ) + 1)) * (Polynomial.legendre (ℓ + 1)).eval μ +
        if ℓ = 0 then 0
        else ((ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)) * (Polynomial.legendre (ℓ - 1)).eval μ := by
  rcases ℓ with _ | n
  · simp
  · have hrec := congrArg (Polynomial.eval μ) (Polynomial.legendre_three_term_recurrence n)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero] at hrec
    have hden : (2 * ((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; field_simp [hden]; linear_combination -hrec

/-- Closed-form tridiagonal entry formula for `slabFluxMatB`. -/
@[simp]
theorem slabFluxMatB_apply (N : ℕ) (ℓ ℓ' : Fin (N + 1)) :
    slabFluxMatB N ℓ ℓ' =
      (if ℓ.1 + 1 = ℓ'.1 then ((ℓ.1 : ℝ) + 1) / (2 * (ℓ.1 : ℝ) + 1) else 0) +
        (if ℓ'.1 + 1 = ℓ.1 then (ℓ.1 : ℝ) / (2 * (ℓ.1 : ℝ) + 1) else 0) := by
  rw [slabFluxMatB_def, Matrix.of_apply]
  have hfun : (fun μ : ℝ ↦ μ * (Polynomial.legendre ℓ.1).eval μ *
      (Polynomial.legendre ℓ'.1).eval μ) = fun μ : ℝ ↦
      (((ℓ.1 : ℝ) + 1) / (2 * (ℓ.1 : ℝ) + 1)) *
        ((Polynomial.legendre (ℓ.1 + 1)).eval μ * (Polynomial.legendre ℓ'.1).eval μ) +
      (if ℓ.1 = 0 then 0 else ((ℓ.1 : ℝ) / (2 * (ℓ.1 : ℝ) + 1))) *
        ((Polynomial.legendre (ℓ.1 - 1)).eval μ * (Polynomial.legendre ℓ'.1).eval μ) := by
    ext μ; rw [X_mul_legendre_eval ℓ.1 μ]; split_ifs <;> ring
  have hci : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume (-1) 1 :=
    fun _ hg ↦ hg.intervalIntegrable (-1) 1
  rw [hfun, intervalIntegral.integral_add (hci _ <| by fun_prop) (hci _ <| by fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Polynomial.integral_legendre_mul_legendre, Polynomial.integral_legendre_mul_legendre]
  have hden : (2 * (ℓ'.1 : ℝ) + 1) ≠ 0 := by positivity
  by_cases h1 : ℓ.1 + 1 = ℓ'.1 <;> by_cases h2 : ℓ'.1 + 1 = ℓ.1
  · omega
  · have hne : ℓ.1 - 1 ≠ ℓ'.1 := by omega
    simp only [h1, ↓reduceIte, h2, hne, mul_zero, add_zero]
    rw [← h1]; push_cast; field_simp [hden]
  · have hne : ℓ.1 ≠ 0 := by omega
    have heq : ℓ.1 - 1 = ℓ'.1 := by omega
    simp only [h1, ↓reduceIte, h2, hne, heq]; field_simp [hden]; ring
  · simp only [h1, ↓reduceIte, h2]
    by_cases h0 : ℓ.1 = 0
    · simp [h0]
    · have hne : ℓ.1 - 1 ≠ ℓ'.1 := by omega
      simp [h0, hne]

/-- Repaired 1D slab scattering projection matrix $\mathbf{R} = \mathrm{diag}(0, 1, \dots, 1)$
with entries $1 - \delta_{\ell, 0}$. -/
def slabMatR (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun ℓ ↦ if ℓ.1 = 0 then 0 else 1

lemma slabMatR_def (N : ℕ) :
    slabMatR N = Matrix.diagonal fun ℓ ↦ if ℓ.1 = 0 then 0 else 1 := by rfl

@[simp]
theorem slabMatR_apply (N : ℕ) (ℓ ℓ' : Fin (N + 1)) :
    slabMatR N ℓ ℓ' = if ℓ = ℓ' then (if ℓ.1 = 0 then 0 else 1) else 0 := by
  simp [slabMatR_def, Matrix.diagonal_apply]

/-- `slabMatR N` is positive semidefinite. -/
theorem slabMatR_posSemidef (N : ℕ) : (slabMatR N).PosSemidef := by
  let : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [slabMatR_def]
  exact Matrix.PosSemidef.diagonal fun ℓ ↦ by split_ifs <;> norm_num

/-- Literal 1D slab matrix $\mathrm{diag}(1, 0, \dots, 0)$ arising from
$R_\ell = \delta_{\ell,0}$, inverting zero and positive modes. -/
def literalSlabMatR (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun ℓ ↦ if ℓ.1 = 0 then 1 else 0

lemma literalSlabMatR_def (N : ℕ) :
    literalSlabMatR N = Matrix.diagonal fun ℓ ↦ if ℓ.1 = 0 then 1 else 0 := by rfl

@[simp]
theorem literalSlabMatR_apply (N : ℕ) (ℓ ℓ' : Fin (N + 1)) :
    literalSlabMatR N ℓ ℓ' = if ℓ = ℓ' then (if ℓ.1 = 0 then 1 else 0) else 0 := by
  simp [literalSlabMatR_def, Matrix.diagonal_apply]

/-! ### Section 2: 1D Slab Legendre Expansion and Galerkin Equivalence -/

/-- One-dimensional slab Legendre expansion
$u_{\mathrm{PN}}(\mu) = \sum_{\ell=0}^N (2\ell + 1) v_\ell P_\ell(\mu)$. -/
def slabLegendreExpansion (N : ℕ) (v : Fin (N + 1) → ℝ) (μ : ℝ) : ℝ :=
  ∑ ℓ : Fin (N + 1), (2 * (ℓ.1 : ℝ) + 1) * v ℓ * (Polynomial.legendre ℓ.1).eval μ

lemma slabLegendreExpansion_def (N : ℕ) (v : Fin (N + 1) → ℝ) :
    slabLegendreExpansion N v = fun μ ↦
      ∑ ℓ : Fin (N + 1), (2 * (ℓ.1 : ℝ) + 1) * v ℓ * (Polynomial.legendre ℓ.1).eval μ := by rfl

@[simp]
theorem slabLegendreExpansion_apply (N : ℕ) (v : Fin (N + 1) → ℝ) (μ : ℝ) :
    slabLegendreExpansion N v μ =
      ∑ ℓ : Fin (N + 1), (2 * (ℓ.1 : ℝ) + 1) * v ℓ * (Polynomial.legendre ℓ.1).eval μ := by rfl

@[fun_prop]
theorem continuous_slabLegendreExpansion (N : ℕ) (v : Fin (N + 1) → ℝ) :
    Continuous (slabLegendreExpansion N v) := by
  rw [slabLegendreExpansion_def]
  exact continuous_finsetSum _ fun ℓ _ ↦ continuous_const.mul (Polynomial.legendre ℓ.1).continuous

/-- Exact Legendre moment recovery
$\frac{1}{2}\int_{-1}^1 u_{\mathrm{PN}}(\mu) P_k(\mu)\,\mathrm{d}\mu = v_k$. -/
theorem integral_slabLegendreExpansion_mul_legendre (N : ℕ) (v : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    (1 / 2 : ℝ) *
        ∫ μ in (-1 : ℝ)..1, slabLegendreExpansion N v μ * (Polynomial.legendre k.1).eval μ =
      v k := by
  have hfun : (fun μ : ℝ ↦ slabLegendreExpansion N v μ * (Polynomial.legendre k.1).eval μ) =
      fun μ : ℝ ↦ ∑ ℓ : Fin (N + 1), ((2 * (ℓ.1 : ℝ) + 1) * v ℓ) *
        ((Polynomial.legendre ℓ.1).eval μ * (Polynomial.legendre k.1).eval μ) := by
    ext μ; rw [slabLegendreExpansion_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun _ _ ↦
    (by fun_prop : Continuous fun μ : ℝ ↦ _).intervalIntegrable (-1) 1]
  simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  rw [Finset.sum_eq_single k (fun ℓ _ hne ↦ by simp [show ℓ.1 ≠ k.1 from fun h ↦ hne (Fin.ext h)])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have hk : (2 * (k.1 : ℝ) + 1) ≠ 0 := by positivity
  simp only [↓reduceIte]; field_simp [hk]

/-- Zeroth slab moment recovery
$\frac{1}{2}\int_{-1}^1 u_{\mathrm{PN}}(\mu)\,\mathrm{d}\mu = v_0$. -/
theorem integral_slabLegendreExpansion (N : ℕ) (v : Fin (N + 1) → ℝ) :
    (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, slabLegendreExpansion N v μ = v 0 := by
  simpa using integral_slabLegendreExpansion_mul_legendre N v 0

/-- Legendre source moments $f_\ell(z) = \frac{1}{2}\int_{-1}^1 f_1(z, \mu) P_\ell(\mu)\,
\mathrm{d}\mu$. -/
def slabSourceMoments (N : ℕ) (f₁ : UnitAddCircle → ℝ → ℝ) (z : UnitAddCircle)
    (ℓ : Fin (N + 1)) : ℝ :=
  (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, f₁ z μ * (Polynomial.legendre ℓ.1).eval μ

lemma slabSourceMoments_def (N : ℕ) (f₁ : UnitAddCircle → ℝ → ℝ) (z : UnitAddCircle)
    (ℓ : Fin (N + 1)) :
    slabSourceMoments N f₁ z ℓ =
      (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, f₁ z μ * (Polynomial.legendre ℓ.1).eval μ := by rfl

/-- Steady-state 1D slab $P_N$ system:
$\mathbf{B}\partial_z \mathbf{v} + \varepsilon\sigma_{\mathrm{a}}\mathbf{v} +
(\sigma_{\mathrm{t}}/\varepsilon - \varepsilon\sigma_{\mathrm{a}})\mathbf{R}\mathbf{v} =
\varepsilon \mathbf{f}_{\mathrm{slab}}$. -/
def IsSteady1DPNSolution (N : ℕ) (ε : ℝ) (σ_t σ_a : UnitAddCircle → ℝ)
    (f_slab v : UnitAddCircle → Fin (N + 1) → ℝ) : Prop :=
  (∀ z ℓ, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle)) ℓ) 0) ∧
  ∀ z : UnitAddCircle,
    (slabFluxMatB N).mulVec (fun ℓ ↦ circleDeriv (fun z' ↦ v z' ℓ) z) +
        (ε * σ_a z) • v z + (σ_t z / ε - ε * σ_a z) • (slabMatR N).mulVec (v z) =
      ε • f_slab z

lemma isSteady1DPNSolution_iff {N : ℕ} {ε : ℝ} {σ_t σ_a : UnitAddCircle → ℝ}
    {f_slab v : UnitAddCircle → Fin (N + 1) → ℝ} :
    IsSteady1DPNSolution N ε σ_t σ_a f_slab v ↔
      (∀ z ℓ, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle)) ℓ) 0) ∧
      ∀ z : UnitAddCircle,
        (slabFluxMatB N).mulVec (fun ℓ ↦ circleDeriv (fun z' ↦ v z' ℓ) z) +
            (ε * σ_a z) • v z + (σ_t z / ε - ε * σ_a z) • (slabMatR N).mulVec (v z) =
          ε • f_slab z := Iff.rfl

/-- Galerkin projection of the repaired 1D slab RTE against $\frac{1}{2} P_\ell(\mu)$ for
$0 \le \ell \le N$ using the Legendre expansion $u_{\mathrm{PN}}(z, \mu)$. -/
def IsSteady1DPNGalerkin (N : ℕ) (ε : ℝ) (σ_t σ_a : UnitAddCircle → ℝ)
    (f₁ : UnitAddCircle → ℝ → ℝ) (v : UnitAddCircle → Fin (N + 1) → ℝ) : Prop :=
  (∀ z ℓ, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle)) ℓ) 0) ∧
  ∀ (z : UnitAddCircle) (ℓ : Fin (N + 1)),
    let uPN : UnitAddCircle → ℝ → ℝ := fun z' μ ↦ slabLegendreExpansion N (v z') μ
    (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
      (μ * circleDeriv (fun z' ↦ uPN z' μ) z + (σ_t z / ε) * uPN z μ) *
        (Polynomial.legendre ℓ.1).eval μ =
    (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
      ((1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) * (∫ μ' in (-1 : ℝ)..1, uPN z μ') +
        ε * f₁ z μ) * (Polynomial.legendre ℓ.1).eval μ

lemma isSteady1DPNGalerkin_def (N : ℕ) (ε : ℝ) (σ_t σ_a : UnitAddCircle → ℝ)
    (f₁ : UnitAddCircle → ℝ → ℝ) (v : UnitAddCircle → Fin (N + 1) → ℝ) :
    IsSteady1DPNGalerkin N ε σ_t σ_a f₁ v =
      ((∀ z ℓ, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle)) ℓ) 0) ∧
      ∀ (z : UnitAddCircle) (ℓ : Fin (N + 1)),
        let uPN : UnitAddCircle → ℝ → ℝ := fun z' μ ↦ slabLegendreExpansion N (v z') μ
        (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
          (μ * circleDeriv (fun z' ↦ uPN z' μ) z + (σ_t z / ε) * uPN z μ) *
            (Polynomial.legendre ℓ.1).eval μ =
        (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
          ((1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) * (∫ μ' in (-1 : ℝ)..1, uPN z μ') +
            ε * f₁ z μ) * (Polynomial.legendre ℓ.1).eval μ) := by rfl

private lemma circleDeriv_slabLegendreExpansion (N : ℕ) {v : UnitAddCircle → Fin (N + 1) → ℝ}
    {z : UnitAddCircle}
    (hv : ∀ ℓ, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle)) ℓ) 0) (μ : ℝ) :
    circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z =
      slabLegendreExpansion N (fun ℓ ↦ circleDeriv (fun z' ↦ v z' ℓ) z) μ := by
  rw [circleDeriv_def, slabLegendreExpansion_apply]
  have hsum : (fun t : ℝ ↦ slabLegendreExpansion N (v (z + (t : UnitAddCircle))) μ) =
      ∑ ℓ : Fin (N + 1), fun t : ℝ ↦
        ((2 * (ℓ.1 : ℝ) + 1) * (Polynomial.legendre ℓ.1).eval μ) *
          v (z + (t : UnitAddCircle)) ℓ := by
    ext t; rw [slabLegendreExpansion_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, deriv_sum fun ℓ _ ↦ (hv ℓ).const_mul _]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [deriv_const_mul _ (hv ℓ), circleDeriv_def]; ring

/-- Equivalence between the $\frac{1}{2}P_\ell$-Galerkin projection of the repaired 1D slab RTE
and `IsSteady1DPNSolution`. -/
theorem isSteady1DPNGalerkin_iff {N : ℕ} {ε : ℝ} {σ_t σ_a : UnitAddCircle → ℝ}
    {f₁ : UnitAddCircle → ℝ → ℝ} {v : UnitAddCircle → Fin (N + 1) → ℝ}
    (hf : ∀ z, IntervalIntegrable (f₁ z) volume (-1) 1) :
    IsSteady1DPNGalerkin N ε σ_t σ_a f₁ v ↔
      IsSteady1DPNSolution N ε σ_t σ_a (slabSourceMoments N f₁) v := by
  rw [isSteady1DPNGalerkin_def, isSteady1DPNSolution_iff]
  refine and_congr_right fun hv ↦ ?_
  have hci : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume (-1) 1 :=
    fun _ hg ↦ hg.intervalIntegrable (-1) 1
  have hcomp (z : UnitAddCircle) (ℓ : Fin (N + 1)) :
      ((1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
        (μ * circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z +
          (σ_t z / ε) * slabLegendreExpansion N (v z) μ) *
          (Polynomial.legendre ℓ.1).eval μ =
      (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
        ((1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) *
            (∫ μ' in (-1 : ℝ)..1, slabLegendreExpansion N (v z) μ') +
          ε * f₁ z μ) * (Polynomial.legendre ℓ.1).eval μ) ↔
      ((slabFluxMatB N).mulVec (fun k ↦ circleDeriv (fun z' ↦ v z' k) z) ℓ +
          (ε * σ_a z) * v z ℓ + (σ_t z / ε - ε * σ_a z) * (slabMatR N).mulVec (v z) ℓ =
        ε * slabSourceMoments N f₁ z ℓ) := by
    have hL1 : (fun μ : ℝ ↦
        (μ * circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z +
          (σ_t z / ε) * slabLegendreExpansion N (v z) μ) * (Polynomial.legendre ℓ.1).eval μ) =
        fun μ : ℝ ↦ (∑ ℓ' : Fin (N + 1),
          ((2 * (ℓ'.1 : ℝ) + 1) * circleDeriv (fun z' ↦ v z' ℓ') z) *
            (μ * (Polynomial.legendre ℓ.1).eval μ * (Polynomial.legendre ℓ'.1).eval μ)) +
        (σ_t z / ε) * (slabLegendreExpansion N (v z) μ * (Polynomial.legendre ℓ.1).eval μ) := by
      ext μ; rw [circleDeriv_slabLegendreExpansion N (hv z) μ, slabLegendreExpansion_apply,
        add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · ring
    have hLHS :
        (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
          (μ * circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z +
            (σ_t z / ε) * slabLegendreExpansion N (v z) μ) *
            (Polynomial.legendre ℓ.1).eval μ =
        (slabFluxMatB N).mulVec (fun k ↦ circleDeriv (fun z' ↦ v z' k) z) ℓ +
          (σ_t z / ε) * v z ℓ := by
      rw [hL1, intervalIntegral.integral_add (hci _ <| by fun_prop) (hci _ <| by fun_prop),
        intervalIntegral.integral_finsetSum fun _ _ ↦ hci _ (by fun_prop),
        intervalIntegral.integral_const_mul, mul_add]
      congr 1
      · rw [Finset.mul_sum, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, slabFluxMatB_def, Matrix.of_apply]; ring
      · rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc,
          integral_slabLegendreExpansion_mul_legendre]
    have hR1 : (fun μ : ℝ ↦
        ((1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) *
            (∫ μ' in (-1 : ℝ)..1, slabLegendreExpansion N (v z) μ') +
          ε * f₁ z μ) * (Polynomial.legendre ℓ.1).eval μ) =
        fun μ : ℝ ↦ ((σ_t z / ε - ε * σ_a z) * v z 0) *
          ((Polynomial.legendre 0).eval μ * (Polynomial.legendre ℓ.1).eval μ) +
        ε * (f₁ z μ * (Polynomial.legendre ℓ.1).eval μ) := by
      ext μ; rw [Polynomial.legendre_zero, Polynomial.eval_one, one_mul]
      linear_combination (σ_t z / ε - ε * σ_a z) * (Polynomial.legendre ℓ.1).eval μ *
        integral_slabLegendreExpansion N (v z)
    have hintR2 : IntervalIntegrable (fun μ : ℝ ↦
        ε * (f₁ z μ * (Polynomial.legendre ℓ.1).eval μ)) volume (-1) 1 :=
      ((hf z).mul_continuousOn (Polynomial.legendre ℓ.1).continuous.continuousOn).const_mul ε
    have hRHS :
        (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1,
          ((1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) *
              (∫ μ' in (-1 : ℝ)..1, slabLegendreExpansion N (v z) μ') +
            ε * f₁ z μ) * (Polynomial.legendre ℓ.1).eval μ =
        (if ℓ.1 = 0 then (σ_t z / ε - ε * σ_a z) * v z 0 else 0) +
          ε * slabSourceMoments N f₁ z ℓ := by
      rw [hR1, intervalIntegral.integral_add (hci _ <| by fun_prop) hintR2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        Polynomial.integral_legendre_mul_legendre, mul_add]
      congr 1
      · by_cases h0 : ℓ.1 = 0
        · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add]; ring
        · simp only [h0, Ne.symm h0, ↓reduceIte, mul_zero]
      · rw [slabSourceMoments_def]; ring
    have hRmul : (slabMatR N).mulVec (v z) ℓ = if ℓ.1 = 0 then 0 else v z ℓ := by
      rw [slabMatR_def, Matrix.mulVec_diagonal]; split_ifs <;> ring
    rw [hLHS, hRHS, hRmul]
    by_cases h0 : ℓ.1 = 0
    · obtain rfl : ℓ = 0 := Fin.ext h0
      simp only [Fin.val_zero, ↓reduceIte]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · simp only [h0, ↓reduceIte]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hcomp]
  exact ⟨fun h z ↦ funext fun ℓ ↦ h z ℓ, fun h z ℓ ↦ congrFun (h z) ℓ⟩

/-- Any Legendre expansion `slabLegendreExpansion N (v z)` solving `IsRepaired1DSlabRTESolution`
solves `IsSteady1DPNSolution` with source moments `slabSourceMoments N f₁`. -/
theorem isRepaired1DSlabRTESolution_imp_isSteady1DPNSolution {N : ℕ} {ε : ℝ}
    {σ_t σ_a : UnitAddCircle → ℝ} {f₁ : UnitAddCircle → ℝ → ℝ}
    {v : UnitAddCircle → Fin (N + 1) → ℝ}
    (hf : ∀ z, IntervalIntegrable (f₁ z) volume (-1) 1)
    (hv : ∀ z ℓ, DifferentiableAt ℝ (fun t : ℝ ↦ v (z + (t : UnitAddCircle)) ℓ) 0)
    (hsol : IsRepaired1DSlabRTESolution ε σ_t σ_a f₁
      (fun z μ ↦ slabLegendreExpansion N (v z) μ)) :
    IsSteady1DPNSolution N ε σ_t σ_a (slabSourceMoments N f₁) v := by
  have h3d := (isSteadyRTESolution_lift1DToT3_iff σ_t σ_a f₁ _
    (fun z ↦ continuous_slabLegendreExpansion N (v z))).mpr hsol
  obtain ⟨_, _, hpde⟩ := isSteadyRTESolution_iff.mp h3d
  refine (isSteady1DPNGalerkin_iff hf).mp ⟨hv, fun z ℓ ↦ ?_⟩
  congr 1
  refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
  let x : UnitAddTorus (Fin 3) := fun _ ↦ z
  let ω : S2 := SphericalHarmonic.colatSpherePoint (Real.arccos μ) 0
  have hω2 : (ω : E3) 2 = μ := by
    rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two,
      Real.cos_arccos hμ.1 hμ.2, one_mul]
  have hpx := hpde x ω
  have hdiff_u : DifferentiableAt ℝ
      (fun t : ℝ ↦ slabLegendreExpansion N (v (z + (t : UnitAddCircle))) μ) 0 := by
    have heq : (fun t : ℝ ↦ slabLegendreExpansion N (v (z + (t : UnitAddCircle))) μ) =
        fun t : ℝ ↦ ∑ k : Fin (N + 1),
          ((2 * (k.1 : ℝ) + 1) * (Polynomial.legendre k.1).eval μ) *
            v (z + (t : UnitAddCircle)) k := by
      ext t; rw [slabLegendreExpansion_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact DifferentiableAt.fun_sum fun k _ ↦ (hv z k).const_mul _
  have hdu : HasDerivAt (fun t : ℝ ↦ slabLegendreExpansion N (v (z + (t : UnitAddCircle))) μ)
      (circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z) 0 := by
    rw [circleDeriv_def]; exact hdiff_u.hasDerivAt
  have hfd : HasFDerivAt (fun h : E3 ↦
        lift1DToT3 (fun z' μ' ↦ slabLegendreExpansion N (v z') μ') (x + toUnitAddTorus h) ω)
      ((circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z) •
        (EuclideanSpace.proj (𝕜 := ℝ) 2 : E3 →L[ℝ] ℝ)) 0 := by
    convert hdu.comp_hasFDerivAt (0 : E3) (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt using 1
    ext h; simp [lift1DToT3_def, MeasureTheory.toUnitAddTorus_apply, hω2, x]
  have hder : torusFDeriv (fun y ↦
        lift1DToT3 (fun z' μ' ↦ slabLegendreExpansion N (v z') μ') y ω) x (ω : E3) =
      μ * circleDeriv (fun z' ↦ slabLegendreExpansion N (v z') μ) z := by
    rw [MeasureTheory.torusFDeriv_def, hfd.fderiv]; simp [hω2, mul_comm]
  have havg : angularAvg (lift1DToT3 (fun z' μ' ↦ slabLegendreExpansion N (v z') μ') x) =
      (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, slabLegendreExpansion N (v z) μ' := by
    have heq : lift1DToT3 (fun z' μ' ↦ slabLegendreExpansion N (v z') μ') x =
        fun ω' : S2 ↦ slabLegendreExpansion N (v z) ((ω' : E3) 2) := by
      ext ω'; simp [lift1DToT3_def, x]
    rw [heq]; exact angularAvg_comp_coordTwo (continuous_slabLegendreExpansion N (v z))
  rw [hder, havg] at hpx
  simp only [lift1DSpatial_def, lift1DToT3_def, hω2, x] at hpx
  have hpx' : μ * circleDeriv (fun z' ↦ (fun z' μ ↦ slabLegendreExpansion N (v z') μ) z' μ) z +
      (σ_t z / ε) * slabLegendreExpansion N (v z) μ =
      (1 / 2 : ℝ) * (σ_t z / ε - ε * σ_a z) *
        (∫ μ' in (-1 : ℝ)..1, slabLegendreExpansion N (v z) μ') + ε * f₁ z μ := by
    linear_combination hpx
  exact congrArg (· * (Polynomial.legendre ℓ.1).eval μ) hpx'

/-! ### Section 3: Explicit 1D $P_1$ and $P_3$ PDE Systems -/

/-- Explicit $2 \times 2$ flux matrix $\mathbf{B}_1$ for the 1D $P_1$ model. -/
theorem slabFluxMatB_one_eq : slabFluxMatB 1 = ![![0, 1], ![1 / 3, 0]] := by
  ext ℓ ℓ'; fin_cases ℓ <;> fin_cases ℓ' <;> simp; norm_num

/-- Explicit $4 \times 4$ flux matrix $\mathbf{B}_3$ for the 1D $P_3$ model. -/
theorem slabFluxMatB_three_eq :
    slabFluxMatB 3 =
      ![![0, 1, 0, 0], ![1 / 3, 0, 2 / 3, 0], ![0, 2 / 5, 0, 3 / 5], ![0, 0, 3 / 7, 0]] := by
  ext ℓ ℓ'; fin_cases ℓ <;> fin_cases ℓ' <;> simp <;> norm_num

/-- Time-dependent 1D slab $P_N$ system:
$\varepsilon \partial_t \mathbf{v} + \mathbf{B}\partial_z \mathbf{v} +
\varepsilon\sigma_{\mathrm{a}}\mathbf{v} +
(\sigma_{\mathrm{t}}/\varepsilon - \varepsilon\sigma_{\mathrm{a}})\mathbf{R}\mathbf{v} =
\varepsilon \mathbf{f}_{\mathrm{slab}}$. -/
def IsTimeDep1DPNSolution (N : ℕ) (ε : ℝ) (σ_t σ_a : UnitAddCircle → ℝ)
    (f_slab v : ℝ → UnitAddCircle → Fin (N + 1) → ℝ) : Prop :=
  (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s ↦ v s z ℓ) t) ∧
  (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s : ℝ ↦ v t (z + (s : UnitAddCircle)) ℓ) 0) ∧
  ∀ t, 0 < t → ∀ z : UnitAddCircle,
    ε • (fun ℓ ↦ deriv (fun s ↦ v s z ℓ) t) +
        (slabFluxMatB N).mulVec (fun ℓ ↦ circleDeriv (fun z' ↦ v t z' ℓ) z) +
        (ε * σ_a z) • v t z +
        (σ_t z / ε - ε * σ_a z) • (slabMatR N).mulVec (v t z) =
      ε • f_slab t z

lemma isTimeDep1DPNSolution_iff {N : ℕ} {ε : ℝ} {σ_t σ_a : UnitAddCircle → ℝ}
    {f_slab v : ℝ → UnitAddCircle → Fin (N + 1) → ℝ} :
    IsTimeDep1DPNSolution N ε σ_t σ_a f_slab v ↔
      (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s ↦ v s z ℓ) t) ∧
      (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s : ℝ ↦ v t (z + (s : UnitAddCircle)) ℓ) 0) ∧
      ∀ t, 0 < t → ∀ z : UnitAddCircle,
        ε • (fun ℓ ↦ deriv (fun s ↦ v s z ℓ) t) +
            (slabFluxMatB N).mulVec (fun ℓ ↦ circleDeriv (fun z' ↦ v t z' ℓ) z) +
            (ε * σ_a z) • v t z +
            (σ_t z / ε - ε * σ_a z) • (slabMatR N).mulVec (v t z) =
          ε • f_slab t z := Iff.rfl

/-- Equivalence between the homogeneous time-dependent 1D $P_1$ system ($\sigma_{\mathrm{t}} = 1,
\sigma_{\mathrm{a}} = 0, f = 0$) and the explicit 1D $P_1$ PDE system for $\rho = v_0,
m = v_1$. -/
theorem isTimeDep1DPNSolution_one_iff (ε : ℝ) (v : ℝ → UnitAddCircle → Fin 2 → ℝ) :
    IsTimeDep1DPNSolution 1 ε (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 0) v ↔
      (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s ↦ v s z ℓ) t) ∧
      (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s : ℝ ↦ v t (z + (s : UnitAddCircle)) ℓ) 0) ∧
      ∀ t, 0 < t → ∀ z : UnitAddCircle,
        let ρ := fun s z' ↦ v s z' 0
        let m := fun s z' ↦ v s z' 1
        ε * deriv (fun s ↦ ρ s z) t + circleDeriv (fun z' ↦ m t z') z = 0 ∧
        ε * deriv (fun s ↦ m s z) t + (1 / 3 : ℝ) * circleDeriv (fun z' ↦ ρ t z') z =
          -(1 / ε) * m t z := by
  rw [isTimeDep1DPNSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ imp_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  have hB : (slabFluxMatB 1).mulVec (fun ℓ ↦ circleDeriv (fun z' ↦ v t z' ℓ) z) =
      ![circleDeriv (fun z' ↦ v t z' 1) z, (1 / 3 : ℝ) * circleDeriv (fun z' ↦ v t z' 0) z] := by
    rw [slabFluxMatB_one_eq]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have hR : (slabMatR 1).mulVec (v t z) = ![0, v t z 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [hB, hR, funext_iff, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Equivalence between the homogeneous time-dependent 1D $P_3$ system ($\sigma_{\mathrm{t}} = 1,
\sigma_{\mathrm{a}} = 0, f = 0$) and the explicit 1D $P_3$ PDE system for
$(\rho, m, w, q) = (v_0, v_1, v_2, v_3)$. -/
theorem isTimeDep1DPNSolution_three_iff (ε : ℝ) (v : ℝ → UnitAddCircle → Fin 4 → ℝ) :
    IsTimeDep1DPNSolution 3 ε (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ _ ↦ 0) v ↔
      (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s ↦ v s z ℓ) t) ∧
      (∀ t, 0 < t → ∀ z ℓ, DifferentiableAt ℝ (fun s : ℝ ↦ v t (z + (s : UnitAddCircle)) ℓ) 0) ∧
      ∀ t, 0 < t → ∀ z : UnitAddCircle,
        let ρ := fun s z' ↦ v s z' 0
        let m := fun s z' ↦ v s z' 1
        let w := fun s z' ↦ v s z' 2
        let q := fun s z' ↦ v s z' 3
        (ε * deriv (fun s ↦ ρ s z) t + circleDeriv (fun z' ↦ m t z') z = 0) ∧
        (ε * deriv (fun s ↦ m s z) t + (1 / 3 : ℝ) * circleDeriv (fun z' ↦ ρ t z') z +
            (2 / 3 : ℝ) * circleDeriv (fun z' ↦ w t z') z = -(1 / ε) * m t z) ∧
        (ε * deriv (fun s ↦ w s z) t + (2 / 5 : ℝ) * circleDeriv (fun z' ↦ m t z') z +
            (3 / 5 : ℝ) * circleDeriv (fun z' ↦ q t z') z = -(1 / ε) * w t z) ∧
        (ε * deriv (fun s ↦ q s z) t + (3 / 7 : ℝ) * circleDeriv (fun z' ↦ w t z') z =
          -(1 / ε) * q t z) := by
  rw [isTimeDep1DPNSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ imp_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  have hB : (slabFluxMatB 3).mulVec (fun ℓ ↦ circleDeriv (fun z' ↦ v t z' ℓ) z) =
      ![circleDeriv (fun z' ↦ v t z' 1) z,
        (1 / 3 : ℝ) * circleDeriv (fun z' ↦ v t z' 0) z +
          (2 / 3 : ℝ) * circleDeriv (fun z' ↦ v t z' 2) z,
        (2 / 5 : ℝ) * circleDeriv (fun z' ↦ v t z' 1) z +
          (3 / 5 : ℝ) * circleDeriv (fun z' ↦ v t z' 3) z,
        (3 / 7 : ℝ) * circleDeriv (fun z' ↦ v t z' 2) z] := by
    rw [slabFluxMatB_three_eq]; ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR : (slabMatR 3).mulVec (v t z) = ![0, v t z 1, v t z 2, v t z 3] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have h4 : ∀ p q : Fin 4 → ℝ,
      (∀ i : Fin 4, p i = q i) ↔ (p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 ∧ p 3 = q 3) :=
    fun p q ↦
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hB, hR, funext_iff, h4]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-! ### Section 4: 1D Slab Discrepancy Witnesses -/

/-- Discrepancy witness: the literal $R_\ell = \delta_{\ell,0}$ disagrees with `slabMatR`
($1 - \delta_{\ell,0}$) for all $N \ge 1$ and produces an invalid $P_1$ system. -/
theorem literalAppendixA_R_inverted {N : ℕ} (hN : 1 ≤ N) :
    literalSlabMatR N ≠ slabMatR N ∧
      (literalSlabMatR 1).mulVec ![1, 1] ≠ (slabMatR 1).mulVec ![1, 1] ∧
      ((slabFluxMatB 1).mulVec ![0, 0] + (1 : ℝ) • ![1, 1] +
          (1 - 0 : ℝ) • (literalSlabMatR 1).mulVec ![1, 1] ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let i1 : Fin (N + 1) := ⟨1, Nat.succ_le_succ hN⟩
    have h11 := congrArg (fun M ↦ M i1 i1) h
    simp [i1] at h11
  · intro h; have h0 := congrFun h 0; simp [Matrix.mulVec, dotProduct] at h0
  · intro h; have h0 := congrFun h 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      slabFluxMatB_one_eq, Matrix.cons_val_zero, literalSlabMatR_apply, Fin.isValue] at h0
    rw [Fin.sum_univ_two] at h0
    norm_num at h0

/-- Literal 1D flux matrix integral missing the factor $\mu$. -/
def literalSlabFluxMatB (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun ℓ ℓ' ↦
    ((2 * (ℓ'.1 : ℝ) + 1) / 2) *
      ∫ μ in (-1 : ℝ)..1, (Polynomial.legendre ℓ.1).eval μ * (Polynomial.legendre ℓ'.1).eval μ

lemma literalSlabFluxMatB_def (N : ℕ) :
    literalSlabFluxMatB N = Matrix.of fun ℓ ℓ' ↦
      ((2 * (ℓ'.1 : ℝ) + 1) / 2) *
        ∫ μ in (-1 : ℝ)..1,
          (Polynomial.legendre ℓ.1).eval μ * (Polynomial.legendre ℓ'.1).eval μ := by rfl

/-- Discrepancy witness: omitting $\mu$ in the integrand collapses `literalSlabFluxMatB N` to
the identity matrix `1`, disagreeing with `slabFluxMatB N` for every $N \ge 1$. -/
theorem literalAppendixA_B_missing_mu {N : ℕ} (hN : 1 ≤ N) :
    literalSlabFluxMatB N = 1 ∧ literalSlabFluxMatB N ≠ slabFluxMatB N := by
  have hid : literalSlabFluxMatB N = 1 := by
    ext ℓ ℓ'
    rw [literalSlabFluxMatB_def, Matrix.of_apply, Polynomial.integral_legendre_mul_legendre,
      Matrix.one_apply]
    by_cases h : ℓ = ℓ'
    · subst h; have hne : (2 * (ℓ.1 : ℝ) + 1) ≠ 0 := by positivity
      simp only [↓reduceIte]; field_simp [hne]
    · simp [h, show ℓ.1 ≠ ℓ'.1 from fun heq ↦ h (Fin.ext heq)]
  refine ⟨hid, fun heq ↦ ?_⟩
  let i1 : Fin (N + 1) := ⟨1, Nat.succ_le_succ hN⟩
  have h01 := congrArg (fun M ↦ M 0 i1) heq
  have hne : (0 : Fin (N + 1)) ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  rw [hid, Matrix.one_apply_ne hne] at h01
  simp [i1] at h01

end Papers.arxiv_2404_10159
