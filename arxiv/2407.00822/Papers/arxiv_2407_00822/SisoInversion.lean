module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Druskin, S. Moskow, and M. Zaslavsky,
   "ROM inversion of monostatic data lifted to full MIMO", arXiv:2407.00822,
   https://arxiv.org/abs/2407.00822v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2407_00822.SisoLsl

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step 1 (Continued): SISO Lippmann–Schwinger Inversion, Defect Bounds, and Tikhonov Galerkin System

This module formalizes the Lippmann–Schwinger inversion, residual defect bounds, and Tikhonov
Galerkin discretization components of Section 3 ("Step 1: The LSL algorithm for SISO data") of
V. Druskin, S. Moskow, and M. Zaslavsky, *ROM inversion of monostatic data lifted to full MIMO*
(`arXiv:2407.00822v3`), under standard Lean axioms.

## Main declarations

- **SISO Lippmann-Schwinger operator and exact identity**:
  - `sisoLippmannSchwingerRhs`, `sisoLippmannSchwingerRhs_def`,
    `sisoLippmannSchwingerRhs_eq_intervalIntegral_inner`, `norm_potentialMulOp_le`,
    `potentialMulOp_add`, `potentialMulOp_smul`, `sisoLippmannSchwingerRhs_zero`,
    `sisoLippmannSchwingerRhs_smul`, `sisoLippmannSchwingerRhs_add`,
    `sisoLippmannSchwingerRhs_neg`, `sisoLippmannSchwingerRhs_sub`,
    `sisoLippmannSchwingerRhs_sum`, `siso_lippmann_schwinger_exact_time`,
    `siso_lippmann_schwinger_exact`, `siso_lippmann_schwinger_exact_of_hasCompactSupport`.
- **Data-generated SISO LSL internal fields, Born limit, and defect bounds**:
  - `sisoLslSnapshots`, `sisoLslSnapshots_def`, `sisoLslField`, `sisoLslField_def`,
    `continuous_sisoLslField`, `sisoLslField_neg`, `sisoLslField_node`,
    `IsSisoLslExactSolution`, `isSisoLslExactSolution_def`, `isSisoLslExactSolution_iff`,
    `sisoLslSnapshots_eq_born`, `isSisoLslExactSolution_background_iff`,
    `isSisoLslExactSolution_zero_of_background`.
  - `sisoLippmannSchwingerRhs_sub_field`, `norm_sisoLippmannSchwingerRhs_sub_field_le_integral`,
    `norm_sisoLippmannSchwingerRhs_sub_field_le`, `siso_lippmann_schwinger_defect_bound`,
    `isSisoLslExactSolution_residual_identity`, `norm_isSisoLslExactSolution_residual_le`.
- **Finite-dimensional Galerkin discretization and Tikhonov regularization**:
  - `sisoGalerkinMatrix`, `sisoGalerkinMatrix_def`, `sisoGalerkinMatrix_apply`,
    `sisoGalerkinMatrix_mulVec`, `sisoGalerkinMatrix_toEuclideanLin_apply`,
    `sisoDataMismatchVector`, `sisoDataMismatchVector_def`, `sisoDataMismatchVector_apply`,
    `sisoGalerkin_exact_iff_isSisoLslExactSolution`.
  - `sisoTikhonovCoeffs`, `sisoTikhonovCoeffs_def`, `sisoTikhonovPotential`,
    `sisoTikhonovPotential_def`, `sisoTikhonovCoeffs_isLeast`, `sisoTikhonovCoeffs_unique`,
    `existsUnique_sisoTikhonov_minimizer`, `sisoTikhonovObjective_eq_double_sum`,
    `norm_sisoTikhonovCoeffs_le`.
- **Finite-dimensional Cholesky and data-snapshot verification**:
  - `choleskyUpper_and_sisoDataSnapshots_fin_two_witness`.

## Source correspondence

- Equations `\eqref{Lipschj}` and `\eqref{LipschLj}`: `sisoLippmannSchwingerRhs`,
  `siso_lippmann_schwinger_exact_time`, `siso_lippmann_schwinger_exact`, `sisoLslSnapshots`,
  `sisoLslField`, `IsSisoLslExactSolution`, `sisoLslSnapshots_eq_born`,
  `isSisoLslExactSolution_background_iff`, `siso_lippmann_schwinger_defect_bound`,
  `isSisoLslExactSolution_residual_identity`, `norm_isSisoLslExactSolution_residual_le`,
  `sisoGalerkinMatrix`, `sisoDataMismatchVector`, `sisoTikhonovCoeffs`,
  `sisoTikhonovPotential`, `existsUnique_sisoTikhonov_minimizer`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_00822

open Filter MeasureTheory PaperLib Set TopologicalSpace Topology WithLp
open scoped BigOperators InnerProductSpace Matrix

/-! ### 5. SISO Lippmann-Schwinger Inversion, Defect Bounds, and Tikhonov Galerkin System -/

section SisoLippmannSchwinger

/-- Right-hand side of the SISO time-domain Lippmann-Schwinger integral equation for source `j`,
time `s`, internal field family `u_field`, and potential `q`:
$\int_0^s \int_\Omega w^{(j),0}(x, s - t)\, u^{(j)}(x, t)\, q(x)\,dx\,dt$. -/
def sisoLippmannSchwingerRhs {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin K) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x * u_field j t x * q x

/-- Definitional unfolding of `sisoLippmannSchwingerRhs`. -/
theorem sisoLippmannSchwingerRhs_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field q j s =
      ∫ t in (0 : ℝ)..s, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x * u_field j t x * q x := rfl

private lemma continuous_waveAntiDeriv_sub {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v : L2Omega Ω) (s : ℝ) :
    Continuous (fun t : ℝ ↦ waveAntiDeriv (neumannLaplacianNeg Ω) v (s - t)) :=
  Differentiable.continuous (fun r ↦ (hasDerivAt_waveAntiDeriv _ _ r).differentiableAt) |>.comp
    (continuous_const.sub continuous_id)

/-- Operator inner-product formulation of `sisoLippmannSchwingerRhs` using `potentialMulOp Ω q`
when `q ∈ L^\infty(\Omega)`. -/
theorem sisoLippmannSchwingerRhs_eq_intervalIntegral_inner {d K : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {g : Fin K → L2Omega Ω}
    {u_field : Fin K → ℝ → L2Omega Ω} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field q j s =
      ∫ t in (0 : ℝ)..s,
        ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
          potentialMulOp Ω q (u_field j t)⟫_ℝ := by
  rw [sisoLippmannSchwingerRhs_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact (inner_potentialMulOp hq _ _).symm

/-- Operator-norm bound `‖potentialMulOp Ω q‖ ≤ ‖hq.toLp q‖` in $L^\infty(\Omega)$. -/
theorem norm_potentialMulOp_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖potentialMulOp Ω q‖ ≤ ‖hq.toLp q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have heq : potentialMulOp Ω q f = (hq.toLp q • f : L2Omega Ω) := by
    apply Lp.ext
    filter_upwards [coeFn_potentialMulOp hq f,
      Lp.coeFn_lpSMul (r := 2) (hq.toLp q) f, hq.coeFn_toLp] with x hx hsm hqx
    rw [hx, hsm, Pi.smul_apply', hqx, smul_eq_mul]
  rw [heq]
  exact Lp.norm_smul_le (hq.toLp q) f

/-- Additivity of `potentialMulOp` in essentially bounded potentials `q₁, q₂ ∈ L^\infty(\Omega)`. -/
theorem potentialMulOp_add {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : MemLp q₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq₂ : MemLp q₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    potentialMulOp Ω (q₁ + q₂) = potentialMulOp Ω q₁ + potentialMulOp Ω q₂ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_potentialMulOp (hq₁.add hq₂) f, coeFn_potentialMulOp hq₁ f,
    coeFn_potentialMulOp hq₂ f,
    Lp.coeFn_add (potentialMulOp Ω q₁ f) (potentialMulOp Ω q₂ f)] with x h12 h1 h2 hadd
  change _ = (potentialMulOp Ω q₁ f + potentialMulOp Ω q₂ f) x
  rw [hadd, Pi.add_apply, h1, h2, h12, Pi.add_apply]
  ring

/-- Scalar homogeneity of `potentialMulOp` in essentially bounded potentials
`q ∈ L^\infty(\Omega)`. -/
theorem potentialMulOp_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    potentialMulOp Ω (c • q) = c • potentialMulOp Ω q := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_potentialMulOp (hq.const_smul c) f, coeFn_potentialMulOp hq f,
    Lp.coeFn_smul c (potentialMulOp Ω q f)] with x hcq hq_f hsm
  change _ = (c • potentialMulOp Ω q f) x
  rw [hsm, Pi.smul_apply, smul_eq_mul, hcq, hq_f, Pi.smul_apply, smul_eq_mul]
  ring

private lemma intervalIntegrable_lippmannSchwinger_integrand {d K : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (g : Fin K → L2Omega Ω)
    {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ j, Continuous (u_field j))
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin K) (s : ℝ) :
    IntervalIntegrable
      (fun t ↦ ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
        potentialMulOp Ω q (u_field j t)⟫_ℝ) volume 0 s := by
  refine Continuous.intervalIntegrable ?_ 0 s
  exact (continuous_waveAntiDeriv_sub Ω (g j) s).inner
    ((potentialMulOp Ω q).continuous.comp (hu j))

/-- Evaluating `sisoLippmannSchwingerRhs` at zero potential gives `0`. -/
@[simp]
theorem sisoLippmannSchwingerRhs_zero {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω) (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field 0 j s = 0 := by
  simp [sisoLippmannSchwingerRhs_def]

/-- Scalar homogeneity of `sisoLippmannSchwingerRhs` in the potential `q`. -/
theorem sisoLippmannSchwingerRhs_smul {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field (c • q) j s =
      c * sisoLippmannSchwingerRhs Ω g u_field q j s := by
  simp only [sisoLippmannSchwingerRhs_def, Pi.smul_apply, smul_eq_mul]
  have hin : ∀ t, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x * u_field j t x * (c * q x) =
      c • ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x * u_field j t x * q x := fun t ↦ by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul]; ring
  simp_rw [hin]
  rw [← smul_eq_mul c]
  exact intervalIntegral.integral_smul c _

/-- Additivity of `sisoLippmannSchwingerRhs` in essentially bounded potentials when `u_field` is
continuous in time. -/
theorem sisoLippmannSchwingerRhs_add {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ i, Continuous (u_field i))
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : MemLp q₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq₂ : MemLp q₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field (q₁ + q₂) j s =
      sisoLippmannSchwingerRhs Ω g u_field q₁ j s +
        sisoLippmannSchwingerRhs Ω g u_field q₂ j s := by
  rw [sisoLippmannSchwingerRhs_eq_intervalIntegral_inner (hq₁.add hq₂),
    sisoLippmannSchwingerRhs_eq_intervalIntegral_inner hq₁,
    sisoLippmannSchwingerRhs_eq_intervalIntegral_inner hq₂]
  have hpoint : ∀ t,
      ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
          potentialMulOp Ω (q₁ + q₂) (u_field j t)⟫_ℝ =
        ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
          potentialMulOp Ω q₁ (u_field j t)⟫_ℝ +
        ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
          potentialMulOp Ω q₂ (u_field j t)⟫_ℝ := fun t ↦ by
    rw [potentialMulOp_add hq₁ hq₂, add_apply, inner_add_right]
  simp_rw [hpoint]
  exact intervalIntegral.integral_add
    (intervalIntegrable_lippmannSchwinger_integrand g hu q₁ j s)
    (intervalIntegrable_lippmannSchwinger_integrand g hu q₂ j s)

/-- Negation of `sisoLippmannSchwingerRhs` in the potential `q`. -/
@[simp]
theorem sisoLippmannSchwingerRhs_neg {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field (-q) j s =
      -sisoLippmannSchwingerRhs Ω g u_field q j s := by
  rw [← neg_one_smul ℝ q, sisoLippmannSchwingerRhs_smul, neg_one_mul]

/-- Subtractivity of `sisoLippmannSchwingerRhs` in essentially bounded potentials. -/
theorem sisoLippmannSchwingerRhs_sub {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ i, Continuous (u_field i))
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : MemLp q₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq₂ : MemLp q₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field (q₁ - q₂) j s =
      sisoLippmannSchwingerRhs Ω g u_field q₁ j s -
        sisoLippmannSchwingerRhs Ω g u_field q₂ j s := by
  rw [sub_eq_add_neg, sisoLippmannSchwingerRhs_add Ω g hu hq₁ hq₂.neg,
    sisoLippmannSchwingerRhs_neg, sub_eq_add_neg]

/-- Finite linear-combination expansion of `sisoLippmannSchwingerRhs` over basis functions
`φ p ∈ L^\infty(\Omega)`. -/
theorem sisoLippmannSchwingerRhs_sum {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ i, Continuous (u_field i))
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ p : Fin P, MemLp (φ p) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (c : Fin P → ℝ) (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u_field (fun x ↦ ∑ p : Fin P, c p * φ p x) j s =
      ∑ p : Fin P, c p * sisoLippmannSchwingerRhs Ω g u_field (φ p) j s := by
  have heq : (fun x ↦ ∑ p : Fin P, c p * φ p x) = ∑ p : Fin P, c p • φ p := by
    ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  have hrec : ∀ S : Finset (Fin P),
      sisoLippmannSchwingerRhs Ω g u_field (∑ p ∈ S, c p • φ p) j s =
        ∑ p ∈ S, c p * sisoLippmannSchwingerRhs Ω g u_field (φ p) j s := by
    intro S
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp]
      have hmemS : MemLp (∑ r ∈ S, c r • φ r) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        Finset.induction_on S (by simp only [Finset.sum_empty]; exact MemLp.zero)
          fun r S' hr ihS ↦ by
            rw [Finset.sum_insert hr]
            exact ((hφ r).const_smul (c r)).add ihS
      rw [sisoLippmannSchwingerRhs_add Ω g hu ((hφ p).const_smul (c p)) hmemS,
        sisoLippmannSchwingerRhs_smul, ih]
  exact hrec Finset.univ

/-- **Exact SISO Lippmann-Schwinger integral equation** at an arbitrary time `s : ℝ`. -/
theorem siso_lippmann_schwinger_exact_time {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (j : Fin K) (s : ℝ) :
    sisoTransfer (neumannLaplacianNeg Ω) g j s -
        sisoTransfer (neumannScatteringOp Ω q) g j s =
      sisoLippmannSchwingerRhs Ω g
        (fun i t ↦ waveSol (neumannScatteringOp Ω q) (g i) t) q j s := by
  rw [sisoTransfer_def, sisoTransfer_def, sisoLippmannSchwingerRhs_def]
  exact lippmann_schwinger_time_domain Ω hq hq_nn g j j s

/-- **Exact SISO Lippmann-Schwinger equation** at the uniform discrete time grid `t = k * τ`. -/
theorem siso_lippmann_schwinger_exact {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (j : Fin K) (k : Fin n) :
    sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
        sisoTransfer (neumannScatteringOp Ω q) g j (((k : ℕ) : ℝ) * τ) =
      sisoLippmannSchwingerRhs Ω g
        (fun i t ↦ waveSol (neumannScatteringOp Ω q) (g i) t) q j (((k : ℕ) : ℝ) * τ) :=
  siso_lippmann_schwinger_exact_time Ω hq hq_nn g j (((k : ℕ) : ℝ) * τ)

/-- Exact SISO Lippmann-Schwinger equation for continuous compactly supported nonnegative
potentials. -/
theorem siso_lippmann_schwinger_exact_of_hasCompactSupport {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_cont : Continuous q) (hq_supp : HasCompactSupport q) (hq_nn : ∀ x, 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (j : Fin K) (k : Fin n) :
    sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
        sisoTransfer (neumannScatteringOp Ω q) g j (((k : ℕ) : ℝ) * τ) =
      sisoLippmannSchwingerRhs Ω g
        (fun i t ↦ waveSol (neumannScatteringOp Ω q) (g i) t) q j (((k : ℕ) : ℝ) * τ) :=
  siso_lippmann_schwinger_exact Ω (memLp_top_of_continuous_hasCompactSupport Ω hq_cont hq_supp)
    (fun x _ ↦ hq_nn x) g τ n j k

/-! #### SISO LSL internal fields, linearized equation, and Born limit -/

/-- Data-generated SISO LSL internal snapshot family for background operator `A₀`, source `g`,
step `τ`, horizon `n`, and monostatic transfer data `f`. -/
def sisoLslSnapshots {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ) : Fin n → H :=
  sisoDataSnapshots (sisoSnapshots A₀ τ n g) (sisoMassMatrix A₀ τ n g)
    (sisoMassFromResponse f τ n)

/-- Definitional unfolding of `sisoLslSnapshots`. -/
theorem sisoLslSnapshots_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ) :
    sisoLslSnapshots A₀ τ n g f =
      sisoDataSnapshots (sisoSnapshots A₀ τ n g) (sisoMassMatrix A₀ τ n g)
        (sisoMassFromResponse f τ n) := rfl

/-- Time-interpolated data-generated SISO LSL internal field trajectory. -/
def sisoLslField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ) (t : ℝ) : H :=
  snapshotTimeInterp τ (sisoLslSnapshots A₀ τ n g f) t

/-- Definitional unfolding of `sisoLslField`. -/
theorem sisoLslField_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ) (t : ℝ) :
    sisoLslField A₀ τ n g f t = snapshotTimeInterp τ (sisoLslSnapshots A₀ τ n g f) t := rfl

/-- Continuity of the time-interpolated SISO LSL internal field. -/
@[fun_prop]
theorem continuous_sisoLslField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ) :
    Continuous (sisoLslField A₀ τ n g f) :=
  continuous_snapshotTimeInterp τ (sisoLslSnapshots A₀ τ n g f)

/-- Evenness in time of the interpolated SISO LSL internal field. -/
@[simp]
theorem sisoLslField_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ) (t : ℝ) :
    sisoLslField A₀ τ n g f (-t) = sisoLslField A₀ τ n g f t :=
  snapshotTimeInterp_neg τ _ t

/-- Exact agreement of `sisoLslField` with `sisoLslSnapshots` at grid times `t = k * τ`
when `0 < τ`. -/
@[simp]
theorem sisoLslField_node {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (g : H) (f : ℝ → ℝ)
    (k : Fin n) :
    sisoLslField A₀ τ n g f (((k : ℕ) : ℝ) * τ) = sisoLslSnapshots A₀ τ n g f k :=
  snapshotTimeInterp_node hτ _ k

/-- Predicate asserting that `q_rec` exactly solves the $K n$ SISO Lippmann-Schwinger-Lanczos
(LSL) linear integral equations with data `F_siso` and data-generated SISO internal fields. -/
def IsSisoLslExactSolution {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (F_siso : Fin K → ℝ → ℝ)
    (q_rec : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (j : Fin K) (k : Fin n),
    sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
        F_siso j (((k : ℕ) : ℝ) * τ) =
      sisoLippmannSchwingerRhs Ω g
        (fun i ↦ snapshotTimeInterp τ
          (sisoDataSnapshots
            (sisoSnapshots (neumannLaplacianNeg Ω) τ n (g i))
            (sisoMassMatrix (neumannLaplacianNeg Ω) τ n (g i))
            (sisoMassFromResponse (F_siso i) τ n)))
        q_rec j (((k : ℕ) : ℝ) * τ)

/-- Definitional unfolding of `IsSisoLslExactSolution`. -/
theorem isSisoLslExactSolution_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (F_siso : Fin K → ℝ → ℝ)
    (q_rec : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSisoLslExactSolution Ω g τ n F_siso q_rec ↔
      ∀ (j : Fin K) (k : Fin n),
        sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
            F_siso j (((k : ℕ) : ℝ) * τ) =
          sisoLippmannSchwingerRhs Ω g
            (fun i ↦ snapshotTimeInterp τ
              (sisoDataSnapshots
                (sisoSnapshots (neumannLaplacianNeg Ω) τ n (g i))
                (sisoMassMatrix (neumannLaplacianNeg Ω) τ n (g i))
                (sisoMassFromResponse (F_siso i) τ n)))
            q_rec j (((k : ℕ) : ℝ) * τ) :=
  Iff.rfl

/-- Simplification characterization of `IsSisoLslExactSolution`. -/
@[simp, grind =]
theorem isSisoLslExactSolution_iff {d K : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {g : Fin K → L2Omega Ω} {τ : ℝ} {n : ℕ} {F_siso : Fin K → ℝ → ℝ}
    {q_rec : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSisoLslExactSolution Ω g τ n F_siso q_rec ↔
      ∀ (j : Fin K) (k : Fin n),
        sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
            F_siso j (((k : ℕ) : ℝ) * τ) =
          sisoLippmannSchwingerRhs Ω g
            (fun i ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g i) (F_siso i))
            q_rec j (((k : ℕ) : ℝ) * τ) :=
  Iff.rfl

/-- **Born approximation reduction**: whenever the data mass matrix `M` equals the background
mass matrix `M₀` (which is positive definite), the data-generated SISO snapshots reduce to the
background snapshots `sisoSnapshots A₀ τ n g`. -/
theorem sisoLslSnapshots_eq_born {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A₀ : H →ₗ.[ℝ] H) (τ : ℝ) (n : ℕ) (g : H) (f : ℝ → ℝ)
    (hM_eq : sisoMassFromResponse f τ n = sisoMassMatrix A₀ τ n g)
    (hM₀ : (sisoMassMatrix A₀ τ n g).PosDef) :
    sisoLslSnapshots A₀ τ n g f = sisoSnapshots A₀ τ n g := by
  rw [sisoLslSnapshots_def, hM_eq, sisoDataSnapshots_self hM₀]

/-- When the measured SISO data matches the background transfer response (`M = M₀`) and the
background mass matrices are positive definite, `IsSisoLslExactSolution` reduces to the
background-interpolated Born equation with zero data residual, and `q_rec = 0` is an exact
solution. -/
theorem isSisoLslExactSolution_background_iff {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ)
    (hM₀ : ∀ i : Fin K, (sisoMassMatrix (neumannLaplacianNeg Ω) τ n (g i)).PosDef)
    (q_rec : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSisoLslExactSolution Ω g τ n (sisoTransfer (neumannLaplacianNeg Ω) g) q_rec ↔
      ∀ (j : Fin K) (k : Fin n),
        sisoLippmannSchwingerRhs Ω g
          (fun i ↦ snapshotTimeInterp τ (sisoSnapshots (neumannLaplacianNeg Ω) τ n (g i)))
          q_rec j (((k : ℕ) : ℝ) * τ) = 0 := by
  rw [isSisoLslExactSolution_def]
  refine forall₂_congr fun j k ↦ ?_
  have hborn : ∀ i,
      sisoDataSnapshots (sisoSnapshots (neumannLaplacianNeg Ω) τ n (g i))
          (sisoMassMatrix (neumannLaplacianNeg Ω) τ n (g i))
          (sisoMassFromResponse (sisoTransfer (neumannLaplacianNeg Ω) g i) τ n) =
        sisoSnapshots (neumannLaplacianNeg Ω) τ n (g i) := fun i ↦ by
    rw [← sisoMassMatrix_eq_sisoMassFromResponse (isSelfAdjoint_neumannLaplacianNeg Ω) g i τ n]
    exact sisoDataSnapshots_self (hM₀ i)
  simp_rw [hborn, sub_self]
  exact eq_comm

/-- Zero potential `q = 0` is an exact solution of the SISO LSL system for background data. -/
theorem isSisoLslExactSolution_zero_of_background {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) :
    IsSisoLslExactSolution Ω g τ n (sisoTransfer (neumannLaplacianNeg Ω) g) 0 := fun j k ↦ by
  simp [sisoLippmannSchwingerRhs_zero]

/-! #### Residual perturbation identity and Lippmann-Schwinger data-defect bounds -/

/-- Exact bilinear difference identity for replacing internal field `u₁` with `u₂` in
`sisoLippmannSchwingerRhs`. -/
theorem sisoLippmannSchwingerRhs_sub_field {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) {u₁ u₂ : Fin K → ℝ → L2Omega Ω}
    (hu₁ : ∀ i, Continuous (u₁ i)) (hu₂ : ∀ i, Continuous (u₂ i))
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin K) (s : ℝ) :
    sisoLippmannSchwingerRhs Ω g u₁ q j s - sisoLippmannSchwingerRhs Ω g u₂ q j s =
      ∫ t in (0 : ℝ)..s,
        ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
          potentialMulOp Ω q (u₁ j t - u₂ j t)⟫_ℝ := by
  rw [sisoLippmannSchwingerRhs_eq_intervalIntegral_inner hq,
    sisoLippmannSchwingerRhs_eq_intervalIntegral_inner hq,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_lippmannSchwinger_integrand g hu₁ q j s)
      (intervalIntegrable_lippmannSchwinger_integrand g hu₂ q j s)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← inner_sub_right, ← map_sub]

/-- Integral $L^1$-in-time defect bound when replacing `u₁` by `u₂` in
`sisoLippmannSchwingerRhs`. -/
theorem norm_sisoLippmannSchwingerRhs_sub_field_le_integral {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω)
    {u₁ u₂ : Fin K → ℝ → L2Omega Ω} (hu₁ : ∀ i, Continuous (u₁ i))
    (hu₂ : ∀ i, Continuous (u₂ i)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin K) {s : ℝ} (hs : 0 ≤ s) :
    |sisoLippmannSchwingerRhs Ω g u₁ q j s - sisoLippmannSchwingerRhs Ω g u₂ q j s| ≤
      s * ‖g j‖ * ‖potentialMulOp Ω q‖ * ∫ t in (0 : ℝ)..s, ‖u₁ j t - u₂ j t‖ := by
  rw [sisoLippmannSchwingerRhs_sub_field Ω g hu₁ hu₂ hq j s, ← Real.norm_eq_abs]
  have hint : IntervalIntegrable (fun t ↦ s * ‖g j‖ * ‖potentialMulOp Ω q‖ * ‖u₁ j t - u₂ j t‖)
      volume 0 s :=
    (((hu₁ j).sub (hu₂ j)).norm.const_mul (s * ‖g j‖ * ‖potentialMulOp Ω q‖)).intervalIntegrable 0 s
  refine (intervalIntegral.norm_integral_le_of_norm_le hs
      (Filter.Eventually.of_forall fun t ht ↦ ?_) hint).trans_eq ?_
  · have hst_nn : 0 ≤ s - t := sub_nonneg.mpr ht.2
    have hst_le : |s - t| ≤ s := by rw [abs_of_nonneg hst_nn]; linarith [ht.1]
    have hw : ‖waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t)‖ ≤ s * ‖g j‖ :=
      (norm_waveAntiDeriv_le _ _ _).trans (mul_le_mul_of_nonneg_right hst_le (norm_nonneg _))
    have hq_norm : ‖potentialMulOp Ω q (u₁ j t - u₂ j t)‖ ≤
        ‖potentialMulOp Ω q‖ * ‖u₁ j t - u₂ j t‖ := (potentialMulOp Ω q).le_opNorm _
    calc ‖⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
            potentialMulOp Ω q (u₁ j t - u₂ j t)⟫_ℝ‖
        ≤ ‖waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t)‖ *
            ‖potentialMulOp Ω q (u₁ j t - u₂ j t)‖ := norm_inner_le_norm _ _
      _ ≤ (s * ‖g j‖) * (‖potentialMulOp Ω q‖ * ‖u₁ j t - u₂ j t‖) :=
          mul_le_mul hw hq_norm (norm_nonneg _) (mul_nonneg hs (norm_nonneg _))
      _ = s * ‖g j‖ * ‖potentialMulOp Ω q‖ * ‖u₁ j t - u₂ j t‖ := by ring
  · rw [intervalIntegral.integral_const_mul]

/-- Sharp quadratic-in-time uniform defect bound when replacing `u₁` by `u₂` in
`sisoLippmannSchwingerRhs`. -/
theorem norm_sisoLippmannSchwingerRhs_sub_field_le {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω)
    {u₁ u₂ : Fin K → ℝ → L2Omega Ω} (hu₁ : ∀ i, Continuous (u₁ i))
    (hu₂ : ∀ i, Continuous (u₂ i)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (j : Fin K) {s : ℝ} (hs : 0 ≤ s) {δ : ℝ}
    (hδ : ∀ t ∈ Set.Icc 0 s, ‖u₁ j t - u₂ j t‖ ≤ δ) :
    |sisoLippmannSchwingerRhs Ω g u₁ q j s - sisoLippmannSchwingerRhs Ω g u₂ q j s| ≤
      (1 / 2 : ℝ) * s ^ 2 * ‖g j‖ * ‖potentialMulOp Ω q‖ * δ := by
  rw [sisoLippmannSchwingerRhs_sub_field Ω g hu₁ hu₂ hq j s, ← Real.norm_eq_abs]
  have hint : IntervalIntegrable
      (fun t ↦ (s - t) * (‖g j‖ * ‖potentialMulOp Ω q‖ * δ)) volume 0 s :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 s
  have hle := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t ↦ ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
      potentialMulOp Ω q (u₁ j t - u₂ j t)⟫_ℝ) hs
    (Filter.Eventually.of_forall fun t ht ↦ ?_) hint
  · have hlin : ∫ t in (0 : ℝ)..s, (s - t) = (1 / 2 : ℝ) * s ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc 0 s,
          HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * (s - r) ^ 2) (s - t) t := fun t _ ↦ by
        have hs' : HasDerivAt (fun r : ℝ ↦ s - r) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add s
        have hp := ((hs'.pow 2).const_mul (-(1 / 2 : ℝ)))
        refine hp.congr_deriv ?_
        simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 s)]
      ring
    rw [intervalIntegral.integral_mul_const, hlin] at hle
    exact hle.trans_eq (by ring)
  · have hst_nn : 0 ≤ s - t := sub_nonneg.mpr ht.2
    have hw : ‖waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t)‖ ≤ (s - t) * ‖g j‖ :=
      (norm_waveAntiDeriv_le _ _ _).trans_eq (by rw [abs_of_nonneg hst_nn])
    have hu_t : ‖u₁ j t - u₂ j t‖ ≤ δ := hδ t ⟨ht.1.le, ht.2⟩
    have hq_norm : ‖potentialMulOp Ω q (u₁ j t - u₂ j t)‖ ≤ ‖potentialMulOp Ω q‖ * δ :=
      ((potentialMulOp Ω q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hu_t (norm_nonneg _))
    calc ‖⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
            potentialMulOp Ω q (u₁ j t - u₂ j t)⟫_ℝ‖
        ≤ ‖waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t)‖ *
            ‖potentialMulOp Ω q (u₁ j t - u₂ j t)‖ := norm_inner_le_norm _ _
      _ ≤ ((s - t) * ‖g j‖) * (‖potentialMulOp Ω q‖ * δ) :=
          mul_le_mul hw hq_norm (norm_nonneg _) (mul_nonneg hst_nn (norm_nonneg _))
      _ = (s - t) * (‖g j‖ * ‖potentialMulOp Ω q‖ * δ) := by ring

/-- **Lippmann-Schwinger data-defect bound** when replacing the exact wave trajectory
`waveSol (neumannScatteringOp Ω q) (g j)` by the interpolated ROM trajectory
`snapshotTimeInterp τ (u_rom j)`. -/
theorem siso_lippmann_schwinger_defect_bound {d K n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (τ : ℝ) (u_rom : Fin K → Fin n → L2Omega Ω)
    (j : Fin K) {s : ℝ} (hs : 0 ≤ s) {δ : ℝ}
    (hδ : ∀ t ∈ Set.Icc 0 s,
      ‖waveSol (neumannScatteringOp Ω q) (g j) t - snapshotTimeInterp τ (u_rom j) t‖ ≤ δ) :
    |(sisoTransfer (neumannLaplacianNeg Ω) g j s -
          sisoTransfer (neumannScatteringOp Ω q) g j s) -
        sisoLippmannSchwingerRhs Ω g (fun i ↦ snapshotTimeInterp τ (u_rom i)) q j s| ≤
      (1 / 2 : ℝ) * s ^ 2 * ‖g j‖ * ‖potentialMulOp Ω q‖ * δ := by
  rw [siso_lippmann_schwinger_exact_time Ω hq hq_nn g j s]
  exact norm_sisoLippmannSchwingerRhs_sub_field_le Ω g
    (fun i ↦ continuous_waveSol _ _) (fun i ↦ continuous_snapshotTimeInterp τ _) hq j hs hδ

/-- **Exact residual perturbation identity** for an exact solution `q_rec` of the SISO LSL
equation with true monostatic data `F_siso = sisoTransfer (neumannScatteringOp Ω q) g`: the
linearized operator applied to the potential error `q_rec - q` equals the internal-field mismatch
integral. -/
theorem isSisoLslExactSolution_residual_identity {d K n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q q_rec : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (hq_rec : MemLp q_rec ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Fin K → L2Omega Ω) (τ : ℝ)
    (hsol : IsSisoLslExactSolution Ω g τ n (sisoTransfer (neumannScatteringOp Ω q) g) q_rec)
    (j : Fin K) (k : Fin n) :
    let u_true := fun i t ↦ waveSol (neumannScatteringOp Ω q) (g i) t
    let u_rom := fun i ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g i)
      (sisoTransfer (neumannScatteringOp Ω q) g i)
    sisoLippmannSchwingerRhs Ω g u_rom (q_rec - q) j (((k : ℕ) : ℝ) * τ) =
      sisoLippmannSchwingerRhs Ω g u_true q j (((k : ℕ) : ℝ) * τ) -
        sisoLippmannSchwingerRhs Ω g u_rom q j (((k : ℕ) : ℝ) * τ) := by
  dsimp only
  have hu_rom : ∀ i, Continuous (sisoLslField (neumannLaplacianNeg Ω) τ n (g i)
      (sisoTransfer (neumannScatteringOp Ω q) g i)) :=
    fun i ↦ continuous_sisoLslField _ _ _ _ _
  rw [sisoLippmannSchwingerRhs_sub Ω g hu_rom hq_rec hq j (((k : ℕ) : ℝ) * τ)]
  have h1 := ((isSisoLslExactSolution_iff.mp hsol) j k).symm
  have h2 := siso_lippmann_schwinger_exact Ω hq hq_nn g τ n j k
  rw [h1, h2]

/-- Quantitative residual-defect bound for the SISO LSL reconstruction `q_rec - q` in terms of
the uniform internal-field approximation error `δ`. -/
theorem norm_isSisoLslExactSolution_residual_le {d K n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q q_rec : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (hq_rec : MemLp q_rec ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Fin K → L2Omega Ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (hsol : IsSisoLslExactSolution Ω g τ n (sisoTransfer (neumannScatteringOp Ω q) g) q_rec)
    (j : Fin K) (k : Fin n) {δ : ℝ}
    (hδ : ∀ t ∈ Set.Icc 0 (((k : ℕ) : ℝ) * τ),
      ‖waveSol (neumannScatteringOp Ω q) (g j) t -
        sisoLslField (neumannLaplacianNeg Ω) τ n (g j)
          (sisoTransfer (neumannScatteringOp Ω q) g j) t‖ ≤ δ) :
    let u_rom := fun i ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g i)
      (sisoTransfer (neumannScatteringOp Ω q) g i)
    |sisoLippmannSchwingerRhs Ω g u_rom (q_rec - q) j (((k : ℕ) : ℝ) * τ)| ≤
      (1 / 2 : ℝ) * (((k : ℕ) : ℝ) * τ) ^ 2 * ‖g j‖ * ‖potentialMulOp Ω q‖ * δ := by
  dsimp only
  rw [isSisoLslExactSolution_residual_identity Ω hq hq_nn hq_rec g τ hsol j k]
  exact norm_sisoLippmannSchwingerRhs_sub_field_le Ω g
    (fun i ↦ continuous_waveSol _ _) (fun i ↦ continuous_sisoLslField _ _ _ _ _) hq j
    (mul_nonneg (Nat.cast_nonneg _) hτ) hδ

/-! #### Finite-dimensional Galerkin discretization and unique Tikhonov reconstruction -/

/-- Finite-dimensional `((K * n) × P)` Galerkin discretization matrix of the SISO
Lippmann-Schwinger integral operator for basis functions `φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ`
and internal field trajectories `u_field`. -/
def sisoGalerkinMatrix {d K n P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω) (τ : ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin K × Fin n) (Fin P) ℝ :=
  Matrix.of fun (jk : Fin K × Fin n) p ↦
    sisoLippmannSchwingerRhs Ω g u_field (φ p) jk.1 (((jk.2 : ℕ) : ℝ) * τ)

/-- Definitional unfolding of `sisoGalerkinMatrix`. -/
theorem sisoGalerkinMatrix_def {d K n P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω) (τ : ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) :
    sisoGalerkinMatrix Ω g u_field τ φ = Matrix.of fun (jk : Fin K × Fin n) p ↦
      sisoLippmannSchwingerRhs Ω g u_field (φ p) jk.1 (((jk.2 : ℕ) : ℝ) * τ) := rfl

/-- Entrywise evaluation of `sisoGalerkinMatrix`. -/
@[simp, grind =]
theorem sisoGalerkinMatrix_apply {d K n P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_field : Fin K → ℝ → L2Omega Ω) (τ : ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (jk : Fin K × Fin n) (p : Fin P) :
    sisoGalerkinMatrix Ω g u_field τ φ jk p =
      sisoLippmannSchwingerRhs Ω g u_field (φ p) jk.1 (((jk.2 : ℕ) : ℝ) * τ) := rfl

/-- Action of `sisoGalerkinMatrix` on a coefficient vector `x : Fin P → ℝ` reproduces
`sisoLippmannSchwingerRhs` evaluated on the synthesized potential `∑ p, x p * φ p`. -/
theorem sisoGalerkinMatrix_mulVec {d K n P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ i, Continuous (u_field i))
    (τ : ℝ) {φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ p : Fin P, MemLp (φ p) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x : Fin P → ℝ) (j : Fin K) (k : Fin n) :
    (sisoGalerkinMatrix Ω g u_field τ φ *ᵥ x) (j, k) =
      sisoLippmannSchwingerRhs Ω g u_field (fun z ↦ ∑ p : Fin P, x p * φ p z)
        j (((k : ℕ) : ℝ) * τ) := by
  rw [Matrix.mulVec, dotProduct, sisoLippmannSchwingerRhs_sum Ω g hu φ hφ x j]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sisoGalerkinMatrix_apply, mul_comm]

/-- Euclidean linear action of `sisoGalerkinMatrix` on `x : EuclideanSpace ℝ (Fin P)`. -/
theorem sisoGalerkinMatrix_toEuclideanLin_apply {d K n P : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω)
    {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ i, Continuous (u_field i)) (τ : ℝ)
    {φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ p : Fin P, MemLp (φ p) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x : EuclideanSpace ℝ (Fin P)) (j : Fin K) (k : Fin n) :
    (sisoGalerkinMatrix Ω g u_field τ φ).toEuclideanLin x (j, k) =
      sisoLippmannSchwingerRhs Ω g u_field (fun z ↦ ∑ p : Fin P, x p * φ p z)
        j (((k : ℕ) : ℝ) * τ) := by
  change (sisoGalerkinMatrix Ω g u_field τ φ *ᵥ x.ofLp) (j, k) = _
  exact sisoGalerkinMatrix_mulVec Ω g hu τ hφ x.ofLp j k

/-- Euclidean data mismatch vector `b_{j,k} = F^{jj}_0(k\tau) - F^{jj}(k\tau)` for the
$K n$ SISO Lippmann-Schwinger equations. -/
def sisoDataMismatchVector {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (F_siso : Fin K → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin K × Fin n) :=
  WithLp.toLp 2 fun jk ↦
    sisoTransfer (neumannLaplacianNeg Ω) g jk.1 (((jk.2 : ℕ) : ℝ) * τ) -
      F_siso jk.1 (((jk.2 : ℕ) : ℝ) * τ)

/-- Definitional unfolding of `sisoDataMismatchVector`. -/
theorem sisoDataMismatchVector_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (F_siso : Fin K → ℝ → ℝ) :
    sisoDataMismatchVector Ω g τ n F_siso = WithLp.toLp 2 fun jk ↦
      sisoTransfer (neumannLaplacianNeg Ω) g jk.1 (((jk.2 : ℕ) : ℝ) * τ) -
        F_siso jk.1 (((jk.2 : ℕ) : ℝ) * τ) := rfl

/-- Coordinate evaluation of `sisoDataMismatchVector`. -/
@[simp, grind =]
theorem sisoDataMismatchVector_apply {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (F_siso : Fin K → ℝ → ℝ) (jk : Fin K × Fin n) :
    sisoDataMismatchVector Ω g τ n F_siso jk =
      sisoTransfer (neumannLaplacianNeg Ω) g jk.1 (((jk.2 : ℕ) : ℝ) * τ) -
        F_siso jk.1 (((jk.2 : ℕ) : ℝ) * τ) := rfl

/-- Exact equivalence between solving the Galerkin Euclidean system `A x = b` and solving
`IsSisoLslExactSolution` for the finite-basis potential `∑ p, x p * φ p`. -/
theorem sisoGalerkin_exact_iff_isSisoLslExactSolution {d K n P : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω) (τ : ℝ)
    (F_siso : Fin K → ℝ → ℝ) {φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ p : Fin P, MemLp (φ p) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (x : EuclideanSpace ℝ (Fin P)) :
    (sisoGalerkinMatrix Ω g
        (fun i ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g i) (F_siso i)) τ
        φ).toEuclideanLin x = sisoDataMismatchVector Ω g τ n F_siso ↔
      IsSisoLslExactSolution Ω g τ n F_siso (fun z ↦ ∑ p : Fin P, x p * φ p z) := by
  have hu : ∀ i, Continuous (sisoLslField (neumannLaplacianNeg Ω) τ n (g i) (F_siso i)) :=
    fun i ↦ continuous_sisoLslField _ _ _ _ _
  constructor
  · intro h j k
    have hjk := congrArg (fun v : EuclideanSpace ℝ (Fin K × Fin n) ↦ v (j, k)) h
    rw [sisoGalerkinMatrix_toEuclideanLin_apply Ω g hu τ hφ x j k,
      sisoDataMismatchVector_apply] at hjk
    exact hjk.symm
  · intro h
    apply WithLp.ofLp_injective 2
    ext ⟨j, k⟩
    change (sisoGalerkinMatrix Ω g
        (fun i ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g i) (F_siso i))
        τ φ).toEuclideanLin x (j, k) = sisoDataMismatchVector Ω g τ n F_siso (j, k)
    rw [sisoGalerkinMatrix_toEuclideanLin_apply Ω g hu τ hφ x j k,
      sisoDataMismatchVector_apply]
    exact (h j k).symm

/-- Tikhonov-regularized coefficient vector `x_lam = A.tikhonovMatrix lam * b` for a Galerkin
matrix `A` and data vector `b`. -/
def sisoTikhonovCoeffs {K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) (lam : ℝ) : EuclideanSpace ℝ (Fin P) :=
  (A.tikhonovMatrix lam).toEuclideanLin b

/-- Definitional unfolding of `sisoTikhonovCoeffs`. -/
theorem sisoTikhonovCoeffs_def {K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) (lam : ℝ) :
    sisoTikhonovCoeffs A b lam = (A.tikhonovMatrix lam).toEuclideanLin b := rfl

/-- Tikhonov-regularized reconstructed scattering potential `∑ p, x_lam p * φ p`. -/
def sisoTikhonovPotential {d K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) (lam : ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ p : Fin P, sisoTikhonovCoeffs A b lam p * φ p z

/-- Definitional unfolding of `sisoTikhonovPotential`. -/
theorem sisoTikhonovPotential_def {d K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) (lam : ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    sisoTikhonovPotential A b lam φ z =
      ∑ p : Fin P, sisoTikhonovCoeffs A b lam p * φ p z := rfl

/-- Global Tikhonov optimality of `sisoTikhonovCoeffs A b lam` for `0 < lam`. -/
theorem sisoTikhonovCoeffs_isLeast {K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (A.tikhonovObjective b lam))
      (A.tikhonovObjective b lam (sisoTikhonovCoeffs A b lam)) :=
  Matrix.isLeast_tikhonovObjective A b hlam

/-- Characterization of minimizers of the SISO Galerkin Tikhonov objective for `0 < lam`:
equality of objectives holds if and only if `x = sisoTikhonovCoeffs A b lam`. -/
theorem sisoTikhonovCoeffs_unique {K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin P)) :
    A.tikhonovObjective b lam x =
        A.tikhonovObjective b lam (sisoTikhonovCoeffs A b lam) ↔
      x = sisoTikhonovCoeffs A b lam :=
  Matrix.tikhonovObjective_eq_iff A b hlam x

/-- **Existence and uniqueness** of the Tikhonov regularized Galerkin SISO LSL coefficient
minimizer for every `0 < lam`. -/
theorem existsUnique_sisoTikhonov_minimizer {K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    ∃! x : EuclideanSpace ℝ (Fin P),
      ∀ y : EuclideanSpace ℝ (Fin P),
        A.tikhonovObjective b lam x ≤ A.tikhonovObjective b lam y := by
  refine ⟨sisoTikhonovCoeffs A b lam, fun y ↦ (sisoTikhonovCoeffs_isLeast A b hlam).2 ⟨y, rfl⟩,
    fun x hx ↦ ?_⟩
  have hle₁ := hx (sisoTikhonovCoeffs A b lam)
  have hle₂ := (sisoTikhonovCoeffs_isLeast A b hlam).2 ⟨x, rfl⟩
  exact (sisoTikhonovCoeffs_unique A b hlam x).mp (le_antisymm hle₁ hle₂)

/-- Explicit expansion of the Tikhonov objective as the `K * n` double sum of squared SISO
Lippmann-Schwinger equation residuals plus `lam * ∑ p, x p ^ 2`. -/
theorem sisoTikhonovObjective_eq_double_sum {d K n P : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω)
    {u_field : Fin K → ℝ → L2Omega Ω} (hu : ∀ i, Continuous (u_field i)) (τ : ℝ)
    (F_siso : Fin K → ℝ → ℝ) {φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ p : Fin P, MemLp (φ p) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin P)) :
    (sisoGalerkinMatrix Ω g u_field τ φ).tikhonovObjective
        (sisoDataMismatchVector Ω g τ n F_siso) lam x =
      (∑ j : Fin K, ∑ k : Fin n,
        (sisoLippmannSchwingerRhs Ω g u_field (fun z ↦ ∑ p : Fin P, x p * φ p z)
            j (((k : ℕ) : ℝ) * τ) -
          (sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
            F_siso j (((k : ℕ) : ℝ) * τ))) ^ 2) +
        lam * ∑ p : Fin P, x p ^ 2 := by
  rw [Matrix.tikhonovObjective_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖(sisoGalerkinMatrix Ω g u_field τ φ).toEuclideanLin x (j, k) -
        sisoDataMismatchVector Ω g τ n F_siso (j, k)‖ ^ 2 = _
    rw [sisoGalerkinMatrix_toEuclideanLin_apply Ω g hu τ hφ x j k,
      sisoDataMismatchVector_apply, Real.norm_eq_abs, sq_abs]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]

/-- Quantitative stability bound on the Tikhonov Galerkin coefficient vector in terms of the
data mismatch norm and regularization parameter `lam > 0`. -/
theorem norm_sisoTikhonovCoeffs_le {K n P : ℕ} (A : Matrix (Fin K × Fin n) (Fin P) ℝ)
    (b : EuclideanSpace ℝ (Fin K × Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    ‖sisoTikhonovCoeffs A b lam‖ ≤ (1 / (2 * Real.sqrt lam)) * ‖b‖ := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖sisoTikhonovCoeffs A b lam‖
      ≤ ‖A.tikhonovMatrix lam‖ * ‖b‖ := (A.tikhonovMatrix lam).l2_opNorm_mulVec b
    _ ≤ (1 / (2 * Real.sqrt lam)) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_tikhonovMatrix_le A hlam) (norm_nonneg b)

/-- Concrete `Fin 2` Cholesky and `sisoDataSnapshots` sanity check: for `M₀ = 1` and
`M = diag(1, 4)` on `EuclideanSpace ℝ (Fin 2)`, `choleskyUpper M = diag(1, 2)` and
`sisoDataSnapshots` scales the standard basis while reproducing `M`. -/
theorem choleskyUpper_and_sisoDataSnapshots_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    choleskyUpper M = Matrix.diagonal ![1, 2] ∧
      ReducedOrder.quasimatrixInner (sisoDataSnapshots e 1 M) (sisoDataSnapshots e 1 M) = M := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have hU_tri : U.IsUpperTriangular := Matrix.blockTriangular_diagonal _
  have hU_pos : ∀ i : Fin 2, 0 < U i i := fun i ↦ by fin_cases i <;> norm_num [U]
  have hgramU : Uᵀ * U = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hchol : choleskyUpper M = U :=
    (eq_choleskyUpper_of_isUpperTriangular_pos_diag hU_tri hU_pos hgramU).symm
  have hgram_e : ReducedOrder.quasimatrixInner e e = 1 :=
    ReducedOrder.orthonormal_quasimatrixInner_self (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have hM_psd : M.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num
  exact ⟨hchol, quasimatrixInner_sisoDataSnapshots hgram_e Matrix.PosDef.one hM_psd⟩

end SisoLippmannSchwinger

end Papers.arxiv_2407_00822
