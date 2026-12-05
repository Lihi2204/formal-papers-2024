module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo,
   "Finite Horizon Optimization: Framework and Applications", arXiv:2412.21068,
   https://arxiv.org/abs/2412.21068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21068.Formulation
public import Papers.arxiv_2412_21068.ChebyshevOpt
public import Papers.arxiv_2412_21068.SpectralBlocks
public import Papers.arxiv_2412_21068.ConstantLowerBound

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Finite Horizon Chebyshev, Minimax, and SDP Convergence Rates for Primal–Dual LP

This module formalizes Section 3, Section 4.2 (`theorem1`), and the Section 5.1 toy LP
convergence witness of Yushun Zhang, Dmitry Rybin, and Zhi-Quan Luo,
"Finite Horizon Optimization: Framework and Applications" (`arXiv:2412.21068`):

1. **Repaired Finite-Horizon Chebyshev and Minimax Rates (`theorem1`)**:
   Chebyshev stepsize schedule `chebStepsize`, exact Chebyshev and repaired `(950)` convergence
   bounds (`theorem1_chebyshev`), existence of a minimax optimal real stepsize schedule and
   bounds for any minimax optimal schedule (`theorem1_minimax_stepsize`), and continuous 4x4 LMI
   SDP polynomial optimality bound (`theorem1_sdp_polynomial`).
2. **Section 5.1 Toy LP Convergence Witness**:
   Joint instantiation of all hypotheses and rate bounds on `toyA = !![1]`, `toyB = ![200]`,
   `toyC = ![1]`, `toyBeta = 4` (`κ = 7 + 4 √3`), comparing constant stepsizes against the
   Chebyshev schedule and the exact two-step annihilating schedule.

## Main declarations

- `Papers.«arxiv-2412.21068».chebStepsize`,
  `Papers.«arxiv-2412.21068».deltaProd_chebStepsize_eq`,
  `Papers.«arxiv-2412.21068».sSup_abs_deltaProd_chebStepsize`,
  `Papers.«arxiv-2412.21068».theorem1_of_sSup_deltaProd_le`,
  `Papers.«arxiv-2412.21068».theorem1_chebyshev`,
  `Papers.«arxiv-2412.21068».theorem1_chebyshev_of_singularValues`,
  `Papers.«arxiv-2412.21068».worstNonProjContraction`,
  `Papers.«arxiv-2412.21068».worstNonProjContraction_bounds`,
  `Papers.«arxiv-2412.21068».exists_min_worstNonProjContraction`,
  `Papers.«arxiv-2412.21068».theorem1_minimax_stepsize`,
  `Papers.«arxiv-2412.21068».theorem1_minimax_poly_stepsize`,
  `Papers.«arxiv-2412.21068».stepsizeCoeffs`,
  `Papers.«arxiv-2412.21068».orderedMatProd_sub_smul_eq_polyBlockMatrix_coeffs`,
  `Papers.«arxiv-2412.21068».sdpInfVal`,
  `Papers.«arxiv-2412.21068».theorem1_sdp_polynomial`,
  `Papers.«arxiv-2412.21068».theorem1`.
- `Papers.«arxiv-2412.21068».toySVD`,
  `Papers.«arxiv-2412.21068».toy_isFullSVD`,
  `Papers.«arxiv-2412.21068».toy_spectral_values`,
  `Papers.«arxiv-2412.21068».toy_rate_comparisons`,
  `Papers.«arxiv-2412.21068».toy_lp_convergence_witness`.

## Source correspondence

- `main.tex`:
  - Section 3 & 4.2 (`\label{theorem1}`, `\label{eq_finite_horizon_rate}`,
    `\label{eq_finite_horizon_rate_kappa}`, `\label{eq_sdp_inf_constraint}`):
    `chebStepsize`, `theorem1_chebyshev`, `worstNonProjContraction`, `theorem1_minimax_stepsize`,
    `theorem1_sdp_polynomial`, `theorem1`.
  - Section 5.1 (`\label{eq_toy_lp}`): `toySVD`, `toy_lp_convergence_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2412_21068

open scoped Matrix Matrix.Norms.L2Operator
open Filter Polynomial Real Set Topology

/-! ### 1. Finite-Horizon Chebyshev and Minimax Convergence Rates (`theorem1`) -/

section FiniteHorizonRates

/-- Finite-horizon Chebyshev stepsize schedule `η_t = Polynomial.chebyshevWeight T (λ₋(L))
(λ₊(L)) t`. -/
noncomputable def chebStepsize (T : ℕ) (β L : ℝ) (t : Fin T) : ℝ :=
  Polynomial.chebyshevWeight T (eigMinus β L) (eigPlus β L) t.1

/-- Definitional expansion of `chebStepsize`. -/
theorem chebStepsize_def (T : ℕ) (β L : ℝ) (t : Fin T) :
    chebStepsize T β L t = Polynomial.chebyshevWeight T (eigMinus β L) (eigPlus β L) t.1 := rfl

/-- Exact polynomial identity for `deltaProd (chebStepsize T β L)` when `1 ≤ T`, `0 < L`, and
`2 / L < β`. -/
theorem deltaProd_chebStepsize_eq {T : ℕ} (hT : 1 ≤ T) {β L : ℝ} (hL : 0 < L)
    (hβ : 2 / L < β) (lam : ℝ) :
    deltaProd (chebStepsize T β L) lam =
      (Polynomial.chebyshevResidualPoly T (eigMinus β L) (eigPlus β L)).eval lam := by
  rw [deltaProd_eq_eval_stepsizeProdPoly]
  have ha : 0 < eigMinus β L := eigMinus_pos hL hβ
  have hab : eigMinus β L < eigPlus β L := eigMinus_lt_eigPlus hL hβ
  change (stepsizeProdPoly T (fun t : Fin T ↦
    Polynomial.chebyshevWeight T (eigMinus β L) (eigPlus β L) t.1)).eval lam = _
  rw [← chebyshevResidualPoly_eq_stepsizeProdPoly hT ha hab]

/-- Exact supremum of `|deltaProd (chebStepsize T β L)|` on `[λ₋(β, L), λ₊(β, L)]`. -/
theorem sSup_abs_deltaProd_chebStepsize {T : ℕ} (hT : 1 ≤ T) {β L : ℝ} (hL : 0 < L)
    (hβ : 2 / L < β) :
    sSup ((fun lam ↦ |deltaProd (chebStepsize T β L) lam|) ''
        Set.Icc (eigMinus β L) (eigPlus β L)) =
      ((Polynomial.Chebyshev.T ℝ T).eval
        ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹ := by
  have ha : 0 < eigMinus β L := eigMinus_pos hL hβ
  have hab : eigMinus β L < eigPlus β L := eigMinus_lt_eigPlus hL hβ
  have hfun : (fun lam ↦ |deltaProd (chebStepsize T β L) lam|) =
      fun lam ↦ |(Polynomial.chebyshevResidualPoly T (eigMinus β L) (eigPlus β L)).eval lam| :=
    funext fun lam ↦ by rw [deltaProd_chebStepsize_eq hT hL hβ lam]
  rw [hfun, sSup_abs_eval_chebyshevResidualPoly_eq hT ha hab]
  have hratio : (eigPlus β L + eigMinus β L) / (eigPlus β L - eigMinus β L) =
      (eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1) := by
    field_simp [ha.ne']
  rw [hratio]

/-- Finite-horizon Chebyshev and exponential convergence bound predicate for a stepsize schedule
`η : Fin T → ℝ` on an equality-constrained LP instance `(c, A, b)` with penalty `β` and spectral
bounds `[μ, L]`. -/
def FinHorizonChebBound {T m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β μ L : ℝ) (η : Fin T → ℝ) (z_init : (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  let κ_max := eigPlus β L / eigMinus β L
  let ηNat : ℕ → ℝ := fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0
  let zT := primalDualIterNoProj c A b β ηNat z_init T
  euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
    Real.sqrt (2 + 4 * gammaConst β μ) *
      ((Polynomial.Chebyshev.T ℝ T).eval ((κ_max + 1) / (κ_max - 1)))⁻¹ *
      euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ∧
  euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
    2 * Real.sqrt (2 + 4 * gammaConst β μ) *
      (1 - 2 / (Real.sqrt κ_max + 1)) ^ T *
      euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)

/-- Definitional expansion of `FinHorizonChebBound`. -/
theorem finHorizonChebBound_def {T m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β μ L : ℝ) (η : Fin T → ℝ) (z_init : (Fin n → ℝ) × (Fin m → ℝ)) :
    FinHorizonChebBound c A b β μ L η z_init =
      (let κ_max := eigPlus β L / eigMinus β L
       let ηNat : ℕ → ℝ := fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0
       let zT := primalDualIterNoProj c A b β ηNat z_init T
       euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
         Real.sqrt (2 + 4 * gammaConst β μ) *
           ((Polynomial.Chebyshev.T ℝ T).eval ((κ_max + 1) / (κ_max - 1)))⁻¹ *
           euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) ∧
       euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
         2 * Real.sqrt (2 + 4 * gammaConst β μ) *
           (1 - 2 / (Real.sqrt κ_max + 1)) ^ T *
           euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)) := rfl

private lemma finHorizonChebBound_of_dist1 {T m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ : 2 / μ < β) (η : Fin T → ℝ) (z_init : (Fin n → ℝ) × (Fin m → ℝ))
    (hdist1 : let κ_max := eigPlus β L / eigMinus β L
      let ηNat : ℕ → ℝ := fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0
      let zT := primalDualIterNoProj c A b β ηNat z_init T
      euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
        Real.sqrt (2 + 4 * gammaConst β μ) *
          ((Polynomial.Chebyshev.T ℝ T).eval ((κ_max + 1) / (κ_max - 1)))⁻¹ *
          euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)) :
    FinHorizonChebBound c A b β μ L η z_init := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  have hκ : 1 < eigPlus β L / eigMinus β L :=
    (one_lt_div (eigMinus_pos hL hβL)).mpr (eigMinus_lt_eigPlus hL hβL)
  refine ⟨hdist1, hdist1.trans ?_⟩
  have hmul : Real.sqrt (2 + 4 * gammaConst β μ) *
      ((Polynomial.Chebyshev.T ℝ T).eval
        ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹ ≤
      2 * Real.sqrt (2 + 4 * gammaConst β μ) *
        (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T := by
    calc Real.sqrt (2 + 4 * gammaConst β μ) *
          ((Polynomial.Chebyshev.T ℝ T).eval
            ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹
        ≤ Real.sqrt (2 + 4 * gammaConst β μ) *
            (2 * (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T) :=
          mul_le_mul_of_nonneg_left (inv_T_eval_kappa_ratio_le T hκ) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (2 + 4 * gammaConst β μ) *
            (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T := by ring
  exact mul_le_mul_of_nonneg_right hmul (euclidDist_nonneg _ _)

/-- General finite-horizon convergence bound for any schedule `η : Fin T → ℝ` whose scalar residual
supremum on `[λ₋(β, L), λ₊(β, L)]` is at most `T_T((κ_max + 1) / (κ_max - 1))⁻¹`. -/
theorem theorem1_of_sSup_deltaProd_le {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β)
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·))
    (η : Fin T → ℝ)
    (hη : sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)) ≤
      ((Polynomial.Chebyshev.T ℝ T).eval
        ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹)
    (z_init : (Fin n → ℝ) × (Fin m → ℝ)) :
    FinHorizonChebBound c A b β μ L η z_init := by
  obtain ⟨z₀, hkkt₀⟩ := exists_isEqKKTSol_of_mem_range hb hc
  set z_star := kktClosestProj D z₀ z_init
  have hkkt_star : IsEqKKTSol c A b z_star.1 z_star.2 :=
    kktClosestProj_isEqKKTSol hm hD hkkt₀ z_init
  have hsub := @primalDualIterNoProj_sub_kkt_fin m n T c A b β η z_star.1 z_star.2 hkkt_star z_init
  have hzT_eq : Sum.elim (primalDualIterNoProj c A b β
      (fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0) z_init T).1
      (primalDualIterNoProj c A b β
        (fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0) z_init T).2 =
      (orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ
        (Sum.elim z_init.1 z_init.2 - Sum.elim z_star.1 z_star.2) +
        Sum.elim z_star.1 z_star.2 :=
    eq_add_of_sub_eq hsub
  refine finHorizonChebBound_of_dist1 hμ hμL hβ η z_init ?_
  dsimp only
  rw [hzT_eq]
  refine (eq_gamma_upper_bound_dist_kkt hm_pos hm hD hμ hσ hβ η hkkt₀).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _)) (euclidDist_nonneg _ _)

/-- Finite-horizon Chebyshev convergence guarantee: exact Chebyshev factor and repaired `(950)`
exponential rate with explicit factor `2` and `κ_max = λ₊(β, L) / λ₋(β, L)`. -/
theorem theorem1_chebyshev {T m n : ℕ} (hT : 1 ≤ T) (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β)
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·))
    (z_init : (Fin n → ℝ) × (Fin m → ℝ)) :
    FinHorizonChebBound c A b β μ L (chebStepsize T β L) z_init := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  exact theorem1_of_sSup_deltaProd_le hm_pos hm hμ hμL hβ hD hσ hb hc
    (chebStepsize T β L) (sSup_abs_deltaProd_chebStepsize hT hL hβL).le z_init

/-- SVD-free corollary of `theorem1_chebyshev` assuming only `(toEuclideanLin A).singularValues`
lie in `[μ, L]`. -/
theorem theorem1_chebyshev_of_singularValues {T m n : ℕ} (hT : 1 ≤ T) (hm_pos : 1 ≤ m)
    (hm : m ≤ n) {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β)
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hσ : ∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·))
    (z_init : (Fin n → ℝ) × (Fin m → ℝ)) :
    FinHorizonChebBound c A b β μ L (chebStepsize T β L) z_init := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  refine theorem1_chebyshev hT hm_pos hm hμ hμL hβ hD ?_ hb hc z_init
  intro i; rw [svdSigma_def, hD.singularValues_eq]; exact hσ _

/-- Worst-case `T`-step non-projected contraction over all `m × n` matrices `A` with singular
values in `[μ, L]` and all nonzero vectors `v ⊥ ker(updateM A β)`. -/
noncomputable def worstNonProjContraction (T m n : ℕ) (β μ L : ℝ) (η : Fin T → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
    (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
    v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
    r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) / euclidNorm v}

/-- Definitional expansion of `worstNonProjContraction`. -/
theorem worstNonProjContraction_def (T m n : ℕ) (β μ L : ℝ) (η : Fin T → ℝ) :
    worstNonProjContraction T m n β μ L η =
      sSup {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
        (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
        v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
        r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) /
          euclidNorm v} := rfl

private lemma worstNonProjContraction_bddAbove {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β) (η : Fin T → ℝ) :
    ∀ r ∈ {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
        (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
        v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
        r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) / euclidNorm v},
      r ≤ Real.sqrt (2 + 4 * gammaConst β μ) *
        sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)) := by
  rintro r ⟨A, v, hA_sing, hv_ne, hv_ker, rfl⟩
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  have hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L := fun i ↦ by
    rw [svdSigma_def, hD.singularValues_eq]; exact hA_sing _
  have hv_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 :=
    (vOrthKer_iff hm β hD (fun i ↦ lt_of_lt_of_le hμ (hσ i).1) v).mp hv_ker
  have hbound := eq_gamma_upper_bound_interval hm_pos hm hD hμ hσ hβ η v hv_null
  have hnorm_pos : 0 < euclidNorm v :=
    lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
  exact (div_le_iff₀ hnorm_pos).mpr hbound

/-- Nonnegativity and spectral upper bound for `worstNonProjContraction`. -/
theorem worstNonProjContraction_bounds {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n) {β μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) (η : Fin T → ℝ) :
    0 ≤ worstNonProjContraction T m n β μ L η ∧
    worstNonProjContraction T m n β μ L η ≤
      Real.sqrt (2 + 4 * gammaConst β μ) *
        sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  let A_L : Matrix (Fin m) (Fin n) ℝ := rectDiagMatrix L
  let D_L : Matrix.FullSVD m n := rectDiagFullSVD m n L
  have hD_L : D_L.IsFullSVD A_L := isFullSVD_rectDiagFullSVD hL.le
  have hAL_sing : ∀ i : Fin (min m n),
      (Matrix.toEuclideanLin A_L).singularValues i ∈ Set.Icc μ L := fun i ↦ by
    rw [singularValues_rectDiagMatrix hL.le i]; exact ⟨hμL, le_rfl⟩
  have hσ_L : ∀ i : Fin m, 0 < svdSigma hm D_L i := fun i ↦ by
    dsimp only [D_L]; rw [svdSigma_rectDiagFullSVD]; exact hL
  let v₀ := eigvecPlus hm β D_L ⟨0, hm_pos⟩
  have hv₀_ne : v₀ ≠ 0 := eigvecPlus_ne_zero hm β hD_L ⟨0, hm_pos⟩
  have hv₀_ker : ∀ w : Fin n ⊕ Fin m → ℝ, updateM A_L β *ᵥ w = 0 → w ⬝ᵥ v₀ = 0 :=
    (vOrthKer_iff hm β hD_L hσ_L v₀).mpr (eigvecPlus_orth_null hm β hD_L ⟨0, hm_pos⟩)
  have hmem : euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A_L β) *ᵥ v₀) /
      euclidNorm v₀ ∈ {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
        (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
        v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
        r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) /
          euclidNorm v} :=
    ⟨A_L, v₀, hAL_sing, hv₀_ne, hv₀_ker, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
      (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
      v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
      r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) / euclidNorm v} :=
    ⟨_, worstNonProjContraction_bddAbove hm_pos hm hμ hβ η⟩
  have hnn : 0 ≤ euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A_L β) *ᵥ v₀) /
      euclidNorm v₀ := div_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)
  exact ⟨hnn.trans (le_csSup hbdd hmem),
    csSup_le ⟨_, hmem⟩ (worstNonProjContraction_bddAbove hm_pos hm hμ hβ η)⟩

private lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_orderedMatProd_sub_smul_mulVec {T m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (v : Fin n ⊕ Fin m → ℝ) :
    Continuous fun η : Fin T → ℝ ↦
      euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) / euclidNorm v := by
  have hmat : ∀ j k : Fin n ⊕ Fin m,
      Continuous fun η : Fin T → ℝ ↦
        (orderedMatProd (fun t ↦ 1 - η t • updateM A β)) j k := by
    induction T with
    | zero => intro j k; simp only [orderedMatProd_zero]; exact continuous_const
    | succ T ih =>
      intro j k
      simp_rw [orderedMatProd_succ, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine continuous_finset_sum_aux Finset.univ _ fun l _ ↦ ?_
      have hfst : Continuous fun η : Fin (T + 1) → ℝ ↦
          (if j = l then (1 : ℝ) else 0) - η ⟨T, Nat.lt_succ_self T⟩ * updateM A β j l :=
        continuous_const.sub
          ((continuous_apply (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1))).mul continuous_const)
      have hsnd : Continuous fun η : Fin (T + 1) → ℝ ↦
          (orderedMatProd fun t : Fin T ↦ 1 - η t.castSucc • updateM A β) l k :=
        (ih l k).comp (continuous_pi fun t ↦ continuous_apply t.castSucc)
      exact hfst.mul hsnd
  have hvec : Continuous fun η : Fin T → ℝ ↦
      (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) := by
    refine continuous_pi fun j ↦ ?_
    simp_rw [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum_aux Finset.univ _ fun k _ ↦ (hmat j k).mul continuous_const
  have hnorm : Continuous fun η : Fin T → ℝ ↦
      euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) := by
    have hcont_equiv : Continuous ((EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm) :=
      (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm.continuous_toFun
    exact (continuous_norm.comp hcont_equiv).comp hvec
  exact hnorm.div_const _

private lemma lowerSemicontinuous_worstNonProjContraction {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) :
    LowerSemicontinuous (worstNonProjContraction T m n β μ L) := by
  intro η y hy
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  let A_L : Matrix (Fin m) (Fin n) ℝ := rectDiagMatrix L
  let D_L : Matrix.FullSVD m n := rectDiagFullSVD m n L
  have hD_L := isFullSVD_rectDiagFullSVD (m := m) (n := n) hL.le
  have hne : {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
      (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
      v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
      r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) /
        euclidNorm v}.Nonempty := by
    refine ⟨_, A_L, eigvecPlus hm β D_L ⟨0, hm_pos⟩, fun i ↦ ?_,
      eigvecPlus_ne_zero hm β hD_L ⟨0, hm_pos⟩, ?_, rfl⟩
    · rw [singularValues_rectDiagMatrix hL.le i]; exact ⟨hμL, le_rfl⟩
    · exact (vOrthKer_iff hm β hD_L (fun i ↦ by
        rw [svdSigma_rectDiagFullSVD]; exact hL) _).mpr
          (eigvecPlus_orth_null hm β hD_L ⟨0, hm_pos⟩)
  rw [worstNonProjContraction_def] at hy
  obtain ⟨r, ⟨A, v, hA_sing, hv_ne, hv_ker, rfl⟩, hyr⟩ :=
    exists_lt_of_lt_csSup hne hy
  have hcont := (continuous_orderedMatProd_sub_smul_mulVec A β v).continuousAt (x := η)
  filter_upwards [hcont.preimage_mem_nhds (Ioi_mem_nhds hyr)] with η' hlt
  have hbdd : BddAbove {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
      (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
      v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
      r = euclidNorm (orderedMatProd (fun t ↦ 1 - η' t • updateM A β) *ᵥ v) /
        euclidNorm v} :=
    ⟨_, worstNonProjContraction_bddAbove hm_pos hm hμ hβ η'⟩
  exact lt_of_lt_of_le hlt (le_csSup hbdd ⟨A, v, hA_sing, hv_ne, hv_ker, rfl⟩)

private lemma abs_deltaProd_le_worstNonProjContraction {T m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hβ : 2 / μ < β) (η : Fin T → ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc μ L) :
    |deltaProd η (eigPlus β σ)| ≤ worstNonProjContraction T m n β μ L η := by
  have hσ_pos : 0 < σ := lt_of_lt_of_le hμ hσ.1
  have hβσ : 2 / σ < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hσ.1) hβ
  let A := rectDiagMatrix (m := m) (n := n) σ
  let D := rectDiagFullSVD m n σ
  have hD : D.IsFullSVD A := isFullSVD_rectDiagFullSVD hσ_pos.le
  have hsing : ∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L :=
    fun i ↦ by rw [singularValues_rectDiagMatrix hσ_pos.le i]; exact hσ
  have hσ_svd : ∀ i : Fin m, 0 < svdSigma hm D i := fun i ↦ by
    dsimp only [D]; rw [svdSigma_rectDiagFullSVD]; exact hσ_pos
  set v := eigvecPlus hm β D ⟨0, hm_pos⟩
  have hv_ne := eigvecPlus_ne_zero hm β hD ⟨0, hm_pos⟩
  have hv_ker : ∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0 :=
    (vOrthKer_iff hm β hD hσ_svd v).mpr (eigvecPlus_orth_null hm β hD ⟨0, hm_pos⟩)
  have hnorm_pos : 0 < euclidNorm v :=
    lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
  have hact := orderedMatProd_sub_smul_updateM_mulVec_eigvecPlus hm hD η (hσ_svd ⟨0, hm_pos⟩) hβσ.le
  have hσ0 : svdSigma hm D ⟨0, hm_pos⟩ = σ := rfl
  rw [hσ0] at hact
  have hratio : |deltaProd η (eigPlus β σ)| =
      euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) / euclidNorm v := by
    rw [hact, euclidNorm_smul, mul_div_cancel_right₀ _ hnorm_pos.ne']
  have hbdd : BddAbove {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
      (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
      v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
      r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) / euclidNorm v} :=
    ⟨_, worstNonProjContraction_bddAbove hm_pos hm hμ hβ η⟩
  rw [worstNonProjContraction_def, hratio]
  exact le_csSup hbdd ⟨A, v, hsing, hv_ne, hv_ker, rfl⟩

/-- Existence of a minimax optimal real stepsize schedule minimizing `worstNonProjContraction`. -/
theorem exists_min_worstNonProjContraction {T m n : ℕ} (hT : 1 ≤ T) (hm_pos : 1 ≤ m)
    (hm : m ≤ n) {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) :
    ∃ ηStar : Fin T → ℝ,
      ∀ η : Fin T → ℝ,
        worstNonProjContraction T m n β μ L ηStar ≤
          worstNonProjContraction T m n β μ L η := by
  let Φ := worstNonProjContraction T m n β μ L
  rcases eq_or_lt_of_le hμL with rfl | hlt
  · by_cases hT2 : 2 ≤ T
    · let η0 : Fin T → ℝ := fun t ↦
        if t.1 = 0 then (eigPlus β μ)⁻¹ else if t.1 = 1 then (eigMinus β μ)⁻¹ else 0
      refine ⟨η0, fun η ↦ ?_⟩
      have h0p : deltaProd η0 (eigPlus β μ) = 0 := by
        have h00 : (0 : ℕ) < T := by omega
        rw [deltaProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, h00⟩)]
        simp [η0, inv_mul_cancel₀ (eigPlus_pos hμ hβ).ne']
      have h0m : deltaProd η0 (eigMinus β μ) = 0 := by
        have h01 : (1 : ℕ) < T := by omega
        rw [deltaProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨1, h01⟩)]
        simp [η0, inv_mul_cancel₀ (eigMinus_pos hμ hβ).ne']
      have hΦ0 : Φ η0 ≤ 0 := by
        have hne_set : {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
            (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ μ) ∧
            v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
            r = euclidNorm (orderedMatProd (fun t ↦ 1 - η0 t • updateM A β) *ᵥ v) /
              euclidNorm v}.Nonempty := by
          let A_μ := rectDiagMatrix (m := m) (n := n) μ
          let D_μ := rectDiagFullSVD m n μ
          have hD_μ := isFullSVD_rectDiagFullSVD (m := m) (n := n) hμ.le
          refine ⟨_, A_μ, eigvecPlus hm β D_μ ⟨0, hm_pos⟩, fun i ↦ ?_,
            eigvecPlus_ne_zero hm β hD_μ ⟨0, hm_pos⟩, ?_, rfl⟩
          · rw [singularValues_rectDiagMatrix hμ.le i]; exact ⟨le_rfl, le_rfl⟩
          · exact (vOrthKer_iff hm β hD_μ (fun _ ↦ hμ) _).mpr
              (eigvecPlus_orth_null hm β hD_μ ⟨0, hm_pos⟩)
        refine csSup_le hne_set ?_
        rintro r ⟨A, v, hA_sing, hv_ne, hv_ker, rfl⟩
        obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
        have hσ_eq : ∀ i : Fin m, svdSigma hm D i = μ := fun i ↦ by
          have hm_mem := hA_sing (Fin.castLE (le_min le_rfl hm) i)
          rw [svdSigma_def, hD.singularValues_eq]
          exact le_antisymm hm_mem.2 hm_mem.1
        have hv_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 :=
          (vOrthKer_iff hm β hD (fun i ↦ by rw [hσ_eq i]; exact hμ) v).mp hv_ker
        have hbound := eq_gamma_upper_bound hm_pos hm hD hμ
          (fun i ↦ by rw [hσ_eq i]) hβ η0 v hv_null
        have hsup0 : (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i : Fin m ↦
            max |deltaProd η0 (eigPlus β (svdSigma hm D i))|
              |deltaProd η0 (eigMinus β (svdSigma hm D i))|) = 0 := by
          refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
          · rw [hσ_eq i, h0p, h0m]; simp
          · have hmem := Finset.le_sup' (f := fun i : Fin m ↦
              max |deltaProd η0 (eigPlus β (svdSigma hm D i))|
                |deltaProd η0 (eigMinus β (svdSigma hm D i))|) (Finset.mem_univ ⟨0, hm_pos⟩)
            rw [hσ_eq ⟨0, hm_pos⟩, h0p, h0m, abs_zero, max_self] at hmem
            exact hmem
        have hbound0 : euclidNorm (orderedMatProd (fun t ↦ 1 - η0 t • updateM A β) *ᵥ v) ≤
            (Real.sqrt (2 + 4 * gammaConst β μ) * 0) * euclidNorm v := by
          simpa only [hsup0] using hbound
        rw [mul_zero, zero_mul] at hbound0
        have hnorm_pos : 0 < euclidNorm v :=
          lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv_ne (euclidNorm_eq_zero.mp h.symm))
        exact div_nonpos_of_nonpos_of_nonneg hbound0 hnorm_pos.le
      exact hΦ0.trans (worstNonProjContraction_bounds hm_pos hm hμ le_rfl hβ η).1
    · have hT1 : T = 1 := by omega
      subst hT1
      let η0 : Fin 1 → ℝ := chebStepsize 1 β μ
      let M0 : ℝ := Φ η0
      let R : ℝ := (M0 + 1) / eigPlus β μ
      let K : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
      have hsub_K1 : ∀ η : Fin 1 → ℝ, Φ η ≤ M0 → η ∈ K := fun η hη t _ ↦ by
        have habs : |deltaProd η (eigPlus β μ)| ≤ M0 :=
          (abs_deltaProd_le_worstNonProjContraction hm_pos hm hμ hβ η ⟨le_rfl, le_rfl⟩).trans hη
        have h1 : |1 - η 0 * eigPlus β μ| ≤ M0 := by
          simpa [deltaProd_def, Fin.prod_univ_one] using habs
        have hp := eigPlus_pos hμ hβ
        have hbound : |η 0| * eigPlus β μ - 1 ≤ M0 := by
          have htri := abs_sub_abs_le_abs_sub (η 0 * eigPlus β μ) 1
          rw [abs_mul, abs_of_pos hp, abs_one] at htri
          rw [abs_sub_comm] at h1
          linarith
        have ht0 : t = 0 := Subsingleton.elim t 0
        rw [ht0, Set.mem_Icc, ← abs_le]
        exact (le_div_iff₀ hp).mpr (by linarith)
      have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hK_ne : K.Nonempty := ⟨η0, hsub_K1 η0 le_rfl⟩
      have hlsc : LowerSemicontinuousOn Φ K :=
        (lowerSemicontinuous_worstNonProjContraction hm_pos hm hμ le_rfl hβ).lowerSemicontinuousOn
          K
      obtain ⟨ηStar, _, hηStar_min⟩ :=
        hlsc.exists_isMinOn hK_ne hK_cpt
      refine ⟨ηStar, fun η ↦ ?_⟩
      by_cases hη_le : Φ η ≤ M0
      · exact hηStar_min (hsub_K1 η hη_le)
      · exact (hηStar_min (hsub_K1 η0 le_rfl)).trans (not_le.mp hη_le).le
  · let η0 : Fin T → ℝ := chebStepsize T β L
    let M0 : ℝ := Φ η0
    let σ : Fin (T + 1) → ℝ := fun k ↦ μ + ((k : ℝ) / (T : ℝ)) * (L - μ)
    let x : Fin (T + 1) → ℝ := fun k ↦ eigPlus β (σ k)
    have hσ_mem : ∀ k : Fin (T + 1), σ k ∈ Set.Icc μ L := fun k ↦ by
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hk_nn : 0 ≤ (k : ℝ) / (T : ℝ) := by positivity
      have hk_le : (k : ℝ) / (T : ℝ) ≤ 1 := by
        rw [div_le_one hT_pos]; exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      exact ⟨by nlinarith, by nlinarith⟩
    have hx_mono : StrictMono x := fun i j hij ↦ by
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      have hσ_lt : σ i < σ j := by
        have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        dsimp only [σ]
        nlinarith [div_lt_div_of_pos_right hij' hT_pos]
      exact strictMonoOn_eigPlus hμ hβ (hσ_mem i).1 (hσ_mem j).1 hσ_lt
    let B : ℕ → ℝ := fun j ↦
      M0 * ∑ k : Fin (T + 1), |(Lagrange.basis Finset.univ x k).coeff j|
    let R : ℝ := max 1 (∑ j ∈ Finset.Icc 1 T, B j)
    let K : Set (Fin T → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
    have hsub_K : ∀ η : Fin T → ℝ, Φ η ≤ M0 → η ∈ K := by
      intro η hη t _
      have heval : ∀ k : Fin (T + 1), |(stepsizeProdPoly T η).eval (x k)| ≤ M0 := fun k ↦ by
        rw [← deltaProd_eq_eval_stepsizeProdPoly]
        exact (abs_deltaProd_le_worstNonProjContraction hm_pos hm hμ hβ η (hσ_mem k)).trans hη
      have hdeg_lt :
          (stepsizeProdPoly T η).degree < (Finset.univ : Finset (Fin (T + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_stepsizeProdPoly_le T η)))
      have hinterp : stepsizeProdPoly T η =
          Lagrange.interpolate Finset.univ x (fun k ↦ (stepsizeProdPoly T η).eval (x k)) :=
        Lagrange.eq_interpolate hx_mono.injective.injOn hdeg_lt
      have hcoeff_le : ∀ j : ℕ, |(stepsizeProdPoly T η).coeff j| ≤ B j := fun j ↦ by
        rw [hinterp, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
        calc |∑ k : Fin (T + 1),
              (Polynomial.C ((stepsizeProdPoly T η).eval (x k)) *
                Lagrange.basis Finset.univ x k).coeff j|
            ≤ ∑ k : Fin (T + 1),
                |(Polynomial.C ((stepsizeProdPoly T η).eval (x k)) *
                  Lagrange.basis Finset.univ x k).coeff j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin (T + 1),
                |(stepsizeProdPoly T η).eval (x k)| *
                  |(Lagrange.basis Finset.univ x k).coeff j| := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Polynomial.coeff_C_mul, abs_mul]
          _ ≤ ∑ k : Fin (T + 1), M0 * |(Lagrange.basis Finset.univ x k).coeff j| :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (heval k) (abs_nonneg _)
          _ = B j := by rw [← Finset.mul_sum]
      rw [Set.mem_Icc, ← abs_le]
      by_cases h1 : |η t| ≤ 1
      · exact h1.trans (le_max_left _ _)
      · have hgt1 : 1 < |η t| := not_le.mp h1
        have hηt_ne : η t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt1; linarith
        have hprod0 : (η t) ^ T * (stepsizeProdPoly T η).eval (η t)⁻¹ = 0 := by
          rw [stepsizeProdPoly_eval, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
          simp [mul_inv_cancel₀ hηt_ne]
        have hpoly_sum : stepsizeProdPoly T η =
            ∑ j ∈ Finset.range (T + 1),
              Polynomial.C ((stepsizeProdPoly T η).coeff j) * Polynomial.X ^ j := by
          simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
            Polynomial.as_sum_range' (stepsizeProdPoly T η) (T + 1)
              (Nat.lt_succ_of_le (natDegree_stepsizeProdPoly_le T η))
        have hrhs0 : (η t) ^ T + ∑ j ∈ Finset.Icc 1 T,
            (stepsizeProdPoly T η).coeff j * (η t) ^ (T - j) = 0 := by
          have hexp : (η t) ^ T * (stepsizeProdPoly T η).eval (η t)⁻¹ =
              ∑ j ∈ Finset.range (T + 1), (stepsizeProdPoly T η).coeff j * (η t) ^ (T - j) := by
            conv_lhs =>
              rw [hpoly_sum]
              change (η t) ^ T * (Polynomial.evalRingHom (η t)⁻¹) _
              rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
            rw [mul_left_comm, ← pow_sub₀ _ hηt_ne hj_le]
          rw [hexp, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos T)] at hprod0
          have hc0 : (stepsizeProdPoly T η).coeff 0 = 1 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, stepsizeProdPoly_eval_zero]
          have hIco : Finset.Ico 1 (T + 1) = Finset.Icc 1 T := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          simpa only [hc0, one_mul, Nat.sub_zero, hIco] using hprod0
        have hpow_le : |η t| ^ T ≤ (∑ j ∈ Finset.Icc 1 T, B j) * |η t| ^ (T - 1) := by
          have heq : (η t) ^ T = -(∑ j ∈ Finset.Icc 1 T,
              (stepsizeProdPoly T η).coeff j * (η t) ^ (T - j)) := eq_neg_of_add_eq_zero_left hrhs0
          calc |η t| ^ T = |(η t) ^ T| := (abs_pow _ _).symm
            _ = |∑ j ∈ Finset.Icc 1 T, (stepsizeProdPoly T η).coeff j * (η t) ^ (T - j)| := by
                rw [heq, abs_neg]
            _ ≤ ∑ j ∈ Finset.Icc 1 T, |(stepsizeProdPoly T η).coeff j| * |η t| ^ (T - j) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                refine Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow]
            _ ≤ ∑ j ∈ Finset.Icc 1 T, B j * |η t| ^ (T - 1) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                exact mul_le_mul (hcoeff_le j)
                  (pow_le_pow_right₀ hgt1.le (by omega : T - j ≤ T - 1))
                  (pow_nonneg (abs_nonneg _) _) (by
                    have hM0_nn := (worstNonProjContraction_bounds hm_pos hm hμ hμL hβ η0).1
                    exact mul_nonneg hM0_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
            _ = (∑ j ∈ Finset.Icc 1 T, B j) * |η t| ^ (T - 1) := by rw [← Finset.sum_mul]
        have hpow_eq : |η t| ^ T = |η t| * |η t| ^ (T - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hT]
        rw [hpow_eq] at hpow_le
        have hpos_pow : 0 < |η t| ^ (T - 1) := pow_pos (by linarith) _
        exact (le_of_mul_le_mul_right hpow_le hpos_pow).trans (le_max_right _ _)
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_ne : K.Nonempty := ⟨η0, hsub_K η0 le_rfl⟩
    have hlsc : LowerSemicontinuousOn Φ K :=
      (lowerSemicontinuous_worstNonProjContraction hm_pos hm hμ hμL hβ).lowerSemicontinuousOn K
    obtain ⟨ηStar, _, hηStar_min⟩ := hlsc.exists_isMinOn hK_ne hK_cpt
    refine ⟨ηStar, fun η ↦ ?_⟩
    by_cases hη_le : Φ η ≤ M0
    · exact hηStar_min (hsub_K η hη_le)
    · exact (hηStar_min (hsub_K η0 le_rfl)).trans (not_le.mp hη_le).le

/-- Finite-horizon convergence guarantee for any minimax optimal stepsize schedule minimizing
`worstNonProjContraction`. -/
theorem theorem1_minimax_stepsize {T m n : ℕ} (hT : 1 ≤ T) (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β)
    (η : Fin T → ℝ)
    (hmin : ∀ η' : Fin T → ℝ,
      worstNonProjContraction T m n β μ L η ≤ worstNonProjContraction T m n β μ L η')
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·))
    (z_init : (Fin n → ℝ) × (Fin m → ℝ)) :
    FinHorizonChebBound c A b β μ L η z_init := by
  obtain ⟨z₀, hkkt₀⟩ := exists_isEqKKTSol_of_mem_range hb hc
  set z_star := kktClosestProj D z₀ z_init
  have hkkt_star : IsEqKKTSol c A b z_star.1 z_star.2 :=
    kktClosestProj_isEqKKTSol hm hD hkkt₀ z_init
  have hσ_pos : ∀ i : Fin m, 0 < svdSigma hm D i := fun i ↦ lt_of_lt_of_le hμ (hσ i).1
  set v := Sum.elim z_init.1 z_init.2 - Sum.elim z_star.1 z_star.2
  have hv_null : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 :=
    kktClosestProj_sub_orth_null hm hD z₀ z_init
  have hv_ker := (vOrthKer_iff hm β hD hσ_pos v).mpr hv_null
  have hsub := @primalDualIterNoProj_sub_kkt_fin m n T c A b β η z_star.1 z_star.2 hkkt_star z_init
  have hzT_eq : Sum.elim (primalDualIterNoProj c A b β
      (fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0) z_init T).1
      (primalDualIterNoProj c A b β
        (fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0) z_init T).2 =
      (orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ v +
        Sum.elim z_star.1 z_star.2 :=
    eq_add_of_sub_eq hsub
  have hdist_init : euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b) = euclidNorm v :=
    euclidDist_eqKKTSet_eq hm hD hσ_pos hkkt₀ z_init
  have hdist_end : euclidDist (Sum.elim (primalDualIterNoProj c A b β
      (fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0) z_init T).1
      (primalDualIterNoProj c A b β
        (fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0) z_init T).2) (eqKKTSet c A b) ≤
      euclidNorm ((orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ v) := by
    rw [hzT_eq]
    simpa [add_sub_cancel_right] using
      euclidDist_le_of_mem (z := (orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ v +
        Sum.elim z_star.1 z_star.2) (sum_elim_mem_eqKKTSet_iff.mpr hkkt_star)
  have hnorm_le : euclidNorm ((orderedMatProd fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ v) ≤
      worstNonProjContraction T m n β μ L η * euclidNorm v := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnorm_pos : 0 < euclidNorm v :=
        lt_of_le_of_ne (euclidNorm_nonneg _) (fun h ↦ hv0 (euclidNorm_eq_zero.mp h.symm))
      have hA_sing : ∀ i : Fin (min m n),
          (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L := fun i ↦ by
        rw [← hD.singularValues_eq i]
        exact hσ ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩
      have hbdd : BddAbove {r : ℝ | ∃ (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n ⊕ Fin m → ℝ),
          (∀ i : Fin (min m n), (Matrix.toEuclideanLin A).singularValues i ∈ Set.Icc μ L) ∧
          v ≠ 0 ∧ (∀ w : Fin n ⊕ Fin m → ℝ, updateM A β *ᵥ w = 0 → w ⬝ᵥ v = 0) ∧
          r = euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) /
            euclidNorm v} :=
        ⟨_, worstNonProjContraction_bddAbove hm_pos hm hμ hβ η⟩
      exact (div_le_iff₀ hnorm_pos).mp (le_csSup hbdd ⟨A, v, hA_sing, hv0, hv_ker, rfl⟩)
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  have hcheb_le : worstNonProjContraction T m n β μ L η ≤
      Real.sqrt (2 + 4 * gammaConst β μ) *
        ((Polynomial.Chebyshev.T ℝ T).eval
          ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹ := by
    refine (hmin (chebStepsize T β L)).trans ?_
    calc worstNonProjContraction T m n β μ L (chebStepsize T β L)
        ≤ Real.sqrt (2 + 4 * gammaConst β μ) *
            sSup ((fun lam ↦ |deltaProd (chebStepsize T β L) lam|) ''
              Set.Icc (eigMinus β L) (eigPlus β L)) :=
          (worstNonProjContraction_bounds hm_pos hm hμ hμL hβ (chebStepsize T β L)).2
      _ = Real.sqrt (2 + 4 * gammaConst β μ) *
            ((Polynomial.Chebyshev.T ℝ T).eval
              ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹ := by
          rw [sSup_abs_deltaProd_chebStepsize hT hL hβL]
  refine finHorizonChebBound_of_dist1 hμ hμL hβ η z_init ?_
  dsimp only
  rw [hdist_init]
  exact hdist_end.trans
    (hnorm_le.trans (mul_le_mul_of_nonneg_right hcheb_le (euclidNorm_nonneg v)))

/-- Polynomial-minimax variant: any `η : Fin T → ℝ` minimizing `sup_{λ ∈ [λ₋(L), λ₊(L)]} |δ(η, λ)|`
satisfies the Chebyshev and repaired `(950)` convergence bounds. -/
theorem theorem1_minimax_poly_stepsize {T m n : ℕ} (hT : 1 ≤ T) (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β)
    (η : Fin T → ℝ)
    (hmin : ∀ η' : Fin T → ℝ,
      sSup ((fun lam ↦ |deltaProd η lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)) ≤
        sSup ((fun lam ↦ |deltaProd η' lam|) '' Set.Icc (eigMinus β L) (eigPlus β L)))
    {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hσ : ∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L)
    (hb : b ∈ Set.range (A *ᵥ ·)) (hc : c ∈ Set.range (Aᵀ *ᵥ ·))
    (z_init : (Fin n → ℝ) × (Fin m → ℝ)) :
    FinHorizonChebBound c A b β μ L η z_init := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  exact theorem1_of_sSup_deltaProd_le hm_pos hm hμ hμL hβ hD hσ hb hc η
    ((hmin (chebStepsize T β L)).trans_eq (sSup_abs_deltaProd_chebStepsize hT hL hβL)) z_init

/-- Canonical `B`-independent polynomial coefficients `(stepsizeProdPoly T η).coeff (k + 1)`
representing `orderedMatProd (fun t ↦ 1 - η t • B)`. -/
noncomputable def stepsizeCoeffs {T : ℕ} (η : Fin T → ℝ) (k : Fin T) : ℝ :=
  (stepsizeProdPoly T η).coeff (k.1 + 1)

/-- Definitional expansion of `stepsizeCoeffs`. -/
theorem stepsizeCoeffs_def {T : ℕ} (η : Fin T → ℝ) (k : Fin T) :
    stepsizeCoeffs η k = (stepsizeProdPoly T η).coeff (k.1 + 1) := rfl

/-- Exact matrix-polynomial identity `orderedMatProd (fun t ↦ 1 - η t • B) = polyBlockMatrix
(stepsizeCoeffs η) B` for every `2 × 2` matrix `B`. -/
theorem orderedMatProd_sub_smul_eq_polyBlockMatrix_coeffs {T : ℕ} (η : Fin T → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    orderedMatProd (fun t ↦ 1 - η t • B) = polyBlockMatrix (stepsizeCoeffs η) B := by
  have haeval : orderedMatProd (fun t ↦ 1 - η t • B) =
      Polynomial.aeval B (stepsizeProdPoly T η) := by
    induction T with
    | zero => simp [orderedMatProd_zero, stepsizeProdPoly_def]
    | succ T ih =>
      rw [orderedMatProd_succ, ih (fun t ↦ η t.castSucc)]
      have hpoly : stepsizeProdPoly (T + 1) η =
          (1 - Polynomial.C (η ⟨T, Nat.lt_succ_self T⟩) * Polynomial.X) *
            stepsizeProdPoly T (fun t ↦ η t.castSucc) := by
        rw [stepsizeProdPoly_def, Fin.prod_univ_castSucc, mul_comm]; rfl
      rw [hpoly, map_mul, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [haeval]
  have hsum : Polynomial.aeval B (stepsizeProdPoly T η) =
      ∑ j ∈ Finset.range (T + 1), ((stepsizeProdPoly T η).coeff j) • B ^ j := by
    have hpoly : stepsizeProdPoly T η =
        ∑ j ∈ Finset.range (T + 1),
          Polynomial.C ((stepsizeProdPoly T η).coeff j) * Polynomial.X ^ j := by
      simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
        Polynomial.as_sum_range' (stepsizeProdPoly T η) (T + 1)
          (Nat.lt_succ_of_le (natDegree_stepsizeProdPoly_le T η))
    conv_lhs => rw [hpoly, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hsum, Finset.sum_range_succ', polyBlockMatrix_def, add_comm]
  have hc0 : (stepsizeProdPoly T η).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, stepsizeProdPoly_eval_zero]
  rw [hc0, pow_zero, one_smul, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Optimal value of the continuous 4x4 LMI polynomial SDP over `σ ∈ [μ, L]`. -/
noncomputable def sdpInfVal (T : ℕ) (β μ L : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ a : Fin T → ℝ,
    ∀ σ ∈ Set.Icc μ L, (lmi4x4Poly a (blockB β σ) s).PosSemidef}

/-- Definitional expansion of `sdpInfVal`. -/
theorem sdpInfVal_def (T : ℕ) (β μ L : ℝ) :
    sdpInfVal T β μ L =
      sInf {s : ℝ | ∃ a : Fin T → ℝ,
        ∀ σ ∈ Set.Icc μ L, (lmi4x4Poly a (blockB β σ) s).PosSemidef} := rfl

/-- Continuous SDP polynomial bound: `stepsizeCoeffs (chebStepsize T β L)` yields a feasible 4x4
LMI solution on `[μ, L]` with objective `√(2 + 4 γ) * T_T((κ_max + 1) / (κ_max - 1))⁻¹`, hence
`0 ≤ sdpInfVal T β μ L ≤ √(2 + 4 γ) * T_T(...)⁻¹ ≤ 2 √(2 + 4 γ) (1 - 2 / (√κ_max + 1))^T`. -/
theorem theorem1_sdp_polynomial {T : ℕ} (hT : 1 ≤ T) {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ : 2 / μ < β) :
    let κ_max := eigPlus β L / eigMinus β L
    let s_cheb := Real.sqrt (2 + 4 * gammaConst β μ) *
      ((Polynomial.Chebyshev.T ℝ T).eval ((κ_max + 1) / (κ_max - 1)))⁻¹
    let a_cheb := stepsizeCoeffs (chebStepsize T β L)
    (∀ σ ∈ Set.Icc μ L, (lmi4x4Poly a_cheb (blockB β σ) s_cheb).PosSemidef) ∧
    0 ≤ sdpInfVal T β μ L ∧
    sdpInfVal T β μ L ≤ s_cheb ∧
    s_cheb ≤ 2 * Real.sqrt (2 + 4 * gammaConst β μ) *
      (1 - 2 / (Real.sqrt κ_max + 1)) ^ T := by
  dsimp only
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hβL : 2 / L < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hμL) hβ
  have ha : 0 < eigMinus β L := eigMinus_pos hL hβL
  have hab : eigMinus β L < eigPlus β L := eigMinus_lt_eigPlus hL hβL
  have hκ : 1 < eigPlus β L / eigMinus β L := (one_lt_div ha).mpr hab
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ T).eval
      ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)) := by
    have hratio : (eigPlus β L + eigMinus β L) / (eigPlus β L - eigMinus β L) =
        (eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1) := by
      field_simp [ha.ne']
    rw [← hratio]
    exact lt_trans zero_lt_one (Polynomial.one_lt_chebyshev_T_eval_ratio hT ha hab)
  set s_cheb := Real.sqrt (2 + 4 * gammaConst β μ) *
    ((Polynomial.Chebyshev.T ℝ T).eval
      ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹
  set a_cheb := stepsizeCoeffs (chebStepsize T β L)
  have hs_nn : 0 ≤ s_cheb := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hT_pos.le)
  have hfeas : ∀ σ ∈ Set.Icc μ L, (lmi4x4Poly a_cheb (blockB β σ) s_cheb).PosSemidef := by
    intro σ hσ
    rw [posSemidef_lmi4x4Poly_iff_opNorm_le]
    refine ⟨hs_nn, ?_⟩
    rw [← orderedMatProd_sub_smul_eq_polyBlockMatrix_coeffs (chebStepsize T β L) (blockB β σ)]
    refine (opNorm_orderedMatProd_blockB_le (chebStepsize T β L) hμ hσ.1 hβ).trans ?_
    have hσ_pos : 0 < σ := lt_of_lt_of_le hμ hσ.1
    have hβσ : 2 / σ < β := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_two hμ hσ.1) hβ
    have hpm := (eigMinus_lt_eigPlus hσ_pos hβσ).le
    have hm_le := eigMinus_le_of_mem_Icc hμ hβ hσ
    have hp_le := eigPlus_le_of_mem_Icc hμ hβ hσ
    have hbdd : BddAbove ((fun lam ↦ |deltaProd (chebStepsize T β L) lam|) ''
        Set.Icc (eigMinus β L) (eigPlus β L)) := by
      have hcont : Continuous fun lam : ℝ ↦ |deltaProd (chebStepsize T β L) lam| := by
        simp_rw [deltaProd_eq_eval_stepsizeProdPoly]
        exact continuous_abs.comp (stepsizeProdPoly T (chebStepsize T β L)).continuous
      exact (isCompact_Icc.image hcont).bddAbove
    have hmax_le : max |deltaProd (chebStepsize T β L) (eigPlus β σ)|
        |deltaProd (chebStepsize T β L) (eigMinus β σ)| ≤
        ((Polynomial.Chebyshev.T ℝ T).eval
          ((eigPlus β L / eigMinus β L + 1) / (eigPlus β L / eigMinus β L - 1)))⁻¹ := by
      rw [← sSup_abs_deltaProd_chebStepsize hT hL hβL]
      exact max_le
        (le_csSup hbdd ⟨_, ⟨hm_le.trans hpm, hp_le⟩, rfl⟩)
        (le_csSup hbdd ⟨_, ⟨hm_le, hpm.trans hp_le⟩, rfl⟩)
    exact mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg _)
  have hnonneg : 0 ≤ sdpInfVal T β μ L := by
    rw [sdpInfVal_def]
    refine le_csInf ⟨s_cheb, a_cheb, hfeas⟩ ?_
    rintro s ⟨a, ha_psd⟩
    exact ((posSemidef_lmi4x4Poly_iff_opNorm_le a (blockB β μ) s).mp
      (ha_psd μ ⟨le_rfl, hμL⟩)).1
  have hle_cheb : sdpInfVal T β μ L ≤ s_cheb := by
    rw [sdpInfVal_def]
    refine csInf_le ⟨0, ?_⟩ ⟨a_cheb, hfeas⟩
    rintro s ⟨a, ha_psd⟩
    exact ((posSemidef_lmi4x4Poly_iff_opNorm_le a (blockB β μ) s).mp
      (ha_psd μ ⟨le_rfl, hμL⟩)).1
  have hcheb_le_bound : s_cheb ≤ 2 * Real.sqrt (2 + 4 * gammaConst β μ) *
      (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T := by
    calc s_cheb ≤ Real.sqrt (2 + 4 * gammaConst β μ) *
          (2 * (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T) :=
          mul_le_mul_of_nonneg_left (inv_T_eval_kappa_ratio_le T hκ) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (2 + 4 * gammaConst β μ) *
          (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T := by ring
  exact ⟨hfeas, hnonneg, hle_cheb, hcheb_le_bound⟩

/-- Combined repaired finite-horizon convergence theorem encompassing the Chebyshev schedule,
existence and optimality of a minimax real schedule, and the continuous 4x4 LMI SDP bound. -/
theorem theorem1 {T m n : ℕ} (hT : 1 ≤ T) (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {β μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hβ : 2 / μ < β) :
    (∀ {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
      {D : Matrix.FullSVD m n},
      D.IsFullSVD A → (∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L) →
      b ∈ Set.range (A *ᵥ ·) → c ∈ Set.range (Aᵀ *ᵥ ·) →
      ∀ z_init : (Fin n → ℝ) × (Fin m → ℝ),
        let κ_max := eigPlus β L / eigMinus β L
        let ηNat : ℕ → ℝ := fun k ↦ if hk : k < T then chebStepsize T β L ⟨k, hk⟩ else 0
        let zT := primalDualIterNoProj c A b β ηNat z_init T
        euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
          2 * Real.sqrt (2 + 4 * gammaConst β μ) *
            (1 - 2 / (Real.sqrt κ_max + 1)) ^ T *
            euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)) ∧
    (∃ ηStar : Fin T → ℝ,
      (∀ η' : Fin T → ℝ,
        worstNonProjContraction T m n β μ L ηStar ≤
          worstNonProjContraction T m n β μ L η') ∧
      ∀ {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
        {D : Matrix.FullSVD m n},
        D.IsFullSVD A → (∀ i : Fin m, svdSigma hm D i ∈ Set.Icc μ L) →
        b ∈ Set.range (A *ᵥ ·) → c ∈ Set.range (Aᵀ *ᵥ ·) →
        ∀ z_init : (Fin n → ℝ) × (Fin m → ℝ),
          let κ_max := eigPlus β L / eigMinus β L
          let ηNat : ℕ → ℝ := fun k ↦ if hk : k < T then ηStar ⟨k, hk⟩ else 0
          let zT := primalDualIterNoProj c A b β ηNat z_init T
          euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet c A b) ≤
            2 * Real.sqrt (2 + 4 * gammaConst β μ) *
              (1 - 2 / (Real.sqrt κ_max + 1)) ^ T *
              euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet c A b)) ∧
    sdpInfVal T β μ L ≤
      2 * Real.sqrt (2 + 4 * gammaConst β μ) *
        (1 - 2 / (Real.sqrt (eigPlus β L / eigMinus β L) + 1)) ^ T := by
  obtain ⟨ηStar, hmin⟩ := exists_min_worstNonProjContraction hT hm_pos hm hμ hμL hβ
  obtain ⟨_, _, h1, h2⟩ := theorem1_sdp_polynomial hT hμ hμL hβ
  exact ⟨fun hD hσ hb hc z_init ↦
      (theorem1_chebyshev hT hm_pos hm hμ hμL hβ hD hσ hb hc z_init).2,
    ⟨ηStar, hmin, fun hD hσ hb hc z_init ↦
      (theorem1_minimax_stepsize hT hm_pos hm hμ hμL hβ ηStar hmin hD hσ hb hc z_init).2⟩,
    h1.trans h2⟩

end FiniteHorizonRates

/-! ### 2. Section 5.1 Toy LP Convergence Witness -/

section ToyLPConvergenceWitness

/-- Full SVD witness for the toy LP matrix `toyA = !![1]`. -/
def toySVD : Matrix.FullSVD 1 1 := rectDiagFullSVD 1 1 1

/-- `toySVD` is a valid full SVD of `toyA`. -/
theorem toy_isFullSVD : toySVD.IsFullSVD toyA := by
  have hmat : rectDiagMatrix (m := 1) (n := 1) 1 = toyA := by
    ext i j; fin_cases i; fin_cases j; rw [rectDiagMatrix_apply, toyA_def]; simp
  rw [← hmat]
  exact isFullSVD_rectDiagFullSVD (m := 1) (n := 1) zero_le_one

/-- `toyB` lies in `range(toyA *ᵥ ·)`. -/
theorem toy_mem_range_A : toyB ∈ Set.range (toyA *ᵥ ·) :=
  ⟨![200], by ext i; fin_cases i; rw [toyA_def, toyB_def]; simp [Matrix.mulVec, dotProduct]⟩

/-- `toyC` lies in `range(toyAᵀ *ᵥ ·)`. -/
theorem toy_mem_range_AT : toyC ∈ Set.range (toyAᵀ *ᵥ ·) :=
  ⟨![1], by ext i; fin_cases i; rw [toyA_def, toyC_def]; simp [Matrix.mulVec, dotProduct]⟩

/-- All singular values of `toySVD` lie in `[1, 1]`. -/
theorem toy_svdSigma_mem (i : Fin 1) : svdSigma (le_refl 1) toySVD i ∈ Set.Icc (1 : ℝ) 1 := by
  rw [show toySVD = rectDiagFullSVD 1 1 1 from rfl, svdSigma_rectDiagFullSVD]; simp

/-- Exact eigenvalues and condition number `κ = 7 + 4 √3` for `toyA = !![1], toyBeta = 4`. -/
theorem toy_spectral_values :
    eigPlus toyBeta 1 = 2 + Real.sqrt 3 ∧
    eigMinus toyBeta 1 = 2 - Real.sqrt 3 ∧
    condNumberM toyBeta le_rfl le_rfl toySVD = 7 + 4 * Real.sqrt 3 ∧
    1 < condNumberM toyBeta le_rfl le_rfl toySVD ∧
    gammaConst toyBeta 1 = 1 / 3 ∧
    optConstStepsize toyBeta 1 = 1 / 2 := by
  have hsq : Real.sqrt (4 ^ 2 * 1 ^ 4 - 4 * 1 ^ 2) = 2 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 * 1 ^ 4 - 4 * 1 ^ 2 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hp : eigPlus toyBeta 1 = 2 + Real.sqrt 3 := by
    rw [show toyBeta = 4 from rfl, eigPlus_def, hsq]; ring
  have hm : eigMinus toyBeta 1 = 2 - Real.sqrt 3 := by
    rw [show toyBeta = 4 from rfl, eigMinus_def, hsq]; ring
  have hσ0 : svdSigma (le_refl 1) toySVD ⟨0, Nat.zero_lt_one⟩ = 1 := rfl
  have hκ : condNumberM toyBeta le_rfl le_rfl toySVD = 7 + 4 * Real.sqrt 3 := by
    rw [condNumberM_def, hσ0, hp, hm]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : 2 - Real.sqrt 3 ≠ 0 := by
      have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    field_simp [hne]; nlinarith
  have hκ_gt : 1 < condNumberM toyBeta le_rfl le_rfl toySVD := by
    rw [hκ]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hγ : gammaConst toyBeta 1 = 1 / 3 := by
    rw [show toyBeta = 4 from rfl, gammaConst_def]; norm_num
  have hopt : optConstStepsize toyBeta 1 = 1 / 2 := by
    rw [optConstStepsize_eq, show toyBeta = 4 from rfl]; norm_num
  exact ⟨hp, hm, hκ, hκ_gt, hγ, hopt⟩

/-- Explicit rate comparisons on the toy LP instance: constant rate `(√3 / 2)^2 = 3 / 4`,
Chebyshev `T = 2` factor `3 / 5`, hyperbolic rate `(1 - 2 / (√κ + 1))^2 = 1 / 3`, and `T = 4`
full-bound crossover `√(10 / 3) * (9 / 41) < 9 / 16`. -/
theorem toy_rate_comparisons :
    let κ := condNumberM toyBeta le_rfl le_rfl toySVD
    1 - 2 / (κ + 1) = Real.sqrt 3 / 2 ∧
    (1 - 2 / (κ + 1)) ^ 2 = 3 / 4 ∧
    ((Polynomial.Chebyshev.T ℝ 2).eval ((κ + 1) / (κ - 1)))⁻¹ = 3 / 5 ∧
    (1 - 2 / (Real.sqrt κ + 1)) ^ 2 = 1 / 3 ∧
    (3 : ℝ) / 5 < 3 / 4 ∧
    (1 : ℝ) / 3 < 3 / 4 ∧
    Real.sqrt (2 + 4 * gammaConst toyBeta 1) *
      ((Polynomial.Chebyshev.T ℝ 4).eval ((κ + 1) / (κ - 1)))⁻¹ <
      (1 - 2 / (κ + 1)) ^ 4 := by
  dsimp only
  obtain ⟨_, _, hκ, _, hγ, _⟩ := toy_spectral_values
  set κ := condNumberM toyBeta le_rfl le_rfl toySVD
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hκ_eq : κ = (2 + Real.sqrt 3) ^ 2 := by rw [hκ]; nlinarith
  have hsqrtκ : Real.sqrt κ = 2 + Real.sqrt 3 := by
    rw [hκ_eq, Real.sqrt_sq (by linarith)]
  have hconst1 : 1 - 2 / (κ + 1) = Real.sqrt 3 / 2 := by
    rw [hκ]
    have hden : 7 + 4 * Real.sqrt 3 + 1 ≠ 0 := by positivity
    field_simp [hden]; nlinarith
  have hconst2 : (1 - 2 / (κ + 1)) ^ 2 = 3 / 4 := by
    rw [hconst1, div_pow, hsq3]; norm_num
  have hratio : (κ + 1) / (κ - 1) = 2 / Real.sqrt 3 := by
    rw [hκ]
    have hden : 7 + 4 * Real.sqrt 3 - 1 ≠ 0 := by linarith
    field_simp [hden, hsqrt3_pos.ne']; nlinarith
  have hT2 : ((Polynomial.Chebyshev.T ℝ 2).eval ((κ + 1) / (κ - 1)))⁻¹ = 3 / 5 := by
    rw [hratio, Polynomial.Chebyshev.T_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, div_pow, hsq3]
    norm_num
  have hhyp2 : (1 - 2 / (Real.sqrt κ + 1)) ^ 2 = 1 / 3 := by
    rw [hsqrtκ]
    have hden : 2 + Real.sqrt 3 + 1 ≠ 0 := by positivity
    have hbase : 1 - 2 / (2 + Real.sqrt 3 + 1) = Real.sqrt 3 / 3 := by
      field_simp [hden]; nlinarith
    rw [hbase, div_pow, hsq3]; norm_num
  have hT4 : ((Polynomial.Chebyshev.T ℝ 4).eval ((κ + 1) / (κ - 1)))⁻¹ = 9 / 41 := by
    rw [hratio]
    have hm := Polynomial.Chebyshev.T_mul ℝ 2 2
    rw [show (2 : ℤ) * 2 = 4 by norm_num] at hm
    rw [hm, Polynomial.eval_comp, Polynomial.Chebyshev.T_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, div_pow, hsq3]
    norm_num
  have hcross : Real.sqrt (2 + 4 * gammaConst toyBeta 1) *
      ((Polynomial.Chebyshev.T ℝ 4).eval ((κ + 1) / (κ - 1)))⁻¹ <
      (1 - 2 / (κ + 1)) ^ 4 := by
    rw [hγ, hT4, hconst1]
    have hpow4 : (Real.sqrt 3 / 2) ^ 4 = 9 / 16 := by
      rw [div_pow, show (Real.sqrt 3) ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num
    rw [hpow4]
    have hsqrt_lt : Real.sqrt (2 + 4 * (1 / 3 : ℝ)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  exact ⟨hconst1, hconst2, hT2, hhyp2, by norm_num, by norm_num, hcross⟩

/-- Complete Section 5.1 toy LP convergence witness instantiating both `prop_constant_lower_bound`
and `theorem1_chebyshev` on `toyA, toyB, toyC, toyBeta` (`μ = L = 1, β = 4`), together with an
exact two-step finite-horizon annihilating stepsize schedule reaching `eqKKTSet` in two steps. -/
theorem toy_lp_convergence_witness :
    (∃ z_init : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      Sum.elim z_init.1 z_init.2 ∉ eqKKTSet toyC toyA toyB ∧
      let zT := primalDualIterNoProj toyC toyA toyB toyBeta
        (fun _ ↦ optConstStepsize toyBeta 1) z_init 2
      euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet toyC toyA toyB) =
        (3 / 4 : ℝ) * euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet toyC toyA toyB)) ∧
    (∀ z_init : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      let z₂ := primalDualIterNoProj toyC toyA toyB toyBeta
        (fun k ↦ if hk : k < 2 then chebStepsize 2 toyBeta 1 ⟨k, hk⟩ else 0) z_init 2
      euclidDist (Sum.elim z₂.1 z₂.2) (eqKKTSet toyC toyA toyB) ≤
        Real.sqrt (10 / 3) * (3 / 5) *
          euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet toyC toyA toyB) ∧
      euclidDist (Sum.elim z₂.1 z₂.2) (eqKKTSet toyC toyA toyB) ≤
        2 * Real.sqrt (10 / 3) * (1 / 3) *
          euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet toyC toyA toyB)) ∧
    (∀ z_init : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      let η_exact : ℕ → ℝ := fun k ↦
        if k = 0 then (2 + Real.sqrt 3)⁻¹ else (2 - Real.sqrt 3)⁻¹
      let z₂ := primalDualIterNoProj toyC toyA toyB toyBeta η_exact z_init 2
      euclidDist (Sum.elim z₂.1 z₂.2) (eqKKTSet toyC toyA toyB) = 0) := by
  have hβ_gt : 2 / (1 : ℝ) < toyBeta := by rw [show toyBeta = 4 from rfl]; norm_num
  obtain ⟨_, _, _, hκ_gt, hγ, _⟩ := toy_spectral_values
  obtain ⟨hconst1, hconst2, hT2, hhyp2, _, _, _⟩ := toy_rate_comparisons
  have hconst_part : ∃ z_init : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      Sum.elim z_init.1 z_init.2 ∉ eqKKTSet toyC toyA toyB ∧
      let zT := primalDualIterNoProj toyC toyA toyB toyBeta
        (fun _ ↦ optConstStepsize toyBeta 1) z_init 2
      euclidDist (Sum.elim zT.1 zT.2) (eqKKTSet toyC toyA toyB) =
        (3 / 4 : ℝ) * euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet toyC toyA toyB) := by
    obtain ⟨z_init, hnot, hT⟩ := prop_constant_lower_bound_worst_case (le_refl 1) (le_refl 1)
      zero_lt_one le_rfl hβ_gt toy_isFullSVD toy_svdSigma_mem rfl toy_mem_range_A toy_mem_range_AT
    refine ⟨z_init, hnot, ?_⟩
    have h2 := hT 2
    have hκ_eq : condNumberM toyBeta le_rfl le_rfl toySVD =
        eigPlus toyBeta 1 / eigMinus toyBeta 1 := rfl
    rw [← hκ_eq, hconst2] at h2
    exact h2
  have hcheb_part : ∀ z_init : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      let z₂ := primalDualIterNoProj toyC toyA toyB toyBeta
        (fun k ↦ if hk : k < 2 then chebStepsize 2 toyBeta 1 ⟨k, hk⟩ else 0) z_init 2
      euclidDist (Sum.elim z₂.1 z₂.2) (eqKKTSet toyC toyA toyB) ≤
        Real.sqrt (10 / 3) * (3 / 5) *
          euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet toyC toyA toyB) ∧
      euclidDist (Sum.elim z₂.1 z₂.2) (eqKKTSet toyC toyA toyB) ≤
        2 * Real.sqrt (10 / 3) * (1 / 3) *
          euclidDist (Sum.elim z_init.1 z_init.2) (eqKKTSet toyC toyA toyB) := fun z_init ↦ by
    have hthm := theorem1_chebyshev (by decide : 1 ≤ 2) (le_refl 1) (le_refl 1) zero_lt_one le_rfl
      hβ_gt toy_isFullSVD toy_svdSigma_mem toy_mem_range_A toy_mem_range_AT z_init
    have hκ_eq : condNumberM toyBeta le_rfl le_rfl toySVD =
        eigPlus toyBeta 1 / eigMinus toyBeta 1 := rfl
    have h24g : 2 + 4 * gammaConst toyBeta 1 = 10 / 3 := by rw [hγ]; norm_num
    have hT2' : ((Polynomial.Chebyshev.T ℝ ((2 : ℕ) : ℤ)).eval
        ((eigPlus toyBeta 1 / eigMinus toyBeta 1 + 1) /
          (eigPlus toyBeta 1 / eigMinus toyBeta 1 - 1)))⁻¹ = 3 / 5 := by
      rw [← hκ_eq]
      simpa using hT2
    have hhyp2' : (1 - 2 / (Real.sqrt (eigPlus toyBeta 1 / eigMinus toyBeta 1) + 1)) ^ 2 =
        1 / 3 := by
      rw [← hκ_eq]
      exact hhyp2
    rw [finHorizonChebBound_def] at hthm
    dsimp only at hthm
    rw [h24g, hT2', hhyp2'] at hthm
    exact hthm
  have hexact_part : ∀ z_init : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      let η_exact : ℕ → ℝ := fun k ↦
        if k = 0 then (2 + Real.sqrt 3)⁻¹ else (2 - Real.sqrt 3)⁻¹
      let z₂ := primalDualIterNoProj toyC toyA toyB toyBeta η_exact z_init 2
      euclidDist (Sum.elim z₂.1 z₂.2) (eqKKTSet toyC toyA toyB) = 0 := by
    intro z_init
    dsimp only
    set η_exact : ℕ → ℝ := fun k ↦ if k = 0 then (2 + Real.sqrt 3)⁻¹ else (2 - Real.sqrt 3)⁻¹
    have hsub := primalDualIterNoProj_sub_kkt (β := toyBeta) η_exact toy_isEqKKTSol z_init 2
    have hprod0 : orderedMatProd (fun t : Fin 2 ↦ 1 - η_exact t.1 • updateM toyA toyBeta) = 0 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hp_ne : (2 + Real.sqrt 3 : ℝ) ≠ 0 := by positivity
      have hm_ne : (2 - Real.sqrt 3 : ℝ) ≠ 0 := by
        have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      rw [orderedMatProd_succ, orderedMatProd_succ, orderedMatProd_zero, Matrix.mul_one,
        toyA_def, toyBeta_def]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [η_exact, updateM_def, Matrix.mul_apply, Fintype.sum_sum_type] <;>
        field_simp [hp_ne, hm_ne] <;> nlinarith
    rw [hprod0, Matrix.zero_mulVec] at hsub
    have hz_eq : Sum.elim (primalDualIterNoProj toyC toyA toyB toyBeta η_exact z_init 2).1
        (primalDualIterNoProj toyC toyA toyB toyBeta η_exact z_init 2).2 =
        Sum.elim toyXStar toyYStar := sub_eq_zero.mp hsub
    rw [hz_eq]
    refine le_antisymm ?_ (euclidDist_nonneg _ _)
    simpa using euclidDist_le_of_mem (z := Sum.elim toyXStar toyYStar)
      (sum_elim_mem_eqKKTSet_iff.mpr toy_isEqKKTSol)
  exact ⟨hconst_part, hcheb_part, hexact_part⟩

end ToyLPConvergenceWitness

end Papers.arxiv_2412_21068
