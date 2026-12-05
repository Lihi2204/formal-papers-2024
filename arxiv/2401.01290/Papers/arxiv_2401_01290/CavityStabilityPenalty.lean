module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2401_01290.ToyAndCGLModels
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Lid-Driven Cavity Pre-Projection, Matrix-Exponential Stability Penalty, and Joint Witness

This module formalizes the lid-driven cavity benchmark model reduction properties—localized
Gaussian momentum forcing, divergence-free subspace invariance under Proper Orthogonal
Decomposition (POD) pre-projection, normalized cavity trajectory error, the matrix-exponential
linearized reduced-order model, the stability-promoting Frobenius penalty, the spectral eigenvalue
bound and Hurwitz stability criterion, and the closed-form adjoint directional derivative with
respect to $A_r$—together with the joint intended-domain non-vacuity witness on the
three-dimensional toy model from Section 5 (and Sections 2–3) of
`manuscript.tex` (`arXiv:2401.01290v1`, Padovan, Vollmer, and
Bodony) under standard Lean axioms.

## Main declarations

- **Lid-driven cavity forcing, divergence-free POD pre-projection, and normalized error**:
  `cavityInputProfile`, `mul_podPreprojected_eq_zero`, `mul_petrovGalerkinDecoder_eq_zero`,
  `mul_petrovGalerkinProj_eq_zero`, `podPreprojection_divergenceFree`, `cavityRelativeError`,
  `cavityRelativeError_nonneg`, `cavityRelativeError_eq_zero_iff`.
- **Linearized ROM and matrix-exponential stability penalty**:
  `linearROMTrajectory`, `hasDerivAt_linearROMTrajectory`, `linearROMTrajectory_unique_on_Icc`,
  `stabilityPenalty`, `nitromStabilizedCost`, `sum_dotProduct_exp_single_eq_trace`,
  `sum_stabilityPenalty_single_eq_trace`, `dotProduct_exp_mulVec_le_trace`,
  `exp_two_mul_re_le_trace_exp`, `isHurwitzStable_of_trace_exp_lt_one`,
  `stabilityPenaltyAdjoint`, `hasDerivAt_stabilityPenaltyAdjoint`, `stabilityPenaltyGrad`,
  `hasDerivAt_stabilityPenalty`.
- **Joint intended-domain non-vacuity witness**:
  `exists_toy_model_oblique_nitrom_instance`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\eqref{eq:continuity}`, `\eqref{eq:Bw}`, `\eqref{eq:cavity_disc}`, POD divergence-free
    pre-projection (lines 649–694).
  - Linearized reduced-order ODE, matrix-exponential stability-promoting penalty, Frobenius norm
    spectral mechanism, and adjoint gradient wrt $A_r$ (lines 697–711).
  - `\eqref{eq:error_cavity}` normalized cavity trajectory error (lines 822–828).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Polynomial

namespace Papers.arxiv_2401_01290

/-! ### 1. Lid-Driven Cavity Forcing, POD Divergence-Free Pre-Projection, and Relative Error -/

section CavityPreProjection

/-- Spatially localized two-dimensional Gaussian momentum input profile
$B(x, y) = \exp(-5000 ((x - x_c)^2 + (y - y_c)^2))$ of the lid-driven cavity benchmark. -/
noncomputable def cavityInputProfile (xc yc x y : ℝ) : ℝ :=
  Real.exp (-5000 * ((x - xc) ^ 2 + (y - yc) ^ 2))

/-- Definitional expansion of `cavityInputProfile`. -/
theorem cavityInputProfile_def (xc yc x y : ℝ) :
    cavityInputProfile xc yc x y = Real.exp (-5000 * ((x - xc) ^ 2 + (y - yc) ^ 2)) := by rfl

/-- Strict positivity and unit upper bound of `cavityInputProfile`. -/
theorem cavityInputProfile_mem_Ioc (xc yc x y : ℝ) :
    0 < cavityInputProfile xc yc x y ∧ cavityInputProfile xc yc x y ≤ 1 := by
  rw [cavityInputProfile_def]
  have hnonpos : -5000 * ((x - xc) ^ 2 + (y - yc) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hnonpos⟩

@[simp, grind =] theorem cavityInputProfile_center (xc yc : ℝ) :
    cavityInputProfile xc yc xc yc = 1 := by simp [cavityInputProfile_def]

/-- Pre-projecting reduced basis columns inside a divergence-free POD basis `U` (`Ddiv * U = 0`)
preserves the discrete divergence-free constraint `Ddiv * (U * Φtilde) = 0`. -/
theorem mul_podPreprojected_eq_zero {k N Mpod r : Type*} [Fintype N] [Fintype Mpod]
    {Ddiv : Matrix k N ℝ} {U : Matrix N Mpod ℝ} (hU : Ddiv * U = 0)
    (Φtilde : Matrix Mpod r ℝ) : Ddiv * (U * Φtilde) = 0 := by
  rw [← Matrix.mul_assoc, hU, Matrix.zero_mul]

/-- If the trial basis `Φ` satisfies `Ddiv * Φ = 0`, the oblique Petrov–Galerkin decoder
`petrovGalerkinDecoder Φ Ψ` also satisfies `Ddiv * petrovGalerkinDecoder Φ Ψ = 0`. -/
theorem mul_petrovGalerkinDecoder_eq_zero {k N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
    {Ddiv : Matrix k N ℝ} {Φ : Matrix N r ℝ} (hΦ : Ddiv * Φ = 0) (Ψ : Matrix N r ℝ) :
    Ddiv * petrovGalerkinDecoder Φ Ψ = 0 := by
  rw [petrovGalerkinDecoder_def, ← Matrix.mul_assoc, hΦ, Matrix.zero_mul]

/-- If the trial basis `Φ` satisfies `Ddiv * Φ = 0`, the oblique Petrov–Galerkin projector
`petrovGalerkinProj Φ Ψ` maps every state into `ker Ddiv`. -/
theorem mul_petrovGalerkinProj_eq_zero {k N r : Type*} [Fintype N] [Fintype r] [DecidableEq r]
    {Ddiv : Matrix k N ℝ} {Φ : Matrix N r ℝ} (hΦ : Ddiv * Φ = 0) (Ψ : Matrix N r ℝ) :
    Ddiv * petrovGalerkinProj Φ Ψ = 0 := by
  rw [petrovGalerkinProj_def, ← Matrix.mul_assoc, mul_petrovGalerkinDecoder_eq_zero hΦ Ψ,
    Matrix.zero_mul]

/-- **Divergence-free subspace invariance under POD pre-projection**: for any discrete divergence
operator `Ddiv` and divergence-free POD basis `U` (`Ddiv * U = 0`), pre-projected bases
`Φ = U * Φtilde` and `Ψ = U * Ψtilde` are divergence-free and every decoded reduced state
`petrovGalerkinDecoder Φ Ψ *ᵥ z` is divergence-free. -/
theorem podPreprojection_divergenceFree {k N Mpod r : Type*} [Fintype N] [Fintype Mpod]
    [Fintype r] [DecidableEq r] {Ddiv : Matrix k N ℝ} {U : Matrix N Mpod ℝ}
    {Φ Ψ : Matrix N r ℝ} (hU : Ddiv * U = 0) (Φtilde Ψtilde : Matrix Mpod r ℝ)
    (hΦ : Φ = U * Φtilde) (hΨ : Ψ = U * Ψtilde) :
    Ddiv * Φ = 0 ∧ Ddiv * Ψ = 0 ∧
      (∀ z : r → ℝ, Ddiv *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ z) = 0) := by
  have hdΦ : Ddiv * Φ = 0 := hΦ ▸ mul_podPreprojected_eq_zero hU Φtilde
  have hdΨ : Ddiv * Ψ = 0 := hΨ ▸ mul_podPreprojected_eq_zero hU Ψtilde
  refine ⟨hdΦ, hdΨ, fun z ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, mul_petrovGalerkinDecoder_eq_zero hdΦ Ψ, Matrix.zero_mulVec]

/-- Energy-normalized relative state trajectory error
$e = \left(\sum_{i=0}^{N-1} \|q(t_i)\|_2^2\right)^{-1}
\sum_{i=0}^{N-1} \|q(t_i) - \hat{q}(t_i)\|_2^2$ for the lid-driven cavity benchmark. -/
noncomputable def cavityRelativeError {N_dim : Type*} [Fintype N_dim] {N : ℕ}
    (q qHat : ℝ → N_dim → ℝ) (times : Fin N → ℝ) : ℝ :=
  (1 / ∑ i : Fin N, dotProduct (q (times i)) (q (times i))) *
    ∑ i : Fin N, dotProduct (q (times i) - qHat (times i)) (q (times i) - qHat (times i))

/-- Definitional expansion of `cavityRelativeError`. -/
theorem cavityRelativeError_def {N_dim : Type*} [Fintype N_dim] {N : ℕ}
    (q qHat : ℝ → N_dim → ℝ) (times : Fin N → ℝ) :
    cavityRelativeError q qHat times =
      (1 / ∑ i : Fin N, dotProduct (q (times i)) (q (times i))) *
        ∑ i : Fin N,
          dotProduct (q (times i) - qHat (times i)) (q (times i) - qHat (times i)) := by rfl

/-- Nonnegativity of `cavityRelativeError` when ground-truth trajectory energy is positive. -/
theorem cavityRelativeError_nonneg {N_dim : Type*} [Fintype N_dim] {N : ℕ}
    {q : ℝ → N_dim → ℝ} (qHat : ℝ → N_dim → ℝ) {times : Fin N → ℝ}
    (hq : 0 < ∑ i : Fin N, dotProduct (q (times i)) (q (times i))) :
    0 ≤ cavityRelativeError q qHat times := by
  rw [cavityRelativeError_def]
  exact mul_nonneg (one_div_nonneg.mpr hq.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Exact zero-error characterization of `cavityRelativeError` under positive ground-truth
trajectory energy. -/
theorem cavityRelativeError_eq_zero_iff {N_dim : Type*} [Fintype N_dim] {N : ℕ}
    {q qHat : ℝ → N_dim → ℝ} {times : Fin N → ℝ}
    (hq : 0 < ∑ i : Fin N, dotProduct (q (times i)) (q (times i))) :
    cavityRelativeError q qHat times = 0 ↔ ∀ i : Fin N, qHat (times i) = q (times i) := by
  rw [cavityRelativeError_def]
  constructor
  · intro h i
    have hsum := (mul_eq_zero.mp h).resolve_left (one_div_ne_zero hq.ne')
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hsum i (Finset.mem_univ i)
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_self_nonneg ((q (times i) - qHat (times i)) k)).mp hi
    ext k
    linarith [show q (times i) k - qHat (times i) k = 0 from
      mul_self_eq_zero.mp (hc k (Finset.mem_univ k))]
  · intro h; simp [h]

end CavityPreProjection

/-! ### 2. Matrix-Exponential Linearized ROM, Stability Penalty, Spectral Bound & Adjoint -/

section StabilityPenalty

private noncomputable def matrixEntryCLM {r : Type*} [Fintype r] (i j : r) :
    Matrix r r ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma matrixEntryCLM_apply {r : Type*} [Fintype r] (i j : r)
    (M : Matrix r r ℝ) : matrixEntryCLM i j M = M i j := rfl

private lemma hasDerivAt_matrix_mulVec {r : Type*} [Fintype r]
    {M : ℝ → Matrix r r ℝ} {M' : Matrix r r ℝ} {z : ℝ → r → ℝ} {z' : r → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ M s *ᵥ z s) (M' *ᵥ z t + M t *ᵥ z') t := by
  classical
  rw [hasDerivAt_pi]
  have hz_pi := hasDerivAt_pi.mp hz
  intro i
  refine (HasDerivAt.fun_sum fun j _ ↦
    (((matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hM).mul (hz_pi j))).congr_deriv ?_
  simp [matrixEntryCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Closed-form matrix-exponential trajectory $\hat{z}_{\mathrm{lin}}(t) = e^{t A_r} z_0$ of the
unforced linearized reduced-order model $\dot{\hat{z}}_{\mathrm{lin}} = A_r \hat{z}_{\mathrm{lin}}$.
-/
noncomputable def linearROMTrajectory {r : Type*} [Fintype r] [DecidableEq r]
    (Ar : Matrix r r ℝ) (z₀ : r → ℝ) (t : ℝ) : r → ℝ :=
  NormedSpace.exp (t • Ar) *ᵥ z₀

/-- Definitional expansion of `linearROMTrajectory`. -/
theorem linearROMTrajectory_def {r : Type*} [Fintype r] [DecidableEq r]
    (Ar : Matrix r r ℝ) (z₀ : r → ℝ) (t : ℝ) :
    linearROMTrajectory Ar z₀ t = NormedSpace.exp (t • Ar) *ᵥ z₀ := by rfl

@[simp, grind =] theorem linearROMTrajectory_zero {r : Type*} [Fintype r] [DecidableEq r]
    (Ar : Matrix r r ℝ) (z₀ : r → ℝ) : linearROMTrajectory Ar z₀ 0 = z₀ := by
  simp [linearROMTrajectory_def]

/-- `linearROMTrajectory Ar z₀` solves $\frac{\mathrm{d}}{\mathrm{d}t} \hat{z}_{\mathrm{lin}}(t) =
A_r \hat{z}_{\mathrm{lin}}(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearROMTrajectory {r : Type*} [Fintype r] [DecidableEq r]
    (Ar : Matrix r r ℝ) (z₀ : r → ℝ) (t : ℝ) :
    HasDerivAt (linearROMTrajectory Ar z₀) (Ar *ᵥ linearROMTrajectory Ar z₀ t) t := by
  have h := hasDerivAt_matrix_mulVec (hasDerivAt_exp_smul_const' Ar t) (hasDerivAt_const t z₀)
  rw [show linearROMTrajectory Ar z₀ = fun s ↦ NormedSpace.exp (s • Ar) *ᵥ z₀ from
    funext (linearROMTrajectory_def Ar z₀)]
  exact h.congr_deriv (by simp [Matrix.mulVec_mulVec])

/-- Uniqueness of the linearized reduced-order ODE solution on `[0, tf]`. -/
theorem linearROMTrajectory_unique_on_Icc {r : Type*} [Fintype r] [DecidableEq r]
    {Ar : Matrix r r ℝ} {z₀ : r → ℝ} {tf : ℝ} {z : ℝ → r → ℝ}
    (hz0 : z 0 = z₀) (hz : ∀ t ∈ Set.Icc 0 tf, HasDerivAt z (Ar *ᵥ z t) t) :
    ∀ t ∈ Set.Icc 0 tf, z t = linearROMTrajectory Ar z₀ t := by
  let g : ℝ → r → ℝ := fun s ↦ NormedSpace.exp ((-s) • Ar) *ᵥ z s
  have hg0 : g 0 = z₀ := by simp [g, hz0]
  have hg_deriv : ∀ s ∈ Set.Icc 0 tf, HasDerivAt g 0 s := fun s hs ↦ by
    have hneg : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • Ar))
        (-(NormedSpace.exp ((-s) • Ar) * Ar)) s := by
      simpa [neg_smul, smul_neg, Matrix.mul_neg] using hasDerivAt_exp_smul_const (-Ar) s
    refine (hasDerivAt_matrix_mulVec hneg (hz s hs)).congr_deriv ?_
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  intro t ht
  have hgt : g t = z₀ := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hg0
    · ext i
      have hgi : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun u ↦ g u i) 0 s := fun s hs ↦
        (hasDerivAt_pi.mp (hg_deriv s ⟨hs.1, hs.2.trans ht.2⟩)) i
      have hcont : ContinuousOn (fun u ↦ g u i) (Set.Icc 0 t) := fun s hs ↦
        (hgi s hs).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun u ↦ g u i) (fun _ ↦ 0) ht_pos hcont
        fun s hs ↦ hgi s ⟨hs.1.le, hs.2.le⟩
      have hc' := hc.symm
      rw [sub_zero, div_eq_zero_iff] at hc'
      have hsub : g t i - g 0 i = 0 := hc'.resolve_right ht_pos.ne'
      rw [← hg0]; linarith
  have hexp_inv : NormedSpace.exp (t • Ar) * NormedSpace.exp ((-t) • Ar) = 1 := by
    have hcomm : Commute (t • Ar) ((-t) • Ar) := by simp [Commute, SemiconjBy, smul_smul]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
  calc z t = (NormedSpace.exp (t • Ar) * NormedSpace.exp ((-t) • Ar)) *ᵥ z t := by
        rw [hexp_inv, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • Ar) *ᵥ g t := (Matrix.mulVec_mulVec _ _ _).symm
    _ = linearROMTrajectory Ar z₀ t := by rw [hgt, linearROMTrajectory_def]

/-- Matrix-exponential stability-promoting penalty
$\mu \|\hat{z}_{\mathrm{lin}}(t_f)\|_2^2 = \mu \|e^{t_f A_r} z_0\|_2^2$. -/
noncomputable def stabilityPenalty {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) : ℝ :=
  μ * dotProduct (NormedSpace.exp (tf • Ar) *ᵥ z₀) (NormedSpace.exp (tf • Ar) *ᵥ z₀)

/-- Definitional expansion of `stabilityPenalty`. -/
theorem stabilityPenalty_def {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) :
    stabilityPenalty μ tf Ar z₀ =
      μ * dotProduct (NormedSpace.exp (tf • Ar) *ᵥ z₀) (NormedSpace.exp (tf • Ar) *ᵥ z₀) := by rfl

/-- Stabilized NiTROM objective $\widetilde{J} = J_{\mathrm{NiTROM}} + \mu \|e^{t_f A_r} z_0\|_2^2$.
-/
noncomputable def nitromStabilizedCost {r : Type*} [Fintype r] [DecidableEq r]
    (J μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) : ℝ :=
  J + stabilityPenalty μ tf Ar z₀

/-- Definitional expansion of `nitromStabilizedCost`. -/
theorem nitromStabilizedCost_def {r : Type*} [Fintype r] [DecidableEq r]
    (J μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) :
    nitromStabilizedCost J μ tf Ar z₀ = J + stabilityPenalty μ tf Ar z₀ := by rfl

/-- Exact basis-sum Frobenius norm identity: summing $\|e^{t_f A_r} e_k\|_2^2$ over the standard
orthonormal basis $e_k$ equals $\mathrm{tr}((e^{t_f A_r})^{\mathsf{T}} e^{t_f A_r}) =
\|e^{t_f A_r}\|_F^2$. -/
theorem sum_dotProduct_exp_single_eq_trace {r : Type*} [Fintype r] [DecidableEq r]
    (tf : ℝ) (Ar : Matrix r r ℝ) :
    (∑ k : r, dotProduct (NormedSpace.exp (tf • Ar) *ᵥ Pi.single k 1)
      (NormedSpace.exp (tf • Ar) *ᵥ Pi.single k 1)) =
      ((NormedSpace.exp (tf • Ar))ᵀ * NormedSpace.exp (tf • Ar)).trace := by
  simp only [Matrix.mulVec_single_one, dotProduct, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.col_apply]

/-- Orthonormal basis sum of `stabilityPenalty` equals $\mu \|e^{t_f A_r}\|_F^2$. -/
theorem sum_stabilityPenalty_single_eq_trace {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) :
    (∑ k : r, stabilityPenalty μ tf Ar (Pi.single k 1)) =
      μ * ((NormedSpace.exp (tf • Ar))ᵀ * NormedSpace.exp (tf • Ar)).trace := by
  simp only [stabilityPenalty_def, ← Finset.mul_sum, sum_dotProduct_exp_single_eq_trace]

/-- Cauchy–Schwarz bound $\|e^{t_f A_r} z_0\|_2^2 \le
\mathrm{tr}((e^{t_f A_r})^{\mathsf{T}} e^{t_f A_r}) \|z_0\|_2^2$. -/
theorem dotProduct_exp_mulVec_le_trace {r : Type*} [Fintype r] [DecidableEq r]
    (tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) :
    dotProduct (NormedSpace.exp (tf • Ar) *ᵥ z₀) (NormedSpace.exp (tf • Ar) *ᵥ z₀) ≤
      ((NormedSpace.exp (tf • Ar))ᵀ * NormedSpace.exp (tf • Ar)).trace * dotProduct z₀ z₀ := by
  let E := NormedSpace.exp (tf • Ar)
  have hrow : ∀ i : r, ((E *ᵥ z₀) i) ^ 2 ≤ (∑ j : r, E i j ^ 2) * ∑ j : r, z₀ j ^ 2 := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) z₀
  calc dotProduct (E *ᵥ z₀) (E *ᵥ z₀)
      = ∑ i : r, ((E *ᵥ z₀) i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : r, (∑ j : r, E i j ^ 2) * ∑ j : r, z₀ j ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : r, ∑ j : r, E i j ^ 2) * ∑ j : r, z₀ j ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = (Eᵀ * E).trace * dotProduct z₀ z₀ := by
        rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, dotProduct, sq]

private lemma map_ofReal_pow {r : Type*} [Fintype r] [DecidableEq r]
    (B : Matrix r r ℝ) (k : ℕ) :
    (B ^ k).map (algebraMap ℝ ℂ) = (B.map (algebraMap ℝ ℂ)) ^ k := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply]

/-- **Spectral Frobenius bound for the matrix exponential**: for every complex eigenvalue $\lambda$
of $A_r$ (`aeval lam Ar.charpoly = 0`), $e^{2 t_f \mathrm{Re}\,\lambda} \le
\mathrm{tr}((e^{t_f A_r})^{\mathsf{T}} e^{t_f A_r})$. -/
theorem exp_two_mul_re_le_trace_exp {r : Type*} [Fintype r] [DecidableEq r]
    (tf : ℝ) (Ar : Matrix r r ℝ) {lam : ℂ} (hlam : aeval lam Ar.charpoly = 0) :
    Real.exp (2 * tf * lam.re) ≤
      ((NormedSpace.exp (tf • Ar))ᵀ * NormedSpace.exp (tf • Ar)).trace := by
  have haeval : aeval lam Ar.charpoly = (Ar.map (algebraMap ℝ ℂ)).charpoly.eval lam := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hlam
  obtain ⟨v, hv, hmv0⟩ := hlam
  have heig : (Ar.map (algebraMap ℝ ℂ)) *ᵥ v = lam • v := by
    ext i
    have hi := congrFun hmv0 i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero] at hi
    simpa [Matrix.mulVec_diagonal] using hi.symm
  let B : Matrix r r ℝ := tf • Ar
  let Bc : Matrix r r ℂ := B.map (algebraMap ℝ ℂ)
  have hBc_eig : Bc *ᵥ v = ((tf : ℂ) * lam) • v := by
    ext i
    have hi := congrArg ((tf : ℂ) * ·) (congrFun heig i)
    simp only [Bc, B, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Matrix.mulVec, dotProduct,
      Pi.smul_apply, Finset.mul_sum] at hi ⊢
    refine (Finset.sum_congr rfl fun j _ ↦ by ring).trans (hi.trans (by ring))
  have hpow_eig : ∀ k : ℕ, (Bc ^ k) *ᵥ v = (((tf : ℂ) * lam) ^ k) • v := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBc_eig, smul_smul,
          pow_succ, mul_comm]
  let E : Matrix r r ℝ := NormedSpace.exp B
  have hE_eig : ∀ i : r, (∑ j : r, (E i j : ℂ) * v j) = Complex.exp ((tf : ℂ) * lam) * v i := by
    intro i
    let φ : Matrix r r ℝ →L[ℝ] ℂ :=
      ∑ j : r, ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp (matrixEntryCLM i j)) (v j)
    have hφ_apply : ∀ M : Matrix r r ℝ, φ M = ∑ j : r, (M i j : ℂ) * v j := fun M ↦ by simp [φ]
    have hseries_B : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (B ^ k)) E :=
      NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) B
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact Metric.mem_eball.mpr (edist_lt_top _ _))
    have h1 : HasSum (fun k : ℕ ↦ φ (((k.factorial : ℝ)⁻¹) • (B ^ k))) (φ E) :=
      hseries_B.map φ φ.continuous
    have hterm : ∀ k : ℕ, φ (((k.factorial : ℝ)⁻¹) • (B ^ k)) =
        (((k.factorial : ℂ)⁻¹) * ((tf : ℂ) * lam) ^ k) * v i := fun k ↦ by
      rw [map_smul, hφ_apply]
      have hk := congrFun (hpow_eig k) i
      rw [← map_ofReal_pow B k] at hk
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
        Complex.real_smul, mul_one, Pi.smul_apply, smul_eq_mul] at hk
      rw [hk]; simp [Complex.real_smul, mul_assoc]
    simp_rw [hterm] at h1
    have h2 : HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) * ((tf : ℂ) * lam) ^ k) * v i)
        (Complex.exp ((tf : ℂ) * lam) * v i) := by
      rw [Complex.exp_eq_exp_ℂ]
      have hsc := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℂ) ((tf : ℂ) * lam)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact Metric.mem_eball.mpr (edist_lt_top _ _))
      simpa only [smul_eq_mul] using hsc.mul_right (v i)
    rw [← hφ_apply E]; exact h1.unique h2
  have hv_pos : 0 < ∑ j : r, Complex.normSq (v j) := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (v j))
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
  have hrow_cs : ∀ i : r,
      Real.exp (2 * tf * lam.re) * Complex.normSq (v i) ≤
        (∑ j : r, E i j ^ 2) * ∑ j : r, Complex.normSq (v j) := fun i ↦ by
    have hexp_sq : Complex.normSq (Complex.exp ((tf : ℂ) * lam) * v i) =
        Real.exp (2 * tf * lam.re) * Complex.normSq (v i) := by
      rw [map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have hre : ((tf : ℂ) * lam).re = tf * lam.re := by simp
      rw [hre, sq, ← Real.exp_add]; ring_nf
    rw [← hexp_sq, ← hE_eig i, Complex.normSq_apply]
    have hre_sum : (∑ j : r, (E i j : ℂ) * v j).re = ∑ j : r, E i j * (v j).re := by simp
    have him_sum : (∑ j : r, (E i j : ℂ) * v j).im = ∑ j : r, E i j * (v j).im := by simp
    rw [hre_sum, him_sum, ← sq, ← sq]
    have hcs_re := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) (fun j ↦ (v j).re)
    have hcs_im := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E i j) (fun j ↦ (v j).im)
    calc (∑ j : r, E i j * (v j).re) ^ 2 + (∑ j : r, E i j * (v j).im) ^ 2
        ≤ (∑ j : r, E i j ^ 2) * (∑ j : r, (v j).re ^ 2) +
            (∑ j : r, E i j ^ 2) * (∑ j : r, (v j).im ^ 2) := add_le_add hcs_re hcs_im
      _ = (∑ j : r, E i j ^ 2) * ∑ j : r, ((v j).re ^ 2 + (v j).im ^ 2) := by
            rw [← mul_add, Finset.sum_add_distrib]
      _ = (∑ j : r, E i j ^ 2) * ∑ j : r, Complex.normSq (v j) := by
            simp [Complex.normSq_apply, sq]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow_cs i
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have htr : (∑ i : r, ∑ j : r, E i j ^ 2) = (Eᵀ * E).trace := by
    rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [htr] at hsum
  exact le_of_mul_le_mul_right hsum hv_pos

/-- **Hurwitz stability from the matrix-exponential Frobenius penalty**: if $t_f > 0$ and
$\|e^{t_f A_r}\|_F^2 = \mathrm{tr}((e^{t_f A_r})^{\mathsf{T}} e^{t_f A_r}) < 1$, then $A_r$
is strictly Hurwitz stable (`Ar.IsHurwitzStable`). -/
theorem isHurwitzStable_of_trace_exp_lt_one {r : Type*} [Fintype r] [DecidableEq r]
    {tf : ℝ} (htf : 0 < tf) {Ar : Matrix r r ℝ}
    (htr : ((NormedSpace.exp (tf • Ar))ᵀ * NormedSpace.exp (tf • Ar)).trace < 1) :
    Ar.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro lam hlam
  have hlt : Real.exp (2 * tf * lam.re) < Real.exp 0 := by
    simpa only [Real.exp_zero] using (exp_two_mul_re_le_trace_exp tf Ar hlam).trans_lt htr
  have hprod : 2 * tf * lam.re < 0 := Real.exp_lt_exp.mp hlt
  nlinarith

/-- Backward linearized adjoint state
$\lambda_{\mathrm{lin}}(t) = 2 \mu e^{(t_f - t) A_r^{\mathsf{T}}} e^{t_f A_r} z_0$ associated with
`stabilityPenalty`. -/
noncomputable def stabilityPenaltyAdjoint {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) (t : ℝ) : r → ℝ :=
  (2 * μ) • (NormedSpace.exp ((tf - t) • Arᵀ) *ᵥ (NormedSpace.exp (tf • Ar) *ᵥ z₀))

/-- Definitional expansion of `stabilityPenaltyAdjoint`. -/
theorem stabilityPenaltyAdjoint_def {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) (t : ℝ) :
    stabilityPenaltyAdjoint μ tf Ar z₀ t =
      (2 * μ) • (NormedSpace.exp ((tf - t) • Arᵀ) *ᵥ (NormedSpace.exp (tf • Ar) *ᵥ z₀)) := by rfl

@[simp, grind =] theorem stabilityPenaltyAdjoint_terminal {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) :
    stabilityPenaltyAdjoint μ tf Ar z₀ tf = (2 * μ) • linearROMTrajectory Ar z₀ tf := by
  simp [stabilityPenaltyAdjoint_def, linearROMTrajectory_def]

/-- `stabilityPenaltyAdjoint` solves the backward adjoint ODE
$-\frac{\mathrm{d}\lambda_{\mathrm{lin}}}{\mathrm{d}t} = A_r^{\mathsf{T}} \lambda_{\mathrm{lin}}$.
-/
theorem hasDerivAt_stabilityPenaltyAdjoint {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) (t : ℝ) :
    HasDerivAt (stabilityPenaltyAdjoint μ tf Ar z₀)
      (-(Arᵀ *ᵥ stabilityPenaltyAdjoint μ tf Ar z₀ t)) t := by
  let zf := NormedSpace.exp (tf • Ar) *ᵥ z₀
  have hshift : HasDerivAt (fun s : ℝ ↦ tf - s) (0 - 1 : ℝ) t :=
    (hasDerivAt_const t tf).sub (hasDerivAt_id t)
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((tf - s) • Arᵀ))
      ((0 - 1 : ℝ) • (Arᵀ * NormedSpace.exp ((tf - t) • Arᵀ))) t :=
    (hasDerivAt_exp_smul_const' Arᵀ (tf - t)).scomp t hshift
  have hmv := (hasDerivAt_matrix_mulVec hexp (hasDerivAt_const t zf)).const_smul (2 * μ)
  rw [show stabilityPenaltyAdjoint μ tf Ar z₀ =
      ((2 * μ) • fun s ↦ NormedSpace.exp ((tf - s) • Arᵀ) *ᵥ zf) from
    funext (stabilityPenaltyAdjoint_def μ tf Ar z₀)]
  refine hmv.congr_deriv ?_
  simp only [zf, zero_sub, neg_one_smul, Matrix.mulVec_zero, add_zero, Matrix.neg_mulVec,
    smul_neg, ← Matrix.mulVec_mulVec, Pi.smul_apply, Matrix.mulVec_smul]

/-- Closed-form Euclidean gradient $\nabla_{A_r} (\mu \|e^{t_f A_r} z_0\|_2^2) =
\int_0^{t_f} \lambda_{\mathrm{lin}}(t) \hat{z}_{\mathrm{lin}}(t)^{\mathsf{T}} \,\mathrm{d}t$ of
`stabilityPenalty` with respect to $A_r$. -/
noncomputable def stabilityPenaltyGrad {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) : Matrix r r ℝ :=
  ∫ t in (0 : ℝ)..tf,
    Matrix.vecMulVec (stabilityPenaltyAdjoint μ tf Ar z₀ t) (NormedSpace.exp (t • Ar) *ᵥ z₀)

/-- Definitional expansion of `stabilityPenaltyGrad`. -/
theorem stabilityPenaltyGrad_def {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar : Matrix r r ℝ) (z₀ : r → ℝ) :
    stabilityPenaltyGrad μ tf Ar z₀ = ∫ t in (0 : ℝ)..tf,
      Matrix.vecMulVec (stabilityPenaltyAdjoint μ tf Ar z₀ t)
        (NormedSpace.exp (t • Ar) *ᵥ z₀) := by rfl

/-- **Closed-form adjoint directional derivative of `stabilityPenalty` with respect to $A_r$**:
for any horizon $t_f \in \mathbb{R}$ and perturbation $\Delta A \in \mathbb{R}^{r \times r}$,
$\left.\frac{\mathrm{d}}{\mathrm{d}s}\right|_{s=0} \mu \|e^{t_f (A_r + s \Delta A)} z_0\|_2^2 =
\mathrm{tr}((\nabla_{A_r} \text{penalty})^{\mathsf{T}} \Delta A)$. -/
theorem hasDerivAt_stabilityPenalty {r : Type*} [Fintype r] [DecidableEq r]
    (μ tf : ℝ) (Ar ΔA : Matrix r r ℝ) (z₀ : r → ℝ) :
    HasDerivAt (fun s : ℝ ↦ stabilityPenalty μ tf (Ar + s • ΔA) z₀)
      (((stabilityPenaltyGrad μ tf Ar z₀)ᵀ * ΔA).trace) 0 := by
  let _ : NormedAlgebra ℚ (Matrix r r ℝ) := TauCeti.normedAlgebraRatOfReal
  let E : ℝ → Matrix r r ℝ := fun s ↦ NormedSpace.exp (tf • (Ar + s • ΔA))
  let dE : Matrix r r ℝ := TauCeti.expFDeriv ℝ (tf • Ar) (tf • ΔA)
  have hline : HasDerivAt (fun s : ℝ ↦ tf • Ar + s • (tf • ΔA)) (tf • ΔA) 0 :=
    ((hasDerivAt_const (0 : ℝ) (tf • Ar)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (tf • ΔA))).congr_deriv (by simp)
  have hE : HasDerivAt E dE 0 := by
    have hcomp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (tf • Ar)).comp_hasDerivAt_of_eq 0 hline
      (by simp)
    refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv rfl
    simp [E, smul_add, smul_comm tf s ΔA]
  have hEz : HasDerivAt (fun s : ℝ ↦ E s *ᵥ z₀) (dE *ᵥ z₀) 0 :=
    (hasDerivAt_matrix_mulVec hE (hasDerivAt_const (0 : ℝ) z₀)).congr_deriv (by simp)
  have hEz_pi := hasDerivAt_pi.mp hEz
  have hpen : HasDerivAt (fun s : ℝ ↦ stabilityPenalty μ tf (Ar + s • ΔA) z₀)
      (dotProduct ((2 * μ) • (E 0 *ᵥ z₀)) (dE *ᵥ z₀)) 0 := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : r, (E s *ᵥ z₀) i * (E s *ᵥ z₀) i)
        (∑ i : r, ((dE *ᵥ z₀) i * (E 0 *ᵥ z₀) i + (E 0 *ᵥ z₀) i * (dE *ᵥ z₀) i)) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (hEz_pi i).mul (hEz_pi i)
    refine (hsum.const_mul μ).congr_deriv ?_
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine hpen.congr_deriv ?_
  let w : r → ℝ := (2 * μ) • (NormedSpace.exp (tf • Ar) *ᵥ z₀)
  have hw : (2 * μ) • (E 0 *ᵥ z₀) = w := by simp [E, w]
  rw [hw]
  let L : Matrix r r ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ dotProduct w (M *ᵥ z₀)
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hdE_eq : dE = ∫ u in (0 : ℝ)..1,
      NormedSpace.exp ((1 - u) • (tf • Ar)) * (tf • ΔA) * NormedSpace.exp (u • (tf • Ar)) :=
    TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (tf • Ar) (tf • ΔA)
  change L dE = ((stabilityPenaltyGrad μ tf Ar z₀)ᵀ * ΔA).trace
  rw [hdE_eq, ← L.intervalIntegral_comp_comm
    (TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul (tf • Ar) (tf • ΔA) (tf • Ar))]
  let g : ℝ → ℝ := fun t ↦
    dotProduct (stabilityPenaltyAdjoint μ tf Ar z₀ t) (ΔA *ᵥ (NormedSpace.exp (t • Ar) *ᵥ z₀))
  have hintegrand : ∀ u : ℝ,
      L (NormedSpace.exp ((1 - u) • (tf • Ar)) * (tf • ΔA) * NormedSpace.exp (u • (tf • Ar))) =
        tf * g (u * tf) := fun u ↦ by
    change dotProduct w
      ((NormedSpace.exp ((1 - u) • (tf • Ar)) * (tf • ΔA) * NormedSpace.exp (u • (tf • Ar))) *ᵥ
        z₀) = tf * g (u * tf)
    have hsmul1 : (1 - u) • (tf • Ar) = (tf - u * tf) • Ar := by rw [smul_smul]; ring_nf
    have hsmul2 : u • (tf • Ar) = (u * tf) • Ar := smul_smul u tf Ar
    rw [hsmul1, hsmul2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.exp_transpose]
    congr 1
    simp only [g, stabilityPenaltyAdjoint_def, w, Matrix.mulVec_smul, Matrix.transpose_smul]
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_const_mul]
  have hchange : tf * (∫ u in (0 : ℝ)..1, g (u * tf)) = ∫ t in (0 : ℝ)..tf, g t := by
    by_cases htf0 : tf = 0
    · subst htf0; simp
    · rw [intervalIntegral.integral_comp_mul_right g htf0]
      simp [smul_eq_mul, mul_inv_cancel_left₀ htf0]
  rw [hchange]
  let trCLM : Matrix r r ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun G ↦ (Gᵀ * ΔA).trace
        map_add' := fun G₁ G₂ ↦ by rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c G ↦ by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }
  have hF_cont : Continuous (fun t : ℝ ↦
      Matrix.vecMulVec (stabilityPenaltyAdjoint μ tf Ar z₀ t)
        (NormedSpace.exp (t • Ar) *ᵥ z₀)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.vecMulVec_apply, stabilityPenaltyAdjoint_def, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    have h1 : Continuous (fun t : ℝ ↦ NormedSpace.exp ((tf - t) • Arᵀ)) :=
      NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
    have h2 : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • Ar)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have _ : ∀ a b : r, Continuous (fun t : ℝ ↦ (NormedSpace.exp ((tf - t) • Arᵀ)) a b) :=
      fun a b ↦ (matrixEntryCLM a b).continuous.comp h1
    have _ : ∀ a b : r, Continuous (fun t : ℝ ↦ (NormedSpace.exp (t • Ar)) a b) :=
      fun a b ↦ (matrixEntryCLM a b).continuous.comp h2
    fun_prop
  have htr_pt : ∀ t : ℝ, g t = trCLM (Matrix.vecMulVec (stabilityPenaltyAdjoint μ tf Ar z₀ t)
      (NormedSpace.exp (t • Ar) *ᵥ z₀)) := fun t ↦ by
    change dotProduct (stabilityPenaltyAdjoint μ tf Ar z₀ t)
        (ΔA *ᵥ (NormedSpace.exp (t • Ar) *ᵥ z₀)) =
      ((Matrix.vecMulVec (stabilityPenaltyAdjoint μ tf Ar z₀ t)
        (NormedSpace.exp (t • Ar) *ᵥ z₀))ᵀ * ΔA).trace
    generalize stabilityPenaltyAdjoint μ tf Ar z₀ t = a, NormedSpace.exp (t • Ar) *ᵥ z₀ = b
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [htr_pt]
  rw [trCLM.intervalIntegral_comp_comm (hF_cont.intervalIntegrable 0 tf),
    ← stabilityPenaltyGrad_def]
  rfl

end StabilityPenalty

/-! ### 3. Joint Intended-Domain Non-Vacuity Theorem -/

section JointNonVacuity

/-- **Joint intended-domain non-vacuity theorem**: on the three-dimensional nonlinear toy model
($n = 3$, $r = 2$) with step input $u = 1 / 10 \in [0.01, 0.25)$, there exist genuinely oblique
Stiefel bases $\Phi, \Psi \in \mathrm{St}(3, 2)$ ($\Phi \neq \Psi$ and $\mathbb{P} = \Phi
(\Psi^{\mathsf{T}} \Phi)^{-1} \Psi^{\mathsf{T}}$ non-symmetric), a Hurwitz-stable reduced generator
$A_r \in \mathbb{R}^{2 \times 2}$ satisfying $\|e^{A_r}\|_F^2 < 1$, and a nontrivial orthogonal
basis rotation $R \neq I_2$ simultaneously realizing Hurwitz equilibrium stability, step-response
state and output boundedness, biorthogonality, and non-degenerate Grassmannian cost invariance. -/
theorem exists_toy_model_oblique_nitrom_instance :
    let u : ℝ := 1 / 10
    u ∈ Set.Ico (0.01 : ℝ) (0.25 : ℝ) ∧
      toyModelDrift (toyModelEquilibrium u) u = 0 ∧
      (toyModelJacobian (toyModelEquilibrium u)).IsHurwitzStable ∧
      (∃ B : ℝ, ∀ t ≥ 0, ‖toyModelStepResponse u t‖ ≤ B) ∧
      (∃ B : ℝ, ∀ t ≥ 0, |toyModelOutput (toyModelStepResponse u t)| ≤ B) ∧
      ∃ (Φ Ψ : Matrix (Fin 3) (Fin 2) ℝ) (Ar R : Matrix (Fin 2) (Fin 2) ℝ),
        Φ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
        Ψ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
        Φ ≠ Ψ ∧
        IsUnit (Ψᵀ * Φ) ∧
        ¬ (petrovGalerkinProj Φ Ψ).IsSymm ∧
        Matrix.IsBiorthogonalPair (petrovGalerkinDecoder Φ Ψ) Ψ ∧
        ((NormedSpace.exp ((1 : ℝ) • Ar))ᵀ * NormedSpace.exp ((1 : ℝ) • Ar)).trace < 1 ∧
        Ar.IsHurwitzStable ∧
        IsUnit R ∧ Φ * R ≠ Φ ∧
        petrovGalerkinDecoder (Φ * R) Ψ = petrovGalerkinDecoder Φ Ψ ∧
        ∀ (h : (Fin 3 → ℝ) → (Fin 1 → ℝ)) (y : ℝ → Fin 1 → ℝ) (zHat : ℝ → Fin 2 → ℝ)
          {N : ℕ} (times : Fin N → ℝ),
          nitromCost (Φ * R) Ψ h y zHat times = nitromCost Φ Ψ h y zHat times := by
  intro u
  have hu_mem : u ∈ Set.Ico (0.01 : ℝ) (0.25 : ℝ) := by simp [u]; norm_num
  have hu_lt : u < 1 / 4 := by simp [u]; norm_num
  have hu_eq : toyModelDrift (toyModelEquilibrium u) u = 0 :=
    toyModelDrift_toyModelEquilibrium (by simp [u]) (by simp [u])
  have hu_hurwitz : (toyModelJacobian (toyModelEquilibrium u)).IsHurwitzStable :=
    (isHurwitzStable_toyModelJacobian_equilibrium_iff u).mpr hu_lt
  refine ⟨hu_mem, hu_eq, hu_hurwitz, (bdd_toyModelStepResponse_iff u).mpr hu_lt,
    (bdd_toyModelOutput_stepResponse_iff u).mpr hu_lt, ?_⟩
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let Ψ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3 / 5, 0], ![0, 1], ![4 / 5, 0]]
  let Ar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, -2]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  have hΦ : Φ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.stiefelMatrixSet_def, Set.mem_ofPred_eq, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hΨ : Ψ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.stiefelMatrixSet_def, Set.mem_ofPred_eq, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j
    · simp [Ψ, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
    · simp [Ψ, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Ψ, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Ψ, Matrix.mul_apply, Fin.sum_univ_three]
  have hΦΨ_ne : Φ ≠ Ψ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h
    simp [Φ, Ψ] at h00; norm_num at h00
  have hprod : Ψᵀ * Φ = Matrix.of ![![3 / 5, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, Ψ, Matrix.mul_apply, Fin.sum_univ_three]
  have hM : IsUnit (Ψᵀ * Φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hprod, Matrix.det_fin_two]; norm_num
  have hinv : (Ψᵀ * Φ)⁻¹ = Matrix.of ![![5 / 3, 0], ![0, 1]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hprod]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hnot_symm : ¬ (petrovGalerkinProj Φ Ψ).IsSymm := by
    intro hsymm
    have h02 : (petrovGalerkinProj Φ Ψ) 2 0 = (petrovGalerkinProj Φ Ψ) 0 2 :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) hsymm
    rw [petrovGalerkinProj_eq_mul, hinv] at h02
    simp [Φ, Ψ, Matrix.mul_apply, Fin.sum_univ_two] at h02; norm_num at h02
  have htr_lt : ((NormedSpace.exp ((1 : ℝ) • Ar))ᵀ * NormedSpace.exp ((1 : ℝ) • Ar)).trace < 1 := by
    rw [one_smul]
    have hexp_diag : NormedSpace.exp Ar = Matrix.diagonal ![Real.exp (-1), Real.exp (-2)] := by
      rw [show Ar = Matrix.diagonal ![-1, -2] from rfl, Matrix.exp_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
    rw [hexp_diag]
    have htr_val : ((Matrix.diagonal ![Real.exp (-1), Real.exp (-2)])ᵀ *
        Matrix.diagonal ![Real.exp (-1), Real.exp (-2)]).trace =
        Real.exp (-2) + Real.exp (-4) := by
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace,
        Matrix.diag_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← Real.exp_add]
      norm_num
    rw [htr_val]
    have hm2 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have hm4 : Real.exp (-4) ≤ 1 / 5 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
    linarith
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [R]
  have hΦR_ne : Φ * R ≠ Φ := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) h
    simp [Φ, R, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨Φ, Ψ, Ar, R, hΦ, hΨ, hΦΨ_ne, hM, hnot_symm,
    isBiorthogonalPair_petrovGalerkinDecoder hM, htr_lt,
    isHurwitzStable_of_trace_exp_lt_one zero_lt_one htr_lt, hR_unit, hΦR_ne,
    petrovGalerkinDecoder_mul_right hM hR_unit,
    fun h y zHat _ times ↦ nitromCost_mul_right hM hR_unit h y zHat times⟩

end JointNonVacuity

end Papers.arxiv_2401_01290
