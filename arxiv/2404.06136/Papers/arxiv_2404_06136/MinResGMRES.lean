module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Robin Sieber, Efe Balta,
   Dominic Liao-McPherson, John Lygeros, "Inexact Policy Iteration Methods for Large-Scale
   Markov Decision Processes", arXiv:2404.06136, https://arxiv.org/abs/2404.06136. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2404_06136.Defs
public import Papers.arxiv_2404_06136.MatrixSpectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Minimal Residual Method and GMRES Policy Evaluation Contraction

This module formalizes Section 4.2.3 (minimal residual method and positive definiteness of
`H^{π,γ}`) and Section 4.2.4 (GMRES Krylov/Arnoldi formulation and general, ergodic, and regular
MDP convergence rates) of Matilde Gargiani, Robin Sieber, Efe Balta, Dominic Liao-McPherson, and
John Lygeros, *Inexact Policy Iteration Methods for Large-Scale Markov Decision Processes*
(`arXiv:2404.06136v1`), under standard Lean axioms.

## Main declarations

- `DiscountedMDP.policySymmPart`, `DiscountedMDP.policyJacobianSymmPart`,
  `DiscountedMDP.policySymmMaxEig`, `DiscountedMDP.one_le_policySymmMaxEig`,
  `DiscountedMDP.inv_policySymmMaxEig_mem_Ioc`,
  `DiscountedMDP.posDef_policyJacobianSymmPart_iff`,
  `DiscountedMDP.exists_not_posDef_policyJacobianSymmPart_fin_two`: symmetric component `H^{π, γ}`,
  threshold `1 / λ_max(P_s^π) ∈ (0, 1]`, positive-definiteness equivalence, and `2 × 2` witness.
- `DiscountedMDP.minResStepSize`, `DiscountedMDP.minResDeltaStep`,
  `DiscountedMDP.minResFixedDeltaStep_eq_richardsonStep`, `DiscountedMDP.minResStep`,
  `DiscountedMDP.toLp_minResStep_eq_gmresIterate_one`, `DiscountedMDP.minResContractionFactor`,
  `DiscountedMDP.norm_policyEvalResidual_minResStep_le`: minimal residual update, Richardson
  reduction, `GMRES(1)` equivalence, and Saad contraction rate `κ_MR` when `H^{π, γ} ≻ 0`.
- `DiscountedMDP.peGmresIterate`, `DiscountedMDP.isLeast_norm_policyEvalResidual_peGmresIterate`,
  `DiscountedMDP.arnoldi_hessenberg_policyEvalResidual`,
  `DiscountedMDP.policyEvalResidual_eq_zero_of_natDegree_minpoly_le`,
  `DiscountedMDP.gmres_general_contraction`: GMRES Krylov/Arnoldi optimality, finite `minpoly`
  termination, and unconditional `√|S| γ^i` contraction.
- `subdominantModulus`, `DiscountedMDP.subdominantModulus_eq_sorted_eigenvalue_modulus`,
  `DiscountedMDP.not_gmres_ergodic_bound_zero_subdominant_fin_four`,
  `DiscountedMDP.gmres_ergodic_contraction_of_subdominantModulus_pos`,
  `DiscountedMDP.gmres_regular_contraction_of_subdominantModulus_pos`,
  `DiscountedMDP.gmres_ergodic_eq_zero_of_subdominantModulus_eq_zero`: subdominant modulus, `Fin 4`
  counterexample (`b(0) = 3`), repaired ergodic/regular bounds, and exact `|S| - h_π` termination.

## Source correspondence

- `sn-article.tex:1060-1062, 1267-1305` (`\label{eq: symmetric_component}`,
  `\label{eq:MR_iteration}`, `\label{lemma: PD_H}`): symmetric components `P_s^π`, `H^{π,γ}`,
  threshold `γ < 1 / λ_max(P_s^π) ∈ (0, 1]`, `Fin 2` indefinite witness, minimal residual update,
  Richardson reduction (`ν = 1 / η`), `GMRES(1)` equivalence, and `κ_MR` contraction.
- `sn-article.tex:1377-1430` (`\label{eq: gmres_hessenberg_eq}`, `\label{eq: gmres_xy}`,
  `\label{prop: GMRES_contraction}`, `\label{eq: GMRES_generalMDP}`,
  `\label{eq: GMRES_ergodicMDP}`): `peGmresIterate`, Arnoldi–Hessenberg identity, `minpoly`
  termination, general `√|S| γ^i` contraction, and ergodic/regular subdominant contraction.

## Formalization notes

- Proposition 24 (`\label{prop: GMRES_contraction}`, eq. `\label{eq: GMRES_ergodicMDP}`,
  `sn-article.tex:1412-1422`, and `sn-article.tex:1424-1427`) states that for an ergodic MDP with
  `h_π < n`, `‖Φ^π(θ_{h_π + i})‖_2 ≤ C_2 |λ_{h_π + 1}|^i ‖Φ^π(θ_0)‖_2` for `i = h_π + 1, …`,
  citing Proposition 2.2 of Campbell, Ipsen, Kelley, and Meyer (1996). Under `μ = 1 - γ λ`,
  subdominant eigenvalues `|λ| ≤ |λ_{h_π + 1}|` of `P^π` map to a disk of radius
  `γ |λ_{h_π + 1}| ≤ |λ_{h_π + 1}|` around `1` (the proof text at `sn-article.tex:1421` writes
  `|λ_{h_π + 1}| < γ`, conflating eigenvalues of `P^π` with their `γ`-scaled images). When
  `|λ_{h_π + 1}| = 0` and eigenvalue `0` of `P^π` has Jordan block size `b(0) > 1`,
  `C_2 · 0^i · ‖Φ^π(θ_0)‖_2 = 0` for all `i ≥ 1` whereas GMRES needs `h_π + b(0)` steps to
  annihilate the `0`-Jordan block. On `S = Fin 4`, a positive regular MDP (`h_π = 1 < 4`,
  `charpoly(P^π) = (X - 1) X^3`, `|λ_2| = 0`, `b(0) = 3`) has positive residual at `h_π + i = 3`
  (`i = 2 ≥ h_π + 1`), refuting the stated inequality for every `C_2 > 0`
  (`not_gmres_ergodic_bound_zero_subdominant_fin_four`). When `|λ_{h_π + 1}| > 0`, the bound holds
  for all `i ≥ 0` (`gmres_ergodic_contraction_of_subdominantModulus_pos`), and when
  `|λ_{h_π + 1}| = 0` exact termination holds for `i ≥ |S| - h_π`
  (`gmres_ergodic_eq_zero_of_subdominantModulus_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2404_06136

open Filter Finset Matrix Polynomial ProbabilityTheory
open scoped BigOperators NNReal Topology Matrix.Norms.L2Operator

/-! ### Subdominant Eigenvalue Modulus -/

/-- Largest modulus among complex eigenvalues of `A` strictly below `perronRoot A`, or `0`. -/
noncomputable def subdominantModulus {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) : ℝ := by
  classical
  let sub := (A.map Complex.ofReal).charpoly.roots.toFinset.filter fun μ : ℂ ↦ ‖μ‖ < A.perronRoot
  exact if h : sub.Nonempty then sub.sup' h (fun μ ↦ ‖μ‖) else 0

/-- Definitional unfolding of `subdominantModulus`. -/
theorem subdominantModulus_def {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :
    subdominantModulus A = by
      classical
      let sub := (A.map Complex.ofReal).charpoly.roots.toFinset.filter
        fun μ : ℂ ↦ ‖μ‖ < A.perronRoot
      exact if h : sub.Nonempty then sub.sup' h (fun μ ↦ ‖μ‖) else 0 := rfl

/-- Non-negativity `0 ≤ subdominantModulus A`. -/
theorem subdominantModulus_nonneg {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :
    0 ≤ subdominantModulus A := by
  classical
  rw [subdominantModulus_def]; dsimp only; split_ifs with h
  · obtain ⟨μ, hμ⟩ := h; exact (norm_nonneg μ).trans (Finset.le_sup' (fun z : ℂ ↦ ‖z‖) hμ)
  · exact le_rfl

/-- Every complex eigenvalue `μ` of `A` with `‖μ‖ < perronRoot A` satisfies
`‖μ‖ ≤ subdominantModulus A`. -/
theorem norm_le_subdominantModulus_of_lt_perronRoot {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal))
    (hlt : ‖μ‖ < A.perronRoot) : ‖μ‖ ≤ subdominantModulus A := by
  classical
  set sub := (A.map Complex.ofReal).charpoly.roots.toFinset.filter fun z : ℂ ↦ ‖z‖ < A.perronRoot
  have hmem : μ ∈ sub := by
    simp only [sub, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      ← Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact ⟨hμ, hlt⟩
  have hne : sub.Nonempty := ⟨μ, hmem⟩
  rw [subdominantModulus_def]; simp only [sub, hne, dite_true]
  exact Finset.le_sup' (fun z : ℂ ↦ ‖z‖) hmem

/-- Whenever `0 < perronRoot A`, `subdominantModulus A < perronRoot A`. -/
theorem subdominantModulus_lt_perronRoot_of_pos {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hpos : 0 < A.perronRoot) : subdominantModulus A < A.perronRoot := by
  classical
  rw [subdominantModulus_def]; dsimp only; split_ifs with h
  · exact (Finset.sup'_lt_iff h).mpr fun _ hμ ↦ (Finset.mem_filter.mp hμ).2
  · exact hpos

namespace DiscountedMDP

/-! ### Symmetric Components and Positive Definiteness of `H^{π, γ}` -/

section SymmetricComponent

variable {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A)

/-- Symmetric part `P_s^π = (1 / 2) (P^π + (P^π)ᵀ)` of the policy transition matrix `P^π`. -/
noncomputable def policySymmPart (π : S → A) : Matrix S S ℝ :=
  (1 / 2 : ℝ) • (M.policyMatrix π + (M.policyMatrix π)ᵀ)
/-- Definitional unfolding of `DiscountedMDP.policySymmPart`. -/
theorem policySymmPart_def (π : S → A) :
    M.policySymmPart π = (1 / 2 : ℝ) • (M.policyMatrix π + (M.policyMatrix π)ᵀ) := rfl
/-- Entrywise formula for `DiscountedMDP.policySymmPart`. -/
@[simp, grind =] theorem policySymmPart_apply (π : S → A) (i j : S) :
    M.policySymmPart π i j = (1 / 2 : ℝ) * (M.P i (π i) j + M.P j (π j) i) := by
  simp [policySymmPart_def]
/-- `M.policySymmPart π` is symmetric. -/
theorem isSymm_policySymmPart (π : S → A) : (M.policySymmPart π).IsSymm := by
  rw [Matrix.IsSymm, policySymmPart_def, transpose_smul, transpose_add, transpose_transpose,
    add_comm]
/-- `M.policySymmPart π` is Hermitian over `ℝ`. -/
theorem isHermitian_policySymmPart (π : S → A) : (M.policySymmPart π).IsHermitian :=
  isHermitian_iff_isSymm.mpr (M.isSymm_policySymmPart π)
/-- Symmetric component `H^{π, γ} = I - γ P_s^π` of the policy evaluation Jacobian `I - γ P^π`. -/
noncomputable def policyJacobianSymmPart [DecidableEq S] (π : S → A) : Matrix S S ℝ :=
  1 - M.γ • M.policySymmPart π
/-- Definitional unfolding of `DiscountedMDP.policyJacobianSymmPart`. -/
theorem policyJacobianSymmPart_def [DecidableEq S] (π : S → A) :
    M.policyJacobianSymmPart π = 1 - M.γ • M.policySymmPart π := rfl
/-- `H^{π, γ}` equals `(1 / 2) ((I - γ P^π) + (I - γ P^π)ᵀ)`. -/
theorem policyJacobianSymmPart_eq_symmPart [DecidableEq S] (π : S → A) :
    M.policyJacobianSymmPart π = (1 / 2 : ℝ) • (M.policyJacobian π + (M.policyJacobian π)ᵀ) := by
  ext i j
  by_cases hij : i = j <;>
    simp [policyJacobianSymmPart_def, policySymmPart_def, policyJacobian_def, hij] <;> ring
/-- `H^{π, γ}` is symmetric. -/
theorem isSymm_policyJacobianSymmPart [DecidableEq S] (π : S → A) :
    (M.policyJacobianSymmPart π).IsSymm := by
  rw [M.policyJacobianSymmPart_eq_symmPart π, Matrix.IsSymm, transpose_smul, transpose_add,
    transpose_transpose, add_comm]
/-- Largest real eigenvalue `λ_max(P_s^π)` of `P_s^π`. -/
noncomputable def policySymmMaxEig [DecidableEq S] [Nonempty S] (π : S → A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.isHermitian_policySymmPart π).eigenvalues
/-- Definitional unfolding of `DiscountedMDP.policySymmMaxEig`. -/
theorem policySymmMaxEig_def [DecidableEq S] [Nonempty S] (π : S → A) :
    M.policySymmMaxEig π =
      Finset.univ.sup' Finset.univ_nonempty (M.isHermitian_policySymmPart π).eigenvalues := rfl

/-- `M.policySymmMaxEig π` agrees with `(M.isSymm_policySymmPart π).maxEigenvalue`. -/
theorem policySymmMaxEig_eq_maxEigenvalue [DecidableEq S] [Nonempty S] (π : S → A) :
    M.policySymmMaxEig π = (M.isSymm_policySymmPart π).maxEigenvalue := by
  rw [policySymmMaxEig_def, Matrix.IsSymm.maxEigenvalue_def]
  have heig : (by
      classical
      exact (isHermitian_iff_isSymm.mpr (M.isSymm_policySymmPart π)).eigenvalues : S → ℝ) =
      (M.isHermitian_policySymmPart π).eigenvalues := by congr
  rw [heig]
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)
    (csSup_le (Set.range_nonempty _) fun _ ⟨i, h⟩ ↦
      h ▸ Finset.le_sup' (M.isHermitian_policySymmPart π).eigenvalues (Finset.mem_univ i))

/-- Every real spectral eigenvalue of `P_s^π` is bounded above by `M.policySymmMaxEig π`. -/
theorem eigenvalues_policySymmPart_le [DecidableEq S] [Nonempty S] (π : S → A) (j : S) :
    (M.isHermitian_policySymmPart π).eigenvalues j ≤ M.policySymmMaxEig π :=
  Finset.le_sup' (M.isHermitian_policySymmPart π).eigenvalues (Finset.mem_univ j)

/-- For every deterministic policy `π` on a nonempty finite state space, `1 ≤ λ_max(P_s^π)`. -/
theorem one_le_policySymmMaxEig [DecidableEq S] [Nonempty S] (π : S → A) :
    1 ≤ M.policySymmMaxEig π := by
  have hcard : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdot_u : (unitVec : S → ℝ) ⬝ᵥ unitVec = (Fintype.card S : ℝ) := by
    simp [dotProduct, unitVec_apply]
  have htr : (unitVec : S → ℝ) ⬝ᵥ ((M.policyMatrix π)ᵀ *ᵥ unitVec) = (Fintype.card S : ℝ) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, M.policyMatrix_mulVec_unitVec, hdot_u]
  have hquad : (unitVec : S → ℝ) ⬝ᵥ (M.policySymmPart π *ᵥ unitVec) = (Fintype.card S : ℝ) := by
    rw [policySymmPart_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
      M.policyMatrix_mulVec_unitVec, hdot_u, htr, smul_eq_mul]; ring
  have hhi := (M.isSymm_policySymmPart π).dotProduct_mulVec_le_maxEigenvalue_mul unitVec
  rw [← M.policySymmMaxEig_eq_maxEigenvalue π, hquad, hdot_u] at hhi
  exact le_of_mul_le_mul_right (by linarith) hcard

/-- Strict positivity `0 < λ_max(P_s^π)`. -/
theorem policySymmMaxEig_pos [DecidableEq S] [Nonempty S] (π : S → A) :
    0 < M.policySymmMaxEig π :=
  lt_of_lt_of_le zero_lt_one (M.one_le_policySymmMaxEig π)

/-- For every deterministic policy `π` on a nonempty state space, `1 / λ_max(P_s^π) ∈ (0, 1]`. -/
theorem inv_policySymmMaxEig_mem_Ioc [DecidableEq S] [Nonempty S] (π : S → A) :
    1 / M.policySymmMaxEig π ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨one_div_pos.mpr (M.policySymmMaxEig_pos π),
    div_le_one_of_le₀ (M.one_le_policySymmMaxEig π) (M.policySymmMaxEig_pos π).le⟩

/-- `H^{π, γ}` is positive definite if and only if `γ < 1 / λ_max(P_s^π)`. -/
theorem posDef_policyJacobianSymmPart_iff [DecidableEq S] [Nonempty S] (π : S → A) :
    (M.policyJacobianSymmPart π).PosDef ↔ M.γ < 1 / M.policySymmMaxEig π := by
  rw [policyJacobianSymmPart_def, (M.isHermitian_policySymmPart π).posDef_one_sub_smul_iff M.γ,
    lt_div_iff₀ (M.policySymmMaxEig_pos π)]
  refine ⟨fun hall ↦ ?_, fun hlt j ↦
    (mul_le_mul_of_nonneg_left (M.eigenvalues_policySymmPart_le π j) M.γ_nonneg).trans_lt hlt⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (M.isHermitian_policySymmPart π).eigenvalues
  have hsup : M.policySymmMaxEig π = (M.isHermitian_policySymmPart π).eigenvalues j₀ := by
    rw [policySymmMaxEig_def, hj₀]
  rw [hsup]
  exact hall j₀

end SymmetricComponent

/-- Concrete `2 × 2` MDP (`P^π = ![![0, 1], ![0, 1]]`, `γ = 9 / 10`) where `1 < λ_max(P_s^π)` and
`H^{π, γ}` fails to be positive definite. -/
theorem exists_not_posDef_policyJacobianSymmPart_fin_two :
    ∃ M : DiscountedMDP (Fin 2) (Fin 1),
      M.policyMatrix 0 = Matrix.of ![![0, 1], ![0, 1]] ∧
      M.policySymmPart 0 = Matrix.of ![![0, 1 / 2], ![1 / 2, 1]] ∧
      1 < M.policySymmMaxEig 0 ∧ ¬ (M.policyJacobianSymmPart 0).PosDef := by
  let M : DiscountedMDP (Fin 2) (Fin 1) :=
    { P := fun _ _ j ↦ if j = 1 then 1 else 0, g := fun _ _ ↦ 0, R := 1, γ := 9 / 10
      isKernel := by
        rw [isMDPTransitionKernel_iff]; intro _
        exact ⟨fun _ _ ↦ by split_ifs <;> norm_num, fun s ↦ by fin_cases s <;> simp⟩
      cost_le := fun _ _ ↦ by norm_num
      R_pos := by norm_num, γ_pos := by norm_num, γ_lt_one := by norm_num }
  have hP : M.policyMatrix 0 = Matrix.of ![![0, 1], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hPs : M.policySymmPart 0 = Matrix.of ![![0, 1 / 2], ![1 / 2, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, policySymmPart_apply]; norm_num
  have hnotPD : ¬ (M.policyJacobianSymmPart 0).PosDef := by
    intro hPD; let v : Fin 2 → ℝ := ![1, 2]
    have hv : v ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num [v] at this
    have hpos : 0 < v ⬝ᵥ (M.policyJacobianSymmPart 0 *ᵥ v) := by
      simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hv
    have hval : v ⬝ᵥ (M.policyJacobianSymmPart 0 *ᵥ v) = -2 / 5 := by
      simp [policyJacobianSymmPart_def, hPs, M, v, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    linarith
  have hgt : 1 < M.policySymmMaxEig 0 := by
    by_contra! hle
    have h1 : M.policySymmMaxEig 0 = 1 := le_antisymm hle (M.one_le_policySymmMaxEig 0)
    exact hnotPD ((M.posDef_policyJacobianSymmPart_iff 0).mpr
      (by rw [h1, div_one]; exact M.γ_lt_one))
  exact ⟨M, hP, hPs, hgt, hnotPD⟩

/-! ### Minimal Residual Iteration, Richardson Reduction, and Contraction Rate -/

section MinimalResidual

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (M : DiscountedMDP S A)

/-- Residual search direction `d = -r^π(Vbar) - (I - γ P^π) Δθ` of the `Δθ`-system. -/
noncomputable def minResDeltaDirection (π : S → A) (Vbar Δθ : S → ℝ) : S → ℝ :=
  -M.policyResidual π Vbar - M.policyJacobian π *ᵥ Δθ
/-- Definitional unfolding of `DiscountedMDP.minResDeltaDirection`. -/
theorem minResDeltaDirection_def (π : S → A) (Vbar Δθ : S → ℝ) :
    M.minResDeltaDirection π Vbar Δθ = -M.policyResidual π Vbar - M.policyJacobian π *ᵥ Δθ := rfl
/-- Search direction identity `-r^π(Vbar) - (I - γ P^π) Δθ = Φ^π(Vbar + Δθ)`. -/
theorem minResDeltaDirection_eq_policyEvalResidual (π : S → A) (Vbar Δθ : S → ℝ) :
    M.minResDeltaDirection π Vbar Δθ = M.policyEvalResidual π (Vbar + Δθ) := by
  rw [minResDeltaDirection_def, ← M.policyEvalResidual_eq_neg_policyResidual,
    policyEvalResidual_def, policyEvalResidual_def, mulVec_add]
  ext i; simp; ring
/-- Exact 1D residual-minimizing step size `η(d) = ((J_π d) ⬝ᵥ d) / ((J_π d) ⬝ᵥ (J_π d))`. -/
noncomputable def minResStepSize (π : S → A) (d : S → ℝ) : ℝ :=
  ((M.policyJacobian π *ᵥ d) ⬝ᵥ d) / ((M.policyJacobian π *ᵥ d) ⬝ᵥ (M.policyJacobian π *ᵥ d))
/-- Definitional unfolding of `DiscountedMDP.minResStepSize`. -/
theorem minResStepSize_def (π : S → A) (d : S → ℝ) :
    M.minResStepSize π d =
      ((M.policyJacobian π *ᵥ d) ⬝ᵥ d) /
        ((M.policyJacobian π *ᵥ d) ⬝ᵥ (M.policyJacobian π *ᵥ d)) := rfl
/-- Shifted minimal residual update `Δθ ↦ Δθ + η(d) • d` with `d = -r^π(Vbar) - J_π Δθ`. -/
noncomputable def minResDeltaStep (π : S → A) (Vbar Δθ : S → ℝ) : S → ℝ :=
  Δθ + M.minResStepSize π (M.minResDeltaDirection π Vbar Δθ) • M.minResDeltaDirection π Vbar Δθ
/-- Definitional unfolding of `DiscountedMDP.minResDeltaStep`. -/
theorem minResDeltaStep_def (π : S → A) (Vbar Δθ : S → ℝ) :
    M.minResDeltaStep π Vbar Δθ =
      Δθ + M.minResStepSize π (M.minResDeltaDirection π Vbar Δθ) •
        M.minResDeltaDirection π Vbar Δθ := rfl
/-- Constant-step-size variant `Δθ ↦ Δθ + η • (-r^π(Vbar) - (I - γ P^π) Δθ)`. -/
noncomputable def minResFixedDeltaStep (π : S → A) (η : ℝ) (Vbar Δθ : S → ℝ) : S → ℝ :=
  Δθ + η • (-M.policyResidual π Vbar - M.policyJacobian π *ᵥ Δθ)
/-- Definitional unfolding of `DiscountedMDP.minResFixedDeltaStep`. -/
theorem minResFixedDeltaStep_def (π : S → A) (η : ℝ) (Vbar Δθ : S → ℝ) :
    M.minResFixedDeltaStep π η Vbar Δθ =
      Δθ + η • (-M.policyResidual π Vbar - M.policyJacobian π *ᵥ Δθ) := rfl

/-- Selecting constant step size `η > 0` recovers Richardson's iteration with `ν = 1 / η`. -/
theorem minResFixedDeltaStep_eq_richardsonStep (π : S → A) {η : ℝ} (_hη : 0 < η)
    (Vbar Δθ : S → ℝ) :
    let ν := 1 / η
    M.minResFixedDeltaStep π η Vbar Δθ =
      (M.policyJacobian π).richardsonStep (1 / ν) (-M.policyResidual π Vbar) Δθ ∧
    M.minResFixedDeltaStep π η Vbar Δθ =
      (1 - (1 / ν) • M.policyJacobian π) *ᵥ Δθ - (1 / ν) • M.policyResidual π Vbar := by
  intro ν; have hinv : 1 / ν = η := one_div_one_div η
  exact ⟨by rw [minResFixedDeltaStep_def, Matrix.richardsonStep_def, hinv],
    by rw [minResFixedDeltaStep_def, ← hinv, ← Matrix.richardsonStep_def,
         Matrix.richardsonStep_eq_one_sub_smul_mulVec_add, smul_neg, ← sub_eq_add_neg]⟩

/-- Unshifted minimal residual update `θ ↦ θ + η(Φ^π(θ)) • Φ^π(θ)` for `(I - γ P^π) θ = g^π`. -/
noncomputable def minResStep (π : S → A) (θ : S → ℝ) : S → ℝ :=
  θ + M.minResStepSize π (M.policyEvalResidual π θ) • M.policyEvalResidual π θ
/-- Definitional unfolding of `DiscountedMDP.minResStep`. -/
theorem minResStep_def (π : S → A) (θ : S → ℝ) :
    M.minResStep π θ =
      θ + M.minResStepSize π (M.policyEvalResidual π θ) • M.policyEvalResidual π θ := rfl
/-- Shift compatibility `Vbar + minResDeltaStep π Vbar Δθ = minResStep π (Vbar + Δθ)`. -/
theorem add_minResDeltaStep (π : S → A) (Vbar Δθ : S → ℝ) :
    Vbar + M.minResDeltaStep π Vbar Δθ = M.minResStep π (Vbar + Δθ) := by
  rw [minResDeltaStep_def, M.minResDeltaDirection_eq_policyEvalResidual, minResStep_def,
    add_assoc]
/-- Euclidean lift `toLp 2 (Φ^π(θ)) = toLp 2 g^π - (I - γ P^π).toEuclideanLin θ`. -/
theorem toLp_policyEvalResidual_eq (π : S → A) (θ : EuclideanSpace ℝ S) :
    WithLp.toLp 2 (M.policyEvalResidual π θ.ofLp) =
      WithLp.toLp 2 (M.policyCostVec π) - (M.policyJacobian π).toEuclideanLin θ := by
  apply WithLp.ofLp_injective 2; simp [policyEvalResidual_def, toLpLin_apply]

/-- Pythagorean identity for 1D residual minimization along `Φ^π(θ)`. -/
theorem norm_sq_policyEvalResidual_add_smul (π : S → A) (θ : S → ℝ) (α : ℝ) :
    let d := M.policyEvalResidual π θ
    let η := M.minResStepSize π d
    ‖WithLp.toLp 2 (M.policyEvalResidual π (θ + α • d))‖ ^ 2 =
      ‖WithLp.toLp 2 (M.policyEvalResidual π (M.minResStep π θ))‖ ^ 2 +
        (α - η) ^ 2 * ‖WithLp.toLp 2 (M.policyJacobian π *ᵥ d)‖ ^ 2 := by
  intro d η
  have hres (β : ℝ) : M.policyEvalResidual π (θ + β • d) = d - β • (M.policyJacobian π *ᵥ d) := by
    ext i; simp [d, policyEvalResidual_def, mulVec_add, mulVec_smul]; ring
  have hnsq (v : S → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  rw [minResStep_def, hres α, hres η, hnsq, hnsq, hnsq]
  have hη : η * ((M.policyJacobian π *ᵥ d) ⬝ᵥ (M.policyJacobian π *ᵥ d)) =
      (M.policyJacobian π *ᵥ d) ⬝ᵥ d := by
    by_cases h0 : (M.policyJacobian π *ᵥ d) ⬝ᵥ (M.policyJacobian π *ᵥ d) = 0
    · have hw0 : M.policyJacobian π *ᵥ d = 0 := by
        have hsq : ∑ i : S, (M.policyJacobian π *ᵥ d) i ^ 2 = 0 := by
          simpa [dotProduct, sq] using h0
        ext i; exact sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i))
      simp [hw0]
    · exact div_mul_cancel₀ _ h0
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm d (M.policyJacobian π *ᵥ d), ← hη]; ring

/-- One step of the minimal residual method coincides identically with `GMRES(1)`. -/
theorem toLp_minResStep_eq_gmresIterate_one (π : S → A) (θ : S → ℝ) :
    WithLp.toLp 2 (M.minResStep π θ) = (M.policyJacobian π).gmresIterate
      (WithLp.toLp 2 (M.policyCostVec π)) (WithLp.toLp 2 θ) 1 := by
  set b : EuclideanSpace ℝ S := WithLp.toLp 2 (M.policyCostVec π)
  set x₀ : EuclideanSpace ℝ S := WithLp.toLp 2 θ
  set x₁ : EuclideanSpace ℝ S := (M.policyJacobian π).gmresIterate b x₀ 1
  have hmem := (M.policyJacobian π).gmresIterate_sub_mem_krylovSubspace
    (M.isUnit_policyJacobian π) b x₀ 1
  rw [Module.End.krylovSubspace_one, ← M.toLp_policyEvalResidual_eq π x₀,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨α, hα⟩ := hmem
  have hx₁_ofLp : x₁.ofLp = θ + α • M.policyEvalResidual π θ := by
    simpa [x₀] using congr_arg (WithLp.ofLp (p := 2)) (eq_add_of_sub_eq' hα.symm)
  have hle_gmres : ‖WithLp.toLp 2 (M.policyEvalResidual π x₁.ofLp)‖ ≤
      ‖WithLp.toLp 2 (M.policyEvalResidual π (M.minResStep π θ))‖ := by
    rw [M.toLp_policyEvalResidual_eq π x₁,
      M.toLp_policyEvalResidual_eq π (WithLp.toLp 2 (M.minResStep π θ))]
    refine (Matrix.isLeast_norm_sub_gmresIterate (M.isUnit_policyJacobian π) b x₀ 1).2
      ⟨WithLp.toLp 2 (M.minResStep π θ), ?_, rfl⟩
    rw [Module.End.krylovSubspace_one, ← M.toLp_policyEvalResidual_eq π x₀,
      Submodule.mem_span_singleton]
    exact ⟨M.minResStepSize π (M.policyEvalResidual π θ),
      WithLp.ofLp_injective 2 (by simp [minResStep_def, x₀])⟩
  have hsq := M.norm_sq_policyEvalResidual_add_smul π θ α
  dsimp only at hsq; rw [← hx₁_ofLp] at hsq
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hle_gmres 2
  have hterm_zero : (α - M.minResStepSize π (M.policyEvalResidual π θ)) ^ 2 *
      ‖WithLp.toLp 2 (M.policyJacobian π *ᵥ M.policyEvalResidual π θ)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (by positivity)
  apply WithLp.ofLp_injective 2; change M.minResStep π θ = x₁.ofLp; rw [hx₁_ofLp, minResStep_def]
  rcases mul_eq_zero.mp hterm_zero with hα_eq | hw0
  · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hα_eq)]
  · have hJw0 : M.policyJacobian π *ᵥ M.policyEvalResidual π θ = 0 :=
      congr_arg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp (sq_eq_zero_iff.mp hw0))
    have hinv := congr_arg ((M.policyJacobian π)⁻¹ *ᵥ ·) hJw0
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
      one_mulVec, mulVec_zero] at hinv; simp [hinv]

/-- Minimal residual contraction factor `κ_MR = √(1 - λ_min(H^{π, γ})² / ‖I - γ P^π‖_2²)`. -/
noncomputable def minResContractionFactor (π : S → A) : ℝ :=
  Real.sqrt (1 - (M.isSymm_policyJacobianSymmPart π).minEigenvalue ^ 2 / ‖M.policyJacobian π‖ ^ 2)
/-- Definitional unfolding of `DiscountedMDP.minResContractionFactor`. -/
theorem minResContractionFactor_def (π : S → A) :
    M.minResContractionFactor π = Real.sqrt
      (1 - (M.isSymm_policyJacobianSymmPart π).minEigenvalue ^ 2 / ‖M.policyJacobian π‖ ^ 2) := rfl
/-- Squared `ℓ_2` operator norm `‖I - γ P^π‖_2²` equals `σ_max²(I - γ P^π)`. -/
theorem norm_sq_policyJacobian_eq_maxSingularValue_sq [Nonempty S] (π : S → A) :
    ‖M.policyJacobian π‖ ^ 2 =
      (isHermitian_conjTranspose_mul_self (M.policyJacobian π)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
  Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (M.policyJacobian π)

/-- One-step Euclidean residual contraction `‖Φ^π(minResStep π θ)‖_2 ≤ κ_MR ‖Φ^π(θ)‖_2` when
`H^{π, γ} ≻ 0`. -/
theorem norm_policyEvalResidual_minResStep_le [Nonempty S] (π : S → A)
    (hPD : (M.policyJacobianSymmPart π).PosDef) (θ : S → ℝ) :
    ‖WithLp.toLp 2 (M.policyEvalResidual π (M.minResStep π θ))‖ ≤
      M.minResContractionFactor π * ‖WithLp.toLp 2 (M.policyEvalResidual π θ)‖ := by
  have hPD' : ((1 / 2 : ℝ) • (M.policyJacobian π + (M.policyJacobian π)ᵀ)).PosDef := by
    rwa [← M.policyJacobianSymmPart_eq_symmPart π]
  have hmin_eq : hPD'.isHermitian.isSymm.minEigenvalue =
      (M.isSymm_policyJacobianSymmPart π).minEigenvalue := by
    congr 1; exact (M.policyJacobianSymmPart_eq_symmPart π).symm
  have hbound := Matrix.norm_sub_gmresIterate_le_of_posDef_symmPart hPD'
    (WithLp.toLp 2 (M.policyCostVec π)) (WithLp.toLp 2 θ) 1
  rwa [← M.toLp_minResStep_eq_gmresIterate_one π θ,
    ← M.toLp_policyEvalResidual_eq π (WithLp.toLp 2 (M.minResStep π θ)),
    ← M.toLp_policyEvalResidual_eq π (WithLp.toLp 2 θ), pow_one, hmin_eq,
    ← minResContractionFactor_def] at hbound

end MinimalResidual

/-! ### GMRES for Policy Evaluation: Krylov Optimality, Arnoldi Reduction, and Contraction -/

section PolicyEvaluationGMRES

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (M : DiscountedMDP S A)

/-- Canonical `i`-th GMRES iterate `θ_i` for `(I - γ P^π) θ = g^π` starting from `θ₀`. -/
noncomputable def peGmresIterate (π : S → A) (θ₀ : EuclideanSpace ℝ S) (i : ℕ) :
    EuclideanSpace ℝ S :=
  (M.policyJacobian π).gmresIterate (WithLp.toLp 2 (M.policyCostVec π)) θ₀ i
/-- Definitional unfolding of `DiscountedMDP.peGmresIterate`. -/
theorem peGmresIterate_def (π : S → A) (θ₀ : EuclideanSpace ℝ S) (i : ℕ) :
    M.peGmresIterate π θ₀ i =
      (M.policyJacobian π).gmresIterate (WithLp.toLp 2 (M.policyCostVec π)) θ₀ i := rfl
/-- `M.peGmresIterate π θ₀` satisfies `Matrix.IsGMRESSeq`. -/
theorem isGMRESSeq_peGmresIterate (π : S → A) (θ₀ : EuclideanSpace ℝ S) :
    (M.policyJacobian π).IsGMRESSeq (WithLp.toLp 2 (M.policyCostVec π)) θ₀
      (M.peGmresIterate π θ₀) :=
  Matrix.isGMRESSeq_gmresIterate (M.isUnit_policyJacobian π) _ θ₀

/-- Krylov affine-subspace optimality of `M.peGmresIterate`. -/
theorem isLeast_norm_policyEvalResidual_peGmresIterate (π : S → A) (θ₀ : EuclideanSpace ℝ S)
    (i : ℕ) :
    let Φ₀ := WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)
    IsLeast {t : ℝ | ∃ θ : EuclideanSpace ℝ S,
      θ - θ₀ ∈ Module.End.krylovSubspace (M.policyJacobian π).toEuclideanLin Φ₀ i ∧
        t = ‖WithLp.toLp 2 (M.policyEvalResidual π θ.ofLp)‖}
      ‖WithLp.toLp 2 (M.policyEvalResidual π (M.peGmresIterate π θ₀ i).ofLp)‖ := by
  intro Φ₀
  have hΦ₀ : Φ₀ = WithLp.toLp 2 (M.policyCostVec π) - (M.policyJacobian π).toEuclideanLin θ₀ :=
    M.toLp_policyEvalResidual_eq π θ₀
  simp_rw [M.toLp_policyEvalResidual_eq π, peGmresIterate_def, hΦ₀]
  exact Matrix.isLeast_norm_sub_gmresIterate (M.isUnit_policyJacobian π)
    (WithLp.toLp 2 (M.policyCostVec π)) θ₀ i

/-- Extended `S × Fin (i + 1)` Arnoldi basis matrix `Q_{i+1}` appending `q_next` to `Q`. -/
def arnoldiBasisExt {i : ℕ} (Q : Matrix S (Fin i) ℝ) (q_next : EuclideanSpace ℝ S) :
    Matrix S (Fin (i + 1)) ℝ :=
  Matrix.of fun s ↦ Fin.lastCases (q_next.ofLp s) (fun j ↦ Q s j)
/-- Extended `Fin (i + 1) × Fin i` upper-Hessenberg Arnoldi matrix `H_i` appending `h_sub`. -/
def arnoldiHessenbergExt {i : ℕ} (H : Matrix (Fin i) (Fin i) ℝ) (h_sub : ℝ) :
    Matrix (Fin (i + 1)) (Fin i) ℝ :=
  Matrix.of <| Fin.lastCases (fun j : Fin i ↦ if (j : ℕ) + 1 = i then h_sub else 0)
    (fun r j ↦ H r j)

/-- Arnoldi–Hessenberg factorization `(I - γ P^π) Q_i = Q_{i+1} H_i`, residual identity
`Φ^π(θ₀ + Q_i y) = Q_{i+1} (‖Φ₀‖_2 e₁ - H_i y)`, and Euclidean least-squares norm reduction. -/
theorem arnoldi_hessenberg_policyEvalResidual (π : S → A) (θ₀ : EuclideanSpace ℝ S) {i : ℕ}
    [NeZero i] {Q : Matrix S (Fin i) ℝ} {H : Matrix (Fin i) (Fin i) ℝ} {h_sub : ℝ}
    {q_next : EuclideanSpace ℝ S}
    (hArn : (M.policyJacobian π).IsArnoldiDecomp Q H h_sub q_next)
    (hq1 : M.policyEvalResidual π θ₀.ofLp =
      ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖ • (Q *ᵥ Pi.single 0 1)) :
    let Q_ext := arnoldiBasisExt Q q_next
    let H_ext := arnoldiHessenbergExt H h_sub
    let Φ₀_norm := ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖
    M.policyJacobian π * Q = Q_ext * H_ext ∧
    (∀ y : Fin i → ℝ,
      M.policyEvalResidual π (θ₀.ofLp + Q *ᵥ y) =
        Q_ext *ᵥ (Φ₀_norm • Pi.single 0 1 - H_ext *ᵥ y)) ∧
    (‖q_next‖ = 1 → ∀ y : Fin i → ℝ,
      ‖WithLp.toLp 2 (M.policyEvalResidual π (θ₀.ofLp + Q *ᵥ y))‖ =
        ‖WithLp.toLp 2 (Φ₀_norm • Pi.single (0 : Fin (i + 1)) 1 - H_ext *ᵥ y)‖) := by
  intro Q_ext H_ext Φ₀_norm
  rw [Matrix.isArnoldiDecomp_iff] at hArn
  rcases hArn with ⟨hQorth, hq_orth, -, -, hAQ⟩
  have hfact : M.policyJacobian π * Q = Q_ext * H_ext := by
    rw [hAQ]; ext s j
    simp only [Q_ext, H_ext, arnoldiBasisExt, arnoldiHessenbergExt, Matrix.mul_apply,
      Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    split_ifs <;> ring
  have he1 : Q_ext *ᵥ Pi.single (0 : Fin (i + 1)) 1 = Q *ᵥ Pi.single (0 : Fin i) 1 := by
    ext s
    have h0 : (0 : Fin (i + 1)) = Fin.castSucc (0 : Fin i) := rfl
    have hi_ne : i ≠ 0 := NeZero.ne i
    simp only [Q_ext, arnoldiBasisExt, mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.lastCases_last, h0, Pi.single_apply, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_last, Fin.val_zero, ite_eq_right hi_ne, mul_zero, add_zero]
  have hres (y : Fin i → ℝ) : M.policyEvalResidual π (θ₀.ofLp + Q *ᵥ y) =
      Q_ext *ᵥ (Φ₀_norm • Pi.single 0 1 - H_ext *ᵥ y) := by
    have h1 : M.policyEvalResidual π (θ₀.ofLp + Q *ᵥ y) =
        M.policyEvalResidual π θ₀.ofLp - M.policyJacobian π *ᵥ (Q *ᵥ y) := by
      ext s; simp [policyEvalResidual_def, mulVec_add]; ring
    dsimp only [Φ₀_norm] at hq1 ⊢
    rw [h1, hq1, ← he1, mulVec_mulVec, hfact, mulVec_sub, mulVec_smul, mulVec_mulVec]
    have hnorm : ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖ =
        ‖WithLp.toLp 2 (‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖ •
          (Q_ext *ᵥ Pi.single 0 1))‖ := by
      rw [he1, ← hq1]
    rw [← hnorm]
  refine ⟨hfact, hres, fun hq_norm y ↦ ?_⟩
  have hQext_orth : Q_extᵀ * Q_ext = 1 := by
    have hQt_q : Qᵀ *ᵥ q_next.ofLp = 0 := by
      simpa [toLpLin_apply, conjTranspose_eq_transpose_of_trivial] using
        congr_arg (WithLp.ofLp (p := 2)) hq_orth
    have hq_dot : q_next.ofLp ⬝ᵥ q_next.ofLp = 1 := by
      have hsq := EuclideanSpace.real_norm_sq_eq q_next
      rw [hq_norm, one_pow] at hsq; simpa [dotProduct, sq] using hsq.symm
    ext a b; refine Fin.lastCases ?_ (fun r ↦ ?_) a <;> refine Fin.lastCases ?_ (fun c ↦ ?_) b
    · simpa [Q_ext, arnoldiBasisExt, Matrix.mul_apply, Function.swap, dotProduct,
        mul_comm] using hq_dot
    · simpa [Q_ext, arnoldiBasisExt, Matrix.mul_apply, Function.swap, mulVec, dotProduct,
        mul_comm, (Fin.castSucc_lt_last c).ne'] using congr_fun hQt_q c
    · simpa [Q_ext, arnoldiBasisExt, Matrix.mul_apply, Function.swap, mulVec, dotProduct,
        (Fin.castSucc_lt_last r).ne] using congr_fun hQt_q r
    · have hrc : (Qᴴ * Q) r c = (1 : Matrix (Fin i) (Fin i) ℝ) r c :=
        congr_fun (congr_fun hQorth r) c
      simpa [Q_ext, arnoldiBasisExt, Matrix.mul_apply, Function.swap,
        conjTranspose_eq_transpose_of_trivial, Matrix.one_apply, Fin.castSucc_inj] using hrc
  rw [hres y]; set z : Fin (i + 1) → ℝ := Φ₀_norm • Pi.single 0 1 - H_ext *ᵥ y
  have hsq_eq : ‖WithLp.toLp 2 (Q_ext *ᵥ z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot : (Q_ext *ᵥ z) ⬝ᵥ (Q_ext *ᵥ z) = z ⬝ᵥ z := by
      calc
        (Q_ext *ᵥ z) ⬝ᵥ (Q_ext *ᵥ z) = (z ᵥ* Q_extᵀ) ⬝ᵥ (Q_ext *ᵥ z) := by
          rw [Matrix.vecMul_transpose]
        _ = z ⬝ᵥ (Q_extᵀ *ᵥ (Q_ext *ᵥ z)) := Matrix.dotProduct_mulVec _ _ _ |>.symm
        _ = z ⬝ᵥ ((Q_extᵀ * Q_ext) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ z := by rw [hQext_orth, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 z)), hsq_eq]

/-- Minimal polynomial degree bound `deg(minpoly(I - γ P^π)) ≤ |S|`. -/
theorem natDegree_minpoly_policyJacobian_le_card (π : S → A) :
    (minpoly ℝ (M.policyJacobian π)).natDegree ≤ Fintype.card S :=
  (Polynomial.natDegree_le_of_dvd
    (minpoly.dvd ℝ _ (Matrix.aeval_self_charpoly (M.policyJacobian π)))
    (Matrix.charpoly_monic _).ne_zero).trans_eq (Matrix.charpoly_natDegree_eq_dim _)

/-- Exact finite termination of any GMRES sequence in at most `deg(minpoly(I - γ P^π))` steps. -/
theorem policyEvalResidual_eq_zero_of_natDegree_minpoly_le (π : S → A)
    {θ₀ : EuclideanSpace ℝ S} {θ : ℕ → EuclideanSpace ℝ S}
    (hθ : (M.policyJacobian π).IsGMRESSeq (WithLp.toLp 2 (M.policyCostVec π)) θ₀ θ) {i : ℕ}
    (hi : (minpoly ℝ (M.policyJacobian π)).natDegree ≤ i) :
    M.policyEvalResidual π (θ i).ofLp = 0 ∧ (θ i).ofLp = M.policyCost π := by
  have hzero_lp : WithLp.toLp 2 (M.policyEvalResidual π (θ i).ofLp) = 0 := by
    rw [M.toLp_policyEvalResidual_eq π (θ i)]
    exact hθ.sub_toEuclideanLin_eq_zero_of_natDegree_minpoly_le (M.isUnit_policyJacobian π) hi
  have hres0 : M.policyEvalResidual π (θ i).ofLp = 0 := congr_arg (WithLp.ofLp (p := 2)) hzero_lp
  refine ⟨hres0, ?_⟩
  have hinv := congr_arg ((M.policyJacobian π)⁻¹ *ᵥ ·) (sub_eq_zero.mp hres0).symm
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
    one_mulVec, M.policyJacobian_inv_mulVec_policyCostVec] at hinv

/-! ### General MDP GMRES Contraction Rate -/

/-- Every non-negative integer power `Q ^ i` of a row-stochastic matrix `Q` is row-stochastic. -/
theorem isStochasticMatrix_pow {Q : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (i : ℕ) :
    IsStochasticMatrix (Q ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, isStochasticMatrix_iff]
    exact ⟨fun s t ↦ by by_cases h : s = t <;> simp [Matrix.one_apply, h], fun s ↦ by
      simp [Matrix.one_apply]⟩
  | succ i ih =>
    rw [pow_succ, isStochasticMatrix_iff]
    refine ⟨fun s t ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih.nonneg s k) (hQ.nonneg k t),
      fun s ↦ ?_⟩
    simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one]; exact ih.row_sum s

/-- Euclidean operator-norm bound `‖Q r‖_2 ≤ √|S| ‖r‖_2` for any row-stochastic matrix `Q`. -/
theorem norm_toEuclideanLin_le_sqrt_card_of_isStochasticMatrix {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) (r : EuclideanSpace ℝ S) :
    ‖Q.toEuclideanLin r‖ ≤ Real.sqrt (Fintype.card S) * ‖r‖ := by
  have hcoord (s : S) : |(Q *ᵥ r.ofLp) s| ≤ ‖r‖ :=
    calc
      |(Q *ᵥ r.ofLp) s| ≤ ∑ j : S, |Q s j * r.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : S, Q s j * |r.ofLp j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hQ.nonneg s j)]
      _ ≤ ∑ j : S, Q s j * ‖r‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le r j) (hQ.nonneg s j)
      _ = ‖r‖ := by rw [← Finset.sum_mul, hQ.row_sum s, one_mul]
  have hsq : ‖Q.toEuclideanLin r‖ ^ 2 ≤ (Real.sqrt (Fintype.card S) * ‖r‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ s : S, ((Q.toEuclideanLin r).ofLp s) ^ 2 = ∑ s : S, |(Q *ᵥ r.ofLp) s| ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
      _ ≤ ∑ _s : S, ‖r‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord s) 2
      _ = (Fintype.card S : ℝ) * ‖r‖ ^ 2 := by simp
  rw [← Real.sqrt_sq (norm_nonneg (Q.toEuclideanLin r)),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg r))]
  exact Real.sqrt_le_sqrt hsq

/-- Unconditional GMRES contraction `‖Φ^π(θ_i)‖_2 ≤ √|S| · γ^i · ‖Φ^π(θ_0)‖_2` for any MDP. -/
theorem gmres_general_contraction (π : S → A) {θ₀ : EuclideanSpace ℝ S}
    {θ : ℕ → EuclideanSpace ℝ S}
    (hθ : (M.policyJacobian π).IsGMRESSeq (WithLp.toLp 2 (M.policyCostVec π)) θ₀ θ) (i : ℕ) :
    ‖WithLp.toLp 2 (M.policyEvalResidual π (θ i).ofLp)‖ ≤
      Real.sqrt (Fintype.card S) * M.γ ^ i *
        ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖ := by
  set b : EuclideanSpace ℝ S := WithLp.toLp 2 (M.policyCostVec π)
  set r₀ : EuclideanSpace ℝ S := b - (M.policyJacobian π).toEuclideanLin θ₀
  rw [M.toLp_policyEvalResidual_eq π (θ i), M.toLp_policyEvalResidual_eq π θ₀,
    hθ.norm_residual_eq_gmresIterate (M.isUnit_policyJacobian π) i]
  let p : ℝ[X] := (1 - X) ^ i
  have hp_deg : p.natDegree ≤ i := by
    have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    exact (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left i h1)).trans (by omega)
  have hp_mem : p ∈ Polynomial.residualPolySet ℝ i := by
    rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE]
    exact ⟨Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hp_deg), by simp [p]⟩
  have hle := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate
    (M.isUnit_policyJacobian π) b θ₀ i).2 ⟨p, hp_mem, rfl⟩
  have haeval_vec : (Polynomial.aeval (M.policyJacobian π).toEuclideanLin p) r₀ =
      M.γ ^ i • ((M.policyMatrix π) ^ i).toEuclideanLin r₀ := by
    rw [Matrix.aeval_toEuclideanLin_eq]
    have hm : Polynomial.aeval (M.policyJacobian π) p = M.γ ^ i • (M.policyMatrix π) ^ i := by
      simp only [p, map_pow, map_sub, map_one, aeval_X, policyJacobian_def, sub_sub_cancel,
        smul_pow]
    rw [hm]; apply WithLp.ofLp_injective 2; simp
  dsimp only at hle
  rw [haeval_vec, norm_smul, Real.norm_of_nonneg (pow_nonneg M.γ_nonneg i)] at hle
  have hstoch := norm_toEuclideanLin_le_sqrt_card_of_isStochasticMatrix
    (isStochasticMatrix_pow (M.isStochasticMatrix_policyMatrix π) i) r₀
  exact hle.trans (by
    calc
      M.γ ^ i * ‖((M.policyMatrix π) ^ i).toEuclideanLin r₀‖
        ≤ M.γ ^ i * (Real.sqrt (Fintype.card S) * ‖r₀‖) :=
            mul_le_mul_of_nonneg_left hstoch (pow_nonneg M.γ_nonneg i)
      _ = Real.sqrt (Fintype.card S) * M.γ ^ i * ‖r₀‖ := by ring)

/-! ### Subdominant Eigenvalue, `Fin 4` Counterexample, and Repaired Ergodic Rate -/

/-- On a nonempty finite state space, `subdominantModulus (M.policyMatrix π) ∈ [0, 1)`. -/
theorem subdominantModulus_policyMatrix_mem_Ico [Nonempty S] (π : S → A) :
    subdominantModulus (M.policyMatrix π) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨subdominantModulus_nonneg _,
    M.perronRoot_policyMatrix π ▸ subdominantModulus_lt_perronRoot_of_pos
      (by rw [M.perronRoot_policyMatrix π]; exact zero_lt_one)⟩

/-- For an ergodic MDP with `h_π < |S|`, `subdominantModulus (P^π)` equals the `(h_π + 1)`-th
largest modulus (`0`-indexed entry `M.policyCyclicity π`) in the sorted eigenvalue moduli of
`P^π`. -/
theorem subdominantModulus_eq_sorted_eigenvalue_modulus [Nonempty S] {M : DiscountedMDP S A}
    (hM : M.IsErgodic) (π : S → A) (hd_lt : M.policyCyclicity π < Fintype.card S) :
    let p := ((M.policyMatrix π).map Complex.ofReal).charpoly
    let L := (p.roots.map norm).sort (· ≥ ·)
    ∃ hlen : M.policyCyclicity π < L.length,
      L[M.policyCyclicity π]'hlen = subdominantModulus (M.policyMatrix π) := by
  classical
  intro p L
  set d := M.policyCyclicity π
  set ρ₂ := subdominantModulus (M.policyMatrix π)
  have hp_card : p.roots.card = Fintype.card S := by
    rw [(Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm]
    simp [p, Matrix.charpoly_natDegree_eq_dim]
  have hlen : d < L.length := by simp [L, Multiset.length_sort, hp_card, hd_lt]
  refine ⟨hlen, ?_⟩
  have hρ_one : (M.policyMatrix π).perronRoot = 1 := M.perronRoot_policyMatrix π
  have hcnt_d : p.roots.countP (fun μ : ℂ ↦ ‖μ‖ = 1) = d := by
    simpa [p, d, policyCyclicity_def, hρ_one] using countP_roots_norm_eq_perronRoot (hM π)
  have hL_count_one : L.count 1 = d := calc
    L.count 1 = ((L : Multiset ℝ).count 1) := (Multiset.coe_count 1 L).symm
    _ = (p.roots.map norm).count 1 := by rw [Multiset.sort_eq]
    _ = p.roots.countP (fun μ : ℂ ↦ ‖μ‖ = 1) := by
      rw [Multiset.count_map, Multiset.countP_eq_card_filter]
      congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm
    _ = d := hcnt_d
  have hL_len : L.length = p.roots.card := by simp [L, Multiset.length_sort]
  have hsub_cnt : 0 < p.roots.countP (fun μ : ℂ ↦ ¬ ‖μ‖ = 1) := by
    have hcard := Multiset.card_eq_countP_add_countP (fun μ : ℂ ↦ ‖μ‖ = 1) p.roots
    rw [hp_card, hcnt_d] at hcard
    omega
  have hflt_ne : p.roots.filter (fun μ : ℂ ↦ ¬ ‖μ‖ = 1) ≠ 0 := by
    intro h0
    have hz : p.roots.countP (fun μ : ℂ ↦ ¬ ‖μ‖ = 1) = 0 := by
      rw [Multiset.countP_eq_card_filter, h0, Multiset.card_zero]
    omega
  obtain ⟨μ₁, hμ₁_flt⟩ := Multiset.exists_mem_of_ne_zero hflt_ne
  rw [Multiset.mem_filter] at hμ₁_flt
  have hμ₁_spec : μ₁ ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ₁_flt.1)
  set sub := p.roots.toFinset.filter fun μ : ℂ ↦ ‖μ‖ < (M.policyMatrix π).perronRoot
  have hsub_ne : sub.Nonempty := ⟨μ₁, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hμ₁_flt.1,
    hρ_one ▸ M.norm_lt_one_of_mem_spectrum_policyMatrix_of_norm_ne_one π hμ₁_spec hμ₁_flt.2⟩⟩
  obtain ⟨μ₀, hμ₀_sub, hμ₀_sup⟩ := Finset.exists_mem_eq_sup' hsub_ne (fun μ : ℂ ↦ ‖μ‖)
  have hρ₂_eq : ρ₂ = ‖μ₀‖ := by
    dsimp only [ρ₂]; rw [subdominantModulus_def]; dsimp only
    split_ifs with h
    · exact hμ₀_sup
    · exact absurd hsub_ne h
  have hρ₂_lt_one : ρ₂ < 1 := (M.subdominantModulus_policyMatrix_mem_Ico π).2
  have hρ₂_mem_L : ρ₂ ∈ L := by
    rw [Multiset.mem_sort (· ≥ ·), hρ₂_eq]
    exact Multiset.mem_map_of_mem norm (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hμ₀_sub).1)
  have hL_sorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort (p.roots.map norm) (· ≥ ·)
  have hL_anti : ∀ ⦃a b : ℕ⦄ (ha : a < L.length) (hb : b < L.length), a ≤ b → L[b] ≤ L[a] :=
    fun a b ha hb hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ by subst h; rfl)
      (List.pairwise_iff_getElem.mp hL_sorted a b ha hb)
  have hL_mem_le : ∀ x ∈ L, x ≤ 1 ∧ (x ≠ 1 → x ≤ ρ₂) := fun x hx ↦ by
    rw [Multiset.mem_sort (· ≥ ·), Multiset.mem_map] at hx; obtain ⟨μ, hμ_r, rfl⟩ := hx
    have hμ_sp : μ ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ_r)
    have hle1 := M.norm_le_one_of_mem_spectrum_policyMatrix π hμ_sp
    exact ⟨hle1, fun hne1 ↦ norm_le_subdominantModulus_of_lt_perronRoot hμ_sp
      (hρ_one ▸ hle1.lt_of_ne hne1)⟩
  apply le_antisymm
  · refine (hL_mem_le L[d] (List.getElem_mem hlen)).2 fun heq1 ↦ ?_
    have hrep : L.take (d + 1) = List.replicate (d + 1) 1 :=
      List.ext_getElem (by simp; omega) fun j hj1 _ ↦ by
        have hj_len : j < L.length := by simp at hj1; omega
        rw [List.getElem_take, List.getElem_replicate]
        linarith [heq1 ▸ hL_anti hj_len hlen (by simp at hj1; omega),
          (hL_mem_le L[j] (List.getElem_mem hj_len)).1]
    have hcnt_le : (L.take (d + 1)).count 1 ≤ L.count 1 :=
      (List.take_prefix (d + 1) L).count_le 1
    rw [hrep, List.count_replicate_self, hL_count_one] at hcnt_le; omega
  · obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hρ₂_mem_L
    refine hk_eq ▸ hL_anti hlen hk_lt (by
      by_contra! hk_lt_d
      have hdrop_zero : (L.drop k).count 1 = 0 := List.count_eq_zero.mpr fun hx ↦ by
        obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hx
        rw [List.getElem_drop] at hm_eq
        have hkm : k + m < L.length := by rw [List.length_drop] at hm_lt; omega
        linarith [hk_eq ▸ hL_anti hk_lt hkm (by omega)]
      have hcnt : L.count 1 = (L.take k).count 1 := by
        calc
          L.count 1 = (L.take k ++ L.drop k).count 1 := by rw [List.take_append_drop]
          _ = (L.take k).count 1 + (L.drop k).count 1 := List.count_append
          _ = (L.take k).count 1 := by rw [hdrop_zero, add_zero]
      have hle_len : (L.take k).count 1 ≤ k := List.count_le_length.trans (by simp)
      omega)

/-- Four-state regular MDP counterexample (`P i j ≥ 3 / 20 > 0`, `h_π = 1 < 4`,
`charpoly(P^π) = (X - 1) X^3`, `subdominantModulus(P^π) = 0`) where Jordan block size `b(0) = 3`
gives `1 / 100 ≤ ‖Φ^π(θ_3)‖_2` at `i = 2 ≥ h_π + 1`, refuting `C₂ |λ_{h_π + 1}|^i` contraction. -/
theorem not_gmres_ergodic_bound_zero_subdominant_fin_four :
    ∃ M : DiscountedMDP (Fin 4) (Fin 1),
      M.IsRegular ∧ M.IsErgodic ∧ M.policyCyclicity 0 = 1 ∧
      subdominantModulus (M.policyMatrix 0) = 0 ∧
      (1 / 100 : ℝ) ≤
        ‖WithLp.toLp 2 (M.policyEvalResidual 0 (M.peGmresIterate 0 0 3).ofLp)‖ ∧
      ¬ ∃ C₂ > 0, ∀ i ≥ M.policyCyclicity 0 + 1,
          ‖WithLp.toLp 2
              (M.policyEvalResidual 0 (M.peGmresIterate 0 0 (M.policyCyclicity 0 + i)).ofLp)‖ ≤
            C₂ * (subdominantModulus (M.policyMatrix 0)) ^ i *
              ‖WithLp.toLp 2 (M.policyEvalResidual 0 (0 : EuclideanSpace ℝ (Fin 4)).ofLp)‖ := by
  let w₁ : Fin 4 → ℝ := ![1, 1, -1, -1]
  let w₂ : Fin 4 → ℝ := ![1, -1, 1, -1]
  let w₃ : Fin 4 → ℝ := ![1, -1, -1, 1]
  let P0 : Fin 4 → Fin 4 → ℝ := fun i j ↦ 1 / 4 + (1 / 20 : ℝ) * (w₁ i * w₂ j + w₂ i * w₃ j)
  have hP0_pos : ∀ i j : Fin 4, 3 / 20 ≤ P0 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [P0, w₁, w₂, w₃] <;> norm_num
  let M : DiscountedMDP (Fin 4) (Fin 1) :=
    { P := fun i _ j ↦ P0 i j, g := fun i _ ↦ 1 + w₃ i, R := 2, γ := 1 / 2
      isKernel := by
        rw [isMDPTransitionKernel_iff]; intro _
        exact ⟨fun i j ↦ by linarith [hP0_pos i j], fun i ↦ by
          fin_cases i <;> simp [P0, w₁, w₂, w₃, Fin.sum_univ_four] <;> norm_num⟩
      cost_le := fun i _ ↦ by fin_cases i <;> simp [w₃] <;> norm_num
      R_pos := by norm_num, γ_pos := by norm_num, γ_lt_one := by norm_num }
  have hreg : M.IsRegular := by
    rw [isRegular_iff]; intro π; rw [Subsingleton.elim π 0]
    refine ⟨fun i j ↦ M.policyMatrix_nonneg 0 i j, 1, zero_lt_one, fun i j ↦ ?_⟩
    rw [pow_one, policyMatrix_apply]; exact lt_of_lt_of_le (by norm_num) (hP0_pos i j)
  have hcyc : M.policyCyclicity 0 = 1 :=
    (M.isRegular_iff_isErgodic_and_policyCyclicity_eq_one.mp hreg).2 0
  let H₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 2 : ℝ) • Matrix.of ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
  have hH₄_sq : H₄ * H₄ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H₄, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  let T₄ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 0, 1 / 5, 0], ![0, 0, 0, 1 / 5], ![0, 0, 0, 0]]
  have hconj : H₄ * M.policyMatrix 0 * H₄ = T₄ := by
    have hPm : M.policyMatrix 0 = Matrix.of P0 := by
      ext i j; simp [M]
    rw [hPm]
    have hP0_val : ∀ i j : Fin 4,
        P0 i j = 1 / 4 + (1 / 20 : ℝ) * (w₁ i * w₂ j + w₂ i * w₃ j) := fun _ _ ↦ rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [H₄, T₄, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Fin.sum_univ_four, hP0_val, w₁, w₂, w₃, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  have hT_ut : T₄.BlockTriangular id := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [T₄] at hij ⊢
  have hchar_c : ((M.policyMatrix 0).map Complex.ofReal).charpoly = (X - 1) * X ^ 3 := by
    have hsim : T₄.charpoly = (M.policyMatrix 0).charpoly := by
      rw [← hconj, Matrix.charpoly_mul_comm (H₄ * M.policyMatrix 0) H₄,
        ← Matrix.mul_assoc, hH₄_sq, Matrix.one_mul]
    have hreal : (M.policyMatrix 0).charpoly = (X - 1) * X ^ 3 := by
      rw [← hsim, Matrix.charpoly_of_isUpperTriangular T₄ hT_ut]
      simp [T₄, Fin.prod_univ_four]; ring
    change ((M.policyMatrix 0).map Complex.ofRealHom).charpoly = _
    rw [Matrix.charpoly_map, hreal]; simp
  have hsub0 : subdominantModulus (M.policyMatrix 0) = 0 := by
    classical
    refine le_antisymm ?_ (subdominantModulus_nonneg _)
    rw [subdominantModulus_def]; dsimp only; split_ifs with h
    · refine Finset.sup'_le h _ fun μ hμ ↦ ?_
      obtain ⟨hμ_r, hμ_lt⟩ := Finset.mem_filter.mp hμ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
        hchar_c] at hμ_r
      simp only [Polynomial.IsRoot, eval_mul, eval_sub, eval_X, eval_one, eval_pow, mul_eq_zero,
        sub_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true,
        and_true] at hμ_r
      rcases hμ_r with rfl | rfl
      · rw [M.perronRoot_policyMatrix 0, norm_one] at hμ_lt; exact absurd hμ_lt (lt_irrefl 1)
      · simp
    · exact le_rfl
  have hres_lb : (1 / 100 : ℝ) ≤
      ‖WithLp.toLp 2 (M.policyEvalResidual 0 (M.peGmresIterate 0 0 3).ofLp)‖ := by
    let u : Fin 4 → ℝ := ![-129, -55, 85, 131]
    set J := M.policyJacobian 0; set b_vec := M.policyCostVec 0
    set θ₃ := M.peGmresIterate 0 0 3
    have hmem : θ₃ ∈ Module.End.krylovSubspace J.toEuclideanLin (WithLp.toLp 2 b_vec) 3 := by
      simpa [θ₃, peGmresIterate_def] using J.gmresIterate_sub_mem_krylovSubspace
        (M.isUnit_policyJacobian 0) (WithLp.toLp 2 b_vec) 0 3
    obtain ⟨q, hq_deg, hq_eq⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hmem
    have hq_sum : q = C (q.coeff 0) + C (q.coeff 1) * X + C (q.coeff 2) * X ^ 2 := by
      ext k
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · simp
      · have hzero : q.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hq_deg).trans_le (Nat.cast_le.mpr (by omega)))
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hzero]
        simp
    have hθ₃_vec : θ₃.ofLp =
        q.coeff 0 • b_vec + q.coeff 1 • (J *ᵥ b_vec) + q.coeff 2 • (J *ᵥ (J *ᵥ b_vec)) := by
      have h1 : (aeval J.toEuclideanLin q) (WithLp.toLp 2 b_vec) = θ₃ := hq_eq
      rw [Matrix.aeval_toEuclideanLin_eq, hq_sum] at h1
      simpa [toLpLin_apply, Algebra.algebraMap_eq_smul_one, add_mulVec, smul_mulVec, sq,
        mulVec_mulVec] using (congr_arg (WithLp.ofLp (p := 2)) h1).symm
    have hu_b : u ⬝ᵥ b_vec = 4 := by
      simp [u, b_vec, M, w₃, dotProduct, Fin.sum_univ_four]; norm_num
    have hu_J1 : u ⬝ᵥ (J *ᵥ b_vec) = 0 := by
      simp [u, J, b_vec, policyJacobian_def, M, P0, w₁, w₂, w₃, mulVec, dotProduct,
        Fin.sum_univ_four]; norm_num
    have hu_J2 : u ⬝ᵥ (J *ᵥ (J *ᵥ b_vec)) = 0 := by
      simp [u, J, b_vec, policyJacobian_def, M, P0, w₁, w₂, w₃, mulVec, dotProduct,
        Fin.sum_univ_four]; norm_num
    have hu_J3 : u ⬝ᵥ (J *ᵥ (J *ᵥ (J *ᵥ b_vec))) = 0 := by
      simp [u, J, b_vec, policyJacobian_def, M, P0, w₁, w₂, w₃, mulVec, dotProduct,
        Fin.sum_univ_four]; norm_num
    have hu_res : u ⬝ᵥ M.policyEvalResidual 0 θ₃.ofLp = 4 := by
      rw [policyEvalResidual_def, hθ₃_vec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
        mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, hu_b, hu_J1, hu_J2, hu_J3]; simp
    set r₃ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (M.policyEvalResidual 0 θ₃.ofLp)
    have h4_le : (4 : ℝ) ≤ 400 * ‖r₃‖ :=
      calc
        (4 : ℝ) = |u ⬝ᵥ r₃.ofLp| := by rw [hu_res]; norm_num
        _ ≤ ∑ j : Fin 4, |u j| * |r₃.ofLp j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ j : Fin 4, |u j| * ‖r₃‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le r₃ j) (abs_nonneg _)
        _ = 400 * ‖r₃‖ := by
            rw [← Finset.sum_mul]
            have hsum_u : ∑ j : Fin 4, |u j| = 400 := by simp [u, Fin.sum_univ_four]; norm_num
            rw [hsum_u]
    linarith
  refine ⟨M, hreg, hreg.isErgodic, hcyc, hsub0, hres_lb, ?_⟩
  rintro ⟨C₂, -, hbound⟩
  have h2 := hbound 2 (by rw [hcyc])
  rw [hcyc, hsub0] at h2; norm_num at h2
  rw [h2, WithLp.toLp_zero, norm_zero] at hres_lb; norm_num at hres_lb

/-- Peripheral annihilation lemma for ergodic MDPs: every complex eigenvector of `P^π` in
`range(I - (P^π)^{h_π})` has eigenvalue modulus bounded by `subdominantModulus (P^π)`. -/
private theorem norm_le_subdominantModulus_on_range_one_sub_pow [Nonempty S]
    {M : DiscountedMDP S A} (hM : M.IsErgodic) (π : S → A) {z : S → ℂ} {μ : ℂ}
    (hz_mem : ∃ y : S → ℂ, ((1 : Matrix S S ℂ) - ((M.policyMatrix π).map Complex.ofReal) ^
      M.policyCyclicity π) *ᵥ y = z)
    (hz_ne : z ≠ 0) (hPz : (M.policyMatrix π).map Complex.ofReal *ᵥ z = μ • z) :
    ‖μ‖ ≤ subdominantModulus (M.policyMatrix π) := by
  set d := M.policyCyclicity π; set P_c := (M.policyMatrix π).map Complex.ofReal
  have hμ_spec : μ ∈ spectrum ℂ P_c :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz_ne, hPz⟩
  have hμ_le1 : ‖μ‖ ≤ 1 := M.norm_le_one_of_mem_spectrum_policyMatrix π hμ_spec
  by_cases hμ_eq1 : ‖μ‖ = 1
  · exfalso; have hρ1 : (M.policyMatrix π).perronRoot = 1 := M.perronRoot_policyMatrix π
    obtain ⟨ζ, hζ_pow, hμ_ζ⟩ := (mem_spectrum_and_norm_eq_perronRoot_iff (hM π)).mp
      ⟨hμ_spec, hρ1.symm ▸ hμ_eq1⟩
    rw [hρ1, Complex.ofReal_one, one_mul] at hμ_ζ
    have hμ_pow : μ ^ d = 1 := by
      dsimp only [d]
      rw [hM.policyCyclicity_eq_matrixPeriod π, hμ_ζ, hζ_pow]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr
      (by simp [Polynomial.IsRoot, hμ_pow] : (X ^ d - 1 : ℂ[X]).IsRoot μ)
    obtain ⟨y, hy⟩ := hz_mem
    let fP : Module.End ℂ (S → ℂ) := Matrix.toLin' P_c
    let g : Module.End ℂ (S → ℂ) := fP - μ • (1 : Module.End ℂ (S → ℂ))
    let y' : S → ℂ := (aeval fP q) y
    have hgz : g z = 0 := by simp [g, fP, Matrix.toLin'_apply, hPz]
    have hgy' : g y' = -z := by
      have haeval := congr_arg (fun r : ℂ[X] ↦ (aeval fP r) y) hq
      simp only [map_sub, map_pow, map_one, aeval_X, map_mul, aeval_C,
        Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] at haeval
      change (fP - μ • 1) y' = -z; rw [← haeval, ← hy]
      have hpow_lin : (fP ^ d) y = (P_c ^ d) *ᵥ y := by
        have hpow := LinearMap.congr_fun (Matrix.toLin'_pow P_c d) y
        exact hpow.symm
      ext s; simp [hpow_lin, sub_mulVec]
    let E := Module.End.maxGenEigenspace fP μ
    let e₁ : E := ⟨z, (Module.End.mem_maxGenEigenspace fP μ z).mpr ⟨1, by simpa [g] using hgz⟩⟩
    let e₂ : E := ⟨y', (Module.End.mem_maxGenEigenspace fP μ y').mpr ⟨2, by
      change (g ^ 2) y' = 0; rw [sq, mul_apply_eq_comp, hgy', map_neg, hgz, neg_zero]⟩⟩
    have hli : LinearIndependent ℂ ![e₁, e₂] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      have hc_val : c 0 • z + c 1 • y' = 0 := congr_arg Subtype.val hc
      have hgc := congr_arg g hc_val
      rw [map_add, map_smul, map_smul, map_zero, hgz, hgy', smul_zero, zero_add, smul_neg,
        neg_eq_zero, smul_eq_zero] at hgc
      have hc1 : c 1 = 0 := hgc.resolve_right hz_ne
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc_val
      have hc0 : c 0 = 0 := hc_val.resolve_right hz_ne
      intro j; fin_cases j <;> assumption
    have h2_le : 2 ≤ Module.finrank ℂ E := by simpa using hli.fintype_card_le_finrank
    have hdim1 : Module.finrank ℂ E = 1 := by
      rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin']
      exact hM.rootMultiplicity_eq_one_of_norm_eq_one π hμ_spec hμ_eq1
    omega
  · exact norm_le_subdominantModulus_of_lt_perronRoot hμ_spec
      (M.perronRoot_policyMatrix π ▸ hμ_le1.lt_of_ne hμ_eq1)

/-- Helper polynomial evaluation of the cyclic-annihilating residual polynomial at `I - γ P^π`. -/
private theorem residualPoly_ergodic_mem_and_aeval (π : S → A) {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    let P := M.policyMatrix π
    let p_di : ℝ[X] := (M.γ ^ d - 1)⁻¹ • (C (M.γ ^ d) - (1 - X) ^ d) * (1 - X) ^ i
    p_di ∈ Polynomial.residualPolySet ℝ (d + i) ∧
      Polynomial.aeval (M.policyJacobian π) p_di =
        (-(M.γ ^ d / (1 - M.γ ^ d))) • (M.γ ^ i • ((1 - P ^ d) * P ^ i)) := by
  intro P p_di
  have hγd_lt1 : M.γ ^ d < 1 := pow_lt_one₀ M.γ_nonneg M.γ_lt_one (by omega)
  have hγd_sub_1_ne : M.γ ^ d - 1 ≠ 0 := by linarith
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
  have hd_deg : ((1 - X : ℝ[X]) ^ d).natDegree ≤ d :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left d h1X)).trans (by omega)
  have hi_deg : ((1 - X : ℝ[X]) ^ i).natDegree ≤ i :=
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left i h1X)).trans (by omega)
  have hsmul_deg : ((M.γ ^ d - 1)⁻¹ • (C (M.γ ^ d) - (1 - X) ^ d)).natDegree ≤ d :=
    (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans
        (by simp only [natDegree_C, zero_le, max_eq_right]; exact hd_deg))
  have hp_deg : p_di.natDegree ≤ d + i :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hsmul_deg hi_deg)
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mem_residualPolySet_iff, Polynomial.mem_degreeLE]
    exact ⟨Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hp_deg),
      by simp [p_di, inv_mul_cancel₀ hγd_sub_1_ne]⟩
  · simp only [p_di, map_mul, map_smul, map_sub, map_pow, map_one, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, policyJacobian_def, sub_sub_cancel, smul_pow, one_pow]
    rw [← smul_sub (M.γ ^ d) (1 : Matrix S S ℝ) (P ^ d), smul_smul, Matrix.smul_mul,
      Matrix.mul_smul]
    congr 1; rw [show M.γ ^ d - 1 = -(1 - M.γ ^ d) by ring, inv_neg, neg_mul, div_eq_inv_mul]

/-- Repaired asymptotic GMRES contraction for ergodic MDPs when `0 < subdominantModulus (P^π)`:
`‖Φ^π(θ_{h_π + i})‖_2 ≤ C₂ · (subdominantModulus (P^π))^i · ‖Φ^π(θ_0)‖_2` for all `i ≥ 0`. -/
theorem gmres_ergodic_contraction_of_subdominantModulus_pos [Nonempty S] {M : DiscountedMDP S A}
    (hM : M.IsErgodic) (π : S → A) (_hd_lt : M.policyCyclicity π < Fintype.card S)
    (hρ₂ : 0 < subdominantModulus (M.policyMatrix π)) :
    ∃ C₂ > 0, ∀ (θ₀ : EuclideanSpace ℝ S) (θ : ℕ → EuclideanSpace ℝ S),
      (M.policyJacobian π).IsGMRESSeq (WithLp.toLp 2 (M.policyCostVec π)) θ₀ θ →
      ∀ i : ℕ,
        ‖WithLp.toLp 2 (M.policyEvalResidual π (θ (M.policyCyclicity π + i)).ofLp)‖ ≤
          C₂ * (subdominantModulus (M.policyMatrix π)) ^ i *
            ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖ := by
  set d := M.policyCyclicity π; set P := M.policyMatrix π; set ρ₂ := subdominantModulus P
  have hd_ge1 : 1 ≤ d := hM.one_le_policyCyclicity π
  have h1_sub_γd_pos : 0 < 1 - M.γ ^ d :=
    sub_pos.mpr (pow_lt_one₀ M.γ_nonneg M.γ_lt_one (by omega))
  set P_c : Matrix S S ℂ := P.map Complex.ofReal
  set fP : Module.End ℂ (EuclideanSpace ℂ S) := P_c.toEuclideanLin
  set fQ : Module.End ℂ (EuclideanSpace ℂ S) := ((1 - P ^ d).map Complex.ofReal).toEuclideanLin
  have hfP_pow (k : ℕ) (v : EuclideanSpace ℂ S) :
      (fP ^ k) v = ((P ^ k).map Complex.ofReal).toEuclideanLin v := by
    induction k generalizing v with
    | zero =>
      apply WithLp.ofLp_injective 2; ext s
      simp only [pow_zero, one_apply_eq_self, toLpLin_apply, mulVec, dotProduct]
      rw [Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
      have hsum : (∑ x : S, (1 : Matrix S S ℂ) s x * v.ofLp x) = v.ofLp s := by
        rw [Finset.sum_eq_single s (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun hs ↦ absurd (Finset.mem_univ s) hs)]
        simp
      exact hsum.symm
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih v]; apply WithLp.ofLp_injective 2
      have hmap : (P ^ (k + 1)).map Complex.ofReal = P_c * (P ^ k).map Complex.ofReal := by
        change (P ^ (k + 1)).map Complex.ofRealHom =
          P.map Complex.ofRealHom * (P ^ k).map Complex.ofRealHom
        rw [pow_succ', Matrix.map_mul]
      simp [hmap, fP, toLpLin_apply, mulVec_mulVec]
  set W : Submodule ℂ (EuclideanSpace ℂ S) := LinearMap.range fQ
  have hW_inv : ∀ w ∈ W, fP w ∈ W := by
    rintro _ ⟨y, rfl⟩; refine ⟨fP y, ?_⟩; apply WithLp.ofLp_injective 2
    have hcomm : (1 - P ^ d) * P = P * (1 - P ^ d) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, ← pow_succ, ← pow_succ']
    have hmap : ((1 - P ^ d).map Complex.ofReal) * P_c =
        P_c * ((1 - P ^ d).map Complex.ofReal) := by
      change ((1 - P ^ d).map Complex.ofRealHom) * P.map Complex.ofRealHom = _
      rw [← Matrix.map_mul, hcomm, Matrix.map_mul]; rfl
    have hfl : (fP (fQ y)).ofLp = P_c *ᵥ (((1 - P ^ d).map Complex.ofReal) *ᵥ y.ofLp) := rfl
    have hfr : (fQ (fP y)).ofLp = ((1 - P ^ d).map Complex.ofReal) *ᵥ (P_c *ᵥ y.ofLp) := rfl
    rw [hfl, hfr, mulVec_mulVec, mulVec_mulVec, hmap]
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  set T_lin : Module.End ℂ W := fP.restrict hW_inv
  set T_L : W →L[ℂ] W := LinearMap.toContinuousLinearMap T_lin
  set a : W →L[ℂ] W := (M.γ : ℂ) • T_L
  have hgr_lt : gelfandRadius a < ρ₂ := by
    by_cases hsub : Subsingleton W
    · rw [Subsingleton.elim a 0, gelfandRadius_zero]; exact hρ₂
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      have : Nontrivial (W →L[ℂ] W) := ⟨1, 0, fun h10 ↦ by
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        exact hw (by simpa using congr_arg (fun f : W →L[ℂ] W ↦ f w) h10)⟩
      have hspec_a : ∀ z ∈ spectrum ℂ a, ‖z‖₊ < (⟨ρ₂, hρ₂.le⟩ : ℝ≥0) := fun z hz ↦ by
        have hγ_c_ne : (M.γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.γ_pos.ne'
        set μ : ℂ := (M.γ : ℂ)⁻¹ * z
        have hker_ne : LinearMap.ker (μ • (1 : Module.End ℂ W) - T_lin) ≠ ⊥ := by
          intro hker
          have hinj := LinearMap.ker_eq_bot.mp hker
          let eqv : W ≃ₗ[ℂ] W := LinearEquiv.ofBijective _
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
          let eL : W ≃L[ℂ] W := eqv.toContinuousLinearEquiv
          let uL : (W →L[ℂ] W)ˣ :=
            { val := (M.γ : ℂ) • (eL : W →L[ℂ] W), inv := (M.γ : ℂ)⁻¹ • (eL.symm : W →L[ℂ] W)
              val_inv := by
                ext w i
                have h1 : (((M.γ : ℂ) • (eL : W →L[ℂ] W)) *
                    ((M.γ : ℂ)⁻¹ • (eL.symm : W →L[ℂ] W))) w = w := by
                  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
                  simp only [smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
                    eL.apply_symm_apply]
                  rw [smul_smul, inv_mul_cancel₀ hγ_c_ne, one_smul]
                exact congr_fun (congr_arg (fun x : W ↦ x.val.ofLp) h1) i
              inv_val := by
                ext w i
                have h1 : (((M.γ : ℂ)⁻¹ • (eL.symm : W →L[ℂ] W)) *
                    ((M.γ : ℂ) • (eL : W →L[ℂ] W))) w = w := by
                  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
                  simp only [smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
                    eL.symm_apply_apply]
                  rw [smul_smul, mul_inv_cancel₀ hγ_c_ne, one_smul]
                exact congr_fun (congr_arg (fun x : W ↦ x.val.ofLp) h1) i }
          refine hz ⟨uL, ?_⟩
          ext w i
          have h1 : (uL : W →L[ℂ] W) w = (algebraMap ℂ (W →L[ℂ] W) z - a) w := by
            simp only [uL, smul_apply, ContinuousLinearEquiv.coe_coe, sub_apply,
              Algebra.algebraMap_eq_smul_one, one_apply_eq_self]
            change (M.γ : ℂ) • (μ • w - T_lin w) = z • w - (M.γ : ℂ) • T_lin w
            rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hγ_c_ne]
          exact congr_fun (congr_arg (fun x : W ↦ x.val.ofLp) h1) i
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hfPw : fP w.val = μ • w.val :=
          congr_arg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hw_mem)).symm
        obtain ⟨y_lp, hy_lp⟩ := w.property
        have hy_range : ∃ y : S → ℂ, (1 - P_c ^ d) *ᵥ y = w.val.ofLp := by
          refine ⟨y_lp.ofLp, ?_⟩
          have h1 := congr_arg (WithLp.ofLp (p := 2)) hy_lp
          have hmap : (1 - P ^ d).map Complex.ofReal = 1 - P_c ^ d := by
            change (1 - P ^ d).map Complex.ofRealHom = 1 - (P.map Complex.ofRealHom) ^ d
            rw [Matrix.map_sub _ (map_sub Complex.ofRealHom),
              Matrix.map_one Complex.ofRealHom (map_zero Complex.ofRealHom)
                (map_one Complex.ofRealHom), Matrix.map_pow]
          have hq_val : (fQ y_lp).ofLp = ((1 - P ^ d).map Complex.ofReal) *ᵥ y_lp.ofLp := rfl
          rwa [hq_val, hmap] at h1
        have hμ_le : ‖μ‖ ≤ ρ₂ := norm_le_subdominantModulus_on_range_one_sub_pow hM π hy_range
          (fun h0 ↦ hw_ne (Subtype.ext (WithLp.ofLp_injective 2 h0)))
          (by simpa [fP, toLpLin_apply] using congr_arg (WithLp.ofLp (p := 2)) hfPw)
        have hz_lt : ‖z‖ < ρ₂ := by
          rw [show z = (M.γ : ℂ) * μ by dsimp [μ]; exact (mul_inv_cancel_left₀ hγ_c_ne z).symm,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg M.γ_nonneg]
          exact (mul_le_mul_of_nonneg_left hμ_le M.γ_nonneg).trans_lt
            (by simpa using mul_lt_mul_of_pos_right M.γ_lt_one hρ₂)
        exact_mod_cast hz_lt
      have hsr := spectrum.spectralRadius_lt_of_forall_lt a hspec_a
      rw [spectrum.spectralRadius_eq_gelfandRadius] at hsr
      exact (ENNReal.ofReal_lt_ofReal_iff hρ₂).mp
        ((ENNReal.ofReal_eq_coe_nnreal hρ₂.le).symm ▸ hsr)
  obtain ⟨C_W, hCW_pos, ha_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hgr_lt
  set fQ_L : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S := LinearMap.toContinuousLinearMap fQ
  let C_scale : ℝ := M.γ ^ d / (1 - M.γ ^ d)
  have hCscale_pos : 0 < C_scale := div_pos (pow_pos M.γ_pos d) h1_sub_γd_pos
  let C₂ : ℝ := C_scale * C_W * max 1 ‖fQ_L‖
  refine ⟨C₂, by positivity, fun θ₀ θ hθ i ↦ ?_⟩
  set b : EuclideanSpace ℝ S := WithLp.toLp 2 (M.policyCostVec π)
  set r₀ : EuclideanSpace ℝ S := b - (M.policyJacobian π).toEuclideanLin θ₀
  rw [M.toLp_policyEvalResidual_eq π (θ (d + i)), M.toLp_policyEvalResidual_eq π θ₀,
    hθ.norm_residual_eq_gmresIterate (M.isUnit_policyJacobian π) (d + i)]
  obtain ⟨hp_mem, haeval_mat⟩ := M.residualPoly_ergodic_mem_and_aeval π hd_ge1 i
  have hle_gmres := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate
    (M.isUnit_policyJacobian π) b θ₀ (d + i)).2 ⟨_, hp_mem, rfl⟩
  dsimp only at hle_gmres
  rw [Matrix.aeval_toEuclideanLin_eq, haeval_mat] at hle_gmres
  let r₀_c : EuclideanSpace ℂ S := WithLp.toLp 2 (fun s ↦ (r₀.ofLp s : ℂ))
  have hr₀_norm : ‖r₀_c‖ = ‖r₀‖ := by
    have hsq : ‖r₀_c‖ ^ 2 = ‖r₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [r₀_c]
    rw [← Real.sqrt_sq (norm_nonneg r₀_c), ← Real.sqrt_sq (norm_nonneg r₀), hsq]
  let w₀ : W := ⟨fQ r₀_c, LinearMap.mem_range_self fQ r₀_c⟩
  have hw₀_norm : ‖w₀‖ ≤ max 1 ‖fQ_L‖ * ‖r₀‖ :=
    (ContinuousLinearMap.le_opNorm fQ_L r₀_c).trans
      (hr₀_norm ▸ mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  have ha_val (k : ℕ) : ((a ^ k) w₀).val = (M.γ : ℂ) ^ k • (fP ^ k) w₀.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (M.γ : ℂ) • fP (((a ^ k) w₀).val) = _
      rw [ih, map_smul, smul_smul, ← pow_succ' (M.γ : ℂ) k, pow_succ' fP k, mul_apply_eq_comp]
  have hvec_eq (s : S) : (((a ^ i) w₀).val).ofLp s =
      (((M.γ ^ i • ((1 - P ^ d) * P ^ i)) *ᵥ r₀.ofLp) s : ℂ) := by
    have hcomm : P ^ i * (1 - P ^ d) = (1 - P ^ d) * P ^ i := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_add, ← pow_add, add_comm]
    rw [ha_val i, hfP_pow i w₀.val]
    change (M.γ : ℂ) ^ i * (((P ^ i).map Complex.ofReal *ᵥ
      (((1 - P ^ d).map Complex.ofReal) *ᵥ r₀_c.ofLp)) s) = _
    have hm : ((P ^ i).map Complex.ofReal) * ((1 - P ^ d).map Complex.ofReal) =
        ((P ^ i * (1 - P ^ d)).map Complex.ofRealHom) :=
      (Matrix.map_mul (L := P ^ i) (M := 1 - P ^ d) (f := Complex.ofRealHom)).symm
    rw [mulVec_mulVec, hm, hcomm]
    simp [r₀_c, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hnorm_eq : ‖(M.γ ^ i • ((1 - P ^ d) * P ^ i)).toEuclideanLin r₀‖ = ‖(a ^ i) w₀‖ := by
    have hsq : ‖(M.γ ^ i • ((1 - P ^ d) * P ^ i)).toEuclideanLin r₀‖ ^ 2 =
        ‖((a ^ i) w₀).val‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      change (((M.γ ^ i • ((1 - P ^ d) * P ^ i)) *ᵥ r₀.ofLp) s) ^ 2 =
        ‖(((a ^ i) w₀).val).ofLp s‖ ^ 2
      rw [hvec_eq s, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg ((a ^ i) w₀)), hsq,
      Submodule.norm_coe]
  have hsmul_norm : ‖((-C_scale) • (M.γ ^ i • ((1 - P ^ d) * P ^ i))).toEuclideanLin r₀‖ =
      C_scale * ‖(a ^ i) w₀‖ := by
    have hlin : ((-C_scale) • (M.γ ^ i • ((1 - P ^ d) * P ^ i))).toEuclideanLin r₀ =
        (-C_scale) • ((M.γ ^ i • ((1 - P ^ d) * P ^ i)).toEuclideanLin r₀) := by
      apply WithLp.ofLp_injective 2; simp
    rw [hlin, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hCscale_pos, hnorm_eq]
  rw [hsmul_norm] at hle_gmres
  have hop_le : ‖(a ^ i) w₀‖ ≤ C_W * ρ₂ ^ i * (max 1 ‖fQ_L‖ * ‖r₀‖) :=
    (ContinuousLinearMap.le_opNorm (a ^ i) w₀).trans
      (mul_le_mul (ha_pow i) hw₀_norm (norm_nonneg w₀) (by positivity))
  exact hle_gmres.trans ((mul_le_mul_of_nonneg_left hop_le hCscale_pos.le).trans_eq
    (by dsimp [C₂]; ring))

/-- Regular MDP specialization (`h_π = 1`): when `M.IsRegular`, `[Nontrivial S]`, and
`0 < subdominantModulus (P^π)`, `‖Φ^π(θ_i)‖_2 ≤ C₂ · (subdominantModulus (P^π))^i · ‖Φ^π(θ_0)‖_2`
for all `i ≥ 0`. -/
theorem gmres_regular_contraction_of_subdominantModulus_pos [Nontrivial S] {M : DiscountedMDP S A}
    (hM : M.IsRegular) (π : S → A) (hρ₂ : 0 < subdominantModulus (M.policyMatrix π)) :
    ∃ C₂ > 0, ∀ (θ₀ : EuclideanSpace ℝ S) (θ : ℕ → EuclideanSpace ℝ S),
      (M.policyJacobian π).IsGMRESSeq (WithLp.toLp 2 (M.policyCostVec π)) θ₀ θ →
      ∀ i : ℕ, ‖WithLp.toLp 2 (M.policyEvalResidual π (θ i).ofLp)‖ ≤
        C₂ * (subdominantModulus (M.policyMatrix π)) ^ i *
          ‖WithLp.toLp 2 (M.policyEvalResidual π θ₀.ofLp)‖ := by
  have hcyc : M.policyCyclicity π = 1 :=
    (M.isRegular_iff_isErgodic_and_policyCyclicity_eq_one.mp hM).2 π
  obtain ⟨C', hC'_pos, hbound⟩ := gmres_ergodic_contraction_of_subdominantModulus_pos
    hM.isErgodic π (hcyc ▸ Fintype.one_lt_card) hρ₂
  set ρ₂ := subdominantModulus (M.policyMatrix π)
  refine ⟨max 1 (C' * ρ₂⁻¹), by positivity, fun θ₀ θ hθ i ↦ ?_⟩
  rcases i with _ | j
  · rw [(Matrix.isGMRESSeq_iff.mp hθ).1, pow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 _)
  · have hj := hbound θ₀ θ hθ j
    rw [hcyc, Nat.add_comm 1 j] at hj; refine hj.trans ?_
    have heq : C' * ρ₂⁻¹ * ρ₂ ^ (j + 1) = C' * ρ₂ ^ j := by
      rw [pow_succ', ← mul_assoc, mul_assoc C' ρ₂⁻¹ ρ₂, inv_mul_cancel₀ hρ₂.ne', mul_one]
    rw [← heq]; gcongr; exact le_max_right 1 _

/-- Exact GMRES termination when `subdominantModulus (P^π) = 0`: for an ergodic MDP with
`h_π < |S|`, every GMRES sequence satisfies `Φ^π(θ_{h_π + i}) = 0` and `θ_{h_π + i} = V^π` for all
`i ≥ |S| - h_π`. -/
theorem gmres_ergodic_eq_zero_of_subdominantModulus_eq_zero [Nonempty S] {M : DiscountedMDP S A}
    (hM : M.IsErgodic) (π : S → A) (_hd_lt : M.policyCyclicity π < Fintype.card S)
    (hρ₀ : subdominantModulus (M.policyMatrix π) = 0)
    {θ₀ : EuclideanSpace ℝ S} {θ : ℕ → EuclideanSpace ℝ S}
    (hθ : (M.policyJacobian π).IsGMRESSeq (WithLp.toLp 2 (M.policyCostVec π)) θ₀ θ)
    {i : ℕ} (hi : Fintype.card S - M.policyCyclicity π ≤ i) :
    M.policyEvalResidual π (θ (M.policyCyclicity π + i)).ofLp = 0 ∧
      (θ (M.policyCyclicity π + i)).ofLp = M.policyCost π := by
  classical
  set d := M.policyCyclicity π; set P := M.policyMatrix π; set P_c := P.map Complex.ofReal
  have hd_ge1 : 1 ≤ d := hM.one_le_policyCyclicity π
  let gP : Module.End ℂ (S → ℂ) := Matrix.toLin' P_c
  let gQ : Module.End ℂ (S → ℂ) := Matrix.toLin' (1 - P_c ^ d)
  let W' : Submodule ℂ (S → ℂ) := LinearMap.range gQ
  have hW'_inv : ∀ w ∈ W', gP w ∈ W' := by
    rintro _ ⟨y, rfl⟩; refine ⟨gP y, ?_⟩
    have hcomm : P_c * (1 - P_c ^ d) = (1 - P_c ^ d) * P_c := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_succ', ← pow_succ]
    have hgl : gP (gQ y) = P_c *ᵥ ((1 - P_c ^ d) *ᵥ y) := rfl
    have hgr : gQ (gP y) = (1 - P_c ^ d) *ᵥ (P_c *ᵥ y) := rfl
    rw [hgl, hgr, mulVec_mulVec, mulVec_mulVec, hcomm]
  have hW' : W' ≤ W'.comap gP := hW'_inv
  let r₁ := (gP.restrict hW'_inv).charpoly; let r₂ := (W'.mapQ W' gP hW').charpoly
  have hchar_fac : P_c.charpoly = r₁ * r₂ := by
    rw [← Matrix.charpoly_toLin' P_c]
    exact LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W' gP hW'
  have hr₁_zero : ∀ μ ∈ r₁.roots, μ = 0 := fun μ hμ ↦ by
    have heig := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr
      (Polynomial.isRoot_of_mem_roots hμ)
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Module.End.hasEigenvalue_iff.mp heig)
    obtain ⟨y, hy⟩ := w.property
    have hle0 := norm_le_subdominantModulus_on_range_one_sub_pow hM π ⟨y, hy⟩
      (fun h0 ↦ hw_ne (Subtype.ext h0))
      (congr_arg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem))
    rw [hρ₀] at hle0; exact norm_le_zero_iff.mp hle0
  have hr₁_eq : r₁ = X ^ r₁.natDegree := by
    have hprod := (IsAlgClosed.splits r₁).eq_prod_roots_of_monic (LinearMap.charpoly_monic _)
    have hmap : r₁.roots.map (fun a ↦ X - C a) = Multiset.replicate r₁.roots.card X := by
      calc
        r₁.roots.map (fun a ↦ X - C a) = r₁.roots.map (Function.const ℂ X) :=
          Multiset.map_congr rfl fun a ha ↦ by rw [hr₁_zero a ha, map_zero, sub_zero]; rfl
        _ = Multiset.replicate r₁.roots.card X := Multiset.map_const _ _
    rw [hprod, hmap, Multiset.prod_replicate,
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits r₁)).symm]
    simp
  have hd_le_r₂ : d ≤ r₂.natDegree := by
    have hroots := Polynomial.roots_mul ((hchar_fac ▸ (Matrix.charpoly_monic P_c).ne_zero))
    have hcnt := congr_arg (Multiset.countP (fun μ : ℂ ↦ ‖μ‖ = 1)) (hchar_fac ▸ hroots)
    rw [Multiset.countP_add] at hcnt
    have hr₁_cnt : r₁.roots.countP (fun μ : ℂ ↦ ‖μ‖ = 1) = 0 :=
      Multiset.countP_eq_zero.mpr fun μ hμ ↦ by rw [hr₁_zero μ hμ]; norm_num
    have hp_cnt : P_c.charpoly.roots.countP (fun μ : ℂ ↦ ‖μ‖ = 1) = d := by
      simpa [P_c, d, policyCyclicity_def, M.perronRoot_policyMatrix π] using
        countP_roots_norm_eq_perronRoot (hM π)
    rw [hp_cnt, hr₁_cnt, zero_add] at hcnt
    exact hcnt ▸ (Multiset.countP_le_card _ _).trans_eq
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits r₂)).symm
  have hr₁_deg_le : r₁.natDegree ≤ Fintype.card S - d := by
    have hdeg := congr_arg Polynomial.natDegree hchar_fac
    rw [Matrix.charpoly_natDegree_eq_dim,
      Polynomial.natDegree_mul (LinearMap.charpoly_monic _).ne_zero
        (LinearMap.charpoly_monic _).ne_zero] at hdeg
    have hr₁_rfl : (LinearMap.restrict gP hW'_inv).charpoly = r₁ := rfl
    have hr₂_rfl : (W'.mapQ W' gP hW').charpoly = r₂ := rfl
    rw [hr₁_rfl, hr₂_rfl] at hdeg
    omega
  have hT_pow0 : (gP.restrict hW'_inv) ^ i = 0 := by
    have hCH := LinearMap.aeval_self_charpoly (gP.restrict hW'_inv)
    change aeval (gP.restrict hW'_inv) r₁ = 0 at hCH
    rw [hr₁_eq, map_pow, aeval_X] at hCH
    rw [show i = r₁.natDegree + (i - r₁.natDegree) by omega, pow_add, hCH, zero_mul]
  have hPi0 : (1 - P ^ d) * P ^ i = 0 := by
    ext s t
    have hcomm : P_c ^ i * (1 - P_c ^ d) = (1 - P_c ^ d) * P_c ^ i := by
      rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_add, ← pow_add, add_comm]
    let e_t : S → ℂ := Pi.single t 1
    let w_t : W' := ⟨gQ e_t, LinearMap.mem_range_self gQ e_t⟩
    have hw_pow (k : ℕ) : (((gP.restrict hW'_inv) ^ k) w_t).val = (P_c ^ k) *ᵥ w_t.val := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change P_c *ᵥ (((gP.restrict hW'_inv) ^ k) w_t).val = _
        rw [ih, mulVec_mulVec, ← pow_succ']
    have hzero_val : (((gP.restrict hW'_inv) ^ i) w_t).val = 0 := by rw [hT_pow0]; rfl
    rw [hw_pow i] at hzero_val
    have hcol : (((1 - P_c ^ d) * P_c ^ i) *ᵥ e_t) s = 0 := by
      rw [← hcomm, ← mulVec_mulVec]; exact congr_fun hzero_val s
    have hmap : ((1 - P_c ^ d) * P_c ^ i) s t = (((1 - P ^ d) * P ^ i) s t : ℂ) := by
      have hsub_map : 1 - P_c ^ d = (1 - P ^ d).map Complex.ofRealHom := by
        rw [Matrix.map_sub _ (map_sub Complex.ofRealHom),
          Matrix.map_one Complex.ofRealHom (map_zero Complex.ofRealHom)
            (map_one Complex.ofRealHom), Matrix.map_pow]
        rfl
      have hpow_map : P_c ^ i = (P ^ i).map Complex.ofRealHom := by
        change (P.map Complex.ofRealHom) ^ i = _
        rw [← Matrix.map_pow]
      have hm : (1 - P_c ^ d) * P_c ^ i = (((1 - P ^ d) * P ^ i).map Complex.ofRealHom) := by
        rw [hsub_map, hpow_map, ← Matrix.map_mul]
      rw [hm]; rfl
    rw [Matrix.mulVec_single_one] at hcol
    exact Complex.ofReal_eq_zero.mp (hmap ▸ hcol)
  obtain ⟨hp_mem, haeval_mat⟩ := M.residualPoly_ergodic_mem_and_aeval π hd_ge1 i
  rw [hPi0, smul_zero, smul_zero] at haeval_mat
  set b : EuclideanSpace ℝ S := WithLp.toLp 2 (M.policyCostVec π)
  have hle_gmres := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate
    (M.isUnit_policyJacobian π) b θ₀ (d + i)).2 ⟨_, hp_mem, rfl⟩
  dsimp only at hle_gmres
  rw [Matrix.aeval_toEuclideanLin_eq, haeval_mat] at hle_gmres
  have h0_lin : (0 : Matrix S S ℝ).toEuclideanLin (b - (M.policyJacobian π).toEuclideanLin θ₀) =
      0 := WithLp.ofLp_injective 2 (by simp [toLpLin_apply])
  rw [h0_lin, norm_zero, ← hθ.norm_residual_eq_gmresIterate (M.isUnit_policyJacobian π) (d + i),
    ← M.toLp_policyEvalResidual_eq π (θ (d + i))] at hle_gmres
  have hres0 : M.policyEvalResidual π (θ (d + i)).ofLp = 0 :=
    congr_arg (WithLp.ofLp (p := 2)) (norm_le_zero_iff.mp hle_gmres)
  refine ⟨hres0, ?_⟩
  have hinv := congr_arg ((M.policyJacobian π)⁻¹ *ᵥ ·) (sub_eq_zero.mp hres0).symm
  rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
    one_mulVec, M.policyJacobian_inv_mulVec_policyCostVec] at hinv

end PolicyEvaluationGMRES

end DiscountedMDP

end Papers.arxiv_2404_06136
