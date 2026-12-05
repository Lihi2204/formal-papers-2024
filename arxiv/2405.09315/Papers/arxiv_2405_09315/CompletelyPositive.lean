module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian,
   "Operator-Valued Kernels, Machine Learning, and Dynamical Systems", arXiv:2405.09315,
   https://arxiv.org/abs/2405.09315. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Papers.arxiv_2405_09315.GaussianProcess
public import Papers.arxiv_2405_09315.RadonNikodym
public import Papers.arxiv_2405_09315.UniversalFactorization

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Dominated Gaussian Processes, Stinespring Dilation, and Belavkin's Theorem

Formalizes the remainder of Section 3 (Corollary 3.5, eqs. `\eqref{eq:C8}`–`\eqref{eq:c9}`) and all
of Section 4 (`\label{sec:4}`, Corollaries 4.1, 4.2, and 4.3, eqs. `\eqref{eq:d1}`–`\eqref{eq:d7}`)
of Palle E. T. Jorgensen and James Tian, *Operator-Valued Kernels, Machine Learning, and Dynamical
Systems* (`arXiv:2405.09315`):

1. **Dominated Gaussian process realization (`dominatedGaussianKernelProcess`, Corollary 3.5,
   eqs. `\eqref{eq:C8}`–`\eqref{eq:c9}`)**: for operator-valued positive definite kernels `K ≤ L`
   with Radon–Nikodym derivative `T = dK/dL : H_{L̃} →L[ℂ] H_{L̃}`, constructs
   `W_K(t) = ∑_i (V_L(t)^* T^{1/2} φ_i) Z_i`, proves its Hilbert–Schmidt square-summability from
   that of `L`, and establishes `𝔼[⟨a, W_K(s)⟩ ⟨W_K(t), b⟩] = ⟨a, K(s, t) b⟩` (`\eqref{eq:c8}`) and
   `K(s, t) = ∫_Ω |W_K(s)⟩⟨W_K(t)| dℙ` (`\eqref{eq:C8}`).
2. **Stinespring dilation via operator-valued kernels (`cpKernel`, `kernelStinespringRep`,
   `kernelStinespringOp`, `kernelStinespringDilation`, Corollary 4.1,
   `\eqref{eq:d1}`)**: associates to every completely positive map `ψ : A →CP (H →L[ℂ] H)` the
   positive definite kernel `K_ψ(A, B) = ψ(A^* B)`, constructs the canonical minimal Stinespring
   representation `π_ψ(A) K̃_{(B, h)} = K̃_{(AB, h)}` on `H_{K̃_ψ}` and compression `V_ψ = V(1)`,
   proves `V_ψ^* π_ψ(A) V_ψ = ψ(A)` (`\eqref{eq:d1}`), minimality, `Isometry V_ψ ↔ ψ 1 = 1`, and
   uniqueness up to unitary equivalence.
3. **Belavkin's Radon–Nikodym theorem for CP maps (`IsCPMapLe`, `belavkinRadonNikodym_iff`,
   Corollary 4.2, `\eqref{eq:D2}`)**: proves `φ ≤ ψ ↔ K_φ ≤ K_ψ` and
   characterizes `φ ≤ ψ` by the existence and uniqueness of `0 ≤ T ≤ 1` in the commutant
   `π_ψ(A)'` such that `φ(A) = V_ψ^* T^{1/2} π_ψ(A) T^{1/2} V_ψ`.
4. **Gaussian process representation of CP maps (`cpGaussianProcess`,
   `integral_rankOne_cpGaussianProcess`, Corollary 4.3, `\eqref{eq:d7}`)**: represents
   `ψ(A^* B) = ∫_Ω |W_ψ(A)⟩⟨W_ψ(B)| dℙ` via the zero-mean `H`-valued Gaussian process
   `W_ψ(A) = ∑_i ((π_ψ(A) V_ψ)^* φ_i) Z_i`.

## Main declarations

- `Papers.arxiv_2405_09315.dominatedGaussianKernelProcess`: dominated Gaussian process `W_K(t)`
  built from `W_L(t)` and `(dK/dL)^{1/2}` (Corollary 3.5).
- `Papers.arxiv_2405_09315.integral_rankOne_dominatedGaussianKernelProcess`: rank-one Bochner
  integral `K(s, t) = ∫ |W_K(s)⟩⟨W_K(t)| dℙ` (`\eqref{eq:C8}`).
- `Papers.arxiv_2405_09315.cpKernel`: operator-valued positive definite kernel `K_ψ(A, B) =
  ψ(A^* B)` of a completely positive map.
- `Papers.arxiv_2405_09315.kernelStinespringDilation`: canonical minimal Stinespring dilation on
  `KernelFactorSpace (cpKernel ψ)` (Corollary 4.1).
- `Papers.arxiv_2405_09315.IsCPMapLe` & `Papers.arxiv_2405_09315.belavkinRadonNikodym_iff`:
  Belavkin's non-commutative Radon–Nikodym characterization of `φ ≤ ψ` (Corollary 4.2).
- `Papers.arxiv_2405_09315.cpGaussianProcess` &
  `Papers.arxiv_2405_09315.integral_rankOne_cpGaussianProcess`: direct integral Gaussian
  representation `ψ(A^* B) = ∫ |W_ψ(A)⟩⟨W_ψ(B)| dℙ` (Corollary 4.3).

## Source correspondence

- `cp.tex` (`\label{sec:3}` & `\label{sec:4}`):
  - Corollary 3.5 (eqs. `\eqref{eq:C8}`–`\eqref{eq:c9}`): `dominatedGaussianKernelProcess`,
    `summable_dominated_of_summable`, `isGaussianProcess_dominatedGaussianKernelProcess`,
    `integral_dominatedGaussianKernelProcess_eq_zero`,
    `integral_inner_dominatedGaussianKernelProcess`,
    `integral_rankOne_dominatedGaussianKernelProcess`.
  - Corollary 4.1 (`\label{cor:d1}`, eq. `\eqref{eq:d1}`): `cpKernel`,
    `isOpPosDefKernel_cpKernel`, `kernelStinespringRep`, `kernelStinespringOp`,
    `kernelStinespringOp_adjoint_comp_rep_comp_op`, `kernelStinespringDilation`,
    `isMinimal_kernelStinespringDilation`, `isometry_kernelStinespringOp_iff`,
    `existsUnique_minimal_stinespring_intertwiner`.
  - Corollary 4.2 (`\label{cor:d2}`, eqs. `\eqref{eq:d2}`–`\eqref{eq:D2}`): `IsCPMapLe`,
    `isCPMapLe_iff_isOpKernelLe`, `belavkinRadonNikodym_iff`.
  - Corollary 4.3 (eq. `\eqref{eq:d7}`): `cpGaussianProcess`,
    `isGaussianProcess_cpGaussianProcess`, `integral_cpGaussianProcess_eq_zero`,
    `integral_inner_cpGaussianProcess`, `integral_rankOne_cpGaussianProcess`,
    `exists_cpGaussianProcess_of_traceClass`, `exists_cpGaussianProcess_of_finiteDimensional`.

## Formalization notes

- In Theorem 2.3, Definition 2.5, and Corollaries 3.5 and 4.3, convergence of the $H$-valued
  Gaussian series requires $K(t, t)$ (respectively $\psi(A^* A)$) to be trace-class
  (`Summable (fun i ↦ ‖V(t)^* φ_i‖ ^ 2)`). See `not_summable_adjoint_factorOp_id` and
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal

namespace Papers.arxiv_2405_09315

section DominatedGaussian

universe u v w

variable {S : Type u} {H : Type v} {ι : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Dominated Gaussian Kernel Process** (Corollary 3.5): for operator-valued positive definite
kernels `K ≤ L` with Radon–Nikodym derivative `T = opRadonNikodymOp K L hKL` and a Hilbert basis
`b` of `KernelFactorSpace L`, defines `W_K(t) = ∑' i, (V_L(t)^* T^{1/2} b_i) Z_i`. -/
def dominatedGaussianKernelProcess (K L : S → S → (H →L[ℂ] H))
    [Fact (IsOpPosDefKernel K)] [Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (b : HilbertBasis ι ℂ (KernelFactorSpace L)) (t : S) :
    StdGaussianSpace ι → H :=
  gaussianSeries (fun i ↦ (factorOp L t).adjoint (CFC.sqrt (opRadonNikodymOp K L hKL) (b i)))

private lemma re_inner_mul_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) :
    (⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ).re = ‖⟪y, x⟫_ℂ‖ ^ 2 := by
  rw [← inner_conj_symm x y, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

local instance instFactPosSemidefScalarKernelDom (M : S → S → (H →L[ℂ] H))
    [hM : Fact (IsOpPosDefKernel M)] :
    Fact (scalarKernel M).PosSemidef :=
  ⟨hM.out.posSemidef_scalarKernel⟩

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma opRadonNikodymOp_nonneg_and_fac (K L : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] [hL : Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) :
    0 ≤ opRadonNikodymOp K L hKL ∧
      ∀ s t : S, (factorOp L s).adjoint.comp ((opRadonNikodymOp K L hKL).comp (factorOp L t)) =
        K s t := by
  let hKL_sc := (isOpKernelLe_iff_scalarKernel hK.out hL.out).mp hKL
  let j := aronszajnInclusion (scalarKernel K) (scalarKernel L) hKL_sc
  have hT_def : opRadonNikodymOp K L hKL = j.comp j.adjoint := rfl
  refine ⟨?_, fun s t ↦ ?_⟩
  · rw [hT_def]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_self_comp_adjoint j)
  · refine ContinuousLinearMap.ext fun b ↦ ext_inner_left ℂ fun a ↦ ?_
    have happ := DFunLike.congr_fun (aronszajn_comp_factorOp K L hKL t) b
    simp only [ContinuousLinearMap.comp_apply] at happ ⊢
    rw [ContinuousLinearMap.adjoint_inner_right, ← happ,
      ← ContinuousLinearMap.adjoint_inner_left,
      show j.adjoint (factorOp L s a) = factorOp K s a by
        exact adjoint_aronszajnInclusion_kerFun (scalarKernel K) (scalarKernel L) hKL_sc (s, a),
      inner_factorOp]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- If `K ≤ L` and `L` satisfies Hilbert–Schmidt square-summability along a Hilbert basis `b` of
`KernelFactorSpace L`, then the dominated family `(V_L(s)^* T^{1/2} b_i)_{i : ι}` is also
square-summable. -/
theorem summable_dominated_of_summable (K L : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] [hL : Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (b : HilbertBasis ι ℂ (KernelFactorSpace L))
    (htrL : ∀ s, Summable (fun i : ι ↦ ‖(factorOp L s).adjoint (b i)‖ ^ 2)) (s : S) :
    Summable
      (fun i : ι ↦ ‖(factorOp L s).adjoint (CFC.sqrt (opRadonNikodymOp K L hKL) (b i))‖ ^ 2) := by
  obtain ⟨κ, e, -⟩ := exists_hilbertBasis ℂ H
  let T := opRadonNikodymOp K L hKL
  obtain ⟨hT_nonneg, hfac⟩ := opRadonNikodymOp_nonneg_and_fac K L hKL
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsqrt_sq : (CFC.sqrt T).comp (CFC.sqrt T) = T := CFC.sqrt_mul_sqrt_self T hT_nonneg
  have hfacK : (factorOp L s).adjoint.comp (T.comp (factorOp L s)) = K s s := hfac s s
  have hnorm_K_i (i : ι) :
      ‖(factorOp L s).adjoint (CFC.sqrt T (b i))‖ ^ 2 =
        ∑' j : κ, ‖⟪b i, CFC.sqrt T (factorOp L s (e j))⟫_ℂ‖ ^ 2 := by
    have hparseval := e.tsum_inner_mul_inner
      ((factorOp L s).adjoint (CFC.sqrt T (b i))) ((factorOp L s).adjoint (CFC.sqrt T (b i)))
    have hre :
        (∑' j : κ, ⟪(factorOp L s).adjoint (CFC.sqrt T (b i)), e j⟫_ℂ *
          ⟪e j, (factorOp L s).adjoint (CFC.sqrt T (b i))⟫_ℂ).re =
        ‖(factorOp L s).adjoint (CFC.sqrt T (b i))‖ ^ 2 := by
      rw [hparseval]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hre, Complex.re_tsum (e.summable_inner_mul_inner _ _)]
    refine tsum_congr fun j ↦ ?_
    rw [re_inner_mul_symm, ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T), hsqrt_sa.adjoint_eq,
      norm_inner_symm]
  have hnorm_K_j (j : κ) :
      ∑' i : ι, ‖⟪b i, CFC.sqrt T (factorOp L s (e j))⟫_ℂ‖ ^ 2 =
        (⟪e j, K s s (e j)⟫_ℂ).re := by
    have hparseval := b.tsum_inner_mul_inner
      (CFC.sqrt T (factorOp L s (e j))) (CFC.sqrt T (factorOp L s (e j)))
    have hinner_eq :
        ⟪CFC.sqrt T (factorOp L s (e j)), CFC.sqrt T (factorOp L s (e j))⟫_ℂ =
          ⟪e j, K s s (e j)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt T), hsqrt_sa.adjoint_eq,
        ← ContinuousLinearMap.comp_apply (CFC.sqrt T) (CFC.sqrt T), hsqrt_sq,
        ← ContinuousLinearMap.adjoint_inner_right (factorOp L s),
        ← ContinuousLinearMap.comp_apply T (factorOp L s),
        ← ContinuousLinearMap.comp_apply (factorOp L s).adjoint, hfacK]
    rw [hinner_eq] at hparseval
    rw [← congrArg Complex.re hparseval, Complex.re_tsum (b.summable_inner_mul_inner _ _)]
    refine tsum_congr fun i ↦ (re_inner_mul_symm _ _).symm
  have hnorm_L_i (i : ι) :
      ‖(factorOp L s).adjoint (b i)‖ ^ 2 =
        ∑' j : κ, ‖⟪b i, factorOp L s (e j)⟫_ℂ‖ ^ 2 := by
    have hparseval := e.tsum_inner_mul_inner
      ((factorOp L s).adjoint (b i)) ((factorOp L s).adjoint (b i))
    have hre :
        (∑' j : κ, ⟪(factorOp L s).adjoint (b i), e j⟫_ℂ *
          ⟪e j, (factorOp L s).adjoint (b i)⟫_ℂ).re =
        ‖(factorOp L s).adjoint (b i)‖ ^ 2 := by
      rw [hparseval]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hre, Complex.re_tsum (e.summable_inner_mul_inner _ _)]
    refine tsum_congr fun j ↦ ?_
    rw [re_inner_mul_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have hnorm_L_j (j : κ) :
      ∑' i : ι, ‖⟪b i, factorOp L s (e j)⟫_ℂ‖ ^ 2 =
        (⟪e j, L s s (e j)⟫_ℂ).re := by
    have hparseval := b.tsum_inner_mul_inner (factorOp L s (e j)) (factorOp L s (e j))
    rw [inner_factorOp] at hparseval
    rw [← congrArg Complex.re hparseval, Complex.re_tsum (b.summable_inner_mul_inner _ _)]
    refine tsum_congr fun i ↦ (re_inner_mul_symm _ _).symm
  have hle_j (j : κ) : (⟪e j, K s s (e j)⟫_ℂ).re ≤ (⟪e j, L s s (e j)⟫_ℂ).re := by
    simpa using hKL 1 (fun _ ↦ s) (fun _ ↦ e j)
  have henn_L :
      (∑' j : κ, ENNReal.ofReal ((⟪e j, L s s (e j)⟫_ℂ).re)) ≠ ⊤ := by
    have hstep1 :
        (∑' i : ι, ENNReal.ofReal (‖(factorOp L s).adjoint (b i)‖ ^ 2)) =
          ∑' i : ι, ∑' j : κ, ENNReal.ofReal (‖⟪b i, factorOp L s (e j)⟫_ℂ‖ ^ 2) := by
      refine tsum_congr fun i ↦ ?_
      rw [hnorm_L_i i, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      refine (Complex.reCLM.summable (e.summable_inner_mul_inner
        ((factorOp L s).adjoint (b i)) ((factorOp L s).adjoint (b i)))).congr fun j ↦ ?_
      simp only [Complex.reCLM_apply]
      rw [re_inner_mul_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    have hstep2 :
        (∑' j : κ, ∑' i : ι, ENNReal.ofReal (‖⟪b i, factorOp L s (e j)⟫_ℂ‖ ^ 2)) =
          ∑' j : κ, ENNReal.ofReal ((⟪e j, L s s (e j)⟫_ℂ).re) := by
      refine tsum_congr fun j ↦ ?_
      rw [← hnorm_L_j j, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      refine (Complex.reCLM.summable (b.summable_inner_mul_inner
        (factorOp L s (e j)) (factorOp L s (e j)))).congr fun i ↦ ?_
      simp only [Complex.reCLM_apply]
      exact re_inner_mul_symm (factorOp L s (e j)) (b i)
    rw [← hstep2, ← tsum_comm, ← hstep1]
    exact (htrL s).tsum_ofReal_ne_top
  have henn_K :
      (∑' i : ι, ENNReal.ofReal (‖(factorOp L s).adjoint (CFC.sqrt T (b i))‖ ^ 2)) ≠ ⊤ := by
    have hstep1 :
        (∑' i : ι, ENNReal.ofReal (‖(factorOp L s).adjoint (CFC.sqrt T (b i))‖ ^ 2)) =
          ∑' i : ι, ∑' j : κ, ENNReal.ofReal (‖⟪b i, CFC.sqrt T (factorOp L s (e j))⟫_ℂ‖ ^ 2) := by
      refine tsum_congr fun i ↦ ?_
      rw [hnorm_K_i i, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      refine (Complex.reCLM.summable (e.summable_inner_mul_inner
        ((factorOp L s).adjoint (CFC.sqrt T (b i)))
        ((factorOp L s).adjoint (CFC.sqrt T (b i))))).congr fun j ↦ ?_
      simp only [Complex.reCLM_apply]
      rw [re_inner_mul_symm, ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T), hsqrt_sa.adjoint_eq,
        norm_inner_symm]
    have hstep2 :
        (∑' j : κ, ∑' i : ι, ENNReal.ofReal (‖⟪b i, CFC.sqrt T (factorOp L s (e j))⟫_ℂ‖ ^ 2)) =
          ∑' j : κ, ENNReal.ofReal ((⟪e j, K s s (e j)⟫_ℂ).re) := by
      refine tsum_congr fun j ↦ ?_
      rw [← hnorm_K_j j, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      refine (Complex.reCLM.summable (b.summable_inner_mul_inner
        (CFC.sqrt T (factorOp L s (e j)))
        (CFC.sqrt T (factorOp L s (e j))))).congr fun i ↦ ?_
      simp only [Complex.reCLM_apply]
      exact re_inner_mul_symm (CFC.sqrt T (factorOp L s (e j))) (b i)
    rw [hstep1, tsum_comm, hstep2]
    exact ne_top_of_le_ne_top henn_L
      (tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hle_j j))
  have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp henn_K
  exact (NNReal.summable_coe.mpr hnn).congr fun i ↦ Real.coe_toNNReal _ (sq_nonneg _)

/-- `dominatedGaussianKernelProcess K L hKL b` is a genuine `H`-valued Gaussian process whenever
`L` satisfies Hilbert–Schmidt square-summability along `b`. -/
theorem isGaussianProcess_dominatedGaussianKernelProcess
    (K L : S → S → (H →L[ℂ] H))
    [Fact (IsOpPosDefKernel K)] [Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (b : HilbertBasis ι ℂ (KernelFactorSpace L))
    (htrL : ∀ s, Summable (fun i : ι ↦ ‖(factorOp L s).adjoint (b i)‖ ^ 2)) :
    IsGaussianProcess (dominatedGaussianKernelProcess K L hKL b) (stdGaussianMeasure ι) :=
  isGaussianProcess_gaussianSeries _ (summable_dominated_of_summable K L hKL b htrL)

/-- `dominatedGaussianKernelProcess K L hKL b t` has zero Bochner expectation for every `t : S`. -/
@[simp]
theorem integral_dominatedGaussianKernelProcess_eq_zero
    (K L : S → S → (H →L[ℂ] H))
    [Fact (IsOpPosDefKernel K)] [Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (b : HilbertBasis ι ℂ (KernelFactorSpace L))
    (htrL : ∀ s, Summable (fun i : ι ↦ ‖(factorOp L s).adjoint (b i)‖ ^ 2)) (t : S) :
    ∫ ω, dominatedGaussianKernelProcess K L hKL b t ω ∂stdGaussianMeasure ι = 0 :=
  integral_gaussianSeries_eq_zero (summable_dominated_of_summable K L hKL b htrL t)

/-- **Dominated Covariance Identity** (Corollary 3.5, eq. `\eqref{eq:c8}`):
`𝔼[⟨a, W_K(s)⟩_H * ⟨W_K(t), c⟩_H] = ⟨a, K(s, t) c⟩_H`. -/
theorem integral_inner_dominatedGaussianKernelProcess
    (K L : S → S → (H →L[ℂ] H))
    [Fact (IsOpPosDefKernel K)] [Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (b : HilbertBasis ι ℂ (KernelFactorSpace L))
    (htrL : ∀ s, Summable (fun i : ι ↦ ‖(factorOp L s).adjoint (b i)‖ ^ 2))
    (s t : S) (a c : H) :
    ∫ ω, ⟪a, dominatedGaussianKernelProcess K L hKL b s ω⟫_ℂ *
        ⟪dominatedGaussianKernelProcess K L hKL b t ω, c⟫_ℂ ∂stdGaussianMeasure ι =
      ⟪a, K s t c⟫_ℂ := by
  let T := opRadonNikodymOp K L hKL
  obtain ⟨hT_nonneg, hfac⟩ := opRadonNikodymOp_nonneg_and_fac K L hKL
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsqrt_sq : (CFC.sqrt T).comp (CFC.sqrt T) = T := CFC.sqrt_mul_sqrt_self T hT_nonneg
  have hfacK : (factorOp L s).adjoint.comp (T.comp (factorOp L t)) = K s t := hfac s t
  rw [dominatedGaussianKernelProcess, dominatedGaussianKernelProcess,
    integral_inner_gaussianSeries
      (summable_dominated_of_summable K L hKL b htrL s)
      (summable_dominated_of_summable K L hKL b htrL t) a c]
  have hterm (i : ι) :
      ⟪a, (factorOp L s).adjoint (CFC.sqrt T (b i))⟫_ℂ *
          ⟪(factorOp L t).adjoint (CFC.sqrt T (b i)), c⟫_ℂ =
        ⟪CFC.sqrt T (factorOp L s a), b i⟫_ℂ * ⟪b i, CFC.sqrt T (factorOp L t c)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T),
      ← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt T), hsqrt_sa.adjoint_eq]
  rw [tsum_congr hterm,
    b.tsum_inner_mul_inner (CFC.sqrt T (factorOp L s a)) (CFC.sqrt T (factorOp L t c)),
    ← ContinuousLinearMap.adjoint_inner_right (CFC.sqrt T), hsqrt_sa.adjoint_eq,
    ← ContinuousLinearMap.comp_apply (CFC.sqrt T) (CFC.sqrt T), hsqrt_sq,
    ← ContinuousLinearMap.adjoint_inner_right (factorOp L s),
    ← ContinuousLinearMap.comp_apply T (factorOp L t),
    ← ContinuousLinearMap.comp_apply (factorOp L s).adjoint, hfacK]

/-- **Dominated Rank-One Operator Integral Decomposition** (Corollary 3.5, eq. `\eqref{eq:C8}`):
`K(s, t) = ∫_Ω |W_K(s)⟩⟨W_K(t)| dℙ` as a Bochner integral in `H →L[ℂ] H`. -/
theorem integral_rankOne_dominatedGaussianKernelProcess
    (K L : S → S → (H →L[ℂ] H))
    [Fact (IsOpPosDefKernel K)] [Fact (IsOpPosDefKernel L)]
    (hKL : IsOpKernelLe K L) (b : HilbertBasis ι ℂ (KernelFactorSpace L))
    (htrL : ∀ s, Summable (fun i : ι ↦ ‖(factorOp L s).adjoint (b i)‖ ^ 2))
    (s t : S) :
    ∫ ω, rankOne ℂ
        (dominatedGaussianKernelProcess K L hKL b s ω)
        (dominatedGaussianKernelProcess K L hKL b t ω)
        ∂stdGaussianMeasure ι =
      K s t := by
  let W := dominatedGaussianKernelProcess K L hKL b
  let φ : StdGaussianSpace ι → (H →L[ℂ] H) := fun ω ↦ rankOne ℂ (W s ω) (W t ω)
  have hmem_s : MemLp (W s) 2 (stdGaussianMeasure ι) :=
    memLp_gaussianSeries _
  have hmem_t : MemLp (W t) 2 (stdGaussianMeasure ι) :=
    memLp_gaussianSeries _
  have hφ_int : Integrable φ (stdGaussianMeasure ι) := by
    have hcont : Continuous (Function.uncurry (fun x y : H ↦ rankOne ℂ x y)) :=
      IsBoundedBilinearMap.continuous (𝕜 := ℝ)
        { add_left := fun _ _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [rankOne_apply]
          smul_left := fun r x y ↦ ContinuousLinearMap.ext fun z ↦ by
            change rankOne ℂ (r • x) y z = (r • rankOne ℂ x y) z
            rw [rankOne_apply, smul_apply, rankOne_apply, smul_comm]
          add_right := fun _ _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [rankOne_apply]
          smul_right := fun r x y ↦ ContinuousLinearMap.ext fun z ↦ by
            change rankOne ℂ x (r • y) z = (r • rankOne ℂ x y) z
            rw [rankOne_apply, smul_apply, rankOne_apply, ← Complex.coe_smul, inner_smul_left,
              Complex.conj_ofReal, mul_smul, Complex.coe_smul]
          bound := ⟨1, zero_lt_one, fun _ _ ↦ by simp [norm_rankOne]⟩ }
    have hmeas : AEStronglyMeasurable φ (stdGaussianMeasure ι) :=
      hcont.comp_aestronglyMeasurable₂ hmem_s.aemeasurable.aestronglyMeasurable
        hmem_t.aemeasurable.aestronglyMeasurable
    refine Integrable.mono' (hmem_s.norm.integrable_mul hmem_t.norm) hmeas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_rankOne]
    rfl
  have hφc_int (c : H) : Integrable (fun ω ↦ φ ω c) (stdGaussianMeasure ι) :=
    (ContinuousLinearMap.apply ℂ H c).integrable_comp hφ_int
  refine ContinuousLinearMap.ext fun c ↦ ext_inner_left ℂ fun a ↦ ?_
  rw [ContinuousLinearMap.integral_apply hφ_int c, ← integral_inner (hφc_int c)]
  have hpoint (ω : StdGaussianSpace ι) :
      ⟪a, φ ω c⟫_ℂ = ⟪a, W s ω⟫_ℂ * ⟪W t ω, c⟫_ℂ := by
    dsimp only [φ]
    rw [rankOne_apply, inner_smul_right, mul_comm]
  simp_rw [hpoint]
  exact integral_inner_dominatedGaussianKernelProcess K L hKL b htrL s t a c

end DominatedGaussian

section StinespringFromKernel

universe u v w

variable {A : Type u} {H : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operator-valued kernel `K_ψ(a, b) := ψ(a^* b)` associated to a completely positive map
`ψ : A →CP (H →L[ℂ] H)` (Corollary 4.1). -/
def cpKernel (ψ : A →CP (H →L[ℂ] H)) (a b : A) : H →L[ℂ] H :=
  ψ (star a * b)

/-- Definitional unfolding of `cpKernel`. -/
theorem cpKernel_def (ψ : A →CP (H →L[ℂ] H)) (a b : A) :
    cpKernel ψ a b = ψ (star a * b) :=
  rfl

/-- Evaluation formula for `cpKernel`. -/
@[simp, grind =]
theorem cpKernel_apply (ψ : A →CP (H →L[ℂ] H)) (a b : A) :
    cpKernel ψ a b = ψ (star a * b) :=
  rfl

/-- `cpKernel ψ` is an operator-valued positive definite kernel on `A × A`. -/
theorem isOpPosDefKernel_cpKernel (ψ : A →CP (H →L[ℂ] H)) :
    IsOpPosDefKernel (cpKernel ψ) := by
  have hstar (x : A) : ψ (star x) = star (ψ x) :=
    ψ.toLinearMap.map_star_of_cstarMatrix_fin_two (ψ.map_cstarMatrix_nonneg' 2) x
  refine ⟨fun a b ↦ ?_, fun n a ξ ↦ ?_⟩
  · simp only [cpKernel_apply, ← ContinuousLinearMap.star_eq_adjoint, ← hstar, star_mul, star_star]
  · have hexM :
        ∃ M : CStarMatrix (Fin n) (Fin n) A,
          0 ≤ M ∧ ∀ i j : Fin n, (M.map ψ) i j = cpKernel ψ (a i) (a j) := by
      refine ⟨CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ star (a i) * a j), ?_,
        fun _ _ ↦ rfl⟩
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro x
      have hsq :
          (∑ i : Fin n, ∑ j : Fin n,
              star (x i) *
                (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ star (a i) * a j)) i j *
                x j) =
            star (∑ j : Fin n, a j * x j) * (∑ j : Fin n, a j * x j) := by
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_sum, star_mul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hsq]
      exact star_mul_self_nonneg _
    obtain ⟨M, hM_nonneg, hM_entry⟩ := hexM
    have hΦM := ψ.map_cstarMatrix_nonneg M hM_nonneg
    simp_rw [← hM_entry]
    generalize hN : M.map ψ = N at hΦM ⊢
    clear M hM_nonneg hM_entry hN
    obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hΦM
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, N i j (ξ j)⟫_ℂ) =
          ∑ r : Fin n, ⟪∑ j : Fin n, Q r j (ξ j), ∑ j : Fin n, Q r j (ξ j)⟫_ℂ := by
      have hterm (i j : Fin n) :
          ⟪ξ i, N i j (ξ j)⟫_ℂ = ∑ r : Fin n, ⟪Q r i (ξ i), Q r j (ξ j)⟫_ℂ := by
        rw [hQ]
        simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, sum_apply, inner_sum,
          mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      simp_rw [hterm]
      refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
        (Finset.sum_congr rfl fun _ _ ↦ ?_)
      simp_rw [sum_inner, inner_sum]
    rw [hsum, Complex.re_sum]
    exact Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg (𝕜 := ℂ)

/-- `Fact` instance registering positive definiteness of `cpKernel ψ`. -/
instance instFactIsOpPosDefKernelCpKernel (ψ : A →CP (H →L[ℂ] H)) :
    Fact (IsOpPosDefKernel (cpKernel ψ)) :=
  ⟨isOpPosDefKernel_cpKernel ψ⟩

/-- Canonical unitary equivalence between `ψ.StinespringSpace` and `KernelFactorSpace (cpKernel ψ)`
obtained by applying Theorem 2.1 (`universalFactorEquiv`) to `V'(b) := π_ψ(b) V_ψ`. -/
def stinespringFactorEquiv (ψ : A →CP (H →L[ℂ] H)) :
    ψ.StinespringSpace ≃ₗᵢ[ℂ] KernelFactorSpace (cpKernel ψ) :=
  universalFactorEquiv (cpKernel ψ)
    (fun b ↦ (ψ.stinespringRep b).comp ψ.stinespringOp)
    (by
      have hmin := ψ.isMinimal_stinespringDilation
      rw [CStarAlgebra.StinespringDilation.isMinimal_iff] at hmin
      exact hmin)
    (fun a b ↦ by
      ext η
      refine ext_inner_left ℂ fun ξ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ψ.stinespringRep_apply_stinespringOp, ψ.inner_toStinespringSpace_tmul, cpKernel_apply])

/-- `stinespringFactorEquiv ψ` maps `ψ.stinespringRep b (ψ.stinespringOp h)` to
`kernelFeature (cpKernel ψ) b h`. -/
theorem stinespringFactorEquiv_apply_rep_op (ψ : A →CP (H →L[ℂ] H)) (b : A) (h : H) :
    stinespringFactorEquiv ψ (ψ.stinespringRep b (ψ.stinespringOp h)) =
      kernelFeature (cpKernel ψ) b h := by
  simpa [stinespringFactorEquiv, factorOp_apply] using
    universalFactorEquiv_apply_op (cpKernel ψ)
      (fun a ↦ (ψ.stinespringRep a).comp ψ.stinespringOp)
      (by
        have hmin := ψ.isMinimal_stinespringDilation
        rw [CStarAlgebra.StinespringDilation.isMinimal_iff] at hmin
        exact hmin)
      (fun a c ↦ by
        ext η
        refine ext_inner_left ℂ fun ξ ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          ψ.stinespringRep_apply_stinespringOp, ψ.inner_toStinespringSpace_tmul, cpKernel_apply])
      b h

/-- `stinespringFactorEquiv ψ` maps `ψ.stinespringOp h` to `kernelFeature (cpKernel ψ) 1 h`. -/
theorem stinespringFactorEquiv_apply_op (ψ : A →CP (H →L[ℂ] H)) (h : H) :
    stinespringFactorEquiv ψ (ψ.stinespringOp h) = kernelFeature (cpKernel ψ) 1 h := by
  simpa [map_one] using stinespringFactorEquiv_apply_rep_op ψ 1 h

/-- Canonical unital $\star$-representation `π_ψ : A →⋆ₐ[ℂ] (H_{K̃_ψ} →L[ℂ] H_{K̃_ψ})` on
`KernelFactorSpace (cpKernel ψ)` satisfying `π_ψ(a) K̃_{(b, h)} = K̃_{(a * b, h)}`
(Corollary 4.1). -/
def kernelStinespringRep (ψ : A →CP (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] (KernelFactorSpace (cpKernel ψ) →L[ℂ] KernelFactorSpace (cpKernel ψ)) where
  toFun a :=
    (stinespringFactorEquiv ψ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ψ.stinespringRep a).comp
        (stinespringFactorEquiv ψ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp [map_mul]
  map_zero' := by
    ext x
    simp
  map_add' a b := by
    ext x
    simp [map_add]
  commutes' c := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    let e := stinespringFactorEquiv ψ
    let conjOp (z : A) :
        KernelFactorSpace (cpKernel ψ) →L[ℂ] KernelFactorSpace (cpKernel ψ) :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ψ.stinespringRep z).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    change conjOp (star a) = (conjOp a).adjoint
    rw [ContinuousLinearMap.eq_adjoint_iff (conjOp (star a)) (conjOp a)]
    intro x y
    change ⟪e (ψ.stinespringRep (star a) (e.symm x)), y⟫_ℂ =
      ⟪x, e (ψ.stinespringRep a (e.symm y))⟫_ℂ
    rw [e.inner_map_eq_flip, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star,
      ← e.apply_symm_apply x, e.inner_map_map, e.apply_symm_apply]

/-- Action of `kernelStinespringRep ψ a` on a kernel feature vector `K̃_{(b, h)}`
(Corollary 4.1): `π_ψ(a) K̃_{(b, h)} = K̃_{(a * b, h)}`. -/
@[simp, grind =]
theorem kernelStinespringRep_apply_kernelFeature (ψ : A →CP (H →L[ℂ] H)) (a b : A) (h : H) :
    kernelStinespringRep ψ a (kernelFeature (cpKernel ψ) b h) =
      kernelFeature (cpKernel ψ) (a * b) h := by
  have hsymm :
      (stinespringFactorEquiv ψ).symm (kernelFeature (cpKernel ψ) b h) =
        ψ.stinespringRep b (ψ.stinespringOp h) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (stinespringFactorEquiv_apply_rep_op ψ b h).symm
  have hmul :
      ψ.stinespringRep a (ψ.stinespringRep b (ψ.stinespringOp h)) =
        ψ.stinespringRep (a * b) (ψ.stinespringOp h) := by
    rw [map_mul ψ.stinespringRep a b]
    rfl
  change (stinespringFactorEquiv ψ)
      ((ψ.stinespringRep a)
        ((stinespringFactorEquiv ψ).symm (kernelFeature (cpKernel ψ) b h))) =
    kernelFeature (cpKernel ψ) (a * b) h
  rw [hsymm, hmul, stinespringFactorEquiv_apply_rep_op]

/-- Canonical Stinespring compression operator
`V_ψ := V(1) : H →L[ℂ] KernelFactorSpace (cpKernel ψ)` sending `h ↦ K̃_{(1, h)}`
(Corollary 4.1). -/
def kernelStinespringOp (ψ : A →CP (H →L[ℂ] H)) : H →L[ℂ] KernelFactorSpace (cpKernel ψ) :=
  factorOp (cpKernel ψ) 1

/-- Evaluation of `kernelStinespringOp ψ` on `h : H`. -/
@[simp, grind =]
theorem kernelStinespringOp_apply (ψ : A →CP (H →L[ℂ] H)) (h : H) :
    kernelStinespringOp ψ h = kernelFeature (cpKernel ψ) 1 h :=
  rfl

/-- Factorization identity `V(a) = π_ψ(a) ∘ V_ψ` (eq. `\eqref{eq:d5}`). -/
theorem factorOp_cpKernel_eq_rep_comp_op (ψ : A →CP (H →L[ℂ] H)) (a : A) :
    factorOp (cpKernel ψ) a = (kernelStinespringRep ψ a).comp (kernelStinespringOp ψ) := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp [factorOp_apply, kernelStinespringOp_apply]

/-- **Stinespring Dilation Identity via Kernels** (Corollary 4.1,
eq. `\eqref{eq:d1}`): `V_ψ^* π_ψ(a) V_ψ = ψ(a)` for every `a : A`. -/
@[simp, grind =]
theorem kernelStinespringOp_adjoint_comp_rep_comp_op (ψ : A →CP (H →L[ℂ] H)) (a : A) :
    (kernelStinespringOp ψ).adjoint.comp
        ((kernelStinespringRep ψ a).comp (kernelStinespringOp ψ)) =
      ψ a := by
  rw [← factorOp_cpKernel_eq_rep_comp_op]
  simp [kernelStinespringOp, cpKernel_apply]

/-- Canonical bundled **Stinespring dilation** `(KernelFactorSpace (cpKernel ψ),
kernelStinespringRep ψ, kernelStinespringOp ψ)` of `ψ` (Corollary 4.1). -/
def kernelStinespringDilation (ψ : A →CP (H →L[ℂ] H)) :
    CStarAlgebra.StinespringDilation.{max u v} ψ.toLinearMap where
  Space := KernelFactorSpace (cpKernel ψ)
  rep := kernelStinespringRep ψ
  op := kernelStinespringOp ψ
  compress_eq := kernelStinespringOp_adjoint_comp_rep_comp_op ψ

/-- The kernel-induced Stinespring dilation `kernelStinespringDilation ψ` is **minimal**
(Corollary 4.1): `H_{K̃_ψ} = \overline{\mathrm{span}}\{π_ψ(a) V_ψ h : a ∈ A, h ∈ H}`. -/
theorem isMinimal_kernelStinespringDilation (ψ : A →CP (H →L[ℂ] H)) :
    (kernelStinespringDilation ψ).IsMinimal := by
  unfold kernelStinespringDilation
  rw [CStarAlgebra.StinespringDilation.isMinimal_iff]
  have hset :
      {η : KernelFactorSpace (cpKernel ψ) |
          ∃ (a : A) (h : H), kernelStinespringRep ψ a (kernelStinespringOp ψ h) = η} =
        {factorOp (cpKernel ψ) a h | (a : A) (h : H)} := by
    ext η
    simp [kernelStinespringOp_apply]
  rw [hset]
  exact dense_span_factorOp (cpKernel ψ)

/-- `kernelStinespringOp ψ` is an isometry if and only if `ψ` is unital (`ψ 1 = 1`)
(Corollary 4.1). -/
theorem isometry_kernelStinespringOp_iff (ψ : A →CP (H →L[ℂ] H)) :
    Isometry (kernelStinespringOp ψ) ↔ ψ 1 = 1 :=
  (kernelStinespringDilation ψ).isometry_op_iff

/-- **Uniqueness up to Unitary Equivalence** (Corollary 4.1): any other minimal Stinespring
dilation `(K', π', V')` of `ψ` admits a unique intertwining unitary equivalence with
`kernelStinespringDilation ψ`. -/
theorem existsUnique_minimal_stinespring_intertwiner (ψ : A →CP (H →L[ℂ] H))
    (D : CStarAlgebra.StinespringDilation.{w} ψ.toLinearMap) (hD : D.IsMinimal) :
    ∃! U : (kernelStinespringDilation ψ).Space ≃ₗᵢ[ℂ] D.Space,
      (∀ ξ : H, U (kernelStinespringOp ψ ξ) = D.op ξ) ∧
        ∀ (a : A) (η : KernelFactorSpace (cpKernel ψ)),
          U (kernelStinespringRep ψ a η) = D.rep a (U η) :=
  CStarAlgebra.StinespringDilation.existsUnique_minimal_intertwiner
    (isMinimal_kernelStinespringDilation ψ) hD

end StinespringFromKernel

section BelavkinRadonNikodym

universe u v

variable {A : Type u} {H : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Completely positive map order `φ ≤ ψ` (`ψ - φ` is completely positive, Section 4):
there exists `δ : A →CP (H →L[ℂ] H)` such that `φ(a) + δ(a) = ψ(a)` for all `a : A`. -/
def IsCPMapLe (φ ψ : A →CP (H →L[ℂ] H)) : Prop :=
  ∃ δ : A →CP (H →L[ℂ] H), ∀ a : A, φ a + δ a = ψ a

/-- Definitional unfolding of `IsCPMapLe`. -/
theorem isCPMapLe_def (φ ψ : A →CP (H →L[ℂ] H)) :
    IsCPMapLe φ ψ ↔ ∃ δ : A →CP (H →L[ℂ] H), ∀ a : A, φ a + δ a = ψ a :=
  Iff.rfl

private lemma commute_kernelStinespringRep_of_factor (φ ψ : A →CP (H →L[ℂ] H))
    (T : KernelFactorSpace (cpKernel ψ) →L[ℂ] KernelFactorSpace (cpKernel ψ))
    (hfac : ∀ a b : A, (factorOp (cpKernel ψ) a).adjoint.comp
      (T.comp (factorOp (cpKernel ψ) b)) = cpKernel φ a b) (c : A) :
    Commute T (kernelStinespringRep ψ c) := by
  refine ContinuousLinearMap.ext fun y ↦ eq_of_inner_kernelFeature_eq fun a ξ ↦ ?_
  have hclm :
      (innerSL ℂ (kernelFeature (cpKernel ψ) a ξ)).comp
          (T.comp (kernelStinespringRep ψ c)) =
        (innerSL ℂ (kernelFeature (cpKernel ψ) a ξ)).comp
          ((kernelStinespringRep ψ c).comp T) := by
    refine ContinuousLinearMap.ext_on (dense_span_factorOp (cpKernel ψ)) ?_
    rintro _ ⟨b, η, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, factorOp_apply,
      kernelStinespringRep_apply_kernelFeature]
    have hLHS :
        ⟪kernelFeature (cpKernel ψ) a ξ, T (kernelFeature (cpKernel ψ) (c * b) η)⟫_ℂ =
          ⟪ξ, φ (star a * (c * b)) η⟫_ℂ := by
      change ⟪factorOp (cpKernel ψ) a ξ, T (factorOp (cpKernel ψ) (c * b) η)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc,
        hfac a (c * b), cpKernel_apply]
    have hRHS :
        ⟪kernelFeature (cpKernel ψ) a ξ,
            kernelStinespringRep ψ c (T (kernelFeature (cpKernel ψ) b η))⟫_ℂ =
          ⟪ξ, φ (star a * (c * b)) η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, kernelStinespringRep_apply_kernelFeature]
      change ⟪factorOp (cpKernel ψ) (star c * a) ξ, T (factorOp (cpKernel ψ) b η)⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc,
        hfac (star c * a) b, cpKernel_apply, star_mul, star_star, mul_assoc]
    exact hLHS.trans hRHS.symm
  simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using DFunLike.congr_fun hclm y

private lemma compression_sqrt_commute (ψ : A →CP (H →L[ℂ] H))
    (S : KernelFactorSpace (cpKernel ψ) →L[ℂ] KernelFactorSpace (cpKernel ψ))
    (hS : 0 ≤ S) (hcomm : ∀ a : A, Commute S (kernelStinespringRep ψ a)) (a : A) :
    (kernelStinespringOp ψ).adjoint.comp
        ((CFC.sqrt S).comp
          ((kernelStinespringRep ψ a).comp
            ((CFC.sqrt S).comp (kernelStinespringOp ψ)))) =
      (kernelStinespringOp ψ).adjoint.comp
        (S.comp ((kernelStinespringRep ψ a).comp (kernelStinespringOp ψ))) := by
  have hsqrt_comm : Commute (CFC.sqrt S) (kernelStinespringRep ψ a) :=
    (hcomm a).cfcₙ_nnreal NNReal.sqrt
  have hsqrt_sq : (CFC.sqrt S).comp (CFC.sqrt S) = S := CFC.sqrt_mul_sqrt_self S hS
  ext η
  simp only [ContinuousLinearMap.comp_apply]
  have hc := DFunLike.congr_fun hsqrt_comm.eq (kernelStinespringOp ψ η)
  simp only [mul_apply_eq_comp] at hc
  rw [← hc, ← ContinuousLinearMap.comp_apply (CFC.sqrt S) (CFC.sqrt S), hsqrt_sq]

/-- Equivalence between completely positive map dominance `φ ≤ ψ` and operator-valued kernel
dominance `K_φ ≤ K_ψ` (Section 4, Corollary 4.2). -/
theorem isCPMapLe_iff_isOpKernelLe (φ ψ : A →CP (H →L[ℂ] H)) :
    IsCPMapLe φ ψ ↔ IsOpKernelLe (cpKernel φ) (cpKernel ψ) := by
  constructor
  · rintro ⟨δ, hδ⟩ n a ξ
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, cpKernel ψ (a i) (a j) (ξ j)⟫_ℂ) =
          (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, cpKernel φ (a i) (a j) (ξ j)⟫_ℂ) +
            (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, cpKernel δ (a i) (a j) (ξ j)⟫_ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [cpKernel_apply, ← hδ (star (a i) * a j), add_apply, inner_add_right]
    have hnn := (isOpPosDefKernel_cpKernel δ).2 n a ξ
    rw [hsplit, Complex.add_re]
    linarith
  · intro hKL
    obtain ⟨T, ⟨hT_nonneg, hT_le_one, hT_fac⟩, -⟩ :=
      ((opKernelLe_tfae (cpKernel φ) (cpKernel ψ)).out 1 2).mp hKL
    have hcomm := commute_kernelStinespringRep_of_factor φ ψ T hT_fac
    have h1T_nonneg : 0 ≤ 1 - T := sub_nonneg.mpr hT_le_one
    have h1T_comm (b : A) : Commute (1 - T) (kernelStinespringRep ψ b) :=
      (Commute.one_left _).sub_left (hcomm b)
    have hsqrt_1T_sa : IsSelfAdjoint (CFC.sqrt (1 - T)) := (CFC.sqrt_nonneg (1 - T)).isSelfAdjoint
    let Vδ : H →L[ℂ] KernelFactorSpace (cpKernel ψ) :=
      (CFC.sqrt (1 - T)).comp (kernelStinespringOp ψ)
    refine ⟨CStarAlgebra.compressionCP (kernelStinespringRep ψ).toNonUnitalStarAlgHom Vδ,
      fun b ↦ ?_⟩
    have hφb :
        φ b = (kernelStinespringOp ψ).adjoint.comp
          (T.comp ((kernelStinespringRep ψ b).comp (kernelStinespringOp ψ))) := by
      have h1b := hT_fac 1 b
      rw [cpKernel_apply, star_one, one_mul] at h1b
      rw [factorOp_cpKernel_eq_rep_comp_op ψ b] at h1b
      exact h1b.symm
    have hδb :
        CStarAlgebra.compressionCP (kernelStinespringRep ψ).toNonUnitalStarAlgHom Vδ b =
          (kernelStinespringOp ψ).adjoint.comp
            ((1 - T).comp ((kernelStinespringRep ψ b).comp (kernelStinespringOp ψ))) := by
      rw [← compression_sqrt_commute ψ (1 - T) h1T_nonneg h1T_comm b]
      ext η
      simp [Vδ, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp,
        hsqrt_1T_sa.adjoint_eq]
    rw [hφb, hδb, ← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp,
      add_sub_cancel, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      kernelStinespringOp_adjoint_comp_rep_comp_op]

/-- **Belavkin's Non-Commutative Radon–Nikodym Theorem for Completely Positive Maps**
(Corollary 4.2, eq. `\eqref{eq:D2}`): for completely positive maps
`φ, ψ : A →CP (H →L[ℂ] H)`, `φ ≤ ψ` if and only if there exists a unique positive operator
`0 ≤ T ≤ 1` in the commutant `π_ψ(A)'` such that
`φ(a) = V_ψ^* T^{1/2} π_ψ(a) T^{1/2} V_ψ` for all `a : A`. -/
theorem belavkinRadonNikodym_iff (φ ψ : A →CP (H →L[ℂ] H)) :
    IsCPMapLe φ ψ ↔
      ∃! T : KernelFactorSpace (cpKernel ψ) →L[ℂ] KernelFactorSpace (cpKernel ψ),
        0 ≤ T ∧ T ≤ 1 ∧ (∀ a : A, Commute T (kernelStinespringRep ψ a)) ∧
          ∀ a : A, φ a =
            (kernelStinespringOp ψ).adjoint.comp
              ((CFC.sqrt T).comp
                ((kernelStinespringRep ψ a).comp
                  ((CFC.sqrt T).comp (kernelStinespringOp ψ)))) := by
  have h_eq (T : KernelFactorSpace (cpKernel ψ) →L[ℂ] KernelFactorSpace (cpKernel ψ))
      (hT_nonneg : 0 ≤ T) :
      ((∀ a : A, Commute T (kernelStinespringRep ψ a)) ∧
        ∀ a : A, φ a =
          (kernelStinespringOp ψ).adjoint.comp
            ((CFC.sqrt T).comp
              ((kernelStinespringRep ψ a).comp
                ((CFC.sqrt T).comp (kernelStinespringOp ψ))))) ↔
      (∀ a b : A, (factorOp (cpKernel ψ) a).adjoint.comp
        (T.comp (factorOp (cpKernel ψ) b)) = cpKernel φ a b) := by
    constructor
    · rintro ⟨hcomm, hφ⟩ a b
      have hsqrt_sq : (CFC.sqrt T).comp (CFC.sqrt T) = T := CFC.sqrt_mul_sqrt_self T hT_nonneg
      have hcomm_a : Commute (CFC.sqrt T) (kernelStinespringRep ψ (star a)) :=
        (hcomm (star a)).cfcₙ_nnreal NNReal.sqrt
      have hcomm_b : Commute (CFC.sqrt T) (kernelStinespringRep ψ b) :=
        (hcomm b).cfcₙ_nnreal NNReal.sqrt
      refine ContinuousLinearMap.ext fun η ↦ ?_
      rw [factorOp_cpKernel_eq_rep_comp_op, factorOp_cpKernel_eq_rep_comp_op, cpKernel_apply,
        hφ (star a * b)]
      simp only [ContinuousLinearMap.comp_apply, map_mul, mul_apply_eq_comp]
      have hcb := DFunLike.congr_fun hcomm_b.eq (kernelStinespringOp ψ η)
      simp only [mul_apply_eq_comp] at hcb
      rw [← hcb]
      have hca := DFunLike.congr_fun hcomm_a.eq
        ((CFC.sqrt T) ((kernelStinespringRep ψ b) ((kernelStinespringOp ψ) η)))
      simp only [mul_apply_eq_comp] at hca
      rw [hca, ← ContinuousLinearMap.comp_apply (CFC.sqrt T) (CFC.sqrt T), hsqrt_sq,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    · intro hfac
      have hcomm := commute_kernelStinespringRep_of_factor φ ψ T hfac
      refine ⟨hcomm, fun a ↦ ?_⟩
      rw [compression_sqrt_commute ψ T hT_nonneg hcomm a]
      have h1a := hfac 1 a
      rw [cpKernel_apply, star_one, one_mul] at h1a
      rw [factorOp_cpKernel_eq_rep_comp_op ψ a] at h1a
      exact h1a.symm
  have h12 := (opKernelLe_tfae (cpKernel φ) (cpKernel ψ)).out 1 2
  rw [isCPMapLe_iff_isOpKernelLe, h12]
  constructor
  · rintro ⟨T, ⟨hT_nonneg, hT_le_one, hT_fac⟩, hT_uniq⟩
    refine ⟨T, ⟨hT_nonneg, hT_le_one, (h_eq T hT_nonneg).mpr hT_fac⟩, ?_⟩
    rintro T' ⟨hT'_nonneg, hT'_le_one, hT'_comm, hT'_φ⟩
    exact hT_uniq T' ⟨hT'_nonneg, hT'_le_one, (h_eq T' hT'_nonneg).mp ⟨hT'_comm, hT'_φ⟩⟩
  · rintro ⟨T, ⟨hT_nonneg, hT_le_one, hT_comm, hT_φ⟩, hT_uniq⟩
    refine ⟨T, ⟨hT_nonneg, hT_le_one, (h_eq T hT_nonneg).mp ⟨hT_comm, hT_φ⟩⟩, ?_⟩
    rintro T' ⟨hT'_nonneg, hT'_le_one, hT'_fac⟩
    exact hT_uniq T' ⟨hT'_nonneg, hT'_le_one, (h_eq T' hT'_nonneg).mpr hT'_fac⟩

end BelavkinRadonNikodym

section CPGaussian

universe u v w

variable {A : Type u} {H : Type v} {ι : Type w} [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Gaussian Process Representation of a Completely Positive Map** (Corollary 4.3,
eq. `\eqref{eq:d7}`): given a Hilbert basis `b` of `KernelFactorSpace (cpKernel ψ)`, defines
`W_ψ(a) = ∑' i, (V_ψ(a)^* b_i) Z_i = ∑' i, ((π_ψ(a) V_ψ)^* b_i) Z_i`. -/
def cpGaussianProcess (ψ : A →CP (H →L[ℂ] H))
    (b : HilbertBasis ι ℂ (KernelFactorSpace (cpKernel ψ))) (a : A) :
    StdGaussianSpace ι → H :=
  gaussianKernelProcess (cpKernel ψ) b a

/-- `cpGaussianProcess ψ b` agrees pointwise with `∑' i, ((π_ψ(a) V_ψ)^* b_i) Z_i`. -/
theorem cpGaussianProcess_eq_rep_op (ψ : A →CP (H →L[ℂ] H))
    (b : HilbertBasis ι ℂ (KernelFactorSpace (cpKernel ψ))) (a : A) :
    cpGaussianProcess ψ b a =
      gaussianSeries
        (fun i ↦ ((kernelStinespringRep ψ a).comp (kernelStinespringOp ψ)).adjoint (b i)) := by
  rw [← factorOp_cpKernel_eq_rep_comp_op]
  rfl

/-- Under Hilbert–Schmidt square-summability, `cpGaussianProcess ψ b` is a genuine `H`-valued
Gaussian process (`ProbabilityTheory.IsGaussianProcess`). -/
theorem isGaussianProcess_cpGaussianProcess (ψ : A →CP (H →L[ℂ] H))
    (b : HilbertBasis ι ℂ (KernelFactorSpace (cpKernel ψ)))
    (htr : ∀ a, Summable (fun i : ι ↦ ‖(factorOp (cpKernel ψ) a).adjoint (b i)‖ ^ 2)) :
    IsGaussianProcess (cpGaussianProcess ψ b) (stdGaussianMeasure ι) :=
  isGaussianProcess_gaussianKernelProcess (cpKernel ψ) b htr

/-- `cpGaussianProcess ψ b a` has zero Bochner expectation for every `a : A`. -/
@[simp]
theorem integral_cpGaussianProcess_eq_zero (ψ : A →CP (H →L[ℂ] H))
    (b : HilbertBasis ι ℂ (KernelFactorSpace (cpKernel ψ)))
    (htr : ∀ a, Summable (fun i : ι ↦ ‖(factorOp (cpKernel ψ) a).adjoint (b i)‖ ^ 2)) (a : A) :
    ∫ ω, cpGaussianProcess ψ b a ω ∂stdGaussianMeasure ι = 0 :=
  integral_gaussianKernelProcess_eq_zero (cpKernel ψ) b htr a

/-- **Covariance Identity for CP Maps** (Corollary 4.3):
`𝔼[⟨ξ, W_ψ(a)⟩_H * ⟨W_ψ(c), η⟩_H] = ⟨ξ, ψ(a^* c) η⟩_H`. -/
theorem integral_inner_cpGaussianProcess (ψ : A →CP (H →L[ℂ] H))
    (b : HilbertBasis ι ℂ (KernelFactorSpace (cpKernel ψ)))
    (htr : ∀ a, Summable (fun i : ι ↦ ‖(factorOp (cpKernel ψ) a).adjoint (b i)‖ ^ 2))
    (a c : A) (ξ η : H) :
    ∫ ω, ⟪ξ, cpGaussianProcess ψ b a ω⟫_ℂ *
        ⟪cpGaussianProcess ψ b c ω, η⟫_ℂ ∂stdGaussianMeasure ι =
      ⟪ξ, ψ (star a * c) η⟫_ℂ :=
  integral_inner_gaussianKernelProcess (cpKernel ψ) b htr a c ξ η

/-- **Direct Integral Gaussian Representation of a Completely Positive Map** (Corollary 4.3,
eq. `\eqref{eq:d7}`): `ψ(a^* c) = ∫_Ω |W_ψ(a)⟩⟨W_ψ(c)| dℙ` as a Bochner integral in `H →L[ℂ] H`. -/
theorem integral_rankOne_cpGaussianProcess (ψ : A →CP (H →L[ℂ] H))
    (b : HilbertBasis ι ℂ (KernelFactorSpace (cpKernel ψ)))
    (htr : ∀ a, Summable (fun i : ι ↦ ‖(factorOp (cpKernel ψ) a).adjoint (b i)‖ ^ 2))
    (a c : A) :
    ∫ ω, rankOne ℂ (cpGaussianProcess ψ b a ω) (cpGaussianProcess ψ b c ω)
        ∂stdGaussianMeasure ι =
      ψ (star a * c) :=
  integral_rankOne_gaussianKernelProcess (cpKernel ψ) b htr a c

/-- **Trace-Class Existence for CP Gaussian Realizations** (Corollary 4.3): if `ψ(a^* a)` is
trace-class with respect to some Hilbert basis of `H` for every `a : A`, there exists a zero-mean
`H`-valued Gaussian process realizing `ψ(a^* c) = ∫_Ω |W_ψ(a)⟩⟨W_ψ(c)| dℙ`. -/
theorem exists_cpGaussianProcess_of_traceClass {κ : Type*} (ψ : A →CP (H →L[ℂ] H))
    (e : HilbertBasis κ ℂ H)
    (htr : ∀ a, Summable (fun j : κ ↦ (⟪e j, ψ (star a * a) (e j)⟫_ℂ).re)) :
    ∃ (w : Type (max u v)) (b : HilbertBasis w ℂ (KernelFactorSpace (cpKernel ψ))),
      IsGaussianProcess (cpGaussianProcess ψ b) (stdGaussianMeasure w) ∧
        (∀ a, ∫ ω, cpGaussianProcess ψ b a ω ∂stdGaussianMeasure w = 0) ∧
        (∀ a c, ∫ ω, rankOne ℂ (cpGaussianProcess ψ b a ω) (cpGaussianProcess ψ b c ω)
            ∂stdGaussianMeasure w = ψ (star a * c)) :=
  exists_gaussianKernelProcess_of_traceClass (cpKernel ψ) e htr

/-- **Finite-Dimensional Existence for CP Gaussian Realizations** (Corollary 4.3): when `H` is
finite-dimensional over `ℂ`, every completely positive map `ψ : A →CP (H →L[ℂ] H)` admits a
zero-mean `H`-valued Gaussian process realizing `ψ(a^* c) = ∫_Ω |W_ψ(a)⟩⟨W_ψ(c)| dℙ`. -/
theorem exists_cpGaussianProcess_of_finiteDimensional [FiniteDimensional ℂ H]
    (ψ : A →CP (H →L[ℂ] H)) :
    ∃ (w : Type (max u v)) (b : HilbertBasis w ℂ (KernelFactorSpace (cpKernel ψ))),
      IsGaussianProcess (cpGaussianProcess ψ b) (stdGaussianMeasure w) ∧
        (∀ a, ∫ ω, cpGaussianProcess ψ b a ω ∂stdGaussianMeasure w = 0) ∧
        (∀ a c, ∫ ω, rankOne ℂ (cpGaussianProcess ψ b a ω) (cpGaussianProcess ψ b c ω)
            ∂stdGaussianMeasure w = ψ (star a * c)) :=
  exists_gaussianKernelProcess_of_finiteDimensional (cpKernel ψ)

end CPGaussian

section WitnessAndErrata

private def swapOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v.ofLp 1 else v.ofLp 0)
      map_add' _ _ := by ext i; fin_cases i <;> simp
      map_smul' _ _ := by ext i; fin_cases i <;> simp }

private def finTwoChannel :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →CP
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  CStarAlgebra.compressionCP
    (NonUnitalStarAlgHom.id ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) swapOp

/-- Non-degenerate intended-domain witness for Corollaries 4.1–4.3: a unital, non-trivial
completely positive quantum channel `ψ` on `mathcal{L}(ℂ^2)` whose Stinespring dilation is minimal
and isometric. -/
theorem exists_unital_cpMap_fin_two :
    ∃ ψ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →CP
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ψ 1 = 1 ∧ (∃ a, ψ a ≠ a) ∧ Isometry (kernelStinespringOp ψ) ∧
        (kernelStinespringDilation ψ).IsMinimal := by
  have hadj : swapOp.adjoint = swapOp := by
    refine ((ContinuousLinearMap.eq_adjoint_iff swapOp swapOp).mpr fun x y ↦ ?_).symm
    simp [swapOp, PiLp.inner_apply, Fin.sum_univ_two, add_comm]
  have hunital : finTwoChannel 1 = 1 := by
    ext v i
    simp only [finTwoChannel, CStarAlgebra.compressionCP_apply,
      NonUnitalStarAlgHom.coe_id, id_eq, hadj, ContinuousLinearMap.comp_apply,
      one_apply_eq_self]
    fin_cases i <;> simp [swapOp]
  let proj0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v.ofLp 0 else 0)
        map_add' _ _ := by ext i; fin_cases i <;> simp
        map_smul' _ _ := by ext i; fin_cases i <;> simp }
  have hne : finTwoChannel proj0 ≠ proj0 := by
    intro h0
    let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e0).ofLp 0) h0
    rw [finTwoChannel, CStarAlgebra.compressionCP_apply, hadj] at happ
    simp [swapOp, proj0, e0] at happ
  exact ⟨finTwoChannel, hunital, ⟨proj0, hne⟩,
    (isometry_kernelStinespringOp_iff finTwoChannel).mpr hunital,
    isMinimal_kernelStinespringDilation finTwoChannel⟩

/-- Constant identity operator-valued kernel `K((), ()) = 1` on `Unit × Unit`. -/
def unitIdKernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Unit → Unit → (H →L[ℂ] H) :=
  fun _ _ ↦ 1

/-- `unitIdKernel H` is an operator-valued positive definite kernel. -/
theorem isOpPosDefKernel_unitIdKernel (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsOpPosDefKernel (unitIdKernel H) := by
  refine ⟨fun _ _ ↦ ContinuousLinearMap.adjoint_id, fun n s a ↦ ?_⟩
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ⟪a i, unitIdKernel H (s i) (s j) (a j)⟫_ℂ) =
        ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
    simp only [unitIdKernel, one_apply_eq_self, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hsum]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- `Fact` instance registering positive definiteness of `unitIdKernel H`. -/
instance instFactIsOpPosDefKernelUnitIdKernel (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Fact (IsOpPosDefKernel (unitIdKernel H)) :=
  ⟨isOpPosDefKernel_unitIdKernel H⟩

/-- **Counterexample to Unconditional $H$-Valued Series Convergence** (Theorem 2.3, Definition
2.5, and Corollaries 3.5 and 4.3): for the identity kernel `K((), ()) = 1` on any complex Hilbert
space `H` possessing an infinite Hilbert basis `(e_j)_{j : κ}` (such as `ℓ²(ℕ, ℂ)`), the
Hilbert–Schmidt norm sum `∑_i ‖V(())^* b_i‖_H^2` diverges for every Hilbert basis `(b_i)` of
`KernelFactorSpace K`, so `∑_i (V(())^* b_i) Z_i` does not define an `L²(Ω, ℙ; H)`-valued
process without a trace-class hypothesis on `K(s, s)`. -/
theorem not_summable_adjoint_factorOp_id {H κ ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Infinite κ]
    (e : HilbertBasis κ ℂ H) (b : HilbertBasis ι ℂ (KernelFactorSpace (unitIdKernel H))) :
    ¬ Summable (fun i : ι ↦ ‖(factorOp (unitIdKernel H) ()).adjoint (b i)‖ ^ 2) := by
  intro hsum
  have hnorm_i (i : ι) :
      ‖(factorOp (unitIdKernel H) ()).adjoint (b i)‖ ^ 2 =
        ∑' j : κ, ‖⟪b i, factorOp (unitIdKernel H) () (e j)⟫_ℂ‖ ^ 2 := by
    have hparseval := e.tsum_inner_mul_inner
      ((factorOp (unitIdKernel H) ()).adjoint (b i))
      ((factorOp (unitIdKernel H) ()).adjoint (b i))
    have hre :
        (∑' j : κ, ⟪(factorOp (unitIdKernel H) ()).adjoint (b i), e j⟫_ℂ *
          ⟪e j, (factorOp (unitIdKernel H) ()).adjoint (b i)⟫_ℂ).re =
        ‖(factorOp (unitIdKernel H) ()).adjoint (b i)‖ ^ 2 := by
      rw [hparseval]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [← hre, Complex.re_tsum (e.summable_inner_mul_inner _ _)]
    refine tsum_congr fun j ↦ ?_
    rw [re_inner_mul_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
  have hnorm_j (j : κ) :
      ∑' i : ι, ‖⟪b i, factorOp (unitIdKernel H) () (e j)⟫_ℂ‖ ^ 2 = 1 := by
    have hparseval := b.tsum_inner_mul_inner
      (factorOp (unitIdKernel H) () (e j)) (factorOp (unitIdKernel H) () (e j))
    rw [inner_factorOp] at hparseval
    have hej : (⟪e j, e j⟫_ℂ).re = 1 := by
      calc (⟪e j, e j⟫_ℂ).re = ‖e j‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (e j)
        _ = 1 := by rw [e.orthonormal.1 j, one_pow]
    have hre := congrArg Complex.re hparseval
    rw [unitIdKernel, one_apply_eq_self, hej] at hre
    rw [← hre, Complex.re_tsum (b.summable_inner_mul_inner _ _)]
    refine tsum_congr fun i ↦ (re_inner_mul_symm _ _).symm
  have henn :
      (∑' i : ι, ENNReal.ofReal (‖(factorOp (unitIdKernel H) ()).adjoint (b i)‖ ^ 2)) =
        ∑' j : κ, (1 : ENNReal) := by
    have hstep1 :
        (∑' i : ι, ENNReal.ofReal (‖(factorOp (unitIdKernel H) ()).adjoint (b i)‖ ^ 2)) =
          ∑' i : ι, ∑' j : κ,
            ENNReal.ofReal (‖⟪b i, factorOp (unitIdKernel H) () (e j)⟫_ℂ‖ ^ 2) := by
      refine tsum_congr fun i ↦ ?_
      rw [hnorm_i i, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      refine (Complex.reCLM.summable (e.summable_inner_mul_inner
        ((factorOp (unitIdKernel H) ()).adjoint (b i))
        ((factorOp (unitIdKernel H) ()).adjoint (b i)))).congr fun j ↦ ?_
      simp only [Complex.reCLM_apply]
      rw [re_inner_mul_symm, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    have hstep2 :
        (∑' j : κ, ∑' i : ι,
            ENNReal.ofReal (‖⟪b i, factorOp (unitIdKernel H) () (e j)⟫_ℂ‖ ^ 2)) =
          ∑' j : κ, (1 : ENNReal) := by
      refine tsum_congr fun j ↦ ?_
      rw [← ENNReal.ofReal_one, ← hnorm_j j, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ?_]
      refine (Complex.reCLM.summable (b.summable_inner_mul_inner
        (factorOp (unitIdKernel H) () (e j))
        (factorOp (unitIdKernel H) () (e j)))).congr fun i ↦ ?_
      simp only [Complex.reCLM_apply]
      exact re_inner_mul_symm (factorOp (unitIdKernel H) () (e j)) (b i)
    rw [hstep1, tsum_comm, hstep2]
  have htop : (∑' j : κ, (1 : ENNReal)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact hsum.tsum_ofReal_ne_top (henn.trans htop)

end WitnessAndErrata

end Papers.arxiv_2405_09315
