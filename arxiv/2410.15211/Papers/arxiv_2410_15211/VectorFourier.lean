module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Vector Fourier analysis on
   compact groups and Assiamoua spaces", arXiv:2410.15211 (v2), https://arxiv.org/abs/2410.15211v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and proofs/repairs formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15211.Basic
public import PaperLib.RepresentationTheory.Continuous.CompactMultiplier.FourierSynthesis
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.RepresentationTheory.Compact.DegreeSum
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Vector-Valued Fourier Transforms on Compact Groups: Uniqueness, Riemann–Lebesgue, and Plancherel

This module formalizes under standard Lean axioms the vector-valued Fourier analysis theorems of
Yaogan Mensah on compact topological groups: finite-support vector Fourier synthesis and Schur
orthogonality, boundedness and injectivity of the Fourier transform
$L^1(G, A) \to \mathscr{S}_\infty(\widehat{G}, A)$, the vector Riemann–Lebesgue lemma and density
of $\widehat{L^1(G, A)}$ in $\mathscr{S}_0(\widehat{G}, A)$, the repaired vector Plancherel
isometry $L^2(G, A) \simeq \mathscr{S}_2(\widehat{G}, A)$ for complex Hilbert spaces $A$, Fourier
inversion in $L^2(G, A)$ and $C(G, A)$, and compiling counterexamples to the unpatched Plancherel
and transposed-inversion statements.

## Main declarations

* `Papers.arxiv_2410_15211.vectorFourierSynthesis`,
  `Papers.arxiv_2410_15211.vectorFourier_vectorFourierSynthesis`: finite-support vector Fourier
  synthesis and Schur orthogonality on `UnitaryDual G`.
* `Papers.arxiv_2410_15211.continuousMapToLpCLM`: canonical continuous linear embedding
  `C(G, A) →L[ℂ] Lp A p (TauCeti.haarProb G)` without second-countability restrictions.
* `Papers.arxiv_2410_15211.vectorFourierInftyCLM`,
  `Papers.arxiv_2410_15211.ae_eq_zero_of_vectorFourier_eq_zero`,
  `Papers.arxiv_2410_15211.vectorFourierInftyCLM_injective`: continuous linear Fourier map
  $L^1(G, A) \to \mathscr{S}_\infty(\widehat{G}, A)$ of norm at most $1$ and $L^1$ Fourier
  uniqueness via Hahn–Banach.
* `Papers.arxiv_2410_15211.vectorFourier_mem_assiamouaZeroSubmodule`,
  `Papers.arxiv_2410_15211.vectorFourierZeroCLM`,
  `Papers.arxiv_2410_15211.vectorFourierZeroCLM_injective`,
  `Papers.arxiv_2410_15211.denseRange_vectorFourierZeroCLM`: vector Riemann–Lebesgue lemma and
  norm density of the $L^1$ Fourier image in $\mathscr{S}_0(\widehat{G}, A)$.
* `Papers.arxiv_2410_15211.memAssiamoua_two_vectorFourier`,
  `Papers.arxiv_2410_15211.norm_sq_assiamoua_two_vectorFourier`,
  `Papers.arxiv_2410_15211.vectorPlancherelEquiv`: repaired Plancherel linear isometric
  equivalence $L^2(G, A) \simeq_{\ell i} \mathscr{S}_2(\widehat{G}, A)$ when $A$ is a complex
  Hilbert space.
* `Papers.arxiv_2410_15211.hasSum_vectorFourier_l2`,
  `Papers.arxiv_2410_15211.hasSum_vectorFourier_continuous`,
  `Papers.arxiv_2410_15211.hasSum_vectorFourier_continuous_apply`: unconditional $L^2$ Fourier
  inversion for Hilbert $A$, and uniform/pointwise Fourier inversion on $C(G, A)$ under Fourier
  series summability for arbitrary complex Banach $A$.
* `Papers.arxiv_2410_15211.erratum_plancherel_non_hilbert_of_card_two`,
  `Papers.arxiv_2410_15211.erratum_plancherel_non_hilbert_counterexample`,
  `Papers.arxiv_2410_15211.erratum_transposed_fourier_inversion_of_nonabelian`,
  `Papers.arxiv_2410_15211.erratum_transposed_fourier_inversion_counterexample`: compiling
  counterexamples for the Section 4 Plancherel and inversion errata.

## Source correspondence

* Section 4, Theorem 4.2 (lines 150–152): `vectorFourierInftyCLM`, `vectorFourierInftyCLM_apply`,
  `norm_vectorFourierInftyCLM_apply_le`, `norm_vectorFourierInftyCLM_le`,
  `ae_eq_zero_of_vectorFourier_eq_zero`, `vectorFourierInftyCLM_injective`.
* Section 4, Theorem 4.3 (lines 154–156): `vectorFourier_mem_assiamouaZeroSubmodule`,
  `vectorFourierZeroCLM`, `vectorFourierZeroCLM_apply`, `vectorFourierZeroCLM_injective`,
  `denseRange_vectorFourierZeroCLM`.
* Section 4, Theorem 4.4 (`\label{Plancherel}`, lines 158–161, repaired):
  `memAssiamoua_two_vectorFourier`, `norm_sq_assiamoua_two_vectorFourier`,
  `vectorPlancherelEquiv`, `vectorPlancherelEquiv_apply`, `hasSum_vectorFourier_l2`,
  `hasSum_vectorFourier_continuous_of_summable_norm`, `hasSum_vectorFourier_continuous`,
  `hasSum_vectorFourier_continuous_apply`.

## Formalization Notes

* Section 4, Theorem 4.4 (`arXiv:2410.15211v2`, lines 158–161): Section 4 takes `A` to be an
  arbitrary complex Banach space (`arXiv:2410.15211v2`, line 114), and Theorem 4.4 states that
  $f \mapsto \widehat{f}$ is an isometry from $L^2(G, A)$ onto $\mathscr{S}_2(\widehat{G}, A)$
  without assuming that `A` is a Hilbert space. Taking $G = \mathbb{Z}/2\mathbb{Z}$
  (`Multiplicative (ZMod 2)` with the discrete topology) and $A = \ell^1_2$
  (`PiLp 1 (fun _ : Fin 2 ↦ ℂ)`), the function $f(1) = e_0$, $f(-1) = e_1$ satisfies
  $\|f\|_{L^2(G, A)} = 1$ whereas $\|\widehat{f}\|_{\mathscr{S}_2(\widehat{G}, A)}^2 \ge 3/2 > 1$;
  see `erratum_plancherel_non_hilbert_counterexample`. The formalization restricts
  `vectorPlancherelEquiv` and `hasSum_vectorFourier_l2` to complex Hilbert spaces `A`.
* Section 4, line 160 (`arXiv:2410.15211v2`): First, the displayed inversion formula omits the
  basis arguments $(\xi_i^\sigma, \xi_j^\sigma)$ to $\widehat{f}(\sigma)$; applying
  $\widehat{f}(\sigma)$ to the transposed pair $(\xi_j^\sigma, \xi_i^\sigma)$ appearing in lines
  135, 182, 212, 223, and 234 fails on non-abelian compact groups such as $S_3$
  (`Equiv.Perm (Fin 3)`), as shown in `erratum_transposed_fourier_inversion_counterexample`. Second,
  for general $f \in L^2(G, A)$ the Fourier series converges unconditionally in $L^2(G, A)$
  (`hasSum_vectorFourier_l2`) rather than necessarily pointwise everywhere; uniform and pointwise
  convergence hold for continuous $f \in C(G, A)$ with summable Fourier series
  (`hasSum_vectorFourier_continuous`, `hasSum_vectorFourier_continuous_apply`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2410_15211

/-! ### Finite-support vector Fourier synthesis and Schur orthogonality -/

section VectorFourierSynthesis

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Finite-support vector Fourier synthesis on `S : Finset (UnitaryDual G)` sending
`φ : AssiamouaAmbient G A` to the continuous function
`x ↦ ∑ σ ∈ S, d_σ • ∑ i, ∑ j, ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ • φ σ (e_i, e_j)`. -/
noncomputable def vectorFourierSynthesis (S : Finset (UnitaryDual G))
    (φ : AssiamouaAmbient G A) : C(G, A) where
  toFun x := ∑ σ ∈ S, (repDimNat σ : ℂ) •
    ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
      ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ • φ σ (repBasis σ i) (repBasis σ j)
  continuous_toFun := by
    refine continuous_finsetSum S fun σ _ ↦ Continuous.const_smul ?_ _
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact (continuous_const.inner ((continuous_repHom σ).clm_apply continuous_const)).smul
      continuous_const

/-- Pointwise evaluation formula for `vectorFourierSynthesis`. -/
@[simp, grind =]
lemma vectorFourierSynthesis_apply (S : Finset (UnitaryDual G))
    (φ : AssiamouaAmbient G A) (x : G) :
    vectorFourierSynthesis S φ x =
      ∑ σ ∈ S, (repDimNat σ : ℂ) •
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ • φ σ (repBasis σ i) (repBasis σ j) := by
  rw [vectorFourierSynthesis]; rfl

/-- Expansion of `vectorFourierSynthesis S φ` as a finite sum of singleton syntheses. -/
lemma vectorFourierSynthesis_eq_sum_singleton (S : Finset (UnitaryDual G))
    (φ : AssiamouaAmbient G A) :
    vectorFourierSynthesis S φ = ∑ σ ∈ S, vectorFourierSynthesis {σ} φ := by
  ext x
  simp only [vectorFourierSynthesis_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    Finset.sum_singleton]

/-- Pointwise bound on a singleton vector Fourier synthesis block. -/
theorem norm_vectorFourierSynthesis_singleton_apply_le (σ : UnitaryDual G)
    (φ : AssiamouaAmbient G A) (x : G) :
    ‖vectorFourierSynthesis {σ} φ x‖ ≤
      (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖φ σ (repBasis σ i) (repBasis σ j)‖ := by
  rw [vectorFourierSynthesis_apply, Finset.sum_singleton, norm_smul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  calc ‖⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ‖
      ≤ ‖repBasis σ i‖ * ‖repHom σ x (repBasis σ j)‖ := norm_inner_le_norm _ _
    _ = 1 * 1 := by
        rw [(repBasis σ).orthonormal.1 i, (isUnitary_repHom σ).norm_map,
          (repBasis σ).orthonormal.1 j]
    _ = 1 := one_mul 1

/-- Uniform norm bound on a singleton vector Fourier synthesis block in `C(G, A)`. -/
theorem norm_vectorFourierSynthesis_singleton_le [CompactSpace G] (σ : UnitaryDual G)
    (φ : AssiamouaAmbient G A) :
    ‖vectorFourierSynthesis {σ} φ‖ ≤
      (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖φ σ (repBasis σ i) (repBasis σ j)‖ :=
  ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) |>.mpr
    (norm_vectorFourierSynthesis_singleton_apply_le σ φ)

/-- Vector Fourier orthogonality for finite-support synthesis: applying `vectorFourier` to
`vectorFourierSynthesis S φ` recovers `φ τ` when `τ ∈ S` and `0` otherwise. -/
theorem vectorFourier_vectorFourierSynthesis [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompleteSpace A] (inst : DecidableEq (UnitaryDual G))
    (S : Finset (UnitaryDual G)) (φ : AssiamouaAmbient G A) (τ : UnitaryDual G) :
    vectorFourier (vectorFourierSynthesis S φ) τ = if τ ∈ S then φ τ else 0 := by
  classical
  refine sesqMap_ext_basis fun a b ↦ ?_
  rw [vectorFourier_basis]
  have hint_term : ∀ (σ : UnitaryDual G) (i j : Fin (repDimNat σ)),
      Integrable (fun x : G ↦
        (⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ *
            ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ) •
          φ σ (repBasis σ i) (repBasis σ j)) (TauCeti.haarProb G) := fun σ i j ↦ by
    have hc1 : Continuous fun x : G ↦ ⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ := by
      simp_rw [(isUnitary_repHom τ).adjoint_eq_inv]
      exact continuous_const.inner
        (((continuous_repHom τ).comp continuous_inv).clm_apply continuous_const)
    have hc2 : Continuous fun x : G ↦ ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ :=
      continuous_const.inner ((continuous_repHom σ).clm_apply continuous_const)
    exact ((hc1.mul hc2).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_i : ∀ (σ : UnitaryDual G) (i : Fin (repDimNat σ)),
      Integrable (fun x : G ↦ ∑ j : Fin (repDimNat σ),
        (⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ *
            ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ) •
          φ σ (repBasis σ i) (repBasis σ j)) (TauCeti.haarProb G) :=
    fun σ i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_term σ i j
  have hint_σ : ∀ σ : UnitaryDual G,
      Integrable (fun x : G ↦ (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ),
        ∑ j : Fin (repDimNat σ),
          (⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ *
              ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ) •
            φ σ (repBasis σ i) (repBasis σ j)) (TauCeti.haarProb G) :=
    fun σ ↦ (integrable_finsetSum Finset.univ fun i _ ↦ hint_i σ i).smul (repDimNat σ : ℂ)
  have hfun : (fun x : G ↦
      ⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ •
        vectorFourierSynthesis S φ x) =
      fun x : G ↦ ∑ σ ∈ S, (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ),
        ∑ j : Fin (repDimNat σ),
          (⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ *
              ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ) •
            φ σ (repBasis σ i) (repBasis σ j) := by
    ext x
    simp_rw [vectorFourierSynthesis_apply, Finset.smul_sum, smul_comm _ ((repDimNat _ : ℂ)),
      smul_smul]
  rw [hfun, integral_finsetSum S fun σ _ ↦ hint_σ σ]
  have hinner_lp : ∀ (σ : UnitaryDual G) (i j : Fin (repDimNat σ)),
      (∫ x : G, ⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ *
          ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ ∂TauCeti.haarProb G) =
        ⟪ContRepresentation.matrixCoeffLp (repHom σ) (continuous_repHom σ)
            (repBasis σ j) (repBasis σ i),
          ContRepresentation.matrixCoeffLp (repHom τ) (continuous_repHom τ)
            (repBasis τ b) (repBasis τ a)⟫_ℂ := fun σ i j ↦ by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContRepresentation.coeFn_matrixCoeffLp (repHom σ) (continuous_repHom σ)
        (repBasis σ j) (repBasis σ i),
      ContRepresentation.coeFn_matrixCoeffLp (repHom τ) (continuous_repHom τ)
        (repBasis τ b) (repBasis τ a)] with x hxσ hxτ
    rw [hxσ, hxτ, RCLike.inner_apply, inner_conj_symm,
      ContinuousLinearMap.adjoint_inner_right, mul_comm]
  have hstep : ∑ σ ∈ S, ∫ x : G, (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ),
      ∑ j : Fin (repDimNat σ),
        (⟪repBasis τ b, (repHom τ x).adjoint (repBasis τ a)⟫_ℂ *
            ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ) •
          φ σ (repBasis σ i) (repBasis σ j) ∂TauCeti.haarProb G =
      ∑ σ ∈ S, (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ⟪ContRepresentation.matrixCoeffLp (repHom σ) (continuous_repHom σ)
            (repBasis σ j) (repBasis σ i),
          ContRepresentation.matrixCoeffLp (repHom τ) (continuous_repHom τ)
            (repBasis τ b) (repBasis τ a)⟫_ℂ • φ σ (repBasis σ i) (repBasis σ j) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hint_i σ i]
    refine congrArg ((repDimNat σ : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term σ i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul_const, hinner_lp σ i j]
  rw [hstep]
  have hskel := TauCeti.isIrrepSkeleton_model ℂ G
  have hzero_off : ∀ σ : UnitaryDual G, σ ≠ τ → (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ),
      ∑ j : Fin (repDimNat σ), ⟪ContRepresentation.matrixCoeffLp (repHom σ) (continuous_repHom σ)
          (repBasis σ j) (repBasis σ i),
        ContRepresentation.matrixCoeffLp (repHom τ) (continuous_repHom τ)
          (repBasis τ b) (repBasis τ a)⟫_ℂ • φ σ (repBasis σ i) (repBasis σ j) = 0 := by
    intro σ hne
    rw [smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr (repDimNat_ne_zero σ))]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(repHom σ).schur_orthogonality (continuous_repHom σ) (repHom τ) (continuous_repHom τ)
      (isUnitary_repHom τ) (isIrreducible_repHom σ) (isIrreducible_repHom τ)
      (hskel.pairwise_isEmpty_equiv hne), zero_smul]
  by_cases hmem : τ ∈ S
  · rw [ite_eq_left hmem, Finset.sum_eq_single τ]
    · have hd0 : (repDimNat τ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (repDimNat_ne_zero τ)
      have hfinrank : Module.finrank ℂ (repSpace τ) = repDimNat τ := finrank_euclideanSpace_fin
      have hterm : ∀ i j : Fin (repDimNat τ),
          ⟪ContRepresentation.matrixCoeffLp (repHom τ) (continuous_repHom τ)
              (repBasis τ j) (repBasis τ i),
            ContRepresentation.matrixCoeffLp (repHom τ) (continuous_repHom τ)
              (repBasis τ b) (repBasis τ a)⟫_ℂ • φ τ (repBasis τ i) (repBasis τ j) =
            if i = a ∧ j = b then (repDimNat τ : ℂ)⁻¹ • φ τ (repBasis τ i) (repBasis τ j)
            else 0 := by
        intro i j
        rw [(repHom τ).schur_orthogonality_self (continuous_repHom τ) (isUnitary_repHom τ)
          (isIrreducible_repHom τ), hfinrank]
        by_cases hia : i = a <;> by_cases hjb : j = b
        · subst hia; subst hjb
          simp [(repBasis τ).orthonormal.1 i, (repBasis τ).orthonormal.1 j]
        · simp [hia, hjb, (repBasis τ).orthonormal.2 hjb]
        · simp [hia, hjb, (repBasis τ).orthonormal.2 hia]
        · simp [hia, hjb, (repBasis τ).orthonormal.2 hia, (repBasis τ).orthonormal.2 hjb]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [smul_smul, mul_inv_cancel₀ hd0]
        · intro j _ hjb; simp [hjb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · exact fun σ _ hne ↦ hzero_off σ hne
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hmem, zero_apply, zero_apply]
    exact Finset.sum_eq_zero fun σ hσS ↦ hzero_off σ (fun heq ↦ hmem (heq ▸ hσS))

end VectorFourierSynthesis

/-! ### Continuous `C(G, A) →L[ℂ] Lᵖ(G, A)` embedding without second-countability -/

section ContinuousMapLp

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

omit [Group G] [IsTopologicalGroup G] [NormedSpace ℂ A] in
private lemma stronglyMeasurable_continuousMap (g : C(G, A)) : StronglyMeasurable (g : G → A) :=
  g.continuous.stronglyMeasurable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

omit [NormedSpace ℂ A] in
private lemma memLp_continuousMap (p : ℝ≥0∞) (g : C(G, A)) :
    MemLp (g : G → A) p (TauCeti.haarProb G) :=
  MemLp.of_bound (stronglyMeasurable_continuousMap g).aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm g x)

omit [NormedSpace ℂ A] in
private lemma integrable_continuousMap_vec (g : C(G, A)) :
    Integrable (g : G → A) (TauCeti.haarProb G) :=
  (memLp_continuousMap 1 g).integrable le_rfl

/-- Canonical `ℂ`-linear continuous embedding of `C(G, A)` into `Lp A p (TauCeti.haarProb G)`
on a compact group `G` for any complex normed space `A`, without second-countability hypotheses. -/
noncomputable def continuousMapToLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(G, A) →L[ℂ] Lp A p (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun g := (memLp_continuousMap p g).toLp (g : G → A)
      map_add' g₁ g₂ := by
        rw [Lp.ext_iff]
        exact ((memLp_continuousMap p (g₁ + g₂)).coeFn_toLp.trans
          ((memLp_continuousMap p g₁).coeFn_toLp.add
            (memLp_continuousMap p g₂).coeFn_toLp).symm).trans (Lp.coeFn_add _ _).symm
      map_smul' c g := by
        rw [RingHom.id_apply, Lp.ext_iff]
        exact ((memLp_continuousMap p (c • g)).coeFn_toLp.trans
          ((memLp_continuousMap p g).coeFn_toLp.const_smul c).symm).trans
          (Lp.coeFn_smul c _).symm }
    1
    fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg g) ?_
      refine (eLpNorm_le_of_ae_bound (stronglyMeasurable_continuousMap g).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm g x)).trans ?_
      simp [measure_univ]

/-- Almost-everywhere representative of `continuousMapToLpCLM p g`. -/
theorem coeFn_continuousMapToLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(G, A)) :
    (continuousMapToLpCLM (G := G) (A := A) p g : G → A) =ᵐ[TauCeti.haarProb G] g := by
  rw [continuousMapToLpCLM]; exact (memLp_continuousMap p g).coeFn_toLp

/-- Under `SecondCountableTopologyEither G A`, `continuousMapToLpCLM` agrees with Mathlib's
`ContinuousMap.toLp`. -/
theorem continuousMapToLpCLM_eq_continuousMap_toLp [SecondCountableTopologyEither G A]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : C(G, A)) :
    continuousMapToLpCLM (G := G) (A := A) p g = ContinuousMap.toLp p (TauCeti.haarProb G) ℂ g :=
  Lp.ext ((coeFn_continuousMapToLpCLM p g).trans
    (ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) (TauCeti.haarProb G) g).symm)

end ContinuousMapLp

/-! ### Boundedness, injectivity, and Riemann–Lebesgue on `L¹(G, A)` -/

section VectorFourierL1

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

omit [NormedSpace ℂ A] in
private lemma norm_lp_one_eq_integral (f : Lp A 1 (TauCeti.haarProb G)) :
    ‖f‖ = ∫ x : G, ‖(f : G → A) x‖ ∂TauCeti.haarProb G :=
  L1.norm_eq_integral_norm f

/-- The continuous `ℂ`-linear Fourier transform `L¹(G, A) →L[ℂ] AssiamouaSpace G A ∞`. -/
noncomputable def vectorFourierInftyCLM :
    Lp A 1 (TauCeti.haarProb G) →L[ℂ] AssiamouaSpace G A ∞ :=
  LinearMap.mkContinuous
    { toFun f := ⟨vectorFourier (f : G → A),
        memAssiamoua_top_vectorFourier ((Lp.memLp f).integrable le_rfl)⟩
      map_add' f₁ f₂ := by
        refine DFunLike.ext _ _ fun σ ↦ ?_
        rw [AssiamouaSpace.coe_mk, AssiamouaSpace.add_apply, AssiamouaSpace.coe_mk,
          AssiamouaSpace.coe_mk]
        exact (vectorFourier_congr_ae (Lp.coeFn_add f₁ f₂) σ).trans
          (vectorFourier_add ((Lp.memLp f₁).integrable le_rfl)
            ((Lp.memLp f₂).integrable le_rfl) σ)
      map_smul' c f := by
        refine DFunLike.ext _ _ fun σ ↦ ?_
        rw [RingHom.id_apply, AssiamouaSpace.coe_mk, AssiamouaSpace.smul_apply,
          AssiamouaSpace.coe_mk]
        exact (vectorFourier_congr_ae (Lp.coeFn_smul c f) σ).trans
          (vectorFourier_smul c (f : G → A) σ) }
    1
    fun f ↦ by
      rw [one_mul, norm_assiamouaSpace_top]
      refine Real.iSup_le (fun σ ↦ ?_) (norm_nonneg f)
      rw [LinearMap.coe_mk, AddHom.coe_mk, AssiamouaSpace.coe_mk, norm_lp_one_eq_integral f]
      exact norm_vectorFourier_le ((Lp.memLp f).integrable le_rfl) σ

/-- Pointwise evaluation of `vectorFourierInftyCLM`. -/
@[simp, grind =]
lemma vectorFourierInftyCLM_apply (f : Lp A 1 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    vectorFourierInftyCLM f σ = vectorFourier (f : G → A) σ := by
  rw [vectorFourierInftyCLM]; rfl

/-- The operator `vectorFourierInftyCLM` is contractive on elements:
`‖vectorFourierInftyCLM f‖ ≤ ‖f‖`. -/
theorem norm_vectorFourierInftyCLM_apply_le (f : Lp A 1 (TauCeti.haarProb G)) :
    ‖vectorFourierInftyCLM f‖ ≤ ‖f‖ := by
  rw [norm_assiamouaSpace_top]
  refine Real.iSup_le (fun σ ↦ ?_) (norm_nonneg f)
  rw [vectorFourierInftyCLM_apply, norm_lp_one_eq_integral f]
  exact norm_vectorFourier_le ((Lp.memLp f).integrable le_rfl) σ

/-- The operator norm of `vectorFourierInftyCLM` is at most `1`. -/
theorem norm_vectorFourierInftyCLM_le :
    ‖vectorFourierInftyCLM (G := G) (A := A)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_vectorFourierInftyCLM_apply_le f

/-- `L¹` Fourier uniqueness for vector-valued functions into any complex Banach space `A`:
if `f : G → A` is Bochner integrable and `vectorFourier f σ = 0` for all `σ : UnitaryDual G`,
then `f =ᵐ[TauCeti.haarProb G] 0`. -/
theorem ae_eq_zero_of_vectorFourier_eq_zero [CompleteSpace A] {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) (hfour : ∀ σ : UnitaryDual G, vectorFourier f σ = 0) :
    f =ᵐ[TauCeti.haarProb G] 0 := by
  have hdual : ∀ ℓ : StrongDual ℂ A, ℓ ∘ f =ᵐ[TauCeti.haarProb G] 0 := by
    intro ℓ
    refine TauCeti.ae_eq_zero_of_fourierOp_eq_zero (TauCeti.isIrrepSkeleton_model ℂ G)
      (ℓ.integrable_comp hf) fun σ ↦ ?_
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [zero_apply, inner_zero_right]
    change ⟪u, (TauCeti.IrrepClass.model σ).fourierOp (fun x ↦ ℓ (f x)) v⟫_ℂ = 0
    rw [(TauCeti.IrrepClass.model σ).inner_fourierOp_right (ℓ.integrable_comp hf) u v]
    let u' : repSpace σ := u
    let v' : repSpace σ := v
    have hcomm := ℓ.integral_comp_comm (integrable_inner_adjoint_smul hf σ v' u')
    have hzero : ℓ (vectorFourier f σ v' u') = 0 := by
      rw [hfour σ, zero_apply, zero_apply, map_zero]
    rw [vectorFourier_apply hf σ v' u'] at hzero
    rw [← hzero, ← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, ContinuousLinearMap.adjoint_inner_right, mul_comm, repHom_def]
    rfl
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs ↦ ?_
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℂ (∫ x in s, f x ∂TauCeti.haarProb G)
  have hℓ_zero : ℓ (∫ x in s, f x ∂TauCeti.haarProb G) = 0 := by
    rw [← ℓ.integral_comp_comm hf.integrableOn]
    have hae : (fun x ↦ ℓ (f x)) =ᵐ[(TauCeti.haarProb G).restrict s] 0 :=
      ae_restrict_of_ae (hdual ℓ)
    simp [integral_congr_ae hae]
  rw [hℓ_zero] at hℓ
  exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hℓ.symm)

/-- Injectivity of `vectorFourierInftyCLM : L¹(G, A) →L[ℂ] AssiamouaSpace G A ∞` for any
complex Banach space `A`. -/
theorem vectorFourierInftyCLM_injective [CompleteSpace A] :
    Function.Injective (vectorFourierInftyCLM (G := G) (A := A)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [Lp.ext_iff]
  refine (ae_eq_zero_of_vectorFourier_eq_zero ((Lp.memLp f).integrable le_rfl) fun σ ↦ ?_).trans
    (Lp.coeFn_zero A 1 (TauCeti.haarProb G)).symm
  simpa only [vectorFourierInftyCLM_apply, AssiamouaSpace.zero_apply] using DFunLike.congr_fun hf σ

private lemma vectorFourier_indicator_const_le [CompleteSpace A] {s : Set G}
    (hs : MeasurableSet s) (c : A) (σ : UnitaryDual G) :
    ‖vectorFourier (s.indicator fun _ ↦ c) σ‖ ≤
      ‖(TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ))‖ * ‖c‖ := by
  have hint : Integrable (s.indicator fun _ ↦ c) (TauCeti.haarProb G) :=
    (integrable_const c).indicator hs
  have hint1 : Integrable (s.indicator fun _ ↦ (1 : ℂ)) (TauCeti.haarProb G) :=
    (integrable_const (1 : ℂ)).indicator hs
  refine sesqMap_opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg c)) fun ξ η ↦ ?_
  rw [vectorFourier_apply hint σ ξ η]
  let η' : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model σ).dim) := η
  let ξ' : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model σ).dim) := ξ
  have heq : (fun x : G ↦ ⟪η, (repHom σ x).adjoint ξ⟫_ℂ • s.indicator (fun _ ↦ c) x) =
      fun x : G ↦
        (s.indicator (fun _ ↦ (1 : ℂ)) x * ⟪(TauCeti.IrrepClass.model σ).rep x η', ξ'⟫_ℂ) • c := by
    ext x
    by_cases hx : x ∈ s
    · simp only [hx, Set.indicator_of_mem, one_mul, ContinuousLinearMap.adjoint_inner_right,
        repHom_def]
      rfl
    · simp [hx]
  rw [heq, integral_smul_const,
    ← (TauCeti.IrrepClass.model σ).inner_fourierOp_right hint1 η' ξ', norm_smul]
  have hbound :
      ‖⟪η', (TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ)) ξ'⟫_ℂ‖ ≤
        ‖(TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ))‖ * ‖ξ'‖ * ‖η'‖ := by
    calc ‖⟪η', (TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ)) ξ'⟫_ℂ‖
        ≤ ‖η'‖ *
            ‖(TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ)) ξ'‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖η'‖ * (‖(TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ))‖ *
            ‖ξ'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖(TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ))‖ *
            ‖ξ'‖ * ‖η'‖ := by
          ring
  exact (mul_le_mul_of_nonneg_right hbound (norm_nonneg c)).trans_eq (by
    change ‖_‖ * ‖ξ‖ * ‖η‖ * ‖c‖ = _; ring)

private lemma vectorFourier_indicator_mem_assiamouaZero [CompleteSpace A] (c : A)
    {s : Set G} (hs : MeasurableSet s) (hμs : TauCeti.haarProb G s < ∞) :
    vectorFourierInftyCLM (Lp.simpleFunc.indicatorConst 1 hs hμs.ne c) ∈
      assiamouaZeroSubmodule G A := by
  rw [mem_assiamouaZeroSubmodule_iff]
  intro ε hε
  have hcoe : (Lp.simpleFunc.indicatorConst (1 : ℝ≥0∞) hs hμs.ne c : G → A) =ᵐ[TauCeti.haarProb G]
      s.indicator fun _ ↦ c := by
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_coeFn
  by_cases hc : c = 0
  · subst hc
    refine Set.Finite.subset Set.finite_empty fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq, vectorFourierInftyCLM_apply] at hσ
    have h0 : vectorFourier (Lp.simpleFunc.indicatorConst (1 : ℝ≥0∞) hs hμs.ne (0 : A) : G → A)
        σ = 0 := by
      refine (vectorFourier_congr_ae hcoe σ).trans ?_
      have hind0 : (s.indicator fun _ ↦ (0 : A)) = 0 := by ext; simp
      rw [hind0, vectorFourier_zero]
    have hle0 : ‖(0 : SesqMap (repSpace σ) A)‖ ≤ 0 :=
      sesqMap_opNorm_le_bound le_rfl fun _ _ ↦ by simp
    rw [h0] at hσ
    linarith
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmem2 : MemLp (s.indicator fun _ ↦ (1 : ℂ)) 2 (TauCeti.haarProb G) :=
      (memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet
    let g2 : Lp ℂ 2 (TauCeti.haarProb G) := hmem2.toLp _
    have hsum := TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp
      (TauCeti.isIrrepSkeleton_model ℂ G) g2
    have htend : Tendsto (fun σ : UnitaryDual G ↦
        (repDimNat σ : ℝ) * ((TauCeti.IrrepClass.model σ).fourierOp g2).hilbertSchmidtNorm ^ 2)
        cofinite (𝓝 0) := hsum.tendsto_cofinite_zero
    have hev : ∀ᶠ σ : UnitaryDual G in cofinite,
        (repDimNat σ : ℝ) * ((TauCeti.IrrepClass.model σ).fourierOp g2).hilbertSchmidtNorm ^ 2 <
          (ε / ‖c‖) ^ 2 :=
      htend.eventually (gt_mem_nhds (by positivity))
    refine hev.subset fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq, vectorFourierInftyCLM_apply] at hσ
    have hcongr :
        vectorFourier (Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : G → A) σ =
          vectorFourier (s.indicator fun _ ↦ c) σ :=
      vectorFourier_congr_ae hcoe σ
    have hfourier_eq :
        (TauCeti.IrrepClass.model σ).fourierOp g2 =
          (TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ)) :=
      (TauCeti.IrrepClass.model σ).fourierOp_congr_ae hmem2.coeFn_toLp
    have hle1 : ε < ‖(TauCeti.IrrepClass.model σ).fourierOp g2‖ * ‖c‖ := by
      calc ε < ‖vectorFourier (Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : G → A) σ‖ := hσ
        _ = ‖vectorFourier (s.indicator fun _ ↦ c) σ‖ := by rw [hcongr]
        _ ≤ ‖(TauCeti.IrrepClass.model σ).fourierOp (s.indicator fun _ ↦ (1 : ℂ))‖ * ‖c‖ :=
            vectorFourier_indicator_const_le hs c σ
        _ = ‖(TauCeti.IrrepClass.model σ).fourierOp g2‖ * ‖c‖ := by rw [hfourier_eq]
    have hlt_norm : ε / ‖c‖ < ‖(TauCeti.IrrepClass.model σ).fourierOp g2‖ :=
      (div_lt_iff₀ hc_pos).mpr hle1
    have hhs_le : ‖(TauCeti.IrrepClass.model σ).fourierOp g2‖ ≤
        ((TauCeti.IrrepClass.model σ).fourierOp g2).hilbertSchmidtNorm := by
      refine ContinuousLinearMap.norm_le_hilbertSchmidtNorm _
        (TauCeti.IrrepClass.model σ).basis.toHilbertBasis ?_
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius]
      exact ENNReal.ofReal_ne_top
    have hsq_lt : (ε / ‖c‖) ^ 2 <
        ((TauCeti.IrrepClass.model σ).fourierOp g2).hilbertSchmidtNorm ^ 2 := by
      have hpos : 0 < ε / ‖c‖ := div_pos hε hc_pos
      exact sq_lt_sq' (by linarith) (hlt_norm.trans_le hhs_le)
    have hd_ge : (1 : ℝ) ≤ repDimNat σ := by exact_mod_cast repDimNat_pos σ
    have hmul_le : ((TauCeti.IrrepClass.model σ).fourierOp g2).hilbertSchmidtNorm ^ 2 ≤
        (repDimNat σ : ℝ) * ((TauCeti.IrrepClass.model σ).fourierOp g2).hilbertSchmidtNorm ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hd_ge
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using
      le_of_lt (hsq_lt.trans_le hmul_le)

/-- Vector Riemann–Lebesgue lemma: for every `f : Lp A 1 (TauCeti.haarProb G)`, the Fourier
transform `vectorFourierInftyCLM f` vanishes at infinity on `UnitaryDual G`, i.e., belongs to
`assiamouaZeroSubmodule G A`. -/
theorem vectorFourier_mem_assiamouaZeroSubmodule (f : Lp A 1 (TauCeti.haarProb G)) :
    vectorFourierInftyCLM f ∈ assiamouaZeroSubmodule G A := by
  by_cases hA : CompleteSpace A
  · induction f using Lp.induction ENNReal.one_ne_top with
    | indicatorConst c hs hμs =>
        exact vectorFourier_indicator_mem_assiamouaZero c hs hμs
    | add _ _ _ hPf hPg =>
        rw [map_add]
        exact (assiamouaZeroSubmodule G A).add_mem hPf hPg
    | isClosed =>
        exact (isClosed_assiamouaZeroSubmodule G A).preimage vectorFourierInftyCLM.continuous
  · have h0 : vectorFourierInftyCLM f = 0 := by
      refine DFunLike.ext _ _ fun σ ↦ ?_
      refine sesqMap_ext_basis fun j i ↦ ?_
      rw [vectorFourierInftyCLM_apply, vectorFourier_basis, AssiamouaSpace.zero_apply,
        zero_apply, zero_apply, integral_of_not_completeSpace hA]
    rw [h0]
    exact (assiamouaZeroSubmodule G A).zero_mem

/-- The continuous `ℂ`-linear Fourier transform `L¹(G, A) →L[ℂ] AssiamouaZeroSpace G A`. -/
noncomputable def vectorFourierZeroCLM :
    Lp A 1 (TauCeti.haarProb G) →L[ℂ] AssiamouaZeroSpace G A :=
  (vectorFourierInftyCLM (G := G) (A := A)).codRestrict (assiamouaZeroSubmodule G A)
    vectorFourier_mem_assiamouaZeroSubmodule

/-- Evaluation of `vectorFourierZeroCLM` inside `AssiamouaSpace G A ∞`. -/
lemma vectorFourierZeroCLM_apply (f : Lp A 1 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    (vectorFourierZeroCLM f : AssiamouaSpace G A ∞) σ = vectorFourier (f : G → A) σ := by
  rw [vectorFourierZeroCLM]; rfl

/-- Injectivity of `vectorFourierZeroCLM : L¹(G, A) →L[ℂ] AssiamouaZeroSpace G A` for any
complex Banach space `A`. -/
theorem vectorFourierZeroCLM_injective [CompleteSpace A] :
    Function.Injective (vectorFourierZeroCLM (G := G) (A := A)) := fun _ _ h ↦
  vectorFourierInftyCLM_injective (congrArg Subtype.val h)

/-- Density of the $L^1$ Fourier image in $\mathscr{S}_0(\widehat{G}, A)$ for any complex Banach
space `A`. -/
theorem denseRange_vectorFourierZeroCLM [CompleteSpace A] :
    DenseRange (vectorFourierZeroCLM (G := G) (A := A)) := by
  classical
  rw [Metric.denseRange_iff]
  intro φ ε hε
  have hφ := (mem_assiamouaZeroSubmodule_iff _).mp φ.2 (ε / 2) (half_pos hε)
  let S : Finset (UnitaryDual G) := hφ.toFinset
  let g : C(G, A) := vectorFourierSynthesis S φ.1
  let f : Lp A 1 (TauCeti.haarProb G) := continuousMapToLpCLM (1 : ℝ≥0∞) g
  refine ⟨f, ?_⟩
  rw [dist_eq_norm]
  have hdiff : ‖(φ : AssiamouaSpace G A ∞) - vectorFourierInftyCLM f‖ ≤ ε / 2 := by
    rw [norm_assiamouaSpace_top]
    refine Real.iSup_le (fun σ ↦ ?_) (half_pos hε).le
    rw [AssiamouaSpace.sub_apply, vectorFourierInftyCLM_apply]
    have hfour : vectorFourier (f : G → A) σ = vectorFourier g σ :=
      vectorFourier_congr_ae (coeFn_continuousMapToLpCLM (1 : ℝ≥0∞) g) σ
    rw [hfour, vectorFourier_vectorFourierSynthesis (Classical.decEq _) S φ.1 σ]
    by_cases hσ : σ ∈ S
    · rw [ite_eq_left hσ, sub_self]
      exact sesqMap_opNorm_le_bound (half_pos hε).le fun _ _ ↦ by
        simp only [zero_apply, norm_zero]; positivity
    · rw [ite_eq_right hσ, sub_zero]
      have hnot : ¬ ε / 2 < ‖φ.1 σ‖ := by simpa [S] using hσ
      exact le_of_not_gt hnot
  have hnorm_eq : ‖φ - vectorFourierZeroCLM f‖ =
      ‖(φ : AssiamouaSpace G A ∞) - vectorFourierInftyCLM f‖ := rfl
  rw [hnorm_eq]
  exact hdiff.trans_lt (half_lt_self hε)

end VectorFourierL1

/-! ### Repaired Plancherel theorem for complex Hilbert spaces and Fourier inversion -/

section VectorPlancherelAndInversion

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma ofReal_norm_sq_lp_two [NormedAddCommGroup A]
    (f : Lp A 2 (TauCeti.haarProb G)) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x : G, ‖(f : G → A) x‖ₑ ^ 2 ∂TauCeti.haarProb G := by
  have heq : ‖f‖ = (eLpNorm (f : G → A) 2 (TauCeti.haarProb G)).toReal := Lp.norm_def f
  rw [heq, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.rpow_two]

section HilbertPlancherel

variable [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]

private lemma vectorFourier_inner_basis {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) (v : A) (σ : UnitaryDual G)
    (j i : Fin (repDimNat σ)) :
    ⟪v, vectorFourier f σ (repBasis σ j) (repBasis σ i)⟫_ℂ =
      ⟪(TauCeti.IrrepClass.model σ).basis (Fin.cast (repDimNat_def σ) i),
        (TauCeti.IrrepClass.model σ).fourierOp (fun x ↦ ⟪v, f x⟫_ℂ)
          ((TauCeti.IrrepClass.model σ).basis (Fin.cast (repDimNat_def σ) j))⟫_ℂ := by
  have hcomm := (innerSL ℂ v).integral_comp_comm
    (integrable_inner_adjoint_smul hf σ (repBasis σ j) (repBasis σ i))
  have hint_sc : Integrable (fun x ↦ ⟪v, f x⟫_ℂ) (TauCeti.haarProb G) :=
    (innerSL ℂ v).integrable_comp hf
  rw [vectorFourier_basis]
  change (innerSL ℂ v) (∫ x : G, ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ • f x
    ∂TauCeti.haarProb G) = _
  rw [← hcomm,
    (TauCeti.IrrepClass.model σ).inner_fourierOp_right hint_sc
      ((TauCeti.IrrepClass.model σ).basis (Fin.cast (repDimNat_def σ) i))
      ((TauCeti.IrrepClass.model σ).basis (Fin.cast (repDimNat_def σ) j))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [innerSL_apply_apply]
  rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, mul_comm]
  rfl

private lemma enorm_sq_lp_two_eq_tsum_assiamoua (f : Lp A 2 (TauCeti.haarProb G)) :
    ∫⁻ x : G, ‖(f : G → A) x‖ₑ ^ 2 ∂TauCeti.haarProb G =
      ∑' σ : UnitaryDual G, (repDimNat σ : ℝ≥0∞) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)‖ₑ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ A
  obtain ⟨u, hu_sep, hu_ae⟩ := (Lp.aestronglyMeasurable f).isSeparable_ae_range
  obtain ⟨d, hd_count, hd_sub⟩ := hu_sep
  let S₀ : Set w := ⋃ y ∈ d, Function.support fun k : w ↦ ⟪b k, y⟫_ℂ
  have hS₀_count : S₀.Countable := hd_count.biUnion fun y _ ↦ by
    have hsum : Summable fun k : w ↦ ‖⟪b k, y⟫_ℂ‖ ^ 2 := b.summable_norm_sq_inner y
    have hsupp : Function.support (fun k : w ↦ ⟪b k, y⟫_ℂ) =
        Function.support fun k : w ↦ ‖⟪b k, y⟫_ℂ‖ ^ 2 := by
      ext k; simp
    rw [hsupp]
    exact hsum.countable_support
  have hS₀_null : ∀ k ∉ S₀, ∀ v ∈ u, ⟪b k, v⟫_ℂ = 0 := by
    intro k hk v hv
    have hclosed : IsClosed {z : A | ⟪b k, z⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hd_zero : d ⊆ {z : A | ⟪b k, z⟫_ℂ = 0} := by
      intro y hy; by_contra hne
      exact hk (Set.mem_biUnion hy (by simpa [Function.mem_support] using hne))
    exact hclosed.closure_subset_iff.mpr hd_zero (hd_sub hv)
  have hnull_ae : ∀ k ∉ S₀, ∀ᵐ x ∂TauCeti.haarProb G, ⟪b k, (f : G → A) x⟫_ℂ = 0 :=
    fun k hk ↦ hu_ae.mono fun x hx ↦ hS₀_null k hk ((f : G → A) x) hx
  have hnull_vf : ∀ k ∉ S₀, ∀ (σ : UnitaryDual G) (j i : Fin (repDimNat σ)),
      ⟪b k, vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)⟫_ℂ = 0 := by
    intro k hk σ j i
    rw [vectorFourier_inner_basis ((Lp.memLp f).integrable one_le_two) (b k) σ j i,
      (TauCeti.IrrepClass.model σ).fourierOp_congr_ae (hnull_ae k hk),
      show (fun _ : G ↦ (0 : ℂ)) = 0 from rfl,
      TauCeti.IrrepModel.fourierOp_zero, zero_apply, inner_zero_right]
  have hf_enorm_ae :
      (fun x : G ↦ ‖(f : G → A) x‖ₑ ^ 2) =ᵐ[TauCeti.haarProb G]
        fun x : G ↦ ∑' k : S₀, ‖⟪b k.1, (f : G → A) x⟫_ℂ‖ₑ ^ 2 := by
    refine hu_ae.mono fun x hx ↦ ?_
    dsimp only
    rw [(b.tsum_enorm_sq_inner ((f : G → A) x)).symm]
    refine (tsum_subtype_eq_of_support_subset ?_).symm
    intro k hk; by_contra hkS₀
    rw [Function.mem_support, ne_eq, sq_eq_zero_iff, eNorm_eq_zero] at hk
    exact hk (hS₀_null k hkS₀ ((f : G → A) x) hx)
  have hmeas_k : ∀ k : S₀,
      AEMeasurable (fun x : G ↦ ‖⟪b k.1, (f : G → A) x⟫_ℂ‖ₑ ^ 2) (TauCeti.haarProb G) := fun k ↦
    ((innerSL ℂ (b k.1)).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)).eNorm.pow_const 2
  have _ : Countable S₀ := hS₀_count.to_subtype
  rw [lintegral_congr_ae hf_enorm_ae, lintegral_tsum hmeas_k]
  have hfiber : ∀ k : w,
      (∫⁻ x : G, ‖⟪b k, (f : G → A) x⟫_ℂ‖ₑ ^ 2 ∂TauCeti.haarProb G) =
        ∑' σ : UnitaryDual G, (repDimNat σ : ℝ≥0∞) *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖⟪b k, vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)⟫_ℂ‖ₑ ^ 2 := by
    intro k
    let fk : Lp ℂ 2 (TauCeti.haarProb G) := (innerSL ℂ (b k)).compLp f
    have hfk_ae : (fun x : G ↦ ⟪b k, (f : G → A) x⟫_ℂ) =ᵐ[TauCeti.haarProb G] (fk : G → ℂ) := by
      filter_upwards [(innerSL ℂ (b k)).coeFn_compLp f] with x hx
      exact hx.symm
    have hfk_int :
        (∫⁻ x : G, ‖⟪b k, (f : G → A) x⟫_ℂ‖ₑ ^ 2 ∂TauCeti.haarProb G) =
          ENNReal.ofReal (‖fk‖ ^ 2) := by
      rw [ofReal_norm_sq_lp_two fk]
      exact lintegral_congr_ae (hfk_ae.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) hx)
    rw [hfk_int, ← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp
      (TauCeti.isIrrepSkeleton_model ℂ G) fk]
    have hsum_fk := TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp
      (TauCeti.isIrrepSkeleton_model ℂ G) fk
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_fk]
    refine tsum_congr fun σ ↦ ?_
    let m := TauCeti.IrrepClass.model σ
    let e := m.basis
    have heq_hs : (m.fourierOp fk).hilbertSchmidtNorm ^ 2 =
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖⟪b k, vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)⟫_ℂ‖ ^ 2 := by
      rw [(m.fourierOp fk).sq_hilbertSchmidtNorm e.toHilbertBasis,
        ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
        TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _), Finset.sum_comm]
      change (∑ i : Fin m.dim, ∑ j : Fin m.dim,
          ‖⟪e i, m.fourierOp (fk : G → ℂ) (e j)⟫_ℂ‖ ^ 2) = _
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcon : m.fourierOp fk = m.fourierOp (fun x ↦ ⟪b k, (f : G → A) x⟫_ℂ) :=
        m.fourierOp_congr_ae hfk_ae.symm
      let i' : Fin (repDimNat σ) := Fin.cast (repDimNat_def σ).symm i
      let j' : Fin (repDimNat σ) := Fin.cast (repDimNat_def σ).symm j
      have hvi := vectorFourier_inner_basis ((Lp.memLp f).integrable one_le_two) (b k) σ j' i'
      simp only [i', j', Fin.cast_cast, Fin.cast_eq_self] at hvi
      rw [hcon, ← hvi]
      rfl
    rw [heq_hs, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [fun k : S₀ ↦ hfiber k.1]
  rw [tsum_comm]
  refine tsum_congr fun σ ↦ ?_
  rw [ENNReal.tsum_mul_left]
  refine congrArg ((repDimNat σ : ℝ≥0∞) * ·) ?_
  simp_rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpars := b.tsum_enorm_sq_inner (vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i))
  rw [← hpars]
  refine tsum_subtype_eq_of_support_subset
    (f := fun k : w ↦
      ‖⟪b k, vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)⟫_ℂ‖ₑ ^ 2)
    fun k hk ↦ ?_
  by_contra hkS₀
  rw [Function.mem_support, ne_eq, sq_eq_zero_iff, eNorm_eq_zero] at hk
  exact hk (hnull_vf k hkS₀ σ j i)

omit [CompleteSpace A] in
private lemma ofReal_assiamouaTwo_sum (f : G → A) :
    (∑' σ : UnitaryDual G, ENNReal.ofReal ((repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier f σ (repBasis σ j) (repBasis σ i)‖ ^ 2)) =
      ∑' σ : UnitaryDual G, (repDimNat σ : ℝ≥0∞) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖vectorFourier f σ (repBasis σ j) (repBasis σ i)‖ₑ ^ 2 := by
  refine tsum_congr fun σ ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Every `f : Lp A 2 (TauCeti.haarProb G)` into a complex Hilbert space `A` has Fourier transform
in `MemAssiamoua G A 2`. -/
theorem memAssiamoua_two_vectorFourier (f : Lp A 2 (TauCeti.haarProb G)) :
    MemAssiamoua G A 2 (vectorFourier (f : G → A)) := by
  rw [memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let g : UnitaryDual G → ℝ := fun σ ↦
    (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
      ‖vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)‖ ^ 2
  have hg_nonneg : ∀ σ, 0 ≤ g σ := fun σ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htsum_ne_top : (∑' σ : UnitaryDual G, ENNReal.ofReal (g σ)) ≠ ∞ := by
    rw [ofReal_assiamouaTwo_sum, ← enorm_sq_lp_two_eq_tsum_assiamoua f, ← ofReal_norm_sq_lp_two f]
    exact ENNReal.ofReal_ne_top
  let g₀ : UnitaryDual G → ℝ≥0 := fun σ ↦ (g σ).toNNReal
  have hg₀ : ∀ σ, (g₀ σ : ℝ) = g σ := fun σ ↦ Real.coe_toNNReal _ (hg_nonneg σ)
  change Summable fun σ ↦ g σ
  simp_rw [← hg₀]
  rw [NNReal.summable_coe, ← ENNReal.tsum_coe_ne_top_iff_summable]
  simpa [g₀, ENNReal.ofReal] using htsum_ne_top

/-- Repaired Plancherel norm-square identity for complex Hilbert spaces `A`:
`‖⟨vectorFourier f, ...⟩‖ ^ 2 = ‖f‖ ^ 2` in `AssiamouaSpace G A 2`. -/
theorem norm_sq_assiamoua_two_vectorFourier (f : Lp A 2 (TauCeti.haarProb G)) :
    ‖(⟨vectorFourier (f : G → A), memAssiamoua_two_vectorFourier f⟩ :
      AssiamouaSpace G A 2)‖ ^ 2 = ‖f‖ ^ 2 := by
  have hnorm_rpow :=
    norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top
      ⟨vectorFourier (f : G → A), memAssiamoua_two_vectorFourier f⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, AssiamouaSpace.coe_mk] at hnorm_rpow
  have heq_ofReal :
      ENNReal.ofReal (‖(⟨vectorFourier (f : G → A), memAssiamoua_two_vectorFourier f⟩ :
        AssiamouaSpace G A 2)‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [hnorm_rpow, ofReal_norm_sq_lp_two f, enorm_sq_lp_two_eq_tsum_assiamoua f]
    have hsum := (memAssiamoua_of_ne_top_iff (G := G) (A := A) ENNReal.ofNat_ne_top _).mp
      (memAssiamoua_two_vectorFourier f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, ofReal_assiamouaTwo_sum]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp heq_ofReal

private noncomputable def vectorPlancherelIsometry :
    Lp A 2 (TauCeti.haarProb G) →ₗᵢ[ℂ] AssiamouaSpace G A 2 where
  toFun f := ⟨vectorFourier (f : G → A), memAssiamoua_two_vectorFourier f⟩
  map_add' f₁ f₂ := by
    refine DFunLike.ext _ _ fun σ ↦ ?_
    rw [AssiamouaSpace.coe_mk, AssiamouaSpace.add_apply, AssiamouaSpace.coe_mk,
      AssiamouaSpace.coe_mk]
    exact (vectorFourier_congr_ae (Lp.coeFn_add f₁ f₂) σ).trans
      (vectorFourier_add ((Lp.memLp f₁).integrable one_le_two)
        ((Lp.memLp f₂).integrable one_le_two) σ)
  map_smul' c f := by
    refine DFunLike.ext _ _ fun σ ↦ ?_
    rw [RingHom.id_apply, AssiamouaSpace.coe_mk, AssiamouaSpace.smul_apply,
      AssiamouaSpace.coe_mk]
    exact (vectorFourier_congr_ae (Lp.coeFn_smul c f) σ).trans
      (vectorFourier_smul c (f : G → A) σ)
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact norm_sq_assiamoua_two_vectorFourier f

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace A] in
private lemma finset_sum_assiamoua_apply {ι : Type*} (T : Finset ι)
    (e : ι → AssiamouaSpace G A 2) (τ : UnitaryDual G) (ξ η : repSpace τ) :
    (∑ i ∈ T, e i) τ ξ η = ∑ i ∈ T, e i τ ξ η := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, AssiamouaSpace.add_apply, add_apply, add_apply, ih,
        Finset.sum_insert ha]

/-- Repaired Plancherel theorem for complex Hilbert spaces `A`: the vector Fourier transform
induces a surjective `ℂ`-linear isometric equivalence
`Lp A 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] AssiamouaSpace G A 2`. -/
noncomputable def vectorPlancherelEquiv :
    Lp A 2 (TauCeti.haarProb G) ≃ₗᵢ[ℂ] AssiamouaSpace G A 2 :=
  LinearIsometryEquiv.ofSurjective (vectorPlancherelIsometry (G := G) (A := A)) <| by
    classical
    let Φ := vectorPlancherelIsometry (G := G) (A := A)
    have hclosed : IsClosed (Set.range Φ) := Φ.isometry.isClosedEmbedding.isClosed_range
    have hdense : Dense (Set.range Φ) := by
      intro φ
      let w := assiamouaEquivLp (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top φ
      have hhasSum_w : HasSum (fun idx ↦ lp.single (2 : ℝ≥0∞) idx (w idx)) w :=
        lp.hasSum_single ENNReal.ofNat_ne_top w
      let elem : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) →
          AssiamouaSpace G A 2 :=
        fun idx ↦ (assiamouaEquivLp (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top).symm
          (lp.single (2 : ℝ≥0∞) idx (w idx))
      have hhasSum_φ : HasSum elem φ := by
        simpa [elem, w] using
          ((assiamouaEquivLp (G := G) (A := A) (p := 2)
            ENNReal.ofNat_ne_top).symm.toContinuousLinearEquiv).hasSum.mpr hhasSum_w
      refine mem_closure_of_tendsto hhasSum_φ (Eventually.of_forall fun F ↦ ?_)
      let ψF : AssiamouaSpace G A 2 := ∑ idx ∈ F, elem idx
      let S : Finset (UnitaryDual G) := F.image Sigma.fst
      let gF : C(G, A) := vectorFourierSynthesis S ψF.toFun
      let fF : Lp A 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) gF
      refine ⟨fF, DFunLike.ext _ _ fun τ ↦ ?_⟩
      change vectorFourier (fF : G → A) τ = ψF τ
      have hfour : vectorFourier (fF : G → A) τ = vectorFourier gF τ :=
        vectorFourier_congr_ae (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) gF) τ
      rw [hfour, vectorFourier_vectorFourierSynthesis (Classical.decEq _) S ψF.toFun τ]
      by_cases hτ : τ ∈ S
      · rw [ite_eq_left hτ]; rfl
      · rw [ite_eq_right hτ]
        refine sesqMap_ext_basis fun j i ↦ ?_
        rw [show ψF τ (repBasis τ j) (repBasis τ i) =
            ∑ idx ∈ F, elem idx τ (repBasis τ j) (repBasis τ i) from
          finset_sum_assiamoua_apply F elem τ _ _]
        refine (Finset.sum_eq_zero fun idx hidx ↦ ?_).symm
        have hne : idx.1 ≠ τ := fun heq ↦ hτ (heq ▸ Finset.mem_image_of_mem _ hidx)
        dsimp only [elem]
        rw [assiamouaEquivLp_symm_apply_basis, lp.single_apply, Pi.single_apply,
          ite_eq_right (fun h ↦ hne (congrArg Sigma.fst h).symm), smul_zero]
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

/-- Pointwise evaluation of `vectorPlancherelEquiv`. -/
@[simp, grind =]
lemma vectorPlancherelEquiv_apply (f : Lp A 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    vectorPlancherelEquiv f σ = vectorFourier (f : G → A) σ := by
  rw [vectorPlancherelEquiv, LinearIsometryEquiv.coe_ofSurjective]; rfl

private noncomputable def assiamouaBlock [DecidableEq (UnitaryDual G)]
    (φ : AssiamouaSpace G A 2) (σ : UnitaryDual G) : AssiamouaSpace G A 2 :=
  ⟨fun τ ↦ if τ = σ then φ τ else 0, by
    rw [memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]
    refine summable_of_ne_finset_zero (s := {σ}) fun τ hτ ↦ ?_
    have hne : τ ≠ σ := by simpa using hτ
    simp [hne]⟩

private lemma vectorPlancherelEquiv_toLp_singleton [DecidableEq (UnitaryDual G)]
    (f : Lp A 2 (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    vectorPlancherelEquiv
        (continuousMapToLpCLM (2 : ℝ≥0∞)
          (vectorFourierSynthesis {σ} (vectorFourier (f : G → A)))) =
      assiamouaBlock (vectorPlancherelEquiv f) σ := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [vectorPlancherelEquiv_apply]
  have hfour : vectorFourier
      (continuousMapToLpCLM (2 : ℝ≥0∞)
        (vectorFourierSynthesis {σ} (vectorFourier (f : G → A))) : G → A) τ =
      vectorFourier (vectorFourierSynthesis {σ} (vectorFourier (f : G → A))) τ :=
    vectorFourier_congr_ae (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) _) τ
  rw [hfour, vectorFourier_vectorFourierSynthesis (Classical.decEq _) {σ}
    (vectorFourier (f : G → A)) τ]
  dsimp only [assiamouaBlock]
  rw [AssiamouaSpace.coe_mk]
  simp only [Finset.mem_singleton, vectorPlancherelEquiv_apply]

/-- Unconditional $L^2$ Fourier inversion for complex Hilbert spaces `A`: every
`f : Lp A 2 (TauCeti.haarProb G)` is the unconditional sum in `Lp A 2 (TauCeti.haarProb G)` of
its finite-dimensional Fourier blocks `vectorFourierSynthesis {σ} (vectorFourier f)`. -/
theorem hasSum_vectorFourier_l2 (f : Lp A 2 (TauCeti.haarProb G)) :
    HasSum (fun σ : UnitaryDual G ↦ continuousMapToLpCLM (2 : ℝ≥0∞)
      (vectorFourierSynthesis {σ} (vectorFourier (f : G → A)))) f := by
  classical
  let φ := vectorPlancherelEquiv f
  let w := assiamouaEquivLp (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top φ
  have hhasSum_w : HasSum (fun idx ↦ lp.single (2 : ℝ≥0∞) idx (w idx)) w :=
    lp.hasSum_single ENNReal.ofNat_ne_top w
  let elem : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) →
      AssiamouaSpace G A 2 :=
    fun idx ↦ (assiamouaEquivLp (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top).symm
      (lp.single (2 : ℝ≥0∞) idx (w idx))
  have hhasSum_φ : HasSum elem φ := by
    simpa [elem, w] using
      ((assiamouaEquivLp (G := G) (A := A) (p := 2)
        ENNReal.ofNat_ne_top).symm.toContinuousLinearEquiv).hasSum.mpr hhasSum_w
  have hblock : ∀ σ : UnitaryDual G,
      (∑ p : Fin (repDimNat σ) × Fin (repDimNat σ), elem ⟨σ, p⟩) = assiamouaBlock φ σ := by
    intro σ
    refine DFunLike.ext _ _ fun τ ↦ ?_
    refine sesqMap_ext_basis fun j i ↦ ?_
    rw [finset_sum_assiamoua_apply Finset.univ (fun p ↦ elem ⟨σ, p⟩) τ _ _]
    dsimp only [assiamouaBlock]
    rw [AssiamouaSpace.coe_mk]
    by_cases hτσ : τ = σ
    · subst hτσ
      rw [ite_eq_left rfl, Finset.sum_eq_single (j, i)]
      · dsimp only [elem]
        rw [assiamouaEquivLp_symm_apply_basis, lp.single_apply, Pi.single_apply,
          ite_eq_left rfl, assiamouaEquivLp_apply, smul_smul,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (repDimNat_pos τ)) _).ne',
          one_smul]
      · intro p _ hp
        dsimp only [elem]
        rw [assiamouaEquivLp_symm_apply_basis, lp.single_apply, Pi.single_apply,
          ite_eq_right (fun h ↦ hp (by simpa using h.symm)), smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ (j, i)) hnot
    · rw [ite_eq_right hτσ, zero_apply, zero_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      dsimp only [elem]
      rw [assiamouaEquivLp_symm_apply_basis, lp.single_apply, Pi.single_apply,
        ite_eq_right (fun h ↦ hτσ (Sigma.ext_iff.mp h).1), smul_zero]
  have hhasSum_block : HasSum (assiamouaBlock φ) φ := by
    rw [HasSum, Filter.tendsto_def] at hhasSum_φ ⊢
    intro U hU
    obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp (hhasSum_φ U hU)
    change (fun s ↦ ∑ b ∈ s, assiamouaBlock φ b) ⁻¹' U ∈ atTop
    rw [Filter.mem_atTop_sets]
    refine ⟨F₀.image Sigma.fst, fun S hS ↦ ?_⟩
    let F : Finset (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) :=
      S.sigma fun _ ↦ Finset.univ
    have hF₀F : F₀ ⊆ F := fun ⟨σ, p⟩ hp ↦
      Finset.mem_sigma.mpr ⟨hS (Finset.mem_image_of_mem _ hp), Finset.mem_univ p⟩
    have hsum_eq : (∑ σ ∈ S, assiamouaBlock φ σ) = ∑ idx ∈ F, elem idx := by
      simp_rw [← hblock]
      calc (∑ σ ∈ S, ∑ p : Fin (repDimNat σ) × Fin (repDimNat σ), elem ⟨σ, p⟩)
          = ∑ x ∈ F, elem ⟨x.1, x.2⟩ :=
            Finset.sum_sigma' S (fun _ ↦ Finset.univ) fun σ p ↦ elem ⟨σ, p⟩
        _ = ∑ idx ∈ F, elem idx := by simp only [Sigma.eta]
    change (∑ σ ∈ S, assiamouaBlock φ σ) ∈ U
    rw [hsum_eq]
    exact hF₀ F hF₀F
  have hhasSum_L2 :=
    ((vectorPlancherelEquiv (G := G) (A := A)).symm.toContinuousLinearEquiv.hasSum).mpr
      hhasSum_block
  simpa only [φ, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← vectorPlancherelEquiv_toLp_singleton f, LinearIsometryEquiv.symm_apply_apply] using
    hhasSum_L2

end HilbertPlancherel

section ContinuousInversion

variable [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]

private noncomputable def vectorFourierEvalCLM (τ : UnitaryDual G) :
    C(G, A) →L[ℂ] SesqMap (repSpace τ) A :=
  LinearMap.mkContinuous
    { toFun := fun h : C(G, A) ↦ vectorFourier (h : G → A) τ
      map_add' := fun (h₁ h₂ : C(G, A)) ↦
        vectorFourier_add (integrable_continuousMap_vec (G := G) (A := A) h₁)
          (integrable_continuousMap_vec (G := G) (A := A) h₂) τ
      map_smul' := fun c (h : C(G, A)) ↦ vectorFourier_smul c (h : G → A) τ }
    1
    fun h ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_vectorFourier_le (integrable_continuousMap_vec h) τ).trans ?_
      have hle : ∫ x : G, ‖h x‖ ∂TauCeti.haarProb G ≤ ∫ _ : G, ‖h‖ ∂TauCeti.haarProb G :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const ‖h‖) (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm h x)
      refine hle.trans_eq ?_
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

omit [CompleteSpace A] in
private lemma vectorFourierEvalCLM_apply (τ : UnitaryDual G) (h : C(G, A)) :
    vectorFourierEvalCLM τ h = vectorFourier (h : G → A) τ := rfl

/-- Uniform Fourier inversion in `C(G, A)` for any complex Banach space `A`, assuming the norms
of the individual representation blocks `vectorFourierSynthesis {σ} (vectorFourier f)` are
summable. -/
theorem hasSum_vectorFourier_continuous_of_summable_norm (f : C(G, A))
    (hf : Summable fun σ : UnitaryDual G ↦
      ‖vectorFourierSynthesis {σ} (vectorFourier (f : G → A))‖) :
    HasSum (fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (vectorFourier (f : G → A))) f := by
  classical
  have hsum : Summable fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (vectorFourier (f : G → A)) := hf.of_norm
  let g : C(G, A) := ∑' σ : UnitaryDual G, vectorFourierSynthesis {σ} (vectorFourier (f : G → A))
  have hg_hasSum : HasSum (fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (vectorFourier (f : G → A))) g := hsum.hasSum
  have hg_four : ∀ τ : UnitaryDual G,
      vectorFourier (g : G → A) τ = vectorFourier (f : G → A) τ := by
    intro τ
    have h1 := (vectorFourierEvalCLM (G := G) (A := A) τ).hasSum hg_hasSum
    have h1' : HasSum (fun σ : UnitaryDual G ↦
        if σ = τ then vectorFourier (f : G → A) τ else 0) (vectorFourier (g : G → A) τ) := by
      refine h1.congr_fun fun σ ↦ ?_
      rw [vectorFourierEvalCLM_apply, vectorFourier_vectorFourierSynthesis (Classical.decEq _)]
      by_cases hστ : σ = τ
      · subst hστ; simp
      · have hnot : τ ∉ ({σ} : Finset (UnitaryDual G)) := by simpa using Ne.symm hστ
        simp [hστ, hnot]
    have h2 : HasSum (fun σ : UnitaryDual G ↦
        if σ = τ then vectorFourier (f : G → A) τ else 0) (vectorFourier (f : G → A) τ) :=
      hasSum_ite_eq τ (vectorFourier (f : G → A) τ)
    exact h1'.unique h2
  have hae0 : ((g - f : C(G, A)) : G → A) =ᵐ[TauCeti.haarProb G] 0 := by
    refine ae_eq_zero_of_vectorFourier_eq_zero (integrable_continuousMap_vec (g - f)) fun τ ↦ ?_
    have hg_int := integrable_continuousMap_vec (G := G) (A := A) g
    have hf_int := integrable_continuousMap_vec (G := G) (A := A) f
    change vectorFourier ((g : G → A) - (f : G → A)) τ = 0
    rw [vectorFourier_sub hg_int hf_int τ, hg_four τ, sub_self]
  have hgf : g = f :=
    sub_eq_zero.mp (ContinuousMap.ext (congrFun
      (((g - f).continuous.ae_eq_iff_eq (μ := TauCeti.haarProb G)
        (0 : C(G, A)).continuous).mp hae0)))
  exact hgf ▸ hg_hasSum

/-- Uniform Fourier inversion in `C(G, A)` for any complex Banach space `A`, assuming
`∑' σ, d_σ * ∑ i, ∑ j, ‖vectorFourier f σ (repBasis σ i) (repBasis σ j)‖ < ∞`. -/
theorem hasSum_vectorFourier_continuous (f : C(G, A))
    (hf : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier (f : G → A) σ (repBasis σ i) (repBasis σ j)‖) :
    HasSum (fun σ : UnitaryDual G ↦
      vectorFourierSynthesis {σ} (vectorFourier (f : G → A))) f :=
  hasSum_vectorFourier_continuous_of_summable_norm f
    (hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun σ ↦
      norm_vectorFourierSynthesis_singleton_le σ (vectorFourier (f : G → A)))

/-- Pointwise Fourier inversion for `f : C(G, A)` into any complex Banach space `A` under
Fourier series summability. -/
theorem hasSum_vectorFourier_continuous_apply (f : C(G, A))
    (hf : Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier (f : G → A) σ (repBasis σ i) (repBasis σ j)‖) (x : G) :
    HasSum (fun σ : UnitaryDual G ↦ (repDimNat σ : ℂ) •
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ •
          vectorFourier (f : G → A) σ (repBasis σ i) (repBasis σ j)) (f x) := by
  have h := (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_vectorFourier_continuous f hf)
  simpa [ContinuousMap.evalCLM_apply, vectorFourierSynthesis_apply] using h

end ContinuousInversion

end VectorPlancherelAndInversion

/-! ### Source discrepancy counterexamples -/

section SourceErrata

/-- General finite-group witness showing that the Plancherel norm equality on
`L²(G, A) → AssiamouaSpace G A 2` fails on any finite discrete group `G` of cardinality `2` when
`A = PiLp 1 (fun _ : Fin 2 ↦ ℂ)` is the non-Hilbert complex Banach space $\ell^1_2$. -/
theorem erratum_plancherel_non_hilbert_of_card_two {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (hcard : Nat.card G = 2) :
    ∃ f : Lp (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2 (TauCeti.haarProb G),
      ∃ hmem : MemAssiamoua G (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2 (vectorFourier (f : G → _)),
        ‖(⟨vectorFourier (f : G → _), hmem⟩ :
            AssiamouaSpace G (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2)‖ ≠ ‖f‖ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let A := PiLp 1 (fun _ : Fin 2 ↦ ℂ)
  let e0 : A := WithLp.toLp 1 ![1, 0]
  let e1 : A := WithLp.toLp 1 ![0, 1]
  have hex_ne : ∃ g₁ : G, g₁ ≠ 1 := by
    have h1 : 1 < Fintype.card G := by rw [← Nat.card_eq_fintype_card, hcard]; omega
    exact Fintype.exists_ne_of_one_lt_card h1 1
  obtain ⟨g₁, hg₁_ne⟩ := hex_ne
  have huniv : (Finset.univ : Finset G) = {1, g₁} :=
    (Finset.eq_univ_of_card ({1, g₁} : Finset G)
      (by rw [Finset.card_pair hg₁_ne.symm, ← Nat.card_eq_fintype_card, hcard])).symm
  let fFun : G → A := fun x ↦ if x = 1 then e0 else e1
  let fC : C(G, A) := ⟨fFun, continuous_of_discreteTopology⟩
  let f : Lp A 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) fC
  have _ : Finite (UnitaryDual G) := TauCeti.finite_irrepClass ℂ G
  have hmem : MemAssiamoua G A 2 (vectorFourier (f : G → A)) := by
    rw [memAssiamoua_of_ne_top_iff ENNReal.ofNat_ne_top]; exact Summable.of_finite
  refine ⟨f, hmem, fun hnorm ↦ ?_⟩
  have hf_coe : (f : G → A) = fFun :=
    TauCeti.eq_of_ae_eq_haarProb G (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) fC)
  have hf_norm_sq : ‖f‖ ^ 2 = 1 := by
    have henr : ENNReal.ofReal (‖f‖ ^ 2) = ENNReal.ofReal 1 := by
      rw [ofReal_norm_sq_lp_two f]
      have h1 : (fun x : G ↦ ‖(f : G → A) x‖ₑ ^ 2) = fun _ : G ↦ (1 : ℝ≥0∞) := by
        ext x; rw [hf_coe]
        have hn : ‖fFun x‖ = 1 := by
          dsimp only [fFun]; split_ifs
          · rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [e0]
          · rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [e1]
        rw [← ofReal_norm, hn, ENNReal.ofReal_one, one_pow]
      rw [h1, lintegral_const, measure_univ, mul_one, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) zero_le_one).mp henr
  let π0 : A →L[ℂ] ℂ := PiLp.proj 1 (fun _ : Fin 2 ↦ ℂ) 0
  let π1 : A →L[ℂ] ℂ := PiLp.proj 1 (fun _ : Fin 2 ↦ ℂ) 1
  have hπ00 : π0 e0 = 1 := rfl
  have hπ01 : π0 e1 = 0 := rfl
  have hπ10 : π1 e0 = 0 := rfl
  have hπ11 : π1 e1 = 1 := rfl
  let f0C : C(G, ℂ) := ⟨fun x ↦ π0 (fFun x), continuous_of_discreteTopology⟩
  let f1C : C(G, ℂ) := ⟨fun x ↦ π1 (fFun x), continuous_of_discreteTopology⟩
  let f0 : Lp ℂ 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) f0C
  let f1 : Lp ℂ 2 (TauCeti.haarProb G) := continuousMapToLpCLM (2 : ℝ≥0∞) f1C
  have hf0_coe : (f0 : G → ℂ) = fun x ↦ π0 (fFun x) :=
    TauCeti.eq_of_ae_eq_haarProb G (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) f0C)
  have hf1_coe : (f1 : G → ℂ) = fun x ↦ π1 (fFun x) :=
    TauCeti.eq_of_ae_eq_haarProb G (coeFn_continuousMapToLpCLM (2 : ℝ≥0∞) f1C)
  have hf_proj_norm : ∀ (g : Lp ℂ 2 (TauCeti.haarProb G))
      (hg : (g : G → ℂ) 1 = 1 ∧ (g : G → ℂ) g₁ = 0 ∨
        (g : G → ℂ) 1 = 0 ∧ (g : G → ℂ) g₁ = 1), ‖g‖ ^ 2 = 1 / 2 := by
    intro g hg
    have hL2 : ENNReal.ofReal (‖g‖ ^ 2) = ENNReal.ofReal (1 / 2) := by
      rw [ofReal_norm_sq_lp_two g, lintegral_fintype]
      have hsum : (∑ x : G, ‖(g : G → ℂ) x‖ₑ ^ 2 * TauCeti.haarProb G {x}) = (2 : ℝ≥0∞)⁻¹ := by
        rw [huniv, Finset.sum_pair hg₁_ne.symm, TauCeti.haarProb_singleton,
          TauCeti.haarProb_singleton, hcard]
        rcases hg with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> simp [h1, h0]
      rw [hsum, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp hL2
  have hf0_norm_sq : ‖f0‖ ^ 2 = 1 / 2 :=
    hf_proj_norm f0 (Or.inl ⟨by simp [hf0_coe, fFun, hπ00], by simp [hf0_coe, fFun, hg₁_ne, hπ01]⟩)
  have hf1_norm_sq : ‖f1‖ ^ 2 = 1 / 2 :=
    hf_proj_norm f1 (Or.inr ⟨by simp [hf1_coe, fFun, hπ10], by simp [hf1_coe, fFun, hg₁_ne, hπ11]⟩)
  let a : ∀ σ : UnitaryDual G, Fin (repDimNat σ) → Fin (repDimNat σ) → ℂ :=
    fun σ j i ↦ vectorFourier (f0 : G → ℂ) σ (repBasis σ j) (repBasis σ i)
  let b : ∀ σ : UnitaryDual G, Fin (repDimNat σ) → Fin (repDimNat σ) → ℂ :=
    fun σ j i ↦ vectorFourier (f1 : G → ℂ) σ (repBasis σ j) (repBasis σ i)
  have hp_comp : ∀ (π : A →L[ℂ] ℂ) (g : Lp ℂ 2 (TauCeti.haarProb G))
      (_ : (g : G → ℂ) = fun x ↦ π (fFun x)) (σ : UnitaryDual G) (j i : Fin (repDimNat σ)),
      π (vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)) =
        vectorFourier (g : G → ℂ) σ (repBasis σ j) (repBasis σ i) := by
    intro π g hgc σ j i
    rw [vectorFourier_basis, ← π.integral_comp_comm
      (integrable_inner_adjoint_smul ((Lp.memLp f).integrable one_le_two) σ (repBasis σ j)
        (repBasis σ i)), vectorFourier_basis]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [map_smul, hf_coe, hgc])
  have hnorm_split : ∀ (σ : UnitaryDual G) (j i : Fin (repDimNat σ)),
      ‖vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i)‖ = ‖a σ j i‖ + ‖b σ j i‖ := by
    intro σ j i
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    change ‖π0 (vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i))‖ +
        ‖π1 (vectorFourier (f : G → A) σ (repBasis σ j) (repBasis σ i))‖ = _
    rw [hp_comp π0 f0 hf0_coe σ j i, hp_comp π1 f1 hf1_coe σ j i]
  have _ : Fintype (UnitaryDual G) := Fintype.ofFinite _
  have hnorm_S2 : ‖(⟨vectorFourier (f : G → A), hmem⟩ : AssiamouaSpace G A 2)‖ ^ 2 =
      ∑ σ : UnitaryDual G, (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        (‖a σ j i‖ ^ 2 + ‖b σ j i‖ ^ 2 + 2 * (‖a σ j i‖ * ‖b σ j i‖)) := by
    have hr := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := A) (p := 2) ENNReal.ofNat_ne_top
      ⟨vectorFourier (f : G → A), hmem⟩
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, AssiamouaSpace.coe_mk] at hr
    rw [hr, tsum_fintype]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg ((repDimNat σ : ℝ) * ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hnorm_split σ j i]; ring
  have hsum_proj : ∀ g : Lp ℂ 2 (TauCeti.haarProb G), (∑ σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖vectorFourier (g : G → ℂ) σ (repBasis σ j) (repBasis σ i)‖ ^ 2) = ‖g‖ ^ 2 := by
    intro g
    have hr := norm_assiamouaSpace_rpow_of_ne_top (G := G) (A := ℂ) (p := 2) ENNReal.ofNat_ne_top
      ⟨vectorFourier (g : G → ℂ), memAssiamoua_two_vectorFourier g⟩
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, AssiamouaSpace.coe_mk] at hr
    rw [tsum_fintype] at hr
    rw [← hr, norm_sq_assiamoua_two_vectorFourier g]
  have hsum_a : (∑ σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ), ‖a σ j i‖ ^ 2) = 1 / 2 :=
    (hsum_proj f0).trans hf0_norm_sq
  have hsum_b : (∑ σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ), ‖b σ j i‖ ^ 2) = 1 / 2 :=
    (hsum_proj f1).trans hf1_norm_sq
  obtain ⟨σ₀, e, he⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq 1
    (ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))) continuous_const
    ContRepresentation.isUnitary_trivial
    (Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin)
  have hdim_σ₀ : repDimNat σ₀ = 1 := by
    have hfin := e.toLinearEquiv.finrank_eq
    simpa [finrank_euclideanSpace_fin, repDimNat_def] using hfin.symm
  have hrep_σ₀ : ∀ x : G, repHom σ₀ x = ContinuousLinearMap.id ℂ (repSpace σ₀) := by
    intro x; refine ContinuousLinearMap.ext fun v ↦ ?_
    let v' : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model σ₀).dim) := v
    have hx := DFunLike.congr_fun
      (congrArg (fun ρ : ContRepresentation ℂ G _ ↦ ρ x) he.symm) v'
    change (TauCeti.IrrepClass.model σ₀).rep x v' = v'
    rw [hx, ContinuousLinearEquiv.congr_apply]
    change e ((1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) (e.symm v')) = v'
    simp
  let idx0 : Fin (repDimNat σ₀) := ⟨0, repDimNat_pos σ₀⟩
  have hbasis_norm : ⟪repBasis σ₀ idx0, repBasis σ₀ idx0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (repBasis σ₀).orthonormal.1 idx0]; simp
  have htriv_four : ∀ g : G → ℂ,
      vectorFourier g σ₀ (repBasis σ₀ idx0) (repBasis σ₀ idx0) =
        (Nat.card G : ℂ)⁻¹ * (g 1 + g g₁) := by
    intro g
    rw [vectorFourier_basis, TauCeti.integral_haarProb_eq_inv_mul_sum]
    have hterm : ∀ x : G,
        ⟪repBasis σ₀ idx0, (repHom σ₀ x).adjoint (repBasis σ₀ idx0)⟫_ℂ • g x = g x := fun x ↦ by
      rw [(isUnitary_repHom σ₀).adjoint_eq_inv, hrep_σ₀ x⁻¹, ContinuousLinearMap.id_apply,
        hbasis_norm, one_smul]
    simp_rw [hterm, huniv, Finset.sum_pair hg₁_ne.symm]
  have ha0 : a σ₀ idx0 idx0 = 1 / 2 := by
    dsimp only [a]; rw [htriv_four, hcard, hf0_coe]; simp [fFun, hg₁_ne, hπ00, hπ01]
  have hb0 : b σ₀ idx0 idx0 = 1 / 2 := by
    dsimp only [b]; rw [htriv_four, hcard, hf1_coe]; simp [fFun, hg₁_ne, hπ10, hπ11]
  have hcross_ge : (1 / 2 : ℝ) ≤ ∑ σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ), 2 * (‖a σ j i‖ * ‖b σ j i‖) := by
    have hterm0 : 2 * (‖a σ₀ idx0 idx0‖ * ‖b σ₀ idx0 idx0‖) ≤
        ∑ j : Fin (repDimNat σ₀), 2 * (‖a σ₀ j idx0‖ * ‖b σ₀ j idx0‖) :=
      Finset.single_le_sum (f := fun j : Fin (repDimNat σ₀) ↦ 2 * (‖a σ₀ j idx0‖ * ‖b σ₀ j idx0‖))
        (fun _ _ ↦ by positivity) (Finset.mem_univ idx0)
    have hterm1 : (∑ j : Fin (repDimNat σ₀), 2 * (‖a σ₀ j idx0‖ * ‖b σ₀ j idx0‖)) ≤
        ∑ i : Fin (repDimNat σ₀), ∑ j : Fin (repDimNat σ₀), 2 * (‖a σ₀ j i‖ * ‖b σ₀ j i‖) :=
      Finset.single_le_sum
        (f := fun i : Fin (repDimNat σ₀) ↦ ∑ j : Fin (repDimNat σ₀), 2 * (‖a σ₀ j i‖ * ‖b σ₀ j i‖))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ idx0)
    have hval : 2 * (‖a σ₀ idx0 idx0‖ * ‖b σ₀ idx0 idx0‖) = 1 / 2 := by rw [ha0, hb0]; norm_num
    have hsingle : (1 / 2 : ℝ) ≤ (repDimNat σ₀ : ℝ) *
        ∑ i : Fin (repDimNat σ₀), ∑ j : Fin (repDimNat σ₀), 2 * (‖a σ₀ j i‖ * ‖b σ₀ j i‖) :=
      calc (1 / 2 : ℝ) = (repDimNat σ₀ : ℝ) * (2 * (‖a σ₀ idx0 idx0‖ * ‖b σ₀ idx0 idx0‖)) := by
            rw [hdim_σ₀, hval]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (hterm0.trans hterm1) (Nat.cast_nonneg _)
    exact hsingle.trans (Finset.single_le_sum
      (f := fun σ : UnitaryDual G ↦ (repDimNat σ : ℝ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ), 2 * (‖a σ j i‖ * ‖b σ j i‖))
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity)) (Finset.mem_univ σ₀))
  have htot : (3 / 2 : ℝ) ≤ ‖(⟨vectorFourier (f : G → A), hmem⟩ : AssiamouaSpace G A 2)‖ ^ 2 := by
    rw [hnorm_S2]
    have hsplit : ∀ σ : UnitaryDual G, (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ),
        ∑ j : Fin (repDimNat σ), (‖a σ j i‖ ^ 2 + ‖b σ j i‖ ^ 2 + 2 * (‖a σ j i‖ * ‖b σ j i‖)) =
          (repDimNat σ : ℝ) * (∑ i, ∑ j, ‖a σ j i‖ ^ 2) +
            (repDimNat σ : ℝ) * (∑ i, ∑ j, ‖b σ j i‖ ^ 2) +
            (repDimNat σ : ℝ) * (∑ i, ∑ j, 2 * (‖a σ j i‖ * ‖b σ j i‖)) := fun σ ↦ by
      simp only [Finset.sum_add_distrib, mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib]; rw [hsum_a, hsum_b]; linarith
  have hsq : ‖(⟨vectorFourier (f : G → A), hmem⟩ : AssiamouaSpace G A 2)‖ ^ 2 = 1 := by
    rw [hnorm, hf_norm_sq]
  linarith

/-- Concrete counterexample on $G = \mathbb{Z}/2\mathbb{Z}$ (`Multiplicative (ZMod 2)`) and
$A = \ell^1_2$ (`PiLp 1 (fun _ : Fin 2 ↦ ℂ)`) showing that `vectorFourier` does not preserve the
$L^2$-to-$\mathscr{S}_2$ norm on non-Hilbert complex Banach spaces. -/
theorem erratum_plancherel_non_hilbert_counterexample :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
    let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
    ∃ f : Lp (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2 (TauCeti.haarProb (Multiplicative (ZMod 2))),
      ∃ hmem : MemAssiamoua (Multiplicative (ZMod 2)) (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2
          (vectorFourier (f : Multiplicative (ZMod 2) → PiLp 1 (fun _ : Fin 2 ↦ ℂ))),
        ‖(⟨vectorFourier (f : Multiplicative (ZMod 2) → PiLp 1 (fun _ : Fin 2 ↦ ℂ)), hmem⟩ :
            AssiamouaSpace (Multiplicative (ZMod 2)) (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 2)‖ ≠ ‖f‖ := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : MeasurableSpace (Multiplicative (ZMod 2)) := borel _
  let _ : BorelSpace (Multiplicative (ZMod 2)) := ⟨rfl⟩
  exact erratum_plancherel_non_hilbert_of_card_two (G := Multiplicative (ZMod 2)) (by simp)

/-- General finite-group witness showing that evaluating $\widehat{f}(\sigma)$ at the transposed
basis arguments $(\xi_j^\sigma, \xi_i^\sigma)$ in the Fourier inversion formula fails on any
non-abelian finite discrete group `G`. -/
theorem erratum_transposed_fourier_inversion_of_nonabelian {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    {x₀ y₀ : G} (hcomm : x₀ * y₀ ≠ y₀ * x₀) :
    ∃ (f : C(G, ℂ)) (x : G),
      (∑' σ : UnitaryDual G,
        (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ •
            vectorFourier f σ (repBasis σ j) (repBasis σ i)) ≠ f x := by
  classical
  by_contra! h
  have _ : Finite (UnitaryDual G) := TauCeti.finite_irrepClass ℂ G
  have _ : Fintype (UnitaryDual G) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite G
  have hsymm_four : ∀ (f : C(G, ℂ)) (τ : UnitaryDual G) (i j : Fin (repDimNat τ)),
      vectorFourier f τ (repBasis τ j) (repBasis τ i) =
        vectorFourier f τ (repBasis τ i) (repBasis τ j) := by
    intro f τ i j
    let φT : AssiamouaAmbient G ℂ := fun σ ↦
      sesqMapOfMatrix σ fun a b ↦ vectorFourier f σ (repBasis σ b) (repBasis σ a)
    have hsyn_eq : vectorFourierSynthesis Finset.univ φT = f := by
      ext x
      have hts : (∑ σ : UnitaryDual G, (repDimNat σ : ℂ) • ∑ a : Fin (repDimNat σ),
          ∑ b : Fin (repDimNat σ), ⟪repBasis σ a, repHom σ x (repBasis σ b)⟫_ℂ •
            φT σ (repBasis σ a) (repBasis σ b)) =
          ∑' σ : UnitaryDual G, (repDimNat σ : ℂ) • ∑ a : Fin (repDimNat σ),
            ∑ b : Fin (repDimNat σ), ⟪repBasis σ a, repHom σ x (repBasis σ b)⟫_ℂ •
              φT σ (repBasis σ a) (repBasis σ b) := (tsum_fintype _).symm
      rw [vectorFourierSynthesis_apply, hts]
      have heq : (∑' σ : UnitaryDual G,
          (repDimNat σ : ℂ) • ∑ a : Fin (repDimNat σ), ∑ b : Fin (repDimNat σ),
            ⟪repBasis σ a, repHom σ x (repBasis σ b)⟫_ℂ • φT σ (repBasis σ a) (repBasis σ b)) =
          ∑' σ : UnitaryDual G,
          (repDimNat σ : ℂ) • ∑ a : Fin (repDimNat σ), ∑ b : Fin (repDimNat σ),
            ⟪repBasis σ a, repHom σ x (repBasis σ b)⟫_ℂ •
              vectorFourier f σ (repBasis σ b) (repBasis σ a) := by
        refine tsum_congr fun σ ↦ congrArg ((repDimNat σ : ℂ) • ·)
          (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
        dsimp only [φT]; rw [sesqMapOfMatrix_basis]
      rw [heq, h f x]
    have hfour := congrArg (fun g : C(G, ℂ) ↦ vectorFourier g τ) hsyn_eq
    rw [vectorFourier_vectorFourierSynthesis (Classical.decEq _) Finset.univ φT τ,
      ite_eq_left (Finset.mem_univ τ)] at hfour
    have hbasis := DFunLike.congr_fun (DFunLike.congr_fun hfour (repBasis τ i)) (repBasis τ j)
    dsimp only [φT] at hbasis
    rwa [sesqMapOfMatrix_basis] at hbasis
  let δ : G → C(G, ℂ) := fun g ↦
    ⟨fun z ↦ if z = g then 1 else 0, continuous_of_discreteTopology⟩
  have hδ_four : ∀ (g : G) (τ : UnitaryDual G) (a b : Fin (repDimNat τ)),
      vectorFourier (δ g) τ (repBasis τ a) (repBasis τ b) =
        (Nat.card G : ℂ)⁻¹ * ⟪repBasis τ b, repHom τ g⁻¹ (repBasis τ a)⟫_ℂ := by
    intro g τ a b
    rw [vectorFourier_basis, TauCeti.integral_haarProb_eq_inv_mul_sum]
    congr 1
    rw [Finset.sum_eq_single g]
    · simp only [δ, ContinuousMap.coe_mk, ↓reduceIte, smul_eq_mul, mul_one,
        (isUnitary_repHom τ).adjoint_eq_inv]
    · intro z _ hz; simp [δ, hz]
    · intro hnot; exact absurd (Finset.mem_univ g) hnot
  have hcard_ne : (Nat.card G : ℂ)⁻¹ ≠ 0 := by simp
  have hmat_symm : ∀ (g : G) (τ : UnitaryDual G) (i j : Fin (repDimNat τ)),
      ⟪repBasis τ i, repHom τ g (repBasis τ j)⟫_ℂ =
        ⟪repBasis τ j, repHom τ g (repBasis τ i)⟫_ℂ := by
    intro g τ i j
    have hs := hsymm_four (δ g⁻¹) τ j i
    rw [hδ_four g⁻¹ τ i j, hδ_four g⁻¹ τ j i, inv_inv] at hs
    exact (mul_left_cancel₀ hcard_ne hs).symm
  have hmul_symm : ∀ (τ : UnitaryDual G) (i j : Fin (repDimNat τ)),
      ⟪repBasis τ j, repHom τ (x₀ * y₀) (repBasis τ i)⟫_ℂ =
        ⟪repBasis τ j, repHom τ (y₀ * x₀) (repBasis τ i)⟫_ℂ := by
    have hmul_comp : ∀ (u v : G) (τ : UnitaryDual G) (a b : Fin (repDimNat τ)),
        ⟪repBasis τ a, repHom τ (u * v) (repBasis τ b)⟫_ℂ =
          ∑ k : Fin (repDimNat τ), ⟪repBasis τ k, repHom τ v (repBasis τ b)⟫_ℂ *
            ⟪repBasis τ a, repHom τ u (repBasis τ k)⟫_ℂ := by
      intro u v τ a b
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [← (repBasis τ).sum_repr' (repHom τ v (repBasis τ b)), map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, inner_smul_right, mul_comm]
    intro τ i j
    rw [hmul_comp x₀ y₀ τ j i, hmat_symm (y₀ * x₀) τ j i, hmul_comp y₀ x₀ τ i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hmat_symm y₀ τ k i, hmat_symm x₀ τ j k, mul_comm]
  have hfour_eq : ∀ τ : UnitaryDual G,
      vectorFourier ((δ (x₀ * y₀)⁻¹ : G → ℂ) - (δ (y₀ * x₀)⁻¹ : G → ℂ)) τ = 0 := fun τ ↦ by
    rw [vectorFourier_sub (integrable_continuousMap_vec (δ (x₀ * y₀)⁻¹))
      (integrable_continuousMap_vec (δ (y₀ * x₀)⁻¹)) τ]
    refine sub_eq_zero.mpr (sesqMap_ext_basis fun i j ↦ ?_)
    rw [hδ_four (x₀ * y₀)⁻¹ τ i j, hδ_four (y₀ * x₀)⁻¹ τ i j, inv_inv, inv_inv, hmul_symm τ i j]
  have hae0 : ((δ (x₀ * y₀)⁻¹ : G → ℂ) - (δ (y₀ * x₀)⁻¹ : G → ℂ)) =ᵐ[TauCeti.haarProb G] 0 :=
    ae_eq_zero_of_vectorFourier_eq_zero ((integrable_continuousMap_vec (δ (x₀ * y₀)⁻¹)).sub
      (integrable_continuousMap_vec (δ (y₀ * x₀)⁻¹))) hfour_eq
  have hev := congrFun (TauCeti.eq_of_ae_eq_haarProb G hae0) (x₀ * y₀)⁻¹
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, δ, ContinuousMap.coe_mk, ↓reduceIte] at hev
  have hinv_eq : (x₀ * y₀)⁻¹ = (y₀ * x₀)⁻¹ := by
    by_contra hne; rw [ite_eq_right hne] at hev; exact one_ne_zero hev
  exact hcomm (inv_injective hinv_eq)

/-- Concrete counterexample on $G = S_3$ (`Equiv.Perm (Fin 3)`) showing that evaluating
$\widehat{f}(\sigma)$ at the transposed basis arguments $(\xi_j^\sigma, \xi_i^\sigma)$ in the
Fourier inversion formula fails for some continuous function `f : C(Equiv.Perm (Fin 3), ℂ)`. -/
theorem erratum_transposed_fourier_inversion_counterexample :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel _
    let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    ∃ (f : C(Equiv.Perm (Fin 3), ℂ)) (x : Equiv.Perm (Fin 3)),
      (∑' σ : UnitaryDual (Equiv.Perm (Fin 3)),
        (repDimNat σ : ℂ) • ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ⟪repBasis σ i, repHom σ x (repBasis σ j)⟫_ℂ •
            vectorFourier f σ (repBasis σ j) (repBasis σ i)) ≠ f x := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel _
  let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  exact erratum_transposed_fourier_inversion_of_nonabelian
    (x₀ := Equiv.swap 0 1) (y₀ := Equiv.swap 1 2) (by decide)

end SourceErrata

end Papers.arxiv_2410_15211
