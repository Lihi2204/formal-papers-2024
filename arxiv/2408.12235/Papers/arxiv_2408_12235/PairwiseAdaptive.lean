module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, S. Nirmala Jenifer,
   Paulsamy Muruganandam, Dibakar Ghosh, Timoteo Carletti, "Synchronization in adaptive
   higher-order networks", arXiv:2408.12235 (v1), https://arxiv.org/abs/2408.12235v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12235.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Adaptive Pairwise and Static Higher-Order Networks

Formalization of Section 2 and Appendix B.1 of `arXiv:2408.12235v1`: synchronous manifold,
exact Fréchet linearization, master/slave invariant reduction, and Master Stability Equation.

## Main declarations

- `pairwiseAdaptiveNodeRHS`, `pairwiseAdaptiveWeightRHS`, `pairwiseAdaptiveRHS`,
  `IsPairwiseAdaptiveSol`, `syncWeight1`, `pairwiseAdaptive_sync_sol`.
- `pairwiseVariationalCLM`, `pairwiseAdaptiveRHS_hasFDerivAt`.
- `kroneckerCol`, `kroneckerRow`, `pairwiseNodeBlockS`, `pairwiseVariationalMatrix`,
  `pairwiseVariationalMatrix_mulVec_eq`.
- `exists_pairwiseKernelBasis`, `pairwiseS₁`, `pairwiseS₁Inv`, `pairwiseQ₁`, `pairwiseQ₁Inv`,
  `pairwiseMasterBlock`, `pairwiseSlaveLowerLeft`, `pairwiseQ₁Inv_mul_variational_mul_Q₁`,
  `pairwiseVariationalMatrix_charpoly`, `pairwiseVariationalMatrix_charpoly_of_regular`.
- `pairwiseMSENodeBlock`, `pairwiseMSEBlock`, `pairwiseOrthTransform`,
  `pairwiseMSE_of_orthogonal_diag`, `pairwiseMasterBlock_charpoly_eq_mse`,
  `pairwiseMSE_eigenvectorUnitary`, `exists_simultaneous_orthogonal_diag`,
  `exists_orthogonal_diag_with_const`, `tildeL₂_row_col_zero_of_const_col`, `pairwiseModeBlock`,
  `pairwiseModeProdEquiv`, `pairwiseMSEBlock_charpoly_parallel_transverse`,
  `pairwiseMSEBlock_eq_blockDiagonal_of_diagonal`, `pairwiseMSEBlock_charpoly_of_diagonal`,
  `pairwiseMasterBlock_charpoly_scalar_multiple`, `pairwiseMasterBlock_charpoly_commuting`,
  `allToAllAdj_laplacian_transverse_eigenvalue`.

## Source correspondence

- `CarlettiEtAl.tex`, Section 2 and Appendix B.1 (Eqs. (1)–(17), (B1)–(B27), lines 63–204,
  617–901).

## Formalization Notes

- App. B.1 (`CarlettiEtAl.tex`, lines 642, 676): `Dh(0)(ξ_j - ξ_i)` should be `Dh(0)(ξ_i - ξ_j)`;
  line 671: `D₁ g⁽²⁾ + D₂ g⁽²⁾` should be `D₂ g⁽²⁾ + D₃ g⁽²⁾`.
- Eq. (B16) (`CarlettiEtAl.tex`, line 766): omits transpose on `R⁽¹⁾` in `Q⁽¹⁾⁻¹`.
- Eq. (11) (`CarlettiEtAl.tex`, lines 155–165, 862–875): requires `(Uᵀ ⊗ I_d, Uᵀ)`.
- Eqs. (12), (15): `D g⁽¹⁾` should be `D₂ g⁽¹⁾` (line 189: `(N - 1)` for `μᵢ⁽¹⁾ = N`);
  Eqs. (B27), (16) write `D_s g⁽¹⁾`; Eqs. (14)–(16), (B27) omit `σ₂`.
- Eq. (16) (`CarlettiEtAl.tex`, line 196): arbitrary `U` of `L⁽¹⁾` need not diagonalize commuting
  `L⁽²⁾` under repeated eigenvalues (`exists_simultaneous_orthogonal_diag` fixes this).
-/

public section

namespace Papers.arxiv_2408_12235

noncomputable section

open scoped Matrix BigOperators Kronecker

section DynamicsAndSync

section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (σ₁ σ₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (f : E → E) (g₁ : E → E → E)
  (g₂ : E → E → E → E)

/-- Node state vector-field component of the adaptive pairwise and static triadic network ODE. -/
def pairwiseAdaptiveNodeRHS (x : V → E) (k₁ : V × V → ℝ) (i : V) : E :=
  f (x i) - σ₁ • ∑ j, (a₁ i j * k₁ (i, j)) • g₁ (x i) (x j) -
    σ₂ • ∑ j, ∑ p, a₂ i j p • g₂ (x i) (x j) (x p)

theorem pairwiseAdaptiveNodeRHS_def (x : V → E) (k₁ : V × V → ℝ) (i : V) :
    pairwiseAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ x k₁ i =
      f (x i) - σ₁ • ∑ j, (a₁ i j * k₁ (i, j)) • g₁ (x i) (x j) -
        σ₂ • ∑ j, ∑ p, a₂ i j p • g₂ (x i) (x j) (x p) := by
  unfold pairwiseAdaptiveNodeRHS; rfl

end

/-- Adaptive pairwise coupling-weight component of the network ODE. -/
def pairwiseAdaptiveWeightRHS {V E : Type*} [Sub E] (ε : ℝ) (a₁ : Matrix V V ℝ)
    (h : E → ℝ) (x : V → E) (k₁ : V × V → ℝ) (ij : V × V) : ℝ :=
  -ε * (k₁ ij + a₁ ij.1 ij.2 * h (x ij.1 - x ij.2))

theorem pairwiseAdaptiveWeightRHS_def {V E : Type*} [Sub E] (ε : ℝ) (a₁ : Matrix V V ℝ)
    (h : E → ℝ) (x : V → E) (k₁ : V × V → ℝ) (ij : V × V) :
    pairwiseAdaptiveWeightRHS ε a₁ h x k₁ ij =
      -ε * (k₁ ij + a₁ ij.1 ij.2 * h (x ij.1 - x ij.2)) := by
  unfold pairwiseAdaptiveWeightRHS; rfl

section
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (σ₁ σ₂ ε : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (f : E → E) (g₁ : E → E → E)
  (g₂ : E → E → E → E) (h : E → ℝ)

/-- Combined right-hand side of the adaptive pairwise and static triadic network ODE. -/
def pairwiseAdaptiveRHS (z : (V → E) × (V × V → ℝ)) : (V → E) × (V × V → ℝ) :=
  (pairwiseAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2, pairwiseAdaptiveWeightRHS ε a₁ h z.1 z.2)

@[simp] theorem pairwiseAdaptiveRHS_fst (z : (V → E) × (V × V → ℝ)) :
    (pairwiseAdaptiveRHS σ₁ σ₂ ε a₁ a₂ f g₁ g₂ h z).1 =
      pairwiseAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2 := by
  unfold pairwiseAdaptiveRHS; rfl

@[simp] theorem pairwiseAdaptiveRHS_snd (z : (V → E) × (V × V → ℝ)) :
    (pairwiseAdaptiveRHS σ₁ σ₂ ε a₁ a₂ f g₁ g₂ h z).2 =
      pairwiseAdaptiveWeightRHS ε a₁ h z.1 z.2 := by
  unfold pairwiseAdaptiveRHS; rfl

/-- Predicate expressing that `(x, k₁)` solves the adaptive pairwise and static triadic ODE. -/
def IsPairwiseAdaptiveSol (x : ℝ → V → E) (k₁ : ℝ → (V × V) → ℝ) : Prop :=
  ∀ t, (∀ i, HasDerivAt (fun τ ↦ x τ i)
      (pairwiseAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t) i) t) ∧
    (∀ ij, HasDerivAt (fun τ ↦ k₁ τ ij)
      (pairwiseAdaptiveWeightRHS ε a₁ h (x t) (k₁ t) ij) t)

theorem isPairwiseAdaptiveSol_def (x : ℝ → V → E) (k₁ : ℝ → (V × V) → ℝ) :
    IsPairwiseAdaptiveSol σ₁ σ₂ ε a₁ a₂ f g₁ g₂ h x k₁ =
      (∀ t, (∀ i, HasDerivAt (fun τ ↦ x τ i)
          (pairwiseAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t) i) t) ∧
        (∀ ij, HasDerivAt (fun τ ↦ k₁ τ ij)
          (pairwiseAdaptiveWeightRHS ε a₁ h (x t) (k₁ t) ij) t)) := by
  unfold IsPairwiseAdaptiveSol; rfl

end

/-- Synchronous equilibrium pairwise coupling weights `k⁽ˢ⁾_{ij} = -a₁_{ij} h(0)`. -/
def syncWeight1 {V : Type*} (a₁ : Matrix V V ℝ) (h₀ : ℝ) : V × V → ℝ := fun (i, j) ↦ -a₁ i j * h₀

@[simp] theorem syncWeight1_apply {V : Type*} (a₁ : Matrix V V ℝ) (h₀ : ℝ) (i j : V) :
    syncWeight1 a₁ h₀ (i, j) = -a₁ i j * h₀ := by
  unfold syncWeight1; rfl

/-- Existence of a global synchronous solution on binary regular pairwise and triadic networks. -/
theorem pairwiseAdaptive_sync_sol {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ₁ σ₂ r₁ r₂ ε : ℝ} {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    {f : E → E} {g₁ : E → E → E} {g₂ : E → E → E → E} {h : E → ℝ} {s : ℝ → E}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁)
    (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    (hs : ∀ t, HasDerivAt s (f (s t) + (σ₁ * r₁ * h 0) • g₁ (s t) (s t) -
      (2 * σ₂ * r₂) • g₂ (s t) (s t) (s t)) t) :
    IsPairwiseAdaptiveSol σ₁ σ₂ ε a₁ a₂ f g₁ g₂ h (fun t _ ↦ s t)
      (fun _ ↦ syncWeight1 a₁ (h 0)) := by
  intro t
  refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
  · rw [pairwiseAdaptiveNodeRHS_def]
    have hsum1 : ∑ j : V, (a₁ i j * syncWeight1 a₁ (h 0) (i, j)) • g₁ (s t) (s t) =
        -(r₁ * h 0) • g₁ (s t) (s t) := by
      rw [← Finset.sum_smul]; congr 1
      rw [show ∑ j : V, a₁ i j * syncWeight1 a₁ (h 0) (i, j) =
        (∑ j : V, a₁ i j * a₁ i j) * (-h 0) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by simp; ring]
      rw [Finset.sum_congr rfl fun j _ ↦ ha₁.sq_eq i j, hreg₁ i]; ring
    have hsum2 : ∑ j : V, ∑ p : V, a₂ i j p • g₂ (s t) (s t) (s t) =
        (2 * r₂) • g₂ (s t) (s t) (s t) := by simp_rw [← Finset.sum_smul, hreg₂ i]
    rw [hsum1, hsum2, neg_smul, smul_neg, sub_neg_eq_add, smul_smul, smul_smul,
      show σ₁ * (r₁ * h 0) = σ₁ * r₁ * h 0 by ring, show σ₂ * (2 * r₂) = 2 * σ₂ * r₂ by ring]
    exact hs t
  · dsimp only
    rw [pairwiseAdaptiveWeightRHS_def, sub_self, syncWeight1_apply,
      show -ε * (-a₁ i j * h 0 + a₁ i j * h 0) = 0 by ring]
    exact hasDerivAt_const t _

end DynamicsAndSync

section Linearization

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]

private def stateProj (i : V) : ((V → E) × (V × V → ℝ)) →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (V → E) (V × V → ℝ))

private def weightProj (ij : V × V) : ((V → E) × (V × V → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj ij).comp (ContinuousLinearMap.snd ℝ (V → E) (V × V → ℝ))

/-- Bundled continuous linear map representing the linearized variational system. -/
def pairwiseVariationalCLM (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ) (a₁ L₁ L₂ : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : E →L[ℝ] E) (Dh0 : E →L[ℝ] ℝ) (g₁ss : E) :
    ((V → E) × (V × V → ℝ)) →L[ℝ] ((V → E) × (V × V → ℝ)) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i ↦
      Df.comp (stateProj i) -
        σ₁ • ∑ j : V, (a₁ i j • weightProj (i, j)).smulRight g₁ss +
        (σ₁ * r₁ * h₀) • (D₁g₁.comp (stateProj i) + D₂g₁.comp (stateProj i)) -
        (σ₁ * h₀) • ∑ j : V, L₁ i j • D₂g₁.comp (stateProj j) -
        (2 * σ₂ * r₂) •
          (D₁g₂.comp (stateProj i) + D₂g₂.comp (stateProj i) + D₃g₂.comp (stateProj i)) +
        σ₂ • ∑ j : V, L₂ i j • (D₂g₂.comp (stateProj j) + D₃g₂.comp (stateProj j)))
    (ContinuousLinearMap.pi fun ij ↦
      (-ε) • (weightProj ij + a₁ ij.1 ij.2 • Dh0.comp (stateProj ij.1 - stateProj ij.2)))

@[simp] theorem pairwiseVariationalCLM_apply_fst (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ) (a₁ L₁ L₂ : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : E →L[ℝ] E) (Dh0 : E →L[ℝ] ℝ) (g₁ss : E)
    (ξ : V → E) (χ : V × V → ℝ) (i : V) :
    (pairwiseVariationalCLM σ₁ σ₂ r₁ r₂ ε h₀ a₁ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ Dh0
        g₁ss (ξ, χ)).1 i =
      Df (ξ i) - σ₁ • (∑ j, (a₁ i j * χ (i, j)) • g₁ss) +
        (σ₁ * r₁ * h₀) • (D₁g₁ (ξ i) + D₂g₁ (ξ i)) -
        (σ₁ * h₀) • (∑ j, L₁ i j • D₂g₁ (ξ j)) -
        (2 * σ₂ * r₂) • (D₁g₂ (ξ i) + D₂g₂ (ξ i) + D₃g₂ (ξ i)) +
        σ₂ • (∑ j, L₂ i j • (D₂g₂ (ξ j) + D₃g₂ (ξ j))) := by
  unfold pairwiseVariationalCLM; simp [stateProj, weightProj, smul_smul]

@[simp] theorem pairwiseVariationalCLM_apply_snd (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ) (a₁ L₁ L₂ : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : E →L[ℝ] E) (Dh0 : E →L[ℝ] ℝ) (g₁ss : E)
    (ξ : V → E) (χ : V × V → ℝ) (ij : V × V) :
    (pairwiseVariationalCLM σ₁ σ₂ r₁ r₂ ε h₀ a₁ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ Dh0
        g₁ss (ξ, χ)).2 ij =
      -ε * (χ ij + a₁ ij.1 ij.2 * Dh0 (ξ ij.1 - ξ ij.2)) := by
  unfold pairwiseVariationalCLM; simp [stateProj, weightProj]; ring

private lemma sum_adj_eq_reg_sub_lap [DecidableEq V] {a₁ : Matrix V V ℝ} {r₁ : ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (i : V) (v : V → E) :
    ∑ j : V, a₁ i j • v j = r₁ • v i - ∑ j : V, pairwiseLaplacian a₁ i j • v j := by
  have h1 : ∀ j : V, a₁ i j • v j =
      (if j = i then r₁ • v i else 0) - pairwiseLaplacian a₁ i j • v j := fun j ↦ by
    by_cases hij : j = i
    · subst hij; rw [pairwiseLaplacian_apply_diag, hreg₁ j, ha₁.diag_zero j]; simp
    · rw [pairwiseLaplacian_apply_ne a₁ (Ne.symm hij)]; simp [hij]
  simp [h1, Finset.sum_sub_distrib]

private lemma sum_triad_mid_eq_reg_sub_lap [DecidableEq V] {a₂ : V → V → V → ℝ} {r₂ : ℝ}
    (ha₂ : IsSymmetricBinaryTriad a₂) (hreg₂ : HasRegularTriadicDegree a₂ r₂) (i : V)
    (v : V → E) :
    ∑ j : V, ∑ p : V, a₂ i j p • v j =
      (2 * r₂) • v i - ∑ j : V, triadicLaplacian a₂ i j • v j := by
  have h1 : ∀ j : V, ∑ p : V, a₂ i j p • v j =
      (if j = i then (2 * r₂) • v i else 0) - triadicLaplacian a₂ i j • v j := fun j ↦ by
    rw [← Finset.sum_smul]
    by_cases hij : j = i
    · subst hij
      have h0 : ∑ p : V, a₂ j j p = 0 := Finset.sum_eq_zero fun p _ ↦ ha₂.zero_of_eq_left j p
      rw [h0, triadicLaplacian_apply_diag, hreg₂ j]; simp
    · rw [triadicLaplacian_apply_ne a₂ (Ne.symm hij)]; simp [hij]
  simp [h1, Finset.sum_sub_distrib]

private lemma sum_triad_right_eq_reg_sub_lap [DecidableEq V] {a₂ : V → V → V → ℝ} {r₂ : ℝ}
    (ha₂ : IsSymmetricBinaryTriad a₂) (hreg₂ : HasRegularTriadicDegree a₂ r₂) (i : V)
    (v : V → E) :
    ∑ j : V, ∑ p : V, a₂ i j p • v p =
      (2 * r₂) • v i - ∑ j : V, triadicLaplacian a₂ i j • v j := by
  rw [Finset.sum_comm]
  have hswap : ∀ p : V, ∑ j : V, a₂ i j p • v p = ∑ j : V, a₂ i p j • v p := fun p ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [ha₂.swap_right i j p]
  simp_rw [hswap]
  exact sum_triad_mid_eq_reg_sub_lap ha₂ hreg₂ i v

/-- Exact Fréchet derivative of `pairwiseAdaptiveRHS` at the synchronous state
`(fun _ ↦ s, syncWeight1 a₁ (h 0))`. -/
theorem pairwiseAdaptiveRHS_hasFDerivAt [DecidableEq V] {σ₁ σ₂ r₁ r₂ ε : ℝ} {a₁ : Matrix V V ℝ}
    {a₂ : V → V → V → ℝ} {f : E → E} {g₁ : E → E → E} {g₂ : E → E → E → E} {h : E → ℝ}
    {s : E} {Df : E →L[ℝ] E} {Dg₁_prod : (E × E) →L[ℝ] E}
    {Dg₂_prod : (E × E × E) →L[ℝ] E} {Dh0 : E →L[ℝ] ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂)
    (hf : HasFDerivAt f Df s) (hg₁ : HasFDerivAt (Function.uncurry g₁) Dg₁_prod (s, s))
    (hg₂ : HasFDerivAt (fun p : E × E × E ↦ g₂ p.1 p.2.1 p.2.2) Dg₂_prod (s, s, s))
    (hh : HasFDerivAt h Dh0 0) :
    HasFDerivAt (pairwiseAdaptiveRHS σ₁ σ₂ ε a₁ a₂ f g₁ g₂ h)
      (pairwiseVariationalCLM σ₁ σ₂ r₁ r₂ ε (h 0) a₁ (pairwiseLaplacian a₁)
        (triadicLaplacian a₂) Df (Dg₁_prod.comp (ContinuousLinearMap.inl ℝ E E))
        (Dg₁_prod.comp (ContinuousLinearMap.inr ℝ E E))
        (Dg₂_prod.comp (ContinuousLinearMap.inl ℝ E (E × E)))
        (Dg₂_prod.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp
          (ContinuousLinearMap.inl ℝ E E)))
        (Dg₂_prod.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp
          (ContinuousLinearMap.inr ℝ E E))) Dh0 (g₁ s s))
      (fun _ ↦ s, syncWeight1 a₁ (h 0)) := by
  let Z := (V → E) × (V × V → ℝ)
  let z₀ : Z := (fun _ ↦ s, syncWeight1 a₁ (h 0))
  let D₁g₁ := Dg₁_prod.comp (ContinuousLinearMap.inl ℝ E E)
  let D₂g₁ := Dg₁_prod.comp (ContinuousLinearMap.inr ℝ E E)
  let D₁g₂ := Dg₂_prod.comp (ContinuousLinearMap.inl ℝ E (E × E))
  let D₂g₂ := Dg₂_prod.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp
    (ContinuousLinearMap.inl ℝ E E))
  let D₃g₂ := Dg₂_prod.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp
    (ContinuousLinearMap.inr ℝ E E))
  refine HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i ↦ ?_) (hasFDerivAt_pi.mpr fun ⟨i, j⟩ ↦ ?_)
  · have hdf := hf.comp z₀ (ContinuousLinearMap.hasFDerivAt (stateProj i : Z →L[ℝ] E))
    have hdg₁ : ∀ j : V, HasFDerivAt (fun z : Z ↦ (a₁ i j * z.2 (i, j)) • g₁ (z.1 i) (z.1 j))
        ((a₁ i j * syncWeight1 a₁ (h 0) (i, j)) •
            (Dg₁_prod.comp ((stateProj i).prod (stateProj j))) +
          (a₁ i j • weightProj (i, j)).smulRight (g₁ s s)) z₀ := fun j ↦
      ((ContinuousLinearMap.hasFDerivAt (a₁ i j • weightProj (i, j) : Z →L[ℝ] ℝ))).smul
        (hg₁.comp z₀ (ContinuousLinearMap.hasFDerivAt ((stateProj i).prod (stateProj j) :
          Z →L[ℝ] E × E)))
    have hdg₂ : ∀ j p : V, HasFDerivAt (fun z : Z ↦ a₂ i j p • g₂ (z.1 i) (z.1 j) (z.1 p))
        (a₂ i j p • (Dg₂_prod.comp ((stateProj i).prod ((stateProj j).prod (stateProj p)))))
        z₀ := fun j p ↦
      (hg₂.comp z₀ (ContinuousLinearMap.hasFDerivAt ((stateProj i).prod
        ((stateProj j).prod (stateProj p)) : Z →L[ℝ] E × E × E))).const_smul (a₂ i j p)
    have htot :=
      (hdf.sub ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hdg₁ j).const_smul σ₁)).sub
        ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hdg₂ j p).const_smul σ₂)
    have hfn : (fun z : Z ↦ pairwiseAdaptiveNodeRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2 i) =
        fun z : Z ↦ f (z.1 i) - σ₁ • ∑ j, (a₁ i j * z.2 (i, j)) • g₁ (z.1 i) (z.1 j) -
          σ₂ • ∑ j, ∑ p, a₂ i j p • g₂ (z.1 i) (z.1 j) (z.1 p) := by
      funext z; rw [pairwiseAdaptiveNodeRHS_def]
    rw [hfn]
    refine htot.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ξ, χ⟩ ↦ ?_
    have hsp : ∀ k : V, stateProj k (ξ, χ) = ξ k := fun k ↦ by simp [stateProj]
    have hwp : ∀ kl : V × V, weightProj kl (ξ, χ) = χ kl := fun kl ↦ by simp [weightProj]
    simp only [FunLike.coe_sub, FunLike.coe_smul, add_apply,
      ContinuousLinearMap.coe_comp, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.prod_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply,
      smul_eq_mul, hsp, hwp]
    have hDg₁ : ∀ u v : E, Dg₁_prod (u, v) = D₁g₁ u + D₂g₁ v := fun u v ↦ by
      rw [show (u, v) = (u, 0) + (0, v) by simp, map_add]; rfl
    have hDg₂ : ∀ u v w : E, Dg₂_prod (u, v, w) = D₁g₂ u + D₂g₂ v + D₃g₂ w := fun u v w ↦ by
      have hvec : (u, v, w) =
          ContinuousLinearMap.inl ℝ E (E × E) u +
            (ContinuousLinearMap.inr ℝ E (E × E) (ContinuousLinearMap.inl ℝ E E v) +
              ContinuousLinearMap.inr ℝ E (E × E) (ContinuousLinearMap.inr ℝ E E w)) := by
        ext <;> simp
      rw [hvec, map_add, map_add, add_assoc]; rfl
    have hterm1 : σ₁ • ∑ j : V, ((a₁ i j * syncWeight1 a₁ (h 0) (i, j)) •
          Dg₁_prod (ξ i, ξ j) + (a₁ i j * χ (i, j)) • g₁ s s) =
        σ₁ • ∑ j : V, (a₁ i j * χ (i, j)) • g₁ s s -
          (σ₁ * r₁ * h 0) • (D₁g₁ (ξ i) + D₂g₁ (ξ i)) +
          (σ₁ * h 0) • ∑ j : V, pairwiseLaplacian a₁ i j • D₂g₁ (ξ j) := by
      simp_rw [hDg₁, syncWeight1_apply, smul_add, Finset.sum_add_distrib, smul_add]
      have hs1 : ∑ j : V, (a₁ i j * (-a₁ i j * h 0)) • D₁g₁ (ξ i) =
          -(r₁ * h 0) • D₁g₁ (ξ i) := by
        rw [← Finset.sum_smul]; congr 1
        rw [show ∑ j : V, a₁ i j * (-a₁ i j * h 0) = (∑ j : V, a₁ i j * a₁ i j) * (-h 0) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
          Finset.sum_congr rfl fun j _ ↦ ha₁.sq_eq i j, hreg₁ i]; ring
      have hs2 : ∑ j : V, (a₁ i j * (-a₁ i j * h 0)) • D₂g₁ (ξ j) =
          (-h 0) • ∑ j : V, a₁ i j • D₂g₁ (ξ j) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, show a₁ i j * (-a₁ i j * h 0) = -(a₁ i j * a₁ i j) * h 0 by ring,
          ha₁.sq_eq i j, show -a₁ i j * h 0 = -h 0 * a₁ i j by ring]
      rw [hs1, hs2, sum_adj_eq_reg_sub_lap ha₁ hreg₁ i (fun j ↦ D₂g₁ (ξ j))]
      simp only [smul_sub, neg_smul, smul_neg, smul_smul]
      rw [show σ₁ * (r₁ * h 0) = σ₁ * r₁ * h 0 by ring,
        show σ₁ * (-h 0 * r₁) = -(σ₁ * r₁ * h 0) by ring, neg_smul]
      abel
    have hterm2 : σ₂ • ∑ j : V, ∑ p : V, a₂ i j p • Dg₂_prod (ξ i, ξ j, ξ p) =
        (2 * σ₂ * r₂) • (D₁g₂ (ξ i) + D₂g₂ (ξ i) + D₃g₂ (ξ i)) -
          σ₂ • ∑ j : V, triadicLaplacian a₂ i j • (D₂g₂ (ξ j) + D₃g₂ (ξ j)) := by
      simp_rw [hDg₂, smul_add, Finset.sum_add_distrib]
      have h1 : ∑ j : V, ∑ p : V, a₂ i j p • D₁g₂ (ξ i) = (2 * r₂) • D₁g₂ (ξ i) := by
        simp_rw [← Finset.sum_smul, hreg₂ i]
      rw [h1, sum_triad_mid_eq_reg_sub_lap ha₂ hreg₂ i (fun j ↦ D₂g₂ (ξ j)),
        sum_triad_right_eq_reg_sub_lap ha₂ hreg₂ i (fun p ↦ D₃g₂ (ξ p))]
      simp only [smul_add, smul_sub, smul_smul, show σ₂ * (2 * r₂) = 2 * σ₂ * r₂ by ring]; abel
    rw [hterm1, hterm2]
    abel
  · have hfn : (fun z : Z ↦ pairwiseAdaptiveWeightRHS ε a₁ h z.1 z.2 (i, j)) =
        fun z : Z ↦ -ε * (z.2 (i, j) + a₁ i j * h (z.1 i - z.1 j)) := by
      funext z; rw [pairwiseAdaptiveWeightRHS_def]
    have hh0 : HasFDerivAt h Dh0 ((stateProj i - stateProj j : Z →L[ℝ] E) z₀) := by
      have h0 : (stateProj i - stateProj j : Z →L[ℝ] E) z₀ = 0 := by
        change stateProj i (fun _ ↦ s, syncWeight1 a₁ (h 0)) -
          stateProj j (fun _ ↦ s, syncWeight1 a₁ (h 0)) = 0
        simp [stateProj]
      rwa [h0]
    have hdiff := hh0.comp z₀
      (ContinuousLinearMap.hasFDerivAt (stateProj i - stateProj j : Z →L[ℝ] E))
    rw [hfn]
    refine (((ContinuousLinearMap.hasFDerivAt (weightProj (i, j) : Z →L[ℝ] ℝ)).add
      (hdiff.const_smul (a₁ i j))).const_smul (-ε)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ξ, χ⟩ ↦ ?_
    simp [stateProj, weightProj]

end Linearization

section VariationalMatrix

/-- Column-vector Kronecker product `(B ⊗ v)` with `(B ⊗ v) (i, α) j = B i j * v α`. -/
def kroneckerCol {m n p : Type*} (B : Matrix m n ℝ) (v : p → ℝ) : Matrix (m × p) n ℝ :=
  Matrix.of fun iα j ↦ B iα.1 j * v iα.2

@[simp] theorem kroneckerCol_apply {m n p : Type*} (B : Matrix m n ℝ) (v : p → ℝ)
    (i : m) (α : p) (j : n) : kroneckerCol B v (i, α) j = B i j * v α := by
  unfold kroneckerCol; rfl

theorem kroneckerCol_eq_kronecker {m n p : Type*} (B : Matrix m n ℝ) (v : p → ℝ) :
    kroneckerCol B v =
      (B ⊗ₖ Matrix.of fun α (_ : Fin 1) ↦ v α).submatrix id (fun j ↦ (j, 0)) := by
  ext ⟨i, α⟩ j; simp

theorem mul_kroneckerCol {l m n p q : Type*} [Fintype m] [Fintype q]
    (M : Matrix l m ℝ) (N : Matrix p q ℝ) (B : Matrix m n ℝ) (v : q → ℝ) :
    (M ⊗ₖ N) * kroneckerCol B v = kroneckerCol (M * B) (N *ᵥ v) := by
  ext ⟨i, α⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, kroneckerCol_apply,
    Matrix.mulVec, dotProduct]
  simp_rw [show ∀ k β, M i k * N α β * (B k j * v β) = (M i k * B k j) * (N α β * v β) by
    intros; ring, ← Finset.mul_sum, ← Finset.sum_mul]

theorem kroneckerCol_mul {m n k p : Type*} [Fintype n]
    (B : Matrix m n ℝ) (v : p → ℝ) (R : Matrix n k ℝ) :
    kroneckerCol B v * R = kroneckerCol (B * R) v := by
  ext ⟨i, α⟩ j; simp only [Matrix.mul_apply, kroneckerCol_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Row-vector Kronecker product `(C ⊗ wᵀ)` with `(C ⊗ wᵀ) i (j, α) = C i j * w α`. -/
def kroneckerRow {m n p : Type*} (C : Matrix m n ℝ) (w : p → ℝ) : Matrix m (n × p) ℝ :=
  Matrix.of fun i jα ↦ C i jα.1 * w jα.2

@[simp] theorem kroneckerRow_apply {m n p : Type*} (C : Matrix m n ℝ) (w : p → ℝ)
    (i : m) (j : n) (α : p) : kroneckerRow C w i (j, α) = C i j * w α := by
  unfold kroneckerRow; rfl

theorem kroneckerRow_eq_kronecker {m n p : Type*} (C : Matrix m n ℝ) (w : p → ℝ) :
    kroneckerRow C w =
      (C ⊗ₖ Matrix.of fun (_ : Fin 1) α ↦ w α).submatrix (fun i ↦ (i, 0)) id := by
  ext i ⟨j, α⟩; simp

theorem mul_kroneckerRow {k m n p : Type*} [Fintype m]
    (R : Matrix k m ℝ) (C : Matrix m n ℝ) (w : p → ℝ) :
    R * kroneckerRow C w = kroneckerRow (R * C) w := by
  ext i ⟨j, α⟩; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

theorem kroneckerRow_mul {l m n p q : Type*} [Fintype n] [Fintype p]
    (C : Matrix m n ℝ) (w : p → ℝ) (M : Matrix n l ℝ) (N : Matrix p q ℝ) :
    kroneckerRow C w * (M ⊗ₖ N) = kroneckerRow (C * M) (Nᵀ *ᵥ w) := by
  ext i ⟨j, α⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerRow_apply, Matrix.kronecker_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [show ∀ k β, C i k * w β * (M k j * N β α) = (C i k * M k j) * (N β α * w β) by
    intros; ring, ← Finset.mul_sum, ← Finset.sum_mul]

section SharedNodeVars

/-- Upper-left node variational block `S` in Kronecker product form. -/
def pairwiseNodeBlockS {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ h₀ : ℝ)
    (L₁ L₂ : Matrix V V ℝ) (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ Df + (σ₁ * h₀ * r₁) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₁ + D₂g₁)) -
    (2 * σ₂ * r₂) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₂ + D₂g₂ + D₃g₂)) -
    (σ₁ * h₀) • (L₁ ⊗ₖ D₂g₁) + σ₂ • (L₂ ⊗ₖ (D₂g₂ + D₃g₂))

theorem pairwiseNodeBlockS_def {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ h₀ : ℝ)
    (L₁ L₂ : Matrix V V ℝ) (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) :
    pairwiseNodeBlockS σ₁ σ₂ r₁ r₂ h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ =
      (1 : Matrix V V ℝ) ⊗ₖ Df + (σ₁ * h₀ * r₁) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₁ + D₂g₁)) -
        (2 * σ₂ * r₂) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₂ + D₂g₂ + D₃g₂)) -
        (σ₁ * h₀) • (L₁ ⊗ₖ D₂g₁) + σ₂ • (L₂ ⊗ₖ (D₂g₂ + D₃g₂)) := by
  unfold pairwiseNodeBlockS; rfl

/-- Full `(Nd + N^2) × (Nd + N^2)` variational block matrix around the synchronous state. -/
def pairwiseVariationalMatrix {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
    (B₁ : Matrix V (V × V) ℝ) (C₁ : Matrix (V × V) V ℝ) (L₁ L₂ : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ) :
    Matrix ((V × Fin d) ⊕ (V × V)) ((V × Fin d) ⊕ (V × V)) ℝ :=
  Matrix.fromBlocks (pairwiseNodeBlockS σ₁ σ₂ r₁ r₂ h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂)
    ((-σ₁) • kroneckerCol B₁ g₁ss) ((-ε) • kroneckerRow C₁ Dh0)
    ((-ε) • (1 : Matrix (V × V) (V × V) ℝ))

theorem pairwiseVariationalMatrix_def {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
    (B₁ : Matrix V (V × V) ℝ) (C₁ : Matrix (V × V) V ℝ) (L₁ L₂ : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ) :
    pairwiseVariationalMatrix σ₁ σ₂ r₁ r₂ ε h₀ B₁ C₁ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂
        g₁ss Dh0 =
      Matrix.fromBlocks (pairwiseNodeBlockS σ₁ σ₂ r₁ r₂ h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂)
        ((-σ₁) • kroneckerCol B₁ g₁ss) ((-ε) • kroneckerRow C₁ Dh0)
        ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) := by
  unfold pairwiseVariationalMatrix; rfl

end SharedNodeVars

private lemma kronecker_mulVec_apply {V : Type*} [Fintype V] {d : ℕ} (M : Matrix V V ℝ)
    (N : Matrix (Fin d) (Fin d) ℝ) (ξ : V → Fin d → ℝ) (i : V) (α : Fin d) :
    ((M ⊗ₖ N).mulVec (Function.uncurry ξ)) (i, α) = ∑ j : V, M i j * (N.mulVec (ξ j) α) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Function.uncurry_apply_pair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring

private lemma clm_fin_eq_mulVec {d : ℕ} (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin d → ℝ) :
    (Matrix.of fun α β ↦ T (Pi.single β 1) α).mulVec v = T v := by
  ext α
  have hv : v = ∑ β : Fin d, v β • (Pi.single β (1 : ℝ) : Fin d → ℝ) := by
    ext γ; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma clm_real_eq_dotProduct {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    (fun β ↦ L (Pi.single β 1)) ⬝ᵥ v = L v := by
  have hv : v = ∑ β : Fin d, v β • (Pi.single β (1 : ℝ) : Fin d → ℝ) := by
    ext γ; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [dotProduct, mul_comm]

/-- Action of `pairwiseVariationalMatrix` on `(ξ, χ)` agrees with `pairwiseVariationalCLM`. -/
theorem pairwiseVariationalMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ) (a₁ L₁ L₂ : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (Dh0 : (Fin d → ℝ) →L[ℝ] ℝ) (g₁ss : Fin d → ℝ) (ξ : V → Fin d → ℝ) (χ : V × V → ℝ) :
    let toMat := fun (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) ↦
      Matrix.of fun α β ↦ T (Pi.single β 1) α
    let mv := (pairwiseVariationalMatrix σ₁ σ₂ r₁ r₂ ε h₀ (pairwiseIncidenceB a₁)
      (pairwiseDiffC a₁) L₁ L₂ (toMat Df) (toMat D₁g₁) (toMat D₂g₁)
      (toMat D₁g₂) (toMat D₂g₂) (toMat D₃g₂) g₁ss (fun α ↦ Dh0 (Pi.single α 1))).mulVec
      (Sum.elim (Function.uncurry ξ) χ)
    (∀ i α, mv (.inl (i, α)) =
      (pairwiseVariationalCLM σ₁ σ₂ r₁ r₂ ε h₀ a₁ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ Dh0
        g₁ss (ξ, χ)).1 i α) ∧
    (∀ ij, mv (.inr ij) =
      (pairwiseVariationalCLM σ₁ σ₂ r₁ r₂ ε h₀ a₁ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ Dh0
        g₁ss (ξ, χ)).2 ij) := by
  intro toMat mv
  have hclm : ∀ T v, (toMat T).mulVec v = T v := fun T v ↦ clm_fin_eq_mulVec T v
  have hadd : ∀ T₁ T₂ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ), toMat (T₁ + T₂) = toMat T₁ + toMat T₂ :=
    fun T₁ T₂ ↦ by ext α β; simp [toMat]
  have hinl : (Sum.elim (Function.uncurry ξ) χ ∘ Sum.inl) = Function.uncurry ξ := rfl
  have hinr : (Sum.elim (Function.uncurry ξ) χ ∘ Sum.inr) = χ := rfl
  refine ⟨fun i α ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
  · simp only [mv, pairwiseVariationalMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, hinl,
      hinr, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pairwiseNodeBlockS_def,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [kronecker_mulVec_apply, kronecker_mulVec_apply, kronecker_mulVec_apply,
      kronecker_mulVec_apply, kronecker_mulVec_apply]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← hadd, hclm]
    have hB : (kroneckerCol (pairwiseIncidenceB a₁) g₁ss).mulVec χ (i, α) =
        ∑ j : V, a₁ i j * χ (i, j) * g₁ss α := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerCol_apply,
        pairwiseIncidenceB_apply]
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp only [↓reduceIte]; ring
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hB, pairwiseVariationalCLM_apply_fst]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, add_apply, smul_eq_mul, Finset.sum_apply]
    ring
  · simp only [mv, pairwiseVariationalMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr, hinl,
      hinr, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hC : (kroneckerRow (pairwiseDiffC a₁) (fun α ↦ Dh0 (Pi.single α 1))).mulVec
        (Function.uncurry ξ) (i, j) = a₁ i j * Dh0 (ξ i - ξ j) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerRow_apply,
        Function.uncurry_apply_pair]
      have h1 : ∀ k : V, ∑ α : Fin d, pairwiseDiffC a₁ (i, j) k * Dh0 (Pi.single α 1) *
          ξ k α = pairwiseDiffC a₁ (i, j) k * Dh0 (ξ k) := fun k ↦ by
        rw [← clm_real_eq_dotProduct Dh0 (ξ k), dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ ↦ by ring
      simp_rw [h1]
      exact (pairwiseDiffC_mulVec a₁ (fun k ↦ Dh0 (ξ k)) i j).trans (by rw [map_sub])
    rw [hC, pairwiseVariationalCLM_apply_snd]; ring

end VariationalMatrix

section MasterSlaveReduction

/-- Existence of an orthonormal basis `R₁` of `ker B₁` of dimension `N^2 - N` whenever
`B₁ * B₁ᵀ = r₁ • 1` with `r₁ ≠ 0`. -/
theorem exists_pairwiseKernelBasis {V : Type*} [Fintype V] [DecidableEq V]
    {B₁ : Matrix V (V × V) ℝ} {r₁ : ℝ} (hr₁ : r₁ ≠ 0) (hBB : B₁ * B₁ᵀ = r₁ • (1 : Matrix V V ℝ)) :
    ∃ R₁ : Matrix (V × V) (Fin (Fintype.card V * Fintype.card V - Fintype.card V)) ℝ,
      B₁ * R₁ = 0 ∧ R₁ᵀ * R₁ = 1 := by
  let L : EuclideanSpace ℝ (V × V) →ₗ[ℝ] EuclideanSpace ℝ V := B₁.toEuclideanLin
  let W : Submodule ℝ (EuclideanSpace ℝ (V × V)) := LinearMap.ker L
  have hsurj : Function.Surjective L := fun y ↦ ⟨(r₁⁻¹ • B₁ᵀ).toEuclideanLin y, by
    ext i
    have h1 : (L ((r₁⁻¹ • B₁ᵀ).toEuclideanLin y)).ofLp =
        (B₁ * (r₁⁻¹ • B₁ᵀ)) *ᵥ y.ofLp := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.smul_mulVec]
    rw [h1, Matrix.mul_smul, hBB, smul_smul, inv_mul_cancel₀ hr₁, one_smul, Matrix.one_mulVec]⟩
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace,
    finrank_euclideanSpace, Fintype.card_prod] at hdim_sum
  have hdim_ker : Module.finrank ℝ W = Fintype.card V * Fintype.card V - Fintype.card V :=
    Nat.eq_sub_of_add_eq' hdim_sum
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim_ker)
  set vfam : Fin (Fintype.card V * Fintype.card V - Fintype.card V) → EuclideanSpace ℝ (V × V) :=
    fun k ↦ (b k : EuclideanSpace ℝ (V × V))
  have hon : Orthonormal ℝ vfam := b.orthonormal
  have hker : ∀ k, L (vfam k) = 0 := fun k ↦ LinearMap.mem_ker.mp (b k).2
  clear_value vfam b W
  refine ⟨Matrix.of fun e k ↦ vfam k e, ?_, ?_⟩
  · ext i k
    have hki : (L (vfam k)).ofLp i = 0 := by rw [hker k]; rfl
    simpa [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using hki
  · ext k₁ k₂
    have hinner : ∑ e : V × V, vfam k₁ e * vfam k₂ e = inner ℝ (vfam k₁) (vfam k₂) := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      hinner.trans (orthonormal_iff_ite.mp hon k₁ k₂)

/-- Edge-space transformation `S₁ = [(r₁⁻¹) B₁ᵀ, R₁]` separating master and slave edge modes. -/
def pairwiseS₁ {V K : Type*} (r₁ : ℝ) (B₁ : Matrix V (V × V) ℝ) (R₁ : Matrix (V × V) K ℝ) :
    Matrix (V × V) (V ⊕ K) ℝ :=
  Matrix.of fun e j ↦ Sum.elim (fun v ↦ r₁⁻¹ * B₁ v e) (fun k ↦ R₁ e k) j

@[simp] theorem pairwiseS₁_apply_inl {V K : Type*} (r₁ : ℝ) (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) (e : V × V) (v : V) :
    pairwiseS₁ r₁ B₁ R₁ e (.inl v) = r₁⁻¹ * B₁ v e := by
  unfold pairwiseS₁; rfl

@[simp] theorem pairwiseS₁_apply_inr {V K : Type*} (r₁ : ℝ) (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) (e : V × V) (k : K) :
    pairwiseS₁ r₁ B₁ R₁ e (.inr k) = R₁ e k := by
  unfold pairwiseS₁; rfl

/-- Left inverse `S₁⁻¹ = [B₁; R₁ᵀ]` of `pairwiseS₁` (with transpose on `R₁`). -/
def pairwiseS₁Inv {V K : Type*} (B₁ : Matrix V (V × V) ℝ) (R₁ : Matrix (V × V) K ℝ) :
    Matrix (V ⊕ K) (V × V) ℝ :=
  Matrix.of fun i e ↦ Sum.elim (fun v ↦ B₁ v e) (fun k ↦ R₁ e k) i

@[simp] theorem pairwiseS₁Inv_apply_inl {V K : Type*} (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) (v : V) (e : V × V) :
    pairwiseS₁Inv B₁ R₁ (.inl v) e = B₁ v e := by
  unfold pairwiseS₁Inv; rfl

@[simp] theorem pairwiseS₁Inv_apply_inr {V K : Type*} (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) (k : K) (e : V × V) :
    pairwiseS₁Inv B₁ R₁ (.inr k) e = R₁ e k := by
  unfold pairwiseS₁Inv; rfl

/-- Full block coordinate transformation `Q⁽¹⁾ = diag(I_{Nd}, S₁)`. -/
def pairwiseQ₁ {V K : Type*} [DecidableEq V] (d : ℕ) (r₁ : ℝ) (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) : Matrix ((V × Fin d) ⊕ (V × V)) ((V × Fin d) ⊕ (V ⊕ K)) ℝ :=
  Matrix.fromBlocks 1 0 0 (pairwiseS₁ r₁ B₁ R₁)

theorem pairwiseQ₁_def {V K : Type*} [DecidableEq V] (d : ℕ) (r₁ : ℝ) (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) :
    pairwiseQ₁ d r₁ B₁ R₁ = Matrix.fromBlocks 1 0 0 (pairwiseS₁ r₁ B₁ R₁) := by
  unfold pairwiseQ₁; rfl

/-- Left inverse `Q⁽¹⁾⁻¹ = diag(I_{Nd}, S₁⁻¹)`. -/
def pairwiseQ₁Inv {V K : Type*} [DecidableEq V] (d : ℕ) (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) : Matrix ((V × Fin d) ⊕ (V ⊕ K)) ((V × Fin d) ⊕ (V × V)) ℝ :=
  Matrix.fromBlocks 1 0 0 (pairwiseS₁Inv B₁ R₁)

theorem pairwiseQ₁Inv_def {V K : Type*} [DecidableEq V] (d : ℕ) (B₁ : Matrix V (V × V) ℝ)
    (R₁ : Matrix (V × V) K ℝ) :
    pairwiseQ₁Inv d B₁ R₁ = Matrix.fromBlocks 1 0 0 (pairwiseS₁Inv B₁ R₁) := by
  unfold pairwiseQ₁Inv; rfl

/-- Lower-left coupling block `[-ε R₁ᵀ C₁ ⊗ Dh(0), 0]` from master variables to slave modes. -/
def pairwiseSlaveLowerLeft {V K : Type*} [Fintype V] {d : ℕ} (ε : ℝ)
    (R₁ : Matrix (V × V) K ℝ) (C₁ : Matrix (V × V) V ℝ) (Dh0 : Fin d → ℝ) :
    Matrix K ((V × Fin d) ⊕ V) ℝ :=
  Matrix.of fun k j ↦ Sum.elim (((-ε) • kroneckerRow (R₁ᵀ * C₁) Dh0) k) (fun _ ↦ 0) j

theorem pairwiseSlaveLowerLeft_def {V K : Type*} [Fintype V] {d : ℕ} (ε : ℝ)
    (R₁ : Matrix (V × V) K ℝ) (C₁ : Matrix (V × V) V ℝ) (Dh0 : Fin d → ℝ) :
    pairwiseSlaveLowerLeft ε R₁ C₁ Dh0 =
      Matrix.of fun k j ↦ Sum.elim (((-ε) • kroneckerRow (R₁ᵀ * C₁) Dh0) k) (fun _ ↦ 0) j := by
  unfold pairwiseSlaveLowerLeft; rfl

section MasterVars

/-- Reduced `(Nd + N) × (Nd + N)` master variational block matrix. -/
def pairwiseMasterBlock {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
    (L₁ L₂ : Matrix V V ℝ) (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ)
    (g₁ss Dh0 : Fin d → ℝ) :
    Matrix ((V × Fin d) ⊕ V) ((V × Fin d) ⊕ V) ℝ :=
  Matrix.fromBlocks (pairwiseNodeBlockS σ₁ σ₂ r₁ r₂ h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂)
    ((-σ₁) • kroneckerCol (1 : Matrix V V ℝ) g₁ss) ((-ε) • kroneckerRow L₁ Dh0)
    ((-ε) • (1 : Matrix V V ℝ))

theorem pairwiseMasterBlock_def {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
    (L₁ L₂ : Matrix V V ℝ) (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ)
    (g₁ss Dh0 : Fin d → ℝ) :
    pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 =
      Matrix.fromBlocks (pairwiseNodeBlockS σ₁ σ₂ r₁ r₂ h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂)
        ((-σ₁) • kroneckerCol (1 : Matrix V V ℝ) g₁ss) ((-ε) • kroneckerRow L₁ Dh0)
        ((-ε) • (1 : Matrix V V ℝ)) := by
  unfold pairwiseMasterBlock; rfl

end MasterVars

theorem pairwiseS₁Inv_mul_S₁ {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    {r₁ : ℝ} {B₁ : Matrix V (V × V) ℝ} {R₁ : Matrix (V × V) K ℝ}
    (hr₁ : r₁ ≠ 0) (hBB : B₁ * B₁ᵀ = r₁ • (1 : Matrix V V ℝ))
    (hBR : B₁ * R₁ = 0) (hRR : R₁ᵀ * R₁ = 1) :
    pairwiseS₁Inv B₁ R₁ * pairwiseS₁ r₁ B₁ R₁ = 1 := by
  ext (i | i) (j | j)
  · have h := congr_fun (congr_fun hBB i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    simp only [Matrix.mul_apply, pairwiseS₁Inv_apply_inl, pairwiseS₁_apply_inl, Matrix.one_apply,
      Sum.inl.injEq]
    rw [show ∑ e : V × V, B₁ i e * (r₁⁻¹ * B₁ j e) = r₁⁻¹ * ∑ e : V × V, B₁ i e * B₁ j e by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring, h, ← mul_assoc,
      inv_mul_cancel₀ hr₁, one_mul]
  · exact congr_fun (congr_fun hBR i) j
  · have h := congr_fun (congr_fun hBR j) i
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [Matrix.mul_apply, pairwiseS₁Inv_apply_inr, pairwiseS₁_apply_inl, Matrix.one_apply,
      reduceCtorEq, ↓reduceIte]
    rw [show ∑ e : V × V, R₁ e i * (r₁⁻¹ * B₁ j e) = r₁⁻¹ * ∑ e : V × V, B₁ j e * R₁ e i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring, h, mul_zero]
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hRR i) j

theorem pairwiseQ₁Inv_mul_Q₁ {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    (d : ℕ) {r₁ : ℝ} {B₁ : Matrix V (V × V) ℝ} {R₁ : Matrix (V × V) K ℝ}
    (hr₁ : r₁ ≠ 0) (hBB : B₁ * B₁ᵀ = r₁ • (1 : Matrix V V ℝ))
    (hBR : B₁ * R₁ = 0) (hRR : R₁ᵀ * R₁ = 1) :
    pairwiseQ₁Inv d B₁ R₁ * pairwiseQ₁ d r₁ B₁ R₁ = 1 := by
  rw [pairwiseQ₁Inv_def, pairwiseQ₁_def, Matrix.fromBlocks_multiply,
    pairwiseS₁Inv_mul_S₁ hr₁ hBB hBR hRR]; simp

theorem pairwiseQ₁_mul_Q₁Inv {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (d : ℕ) {r₁ : ℝ} {B₁ : Matrix V (V × V) ℝ} {R₁ : Matrix (V × V) K ℝ}
    (hr₁ : r₁ ≠ 0) (hBB : B₁ * B₁ᵀ = r₁ • (1 : Matrix V V ℝ))
    (hBR : B₁ * R₁ = 0) (hRR : R₁ᵀ * R₁ = 1)
    (hcard : Fintype.card (V ⊕ K) = Fintype.card (V × V)) :
    pairwiseQ₁ d r₁ B₁ R₁ * pairwiseQ₁Inv d B₁ R₁ = 1 := by
  have hcard' : Fintype.card ((V × Fin d) ⊕ (V ⊕ K)) = Fintype.card ((V × Fin d) ⊕ (V × V)) := by
    simp only [Fintype.card_sum] at hcard ⊢; omega
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard')).mp
    (pairwiseQ₁Inv_mul_Q₁ d hr₁ hBB hBR hRR)

section ReductionTheorems
variable {V K : Type*} {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
  (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ)

/-- Block-triangular similarity reduction of `pairwiseVariationalMatrix` via `Q⁽¹⁾` separating
the `(Nd + N)` master block from the `(N^2 - N)` slave eigenvalues `-ε`. -/
theorem pairwiseQ₁Inv_mul_variational_mul_Q₁ [Fintype V] [DecidableEq V] [DecidableEq K]
    {B₁ : Matrix V (V × V) ℝ} {C₁ : Matrix (V × V) V ℝ} {L₁ L₂ : Matrix V V ℝ}
    {R₁ : Matrix (V × V) K ℝ} (hr₁ : r₁ ≠ 0) (hBB : B₁ * B₁ᵀ = r₁ • (1 : Matrix V V ℝ))
    (hBC : B₁ * C₁ = L₁) (hBR : B₁ * R₁ = 0) (hRR : R₁ᵀ * R₁ = 1) :
    Matrix.reindex (Equiv.sumAssoc (V × Fin d) V K).symm
        (Equiv.sumAssoc (V × Fin d) V K).symm
        (pairwiseQ₁Inv d B₁ R₁ *
          pairwiseVariationalMatrix σ₁ σ₂ r₁ r₂ ε h₀ B₁ C₁ L₁ L₂
            Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 *
          pairwiseQ₁ d r₁ B₁ R₁) =
      Matrix.fromBlocks
        (pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0)
        0 (pairwiseSlaveLowerLeft ε R₁ C₁ Dh0) ((-ε) • (1 : Matrix K K ℝ)) := by
  have h12 : kroneckerCol B₁ g₁ss * pairwiseS₁ r₁ B₁ R₁ =
      Matrix.of fun ia j ↦ Sum.elim (kroneckerCol (1 : Matrix V V ℝ) g₁ss ia) (fun _ ↦ 0) j := by
    ext ⟨i, α⟩ (v | k)
    · have h := congr_fun (congr_fun hBB i) v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at h
      simp only [Matrix.mul_apply, kroneckerCol_apply, pairwiseS₁_apply_inl, Matrix.of_apply,
        Sum.elim_inl, Matrix.one_apply]
      rw [show ∑ e : V × V, B₁ i e * g₁ss α * (r₁⁻¹ * B₁ v e) =
        r₁⁻¹ * (∑ e : V × V, B₁ i e * B₁ v e) * g₁ss α by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by ring,
        h, ← mul_assoc r₁⁻¹, inv_mul_cancel₀ hr₁, one_mul]
    · have h := congr_fun (congr_fun hBR i) k
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h
      simp only [Matrix.mul_apply, kroneckerCol_apply, pairwiseS₁_apply_inr, Matrix.of_apply,
        Sum.elim_inr]
      rw [show ∑ e : V × V, B₁ i e * g₁ss α * R₁ e k = (∑ e : V × V, B₁ i e * R₁ e k) * g₁ss α by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by ring, h, zero_mul]
  have h21 : pairwiseS₁Inv B₁ R₁ * kroneckerRow C₁ Dh0 =
      Matrix.of fun i ja ↦
        Sum.elim (fun v ↦ kroneckerRow L₁ Dh0 v ja)
          (fun k ↦ kroneckerRow (R₁ᵀ * C₁) Dh0 k ja) i := by
    ext (v | k) ⟨j, α⟩
    · have h := congr_fun (congr_fun hBC v) j
      simp only [Matrix.mul_apply] at h
      simp only [Matrix.mul_apply, pairwiseS₁Inv_apply_inl, kroneckerRow_apply, Matrix.of_apply,
        Sum.elim_inl]
      rw [show ∑ e : V × V, B₁ v e * (C₁ e j * Dh0 α) = (∑ e : V × V, B₁ v e * C₁ e j) * Dh0 α by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ ↦ by ring, h]
    · simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  have h22 : pairwiseS₁Inv B₁ R₁ * ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) *
      pairwiseS₁ r₁ B₁ R₁ = (-ε) • (1 : Matrix (V ⊕ K) (V ⊕ K) ℝ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, pairwiseS₁Inv_mul_S₁ hr₁ hBB hBR hRR]
  rw [pairwiseQ₁Inv_def, pairwiseVariationalMatrix_def, pairwiseQ₁_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.smul_mul, h12, Matrix.mul_smul, h21, h22]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [pairwiseMasterBlock_def, pairwiseSlaveLowerLeft_def, Matrix.reindex_apply,
      Matrix.one_apply]

/-- Characteristic polynomial factorization of `pairwiseVariationalMatrix` into the master block
characteristic polynomial and `(X + C ε) ^ |K|`. -/
theorem pairwiseVariationalMatrix_charpoly [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    {B₁ : Matrix V (V × V) ℝ} {C₁ : Matrix (V × V) V ℝ} {L₁ L₂ : Matrix V V ℝ}
    {R₁ : Matrix (V × V) K ℝ} (hr₁ : r₁ ≠ 0) (hBB : B₁ * B₁ᵀ = r₁ • (1 : Matrix V V ℝ))
    (hBC : B₁ * C₁ = L₁) (hBR : B₁ * R₁ = 0) (hRR : R₁ᵀ * R₁ = 1)
    (hcard : Fintype.card (V ⊕ K) = Fintype.card (V × V)) :
    (pairwiseVariationalMatrix σ₁ σ₂ r₁ r₂ ε h₀ B₁ C₁ L₁ L₂
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
      (pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly *
        (Polynomial.X + Polynomial.C ε) ^ Fintype.card K := by
  let M := pairwiseVariationalMatrix σ₁ σ₂ r₁ r₂ ε h₀ B₁ C₁ L₁ L₂
    Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0
  have hconj : M.charpoly = (pairwiseQ₁Inv d B₁ R₁ * M * pairwiseQ₁ d r₁ B₁ R₁).charpoly := by
    have hc := Matrix.charpoly_mul_comm' (pairwiseQ₁Inv d B₁ R₁ * M) (pairwiseQ₁ d r₁ B₁ R₁)
    rw [← Matrix.mul_assoc (pairwiseQ₁ d r₁ B₁ R₁),
      pairwiseQ₁_mul_Q₁Inv d hr₁ hBB hBR hRR hcard, Matrix.one_mul] at hc
    have hcard' : Fintype.card ((V × Fin d) ⊕ (V ⊕ K)) =
        Fintype.card ((V × Fin d) ⊕ (V × V)) := by simp only [Fintype.card_sum] at hcard ⊢; omega
    rw [hcard'] at hc
    exact (Polynomial.isRegular_X_pow _).left.eq_iff.mp hc.symm
  rw [hconj, ← Matrix.charpoly_reindex (Equiv.sumAssoc (V × Fin d) V K).symm,
    pairwiseQ₁Inv_mul_variational_mul_Q₁ σ₁ σ₂ r₁ r₂ ε h₀ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂
      g₁ss Dh0 hr₁ hBB hBC hBR hRR, Matrix.charpoly_fromBlocks_zero₁₂,
    show (-ε) • (1 : Matrix K K ℝ) = Matrix.diagonal (fun _ : K ↦ -ε) by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
    Matrix.charpoly_diagonal]
  simp [sub_neg_eq_add]

/-- Factorization of the variational characteristic polynomial for any binary `r₁`-regular
pairwise network with `r₁ ≠ 0`. -/
theorem pairwiseVariationalMatrix_charpoly_of_regular [Fintype V] [DecidableEq V]
    {a₁ : Matrix V V ℝ} (L₂ : Matrix V V ℝ)
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hr₁ : r₁ ≠ 0) :
    (pairwiseVariationalMatrix σ₁ σ₂ r₁ r₂ ε h₀ (pairwiseIncidenceB a₁)
        (pairwiseDiffC a₁) (pairwiseLaplacian a₁) L₂
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
      (pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ (pairwiseLaplacian a₁) L₂
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly *
        (Polynomial.X + Polynomial.C ε) ^ (Fintype.card V * Fintype.card V - Fintype.card V) := by
  have hBB := pairwiseIncidenceB_mul_transpose ha₁ hreg₁
  obtain ⟨R₁, hBR, hRR⟩ := exists_pairwiseKernelBasis hr₁ hBB
  have hcard : Fintype.card (V ⊕ Fin (Fintype.card V * Fintype.card V - Fintype.card V)) =
      Fintype.card (V × V) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    exact Nat.add_sub_of_le (Nat.le_mul_self _)
  simpa only [Fintype.card_fin] using
    pairwiseVariationalMatrix_charpoly σ₁ σ₂ r₁ r₂ ε h₀ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂
      g₁ss Dh0 hr₁ hBB (pairwiseIncidenceB_mul_diffC ha₁) hBR hRR hcard

end ReductionTheorems

end MasterSlaveReduction

section OrthogonalProjectionAndMSE

section MSEDefs

/-- Node block `S̃` of the Master Stability Equation in an eigenbasis `U` of `L₁`. -/
@[expose] def pairwiseMSENodeBlock {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ h₀ : ℝ)
    (μ₁ : V → ℝ) (L₂Tilde : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ Df + (σ₁ * h₀ * r₁) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₁ + D₂g₁)) -
    (2 * σ₂ * r₂) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₂ + D₂g₂ + D₃g₂)) -
    (σ₁ * h₀) • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) + σ₂ • (L₂Tilde ⊗ₖ (D₂g₂ + D₃g₂))

theorem pairwiseMSENodeBlock_def {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ h₀ : ℝ)
    (μ₁ : V → ℝ) (L₂Tilde : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) :
    pairwiseMSENodeBlock σ₁ σ₂ r₁ r₂ h₀ μ₁ L₂Tilde Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ =
      (1 : Matrix V V ℝ) ⊗ₖ Df + (σ₁ * h₀ * r₁) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₁ + D₂g₁)) -
        (2 * σ₂ * r₂) • ((1 : Matrix V V ℝ) ⊗ₖ (D₁g₂ + D₂g₂ + D₃g₂)) -
        (σ₁ * h₀) • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) + σ₂ • (L₂Tilde ⊗ₖ (D₂g₂ + D₃g₂)) := rfl

/-- Full `(Nd + N) × (Nd + N)` Master Stability Equation block matrix. -/
@[expose] def pairwiseMSEBlock {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
    (μ₁ : V → ℝ) (L₂Tilde : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ) :
    Matrix ((V × Fin d) ⊕ V) ((V × Fin d) ⊕ V) ℝ :=
  Matrix.fromBlocks (pairwiseMSENodeBlock σ₁ σ₂ r₁ r₂ h₀ μ₁ L₂Tilde Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂)
    ((-σ₁) • kroneckerCol (1 : Matrix V V ℝ) g₁ss)
    ((-ε) • kroneckerRow (Matrix.diagonal μ₁) Dh0) ((-ε) • (1 : Matrix V V ℝ))

theorem pairwiseMSEBlock_def {V : Type*} [DecidableEq V] {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
    (μ₁ : V → ℝ) (L₂Tilde : Matrix V V ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ) :
    pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ L₂Tilde Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 =
      Matrix.fromBlocks
        (pairwiseMSENodeBlock σ₁ σ₂ r₁ r₂ h₀ μ₁ L₂Tilde Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂)
        ((-σ₁) • kroneckerCol (1 : Matrix V V ℝ) g₁ss)
        ((-ε) • kroneckerRow (Matrix.diagonal μ₁) Dh0) ((-ε) • (1 : Matrix V V ℝ)) := rfl

end MSEDefs

/-- Block-diagonal orthogonal change of coordinates `diag(U ⊗ I_d, U)` for the master block. -/
@[expose] def pairwiseOrthTransform {V : Type*} (d : ℕ) (U : Matrix V V ℝ) :
    Matrix ((V × Fin d) ⊕ V) ((V × Fin d) ⊕ V) ℝ :=
  Matrix.fromBlocks (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 U

theorem pairwiseOrthTransform_def {V : Type*} (d : ℕ) (U : Matrix V V ℝ) :
    pairwiseOrthTransform d U = Matrix.fromBlocks (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 U :=
  rfl

private lemma orth_kronecker_conj {V : Type*} [Fintype V] {d : ℕ} {U : Matrix V V ℝ}
    (M : Matrix V V ℝ) (N : Matrix (Fin d) (Fin d) ℝ) :
    (Uᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * (M ⊗ₖ N) *
        (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) = (Uᵀ * M * U) ⊗ₖ N := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

section MSECongruence
variable {V : Type*} {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
  (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ)

/-- Orthogonal congruence transforms `pairwiseMasterBlock` into `pairwiseMSEBlock`. -/
theorem pairwiseMSE_of_orthogonal_diag [Fintype V] [DecidableEq V] {L₁ L₂ U : Matrix V V ℝ}
    {μ₁ : V → ℝ} (hUU : Uᵀ * U = 1) (hL₁U : Uᵀ * L₁ * U = Matrix.diagonal μ₁) :
    (pairwiseOrthTransform d U)ᵀ *
        pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 *
        pairwiseOrthTransform d U =
      pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ (Uᵀ * L₂ * U)
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 := by
  rw [pairwiseOrthTransform_def, Matrix.fromBlocks_transpose, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, pairwiseMasterBlock_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have h11 : (Uᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
      pairwiseNodeBlockS σ₁ σ₂ r₁ r₂ h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ *
      (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      pairwiseMSENodeBlock σ₁ σ₂ r₁ r₂ h₀ μ₁ (Uᵀ * L₂ * U) Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ := by
    simp only [pairwiseNodeBlockS_def, pairwiseMSENodeBlock_def, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, orth_kronecker_conj,
      Matrix.mul_one, hUU, hL₁U]
  have h12 : (Uᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
      ((-σ₁) • kroneckerCol (1 : Matrix V V ℝ) g₁ss) * U =
      (-σ₁) • kroneckerCol (1 : Matrix V V ℝ) g₁ss := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_kroneckerCol, kroneckerCol_mul,
      Matrix.one_mulVec, Matrix.mul_one, hUU]
  have h21 : Uᵀ * ((-ε) • kroneckerRow L₁ Dh0) * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (-ε) • kroneckerRow (Matrix.diagonal μ₁) Dh0 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_kroneckerRow, kroneckerRow_mul,
      Matrix.transpose_one, Matrix.one_mulVec, hL₁U]
  have h22 : Uᵀ * ((-ε) • (1 : Matrix V V ℝ)) * U = (-ε) • (1 : Matrix V V ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  rw [h11, h12, h21, h22, pairwiseMSEBlock_def]

/-- Characteristic polynomial invariance of `pairwiseMasterBlock` under orthogonal projection. -/
theorem pairwiseMasterBlock_charpoly_eq_mse [Fintype V] [DecidableEq V] {L₁ L₂ U : Matrix V V ℝ}
    {μ₁ : V → ℝ} (hUU : Uᵀ * U = 1) (hUU' : U * Uᵀ = 1)
    (hL₁U : Uᵀ * L₁ * U = Matrix.diagonal μ₁) :
    (pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
      (pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ (Uᵀ * L₂ * U)
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly := by
  rw [← pairwiseMSE_of_orthogonal_diag σ₁ σ₂ r₁ r₂ ε h₀ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂
    g₁ss Dh0 hUU hL₁U]
  have hQmul : pairwiseOrthTransform d U * (pairwiseOrthTransform d U)ᵀ = 1 := by
    rw [pairwiseOrthTransform_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.fromBlocks_multiply]
    simp [← Matrix.mul_kronecker_mul, hUU']
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQmul, Matrix.one_mul]

/-- Spectral MSE reduction using `Matrix.IsHermitian.eigenvectorUnitary`. -/
theorem pairwiseMSE_eigenvectorUnitary [Fintype V] [DecidableEq V] {L₁ L₂ : Matrix V V ℝ}
    (hL₁ : L₁.IsSymm) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hL₁
    let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
    (pairwiseOrthTransform d U)ᵀ *
        pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 *
        pairwiseOrthTransform d U =
      pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ hH.eigenvalues (Uᵀ * L₂ * U)
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 := by
  intro hH U
  exact pairwiseMSE_of_orthogonal_diag σ₁ σ₂ r₁ r₂ ε h₀ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0
    (by simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary)
    (by simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_star_apply, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary)

end MSECongruence

private lemma orthogonalMatrix_of_orthonormal {V : Type*} [Fintype V] [DecidableEq V]
    (vfam : V → EuclideanSpace ℝ V) (hon : Orthonormal ℝ vfam) :
    let U : Matrix V V ℝ := Matrix.of fun i j ↦ vfam j i
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ (L : Matrix V V ℝ) (μ : V → ℝ),
        (∀ j, L *ᵥ (vfam j).ofLp = μ j • (vfam j).ofLp) → Uᵀ * L * U = Matrix.diagonal μ := by
  intro U
  have hUU : Uᵀ * U = 1 := by
    ext j₁ j₂
    have hinner : ∑ i : V, vfam j₁ i * vfam j₂ i = inner ℝ (vfam j₁) (vfam j₂) := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      hinner.trans (orthonormal_iff_ite.mp hon j₁ j₂)
  refine ⟨hUU, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl V)).mp hUU, fun L μ heig ↦ ?_⟩
  have hLU : L * U = U * Matrix.diagonal μ := by
    ext i j
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using
      congr_fun (heig j) i
  rw [Matrix.mul_assoc, hLU, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

private lemma exists_common_orthonormalBasis {V ι : Type*} [Fintype V] [DecidableEq ι]
    {W : ι → Submodule ℝ (EuclideanSpace ℝ V)} (hInt : DirectSum.IsInternal W)
    (hOrth : OrthogonalFamily ℝ (fun i ↦ ↥(W i)) fun i ↦ (W i).subtypeₗᵢ) :
    ∃ (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) (idx : V → ι),
      ∀ j : V, b j ∈ W (idx j) := by
  classical
  let ι' := { i : ι // W i ≠ ⊥ }
  let W' : ι' → Submodule ℝ (EuclideanSpace ℝ V) := fun i ↦ W i.1
  have hOrth' : OrthogonalFamily ℝ (fun i ↦ ↥(W' i)) fun i ↦ (W' i).subtypeₗᵢ :=
    fun i j hij ↦ hOrth (Subtype.ext_iff.not.mp hij)
  let pick : ι' → EuclideanSpace ℝ V :=
    fun i ↦ Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot i.2)
  have hpick_mem : ∀ i : ι', pick i ∈ W' i :=
    fun i ↦ (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot i.2)).1
  have hpick_ne : ∀ i : ι', pick i ≠ 0 :=
    fun i ↦ (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot i.2)).2
  have hli : LinearIndependent ℝ pick :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hpick_ne fun i j hij ↦
      hOrth' hij ⟨pick i, hpick_mem i⟩ ⟨pick j, hpick_mem j⟩
  have _ : Finite ι' := LinearIndependent.finite hli
  have _ : Fintype ι' := Fintype.ofFinite ι'
  have hInt' : DirectSum.IsInternal W' := by
    rw [OrthogonalFamily.isInternal_iff hOrth', Submodule.orthogonal_eq_bot_iff, eq_top_iff,
      ← hInt.submodule_iSup_eq_top]
    refine iSup_le fun i ↦ ?_
    by_cases hi : W i = ⊥
    · simp [hi]
    · exact le_iSup W' ⟨i, hi⟩
  let e := Fintype.equivFin V
  let b₀ : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hInt'.subordinateOrthonormalBasis finrank_euclideanSpace hOrth'
  refine ⟨b₀.reindex e.symm,
    fun j ↦ (hInt'.subordinateOrthonormalBasisIndex finrank_euclideanSpace (e j) hOrth').1,
    fun j ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact hInt'.subordinateOrthonormalBasis_subordinate finrank_euclideanSpace (e j) hOrth'

/-- Simultaneous orthogonal diagonalization of commuting symmetric matrices `L₁` and `L₂`. -/
theorem exists_simultaneous_orthogonal_diag {V : Type*} [Fintype V] [DecidableEq V]
    {L₁ L₂ : Matrix V V ℝ} (hL₁ : L₁.IsSymm) (hL₂ : L₂.IsSymm) (hcomm : L₁ * L₂ = L₂ * L₁) :
    ∃ (U : Matrix V V ℝ) (μ₁ μ₂ : V → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * L₁ * U = Matrix.diagonal μ₁ ∧
        Uᵀ * L₂ * U = Matrix.diagonal μ₂ := by
  classical
  have hT₁ := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hL₁)
  have hT₂ := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hL₂)
  have hTcomm : Commute L₁.toEuclideanLin L₂.toEuclideanLin := by
    apply LinearMap.ext fun x ↦ ?_; ext i
    change (L₁.toEuclideanLin (L₂.toEuclideanLin x)) i =
      (L₂.toEuclideanLin (L₁.toEuclideanLin x)) i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hcomm]
  have hInt := LinearMap.IsSymmetric.directSum_isInternal_of_commute hT₁ hT₂ hTcomm
  have hOrth := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT₁ hT₂
  obtain ⟨b, idx, hb⟩ := exists_common_orthonormalBasis hInt hOrth
  obtain ⟨hUU, hUU', hdiag⟩ := orthogonalMatrix_of_orthonormal b b.orthonormal
  refine ⟨Matrix.of fun i j ↦ b j i, fun j ↦ (idx j).2, fun j ↦ (idx j).1, hUU, hUU',
    hdiag L₁ _ fun j ↦ ?_, hdiag L₂ _ fun j ↦ ?_⟩
  · have heig := Module.End.mem_eigenspace_iff.mp (hb j).1
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congr_arg WithLp.ofLp heig
  · have heig := Module.End.mem_eigenspace_iff.mp (hb j).2
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congr_arg WithLp.ofLp heig

/-- Orthogonal eigenbasis `U` of zero-row-sum symmetric `L₁` with constant `i₀`-th column. -/
theorem exists_orthogonal_diag_with_const {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (i₀ : V) {L₁ : Matrix V V ℝ} (hL₁ : L₁.IsSymm) (hrow₁ : ∀ i, ∑ j, L₁ i j = 0) :
    ∃ (U : Matrix V V ℝ) (μ₁ : V → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * L₁ * U = Matrix.diagonal μ₁ ∧ μ₁ i₀ = 0 ∧
        ∀ i, U i i₀ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ := by
  let c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
  let u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ c)
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₀, c, Finset.sum_const, nsmul_eq_mul, hNpos.le]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hLu₀ : L₁.toEuclideanLin u₀ = 0 := by
    ext i; change ∑ j : V, L₁ i j * c = 0; rw [← Finset.sum_mul, hrow₁ i, zero_mul]
  let S : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ u₀)ᗮ
  have hT₁ := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hL₁)
  have hSinv : ∀ v ∈ S, L₁.toEuclideanLin v ∈ S := fun v hv w hw ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hvu : inner ℝ v u₀ = 0 := by
      rw [real_inner_comm]; exact hv u₀ (Submodule.mem_span_singleton_self u₀)
    rw [inner_smul_left, real_inner_comm, hT₁ v u₀, hLu₀]; simp
  let T₁S := L₁.toEuclideanLin.restrict hSinv
  have hT₁S := hT₁.restrict_invariant hSinv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ V) = (Fintype.card V - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace]; exact (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  have hdimS : Module.finrank ℝ S = Fintype.card V - 1 :=
    Submodule.finrank_orthogonal_span_singleton hu₀_ne
  let bS := hT₁S.eigenvectorBasis hdimS
  let eV : V ≃ Unit ⊕ Fin (Fintype.card V - 1) :=
    (Equiv.sumCompl (fun v ↦ v = i₀)).symm.trans
      ((Equiv.ofUnique {v // v = i₀} Unit).sumCongr
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq])))
  have heV_i₀ : eV i₀ = .inl () := by
    have : (Equiv.sumCompl (fun v ↦ v = i₀)).symm i₀ = .inl ⟨i₀, rfl⟩ := by simp
    simp [eV, this]
  let vfam : V → EuclideanSpace ℝ V :=
    fun j ↦ Sum.elim (fun _ ↦ u₀) (fun k ↦ (bS k : EuclideanSpace ℝ V)) (eV j)
  have hon : Orthonormal ℝ vfam := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    rcases h1 : eV j₁ with _ | k₁ <;> rcases h2 : eV j₂ with _ | k₂
    · have hij : j₁ = j₂ := eV.injective (h1.trans h2.symm)
      have hv1 : vfam j₁ = u₀ := by simp [vfam, h1]
      have hv2 : vfam j₂ = u₀ := by simp [vfam, h2]
      rw [hv1, hv2, real_inner_self_eq_norm_sq, hu₀_norm, one_pow]; simp [hij]
    · have hj : j₁ ≠ j₂ := fun h ↦ by subst h; simp [h1] at h2
      simpa [vfam, h1, h2, hj] using (bS k₂).2 u₀ (Submodule.mem_span_singleton_self u₀)
    · have hj : j₁ ≠ j₂ := fun h ↦ by subst h; simp [h1] at h2
      simpa [vfam, h1, h2, hj, real_inner_comm] using
        (bS k₁).2 u₀ (Submodule.mem_span_singleton_self u₀)
    · have hij : j₁ = j₂ ↔ k₁ = k₂ :=
        ⟨fun h ↦ by subst h; simpa [h1] using h2,
         fun h ↦ by subst h; exact eV.injective (h1.trans h2.symm)⟩
      simpa [vfam, h1, h2, hij] using orthonormal_iff_ite.mp bS.orthonormal k₁ k₂
  obtain ⟨hUU, hUU', hdiag⟩ := orthogonalMatrix_of_orthonormal vfam hon
  let μ₁ : V → ℝ := fun j ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ hT₁S.eigenvalues hdimS k) (eV j)
  refine ⟨Matrix.of fun i j ↦ vfam j i, μ₁, hUU, hUU', hdiag L₁ μ₁ fun j ↦ ?_,
    by simp [μ₁, heV_i₀], fun i ↦ by simp [vfam, heV_i₀, u₀, c]⟩
  rcases hj : eV j with _ | k
  · simpa [vfam, hj, μ₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congr_arg WithLp.ofLp hLu₀
  · have hvf : vfam j = (bS k : EuclideanSpace ℝ V) := by simp [vfam, hj]
    have hμ : μ₁ j = hT₁S.eigenvalues hdimS k := by simp [μ₁, hj]
    have hbe : L₁.toEuclideanLin (bS k : EuclideanSpace ℝ V) =
        hT₁S.eigenvalues hdimS k • (bS k : EuclideanSpace ℝ V) :=
      congr_arg Subtype.val (hT₁S.apply_eigenvectorBasis hdimS k)
    rw [hvf, hμ]
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congr_arg WithLp.ofLp hbe

/-- Whenever `L₂` is symmetric with zero row sums and column `i₀` of `U` is constant, the
`i₀`-th row and column of `Uᵀ L₂ U` vanish. -/
theorem tildeL₂_row_col_zero_of_const_col {V : Type*} [Fintype V] (i₀ : V) {L₂ U : Matrix V V ℝ}
    (c : ℝ) (hL₂ : L₂.IsSymm) (hrow₂ : ∀ i, ∑ j, L₂ i j = 0) (hU : ∀ i, U i i₀ = c) :
    (∀ j, (Uᵀ * L₂ * U) i₀ j = 0) ∧ (∀ j, (Uᵀ * L₂ * U) j i₀ = 0) := by
  have hcol₂ : ∀ j, ∑ i, L₂ i j = 0 := fun j ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ (hL₂.apply i j).symm, hrow₂ j]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, hU]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.mul_sum, hcol₂ k, mul_zero, zero_mul]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, hU, ← Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hrow₂ i, mul_zero],
      zero_mul]

section ModeBlocks

/-- Single `(d + 1) × (d + 1)` decoupled mode block for eigenmode `(μ₁i, μ₂i)`. -/
def pairwiseModeBlock {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ μ₁i μ₂i : ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Df + (σ₁ * h₀ * r₁) • (D₁g₁ + D₂g₁) - (2 * σ₂ * r₂) • (D₁g₂ + D₂g₂ + D₃g₂) -
      (σ₁ * h₀ * μ₁i) • D₂g₁ + (σ₂ * μ₂i) • (D₂g₂ + D₃g₂))
    (Matrix.of fun α (_ : Fin 1) ↦ -σ₁ * g₁ss α)
    (Matrix.of fun (_ : Fin 1) α ↦ -ε * μ₁i * Dh0 α) ((-ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

theorem pairwiseModeBlock_def {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ μ₁i μ₂i : ℝ)
    (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ) :
    pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁i μ₂i Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0 =
      Matrix.fromBlocks
        (Df + (σ₁ * h₀ * r₁) • (D₁g₁ + D₂g₁) - (2 * σ₂ * r₂) • (D₁g₂ + D₂g₂ + D₃g₂) -
          (σ₁ * h₀ * μ₁i) • D₂g₁ + (σ₂ * μ₂i) • (D₂g₂ + D₃g₂))
        (Matrix.of fun α (_ : Fin 1) ↦ -σ₁ * g₁ss α)
        (Matrix.of fun (_ : Fin 1) α ↦ -ε * μ₁i * Dh0 α)
        ((-ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  unfold pairwiseModeBlock; rfl

end ModeBlocks

/-- Index equivalence regrouping `((V × Fin d) ⊕ V)` into mode blocks `((Fin d ⊕ Fin 1) × V)`. -/
def pairwiseModeProdEquiv (V : Type*) (d : ℕ) : (V × Fin d) ⊕ V ≃ (Fin d ⊕ Fin 1) × V where
  toFun := Sum.elim (fun ia ↦ (.inl ia.2, ia.1)) (fun i ↦ (.inr 0, i))
  invFun p := match p.1 with | .inl α => .inl (p.2, α) | .inr _ => .inr p.2
  left_inv x := by rcases x with ⟨i, α⟩ | i <;> rfl
  right_inv p := by
    rcases p with ⟨α | u, i⟩
    · rfl
    · obtain rfl := Fin.eq_zero u; rfl

private lemma charpoly_blockDiagonal {o n : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] (M : o → Matrix n n ℝ) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : o, (M k).charpoly := by
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal fun k ↦ (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    by_cases hk : k = k'
    · subst hk; by_cases hij : i = j <;> simp [hij, Matrix.charmatrix_apply_eq]
    · simp [Matrix.blockDiagonal_apply, hk]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]; rfl

section DecouplingTheorems
variable {V : Type*} {d : ℕ} (σ₁ σ₂ r₁ r₂ ε h₀ : ℝ)
  (Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ : Matrix (Fin d) (Fin d) ℝ) (g₁ss Dh0 : Fin d → ℝ)

/-- Parallel/transverse decoupling of `pairwiseMSEBlock` when `μ₁ i₀ = 0` and the `i₀`-th row
and column of `L₂Tilde` vanish. -/
theorem pairwiseMSEBlock_charpoly_parallel_transverse [Fintype V] [DecidableEq V] (i₀ : V)
    {μ₁ : V → ℝ} {L₂Tilde : Matrix V V ℝ} (hμ₀ : μ₁ i₀ = 0)
    (hrow : ∀ j, L₂Tilde i₀ j = 0) (hcol : ∀ j, L₂Tilde j i₀ = 0) :
    (pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ L₂Tilde
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
      (pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ 0 0
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly *
        (pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ (fun j : {j : V // j ≠ i₀} ↦ μ₁ j.1)
          (L₂Tilde.submatrix Subtype.val Subtype.val)
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly := by
  let V' := {j : V // j ≠ i₀}
  let e : (Fin d ⊕ Fin 1) ⊕ ((V' × Fin d) ⊕ V') ≃ (V × Fin d) ⊕ V :=
    { toFun := Sum.elim (Sum.elim (fun α ↦ .inl (i₀, α)) (fun _ ↦ .inr i₀))
        (Sum.elim (fun ja ↦ .inl (ja.1.1, ja.2)) (fun j ↦ .inr j.1))
      invFun := Sum.elim (fun ia ↦ if h : ia.1 = i₀ then .inl (.inl ia.2) else
        .inr (.inl (⟨ia.1, h⟩, ia.2)))
        (fun i ↦ if h : i = i₀ then .inl (.inr 0) else .inr (.inr ⟨i, h⟩))
      left_inv := by
        rintro ((α | u) | (⟨⟨j, hj⟩, α⟩ | ⟨j, hj⟩))
        · simp
        · obtain rfl := Fin.eq_zero u; simp
        · simp [hj]
        · simp [hj]
      right_inv := by rintro (⟨i, α⟩ | i) <;> by_cases h : i = i₀ <;> simp [h] }
  let M := pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ L₂Tilde Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0
  let M₀ := pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ 0 0 Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0
  let M_tr := pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ (fun j : V' ↦ μ₁ j.1)
    (L₂Tilde.submatrix Subtype.val Subtype.val) Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0
  have hblk : M.submatrix e e = Matrix.fromBlocks M₀ 0 0 M_tr := by
    ext (r | r) (c | c)
    · rcases r with r | r <;> rcases c with c | c
      · simp [M, M₀, e, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def, pairwiseModeBlock_def,
          hμ₀, hrow]; ring
      · simp [M, M₀, e, pairwiseMSEBlock_def, pairwiseModeBlock_def]
      · simp [M, M₀, e, pairwiseMSEBlock_def, pairwiseModeBlock_def, hμ₀]
      · simp [M, M₀, e, pairwiseMSEBlock_def, pairwiseModeBlock_def, Fin.eq_zero r, Fin.eq_zero c]
    · rcases r with r | r <;> rcases c with (⟨⟨c, hc⟩, αc⟩ | ⟨c, hc⟩)
      · simp [M, e, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def, hc.symm, hrow]
      · simp [M, e, pairwiseMSEBlock_def, hc.symm]
      · simp [M, e, pairwiseMSEBlock_def, hc.symm]
      · simp [M, e, pairwiseMSEBlock_def, hc.symm]
    · rcases r with (⟨⟨r, hr⟩, αr⟩ | ⟨r, hr⟩) <;> rcases c with c | c
      · simp [M, e, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def, hr, hcol]
      · simp [M, e, pairwiseMSEBlock_def, hr]
      · simp [M, e, pairwiseMSEBlock_def, hr]
      · simp [M, e, pairwiseMSEBlock_def, hr]
    · rcases r with (⟨⟨r, hr⟩, αr⟩ | ⟨r, hr⟩) <;> rcases c with (⟨⟨c, hc⟩, αc⟩ | ⟨c, hc⟩)
      · by_cases hrc : r = c
        · subst hrc; simp [M, M_tr, e, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def]
        · have hne : (⟨r, hr⟩ : V') ≠ ⟨c, hc⟩ := fun h ↦ hrc (congr_arg Subtype.val h)
          simp [M, M_tr, e, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def, hrc, hne]
      · simp [M, M_tr, e, pairwiseMSEBlock_def, Matrix.one_apply, Subtype.ext_iff]
      · by_cases hrc : r = c
        · subst hrc; simp [M, M_tr, e, pairwiseMSEBlock_def]
        · have hne : (⟨r, hr⟩ : V') ≠ ⟨c, hc⟩ := fun h ↦ hrc (congr_arg Subtype.val h)
          simp [M, M_tr, e, pairwiseMSEBlock_def, hrc, hne]
      · simp [M, M_tr, e, pairwiseMSEBlock_def, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.charpoly_reindex e.symm, Matrix.reindex_apply, Equiv.symm_symm, hblk,
    Matrix.charpoly_fromBlocks_zero₁₂]

/-- When `L₂Tilde = diagonal μ₂`, `pairwiseMSEBlock` is block-diagonal in `(d + 1)` blocks. -/
theorem pairwiseMSEBlock_eq_blockDiagonal_of_diagonal [DecidableEq V] (μ₁ μ₂ : V → ℝ) :
    Matrix.reindex (pairwiseModeProdEquiv V d) (pairwiseModeProdEquiv V d)
        (pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ (Matrix.diagonal μ₂)
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0) =
      Matrix.blockDiagonal (fun i : V ↦
        pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ (μ₁ i) (μ₂ i)
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0) := by
  ext ⟨r, i⟩ ⟨c, j⟩
  rcases r with α | u <;> rcases c with β | v <;> by_cases hij : i = j
  · subst hij
    simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def,
      pairwiseModeBlock_def]; ring
  · simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, pairwiseMSENodeBlock_def,
      Matrix.blockDiagonal_apply, hij]
  · subst hij; simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, pairwiseModeBlock_def]
  · simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, Matrix.blockDiagonal_apply, hij]
  · subst hij; simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, pairwiseModeBlock_def]; ring
  · simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, Matrix.blockDiagonal_apply, hij]
  · subst hij; simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, pairwiseModeBlock_def,
      Fin.eq_zero u, Fin.eq_zero v]
  · simp [pairwiseModeProdEquiv, pairwiseMSEBlock_def, Matrix.blockDiagonal_apply, hij]

/-- Complete decoupling of the MSE characteristic polynomial whenever `L₂Tilde = diagonal μ₂`. -/
theorem pairwiseMSEBlock_charpoly_of_diagonal [Fintype V] [DecidableEq V] (μ₁ μ₂ : V → ℝ) :
    (pairwiseMSEBlock σ₁ σ₂ r₁ r₂ ε h₀ μ₁ (Matrix.diagonal μ₂)
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
      ∏ i : V, (pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ (μ₁ i) (μ₂ i)
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly := by
  rw [← Matrix.charpoly_reindex (pairwiseModeProdEquiv V d),
    pairwiseMSEBlock_eq_blockDiagonal_of_diagonal, charpoly_blockDiagonal]

/-- Scalar-multiple decoupling (`L₂ = ν • L₁`) of `pairwiseMasterBlock`. -/
theorem pairwiseMasterBlock_charpoly_scalar_multiple [Fintype V] [DecidableEq V] (ν : ℝ)
    {L₁ L₂ U : Matrix V V ℝ} {μ₁ : V → ℝ} (hL₂ : L₂ = ν • L₁)
    (hUU : Uᵀ * U = 1) (hUU' : U * Uᵀ = 1) (hL₁U : Uᵀ * L₁ * U = Matrix.diagonal μ₁) :
    (pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
      ∏ i : V, (pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ (μ₁ i) (ν * μ₁ i)
        Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly := by
  have hL₂U : Uᵀ * L₂ * U = Matrix.diagonal (fun i ↦ ν * μ₁ i) := by
    rw [hL₂, Matrix.mul_smul, Matrix.smul_mul, hL₁U]; ext i j; simp [Matrix.diagonal_apply]
  rw [pairwiseMasterBlock_charpoly_eq_mse σ₁ σ₂ r₁ r₂ ε h₀ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂
    g₁ss Dh0 hUU hUU' hL₁U, hL₂U, pairwiseMSEBlock_charpoly_of_diagonal]

/-- Commuting symmetric Laplacians admit a simultaneous orthogonal eigenbasis decoupling the
master characteristic polynomial into `N` independent `(d + 1) × (d + 1)` mode polynomials. -/
theorem pairwiseMasterBlock_charpoly_commuting [Fintype V] [DecidableEq V]
    {L₁ L₂ : Matrix V V ℝ} (hL₁ : L₁.IsSymm) (hL₂ : L₂.IsSymm) (hcomm : L₁ * L₂ = L₂ * L₁) :
    ∃ μ₁ μ₂ : V → ℝ,
      (pairwiseMasterBlock σ₁ σ₂ r₁ r₂ ε h₀ L₁ L₂
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly =
        ∏ i : V, (pairwiseModeBlock σ₁ σ₂ r₁ r₂ ε h₀ (μ₁ i) (μ₂ i)
          Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂ g₁ss Dh0).charpoly := by
  obtain ⟨U, μ₁, μ₂, hUU, hUU', hL₁U, hL₂U⟩ := exists_simultaneous_orthogonal_diag hL₁ hL₂ hcomm
  refine ⟨μ₁, μ₂, ?_⟩
  rw [pairwiseMasterBlock_charpoly_eq_mse σ₁ σ₂ r₁ r₂ ε h₀ Df D₁g₁ D₂g₁ D₁g₂ D₂g₂ D₃g₂
    g₁ss Dh0 hUU hUU' hL₁U, hL₂U, pairwiseMSEBlock_charpoly_of_diagonal]

end DecouplingTheorems

/-- Every vector `v` with `∑ j, v j = 0` is an eigenvector of the all-to-all pairwise Laplacian
with eigenvalue `N = |V|`. -/
theorem allToAllAdj_laplacian_transverse_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (v : V → ℝ) (hv : ∑ j, v j = 0) :
    (pairwiseLaplacian (allToAllAdj V)).mulVec v = (Fintype.card V : ℝ) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pairwiseLaplacian_apply_diag,
    allToAllAdj_regular i]
  have hrest : ∑ j ∈ Finset.univ.erase i, pairwiseLaplacian (allToAllAdj V) i j * v j =
      -∑ j ∈ Finset.univ.erase i, v j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [pairwiseLaplacian_apply_ne _ hij, allToAllAdj_apply]; simp [hij]
  have herase : ∑ j ∈ Finset.univ.erase i, v j = -v i := by
    have hs := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    rw [hv] at hs; linarith
  rw [hrest, herase]; ring

end OrthogonalProjectionAndMSE

end

end Papers.arxiv_2408_12235
