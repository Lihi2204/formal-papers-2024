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
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Non-invasive Couplings on Arbitrary Higher-Order Adaptive Networks

Formalization of Appendix A (`arXiv:2408.12235v1`, `CarlettiEtAl.tex`, lines 498–612):
synchronization under non-invasive couplings `g₁ s s = 0` and `g₂ s s s = 0` on arbitrary
(possibly non-regular) pairwise and three-body interaction topologies.

## Main declarations

- `noninvSyncWeight1`, `noninvSyncWeight2`: synchronous weights `-a₁ i j * h₁(0)` and
  `-a₂ i j p * h₂(0)`.
- `pairwiseAdaptive_sync_sol_noninvasive`, `fullAdaptive_sync_sol_noninvasive`: global
  synchronization without regular degrees for arbitrary `k₂` and `ε₁, ε₂`.
- `noninvasive_pairwise_total_deriv_zero`, `noninvasive_triadic_total_deriv_zero`: chain-rule
  identities `D₁g₁ + D₂g₁ = 0` and `D₁g₂ + D₂g₂ + D₃g₂ = 0`.
- `pairwiseNoninvStateBlock`, `pairwiseNoninvasiveVariationalMatrix`,
  `pairwiseAdaptive_hasFDerivAt_noninvasive`, `pairwiseNoninvasiveVariationalMatrix_charpoly`,
  `fullNoninvStateBlock`, `fullNoninvasiveVariationalMatrix`,
  `fullAdaptive_hasFDerivAt_noninvasive`, `fullNoninvasiveVariationalMatrix_charpoly`.
- `pairwiseNoninvProjectedBlock`, `fullNoninvProjectedBlock`, parallel/transverse split,
  proportional/commuting decoupling, and `exists_simultaneous_orth_diag_const_col`.

## Source correspondence

- `CarlettiEtAl.tex`, Appendix A (lines 498–612), Eqs. (A1)–(A11).

## Formalization Notes

- In `CarlettiEtAl.tex`, line 601, "`N^3` numbers of `ε₂` eigenvalues" omits the minus sign on
  `-ε₂` (cf. `-ε₂ I_{N³}` on line 588 and `ε₂ > 0` on line 602); the exact characteristic
  polynomial factor is `(X + C ε₂) ^ N³` (`fullNoninvasiveVariationalMatrix_charpoly`).
-/

public section

namespace Papers.arxiv_2408_12235

open scoped Matrix BigOperators Kronecker

section SynchronousNoninvasive

/-- Synchronous pairwise link weights `k⁽¹⁾ₛ (i, j) = -a₁ i j * h₀` (Eqs. (A1b), (A6b)). -/
def noninvSyncWeight1 {V : Type*} (a₁ : Matrix V V ℝ) (h₀ : ℝ) : V × V → ℝ :=
  fun ij ↦ -a₁ ij.1 ij.2 * h₀

theorem noninvSyncWeight1_def {V : Type*} (a₁ : Matrix V V ℝ) (h₀ : ℝ) :
    noninvSyncWeight1 a₁ h₀ = fun ij ↦ -a₁ ij.1 ij.2 * h₀ := by rfl

@[simp]
theorem noninvSyncWeight1_apply {V : Type*} (a₁ : Matrix V V ℝ) (h₀ : ℝ) (i j : V) :
    noninvSyncWeight1 a₁ h₀ (i, j) = -a₁ i j * h₀ := by rfl

/-- Synchronous triadic weights `k⁽²⁾ₛ (i, j, p) = -a₂ i j p * h₂₀` (Eq. (A6c)). -/
def noninvSyncWeight2 {V : Type*} (a₂ : V → V → V → ℝ) (h₂₀ : ℝ) : V × V × V → ℝ :=
  fun ijp ↦ -a₂ ijp.1 ijp.2.1 ijp.2.2 * h₂₀

theorem noninvSyncWeight2_def {V : Type*} (a₂ : V → V → V → ℝ) (h₂₀ : ℝ) :
    noninvSyncWeight2 a₂ h₂₀ = fun ijp ↦ -a₂ ijp.1 ijp.2.1 ijp.2.2 * h₂₀ := by rfl

@[simp]
theorem noninvSyncWeight2_apply {V : Type*} (a₂ : V → V → V → ℝ) (h₂₀ : ℝ) (i j p : V) :
    noninvSyncWeight2 a₂ h₂₀ (i, j, p) = -a₂ i j p * h₂₀ := by rfl

/-- Adaptive pairwise weight RHS `-ε * (k₁ (i, j) + a₁ i j * h (x i - x j))` (Eq. (2)). -/
def noninvPairwiseWeightRHS {V E : Type*} [Sub E] (ε : ℝ) (a₁ : Matrix V V ℝ) (h : E → ℝ)
    (x : V → E) (k₁ : V × V → ℝ) (ij : V × V) : ℝ :=
  -ε * (k₁ ij + a₁ ij.1 ij.2 * h (x ij.1 - x ij.2))

theorem noninvPairwiseWeightRHS_def {V E : Type*} [Sub E] (ε : ℝ) (a₁ : Matrix V V ℝ)
    (h : E → ℝ) (x : V → E) (k₁ : V × V → ℝ) (ij : V × V) :
    noninvPairwiseWeightRHS ε a₁ h x k₁ ij =
      -ε * (k₁ ij + a₁ ij.1 ij.2 * h (x ij.1 - x ij.2)) := by rfl

/-- Adaptive triadic weight RHS `-ε₂ * (k₂ (i, j, p) + a₂ i j p * h₂ (2•x i - x j - x p))`. -/
def noninvFullWeight2RHS {V E : Type*} [AddCommGroup E] [Module ℝ E] (ε₂ : ℝ)
    (a₂ : V → V → V → ℝ) (h₂ : E → ℝ) (x : V → E) (k₂ : V × V × V → ℝ) (ijp : V × V × V) : ℝ :=
  -ε₂ * (k₂ ijp + a₂ ijp.1 ijp.2.1 ijp.2.2 * h₂ ((2 : ℝ) • x ijp.1 - x ijp.2.1 - x ijp.2.2))

theorem noninvFullWeight2RHS_def {V E : Type*} [AddCommGroup E] [Module ℝ E] (ε₂ : ℝ)
    (a₂ : V → V → V → ℝ) (h₂ : E → ℝ) (x : V → E) (k₂ : V × V × V → ℝ) (ijp : V × V × V) :
    noninvFullWeight2RHS ε₂ a₂ h₂ x k₂ ijp = -ε₂ * (k₂ ijp + a₂ ijp.1 ijp.2.1 ijp.2.2 *
      h₂ ((2 : ℝ) • x ijp.1 - x ijp.2.1 - x ijp.2.2)) := by rfl

section ODEModels
variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Node state RHS for adaptive pairwise and triadic networks (Eqs. (1), (18)). -/
def noninvStateRHS (σ₁ σ₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (f : E → E)
    (g₁ : E → E → E) (g₂ : E → E → E → E) (x : V → E) (k₁ : V × V → ℝ)
    (k₂ : V × V × V → ℝ) (i : V) : E :=
  f (x i) - σ₁ • ∑ j : V, (a₁ i j * k₁ (i, j)) • g₁ (x i) (x j)
    - σ₂ • ∑ j : V, ∑ p : V, (a₂ i j p * k₂ (i, j, p)) • g₂ (x i) (x j) (x p)

theorem noninvStateRHS_def (σ₁ σ₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (f : E → E)
    (g₁ : E → E → E) (g₂ : E → E → E → E) (x : V → E) (k₁ : V × V → ℝ)
    (k₂ : V × V × V → ℝ) (i : V) :
    noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ x k₁ k₂ i =
      f (x i) - σ₁ • ∑ j : V, (a₁ i j * k₁ (i, j)) • g₁ (x i) (x j)
        - σ₂ • ∑ j : V, ∑ p : V, (a₂ i j p * k₂ (i, j, p)) • g₂ (x i) (x j) (x p) := by rfl

/-- Solution predicate for the pairwise-adaptive network with static triadic weights `k₂`. -/
def IsNoninvPairwiseSol (σ₁ σ₂ ε : ℝ) (a₁ : Matrix V V ℝ) (a₂ k₂ : V → V → V → ℝ)
    (f : E → E) (g₁ : E → E → E) (g₂ : E → E → E → E) (h : E → ℝ)
    (x : ℝ → V → E) (k₁ : ℝ → V × V → ℝ) : Prop :=
  ∀ t : ℝ, (∀ i, HasDerivAt (fun τ ↦ x τ i) (noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t)
      (fun (i, j, p) ↦ k₂ i j p) i) t) ∧
    (∀ ij, HasDerivAt (fun τ ↦ k₁ τ ij) (noninvPairwiseWeightRHS ε a₁ h (x t) (k₁ t) ij) t)

theorem isNoninvPairwiseSol_def (σ₁ σ₂ ε : ℝ) (a₁ : Matrix V V ℝ) (a₂ k₂ : V → V → V → ℝ)
    (f : E → E) (g₁ : E → E → E) (g₂ : E → E → E → E) (h : E → ℝ)
    (x : ℝ → V → E) (k₁ : ℝ → V × V → ℝ) :
    IsNoninvPairwiseSol σ₁ σ₂ ε a₁ a₂ k₂ f g₁ g₂ h x k₁ = ∀ t : ℝ,
      (∀ i, HasDerivAt (fun τ ↦ x τ i) (noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t)
        (fun (i, j, p) ↦ k₂ i j p) i) t) ∧
      (∀ ij, HasDerivAt (fun τ ↦ k₁ τ ij)
        (noninvPairwiseWeightRHS ε a₁ h (x t) (k₁ t) ij) t) := by rfl

/-- App. A.1 (Eqs. (A1a)–(A1b)): non-invasive couplings give sync for arbitrary `a₁, a₂, k₂`. -/
theorem pairwiseAdaptive_sync_sol_noninvasive (σ₁ σ₂ ε : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ k₂ : V → V → V → ℝ) {f : E → E} {g₁ : E → E → E} {g₂ : E → E → E → E} (h : E → ℝ)
    (hg₁ : IsNoninvasivePairwise g₁) (hg₂ : IsNoninvasiveTriadic g₂)
    {s : ℝ → E} (hs : ∀ t : ℝ, HasDerivAt s (f (s t)) t) :
    IsNoninvPairwiseSol σ₁ σ₂ ε a₁ a₂ k₂ f g₁ g₂ h
      (fun t _ ↦ s t) (fun _ ↦ noninvSyncWeight1 a₁ (h 0)) := by
  intro t; refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
  · simpa [noninvStateRHS, hg₁ (s t), hg₂ (s t)] using hs t
  · simpa [noninvPairwiseWeightRHS] using hasDerivAt_const t _

/-- Solution predicate for the full adaptive higher-order network (Eqs. (18)–(20)). -/
def IsNoninvFullSol (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : E → E) (g₁ : E → E → E) (g₂ : E → E → E → E) (h₁ h₂ : E → ℝ)
    (x : ℝ → V → E) (k₁ : ℝ → V × V → ℝ) (k₂ : ℝ → V × V × V → ℝ) : Prop :=
  ∀ t : ℝ,
    (∀ i, HasDerivAt (fun τ ↦ x τ i)
      (noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t) (k₂ t) i) t) ∧
    (∀ ij, HasDerivAt (fun τ ↦ k₁ τ ij) (noninvPairwiseWeightRHS ε₁ a₁ h₁ (x t) (k₁ t) ij) t) ∧
    (∀ ijp, HasDerivAt (fun τ ↦ k₂ τ ijp) (noninvFullWeight2RHS ε₂ a₂ h₂ (x t) (k₂ t) ijp) t)

theorem isNoninvFullSol_def (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (f : E → E) (g₁ : E → E → E) (g₂ : E → E → E → E) (h₁ h₂ : E → ℝ)
    (x : ℝ → V → E) (k₁ : ℝ → V × V → ℝ) (k₂ : ℝ → V × V × V → ℝ) :
    IsNoninvFullSol σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂ x k₁ k₂ = ∀ t : ℝ,
      (∀ i, HasDerivAt (fun τ ↦ x τ i)
        (noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x t) (k₁ t) (k₂ t) i) t) ∧
      (∀ ij, HasDerivAt (fun τ ↦ k₁ τ ij)
        (noninvPairwiseWeightRHS ε₁ a₁ h₁ (x t) (k₁ t) ij) t) ∧
      (∀ ijp, HasDerivAt (fun τ ↦ k₂ τ ijp)
        (noninvFullWeight2RHS ε₂ a₂ h₂ (x t) (k₂ t) ijp) t) := by rfl

/-- App. A.2 (Eqs. (A6a)–(A6c)): non-invasive couplings give sync for arbitrary `a₁, a₂` and
arbitrary (possibly distinct) `ε₁, ε₂`. -/
theorem fullAdaptive_sync_sol_noninvasive (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) {f : E → E} {g₁ : E → E → E} {g₂ : E → E → E → E} (h₁ h₂ : E → ℝ)
    (hg₁ : IsNoninvasivePairwise g₁) (hg₂ : IsNoninvasiveTriadic g₂)
    {s : ℝ → E} (hs : ∀ t : ℝ, HasDerivAt s (f (s t)) t) :
    IsNoninvFullSol σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂
      (fun t _ ↦ s t) (fun _ ↦ noninvSyncWeight1 a₁ (h₁ 0))
      (fun _ ↦ noninvSyncWeight2 a₂ (h₂ 0)) := by
  intro t; refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j, p⟩ ↦ ?_⟩
  · simpa [noninvStateRHS, hg₁ (s t), hg₂ (s t)] using hs t
  · simpa [noninvPairwiseWeightRHS] using hasDerivAt_const t _
  · have harg : (2 : ℝ) • s t - s t - s t = 0 := by rw [two_smul]; abel
    simpa [noninvFullWeight2RHS, harg] using hasDerivAt_const t _

end ODEModels
end SynchronousNoninvasive

section TotalDerivatives
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chain-rule identity for non-invasive pairwise couplings: `D₁g₁(s, s) + D₂g₁(s, s) = 0`. -/
theorem noninvasive_pairwise_total_deriv_zero {g₁ : E → E → F} {s : E} {Dg₁ : E × E →L[ℝ] F}
    (hg₁ : IsNoninvasivePairwise g₁) (hderiv : HasFDerivAt (Function.uncurry g₁) Dg₁ (s, s)) :
    Dg₁.comp (ContinuousLinearMap.inl ℝ E E) + Dg₁.comp (ContinuousLinearMap.inr ℝ E E) = 0 := by
  have hdiag : HasFDerivAt (fun t : E ↦ g₁ t t)
      (Dg₁.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) s :=
    hderiv.comp (f := fun t : E ↦ (t, t)) s ((hasFDerivAt_id s).prodMk (hasFDerivAt_id s))
  have hzero : HasFDerivAt (fun t : E ↦ g₁ t t) (0 : E →L[ℝ] F) s := by
    have hfn : (fun t : E ↦ g₁ t t) = fun _ ↦ 0 := funext hg₁
    rw [hfn]; exact hasFDerivAt_const (0 : F) s
  ext v
  have hvv : Dg₁ (v, v) = 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
      DFunLike.congr_fun (hdiag.unique hzero) v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, zero_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hvv

/-- Chain-rule identity: `D₁g₂(s, s, s) + D₂g₂(s, s, s) + D₃g₂(s, s, s) = 0`. -/
theorem noninvasive_triadic_total_deriv_zero {g₂ : E → E → E → F} {s : E}
    {Dg₂ : E × E × E →L[ℝ] F} (hg₂ : IsNoninvasiveTriadic g₂)
    (hderiv : HasFDerivAt (fun p : E × E × E ↦ g₂ p.1 p.2.1 p.2.2) Dg₂ (s, s, s)) :
    Dg₂.comp (ContinuousLinearMap.inl ℝ E (E × E))
      + Dg₂.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inl ℝ E E))
      + Dg₂.comp ((ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inr ℝ E E)) =
      0 := by
  have hdiag : HasFDerivAt (fun t : E ↦ g₂ t t t)
      (Dg₂.comp ((ContinuousLinearMap.id ℝ E).prod
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)))) s :=
    hderiv.comp (f := fun t : E ↦ (t, t, t)) s
      ((hasFDerivAt_id s).prodMk ((hasFDerivAt_id s).prodMk (hasFDerivAt_id s)))
  have hzero : HasFDerivAt (fun t : E ↦ g₂ t t t) (0 : E →L[ℝ] F) s := by
    have hfn : (fun t : E ↦ g₂ t t t) = fun _ ↦ 0 := funext hg₂
    rw [hfn]; exact hasFDerivAt_const (0 : F) s
  ext v
  have hvvv : Dg₂ (v, v, v) = 0 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
      DFunLike.congr_fun (hdiag.unique hzero) v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, zero_apply]
  rw [← map_add, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact hvvv

end TotalDerivatives

section VariationalMatrices

/-- Matrix representation of `(Fin d → ℝ) →L[ℝ] (Fin d → ℝ)` in the standard basis. -/
def noninvClmToMatrix {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦ L (Pi.single β 1) α

theorem noninvClmToMatrix_def {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    noninvClmToMatrix L = Matrix.of fun α β ↦ L (Pi.single β 1) α := by rfl

@[simp]
theorem noninvClmToMatrix_mulVec {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (v : Fin d → ℝ) :
    noninvClmToMatrix L *ᵥ v = L v := by
  ext α
  have hv : v = ∑ β : Fin d, v β • Pi.single β (1 : ℝ) := by
    ext γ; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec, dotProduct, noninvClmToMatrix, Matrix.of_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `1 × d` (`Unit × Fin d`) row matrix of `(Fin d → ℝ) →L[ℝ] ℝ` in the standard basis. -/
def noninvRowClmToMatrix {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) : Matrix Unit (Fin d) ℝ :=
  Matrix.of fun _ β ↦ L (Pi.single β 1)

theorem noninvRowClmToMatrix_def {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) :
    noninvRowClmToMatrix L = Matrix.of fun _ β ↦ L (Pi.single β 1) := by rfl

@[simp]
theorem noninvRowClmToMatrix_mulVec {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    (noninvRowClmToMatrix L *ᵥ v) () = L v := by
  have hv : v = ∑ β : Fin d, v β • Pi.single β (1 : ℝ) := by
    ext γ; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [Matrix.mulVec, dotProduct, noninvRowClmToMatrix, Matrix.of_apply, map_sum, map_smul,
    smul_eq_mul, mul_comm]

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- State block `S` for pairwise adaptation with non-invasive couplings (Eq. (A4), line 540). -/
def pairwiseNoninvStateBlock (σ₁ σ₂ h₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ Df - (σ₁ * h₀) • (pairwiseLaplacian a₁ ⊗ₖ D₂g₁)
    + σ₂ • (triadicLaplacian a₂ ⊗ₖ Dsg₂)

theorem pairwiseNoninvStateBlock_def (σ₁ σ₂ h₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) :
    pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂ = (1 : Matrix V V ℝ) ⊗ₖ Df
      - (σ₁ * h₀) • (pairwiseLaplacian a₁ ⊗ₖ D₂g₁) + σ₂ • (triadicLaplacian a₂ ⊗ₖ Dsg₂) := by rfl

/-- Block lower-triangular variational matrix for pairwise adaptation (Eq. (A4), lines 528–531). -/
def pairwiseNoninvasiveVariationalMatrix (σ₁ σ₂ ε h₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ)
    (Dh₀ : Matrix Unit (Fin d) ℝ) : Matrix ((V × Fin d) ⊕ (V × V)) ((V × Fin d) ⊕ (V × V)) ℝ :=
  Matrix.fromBlocks (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂) 0
    ((-ε) • ((pairwiseDiffC a₁ ⊗ₖ Dh₀).submatrix (fun ij ↦ (ij, ())) id))
    ((-ε) • (1 : Matrix (V × V) (V × V) ℝ))

theorem pairwiseNoninvasiveVariationalMatrix_def (σ₁ σ₂ ε h₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ)
    (Dh₀ : Matrix Unit (Fin d) ℝ) :
    pairwiseNoninvasiveVariationalMatrix σ₁ σ₂ ε h₀ a₁ a₂ Df D₂g₁ Dsg₂ Dh₀ =
      Matrix.fromBlocks (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂) 0
        ((-ε) • ((pairwiseDiffC a₁ ⊗ₖ Dh₀).submatrix (fun ij ↦ (ij, ())) id))
        ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) := by rfl

/-- State block `S₂` for full adaptation with non-invasive couplings (Eq. (A11), lines 598–599). -/
def fullNoninvStateBlock (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ Df - (σ₁ * h₁₀) • (pairwiseLaplacian a₁ ⊗ₖ D₂g₁)
    - (σ₂ * h₂₀) • (triadicLaplacian a₂ ⊗ₖ Dsg₂)

theorem fullNoninvStateBlock_def (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) :
    fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ = (1 : Matrix V V ℝ) ⊗ₖ Df
      - (σ₁ * h₁₀) • (pairwiseLaplacian a₁ ⊗ₖ D₂g₁)
      - (σ₂ * h₂₀) • (triadicLaplacian a₂ ⊗ₖ Dsg₂) := by rfl

/-- Block lower-triangular variational matrix for full adaptation with arbitrary `ε₁, ε₂`
(Eq. (A10), lines 585–589). -/
def fullNoninvasiveVariationalMatrix (σ₁ σ₂ ε₁ ε₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ)
    (Dh₁₀ Dh₂₀ : Matrix Unit (Fin d) ℝ) :
    Matrix ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V)))
      ((V × Fin d) ⊕ ((V × V) ⊕ (V × V × V))) ℝ :=
  Matrix.fromBlocks (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂) 0
    (Matrix.fromRows
      ((-ε₁) • ((pairwiseDiffC a₁ ⊗ₖ Dh₁₀).submatrix (fun ij ↦ (ij, ())) id))
      ((-ε₂) • ((triadicDiffC a₂ ⊗ₖ Dh₂₀).submatrix (fun ijp ↦ (ijp, ())) id)))
    (Matrix.fromBlocks ((-ε₁) • (1 : Matrix (V × V) (V × V) ℝ)) 0 0
      ((-ε₂) • (1 : Matrix (V × V × V) (V × V × V) ℝ)))

theorem fullNoninvasiveVariationalMatrix_def (σ₁ σ₂ ε₁ ε₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ)
    (Dh₁₀ Dh₂₀ : Matrix Unit (Fin d) ℝ) :
    fullNoninvasiveVariationalMatrix σ₁ σ₂ ε₁ ε₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ Dh₁₀ Dh₂₀ =
      Matrix.fromBlocks (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂) 0
        (Matrix.fromRows
          ((-ε₁) • ((pairwiseDiffC a₁ ⊗ₖ Dh₁₀).submatrix (fun ij ↦ (ij, ())) id))
          ((-ε₂) • ((triadicDiffC a₂ ⊗ₖ Dh₂₀).submatrix (fun ijp ↦ (ijp, ())) id)))
        (Matrix.fromBlocks ((-ε₁) • (1 : Matrix (V × V) (V × V) ℝ)) 0 0
          ((-ε₂) • (1 : Matrix (V × V × V) (V × V × V) ℝ))) := by rfl

omit [DecidableEq V] in
private lemma kronecker_mulVec_uncurry (L : Matrix V V ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (ξ : V → Fin d → ℝ) (i : V) (α : Fin d) :
    ((L ⊗ₖ A) *ᵥ Function.uncurry ξ) (i, α) = (∑ j : V, L i j • (A *ᵥ ξ j)) α := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Function.uncurry_apply_pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

private lemma noninvCoupled_mulVec (c₁ c₂ : ℝ) (L₁ L₂ : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (ξ : V → Fin d → ℝ) (i : V) :
    (fun α ↦ (((1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (L₁ ⊗ₖ D₂g₁) + c₂ • (L₂ ⊗ₖ Dsg₂)) *ᵥ
      Function.uncurry ξ) (i, α)) =
      Df *ᵥ ξ i + c₁ • ∑ j : V, L₁ i j • (D₂g₁ *ᵥ ξ j)
        + c₂ • ∑ j : V, L₂ i j • (Dsg₂ *ᵥ ξ j) := by
  ext α
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    kronecker_mulVec_uncurry, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem pairwiseNoninvStateBlock_mulVec (σ₁ σ₂ h₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (ξ : V → Fin d → ℝ) (i : V) :
    (fun α ↦ (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂ *ᵥ
      Function.uncurry ξ) (i, α)) =
      Df *ᵥ ξ i - (σ₁ * h₀) • ∑ j : V, pairwiseLaplacian a₁ i j • (D₂g₁ *ᵥ ξ j)
        + σ₂ • ∑ j : V, triadicLaplacian a₂ i j • (Dsg₂ *ᵥ ξ j) := by
  simpa only [pairwiseNoninvStateBlock_def, sub_eq_add_neg, neg_smul] using
    noninvCoupled_mulVec (-(σ₁ * h₀)) σ₂ (pairwiseLaplacian a₁) (triadicLaplacian a₂)
      Df D₂g₁ Dsg₂ ξ i

theorem fullNoninvStateBlock_mulVec (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (ξ : V → Fin d → ℝ) (i : V) :
    (fun α ↦ (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ *ᵥ
      Function.uncurry ξ) (i, α)) =
      Df *ᵥ ξ i - (σ₁ * h₁₀) • ∑ j : V, pairwiseLaplacian a₁ i j • (D₂g₁ *ᵥ ξ j)
        - (σ₂ * h₂₀) • ∑ j : V, triadicLaplacian a₂ i j • (Dsg₂ *ᵥ ξ j) := by
  simpa only [fullNoninvStateBlock_def, sub_eq_add_neg, neg_smul] using
    noninvCoupled_mulVec (-(σ₁ * h₁₀)) (-(σ₂ * h₂₀))
      (pairwiseLaplacian a₁) (triadicLaplacian a₂) Df D₂g₁ Dsg₂ ξ i

private lemma edgeAdapt_mulVec (ε : ℝ) (a₁ : Matrix V V ℝ) (Dh₀ : Matrix Unit (Fin d) ℝ)
    (ξ : V → Fin d → ℝ) (i j : V) :
    (((-ε) • ((pairwiseDiffC a₁ ⊗ₖ Dh₀).submatrix (fun ij ↦ (ij, ())) id)) *ᵥ
      Function.uncurry ξ) (i, j) = -ε * a₁ i j * (Dh₀ *ᵥ (ξ i - ξ j)) () := by
  have hsum : (((-ε) • ((pairwiseDiffC a₁ ⊗ₖ Dh₀).submatrix (fun ij ↦ (ij, ())) id)) *ᵥ
      Function.uncurry ξ) (i, j) =
      -ε * (pairwiseDiffC a₁).mulVec (fun k ↦ (Dh₀ *ᵥ ξ k) ()) (i, j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Function.uncurry_apply_pair, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsum, pairwiseDiffC_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

private lemma triadAdapt_mulVec (ε₂ : ℝ) (a₂ : V → V → V → ℝ) (Dh₂₀ : Matrix Unit (Fin d) ℝ)
    (ξ : V → Fin d → ℝ) (i j p : V) :
    (((-ε₂) • ((triadicDiffC a₂ ⊗ₖ Dh₂₀).submatrix (fun ijp ↦ (ijp, ())) id)) *ᵥ
      Function.uncurry ξ) (i, j, p) =
      -ε₂ * a₂ i j p * (Dh₂₀ *ᵥ ((2 : ℝ) • ξ i - ξ j - ξ p)) () := by
  have hsum : (((-ε₂) • ((triadicDiffC a₂ ⊗ₖ Dh₂₀).submatrix (fun ijp ↦ (ijp, ())) id)) *ᵥ
      Function.uncurry ξ) (i, j, p) =
      -ε₂ * (triadicDiffC a₂).mulVec (fun m ↦ (Dh₂₀ *ᵥ ξ m) ()) (i, j, p) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.submatrix_apply, id_eq,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Function.uncurry_apply_pair, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsum, triadicDiffC_mulVec]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma pairwiseCoupling_hasFDerivAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a₁ : Matrix V V ℝ) (ha₁ : IsBinaryPairwiseAdj a₁)
    (g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (hg₁_noninv : IsNoninvasivePairwise g₁)
    (s : Fin d → ℝ) (c : ℝ) (Dg₁L : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hg₁ : HasFDerivAt (Function.uncurry g₁) Dg₁L (s, s))
    (x : Z → V → Fin d → ℝ) (k₁ : Z → V × V → ℝ) (z₀ : Z)
    (hx0 : x z₀ = fun _ ↦ s) (hk0 : ∀ i j, k₁ z₀ (i, j) = -a₁ i j * c)
    (x' : V → Z →L[ℝ] (Fin d → ℝ)) (k' : V × V → Z →L[ℝ] ℝ)
    (hx : ∀ i, HasFDerivAt (fun z ↦ x z i) (x' i) z₀)
    (hk : ∀ ij, HasFDerivAt (fun z ↦ k₁ z ij) (k' ij) z₀) (i : V) :
    HasFDerivAt (fun z ↦ ∑ j : V, (a₁ i j * k₁ z (i, j)) • g₁ (x z i) (x z j))
      (c • ∑ j : V, pairwiseLaplacian a₁ i j •
        ((Dg₁L.comp (ContinuousLinearMap.inr ℝ _ _)).comp (x' j))) z₀ := by
  let D₁ := Dg₁L.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ))
  let D₂ := Dg₁L.comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
  have hD₁ : D₁ = -D₂ :=
    eq_neg_of_add_eq_zero_left (noninvasive_pairwise_total_deriv_zero hg₁_noninv hg₁)
  have hsum : HasFDerivAt (fun z ↦ ∑ j : V, (a₁ i j * k₁ z (i, j)) • g₁ (x z i) (x z j))
      (∑ j : V, (a₁ i j * k₁ z₀ (i, j)) • (D₁.comp (x' i) + D₂.comp (x' j))) z₀ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hg' : HasFDerivAt (Function.uncurry g₁) Dg₁L (x z₀ i, x z₀ j) := by simpa [hx0] using hg₁
    have hgp : HasFDerivAt (fun z ↦ g₁ (x z i) (x z j)) (D₁.comp (x' i) + D₂.comp (x' j)) z₀ := by
      convert hg'.comp z₀ ((hx i).prodMk (hx j)) using 1
      · rfl
      · ext v α
        change Dg₁L (x' i v, 0) α + Dg₁L (0, x' j v) α = Dg₁L (x' i v, x' j v) α
        rw [← Pi.add_apply, ← map_add]; simp
    convert ((hk (i, j)).const_smul (a₁ i j)).fun_smul hgp using 1; simp [hx0, hg₁_noninv s]
  convert hsum using 1; ext v α
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, add_apply,
    Pi.add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hterm : ∀ j : V, (a₁ i j * k₁ z₀ (i, j)) * (D₁ (x' i v) α + D₂ (x' j v) α) =
      c * (a₁ i j * (D₂ (x' i v) α - D₂ (x' j v) α)) := fun j ↦ by
    have hsq : a₁ i j * k₁ z₀ (i, j) = -c * a₁ i j := by
      calc a₁ i j * k₁ z₀ (i, j) = -(a₁ i j * a₁ i j) * c := by rw [hk0 i j]; ring
        _ = -c * a₁ i j := by rw [ha₁.sq_eq i j]; ring
    rw [hsq, hD₁, neg_apply, Pi.neg_apply]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]; congr 1
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha₁.diag_zero i, zero_mul, zero_add]
  have hrest : ∑ j ∈ Finset.univ.erase i, a₁ i j * (D₂ (x' i v) α - D₂ (x' j v) α) =
      (∑ j, a₁ i j) * D₂ (x' i v) α - ∑ j ∈ Finset.univ.erase i, a₁ i j * D₂ (x' j v) α := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ha₁.diag_zero i, zero_add]
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), pairwiseLaplacian_apply_diag,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [pairwiseLaplacian_apply_ne _ (Finset.ne_of_mem_erase hj).symm, neg_mul]; rfl

private lemma triadicCoupling_hasFDerivAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a₂ : V → V → V → ℝ) (ha₂ : IsSymmetricBinaryTriad a₂)
    (g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hg₂_noninv : IsNoninvasiveTriadic g₂) (s : Fin d → ℝ) (c : ℝ)
    (Dg₂L : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hg₂ : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ g₂ p.1 p.2.1 p.2.2)
      Dg₂L (s, s, s))
    (x : Z → V → Fin d → ℝ) (k₂ : Z → V × V × V → ℝ) (z₀ : Z)
    (hx0 : x z₀ = fun _ ↦ s) (hk0 : ∀ i j p, a₂ i j p * k₂ z₀ (i, j, p) = a₂ i j p * c)
    (x' : V → Z →L[ℝ] (Fin d → ℝ)) (k' : V × V × V → Z →L[ℝ] ℝ)
    (hx : ∀ i, HasFDerivAt (fun z ↦ x z i) (x' i) z₀)
    (hk : ∀ ijp, HasFDerivAt (fun z ↦ k₂ z ijp) (k' ijp) z₀) (i : V) :
    HasFDerivAt
      (fun z ↦ ∑ j : V, ∑ p : V, (a₂ i j p * k₂ z (i, j, p)) • g₂ (x z i) (x z j) (x z p))
      ((-c) • ∑ j : V, triadicLaplacian a₂ i j •
        ((Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) +
          Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
            (ContinuousLinearMap.inr ℝ _ _))).comp (x' j))) z₀ := by
  let D₁ := Dg₂L.comp (ContinuousLinearMap.inl ℝ (Fin d → ℝ) ((Fin d → ℝ) × (Fin d → ℝ)))
  let D₂ := Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
  let D₃ := Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
  have hD₁ : D₁ = -(D₂ + D₃) := eq_neg_of_add_eq_zero_left
    (by simpa [add_assoc] using noninvasive_triadic_total_deriv_zero hg₂_noninv hg₂)
  have hsum : HasFDerivAt
      (fun z ↦ ∑ j : V, ∑ p : V, (a₂ i j p * k₂ z (i, j, p)) • g₂ (x z i) (x z j) (x z p))
      (∑ j : V, ∑ p : V, (a₂ i j p * k₂ z₀ (i, j, p)) •
        (D₁.comp (x' i) + D₂.comp (x' j) + D₃.comp (x' p))) z₀ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun p _ ↦ ?_
    have hg' : HasFDerivAt
        (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ g₂ q.1 q.2.1 q.2.2)
        Dg₂L (x z₀ i, x z₀ j, x z₀ p) := by simpa [hx0] using hg₂
    have htr : HasFDerivAt (fun z ↦ g₂ (x z i) (x z j) (x z p))
        (D₁.comp (x' i) + D₂.comp (x' j) + D₃.comp (x' p)) z₀ := by
      convert hg'.comp z₀ ((hx i).prodMk ((hx j).prodMk (hx p))) using 1
      · rfl
      · ext v α
        change Dg₂L (x' i v, 0, 0) α + Dg₂L (0, x' j v, 0) α + Dg₂L (0, 0, x' p v) α =
          Dg₂L (x' i v, x' j v, x' p v) α
        rw [show (x' i v, x' j v, x' p v) = (x' i v, 0, 0) + ((0, x' j v, 0) +
          (0, 0, x' p v)) by simp, map_add, map_add]
        simp only [add_assoc, Pi.add_apply]
    convert ((hk (i, j, p)).const_smul (a₂ i j p)).fun_smul htr using 1
    simp [hx0, hg₂_noninv s]
  convert hsum using 1; ext v α
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, add_apply,
    Pi.add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hterm : ∀ j p : V, (a₂ i j p * k₂ z₀ (i, j, p)) *
      (D₁ (x' i v) α + D₂ (x' j v) α + D₃ (x' p v) α) = (-c) * (a₂ i j p *
        ((D₂ (x' i v) α + D₃ (x' i v) α) - (D₂ (x' j v) α + D₃ (x' p v) α))) := fun j p ↦ by
    rw [hk0 i j p, hD₁, neg_apply, add_apply, Pi.neg_apply, Pi.add_apply]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ hterm j p]
  simp_rw [← Finset.mul_sum]
  congr 1
  have hs1 : ∑ j : V, ∑ p : V, a₂ i j p * (D₂ (x' i v) α + D₃ (x' i v) α) =
      triadicLaplacian a₂ i i * (D₂ (x' i v) α + D₃ (x' i v) α) := by
    simp_rw [← Finset.sum_mul, triadicLaplacian_apply_diag]
  have hs2 : ∑ j : V, ∑ p : V, a₂ i j p * D₂ (x' j v) α =
      ∑ j ∈ Finset.univ.erase i, (∑ p : V, a₂ i j p) * D₂ (x' j v) α := by
    have hz : ∑ p : V, a₂ i i p = 0 := Finset.sum_eq_zero fun p _ ↦ ha₂.zero_of_eq_left i p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.sum_mul, hz, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  have hs3 : ∑ j : V, ∑ p : V, a₂ i j p * D₃ (x' p v) α =
      ∑ j ∈ Finset.univ.erase i, (∑ p : V, a₂ i j p) * D₃ (x' j v) α := by
    rw [Finset.sum_comm]
    have hz : ∑ j : V, a₂ i j i = 0 := Finset.sum_eq_zero fun j _ ↦ ha₂.zero_of_eq_mid i j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.sum_mul, hz, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun p _ ↦ ha₂.swap_right i p j
  have hsplit : ∀ j p : V, a₂ i j p * ((D₂ (x' i v) α + D₃ (x' i v) α) -
      (D₂ (x' j v) α + D₃ (x' p v) α)) = a₂ i j p * (D₂ (x' i v) α + D₃ (x' i v) α) -
        a₂ i j p * D₂ (x' j v) α - a₂ i j p * D₃ (x' p v) α := fun j p ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, hs1, hs2, hs3]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_sub, ← Finset.sum_add_distrib,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [triadicLaplacian_apply_ne _ (Finset.ne_of_mem_erase hj).symm]
    dsimp only [D₂, D₃]
    simp only [ContinuousLinearMap.comp_apply]
    ring

private lemma noninvStateRHS_hasFDerivAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (σ₁ σ₂ c₁ c₂ : ℝ) {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hg₁_noninv : IsNoninvasivePairwise g₁) (hg₂_noninv : IsNoninvasiveTriadic g₂)
    {s : Fin d → ℝ} {DfL : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₁L : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₂L : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hf : HasFDerivAt f DfL s) (hg₁ : HasFDerivAt (Function.uncurry g₁) Dg₁L (s, s))
    (hg₂ : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ g₂ p.1 p.2.1 p.2.2)
      Dg₂L (s, s, s)) (x : Z → V → Fin d → ℝ) (k₁ : Z → V × V → ℝ) (k₂ : Z → V × V × V → ℝ)
    (z₀ : Z) (hx0 : x z₀ = fun _ ↦ s) (hk₁0 : ∀ i j, k₁ z₀ (i, j) = -a₁ i j * c₁)
    (hk₂0 : ∀ i j p, a₂ i j p * k₂ z₀ (i, j, p) = a₂ i j p * c₂)
    (x' : V → Z →L[ℝ] (Fin d → ℝ)) (k₁' : V × V → Z →L[ℝ] ℝ) (k₂' : V × V × V → Z →L[ℝ] ℝ)
    (hx : ∀ i, HasFDerivAt (fun z ↦ x z i) (x' i) z₀)
    (hk₁ : ∀ ij, HasFDerivAt (fun z ↦ k₁ z ij) (k₁' ij) z₀)
    (hk₂ : ∀ ijp, HasFDerivAt (fun z ↦ k₂ z ijp) (k₂' ijp) z₀) (i : V) :
    HasFDerivAt (fun z ↦ noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ (x z) (k₁ z) (k₂ z) i)
      (DfL.comp (x' i)
        - (σ₁ * c₁) • ∑ j : V, pairwiseLaplacian a₁ i j •
            ((Dg₁L.comp (ContinuousLinearMap.inr ℝ _ _)).comp (x' j))
        + (σ₂ * c₂) • ∑ j : V, triadicLaplacian a₂ i j •
            ((Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) +
              Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
                (ContinuousLinearMap.inr ℝ _ _))).comp (x' j))) z₀ := by
  have hf' : HasFDerivAt f DfL (x z₀ i) := by simpa [hx0] using hf
  have h1 := hf'.comp z₀ (hx i)
  have h2 := (pairwiseCoupling_hasFDerivAt a₁ ha₁ g₁ hg₁_noninv s c₁ Dg₁L hg₁ x k₁ z₀ hx0 hk₁0
    x' k₁' hx hk₁ i).const_smul σ₁
  have h3 := (triadicCoupling_hasFDerivAt a₂ ha₂ g₂ hg₂_noninv s c₂ Dg₂L hg₂ x k₂ z₀ hx0 hk₂0
    x' k₂' hx hk₂ i).const_smul σ₂
  convert (h1.sub h2).sub h3 using 1
  · ext z α; simp [noninvStateRHS_def, sub_eq_add_neg]
  · ext z; simp; ring

omit [Fintype V] [DecidableEq V] in
private lemma noninvPairwiseWeightRHS_hasFDerivAt {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (ε : ℝ) (a₁ : Matrix V V ℝ) {h : (Fin d → ℝ) → ℝ} {s : Fin d → ℝ}
    {DhL : (Fin d → ℝ) →L[ℝ] ℝ} (hh : HasFDerivAt h DhL 0)
    (x : Z → V → Fin d → ℝ) (k₁ : Z → V × V → ℝ) (z₀ : Z) (hx0 : x z₀ = fun _ ↦ s)
    (x' : V → Z →L[ℝ] (Fin d → ℝ)) (k₁' : V × V → Z →L[ℝ] ℝ)
    (hx : ∀ i, HasFDerivAt (fun z ↦ x z i) (x' i) z₀)
    (hk₁ : ∀ ij, HasFDerivAt (fun z ↦ k₁ z ij) (k₁' ij) z₀) (ij : V × V) :
    HasFDerivAt (fun z ↦ noninvPairwiseWeightRHS ε a₁ h (x z) (k₁ z) ij)
      ((-ε) • (k₁' ij + (a₁ ij.1 ij.2) • DhL.comp (x' ij.1 - x' ij.2))) z₀ := by
  have hh' : HasFDerivAt h DhL (x z₀ ij.1 - x z₀ ij.2) := by simpa [hx0] using hh
  convert ((hk₁ ij).add ((hh'.comp z₀ ((hx ij.1).sub (hx ij.2))).const_smul
    (a₁ ij.1 ij.2))).const_smul (-ε) using 1
  ext z; simp [noninvPairwiseWeightRHS_def]

/-- App. A.1 (`CarlettiEtAl.tex`, Eqs. (A2)–(A4)): exact Fréchet derivative of the pairwise
adaptive system at `(fun _ ↦ s, noninvSyncWeight1 a₁ (h 0))`. -/
theorem pairwiseAdaptive_hasFDerivAt_noninvasive (σ₁ σ₂ ε : ℝ) {a₁ : Matrix V V ℝ}
    {a₂ : V → V → V → ℝ} (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} {h : (Fin d → ℝ) → ℝ}
    (hg₁_noninv : IsNoninvasivePairwise g₁) (hg₂_noninv : IsNoninvasiveTriadic g₂)
    {s : Fin d → ℝ} {DfL : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₁L : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₂L : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {DhL : (Fin d → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f DfL s)
    (hg₁ : HasFDerivAt (Function.uncurry g₁) Dg₁L (s, s))
    (hg₂ : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ g₂ p.1 p.2.1 p.2.2)
      Dg₂L (s, s, s)) (hh : HasFDerivAt h DhL 0) :
    ∃ L : ((V → Fin d → ℝ) × (V × V → ℝ)) →L[ℝ] ((V → Fin d → ℝ) × (V × V → ℝ)),
      HasFDerivAt (fun z : (V → Fin d → ℝ) × (V × V → ℝ) ↦
          (noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2 (fun _ ↦ 1),
           noninvPairwiseWeightRHS ε a₁ h z.1 z.2))
        L (fun _ ↦ s, noninvSyncWeight1 a₁ (h 0)) ∧ ∀ ξ χ,
        let M := pairwiseNoninvasiveVariationalMatrix σ₁ σ₂ ε (h 0) a₁ a₂ (noninvClmToMatrix DfL)
          (noninvClmToMatrix (Dg₁L.comp (ContinuousLinearMap.inr ℝ _ _)))
          (noninvClmToMatrix (Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
            (ContinuousLinearMap.inl ℝ _ _)) +
            Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))))
          (noninvRowClmToMatrix DhL)
        (∀ i, (L (ξ, χ)).1 i = fun α ↦ (M *ᵥ Sum.elim (Function.uncurry ξ) χ) (Sum.inl (i, α))) ∧
        (∀ ij, (L (ξ, χ)).2 ij = (M *ᵥ Sum.elim (Function.uncurry ξ) χ) (Sum.inr ij)) := by
  let Z := (V → Fin d → ℝ) × (V × V → ℝ)
  let x₀ : Z := (fun _ ↦ s, noninvSyncWeight1 a₁ (h 0))
  let x' : V → Z →L[ℝ] (Fin d → ℝ) :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let k' : V × V → Z →L[ℝ] ℝ :=
    fun ij ↦ (ContinuousLinearMap.proj ij).comp (ContinuousLinearMap.snd ℝ _ _)
  let D₂g₁ := Dg₁L.comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
  let Dsg₂ := Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) +
    Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
  let L₁ : V → Z →L[ℝ] (Fin d → ℝ) := fun i ↦ DfL.comp (x' i) -
    (σ₁ * h 0) • ∑ j : V, pairwiseLaplacian a₁ i j • D₂g₁.comp (x' j) +
    σ₂ • ∑ j : V, triadicLaplacian a₂ i j • Dsg₂.comp (x' j)
  let L₂ : V × V → Z →L[ℝ] ℝ := fun ij ↦
    (-ε) • (k' ij + (a₁ ij.1 ij.2) • DhL.comp (x' ij.1 - x' ij.2))
  refine ⟨(ContinuousLinearMap.pi L₁).prod (ContinuousLinearMap.pi L₂), ?_, ?_⟩
  · refine HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i ↦ ?_) (hasFDerivAt_pi.mpr fun ij ↦ ?_)
    · simpa [L₁, D₂g₁, Dsg₂] using noninvStateRHS_hasFDerivAt σ₁ σ₂ (h 0) 1 ha₁ ha₂ hg₁_noninv
        hg₂_noninv hf hg₁ hg₂ Prod.fst Prod.snd (fun _ _ ↦ 1) x₀ rfl (fun _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) x' k' (fun _ ↦ 0) (fun j ↦ (x' j).hasFDerivAt)
        (fun ij ↦ (k' ij).hasFDerivAt) (fun _ ↦ hasFDerivAt_const _ _) i
    · exact noninvPairwiseWeightRHS_hasFDerivAt ε a₁ hh Prod.fst Prod.snd x₀ rfl x' k'
        (fun j ↦ (x' j).hasFDerivAt) (fun ij ↦ (k' ij).hasFDerivAt) ij
  · intro ξ χ; refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
    · rw [pairwiseNoninvasiveVariationalMatrix_def, Matrix.fromBlocks_mulVec]
      simp [Sum.elim_inl, pairwiseNoninvStateBlock_mulVec, L₁, x', D₂g₁, Dsg₂]
    · rw [pairwiseNoninvasiveVariationalMatrix_def, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inr, Function.comp_def, Sum.elim_inl, Pi.add_apply]
      rw [edgeAdapt_mulVec, noninvRowClmToMatrix_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [L₂, k', x']; ring

/-- App. A.2 (`CarlettiEtAl.tex`, Eqs. (A7)–(A11)): exact Fréchet derivative of the full adaptive
system at `(fun _ ↦ s, noninvSyncWeight1 a₁ (h₁ 0), noninvSyncWeight2 a₂ (h₂ 0))` for arbitrary
`ε₁, ε₂`. -/
theorem fullAdaptive_hasFDerivAt_noninvasive (σ₁ σ₂ ε₁ ε₂ : ℝ) {a₁ : Matrix V V ℝ}
    {a₂ : V → V → V → ℝ} (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {g₁ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)}
    {g₂ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} {h₁ h₂ : (Fin d → ℝ) → ℝ}
    (hg₁_noninv : IsNoninvasivePairwise g₁) (hg₂_noninv : IsNoninvasiveTriadic g₂)
    {s : Fin d → ℝ} {DfL : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₁L : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dg₂L : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Dh₁L Dh₂L : (Fin d → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f DfL s)
    (hg₁ : HasFDerivAt (Function.uncurry g₁) Dg₁L (s, s))
    (hg₂ : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) ↦ g₂ p.1 p.2.1 p.2.2)
      Dg₂L (s, s, s)) (hh₁ : HasFDerivAt h₁ Dh₁L 0) (hh₂ : HasFDerivAt h₂ Dh₂L 0) :
    ∃ L : ((V → Fin d → ℝ) × (V × V → ℝ) × (V × V × V → ℝ)) →L[ℝ]
        ((V → Fin d → ℝ) × (V × V → ℝ) × (V × V × V → ℝ)),
      HasFDerivAt (fun z : (V → Fin d → ℝ) × (V × V → ℝ) × (V × V × V → ℝ) ↦
          (noninvStateRHS σ₁ σ₂ a₁ a₂ f g₁ g₂ z.1 z.2.1 z.2.2,
           noninvPairwiseWeightRHS ε₁ a₁ h₁ z.1 z.2.1,
           noninvFullWeight2RHS ε₂ a₂ h₂ z.1 z.2.2))
        L (fun _ ↦ s, noninvSyncWeight1 a₁ (h₁ 0), noninvSyncWeight2 a₂ (h₂ 0)) ∧ ∀ ξ χ η,
        let M := fullNoninvasiveVariationalMatrix σ₁ σ₂ ε₁ ε₂ (h₁ 0) (h₂ 0) a₁ a₂
          (noninvClmToMatrix DfL)
          (noninvClmToMatrix (Dg₁L.comp (ContinuousLinearMap.inr ℝ _ _)))
          (noninvClmToMatrix (Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp
            (ContinuousLinearMap.inl ℝ _ _)) +
            Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))))
          (noninvRowClmToMatrix Dh₁L) (noninvRowClmToMatrix Dh₂L)
        let v := Sum.elim (Function.uncurry ξ) (Sum.elim χ η)
        (∀ i, (L (ξ, χ, η)).1 i = fun α ↦ (M *ᵥ v) (Sum.inl (i, α))) ∧
        (∀ ij, (L (ξ, χ, η)).2.1 ij = (M *ᵥ v) (Sum.inr (Sum.inl ij))) ∧
        (∀ ijp, (L (ξ, χ, η)).2.2 ijp = (M *ᵥ v) (Sum.inr (Sum.inr ijp))) := by
  let Z := (V → Fin d → ℝ) × (V × V → ℝ) × (V × V × V → ℝ)
  let x₀ : Z := (fun _ ↦ s, noninvSyncWeight1 a₁ (h₁ 0), noninvSyncWeight2 a₂ (h₂ 0))
  let x' : V → Z →L[ℝ] (Fin d → ℝ) :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let k₁' : V × V → Z →L[ℝ] ℝ := fun ij ↦
    (ContinuousLinearMap.proj ij).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let k₂' : V × V × V → Z →L[ℝ] ℝ := fun ijp ↦
    (ContinuousLinearMap.proj ijp).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let D₂g₁ := Dg₁L.comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
  let Dsg₂ := Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)) +
    Dg₂L.comp ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _))
  let L₁ : V → Z →L[ℝ] (Fin d → ℝ) := fun i ↦ DfL.comp (x' i) -
    (σ₁ * h₁ 0) • ∑ j : V, pairwiseLaplacian a₁ i j • D₂g₁.comp (x' j) -
    (σ₂ * h₂ 0) • ∑ j : V, triadicLaplacian a₂ i j • Dsg₂.comp (x' j)
  let L₂ : V × V → Z →L[ℝ] ℝ := fun ij ↦
    (-ε₁) • (k₁' ij + (a₁ ij.1 ij.2) • Dh₁L.comp (x' ij.1 - x' ij.2))
  let L₃ : V × V × V → Z →L[ℝ] ℝ := fun ijp ↦ (-ε₂) • (k₂' ijp +
    (a₂ ijp.1 ijp.2.1 ijp.2.2) • Dh₂L.comp ((2 : ℝ) • x' ijp.1 - x' ijp.2.1 - x' ijp.2.2))
  refine ⟨(ContinuousLinearMap.pi L₁).prod
    ((ContinuousLinearMap.pi L₂).prod (ContinuousLinearMap.pi L₃)), ?_, ?_⟩
  · refine HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun i ↦ ?_)
      (HasFDerivAt.prodMk (hasFDerivAt_pi.mpr fun ij ↦ ?_) (hasFDerivAt_pi.mpr fun ijp ↦ ?_))
    · have hk₂0 : ∀ a b c, a₂ a b c * x₀.2.2 (a, b, c) = a₂ a b c * (-h₂ 0) := fun a b c ↦ by
        calc a₂ a b c * x₀.2.2 (a, b, c) = -(a₂ a b c * a₂ a b c) * h₂ 0 := by
              rw [show x₀.2.2 (a, b, c) = -a₂ a b c * h₂ 0 from rfl]; ring
          _ = a₂ a b c * (-h₂ 0) := by rw [ha₂.sq_eq a b c]; ring
      simpa [L₁, D₂g₁, Dsg₂, sub_eq_add_neg, neg_smul, mul_neg] using
        noninvStateRHS_hasFDerivAt σ₁ σ₂ (h₁ 0) (-h₂ 0) ha₁ ha₂ hg₁_noninv hg₂_noninv hf hg₁ hg₂
          Prod.fst (fun z ↦ z.2.1) (fun z ↦ z.2.2) x₀ rfl (fun _ _ ↦ rfl) hk₂0 x' k₁' k₂'
          (fun j ↦ (x' j).hasFDerivAt) (fun ij ↦ (k₁' ij).hasFDerivAt)
          (fun ijp ↦ (k₂' ijp).hasFDerivAt) i
    · exact noninvPairwiseWeightRHS_hasFDerivAt ε₁ a₁ hh₁ Prod.fst (fun z ↦ z.2.1) x₀ rfl x' k₁'
        (fun j ↦ (x' j).hasFDerivAt) (fun ij ↦ (k₁' ij).hasFDerivAt) ij
    · have harg0 : (2 : ℝ) • x₀.1 ijp.1 - x₀.1 ijp.2.1 - x₀.1 ijp.2.2 = 0 := by
        change (2 : ℝ) • s - s - s = 0; rw [two_smul]; abel
      have hh₂' : HasFDerivAt h₂ Dh₂L ((2 : ℝ) • x₀.1 ijp.1 - x₀.1 ijp.2.1 - x₀.1 ijp.2.2) := by
        simpa [harg0] using hh₂
      have hlin : HasFDerivAt (fun z : Z ↦ (2 : ℝ) • z.1 ijp.1 - z.1 ijp.2.1 - z.1 ijp.2.2)
          ((2 : ℝ) • x' ijp.1 - x' ijp.2.1 - x' ijp.2.2) x₀ :=
        (((x' ijp.1).hasFDerivAt.const_smul (2 : ℝ)).sub (x' ijp.2.1).hasFDerivAt).sub
          (x' ijp.2.2).hasFDerivAt
      convert ((k₂' ijp).hasFDerivAt.add
        ((hh₂'.comp x₀ hlin).const_smul (a₂ ijp.1 ijp.2.1 ijp.2.2))).const_smul (-ε₂) using 1
      ext z; rfl
  · intro ξ χ η; refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j, p⟩ ↦ ?_⟩
    · rw [fullNoninvasiveVariationalMatrix_def, Matrix.fromBlocks_mulVec]
      simp [Sum.elim_inl, fullNoninvStateBlock_mulVec, L₁, x', D₂g₁, Dsg₂]
    · rw [fullNoninvasiveVariationalMatrix_def, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_def, Pi.add_apply,
        Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
      rw [edgeAdapt_mulVec, noninvRowClmToMatrix_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [L₂, k₁', x']; ring
    · rw [fullNoninvasiveVariationalMatrix_def, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inr, Sum.elim_inl, Function.comp_def, Pi.add_apply,
        Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
      rw [triadAdapt_mulVec, noninvRowClmToMatrix_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [L₃, k₂', x']; ring

/-- App. A.1 (Eq. (A4), lines 544–545): characteristic polynomial factorization into
`S_noninv.charpoly * (X + C ε) ^ (card V * card V)`. -/
theorem pairwiseNoninvasiveVariationalMatrix_charpoly (σ₁ σ₂ ε h₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ)
    (Dh₀ : Matrix Unit (Fin d) ℝ) :
    (pairwiseNoninvasiveVariationalMatrix σ₁ σ₂ ε h₀ a₁ a₂ Df D₂g₁ Dsg₂ Dh₀).charpoly =
      (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly *
        (Polynomial.X + Polynomial.C ε) ^ (Fintype.card V * Fintype.card V) := by
  rw [pairwiseNoninvasiveVariationalMatrix_def, Matrix.charpoly_fromBlocks_zero₁₂]
  have hdiag : ((-ε) • (1 : Matrix (V × V) (V × V) ℝ)) = Matrix.diagonal (fun _ : V × V ↦ -ε) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, Matrix.charpoly_diagonal]
  simp [map_neg, sub_neg_eq_add, Finset.prod_const, Fintype.card_prod]

/-- App. A.2 (lines 601–602): for arbitrary `ε₁, ε₂` (possibly `ε₁ ≠ ε₂`), characteristic
polynomial factorization `S₂_noninv.charpoly * (X + C ε₁) ^ N² * (X + C ε₂) ^ N³`. -/
theorem fullNoninvasiveVariationalMatrix_charpoly (σ₁ σ₂ ε₁ ε₂ h₁₀ h₂₀ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ)
    (Dh₁₀ Dh₂₀ : Matrix Unit (Fin d) ℝ) :
    (fullNoninvasiveVariationalMatrix σ₁ σ₂ ε₁ ε₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ Dh₁₀ Dh₂₀).charpoly =
      (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly *
        (Polynomial.X + Polynomial.C ε₁) ^ (Fintype.card V ^ 2) *
        (Polynomial.X + Polynomial.C ε₂) ^ (Fintype.card V ^ 3) := by
  rw [fullNoninvasiveVariationalMatrix_def, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_fromBlocks_zero₂₁]
  have hd₁ : ((-ε₁) • (1 : Matrix (V × V) (V × V) ℝ)) = Matrix.diagonal (fun _ : V × V ↦ -ε₁) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hd₂ : ((-ε₂) • (1 : Matrix (V × V × V) (V × V × V) ℝ)) =
      Matrix.diagonal (fun _ : V × V × V ↦ -ε₂) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd₁, hd₂, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  simp only [map_neg, sub_neg_eq_add, Finset.prod_const, Fintype.card_prod, Finset.card_univ,
    mul_assoc]; ring

end VariationalMatrices

section EigenbasisAndDecoupling
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Projected state block `S̃` after `U ⊗ₖ I_d` in App. A.1 (Eq. (A5), lines 546–549). -/
def pairwiseNoninvProjectedBlock (σ₁ σ₂ h₀ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ Df - (σ₁ * h₀) • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) + σ₂ • (L₂tilde ⊗ₖ Dsg₂)

omit [Fintype V] in
theorem pairwiseNoninvProjectedBlock_def (σ₁ σ₂ h₀ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) :
    pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ L₂tilde Df D₂g₁ Dsg₂ = (1 : Matrix V V ℝ) ⊗ₖ Df -
      (σ₁ * h₀) • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) + σ₂ • (L₂tilde ⊗ₖ Dsg₂) := by rfl

/-- Projected state block `S̃₂` after `U ⊗ₖ I_d` in App. A.2 (line 602). -/
def fullNoninvProjectedBlock (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (V × Fin d) (V × Fin d) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ Df - (σ₁ * h₁₀) • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁)
    - (σ₂ * h₂₀) • (L₂tilde ⊗ₖ Dsg₂)

omit [Fintype V] in
theorem fullNoninvProjectedBlock_def (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) :
    fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ L₂tilde Df D₂g₁ Dsg₂ = (1 : Matrix V V ℝ) ⊗ₖ Df -
      (σ₁ * h₁₀) • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) - (σ₂ * h₂₀) • (L₂tilde ⊗ₖ Dsg₂) := by rfl

private lemma noninvCoupled_proj (c₁ c₂ : ℝ) (L₁ L₂ U : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (μ₁ : V → ℝ)
    (hUTU : Uᵀ * U = 1) (hdiag₁ : Uᵀ * L₁ * U = Matrix.diagonal μ₁) :
    (Uᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * ((1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (L₁ ⊗ₖ D₂g₁) +
      c₂ • (L₂ ⊗ₖ Dsg₂)) * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) +
        c₂ • ((Uᵀ * L₂ * U) ⊗ₖ Dsg₂) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hUTU, hdiag₁]

private lemma noninvProjected_charpoly (c₁ c₂ : ℝ) (L₁ L₂ U : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (μ₁ : V → ℝ)
    (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1) (hdiag₁ : Uᵀ * L₁ * U = Matrix.diagonal μ₁) :
    ((1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) +
        c₂ • ((Uᵀ * L₂ * U) ⊗ₖ Dsg₂)).charpoly =
      ((1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (L₁ ⊗ₖ D₂g₁) + c₂ • (L₂ ⊗ₖ Dsg₂)).charpoly := by
  rw [← noninvCoupled_proj c₁ c₂ L₁ L₂ U Df D₂g₁ Dsg₂ μ₁ hUTU hdiag₁,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hUUT,
    Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]

private lemma noninvProjected_mulVec (c₁ c₂ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (ζ : V → Fin d → ℝ) (i : V) :
    (fun α ↦ (((1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) +
        c₂ • (L₂tilde ⊗ₖ Dsg₂)) *ᵥ Function.uncurry ζ) (i, α)) =
      (Df + (c₁ * μ₁ i) • D₂g₁) *ᵥ ζ i + c₂ • ∑ j : V, L₂tilde i j • (Dsg₂ *ᵥ ζ j) := by
  rw [noninvCoupled_mulVec]; ext α
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma noninvProjected_parallel_transverse_charpoly (c₁ c₂ : ℝ) (μ₁ : V → ℝ)
    (L₂tilde : Matrix V V ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) {i₀ : V}
    (hμ : μ₁ i₀ = 0) (hL₂row : ∀ k, L₂tilde i₀ k = 0) :
    ((1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) +
        c₂ • (L₂tilde ⊗ₖ Dsg₂)).charpoly =
      Df.charpoly * (Matrix.toSquareBlockProp ((1 : Matrix V V ℝ) ⊗ₖ Df +
        c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) + c₂ • (L₂tilde ⊗ₖ Dsg₂))
        (fun p : V × Fin d ↦ p.1 ≠ i₀)).charpoly := by
  let M := (1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) + c₂ • (L₂tilde ⊗ₖ Dsg₂)
  rw [Matrix.charpoly, Matrix.twoBlockTriangular_det' M.charmatrix (fun p : V × Fin d ↦ p.1 = i₀)]
  · congr 1
    · let e : { p : V × Fin d // p.1 = i₀ } ≃ Fin d :=
        ⟨fun p ↦ p.1.2, fun α ↦ ⟨(i₀, α), rfl⟩, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Matrix.det_reindex_self e]; refine congrArg Matrix.det (Matrix.ext fun α β ↦ ?_)
      simp only [Matrix.reindex_apply, Matrix.toSquareBlockProp_def, Matrix.charmatrix_apply, e]
      by_cases hαβ : α = β <;> simp [M, hαβ, hμ, hL₂row]
    · refine congrArg Matrix.det (Matrix.ext fun p q ↦ ?_)
      simp only [Matrix.toSquareBlockProp_def, Matrix.charmatrix_apply]
      by_cases hpq : p = q
      · subst hpq; simp [M]
      · simp [M, hpq, show (p : V × Fin d) ≠ q from fun h ↦ hpq (Subtype.ext h)]
  · intro ⟨i, α⟩ hi ⟨j, β⟩ hj
    have hij : i ≠ j := by dsimp only at hi hj; rw [hi]; exact Ne.symm hj
    rw [Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ hij (congrArg Prod.fst h))]
    dsimp only at hi; rw [hi]
    simp [M, Ne.symm hj, hL₂row j]

private lemma blockDiagonal_charpoly (M : V → Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.blockDiagonal M).charpoly = ∏ i : V, (M i).charpoly := by
  rw [Matrix.charpoly]
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun i ↦ (M i).charmatrix) := by
    ext ⟨α, i⟩ ⟨β, j⟩
    by_cases hij : i = j <;> by_cases hαβ : α = β <;>
      simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, Matrix.scalar_apply, hij, hαβ]
  rw [hcm, Matrix.det_blockDiagonal]; rfl

omit [Fintype V] in
private lemma noninvCoupled_diag_eq (c₁ c₂ : ℝ) (μ₁ μ₂ : V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) :
    (1 : Matrix V V ℝ) ⊗ₖ Df + c₁ • (Matrix.diagonal μ₁ ⊗ₖ D₂g₁) +
        c₂ • (Matrix.diagonal μ₂ ⊗ₖ Dsg₂) =
      Matrix.reindex (Equiv.prodComm (Fin d) V) (Equiv.prodComm (Fin d) V)
        (Matrix.blockDiagonal fun i : V ↦ Df + (c₁ * μ₁ i) • D₂g₁ + (c₂ * μ₂ i) • Dsg₂) := by
  ext ⟨i, α⟩ ⟨j, β⟩; by_cases hij : i = j <;> simp [Matrix.blockDiagonal_apply, hij]; ring

private lemma smul_laplacian_diag {ν : ℝ} {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    {U : Matrix V V ℝ} {μ₁ : V → ℝ} (hL₂ : triadicLaplacian a₂ = ν • pairwiseLaplacian a₁)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    Uᵀ * triadicLaplacian a₂ * U = Matrix.diagonal (fun i ↦ ν * μ₁ i) := by
  rw [hL₂, Matrix.mul_smul, Matrix.smul_mul, hdiag₁]; ext i j; simp [Matrix.diagonal_apply]

theorem pairwiseNoninvProjectedBlock_eq (σ₁ σ₂ h₀ : ℝ) (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ) (μ₁ : V → ℝ)
    (hUTU : Uᵀ * U = 1) (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    (Uᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
        pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂ *
        (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U) Df D₂g₁ Dsg₂ := by
  simpa only [pairwiseNoninvStateBlock_def, pairwiseNoninvProjectedBlock_def, sub_eq_add_neg,
    neg_smul] using noninvCoupled_proj (-(σ₁ * h₀)) σ₂ (pairwiseLaplacian a₁)
      (triadicLaplacian a₂) U Df D₂g₁ Dsg₂ μ₁ hUTU hdiag₁

theorem fullNoninvProjectedBlock_eq (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hUTU : Uᵀ * U = 1)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    (Uᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
        fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ *
        (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U) Df D₂g₁ Dsg₂ := by
  simpa only [fullNoninvStateBlock_def, fullNoninvProjectedBlock_def, sub_eq_add_neg, neg_smul]
    using noninvCoupled_proj (-(σ₁ * h₁₀)) (-(σ₂ * h₂₀))
      (pairwiseLaplacian a₁) (triadicLaplacian a₂) U Df D₂g₁ Dsg₂ μ₁ hUTU hdiag₁

theorem pairwiseNoninvProjectedBlock_charpoly (σ₁ σ₂ h₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    (pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U)
        Df D₂g₁ Dsg₂).charpoly =
      (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly := by
  simpa only [pairwiseNoninvStateBlock_def, pairwiseNoninvProjectedBlock_def, sub_eq_add_neg,
    neg_smul] using noninvProjected_charpoly (-(σ₁ * h₀)) σ₂ (pairwiseLaplacian a₁)
      (triadicLaplacian a₂) U Df D₂g₁ Dsg₂ μ₁ hUTU hUUT hdiag₁

theorem fullNoninvProjectedBlock_charpoly (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    (fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U)
        Df D₂g₁ Dsg₂).charpoly =
      (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly := by
  simpa only [fullNoninvStateBlock_def, fullNoninvProjectedBlock_def, sub_eq_add_neg, neg_smul]
    using noninvProjected_charpoly (-(σ₁ * h₁₀)) (-(σ₂ * h₂₀)) (pairwiseLaplacian a₁)
      (triadicLaplacian a₂) U Df D₂g₁ Dsg₂ μ₁ hUTU hUUT hdiag₁

/-- Componentwise action of `pairwiseNoninvProjectedBlock`, matching Eq. (A5) (lines 546–549). -/
theorem pairwiseNoninvProjectedBlock_mulVec (σ₁ σ₂ h₀ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (ζ : V → Fin d → ℝ) (i : V) :
    (fun α ↦ (pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ L₂tilde Df D₂g₁ Dsg₂ *ᵥ
      Function.uncurry ζ) (i, α)) =
      (Df - (σ₁ * h₀ * μ₁ i) • D₂g₁) *ᵥ ζ i + σ₂ • ∑ j : V, L₂tilde i j • (Dsg₂ *ᵥ ζ j) := by
  simpa only [pairwiseNoninvProjectedBlock_def, sub_eq_add_neg, neg_smul, neg_mul] using
    noninvProjected_mulVec (-(σ₁ * h₀)) σ₂ μ₁ L₂tilde Df D₂g₁ Dsg₂ ζ i

/-- Componentwise action of `fullNoninvProjectedBlock` (line 602). -/
theorem fullNoninvProjectedBlock_mulVec (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (μ₁ : V → ℝ) (L₂tilde : Matrix V V ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (ζ : V → Fin d → ℝ) (i : V) :
    (fun α ↦ (fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ L₂tilde Df D₂g₁ Dsg₂ *ᵥ
      Function.uncurry ζ) (i, α)) = (Df - (σ₁ * h₁₀ * μ₁ i) • D₂g₁) *ᵥ ζ i -
        (σ₂ * h₂₀) • ∑ j : V, L₂tilde i j • (Dsg₂ *ᵥ ζ j) := by
  simpa only [fullNoninvProjectedBlock_def, sub_eq_add_neg, neg_smul, neg_mul] using
    noninvProjected_mulVec (-(σ₁ * h₁₀)) (-(σ₂ * h₂₀)) μ₁ L₂tilde Df D₂g₁ Dsg₂ ζ i

/-- Constant column `i₀` of `U` yields eigenvalue `μ₁ i₀ = 0` for any zero-row-sum matrix `L₁`. -/
theorem const_col_eigenvalue_zero {L₁ U : Matrix V V ℝ} {μ₁ : V → ℝ}
    (hrow : ∀ i, ∑ j, L₁ i j = 0) (hdiag : Uᵀ * L₁ * U = Matrix.diagonal μ₁) {i₀ : V} {c : ℝ}
    (hcol : ∀ j, U j i₀ = c) : μ₁ i₀ = 0 := by
  have hdiag_ii : (Uᵀ * L₁ * U) i₀ i₀ = μ₁ i₀ := by rw [hdiag, Matrix.diagonal_apply_eq]
  have hzero : (Uᵀ * L₁ * U) i₀ i₀ = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_comm]; simp [hrow]
  exact hdiag_ii.symm.trans hzero

omit [DecidableEq V] in
/-- For symmetric zero-row-sum `L₂`, a constant column `i₀` of `U` kills row and column `i₀` of
`L̃₂ = Uᵀ * L₂ * U`. -/
theorem tildeL_const_row_col_zero {L₂ U : Matrix V V ℝ} (hsym : L₂.IsSymm)
    (hrow : ∀ i, ∑ j, L₂ i j = 0) {i₀ : V} {c : ℝ} (hcol : ∀ j, U j i₀ = c) (k : V) :
    (Uᵀ * L₂ * U) i₀ k = 0 ∧ (Uᵀ * L₂ * U) k i₀ = 0 := by
  constructor
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol]
    refine Finset.sum_eq_zero fun x _ ↦ mul_eq_zero_of_left ?_ _
    rw [← Finset.mul_sum]; refine mul_eq_zero_of_right _ ?_
    simpa only [hsym.apply x _] using hrow x
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, ← Finset.sum_mul]
    refine mul_eq_zero_of_left ?_ _; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; simp_rw [← Finset.mul_sum]; simp [hrow i]

/-- App. A.1 parallel/transverse characteristic polynomial separation (Eq. (A5)). -/
theorem pairwiseNoninvProjectedBlock_parallel_transverse_charpoly (σ₁ σ₂ h₀ : ℝ) (μ₁ : V → ℝ)
    (L₂tilde : Matrix V V ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) {i₀ : V}
    (hμ : μ₁ i₀ = 0) (hL₂row : ∀ k, L₂tilde i₀ k = 0) :
    (pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ L₂tilde Df D₂g₁ Dsg₂).charpoly =
      Df.charpoly * (Matrix.toSquareBlockProp
        (pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ L₂tilde Df D₂g₁ Dsg₂)
        (fun p : V × Fin d ↦ p.1 ≠ i₀)).charpoly := by
  simpa only [pairwiseNoninvProjectedBlock_def, sub_eq_add_neg, neg_smul] using
    noninvProjected_parallel_transverse_charpoly (-(σ₁ * h₀)) σ₂ μ₁ L₂tilde Df D₂g₁ Dsg₂ hμ hL₂row

/-- App. A.2 parallel/transverse characteristic polynomial separation (line 602). -/
theorem fullNoninvProjectedBlock_parallel_transverse_charpoly (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (μ₁ : V → ℝ)
    (L₂tilde : Matrix V V ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) {i₀ : V}
    (hμ : μ₁ i₀ = 0) (hL₂row : ∀ k, L₂tilde i₀ k = 0) :
    (fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ L₂tilde Df D₂g₁ Dsg₂).charpoly =
      Df.charpoly * (Matrix.toSquareBlockProp
        (fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ L₂tilde Df D₂g₁ Dsg₂)
        (fun p : V × Fin d ↦ p.1 ≠ i₀)).charpoly := by
  simpa only [fullNoninvProjectedBlock_def, sub_eq_add_neg, neg_smul] using
    noninvProjected_parallel_transverse_charpoly (-(σ₁ * h₁₀)) (-(σ₂ * h₂₀)) μ₁ L₂tilde
      Df D₂g₁ Dsg₂ hμ hL₂row

/-- App. A.1 decoupling into `N` blocks of dimension `d` in a common eigenbasis `U` (line 550). -/
theorem pairwiseNoninvProjectedBlock_commuting (σ₁ σ₂ h₀ : ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ) (μ₁ μ₂ : V → ℝ)
    (hdiag₂ : Uᵀ * triadicLaplacian a₂ * U = Matrix.diagonal μ₂) :
    pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U) Df D₂g₁ Dsg₂ =
      Matrix.reindex (Equiv.prodComm (Fin d) V) (Equiv.prodComm (Fin d) V)
        (Matrix.blockDiagonal fun i : V ↦ Df - (σ₁ * h₀ * μ₁ i) • D₂g₁ + (σ₂ * μ₂ i) • Dsg₂) := by
  rw [pairwiseNoninvProjectedBlock_def, hdiag₂]
  simpa only [sub_eq_add_neg, neg_smul, neg_mul] using
    noninvCoupled_diag_eq (-(σ₁ * h₀)) σ₂ μ₁ μ₂ Df D₂g₁ Dsg₂

theorem pairwiseNoninvProjectedBlock_commuting_charpoly (σ₁ σ₂ h₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ μ₂ : V → ℝ) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁)
    (hdiag₂ : Uᵀ * triadicLaplacian a₂ * U = Matrix.diagonal μ₂) :
    (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly =
      ∏ i : V, (Df - (σ₁ * h₀ * μ₁ i) • D₂g₁ + (σ₂ * μ₂ i) • Dsg₂).charpoly := by
  rw [← pairwiseNoninvProjectedBlock_charpoly σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂ U μ₁ hUTU hUUT hdiag₁,
    pairwiseNoninvProjectedBlock_commuting σ₁ σ₂ h₀ a₂ Df D₂g₁ Dsg₂ U μ₁ μ₂ hdiag₂,
    Matrix.charpoly_reindex, blockDiagonal_charpoly]

/-- App. A.1 decoupling into `N` blocks of dimension `d` when `L₂ = ν • L₁` (line 550). -/
theorem pairwiseNoninvProjectedBlock_proportional (σ₁ σ₂ h₀ ν : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hL₂ : triadicLaplacian a₂ = ν • pairwiseLaplacian a₁)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    pairwiseNoninvProjectedBlock σ₁ σ₂ h₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U) Df D₂g₁ Dsg₂ =
      Matrix.reindex (Equiv.prodComm (Fin d) V) (Equiv.prodComm (Fin d) V)
        (Matrix.blockDiagonal fun i : V ↦
          Df - (σ₁ * h₀ * μ₁ i) • D₂g₁ + (σ₂ * (ν * μ₁ i)) • Dsg₂) :=
  pairwiseNoninvProjectedBlock_commuting σ₁ σ₂ h₀ a₂ Df D₂g₁ Dsg₂ U μ₁ (fun i ↦ ν * μ₁ i)
    (smul_laplacian_diag hL₂ hdiag₁)

theorem pairwiseNoninvProjectedBlock_proportional_charpoly (σ₁ σ₂ h₀ ν : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hL₂ : triadicLaplacian a₂ = ν • pairwiseLaplacian a₁)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    (pairwiseNoninvStateBlock σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly =
      ∏ i : V, (Df - (σ₁ * h₀ * μ₁ i) • D₂g₁ + (σ₂ * (ν * μ₁ i)) • Dsg₂).charpoly :=
  pairwiseNoninvProjectedBlock_commuting_charpoly σ₁ σ₂ h₀ a₁ a₂ Df D₂g₁ Dsg₂ U μ₁
    (fun i ↦ ν * μ₁ i) hUTU hUUT hdiag₁ (smul_laplacian_diag hL₂ hdiag₁)

/-- App. A.2 decoupling into `N` blocks of dimension `d` in a common eigenbasis `U` (line 602). -/
theorem fullNoninvProjectedBlock_commuting (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₂ : V → V → V → ℝ)
    (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ) (μ₁ μ₂ : V → ℝ)
    (hdiag₂ : Uᵀ * triadicLaplacian a₂ * U = Matrix.diagonal μ₂) :
    fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U) Df D₂g₁ Dsg₂ =
      Matrix.reindex (Equiv.prodComm (Fin d) V) (Equiv.prodComm (Fin d) V)
        (Matrix.blockDiagonal fun i : V ↦
          Df - (σ₁ * h₁₀ * μ₁ i) • D₂g₁ - (σ₂ * h₂₀ * μ₂ i) • Dsg₂) := by
  rw [fullNoninvProjectedBlock_def, hdiag₂]
  simpa only [sub_eq_add_neg, neg_smul, neg_mul] using
    noninvCoupled_diag_eq (-(σ₁ * h₁₀)) (-(σ₂ * h₂₀)) μ₁ μ₂ Df D₂g₁ Dsg₂

theorem fullNoninvProjectedBlock_commuting_charpoly (σ₁ σ₂ h₁₀ h₂₀ : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ μ₂ : V → ℝ) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁)
    (hdiag₂ : Uᵀ * triadicLaplacian a₂ * U = Matrix.diagonal μ₂) :
    (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly =
      ∏ i : V, (Df - (σ₁ * h₁₀ * μ₁ i) • D₂g₁ - (σ₂ * h₂₀ * μ₂ i) • Dsg₂).charpoly := by
  rw [← fullNoninvProjectedBlock_charpoly σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ U μ₁ hUTU hUUT hdiag₁,
    fullNoninvProjectedBlock_commuting σ₁ σ₂ h₁₀ h₂₀ a₂ Df D₂g₁ Dsg₂ U μ₁ μ₂ hdiag₂,
    Matrix.charpoly_reindex, blockDiagonal_charpoly]

/-- App. A.2 decoupling into `N` blocks of dimension `d` when `L₂ = ν • L₁` (line 602). -/
theorem fullNoninvProjectedBlock_proportional (σ₁ σ₂ h₁₀ h₂₀ ν : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hL₂ : triadicLaplacian a₂ = ν • pairwiseLaplacian a₁)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    fullNoninvProjectedBlock σ₁ σ₂ h₁₀ h₂₀ μ₁ (Uᵀ * triadicLaplacian a₂ * U) Df D₂g₁ Dsg₂ =
      Matrix.reindex (Equiv.prodComm (Fin d) V) (Equiv.prodComm (Fin d) V)
        (Matrix.blockDiagonal fun i : V ↦
          Df - (σ₁ * h₁₀ * μ₁ i) • D₂g₁ - (σ₂ * h₂₀ * (ν * μ₁ i)) • Dsg₂) :=
  fullNoninvProjectedBlock_commuting σ₁ σ₂ h₁₀ h₂₀ a₂ Df D₂g₁ Dsg₂ U μ₁ (fun i ↦ ν * μ₁ i)
    (smul_laplacian_diag hL₂ hdiag₁)

theorem fullNoninvProjectedBlock_proportional_charpoly (σ₁ σ₂ h₁₀ h₂₀ ν : ℝ) (a₁ : Matrix V V ℝ)
    (a₂ : V → V → V → ℝ) (Df D₂g₁ Dsg₂ : Matrix (Fin d) (Fin d) ℝ) (U : Matrix V V ℝ)
    (μ₁ : V → ℝ) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hL₂ : triadicLaplacian a₂ = ν • pairwiseLaplacian a₁)
    (hdiag₁ : Uᵀ * pairwiseLaplacian a₁ * U = Matrix.diagonal μ₁) :
    (fullNoninvStateBlock σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂).charpoly =
      ∏ i : V, (Df - (σ₁ * h₁₀ * μ₁ i) • D₂g₁ - (σ₂ * h₂₀ * (ν * μ₁ i)) • Dsg₂).charpoly :=
  fullNoninvProjectedBlock_commuting_charpoly σ₁ σ₂ h₁₀ h₂₀ a₁ a₂ Df D₂g₁ Dsg₂ U μ₁
    (fun i ↦ ν * μ₁ i) hUTU hUUT hdiag₁ (smul_laplacian_diag hL₂ hdiag₁)

private lemma basis_toMatrix_orth_diag (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) :
    let U : Matrix V V ℝ := Matrix.of fun k m ↦ (b m).ofLp k
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ ∀ (L : Matrix V V ℝ) (μ : V → ℝ),
      (∀ j, L.toEuclideanLin (b j) = μ j • b j) → Uᵀ * L * U = Matrix.diagonal μ := by
  intro U
  have hU_eq : U = (EuclideanSpace.basisFun V ℝ).toBasis.toMatrix ⇑b := by
    ext k m
    exact (EuclideanSpace.basisFun_repr V ℝ (b m) k).symm
  have hU1 : Uᵀ * U = 1 := by
    have h := (EuclideanSpace.basisFun V ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hU_eq] at h
    exact h
  have hU2 : U * Uᵀ = 1 := by
    have h := (EuclideanSpace.basisFun V ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hU_eq] at h
    exact h
  refine ⟨hU1, hU2, fun L μ hEig ↦ ?_⟩
  ext i j
  have hLb : L *ᵥ ⇑(b j) = μ j • ⇑(b j) := by
    have h := congr_arg WithLp.ofLp (hEig j)
    rw [Matrix.toLpLin_apply] at h
    exact h
  calc (Uᵀ * L * U) i j = (Uᵀ * (L * U)) i j := by rw [Matrix.mul_assoc]
    _ = ∑ k, b i k * (L *ᵥ ⇑(b j)) k := by
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
          dotProduct, Finset.mul_sum]
    _ = μ j * inner ℝ (b i) (b j) := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hLb, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        ring
    _ = Matrix.diagonal μ i j := by
        rw [orthonormal_iff_ite.mp b.orthonormal i j]
        by_cases hij : i = j <;> simp [hij]

omit [DecidableEq V] in
private lemma exists_common_orthonormalBasis {ι : Type*} [DecidableEq ι]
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

/-- Simultaneous orthogonal diagonalization of commuting symmetric matrices `A, B`. -/
theorem exists_simultaneous_orth_diag {A B : Matrix V V ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hcomm : A * B = B * A) :
    ∃ (U : Matrix V V ℝ) (μ₁ μ₂ : V → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * A * U = Matrix.diagonal μ₁ ∧ Uᵀ * B * U = Matrix.diagonal μ₂ := by
  classical
  have hT₁ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hT₂ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hTcomm : Commute A.toEuclideanLin B.toEuclideanLin := by
    apply LinearMap.ext fun x ↦ ?_; ext i
    change (A.toEuclideanLin (B.toEuclideanLin x)) i = (B.toEuclideanLin (A.toEuclideanLin x)) i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hcomm]
  have hInt := hT₁.directSum_isInternal_of_commute hT₂ hTcomm
  have hOrth := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hT₁ hT₂
  rcases exists_common_orthonormalBasis hInt hOrth with ⟨b, idx, hb⟩
  have hU := basis_toMatrix_orth_diag b
  refine ⟨_, fun j ↦ (idx j).2, fun j ↦ (idx j).1, hU.1, hU.2.1,
    hU.2.2 A _ fun j ↦ Module.End.mem_eigenspace_iff.mp (hb j).1,
    hU.2.2 B _ fun j ↦ Module.End.mem_eigenspace_iff.mp (hb j).2⟩

/-- Existence of a common orthogonal eigenbasis `U` for commuting symmetric zero-row-sum
matrices `L₁, L₂` with a constant column `i₀` (`μ₁ i₀ = 0`, `μ₂ i₀ = 0`). -/
theorem exists_simultaneous_orth_diag_const_col [Nonempty V] {L₁ L₂ : Matrix V V ℝ}
    (hL₁ : L₁.IsSymm) (hL₂ : L₂.IsSymm) (hcomm : L₁ * L₂ = L₂ * L₁)
    (hrow₁ : ∀ i, ∑ j, L₁ i j = 0) (hrow₂ : ∀ i, ∑ j, L₂ i j = 0) :
    ∃ (U : Matrix V V ℝ) (μ₁ μ₂ : V → ℝ) (i₀ : V) (c : ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * L₁ * U = Matrix.diagonal μ₁ ∧
        Uᵀ * L₂ * U = Matrix.diagonal μ₂ ∧ (∀ j, U j i₀ = c) ∧ μ₁ i₀ = 0 ∧ μ₂ i₀ = 0 := by
  classical
  let N : ℝ := (Fintype.card V : ℝ)
  let P₀ : Matrix V V ℝ := Matrix.of (fun _ _ ↦ N⁻¹)
  have hP₀sym : P₀.IsSymm := by ext i j; rfl
  have hLP₀ : ∀ (L : Matrix V V ℝ), L.IsSymm → (∀ i, ∑ j, L i j = 0) →
      L * P₀ = 0 ∧ P₀ * L = 0 := fun L hLs hr ↦ ⟨by
    ext i j; simp [P₀, Matrix.mul_apply, ← Finset.sum_mul, hr i], by
    ext i j; simp only [P₀, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, ← Finset.mul_sum]
    simpa [hLs.apply j _] using Or.inr (hr j)⟩
  let Ms : Fin 3 → Matrix V V ℝ := ![P₀, L₁, L₂]
  let Ts : Fin 3 → Module.End ℝ (EuclideanSpace ℝ V) := fun k ↦ (Ms k).toEuclideanLin
  have hTs : ∀ k, (Ts k).IsSymmetric := fun k ↦ by
    fin_cases k <;> exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (by assumption)
  have hTcomm : Pairwise fun a b ↦ Commute (Ts a) (Ts b) := fun a b _ ↦ by
    have hM : Ms a * Ms b = Ms b * Ms a := by
      fin_cases a <;> fin_cases b <;> simp [Ms, hcomm, (hLP₀ L₁ hL₁ hrow₁).1,
        (hLP₀ L₁ hL₁ hrow₁).2, (hLP₀ L₂ hL₂ hrow₂).1, (hLP₀ L₂ hL₂ hrow₂).2]
    apply LinearMap.ext fun x ↦ ?_; ext i
    change (Ts a (Ts b x)) i = (Ts b (Ts a x)) i
    simp [Ts, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hM]
  have hInt := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hTs hTcomm
  have hOrth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hTs
  let χ₀ : Fin 3 → ℝ := ![1, 0, 0]
  let u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hu₀_mem : u₀ ∈ ⨅ k : Fin 3, Module.End.eigenspace (Ts k) (χ₀ k) := by
    rw [Submodule.mem_iInf]; intro k; rw [Module.End.mem_eigenspace_iff]; ext i
    fin_cases k
    · simp [Ts, Ms, P₀, χ₀, u₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, N]
    · simp [Ts, Ms, χ₀, u₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrow₁ i]
    · simp [Ts, Ms, χ₀, u₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrow₂ i]
  rcases exists_common_orthonormalBasis hInt hOrth with ⟨b, idx, hb⟩
  let U : Matrix V V ℝ := Matrix.of fun k m ↦ (b m).ofLp k
  have hU := basis_toMatrix_orth_diag b
  have hEig : ∀ (k : Fin 3) (j : V), (Ms k).toEuclideanLin (b j) = idx j k • b j := fun k j ↦
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hb j) k)
  have hex : ∃ i₀ : V, inner ℝ u₀ (b i₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hu₀_zero : u₀ = 0 := by
      rw [← b.sum_repr u₀]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, hall j, zero_smul]
    have h1 : (1 : ℝ) = 0 :=
      congrFun (congrArg WithLp.ofLp hu₀_zero) (Classical.choice ‹Nonempty V›)
    exact one_ne_zero h1
  obtain ⟨i₀, hi₀_ne⟩ := hex
  have hi₀_idx : idx i₀ = χ₀ := by
    ext k
    have hu₀k : Ts k u₀ = χ₀ k • u₀ :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hu₀_mem k)
    have hsym := (hTs k) u₀ (b i₀)
    change inner ℝ (Ts k u₀) (b i₀) = inner ℝ u₀ ((Ms k).toEuclideanLin (b i₀)) at hsym
    rw [hu₀k, hEig k i₀, inner_smul_left, inner_smul_right, conj_trivial] at hsym
    exact (mul_right_cancel₀ hi₀_ne hsym).symm
  have hconst : ∀ j : V, U j i₀ = N⁻¹ * ∑ m : V, U m i₀ := fun j ↦ by
    have hP := congrArg (fun z : EuclideanSpace ℝ V ↦ z j) (hEig 0 i₀)
    have hUeq : ∀ m, b i₀ m = U m i₀ := fun _ ↦ rfl
    simpa [Ms, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, P₀, ← Finset.mul_sum, hi₀_idx, χ₀,
      hUeq] using hP.symm
  exact ⟨U, fun j ↦ idx j 1, fun j ↦ idx j 2, i₀, N⁻¹ * ∑ m : V, U m i₀, hU.1, hU.2.1,
    hU.2.2 L₁ _ (hEig 1), hU.2.2 L₂ _ (hEig 2), hconst,
    by simp [hi₀_idx, χ₀], by simp [hi₀_idx, χ₀]⟩

/-- Existence of an orthogonal eigenbasis `U` for symmetric zero-row-sum `L₁` with constant
column `i₀` (`μ₁ i₀ = 0`). -/
theorem exists_orth_diag_const_col [Nonempty V] {L₁ : Matrix V V ℝ}
    (hL₁ : L₁.IsSymm) (hrow₁ : ∀ i, ∑ j, L₁ i j = 0) :
    ∃ (U : Matrix V V ℝ) (μ₁ : V → ℝ) (i₀ : V) (c : ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * L₁ * U = Matrix.diagonal μ₁ ∧ (∀ j, U j i₀ = c) ∧ μ₁ i₀ = 0 := by
  obtain ⟨U, μ₁, _, i₀, c, hUTU, hUUT, hdiag₁, _, hconst, hμ₁0, _⟩ :=
    exists_simultaneous_orth_diag_const_col hL₁ Matrix.isSymm_zero (by simp) hrow₁ (fun _ ↦ by simp)
  exact ⟨U, μ₁, i₀, c, hUTU, hUUT, hdiag₁, hconst, hμ₁0⟩

end EigenbasisAndDecoupling

section NonRegularSanityCheck

/-- Non-vacuity witness: the 3-node path graph `0 - 1 - 2` (`Fin 3`) is binary loopless and
symmetric, is **not** regular (`deg 0 = 1 ≠ 2 = deg 1`), yet with `g₁ x y = y - x`, `g₂ = 0` it
admits global synchronization under `fullAdaptive_sync_sol_noninvasive`. -/
theorem path3_nonregular_noninvasive_witness :
    let a₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then 1 else 0
    let g₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x y ↦ y - x
    let g₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    IsBinaryPairwiseAdj a₁ ∧ a₁.IsSymm ∧ (¬ ∃ r₁, HasRegularPairwiseDegree a₁ r₁) ∧
      IsNoninvasivePairwise g₁ ∧ IsNoninvasiveTriadic g₂ ∧
      (∀ (σ₁ σ₂ ε₁ ε₂ : ℝ) (a₂ : Fin 3 → Fin 3 → Fin 3 → ℝ)
        (f : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (h₁ h₂ : (Fin 1 → ℝ) → ℝ)
        (s : ℝ → Fin 1 → ℝ), (∀ t, HasDerivAt s (f (s t)) t) →
        IsNoninvFullSol σ₁ σ₂ ε₁ ε₂ a₁ a₂ f g₁ g₂ h₁ h₂
          (fun t _ ↦ s t) (fun _ ↦ noninvSyncWeight1 a₁ (h₁ 0))
          (fun _ ↦ noninvSyncWeight2 a₂ (h₂ 0))) := by
  intro a₁ g₁ g₂
  refine ⟨⟨fun i ↦ by simp [a₁], fun i j ↦ by by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val <;>
      simp [a₁, h]⟩, ?_, ?_, fun s ↦ sub_self s, fun _ ↦ rfl, ?_⟩
  · ext i j; simp [a₁, or_comm]
  · rintro ⟨r₁, hr₁⟩
    have h0 : ∑ j : Fin 3, a₁ 0 j = r₁ := hr₁ 0
    have h1 : ∑ j : Fin 3, a₁ 1 j = r₁ := hr₁ 1
    simp only [a₁, Matrix.of_apply, Fin.sum_univ_three] at h0 h1; norm_num at h0 h1; linarith
  · exact fun σ₁ σ₂ ε₁ ε₂ a₂ f h₁ h₂ s hs ↦
      fullAdaptive_sync_sol_noninvasive σ₁ σ₂ ε₁ ε₂ a₁ a₂ h₁ h₂
        (fun s ↦ sub_self s) (fun _ ↦ rfl) hs

end NonRegularSanityCheck

end Papers.arxiv_2408_12235
