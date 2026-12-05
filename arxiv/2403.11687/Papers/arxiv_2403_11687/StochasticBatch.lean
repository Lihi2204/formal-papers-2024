module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2403_11687.StochasticLinearSolver

/-!
# Mini-Batch Estimators and Variance Bounds for Nonsmooth Stochastic Implicit Differentiation

Formalizes the mini-batch estimators $\bar{T}$, $\bar{T}'$, $\bar{\Phi}$,
$\partial_2 \bar{\Phi}$ \eqref{eq:partialphibar}, the composite mini-batch conservative derivative
sets $\D{\bar{T}}$ and $\D{\bar{\Phi}}$ \eqref{eq:derphibar}, the membership
$\partial_2 \bar{\Phi}(u, \lambda) \in \D{\bar{\Phi},2}(u, \lambda)$, general Hilbert-space and
finite-dimensional operator-norm mini-batch mean and variance bounds, and their concrete
specializations under Assumption `ass:variance` for `arXiv:2403.11687v1` (Section 5 and
Appendix D).

## Main declarations

- `Papers.arxiv_2403_11687.tBar`, `Papers.arxiv_2403_11687.tDerivBar`,
  `Papers.arxiv_2403_11687.phiBar`, `Papers.arxiv_2403_11687.dPhi₂Bar`: mini-batch inner map,
  selected conservative derivative, composite map, and second partial derivative
  \eqref{eq:partialphibar}.
- `Papers.arxiv_2403_11687.DTBar`, `Papers.arxiv_2403_11687.DPhiBar`,
  `Papers.arxiv_2403_11687.DPhiBar₂`, `Papers.arxiv_2403_11687.dPhi₂Bar_mem_DPhiBar₂`:
  mini-batch conservative derivative sets \eqref{eq:derphibar} and inclusion of
  $\partial_2 \bar{\Phi}$ in $\D{\bar{\Phi},2}$.
- `Papers.arxiv_2403_11687.hilbert_minibatch_mean`,
  `Papers.arxiv_2403_11687.hilbert_minibatch_var_eq`,
  `Papers.arxiv_2403_11687.hilbert_minibatch_var_le`: expectation and $O(1/J)$ variance bounds
  for independent Hilbert-space averages.
- `Papers.arxiv_2403_11687.clm_minibatch_mean`,
  `Papers.arxiv_2403_11687.clm_minibatch_var_le`: expectation and operator-norm variance bound
  with factor $\min(p, n) / J$ on `Euc n →L[ℝ] Euc p`.
- `Papers.arxiv_2403_11687.tBar_memLp`, `Papers.arxiv_2403_11687.tDerivBar_memLp`,
  `Papers.arxiv_2403_11687.tBar_mean`, `Papers.arxiv_2403_11687.tBar_var_le`,
  `Papers.arxiv_2403_11687.tDerivBar_mean`, `Papers.arxiv_2403_11687.block₂_tDerivBar_mean`,
  `Papers.arxiv_2403_11687.block₂_tDerivBar_var_le`: mini-batch `MemLp`, unbiasedness, and
  variance bounds specialized to `AssVariance`.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Section 5 (lines 542–559): `Papers.arxiv_2403_11687.tBar`,
    `Papers.arxiv_2403_11687.tDerivBar`, `Papers.arxiv_2403_11687.phiBar`, and
    `Papers.arxiv_2403_11687.dPhi₂Bar` (\eqref{eq:partialphibar}).
  - Appendix D (lines 1188–1194): `Papers.arxiv_2403_11687.DTBar`,
    `Papers.arxiv_2403_11687.DPhiBar` (\eqref{eq:derphibar}),
    `Papers.arxiv_2403_11687.DPhiBar₂`, and `Papers.arxiv_2403_11687.dPhi₂Bar_mem_DPhiBar₂`.
  - Appendix D (lines 1312–1316, 1363–1366): `Papers.arxiv_2403_11687.tBar_mean`,
    `Papers.arxiv_2403_11687.tBar_var_le`, `Papers.arxiv_2403_11687.block₂_tDerivBar_mean`,
    and `Papers.arxiv_2403_11687.block₂_tDerivBar_var_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped RealInnerProductSpace

/-! ### Mini-Batch Estimators and Composite Conservative Derivatives -/

/-- Mini-batch estimator
$\bar{T}(u, \lambda) = \frac{1}{J} \sum_{j=1}^J \hat{T}_{x_j}(u, \lambda)$
for a sample batch `xBatch : Fin J → Ξ`. -/
noncomputable def tBar {d m J : ℕ} {Ξ : Type*}
    (tHat : Ξ → EucSum d m → Euc d) (xBatch : Fin J → Ξ) (z : EucSum d m) : Euc d :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, tHat (xBatch j) z

lemma tBar_def {d m J : ℕ} {Ξ : Type*}
    (tHat : Ξ → EucSum d m → Euc d) (xBatch : Fin J → Ξ) :
    tBar tHat xBatch = fun z ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, tHat (xBatch j) z := by rfl

@[simp] lemma tBar_apply {d m J : ℕ} {Ξ : Type*}
    (tHat : Ξ → EucSum d m → Euc d) (xBatch : Fin J → Ξ) (z : EucSum d m) :
    tBar tHat xBatch z = (J : ℝ)⁻¹ • ∑ j : Fin J, tHat (xBatch j) z := by rfl

/-- Mini-batch selected conservative derivative
$\bar{T}'(u, \lambda) = \frac{1}{J} \sum_{j=1}^J \hat{T}'_{x_j}(u, \lambda)$. -/
noncomputable def tDerivBar {d m J : ℕ} {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (z : EucSum d m) : EucSum d m →L[ℝ] Euc d :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, tHatDeriv (xBatch j) z

lemma tDerivBar_def {d m J : ℕ} {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d)) (xBatch : Fin J → Ξ) :
    tDerivBar tHatDeriv xBatch =
      fun z ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, tHatDeriv (xBatch j) z := by rfl

@[simp] lemma tDerivBar_apply {d m J : ℕ} {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (z : EucSum d m) :
    tDerivBar tHatDeriv xBatch z = (J : ℝ)⁻¹ • ∑ j : Fin J, tHatDeriv (xBatch j) z := by rfl

lemma block₁_tDerivBar {d m J : ℕ} {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (z : EucSum d m) :
    block₁ (tDerivBar tHatDeriv xBatch z) =
      (J : ℝ)⁻¹ • ∑ j : Fin J, block₁ (tHatDeriv (xBatch j) z) := by
  ext x
  simp [tDerivBar_apply]

lemma block₂_tDerivBar {d m J : ℕ} {Ξ : Type*}
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (z : EucSum d m) :
    block₂ (tDerivBar tHatDeriv xBatch z) =
      (J : ℝ)⁻¹ • ∑ j : Fin J, block₂ (tHatDeriv (xBatch j) z) := by
  ext y
  simp [tDerivBar_apply]

/-- Mini-batch composite mapping $\bar{\Phi}(u, \lambda) = G(\bar{T}(u, \lambda), \lambda)$. -/
noncomputable def phiBar {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (xBatch : Fin J → Ξ) (z : EucSum d m) : Euc d :=
  C.gMap (pair2 (tBar tHat xBatch z) (snd2 d m z))

lemma phiBar_def {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d) (xBatch : Fin J → Ξ) :
    phiBar C tHat xBatch =
      fun z ↦ C.gMap (pair2 (tBar tHat xBatch z) (snd2 d m z)) := by rfl

@[simp] lemma phiBar_apply {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (xBatch : Fin J → Ξ) (z : EucSum d m) :
    phiBar C tHat xBatch z = C.gMap (pair2 (tBar tHat xBatch z) (snd2 d m z)) := by rfl

/-- Mini-batch second partial derivative estimator \eqref{eq:partialphibar}:
$\partial_2 \bar{\Phi}(u, \lambda) = \partial_1 G(\bar{T}(u, \lambda), \lambda)
\partial_2 \bar{T}(u, \lambda) + \partial_2 G(\bar{T}(u, \lambda), \lambda)$. -/
noncomputable def dPhi₂Bar {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) (l : Euc m) : Euc m →L[ℝ] Euc d :=
  (block₁ (C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l))).comp
      (block₂ (tDerivBar tHatDeriv xBatch (pair2 u l))) +
    block₂ (C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l))

lemma dPhi₂Bar_def {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) :
    dPhi₂Bar C tHat tHatDeriv xBatch = fun u l ↦
      (block₁ (C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l))).comp
          (block₂ (tDerivBar tHatDeriv xBatch (pair2 u l))) +
        block₂ (C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l)) := by rfl

@[simp] lemma dPhi₂Bar_apply {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) (l : Euc m) :
    dPhi₂Bar C tHat tHatDeriv xBatch u l =
      (block₁ (C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l))).comp
          (block₂ (tDerivBar tHatDeriv xBatch (pair2 u l))) +
        block₂ (C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l)) := by rfl

/-- Mini-batch conservative derivative set
$\D{\bar{T}}(z) = \frac{1}{J} \sum_{j=1}^J \D{\hat{T}_{x_j}}(z)$ of \eqref{eq:derphibar}. -/
noncomputable def DTBar {d m J : ℕ} {Ξ : Type*}
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (z : EucSum d m) : Set (EucSum d m →L[ℝ] Euc d) :=
  ((J : ℝ)⁻¹ • ·) '' sumSet (fun j : Fin J ↦ DT_hat (xBatch j) z)

lemma DTBar_def {d m J : ℕ} {Ξ : Type*}
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (z : EucSum d m) :
    DTBar DT_hat xBatch z =
      ((J : ℝ)⁻¹ • ·) '' sumSet (fun j : Fin J ↦ DT_hat (xBatch j) z) := by rfl

@[simp] lemma mem_DTBar_iff {d m J : ℕ} {Ξ : Type*}
    {DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {xBatch : Fin J → Ξ} {z : EucSum d m} {M : EucSum d m →L[ℝ] Euc d} :
    M ∈ DTBar DT_hat xBatch z ↔
      ∃ f : Fin J → (EucSum d m →L[ℝ] Euc d),
        (∀ j, f j ∈ DT_hat (xBatch j) z) ∧ (J : ℝ)⁻¹ • ∑ j, f j = M := by
  simp only [DTBar_def, Set.mem_image, mem_sumSet_iff]
  constructor
  · rintro ⟨A, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨∑ j, f j, ⟨f, hf, rfl⟩, rfl⟩

/-- When each selected derivative $\hat{T}'_{x_j}(z)$ belongs to $\D{\hat{T}_{x_j}}(z)$, the
mini-batch average $\bar{T}'(z)$ belongs to $\D{\bar{T}}(z)$. -/
lemma tDerivBar_mem_DTBar {d m J : ℕ} {Ξ : Type*}
    {tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d)}
    {DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {xBatch : Fin J → Ξ} {z : EucSum d m}
    (hmem : ∀ j : Fin J, tHatDeriv (xBatch j) z ∈ DT_hat (xBatch j) z) :
    tDerivBar tHatDeriv xBatch z ∈ DTBar DT_hat xBatch z :=
  mem_DTBar_iff.mpr ⟨fun j ↦ tHatDeriv (xBatch j) z, hmem, (tDerivBar_apply _ _ _).symm⟩

/-- Mini-batch composite conservative derivative set $\D{\bar{\Phi}}(u, \lambda)$ of
\eqref{eq:derphibar}. -/
noncomputable def DPhiBar {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) (l : Euc m) :
    Set (EucSum d m →L[ℝ] Euc d) :=
  compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) (tBar tHat xBatch)
    (DTBar DT_hat xBatch) (pair2 u l)

lemma DPhiBar_def {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) (l : Euc m) :
    DPhiBar C tHat DT_hat xBatch u l =
      compChainLiftSet (selectionDeriv C.gSeq C.gDerivSeq C.gMap) (tBar tHat xBatch)
        (DTBar DT_hat xBatch) (pair2 u l) := by rfl

@[simp] lemma mem_DPhiBar_iff {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    {C : AssContlip D d m rT rG} {tHat : Ξ → EucSum d m → Euc d}
    {DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {xBatch : Fin J → Ξ} {u : Euc d} {l : Euc m} {M : EucSum d m →L[ℝ] Euc d} :
    M ∈ DPhiBar C tHat DT_hat xBatch u l ↔
      ∃ B ∈ selectionDeriv C.gSeq C.gDerivSeq C.gMap
          (pair2 (tBar tHat xBatch (pair2 u l)) l),
        ∃ C' ∈ DTBar DT_hat xBatch (pair2 u l), M = B.comp (blockLift C') := by
  rw [DPhiBar_def, mem_compChainLiftSet_iff, snd2_pair2]

/-- Second partial mini-batch composite conservative derivative $\D{\bar{\Phi},2}(u, \lambda)$. -/
noncomputable def DPhiBar₂ {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) (l : Euc m) :
    Set (Euc m →L[ℝ] Euc d) :=
  block₂ '' DPhiBar C tHat DT_hat xBatch u l

lemma DPhiBar₂_def {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) (l : Euc m) :
    DPhiBar₂ C tHat DT_hat xBatch u l = block₂ '' DPhiBar C tHat DT_hat xBatch u l := by rfl

@[simp] lemma mem_DPhiBar₂_iff {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    {C : AssContlip D d m rT rG} {tHat : Ξ → EucSum d m → Euc d}
    {DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d)}
    {xBatch : Fin J → Ξ} {u : Euc d} {l : Euc m} {M : Euc m →L[ℝ] Euc d} :
    M ∈ DPhiBar₂ C tHat DT_hat xBatch u l ↔
      ∃ A ∈ DPhiBar C tHat DT_hat xBatch u l, block₂ A = M := by
  rw [DPhiBar₂_def]
  exact Iff.rfl

/-- When $\hat{T}'_{x_j}(u, \lambda) \in \D{\hat{T}_{x_j}}(u, \lambda)$ for every $j$ and
$\lambda \in O_\Lambda$, the estimator $\partial_2 \bar{\Phi}(u, \lambda)$ belongs to
$\D{\bar{\Phi},2}(u, \lambda)$. -/
theorem dPhi₂Bar_mem_DPhiBar₂ {D : Real.OMinimalStructure} {d m rT rG J : ℕ} {Ξ : Type*}
    (C : AssContlip D d m rT rG) (tHat : Ξ → EucSum d m → Euc d)
    (tHatDeriv : Ξ → EucSum d m → (EucSum d m →L[ℝ] Euc d))
    (DT_hat : Ξ → EucSum d m → Set (EucSum d m →L[ℝ] Euc d))
    (xBatch : Fin J → Ξ) (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda)
    (hmem : ∀ j : Fin J, tHatDeriv (xBatch j) (pair2 u l) ∈ DT_hat (xBatch j) (pair2 u l)) :
    dPhi₂Bar C tHat tHatDeriv xBatch u l ∈ DPhiBar₂ C tHat DT_hat xBatch u l := by
  let B := C.gDerivSel (pair2 (tBar tHat xBatch (pair2 u l)) l)
  let C' := tDerivBar tHatDeriv xBatch (pair2 u l)
  refine mem_DPhiBar₂_iff.mpr ⟨B.comp (blockLift C'), ?_,
    (block₂_comp_blockLift B C').trans (dPhi₂Bar_apply C tHat tHatDeriv xBatch u l).symm⟩
  exact mem_DPhiBar_iff.mpr
    ⟨B, C.gDerivSel_mem _ (C.pair2_mem_domain hl), C', tDerivBar_mem_DTBar hmem, rfl⟩

/-! ### Hilbert-Space Mini-Batch Mean and Variance Bounds -/

/-- Expectation of a finite mini-batch average of integrable random vectors with common mean `m`
for `1 ≤ J`. -/
theorem hilbert_minibatch_mean {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ} (hJ : 1 ≤ J) {X : Fin J → Ω → E}
    (hX_int : ∀ j : Fin J, Integrable (X j) μ)
    {m : E} (hX_mean : ∀ j : Fin J, ∫ ω, X j ω ∂μ = m) :
    ∫ ω, (J : ℝ)⁻¹ • ∑ j : Fin J, X j ω ∂μ = m := by
  rw [integral_smul, integral_finsetSum Finset.univ fun j _ ↦ hX_int j]
  simp only [hX_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hJ)
  rw [← Nat.cast_smul_eq_nsmul ℝ J m, ← mul_smul, inv_mul_cancel₀ hJ_ne, one_smul]

/-- Exact variance identity for a finite mini-batch average of independent square-integrable
Hilbert-space random vectors with common mean `m` for `1 ≤ J`. -/
theorem hilbert_minibatch_var_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {J : ℕ} (hJ : 1 ≤ J) {X : Fin J → Ω → E}
    (hindep : iIndepFun X μ) (hX_memLp : ∀ j : Fin J, MemLp (X j) 2 μ)
    {m : E} (hX_mean : ∀ j : Fin J, ∫ ω, X j ω ∂μ = m) :
    ∫ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, X j ω - m‖ ^ 2 ∂μ =
      (J : ℝ)⁻¹ ^ 2 * ∑ j : Fin J, ∫ ω, ‖X j ω - m‖ ^ 2 ∂μ := by
  let Y : Fin J → Ω → E := fun j ω ↦ X j ω - m
  have hY_lp : ∀ j : Fin J, MemLp (Y j) 2 μ := fun j ↦ (hX_memLp j).sub (memLp_const m)
  have hY_int : ∀ j : Fin J, Integrable (Y j) μ := fun j ↦ (hY_lp j).integrable one_le_two
  have hY_mean : ∀ j : Fin J, ∫ ω, Y j ω ∂μ = 0 := fun j ↦ by
    rw [integral_sub ((hX_memLp j).integrable one_le_two) (integrable_const m),
      hX_mean j, integral_const, probReal_univ, one_smul, sub_self]
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun _ x ↦ x - m) fun _ ↦ (continuous_sub_right m).measurable
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hJ)
  have havg_eq : ∀ ω, (J : ℝ)⁻¹ • ∑ j : Fin J, X j ω - m =
      (J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω := fun ω ↦ by
    have hsum : ∑ j : Fin J, Y j ω = (∑ j : Fin J, X j ω) - (J : ℝ) • m := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_sub, ← mul_smul, inv_mul_cancel₀ hJ_ne, one_smul]
  have hnorm_eq : ∀ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, X j ω - m‖ ^ 2 =
      (J : ℝ)⁻¹ ^ 2 * ∑ i : Fin J, ∑ j : Fin J, ⟪Y i ω, Y j ω⟫ := fun ω ↦ by
    rw [havg_eq ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  have hinner_int : ∀ i j : Fin J, Integrable (fun ω ↦ ⟪Y i ω, Y j ω⟫) μ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa only [real_inner_self_eq_norm_sq] using
        (memLp_two_iff_integrable_sq_norm (hY_lp i).aestronglyMeasurable).1 (hY_lp i)
    · exact (hY_indep.indepFun hij).integrable_bilin (hY_int i) (hY_int j)
        (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  have hcross_zero : ∀ i j : Fin J, i ≠ j → ∫ ω, ⟪Y i ω, Y j ω⟫ ∂μ = 0 := by
    intro i j hij
    have hbil := (hY_indep.indepFun hij).integral_bilin (hY_int i) (hY_int j)
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
    change ∫ ω, ⟪Y i ω, Y j ω⟫ ∂μ = ⟪∫ ω, Y i ω ∂μ, ∫ ω, Y j ω ∂μ⟫ at hbil
    rw [hbil, hY_mean i, hY_mean j, inner_zero_left]
  have hsum_int : ∀ i : Fin J, Integrable (fun ω ↦ ∑ j : Fin J, ⟪Y i ω, Y j ω⟫) μ := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hinner_int i j
  calc ∫ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, X j ω - m‖ ^ 2 ∂μ
      = ∫ ω, (J : ℝ)⁻¹ ^ 2 * ∑ i : Fin J, ∑ j : Fin J, ⟪Y i ω, Y j ω⟫ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall hnorm_eq)
    _ = (J : ℝ)⁻¹ ^ 2 * ∫ ω, ∑ i : Fin J, ∑ j : Fin J, ⟪Y i ω, Y j ω⟫ ∂μ :=
          integral_const_mul _ _
    _ = (J : ℝ)⁻¹ ^ 2 * ∑ i : Fin J, ∫ ω, ∑ j : Fin J, ⟪Y i ω, Y j ω⟫ ∂μ := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
    _ = (J : ℝ)⁻¹ ^ 2 * ∑ i : Fin J, ∑ j : Fin J, ∫ ω, ⟪Y i ω, Y j ω⟫ ∂μ := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun j _ ↦ hinner_int i j]
    _ = (J : ℝ)⁻¹ ^ 2 * ∑ i : Fin J, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hji ↦ hcross_zero i j hji.symm)
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          simp only [real_inner_self_eq_norm_sq]

/-- $O(1/J)$ variance bound for a finite mini-batch average of independent square-integrable
Hilbert-space random vectors with common mean `m` and componentwise variance bound `V`. -/
theorem hilbert_minibatch_var_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {J : ℕ} (hJ : 1 ≤ J) {X : Fin J → Ω → E}
    (hindep : iIndepFun X μ) (hX_memLp : ∀ j : Fin J, MemLp (X j) 2 μ)
    {m : E} (hX_mean : ∀ j : Fin J, ∫ ω, X j ω ∂μ = m)
    {V : ℝ} (hX_var : ∀ j : Fin J, ∫ ω, ‖X j ω - m‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, X j ω - m‖ ^ 2 ∂μ ≤ V / J := by
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hJ)
  rw [hilbert_minibatch_var_eq hJ hindep hX_memLp hX_mean]
  calc (J : ℝ)⁻¹ ^ 2 * ∑ j : Fin J, ∫ ω, ‖X j ω - m‖ ^ 2 ∂μ
      ≤ (J : ℝ)⁻¹ ^ 2 * ∑ _j : Fin J, V :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hX_var j) (sq_nonneg _)
    _ = (J : ℝ)⁻¹ ^ 2 * ((J : ℝ) * V) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = V / J := by field_simp [hJ_ne]

/-! ### Finite-Dimensional Operator-Norm Mini-Batch Bounds -/

private lemma opNorm_sq_le_sum_basisFun {n p : ℕ} (A : Euc n →L[ℝ] Euc p) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin n, ‖A (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  set S : ℝ := ∑ i : Fin n, ‖A (e i)‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖A‖ ≤ √S := by
    refine ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg S) fun x ↦ ?_
    have hx_repr : x = ∑ i : Fin n, x i • e i := by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x
      simp only [EuclideanSpace.basisFun_repr] at h
      exact h.symm
    have hAx : A x = ∑ i : Fin n, x i • A (e i) := by
      nth_rw 1 [hx_repr]
      simp only [map_sum, map_smul]
    have hnorm_le : ‖A x‖ ≤ ∑ i : Fin n, |x i| * ‖A (e i)‖ := by
      rw [hAx]
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
    have hcs : (∑ i : Fin n, |x i| * ‖A (e i)‖) ^ 2 ≤
        (∑ i : Fin n, |x i| ^ 2) * (∑ i : Fin n, ‖A (e i)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |x i|) (fun i ↦ ‖A (e i)‖)
    have hx_sq : ∑ i : Fin n, |x i| ^ 2 = ‖x‖ ^ 2 := by
      simp_rw [sq_abs]
      exact (EuclideanSpace.real_norm_sq_eq x).symm
    have hsq : ‖A x‖ ^ 2 ≤ (√S * ‖x‖) ^ 2 := by
      calc ‖A x‖ ^ 2
          ≤ (∑ i : Fin n, |x i| * ‖A (e i)‖) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr hnorm_le
        _ ≤ ‖x‖ ^ 2 * S := by simpa only [hx_sq] using hcs
        _ = (√S * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS_nonneg, mul_comm]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  calc ‖A‖ ^ 2
      ≤ (√S) ^ 2 := sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg S) |>.mpr hop
    _ = S := Real.sq_sqrt hS_nonneg

private lemma clm_minibatch_var_le_domain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p J : ℕ} (hJ : 1 ≤ J) {Z : Fin J → Ω → (Euc n →L[ℝ] Euc p)}
    (hindep : iIndepFun Z μ) (hZ_memLp : ∀ j : Fin J, MemLp (Z j) 2 μ)
    {M : Euc n →L[ℝ] Euc p} (hZ_mean : ∀ j : Fin J, ∫ ω, Z j ω ∂μ = M)
    {V : ℝ} (hZ_var : ∀ j : Fin J, ∫ ω, ‖Z j ω - M‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω - M‖ ^ 2 ∂μ ≤ ((n : ℝ) * V) / J := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let Zbar : Ω → (Euc n →L[ℝ] Euc p) := fun ω ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω
  have hZbar_lp : MemLp Zbar 2 μ := by
    have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin J, Z j ω) 2 μ := by
      have h := memLp_finsetSum' (Finset.univ : Finset (Fin J)) fun j _ ↦ hZ_memLp j
      convert h using 1
      ext ω
      simp only [Finset.sum_apply]
    exact hsum_lp.const_smul (J : ℝ)⁻¹
  have hint_Zbar : Integrable (fun ω ↦ ‖Zbar ω - M‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hZbar_lp.sub (memLp_const M)).aestronglyMeasurable).1
      (hZbar_lp.sub (memLp_const M))
  have hcol_bound : ∀ i : Fin n,
      ∫ ω, ‖(Zbar ω - M) (e i)‖ ^ 2 ∂μ ≤ V / J := by
    intro i
    let ev : (Euc n →L[ℝ] Euc p) →L[ℝ] Euc p := ContinuousLinearMap.apply ℝ (Euc p) (e i)
    have hX_indep : iIndepFun (fun j ω ↦ Z j ω (e i)) μ :=
      hindep.comp (fun _ A ↦ A (e i)) fun _ ↦ ContinuousLinearMap.measurable_apply (e i)
    have hX_lp : ∀ j : Fin J, MemLp (fun ω ↦ Z j ω (e i)) 2 μ := fun j ↦
      ev.comp_memLp' (hZ_memLp j)
    have hX_mean : ∀ j : Fin J, ∫ ω, Z j ω (e i) ∂μ = M (e i) := fun j ↦ by
      change ∫ ω, ev (Z j ω) ∂μ = ev M
      rw [ev.integral_comp_comm ((hZ_memLp j).integrable one_le_two), hZ_mean j]
    have hX_var : ∀ j : Fin J, ∫ ω, ‖Z j ω (e i) - M (e i)‖ ^ 2 ∂μ ≤ V := by
      intro j
      have hsub_lp : MemLp (fun ω ↦ Z j ω (e i) - M (e i)) 2 μ :=
        (hX_lp j).sub (memLp_const (M (e i)))
      have hint_col : Integrable (fun ω ↦ ‖Z j ω (e i) - M (e i)‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).1 hsub_lp
      have hint_op : Integrable (fun ω ↦ ‖Z j ω - M‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm
          ((hZ_memLp j).sub (memLp_const M)).aestronglyMeasurable).1
          ((hZ_memLp j).sub (memLp_const M))
      have hpt : ∀ ω, ‖Z j ω (e i) - M (e i)‖ ^ 2 ≤ ‖Z j ω - M‖ ^ 2 := fun ω ↦ by
        have hn : ‖Z j ω (e i) - M (e i)‖ ≤ ‖Z j ω - M‖ := by
          calc ‖Z j ω (e i) - M (e i)‖
              = ‖(Z j ω - M) (e i)‖ := by simp
            _ ≤ ‖Z j ω - M‖ * ‖e i‖ := (Z j ω - M).le_opNorm (e i)
            _ = ‖Z j ω - M‖ := by rw [e.norm_eq_one i, mul_one]
        exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hn
      exact (integral_mono hint_col hint_op hpt).trans (hZ_var j)
    have happly : ∀ ω, (Zbar ω - M) (e i) =
        (J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω (e i) - M (e i) := fun ω ↦ by
      simp only [Zbar, sub_apply, smul_apply, sum_apply]
    simp_rw [happly]
    exact hilbert_minibatch_var_le hJ hX_indep hX_lp hX_mean hX_var
  have hint_col_bar : ∀ i : Fin n, Integrable (fun ω ↦ ‖(Zbar ω - M) (e i)‖ ^ 2) μ := fun i ↦ by
    let ev : (Euc n →L[ℝ] Euc p) →L[ℝ] Euc p := ContinuousLinearMap.apply ℝ (Euc p) (e i)
    have hlp : MemLp (fun ω ↦ ev (Zbar ω - M)) 2 μ :=
      ev.comp_memLp' (hZbar_lp.sub (memLp_const M))
    exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).1 hlp
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, ‖(Zbar ω - M) (e i)‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_col_bar i
  calc ∫ ω, ‖Zbar ω - M‖ ^ 2 ∂μ
      ≤ ∫ ω, ∑ i : Fin n, ‖(Zbar ω - M) (e i)‖ ^ 2 ∂μ :=
          integral_mono hint_Zbar hint_sum fun ω ↦ opNorm_sq_le_sum_basisFun (Zbar ω - M)
    _ = ∑ i : Fin n, ∫ ω, ‖(Zbar ω - M) (e i)‖ ^ 2 ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦ hint_col_bar i
    _ ≤ ∑ _i : Fin n, V / J := Finset.sum_le_sum fun i _ ↦ hcol_bound i
    _ = ((n : ℝ) * V) / J := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_assoc']

/-- Expectation of a finite mini-batch average of integrable operator-valued random variables
`Z j : Ω → (Euc n →L[ℝ] Euc p)` with common mean `M`. -/
theorem clm_minibatch_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p J : ℕ} (hJ : 1 ≤ J) {Z : Fin J → Ω → (Euc n →L[ℝ] Euc p)}
    (hZ_int : ∀ j : Fin J, Integrable (Z j) μ)
    {M : Euc n →L[ℝ] Euc p} (hZ_mean : ∀ j : Fin J, ∫ ω, Z j ω ∂μ = M) :
    ∫ ω, (J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω ∂μ = M :=
  hilbert_minibatch_mean hJ hZ_int hZ_mean

/-- Operator-norm mini-batch variance bound on `Euc n →L[ℝ] Euc p`: for `1 ≤ J` independent
square-integrable operator-valued random variables with common mean `M` and variance bound `V`,
$$\mathbb{E}\Big\lVert \frac{1}{J} \sum_{j=1}^J Z_j - M \Big\rVert^2
\le \frac{\min(p, n) \cdot V}{J}.$$ -/
theorem clm_minibatch_var_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p J : ℕ} (hJ : 1 ≤ J) {Z : Fin J → Ω → (Euc n →L[ℝ] Euc p)}
    (hindep : iIndepFun Z μ) (hZ_memLp : ∀ j : Fin J, MemLp (Z j) 2 μ)
    {M : Euc n →L[ℝ] Euc p} (hZ_mean : ∀ j : Fin J, ∫ ω, Z j ω ∂μ = M)
    {V : ℝ} (hZ_var : ∀ j : Fin J, ∫ ω, ‖Z j ω - M‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω - M‖ ^ 2 ∂μ ≤ ((min p n : ℝ) * V) / J := by
  by_cases hpn : p ≤ n
  · rw [min_eq_left (Nat.cast_le.mpr hpn)]
    let adjEquiv : (Euc n →L[ℝ] Euc p) ≃ₗᵢ[ℝ] (Euc p →L[ℝ] Euc n) :=
      ContinuousLinearMap.adjoint
    let adjCLM : (Euc n →L[ℝ] Euc p) →L[ℝ] (Euc p →L[ℝ] Euc n) :=
      adjEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    have hadj_indep : iIndepFun (fun j ω ↦ (Z j ω).adjoint) μ :=
      hindep.comp (fun _ A ↦ A.adjoint) fun _ ↦ adjCLM.continuous.measurable
    have hadj_lp : ∀ j : Fin J, MemLp (fun ω ↦ (Z j ω).adjoint) 2 μ := fun j ↦
      adjCLM.comp_memLp' (hZ_memLp j)
    have hadj_mean : ∀ j : Fin J, ∫ ω, (Z j ω).adjoint ∂μ = M.adjoint := fun j ↦ by
      change ∫ ω, adjCLM (Z j ω) ∂μ = adjCLM M
      rw [adjCLM.integral_comp_comm ((hZ_memLp j).integrable one_le_two), hZ_mean j]
    have hadj_var : ∀ j : Fin J, ∫ ω, ‖(Z j ω).adjoint - M.adjoint‖ ^ 2 ∂μ ≤ V := fun j ↦ by
      have heq : ∀ ω, ‖(Z j ω).adjoint - M.adjoint‖ ^ 2 = ‖Z j ω - M‖ ^ 2 := fun ω ↦ by
        rw [← map_sub, norm_adjoint]
      simp_rw [heq]
      exact hZ_var j
    have hadj_bound := clm_minibatch_var_le_domain hJ hadj_indep hadj_lp hadj_mean hadj_var
    have hnorm_bar : ∀ ω, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω - M‖ ^ 2 =
        ‖(J : ℝ)⁻¹ • ∑ j : Fin J, (Z j ω).adjoint - M.adjoint‖ ^ 2 := fun ω ↦ by
      rw [← norm_adjoint, map_sub, map_smul, map_sum]
    simp_rw [hnorm_bar]
    exact hadj_bound
  · have hnp : n ≤ p := le_of_not_ge hpn
    rw [min_eq_right (Nat.cast_le.mpr hnp)]
    exact clm_minibatch_var_le_domain hJ hindep hZ_memLp hZ_mean hZ_var

/-! ### Specializations to `AssVariance` (`tBar` and `tDerivBar`) -/

private lemma measurable_tHat_at {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (u : Euc d) (l : Euc m) :
    Measurable (fun x : Ξ ↦ V.tHat x (pair2 u l)) :=
  V.measurable_tHat.comp (measurable_id.prodMk (measurable_const (a := (u, l))))

private lemma measurable_tHatDeriv_at {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (u : Euc d) (l : Euc m) :
    Measurable (fun x : Ξ ↦ V.tHatDeriv x (pair2 u l)) :=
  V.measurable_tHatDeriv.comp (measurable_id.prodMk (measurable_const (a := (u, l))))

private lemma memLp_comp_of_map_eq {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure Ω} {ξ ξ' : Ω → Ξ}
    (hξ : Measurable ξ) (hξ' : Measurable ξ') (hlaw : μ.map ξ' = μ.map ξ)
    {f : Ξ → E} (hf_meas : Measurable f) (hf_lp : MemLp (fun ω ↦ f (ξ ω)) 2 μ) :
    MemLp (fun ω ↦ f (ξ' ω)) 2 μ := by
  have hmap : MemLp f 2 (μ.map ξ) :=
    (memLp_map_measure_iff hf_meas.aestronglyMeasurable hξ.aemeasurable).mpr hf_lp
  exact (hlaw.symm ▸ hmap).comp_of_map hξ'.aemeasurable

private lemma integral_comp_of_map_eq {Ω Ξ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure Ω} {ξ ξ' : Ω → Ξ}
    (hξ : Measurable ξ) (hξ' : Measurable ξ') (hlaw : μ.map ξ' = μ.map ξ)
    {f : Ξ → E} (hf_meas : Measurable f) :
    ∫ ω, f (ξ' ω) ∂μ = ∫ ω, f (ξ ω) ∂μ := by
  rw [← integral_map hξ'.aemeasurable hf_meas.aestronglyMeasurable, hlaw,
    integral_map hξ.aemeasurable hf_meas.aestronglyMeasurable]

/-- Square-integrability (`MemLp · 2 μ`) of the mini-batch inner estimator $\bar{T}(u, \lambda)$
under `AssVariance`. -/
theorem tBar_memLp {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ) (u : Euc d) (l : Euc m) :
    MemLp (fun ω ↦ tBar V.tHat (fun j ↦ ξBatch j ω) (pair2 u l)) 2 μ := by
  have hcomp_lp : ∀ j : Fin J, MemLp (fun ω ↦ V.tHat (ξBatch j ω) (pair2 u l)) 2 μ := fun j ↦
    memLp_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) (measurable_tHat_at V u l)
      (V.memLp_tHat u l)
  have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin J, V.tHat (ξBatch j ω) (pair2 u l)) 2 μ := by
    have h := memLp_finsetSum' (Finset.univ : Finset (Fin J)) fun j _ ↦ hcomp_lp j
    convert h using 1
    ext ω
    simp only [Finset.sum_apply]
  simp_rw [tBar_apply]
  exact hsum_lp.const_smul (J : ℝ)⁻¹

/-- Square-integrability (`MemLp · 2 μ`) of the mini-batch derivative estimator
$\bar{T}'(u, \lambda)$ under `AssVariance`. -/
theorem tDerivBar_memLp {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ) (u : Euc d) (l : Euc m) :
    MemLp (fun ω ↦ tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)) 2 μ := by
  have hcomp_lp : ∀ j : Fin J, MemLp (fun ω ↦ V.tHatDeriv (ξBatch j ω) (pair2 u l)) 2 μ :=
    fun j ↦ memLp_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j)
      (measurable_tHatDeriv_at V u l) (V.memLp_tHatDeriv u l)
  have hsum_lp : MemLp (fun ω ↦ ∑ j : Fin J, V.tHatDeriv (ξBatch j ω) (pair2 u l)) 2 μ := by
    have h := memLp_finsetSum' (Finset.univ : Finset (Fin J)) fun j _ ↦ hcomp_lp j
    convert h using 1
    ext ω
    simp only [Finset.sum_apply]
  simp_rw [tDerivBar_apply]
  exact hsum_lp.const_smul (J : ℝ)⁻¹

/-- Unbiasedness of the mini-batch estimator $\bar{T}(u, \lambda)$ for $J \ge 1$. -/
theorem tBar_mean {D : Real.OMinimalStructure} {d m rT rG J : ℕ} (hJ : 1 ≤ J)
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ∫ ω, tBar V.tHat (fun j ↦ ξBatch j ω) (pair2 u l) ∂μ = C.tMap (pair2 u l) := by
  have hX_int : ∀ j : Fin J, Integrable (fun ω ↦ V.tHat (ξBatch j ω) (pair2 u l)) μ := fun j ↦
    (memLp_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) (measurable_tHat_at V u l)
      (V.memLp_tHat u l)).integrable one_le_two
  have hX_mean : ∀ j : Fin J, ∫ ω, V.tHat (ξBatch j ω) (pair2 u l) ∂μ = C.tMap (pair2 u l) :=
    fun j ↦ (integral_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j)
      (measurable_tHat_at V u l)).trans (V.unbiased_tHat u l hl)
  simpa only [tBar_apply] using hilbert_minibatch_mean hJ hX_int hX_mean

/-- Mini-batch variance bound for $\bar{T}(u, \lambda)$ under `AssVariance`:
$$\mathbb{E}\lVert \bar{T}(u, \lambda) - T(u, \lambda) \rVert^2 \le
\frac{\sigma_1 + \sigma_2 \lVert u - T(u, \lambda) \rVert^2}{J}.$$ -/
theorem tBar_var_le {D : Real.OMinimalStructure} {d m rT rG J : ℕ} (hJ : 1 ≤ J)
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_indep : iIndepFun ξBatch μ) (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.Λ) :
    ∫ ω, ‖tBar V.tHat (fun j ↦ ξBatch j ω) (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2 ∂μ ≤
      (V.sigma1 + V.sigma2 * ‖u - C.tMap (pair2 u l)‖ ^ 2) / J := by
  have hlO : l ∈ C.openLambda := C.subset_O hl
  have hX_indep : iIndepFun (fun j ω ↦ V.tHat (ξBatch j ω) (pair2 u l)) μ :=
    hξ_indep.comp (fun _ x ↦ V.tHat x (pair2 u l)) fun _ ↦ measurable_tHat_at V u l
  have hX_lp : ∀ j : Fin J, MemLp (fun ω ↦ V.tHat (ξBatch j ω) (pair2 u l)) 2 μ := fun j ↦
    memLp_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) (measurable_tHat_at V u l)
      (V.memLp_tHat u l)
  have hX_mean : ∀ j : Fin J, ∫ ω, V.tHat (ξBatch j ω) (pair2 u l) ∂μ = C.tMap (pair2 u l) :=
    fun j ↦ (integral_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j)
      (measurable_tHat_at V u l)).trans (V.unbiased_tHat u l hlO)
  have hX_var : ∀ j : Fin J,
      ∫ ω, ‖V.tHat (ξBatch j ω) (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2 ∂μ ≤
        V.sigma1 + V.sigma2 * ‖u - C.tMap (pair2 u l)‖ ^ 2 := by
    intro j
    have hsq_meas : Measurable (fun x : Ξ ↦ ‖V.tHat x (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2) :=
      ((measurable_tHat_at V u l).sub measurable_const).norm.pow_const 2
    rw [integral_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) hsq_meas]
    have hvar := V.var_tHat u l hl
    rwa [vecVar_def, V.unbiased_tHat u l hlO] at hvar
  simpa only [tBar_apply] using hilbert_minibatch_var_le hJ hX_indep hX_lp hX_mean hX_var

/-- Unbiasedness of the mini-batch conservative derivative estimator $\bar{T}'(u, \lambda)$ for
$J \ge 1$. -/
theorem tDerivBar_mean {D : Real.OMinimalStructure} {d m rT rG J : ℕ} (hJ : 1 ≤ J)
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ∫ ω, tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l) ∂μ =
      C.tDerivSel (pair2 u l) := by
  have hX_int : ∀ j : Fin J,
      Integrable (fun ω ↦ V.tHatDeriv (ξBatch j ω) (pair2 u l)) μ := fun j ↦
    (memLp_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) (measurable_tHatDeriv_at V u l)
      (V.memLp_tHatDeriv u l)).integrable one_le_two
  have hX_mean : ∀ j : Fin J,
      ∫ ω, V.tHatDeriv (ξBatch j ω) (pair2 u l) ∂μ = C.tDerivSel (pair2 u l) := fun j ↦
    (integral_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j)
      (measurable_tHatDeriv_at V u l)).trans (V.unbiased_tHatDeriv u l hl)
  simpa only [tDerivBar_apply] using hilbert_minibatch_mean hJ hX_int hX_mean

/-- Unbiasedness of the second block $\partial_2 \bar{T}(u, \lambda)$ of the mini-batch
derivative estimator for $J \ge 1$. -/
theorem block₂_tDerivBar_mean {D : Real.OMinimalStructure} {d m rT rG J : ℕ} (hJ : 1 ≤ J)
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.openLambda) :
    ∫ ω, block₂ (tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)) ∂μ =
      block₂ (C.tDerivSel (pair2 u l)) := by
  let hlin_b2 : (EucSum d m →L[ℝ] Euc d) →L[ℝ] (Euc m →L[ℝ] Euc d) :=
    (ContinuousLinearMap.compL ℝ (Euc m) (EucSum d m) (Euc d)).flip (inr2 d m)
  have hint : Integrable (fun ω ↦ tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)) μ :=
    (tDerivBar_memLp V hξ_meas hξ_law u l).integrable one_le_two
  change ∫ ω, hlin_b2 (tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)) ∂μ =
    hlin_b2 (C.tDerivSel (pair2 u l))
  rw [hlin_b2.integral_comp_comm hint, tDerivBar_mean hJ V hξ_meas hξ_law u hl]

/-- Operator-norm mini-batch variance bound for $\partial_2 \bar{T}(u, \lambda)$ under
`AssVariance`:
$$\mathbb{E}\lVert \partial_2 \bar{T}(u, \lambda) - \partial_2 T(u, \lambda) \rVert^2 \le
\frac{\min(d, m) \cdot \sigma'_2}{J}.$$ -/
theorem block₂_tDerivBar_var_le {D : Real.OMinimalStructure} {d m rT rG J : ℕ} (hJ : 1 ≤ J)
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ} (V : AssVariance C μ ξ)
    {ξBatch : Fin J → Ω → Ξ} (hξ_meas : ∀ j : Fin J, Measurable (ξBatch j))
    (hξ_indep : iIndepFun ξBatch μ) (hξ_law : ∀ j : Fin J, μ.map (ξBatch j) = μ.map ξ)
    (u : Euc d) {l : Euc m} (hl : l ∈ C.Λ) :
    ∫ ω, ‖block₂ (tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)) -
        block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 ∂μ ≤
      ((min d m : ℝ) * V.sigmaDeriv2) / J := by
  have hlO : l ∈ C.openLambda := C.subset_O hl
  let hlin_b2 : (EucSum d m →L[ℝ] Euc d) →L[ℝ] (Euc m →L[ℝ] Euc d) :=
    (ContinuousLinearMap.compL ℝ (Euc m) (EucSum d m) (Euc d)).flip (inr2 d m)
  have hb2_meas : Measurable (fun x : Ξ ↦ block₂ (V.tHatDeriv x (pair2 u l))) :=
    continuous_block₂.measurable.comp (measurable_tHatDeriv_at V u l)
  have hZ_indep : iIndepFun (fun j ω ↦ block₂ (V.tHatDeriv (ξBatch j ω) (pair2 u l))) μ :=
    hξ_indep.comp (fun _ x ↦ block₂ (V.tHatDeriv x (pair2 u l))) fun _ ↦ hb2_meas
  have hZ_lp : ∀ j : Fin J, MemLp (fun ω ↦ block₂ (V.tHatDeriv (ξBatch j ω) (pair2 u l))) 2 μ :=
    fun j ↦ memLp_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) hb2_meas
      (hlin_b2.comp_memLp' (V.memLp_tHatDeriv u l))
  have hZ_mean : ∀ j : Fin J,
      ∫ ω, block₂ (V.tHatDeriv (ξBatch j ω) (pair2 u l)) ∂μ = block₂ (C.tDerivSel (pair2 u l)) :=
    fun j ↦ by
      rw [integral_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) hb2_meas]
      change ∫ ω, hlin_b2 (V.tHatDeriv (ξ ω) (pair2 u l)) ∂μ = hlin_b2 (C.tDerivSel (pair2 u l))
      rw [hlin_b2.integral_comp_comm ((V.memLp_tHatDeriv u l).integrable one_le_two),
        V.unbiased_tHatDeriv u l hlO]
  have hZ_var : ∀ j : Fin J,
      ∫ ω, ‖block₂ (V.tHatDeriv (ξBatch j ω) (pair2 u l)) -
        block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 ∂μ ≤ V.sigmaDeriv2 := by
    intro j
    have hsq_meas : Measurable
        (fun x : Ξ ↦ ‖block₂ (V.tHatDeriv x (pair2 u l)) -
          block₂ (C.tDerivSel (pair2 u l))‖ ^ 2) :=
      (hb2_meas.sub measurable_const).norm.pow_const 2
    rw [integral_comp_of_map_eq V.measurable_ξ (hξ_meas j) (hξ_law j) hsq_meas]
    have hmean_ξ : ∫ ω, block₂ (V.tHatDeriv (ξ ω) (pair2 u l)) ∂μ =
        block₂ (C.tDerivSel (pair2 u l)) := by
      change ∫ ω, hlin_b2 (V.tHatDeriv (ξ ω) (pair2 u l)) ∂μ = hlin_b2 (C.tDerivSel (pair2 u l))
      rw [hlin_b2.integral_comp_comm ((V.memLp_tHatDeriv u l).integrable one_le_two),
        V.unbiased_tHatDeriv u l hlO]
    have hvar := V.var_tHatDeriv₂ u l hl
    rwa [vecVar_def, hmean_ξ] at hvar
  have hbar_eq : ∀ ω, block₂ (tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)) =
      (J : ℝ)⁻¹ • ∑ j : Fin J, block₂ (V.tHatDeriv (ξBatch j ω) (pair2 u l)) :=
    fun ω ↦ block₂_tDerivBar V.tHatDeriv (fun j ↦ ξBatch j ω) (pair2 u l)
  simp_rw [hbar_eq]
  exact clm_minibatch_var_le hJ hZ_indep hZ_lp hZ_mean hZ_var

end Papers.arxiv_2403_11687
