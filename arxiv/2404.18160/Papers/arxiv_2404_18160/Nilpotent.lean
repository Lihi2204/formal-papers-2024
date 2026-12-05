module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Papers.arxiv_2404_18160.Stinespring
import PaperLib.Analysis.OperatorSpace.Choi
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Nilpotent Completely $U$-Positive Maps and $U$-CP Nilpotent Type

Formalization of Section 4 (`\label{new}`) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Proposition 4.1 (lines 405–433)**: for a finite-dimensional $S$-space $(\mathcal{H}, U)$ and
   a $U$-CP map $\psi(X) = \sum_{i=1}^{l} R_i^{\#} X R_i$ with $R_i^{\#} = U R_i^* U^*$:
   - (1) $\ker(\psi(U)) = \bigcap_{i=1}^{l} \ker(U R_i)$;
   - (2) for $U$-positive $X$, $\psi(X) = 0$ if and only if
     $\mathrm{ran}(X) \subseteq \bigcap_{i=1}^{l} \ker(R_i^* U^*)$;
   - (3) (repaired; see `README.md#formalization-notes`) the rank-one operator
     $|U h\rangle\langle h|$ is
     $U$-positive, and $\{h \in \mathcal{H} \mid \psi(|U h\rangle\langle h|) = 0\} =
     \bigcap_{i=1}^{l} \ker(R_i^*)$;
   - (4) $\mathrm{ran}(\psi(U)) = \mathrm{span}_{\mathbb{C}}\{U R_i^* h \mid h \in \mathcal{H},\,
     1 \le i \le l\} = \overline{\mathrm{span}}_{\mathbb{C}}\{U R_i^* h \mid h \in \mathcal{H},\,
     1 \le i \le l\}$ (closed in finite dimension).
2. **Proposition 4.2 (lines 434–449)**: for any $p \in \mathbb{N}$ and Kraus $U$-map
   $\psi(X) = \sum_{i=1}^{l} R_i^{\#} X R_i$, $\psi^p = 0$ if and only if
   $R_{i_1} R_{i_2} \cdots R_{i_p} = 0$ for all $i_1, \dots, i_p$.
3. **Kernel filtration, Kraus $U$-decomposition, and Definition 4.3 (lines 451–454)**: on a
   finite-dimensional Hilbert space, every completely $U$-positive map $\psi$ admits a finite
   Kraus $U$-decomposition (`exists_krausUOp_of_isUCP`); hence the kernels $\ker(\psi^k(U))$ form a
   monotone chain reaching $\mathcal{H}$ at $k = p$, defining pairwise orthogonal subspaces
   $\mathcal{K}_1 = \ker(\psi(U))$ and $\mathcal{K}_k = \ker(\psi^k(U)) \ominus \ker(\psi^{k-1}(U))$
   ($2 \le k \le p$) with trivial intersection and orthogonal sum $\mathcal{H}$, and the $U$-CP
   nilpotent type $(c_1, \dots, c_p)$ with $c_k = \dim(\mathcal{K}_k)$ and
   $\sum_{k=1}^{p} c_k = \dim \mathcal{H}$.

## Main declarations

- `Papers.«arxiv-2404.18160».krausUOp`, `Papers.«arxiv-2404.18160».krausUOp_unitary`,
  `Papers.«arxiv-2404.18160».uUntwist_krausUOp`: Kraus $U$-map on $B(\mathcal{H})$.
- `Papers.«arxiv-2404.18160».ker_krausUOp_unitary`,
  `Papers.«arxiv-2404.18160».krausUOp_eq_zero_iff_range_le`,
  `Papers.«arxiv-2404.18160».rankOneU`, `Papers.«arxiv-2404.18160».isUPositive_rankOneU`,
  `Papers.«arxiv-2404.18160».setOf_krausUOp_rankOneU_eq_zero`,
  `Papers.«arxiv-2404.18160».range_krausUOp_unitary`,
  `Papers.«arxiv-2404.18160».range_krausUOp_unitary_eq_topologicalClosure`: Proposition 4.1
  (1)–(4).
- `Papers.«arxiv-2404.18160».opWordProd`, `Papers.«arxiv-2404.18160».krausUOp_iterate_eq`,
  `Papers.«arxiv-2404.18160».krausUOp_iterate_eq_zero_iff`: Proposition 4.2.
- `Papers.«arxiv-2404.18160».exists_krausUOp_of_isUCP`: finite-dimensional Kraus
  $U$-decomposition on $B(\mathcal{H})$.
- `Papers.«arxiv-2404.18160».ker_krausUOp_iterate_mono`,
  `Papers.«arxiv-2404.18160».nilpotentSubspace`,
  `Papers.«arxiv-2404.18160».nilpotentSubspace_orthogonal`,
  `Papers.«arxiv-2404.18160».iInf_nilpotentSubspace_eq_bot`,
  `Papers.«arxiv-2404.18160».iSup_nilpotentSubspace_eq_top`,
  `Papers.«arxiv-2404.18160».ucpNilpotentType`,
  `Papers.«arxiv-2404.18160».sum_ucpNilpotentType`: kernel filtration, orthogonal decomposition,
  and Definition 4.3 for Kraus $U$-maps.
- `Papers.«arxiv-2404.18160».ker_iterate_unitary_mono_of_isUCP`,
  `Papers.«arxiv-2404.18160».nilpotentSubspace_orthogonal_of_isUCP`,
  `Papers.«arxiv-2404.18160».iInf_nilpotentSubspace_eq_bot_of_isUCP`,
  `Papers.«arxiv-2404.18160».iSup_nilpotentSubspace_eq_top_of_isUCP`,
  `Papers.«arxiv-2404.18160».sum_ucpNilpotentType_of_isUCP`: `IsUCP`-binder formulations of
  Section 4 (lines 451–454).

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Proposition 4.1 (lines 405–433): `ker_krausUOp_unitary`,
  `krausUOp_eq_zero_iff_range_le`, `isUPositive_rankOneU`,
  `setOf_krausUOp_rankOneU_eq_zero`, `range_krausUOp_unitary`,
  `range_krausUOp_unitary_eq_topologicalClosure`.
- Proposition 4.2 (lines 434–449): `krausUOp_iterate_eq`, `krausUOp_iterate_eq_zero_iff`.
- Kernel decomposition & Definition 4.3 (lines 451–454): `exists_krausUOp_of_isUCP`,
  `ker_krausUOp_iterate_mono`, `nilpotentSubspace`, `nilpotentSubspace_orthogonal`,
  `iInf_nilpotentSubspace_eq_bot`, `iSup_nilpotentSubspace_eq_top`, `ucpNilpotentType`,
  `sum_ucpNilpotentType`, `ker_iterate_unitary_mono_of_isUCP`,
  `nilpotentSubspace_orthogonal_of_isUCP`, `iInf_nilpotentSubspace_eq_bot_of_isUCP`,
  `iSup_nilpotentSubspace_eq_top_of_isUCP`, `sum_ucpNilpotentType_of_isUCP`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace Papers.arxiv_2404_18160

section NilpotentUCP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Kraus $U$-map $\psi(X) = \sum_{i} R_i^{\#} X R_i$ on $B(\mathcal{H})$ for a finite family
$R : \iota \to B(\mathcal{H})$ and fundamental unitary $U \in \mathcal{U}(B(\mathcal{H}))$. -/
def krausUOp {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) :
    (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun X := ∑ i : ι, uAdjoint U (R i) * X * R i
  map_add' X Y := by simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum]

/-- Definitional formula for `krausUOp`. -/
theorem krausUOp_def {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) :
    ⇑(krausUOp U R) = fun X ↦ ∑ i : ι, uAdjoint U (R i) * X * R i :=
  by rfl

/-- Evaluation of `krausUOp`: $\psi(X) = \sum_i R_i^{\#} X R_i$. -/
@[simp, grind =]
theorem krausUOp_apply {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H)
    (X : H →L[ℂ] H) :
    krausUOp U R X = ∑ i : ι, uAdjoint U (R i) * X * R i :=
  by rfl

/-- Evaluating `krausUOp U R` at the fundamental unitary $U$ yields
$\psi(U) = U \sum_{i} R_i^* R_i$. -/
theorem krausUOp_unitary {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) :
    krausUOp U R (U : H →L[ℂ] H) = (U : H →L[ℂ] H) * ∑ i : ι, star (R i) * R i := by
  rw [krausUOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [uAdjoint_def, mul_assoc]
  rw [← mul_assoc (star (U : H →L[ℂ] H)), Unitary.coe_star_mul_self, one_mul]

/-- The untwisted map $\phi(X) = U^* \psi(U X)$ of `krausUOp U R` is the standard Kraus map
$\sum_i R_i^* X R_i$. -/
theorem uUntwist_krausUOp {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H)
    (X : H →L[ℂ] H) :
    uUntwist U U (krausUOp U R) X = ∑ i : ι, star (R i) * X * R i := by
  rw [uUntwist_apply, krausUOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [uAdjoint_def, mul_assoc]
  rw [← mul_assoc (star (U : H →L[ℂ] H)) (U : H →L[ℂ] H), Unitary.coe_star_mul_self, one_mul,
    ← mul_assoc (star (U : H →L[ℂ] H)) (U : H →L[ℂ] H), Unitary.coe_star_mul_self, one_mul]

/-- **Proposition 4.1(1)** (line 407):
$\ker(\psi(U)) = \bigcap_{i} \ker(U R_i)$ (equivalently $\bigcap_{i} \ker(R_i)$). -/
theorem ker_krausUOp_unitary {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) :
    LinearMap.ker (krausUOp U R (U : H →L[ℂ] H)).toLinearMap =
      ⨅ i : ι, LinearMap.ker ((U : H →L[ℂ] H) * R i).toLinearMap := by
  ext h
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
  constructor
  · intro hh i
    have hsum : ∑ j : ι, ‖R j h‖ ^ 2 = 0 := by
      have h0 : ⟪(krausUOp U R (U : H →L[ℂ] H)) h, (U : H →L[ℂ] H) h⟫_ℂ = 0 := by
        rw [hh, inner_zero_left]
      rw [krausUOp_unitary, mul_apply_eq_comp] at h0
      have h1 : ⟪(∑ j : ι, star (R j) * R j) h, h⟫_ℂ = 0 := by
        calc
          ⟪(∑ j : ι, star (R j) * R j) h, h⟫_ℂ =
              ⟪(U : H →L[ℂ] H).adjoint ((U : H →L[ℂ] H) ((∑ j : ι, star (R j) * R j) h)),
                h⟫_ℂ := by
            rw [unitary_star_apply_apply]
          _ = ⟪(U : H →L[ℂ] H) ((∑ j : ι, star (R j) * R j) h), (U : H →L[ℂ] H) h⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (U : H →L[ℂ] H) _ _
          _ = 0 := h0
      have hre := congrArg Complex.re h1
      simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.zero_re] at hre
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] at hre
      exact hre
    have hterm : ‖R i h‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖R j h‖).mp hsum i (Finset.mem_univ i)
    have hRih : R i h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    simp [mul_apply_eq_comp, hRih]
  · intro hi
    rw [krausUOp_unitary, mul_apply_eq_comp, FunLike.coe_sum, Finset.sum_apply]
    have hzero : ∀ i : ι, (star (R i) * R i) h = 0 := fun i ↦ by
      have hUi : (U : H →L[ℂ] H) (R i h) = 0 := by
        simpa [mul_apply_eq_comp] using hi i
      have hRi : R i h = 0 := by
        have := congrArg (U : H →L[ℂ] H).adjoint hUi
        simpa [unitary_star_apply_apply] using this
      simp [mul_apply_eq_comp, hRi]
    simp [hzero]

/-- **Proposition 4.1(2)** (line 408): for any $U$-positive operator $X \in B(\mathcal{H})^{U+}$,
$\psi(X) = 0$ if and only if $\mathrm{ran}(X) \subseteq \bigcap_{i} \ker(R_i^* U^*)$. -/
theorem krausUOp_eq_zero_iff_range_le {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) {X : H →L[ℂ] H} (hX : IsUPositive U X) :
    krausUOp U R X = 0 ↔
      LinearMap.range X.toLinearMap ≤
        ⨅ i : ι, LinearMap.ker (star (R i) * star (U : H →L[ℂ] H)).toLinearMap := by
  constructor
  · intro hψ
    have hP : 0 ≤ star (U : H →L[ℂ] H) * X := (isUPositive_iff U X).mp hX
    set P : H →L[ℂ] H := star (U : H →L[ℂ] H) * X
    set S : H →L[ℂ] H := CFC.sqrt P
    have hS_sa : IsSelfAdjoint S := (CFC.sqrt_nonneg P).isSelfAdjoint
    have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP
    have hsum0 : ∑ i : ι, star (R i) * P * R i = 0 := by
      have hmul := congrArg (fun T : H →L[ℂ] H ↦ star (U : H →L[ℂ] H) * T) hψ
      rw [mul_zero, krausUOp_apply, Finset.mul_sum] at hmul
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hmul
      simp only [uAdjoint_def, P, mul_assoc]
      rw [← mul_assoc (star (U : H →L[ℂ] H)) (U : H →L[ℂ] H), Unitary.coe_star_mul_self, one_mul]
    rw [le_iInf_iff]
    intro i
    rintro _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hi0 : star (R i) * P * R i = 0 := by
      have hterm_nonneg : ∀ j : ι, 0 ≤ star (R j) * P * R j := fun j ↦ by
        have hfac : star (R j) * P * R j = star (S * R j) * (S * R j) := by
          rw [star_mul, hS_sa.star_eq, ← hS_sq, mul_assoc (star (R j)), mul_assoc S S, mul_assoc]
        rw [hfac]
        exact star_mul_self_nonneg _
      have hle : star (R i) * P * R i ≤ 0 := by
        rw [← hsum0]
        exact Finset.single_le_sum (f := fun j ↦ star (R j) * P * R j)
          (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
      exact le_antisymm hle (hterm_nonneg i)
    have hSR0 : S * R i = 0 := by
      have hfac : star (S * R i) * (S * R i) = 0 := by
        rw [star_mul, hS_sa.star_eq, mul_assoc, ← mul_assoc S S (R i), hS_sq, ← mul_assoc, hi0]
      exact star_mul_self_eq_zero.mp hfac
    have hRS0 : star (R i) * S = 0 := by
      have h := congrArg star hSR0
      simpa [star_mul, hS_sa.star_eq] using h
    have hRP0 : star (R i) * P = 0 := by
      rw [← hS_sq, ← mul_assoc, hRS0, zero_mul]
    have hval := DFunLike.congr_fun hRP0 h
    simpa [P, mul_assoc] using hval
  · intro hle
    ext h
    rw [krausUOp_apply, FunLike.coe_sum, Finset.sum_apply, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hker : X (R i h) ∈ LinearMap.ker (star (R i) * star (U : H →L[ℂ] H)).toLinearMap :=
      (Submodule.mem_iInf _).mp (hle ⟨R i h, rfl⟩) i
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker
    calc
      (uAdjoint U (R i) * X * R i) h =
          (U : H →L[ℂ] H) ((star (R i) * star (U : H →L[ℂ] H)) (X (R i h))) := by
        simp [uAdjoint_def, mul_apply_eq_comp, mul_assoc]
      _ = (U : H →L[ℂ] H) 0 := by rw [hker]
      _ = 0 := map_zero _

/-- The rank-one operator $|U h\rangle\langle h| : x \mapsto \langle h, x \rangle U h$
(Proposition 4.1(3) and Example 5.3). -/
def rankOneU (U : unitary (H →L[ℂ] H)) (h : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ ((U : H →L[ℂ] H) h) h

/-- Definitional formula for `rankOneU`. -/
theorem rankOneU_def (U : unitary (H →L[ℂ] H)) (h : H) :
    rankOneU U h = InnerProductSpace.rankOne ℂ ((U : H →L[ℂ] H) h) h :=
  by rfl

/-- Pointwise evaluation of `rankOneU`:
$|U h\rangle\langle h|(x) = \langle h, x \rangle_{\mathbb{C}} \cdot U h$. -/
@[simp, grind =]
theorem rankOneU_apply (U : unitary (H →L[ℂ] H)) (h x : H) :
    rankOneU U h x = ⟪h, x⟫_ℂ • (U : H →L[ℂ] H) h :=
  by rfl

/-- $U^* |U h\rangle\langle h| = |h\rangle\langle h|$. -/
theorem star_unitary_mul_rankOneU (U : unitary (H →L[ℂ] H)) (h : H) :
    star (U : H →L[ℂ] H) * rankOneU U h = InnerProductSpace.rankOne ℂ h h := by
  ext x
  simp [rankOneU_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    map_smul, unitary_star_apply_apply]

/-- For every $h \in \mathcal{H}$, the rank-one operator $|U h\rangle\langle h|$ is $U$-positive
(Proposition 4.1(3) / Example 5.3). -/
theorem isUPositive_rankOneU (U : unitary (H →L[ℂ] H)) (h : H) :
    IsUPositive U (rankOneU U h) := by
  rw [isUPositive_iff, star_unitary_mul_rankOneU, ContinuousLinearMap.nonneg_iff_isPositive]
  exact InnerProductSpace.isPositive_rankOne_self h

/-- **Proposition 4.1(3)** (repaired; see `README.md#formalization-notes`): for a Kraus $U$-map
$\psi(X) = \sum_{i} R_i^{\#} X R_i$,
$\{h \in \mathcal{H} \mid \psi(|U h\rangle\langle h|) = 0\} = \bigcap_{i} \ker(R_i^*)$. -/
theorem setOf_krausUOp_rankOneU_eq_zero {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) :
    {h : H | krausUOp U R (rankOneU U h) = 0} =
      ((⨅ i : ι, LinearMap.ker (star (R i)).toLinearMap : Submodule ℂ H) : Set H) := by
  ext h
  rw [Set.mem_ofPred_eq, krausUOp_eq_zero_iff_range_le U R (isUPositive_rankOneU U h)]
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    le_iInf_iff]
  constructor
  · intro hle i
    by_cases hh : h = 0
    · simp [hh]
    · have hmem :
          ⟪h, h⟫_ℂ • (U : H →L[ℂ] H) h ∈
            LinearMap.ker (star (R i) * star (U : H →L[ℂ] H)).toLinearMap :=
        hle i ⟨h, by simp [rankOneU_apply]⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul, smul_eq_zero] at hmem
      have hne : ⟪h, h⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hh
      have hzero := hmem.resolve_left hne
      simpa [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        unitary_star_apply_apply] using hzero
  · intro hi i
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, rankOneU_apply, map_smul,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, unitary_star_apply_apply]
    rw [← ContinuousLinearMap.star_eq_adjoint, hi i, smul_zero]

/-- **Proposition 4.1(4)** (line 410): on a finite-dimensional Hilbert space $\mathcal{H}$,
$\mathrm{ran}(\psi(U)) = \mathrm{span}_{\mathbb{C}}\{U R_i^* h \mid h \in \mathcal{H},\,
i \in \iota\}$ (which is closed in finite dimension). -/
theorem range_krausUOp_unitary [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) :
    LinearMap.range (krausUOp U R (U : H →L[ℂ] H)).toLinearMap =
      Submodule.span ℂ {v : H | ∃ (i : ι) (h : H), (U : H →L[ℂ] H) (star (R i) h) = v} := by
  set S : Submodule ℂ H :=
    Submodule.span ℂ {v : H | ∃ (i : ι) (h : H), (U : H →L[ℂ] H) (star (R i) h) = v}
  have hle : LinearMap.range (krausUOp U R (U : H →L[ℂ] H)).toLinearMap ≤ S := by
    rintro _ ⟨h, rfl⟩
    rw [ContinuousLinearMap.coe_coe, krausUOp_unitary, mul_apply_eq_comp,
      FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Submodule.sum_mem S fun i _ ↦ ?_
    exact Submodule.subset_span ⟨i, R i h, rfl⟩
  have horth : (LinearMap.range (krausUOp U R (U : H →L[ℂ] H)).toLinearMap)ᗮ ≤ Sᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨i, h, rfl⟩
    have hyker : (∑ j : ι, star (R j) * R j) ((U : H →L[ℂ] H).adjoint y) = 0 := by
      refine ext_inner_left ℂ fun z ↦ ?_
      have h0 : ⟪(krausUOp U R (U : H →L[ℂ] H)) z, y⟫_ℂ = 0 := hy _ ⟨z, rfl⟩
      rw [krausUOp_unitary, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right] at h0
      have hadj : (∑ j : ι, star (R j) * R j).adjoint = ∑ j : ι, star (R j) * R j := by
        simp only [map_sum, ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star]
      calc
        ⟪z, (∑ j : ι, star (R j) * R j) ((U : H →L[ℂ] H).adjoint y)⟫_ℂ =
            ⟪z, (∑ j : ι, star (R j) * R j).adjoint ((U : H →L[ℂ] H).adjoint y)⟫_ℂ := by rw [hadj]
        _ = ⟪(∑ j : ι, star (R j) * R j) z, (U : H →L[ℂ] H).adjoint y⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right _ z _
        _ = 0 := h0
        _ = ⟪z, 0⟫_ℂ := (inner_zero_right z).symm
    have hsum : ∑ j : ι, ‖R j ((U : H →L[ℂ] H).adjoint y)‖ ^ 2 = 0 := by
      have h0 : ⟪(∑ j : ι, star (R j) * R j) ((U : H →L[ℂ] H).adjoint y),
          (U : H →L[ℂ] H).adjoint y⟫_ℂ = 0 := by
        rw [hyker, inner_zero_left]
      have hre := congrArg Complex.re h0
      simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.zero_re] at hre
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re] at hre
      exact hre
    have hterm : ‖R i ((U : H →L[ℂ] H).adjoint y)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hRi : R i ((U : H →L[ℂ] H).adjoint y) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
    calc
      ⟪(U : H →L[ℂ] H) (star (R i) h), y⟫_ℂ =
          ⟪star (R i) h, (U : H →L[ℂ] H).adjoint y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right (U : H →L[ℂ] H) _ y).symm
      _ = ⟪(R i).adjoint h, (U : H →L[ℂ] H).adjoint y⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪h, R i ((U : H →L[ℂ] H).adjoint y)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left (R i) _ h
      _ = 0 := by rw [hRi, inner_zero_right]
  refine le_antisymm hle ?_
  have hcl := Submodule.orthogonal_le horth
  simpa only [Submodule.orthogonal_orthogonal] using hcl

/-- On a finite-dimensional Hilbert space $\mathcal{H}$,
$\mathrm{ran}(\psi(U)) = \overline{\mathrm{span}}_{\mathbb{C}}\{U R_i^* h \mid h \in \mathcal{H},\,
i \in \iota\}$. -/
theorem range_krausUOp_unitary_eq_topologicalClosure [FiniteDimensional ℂ H] {ι : Type*}
    [Fintype ι] (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) :
    LinearMap.range (krausUOp U R (U : H →L[ℂ] H)).toLinearMap =
      (Submodule.span ℂ
        {v : H | ∃ (i : ι) (h : H), (U : H →L[ℂ] H) (star (R i) h) = v}).topologicalClosure := by
  rw [Submodule.topologicalClosure_eq_self, range_krausUOp_unitary]

section WordProd

omit [CompleteSpace H] in
/-- Ordered word product $R_{w(0)} R_{w(1)} \cdots R_{w(p-1)}$ of $p$ operators in
$B(\mathcal{H})$. -/
def opWordProd {ι : Type*} (R : ι → H →L[ℂ] H) : (p : ℕ) → (Fin p → ι) → (H →L[ℂ] H)
  | 0, _ => 1
  | p + 1, w => opWordProd R p (fun k ↦ w k.castSucc) * R (w (Fin.last p))

omit [CompleteSpace H] in
/-- Base case of `opWordProd` at $p = 0$. -/
@[simp]
theorem opWordProd_zero {ι : Type*} (R : ι → H →L[ℂ] H) (w : Fin 0 → ι) :
    opWordProd R 0 w = 1 :=
  by rfl

omit [CompleteSpace H] in
/-- Recursive step of `opWordProd` at $p + 1$: appending $R_{w(p)}$ on the right. -/
@[simp]
theorem opWordProd_succ {ι : Type*} (R : ι → H →L[ℂ] H) (p : ℕ) (w : Fin (p + 1) → ι) :
    opWordProd R (p + 1) w = opWordProd R p (fun k ↦ w k.castSucc) * R (w (Fin.last p)) :=
  by rfl

omit [CompleteSpace H] in
/-- Alternative left-cons decomposition of `opWordProd`:
$R_{w(0)} (R_{w(1)} \cdots R_{w(p)}) =
R_{w(0)} \cdot \mathrm{opWordProd}\,R\,p\,(w \circ \mathrm{succ})$. -/
theorem opWordProd_succ_left {ι : Type*} (R : ι → H →L[ℂ] H) :
    ∀ (p : ℕ) (w : Fin (p + 1) → ι),
      opWordProd R (p + 1) w = R (w 0) * opWordProd R p (fun k ↦ w k.succ)
  | 0, w => by simp [opWordProd]
  | p + 1, w => by
    rw [opWordProd_succ, opWordProd_succ_left R p (fun k ↦ w k.castSucc),
      opWordProd_succ R p (fun k ↦ w k.succ), mul_assoc]
    rfl

end WordProd

/-- Iterating a Kraus $U$-map $p$ times yields
$\psi^p(X) = \sum_{w : \mathrm{Fin}\,p \to \iota} (R_{w_0}\cdots R_{w_{p-1}})^{\#} X
(R_{w_0}\cdots R_{w_{p-1}})$ (Proposition 4.2, line 441). -/
theorem krausUOp_iterate_eq {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) :
    ∀ (p : ℕ) (X : H →L[ℂ] H),
      (krausUOp U R)^[p] X =
        ∑ w : Fin p → ι, uAdjoint U (opWordProd R p w) * X * opWordProd R p w
  | 0, X => by
    simp [Unique.eq_default]
  | p + 1, X => by
    rw [Function.iterate_succ_apply', krausUOp_iterate_eq U R p X, krausUOp_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    let e : (Fin (p + 1) → ι) ≃ (ι × (Fin p → ι)) :=
      { toFun := fun w ↦ (w (Fin.last p), fun k ↦ w k.castSucc)
        invFun := fun q ↦ Fin.snoc q.2 q.1
        left_inv := fun w ↦ by
          ext k
          refine Fin.lastCases ?_ ?_ k
          · simp
          · intro j; simp
        right_inv := fun ⟨a, f⟩ ↦ by
          ext
          · simp
          · simp }
    symm
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    have hword : opWordProd R (p + 1) (e.symm (i, w)) = opWordProd R p w * R i := by
      simp [e, opWordProd_succ]
    rw [hword, uAdjoint_mul]
    simp only [mul_assoc]

/-- The $p$-th iterate of `krausUOp U R` is itself a Kraus $U$-map with Kraus family
`opWordProd R p`. -/
theorem krausUOp_iterate_eq_krausUOp {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) (p : ℕ) (X : H →L[ℂ] H) :
    (krausUOp U R)^[p] X = krausUOp U (opWordProd R p) X :=
  krausUOp_iterate_eq U R p X

/-- **Proposition 4.2** (lines 434–449): for any $p \in \mathbb{N}$ and Kraus $U$-map
$\psi(X) = \sum_{i} R_i^{\#} X R_i$, $\psi^p(X) = 0$ for all $X \in B(\mathcal{H})$ if and only
if $R_{w(0)} R_{w(1)} \cdots R_{w(p-1)} = 0$ for all $w : \mathrm{Fin}\,p \to \iota$. -/
theorem krausUOp_iterate_eq_zero_iff {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) (p : ℕ) :
    (∀ X : H →L[ℂ] H, (krausUOp U R)^[p] X = 0) ↔ ∀ w : Fin p → ι, opWordProd R p w = 0 := by
  constructor
  · intro hψ w
    have hU : krausUOp U (opWordProd R p) (U : H →L[ℂ] H) = 0 := by
      rw [← krausUOp_iterate_eq_krausUOp]
      exact hψ (U : H →L[ℂ] H)
    ext h
    have hmem : h ∈ LinearMap.ker (krausUOp U (opWordProd R p) (U : H →L[ℂ] H)).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hU, zero_apply]
    rw [ker_krausUOp_unitary, Submodule.mem_iInf] at hmem
    have hUw : (U : H →L[ℂ] H) (opWordProd R p w h) = 0 := by
      simpa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mul_apply_eq_comp] using hmem w
    have := congrArg (U : H →L[ℂ] H).adjoint hUw
    simpa [unitary_star_apply_apply] using this
  · intro hzero X
    rw [krausUOp_iterate_eq]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [hzero w, mul_zero]

/-! ### Kernel filtration and $U$-CP nilpotent type (Section 4, lines 451–454, Definition 4.3) -/

/-- Kernel of $\psi^k(U)$ equals
$\bigcap_{w : \mathrm{Fin}\,k \to \iota} \ker(R_{w_0}\cdots R_{w_{k-1}})$. -/
theorem ker_krausUOp_iterate_unitary {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) (k : ℕ) :
    LinearMap.ker ((krausUOp U R)^[k] (U : H →L[ℂ] H)).toLinearMap =
      ⨅ w : Fin k → ι, LinearMap.ker (opWordProd R k w).toLinearMap := by
  rw [krausUOp_iterate_eq_krausUOp, ker_krausUOp_unitary]
  ext h
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mul_apply_eq_comp]
  refine forall_congr' fun w ↦ ⟨fun hU ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  have := congrArg (U : H →L[ℂ] H).adjoint hU
  simpa [unitary_star_apply_apply] using this

/-- Monotonicity of the kernel filtration:
$\ker(\psi^k(U)) \le \ker(\psi^{k+1}(U))$ for all $k \in \mathbb{N}$ (Section 4, line 451). -/
theorem ker_krausUOp_iterate_mono_step {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) (k : ℕ) :
    LinearMap.ker ((krausUOp U R)^[k] (U : H →L[ℂ] H)).toLinearMap ≤
      LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap := by
  rw [ker_krausUOp_iterate_unitary, ker_krausUOp_iterate_unitary]
  intro h hh
  rw [Submodule.mem_iInf] at hh ⊢
  intro w
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, opWordProd_succ_left, mul_apply_eq_comp]
  have htail : opWordProd R k (fun j ↦ w j.succ) h = 0 := by
    simpa [LinearMap.mem_ker] using hh (fun j ↦ w j.succ)
  rw [htail, map_zero]

/-- Monotonicity of the kernel filtration $\ker(\psi^j(U)) \le \ker(\psi^k(U))$ for $j \le k$. -/
theorem ker_krausUOp_iterate_mono {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) {j k : ℕ} (hjk : j ≤ k) :
    LinearMap.ker ((krausUOp U R)^[j] (U : H →L[ℂ] H)).toLinearMap ≤
      LinearMap.ker ((krausUOp U R)^[k] (U : H →L[ℂ] H)).toLinearMap := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ker_krausUOp_iterate_mono_step U R _)

/-- The $k$-th orthogonal difference subspace (0-indexed: $k = 0$ is
$\mathcal{K}_1 = \ker(\psi(U))$, and $k = m + 1$ is
$\mathcal{K}_{m+2} = \ker(\psi^{m+2}(U)) \cap \ker(\psi^{m+1}(U))^{\perp}$;
Section 4, line 451). -/
def nilpotentSubspace (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (k : ℕ) : Submodule ℂ H :=
  match k with
  | 0 => LinearMap.ker (ψ (U : H →L[ℂ] H)).toLinearMap
  | m + 1 => LinearMap.ker (ψ^[m + 2] (U : H →L[ℂ] H)).toLinearMap ⊓
      (LinearMap.ker (ψ^[m + 1] (U : H →L[ℂ] H)).toLinearMap)ᗮ

/-- For $k = 0$, `nilpotentSubspace U ψ 0 = ker (ψ U)`. -/
@[simp]
theorem nilpotentSubspace_zero (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) :
    nilpotentSubspace U ψ 0 = LinearMap.ker (ψ (U : H →L[ℂ] H)).toLinearMap :=
  by rfl

/-- For $k = m + 1$,
`nilpotentSubspace U ψ (m + 1) = ker (ψ^[m+2] U) ⊓ (ker (ψ^[m+1] U))ᗮ`. -/
@[simp]
theorem nilpotentSubspace_succ (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (m : ℕ) :
    nilpotentSubspace U ψ (m + 1) =
      LinearMap.ker (ψ^[m + 2] (U : H →L[ℂ] H)).toLinearMap ⊓
        (LinearMap.ker (ψ^[m + 1] (U : H →L[ℂ] H)).toLinearMap)ᗮ :=
  by rfl

/-- For any Kraus $U$-map, distinct subspaces $\mathcal{K}_j$ and $\mathcal{K}_k$ ($j \ne k$) are
mutually orthogonal (hence have trivial intersection $\{0\}$; Section 4, line 451). -/
theorem nilpotentSubspace_orthogonal {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) {j k : ℕ} (hjk : j ≠ k) :
    nilpotentSubspace U (krausUOp U R) j ≤ (nilpotentSubspace U (krausUOp U R) k)ᗮ := by
  have hlt : ∀ {a b : ℕ}, a < b →
      nilpotentSubspace U (krausUOp U R) a ≤ (nilpotentSubspace U (krausUOp U R) b)ᗮ := by
    intro a b hab
    cases b with
    | zero => omega
    | succ m =>
      have ha_le : nilpotentSubspace U (krausUOp U R) a ≤
          LinearMap.ker ((krausUOp U R)^[a + 1] (U : H →L[ℂ] H)).toLinearMap := by
        cases a with
        | zero => simp
        | succ a' => exact inf_le_left
      have hmono : LinearMap.ker ((krausUOp U R)^[a + 1] (U : H →L[ℂ] H)).toLinearMap ≤
          LinearMap.ker ((krausUOp U R)^[m + 1] (U : H →L[ℂ] H)).toLinearMap :=
        ker_krausUOp_iterate_mono U R (Nat.succ_le_of_lt hab)
      have hb_orth : nilpotentSubspace U (krausUOp U R) (m + 1) ≤
          (LinearMap.ker ((krausUOp U R)^[m + 1] (U : H →L[ℂ] H)).toLinearMap)ᗮ := inf_le_right
      intro x hx
      rw [Submodule.mem_orthogonal]
      intro y hy
      have h0 := (Submodule.mem_orthogonal _ _).mp (hb_orth hy) x (hmono (ha_le hx))
      rw [← inner_conj_symm, h0, map_zero]
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hlt h
  · intro x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    have h0 := (Submodule.mem_orthogonal _ _).mp (hlt h hy) x hx
    rw [← inner_conj_symm, h0, map_zero]

/-- On a finite-dimensional Hilbert space, the supremum of the first $k + 1$ orthogonal
difference subspaces equals $\ker(\psi^{k+1}(U))$ for every $k \in \mathbb{N}$. -/
theorem iSup_nilpotentSubspace_eq_ker [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) :
    ∀ k : ℕ, (⨆ j : Fin (k + 1), nilpotentSubspace U (krausUOp U R) j) =
      LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap
  | 0 => by
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · rw [Fin.eq_zero j]; exact le_rfl
    · exact le_iSup (fun j : Fin 1 ↦ nilpotentSubspace U (krausUOp U R) j) 0
  | k + 1 => by
    have hsplit :
        (⨆ j : Fin (k + 2), nilpotentSubspace U (krausUOp U R) j) =
          (⨆ j : Fin (k + 1), nilpotentSubspace U (krausUOp U R) j) ⊔
            nilpotentSubspace U (krausUOp U R) (k + 1) := by
      refine le_antisymm (iSup_le fun j ↦ ?_) (sup_le (iSup_le fun j ↦ ?_) ?_)
      · refine Fin.lastCases ?_ ?_ j
        · exact le_sup_right
        · intro m; exact le_trans (le_iSup (fun r : Fin (k + 1) ↦
            nilpotentSubspace U (krausUOp U R) r) m) le_sup_left
      · exact le_iSup (fun r : Fin (k + 2) ↦ nilpotentSubspace U (krausUOp U R) r) j.castSucc
      · exact le_iSup (fun r : Fin (k + 2) ↦ nilpotentSubspace U (krausUOp U R) r)
          (Fin.last (k + 1))
    rw [hsplit, iSup_nilpotentSubspace_eq_ker U R k, nilpotentSubspace_succ]
    have hmono : LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap ≤
        LinearMap.ker ((krausUOp U R)^[k + 2] (U : H →L[ℂ] H)).toLinearMap :=
      ker_krausUOp_iterate_mono_step U R (k + 1)
    set A := LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap
    set B := LinearMap.ker ((krausUOp U R)^[k + 2] (U : H →L[ℂ] H)).toLinearMap
    refine le_antisymm (sup_le hmono inf_le_left) ?_
    intro x hx
    have hdecomp : x = A.starProjection x + Aᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    have h1 : A.starProjection x ∈ A := Submodule.starProjection_apply_mem A x
    have h2 : Aᗮ.starProjection x ∈ B ⊓ Aᗮ := by
      refine ⟨?_, Submodule.starProjection_apply_mem Aᗮ x⟩
      rw [Submodule.starProjection_orthogonal_val]
      exact B.sub_mem hx (hmono h1)
    rw [hdecomp]
    exact Submodule.add_mem_sup h1 h2

/-- When a Kraus $U$-map $\psi$ is nilpotent of order $p \ge 1$ ($\psi^p = 0$), the pairwise
orthogonal subspaces $\mathcal{K}_1, \dots, \mathcal{K}_p$ span the entire Hilbert space
$\mathcal{H}$ (Section 4, line 451). -/
theorem iSup_nilpotentSubspace_eq_top [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) {p : ℕ} (hp : 0 < p)
    (hnilp : ∀ X : H →L[ℂ] H, (krausUOp U R)^[p] X = 0) :
    (⨆ j : Fin p, nilpotentSubspace U (krausUOp U R) j) = ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [iSup_nilpotentSubspace_eq_ker U R k, hnilp (U : H →L[ℂ] H),
    ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]

/-- **Definition 4.3** (lines 452–454): the **$U$-CP nilpotent type**
$(c_1, c_2, \dots, c_p)$ of a nilpotent $U$-CP map $\psi$ of order $p$, where
$c_j = \dim_{\mathbb{C}}(\mathcal{K}_j)$. -/
def ucpNilpotentType (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (p : ℕ) : Fin p → ℕ :=
  fun j ↦ Module.finrank ℂ (nilpotentSubspace U ψ j)

/-- Definitional formula for `ucpNilpotentType`. -/
theorem ucpNilpotentType_def (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (p : ℕ) :
    ucpNilpotentType U ψ p = fun j : Fin p ↦ Module.finrank ℂ (nilpotentSubspace U ψ j) :=
  by rfl

/-- Evaluation of `ucpNilpotentType`. -/
@[simp, grind =]
theorem ucpNilpotentType_apply (U : unitary (H →L[ℂ] H)) (ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (p : ℕ) (j : Fin p) :
    ucpNilpotentType U ψ p j = Module.finrank ℂ (nilpotentSubspace U ψ j) :=
  by rfl

/-- The sum of the entries of the $U$-CP nilpotent type $(c_1, \dots, c_p)$ equals
$\dim_{\mathbb{C}}(\mathcal{H})$. -/
theorem sum_ucpNilpotentType [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (U : unitary (H →L[ℂ] H)) (R : ι → H →L[ℂ] H) {p : ℕ} (hp : 0 < p)
    (hnilp : ∀ X : H →L[ℂ] H, (krausUOp U R)^[p] X = 0) :
    ∑ j : Fin p, ucpNilpotentType U (krausUOp U R) p j = Module.finrank ℂ H := by
  have hstep : ∀ k : ℕ,
      ∑ j : Fin (k + 1), Module.finrank ℂ (nilpotentSubspace U (krausUOp U R) j) =
        Module.finrank ℂ
          (LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap) := by
    intro k
    induction k with
    | zero =>
      rw [Fin.sum_univ_one]
      exact congrArg (fun S : Submodule ℂ H ↦ Module.finrank ℂ S)
        (nilpotentSubspace_zero U (krausUOp U R))
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      set A := LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap
      set B := nilpotentSubspace U (krausUOp U R) (k + 1)
      have hdisj : Disjoint A B := by
        rw [Submodule.disjoint_def]
        intro x hxA hxB
        have hxO : x ∈ Aᗮ := hxB.2
        have h0 : ⟪x, x⟫_ℂ = 0 := (Submodule.mem_orthogonal A x).mp hxO x hxA
        exact inner_self_eq_zero.mp h0
      have hsup : A ⊔ B =
          LinearMap.ker ((krausUOp U R)^[k + 2] (U : H →L[ℂ] H)).toLinearMap := by
        change (LinearMap.ker ((krausUOp U R)^[k + 1] (U : H →L[ℂ] H)).toLinearMap) ⊔
            nilpotentSubspace U (krausUOp U R) (k + 1) =
          LinearMap.ker ((krausUOp U R)^[k + 2] (U : H →L[ℂ] H)).toLinearMap
        rw [← iSup_nilpotentSubspace_eq_ker U R k, ← iSup_nilpotentSubspace_eq_ker U R (k + 1)]
        refine le_antisymm (sup_le (iSup_le fun j ↦ ?_) ?_) (iSup_le fun j ↦ ?_)
        · exact le_iSup (fun r : Fin (k + 2) ↦ nilpotentSubspace U (krausUOp U R) r) j.castSucc
        · exact le_iSup (fun r : Fin (k + 2) ↦ nilpotentSubspace U (krausUOp U R) r)
            (Fin.last (k + 1))
        · refine Fin.lastCases ?_ ?_ j
          · exact le_sup_right
          · intro m; exact le_trans (le_iSup (fun r : Fin (k + 1) ↦
              nilpotentSubspace U (krausUOp U R) r) m) le_sup_left
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
      rw [hdisj.eq_bot, finrank_bot, add_zero, hsup] at hdim
      exact hdim.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp only [ucpNilpotentType_apply]
  change (∑ j : Fin (k + 1), Module.finrank ℂ (nilpotentSubspace U (krausUOp U R) j)) =
    Module.finrank ℂ H
  rw [hstep k, hnilp (U : H →L[ℂ] H), ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero,
    finrank_top]

/-- For any Kraus $U$-map and $p \ge 2$, the intersection of the subspaces
$\mathcal{K}_1, \dots, \mathcal{K}_p$ is trivial ($\{0\}$). -/
theorem iInf_nilpotentSubspace_eq_bot {ι : Type*} [Fintype ι] (U : unitary (H →L[ℂ] H))
    (R : ι → H →L[ℂ] H) {p : ℕ} (hp : 2 ≤ p) :
    (⨅ j : Fin p, nilpotentSubspace U (krausUOp U R) j) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hx0 : x ∈ nilpotentSubspace U (krausUOp U R) 0 := hx ⟨0, by omega⟩
  have hx1 : x ∈ nilpotentSubspace U (krausUOp U R) 1 := hx ⟨1, by omega⟩
  have horth : nilpotentSubspace U (krausUOp U R) 0 ≤
      (nilpotentSubspace U (krausUOp U R) 1)ᗮ :=
    nilpotentSubspace_orthogonal U R (by decide)
  have h0 : ⟪x, x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp (horth hx0) x hx1
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp h0

private def opToMatStarAlgEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ where
  toFun T := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟪b i, T (b j)⟫_ℂ)
  invFun M := ∑ i : Fin d, ∑ j : Fin d, M i j • InnerProductSpace.rankOne ℂ (b i) (b j)
  left_inv T := by
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      InnerProductSpace.rankOne_apply]
    have hinner (i : Fin d) :
        ∑ j : Fin d, ⟪b i, T (b j)⟫_ℂ • ⟪b j, x⟫_ℂ • b i =
          ⟪b i, T (∑ j : Fin d, ⟪b j, x⟫_ℂ • b j)⟫_ℂ • b i := by
      simp only [smul_smul, ← Finset.sum_smul]
      congr 1
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
    calc
      ∑ i : Fin d, ∑ j : Fin d, ⟪b i, T (b j)⟫_ℂ • ⟪b j, x⟫_ℂ • b i =
          ∑ i : Fin d, ⟪b i, T (∑ j : Fin d, ⟪b j, x⟫_ℂ • b j)⟫_ℂ • b i :=
        Finset.sum_congr rfl fun i _ ↦ hinner i
      _ = ∑ i : Fin d, ⟪b i, T x⟫_ℂ • b i := by rw [b.sum_repr' x]
      _ = T x := b.sum_repr' (T x)
  right_inv M := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.rankOne_apply, inner_sum,
      inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  map_mul' S T := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      mul_apply_eq_comp]
    calc
      ⟪b i, S (T (b j))⟫_ℂ = ⟪S.adjoint (b i), T (b j)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left S (T (b j)) (b i)).symm
      _ = ∑ k : Fin d, ⟪S.adjoint (b i), b k⟫_ℂ * ⟪b k, T (b j)⟫_ℂ :=
        (b.sum_inner_mul_inner (S.adjoint (b i)) (T (b j))).symm
      _ = ∑ k : Fin d, ⟪b i, S (b k)⟫_ℂ * ⟪b k, T (b j)⟫_ℂ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
  map_add' S T := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply,
      add_apply, inner_add_right]
  map_smul' c T := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply,
      smul_apply, inner_smul_right, smul_eq_mul]
  map_star' T := by
    ext i j
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      Complex.star_def]
    exact (inner_conj_symm (T (b i)) (b j)).symm

private lemma map_cstarMatrix_nonneg_of_hom {F A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (f : F) {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) A} (hM : 0 ≤ M) :
    0 ≤ M.map f := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hmul : (star R * R).map f = star (R.map f) * (R.map f) := by
    ext i j
    simp [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum, map_mul,
      map_star]
  rw [hmul]
  exact star_mul_self_nonneg _

/-- Every completely $U$-positive map $\psi$ on a finite-dimensional Hilbert space admits a finite
Kraus $U$-decomposition $\psi(X) = \sum_{i=1}^{l} R_i^{\#} X R_i$. -/
theorem exists_krausUOp_of_isUCP [FiniteDimensional ℂ H]
    (U : unitary (H →L[ℂ] H)) {ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)}
    (hψ : IsUCP U ψ) :
    ∃ (l : ℕ) (R : Fin l → H →L[ℂ] H), ψ = krausUOp U R := by
  let d := Module.finrank ℂ H
  let b : OrthonormalBasis (Fin d) ℂ H := stdOrthonormalBasis ℂ H
  let e := opToMatStarAlgEquiv b
  let φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) := uUntwist U U ψ
  have hφ : IsCompletelyPositive φ :=
    (isCompletelyUPositive_iff_isCompletelyPositive_uUntwist U U ψ).mp ((isUCP_iff U ψ).mp hψ)
  let Φ : CStarMatrix (Fin d) (Fin d) ℂ →ₗ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ :=
    { toFun := fun M ↦ e (φ (e.symm M))
      map_add' := fun M N ↦ by simp
      map_smul' := fun c M ↦ by simp }
  have hΦ : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin d) (Fin d) ℂ)),
      0 ≤ M → 0 ≤ M.map Φ := by
    intro k M hM
    have hMe : 0 ≤ M.map e.symm := map_cstarMatrix_nonneg_of_hom e.symm hM
    have hφMe : 0 ≤ (M.map e.symm).map φ :=
      (isCompletelyPositive_iff φ).mp hφ k (M.map e.symm) hMe
    have hres : 0 ≤ ((M.map e.symm).map φ).map e := map_cstarMatrix_nonneg_of_hom e hφMe
    have heq : M.map Φ = ((M.map e.symm).map φ).map e := by
      ext i j
      simp [Φ]
    rwa [heq]
  obtain ⟨K, hK⟩ := (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus Φ).mp hΦ
  let K' : (Fin d × Fin d) → (H →L[ℂ] H) := fun s ↦ e.symm (K s)
  have huUntwist (X : H →L[ℂ] H) : φ X = ∑ s : Fin d × Fin d, star (K' s) * X * K' s := by
    calc
      φ X = e.symm (e (φ (e.symm (e X)))) := by simp
      _ = e.symm (Φ (e X)) := by simp [Φ]
      _ = e.symm (∑ s : Fin d × Fin d, (K s).conjTranspose * e X * K s) := by rw [hK (e X)]
      _ = ∑ s : Fin d × Fin d, star (K' s) * X * K' s := by
        simp [K', map_sum, map_mul, ← CStarMatrix.star_eq_conjTranspose, map_star]
  refine ⟨d * d, fun i ↦ K' (finProdFinEquiv.symm i), LinearMap.ext fun X ↦ ?_⟩
  have htwist : ψ X = (U : H →L[ℂ] H) * φ (star (U : H →L[ℂ] H) * X) := by
    rw [← uTwist_apply, uTwist_uUntwist]
  calc
    ψ X = (U : H →L[ℂ] H) * φ (star (U : H →L[ℂ] H) * X) := htwist
    _ = (U : H →L[ℂ] H) *
          ∑ s : Fin d × Fin d, star (K' s) * (star (U : H →L[ℂ] H) * X) * K' s := by
        rw [huUntwist]
    _ = ∑ s : Fin d × Fin d, uAdjoint U (K' s) * X * K' s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [uAdjoint_def, mul_assoc]
    _ = ∑ i : Fin (d * d), uAdjoint U (K' (finProdFinEquiv.symm i)) * X *
          K' (finProdFinEquiv.symm i) := by
        symm
        exact Equiv.sum_comp finProdFinEquiv.symm fun s ↦ uAdjoint U (K' s) * X * K' s
    _ = krausUOp U (fun i ↦ K' (finProdFinEquiv.symm i)) X := by rw [krausUOp_apply]

/-- Monotonicity of the kernel filtration $\ker(\psi^j(U)) \le \ker(\psi^k(U))$ for $j \le k$
for any completely $U$-positive map $\psi$ on a finite-dimensional Hilbert space. -/
theorem ker_iterate_unitary_mono_of_isUCP [FiniteDimensional ℂ H]
    (U : unitary (H →L[ℂ] H)) {ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hψ : IsUCP U ψ)
    {j k : ℕ} (hjk : j ≤ k) :
    LinearMap.ker (ψ^[j] (U : H →L[ℂ] H)).toLinearMap ≤
      LinearMap.ker (ψ^[k] (U : H →L[ℂ] H)).toLinearMap := by
  obtain ⟨l, R, rfl⟩ := exists_krausUOp_of_isUCP U hψ
  exact ker_krausUOp_iterate_mono U R hjk

/-- For any completely $U$-positive map $\psi$ on a finite-dimensional Hilbert space, distinct
subspaces $\mathcal{K}_j$ and $\mathcal{K}_k$ ($j \ne k$) are mutually orthogonal. -/
theorem nilpotentSubspace_orthogonal_of_isUCP [FiniteDimensional ℂ H]
    (U : unitary (H →L[ℂ] H)) {ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hψ : IsUCP U ψ)
    {j k : ℕ} (hjk : j ≠ k) :
    nilpotentSubspace U ψ j ≤ (nilpotentSubspace U ψ k)ᗮ := by
  obtain ⟨l, R, rfl⟩ := exists_krausUOp_of_isUCP U hψ
  exact nilpotentSubspace_orthogonal U R hjk

/-- For any completely $U$-positive map $\psi$ on a finite-dimensional Hilbert space and $p \ge 2$,
the intersection of the subspaces $\mathcal{K}_1, \dots, \mathcal{K}_p$ is trivial ($\{0\}$). -/
theorem iInf_nilpotentSubspace_eq_bot_of_isUCP [FiniteDimensional ℂ H]
    (U : unitary (H →L[ℂ] H)) {ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hψ : IsUCP U ψ)
    {p : ℕ} (hp : 2 ≤ p) :
    (⨅ j : Fin p, nilpotentSubspace U ψ j) = ⊥ := by
  obtain ⟨l, R, rfl⟩ := exists_krausUOp_of_isUCP U hψ
  exact iInf_nilpotentSubspace_eq_bot U R hp

/-- When a completely $U$-positive map $\psi$ on a finite-dimensional Hilbert space is nilpotent of
order $p \ge 1$ ($\psi^p = 0$), the pairwise orthogonal subspaces $\mathcal{K}_1, \dots,
\mathcal{K}_p$ span the entire Hilbert space $\mathcal{H}$. -/
theorem iSup_nilpotentSubspace_eq_top_of_isUCP [FiniteDimensional ℂ H]
    (U : unitary (H →L[ℂ] H)) {ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hψ : IsUCP U ψ)
    {p : ℕ} (hp : 0 < p) (hnilp : ∀ X : H →L[ℂ] H, ψ^[p] X = 0) :
    (⨆ j : Fin p, nilpotentSubspace U ψ j) = ⊤ := by
  obtain ⟨l, R, rfl⟩ := exists_krausUOp_of_isUCP U hψ
  exact iSup_nilpotentSubspace_eq_top U R hp hnilp

/-- For any nilpotent completely $U$-positive map $\psi$ of order $p \ge 1$ on a finite-dimensional
Hilbert space, the sum of the entries of its $U$-CP nilpotent type $(c_1, \dots, c_p)$ equals
$\dim_{\mathbb{C}}(\mathcal{H})$. -/
theorem sum_ucpNilpotentType_of_isUCP [FiniteDimensional ℂ H]
    (U : unitary (H →L[ℂ] H)) {ψ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)} (hψ : IsUCP U ψ)
    {p : ℕ} (hp : 0 < p) (hnilp : ∀ X : H →L[ℂ] H, ψ^[p] X = 0) :
    ∑ j : Fin p, ucpNilpotentType U ψ p j = Module.finrank ℂ H := by
  obtain ⟨l, R, rfl⟩ := exists_krausUOp_of_isUCP U hψ
  exact sum_ucpNilpotentType U R hp hnilp

end NilpotentUCP

end Papers.arxiv_2404_18160
