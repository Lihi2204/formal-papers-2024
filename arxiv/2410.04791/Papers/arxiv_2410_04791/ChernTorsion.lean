module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04791.HermitianLieAlgebra
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Chern Torsion, Bianchi Identities, and Hermitian-Symplectic Criterion

Chern connection, Chern torsion, Jacobi/Bianchi identities, and the matrix characterization
(`Lemma 1`) of Hermitian-symplectic and Kähler metrics under unitary frames and frame changes,
formalizing Section 2 (lines 207–250) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) in Lean with standard axioms.

## Main declarations

- **Chern connection, torsion, and Bianchi/Jacobi identities**:
  `Papers.arxiv_2410_04791.chernConn`, `Papers.arxiv_2410_04791.chernTorsion`,
  `Papers.arxiv_2410_04791.chernCovDeriv`,
  `Papers.arxiv_2410_04791.chernCovDeriv_sub_eq_lie_frame_conjFrame`,
  `Papers.arxiv_2410_04791.chernCovDeriv_torsion_frame_frame`,
  `Papers.arxiv_2410_04791.jacobi_structC`, `Papers.arxiv_2410_04791.jacobi_structC_structD`,
  `Papers.arxiv_2410_04791.jacobi_mixed_structC_structD`.
- **Matrix characterization of Hermitian-symplectic and Kähler metrics and frame changes**:
  `Papers.arxiv_2410_04791.isHermitianSymplecticMetric_iff_exists_skewMatrix`,
  `Papers.arxiv_2410_04791.isHermitianSymplecticMetric_iff_forall_unitaryFrame`,
  `Papers.arxiv_2410_04791.isKahlerMetric_iff_chernTorsion_eq_zero`,
  `Papers.arxiv_2410_04791.metricOfFrame`, `Papers.arxiv_2410_04791.transformFrame`,
  `Papers.arxiv_2410_04791.structC_transformFrame_unitary`,
  `Papers.arxiv_2410_04791.structD_transformFrame_unitary`,
  `Papers.arxiv_2410_04791.chernTorsion_transformFrame_unitary`.

## Source correspondence

In `main.tex` (Section 2, lines 207–250):
- `\label{Gamma}` and `\label{torsion}` (lines 208–214): `chernConn`, `chernTorsion`,
  `chernCovDeriv_sub_eq_lie_frame_conjFrame`, `chernCovDeriv_torsion_frame_frame`.
- `\label{Jacobi}` (lines 216–224): `jacobi_structC`, `jacobi_structC_structD`,
  `jacobi_mixed_structC_structD`.
- `\label{lemma1}` and `\label{eq:HS}` (lines 226–249):
  `isHermitianSymplecticMetric_iff_exists_skewMatrix`,
  `isHermitianSymplecticMetric_iff_forall_unitaryFrame`,
  `isKahlerMetric_iff_chernTorsion_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2410_04791

noncomputable section

/-! ### 4. Chern Connection, Torsion, and Jacobi / Bianchi Identities -/

section ChernTorsion

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Helper: trace of `ad x` on $\mathbb{C} \otimes_{\mathbb{R}} L$ equals the real trace of
`ad x` as a complex scalar. -/
private lemma trace_ad_baseChange
    [FiniteDimensional ℝ L] (x : L) :
    LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x)) =
      ((LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x) : ℝ) : ℂ) := by
  have had : LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) =
      (LieAlgebra.ad ℝ L x : L →ₗ[ℝ] L).baseChange ℂ := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    | tmul a y =>
      simp only [LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
        LinearMap.baseChange_tmul]
  rw [had, LinearMap.trace_baseChange]
  rfl

/-- **Unimodularity criterion**: a finite-dimensional real Lie algebra $L$
with integrable complex structure $J$ and frame $e$ is unimodular if and only if
$\sum_i (C^i_{ik} + D^i_{ik}) = 0$ for every $k \in \mathrm{Fin}\, n$. -/
theorem isUnimodular_iff_sum_structC_add_structD_eq_zero [FiniteDimensional ℝ L] {n : ℕ}
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) :
    LieAlgebra.IsUnimodular ℝ L ↔
      ∀ k : Fin n, ∑ i : Fin n, (structC hJ.1 he i i k + structD hJ.1 he i i k) = 0 := by
  have htr_ek : ∀ k : Fin n,
      LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e k)) =
        -∑ i : Fin n, (structC hJ.1 he i i k + structD hJ.1 he i i k) := fun k ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℂ (he.fullBasis hJ.1), Matrix.trace,
      Fintype.sum_sum_type]
    have h1 : ∀ i : Fin n,
        (LinearMap.toMatrix (he.fullBasis hJ.1) (he.fullBasis hJ.1)
          (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e k))).diag (Sum.inl i) =
          -structC hJ.1 he i i k := fun i ↦ by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, IsFrame.fullBasis_inl,
        ← (he.fullBasis hJ.1).coord_apply, LieAlgebra.ad_apply, ← lie_skew (e k) (e i), map_neg]
      rfl
    have h2 : ∀ i : Fin n,
        (LinearMap.toMatrix (he.fullBasis hJ.1) (he.fullBasis hJ.1)
          (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e k))).diag (Sum.inr i) =
          -structD hJ.1 he i i k := fun i ↦ by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, IsFrame.fullBasis_inr,
        ← (he.fullBasis hJ.1).coord_apply, LieAlgebra.ad_apply,
        ← lie_skew (e k) (TauCeti.tmulConj L (e i)), map_neg]
      rfl
    simp only [h1, h2, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    ring
  have htr_conj : ∀ k : Fin n,
      LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (TauCeti.tmulConj L (e k))) =
        star (LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e k))) := fun k ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℂ (he.fullBasis hJ.1), Matrix.trace,
      LinearMap.trace_eq_matrix_trace ℂ (he.fullBasis hJ.1), Matrix.trace,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, IsFrame.fullBasis_inl,
      IsFrame.fullBasis_inr, LieAlgebra.ad_apply]
    have hdiag1 : ∀ i : Fin n,
        ((he.fullBasis hJ.1).repr ⁅TauCeti.tmulConj L (e k), e i⁆) (Sum.inl i) =
          star (((he.fullBasis hJ.1).repr ⁅e k, TauCeti.tmulConj L (e i)⁆) (Sum.inr i)) :=
      fun i ↦ by
        rw [← (he.fullBasis hJ.1).coord_apply, ← (he.fullBasis hJ.1).coord_apply]
        change coframe hJ.1 he i ⁅TauCeti.tmulConj L (e k), e i⁆ =
          star (conjCoframe hJ.1 he i ⁅e k, TauCeti.tmulConj L (e i)⁆)
        rw [conjCoframe_apply, LieAlgebra.tmulConj_lie, TauCeti.tmulConj_tmulConj]
        exact (star_star _).symm
    have hdiag2 : ∀ i : Fin n,
        ((he.fullBasis hJ.1).repr ⁅TauCeti.tmulConj L (e k), TauCeti.tmulConj L (e i)⁆)
            (Sum.inr i) =
          star (((he.fullBasis hJ.1).repr ⁅e k, e i⁆) (Sum.inl i)) := fun i ↦ by
      rw [← (he.fullBasis hJ.1).coord_apply, ← (he.fullBasis hJ.1).coord_apply]
      change conjCoframe hJ.1 he i ⁅TauCeti.tmulConj L (e k), TauCeti.tmulConj L (e i)⁆ =
        star (coframe hJ.1 he i ⁅e k, e i⁆)
      rw [conjCoframe_apply, LieAlgebra.tmulConj_lie, TauCeti.tmulConj_tmulConj,
        TauCeti.tmulConj_tmulConj]
    simp only [hdiag1, hdiag2, star_add, star_sum, add_comm]
  rw [LieAlgebra.isUnimodular_iff]
  refine ⟨fun h k ↦ ?_, fun h x ↦ ?_⟩
  · have had : LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (e k)) = 0 := by
      have hek : e k = (1 : ℂ) ⊗ₜ[ℝ] TauCeti.realPart L (e k) +
          Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart L (e k) :=
        (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart L (e k)).symm
      rw [hek]
      have hIm : Complex.I ⊗ₜ[ℝ] TauCeti.imaginaryPart L (e k) =
          Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] TauCeti.imaginaryPart L (e k)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hIm, map_add, map_smul, map_add, map_smul, smul_eq_mul, trace_ad_baseChange,
        trace_ad_baseChange, h _, h _, Complex.ofReal_zero, mul_zero, add_zero]
    rw [htr_ek k, neg_eq_zero] at had
    exact had
  · have htrC : ∀ u : ℂ ⊗[ℝ] L,
        LinearMap.trace ℂ (ℂ ⊗[ℝ] L) (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) u) = 0 := fun u ↦ by
      rw [← sum_coframe_add_conjCoframe hJ.1 he u, map_add, map_sum, map_sum, map_add,
        map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, htr_conj, htr_ek, h, neg_zero, star_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
    have h1 := htrC ((1 : ℂ) ⊗ₜ[ℝ] x)
    rw [trace_ad_baseChange, Complex.ofReal_eq_zero] at h1
    exact h1



/-- **Chern connection Christoffel symbols** $\Gamma^j_{ik} = D^j_{ik}$ relative to a frame `e`.
Index order is `(j, i, k)` matching upper index $j$ and lower indices $i, k$. -/
def chernConn {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) : ℂ :=
  structD hJ2 he j i k

/-- Definitional formula $\Gamma^j_{ik} = D^j_{ik}$ for `chernConn`. -/
theorem chernConn_def {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    chernConn hJ2 he j i k = structD hJ2 he j i k := rfl

/-- **Chern torsion components** $T^j_{ik} = -C^j_{ik} - D^j_{ik} + D^j_{ki}$. -/
def chernTorsion {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) : ℂ :=
  -structC hJ2 he j i k - structD hJ2 he j i k + structD hJ2 he j k i

/-- Definitional formula for `chernTorsion`. -/
theorem chernTorsion_def {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    chernTorsion hJ2 he j i k =
      -structC hJ2 he j i k - structD hJ2 he j i k + structD hJ2 he j k i := rfl

/-- Chern torsion expressed in terms of `chernConn`:
$T^j_{ik} = -C^j_{ik} - \Gamma^j_{ik} + \Gamma^j_{ki}$. -/
theorem chernTorsion_eq_chernConn {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    chernTorsion hJ2 he j i k =
      -structC hJ2 he j i k - chernConn hJ2 he j i k + chernConn hJ2 he j k i := rfl

theorem chernTorsion_skew {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    chernTorsion hJ2 he j k i = -chernTorsion hJ2 he j i k := by
  rw [chernTorsion, chernTorsion, structC_skew]; ring

@[simp]
theorem chernTorsion_self {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i : Fin n) :
    chernTorsion hJ2 he j i i = 0 := by
  rw [chernTorsion, structC_self]; ring

/-- Left-invariant Chern connection covariant derivative $\nabla^{\mathrm{Ch}}_u v$ of
$v \in \mathbb{C} \otimes_{\mathbb{R}} L$ along $u \in \mathbb{C} \otimes_{\mathbb{R}} L$
determined by a unitary frame `e`:
$\nabla_{e_i} e_k = \sum_j \Gamma^j_{ki} e_j = \sum_j D^j_{ki} e_j$,
$\nabla_{\bar{e}_i} e_k = -\sum_j \overline{\Gamma^k_{ji}} e_j$,
$\nabla_{e_i} \bar{e}_k = -\sum_j \Gamma^k_{ji} \bar{e}_j$. -/
def chernCovDeriv {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (u v : ℂ ⊗[ℝ] L) : ℂ ⊗[ℝ] L :=
  ∑ j : Fin n,
    (∑ i : Fin n, ∑ k : Fin n,
      (coframe hJ2 he i u * coframe hJ2 he k v * chernConn hJ2 he j k i -
       conjCoframe hJ2 he i u * coframe hJ2 he k v * star (chernConn hJ2 he k j i))) • e j +
  ∑ j : Fin n,
    (∑ i : Fin n, ∑ k : Fin n,
      (conjCoframe hJ2 he i u * conjCoframe hJ2 he k v * star (chernConn hJ2 he j k i) -
       coframe hJ2 he i u * conjCoframe hJ2 he k v * chernConn hJ2 he k j i)) •
      TauCeti.tmulConj L (e j)

@[simp]
theorem chernCovDeriv_frame_frame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ2 he (e i) (e k) = ∑ j : Fin n, structD hJ2 he j k i • e j := by
  simp only [chernCovDeriv, chernConn_def, coframe_apply_frame, conjCoframe_apply_frame,
    zero_mul, sub_zero, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [↓reduceIte, one_mul]
    · intro y _ hy
      simp only [hy, ↓reduceIte, mul_zero, zero_mul]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [hx, ↓reduceIte, zero_mul]

/-- Frame action of `chernCovDeriv` in terms of `chernConn`:
$\nabla_{e_k} e_i = \sum_j \Gamma^j_{ik} e_j$. -/
theorem chernCovDeriv_frame_frame_eq_chernConn {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (k i : Fin n) :
    chernCovDeriv hJ2 he (e k) (e i) = ∑ j : Fin n, chernConn hJ2 he j i k • e j :=
  chernCovDeriv_frame_frame hJ2 he k i

/-- Coframe extraction of the Chern connection Christoffel symbols:
$\varphi_j(\nabla_{e_k} e_i) = \Gamma^j_{ik}$. -/
theorem coframe_chernCovDeriv_frame_frame {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (j i k : Fin n) :
    coframe hJ2 he j (chernCovDeriv hJ2 he (e k) (e i)) = chernConn hJ2 he j i k := by
  rw [chernCovDeriv_frame_frame_eq_chernConn, map_sum]
  simp only [map_smul, smul_eq_mul, coframe_apply_frame, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[simp]
theorem chernCovDeriv_conjFrame_frame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ2 he (TauCeti.tmulConj L (e i)) (e k) =
      -∑ j : Fin n, star (structD hJ2 he k j i) • e j := by
  simp only [chernCovDeriv, chernConn_def, coframe_apply_conjFrame, conjCoframe_apply_conjFrame,
    coframe_apply_frame, conjCoframe_apply_frame, zero_mul, zero_sub, mul_zero,
    neg_zero, zero_smul, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_smul]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [↓reduceIte, one_mul]
    · intro y _ hy
      simp only [hy, ↓reduceIte, mul_zero, zero_mul]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [hx, ↓reduceIte, zero_mul]

/-- Mixed `(0,1)`-`(1,0)` action of `chernCovDeriv` in terms of `chernConn`:
$\nabla_{\bar{e}_i} e_k = -\sum_j \overline{\Gamma^k_{ji}} e_j$. -/
theorem chernCovDeriv_conjFrame_frame_eq_chernConn {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ2 he (TauCeti.tmulConj L (e i)) (e k) =
      -∑ j : Fin n, star (chernConn hJ2 he k j i) • e j :=
  chernCovDeriv_conjFrame_frame hJ2 he i k

@[simp]
theorem chernCovDeriv_frame_conjFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ2 he (e i) (TauCeti.tmulConj L (e k)) =
      -∑ j : Fin n, structD hJ2 he k j i • TauCeti.tmulConj L (e j) := by
  simp only [chernCovDeriv, chernConn_def, coframe_apply_frame, conjCoframe_apply_frame,
    coframe_apply_conjFrame, conjCoframe_apply_conjFrame, zero_mul, zero_sub, mul_zero,
    neg_zero, zero_smul, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_smul]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [↓reduceIte, one_mul]
    · intro y _ hy
      simp only [hy, ↓reduceIte, mul_zero, zero_mul]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [hx, ↓reduceIte, zero_mul]

/-- Mixed `(1,0)`-`(0,1)` action of `chernCovDeriv` in terms of `chernConn`:
$\nabla_{e_i} \bar{e}_k = -\sum_j \Gamma^k_{ji} \bar{e}_j$. -/
theorem chernCovDeriv_frame_conjFrame_eq_chernConn {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ2 he (e i) (TauCeti.tmulConj L (e k)) =
      -∑ j : Fin n, chernConn hJ2 he k j i • TauCeti.tmulConj L (e j) :=
  chernCovDeriv_frame_conjFrame hJ2 he i k

/-- Compatibility of `chernCovDeriv` with the metric on a unitary frame:
$g_{\mathbb{C}}(\nabla_u v, \bar{w}) + g_{\mathbb{C}}(v, \nabla_{\bar{u}} \bar{w}) = 0$
on frame vectors. -/
theorem chernCovDeriv_metric_compat {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L}
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) (i j k : Fin n) :
    gComplex g (chernCovDeriv hJ2 he.isFrame (e i) (e j)) (TauCeti.tmulConj L (e k)) +
      gComplex g (e j) (chernCovDeriv hJ2 he.isFrame (e i) (TauCeti.tmulConj L (e k))) = 0 := by
  rw [chernCovDeriv_frame_frame, chernCovDeriv_frame_conjFrame, map_sum, map_neg, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, he.gComplex_eq,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ x : Fin n, if j = x then structD hJ2 he.isFrame k x i else 0) =
      structD hJ2 he.isFrame k j i := by
    rw [Finset.sum_ite_eq]
    exact ite_eq_left (Finset.mem_univ j)
  rw [hsum, add_neg_eq_zero]

/-- **Chern connection $(1,1)$-torsion vanishing**:
$\nabla_{e_i} \bar{e}_k - \nabla_{\bar{e}_k} e_i = [e_i, \bar{e}_k]$. -/
theorem chernCovDeriv_sub_eq_lie_frame_conjFrame {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ2 he (e i) (TauCeti.tmulConj L (e k)) -
        chernCovDeriv hJ2 he (TauCeti.tmulConj L (e k)) (e i) =
      ⁅e i, TauCeti.tmulConj L (e k)⁆ := by
  rw [chernCovDeriv_frame_conjFrame hJ2 he i k, chernCovDeriv_conjFrame_frame hJ2 he k i,
    lie_frame_conjFrame hJ2 he i k, sub_neg_eq_add, Finset.sum_sub_distrib]
  abel

/-- **Chern connection $(2,0)$-torsion**:
$\nabla_{e_i} e_k - \nabla_{e_k} e_i - [e_i, e_k] = \sum_j T^j_{ik} e_j$. -/
theorem chernCovDeriv_torsion_frame_frame {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i k : Fin n) :
    chernCovDeriv hJ.1 he (e i) (e k) - chernCovDeriv hJ.1 he (e k) (e i) - ⁅e i, e k⁆ =
      ∑ j : Fin n, chernTorsion hJ.1 he j i k • e j := by
  rw [chernCovDeriv_frame_frame, chernCovDeriv_frame_frame, lie_frame_frame hJ he i k]
  simp only [chernTorsion, sub_smul, add_smul, neg_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- **Jacobi identity (1)** (`\label{Jacobi}` first line):
$\sum_r (C^r_{ij} C^l_{rk} + C^r_{jk} C^l_{ri} + C^r_{ki} C^l_{rj}) = 0$. -/
theorem jacobi_structC {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j k l : Fin n) :
    ∑ r : Fin n,
      (structC hJ.1 he r i j * structC hJ.1 he l r k +
       structC hJ.1 he r j k * structC hJ.1 he l r i +
       structC hJ.1 he r k i * structC hJ.1 he l r j) = 0 := by
  have hjac := lie_jacobi (e i) (e j) (e k)
  have h1 : ⁅⁅e i, e j⁆, e k⁆ = ∑ r : Fin n, structC hJ.1 he r i j • ⁅e r, e k⁆ := by
    rw [lie_frame_frame hJ he i j, sum_lie]
    simp only [smul_lie]
  have h2 : ⁅⁅e j, e k⁆, e i⁆ = ∑ r : Fin n, structC hJ.1 he r j k • ⁅e r, e i⁆ := by
    rw [lie_frame_frame hJ he j k, sum_lie]
    simp only [smul_lie]
  have h3 : ⁅⁅e k, e i⁆, e j⁆ = ∑ r : Fin n, structC hJ.1 he r k i • ⁅e r, e j⁆ := by
    rw [lie_frame_frame hJ he k i, sum_lie]
    simp only [smul_lie]
  have hjac' : ⁅⁅e i, e j⁆, e k⁆ + ⁅⁅e j, e k⁆, e i⁆ + ⁅⁅e k, e i⁆, e j⁆ = 0 := by
    rw [← lie_skew ⁅e j, e k⁆ (e i), ← lie_skew ⁅e k, e i⁆ (e j),
      ← lie_skew ⁅e i, e j⁆ (e k)]
    rw [← neg_add, ← neg_add, neg_eq_zero]
    abel_nf at hjac ⊢
    exact hjac
  have hco := congrArg (coframe hJ.1 he l) hjac'
  rw [map_zero, map_add, map_add, h1, h2, h3, map_sum, map_sum, map_sum] at hco
  simp only [map_smul, smul_eq_mul] at hco
  change (∑ x : Fin n, structC hJ.1 he x i j * structC hJ.1 he l x k) +
      (∑ x : Fin n, structC hJ.1 he x j k * structC hJ.1 he l x i) +
      (∑ x : Fin n, structC hJ.1 he x k i * structC hJ.1 he l x j) = 0 at hco
  simpa only [Finset.sum_add_distrib] using hco

/-- **Jacobi identity (2)** (`\label{Jacobi}` second line, $(0,1)$-projection of
$[\bar{e}_l, [e_i, e_k]]$ onto $\bar{\varphi}_j$):
$\sum_r (C^r_{ik} D^{\ell}_{jr} - D^{\ell}_{ri} D^r_{jk} + D^{\ell}_{rk} D^r_{ji}) = 0$. -/
theorem jacobi_structC_structD {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j k l : Fin n) :
    ∑ r : Fin n,
      (structC hJ.1 he r i k * structD hJ.1 he l j r -
       structD hJ.1 he l r i * structD hJ.1 he r j k +
       structD hJ.1 he l r k * structD hJ.1 he r j i) = 0 := by
  have hjac : ⁅TauCeti.tmulConj L (e l), ⁅e i, e k⁆⁆ -
      ⁅⁅TauCeti.tmulConj L (e l), e i⁆, e k⁆ +
      ⁅⁅TauCeti.tmulConj L (e l), e k⁆, e i⁆ = 0 := by
    have h0 := lie_jacobi (TauCeti.tmulConj L (e l)) (e i) (e k)
    rw [← lie_skew ⁅TauCeti.tmulConj L (e l), e i⁆ (e k),
      ← lie_skew ⁅TauCeti.tmulConj L (e l), e k⁆ (e i),
      ← lie_skew (TauCeti.tmulConj L (e l)) (e k)]
    simp only [lie_neg, neg_neg, sub_neg_eq_add]
    rw [add_assoc, add_comm ⁅e k, ⁅TauCeti.tmulConj L (e l), e i⁆⁆, ← add_assoc]
    exact h0
  have hco := congrArg (conjCoframe hJ.1 he j) hjac
  have h_in10 : ∀ a b : Fin n, conjCoframe hJ.1 he j ⁅e a, e b⁆ = 0 := fun a b ↦ by
    rw [lie_frame_frame hJ he a b, map_sum]
    simp only [map_smul, smul_eq_mul, conjCoframe_apply_frame, mul_zero, Finset.sum_const_zero]
  have hL : conjCoframe hJ.1 he j ⁅TauCeti.tmulConj L (e l), ⁅e i, e k⁆⁆ =
      ∑ r : Fin n, structC hJ.1 he r i k * structD hJ.1 he l j r := by
    rw [lie_frame_frame hJ he i k, lie_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_smul, map_smul, smul_eq_mul, structD_def]
  have hR1 : conjCoframe hJ.1 he j ⁅⁅TauCeti.tmulConj L (e l), e i⁆, e k⁆ =
      ∑ r : Fin n, structD hJ.1 he l r i * structD hJ.1 he r j k := by
    rw [lie_conjFrame_frame hJ.1 he l i, sum_lie, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      h_in10 r k, mul_zero, sub_zero]
    rfl
  have hR2 : conjCoframe hJ.1 he j ⁅⁅TauCeti.tmulConj L (e l), e k⁆, e i⁆ =
      ∑ r : Fin n, structD hJ.1 he l r k * structD hJ.1 he r j i := by
    rw [lie_conjFrame_frame hJ.1 he l k, sum_lie, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      h_in10 r i, mul_zero, sub_zero]
    rfl
  rw [map_zero, map_add, map_sub, hL, hR1, hR2] at hco
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib] using by
    linear_combination hco

/-- **Jacobi identity (3)** (`\label{Jacobi}` third line, $(1,0)$-projection of
$[\bar{e}_l, [e_i, e_k]]$ onto $\varphi_j$):
$\sum_r (C^r_{ik} \overline{D^r_{j l}} - C^j_{rk} \overline{D^i_{r l}} +
  C^j_{ri} \overline{D^k_{r l}} - D^l_{ri} \overline{D^k_{jr}} +
  D^l_{rk} \overline{D^i_{jr}}) = 0$. -/
theorem jacobi_mixed_structC_structD {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (i j k l : Fin n) :
    ∑ r : Fin n,
      (structC hJ.1 he r i k * star (structD hJ.1 he r j l) -
       structC hJ.1 he j r k * star (structD hJ.1 he i r l) +
       structC hJ.1 he j r i * star (structD hJ.1 he k r l) -
       structD hJ.1 he l r i * star (structD hJ.1 he k j r) +
       structD hJ.1 he l r k * star (structD hJ.1 he i j r)) = 0 := by
  have hjac : ⁅TauCeti.tmulConj L (e l), ⁅e i, e k⁆⁆ -
      ⁅⁅TauCeti.tmulConj L (e l), e i⁆, e k⁆ +
      ⁅⁅TauCeti.tmulConj L (e l), e k⁆, e i⁆ = 0 := by
    have h0 := lie_jacobi (TauCeti.tmulConj L (e l)) (e i) (e k)
    rw [← lie_skew ⁅TauCeti.tmulConj L (e l), e i⁆ (e k),
      ← lie_skew ⁅TauCeti.tmulConj L (e l), e k⁆ (e i),
      ← lie_skew (TauCeti.tmulConj L (e l)) (e k)]
    simp only [lie_neg, neg_neg, sub_neg_eq_add]
    rw [add_assoc, add_comm ⁅e k, ⁅TauCeti.tmulConj L (e l), e i⁆⁆, ← add_assoc]
    exact h0
  have h_co10 : ∀ a b : Fin n, coframe hJ.1 he j ⁅e a, e b⁆ = structC hJ.1 he j a b :=
    fun _ _ ↦ rfl
  have h_coMixed : ∀ a b : Fin n,
      coframe hJ.1 he j ⁅TauCeti.tmulConj L (e a), e b⁆ = -star (structD hJ.1 he b j a) := by
    intro a b
    rw [lie_conjFrame_frame hJ.1 he a b, map_sum]
    simp only [map_sub, map_smul, smul_eq_mul, coframe_apply_conjFrame, coframe_apply_frame,
      mul_zero, zero_sub, mul_ite, mul_one, Finset.sum_neg_distrib]
    rw [Finset.sum_ite_eq]
    congr 1
    exact ite_eq_left (Finset.mem_univ j)
  have hL : coframe hJ.1 he j ⁅TauCeti.tmulConj L (e l), ⁅e i, e k⁆⁆ =
      -∑ r : Fin n, structC hJ.1 he r i k * star (structD hJ.1 he r j l) := by
    rw [lie_frame_frame hJ he i k, lie_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_smul, map_smul, smul_eq_mul, h_coMixed l r]
    ring
  have hR1 : coframe hJ.1 he j ⁅⁅TauCeti.tmulConj L (e l), e i⁆, e k⁆ =
      -∑ r : Fin n, (structD hJ.1 he l r i * star (structD hJ.1 he k j r) +
        structC hJ.1 he j r k * star (structD hJ.1 he i r l)) := by
    rw [lie_conjFrame_frame hJ.1 he l i, sum_lie, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      h_coMixed r k, h_co10 r k]
    ring
  have hR2 : coframe hJ.1 he j ⁅⁅TauCeti.tmulConj L (e l), e k⁆, e i⁆ =
      -∑ r : Fin n, (structD hJ.1 he l r k * star (structD hJ.1 he i j r) +
        structC hJ.1 he j r i * star (structD hJ.1 he k r l)) := by
    rw [lie_conjFrame_frame hJ.1 he l k, sum_lie, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sub_lie, smul_lie, smul_lie, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      h_coMixed r i, h_co10 r i]
    ring
  have hco := congrArg (coframe hJ.1 he j) hjac
  rw [map_zero, map_add, map_sub, hL, hR1, hR2] at hco
  have hco' :
      -(∑ r : Fin n, structC hJ.1 he r i k * star (structD hJ.1 he r j l)) +
        (∑ r : Fin n, structD hJ.1 he l r i * star (structD hJ.1 he k j r) +
         ∑ r : Fin n, structC hJ.1 he j r k * star (structD hJ.1 he i r l)) -
        (∑ r : Fin n, structD hJ.1 he l r k * star (structD hJ.1 he i j r) +
         ∑ r : Fin n, structC hJ.1 he j r i * star (structD hJ.1 he k r l)) = 0 := by
    simp only [Finset.sum_add_distrib] at hco
    linear_combination hco
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linear_combination -hco'

end ChernTorsion

/-! ### 5. Matrix Characterization of Hermitian-Symplectic & Kähler Metrics and Frame Changes -/

section MatrixAndLemma1

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A complex bilinear form `B` on `ℂ ⊗[ℝ] L` satisfying conjugate symmetry
`B ū v̄ = star (B u v)` is a `ℂ`-Lie `2`-cocycle if and only if its cyclic sum vanishes on
`(e i, e j, e k)` and `(e i, e k, ē j)` for all frame indices `i, j, k`. -/
private lemma isLieTwoCocycle_of_frame_checks {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L))
    (hconj : ∀ u v : ℂ ⊗[ℝ] L, B (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) = star (B u v))
    (h111 : ∀ i j k : Fin n, B ⁅e i, e j⁆ (e k) + B ⁅e j, e k⁆ (e i) + B ⁅e k, e i⁆ (e j) = 0)
    (h110 : ∀ i k j : Fin n,
      B ⁅e i, e k⁆ (TauCeti.tmulConj L (e j)) +
        B ⁅e k, TauCeti.tmulConj L (e j)⁆ (e i) +
        B ⁅TauCeti.tmulConj L (e j), e i⁆ (e k) = 0) :
    B.IsLieTwoCocycle := by
  have h_cyc_rot : ∀ a b c : ℂ ⊗[ℝ] L,
      B ⁅a, b⁆ c + B ⁅b, c⁆ a + B ⁅c, a⁆ b = 0 →
      B ⁅b, c⁆ a + B ⁅c, a⁆ b + B ⁅a, b⁆ c = 0 := fun a b c h ↦ by linear_combination h
  have hconj_trip : ∀ a b c : ℂ ⊗[ℝ] L,
      B ⁅a, b⁆ c + B ⁅b, c⁆ a + B ⁅c, a⁆ b = 0 →
      B ⁅TauCeti.tmulConj L a, TauCeti.tmulConj L b⁆ (TauCeti.tmulConj L c) +
        B ⁅TauCeti.tmulConj L b, TauCeti.tmulConj L c⁆ (TauCeti.tmulConj L a) +
        B ⁅TauCeti.tmulConj L c, TauCeti.tmulConj L a⁆ (TauCeti.tmulConj L b) = 0 := by
    intro a b c h
    simp only [← LieAlgebra.tmulConj_lie, hconj, ← star_add, h, star_zero]
  let F := he.fullBasis hJ2
  have h_basis : ∀ x y z : Fin n ⊕ Fin n,
      B ⁅F x, F y⁆ (F z) + B ⁅F y, F z⁆ (F x) + B ⁅F z, F x⁆ (F y) = 0 := by
    intro x y z
    rcases x with i | i <;> rcases y with j | j <;> rcases z with k | k
    · simp only [F, IsFrame.fullBasis_inl]; exact h111 i j k
    · simp only [F, IsFrame.fullBasis_inl, IsFrame.fullBasis_inr]; exact h110 i j k
    · simp only [F, IsFrame.fullBasis_inl, IsFrame.fullBasis_inr]
      exact h_cyc_rot _ _ _ (h110 k i j)
    · simp only [F, IsFrame.fullBasis_inl, IsFrame.fullBasis_inr]
      have h0 := hconj_trip _ _ _ (h110 j k i)
      rw [TauCeti.tmulConj_tmulConj] at h0
      exact h_cyc_rot _ _ _ (h_cyc_rot _ _ _ h0)
    · simp only [F, IsFrame.fullBasis_inl, IsFrame.fullBasis_inr]
      exact h_cyc_rot _ _ _ (h_cyc_rot _ _ _ (h110 j k i))
    · simp only [F, IsFrame.fullBasis_inl, IsFrame.fullBasis_inr]
      have h0 := hconj_trip _ _ _ (h110 k i j)
      rw [TauCeti.tmulConj_tmulConj] at h0
      exact h_cyc_rot _ _ _ h0
    · simp only [F, IsFrame.fullBasis_inl, IsFrame.fullBasis_inr]
      have h0 := hconj_trip _ _ _ (h110 i j k)
      rw [TauCeti.tmulConj_tmulConj] at h0
      exact h0
    · simp only [F, IsFrame.fullBasis_inr]
      exact hconj_trip _ _ _ (h111 i j k)
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
  intro u v w
  have expand : ∀ a b c : ℂ ⊗[ℝ] L,
      B ⁅a, b⁆ c = ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
        (F.repr a x * F.repr b y * F.repr c z) * B ⁅F x, F y⁆ (F z) := fun a b c ↦ by
    conv_lhs => rw [← F.sum_repr a, ← F.sum_repr b, ← F.sum_repr c]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc
      (∑ z : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ x : Fin n ⊕ Fin n,
          F.repr c z * (F.repr b y * (F.repr a x * B ⁅F x, F y⁆ (F z))))
        = ∑ z : Fin n ⊕ Fin n, ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n,
            (F.repr a x * F.repr b y * F.repr c z) * B ⁅F x, F y⁆ (F z) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ x : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n,
            (F.repr a x * F.repr b y * F.repr c z) * B ⁅F x, F y⁆ (F z) :=
          Finset.sum_comm
      _ = ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
            (F.repr a x * F.repr b y * F.repr c z) * B ⁅F x, F y⁆ (F z) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  have hLsum :
      (∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr u x * F.repr v y * F.repr w z) * B ⁅F x, F y⁆ (F z)) +
        (∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr u x * F.repr v y * F.repr w z) * B ⁅F y, F z⁆ (F x)) +
        (∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr u x * F.repr v y * F.repr w z) * B ⁅F z, F x⁆ (F y)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    calc
      (F.repr u x * F.repr v y * F.repr w z) * B ⁅F x, F y⁆ (F z) +
        (F.repr u x * F.repr v y * F.repr w z) * B ⁅F y, F z⁆ (F x) +
        (F.repr u x * F.repr v y * F.repr w z) * B ⁅F z, F x⁆ (F y) =
        (F.repr u x * F.repr v y * F.repr w z) *
          (B ⁅F x, F y⁆ (F z) + B ⁅F y, F z⁆ (F x) + B ⁅F z, F x⁆ (F y)) := by ring
      _ = 0 := by rw [h_basis x y z, mul_zero]
  have he2 :
      (∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr v x * F.repr w y * F.repr u z) * B ⁅F x, F y⁆ (F z)) =
        ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr u x * F.repr v y * F.repr w z) * B ⁅F y, F z⁆ (F x) := by
    calc
      (∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n, ∑ x : Fin n ⊕ Fin n,
          (F.repr v y * F.repr w z * F.repr u x) * B ⁅F y, F z⁆ (F x))
        = ∑ y : Fin n ⊕ Fin n, ∑ x : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
            (F.repr u x * F.repr v y * F.repr w z) * B ⁅F y, F z⁆ (F x) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
      _ = ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
            (F.repr u x * F.repr v y * F.repr w z) * B ⁅F y, F z⁆ (F x) :=
          Finset.sum_comm
  have he3 :
      (∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr w x * F.repr u y * F.repr v z) * B ⁅F x, F y⁆ (F z)) =
        ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
          (F.repr u x * F.repr v y * F.repr w z) * B ⁅F z, F x⁆ (F y) := by
    calc
      (∑ z : Fin n ⊕ Fin n, ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n,
          (F.repr w z * F.repr u x * F.repr v y) * B ⁅F z, F x⁆ (F y))
        = ∑ x : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n,
            (F.repr u x * F.repr v y * F.repr w z) * B ⁅F z, F x⁆ (F y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
            Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n, ∑ z : Fin n ⊕ Fin n,
            (F.repr u x * F.repr v y * F.repr w z) * B ⁅F z, F x⁆ (F y) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  rw [expand u v w, expand v w u, expand w u v, he2, he3]
  exact hLsum

/-- **Lemma 1**: for a unitary frame `e` of $(L, J, g)$ where
$J$ is integrable, $g$ is Hermitian-symplectic if and only if there exists a complex skew-symmetric
$n \times n$ matrix $S$ ($S^T = -S$) satisfying:
1. $\sum_r (S_{ri} C^r_{jk} + S_{rj} C^r_{ki} + S_{rk} C^r_{ij}) = 0$,
2. $\sum_r (S_{rk} \overline{D^i_{rj}} - S_{ri} \overline{D^k_{rj}}) = -i\, T^j_{ik}$. -/
theorem isHermitianSymplecticMetric_iff_exists_skewMatrix {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) :
    IsHermitianSymplecticMetric J g ↔
      ∃ S : Matrix (Fin n) (Fin n) ℂ, Sᵀ = -S ∧
        (∀ i j k : Fin n,
          ∑ r : Fin n, (S r i * structC hJ.1 he.isFrame r j k +
            S r j * structC hJ.1 he.isFrame r k i +
            S r k * structC hJ.1 he.isFrame r i j) = 0) ∧
        (∀ i j k : Fin n,
          ∑ r : Fin n, (S r k * star (structD hJ.1 he.isFrame i r j) -
            S r i * star (structD hJ.1 he.isFrame k r j)) =
            -Complex.I * chernTorsion hJ.1 he.isFrame j i k) := by
  rw [isHermitianSymplecticMetric_iff_exists_complexTwoZeroForm hJ hg]
  have hω_eval : ∀ u v : ℂ ⊗[ℝ] L,
      (fundamentalForm J g).baseChange ℂ u v =
        Complex.I * ∑ m : Fin n,
          (coframe hJ.1 he.isFrame m u * conjCoframe hJ.1 he.isFrame m v -
           coframe hJ.1 he.isFrame m v * conjCoframe hJ.1 he.isFrame m u) :=
    he.fundamentalForm_baseChange_eq hJ.1 hg
  have hω11 : ∀ a b : Fin n, (fundamentalForm J g).baseChange ℂ (e a) (e b) = 0 := fun a b ↦
    fundamentalForm_baseChange_oneZero_oneZero hg
      (he.isFrame.mem_oneZero a) (he.isFrame.mem_oneZero b)
  have hω10 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (e a) (TauCeti.tmulConj L (e b)) =
        if a = b then Complex.I else 0 := fun a b ↦ by
    rw [fundamentalForm_baseChange_oneZero_left (he.isFrame.mem_oneZero a),
      he.gComplex_eq a b, mul_ite, mul_one, mul_zero]
  have hω01 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (TauCeti.tmulConj L (e a)) (e b) =
        if b = a then -Complex.I else 0 := fun a b ↦ by
    rw [hω_eval]
    simp only [coframe_apply_conjFrame, conjCoframe_apply_conjFrame, coframe_apply_frame,
      conjCoframe_apply_frame, mul_ite, mul_one, mul_zero, zero_sub,
      Finset.sum_neg_distrib]
    rw [Finset.sum_ite_eq']
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, hcoc⟩
    let S : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ α (e i) (e j)
    have hSskew : Sᵀ = -S := by
      ext i j
      exact (hα.1.neg_eq (e i) (e j)).symm
    have hα_conj_zero : ∀ a b : Fin n, α (TauCeti.tmulConj L (e a)) (e b) = 0 := fun a b ↦
      hα.apply_zeroOne_left (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero a))
    have hα_zero_conj : ∀ a b : Fin n, α (e a) (TauCeti.tmulConj L (e b)) = 0 := fun a b ↦
      hα.2 _ _ (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero b))
    have hα_conj_conj : ∀ a b : Fin n,
        α (TauCeti.tmulConj L (e a)) (TauCeti.tmulConj L (e b)) = 0 := fun a b ↦
      hα.apply_zeroOne_left (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero a))
    have hconj_frame : ∀ a b : Fin n, conjBilinForm α (e a) (e b) = 0 := fun a b ↦ by
      rw [conjBilinForm_apply, hα_conj_conj, star_zero]
    have hconj_mixed1 : ∀ a b : Fin n,
        conjBilinForm α (e a) (TauCeti.tmulConj L (e b)) = 0 := fun a b ↦ by
      rw [conjBilinForm_apply, TauCeti.tmulConj_tmulConj, hα_conj_zero, star_zero]
    have hconj_mixed2 : ∀ a b : Fin n,
        conjBilinForm α (TauCeti.tmulConj L (e a)) (e b) = 0 := fun a b ↦ by
      rw [conjBilinForm_apply, TauCeti.tmulConj_tmulConj, hα_zero_conj, star_zero]
    have hcoc_apply := LinearMap.BilinForm.isLieTwoCocycle_iff.mp hcoc
    have h1' : ∀ i j k : Fin n,
        ∑ r : Fin n, (S r i * structC hJ.1 he.isFrame r j k +
          S r j * structC hJ.1 he.isFrame r k i +
          S r k * structC hJ.1 he.isFrame r i j) = 0 := fun i j k ↦ by
      have hc := hcoc_apply (e i) (e j) (e k)
      have hterm : ∀ a b c : Fin n,
          (α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α) ⁅e a, e b⁆ (e c) =
            ∑ r : Fin n, S r c * structC hJ.1 he.isFrame r a b := fun a b c ↦ by
        rw [lie_frame_frame hJ he.isFrame a b, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hω11,
          hconj_frame, add_zero]
        change structC hJ.1 he.isFrame r a b * S r c = S r c * structC hJ.1 he.isFrame r a b
        ring
      rw [hterm i j k, hterm j k i, hterm k i j] at hc
      simpa only [Finset.sum_add_distrib, add_assoc, add_left_comm, add_comm] using hc
    have h2 : ∀ i j k : Fin n,
        ∑ r : Fin n, (S r k * star (structD hJ.1 he.isFrame i r j) -
          S r i * star (structD hJ.1 he.isFrame k r j)) =
          -Complex.I * chernTorsion hJ.1 he.isFrame j i k := fun i j k ↦ by
      have hc := hcoc_apply (e i) (e k) (TauCeti.tmulConj L (e j))
      have hterm1 : (α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α)
          ⁅e i, e k⁆ (TauCeti.tmulConj L (e j)) =
          Complex.I * structC hJ.1 he.isFrame j i k := by
        rw [lie_frame_frame hJ he.isFrame i k, map_sum, LinearMap.sum_apply]
        simp only [LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hα_zero_conj, hconj_mixed1, add_zero, zero_add, hω10, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hterm2 : (α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α)
          ⁅e k, TauCeti.tmulConj L (e j)⁆ (e i) =
          Complex.I * structD hJ.1 he.isFrame j i k +
            ∑ r : Fin n, star (structD hJ.1 he.isFrame k r j) * S r i := by
        rw [lie_frame_conjFrame hJ.1 he.isFrame k j, map_sum, LinearMap.sum_apply]
        simp only [LinearMap.add_apply, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hα_conj_zero, hconj_frame, hconj_mixed2,
          add_zero, hω11, hω01]
        have hS : ∀ x : Fin n, α (e x) (e i) = S x i := fun _ ↦ rfl
        have hite : (∑ x : Fin n, (star (structD hJ.1 he.isFrame k x j) * S x i -
              structD hJ.1 he.isFrame j x k * (0 + if i = x then -Complex.I else 0))) =
            Complex.I * structD hJ.1 he.isFrame j i k +
              ∑ r : Fin n, star (structD hJ.1 he.isFrame k r j) * S r i := by
          simp only [zero_add, Finset.sum_sub_distrib]
          have hsub : (∑ x : Fin n,
              structD hJ.1 he.isFrame j x k * if i = x then -Complex.I else 0) =
              -(Complex.I * structD hJ.1 he.isFrame j i k) := by
            trans ∑ x : Fin n, (if i = x then structD hJ.1 he.isFrame j x k * -Complex.I else 0)
            · refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
            · rw [Finset.sum_ite_eq]; simp [mul_comm]
          rw [hsub]; ring
        simpa only [hS, mul_zero, sub_zero, zero_sub, zero_add] using hite
      have hterm3 : (α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α)
          ⁅TauCeti.tmulConj L (e j), e i⁆ (e k) =
          -Complex.I * structD hJ.1 he.isFrame j k i -
            ∑ r : Fin n, star (structD hJ.1 he.isFrame i r j) * S r k := by
        rw [lie_conjFrame_frame hJ.1 he.isFrame j i, map_sum, LinearMap.sum_apply]
        simp only [LinearMap.add_apply, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hα_conj_zero, hconj_frame, hconj_mixed2,
          add_zero, hω11, hω01]
        have hS : ∀ x : Fin n, α (e x) (e k) = S x k := fun _ ↦ rfl
        have hite : (∑ x : Fin n, (structD hJ.1 he.isFrame j x i *
              (0 + if k = x then -Complex.I else 0) -
              star (structD hJ.1 he.isFrame i x j) * S x k)) =
            -Complex.I * structD hJ.1 he.isFrame j k i -
              ∑ r : Fin n, star (structD hJ.1 he.isFrame i r j) * S r k := by
          simp only [zero_add, Finset.sum_sub_distrib]
          have hsub : (∑ x : Fin n,
              structD hJ.1 he.isFrame j x i * if k = x then -Complex.I else 0) =
              -(Complex.I * structD hJ.1 he.isFrame j k i) := by
            trans ∑ x : Fin n, (if k = x then structD hJ.1 he.isFrame j x i * -Complex.I else 0)
            · refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
            · rw [Finset.sum_ite_eq]; simp [mul_comm]
          rw [hsub]; ring
        simpa only [hS, mul_zero, sub_zero, zero_sub, zero_add] using hite
      rw [hterm1, hterm2, hterm3] at hc
      rw [chernTorsion]
      have hsum : ∑ r : Fin n, (S r k * star (structD hJ.1 he.isFrame i r j) -
          S r i * star (structD hJ.1 he.isFrame k r j)) =
          (∑ r : Fin n, star (structD hJ.1 he.isFrame i r j) * S r k) -
          (∑ r : Fin n, star (structD hJ.1 he.isFrame k r j) * S r i) := by
        rw [Finset.sum_sub_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [hsum]
      linear_combination -hc
    exact ⟨S, hSskew, h1', h2⟩
  · rintro ⟨S, hSskew, h1, h2⟩
    have hS_ji : ∀ a b : Fin n, S a b = -S b a := fun a b ↦ by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M b a) hSskew
      exact (by simpa [Matrix.transpose_apply, Matrix.neg_apply] using this : S a b = -S b a)
    let α : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L) :=
      ∑ i : Fin n, ∑ j : Fin n, S i j •
        (coframe hJ.1 he.isFrame i).smulRight (coframe hJ.1 he.isFrame j)
    have hα_apply : ∀ u v : ℂ ⊗[ℝ] L,
        α u v = ∑ i : Fin n, ∑ j : Fin n, S i j *
          (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j v) := fun u v ↦ by
      simp only [α, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        smul_eq_mul]
    have hα_alt : α.IsAlt := fun u ↦ by
      have hneg : -(∑ i : Fin n, ∑ j : Fin n,
          S i j * (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j u)) =
          ∑ i : Fin n, ∑ j : Fin n,
            S i j * (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j u) := by
        calc
          -(∑ i : Fin n, ∑ j : Fin n,
              S i j * (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j u))
            = ∑ i : Fin n, ∑ j : Fin n,
                S j i * (coframe hJ.1 he.isFrame j u * coframe hJ.1 he.isFrame i u) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hS_ji i j]; ring
          _ = ∑ i : Fin n, ∑ j : Fin n,
                S i j * (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j u) :=
              Finset.sum_comm
      have h0 : (2 : ℂ) * α u u = 0 := by
        rw [hα_apply]
        have h2eq : (2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n,
            S i j * (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j u)) = 0 := by
          linear_combination -hneg
        have heq : (∑ i : Fin n, ∑ j : Fin n,
            S i j * (coframe hJ.1 he.isFrame i u * coframe hJ.1 he.isFrame j u)) = 0 :=
          (mul_eq_zero.mp h2eq).resolve_left (by norm_num)
        rw [heq, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    have hα_01 : ∀ u v : ℂ ⊗[ℝ] L,
        v ∈ Module.End.eigenspace (J.baseChange ℂ) (-Complex.I) → α u v = 0 := by
      intro u v hv
      rw [hα_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hv01 : TauCeti.tmulConj L v ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I :=
        mem_eigenspace_neg_I_iff_tmulConj_mem.mp hv
      have hconj : coframe hJ.1 he.isFrame j v = 0 := by
        rw [← TauCeti.tmulConj_tmulConj L v,
          ← sum_coframe_of_mem_oneZero hJ.1 he.isFrame hv01, map_sum, map_sum]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp only [map_smulₛₗ, smul_eq_mul, coframe_apply_conjFrame, mul_zero]
      rw [hconj, mul_zero, mul_zero]
    have hα_frame : ∀ a b : Fin n, α (e a) (e b) = S a b := fun a b ↦ by
      rw [hα_apply]
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
        · simp only [coframe_apply_frame, ↓reduceIte, mul_one]
        · intro y _ hy
          simp only [coframe_apply_frame, hy, ↓reduceIte, mul_zero]
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp only [coframe_apply_frame, hx, ↓reduceIte, zero_mul, mul_zero]
    have hα_conj_zero : ∀ a b : Fin n, α (TauCeti.tmulConj L (e a)) (e b) = 0 := fun a b ↦ by
      rw [← hα_alt.neg_eq (e b) (TauCeti.tmulConj L (e a)), hα_01 _ _
        (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
          (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero a)),
        neg_zero]
    have hα_zero_conj : ∀ a b : Fin n, α (e a) (TauCeti.tmulConj L (e b)) = 0 := fun a b ↦
      hα_01 _ _ (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero b))
    have hα_conj_conj : ∀ a b : Fin n,
        α (TauCeti.tmulConj L (e a)) (TauCeti.tmulConj L (e b)) = 0 := fun a b ↦
      hα_01 _ _ (mem_eigenspace_neg_I_iff_tmulConj_mem.mpr
        (by rw [TauCeti.tmulConj_tmulConj]; exact he.isFrame.mem_oneZero b))
    have hconj_frame : ∀ a b : Fin n, conjBilinForm α (e a) (e b) = 0 := fun a b ↦ by
      rw [conjBilinForm_apply, hα_conj_conj, star_zero]
    have hconj_mixed1 : ∀ a b : Fin n,
        conjBilinForm α (e a) (TauCeti.tmulConj L (e b)) = 0 := fun a b ↦ by
      rw [conjBilinForm_apply, TauCeti.tmulConj_tmulConj, hα_conj_zero, star_zero]
    have hconj_mixed2 : ∀ a b : Fin n,
        conjBilinForm α (TauCeti.tmulConj L (e a)) (e b) = 0 := fun a b ↦ by
      rw [conjBilinForm_apply, TauCeti.tmulConj_tmulConj, hα_zero_conj, star_zero]
    let ΩC := α + (fundamentalForm J g).baseChange ℂ + conjBilinForm α
    have hΩC_111 : ∀ i j k : Fin n,
        ΩC ⁅e i, e j⁆ (e k) + ΩC ⁅e j, e k⁆ (e i) + ΩC ⁅e k, e i⁆ (e j) = 0 := fun i j k ↦ by
      have hterm : ∀ a b c : Fin n,
          ΩC ⁅e a, e b⁆ (e c) = ∑ r : Fin n, S r c * structC hJ.1 he.isFrame r a b :=
        fun a b c ↦ by
          rw [lie_frame_frame hJ he.isFrame a b, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [ΩC, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hω11, hconj_frame, add_zero, hα_frame]
          ring
      rw [hterm i j k, hterm j k i, hterm k i j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simpa only [add_assoc, add_left_comm, add_comm] using h1 i j k
    have hΩC_110 : ∀ i k j : Fin n,
        ΩC ⁅e i, e k⁆ (TauCeti.tmulConj L (e j)) +
          ΩC ⁅e k, TauCeti.tmulConj L (e j)⁆ (e i) +
          ΩC ⁅TauCeti.tmulConj L (e j), e i⁆ (e k) = 0 := fun i k j ↦ by
      have hterm1 : ΩC ⁅e i, e k⁆ (TauCeti.tmulConj L (e j)) =
          Complex.I * structC hJ.1 he.isFrame j i k := by
        rw [lie_frame_frame hJ he.isFrame i k, map_sum, LinearMap.sum_apply]
        simp only [ΩC, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hα_zero_conj, hconj_mixed1, add_zero, zero_add, hω10]
        trans ∑ x : Fin n, (if x = j then structC hJ.1 he.isFrame x i k * Complex.I else 0)
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases h : x = j
          · subst h; simp only [↓reduceIte]
          · simp only [h, ↓reduceIte, mul_zero]
        · rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]; ring
      have hterm2 : ΩC ⁅e k, TauCeti.tmulConj L (e j)⁆ (e i) =
          Complex.I * structD hJ.1 he.isFrame j i k +
            ∑ r : Fin n, S r i * star (structD hJ.1 he.isFrame k r j) := by
        rw [lie_frame_conjFrame hJ.1 he.isFrame k j, map_sum, LinearMap.sum_apply]
        simp only [ΩC, LinearMap.add_apply, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hα_conj_zero, hconj_frame, hconj_mixed2,
          add_zero, hω11, hω01, hα_frame]
        have hite : (∑ x : Fin n, (star (structD hJ.1 he.isFrame k x j) * S x i -
              structD hJ.1 he.isFrame j x k * (0 + if i = x then -Complex.I else 0))) =
            Complex.I * structD hJ.1 he.isFrame j i k +
              ∑ r : Fin n, S r i * star (structD hJ.1 he.isFrame k r j) := by
          simp only [zero_add, Finset.sum_sub_distrib]
          have hsub : (∑ x : Fin n,
              structD hJ.1 he.isFrame j x k * if i = x then -Complex.I else 0) =
              -(Complex.I * structD hJ.1 he.isFrame j i k) := by
            trans ∑ x : Fin n, (if x = i then structD hJ.1 he.isFrame j x k * -Complex.I else 0)
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases h : x = i
              · subst h; simp only [↓reduceIte]
              · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
            · rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]; ring
          have hcomm : ∑ r : Fin n, star (structD hJ.1 he.isFrame k r j) * S r i =
              ∑ r : Fin n, S r i * star (structD hJ.1 he.isFrame k r j) :=
            Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          rw [hsub, hcomm]; ring
        simpa only [mul_zero, sub_zero, zero_sub, zero_add] using hite
      have hterm3 : ΩC ⁅TauCeti.tmulConj L (e j), e i⁆ (e k) =
          -Complex.I * structD hJ.1 he.isFrame j k i -
            ∑ r : Fin n, S r k * star (structD hJ.1 he.isFrame i r j) := by
        rw [lie_conjFrame_frame hJ.1 he.isFrame j i, map_sum, LinearMap.sum_apply]
        simp only [ΩC, LinearMap.add_apply, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hα_conj_zero, hconj_frame, hconj_mixed2,
          add_zero, hω11, hω01, hα_frame]
        have hite : (∑ x : Fin n, (structD hJ.1 he.isFrame j x i *
              (0 + if k = x then -Complex.I else 0) -
              star (structD hJ.1 he.isFrame i x j) * S x k)) =
            -Complex.I * structD hJ.1 he.isFrame j k i -
              ∑ r : Fin n, S r k * star (structD hJ.1 he.isFrame i r j) := by
          simp only [zero_add, Finset.sum_sub_distrib]
          have hsub : (∑ x : Fin n,
              structD hJ.1 he.isFrame j x i * if k = x then -Complex.I else 0) =
              -(Complex.I * structD hJ.1 he.isFrame j k i) := by
            trans ∑ x : Fin n, (if x = k then structD hJ.1 he.isFrame j x i * -Complex.I else 0)
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases h : x = k
              · subst h; simp only [↓reduceIte]
              · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
            · rw [Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]; ring
          have hcomm : ∑ r : Fin n, star (structD hJ.1 he.isFrame i r j) * S r k =
              ∑ r : Fin n, S r k * star (structD hJ.1 he.isFrame i r j) :=
            Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          rw [hsub, hcomm]; ring
        simpa only [mul_zero, sub_zero, zero_sub, zero_add] using hite
      rw [hterm1, hterm2, hterm3]
      have h2' := h2 i j k
      rw [chernTorsion] at h2'
      have hsum : (∑ r : Fin n, S r k * star (structD hJ.1 he.isFrame i r j)) -
          (∑ r : Fin n, S r i * star (structD hJ.1 he.isFrame k r j)) =
          -Complex.I * (-structC hJ.1 he.isFrame j i k - structD hJ.1 he.isFrame j i k +
            structD hJ.1 he.isFrame j k i) := by
        rw [← Finset.sum_sub_distrib]
        exact h2'
      linear_combination -hsum
    have hΩC_conj : ∀ u v : ℂ ⊗[ℝ] L,
        ΩC (TauCeti.tmulConj L u) (TauCeti.tmulConj L v) = star (ΩC u v) := fun u v ↦ by
      simp only [ΩC, LinearMap.add_apply, conjBilinForm_apply, TauCeti.tmulConj_tmulConj,
        LinearMap.BilinForm.baseChange_tmulConj_tmulConj]
      have hst : star (α u v + ((fundamentalForm J g).baseChange ℂ) u v +
          star (α (TauCeti.tmulConj L u) (TauCeti.tmulConj L v))) =
          star (α u v) + star (((fundamentalForm J g).baseChange ℂ) u v) +
            star (star (α (TauCeti.tmulConj L u) (TauCeti.tmulConj L v))) := by
        simp only [star_add]
      rw [hst, star_star, Complex.star_def]
      ring
    exact ⟨α, ⟨hα_alt, hα_01⟩,
      isLieTwoCocycle_of_frame_checks hJ.1 he.isFrame ΩC hΩC_conj hΩC_111 hΩC_110⟩

/-- **Kähler criterion via Chern torsion**: for an integrable complex structure $J$ and a
Hermitian metric $g$ with unitary frame `e`, $g$ is Kähler if and only if the Chern torsion
vanishes identically ($T^j_{ik} = 0$ for all $i, j, k$). -/
theorem isKahlerMetric_iff_chernTorsion_eq_zero {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e) :
    IsKahlerMetric J g ↔ ∀ j i k : Fin n, chernTorsion hJ.1 he.isFrame j i k = 0 := by
  have hω_eval : ∀ u v : ℂ ⊗[ℝ] L,
      (fundamentalForm J g).baseChange ℂ u v =
        Complex.I * ∑ m : Fin n,
          (coframe hJ.1 he.isFrame m u * conjCoframe hJ.1 he.isFrame m v -
           coframe hJ.1 he.isFrame m v * conjCoframe hJ.1 he.isFrame m u) :=
    he.fundamentalForm_baseChange_eq hJ.1 hg
  have hω11 : ∀ a b : Fin n, (fundamentalForm J g).baseChange ℂ (e a) (e b) = 0 := fun a b ↦
    fundamentalForm_baseChange_oneZero_oneZero hg
      (he.isFrame.mem_oneZero a) (he.isFrame.mem_oneZero b)
  have hω10 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (e a) (TauCeti.tmulConj L (e b)) =
        if a = b then Complex.I else 0 := fun a b ↦ by
    rw [fundamentalForm_baseChange_oneZero_left (he.isFrame.mem_oneZero a),
      he.gComplex_eq a b, mul_ite, mul_one, mul_zero]
  have hω01 : ∀ a b : Fin n,
      (fundamentalForm J g).baseChange ℂ (TauCeti.tmulConj L (e a)) (e b) =
        if b = a then -Complex.I else 0 := fun a b ↦ by
    rw [hω_eval]
    simp only [coframe_apply_conjFrame, conjCoframe_apply_conjFrame, coframe_apply_frame,
      conjCoframe_apply_frame, mul_ite, mul_one, mul_zero, zero_sub,
      Finset.sum_neg_distrib]
    rw [Finset.sum_ite_eq']
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have h110_eq : ∀ i k j : Fin n,
      (fundamentalForm J g).baseChange ℂ ⁅e i, e k⁆ (TauCeti.tmulConj L (e j)) +
        (fundamentalForm J g).baseChange ℂ ⁅e k, TauCeti.tmulConj L (e j)⁆ (e i) +
        (fundamentalForm J g).baseChange ℂ ⁅TauCeti.tmulConj L (e j), e i⁆ (e k) =
        -Complex.I * chernTorsion hJ.1 he.isFrame j i k := fun i k j ↦ by
    have hterm1 : (fundamentalForm J g).baseChange ℂ ⁅e i, e k⁆ (TauCeti.tmulConj L (e j)) =
        Complex.I * structC hJ.1 he.isFrame j i k := by
      rw [lie_frame_frame hJ he.isFrame i k, map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hω10]
      trans ∑ x : Fin n, (if x = j then structC hJ.1 he.isFrame x i k * Complex.I else 0)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : x = j
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte, mul_zero]
      · rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
    have hterm2 : (fundamentalForm J g).baseChange ℂ ⁅e k, TauCeti.tmulConj L (e j)⁆ (e i) =
        Complex.I * structD hJ.1 he.isFrame j i k := by
      rw [lie_frame_conjFrame hJ.1 he.isFrame k j, map_sum, LinearMap.sum_apply]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hω11, hω01, mul_zero, zero_sub]
      have hterm2' :
          (∑ x : Fin n, -(structD hJ.1 he.isFrame j x k * if i = x then -Complex.I else 0)) =
            -∑ x : Fin n, (if x = i then structD hJ.1 he.isFrame j x k * -Complex.I else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : x = i
        · subst h; simp only [↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte, mul_zero, neg_zero]
      rw [hterm2', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    have hterm3 : (fundamentalForm J g).baseChange ℂ ⁅TauCeti.tmulConj L (e j), e i⁆ (e k) =
        -Complex.I * structD hJ.1 he.isFrame j k i := by
      rw [lie_conjFrame_frame hJ.1 he.isFrame j i, map_sum, LinearMap.sum_apply]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hω11, hω01, mul_zero, sub_zero]
      trans ∑ x : Fin n, (if x = k then structD hJ.1 he.isFrame j x i * -Complex.I else 0)
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : x = k
        · subst h; simp only [↓reduceIte]
        · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
      · rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
    rw [hterm1, hterm2, hterm3, chernTorsion]
    ring
  refine ⟨fun hK j i k ↦ ?_, fun hT ↦ ⟨hJ, hg, ?_⟩⟩
  · have hcoc := (LinearMap.BilinForm.isLieTwoCocycle_iff.mp
      (isLieTwoCocycle_baseChange hK.2.2)) (e i) (e k) (TauCeti.tmulConj L (e j))
    rw [h110_eq i k j, mul_eq_zero] at hcoc
    exact hcoc.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · have hC_coc : ((fundamentalForm J g).baseChange ℂ).IsLieTwoCocycle := by
      refine isLieTwoCocycle_of_frame_checks hJ.1 he.isFrame ((fundamentalForm J g).baseChange ℂ)
        (fun u v ↦ LinearMap.BilinForm.baseChange_tmulConj_tmulConj _ u v)
        (fun i j k ↦ by
          have hterm : ∀ a b c : Fin n,
              (fundamentalForm J g).baseChange ℂ ⁅e a, e b⁆ (e c) = 0 := fun a b c ↦ by
            rw [lie_frame_frame hJ he.isFrame a b, map_sum, LinearMap.sum_apply]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hω11, mul_zero,
              Finset.sum_const_zero]
          rw [hterm, hterm, hterm, add_zero, add_zero])
        (fun i k j ↦ by rw [h110_eq, hT j i k, mul_zero])
    rw [LinearMap.BilinForm.isLieTwoCocycle_iff] at hC_coc ⊢
    intro x y z
    have hc := hC_coc ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] z)
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
      LinearMap.BilinForm.baseChange_tmul, Complex.real_smul] at hc
    have hc' : (((fundamentalForm J g ⁅x, y⁆ z + fundamentalForm J g ⁅y, z⁆ x +
        fundamentalForm J g ⁅z, x⁆ y : ℝ) : ℂ)) = ((0 : ℝ) : ℂ) := by
      push_cast; linear_combination hc
    exact Complex.ofReal_injective hc'

/-- Every frame `e : Fin n → ℂ ⊗[ℝ] L` of $(L, J)$ uniquely determines a Hermitian metric
`metricOfFrame hJ2 he` for which `e` is a unitary frame, defined on real vectors by
$g(x, y) = \sum_{m=1}^n (\varphi_m(1 \otimes x) \bar{\varphi}_m(1 \otimes y) +
\bar{\varphi}_m(1 \otimes x) \varphi_m(1 \otimes y))$. -/
def metricOfFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) : LinearMap.BilinForm ℝ L :=
  let φ := coframe hJ2 he
  let B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L) :=
    ∑ m : Fin n, ((φ m).smulRight (conjCoframe hJ2 he m) +
      (conjCoframe hJ2 he m).smulRight (φ m))
  realRestrictBilinForm B

theorem gComplex_metricOfFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) (u v : ℂ ⊗[ℝ] L) :
    gComplex (metricOfFrame hJ2 he) u v =
      ∑ m : Fin n, (coframe hJ2 he m u * conjCoframe hJ2 he m v +
        conjCoframe hJ2 he m u * coframe hJ2 he m v) := by
  let B : LinearMap.BilinForm ℂ (ℂ ⊗[ℝ] L) :=
    ∑ m : Fin n, ((coframe hJ2 he m).smulRight (conjCoframe hJ2 he m) +
      (conjCoframe hJ2 he m).smulRight (coframe hJ2 he m))
  have hBconj : ∀ x y : L,
      (starRingEnd ℂ) (B ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)) =
        B ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) := fun x y ↦ by
    simp only [B, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, map_sum, map_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconj1 : conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) =
        (starRingEnd ℂ) (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x)) := by
      rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one]; rfl
    have hconj2 : conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y) =
        (starRingEnd ℂ) (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y)) := by
      rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one]; rfl
    rw [hconj1, hconj2, map_mul, map_mul, starRingEnd_self_apply, starRingEnd_self_apply]
    ring
  have hB_real : ∀ x y : L,
      B ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) = (metricOfFrame hJ2 he x y : ℂ) := fun x y ↦ by
    have him : (B ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)).im = 0 :=
      Complex.conj_eq_iff_im.mp (hBconj x y)
    apply Complex.ext
    · rw [Complex.ofReal_re]; rfl
    · rw [Complex.ofReal_im]; exact him
  have hEq : gComplex (metricOfFrame hJ2 he) = B := by
    refine complexBilinForm_ext_of_real fun x y ↦ ?_
    rw [gComplex_tmul, one_mul, one_mul, hB_real x y]
  rw [hEq]
  simp only [B, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smulRight_apply]
  rfl

/-- `metricOfFrame hJ2 he` is a Hermitian metric on $(L, J)$ for which `e` is a unitary frame. -/
theorem isHermitianMetric_metricOfFrame {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e) :
    IsHermitianMetric J (metricOfFrame hJ2 he) ∧ IsUnitaryFrame J (metricOfFrame hJ2 he) e := by
  have h10_J : ∀ m : Fin n, ∀ x : L,
      coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] J x) = Complex.I * coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    intro m x
    rw [one_tmul_J_eq_half_I_iotaOneZero_sub_iotaZeroOne hJ2 x,
      one_tmul_eq_half_iotaOneZero_add_iotaZeroOne J x]
    have h01 : coframe hJ2 he m (iotaZeroOne J x) = 0 := by
      have hm := iotaZeroOne_mem_eigenspace hJ2 x
      have hm' := mem_eigenspace_neg_I_iff_tmulConj_mem.mp hm
      rw [← TauCeti.tmulConj_tmulConj L (iotaZeroOne J x),
        ← sum_coframe_of_mem_oneZero hJ2 he hm', map_sum, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [map_smulₛₗ, smul_eq_mul, coframe_apply_conjFrame, mul_zero]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, h01, mul_zero, sub_zero, add_zero]
    ring
  have h01_J : ∀ m : Fin n, ∀ x : L,
      conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] J x) =
        -Complex.I * conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) := fun m x ↦ by
    have hL : conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] J x) =
        (starRingEnd ℂ) (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] J x)) := by
      rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one]; rfl
    have hR : conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) =
        (starRingEnd ℂ) (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x)) := by
      rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one]; rfl
    rw [hL, hR, h10_J, map_mul, Complex.conj_I]
  have hsymm : (metricOfFrame hJ2 he).IsSymm := ⟨fun x y ↦ by
    have hC : (metricOfFrame hJ2 he x y : ℂ) = (metricOfFrame hJ2 he y x : ℂ) := by
      have h1 := gComplex_metricOfFrame hJ2 he ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
      have h2 := gComplex_metricOfFrame hJ2 he ((1 : ℂ) ⊗ₜ[ℝ] y) ((1 : ℂ) ⊗ₜ[ℝ] x)
      simp only [gComplex_tmul, one_mul] at h1 h2
      rw [h1, h2]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    exact_mod_cast hC⟩
  have hpos : ∀ x : L, x ≠ 0 → 0 < metricOfFrame hJ2 he x x := fun x hx ↦ by
    have hxC : (1 : ℂ) ⊗ₜ[ℝ] x ≠ 0 := fun h0 ↦ by
      have hr := congrArg (TauCeti.realPart L) h0
      simp only [TauCeti.realPart_tmul, Complex.one_re, one_smul, map_zero] at hr
      exact hx hr
    have h1 := gComplex_metricOfFrame hJ2 he ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] x)
    simp only [gComplex_tmul, one_mul] at h1
    have hnorm : (metricOfFrame hJ2 he x x : ℂ) =
        ∑ m : Fin n,
          (2 : ℂ) * ((Complex.normSq (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x)) : ℝ) : ℂ) := by
      rw [h1]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one, Complex.star_def,
        Complex.mul_conj', Complex.conj_mul']
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      ring
    have hre : metricOfFrame hJ2 he x x =
        ∑ m : Fin n, 2 * Complex.normSq (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x)) := by
      exact_mod_cast hnorm
    rw [hre]
    have hne : ∃ m : Fin n, coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsum : (1 : ℂ) ⊗ₜ[ℝ] x = 0 := by
        rw [← sum_coframe_add_conjCoframe hJ2 he ((1 : ℂ) ⊗ₜ[ℝ] x)]
        have hbar : ∀ m : Fin n, conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) = 0 := fun m ↦ by
          rw [conjCoframe_apply, TauCeti.tmulConj_tmul, map_one, hnone m, star_zero]
        simp only [hnone, hbar, zero_smul, Finset.sum_const_zero, add_zero]
      exact hxC hsum
    obtain ⟨m₀, hm₀⟩ := hne
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
      ⟨m₀, Finset.mem_univ m₀, mul_pos (by norm_num) (Complex.normSq_pos.mpr hm₀)⟩
  have hJorth : ∀ x y : L, metricOfFrame hJ2 he (J x) (J y) = metricOfFrame hJ2 he x y :=
    fun x y ↦ by
      have h1 := gComplex_metricOfFrame hJ2 he ((1 : ℂ) ⊗ₜ[ℝ] J x) ((1 : ℂ) ⊗ₜ[ℝ] J y)
      have h2 := gComplex_metricOfFrame hJ2 he ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)
      simp only [gComplex_tmul, one_mul, h10_J, h01_J] at h1 h2
      have hC : (metricOfFrame hJ2 he (J x) (J y) : ℂ) = (metricOfFrame hJ2 he x y : ℂ) := by
        rw [h1, h2]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        calc (Complex.I * coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x)) *
              (-Complex.I * conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y)) +
              (-Complex.I * conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x)) *
              (Complex.I * coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y))
            = -(Complex.I * Complex.I) * (coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) *
                conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y) +
                conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) *
                coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y)) := by ring
          _ = coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) *
                conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y) +
                conjCoframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] x) *
                coframe hJ2 he m ((1 : ℂ) ⊗ₜ[ℝ] y) := by
              rw [Complex.I_mul_I, neg_neg, one_mul]
      exact_mod_cast hC
  have horth : ∀ i j : Fin n,
      gComplex (metricOfFrame hJ2 he) (e i) (TauCeti.tmulConj L (e j)) =
        if i = j then 1 else 0 := fun i j ↦ by
    rw [gComplex_metricOfFrame]
    simp only [coframe_apply_frame, coframe_apply_conjFrame, conjCoframe_apply_frame,
      conjCoframe_apply_conjFrame, mul_zero, add_zero, mul_ite, mul_one]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  exact ⟨⟨hsymm, hpos, hJorth⟩, ⟨he, horth⟩⟩

/-- Unitary change of frame `transformFrame U e i = ∑ j, U i j • e j` on
$\mathbb{C} \otimes_{\mathbb{R}} L$. -/
def transformFrame {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℂ ⊗[ℝ] L) :
    Fin n → ℂ ⊗[ℝ] L :=
  fun i ↦ ∑ j : Fin n, U i j • e j

@[simp, grind =]
theorem transformFrame_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (e : Fin n → ℂ ⊗[ℝ] L)
    (i : Fin n) :
    transformFrame U e i = ∑ j : Fin n, U i j • e j := rfl

/-- If $U$ is unitary ($U U^* = 1$ and $U^* U = 1$) and `e` is a unitary frame of $(L, J, g)$,
then `transformFrame U e` is also a unitary frame of $(L, J, g)$. -/
theorem isUnitaryFrame_transformFrame {n : ℕ} {J : Module.End ℝ L}
    {g : LinearMap.BilinForm ℝ L} {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    IsUnitaryFrame J g (transformFrame U e) := by
  have hmem : ∀ i : Fin n,
      transformFrame U e i ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := fun i ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (he.isFrame.mem_oneZero j)
  have horth : ∀ i j : Fin n,
      gComplex g (transformFrame U e i) (TauCeti.tmulConj L (transformFrame U e j)) =
        if i = j then 1 else 0 := fun i j ↦ by
    simp only [transformFrame_apply, map_sum, map_smulₛₗ, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, he.gComplex_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hij : ∑ a : Fin n, U i a * (starRingEnd ℂ) (U j a) = (U * Uᴴ) i j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hij' : ∑ x : Fin n, (starRingEnd ℂ) (U j x) * U i x =
        ∑ a : Fin n, U i a * (starRingEnd ℂ) (U j a) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [RingHom.id_apply]
    rw [hij', hij, hU, Matrix.one_apply]
  have hli : LinearIndependent ℂ (transformFrame U e) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval := congrArg (fun z ↦ gComplex g z (TauCeti.tmulConj L (transformFrame U e i))) hc
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      map_zero, LinearMap.zero_apply] at hval
    exact hval
  have hspan : Module.End.eigenspace (J.baseChange ℂ) Complex.I ≤
      Submodule.span ℂ (Set.range (transformFrame U e)) := by
    intro v hv
    have hv_e : v ∈ Submodule.span ℂ (Set.range e) := he.isFrame.2.2 hv
    have he_in : ∀ k : Fin n, e k ∈ Submodule.span ℂ (Set.range (transformFrame U e)) := by
      intro k
      have hk : e k = ∑ i : Fin n, (Uᴴ) k i • transformFrame U e i := by
        simp only [transformFrame_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hcol : ∀ j : Fin n, ∑ i : Fin n, Uᴴ k i * U i j = (Uᴴ * U) k j := fun _ ↦ rfl
        have hsum : (∑ x : Fin n, ∑ x_1 : Fin n, (Uᴴ k x_1 * U x_1 x) • e x) =
            ∑ x : Fin n, (Uᴴ * U) k x • e x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_smul, hcol x]
        rw [hsum, hU']
        simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hk]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact he_in k) hv_e
  exact ⟨⟨hmem, hli, hspan⟩, horth⟩

/-- Under a unitary frame change `e' = transformFrame U e`, the coframe satisfies
$\varphi'_i(u) = \sum_b \overline{U_{i b}} \varphi_b(u)$. -/
theorem coframe_transformFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (i : Fin n) (u : ℂ ⊗[ℝ] L) :
    coframe hJ2 (isUnitaryFrame_transformFrame he hU hU').isFrame i u =
      ∑ b : Fin n, star (U i b) * coframe hJ2 he.isFrame b u := by
  let he' := isUnitaryFrame_transformFrame he hU hU'
  rw [he'.coframe_eq_gComplex hJ2 hg i u]
  simp only [transformFrame_apply, map_sum, map_smulₛₗ, Complex.star_def, smul_eq_mul,
    he.coframe_eq_gComplex hJ2 hg]
  rfl

/-- Under a unitary frame change `e' = transformFrame U e`, the conjugate coframe satisfies
$\bar{\varphi}'_i(u) = \sum_b U_{i b} \bar{\varphi}_b(u)$. -/
theorem conjCoframe_transformFrame {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (i : Fin n) (u : ℂ ⊗[ℝ] L) :
    conjCoframe hJ2 (isUnitaryFrame_transformFrame he hU hU').isFrame i u =
      ∑ b : Fin n, U i b * conjCoframe hJ2 he.isFrame b u := by
  rw [conjCoframe_apply, coframe_transformFrame hJ2 hg he hU hU', Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul]
  change (starRingEnd ℂ) (starRingEnd ℂ (U i b)) *
      star (coframe hJ2 he.isFrame b (TauCeti.tmulConj L u)) =
    U i b * conjCoframe hJ2 he.isFrame b u
  rw [starRingEnd_self_apply, ← conjCoframe_apply hJ2 he.isFrame b u]

/-- Under a unitary frame change `e' = transformFrame U e`, the `structD` matrices transform via
$D'^j_{ik} = \sum_{a, b, c} \overline{U_{j a}} U_{i b} U_{k c} D^a_{bc}$. -/
theorem structD_transformFrame_unitary {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (j i k : Fin n) :
    structD hJ2 (isUnitaryFrame_transformFrame he hU hU').isFrame j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U j a) * U i b * U k c * structD hJ2 he.isFrame a b c := by
  rw [structD_def, conjCoframe_transformFrame hJ2 hg he hU hU']
  simp only [transformFrame_apply, map_sum, map_smulₛₗ, Complex.star_def, sum_lie,
    lie_sum, smul_lie, lie_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
  calc
    (∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n,
        U i b * (U k c * ((starRingEnd ℂ) (U j a) *
          conjCoframe hJ2 he.isFrame b ⁅TauCeti.tmulConj L (e a), e c⁆)))
      = ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n,
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a b c := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [structD_def, ← Complex.star_def]; ring
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a b c :=
        Finset.sum_comm

/-- Under a unitary frame change `e' = transformFrame U e`, the `structC` constants transform via
$C'^j_{ik} = \sum_{a, b, c} \overline{U_{j a}} U_{i b} U_{k c} C^a_{bc}$. -/
theorem structC_transformFrame_unitary {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (j i k : Fin n) :
    structC hJ2 (isUnitaryFrame_transformFrame he hU hU').isFrame j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U j a) * U i b * U k c * structC hJ2 he.isFrame a b c := by
  rw [structC_def, coframe_transformFrame hJ2 hg he hU hU']
  simp only [transformFrame_apply, sum_lie, lie_sum, smul_lie, lie_smul,
    map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [structC_def]
  ring

/-- Under a unitary frame change `e' = transformFrame U e`, the Chern torsion transforms via
$T'^j_{ik} = \sum_{a, b, c} \overline{U_{j a}} U_{i b} U_{k c} T^a_{bc}$. -/
theorem chernTorsion_transformFrame_unitary {n : ℕ} {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (j i k : Fin n) :
    chernTorsion hJ2 (isUnitaryFrame_transformFrame he hU hU').isFrame j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U j a) * U i b * U k c * chernTorsion hJ2 he.isFrame a b c := by
  simp only [chernTorsion, structC_transformFrame_unitary hJ2 hg he hU hU',
    structD_transformFrame_unitary hJ2 hg he hU hU']
  have hDswap :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          star (U j a) * U k b * U i c * structD hJ2 he.isFrame a b c) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a c b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hDswap]
  have hsub :
      (-(∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          star (U j a) * U i b * U k c * structC hJ2 he.isFrame a b c) -
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a b c +
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a c b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (-star (U j a) * U i b * U k c * structC hJ2 he.isFrame a b c -
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a b c +
          star (U j a) * U i b * U k c * structD hJ2 he.isFrame a c b) := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsub]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- Universal ("for any given unitary frame") formulation of **Lemma 1**. -/
theorem isHermitianSymplecticMetric_iff_forall_unitaryFrame {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    (hne : ∃ e₀ : Fin n → ℂ ⊗[ℝ] L, IsUnitaryFrame J g e₀) :
    IsHermitianSymplecticMetric J g ↔
      ∀ {e : Fin n → ℂ ⊗[ℝ] L} (he : IsUnitaryFrame J g e),
        ∃ S : Matrix (Fin n) (Fin n) ℂ, Sᵀ = -S ∧
          (∀ i j k : Fin n,
            ∑ r : Fin n, (S r i * structC hJ.1 he.isFrame r j k +
              S r j * structC hJ.1 he.isFrame r k i +
              S r k * structC hJ.1 he.isFrame r i j) = 0) ∧
          (∀ i j k : Fin n,
            ∑ r : Fin n, (S r k * star (structD hJ.1 he.isFrame i r j) -
              S r i * star (structD hJ.1 he.isFrame k r j)) =
              -Complex.I * chernTorsion hJ.1 he.isFrame j i k) :=
  ⟨fun hHS _ he ↦ (isHermitianSymplecticMetric_iff_exists_skewMatrix hJ hg he).mp hHS,
   fun h ↦ let ⟨_, he₀⟩ := hne
     (isHermitianSymplecticMetric_iff_exists_skewMatrix hJ hg he₀).mpr (h he₀)⟩

end MatrixAndLemma1

end
end Papers.arxiv_2410_04791
