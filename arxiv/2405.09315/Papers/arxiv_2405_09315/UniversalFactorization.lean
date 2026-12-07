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

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Universal Factorization of Operator-Valued Positive Definite Kernels

Formalizes Section 2 (Theorem 2.1) of Palle E. T. Jorgensen and James Tian,
*Operator-Valued Kernels, Machine Learning, and Dynamical Systems* (`arXiv:2405.09315`):

1. **Operator-valued positive definite kernels (`IsOpPosDefKernel`)**: an operator-valued kernel
   $K : S \times S \to \mathcal{L}(H)$ on a complex Hilbert space $H$ satisfying Hermitian
   symmetry $K(s, t)^* = K(t, s)$ and finite quadratic-form positivity
   $\sum_{i,j=1}^n \langle a_i, K(s_i, s_j) a_j \rangle_H \ge 0$.
2. **Associated scalar kernel (`scalarKernel`)**: $\tilde{K}((s, a), (t, b)) :=
   \langle a, K(s, t) b \rangle_H$ on $(S \times H) \times (S \times H)$, proved positive
   semidefinite (`IsOpPosDefKernel.posSemidef_scalarKernel`).
3. **Canonical RKHS factorization (`KernelFactorSpace`, `factorOp`)**: realization on the canonical
   reproducing kernel Hilbert space $H_{\tilde{K}}$ (`RKHS.OfKernel`) with bounded linear operators
   $V(s) : H \toL[\mathbb{C}] H_{\tilde{K}}$ given by $V(s) a = \tilde{K}_{(s, a)}$, satisfying
   $V(s)^* V(t) = K(s, t)$ and
   $H_{\tilde{K}} = \overline{\mathrm{span}}\{V(s) a : s \in S, a \in H\}$.
4. **Unitary uniqueness (`universalFactorEquiv`)**: any other minimal Hilbert-space factorization
   $(L, \{V'(s)\}_{s \in S})$ with $K(s, t) = V'(s)^* V'(t)$ and
   $L = \overline{\mathrm{span}}\{V'(s) a : s \in S, a \in H\}$ is canonically unitarily
   isomorphic to $(H_{\tilde{K}}, \{V(s)\}_{s \in S})$.

## Main declarations

- `Papers.arxiv_2405_09315.IsOpPosDefKernel`: positive definiteness of an
  $\mathcal{L}(H)$-valued kernel.
- `Papers.arxiv_2405_09315.scalarKernel`: induced scalar-valued kernel on $S \times H$.
- `Papers.arxiv_2405_09315.KernelFactorSpace`: canonical RKHS $H_{\tilde{K}}$.
- `Papers.arxiv_2405_09315.factorOp`: canonical factorization operators
  $V(s) : H \toL[\mathbb{C}] H_{\tilde{K}}$.
- `Papers.arxiv_2405_09315.adjoint_factorOp_comp_factorOp`: identity $V(s)^* V(t) = K(s, t)$.
- `Papers.arxiv_2405_09315.universalFactorEquiv`: canonical unitary equivalence for minimal
  factorizations (Theorem 2.1).
- `Papers.arxiv_2405_09315.exists_isOpPosDefKernel_fin_two`: non-degenerate $\mathbb{C}^2$-valued
  positive definite kernel witness.

## Source correspondence

- `cp.tex`:
  - Eq. (1.6): `IsOpPosDefKernel`, `isOpPosDefKernel_def`, `isOpPosDefKernel_iff`.
  - Eq. (2.4): `scalarKernel`, `scalarKernel_apply`,
    `IsOpPosDefKernel.posSemidef_scalarKernel`.
  - Eq. (2.5): `KernelFactorSpace`, `factorOp`, `factorOp_apply`.
  - Theorem 2.1 (Eqs. (2.2)–(2.3)):
    `adjoint_factorOp_apply`, `adjoint_factorOp_comp_factorOp`, `dense_span_factorOp`,
    `universalFactorEquiv`, `universalFactorEquiv_apply_op`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2405_09315

section OpPosDef

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator-valued kernel `K : S → S → (H →L[ℂ] H)` on a complex Hilbert space `H` is
*positive definite* if `K(s, t)* = K(t, s)` for all `s, t : S` and for every `n : ℕ`,
`s : Fin n → S`, and `a : Fin n → H`, the quadratic form
`∑ i, ∑ j, ⟪a i, K (s i) (s j) (a j)⟫_ℂ` has nonnegative real part. -/
@[nolint defsWithUnderscore]
def IsOpPosDefKernel (K : S → S → (H →L[ℂ] H)) : Prop :=
  (∀ s t : S, (K s t).adjoint = K t s) ∧
    ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).re

/-- Definitional unfolding of `IsOpPosDefKernel`. -/
theorem isOpPosDefKernel_def (K : S → S → (H →L[ℂ] H)) :
    IsOpPosDefKernel K ↔
      (∀ s t : S, (K s t).adjoint = K t s) ∧
        ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
          0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).re :=
  Iff.rfl

@[simp, grind =]
theorem isOpPosDefKernel_iff (K : S → S → (H →L[ℂ] H)) :
    IsOpPosDefKernel K ↔
      (∀ s t : S, (K s t).adjoint = K t s) ∧
        ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
          0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).re :=
  Iff.rfl

/-- Adjoint symmetry `(K s t).adjoint = K t s` for a positive definite operator-valued kernel. -/
theorem IsOpPosDefKernel.adjoint_apply {K : S → S → (H →L[ℂ] H)}
    (hK : IsOpPosDefKernel K) (s t : S) :
    (K s t).adjoint = K t s :=
  hK.1 s t

/-- Diagonal quadratic forms of a positive definite operator-valued kernel are nonnegative. -/
theorem IsOpPosDefKernel.re_inner_self_nonneg {K : S → S → (H →L[ℂ] H)}
    (hK : IsOpPosDefKernel K) (s : S) (a : H) :
    0 ≤ (⟪a, K s s a⟫_ℂ).re := by
  simpa using hK.2 1 (fun _ ↦ s) (fun _ ↦ a)

/-- Hermitian inner-product symmetry `conj ⟪a, K s t b⟫_ℂ = ⟪b, K t s a⟫_ℂ`. -/
theorem IsOpPosDefKernel.conj_inner {K : S → S → (H →L[ℂ] H)}
    (hK : IsOpPosDefKernel K) (s t : S) (a b : H) :
    conj ⟪a, K s t b⟫_ℂ = ⟪b, K t s a⟫_ℂ := by
  rw [← hK.adjoint_apply s t, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- Associated scalar-valued kernel `K̃((s, a), (t, b)) := ⟪a, K(s, t) b⟫_ℂ` on `S × H`. -/
@[nolint defsWithUnderscore]
def scalarKernel (K : S → S → (H →L[ℂ] H)) : Matrix (S × H) (S × H) ℂ :=
  Matrix.of fun p q ↦ ⟪p.2, K p.1 q.1 q.2⟫_ℂ

omit [CompleteSpace H] in
/-- Definitional unfolding of `scalarKernel`. -/
theorem scalarKernel_def (K : S → S → (H →L[ℂ] H)) (p q : S × H) :
    scalarKernel K p q = ⟪p.2, K p.1 q.1 q.2⟫_ℂ := by
  rfl

omit [CompleteSpace H] in
@[simp, grind =]
theorem scalarKernel_apply (K : S → S → (H →L[ℂ] H)) (s t : S) (a b : H) :
    scalarKernel K (s, a) (t, b) = ⟪a, K s t b⟫_ℂ := by
  rfl

/-- The scalar-valued kernel `scalarKernel K` induced by an operator-valued positive definite
kernel is positive semidefinite in Mathlib's `Matrix.PosSemidef` sense. -/
theorem IsOpPosDefKernel.posSemidef_scalarKernel {K : S → S → (H →L[ℂ] H)}
    (hK : IsOpPosDefKernel K) :
    (scalarKernel K).PosSemidef := by
  classical
  refine ⟨?_, fun z ↦ ?_⟩
  · ext ⟨s, a⟩ ⟨t, b⟩
    simp [Matrix.conjTranspose_apply, scalarKernel_apply, hK.conj_inner]
  · let n := z.support.card
    let e : z.support ≃ Fin n := z.support.equivFin
    let s : Fin n → S := fun i ↦ (e.symm i).1.1
    let a : Fin n → H := fun i ↦ z (e.symm i).1 • (e.symm i).1.2
    have hsum :
        (z.sum fun x zx ↦ z.sum fun y zy ↦ star zx * scalarKernel K x y * zy) =
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
      simp only [Finsupp.sum, scalarKernel, Matrix.of_apply]
      have h1 :
          (∑ x ∈ z.support, ∑ y ∈ z.support, star (z x) * ⟪x.2, K x.1 y.1 y.2⟫_ℂ * z y) =
            ∑ x ∈ z.support, ∑ y ∈ z.support,
              ⟪z x • x.2, K x.1 y.1 (z y • y.2)⟫_ℂ := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply]
        ring
      rw [h1, ← Finset.sum_coe_sort z.support, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort z.support, ← Equiv.sum_comp e.symm]
    rw [hsum, RCLike.nonneg_iff]
    refine ⟨hK.2 n s a, ?_⟩
    have hconj :
        conj (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) =
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
      rw [map_sum]
      simp_rw [map_sum, hK.conj_inner]
      exact Finset.sum_comm
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    change (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).im = 0
    linarith

/-- `Fact` bridge enabling `RKHS.OfKernel` for `scalarKernel K`. -/
instance instFactPosSemidefScalarKernel (K : S → S → (H →L[ℂ] H))
    [hK : Fact (IsOpPosDefKernel K)] :
    Fact (TauCeti.positiveDefiniteKernelOperator (scalarKernel K)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK.out.posSemidef_scalarKernel⟩

end OpPosDef

section UniversalFactorization

universe u v

variable {S : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical reproducing kernel Hilbert space `H_{K̃}` associated with an operator-valued
positive definite kernel `K : S → S → (H →L[ℂ] H)`. -/
@[nolint defsWithUnderscore]
abbrev KernelFactorSpace (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)] :
    Type (max u v) :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (scalarKernel K))

/-- Canonical feature vector `K̃_{(s, a)} = RKHS.kerFun (KernelFactorSpace K) (s, a) 1`. -/
@[nolint defsWithUnderscore]
def kernelFeature (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)] (s : S) (a : H) :
    KernelFactorSpace K :=
  RKHS.kerFun (KernelFactorSpace K) (s, a) 1

/-- Definitional unfolding of `kernelFeature`. -/
theorem kernelFeature_def (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (s : S) (a : H) :
    kernelFeature K s a = RKHS.kerFun (KernelFactorSpace K) (s, a) 1 := by
  rfl

/-- Inner product of two canonical feature vectors:
`⟪kernelFeature K s a, kernelFeature K t b⟫_ℂ = ⟪a, K s t b⟫_ℂ`. -/
@[simp]
theorem inner_kernelFeature (K : S → S → (H →L[ℂ] H)) [hK : Fact (IsOpPosDefKernel K)]
    (s t : S) (a b : H) :
    ⟪kernelFeature K s a, kernelFeature K t b⟫_ℂ = ⟪a, K s t b⟫_ℂ := by
  rw [kernelFeature, kernelFeature,
    ← RKHS.kernel_inner (KernelFactorSpace K) (t, b) (s, a) (1 : ℂ) 1,
    RKHS.OfKernel.kernel_ofKernel]
  simp only [RCLike.inner_apply]
  rw [TauCeti.positiveDefiniteKernelOperator_apply (K := fun p q ↦ scalarKernel K p q)]
  simp [scalarKernel_apply, hK.out.conj_inner]

/-- Squared norm of a canonical feature vector:
`‖kernelFeature K s a‖ ^ 2 = (⟪a, K s s a⟫_ℂ).re`. -/
@[simp]
theorem norm_kernelFeature_sq (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (s : S) (a : H) :
    ‖kernelFeature K s a‖ ^ 2 = (⟪a, K s s a⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_kernelFeature]
  rfl

/-- Two elements of `KernelFactorSpace K` having identical inner products against every
feature vector `kernelFeature K s a` are equal. -/
theorem eq_of_inner_kernelFeature_eq {K : S → S → (H →L[ℂ] H)}
    [Fact (IsOpPosDefKernel K)] {u v : KernelFactorSpace K}
    (huv : ∀ (s : S) (a : H), ⟪kernelFeature K s a, u⟫_ℂ = ⟪kernelFeature K s a, v⟫_ℂ) :
    u = v := by
  have hdense :
      Dense (Submodule.span ℂ
        {RKHS.kerFun (KernelFactorSpace K) p z | (p : S × H) (z : ℂ)} :
        Set (KernelFactorSpace K)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (RKHS.kerFun_dense (H := KernelFactorSpace K))
  have hclm : ((innerSL ℂ).flip u) = ((innerSL ℂ).flip v) := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨⟨s, a⟩, z, rfl⟩
    have hz : RKHS.kerFun (KernelFactorSpace K) (s, a) z = z • kernelFeature K s a := by
      rw [kernelFeature, ← map_smul]
      simp
    simp only [ContinuousLinearMap.flip_apply, innerSL_apply_apply, hz, inner_smul_left,
      huv s a]
  have h0 : u - v = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, sub_eq_zero]
    exact DFunLike.congr_fun hclm (u - v)
  exact sub_eq_zero.mp h0

/-- Canonical bounded factorization operator `V(s) : H →L[ℂ] KernelFactorSpace K` mapping `a` to
`K̃_{(s, a)}`. -/
@[nolint defsWithUnderscore]
def factorOp (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)] (s : S) :
    H →L[ℂ] KernelFactorSpace K :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ kernelFeature K s a
      map_add' := fun a₁ a₂ ↦ eq_of_inner_kernelFeature_eq fun t b ↦ by
        simp only [inner_add_right, inner_kernelFeature, map_add]
      map_smul' := fun c a ↦ eq_of_inner_kernelFeature_eq fun t b ↦ by
        simp only [RingHom.id_apply, inner_smul_right, inner_kernelFeature, map_smul] }
    (√‖K s s‖) fun a ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_kernelFeature_sq,
        mul_pow, Real.sq_sqrt (norm_nonneg (K s s))]
      calc (⟪a, K s s a⟫_ℂ).re ≤ ‖⟪a, K s s a⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖a‖ * ‖K s s a‖ := norm_inner_le_norm _ _
        _ ≤ ‖a‖ * (‖K s s‖ * ‖a‖) :=
            mul_le_mul_of_nonneg_left ((K s s).le_opNorm a) (norm_nonneg a)
        _ = ‖K s s‖ * ‖a‖ ^ 2 := by ring

/-- Action of `factorOp K s` on `a : H`. -/
@[simp, grind =]
theorem factorOp_apply (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (s : S) (a : H) :
    factorOp K s a = kernelFeature K s a := by
  rfl

/-- Inner product identity `⟪V(s) a, V(t) b⟫ = ⟪a, K(s, t) b⟫_H`. -/
@[grind =]
theorem inner_factorOp (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (s t : S) (a b : H) :
    ⟪factorOp K s a, factorOp K t b⟫_ℂ = ⟪a, K s t b⟫_ℂ := by
  simp [factorOp_apply, inner_kernelFeature]

/-- Adjoint action `V(s)* K̃_{(t, b)} = K(s, t) b` (eq. (2.6)). -/
theorem adjoint_factorOp_apply (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (s t : S) (b : H) :
    (factorOp K s).adjoint (factorOp K t b) = K s t b := by
  refine ext_inner_left ℂ fun a ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_factorOp]

/-- **Universal Factorization Identity** `V(s)* V(t) = K(s, t)`
(Theorem 2.1, Eq. (2.2)). -/
@[simp, grind =]
theorem adjoint_factorOp_comp_factorOp (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    (s t : S) :
    (factorOp K s).adjoint.comp (factorOp K t) = K s t := by
  ext b
  exact adjoint_factorOp_apply K s t b

/-- Minimality (density of the linear span of `{V(s) a : s ∈ S, a ∈ H}` in `H_{K̃}`). -/
theorem dense_span_factorOp (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)] :
    Dense (Submodule.span ℂ {factorOp K s a | (s : S) (a : H)} : Set (KernelFactorSpace K)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  have hdense := RKHS.kerFun_dense (H := KernelFactorSpace K)
  rw [← hdense]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨s, a⟩, z, rfl⟩
  have hz : RKHS.kerFun (KernelFactorSpace K) (s, a) z = z • factorOp K s a := by
    rw [factorOp_apply, kernelFeature, ← map_smul]
    simp
  rw [hz]
  exact Submodule.smul_mem _ z (Submodule.subset_span ⟨s, a, rfl⟩)

universe w

/-- **Uniqueness of Minimal Factorizations** (Theorem 2.1, Eq. (2.3)): if `L` is a
complex Hilbert space and `V' : S → (H →L[ℂ] L)` satisfies `L = \overline{\mathrm{span}}\{V'(s) a\}`
and `V'(s)* V'(t) = K(s, t)`, then `L` is canonically linearly isometrically isomorphic to
`KernelFactorSpace K`. -/
@[nolint defsWithUnderscore]
def universalFactorEquiv (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (V' : S → (H →L[ℂ] L))
    (hspan : Dense (Submodule.span ℂ {V' s a | (s : S) (a : H)} : Set L))
    (hfac : ∀ s t, (V' s).adjoint.comp (V' t) = K s t) :
    L ≃ₗᵢ[ℂ] KernelFactorSpace K := by
  let canonical := Finsupp.linearCombination ℂ (fun p : S × H ↦ kernelFeature K p.1 p.2)
  let target := Finsupp.linearCombination ℂ (fun p : S × H ↦ V' p.1 p.2)
  have hdense_can : DenseRange canonical := by
    have hdense : Dense (canonical.range : Set (KernelFactorSpace K)) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
      have hset : Set.range (fun p : S × H ↦ kernelFeature K p.1 p.2) =
          {factorOp K s a | (s : S) (a : H)} := by
        ext x
        simp [factorOp_apply]
      rw [hset]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_factorOp K)
    exact hdense
  have hdense_tgt : DenseRange target := by
    have hdense : Dense (target.range : Set L) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
      have hset : Set.range (fun p : S × H ↦ V' p.1 p.2) = {V' s a | (s : S) (a : H)} := by
        ext x
        simp
      rw [hset]
      exact Submodule.dense_iff_topologicalClosure_eq_top.mp hspan
    exact hdense
  have hnorm : ∀ f : S × H →₀ ℂ, ‖target f‖ = ‖canonical f‖ := by
    intro f
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    congr 1
    simp only [target, canonical, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg (f p * ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      hfac q.1 p.1, inner_kernelFeature]
  exact ((LinearEquiv.refl ℂ (S × H →₀ ℂ)).extendOfIsometry canonical target
    hdense_can hdense_tgt hnorm).symm

/-- `universalFactorEquiv` sends each `V' s a` to `factorOp K s a`. -/
@[simp]
theorem universalFactorEquiv_apply_op (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (V' : S → (H →L[ℂ] L))
    (hspan : Dense (Submodule.span ℂ {V' s a | (s : S) (a : H)} : Set L))
    (hfac : ∀ s t, (V' s).adjoint.comp (V' t) = K s t)
    (s : S) (a : H) :
    universalFactorEquiv K V' hspan hfac (V' s a) = factorOp K s a := by
  unfold universalFactorEquiv
  dsimp only
  rw [LinearIsometryEquiv.symm_apply_eq]
  have h1 : factorOp K s a =
      (Finsupp.linearCombination ℂ fun p : S × H ↦ kernelFeature K p.1 p.2)
        ((LinearEquiv.refl ℂ (S × H →₀ ℂ)) (Finsupp.single (s, a) 1)) := by
    simp [factorOp_apply]
  rw [h1, LinearEquiv.refl_apply]
  erw [LinearEquiv.extendOfIsometry_eq]
  simp

/-- `universalFactorEquiv` intertwines `V' s` with `factorOp K s`. -/
theorem universalFactorEquiv_comp_op (K : S → S → (H →L[ℂ] H)) [Fact (IsOpPosDefKernel K)]
    {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (V' : S → (H →L[ℂ] L))
    (hspan : Dense (Submodule.span ℂ {V' s a | (s : S) (a : H)} : Set L))
    (hfac : ∀ s t, (V' s).adjoint.comp (V' t) = K s t)
    (s : S) :
    (universalFactorEquiv K V' hspan hfac).toLinearIsometry.toContinuousLinearMap.comp (V' s) =
      factorOp K s :=
  ContinuousLinearMap.ext fun a ↦ universalFactorEquiv_apply_op K V' hspan hfac s a

end UniversalFactorization

section Witness

private def witnessOp : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | 0 => ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | 1 => LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then v.ofLp 1 else v.ofLp 0)
        map_add' _ _ := by ext i; fin_cases i <;> simp
        map_smul' _ _ := by ext i; fin_cases i <;> simp }

/-- Non-degenerate intended-domain witness: a non-commuting $\mathcal{L}(\mathbb{C}^2)$-valued
positive definite kernel on `Fin 2`. -/
theorem exists_isOpPosDefKernel_fin_two :
    ∃ K : Fin 2 → Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsOpPosDefKernel K ∧ K 0 0 ≠ K 0 1 := by
  let K : Fin 2 → Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun s t ↦ (witnessOp s).adjoint.comp (witnessOp t)
  refine ⟨K, ⟨fun s t ↦ by simp [K, ContinuousLinearMap.adjoint_comp], fun n s a ↦ ?_⟩,
    fun h01 ↦ ?_⟩
  · let v : EuclideanSpace ℂ (Fin 2) := ∑ i : Fin n, witnessOp (s i) (a i)
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) = ⟪v, v⟫_ℂ := by
      simp only [K, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
    rw [hsum]
    exact inner_self_nonneg (𝕜 := ℂ) (x := v)
  · let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e0).ofLp 0) h01
    simp [K, witnessOp, e0, ContinuousLinearMap.adjoint_id] at happ

end Witness

end Papers.arxiv_2405_09315
