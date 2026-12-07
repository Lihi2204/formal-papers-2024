module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v2),
   https://arxiv.org/abs/2410.10677v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2410_10677.FreeSpaceLinearization

/-!
# Multiplicative Linearization and Functoriality on Extensively Bounded Free Spaces

Formalization of Subsection 4.2 of Anil Kumar Karn and Arindam Mandal,
*A generalization of Lipschitz mappings*, `arXiv:2410.10677v2` (`merge.tex`, lines 484–565): the
canonical free-space lift $\widetilde{T} : F_e(M) \to F_e(Y)$ of an extensively bounded mapping
$T \in E(M, Y)$ satisfying $\widetilde{T} \circ \delta_M^e = \delta_Y^e \circ T$ and
$\|\widetilde{T}\| = \|T\|_e$, multiplicativity $(S \circ T)^{\hat{}} = \hat{S} \circ \widetilde{T}$
and $\widetilde{S \circ T} = \widetilde{S} \circ \widetilde{T}$, the endomorphism embedding
$\Psi_X^X : E(X, X) \to L(F_e(X), F_e(X))$ and its non-linearity on nontrivial normed spaces,
triple-composition compatibility between $\Phi$ and $\Psi$, and the adjoint factorizations
$T^e = (\Phi_X^{\mathbb{R}})^{-1} \circ \Psi(T)^* \circ \Phi_Y^{\mathbb{R}}$ and
$T^e|_{Y^*} = (\Phi_X^{\mathbb{R}})^{-1} \circ \Phi(T)^*$. All results hold under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2410_10677.liftFree`, `Papers.arxiv_2410_10677.liftFree_dirac`,
  `Papers.arxiv_2410_10677.norm_liftFree`, `Papers.arxiv_2410_10677.liftFree_unique`:
  canonical free-space lift $\widetilde{T} : F_e(M) \to F_e(N)$ with
  $\widetilde{T}(\delta_x^e) = \delta_{T(x)}^e$ and $\|\widetilde{T}\| = \|T\|_e$.
* `Papers.arxiv_2410_10677.linearize_comp`, `Papers.arxiv_2410_10677.liftFree_comp`:
  multiplicativity identities $(S \circ T)^{\hat{}} = \hat{S} \circ \widetilde{T}$ and
  $\widetilde{S \circ T} = \widetilde{S} \circ \widetilde{T}$.
* `Papers.arxiv_2410_10677.psiEndo`, `Papers.arxiv_2410_10677.psiEndo_injective`,
  `Papers.arxiv_2410_10677.psiEndo_id`, `Papers.arxiv_2410_10677.norm_psiEndo`,
  `Papers.arxiv_2410_10677.psiEndo_comp`, `Papers.arxiv_2410_10677.not_isLinear_liftFree`:
  injective, unital, norm-preserving, multiplicative extensively bounded embedding
  $\Psi_X^X : E(X, X) \to L(F_e(X), F_e(X))$ and failure of additivity on nontrivial normed spaces.
* `Papers.arxiv_2410_10677.linearize_comp_comp`,
  `Papers.arxiv_2410_10677.linearize_clm_comp_comp`: triple-composition identities linking
  $\Phi$ and $\Psi$.
* `Papers.arxiv_2410_10677.extAdjoint_eq_dualFreeSpaceIso_symm_precomp_liftFree`,
  `Papers.arxiv_2410_10677.extAdjoint_comp_clmToExtBounded`: adjoint factorizations via
  $\Phi^{\mathbb{R}}$, $\Psi(T)^*$, and $\Phi(T)^*$.

## Source correspondence

* Theorem 4.9 (`\label{thm tilde}`, `merge.tex`, lines 486–508): `liftFree` through
  `liftFree_unique`.
* Lemma 4.10 (`\label{cor tilde is multiplicative}`, `merge.tex`, lines 509–520):
  `linearize_comp`, `liftFree_comp`.
* Theorem 4.11 (`\label{thm psi}`, `merge.tex`, lines 521–529): `isExtBounded_liftFree`,
  `psiEndo` through `psiEndo_comp`.
* Remark 4.12 (`merge.tex`, lines 530–532): `not_isLinear_liftFree`.
* Proposition 4.13 (`\label{r bw phi and psi}`, `merge.tex`, lines 533–554):
  `linearize_comp_comp`, `linearize_clm_comp_comp`.
* Remark 4.14 (`merge.tex`, lines 555–565): `dualFreeSpaceIso_symm_apply`,
  `extAdjoint_eq_dualFreeSpaceIso_symm_precomp_liftFree`, `extAdjoint_comp_clmToExtBounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped NNReal Topology

universe u v w

section FreeSpaceLift

section

variable {M : Type u} [MetricSpace M] {o_M : M}
  {N : Type v} [MetricSpace N] {o_N : N}

/-- Canonical continuous linear lift $\widetilde{T} : F_e(M) \to F_e(N)$ of an extensively bounded
mapping $T : E(M, N)$, constructed by linearizing $\delta_N^e \circ T : M \to F_e(N)$. -/
noncomputable def liftFree (T : ExtBoundedMap M o_M N o_N) :
    FreeExtSpace M o_M →L[ℝ] FreeExtSpace N o_N :=
  linearize ((diracFreeMap N o_N).comp T)

/-- Action of `liftFree T` on Dirac generators: $\widetilde{T}(\delta_x^e) = \delta_{T(x)}^e$. -/
@[simp] theorem liftFree_dirac (T : ExtBoundedMap M o_M N o_N) (x : M) :
    liftFree T (diracFreeMap M o_M x) = diracFreeMap N o_N (T x) :=
  linearize_diracFreeMap ((diracFreeMap N o_N).comp T) x

/-- Uniqueness of `liftFree T` among continuous linear maps `FreeExtSpace M o_M →L[ℝ]
FreeExtSpace N o_N` satisfying `S (diracFreeMap M o_M x) = diracFreeMap N o_N (T x)`. -/
theorem liftFree_unique {T : ExtBoundedMap M o_M N o_N}
    {S : FreeExtSpace M o_M →L[ℝ] FreeExtSpace N o_N}
    (hS : ∀ x : M, S (diracFreeMap M o_M x) = diracFreeMap N o_N (T x)) :
    S = liftFree T :=
  linearize_unique hS

/-- Operator norm of `liftFree T` for a general pointed metric codomain `(N, o_N)`. -/
theorem norm_liftFree_eq_dist (T : ExtBoundedMap M o_M N o_N) :
    ‖liftFree T‖ = dist T (ExtBoundedMap.constBasepoint M o_M N o_N) := by
  rw [liftFree, norm_linearize]
  refine le_antisymm ?_ ?_
  · refine (ExtBoundedMap.norm_le_iff dist_nonneg).mpr fun x ↦ ?_
    rw [ExtBoundedMap.comp_apply, norm_diracFreeMap_apply]
    simpa only [ExtBoundedMap.constBasepoint_apply] using
      ExtBoundedMap.dist_apply_le T (ExtBoundedMap.constBasepoint M o_M N o_N) x
  · refine (ExtBoundedMap.dist_le_iff (norm_nonneg _)).mpr fun x ↦ ?_
    rw [ExtBoundedMap.constBasepoint_apply, ← norm_diracFreeMap_apply (o_M := o_N) (T x)]
    exact ((diracFreeMap N o_N).comp T).norm_apply_le x

/-- Exact operator norm identity `‖liftFree T‖ = ‖T‖_e` when the codomain is a normed group
`(Y, 0)`. -/
@[simp] theorem norm_liftFree {Y : Type v} [NormedAddCommGroup Y]
    (T : ExtBoundedMap M o_M Y (0 : Y)) :
    ‖liftFree T‖ = ‖T‖ := by
  rw [norm_liftFree_eq_dist, ExtBoundedMap.norm_def]
  rfl

end

/-- Functoriality on identity maps: `liftFree (ExtBoundedMap.id M o_M) = id`. -/
@[simp] theorem liftFree_id (M : Type u) [MetricSpace M] (o_M : M) :
    liftFree (ExtBoundedMap.id M o_M) = ContinuousLinearMap.id ℝ (FreeExtSpace M o_M) :=
  (liftFree_unique fun _ ↦ rfl).symm

end FreeSpaceLift

section Multiplicativity

/-- Compatibility of `linearize` with pre-composition by `T : ExtBoundedMap M o_M N o_N`:
$(S \circ T)^{\hat{}} = \hat{S} \circ \widetilde{T}$. -/
theorem linearize_comp {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N}
    {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (S : ExtBoundedMap N o_N Z (0 : Z)) (T : ExtBoundedMap M o_M N o_N) :
    linearize (S.comp T) = (linearize S).comp (liftFree T) :=
  (linearize_unique fun x ↦ by simp).symm

/-- Functoriality of `liftFree` under composition:
$\widetilde{S \circ T} = \widetilde{S} \circ \widetilde{T}$. -/
theorem liftFree_comp {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N}
    {P : Type w} [MetricSpace P] {o_P : P}
    (S : ExtBoundedMap N o_N P o_P) (T : ExtBoundedMap M o_M N o_N) :
    liftFree (S.comp T) = (liftFree S).comp (liftFree T) :=
  (liftFree_unique fun x ↦ by simp).symm

end Multiplicativity

section EndomorphismEmbedding

/-- `liftFree` is an extensively bounded map from `ExtBoundedMap X 0 X 0` to
`FreeExtSpace X 0 →L[ℝ] FreeExtSpace X 0`. -/
theorem isExtBounded_liftFree (X : Type u) [NormedAddCommGroup X] :
    IsExtBounded (0 : ExtBoundedMap X (0 : X) X (0 : X))
      (0 : FreeExtSpace X (0 : X) →L[ℝ] FreeExtSpace X (0 : X))
      (liftFree (M := X) (o_M := (0 : X)) (N := X) (o_N := (0 : X))) :=
  ⟨1, zero_lt_one, fun T ↦ by
    rw [dist_eq_norm, sub_zero, dist_zero_right, one_mul, norm_liftFree]⟩

/-- The canonical embedding $\Psi_X^X : E(X, X) \to L(F_e(X), F_e(X))$ sending
$T \mapsto \widetilde{T}$, bundled as an extensively bounded map. -/
noncomputable def psiEndo (X : Type u) [NormedAddCommGroup X] :
    ExtBoundedMap (ExtBoundedMap X (0 : X) X (0 : X)) 0
      (FreeExtSpace X (0 : X) →L[ℝ] FreeExtSpace X (0 : X)) 0 where
  toFun := liftFree
  isExtBounded := isExtBounded_liftFree X

@[simp] lemma psiEndo_apply {X : Type u} [NormedAddCommGroup X]
    (T : ExtBoundedMap X (0 : X) X (0 : X)) :
    psiEndo X T = liftFree T := rfl

/-- $\Psi_X^X$ is injective on $E(X, X)$ for every real Banach space $X$. -/
theorem psiEndo_injective {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    Function.Injective (psiEndo X) := by
  intro S T hST
  ext x
  have h1 : barycenterMap X (psiEndo X S (diracFreeMap X (0 : X) x)) =
      barycenterMap X (psiEndo X T (diracFreeMap X (0 : X) x)) :=
    congrArg (fun L ↦ barycenterMap X (L (diracFreeMap X (0 : X) x))) hST
  simpa using h1

/-- $\Psi_X^X$ preserves the multiplicative identity:
$\Psi_X^X(\mathrm{Id}_X) = \mathrm{Id}_{F_e(X)}$. -/
theorem psiEndo_id (X : Type u) [NormedAddCommGroup X] :
    psiEndo X (ExtBoundedMap.id X (0 : X)) = ContinuousLinearMap.id ℝ (FreeExtSpace X (0 : X)) :=
  liftFree_id X (0 : X)

/-- $\Psi_X^X$ preserves norms: $\|\Psi_X^X(T)\| = \|T\|_e$. -/
theorem norm_psiEndo {X : Type u} [NormedAddCommGroup X]
    (T : ExtBoundedMap X (0 : X) X (0 : X)) :
    ‖psiEndo X T‖ = ‖T‖ :=
  norm_liftFree T

/-- $\Psi_X^X$ preserves composition: $\Psi_X^X(S \circ T) = \Psi_X^X(S) \circ \Psi_X^X(T)$. -/
theorem psiEndo_comp {X : Type u} [NormedAddCommGroup X]
    (S T : ExtBoundedMap X (0 : X) X (0 : X)) :
    psiEndo X (S.comp T) = (psiEndo X S).comp (psiEndo X T) :=
  liftFree_comp S T

/-- On any nontrivial real normed group $X$, `liftFree` (and hence $\Psi_X^X$) fails to be
additive. -/
theorem not_isLinear_liftFree {X : Type u} [NormedAddCommGroup X] [Nontrivial X] :
    ∃ S T : ExtBoundedMap X (0 : X) X (0 : X), liftFree (S + T) ≠ liftFree S + liftFree T := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  refine ⟨ExtBoundedMap.id X (0 : X), ExtBoundedMap.id X (0 : X), fun h ↦ ?_⟩
  let g : ExtBoundedMap X (0 : X) ℝ (0 : ℝ) :=
    { toFun := fun z ↦ ‖z - x‖ - ‖x‖
      isExtBounded := ⟨1, zero_lt_one, fun z ↦ by
        rw [Real.dist_eq, sub_zero, dist_zero_right, one_mul]
        calc |‖z - x‖ - ‖x‖|
          _ ≤ ‖(z - x) - (-x)‖ := by
            simpa only [norm_neg] using abs_norm_sub_norm_le (z - x) (-x)
          _ = ‖z‖ := by rw [sub_neg_eq_add, sub_add_cancel]⟩ }
  have hg_apply : ∀ z : X, g z = ‖z - x‖ - ‖x‖ := fun _ ↦ rfl
  have hval := congrArg
    (fun L : FreeExtSpace X (0 : X) →L[ℝ] FreeExtSpace X (0 : X) ↦
      (L (diracFreeMap X (0 : X) x) :
        StrongDual ℝ (ExtBoundedMap X (0 : X) ℝ (0 : ℝ))) g) h
  simp only [liftFree_dirac, ExtBoundedMap.add_apply, ExtBoundedMap.id_apply,
    add_apply, Submodule.coe_add, coe_diracFreeMap_apply, diracEval_apply, hg_apply,
    add_sub_cancel_right, sub_self, norm_zero, zero_sub] at hval
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  linarith

end EndomorphismEmbedding

section TripleCompositionAndAdjoint

/-- Triple-composition identity $\Phi_M^W(S \circ T \circ U) = \Phi_P^W(S) \circ \Psi_N^P(T) \circ
\Psi_M^N(U)$. -/
theorem linearize_comp_comp {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N}
    {P : Type w} [MetricSpace P] {o_P : P}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (S : ExtBoundedMap P o_P W (0 : W)) (T : ExtBoundedMap N o_N P o_P)
    (U : ExtBoundedMap M o_M N o_N) :
    linearize ((S.comp T).comp U) = ((linearize S).comp (liftFree T)).comp (liftFree U) := by
  rw [linearize_comp, linearize_comp]

/-- When $S \in L(Z, W)$ is bounded linear, $\Phi_M^W(S \circ T \circ U) = S \circ \Phi_N^Z(T)
\circ \Psi_M^N(U)$. -/
theorem linearize_clm_comp_comp {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N}
    {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (S : Z →L[ℝ] W) (T : ExtBoundedMap N o_N Z (0 : Z))
    (U : ExtBoundedMap M o_M N o_N) :
    linearize (((clmToExtBounded S).comp T).comp U) =
      (S.comp (linearize T)).comp (liftFree U) := by
  have hS : linearize (M := Z) (o_M := (0 : Z)) (Y := W) (clmToExtBounded S) =
      S.comp (barycenterMap Z) :=
    (linearize_unique (S := S.comp (barycenterMap Z)) fun _ ↦ by simp).symm
  have hT : (barycenterMap Z).comp (liftFree T) = linearize T :=
    linearize_unique (T := T) (S := (barycenterMap Z).comp (liftFree T)) fun _ ↦ by simp
  rw [linearize_comp_comp, hS]
  ext μ
  exact congrArg (fun L ↦ S (L (liftFree U μ))) hT

/-- Pointwise evaluation formula for `(dualFreeSpaceIso M o_M).symm`. -/
@[simp] theorem dualFreeSpaceIso_symm_apply {M : Type u} [MetricSpace M] {o_M : M}
    (ψ : StrongDual ℝ (FreeExtSpace M o_M)) (x : M) :
    (dualFreeSpaceIso M o_M).symm ψ x = ψ (diracFreeMap M o_M x) := by
  have h := dualFreeSpaceIso_apply ((dualFreeSpaceIso M o_M).symm ψ) (diracFreeMap M o_M x)
  rw [LinearIsometryEquiv.apply_symm_apply, coe_diracFreeMap_apply, diracEval_apply] at h
  exact h.symm

/-- Factorization of the extensively bounded adjoint $T^e : N^e \to M^e$ as
$(\Phi_M^{\mathbb{R}})^{-1} \circ \widetilde{T}^* \circ \Phi_N^{\mathbb{R}}$. -/
theorem extAdjoint_eq_dualFreeSpaceIso_symm_precomp_liftFree
    {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N}
    (T : ExtBoundedMap M o_M N o_N) :
    extAdjoint T =
      ((dualFreeSpaceIso M o_M).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((liftFree T).precomp ℝ)).comp
        (dualFreeSpaceIso N o_N).toLinearIsometry.toContinuousLinearMap := by
  ext f x
  simp

/-- Restriction of the extensively bounded adjoint $T^e$ to $Y^*$ factors as
$(\Phi_M^{\mathbb{R}})^{-1} \circ \hat{T}^*$. -/
theorem extAdjoint_comp_clmToExtBounded
    {M : Type u} [MetricSpace M] {o_M : M}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : ExtBoundedMap M o_M Y (0 : Y)) :
    (extAdjoint T).comp (clmToExtBounded (X := Y) (Y := ℝ)).toContinuousLinearMap =
      (dualFreeSpaceIso M o_M).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((linearize T).precomp ℝ) := by
  ext φ x
  simp

end TripleCompositionAndAdjoint

end Papers.arxiv_2410_10677
