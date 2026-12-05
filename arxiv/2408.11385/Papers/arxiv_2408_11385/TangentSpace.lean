module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11385.PathIncidence
public import Papers.arxiv_2408_11385.SubmanifoldAndTangent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constraint Derivatives and Tangent Space Characterization

Differentiability and exact gradients of `edgeLen`, `totalLen`, and the leaf-path equality
constraints `constraintMap`; surjectivity of `fderiv ℝ (constraintMap leaves) β` at regular points;
identification of `tangentSpace leaves β = ker DF(β)` with `range (fderiv ℝ σ u₀)` of dimension
`n_v * (n - 1)`; and smooth curves tangent to any `τ ∈ tangentSpace leaves β` under standard Lean
axioms. The upward root-path construction and `lemHP` live in `RootPathTangent`.

## Main declarations

- `Papers.«arxiv-2408.11385».constraintComponent`, `Papers.«arxiv-2408.11385».constraintMap`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_iff_constraintMap_eq_zero`,
  `Papers.«arxiv-2408.11385».constraintComponent_eq_sum_phiCoef`.
- `Papers.«arxiv-2408.11385».dFullPos`, `Papers.«arxiv-2408.11385».edgeGrad`,
  `Papers.«arxiv-2408.11385».hasFDerivAt_edgeLen`,
  `Papers.«arxiv-2408.11385».hasFDerivAt_totalLen`,
  `Papers.«arxiv-2408.11385».fderiv_totalLen_apply`,
  `Papers.«arxiv-2408.11385».hasFDerivAt_constraintComponent`,
  `Papers.«arxiv-2408.11385».fderiv_constraintComponent_update_same`,
  `Papers.«arxiv-2408.11385».fderiv_constraintComponent_update_of_innerDepth_le`,
  `Papers.«arxiv-2408.11385».fderiv_constraintComponent_update_parentInner`.
- `Papers.«arxiv-2408.11385».surjective_fderiv_constraintMap_of_isRegular`,
  `Papers.«arxiv-2408.11385».tangentSpace`,
  `Papers.«arxiv-2408.11385».tangentSpace_eq_range_fderiv`,
  `Papers.«arxiv-2408.11385».finrank_tangentSpace`,
  `Papers.«arxiv-2408.11385».exists_curve_of_mem_tangentSpace`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secTheFeasibleSet}`, `\label{secMovingInsideOmega}`):

- `\label{eqOriginalMinProblem}`, `\label{eqPhi}`: `constraintComponent`, `constraintMap`,
  `mem_feasibleSet_iff_constraintMap_eq_zero`, `constraintComponent_eq_sum_phiCoef`.
- `\label{secTheFeasibleSet}`, `\label{propParametrization}`, `\label{secMovingInsideOmega}`:
  `dFullPos`, `edgeGrad`, `hasFDerivAt_edgeLen`, `hasFDerivAt_totalLen`, `fderiv_totalLen_apply`,
  `hasFDerivAt_constraintComponent`, `fderiv_constraintComponent_update_same`,
  `fderiv_constraintComponent_update_of_innerDepth_le`,
  `fderiv_constraintComponent_update_parentInner`,
  `surjective_fderiv_constraintMap_of_isRegular`, `tangentSpace`, `tangentSpace_eq_range_fderiv`,
  `finrank_tangentSpace`, `exists_curve_of_mem_tangentSpace`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped RealInnerProductSpace Topology ContDiff

/-! ### 1. Constraint Map and Edge-Length Fréchet Derivatives -/

section Derivatives

variable {t : BinaryTree Unit} {n : ℕ}

/-- Scalar feasibility residual `F_i(β) = ∑_{e ∈ I_i^L} λ_e(β) - ∑_{e ∈ I_i^R} λ_e(β)`. -/
noncomputable def constraintComponent (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (i : InnerVertex t) (β : ConfigSpace t n) : ℝ :=
  (∑ e ∈ leftLeafPath i, edgeLen leaves β e) - ∑ e ∈ rightLeafPath i, edgeLen leaves β e

/-- Definitional unfolding of `constraintComponent`. -/
theorem constraintComponent_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (i : InnerVertex t) (β : ConfigSpace t n) :
    constraintComponent leaves i β =
      (∑ e ∈ leftLeafPath i, edgeLen leaves β e) - ∑ e ∈ rightLeafPath i, edgeLen leaves β e :=
  rfl

/-- `constraintComponent` expressed as the `phiCoef` incidence sum over all edges. -/
theorem constraintComponent_eq_sum_phiCoef (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (i : InnerVertex t) (β : ConfigSpace t n) :
    constraintComponent leaves i β = ∑ e : TreeEdge t, phiCoef i e * edgeLen leaves β e :=
  (sum_phiCoef_mul i (edgeLen leaves β)).symm

/-- Constraint map `F : (ℝⁿ)^{n_v} → ℝ^{n_v}` defining `Ω(H) = F⁻¹({0})`. -/
noncomputable def constraintMap (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) : ℝ :=
  constraintComponent leaves i β

/-- Definitional unfolding of `constraintMap`. -/
theorem constraintMap_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    constraintMap leaves = fun β i ↦ constraintComponent leaves i β := rfl

/-- Evaluation lemma for `constraintMap`. -/
@[simp] theorem constraintMap_apply (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) :
    constraintMap leaves β i = constraintComponent leaves i β := rfl

/-- Membership in `feasibleSet leaves` is equivalent to vanishing of `constraintMap leaves`. -/
theorem mem_feasibleSet_iff_constraintMap_eq_zero
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) (β : ConfigSpace t n) :
    β ∈ feasibleSet leaves ↔ constraintMap leaves β = 0 := by
  rw [mem_feasibleSet_iff]
  simp only [funext_iff, Pi.zero_apply, constraintMap_apply, constraintComponent_def, sub_eq_zero]

/-- Linear endpoint-difference operator `τ ↦ τ i - τ (child i b)` (`0` when child is a leaf). -/
noncomputable def dFullPos (i : InnerVertex t) (b : Bool) :
    ConfigSpace t n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
      (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) i -
    match child i b with
    | Sum.inl j =>
      ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
        (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j
    | Sum.inr _ => 0

/-- Definitional unfolding of `dFullPos`. -/
theorem dFullPos_def (i : InnerVertex t) (b : Bool) :
    dFullPos (t := t) (n := n) i b =
      ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
          (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) i -
        match child i b with
        | Sum.inl j =>
          ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
            (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j
        | Sum.inr _ => 0 := rfl

/-- Application formula for `dFullPos`. -/
@[simp] theorem dFullPos_apply (i : InnerVertex t) (b : Bool) (τ : ConfigSpace t n) :
    dFullPos i b τ = τ i - match child i b with | Sum.inl j => τ j | Sum.inr _ => 0 := by
  cases hch : child i b with
  | inl j => simp [dFullPos_def, hch]
  | inr lv => simp [dFullPos_def, hch]

/-- Fréchet derivative of `β ↦ edgeLen leaves β e` at `β`. -/
noncomputable def edgeGrad (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (e : TreeEdge t) : StrongDual ℝ (ConfigSpace t n) :=
  (innerSL ℝ (unitDir (β e.1) (fullPos leaves β (child e.1 e.2)))).comp (dFullPos e.1 e.2)

/-- Definitional unfolding of `edgeGrad`. -/
theorem edgeGrad_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (e : TreeEdge t) :
    edgeGrad leaves β e =
      (innerSL ℝ (unitDir (β e.1) (fullPos leaves β (child e.1 e.2)))).comp (dFullPos e.1 e.2) :=
  rfl

/-- Application formula for `edgeGrad`. -/
@[simp] theorem edgeGrad_apply (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (e : TreeEdge t) (τ : ConfigSpace t n) :
    edgeGrad leaves β e τ =
      ⟪unitDir (β e.1) (fullPos leaves β (child e.1 e.2)), dFullPos e.1 e.2 τ⟫ := rfl

/-- Fréchet differentiability of `edgeLen` wherever `0 < edgeLen leaves β e`. -/
theorem hasFDerivAt_edgeLen {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {e : TreeEdge t} (hpos : 0 < edgeLen leaves β e) :
    HasFDerivAt (fun β' ↦ edgeLen leaves β' e) (edgeGrad leaves β e) β := by
  let diff : ConfigSpace t n → EuclideanSpace ℝ (Fin n) :=
    fun β' ↦ β' e.1 - fullPos leaves β' (child e.1 e.2)
  have hdiff_lin : HasFDerivAt diff (dFullPos e.1 e.2) β := by
    cases hch : child e.1 e.2 with
    | inl j =>
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
        (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) e.1).hasFDerivAt (x := β)
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
        (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j).hasFDerivAt (x := β)
      have heq : diff = fun β' ↦ β' e.1 - β' j := by
        funext β'; simp [diff, hch]
      rw [heq]
      refine (h1.sub h2).congr_fderiv ?_
      ext τ; simp [dFullPos_apply, hch]
    | inr lv =>
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (ι := InnerVertex t)
        (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) e.1).hasFDerivAt (x := β)
      have h2 : HasFDerivAt (𝕜 := ℝ) (fun _ : ConfigSpace t n ↦ leaves lv) 0 β :=
        hasFDerivAt_const (leaves lv) β
      have heq : diff = fun β' ↦ β' e.1 - leaves lv := by
        funext β'; simp [diff, hch]
      rw [heq]
      refine (h1.sub h2).congr_fderiv ?_
      ext τ; simp [dFullPos_apply, hch]
  have hsq : HasFDerivAt (fun β' ↦ ‖diff β'‖ ^ 2)
      ((2 • innerSL ℝ (diff β)).comp (dFullPos e.1 e.2)) β :=
    (hasStrictFDerivAt_norm_sq (diff β)).hasFDerivAt.comp β hdiff_lin
  have hne : ‖diff β‖ ^ 2 ≠ 0 := by
    have hnorm : ‖diff β‖ = edgeLen leaves β e := by
      rw [edgeLen_def, dist_eq_norm]
    rw [hnorm]
    exact pow_ne_zero 2 hpos.ne'
  have hsqrt := hsq.sqrt hne
  have heq_edge : (fun β' ↦ √(‖diff β'‖ ^ 2)) = fun β' ↦ edgeLen leaves β' e := by
    funext β'
    rw [Real.sqrt_sq (norm_nonneg _), edgeLen_def, dist_eq_norm]
  rw [heq_edge] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext τ
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, nsmul_eq_mul,
    innerSL_apply_apply, edgeGrad_apply]
  have hr : √(‖diff β‖ ^ 2) = ‖diff β‖ := Real.sqrt_sq (norm_nonneg _)
  have hnorm_ne : ‖diff β‖ ≠ 0 := by
    have : ‖diff β‖ = edgeLen leaves β e := by rw [edgeLen_def, dist_eq_norm]
    linarith
  rw [hr, unitDir_def, real_inner_smul_left]
  dsimp only [diff]
  field_simp [hnorm_ne]
  ring

/-- Exact derivative formula `fderiv ℝ (fun β' ↦ edgeLen leaves β' e) β τ`. -/
@[simp] theorem fderiv_edgeLen_apply {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} {e : TreeEdge t} (hpos : 0 < edgeLen leaves β e)
    (τ : ConfigSpace t n) :
    fderiv ℝ (fun β' ↦ edgeLen leaves β' e) β τ = edgeGrad leaves β e τ := by
  rw [(hasFDerivAt_edgeLen hpos).fderiv]

/-- Fréchet differentiability of `totalLen leaves` when every edge has positive length. -/
theorem hasFDerivAt_totalLen {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    HasFDerivAt (totalLen leaves) (∑ e : TreeEdge t, edgeGrad leaves β e) β := by
  have heq : totalLen leaves = ∑ e : TreeEdge t, (fun β' ↦ edgeLen leaves β' e) := by
    funext β'; simp [totalLen_def]
  rw [heq]
  exact HasFDerivAt.sum fun e _ ↦ hasFDerivAt_edgeLen (hpos e)

private lemma sum_edgeGrad_eq (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β τ : ConfigSpace t n) :
    ∑ e : TreeEdge t, edgeGrad leaves β e τ =
      ∑ i : InnerVertex t, ⟪uLeft leaves β i + uRight leaves β i + uUp β i, τ i⟫ := by
  have hsplit : ∀ e : TreeEdge t,
      edgeGrad leaves β e τ =
        ⟪unitDir (β e.1) (fullPos leaves β (child e.1 e.2)), τ e.1⟫ +
          match child e.1 e.2 with
          | Sum.inl j => ⟪uUp β j, τ j⟫
          | Sum.inr _ => 0 := by
    rintro ⟨p, b⟩
    simp only [edgeGrad_apply, dFullPos_apply, inner_sub_right]
    cases hch : child p b with
    | inl j =>
      have hu : uUp β j = -unitDir (β p) (β j) := by
        rw [uUp_eq_of_parentInner (parentInner_child_eq_inl hch), unitDir_swap]
      dsimp only
      rw [fullPos_inl, hu, inner_neg_left, sub_eq_add_neg]
    | inr lv => simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ e : TreeEdge t, ⟪unitDir (β e.1) (fullPos leaves β (child e.1 e.2)), τ e.1⟫) =
      ∑ i : InnerVertex t, ⟪uLeft leaves β i + uRight leaves β i, τ i⟫ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fintype.sum_bool, child_false, child_true, uLeft_def, uRight_def, inner_add_left]
    ring
  have h2 : (∑ e : TreeEdge t,
        match child e.1 e.2 with | Sum.inl j => ⟪uUp β j, τ j⟫ | Sum.inr _ => 0) =
      ∑ i : InnerVertex t, ⟪uUp β i, τ i⟫ := by
    have hmatch : ∀ e : TreeEdge t,
        (match child e.1 e.2 with | Sum.inl j => ⟪uUp β j, τ j⟫ | Sum.inr _ => 0) =
          ∑ i : InnerVertex t, if child e.1 e.2 = Sum.inl i then ⟪uUp β i, τ i⟫ else 0 := by
      intro e
      cases hch : child e.1 e.2 with
      | inl j =>
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      | inr _ => simp
    simp_rw [hmatch]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hp : parentInner i with _ | p
    · rw [Finset.sum_eq_zero]
      · have hnone : uUp β i = 0 := by simp [uUp_def, hp]
        simp [hnone]
      · rintro ⟨q, b⟩ _
        split_ifs with hch
        · have hp' := parentInner_child_eq_inl hch
          rw [hp] at hp'; cases hp'
        · rfl
    · obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
      rw [Finset.sum_eq_single (p, b)]
      · simp [hch]
      · rintro ⟨q, b'⟩ _ hne
        split_ifs with hch'
        · obtain ⟨rfl, rfl⟩ := child_eq_iff.1 (hch'.trans hch.symm)
          exact absurd rfl hne
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ (p, b)) hmem
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_add_left]

/-- Gradient formula for `totalLen`:
`∇_τ λ(β) = ∑ i, ⟪u_i^L + u_i^R + u_i^U, τ i⟫`. -/
theorem fderiv_totalLen_apply {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (τ : ConfigSpace t n) :
    fderiv ℝ (totalLen leaves) β τ =
      ∑ i : InnerVertex t, ⟪uLeft leaves β i + uRight leaves β i + uUp β i, τ i⟫ := by
  rw [(hasFDerivAt_totalLen hpos).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact sum_edgeGrad_eq leaves β τ

/-- Fréchet differentiability of `constraintComponent leaves i` when edge lengths are positive. -/
theorem hasFDerivAt_constraintComponent {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (i : InnerVertex t) :
    HasFDerivAt (constraintComponent leaves i)
      (∑ e : TreeEdge t, phiCoef i e • edgeGrad leaves β e) β := by
  have heq : constraintComponent leaves i =
      ∑ e : TreeEdge t, (fun β' ↦ phiCoef i e * edgeLen leaves β' e) := by
    funext β'; simp [constraintComponent_eq_sum_phiCoef]
  rw [heq]
  exact HasFDerivAt.sum fun e _ ↦ (hasFDerivAt_edgeLen (hpos e)).const_mul (phiCoef i e)

/-- Exact directional derivative of `constraintComponent leaves i` in terms of `phiCoef`. -/
theorem fderiv_constraintComponent_apply {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (i : InnerVertex t) (τ : ConfigSpace t n) :
    fderiv ℝ (constraintComponent leaves i) β τ =
      ∑ e : TreeEdge t, phiCoef i e * edgeGrad leaves β e τ := by
  rw [(hasFDerivAt_constraintComponent hpos i).fderiv]
  simp

/-- Path-sum directional derivative of `constraintComponent leaves i`. -/
theorem fderiv_constraintComponent_apply_paths {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (i : InnerVertex t) (τ : ConfigSpace t n) :
    fderiv ℝ (constraintComponent leaves i) β τ =
      (∑ e ∈ leftLeafPath i, edgeGrad leaves β e τ) -
        ∑ e ∈ rightLeafPath i, edgeGrad leaves β e τ := by
  rw [fderiv_constraintComponent_apply hpos i τ, sum_phiCoef_mul]

/-- Fréchet differentiability of `constraintMap leaves` when all edge lengths are positive. -/
theorem differentiableAt_constraintMap {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) :
    DifferentiableAt ℝ (constraintMap leaves) β :=
  differentiableAt_pi.2 fun i ↦ (hasFDerivAt_constraintComponent hpos i).differentiableAt

/-- Directional derivative of the `k`-th component of `constraintMap leaves` matches
`fderiv ℝ (constraintComponent leaves k) β τ`. -/
@[simp] theorem fderiv_constraintMap_apply {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (τ : ConfigSpace t n) (k : InnerVertex t) :
    fderiv ℝ (constraintMap leaves) β τ k = fderiv ℝ (constraintComponent leaves k) β τ := by
  have hpi : HasFDerivAt (constraintMap leaves)
      (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (constraintComponent leaves i) β) β :=
    hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_constraintComponent hpos i).differentiableAt.hasFDerivAt
  rw [hpi.fderiv]
  rfl

private lemma edgeGrad_update_eq (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) (i : InnerVertex t) (v : EuclideanSpace ℝ (Fin n)) (e : TreeEdge t) :
    edgeGrad leaves β e (Function.update 0 i v) =
      (if e = (i, false) then ⟪uLeft leaves β i, v⟫
      else if e = (i, true) then ⟪uRight leaves β i, v⟫
      else if child e.1 e.2 = Sum.inl i then ⟪uUp β i, v⟫
      else 0) := by
  rcases e with ⟨p, b⟩
  simp only [edgeGrad_apply, dFullPos_apply]
  by_cases hp : p = i
  · subst hp
    have hch_ne : child p b ≠ Sum.inl p := fun h ↦
      Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl p b p h)
    cases hch : child p b with
    | inl j =>
      have hne : j ≠ p := fun heq ↦ hch_ne (by simpa [heq] using hch)
      cases b
      · simp only [uLeft_def, ← child_false, hch, Function.update_self,
          Function.update_of_ne hne, Pi.zero_apply, sub_zero, ↓reduceIte]
      · simp only [Prod.mk.injEq, true_and, Bool.true_eq_false, ↓reduceIte, uRight_def,
          ← child_true, hch, Function.update_self, Function.update_of_ne hne, Pi.zero_apply,
          sub_zero]
    | inr lv =>
      cases b
      · simp only [uLeft_def, ← child_false, hch, Function.update_self, sub_zero, ↓reduceIte]
      · simp only [Prod.mk.injEq, true_and, Bool.true_eq_false, ↓reduceIte, uRight_def,
          ← child_true, hch, Function.update_self, sub_zero]
  · have hpi : (p, b) ≠ (i, false) := fun h ↦ hp (Prod.mk.inj h).1
    have hpi' : (p, b) ≠ (i, true) := fun h ↦ hp (Prod.mk.inj h).1
    simp only [hpi, hpi', ↓reduceIte, Function.update_of_ne hp]
    cases hch : child p b with
    | inl j =>
      by_cases hji : j = i
      · subst hji
        have hu : uUp β j = -unitDir (β p) (β j) := by
          rw [uUp_eq_of_parentInner (parentInner_child_eq_inl hch), unitDir_swap]
        simp [hu, fullPos_inl, inner_neg_right, inner_neg_left]
      · simp [hji]
    | inr lv => simp

/-- Directional derivative of `constraintComponent leaves k` along `Function.update 0 i v` when
`i = .root`. -/
theorem fderiv_constraintComponent_update_root {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n}
    (hpos : ∀ e : TreeEdge (.node () l r), 0 < edgeLen leaves β e)
    (k : InnerVertex (.node () l r)) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (constraintComponent leaves k) β (Function.update 0 .root v) =
      phiCoef k (.root, false) * ⟪uLeft leaves β .root, v⟫ +
        phiCoef k (.root, true) * ⟪uRight leaves β .root, v⟫ := by
  rw [fderiv_constraintComponent_apply hpos k]
  simp_rw [edgeGrad_update_eq]
  have hsplit : ∀ e : TreeEdge (.node () l r),
      phiCoef k e *
        (if e = (.root, false) then ⟪uLeft leaves β .root, v⟫
        else if e = (.root, true) then ⟪uRight leaves β .root, v⟫
        else if child e.1 e.2 = Sum.inl .root then ⟪uUp β .root, v⟫
        else 0) =
      (if e = (.root, false) then phiCoef k (.root, false) * ⟪uLeft leaves β .root, v⟫ else 0) +
        (if e = (.root, true) then phiCoef k (.root, true) * ⟪uRight leaves β .root, v⟫
        else 0) := by
    intro e
    have hnr : child e.1 e.2 ≠ Sum.inl (.root : InnerVertex (.node () l r)) := by
      rw [← rootVertex_node l r]; exact child_ne_rootVertex e.1 e.2
    simp only [hnr, ↓reduceIte]
    by_cases h1 : e = (.root, false)
    · subst h1; simp
    · by_cases h2 : e = (.root, true)
      · subst h2; simp
      · simp [h1, h2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- Directional derivative of `constraintComponent leaves k` along `Function.update 0 i v` when
`parentInner i = some p` and `child p b = Sum.inl i`. -/
theorem fderiv_constraintComponent_update_parentInner
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {i p : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl i) (k : InnerVertex t)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (constraintComponent leaves k) β (Function.update 0 i v) =
      phiCoef k (i, false) * ⟪uLeft leaves β i, v⟫ +
        phiCoef k (i, true) * ⟪uRight leaves β i, v⟫ +
        phiCoef k (p, b) * ⟪uUp β i, v⟫ := by
  rw [fderiv_constraintComponent_apply hpos k]
  simp_rw [edgeGrad_update_eq]
  have hsplit : ∀ e : TreeEdge t,
      phiCoef k e *
        (if e = (i, false) then ⟪uLeft leaves β i, v⟫
        else if e = (i, true) then ⟪uRight leaves β i, v⟫
        else if child e.1 e.2 = Sum.inl i then ⟪uUp β i, v⟫
        else 0) =
      (if e = (i, false) then phiCoef k (i, false) * ⟪uLeft leaves β i, v⟫ else 0) +
        (if e = (i, true) then phiCoef k (i, true) * ⟪uRight leaves β i, v⟫ else 0) +
        (if e = (p, b) then phiCoef k (p, b) * ⟪uUp β i, v⟫ else 0) := by
    intro e
    by_cases h1 : e = (i, false)
    · subst h1
      have h3 : (i, false) ≠ (p, b) := fun heq ↦ by
        obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
        subst heq1
        exact Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl i false i hch)
      simp [h3]
    · by_cases h2 : e = (i, true)
      · subst h2
        have h3 : (i, true) ≠ (p, b) := fun heq ↦ by
          obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
          subst heq1
          exact Nat.lt_irrefl _ (innerDepth_lt_of_child_eq_inl i true i hch)
        simp [h3]
      · by_cases h3 : e = (p, b)
        · subst h3; simp [h1, h2, hch]
        · have hne_ch : child e.1 e.2 ≠ Sum.inl i := fun hch' ↦ by
            obtain ⟨rfl, rfl⟩ := child_eq_iff.1 (hch'.trans hch.symm)
            exact h3 rfl
          simp [h1, h2, h3, hne_ch]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

private lemma phiCoef_eq_zero_of_innerDepth_le {t : BinaryTree Unit} {k p : InnerVertex t}
    (hle : innerDepth p ≤ innerDepth k) (hne : k ≠ p) (b : Bool) :
    phiCoef k (p, b) = 0 := by
  refine phiCoef_eq_zero_of_not_mem ?_ ?_
  · rw [leftLeafPath_def, Finset.mem_insert]
    rintro (h | h)
    · exact hne (Prod.mk.inj h).1.symm
    · rw [← child_false] at h
      cases hch : child k false with
      | inr _ => rw [hch] at h; simp at h
      | inl j =>
        rw [hch] at h
        have hlt := innerDepth_lt_of_child_eq_inl k false j hch
        have hle' := leftLeafPathEdges_innerDepth_le h j rfl
        dsimp only at hle'; omega
  · rw [rightLeafPath_def, Finset.mem_insert]
    rintro (h | h)
    · exact hne (Prod.mk.inj h).1.symm
    · rw [← child_true] at h
      cases hch : child k true with
      | inr _ => rw [hch] at h; simp at h
      | inl j =>
        rw [hch] at h
        have hlt := innerDepth_lt_of_child_eq_inl k true j hch
        have hle' := leftLeafPathEdges_innerDepth_le h j rfl
        dsimp only at hle'; omega

/-- Upper-triangular vanishing: if `innerDepth i ≤ innerDepth k` and `k ≠ i`, moving vertex `i`
does not change the `k`-th constraint to first order. -/
theorem fderiv_constraintComponent_update_of_innerDepth_le
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    {i k : InnerVertex t} (hle : innerDepth i ≤ innerDepth k) (hne : k ≠ i)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (constraintComponent leaves k) β (Function.update 0 i v) = 0 := by
  rcases hp : parentInner i with _ | p
  · cases t with
    | nil => exact nomatch i
    | node u l r =>
      cases u
      have hi : i = .root := innerVertex_eq_root_of_parentInner_none hp
      subst hi
      rw [fderiv_constraintComponent_update_root hpos k v,
        phiCoef_ne_root_false hne, phiCoef_ne_true hne]
      simp
  · obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
    have hlt_p : innerDepth p < innerDepth k :=
      lt_of_lt_of_le (innerDepth_lt_of_child_eq_inl p b i hch) hle
    have hne_pk : k ≠ p := fun heq ↦ hlt_p.ne (heq ▸ rfl)
    rw [fderiv_constraintComponent_update_parentInner hpos hch k v,
      phiCoef_eq_zero_of_innerDepth_le hle hne false,
      phiCoef_eq_zero_of_innerDepth_le hle hne true,
      phiCoef_eq_zero_of_innerDepth_le hlt_p.le hne_pk b]
    simp

/-- Diagonal derivative of `constraintComponent leaves i` along `Function.update 0 i v`:
`⟪u_i^L - u_i^R, v⟫`. -/
theorem fderiv_constraintComponent_update_same
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (i : InnerVertex t) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (constraintComponent leaves i) β (Function.update 0 i v) =
      ⟪uLeft leaves β i - uRight leaves β i, v⟫ := by
  rcases hp : parentInner i with _ | p
  · cases t with
    | nil => exact nomatch i
    | node u l r =>
      cases u
      have hi : i = .root := innerVertex_eq_root_of_parentInner_none hp
      subst hi
      rw [fderiv_constraintComponent_update_root hpos .root v,
        phiCoef_root_false, phiCoef_self_true, inner_sub_left]
      ring
  · obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
    have hlt_p : innerDepth p < innerDepth i := innerDepth_lt_of_child_eq_inl p b i hch
    have hne_pi : i ≠ p := fun heq ↦ hlt_p.ne (heq ▸ rfl)
    rw [fderiv_constraintComponent_update_parentInner hpos hch i v,
      phiCoef_eq_zero_of_innerDepth_le hlt_p.le hne_pi b, zero_mul, add_zero,
      phiCoef_eq_one_of_mem_left (by rw [leftLeafPath_def]; exact Finset.mem_insert_self _ _),
      phiCoef_self_true, inner_sub_left]
    ring

end Derivatives

/-! ### 2. Surjectivity of `DF(β)`, Tangent Space Identification, and Curves -/

section TangentSpaceTheory

variable {t : BinaryTree Unit} {n : ℕ}

/-- At any regular configuration `β`, the Jacobian `fderiv ℝ (constraintMap leaves) β` is
surjective onto `InnerVertex t → ℝ`. -/
theorem surjective_fderiv_constraintMap_of_isRegular
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hreg : IsRegular leaves β) :
    Function.Surjective (fderiv ℝ (constraintMap leaves) β) := by
  obtain ⟨_, hpos, hdir⟩ := (isRegular_iff leaves β).1 hreg
  let maxD : ℕ := (Finset.univ : Finset (InnerVertex t)).sup innerDepth + 1
  have hlt_maxD : ∀ k : InnerVertex t, innerDepth k < maxD := fun k ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := innerDepth) (Finset.mem_univ k))
  have hind : ∀ d : ℕ, ∀ y : InnerVertex t → ℝ,
      ∃ τ : ConfigSpace t n,
        ∀ k : InnerVertex t, maxD - d ≤ innerDepth k →
          fderiv ℝ (constraintMap leaves) β τ k = y k := by
    intro d
    induction d with
    | zero =>
      intro y
      refine ⟨0, fun k hk ↦ ?_⟩
      exfalso; have := hlt_maxD k; omega
    | succ d ih =>
      intro y
      obtain ⟨τ₀, hτ₀⟩ := ih y
      let m : ℕ := maxD - (d + 1)
      let S : Finset (InnerVertex t) := Finset.univ.filter fun k ↦ innerDepth k = m
      let step : InnerVertex t → ConfigSpace t n := fun i ↦
        let w := uLeft leaves β i - uRight leaves β i
        let c := (y i - fderiv ℝ (constraintMap leaves) β τ₀ i) / ‖w‖ ^ 2
        Function.update 0 i (c • w)
      let τ : ConfigSpace t n := τ₀ + ∑ i ∈ S, step i
      refine ⟨τ, fun k hk ↦ ?_⟩
      have hlin : fderiv ℝ (constraintMap leaves) β τ k =
          fderiv ℝ (constraintMap leaves) β τ₀ k +
            ∑ i ∈ S, fderiv ℝ (constraintMap leaves) β (step i) k := by
        simp only [τ, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
      rw [hlin]
      by_cases hkm : innerDepth k = m
      · have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hkm⟩
        have hsum : ∑ i ∈ S, fderiv ℝ (constraintMap leaves) β (step i) k =
            fderiv ℝ (constraintMap leaves) β (step k) k := by
          refine Finset.sum_eq_single k (fun i hi hne ↦ ?_) (fun hk' ↦ absurd hkS hk')
          have him : innerDepth i = m := (Finset.mem_filter.1 hi).2
          rw [fderiv_constraintMap_apply hpos]
          exact fderiv_constraintComponent_update_of_innerDepth_le hpos
            (by omega) hne.symm _
        rw [hsum, fderiv_constraintMap_apply hpos (step k) k]
        dsimp only [step]
        rw [fderiv_constraintComponent_update_same hpos k]
        set w := uLeft leaves β k - uRight leaves β k
        have hw_ne : w ≠ 0 := sub_ne_zero.2 (hdir k)
        have hwnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw_ne)
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hwnorm]
        ring
      · have hk_gt : maxD - d ≤ innerDepth k := by omega
        have hsum0 : ∑ i ∈ S, fderiv ℝ (constraintMap leaves) β (step i) k = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have him : innerDepth i = m := (Finset.mem_filter.1 hi).2
          have hne : k ≠ i := fun heq ↦ hkm (heq ▸ him)
          rw [fderiv_constraintMap_apply hpos]
          exact fderiv_constraintComponent_update_of_innerDepth_le hpos (by omega) hne _
        rw [hsum0, add_zero]
        exact hτ₀ k hk_gt
  intro y
  obtain ⟨τ, hτ⟩ := hind maxD y
  refine ⟨τ, funext fun k ↦ hτ k (by simp)⟩

/-- Tangent space `T_β Ω(H) = ker DF(β)` of `feasibleSet leaves` at `β`. -/
noncomputable def tangentSpace (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : Submodule ℝ (ConfigSpace t n) :=
  LinearMap.ker (fderiv ℝ (constraintMap leaves) β).toLinearMap

/-- Definitional unfolding of `tangentSpace`. -/
theorem tangentSpace_def (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) :
    tangentSpace leaves β = LinearMap.ker (fderiv ℝ (constraintMap leaves) β).toLinearMap := rfl

/-- Membership characterization for `tangentSpace`. -/
@[simp] theorem mem_tangentSpace_iff {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β τ : ConfigSpace t n} :
    τ ∈ tangentSpace leaves β ↔ fderiv ℝ (constraintMap leaves) β τ = 0 := Iff.rfl

/-- Componentwise characterization of `tangentSpace` at a point with positive edge lengths. -/
theorem mem_tangentSpace_iff_components {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (τ : ConfigSpace t n) :
    τ ∈ tangentSpace leaves β ↔
      ∀ k : InnerVertex t, fderiv ℝ (constraintComponent leaves k) β τ = 0 := by
  rw [mem_tangentSpace_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Pi.zero_apply, fderiv_constraintMap_apply hpos]

private lemma isRegular_one_le_dim_of_node {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β) : 1 ≤ n := by
  obtain ⟨_, hpos, _⟩ := (isRegular_iff leaves β).1 hreg
  have hne : β .root ≠ fullPos leaves β (leftChild .root) := dist_pos.1 (hpos (.root, false))
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  exact hne (by ext i; exact Fin.elim0 i)

private lemma finrank_configSpace (t : BinaryTree Unit) (n : ℕ) :
    Module.finrank ℝ (ConfigSpace t n) = Fintype.card (InnerVertex t) * n := by
  rw [Module.finrank_pi_fintype]
  simp

private lemma finrank_paramSpace (t : BinaryTree Unit) (n : ℕ) :
    Module.finrank ℝ (ParamSpace t n) = Fintype.card (InnerVertex t) * (n - 1) :=
  finrank_euclideanSpace_fin

/-- Dimension formula `dim T_β Ω(H) = n_v * (n - 1)` at any regular configuration `β`. -/
theorem finrank_tangentSpace {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hreg : IsRegular leaves β) :
    Module.finrank ℝ (tangentSpace leaves β) = Fintype.card (InnerVertex t) * (n - 1) := by
  have hsurj := surjective_fderiv_constraintMap_of_isRegular hreg
  have hrank := (fderiv ℝ (constraintMap leaves) β).toLinearMap.finrank_range_add_finrank_ker
  have hrange : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (constraintMap leaves) β).toLinearMap) =
      Fintype.card (InnerVertex t) := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi_fintype]
    simp
  rw [← tangentSpace_def, finrank_configSpace, hrange] at hrank
  cases t with
  | nil =>
    rw [card_innerVertex, BinaryTree.numNodes] at hrank ⊢
    omega
  | node u l r =>
    cases u
    have hn : 1 ≤ n := isRegular_one_le_dim_of_node hreg
    have hmul : Fintype.card (InnerVertex (.node () l r)) * (n - 1) +
        Fintype.card (InnerVertex (.node () l r)) =
        Fintype.card (InnerVertex (.node () l r)) * n := by
      have h1 : n - 1 + 1 = n := by omega
      calc Fintype.card (InnerVertex (.node () l r)) * (n - 1) +
            Fintype.card (InnerVertex (.node () l r))
        _ = Fintype.card (InnerVertex (.node () l r)) * (n - 1 + 1) := by ring
        _ = Fintype.card (InnerVertex (.node () l r)) * n := by rw [h1]
    linarith

/-- At any regular point `β₀` with local parametrization `(U, u₀, σ)`, the analytic tangent space
`tangentSpace leaves β₀ = ker DF(β₀)` coincides with `range (fderiv ℝ σ u₀)`. -/
theorem tangentSpace_eq_range_fderiv
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₀ : ConfigSpace t n}
    {U : Set (ParamSpace t n)} {u₀ : ParamSpace t n} {σ : ParamSpace t n → ConfigSpace t n}
    (hreg : IsRegular leaves β₀)
    (hparam : IsRegularParametrization leaves β₀ U u₀ σ) :
    LinearMap.range (fderiv ℝ σ u₀).toLinearMap = tangentSpace leaves β₀ := by
  rcases (isRegularParametrization_iff _ _ _ _ _).1 hparam with
    ⟨hUo, hu₀, hσu₀, hsub, _, _, hcont, _, _, hfd_inj⟩
  have hzero : constraintMap leaves ∘ σ =ᶠ[𝓝 u₀] 0 := by
    refine Filter.eventually_of_mem (hUo.mem_nhds hu₀) fun u hu ↦ ?_
    exact (mem_feasibleSet_iff_constraintMap_eq_zero leaves (σ u)).1 (hsub ⟨u, hu, rfl⟩)
  have hcomp_deriv : fderiv ℝ (constraintMap leaves ∘ σ) u₀ = 0 := by
    rw [hzero.fderiv_eq]; exact fderiv_const_apply 0
  have hdiffσ : DifferentiableAt ℝ σ u₀ :=
    ((hcont.differentiableOn (by simp)) u₀ hu₀).differentiableAt (hUo.mem_nhds hu₀)
  have hdiffF : DifferentiableAt ℝ (constraintMap leaves) β₀ :=
    differentiableAt_constraintMap ((isRegular_iff leaves β₀).1 hreg).2.1
  have hchain : fderiv ℝ (constraintMap leaves ∘ σ) u₀ =
      (fderiv ℝ (constraintMap leaves) β₀).comp (fderiv ℝ σ u₀) := by
    rw [← hσu₀]; exact fderiv_comp u₀ (hσu₀ ▸ hdiffF) hdiffσ
  have hle : LinearMap.range (fderiv ℝ σ u₀).toLinearMap ≤ tangentSpace leaves β₀ := by
    rintro _ ⟨v, rfl⟩
    rw [mem_tangentSpace_iff]
    have h0 := congrArg (fun L : ParamSpace t n →L[ℝ] (InnerVertex t → ℝ) ↦ L v)
      (hchain.symm.trans hcomp_deriv)
    simpa [ContinuousLinearMap.comp_apply] using h0
  have hfin_range : Module.finrank ℝ (LinearMap.range (fderiv ℝ σ u₀).toLinearMap) =
      Fintype.card (InnerVertex t) * (n - 1) := by
    have hinj : Function.Injective (fderiv ℝ σ u₀).toLinearMap := hfd_inj u₀ hu₀
    rw [LinearMap.finrank_range_of_inj hinj, finrank_paramSpace]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_range.trans (finrank_tangentSpace hreg).symm)

/-- Every vector `τ ∈ tangentSpace leaves β` at a regular point `β` is the velocity at `s = 0`
of a smooth curve `γ : ℝ → ConfigSpace t n` remaining in `feasibleSet leaves` on `(-ε, ε)`. -/
theorem exists_curve_of_mem_tangentSpace
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hreg : IsRegular leaves β) {τ : ConfigSpace t n} (hτ : τ ∈ tangentSpace leaves β) :
    ∃ γ : ℝ → ConfigSpace t n,
      (∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo (-ε) ε, γ s ∈ feasibleSet leaves) ∧
      γ 0 = β ∧ HasDerivAt γ τ 0 := by
  obtain ⟨U, u₀, σ, hparam⟩ := propParametrization leaves β hreg
  have hrange := tangentSpace_eq_range_fderiv hreg hparam
  rw [← hrange, LinearMap.mem_range] at hτ
  rcases hτ with ⟨v, hv⟩
  rcases (isRegularParametrization_iff _ _ _ _ _).1 hparam with
    ⟨hUo, hu₀, hσu₀, hsub, _, _, hcont, _, _, _⟩
  let φ : ℝ → ParamSpace t n := fun s ↦ u₀ + s • v
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hopen_pre : IsOpen (φ ⁻¹' U) := hUo.preimage hφ_cont
  have h0_mem : (0 : ℝ) ∈ φ ⁻¹' U := by simp [φ, hu₀]
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 hopen_pre 0 h0_mem
  refine ⟨σ ∘ φ, ⟨ε, hε_pos, fun s hs ↦ hsub ⟨φ s, hε_sub ?_, rfl⟩⟩, by simp [φ, hσu₀], ?_⟩
  · simpa [Real.dist_eq, abs_lt] using hs
  · have hdiffσ : HasFDerivAt σ (fderiv ℝ σ u₀) (φ 0) := by
      simpa [φ] using (((hcont.differentiableOn (by simp)) u₀ hu₀).differentiableAt
        (hUo.mem_nhds hu₀)).hasFDerivAt
    have hdiffφ : HasDerivAt φ v 0 := by
      simpa [φ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u₀
    have hderiv := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiffσ hdiffφ
    have hτ_eq : (fderiv ℝ σ u₀) v = τ := hv
    rwa [hτ_eq] at hderiv

end TangentSpaceTheory

end Papers.arxiv_2408_11385

