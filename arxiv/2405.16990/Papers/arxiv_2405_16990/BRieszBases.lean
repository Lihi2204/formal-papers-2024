module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Firouzi Parizi, A. Alijani, M. A.
   Dehghan, "Biframes and some of their properties", arXiv:2405.16990,
   https://arxiv.org/abs/2405.16990, DOI: https://doi.org/10.1186/s13660-022-02844-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16990.BiframeOperator

import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# B-Riesz Bases, Orthonormal-Basis Biframe Classes, and Equivalence Partition

Formalization of Section 6 of `arXiv:2405.16990` together with the authors' Corrigendum:
orthonormal-basis biframe classes `[e]`, their representation via bounded-below positive operators
`B^+_{b.b.}(H)`, uniqueness of the generating orthonormal basis on a complex Hilbert space,
b-Riesz bases, the four-way characterization theorem, the Corrigendum coincidence of b-Riesz bases
and Riesz bases on complex Hilbert spaces, the induced equivalence relation and partition of
b-Riesz bases, comparison with pair-frame orthonormal-basis classes `[e]'`, and characterizations of
biframes and Parseval biframes when one constituent family is a b-Riesz basis.

## Main declarations

- Orthonormal-basis biframe classes & b-Riesz bases (`Papers.arxiv_2405_16990`):
  `biframeClass`, `mem_biframeClass_iff`, `proposition_48`, `proposition_49`, `IsBRieszBasis`,
  `isBRieszBasis_iff`, `theorem_73_tfae`, `theorem_73_i_iff_ii`, `theorem_73_i_iff_iii`,
  `theorem_73_i_iff_iv`, `theorem_73_ii_iff_iii`, `theorem_73_ii_iff_iv`,
  `theorem_73_iii_iff_iv`, `proposition_6_8_corrigendum`.
- Equivalence relation & partition: `biframeRel`, `biframeRel_refl_of_isBRieszBasis`,
  `biframeRel_symm`, `biframeRel_trans`, `biframeSetoid`, `biframeClass_pairwiseDisjoint`,
  `iUnion_biframeClass_eq`.
- Pair-frame comparison: `pairFrameClass`, `mem_pairFrameClass_iff`, `IsPairFrameONB`,
  `isPairFrameONB_iff`, `proposition_53`.
- Biframes with a b-Riesz basis constituent: `proposition_57`, `theorem_59`, `corollary_61`,
  `corollary_62_dual`, `corollary_62_canonicalDual`, `corollary_62_biorthogonal`.

## Source correspondence

From `main.tex` (`arXiv:2405.16990`):

- Section 6 (`main.tex:608-692`): `biframeClass`, `proposition_48`, `proposition_49`,
  `IsBRieszBasis`,
  `theorem_73_tfae`, `biframeRel`, `biframeSetoid`, `biframeClass_pairwiseDisjoint`,
  `iUnion_biframeClass_eq`.
- Section 6 (`main.tex:694-714`): `pairFrameClass`,
  `IsPairFrameONB`, `proposition_53`.
- Section 6 (`main.tex:765-847`):
  `proposition_57`, `theorem_59`, `corollary_61`, `corollary_62_dual`,
  `corollary_62_canonicalDual`, `corollary_62_biorthogonal`.
- Corrigendum (`main.tex:947-953`, Proposition 6.8): `proposition_6_8_corrigendum`.

## Formalization Notes

Follows the authors' Corrigendum (`main.tex:947-953`, Proposition 6.8), which retracts the
false non-b-Riesz Riesz-basis claim of Example 6.6(i) and proves that every
Riesz basis on a complex Hilbert space is a b-Riesz basis (`proposition_6_8_corrigendum`).
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2405_16990

/-! ### Orthonormal-basis biframe classes `[e]` and b-Riesz bases -/

section BiframeClassDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The biframe class `[e]` of an orthonormal basis `e : HilbertBasis ι 𝕜 H`, consisting of all
families `f : ι → H` such that `(e, f)` is a biframe. -/
def biframeClass (e : HilbertBasis ι 𝕜 H) : Set (ι → H) :=
  {f | IsBiframe 𝕜 e f}

/-- Definitional equation for `biframeClass`. -/
theorem biframeClass_def (e : HilbertBasis ι 𝕜 H) :
    biframeClass e = {f | IsBiframe 𝕜 e f} := by rfl

/-- Membership characterization for `biframeClass`. -/
@[simp, grind =]
theorem mem_biframeClass_iff {e : HilbertBasis ι 𝕜 H} {f : ι → H} :
    f ∈ biframeClass e ↔ IsBiframe 𝕜 e f := Iff.rfl

variable (𝕜) in
/-- A family `f : ι → H` is a b-Riesz basis if there exists an orthonormal basis
`e : HilbertBasis ι 𝕜 H` such that `f ∈ biframeClass e`. -/
def IsBRieszBasis (f : ι → H) : Prop :=
  ∃ e : HilbertBasis ι 𝕜 H, f ∈ biframeClass e

variable (𝕜) in
/-- Definitional equation for `IsBRieszBasis`. -/
theorem isBRieszBasis_def (f : ι → H) :
    IsBRieszBasis 𝕜 f = ∃ e : HilbertBasis ι 𝕜 H, f ∈ biframeClass e := by rfl

/-- Characterization of `IsBRieszBasis`. -/
@[simp, grind =]
theorem isBRieszBasis_iff {f : ι → H} :
    IsBRieszBasis 𝕜 f ↔ ∃ e : HilbertBasis ι 𝕜 H, f ∈ biframeClass e := Iff.rfl

end BiframeClassDefs

/-! ### Complex Hilbert space characterization and uniqueness of generating ONB -/

section ComplexBRiesz

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma clm_eq_of_eq_on_hilbertBasis {𝕜' H' ι' : Type*} [RCLike 𝕜']
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜' H']
    (e : HilbertBasis ι' 𝕜' H') {T₁ T₂ : H' →L[𝕜'] H'}
    (h : ∀ k : ι', T₁ (e k) = T₂ (e k)) : T₁ = T₂ := by
  ext x
  have h1 := (T₁.hasSum (e.hasSum_repr x)).congr_fun fun k ↦ by rw [map_smul, h k]
  have h2 := (T₂.hasSum (e.hasSum_repr x)).congr_fun fun k ↦ (map_smul T₂ (e.repr x k) (e k)).symm
  exact h1.unique h2

private lemma adjoint_ringInverse_of_isPosBoundedBelow {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {U : H' →L[ℂ] H'}
    (hU : IsPosBoundedBelow U) : (Ring.inverse U).adjoint = Ring.inverse U := by
  have hU_unit : IsUnit U := (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit
  have hadj_u : U.adjoint = U := hU.isPositive.isSelfAdjoint.adjoint_eq
  have hmul : U * (Ring.inverse U).adjoint = 1 := by
    have h1 := congrArg ContinuousLinearMap.adjoint (Ring.inverse_mul_cancel U hU_unit)
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hadj_u,
      ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
      ← ContinuousLinearMap.mul_def] at h1
    exact h1
  calc (Ring.inverse U).adjoint
      = (Ring.inverse U * U) * (Ring.inverse U).adjoint := by
          rw [Ring.inverse_mul_cancel U hU_unit, one_mul]
    _ = Ring.inverse U * (U * (Ring.inverse U).adjoint) := mul_assoc _ _ _
    _ = Ring.inverse U := by rw [hmul, mul_one]

private lemma isPosBoundedBelow_ringInverse {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {U : H' →L[ℂ] H'}
    (hU : IsPosBoundedBelow U) : IsPosBoundedBelow (Ring.inverse U) := by
  have hU_unit : IsUnit U := (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit
  have hinv_unit : IsUnit (Ring.inverse U) := by
    obtain ⟨u, hu⟩ := hU_unit
    rw [← hu, Ring.inverse_unit]
    exact u⁻¹.isUnit
  have hinv_pos : (Ring.inverse U).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    set y : H' := Ring.inverse U x
    have hUy : U y = x := DFunLike.congr_fun (Ring.mul_inverse_cancel U hU_unit) x
    have hinner : ⟪y, x⟫_ℂ = ⟪U y, y⟫_ℂ := by
      rw [← hUy, ← ContinuousLinearMap.adjoint_inner_left,
        hU.isPositive.isSelfAdjoint.adjoint_eq]
    rw [hinner]
    exact (ContinuousLinearMap.isPositive_iff_complex U).mp hU.isPositive y
  exact isPosBoundedBelow_iff_isStrictlyPositive.mpr
    (hinv_unit.isStrictlyPositive (ContinuousLinearMap.nonneg_iff_isPositive.mpr hinv_pos))

/-- On a complex Hilbert space, `f ∈ biframeClass e` if and only if `f k = U (e k)` for some
bounded-below positive operator `U ∈ B^+_{b.b.}(H)`. -/
theorem proposition_48 (e : HilbertBasis ι ℂ H) {f : ι → H} :
    f ∈ biframeClass e ↔
      ∃ U : H →L[ℂ] H, IsPosBoundedBelow U ∧ ∀ k : ι, f k = U (e k) := by
  classical
  refine ⟨fun hf ↦ ?_, fun ⟨U, hU, hfe⟩ ↦ ?_⟩
  · have h : IsBiframe ℂ e f := mem_biframeClass_iff.mp hf
    refine ⟨h.biframeOp, h.isPosBoundedBelow_biframeOp, fun k ↦ ?_⟩
    have hs := h.hasSum_biframeOp (e k)
    have hcoeff : ∀ i : ι, ⟪e i, e k⟫_ℂ • f i = if i = k then f k else 0 := fun i ↦ by
      by_cases hik : i = k
      · subst hik
        simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    have hs' : HasSum (fun i : ι ↦ if i = k then f k else 0) (h.biframeOp (e k)) :=
      hs.congr_fun fun i ↦ (hcoeff i).symm
    exact (hasSum_ite_eq k (f k)).unique hs'
  · refine mem_biframeClass_iff.mpr (theorem_32.mpr ⟨U, hU, fun x ↦ ?_⟩)
    refine (U.hasSum (e.hasSum_repr x)).congr_fun fun k ↦ ?_
    rw [map_smul, e.repr_apply_apply, ← hfe k]

/-- Uniqueness of the generating orthonormal basis on a complex Hilbert space: if `f` lies in
both `biframeClass e` and `biframeClass δ`, then `e = δ`. -/
theorem proposition_49 (e δ : HilbertBasis ι ℂ H) {f : ι → H}
    (he : f ∈ biframeClass e) (hδ : f ∈ biframeClass δ) : e = δ := by
  obtain ⟨U, hU, hUe⟩ := (proposition_48 e).mp he
  obtain ⟨V, hV, hVδ⟩ := (proposition_48 δ).mp hδ
  have hsum_UU : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_ℂ • f k) ((U ∘L U) x) := fun x ↦ by
    have hs := U.hasSum (e.hasSum_repr (U x))
    refine hs.congr_fun fun k ↦ ?_
    rw [map_smul, e.repr_apply_apply, hUe k, ← hU.isPositive.isSelfAdjoint.adjoint_eq,
      ContinuousLinearMap.adjoint_inner_left, hU.isPositive.isSelfAdjoint.adjoint_eq]
  have hsum_VV : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_ℂ • f k) ((V ∘L V) x) := fun x ↦ by
    have hs := V.hasSum (δ.hasSum_repr (V x))
    refine hs.congr_fun fun k ↦ ?_
    rw [map_smul, δ.repr_apply_apply, hVδ k, ← hV.isPositive.isSelfAdjoint.adjoint_eq,
      ContinuousLinearMap.adjoint_inner_left, hV.isPositive.isSelfAdjoint.adjoint_eq]
  have hsq : U ∘L U = V ∘L V := by
    ext x
    exact (hsum_UU x).unique (hsum_VV x)
  have hU_nonneg : (0 : H →L[ℂ] H) ≤ U :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hU.isPositive
  have hV_nonneg : (0 : H →L[ℂ] H) ≤ V :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hV.isPositive
  have hS_nonneg : (0 : H →L[ℂ] H) ≤ U ∘L U := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have hinner : ⟪(U ∘L U) x, x⟫_ℂ = ⟪U x, U x⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
        hU.isPositive.isSelfAdjoint.adjoint_eq]
    rw [hinner, inner_self_eq_norm_sq]
    simp
  have hU_sqrt : U = CFC.sqrt (U ∘L U) :=
    (ContinuousLinearMap.eq_cfcSqrt_iff hS_nonneg).mpr ⟨hU_nonneg, rfl⟩
  have hV_sqrt : V = CFC.sqrt (U ∘L U) :=
    (ContinuousLinearMap.eq_cfcSqrt_iff hS_nonneg).mpr ⟨hV_nonneg, hsq.symm⟩
  have hUV : U = V := hU_sqrt.trans hV_sqrt.symm
  have hU_inj : Function.Injective U :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp
      (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit).1
  refine DFunLike.ext e δ fun k ↦ hU_inj ?_
  rw [← hUe k, hVδ k, hUV]

/-- Four-way characterization (`List.TFAE`) of b-Riesz bases on a complex Hilbert space. -/
theorem theorem_73_tfae (f : ι → H) :
    [ IsBRieszBasis ℂ f,
      ∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e,
      ∃ (e : HilbertBasis ι ℂ H) (U : H →L[ℂ] H),
        IsPosBoundedBelow U ∧ ∀ k : ι, f k = U (e k),
      ∃! e : HilbertBasis ι ℂ H, f ∈ biframeClass e ].TFAE := by
  tfae_have 1 → 2 := isBRieszBasis_iff.mp
  tfae_have 2 → 3 := fun ⟨e, he⟩ ↦ ⟨e, (proposition_48 e).mp he⟩
  tfae_have 3 → 4 := fun ⟨e, U, hU, hfe⟩ ↦
    ⟨e, (proposition_48 e).mpr ⟨U, hU, hfe⟩, fun δ hδ ↦
      proposition_49 δ e hδ ((proposition_48 e).mpr ⟨U, hU, hfe⟩)⟩
  tfae_have 4 → 1 := fun ⟨e, he, _⟩ ↦ isBRieszBasis_iff.mpr ⟨e, he⟩
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of `theorem_73`. -/
theorem theorem_73_i_iff_ii (f : ι → H) :
    IsBRieszBasis ℂ f ↔ ∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e :=
  (theorem_73_tfae f).out 1 2

/-- Equivalence `(i) ↔ (iii)` of `theorem_73`. -/
theorem theorem_73_i_iff_iii (f : ι → H) :
    IsBRieszBasis ℂ f ↔
      ∃ (e : HilbertBasis ι ℂ H) (U : H →L[ℂ] H),
        IsPosBoundedBelow U ∧ ∀ k : ι, f k = U (e k) :=
  (theorem_73_tfae f).out 1 3

/-- Equivalence `(i) ↔ (iv)` of `theorem_73`. -/
theorem theorem_73_i_iff_iv (f : ι → H) :
    IsBRieszBasis ℂ f ↔ ∃! e : HilbertBasis ι ℂ H, f ∈ biframeClass e :=
  (theorem_73_tfae f).out 1 4

/-- Equivalence `(ii) ↔ (iii)` of `theorem_73`. -/
theorem theorem_73_ii_iff_iii (f : ι → H) :
    (∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e) ↔
      ∃ (e : HilbertBasis ι ℂ H) (U : H →L[ℂ] H),
        IsPosBoundedBelow U ∧ ∀ k : ι, f k = U (e k) :=
  (theorem_73_tfae f).out 2 3

/-- Equivalence `(ii) ↔ (iv)` of `theorem_73`. -/
theorem theorem_73_ii_iff_iv (f : ι → H) :
    (∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e) ↔
      ∃! e : HilbertBasis ι ℂ H, f ∈ biframeClass e :=
  (theorem_73_tfae f).out 2 4

/-- Equivalence `(iii) ↔ (iv)` of `theorem_73`. -/
theorem theorem_73_iii_iff_iv (f : ι → H) :
    (∃ (e : HilbertBasis ι ℂ H) (U : H →L[ℂ] H),
        IsPosBoundedBelow U ∧ ∀ k : ι, f k = U (e k)) ↔
      ∃! e : HilbertBasis ι ℂ H, f ∈ biframeClass e :=
  (theorem_73_tfae f).out 3 4

/-- Corrigendum Proposition 6.8: on a complex Hilbert space, a family `f : ι → H` is a b-Riesz
basis if and only if it is a Riesz basis. -/
theorem proposition_6_8_corrigendum {f : ι → H} :
    IsBRieszBasis ℂ f ↔ ∃ A B : ℝ, IsRieszBasis ℂ f A B := by
  refine ⟨fun hf ↦ ?_, fun ⟨A, B, hf⟩ ↦ ?_⟩
  · obtain ⟨e, he⟩ := isBRieszBasis_iff.mp hf
    exact (theorem_39 (mem_biframeClass_iff.mp he)).mp ⟨1, 1, e.isRieszBasis⟩
  · obtain ⟨e, U, hU_sp, hfe⟩ := exists_hilbertBasis_isStrictlyPositive_of_isRieszBasis hf
    exact (theorem_73_i_iff_iii f).mpr
      ⟨e, U, isPosBoundedBelow_iff_isStrictlyPositive.mpr hU_sp, hfe⟩

end ComplexBRiesz

/-! ### Equivalence relation and partition on b-Riesz bases -/

section BiframePartition

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two families `f, g : ι → H` are biframe-equivalent (`f ~ g`) if there exists an orthonormal
basis `e : HilbertBasis ι ℂ H` with `f ∈ biframeClass e` and `g ∈ biframeClass e`. -/
def biframeRel (f g : ι → H) : Prop :=
  ∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e ∧ g ∈ biframeClass e

/-- Definitional equation for `biframeRel`. -/
theorem biframeRel_def (f g : ι → H) :
    biframeRel f g =
      ∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e ∧ g ∈ biframeClass e := by rfl

/-- Characterization of `biframeRel`. -/
@[simp, grind =]
theorem biframeRel_iff {f g : ι → H} :
    biframeRel f g ↔
      ∃ e : HilbertBasis ι ℂ H, f ∈ biframeClass e ∧ g ∈ biframeClass e := Iff.rfl

/-- Reflexivity of `biframeRel` on b-Riesz bases. -/
theorem biframeRel_refl_of_isBRieszBasis {f : ι → H} (hf : IsBRieszBasis ℂ f) :
    biframeRel f f :=
  let ⟨e, he⟩ := isBRieszBasis_iff.mp hf; ⟨e, he, he⟩

/-- Symmetry of `biframeRel`. -/
theorem biframeRel_symm {f g : ι → H} (h : biframeRel f g) : biframeRel g f :=
  let ⟨e, hf, hg⟩ := h; ⟨e, hg, hf⟩

/-- The union of `biframeClass e` over all orthonormal bases `e : HilbertBasis ι ℂ H` equals the
set `{f : ι → H | IsBRieszBasis ℂ f}` of all b-Riesz bases. -/
theorem iUnion_biframeClass_eq :
    (⋃ e : HilbertBasis ι ℂ H, biframeClass e) = {f : ι → H | IsBRieszBasis ℂ f} := by
  ext f
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, isBRieszBasis_iff]

/-- Transitivity of `biframeRel`, deduced from uniqueness of the generating orthonormal basis
(`proposition_49`). -/
theorem biframeRel_trans [CompleteSpace H] {f g h : ι → H}
    (hfg : biframeRel f g) (hgh : biframeRel g h) :
    biframeRel f h := by
  obtain ⟨e₁, hf, hg₁⟩ := hfg
  obtain ⟨e₂, hg₂, hh⟩ := hgh
  have heq : e₁ = e₂ := proposition_49 e₁ e₂ hg₁ hg₂
  exact ⟨e₁, hf, heq ▸ hh⟩

/-- The `Setoid` induced by `biframeRel` on the subtype `{f : ι → H // IsBRieszBasis ℂ f}` of all
b-Riesz bases. -/
def biframeSetoid [CompleteSpace H] : Setoid {f : ι → H // IsBRieszBasis ℂ f} where
  r x y := biframeRel x.1 y.1
  iseqv :=
    { refl := fun x ↦ biframeRel_refl_of_isBRieszBasis x.2
      symm := fun h ↦ biframeRel_symm h
      trans := fun h₁ h₂ ↦ biframeRel_trans h₁ h₂ }

/-- Distinct orthonormal bases have pairwise disjoint biframe classes `biframeClass e`. -/
theorem biframeClass_pairwiseDisjoint [CompleteSpace H] :
    Set.PairwiseDisjoint Set.univ (biframeClass (𝕜 := ℂ) (H := H) (ι := ι)) := by
  intro e _ δ _ hne
  change Disjoint (biframeClass e) (biframeClass δ)
  rw [Set.disjoint_left]
  intro f hfe hfδ
  exact hne (proposition_49 e δ hfe hfδ)

end BiframePartition

/-! ### Comparison with pair-frame classes `[e]'` -/

section PairFrameComparison

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The pair-frame class `[e]'` of an orthonormal basis `e : HilbertBasis ι 𝕜 H`, consisting of
all families `f : ι → H` such that `(e, f)` is a pair frame. -/
def pairFrameClass (e : HilbertBasis ι 𝕜 H) : Set (ι → H) :=
  {f | IsPairFrame 𝕜 e f}

/-- Definitional equation for `pairFrameClass`. -/
theorem pairFrameClass_def (e : HilbertBasis ι 𝕜 H) :
    pairFrameClass e = {f | IsPairFrame 𝕜 e f} := by rfl

/-- Membership characterization for `pairFrameClass`. -/
@[simp, grind =]
theorem mem_pairFrameClass_iff {e : HilbertBasis ι 𝕜 H} {f : ι → H} :
    f ∈ pairFrameClass e ↔ IsPairFrame 𝕜 e f := Iff.rfl

variable (𝕜) in
/-- A family `f : ι → H` belongs to `pairFrameClass e` (`[e]'`) for some orthonormal basis
`e : HilbertBasis ι 𝕜 H`. -/
def IsPairFrameONB (f : ι → H) : Prop :=
  ∃ e : HilbertBasis ι 𝕜 H, f ∈ pairFrameClass e

variable (𝕜) in
/-- Definitional equation for `IsPairFrameONB`. -/
theorem isPairFrameONB_def (f : ι → H) :
    IsPairFrameONB 𝕜 f = ∃ e : HilbertBasis ι 𝕜 H, f ∈ pairFrameClass e := by rfl

/-- Characterization of `IsPairFrameONB`. -/
@[simp, grind =]
theorem isPairFrameONB_iff {f : ι → H} :
    IsPairFrameONB 𝕜 f ↔ ∃ e : HilbertBasis ι 𝕜 H, f ∈ pairFrameClass e := Iff.rfl

private lemma exists_isRieszBasis_of_isUnit_comp_hilbertBasis
    (e : HilbertBasis ι 𝕜 H) {U : H →L[𝕜] H} (hU : IsUnit U) {v : ι → H}
    (hve : ∀ k : ι, v k = U (e k)) : ∃ A B : ℝ, IsRieszBasis 𝕜 v A B := by
  obtain ⟨uUnit, huUnit⟩ := hU
  let Uinv : H →L[𝕜] H := ((uUnit⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have hU_Uinv : ∀ x : H, U (Uinv x) = x := fun x ↦ by
    have hm : U * Uinv = 1 := huUnit ▸ uUnit.mul_inv
    exact DFunLike.congr_fun hm x
  have hUinv_U : ∀ x : H, Uinv (U x) = x := fun x ↦ by
    have hm : Uinv * U = 1 := huUnit ▸ uUnit.inv_mul
    exact DFunLike.congr_fun hm x
  set M₁ : ℝ := ‖Uinv‖ + 1
  set M₂ : ℝ := ‖U‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨M₁⁻¹ ^ 2, M₂ ^ 2, isRieszBasis_iff.mpr ⟨?_, ?_⟩⟩
  · refine isRieszSequence_iff_finset.mpr ⟨by positivity, ?_, fun s c ↦ ?_⟩
    · have hM1_ge : 1 ≤ M₁ := le_add_of_nonneg_left (norm_nonneg _)
      have hM2_ge : 1 ≤ M₂ := le_add_of_nonneg_left (norm_nonneg _)
      have hinv_le : M₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1_ge
      have hle12 : M₁⁻¹ ≤ M₂ := hinv_le.trans hM2_ge
      nlinarith [sq_nonneg (M₂ - M₁⁻¹), inv_nonneg.mpr hM₁.le]
    · have he_orth : ∑ i ∈ s, ‖c i‖ ^ 2 = ‖∑ i ∈ s, c i • e i‖ ^ 2 := by
        have hseq := (isRieszSequence_iff_finset.mp e.orthonormal.isRieszSequence).2.2 s c
        linarith
      have hsum_eq : (∑ i ∈ s, c i • v i) = U (∑ i ∈ s, c i • e i) := by
        simp_rw [hve, ← map_smul, ← map_sum]
      rw [he_orth, hsum_eq]
      set z : H := ∑ i ∈ s, c i • e i
      refine ⟨?_, ?_⟩
      · have hnorm_z : M₁⁻¹ * ‖z‖ ≤ ‖U z‖ := by
          refine (inv_mul_le_iff₀ hM₁).mpr ?_
          calc ‖z‖ = ‖Uinv (U z)‖ := by rw [hUinv_U]
            _ ≤ ‖Uinv‖ * ‖U z‖ := Uinv.le_opNorm _
            _ ≤ M₁ * ‖U z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        calc M₁⁻¹ ^ 2 * ‖z‖ ^ 2 = (M₁⁻¹ * ‖z‖) ^ 2 := by ring
          _ ≤ ‖U z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_z 2
      · have hnorm_Uz : ‖U z‖ ≤ M₂ * ‖z‖ :=
          (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        calc ‖U z‖ ^ 2 ≤ (M₂ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_Uz 2
          _ = M₂ ^ 2 * ‖z‖ ^ 2 := by ring
  · have hdenseE : Dense (Submodule.span 𝕜 (Set.range e) : Set H) :=
      (isRieszBasis_iff.mp e.isRieszBasis).2
    rw [Metric.dense_iff] at hdenseE ⊢
    intro y ε hε
    obtain ⟨w, hdist, hw⟩ := hdenseE (Uinv y) (ε / M₂) (div_pos hε hM₂)
    refine ⟨U w, ?_, ?_⟩
    · rw [Metric.mem_ball] at hdist ⊢
      rw [dist_eq_norm, show U w - y = U (w - Uinv y) from by rw [map_sub, hU_Uinv]]
      calc ‖U (w - Uinv y)‖ ≤ ‖U‖ * ‖w - Uinv y‖ := U.le_opNorm _
        _ ≤ M₂ * ‖w - Uinv y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < M₂ * (ε / M₂) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hdist) hM₂
        _ = ε := mul_div_cancel₀ _ hM₂.ne'
    · refine Submodule.span_induction (fun u ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hw
      subst hi
      rw [← hve i]
      exact Submodule.subset_span ⟨i, rfl⟩

/-- The union of `pairFrameClass e` over all orthonormal bases `e` equals the class of all Riesz
bases (`IsPairFrameONB 𝕜 f ↔ ∃ A B : ℝ, IsRieszBasis 𝕜 f A B`). -/
theorem proposition_53 [CompleteSpace H] {f : ι → H} :
    IsPairFrameONB 𝕜 f ↔ ∃ A B : ℝ, IsRieszBasis 𝕜 f A B := by
  classical
  refine ⟨fun hf ↦ ?_, fun ⟨A, B, hf⟩ ↦ ?_⟩
  · obtain ⟨e, he⟩ := isPairFrameONB_iff.mp hf
    obtain ⟨hsum, hbij⟩ := isPairFrame_iff_forall_summable_and_bijective.mp
      (mem_pairFrameClass_iff.mp he)
    let S : H →L[𝕜] H := biframeSumCLM hsum
    have hS_unit : IsUnit S := by
      refine ContinuousLinearMap.isUnit_iff_bijective.mpr ?_
      have hfun : (S : H → H) = fun x : H ↦ ∑' i, ⟪e i, x⟫_𝕜 • f i :=
        funext fun x ↦ biframeSumCLM_apply hsum x
      rw [hfun]
      exact hbij
    have hfe : ∀ k : ι, f k = S (e k) := fun k ↦ by
      have hs := hasSum_biframeSumCLM hsum (e k)
      have hcoeff : ∀ i : ι, ⟪e i, e k⟫_𝕜 • f i = if i = k then f k else 0 := fun i ↦ by
        by_cases hik : i = k
        · subst hik
          simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
        · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
      have hs' : HasSum (fun i : ι ↦ if i = k then f k else 0) (S (e k)) :=
        hs.congr_fun fun i ↦ (hcoeff i).symm
      exact (hasSum_ite_eq k (f k)).unique hs'
    exact exists_isRieszBasis_of_isUnit_comp_hilbertBasis e hS_unit hfe
  · obtain ⟨e, V, hfe⟩ := exists_hilbertBasis_continuousLinearEquiv_of_isRieszBasis hf
    refine isPairFrameONB_iff.mpr ⟨e, mem_pairFrameClass_iff.mpr ?_⟩
    refine isPairFrame_iff.mpr ⟨(V : H →L[𝕜] H),
      ContinuousLinearMap.isUnit_iff_bijective.mpr V.bijective, fun x ↦ ?_⟩
    exact ((V : H →L[𝕜] H).hasSum (e.hasSum_repr x)).congr_fun fun k ↦ by
      rw [map_smul, e.repr_apply_apply, ContinuousLinearEquiv.coe_coe, hfe k]

end PairFrameComparison

/-! ### Biframes and Parseval biframes with a b-Riesz basis constituent -/

section BiframeWithBRiesz

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `U ∘ e` and `V ∘ e` belong to `biframeClass e` for an orthonormal basis
`e : HilbertBasis ι ℂ H` and `V ∘L U` is positive, then `(U ∘ e, V ∘ e)` is a biframe. -/
theorem proposition_57 (e : HilbertBasis ι ℂ H) {U V : H →L[ℂ] H}
    (hf : (fun k ↦ U (e k)) ∈ biframeClass e)
    (hg : (fun k ↦ V (e k)) ∈ biframeClass e)
    (hVU : (V ∘L U).IsPositive) :
    IsBiframe ℂ (fun k ↦ U (e k)) (fun k ↦ V (e k)) := by
  obtain ⟨U', hU', hUU'⟩ := (proposition_48 e).mp hf
  obtain ⟨V', hV', hVV'⟩ := (proposition_48 e).mp hg
  have hU : IsPosBoundedBelow U :=
    clm_eq_of_eq_on_hilbertBasis e (fun k ↦ (hUU' k).symm) ▸ hU'
  have hV : IsPosBoundedBelow V :=
    clm_eq_of_eq_on_hilbertBasis e (fun k ↦ (hVV' k).symm) ▸ hV'
  obtain ⟨c₁, hc₁, hlow₁⟩ := hU.exists_bound
  obtain ⟨c₂, hc₂, hlow₂⟩ := hV.exists_bound
  have hVU_pbb : IsPosBoundedBelow (V ∘L U) :=
    isPosBoundedBelow_iff.mpr ⟨hVU, c₂ * c₁, mul_pos hc₂ hc₁, fun x ↦ by
      calc (c₂ * c₁) * ‖x‖ = c₂ * (c₁ * ‖x‖) := mul_assoc _ _ _
        _ ≤ c₂ * ‖U x‖ := mul_le_mul_of_nonneg_left (hlow₁ x) hc₂.le
        _ ≤ ‖V (U x)‖ := hlow₂ (U x)⟩
  refine theorem_32.mpr ⟨V ∘L U, hVU_pbb, fun x ↦ ?_⟩
  have hs := V.hasSum (e.hasSum_repr (U x))
  refine hs.congr_fun fun k ↦ ?_
  rw [map_smul, e.repr_apply_apply]
  conv_lhs =>
    rw [← hU.isPositive.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]

/-- Characterization of biframes `(f, g)` on a complex Hilbert space when `f` is a b-Riesz basis:
`(f, g)` is a biframe if and only if `f k = U (e k)` and `g k = (Q ∘L U⁻¹) (e k)` for an
orthonormal basis `e` and operators `U, Q ∈ B^+_{b.b.}(H)`. -/
theorem theorem_59 {f g : ι → H} (hf : IsBRieszBasis ℂ f) :
    IsBiframe ℂ f g ↔
      ∃ (e : HilbertBasis ι ℂ H) (U Q : H →L[ℂ] H),
        IsPosBoundedBelow U ∧ IsPosBoundedBelow Q ∧
          (∀ k : ι, f k = U (e k)) ∧
          (∀ k : ι, g k = (Q ∘L Ring.inverse U) (e k)) := by
  classical
  refine ⟨fun hfg ↦ ?_, fun ⟨e, U, Q, hU, hQ, hfe, hge⟩ ↦ ?_⟩
  · obtain ⟨e, U, hU, hfe⟩ := (theorem_73_i_iff_iii f).mp hf
    have hU_unit : IsUnit U := (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit
    refine ⟨e, U, hfg.biframeOp, hU, hfg.isPosBoundedBelow_biframeOp, hfe, fun k ↦ ?_⟩
    have hs := hfg.hasSum_biframeOp (Ring.inverse U (e k))
    have hcoeff : ∀ i : ι,
        ⟪f i, Ring.inverse U (e k)⟫_ℂ • g i = if i = k then g k else 0 := fun i ↦ by
      rw [hfe i, ← ContinuousLinearMap.adjoint_inner_right,
        hU.isPositive.isSelfAdjoint.adjoint_eq]
      have hUUinv : U (Ring.inverse U (e k)) = e k :=
        DFunLike.congr_fun (Ring.mul_inverse_cancel U hU_unit) (e k)
      rw [hUUinv]
      by_cases hik : i = k
      · subst hik
        simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    have hs' : HasSum (fun i : ι ↦ if i = k then g k else 0)
        ((hfg.biframeOp ∘L Ring.inverse U) (e k)) :=
      hs.congr_fun fun i ↦ (hcoeff i).symm
    exact (hasSum_ite_eq k (g k)).unique hs'
  · have hU_unit : IsUnit U := (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit
    refine theorem_32.mpr ⟨Q, hQ, fun x ↦ ?_⟩
    have hs := (Q ∘L Ring.inverse U).hasSum (e.hasSum_repr (U x))
    have hinv : Ring.inverse U (U x) = x :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel U hU_unit) x
    have htarget : (Q ∘L Ring.inverse U) (U x) = Q x := by
      rw [ContinuousLinearMap.comp_apply, hinv]
    rw [htarget] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [map_smul, e.repr_apply_apply, ← hge k, hfe k, ← hU.isPositive.isSelfAdjoint.adjoint_eq,
      ContinuousLinearMap.adjoint_inner_left, hU.isPositive.isSelfAdjoint.adjoint_eq]

/-- Characterization of Parseval biframes `(f, g)` on a complex Hilbert space when `f` is a
b-Riesz basis: `(f, g)` is a Parseval biframe if and only if `f k = U (e k)` and
`g k = U⁻¹ (e k)` for an orthonormal basis `e` and an operator `U ∈ B^+_{b.b.}(H)`. -/
theorem corollary_61 {f g : ι → H} (hf : IsBRieszBasis ℂ f) :
    IsParsevalBiframe ℂ f g ↔
      ∃ (e : HilbertBasis ι ℂ H) (U : H →L[ℂ] H),
        IsPosBoundedBelow U ∧
          (∀ k : ι, f k = U (e k)) ∧
          (∀ k : ι, g k = Ring.inverse U (e k)) := by
  classical
  refine ⟨fun hP ↦ ?_, fun ⟨e, U, hU, hfe, hge⟩ ↦ ?_⟩
  · obtain ⟨hfg, h1⟩ := isParsevalBiframe_iff_biframeOp_eq_one.mp hP
    obtain ⟨e, U, hU, hfe⟩ := (theorem_73_i_iff_iii f).mp hf
    have hU_unit : IsUnit U := (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit
    refine ⟨e, U, hU, hfe, fun k ↦ ?_⟩
    have hs := hfg.hasSum_biframeOp (Ring.inverse U (e k))
    rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hs
    have hcoeff : ∀ i : ι,
        ⟪f i, Ring.inverse U (e k)⟫_ℂ • g i = if i = k then g k else 0 := fun i ↦ by
      rw [hfe i, ← ContinuousLinearMap.adjoint_inner_right,
        hU.isPositive.isSelfAdjoint.adjoint_eq]
      have hUUinv : U (Ring.inverse U (e k)) = e k :=
        DFunLike.congr_fun (Ring.mul_inverse_cancel U hU_unit) (e k)
      rw [hUUinv]
      by_cases hik : i = k
      · subst hik
        simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    have hs' : HasSum (fun i : ι ↦ if i = k then g k else 0) (Ring.inverse U (e k)) :=
      hs.congr_fun fun i ↦ (hcoeff i).symm
    exact (hasSum_ite_eq k (g k)).unique hs'
  · have h1_pbb : IsPosBoundedBelow (1 : H →L[ℂ] H) :=
      isPosBoundedBelow_iff_isStrictlyPositive.mpr
        (IsStrictlyPositive.iff_of_unital.mpr
          ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one,
            isUnit_one⟩)
    have hfg : IsBiframe ℂ f g :=
      (theorem_59 hf).mpr ⟨e, U, 1, hU, h1_pbb, hfe, fun k ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, hge k]⟩
    have hU_unit : IsUnit U := (isPosBoundedBelow_iff_isStrictlyPositive.mp hU).isUnit
    have h1 : hfg.biframeOp = 1 := by
      refine biframeOp_eq_of_forall_hasSum hfg fun x ↦ ?_
      have hs := (Ring.inverse U).hasSum (e.hasSum_repr (U x))
      have htarget : Ring.inverse U (U x) = (1 : H →L[ℂ] H) x :=
        DFunLike.congr_fun (Ring.inverse_mul_cancel U hU_unit) x
      rw [htarget] at hs
      refine hs.congr_fun fun k ↦ ?_
      rw [map_smul, e.repr_apply_apply, ← hge k, hfe k, ← hU.isPositive.isSelfAdjoint.adjoint_eq,
        ContinuousLinearMap.adjoint_inner_left, hU.isPositive.isSelfAdjoint.adjoint_eq]
    exact isParsevalBiframe_iff_biframeOp_eq_one.mpr ⟨hfg, h1⟩

/-- Corollary 62(a): every dual frame `g` of a b-Riesz basis `f` on a complex Hilbert space is
again a b-Riesz basis. -/
theorem corollary_62_dual {f g : ι → H} (hf : IsBRieszBasis ℂ f)
    (hdual : IsDualFramePair ℂ f g) : IsBRieszBasis ℂ g := by
  obtain ⟨e, U, hU, _, hge⟩ := (corollary_61 hf).mp (isParsevalBiframe_of_isDualFramePair hdual)
  exact (theorem_73_i_iff_iii g).mpr ⟨e, Ring.inverse U, isPosBoundedBelow_ringInverse hU, hge⟩

/-- Corollary 62(a) for the canonical dual frame: the canonical dual family of a Riesz basis `f`
on a complex Hilbert space is a b-Riesz basis. -/
theorem corollary_62_canonicalDual {f : ι → H} {A B : ℝ} (hfR : IsRieszBasis ℂ f A B) :
    IsBRieszBasis ℂ hfR.isHilbertFrame.dualFamily :=
  corollary_62_dual (proposition_6_8_corrigendum.mpr ⟨A, B, hfR⟩)
    hfR.isHilbertFrame.isDualFramePair_dualFamily

/-- Corollary 62(b): every frame `g` biorthogonal to a b-Riesz basis `f` on a complex Hilbert space
is again a b-Riesz basis. -/
theorem corollary_62_biorthogonal {f g : ι → H} (hf : IsBRieszBasis ℂ f) {A₂ B₂ : ℝ}
    (hg : IsHilbertFrame ℂ g A₂ B₂) (hbio : IsBiorthogonal ℂ f g) : IsBRieszBasis ℂ g := by
  obtain ⟨A₁, B₁, hfR⟩ := proposition_6_8_corrigendum.mp hf
  have hP : IsParsevalBiframe ℂ f g :=
    isParsevalBiframe_of_isBiorthogonal_frames hfR.isHilbertFrame hg hbio
  obtain ⟨e, U, hU, _, hge⟩ := (corollary_61 hf).mp hP
  exact (theorem_73_i_iff_iii g).mpr ⟨e, Ring.inverse U, isPosBoundedBelow_ringInverse hU, hge⟩

end BiframeWithBRiesz

end Papers.arxiv_2405_16990
