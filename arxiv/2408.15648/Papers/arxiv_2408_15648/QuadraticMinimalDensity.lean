module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15648.BoxSchanuel
public import Papers.arxiv_2408_15648.LocalAdmissibility
public import Papers.arxiv_2408_15648.QuadraticEulerBound
import Papers.arxiv_2408_15648.ResultantLocalDensities
import Papers.arxiv_2408_15648.ResultantTailSieve

/-!
# Explicit Weak Box Density for Degree-`2` Squarefree and Minimal Resultants

Formalizes affine weak-box admissibility of the mod-`p^2` local condition family `quadLocalSp`,
the Euler-product formula `μ_n(𝒱_∅) = ∏_p π(𝒮_p)` for the `i`-th weak box density of the degree-`2`
squarefree-resultant locus, the explicit lower bound exceeding `0.327`, and the headline result that
with respect to every weak box density more than `32.7%` of rational maps of degree `2` over `ℚ`
have squarefree, hence globally minimal, resultant under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.isAffineWeakBoxAdmissible_quadLocalSp`,
  `Papers.arxiv_2408_15648.hasWeakBoxDensity_quadSquarefree`,
  `Papers.arxiv_2408_15648.weakBoxDensity_quadSquarefree_eq`: affine weak-box admissibility of
  `quadLocalSp` and Euler-product identity `μ_n(𝒱_∅) = ∏_p π(𝒮_p)`.
* `Papers.arxiv_2408_15648.weakBoxDensity_quadSquarefree_gt`: explicit strict inequality chain
  `0.327 < quadTailEulerProd * (∏_{p < 20} π(𝒮_p)) < μ_n(𝒱_∅)`.
* `Papers.arxiv_2408_15648.quadSquarefreeLocus`, `Papers.arxiv_2408_15648.quadMinimalLocus`,
  `Papers.arxiv_2408_15648.quadSquarefreeLocus_eq_VSigma_two_empty`,
  `Papers.arxiv_2408_15648.quadSquarefreeLocus_subset_quadMinimalLocus`: projective loci in
  `ℛ^{(2)}` of degree-`2` rational maps over `ℚ` with squarefree and globally minimal resultants.
* `Papers.arxiv_2408_15648.theorem_C`: headline degree-`2` density theorem establishing that
  more than `32.7%` of degree-`2` rational maps over `ℚ` have squarefree, hence globally minimal,
  resultant with respect to every weak box density.

## Source correspondence

* `arXiv:2408.15648v3`, Section 1 (`v5_Submitted.tex:248-254, 282-284`).
* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1073-1075`).
* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1188-1197`).

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Affine weak-box admissibility and Euler-product weak box density for `𝒱_∅` -/

private lemma affineTailComplUnion_quadLocalSp_eq (Z : ℝ) :
    affineTailComplUnion 2 quadLocalSp Z = divResTailSet 2 2 Z := by
  ext C
  rw [mem_affineTailComplUnion_iff, mem_divResTailSet_iff]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
  rw [quadLocalSp_def,
    affineLiftingAt_notDivResLocus (d := 2) (k := 2) (by decide) (by decide) hp,
    Set.mem_ofPred_eq, not_not]

/-- For every coordinate `i : Fin 6`, the mod-`p^2` local condition family `quadLocalSp` satisfies
affine `i`-th weak-box admissibility (`v5_Submitted.tex:1072-1075`). -/
theorem isAffineWeakBoxAdmissible_quadLocalSp (i : Fin 6) :
    IsAffineWeakBoxAdmissible 2 i quadLocalSp := by
  rw [isAffineWeakBoxAdmissible_def]
  simp_rw [affineTailComplUnion_quadLocalSp_eq]
  exact tendsto_upperAffineWeakBoxDensity_divResTailSet (by decide : 2 ≤ 2) i

/-- For every coordinate `i : Fin 6`, the degree-`2` squarefree-resultant locus `VSigma 2 ∅` has
`i`-th weak box density equal to the Euler product `∏_p π(𝒮_p)` (`v5_Submitted.tex:1073-1075`). -/
theorem hasWeakBoxDensity_quadSquarefree (i : Fin 6) :
    HasWeakBoxDensity 2 i (VSigma 2 ∅)
      (eulerPrimeProd fun p ↦ localProjDensity 2 p (quadLocalSp p)) := by
  rw [VSigma_two_empty_eq_biInter_quadLocalSp]
  exact (hasWeakBoxDensity_and_hasAffineWeakBoxDensity_of_admissible 2 i quadLocalSp
    (fun _ hp ↦ isDefinedByLocalConditionAt_quadLocalSp hp)
    (Or.inr (isAffineWeakBoxAdmissible_quadLocalSp i))).1

/-- Euler-product formula `μ_n(𝒱_∅) = ∏_p π(𝒮_p)` for the `i`-th weak box density of the degree-`2`
squarefree-resultant locus (`v5_Submitted.tex:1073-1075`). -/
theorem weakBoxDensity_quadSquarefree_eq (i : Fin 6) :
    weakBoxDensity 2 i (VSigma 2 ∅) =
      eulerPrimeProd fun p ↦ localProjDensity 2 p (quadLocalSp p) :=
  (hasWeakBoxDensity_quadSquarefree i).weakBoxDensity_eq

/-! ### 2. Explicit `0.327` lower bound for the weak box density of `𝒱_∅` -/

/-- Explicit strict lower-bound chain
`0.327 < quadTailEulerProd * (∏_{p < 20} π(𝒮_p)) < μ_n(𝒱_∅)` for every `i`-th weak box density of
the degree-`2` squarefree-resultant locus (`v5_Submitted.tex:1188-1197`). -/
theorem weakBoxDensity_quadSquarefree_gt (i : Fin 6) :
    (327 : ℝ) / 1000 <
        quadTailEulerProd * (∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p)) ∧
      quadTailEulerProd * (∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p)) <
        weakBoxDensity 2 i (VSigma 2 ∅) := by
  rw [weakBoxDensity_quadSquarefree_eq i]
  exact ⟨quadTailEulerProd_mul_primesBelow_gt, quadTailEulerProd_mul_primesBelow_lt_eulerPrimeProd⟩

/-! ### 3. Squarefree and globally minimal quadratic resultant loci and `32.7%` density bound -/

/-- Subset of `ℛ^{(2)} ⊆ ℙ^5(ℚ)` parameterizing degree-`2` rational maps over `ℚ` whose integer
resultant is squarefree (`v5_Submitted.tex:282-284, 1070-1071`). -/
def quadSquarefreeLocus : Set (ProjCoeffSpace 2) :=
  {P | ∃ hP : P ∈ ratMapLocus 2, Squarefree (ratMapResultant (locusToRatMap ⟨P, hP⟩))}

/-- Definitional unfolding of `quadSquarefreeLocus`. -/
theorem quadSquarefreeLocus_def :
    quadSquarefreeLocus =
      {P | ∃ hP : P ∈ ratMapLocus 2, Squarefree (ratMapResultant (locusToRatMap ⟨P, hP⟩))} := by
  rfl

@[simp, grind =]
theorem mem_quadSquarefreeLocus_iff {P : ProjCoeffSpace 2} :
    P ∈ quadSquarefreeLocus ↔
      ∃ hP : P ∈ ratMapLocus 2, Squarefree (ratMapResultant (locusToRatMap ⟨P, hP⟩)) := by
  rfl

/-- Subset of `ℛ^{(2)} ⊆ ℙ^5(ℚ)` parameterizing degree-`2` rational maps over `ℚ` with globally
minimal resultant (`v5_Submitted.tex:282-284, 1191`). -/
def quadMinimalLocus : Set (ProjCoeffSpace 2) :=
  {P | ∃ hP : P ∈ ratMapLocus 2, IsGloballyMinimal (locusToRatMap ⟨P, hP⟩)}

/-- Definitional unfolding of `quadMinimalLocus`. -/
theorem quadMinimalLocus_def :
    quadMinimalLocus =
      {P | ∃ hP : P ∈ ratMapLocus 2, IsGloballyMinimal (locusToRatMap ⟨P, hP⟩)} := by
  rfl

@[simp, grind =]
theorem mem_quadMinimalLocus_iff {P : ProjCoeffSpace 2} :
    P ∈ quadMinimalLocus ↔
      ∃ hP : P ∈ ratMapLocus 2, IsGloballyMinimal (locusToRatMap ⟨P, hP⟩) := by
  rfl

/-- Identification `quadSquarefreeLocus = VSigma 2 ∅` (`v5_Submitted.tex:1070-1071`). -/
theorem quadSquarefreeLocus_eq_VSigma_two_empty :
    quadSquarefreeLocus = VSigma 2 ∅ := by
  ext P
  rw [mem_quadSquarefreeLocus_iff, mem_VSigma_two_empty_iff_squarefree]
  refine ⟨fun ⟨hP, hsq⟩ ↦ ⟨hP, ?_⟩, fun ⟨hP, hsq⟩ ↦ ⟨hP, ?_⟩⟩
  · rwa [ratMapResultant_locusToRatMap (by decide : 1 ≤ 2) ⟨P, hP⟩] at hsq
  · rwa [ratMapResultant_locusToRatMap (by decide : 1 ≤ 2) ⟨P, hP⟩]

/-- Every degree-`2` rational map over `ℚ` with squarefree resultant has globally minimal resultant,
giving the inclusion `quadSquarefreeLocus ⊆ quadMinimalLocus` (`v5_Submitted.tex:282-284, 1191`). -/
theorem quadSquarefreeLocus_subset_quadMinimalLocus :
    quadSquarefreeLocus ⊆ quadMinimalLocus := fun P ⟨hP, hsq⟩ ↦
  ⟨hP, isGloballyMinimal_of_ratMapDeg_two_of_squarefree
    (ratMapDeg_locusToRatMap (by decide : 1 ≤ 2) ⟨P, hP⟩) hsq⟩

/-- For a degree-`2` rational map `φ ∈ ℚ(X)`, its projective point `ratMapPoint φ hφ` lies in
`quadSquarefreeLocus` if and only if `ratMapResultant φ` is squarefree (`v5_Submitted.tex:283`). -/
theorem ratMapPoint_mem_quadSquarefreeLocus_iff {φ : RatFunc ℚ} (hφ : ratMapDeg φ = 2) :
    ratMapPoint φ hφ ∈ quadSquarefreeLocus ↔ Squarefree (ratMapResultant φ) := by
  rw [quadSquarefreeLocus_eq_VSigma_two_empty, ratMapPoint_mem_VSigma_two_empty_iff_squarefree hφ]

/-- For a degree-`2` rational map `φ ∈ ℚ(X)`, its projective point `ratMapPoint φ hφ` lies in
`quadMinimalLocus` if and only if `φ` is globally minimal (`v5_Submitted.tex:283`). -/
theorem ratMapPoint_mem_quadMinimalLocus_iff {φ : RatFunc ℚ} (hφ : ratMapDeg φ = 2) :
    ratMapPoint φ hφ ∈ quadMinimalLocus ↔ IsGloballyMinimal φ := by
  have hmem : ratMapPoint φ hφ ∈ ratMapLocus 2 :=
    ratMapPoint_mem_ratMapLocus (by decide : 1 ≤ 2) φ hφ
  have hleft : locusToRatMap ⟨ratMapPoint φ hφ, hmem⟩ = φ :=
    congrArg Subtype.val ((ratMapEquivLocus (by decide : 1 ≤ 2)).left_inv ⟨φ, hφ⟩)
  rw [mem_quadMinimalLocus_iff]
  exact ⟨fun ⟨hP, hmin⟩ ↦ by
      have heq : (⟨ratMapPoint φ hφ, hP⟩ : ratMapLocus 2) = ⟨ratMapPoint φ hφ, hmem⟩ := rfl
      rwa [heq, hleft] at hmin,
    fun hmin ↦ ⟨hmem, by rwa [hleft]⟩⟩

private lemma inner_projWeak_liminf_mem_Icc (d : ℕ) (i : Fin (2 * d + 2))
    (𝒮 : Set (ProjCoeffSpace d)) (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) :
    0 ≤ Filter.liminf (fun rn ↦ projBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop ∧
      Filter.liminf (fun rn ↦ projBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop ≤ 1 := by
  have hi := isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
    (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d 𝒮 (spliceVec i rHat rn))
  exact ⟨le_liminf_of_le hi.2.2.2 (Eventually.of_forall fun _ ↦ (projBoxRatio_mem_Icc d 𝒮 _).1),
    (liminf_le_limsup hi.1 hi.2.1).trans
      (limsup_le_of_le hi.2.2.1 (Eventually.of_forall fun _ ↦ (projBoxRatio_mem_Icc d 𝒮 _).2))⟩

private lemma lowerWeakBoxDensity_mono (d : ℕ) (i : Fin (2 * d + 2))
    {𝒜 ℬ : Set (ProjCoeffSpace d)} (h𝒜ℬ : 𝒜 ⊆ ℬ) :
    lowerWeakBoxDensity d i 𝒜 ≤ lowerWeakBoxDensity d i ℬ := by
  rw [lowerWeakBoxDensity_def, lowerWeakBoxDensity_def]
  refine liminf_mono_of_bounded
    (Eventually.of_forall (inner_projWeak_liminf_mem_Icc d i 𝒜))
    (Eventually.of_forall (inner_projWeak_liminf_mem_Icc d i ℬ))
    (Eventually.of_forall fun rHat ↦ ?_)
  refine liminf_mono_of_bounded
    (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d 𝒜 (spliceVec i rHat rn))
    (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d ℬ (spliceVec i rHat rn))
    (Eventually.of_forall fun _ ↦ ?_)
  rw [projBoxRatio_def, projBoxRatio_def]
  gcongr
  rw [projBoxCount_def, projBoxCount_def]
  exact Nat.card_mono (finite_projBoxSlice _ _) fun _ hP ↦ ⟨h𝒜ℬ hP.1, hP.2⟩

/-- With respect to every `i`-th weak box density (`i : Fin 6`), more than `32.7%` of rational maps
of degree `2` over `ℚ` have squarefree, hence globally minimal, resultant: `quadSquarefreeLocus` is
contained in `quadMinimalLocus`, `quadSquarefreeLocus` has exact `i`-th weak box density
`v > 32.7 / 100` (both relative to `ℙ^5(ℚ)` and relative to `ℛ^{(2)}`), and `quadMinimalLocus` has
lower `i`-th weak box density strictly exceeding `32.7 / 100` (`v5_Submitted.tex:248-254, 282-284,
1188-1197`). -/
theorem theorem_C (i : Fin 6) :
    quadSquarefreeLocus ⊆ quadMinimalLocus ∧
    (∃ v : ℝ, (32.7 : ℝ) / 100 < v ∧
      HasWeakBoxDensity 2 i quadSquarefreeLocus v ∧
      Filter.liminf
        (fun rHat ↦ Filter.liminf
          (fun rn ↦ ratMapBoxRatio 2 quadSquarefreeLocus (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter 6 i) = v ∧
      Filter.limsup
        (fun rHat ↦ Filter.limsup
          (fun rn ↦ ratMapBoxRatio 2 quadSquarefreeLocus (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter 6 i) = v) ∧
    ((32.7 : ℝ) / 100 < lowerWeakBoxDensity 2 i quadMinimalLocus ∧
      (32.7 : ℝ) / 100 < Filter.liminf
        (fun rHat ↦ Filter.liminf
          (fun rn ↦ ratMapBoxRatio 2 quadMinimalLocus (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter 6 i)) := by
  let v : ℝ := eulerPrimeProd fun p ↦ localProjDensity 2 p (quadLocalSp p)
  have hv_gt : (32.7 : ℝ) / 100 < v := by
    have hnum : (32.7 : ℝ) / 100 = (327 : ℝ) / 1000 := by norm_num
    rw [hnum]
    exact eulerPrimeProd_quadLocalSp_gt
  have hsq_dens : HasWeakBoxDensity 2 i quadSquarefreeLocus v := by
    rw [quadSquarefreeLocus_eq_VSigma_two_empty]
    exact hasWeakBoxDensity_quadSquarefree i
  have hsq_rat := (ratMapBoxRatio_densities_eq 2 i quadSquarefreeLocus).2.2
  have hmin_mono : v ≤ lowerWeakBoxDensity 2 i quadMinimalLocus := by
    rw [← hsq_dens.1]
    exact lowerWeakBoxDensity_mono 2 i quadSquarefreeLocus_subset_quadMinimalLocus
  have hmin_gt : (32.7 : ℝ) / 100 < lowerWeakBoxDensity 2 i quadMinimalLocus :=
    hv_gt.trans_le hmin_mono
  have hmin_rat := (ratMapBoxRatio_densities_eq 2 i quadMinimalLocus).2.2.1
  refine ⟨quadSquarefreeLocus_subset_quadMinimalLocus,
    ⟨v, hv_gt, hsq_dens, hsq_rat.1.trans hsq_dens.1, hsq_rat.2.trans hsq_dens.2⟩,
    ⟨hmin_gt, ?_⟩⟩
  rwa [hmin_rat]

end Papers.arxiv_2408_15648
