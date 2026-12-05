module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21125.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Set.Countable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2412_21125.InformationProjection
import Papers.arxiv_2412_21125.LooseCone
import Papers.arxiv_2412_21125.OptimalDual
import Papers.arxiv_2412_21125.ProperlyConstrained
import Papers.arxiv_2412_21125.SimplexPolytope
import Papers.arxiv_2412_21125.TestingGame
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Optimality of the Dual E-Class for Loosely Constrained Hypotheses on Compact Domains

This module establishes the compact-domain case of Proposition 6 (`prop:loosely`) and
Appendix C (`app:loose`) from Eugenio Clerico, *Optimal e-value testing for properly constrained
hypotheses* (`arXiv:2412.21125v2`), under standard Lean axioms:

- Projection onto `Span (pairConstraint Φ' Φ'')` reduces a proper loose constraint pair
  `(Φ', Φ'')` on a compact set `X ⊆ ℝⁿ` to a minimal tight constraint `Ψ` on the auxiliary
  tight sub-hypothesis `H' = {P ∈ 𝒫_Φ | ⟨P, Φ⟩ = 0}` while preserving a closed projected
  dual cone `KCone` via `isClosed_proj_pairCone`.
- Lifting finite-domain optimality (`lemma_loosefin`) along matching exhaustions via
  `exists_limit_proj_lambdaSet` yields countable domination, sequential compactness of
  `looseDualEClass Φ' Φ''`, and uniform approximation on compact `X`, proving
  `looseDualEClass_isMajorising_of_isCompact_properLoose` and `prop_comp_loosely`.

## Main declarations

- `Papers.«arxiv-2412.21125».looseDualEClass_isMajorising_of_isCompact_properLoose`
- `Papers.«arxiv-2412.21125».prop_comp_loosely`

## Source correspondence

- Subsection 9.2 (`sec:extensions`, `main.tex:568–571`) and Appendix C (`app:loose`,
  `main.tex:884–889`): `looseDualEClass_isMajorising_of_isCompact_properLoose` and
  `prop_comp_loosely` (compact-domain analogue of `prop:compdualopt` for `prop:loosely`).

## Formalization Notes

Projecting dual parameters onto `Span (pairConstraint Φ' Φ'')` and using
`isClosed_proj_pairCone` avoids requiring compactness of `looseLambda Φ' Φ''` when
`pairConstraint Φ' Φ''` is non-minimal (`main.tex:889`).
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Prob (n : ℕ) := ProbabilityMeasure (EuclideanSpace ℝ (Fin n))

/-- For a proper loose constraint pair `(Φ', Φ'')` for `H` on a compact set `X ⊆ ℝⁿ`,
`looseDualEClass Φ' Φ''` is a majorising e-class for `H`. -/
theorem looseDualEClass_isMajorising_of_isCompact_properLoose {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_comp : IsCompact X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') :
    IsMajorisingEClass X H (looseDualEClass Φ' Φ'') := by
  classical
  have hX : IsClosed X := hX_comp.isClosed
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  refine isMajorisingEClass_iff.mpr
    ⟨looseDualEClass_subset_eVars hX hΦ.isLooseConstraintPair, fun E hE ↦ ?_⟩
  let Φ := pairConstraint Φ' Φ''
  let H' : Set (Prob n) := {P ∈ probPhi X Φ | expectVec X P Φ = 0}
  obtain ⟨-, hProp', hH'_prop⟩ := exists_tightConstraint_from_properLoose hX hΦ
  have hH'_prop' : IsProperlyConstrained X H' := hH'_prop
  obtain ⟨-, h0_relint⟩ := isProperConstraint_iff.mp hProp'
  obtain ⟨hHyp, hΦ'_cont, hΦ''_cont, -, -⟩ := isProperLooseConstraintPair_iff.mp hΦ
  have hΦ_cont : Continuous Φ := continuous_pairConstraint hΦ'_cont hΦ''_cont
  let U : Submodule ℝ (Euc (m' + m'')) := Submodule.span ℝ (Set.range Φ)
  let d : ℕ := Module.finrank ℝ U
  let eU : U ≃ₗᵢ[ℝ] Euc d := (stdOrthonormalBasis ℝ U).repr
  let j : Euc d →ₗᵢ[ℝ] Euc (m' + m'') := U.subtypeₗᵢ.comp eU.symm.toLinearIsometry
  let Ψ : X → Euc d := fun x ↦ eU ⟨Φ x, Submodule.subset_span (mem_range_self x)⟩
  have hjΨ : ∀ x : X, j (Ψ x) = Φ x := fun x ↦ by simp [j, Ψ]
  have hΨ_cont : Continuous Ψ :=
    eU.continuous.comp (hΦ_cont.subtype_mk fun x ↦ Submodule.subset_span (mem_range_self x))
  have hprob_eq : probPhi X Ψ = probPhi X Φ := by
    ext P
    rw [mem_probPhi_iff_integrable hΨ_cont.measurable,
      mem_probPhi_iff_integrable hΦ_cont.measurable]
    refine and_congr_right fun _ ↦ ⟨fun hint ↦ ?_, fun hint ↦ ?_⟩
    · simpa [Function.comp_def, hjΨ] using j.toContinuousLinearMap.integrable_comp hint
    · exact hint.mono hΨ_cont.measurable.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [← hjΨ x, j.norm_map])
  have hexp_iff : ∀ P ∈ probPhi X Ψ, expectVec X P Ψ = 0 ↔ expectVec X P Φ = 0 := by
    intro P hPΨ
    have hintΨ : Integrable Ψ (subMeasure X P) :=
      ((mem_probPhi_iff_integrable hΨ_cont.measurable).mp hPΨ).2
    have hj_exp : j (expectVec X P Ψ) = expectVec X P Φ := by
      rw [expectVec_apply, expectVec_apply]
      simpa [hjΨ] using (j.toContinuousLinearMap.integral_comp_comm hintΨ).symm
    exact ⟨fun h0 ↦ by rw [← hj_exp, h0, map_zero],
      fun h0 ↦ j.injective (by rw [hj_exp, h0, map_zero])⟩
  have hΨ_con : IsConstraint X H' Ψ := by
    refine isConstraint_iff.mpr ⟨hH'_prop'.isHypothesis, hΨ_cont, ?_⟩
    ext P; simp only [H', mem_ofPred_eq]
    exact ⟨fun ⟨hPΦ, h0⟩ ↦ ⟨hprob_eq.symm ▸ hPΦ, (hexp_iff P (hprob_eq.symm ▸ hPΦ)).mpr h0⟩,
      fun ⟨hPΨ, h0⟩ ↦ ⟨hprob_eq ▸ hPΨ, (hexp_iff P hPΨ).mp h0⟩⟩
  have himg_range : j '' Set.range Ψ = Set.range Φ := by
    ext y; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨x, hx⟩, hy⟩
      exact ⟨x, (hjΨ x).symm.trans ((congr_arg j hx).trans hy)⟩
    · rintro ⟨x, hx⟩
      exact ⟨Ψ x, ⟨x, rfl⟩, hx ▸ hjΨ x⟩
  have himg_conv : j '' convexHull ℝ (Set.range Ψ) = convexHull ℝ (Set.range Φ) := by
    have himg := j.toLinearMap.image_convexHull (Set.range Ψ)
    rwa [LinearIsometry.coe_toLinearMap, himg_range] at himg
  have h0_relintΨ : (0 : Euc d) ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range Ψ)) := by
    have himg_int := j.toAffineIsometry.intrinsicInterior_image (convexHull ℝ (Set.range Ψ))
    rw [show (j.toAffineIsometry : Euc d → Euc (m' + m'')) = j from rfl, himg_conv] at himg_int
    rw [himg_int] at h0_relint
    obtain ⟨z, hz, hjz⟩ := h0_relint
    exact (j.injective (hjz.trans (map_zero j).symm)) ▸ hz
  have hΨ_prop : IsProperConstraint X H' Ψ := isProperConstraint_iff.mpr ⟨hΨ_con, h0_relintΨ⟩
  have hΨ_min : IsMinimalConstraint X H' Ψ := by
    rw [lemma_prominiff hΨ_prop]
    have hspan_top : Submodule.span ℝ (Set.range Ψ) = ⊤ := by
      rw [eq_top_iff]; intro w _
      have hjw : j w ∈ Submodule.span ℝ (Set.range Φ) := (eU.symm w).2
      have hmap := Submodule.map_span j.toLinearMap (Set.range Ψ)
      rw [LinearIsometry.coe_toLinearMap, himg_range] at hmap
      rw [← hmap] at hjw
      obtain ⟨w', hw', hjw'⟩ := Submodule.mem_map.mp hjw
      exact (j.injective hjw') ▸ hw'
    have hker : LinearMap.ker (evalPhiLin Ψ) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have horth : v ∈ (Submodule.span ℝ (Set.range Ψ))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem _ hmem =>
            obtain ⟨x, rfl⟩ := hmem
            rw [real_inner_comm]
            have hx := congr_fun hv x
            rwa [evalPhiLin_apply, Pi.zero_apply] at hx
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
        | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
      rw [hspan_top, Submodule.top_orthogonal_eq_bot] at horth
      exact horth
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    let v : Euc d := WithLp.toLp 2 α
    have hv : evalPhiLin Ψ v = 0 := funext fun x ↦ by
      have hx := congr_fun hα x
      rw [evalPhiLin_apply, Pi.zero_apply, PiLp.inner_apply]
      simpa [v, Finset.sum_apply, mul_comm] using hx
    exact congr_arg (fun w : Euc d ↦ w i) ((LinearMap.ker_eq_bot'.mp hker) v hv)
  let proj : Euc (m' + m'') →ₗ[ℝ] Euc d :=
    { toFun := fun w ↦ eU ⟨U.starProjection w, Submodule.starProjection_apply_mem U w⟩
      map_add' := fun u v ↦ by
        simp only [map_add]
        exact eU.map_add ⟨U.starProjection u, _⟩ ⟨U.starProjection v, _⟩
      map_smul' := fun c v ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact eU.map_smul c ⟨U.starProjection v, _⟩ }
  have hproj_inner : ∀ (w : Euc (m' + m'')) (x : X),
      inner ℝ (proj w) (Ψ x) = inner ℝ w (Φ x) := fun w x ↦ by
    have heq1 : inner ℝ (proj w) (Ψ x) =
        inner ℝ (⟨U.starProjection w, Submodule.starProjection_apply_mem U w⟩ : U)
          (⟨Φ x, Submodule.subset_span (mem_range_self x)⟩ : U) :=
      eU.inner_map_map _ _
    rw [Submodule.coe_inner] at heq1
    have heq2 : inner ℝ (w - U.starProjection w) (Φ x) = 0 :=
      Submodule.starProjection_inner_eq_zero w (Φ x) (Submodule.subset_span (mem_range_self x))
    rw [inner_sub_left] at heq2
    exact heq1.trans (sub_eq_zero.mp heq2).symm
  have hproj_dual : ∀ (p₁ : Euc m') (p₂ : Euc m'') (x : X),
      dualEVar Ψ (proj (pairVec p₁ p₂)) x = looseDualEVar Φ' Φ'' (p₁, p₂) x := by
    intro p₁ p₂ x
    rw [dualEVar_apply, hproj_inner]
    dsimp only [Φ]
    rw [inner_pairVec_pairConstraint, looseDualEVar_apply]
    ring
  let KCone : Set (Euc d) :=
    {u | ∃ (p₁ : Euc m') (p₂ : Euc m''),
      (∀ j : Fin m'', 0 ≤ p₂ j) ∧ proj (pairVec p₁ p₂) = u}
  have hKCone_closed : IsClosed KCone := isClosed_proj_pairCone proj
  let tildeProj : Set (Euc n) → Set (Euc d) := fun S ↦ KCone ∩ lambdaSet Ψ S
  have htp_closed : ∀ S : Set (Euc n), IsClosed (tildeProj S) := fun S ↦
    hKCone_closed.inter (lemma_LFclo Ψ S)
  have htp_X_to_dual : ∀ u ∈ tildeProj X, dualEVar Ψ u ∈ looseDualEClass Φ' Φ'' := by
    rintro u ⟨⟨p₁, p₂, hp₂, rfl⟩, hu_lam⟩
    rw [lambdaSet_self Ψ] at hu_lam
    refine mem_looseDualEClass_iff.mpr ⟨(p₁, p₂), mem_looseLambda_iff.mpr ⟨hp₂, fun x ↦ ?_⟩, ?_⟩
    · rw [← hproj_dual p₁ p₂ x, dualEVar_apply]
      exact sub_nonneg.mpr (mem_lambdaFull_iff.mp hu_lam x)
    · ext x; exact (hproj_dual p₁ p₂ x).symm
  have hdual_to_tpX : ∀ F ∈ looseDualEClass Φ' Φ'',
      ∃ u ∈ tildeProj X, dualEVar Ψ u = F := by
    intro F hF
    obtain ⟨⟨p₁, p₂⟩, hp, rfl⟩ := mem_looseDualEClass_iff.mp hF
    obtain ⟨hp₂, hnn⟩ := mem_looseLambda_iff.mp hp
    refine ⟨proj (pairVec p₁ p₂), ⟨⟨p₁, p₂, hp₂, rfl⟩, ?_⟩, ?_⟩
    · rw [lambdaSet_self Ψ, mem_lambdaFull_iff]
      intro x; have hx := hnn x; rw [← hproj_dual p₁ p₂ x, dualEVar_apply] at hx; linarith
    · ext x; exact hproj_dual p₁ p₂ x
  have hmin := lemma_mincomp hX hH'_prop' hΨ_con
  obtain ⟨Sstar, hSstar_fin, hSstar_match, hSstar_comp⟩ := hmin.2.1.mp hΨ_min
  obtain ⟨hcore_comp, hcore_match⟩ := hmin.2.2 Sstar hSstar_fin hSstar_match hSstar_comp
  have htp_comp_of_sup : ∀ S : Set (Euc n), Sstar ⊆ S → S ⊆ X → IsCompact (tildeProj S) :=
    fun S hsub hSX ↦ (hcore_comp S hsub hSX).of_isClosed_subset (htp_closed S) inter_subset_right
  have hPair_of_sup : ∀ (S : Set (Euc n)) (hS : IsClosed S) (hsub : Sstar ⊆ S) (hSX : S ⊆ X),
      IsProperLooseConstraintPair S (restrictHyp H S)
        (restrictFun hSX Φ') (restrictFun hSX Φ'') := fun S hS hsub hSX ↦
    isProperLooseConstraintPair_restrict_of_isMatchingSet hX hΦ hjΨ hΨ_con hS hSX
      (hcore_match S hS hsub hSX)
  have hfin_dom : ∀ (S : Set (Euc n)) (hS : IsClosed S) (_ : S.Finite) (hsub : Sstar ⊆ S)
      (hSX : S ⊆ X),
      ∃ u ∈ tildeProj S, ∀ x : X, (x : Euc n) ∈ S → E x ≤ 1 - inner ℝ u (Ψ x) := by
    intro S hS hS_fin hsub hSX
    have _ : Finite S := hS_fin.to_subtype
    have hPair_S := hPair_of_sup S hS hsub hSX
    have hHyp_S := (isProperLooseConstraintPair_iff.mp hPair_S).1
    have hpos_S : ∀ s : S, 0 < atomSup (restrictHyp H S) (s : Euc n) :=
      atomSup_pos_of_isProperLooseConstraintPair hS hPair_S
    obtain ⟨Ee_S, hEe_S⟩ := lemma_finopt hS hHyp_S hpos_S
    have hmax_eq : Ee_S = maxEVars S (restrictHyp H S) := lemma_maxopt.2.2 Ee_S hEe_S
    have hmaj_S := (isOptimalEClass_iff.mp hEe_S).1
    obtain ⟨F, hF_mem, hF_ge⟩ :=
      (isMajorisingEClass_iff.mp hmaj_S).2 (restrictFun hSX E) (restrictFun_mem_eVars hX hS hSX hE)
    have hF_max : F ∈ maxEVars S (restrictHyp H S) := hmax_eq ▸ hF_mem
    obtain ⟨⟨p₁, p₂⟩, hp_lam, hp_eq⟩ :=
      mem_looseDualEClass_iff.mp (lemma_loosefin hS hPair_S hF_max)
    obtain ⟨hp₂, hnn⟩ := mem_looseLambda_iff.mp hp_lam
    refine ⟨proj (pairVec p₁ p₂), ⟨⟨p₁, p₂, hp₂, rfl⟩, mem_lambdaSet_iff.mpr fun x hxS ↦ ?_⟩,
      fun x hxS ↦ ?_⟩
    · have hs := hnn ⟨x.1, hxS⟩
      rw [looseDualEVar_apply, restrictFun_apply, restrictFun_apply] at hs
      have heq := hproj_dual p₁ p₂ x
      rw [dualEVar_apply, looseDualEVar_apply] at heq
      linarith
    · have hge := hF_ge ⟨x.1, hxS⟩
      rw [← hp_eq, looseDualEVar_apply, restrictFun_apply, restrictFun_apply,
        restrictFun_apply] at hge
      have heq := hproj_dual p₁ p₂ x
      rw [dualEVar_apply, looseDualEVar_apply] at heq
      have hx_eq : (⟨x.1, hSX hxS⟩ : X) = x := Subtype.ext rfl
      rw [hx_eq] at hge
      linarith
  have hloose_dilemma : ∀ {S : Set X}, S.Countable →
      ∃ F ∈ looseDualEClass Φ' Φ'', ∀ x ∈ S, E x ≤ F x := by
    intro S hS
    have _ : Nonempty X := hHyp.nonempty_domain.to_subtype
    let dseq : ℕ → X := TopologicalSpace.denseSeq X
    have hdseq_dense : DenseRange dseq := TopologicalSpace.denseRange_denseSeq X
    let C : Set X := S ∪ Set.range dseq
    have hC_count : C.Countable := hS.union (countable_range dseq)
    obtain ⟨x_seq, hx_seq⟩ := hC_count.exists_eq_range ⟨dseq 0, Or.inr ⟨0, rfl⟩⟩
    have hS_sub : S ⊆ Set.range x_seq := hx_seq ▸ subset_union_left
    have hx_dense : Dense (Set.range x_seq) := hx_seq ▸ hdseq_dense.mono subset_union_right
    have hex_T : ∀ i : ℕ, ∃ T : Set (Euc n),
        T.Finite ∧ {(x_seq i : Euc n)} ⊆ T ∧ IsMatchingSet X H' T :=
      fun i ↦ (lemma_finprocont.{0} hX hH'_prop').2 {(x_seq i : Euc n)}
        (finite_singleton _) (singleton_subset_iff.mpr (x_seq i).2)
    choose T hT_fin hT_mem hT_match using hex_T
    let U_seq : ℕ → Set (Euc n) := fun j ↦ Nat.casesOn j Sstar fun k ↦ T k
    have hU_fin : ∀ j, (U_seq j).Finite := fun j ↦ Nat.casesOn j hSstar_fin hT_fin
    have hU_match : ∀ j, IsMatchingSet X H' (U_seq j) :=
      fun j ↦ Nat.casesOn j hSstar_match hT_match
    let A : ℕ → Set (Euc n) := fun i ↦ ⋃ j ∈ Finset.range (i + 2), U_seq j
    have hA_mono : Monotone A := fun _ _ hik ↦
      biUnion_mono (Finset.range_mono (by omega)) fun _ _ ↦ Subset.rfl
    have hSstar_sub_A : ∀ i, Sstar ⊆ A i := fun i _ hz ↦
      mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hz⟩
    have hA_fin : ∀ i, (A i).Finite := fun i ↦
      (Finset.range (i + 2)).finite_toSet.biUnion fun j _ ↦ hU_fin j
    have hA_match : ∀ i, IsMatchingSet X H' (A i) := fun i ↦
      (lemma_finprocont hX hH'_prop').1 (Finset.range (i + 2)) U_seq
        (Finset.nonempty_range_iff.mpr (by omega)) fun j _ ↦ hU_match j
    have hA_sub_X : ∀ i, A i ⊆ X := fun i ↦ (isMatchingSet_iff.mp (hA_match i)).2.1
    have hA0_comp : IsCompact (tildeProj (A 0)) :=
      htp_comp_of_sup (A 0) (hSstar_sub_A 0) (hA_sub_X 0)
    choose u hu_tp hu_maj using fun i ↦ hfin_dom (A i) (hA_fin i).isClosed (hA_fin i)
      (hSstar_sub_A i) (hA_sub_X i)
    obtain ⟨u_star, hu_star_D, hu_star_maj⟩ :=
      exists_limit_proj_lambdaSet Ψ hKCone_closed A hA_mono hA0_comp E u hu_tp hu_maj
    have hrange_in_D : ∀ i : ℕ, (x_seq i : Euc n) ∈ ⋃ k : ℕ, A k := fun i ↦
      mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨i + 1, Finset.mem_range.mpr (by omega),
        singleton_subset_iff.mp (hT_mem i)⟩⟩
    have hu_star_X : u_star ∈ tildeProj X := by
      refine ⟨hu_star_D.1, ?_⟩
      rw [lambdaSet_self Ψ, mem_lambdaFull_iff]
      have hclosed_le : IsClosed {x : X | inner ℝ u_star (Ψ x) ≤ 1} :=
        isClosed_le (continuous_const.inner hΨ_cont) continuous_const
      have hrange_le : Set.range x_seq ⊆ {x : X | inner ℝ u_star (Ψ x) ≤ 1} := by
        rintro _ ⟨i, rfl⟩
        exact mem_lambdaSet_iff.mp hu_star_D.2 (x_seq i) (hrange_in_D i)
      have huniv_le : (Set.univ : Set X) ⊆ {x : X | inner ℝ u_star (Ψ x) ≤ 1} := by
        rw [← hx_dense.closure_eq]
        exact closure_minimal hrange_le hclosed_le
      exact fun x ↦ huniv_le (mem_univ x)
    refine ⟨dualEVar Ψ u_star, htp_X_to_dual u_star hu_star_X, fun x hxS ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hS_sub hxS
    rw [dualEVar_apply]
    exact hu_star_maj (x_seq i) (hrange_in_D i)
  have htp_X_comp : IsCompact (tildeProj X) :=
    htp_comp_of_sup X (isMatchingSet_iff.mp hSstar_match).2.1 Subset.rfl
  have hloose_seccomp : ∀ (E_seq : ℕ → X → ℝ),
      (∀ i : ℕ, E_seq i ∈ looseDualEClass Φ' Φ'') →
      ∃ (φ : ℕ → ℕ) (F : X → ℝ),
        StrictMono φ ∧ F ∈ looseDualEClass Φ' Φ'' ∧
        ∀ x : X, Tendsto (fun k ↦ E_seq (φ k) x) atTop (𝓝 (F x)) := by
    intro E_seq hE_seq
    choose u hu_mem hu_eq using fun i ↦ hdual_to_tpX (E_seq i) (hE_seq i)
    obtain ⟨u_star, hu_star_mem, φ, hφ_mono, hφ_tend⟩ := htp_X_comp.tendsto_subseq hu_mem
    refine ⟨φ, dualEVar Ψ u_star, hφ_mono, htp_X_to_dual u_star hu_star_mem, fun x ↦ ?_⟩
    have hfun : (fun k ↦ E_seq (φ k) x) = fun k ↦ 1 - inner ℝ (u (φ k)) (Ψ x) := by
      ext k; rw [← hu_eq (φ k), dualEVar_apply]
    rw [hfun, dualEVar_apply]
    exact tendsto_const_nhds.sub (hφ_tend.inner tendsto_const_nhds)
  obtain ⟨M_norm, hM_norm⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp (isCompact_range hΨ_cont).isBounded
  let B : ℝ := max M_norm 0 + 1
  have hB_pos : 0 < B := by positivity
  have hΨ_le_B : ∀ x : X, ‖Ψ x‖ ≤ B := fun x ↦ by
    have hx := hM_norm ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    linarith [le_max_left M_norm 0]
  have h0_tp : (0 : Euc d) ∈ tildeProj X :=
    ⟨⟨0, 0, fun _ ↦ le_rfl, by simp⟩,
      by rw [lambdaSet_self Ψ, mem_lambdaFull_iff]; intro _; simp⟩
  have _ : Nonempty (tildeProj X) := ⟨⟨0, h0_tp⟩⟩
  let u_seq : ℕ → tildeProj X := TopologicalSpace.denseSeq (tildeProj X)
  have hu_dense : DenseRange u_seq := TopologicalSpace.denseRange_denseSeq (tildeProj X)
  let Ehat : ℕ → X → ℝ := fun i ↦ dualEVar Ψ (u_seq i).1
  have hEhat_mem : ∀ i, Ehat i ∈ looseDualEClass Φ' Φ'' :=
    fun i ↦ htp_X_to_dual (u_seq i).1 (u_seq i).2
  have hEhat_dense :
      ∀ F ∈ looseDualEClass Φ' Φ'', ∀ ε > 0, ∃ i : ℕ, ∀ x : X, |F x - Ehat i x| < ε := by
    intro F hF ε hε
    obtain ⟨v, hv, rfl⟩ := hdual_to_tpX F hF
    obtain ⟨_, hi_ball, ⟨i, rfl⟩⟩ :=
      hu_dense.inter_open_nonempty (Metric.ball (⟨v, hv⟩ : tildeProj X) (ε / B))
        Metric.isOpen_ball ⟨⟨v, hv⟩, Metric.mem_ball_self (div_pos hε hB_pos)⟩
    have hdist : ‖(u_seq i).1 - v‖ < ε / B := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hi_ball
    refine ⟨i, fun x ↦ ?_⟩
    have hdiff : dualEVar Ψ v x - Ehat i x = inner ℝ ((u_seq i).1 - v) (Ψ x) := by
      simp [Ehat, dualEVar_apply, inner_sub_left]
    rw [hdiff]
    calc
      |inner ℝ ((u_seq i).1 - v) (Ψ x)|
        ≤ ‖(u_seq i).1 - v‖ * ‖Ψ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(u_seq i).1 - v‖ * B := mul_le_mul_of_nonneg_left (hΨ_le_B x) (norm_nonneg _)
      _ < (ε / B) * B := mul_lt_mul_of_pos_right hdist hB_pos
      _ = ε := div_mul_cancel₀ ε hB_pos.ne'
  have hopt2 : ∀ ε > 0, ∃ F ∈ looseDualEClass Φ' Φ'', ∀ x : X, E x ≤ F x + ε := by
    by_contra! hopt1
    obtain ⟨ε, hε, hall⟩ := hopt1
    choose x_seq hx_seq using fun i ↦ hall (Ehat i) (hEhat_mem i)
    obtain ⟨F, hF_mem, hF_ge⟩ := hloose_dilemma (countable_range x_seq)
    obtain ⟨i_star, hi_star⟩ := hEhat_dense F hF_mem ε hε
    have hgt : Ehat i_star (x_seq i_star) + ε < F (x_seq i_star) :=
      (hx_seq i_star).trans_le (hF_ge (x_seq i_star) ⟨i_star, rfl⟩)
    have hlt : F (x_seq i_star) - Ehat i_star (x_seq i_star) < ε :=
      (le_abs_self _).trans_lt (hi_star (x_seq i_star))
    linarith
  choose E_seq hE_seq_mem hE_seq_le using
    fun k : ℕ ↦ hopt2 ((k + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
  obtain ⟨φ, F_star, hφ_mono, hF_star_mem, hφ_tend⟩ := hloose_seccomp E_seq hE_seq_mem
  refine ⟨F_star, hF_star_mem, fun x ↦ ?_⟩
  have hinv_tend : Tendsto (fun j : ℕ ↦ ((φ j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (hφ_mono.add_const 1).tendsto_atTop)
  have hsum_tend :
      Tendsto (fun j : ℕ ↦ E_seq (φ j) x + ((φ j + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (F_star x)) := by
    simpa using (hφ_tend x).add hinv_tend
  exact (isClosed_Ici (a := E x)).mem_of_tendsto hsum_tend
    (Eventually.of_forall fun j ↦ hE_seq_le (φ j) x)

/-- Compact-domain case of **Proposition 6** (`prop:loosely`, `main.tex:568–571, 884–889`):
for a compact set `X ⊆ ℝⁿ` and a proper loose constraint pair `(Φ', Φ'')` for `H`, the optimal
e-class exists and coincides with `looseDualEClass Φ' Φ''`. -/
theorem prop_comp_loosely {n m' m'' : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') :
    IsOptimalEClass X H (looseDualEClass Φ' Φ'') := by
  have hmaj := looseDualEClass_isMajorising_of_isCompact_properLoose hX hΦ
  have hmax := looseDualEClass_subset_maxEVars hX.isClosed hΦ
  exact isOptimalEClass_iff.mpr ⟨hmaj, fun _ hEe' ↦ hmax.trans (lemma_maxopt.1 _ hEe')⟩

end Papers.arxiv_2412_21125
