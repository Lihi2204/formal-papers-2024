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
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2412_21125.InformationProjection
import Papers.arxiv_2412_21125.LooseCompact
import Papers.arxiv_2412_21125.LooseCone
import Papers.arxiv_2412_21125.OptimalDual
import Papers.arxiv_2412_21125.ProperlyConstrained
import Papers.arxiv_2412_21125.TestingGame
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Optimality of the Dual E-Class for Loosely Constrained Hypotheses

This module completes the proof of Proposition 6 (`prop:loosely`) and Appendix C (`app:loose`)
from Eugenio Clerico, *Optimal e-value testing for properly constrained hypotheses*
(`arXiv:2412.21125v3`), on general closed domains `X ⊆ ℝⁿ`, under standard Lean axioms:

- Projecting `(Φ', Φ'')` onto `Span (pairConstraint Φ' Φ'')` produces a minimal tight
  constraint `Ψ` for the auxiliary sub-hypothesis `H' = {P ∈ 𝒫_Φ | ⟨P, Φ⟩ = 0}` with a
  Farkas-closed projected dual cone `KCone` (`isClosed_proj_pairCone`).
- Exhausting `X` by compact matching supersets `K i = (X ∩ closedBall 0 (i + 1)) ∪ Sstar` of a
  compactness-inducing core `Sstar` (`lemma_mincomp`), applying compact loose duality
  (`prop_comp_loosely`) on each `K i`, and extracting a limit in `KCone ∩ lambdaSet Ψ X` via
  `exists_limit_proj_lambdaSet` yields `prop_loosely` and
  `exists_optimalEClass_of_isProperlyLooselyConstrained`.

## Main declarations

- `Papers.«arxiv-2412.21125».prop_loosely`
- `Papers.«arxiv-2412.21125».exists_optimalEClass_of_isProperlyLooselyConstrained`

## Source correspondence

- Subsection 9.2 (`sec:extensions`, `main.tex:568–571`) and Appendix C (`app:loose`,
  `main.tex:880–890`): `prop_loosely` (`prop:loosely`) and
  `exists_optimalEClass_of_isProperlyLooselyConstrained`.

## Formalization Notes

- In `prop:loosely` (`main.tex:568–571, 887`), assuming only `IsProperlyLooselyConstrained X H`
  and `IsLooseConstraintPair X H Φ' Φ''` does not imply `IsProperLooseConstraintPair X H Φ' Φ''`
  or optimality of `looseDualEClass Φ' Φ''` (see
  `Papers.«arxiv-2412.21125».prop_loosely_nonproper_counterexample`); `prop_loosely` therefore
  requires `IsProperLooseConstraintPair X H Φ' Φ''`.
- In `main.tex:889`, `looseLambda Φ' Φ''` need not be compact when `pairConstraint Φ' Φ''` is
  non-minimal (see
  `Papers.«arxiv-2412.21125».looseLambda_unbounded_of_isProperLooseConstraintPair`). The proof
  here projects dual parameters onto `Span (pairConstraint Φ' Φ'')` and invokes
  `isClosed_proj_pairCone`.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Prob (n : ℕ) := ProbabilityMeasure (EuclideanSpace ℝ (Fin n))

/-- **Proposition 9.3** (`prop:loosely`, `main.tex:568–571, 880–890`): For any closed set
`X ⊆ ℝⁿ` and any proper loose constraint pair `(Φ', Φ'')` for a hypothesis `H` on `X`, the
optimal e-class exists and coincides with `looseDualEClass Φ' Φ''`. -/
theorem prop_loosely {n m' m'' : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ' : X → EuclideanSpace ℝ (Fin m')} {Φ'' : X → EuclideanSpace ℝ (Fin m'')}
    (hΦ : IsProperLooseConstraintPair X H Φ' Φ'') :
    IsOptimalEClass X H (looseDualEClass Φ' Φ'') := by
  classical
  have hsub_max : looseDualEClass Φ' Φ'' ⊆ maxEVars X H := looseDualEClass_subset_maxEVars hX hΦ
  suffices hmaj : IsMajorisingEClass X H (looseDualEClass Φ' Φ'') from
    isOptimalEClass_iff.mpr ⟨hmaj, fun _ hEe' ↦ hsub_max.trans (lemma_maxopt.1 _ hEe')⟩
  refine isMajorisingEClass_iff.mpr
    ⟨looseDualEClass_subset_eVars hX hΦ.isLooseConstraintPair, fun E hE ↦ ?_⟩
  let Φ := pairConstraint Φ' Φ''
  let H' : Set (Prob n) := {P ∈ probPhi X Φ | expectVec X P Φ = 0}
  obtain ⟨-, hProp', hH'_prop⟩ := exists_tightConstraint_from_properLoose hX hΦ
  have hH'_prop' : IsProperlyConstrained X H' := hH'_prop
  obtain ⟨-, h0_relint⟩ := isProperConstraint_iff.mp hProp'
  obtain ⟨-, hΦ'_cont, hΦ''_cont, -, -⟩ := isProperLooseConstraintPair_iff.mp hΦ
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
  have hmin := lemma_mincomp hX hH'_prop' hΨ_con
  obtain ⟨Sstar, hSstar_fin, hSstar_match, hSstar_comp⟩ := hmin.2.1.mp hΨ_min
  obtain ⟨hcore_comp, hcore_match⟩ := hmin.2.2 Sstar hSstar_fin hSstar_match hSstar_comp
  have hSstarX : Sstar ⊆ X := (isMatchingSet_iff.mp hSstar_match).2.1
  let K : ℕ → Set (Euc n) := fun i ↦ (X ∩ Metric.closedBall 0 (i + 1 : ℝ)) ∪ Sstar
  have hSstar_sub_K : ∀ i, Sstar ⊆ K i := fun _ ↦ subset_union_right
  have hK_sub_X : ∀ i, K i ⊆ X := fun _ ↦ union_subset inter_subset_left hSstarX
  have hK_compact : ∀ i, IsCompact (K i) := fun i ↦
    ((isCompact_closedBall (0 : Euc n) (i + 1 : ℝ)).of_isClosed_subset
      (hX.inter Metric.isClosed_closedBall) inter_subset_right).union hSstar_fin.isCompact
  have hK_mono : Monotone K := fun i j hij ↦ by
    refine union_subset_union_left Sstar (inter_subset_inter_right X ?_)
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hK_union : (⋃ i : ℕ, K i) = X := by
    apply Subset.antisymm (iUnion_subset hK_sub_X)
    intro z hzX
    obtain ⟨i₀, hi₀⟩ := exists_nat_ge ‖z‖
    refine mem_iUnion.mpr ⟨i₀, Or.inl ⟨hzX, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hex_u : ∀ i : ℕ, ∃ u ∈ tildeProj (K i),
      ∀ x : X, (x : Euc n) ∈ K i → E x ≤ 1 - inner ℝ u (Ψ x) := by
    intro i
    have hKi_closed : IsClosed (K i) := (hK_compact i).isClosed
    have hPair_Ki : IsProperLooseConstraintPair (K i) (restrictHyp H (K i))
        (restrictFun (hK_sub_X i) Φ') (restrictFun (hK_sub_X i) Φ'') :=
      isProperLooseConstraintPair_restrict_of_isMatchingSet hX hΦ hjΨ hΨ_con hKi_closed
        (hK_sub_X i) (hcore_match (K i) hKi_closed (hSstar_sub_K i) (hK_sub_X i))
    have hEKi : restrictFun (hK_sub_X i) E ∈ eVars (K i) (restrictHyp H (K i)) :=
      restrictFun_mem_eVars hX hKi_closed (hK_sub_X i) hE
    have hopt := prop_comp_loosely (hK_compact i) hPair_Ki
    obtain ⟨F, hF_mem, hF_maj⟩ :=
      (isMajorisingEClass_iff.mp (isOptimalEClass_iff.mp hopt).1).2
        (restrictFun (hK_sub_X i) E) hEKi
    obtain ⟨⟨p₁, p₂⟩, hp_lam, hp_eq⟩ := mem_looseDualEClass_iff.mp hF_mem
    obtain ⟨hp₂, hnn⟩ := mem_looseLambda_iff.mp hp_lam
    refine ⟨proj (pairVec p₁ p₂), ⟨⟨p₁, p₂, hp₂, rfl⟩, mem_lambdaSet_iff.mpr fun x hxKi ↦ ?_⟩,
      fun x hxKi ↦ ?_⟩
    · have hs := hnn ⟨x.1, hxKi⟩
      rw [looseDualEVar_apply, restrictFun_apply, restrictFun_apply] at hs
      have heq := hproj_dual p₁ p₂ x
      rw [dualEVar_apply, looseDualEVar_apply] at heq
      linarith
    · have hge := hF_maj ⟨x.1, hxKi⟩
      rw [← hp_eq, looseDualEVar_apply, restrictFun_apply, restrictFun_apply,
        restrictFun_apply] at hge
      have heq := hproj_dual p₁ p₂ x
      rw [dualEVar_apply, looseDualEVar_apply] at heq
      have hx_eq : (⟨x.1, hK_sub_X i hxKi⟩ : X) = x := Subtype.ext rfl
      rw [hx_eq] at hge
      linarith
  choose u hu_tp hu_maj using hex_u
  have hK0_comp : IsCompact (tildeProj (K 0)) :=
    (hcore_comp (K 0) (hSstar_sub_K 0) (hK_sub_X 0)).of_isClosed_subset (htp_closed (K 0))
      inter_subset_right
  obtain ⟨u_star, hu_star_D, hu_star_maj⟩ :=
    exists_limit_proj_lambdaSet Ψ hKCone_closed K hK_mono hK0_comp E u hu_tp hu_maj
  rw [hK_union] at hu_star_D
  refine ⟨dualEVar Ψ u_star, htp_X_to_dual u_star hu_star_D, fun x ↦ ?_⟩
  rw [dualEVar_apply]
  exact hu_star_maj x (hK_union.symm ▸ x.2)

/-- Existence of the optimal e-class for every properly loosely constrained hypothesis on a closed
set `X ⊆ ℝⁿ` (`prop:loosely`, `main.tex:568–571, 884–890`). -/
theorem exists_optimalEClass_of_isProperlyLooselyConstrained {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyLooselyConstrained X H) :
    ∃ Ee, IsOptimalEClass X H Ee := by
  obtain ⟨_, _, Φ', Φ'', hΦ⟩ := isProperlyLooselyConstrained_iff.mp hH
  exact ⟨looseDualEClass Φ' Φ'', prop_loosely hX hΦ⟩

end Papers.arxiv_2412_21125
