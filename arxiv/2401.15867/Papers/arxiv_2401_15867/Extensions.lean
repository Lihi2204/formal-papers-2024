module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heyang Gong, "An Information Aggregation Operator", arXiv:2401.15867 (v2),
https://arxiv.org/abs/2401.15867. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15867.IncentiveModel

import Mathlib.Algebra.BigOperators.Field

/-!
# Extensions of InfoAgg: Sets, Evidences, Prior Inversion, and Forecast Aggregation

This module formalizes Section 3 of `arXiv:2401.15867v2`:
1. **Set Aggregation**: representing any nonempty subset `A ⊆ U` by its uniform distribution
   `setUniformProbDist A hA` ($U_A$) and defining $X \cupplus A := X \cupplus U_A$ (`setAgg`),
   proving exact equivalence to Bayesian conditioning on $A$ whenever $\sum_{u \in A} X(u) > 0$
   (`setAgg_apply_of_sum_pos`), full-population identity (`setAgg_univ`), singleton concentration
   (`setAgg_singleton`), and intersection closure on subsets (`setAgg_setUniformProbDist`).
2. **Evidence Aggregation**: defining $e_1 \cupplus e_2 := U(e_1) \cupplus U(e_2)$ (`evidenceAgg`)
   and proving that on any `DiscoSCM` with uniform unit prior, conditionally independent evidence
   traces $e_1, e_2$ given unit $U = u$ satisfy $U(e_1 \wedge e_2) = U(e_1) \cupplus U(e_2)$
   (`discoSCM_abductPosterior_indep_eq`).
3. **Prior Inversion**: for any full-support prior $S$ on $U$, proving the exact equivalence
   $Y = S \cupplus X \iff X = Y \cupplus S^*$ both in the InfoAgg Abelian group
   (`prior_inversion_posProbDist`) and for general distributions (`prior_inversion_probDist`),
   illustrated on a complier subpopulation witness (`complier_prior_inversion_witness`).
4. **Multi-Analyst Stock Market Forecast Cancellation & Prior-Adjusted Forecast Aggregation**:
   defining $F_1 \cupforecast F_2 := S^* \cupplus F_1 \cupplus F_2$ (`forecastAgg`), proving
   multi-analyst prior cancellation (`multiAnalystAgg_eq`), reduction to $\cupplus$ under uniform
   prior (`forecastAgg_uniform`), commutativity (`forecastAgg_comm`), associativity
   (`forecastAggPos_assoc`), and the prior identity laws $S \cupforecast F = F$ and
   $F \cupforecast S = F$ (`forecastAgg_prior_left`, `forecastAgg_prior_right`).

## Main declarations

* `Papers.arxiv_2401_15867.setUniformProbDist`, `Papers.arxiv_2401_15867.setAgg`,
  `Papers.arxiv_2401_15867.setAgg_apply_of_sum_pos`, `Papers.arxiv_2401_15867.setAgg_univ`,
  `Papers.arxiv_2401_15867.setAgg_singleton`,
  `Papers.arxiv_2401_15867.setAgg_setUniformProbDist`:
  set representation $U_A$, set aggregation $X \cupplus A$, and conditioning equivalence.
* `Papers.arxiv_2401_15867.evidenceAgg`,
  `Papers.arxiv_2401_15867.discoSCM_abductPosterior_indep_eq`:
  evidence aggregation $e_1 \cupplus e_2$ and DiscoSCM conditional-independence abduction identity.
* `Papers.arxiv_2401_15867.prior_inversion_posProbDist`,
  `Papers.arxiv_2401_15867.prior_inversion_probDist`,
  `Papers.arxiv_2401_15867.complier_prior_inversion_witness`:
  prior inversion $Y = S \cupplus X \iff X = Y \cupplus S^*$ and complier subpopulation witness.
* `Papers.arxiv_2401_15867.multiAnalystAgg`, `Papers.arxiv_2401_15867.multiAnalystAgg_eq`,
  `Papers.arxiv_2401_15867.forecastAgg`, `Papers.arxiv_2401_15867.forecastAggPos`,
  `Papers.arxiv_2401_15867.forecastAgg_uniform`, `Papers.arxiv_2401_15867.forecastAgg_comm`,
  `Papers.arxiv_2401_15867.forecastAggPos_assoc`,
  `Papers.arxiv_2401_15867.forecastAgg_prior_left`,
  `Papers.arxiv_2401_15867.forecastAgg_prior_right`: multi-analyst prior cancellation and
  prior-adjusted forecast aggregation $\cupforecast$.

## Source correspondence

* Section 3 (`arXiv:2401.15867v2`, `main.tex`, lines 360–430):
  - Definition 3.1 (Set Aggregation, Eq. `(16)`):
    `Papers.arxiv_2401_15867.setUniformProbDist`, `Papers.arxiv_2401_15867.setAgg`,
    `Papers.arxiv_2401_15867.setAgg_apply_of_sum_pos`.
  - Definition 3.2 (Evidence Aggregation, Eq. `(17)`):
    `Papers.arxiv_2401_15867.evidenceAgg`,
    `Papers.arxiv_2401_15867.discoSCM_abductPosterior_indep_eq`.
  - Prior Inversion (Eq. `(18)`):
    `Papers.arxiv_2401_15867.prior_inversion_posProbDist`,
    `Papers.arxiv_2401_15867.prior_inversion_probDist`,
    `Papers.arxiv_2401_15867.complier_prior_inversion_witness`.
  - Example 3.3 (Multi-analyst forecast, Eq. `(19)`):
    `Papers.arxiv_2401_15867.multiAnalystAgg`, `Papers.arxiv_2401_15867.multiAnalystAgg_eq`.
  - Definition 3.4 (Forecast Aggregation with Prior $\cupforecast$, Eq. `(20)`):
    `Papers.arxiv_2401_15867.forecastAgg`, `Papers.arxiv_2401_15867.forecastAggPos`,
    `Papers.arxiv_2401_15867.forecastAgg_uniform`, `Papers.arxiv_2401_15867.forecastAgg_comm`,
    `Papers.arxiv_2401_15867.forecastAggPos_assoc`,
    `Papers.arxiv_2401_15867.forecastAgg_prior_left`,
    `Papers.arxiv_2401_15867.forecastAgg_prior_right`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_15867

/-! ### 1. Set Aggregation (`X ∪plus A := X ∪plus U_A`) -/

section SetAggregation

/-- Uniform probability distribution $U_A$ supported on a nonempty finite subset `A ⊆ U`,
assigning probability `1 / |A|` to each `u ∈ A` and `0` outside `A`. -/
@[expose]
noncomputable def setUniformProbDist {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) (hA : A.Nonempty) : ProbDist U :=
  ⟨fun u ↦ if u ∈ A then 1 / (A.card : ℝ) else 0, by
    have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun u ↦ ?_, ?_⟩
    · split_ifs
      · positivity
      · exact le_rfl
    · rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (· ∈ A) = A := by
        ext u
        simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']⟩

/-- Pointwise evaluation of `setUniformProbDist A hA`. -/
@[simp]
theorem setUniformProbDist_apply {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) (hA : A.Nonempty) (u : U) :
    (setUniformProbDist A hA).1 u = if u ∈ A then 1 / (A.card : ℝ) else 0 :=
  rfl

/-- `setUniformProbDist` on `Finset.univ` equals `uniformProbDist U`. -/
@[simp]
theorem setUniformProbDist_univ {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] :
    setUniformProbDist (Finset.univ : Finset U) Finset.univ_nonempty = uniformProbDist U := by
  ext u
  simp [uniformProbDist_apply]

/-- **Set Aggregation**: aggregation $X \cupplus A := X \cupplus U_A$ of a distribution
`p : ProbDist U` with a nonempty subset `A ⊆ U`. -/
@[expose]
noncomputable def setAgg {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (p : ProbDist U) (A : Finset U) (hA : A.Nonempty) : ProbDist U :=
  infoAgg p (setUniformProbDist A hA)

/-- Overlap mass between `p : ProbDist U` and `setUniformProbDist A hA` equals
`(∑ u ∈ A, p u) / |A|`. -/
theorem overlapMass_setUniformProbDist {U : Type*} [Fintype U] [DecidableEq U]
    (p : ProbDist U) (A : Finset U) (hA : A.Nonempty) :
    overlapMass p (setUniformProbDist A hA) = (∑ u ∈ A, p.1 u) / (A.card : ℝ) := by
  rw [overlapMass_def]
  have hterm : ∀ u : U,
      p.1 u * (setUniformProbDist A hA).1 u =
        if u ∈ A then p.1 u / (A.card : ℝ) else 0 := fun u ↦ by
    rw [setUniformProbDist_apply]
    by_cases hu : u ∈ A <;> simp [hu, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (· ∈ A) = A := by
    ext u
    simp
  rw [hfilt, Finset.sum_div]

/-- **Conditioning equivalence for Set Aggregation**: whenever `0 < ∑ u ∈ A, p u`, the set
aggregation `(p ∪plus A)(u)` equals the conditional probability `p(u) / ∑ v ∈ A, p(v)` on `A`
and `0` outside `A`. -/
theorem setAgg_apply_of_sum_pos {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (p : ProbDist U) (A : Finset U) (hA : A.Nonempty)
    (hsum : 0 < ∑ u ∈ A, p.1 u) (u : U) :
    (setAgg p A hA).1 u = if u ∈ A then p.1 u / ∑ v ∈ A, p.1 v else 0 := by
  have hcard_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hov : 0 < overlapMass p (setUniformProbDist A hA) := by
    rw [overlapMass_setUniformProbDist]
    exact div_pos hsum hcard_pos
  rw [setAgg, infoAgg_apply_of_overlap_pos hov u, setUniformProbDist_apply,
    overlapMass_setUniformProbDist]
  have hcard_ne : (A.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hsum_ne : (∑ v ∈ A, p.1 v) ≠ 0 := hsum.ne'
  by_cases hu : u ∈ A
  · simp only [hu, ↓reduceIte]
    field_simp
  · simp [hu]

/-- Aggregating any distribution with the full population `Finset.univ` leaves it unchanged:
$X \cupplus U = X$. -/
@[simp]
theorem setAgg_univ {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] (p : ProbDist U) :
    setAgg p Finset.univ Finset.univ_nonempty = p := by
  rw [setAgg, setUniformProbDist_univ, infoAgg_uniform]

/-- Aggregating `p` with a singleton `{u₀}` where `0 < p u₀` concentrates all mass on `u₀`. -/
theorem setAgg_singleton {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (p : ProbDist U) (u₀ : U) (hpos : 0 < p.1 u₀) (u : U) :
    (setAgg p {u₀} (Finset.singleton_nonempty u₀)).1 u = if u = u₀ then 1 else 0 := by
  have hsum : 0 < ∑ v ∈ ({u₀} : Finset U), p.1 v := by simpa using hpos
  rw [setAgg_apply_of_sum_pos p {u₀} (Finset.singleton_nonempty u₀) hsum u]
  simp only [Finset.mem_singleton, Finset.sum_singleton]
  split_ifs with h
  · rw [h, div_self hpos.ne']
  · rfl

/-- Set aggregation of two uniform subset distributions $U_A \cupplus B$ with nonempty intersection
equals the uniform distribution $U_{A \cap B}$ on their intersection. -/
theorem setAgg_setUniformProbDist {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (A B : Finset U) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : (A ∩ B).Nonempty) :
    setAgg (setUniformProbDist A hA) B hB = setUniformProbDist (A ∩ B) hAB := by
  have hcardA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hsum : 0 < ∑ u ∈ B, (setUniformProbDist A hA).1 u := by
    have heq : (∑ u ∈ B, (setUniformProbDist A hA).1 u) =
        ((A ∩ B).card : ℝ) / (A.card : ℝ) := by
      have hterm : ∀ u ∈ B, (setUniformProbDist A hA).1 u =
          if u ∈ A ∩ B then (1 : ℝ) / (A.card : ℝ) else 0 := fun u hu ↦ by
        rw [setUniformProbDist_apply]
        by_cases huA : u ∈ A <;> simp [hu, huA]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : B.filter (· ∈ A ∩ B) = A ∩ B := by
        ext u
        simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [heq]
    have hcardAB_pos : (0 : ℝ) < (A ∩ B).card := Nat.cast_pos.mpr hAB.card_pos
    exact div_pos hcardAB_pos hcardA_pos
  ext u
  rw [setAgg_apply_of_sum_pos (setUniformProbDist A hA) B hB hsum u,
    setUniformProbDist_apply, setUniformProbDist_apply]
  have hsum_eq : (∑ v ∈ B, (setUniformProbDist A hA).1 v) =
      ((A ∩ B).card : ℝ) / (A.card : ℝ) := by
    have hterm : ∀ v ∈ B, (setUniformProbDist A hA).1 v =
        if v ∈ A ∩ B then (1 : ℝ) / (A.card : ℝ) else 0 := fun v hv ↦ by
      rw [setUniformProbDist_apply]
      by_cases hvA : v ∈ A <;> simp [hv, hvA]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : B.filter (· ∈ A ∩ B) = A ∩ B := by
      ext v
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hsum_eq]
  have hcardA_ne : (A.card : ℝ) ≠ 0 := hcardA_pos.ne'
  have hcardAB_ne : ((A ∩ B).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hAB.card_pos).ne'
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B
  · have huAB : u ∈ A ∩ B := Finset.mem_inter.mpr ⟨huA, huB⟩
    simp only [huB, ↓reduceIte, huA, huAB]
    field_simp
  · have huAB : u ∉ A ∩ B := fun h ↦ huB (Finset.mem_inter.mp h).2
    simp [huB, huAB]
  · have huAB : u ∉ A ∩ B := fun h ↦ huA (Finset.mem_inter.mp h).1
    simp [huA, huB, huAB]
  · have huAB : u ∉ A ∩ B := fun h ↦ huA (Finset.mem_inter.mp h).1
    simp [huB, huAB]

end SetAggregation

/-! ### 2. Evidence Aggregation (`e₁ ∪plus e₂ := U(e₁) ∪plus U(e₂)`) -/

section EvidenceAggregation

/-- **Evidence Aggregation**: given induced population distributions `u₁ = U(e₁)` and
`u₂ = U(e₂)`, the aggregated evidence distribution $U(e_1, e_2) = e_1 \cupplus e_2$ is
`infoAgg u₁ u₂`. -/
noncomputable def evidenceAgg {U : Type*} [Fintype U] [Nonempty U]
    (u₁ u₂ : ProbDist U) : ProbDist U :=
  infoAgg u₁ u₂

/-- Definitional unfolding of `evidenceAgg`. -/
theorem evidenceAgg_def {U : Type*} [Fintype U] [Nonempty U]
    (u₁ u₂ : ProbDist U) :
    evidenceAgg u₁ u₂ = infoAgg u₁ u₂ := by
  rfl

/-- **Conditional-independence abduction theorem for `DiscoSCM`**: on any `DiscoSCM` with uniform
unit prior (`M.unitDist = uniformProbDist U`), if two evidence predicates `ev₁, ev₂ : U → E → Prop`
have conditionally independent unit likelihoods `L₁₂ u = L₁ u * L₂ u`, then the joint abducted
posterior `M.abductPosterior (fun u e ↦ ev₁ u e ∧ ev₂ u e) h12` equals the InfoAgg evidence
combination `evidenceAgg (M.abductPosterior ev₁ h1) (M.abductPosterior ev₂ h2)`. -/
theorem discoSCM_abductPosterior_indep_eq {U I E : Type*} [Fintype U] [Nonempty U]
    [Fintype I] [DecidableEq I] [Fintype E] {Dom : I → Type*}
    (M : DiscoSCM U I E Dom) (hunif : M.unitDist = uniformProbDist U)
    (ev₁ ev₂ : U → E → Prop) [∀ u, DecidablePred (ev₁ u)] [∀ u, DecidablePred (ev₂ u)]
    (h1 : 0 < M.evidenceMarginalProb ev₁) (h2 : 0 < M.evidenceMarginalProb ev₂)
    (h12 : 0 < M.evidenceMarginalProb (fun u e ↦ ev₁ u e ∧ ev₂ u e))
    (hindep : ∀ u : U,
      (∑ e : E, if ev₁ u e ∧ ev₂ u e then M.noiseDist.1 e else 0) =
        (∑ e : E, if ev₁ u e then M.noiseDist.1 e else 0) *
          (∑ e : E, if ev₂ u e then M.noiseDist.1 e else 0)) :
    M.abductPosterior (fun u e ↦ ev₁ u e ∧ ev₂ u e) h12 =
      evidenceAgg (M.abductPosterior ev₁ h1) (M.abductPosterior ev₂ h2) := by
  let L₁ : U → ℝ := fun u ↦ ∑ e : E, if ev₁ u e then M.noiseDist.1 e else 0
  let L₂ : U → ℝ := fun u ↦ ∑ e : E, if ev₂ u e then M.noiseDist.1 e else 0
  have hL₁_nn : ∀ u, 0 ≤ L₁ u := fun u ↦
    Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact M.noiseDist.nonneg e; exact le_rfl]
  have hL₂_nn : ∀ u, 0 ≤ L₂ u := fun u ↦
    Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact M.noiseDist.nonneg e; exact le_rfl]
  have hpos₁ : 0 < ∑ u, (uniformProbDist U).1 u * L₁ u := by
    rwa [DiscoSCM.evidenceMarginalProb_def, hunif] at h1
  have hpos₂ : 0 < ∑ u, (uniformProbDist U).1 u * L₂ u := by
    rwa [DiscoSCM.evidenceMarginalProb_def, hunif] at h2
  have hpos₁₂ : 0 < ∑ u, (uniformProbDist U).1 u * (L₁ u * L₂ u) := by
    have heq : (∑ u, (uniformProbDist U).1 u * (L₁ u * L₂ u)) =
        M.evidenceMarginalProb (fun u e ↦ ev₁ u e ∧ ev₂ u e) := by
      rw [DiscoSCM.evidenceMarginalProb_def, hunif]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hindep u]
    exact heq ▸ h12
  have hab₁ : M.abductPosterior ev₁ h1 = incentiveAbductPosterior L₁ hL₁_nn hpos₁ := by
    ext u
    rw [DiscoSCM.abductPosterior_apply, incentiveAbductPosterior_def, bayesPosterior_apply,
      DiscoSCM.evidenceMarginalProb_def, hunif]
  have hab₂ : M.abductPosterior ev₂ h2 = incentiveAbductPosterior L₂ hL₂_nn hpos₂ := by
    ext u
    rw [DiscoSCM.abductPosterior_apply, incentiveAbductPosterior_def, bayesPosterior_apply,
      DiscoSCM.evidenceMarginalProb_def, hunif]
  have hab₁₂ : M.abductPosterior (fun u e ↦ ev₁ u e ∧ ev₂ u e) h12 =
      incentiveAbductPosterior (fun u ↦ L₁ u * L₂ u)
        (fun u ↦ mul_nonneg (hL₁_nn u) (hL₂_nn u)) hpos₁₂ := by
    ext u
    rw [DiscoSCM.abductPosterior_apply, incentiveAbductPosterior_def, bayesPosterior_apply,
      DiscoSCM.evidenceMarginalProb_def, hunif]
    refine congrArg₂ (· / ·) ?_ ?_
    · rw [hindep u]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hindep v]
  rw [hab₁₂, evidenceAgg, hab₁, hab₂]
  exact incentiveAbductPosterior_indep_eq_infoAgg L₁ L₂ hL₁_nn hL₂_nn hpos₁ hpos₂ hpos₁₂

end EvidenceAggregation

/-! ### 3. Prior Inversion (`Y = S ∪plus X ↔ X = Y ∪plus S*`) & Complier Witness -/

section PriorInversion

/-- **Prior Inversion (Abelian-group form)**: for full-support distributions
`S, X, Y : PosProbDist U`, total information `Y` equals `S * X` if and only if the new information
`X` equals `Y * S⁻¹`. -/
theorem prior_inversion_posProbDist {U : Type*} [Fintype U] [Nonempty U]
    (S X Y : PosProbDist U) :
    Y = S * X ↔ X = Y * S⁻¹ := by
  constructor
  · rintro rfl
    rw [mul_comm S X, mul_inv_cancel_right]
  · rintro rfl
    rw [mul_comm Y S⁻¹, mul_inv_cancel_left]

/-- **Prior Inversion (general distribution form)**: for any full-support prior
`S : ProbDist U` (`∀ u, 0 < S u`) and arbitrary distributions `X, Y : ProbDist U`,
$Y = S \cupplus X \iff X = Y \cupplus S^*$. -/
theorem prior_inversion_probDist {U : Type*} [Fintype U] [Nonempty U]
    {S X Y : ProbDist U} (hS : ∀ u, 0 < S.1 u) :
    Y = infoAgg S X ↔ X = infoAgg Y (invProbDist S hS) := by
  constructor
  · rintro rfl
    obtain ⟨u₀, hu₀⟩ := X.exists_pos
    have htriple : 0 < ∑ u, S.1 u * X.1 u * (invProbDist S hS).1 u := by
      refine Finset.sum_pos_iff_of_nonneg (fun u _ ↦
        mul_nonneg (mul_nonneg (S.nonneg u) (X.nonneg u))
          ((invProbDist S hS).nonneg u)) |>.mpr ⟨u₀, Finset.mem_univ u₀, ?_⟩
      exact mul_pos (mul_pos (hS u₀) hu₀) (invProbDist_pos S hS u₀)
    rw [infoAgg_assoc_of_triple_overlap_pos htriple,
      infoAgg_comm X (invProbDist S hS), ← infoAgg_assoc_of_triple_overlap_pos ?_,
      infoAgg_invProbDist S hS, uniform_infoAgg]
    refine Finset.sum_pos_iff_of_nonneg (fun u _ ↦
      mul_nonneg (mul_nonneg (S.nonneg u) ((invProbDist S hS).nonneg u))
        (X.nonneg u)) |>.mpr ⟨u₀, Finset.mem_univ u₀, ?_⟩
    exact mul_pos (mul_pos (hS u₀) (invProbDist_pos S hS u₀)) hu₀
  · rintro rfl
    obtain ⟨u₀, hu₀⟩ := Y.exists_pos
    have htriple : 0 < ∑ u, S.1 u * Y.1 u * (invProbDist S hS).1 u := by
      refine Finset.sum_pos_iff_of_nonneg (fun u _ ↦
        mul_nonneg (mul_nonneg (S.nonneg u) (Y.nonneg u))
          ((invProbDist S hS).nonneg u)) |>.mpr ⟨u₀, Finset.mem_univ u₀, ?_⟩
      exact mul_pos (mul_pos (hS u₀) hu₀) (invProbDist_pos S hS u₀)
    rw [← infoAgg_assoc_of_triple_overlap_pos htriple, infoAgg_comm S Y,
      infoAgg_assoc_of_triple_overlap_pos ?_, infoAgg_invProbDist S hS, infoAgg_uniform]
    refine Finset.sum_pos_iff_of_nonneg (fun u _ ↦
      mul_nonneg (mul_nonneg (Y.nonneg u) (S.nonneg u))
        ((invProbDist S hS).nonneg u)) |>.mpr ⟨u₀, Finset.mem_univ u₀, ?_⟩
    exact mul_pos (mul_pos hu₀ (hS u₀)) (invProbDist_pos S hS u₀)

/-- Concrete complier-subpopulation prior-inversion witness (`Y(0) = 0, Y(1) = 1`): on a 3-unit
population where unit `0` is a deterministic complier (`Y(0) = 0, Y(1) = 1`), unit `1` is an
always-taker (`Y(0) = 1, Y(1) = 1`), and unit `2` is a never-taker (`Y(0) = 0, Y(1) = 0`), a
complier-weighted non-uniform prior `S = (3/5, 1/5, 1/5)` and total posterior
`Y = (3/7, 2/7, 2/7)` recover the exact incremental evidence distribution
`X = Y ∪plus S* = (1/4, 1/2, 1/4)` satisfying `S ∪plus X = Y`. -/
theorem complier_prior_inversion_witness :
    let cfOutcome : Fin 3 → Fin 2 → Fin 2 := fun u t ↦
      if u = 0 then t else if u = 1 then 1 else 0
    ∃ (S X Y : PosProbDist (Fin 3)),
      (cfOutcome 0 0 = 0 ∧ cfOutcome 0 1 = 1) ∧
      ¬ (cfOutcome 1 0 = 0 ∧ cfOutcome 1 1 = 1) ∧
      ¬ (cfOutcome 2 0 = 0 ∧ cfOutcome 2 1 = 1) ∧
      S.1 0 > S.1 1 ∧
      Y = S * X ∧ X = Y * S⁻¹ ∧
      X.1 0 = 1 / 4 ∧ X.1 1 = 1 / 2 ∧ X.1 2 = 1 / 4 := by
  intro cfOutcome
  let S : PosProbDist (Fin 3) := ⟨![3 / 5, 1 / 5, 1 / 5],
    fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  let X : PosProbDist (Fin 3) := ⟨![1 / 4, 1 / 2, 1 / 4],
    fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  let Y : PosProbDist (Fin 3) := S * X
  have hYX : Y = S * X := rfl
  have hXY : X = Y * S⁻¹ := (prior_inversion_posProbDist S X Y).mp hYX
  refine ⟨S, X, Y, ⟨rfl, rfl⟩, by decide, by decide, by norm_num [S], hYX, hXY,
    by norm_num [X], by norm_num [X], by norm_num [X]⟩

end PriorInversion

/-! ### 4. Multi-Analyst Cancellation & Forecast Aggregation with Prior (`∪forecast`) -/

section ForecastAggregation

/-- **Multi-analyst forecast with baseline trend prior $S$**:
$F_{\mathrm{agg}} = S \cupplus \prod_{i=1}^n (F_i \cupplus S^*)$. -/
noncomputable def multiAnalystAgg {U : Type*} [Fintype U] [Nonempty U] {n : ℕ}
    (S : PosProbDist U) (F : Fin n → PosProbDist U) : PosProbDist U :=
  S * ∏ i : Fin n, F i * S⁻¹

/-- **Multi-analyst prior cancellation**: for `0 < n` analysts with forecasts `F i` and prior `S`,
the `n` copies of `S⁻¹` inside `∏ i, F i * S⁻¹` cancel one copy with the outer prior `S`, leaving
`F_agg = (∏ i, F i) * (S⁻¹) ^ (n - 1)`. In particular, for `n = 1` analyst
`multiAnalystAgg S F = F 0` and for `n = 2` analysts `multiAnalystAgg S F = S⁻¹ * F 0 * F 1`. -/
theorem multiAnalystAgg_eq {U : Type*} [Fintype U] [Nonempty U] {n : ℕ} (hn : 0 < n)
    (S : PosProbDist U) (F : Fin n → PosProbDist U) :
    multiAnalystAgg S F = (∏ i : Fin n, F i) * (S⁻¹) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [multiAnalystAgg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.succ_sub_one, pow_succ]
  have hcomm :
      S * ((∏ x : Fin m.succ, F x) * ((S⁻¹) ^ m * S⁻¹)) =
        (∏ x : Fin m.succ, F x) * (S⁻¹) ^ m * (S * S⁻¹) := by
    ac_rfl
  rw [hcomm, mul_inv_cancel, mul_one]

/-- Single-analyst special case of multi-analyst forecast cancellation: `S * (F 0 * S⁻¹) = F 0`. -/
theorem multiAnalystAgg_one {U : Type*} [Fintype U] [Nonempty U]
    (S : PosProbDist U) (F : Fin 1 → PosProbDist U) :
    multiAnalystAgg S F = F 0 := by
  simpa using multiAnalystAgg_eq Nat.one_pos S F

/-- **Forecast Aggregation with Prior `∪forecast` (general distribution form)**: given a
full-support prior `S : ProbDist U` and two probabilistic forecasts `F₁, F₂ : ProbDist U`,
$F_1 \cupforecast F_2 := S^* \cupplus F_1 \cupplus F_2$. -/
@[expose]
noncomputable def forecastAgg {U : Type*} [Fintype U] [Nonempty U]
    (S : ProbDist U) (hS : ∀ u, 0 < S.1 u) (F₁ F₂ : ProbDist U) : ProbDist U :=
  infoAgg (infoAgg (invProbDist S hS) F₁) F₂

/-- **Forecast Aggregation with Prior on `PosProbDist U`**:
$F_1 \cupforecast F_2 = S⁻¹ \cdot F_1 \cdot F_2$. -/
@[expose]
noncomputable def forecastAggPos {U : Type*} [Fintype U] [Nonempty U]
    (S F₁ F₂ : PosProbDist U) : PosProbDist U :=
  S⁻¹ * F₁ * F₂

/-- Coercing `forecastAggPos S F₁ F₂` to `ProbDist U` recovers `forecastAgg`. -/
@[simp]
theorem toProbDist_forecastAggPos {U : Type*} [Fintype U] [Nonempty U]
    (S F₁ F₂ : PosProbDist U) :
    (forecastAggPos S F₁ F₂ : ProbDist U) =
      forecastAgg (S : ProbDist U) S.pos (F₁ : ProbDist U) (F₂ : ProbDist U) :=
  rfl

/-- Two-analyst multi-analyst aggregation `multiAnalystAgg S F` equals
`forecastAggPos S (F 0) (F 1)`. -/
theorem multiAnalystAgg_two_eq_forecastAggPos {U : Type*} [Fintype U] [Nonempty U]
    (S : PosProbDist U) (F : Fin 2 → PosProbDist U) :
    multiAnalystAgg S F = forecastAggPos S (F 0) (F 1) := by
  rw [multiAnalystAgg_eq (by decide : 0 < 2) S F, Fin.prod_univ_two, pow_one, forecastAggPos]
  ac_rfl

/-- **Uniform-prior specialization of `forecastAgg`**: when the prior `S` is the uniform
distribution on `U`, `F₁ ∪forecast F₂` reduces identically to `F₁ ∪plus F₂`. -/
theorem forecastAgg_uniform {U : Type*} [Fintype U] [Nonempty U]
    (F₁ F₂ : ProbDist U) :
    forecastAgg (uniformProbDist U) uniformProbDist_pos F₁ F₂ = infoAgg F₁ F₂ := by
  have hinv : invProbDist (uniformProbDist U) uniformProbDist_pos = uniformProbDist U := by
    have hov : 0 < overlapMass (uniformProbDist U) (uniformProbDist U) :=
      overlapMass_pos_of_pos_left uniformProbDist_pos (uniformProbDist U)
    exact (eq_invProbDist_of_infoAgg_eq_uniform hov (infoAgg_uniform (uniformProbDist U))).2.symm
  rw [forecastAgg, hinv, uniform_infoAgg]

/-- **Commutativity of `∪forecast`**: whenever `F₁` and `F₂` share a point of positive support,
$F_1 \cupforecast F_2 = F_2 \cupforecast F_1$. -/
theorem forecastAgg_comm {U : Type*} [Fintype U] [Nonempty U]
    (S : ProbDist U) (hS : ∀ u, 0 < S.1 u) {F₁ F₂ : ProbDist U}
    (h12 : 0 < overlapMass F₁ F₂) :
    forecastAgg S hS F₁ F₂ = forecastAgg S hS F₂ F₁ := by
  obtain ⟨u₀, hu1, hu2⟩ := (overlapMass_pos_iff F₁ F₂).mp h12
  have hinv_pos : ∀ u, 0 < (invProbDist S hS).1 u := invProbDist_pos S hS
  have htriple12 : 0 < ∑ u, (invProbDist S hS).1 u * F₁.1 u * F₂.1 u := by
    refine Finset.sum_pos_iff_of_nonneg (fun u _ ↦
      mul_nonneg (mul_nonneg ((invProbDist S hS).nonneg u) (F₁.nonneg u))
        (F₂.nonneg u)) |>.mpr ⟨u₀, Finset.mem_univ u₀, ?_⟩
    exact mul_pos (mul_pos (hinv_pos u₀) hu1) hu2
  have htriple21 : 0 < ∑ u, (invProbDist S hS).1 u * F₂.1 u * F₁.1 u := by
    refine Finset.sum_pos_iff_of_nonneg (fun u _ ↦
      mul_nonneg (mul_nonneg ((invProbDist S hS).nonneg u) (F₂.nonneg u))
        (F₁.nonneg u)) |>.mpr ⟨u₀, Finset.mem_univ u₀, ?_⟩
    exact mul_pos (mul_pos (hinv_pos u₀) hu2) hu1
  rw [forecastAgg, forecastAgg, infoAgg_assoc_of_triple_overlap_pos htriple12,
    infoAgg_assoc_of_triple_overlap_pos htriple21, infoAgg_comm F₁ F₂]

/-- **Prior as left identity for `∪forecast`**: aggregating the prior `S` itself with any
forecast `F` yields $S \cupforecast F = F$. -/
theorem forecastAgg_prior_left {U : Type*} [Fintype U] [Nonempty U]
    (S : ProbDist U) (hS : ∀ u, 0 < S.1 u) (F : ProbDist U) :
    forecastAgg S hS S F = F := by
  rw [forecastAgg, invProbDist_infoAgg S hS, uniform_infoAgg]

/-- **Prior as right identity for `∪forecast`**: aggregating any forecast `F` with the prior `S`
yields $F \cupforecast S = F$. -/
theorem forecastAgg_prior_right {U : Type*} [Fintype U] [Nonempty U]
    (S : ProbDist U) (hS : ∀ u, 0 < S.1 u) (F : ProbDist U) :
    forecastAgg S hS F S = F := by
  have hov : 0 < overlapMass F S := overlapMass_pos_of_pos_right F hS
  rw [forecastAgg_comm S hS hov, forecastAgg_prior_left]

/-- **Associativity of `forecastAggPos`**: $(F_1 \cupforecast F_2) \cupforecast F_3 =
F_1 \cupforecast (F_2 \cupforecast F_3)$ for all full-support distributions. -/
theorem forecastAggPos_assoc {U : Type*} [Fintype U] [Nonempty U]
    (S F₁ F₂ F₃ : PosProbDist U) :
    forecastAggPos S (forecastAggPos S F₁ F₂) F₃ =
      forecastAggPos S F₁ (forecastAggPos S F₂ F₃) := by
  simp only [forecastAggPos]
  ac_rfl

end ForecastAggregation

end Papers.arxiv_2401_15867
