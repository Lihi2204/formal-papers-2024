module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Nian Si, Shengbo
   Wang, "Dynamic Programming-Compatible Uncertainty Sets in Robust Markov Decision Processes",
   arXiv:2411.08435v1, https://arxiv.org/abs/2411.08435v1, DOI:
   https://doi.org/10.1287/moor.2024.0760. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RobustMDP.Compatibility

/-!
# Strong DP-Compatibility, SSP, and Rectangularity Characterization

Formalization of Section 3 (`\label{sec:ssp}`) and Appendix A (`\label{app:proof rsas' sarec}`) of
Julien Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic Programming–Compatible Uncertainty Sets
in Robust Markov Decision Processes* (`arXiv:2411.08435v1`,
`moor_arxiv.tex`), proved under standard Lean axioms over
`PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility}`.

## Main declarations

- Minimum attainment: `Papers.arxiv_2411_08435.exists_isMinOn_sum_mul_rmdpNominalValue`.
- Strong `s`-compatibility and `s`-SSP: `Papers.arxiv_2411_08435.s_dp_compatibility_tfae`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_feasible_rmdpSValue`,
  `Papers.arxiv_2411_08435.feasible_rmdpSValue_iff_hasStrongSSSP`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_hasStrongSSSP`,
  `Papers.arxiv_2411_08435.strong_s_ssp_iff_s_rectangular_of_convex_compact`,
  `Papers.arxiv_2411_08435.strongly_s_dp_compatible_iff_s_rectangular_of_convex_compact`.
- Five-point nonconvex, non-rectangular witness: `Papers.arxiv_2411_08435.binaryTwoStateKernel`,
  `Papers.arxiv_2411_08435.nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.isMDPKernelSet_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.nonempty_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.isCompact_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.not_convex_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.not_isSRectangular_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.not_isSARectangular_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.binaryTwoStateKernel_midpoint_not_unique_minimizer`,
  `Papers.arxiv_2411_08435.sArgMin_nonConvexSSPWitnessSet_ne_singleton_midpoint`,
  `Papers.arxiv_2411_08435.isSARectangular_nonConvexSSPWitnessSet_diff_midpoint`,
  `Papers.arxiv_2411_08435.hasStrongSASSP_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.hasStrongSSSP_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_nonConvexSSPWitnessSet`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_nonConvexSSPWitnessSet`.
- Strong `(s, a)`-compatibility and `(s, a)`-SSP:
  `Papers.arxiv_2411_08435.sa_dp_compatibility_tfae`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_feasible_rmdpSAValue`,
  `Papers.arxiv_2411_08435.feasible_rmdpSAValue_iff_hasStrongSASSP`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_hasStrongSASSP`,
  `Papers.arxiv_2411_08435.strong_sa_ssp_iff_sa_rectangular_of_convex_compact`,
  `Papers.arxiv_2411_08435.strongly_sa_dp_compatible_iff_sa_rectangular_of_convex_compact`.
- Downward bridge: `Papers.arxiv_2411_08435.rmdpSAValue_eq_rmdpSValue_of_feasible`,
  `Papers.arxiv_2411_08435.feasible_rmdpSValue_of_feasible_rmdpSAValue`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Section 3 (`\label{sec:ssp}`) and
Appendix A (`\label{app:proof rsas' sarec}`):
- `\label{th:adv DPP, feasible upi, adv SSP equivalent - rsas' - srec}`,
  `\eqref{eq:adv dpp rsas' - srec}`, `\eqref{eq:feas upi rsas' - srec}`,
  `\eqref{eq:adv ssp rsas' - srec}`: `Papers.arxiv_2411_08435.s_dp_compatibility_tfae`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_feasible_rmdpSValue`,
  `Papers.arxiv_2411_08435.feasible_rmdpSValue_iff_hasStrongSSSP`,
  `Papers.arxiv_2411_08435.isStronglySDPCompatible_iff_hasStrongSSSP`,
  `Papers.arxiv_2411_08435.exists_isMinOn_sum_mul_rmdpNominalValue`.
- `\label{ex:non s-rec satisfy ssp rsas'}`: `Papers.arxiv_2411_08435.binaryTwoStateKernel`,
  `Papers.arxiv_2411_08435.nonConvexSSPWitnessSet` and its kernel, compactness, nonconvexity,
  non-rectangularity, non-unique midpoint minimizer, SSP, and compatibility properties above.
- `\label{th:reformulation adv ssp rsas' - srec}`:
  `Papers.arxiv_2411_08435.strong_s_ssp_iff_s_rectangular_of_convex_compact`,
  `Papers.arxiv_2411_08435.strongly_s_dp_compatible_iff_s_rectangular_of_convex_compact`.
- `\label{th:adv DPP, feasible upi, adv SSP equivalent - rsas' - sarec}`,
  `\eqref{eq:adv dpp rsas' - sarec}`, `\eqref{eq:feas upi rsas' - sarec}`,
  `\eqref{eq:adv ssp rsas' - sarec}`, and `\label{app:proof rsas' sarec}`:
  `Papers.arxiv_2411_08435.sa_dp_compatibility_tfae`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_feasible_rmdpSAValue`,
  `Papers.arxiv_2411_08435.feasible_rmdpSAValue_iff_hasStrongSASSP`,
  `Papers.arxiv_2411_08435.isStronglySADPCompatible_iff_hasStrongSASSP`.
- `\label{th:reformulation adv ssp rsas' - sarec}` and `\label{app:proof rsas' sarec}`:
  `Papers.arxiv_2411_08435.strong_sa_ssp_iff_sa_rectangular_of_convex_compact`,
  `Papers.arxiv_2411_08435.strongly_sa_dp_compatible_iff_sa_rectangular_of_convex_compact`.
- Downward implications (`moor_arxiv.tex` lines 473–476) and `\label{fig:contributions_first_part}`:
  reuses `ProbabilityTheory.HasStrongSASSP.hasStrongSSSP`,
  `ProbabilityTheory.IsStronglySADPCompatible.isStronglySDPCompatible`,
  `ProbabilityTheory.rmdpSAValue_eq_rmdpSValue_of_isStronglySADPCompatible`, and
  `ProbabilityTheory.IsSARectangular.isSRectangular`, plus
  `Papers.arxiv_2411_08435.rmdpSAValue_eq_rmdpSValue_of_feasible` and
  `Papers.arxiv_2411_08435.feasible_rmdpSValue_of_feasible_rmdpSAValue`.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

private lemma tfae_triple_of_true {P Q R : Prop} (hP : P) (hQ : Q) (hR : R) :
    List.TFAE [P, Q, R] := by
  tfae_have 1 → 2 := fun _ ↦ hQ; tfae_have 2 → 3 := fun _ ↦ hR; tfae_have 3 → 1 := fun _ ↦ hP
  tfae_finish

/-! ### 1. Strong `s`-DP-Compatibility, Value Feasibility, and Strong `s`-SSP -/

section StrongSDPCompatibility
variable {S A : Type*} [Fintype S] [Fintype A]

/-- On a nonempty compact MDP kernel set, the weighted nominal policy evaluation objective
attains its infimum over `Ps`. -/
theorem exists_isMinOn_sum_mul_rmdpNominalValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ}
    (hπ : IsStationaryPolicy π) (μ : S → ℝ) :
    ∃ P ∈ Ps, ∑ s, μ s * rmdpNominalValue r γ π P s =
      sInf ((fun Q ↦ ∑ s, μ s * rmdpNominalValue r γ π Q s) '' Ps) := by
  have hcont : ContinuousOn (fun P ↦ ∑ s, μ s * rmdpNominalValue r γ π P s) Ps :=
    (continuousOn_sum_mul_rmdpNominalValue r hπ hγ₀ hγ₁ μ).mono
      (isMDPKernelSet_iff_subset.mp hPs)
  obtain ⟨P, hP, hmin⟩ := hc.exists_isMinOn hPs_ne hcont
  refine ⟨P, hP, le_antisymm ?_ (csInf_le
    (bddBelow_image_sum_mul_rmdpNominalValue hPs r hπ hγ₀ hγ₁ μ) ⟨P, hP, rfl⟩)⟩
  exact le_csInf (hPs_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ hmin hQ

/-- Equivalence of strong `s`-DP-compatibility, uniform `s`-value feasibility, and strong
`s`-SSP for nonempty compact MDP kernel sets on finite state and action spaces. -/
theorem s_dp_compatibility_tfae {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsStronglySDPCompatible Ps,
        ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π,
        HasStrongSSSP Ps ] := by
  by_cases hS : Nonempty S
  · by_cases hA : Nonempty A
    · exact tfae_isStronglySDPCompatible hPs_ne hc hPs
    · have : IsEmpty A := not_nonempty_iff.mp hA
      obtain ⟨s₀⟩ := hS
      obtain ⟨P₀, hP₀⟩ := hPs_ne
      exact tfae_triple_of_true
        (fun π _ _ _ hπ _ _ _ ↦ False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty))
        (fun π _ _ hπ _ _ ↦ False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty))
        (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun _ ↦ mem_sArgMin_iff.mpr ⟨hP₀, fun _ _ ↦ by simp⟩⟩)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    obtain ⟨P₀, hP₀⟩ := hPs_ne
    exact tfae_triple_of_true
      (fun _ _ _ _ _ _ _ hμ ↦ False.elim (hS hμ.nonempty))
      (fun _ _ _ _ _ _ ↦ ⟨P₀, hP₀, funext fun s ↦ isEmptyElim s⟩)
      (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun s ↦ isEmptyElim s⟩)

/-- For nonempty compact MDP kernel sets on finite state and action spaces, strong
`s`-DP-compatibility holds if and only if `rmdpSValue` is uniformly attained in `Ps`. -/
theorem isStronglySDPCompatible_iff_feasible_rmdpSValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySDPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π :=
  (s_dp_compatibility_tfae hPs_ne hc hPs).out 1 2
/-- For nonempty compact MDP kernel sets on finite state and action spaces, uniform feasibility of
`rmdpSValue` holds if and only if strong `s`-SSP holds. -/
theorem feasible_rmdpSValue_iff_hasStrongSSSP {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    (∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π) ↔
      HasStrongSSSP Ps :=
  (s_dp_compatibility_tfae hPs_ne hc hPs).out 2 3
/-- For nonempty compact MDP kernel sets on finite state and action spaces, strong
`s`-DP-compatibility holds if and only if strong `s`-SSP holds. -/
theorem isStronglySDPCompatible_iff_hasStrongSSSP {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySDPCompatible Ps ↔ HasStrongSSSP Ps :=
  (s_dp_compatibility_tfae hPs_ne hc hPs).out 1 3

end StrongSDPCompatibility

/-! ### 2. Nonconvex, Non-Rectangular Five-Point Witness Satisfying Strong SSP -/
section NonConvexWitness

/-- Two-state one-action transition kernel parameterized by `(p, q)`, assigning `binaryPrior p`
to state `0` and `binaryPrior q` to state `1`. -/
def binaryTwoStateKernel (p q : ℝ) (s : Fin 2) (_ : Fin 1) : Fin 2 → ℝ :=
  if s = 0 then binaryPrior p else binaryPrior q
lemma binaryTwoStateKernel_def (p q : ℝ) :
    binaryTwoStateKernel p q = fun s _ ↦ if s = 0 then binaryPrior p else binaryPrior q := by rfl
@[simp, grind =] lemma binaryTwoStateKernel_apply (p q : ℝ) (s : Fin 2) (a : Fin 1) :
    binaryTwoStateKernel p q s a = if s = 0 then binaryPrior p else binaryPrior q := by rfl
lemma binaryTwoStateKernel_zero (p q : ℝ) :
    binaryTwoStateKernel p q 0 0 = binaryPrior p := by rfl
lemma binaryTwoStateKernel_one (p q : ℝ) :
    binaryTwoStateKernel p q 1 0 = binaryPrior q := by rfl

/-- Whenever `0 ≤ p ≤ 1` and `0 ≤ q ≤ 1`, `binaryTwoStateKernel p q` is an MDP transition
kernel. -/
theorem isMDPTransitionKernel_binaryTwoStateKernel {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : IsMDPTransitionKernel (binaryTwoStateKernel p q) :=
  isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s _ ↦ by
    fin_cases s
    · simpa using isProbDist_binaryPrior hp0 hp1
    · simpa using isProbDist_binaryPrior hq0 hq1

/-- The five-point finite uncertainty set `{(0, 0), (0, 1), (1, 0), (1, 1), (1 / 2, 1 / 2)}`
on two states and one action. -/
noncomputable def nonConvexSSPWitnessSet : Set (Fin 2 → Fin 1 → Fin 2 → ℝ) :=
  { binaryTwoStateKernel 0 0, binaryTwoStateKernel 0 1, binaryTwoStateKernel 1 0,
    binaryTwoStateKernel 1 1, binaryTwoStateKernel (1 / 2) (1 / 2) }
lemma nonConvexSSPWitnessSet_def :
    nonConvexSSPWitnessSet =
      { binaryTwoStateKernel 0 0, binaryTwoStateKernel 0 1, binaryTwoStateKernel 1 0,
        binaryTwoStateKernel 1 1, binaryTwoStateKernel (1 / 2) (1 / 2) } := by rfl
@[simp, grind =] lemma mem_nonConvexSSPWitnessSet_iff {P : Fin 2 → Fin 1 → Fin 2 → ℝ} :
    P ∈ nonConvexSSPWitnessSet ↔
      P = binaryTwoStateKernel 0 0 ∨ P = binaryTwoStateKernel 0 1 ∨
      P = binaryTwoStateKernel 1 0 ∨ P = binaryTwoStateKernel 1 1 ∨
      P = binaryTwoStateKernel (1 / 2) (1 / 2) := by rfl

private lemma binaryTwoStateKernel_zero_half_not_mem :
    binaryTwoStateKernel 0 (1 / 2) ∉ nonConvexSSPWitnessSet := by
  rw [mem_nonConvexSSPWitnessSet_iff]
  rintro (h | h | h | h | h) <;>
    first
    | (have h0 := congrFun (congrFun (congrFun h 0) 0) 0; norm_num at h0; done)
    | (have h1 := congrFun (congrFun (congrFun h 1) 0) 0; norm_num at h1)

private lemma binaryTwoStateKernel_midpoint_eq :
    binaryTwoStateKernel (1 / 2) (1 / 2) =
      (1 / 2 : ℝ) • binaryTwoStateKernel 0 0 + (1 / 2 : ℝ) • binaryTwoStateKernel 1 1 := by
  ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num

/-- Every element of `nonConvexSSPWitnessSet` is a valid MDP transition kernel. -/
theorem isMDPKernelSet_nonConvexSSPWitnessSet : IsMDPKernelSet nonConvexSSPWitnessSet := by
  intro P hP; rw [mem_nonConvexSSPWitnessSet_iff] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl <;>
    exact isMDPTransitionKernel_binaryTwoStateKernel
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- The five-point witness set `nonConvexSSPWitnessSet` is nonempty. -/
theorem nonempty_nonConvexSSPWitnessSet : nonConvexSSPWitnessSet.Nonempty :=
  ⟨binaryTwoStateKernel 0 0, mem_nonConvexSSPWitnessSet_iff.mpr (Or.inl rfl)⟩
/-- Being finite, `nonConvexSSPWitnessSet` is compact. -/
theorem isCompact_nonConvexSSPWitnessSet : IsCompact nonConvexSSPWitnessSet :=
  ((((Set.finite_singleton _).insert _).insert _).insert _).insert _ |>.isCompact

/-- The five-point witness set `nonConvexSSPWitnessSet` is not convex. -/
theorem not_convex_nonConvexSSPWitnessSet : ¬ Convex ℝ nonConvexSSPWitnessSet := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • binaryTwoStateKernel 0 0 +
      (1 / 2 : ℝ) • binaryTwoStateKernel 0 1 ∈ nonConvexSSPWitnessSet :=
    hconv (mem_nonConvexSSPWitnessSet_iff.mpr (Or.inl rfl))
      (mem_nonConvexSSPWitnessSet_iff.mpr (Or.inr (Or.inl rfl)))
      (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • binaryTwoStateKernel 0 0 +
      (1 / 2 : ℝ) • binaryTwoStateKernel 0 1 = binaryTwoStateKernel 0 (1 / 2) := by
    ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num
  exact binaryTwoStateKernel_zero_half_not_mem (heq ▸ hmid)
/-- The five-point witness set `nonConvexSSPWitnessSet` is not `s`-rectangular: `(0, 0)` and
`(1 / 2, 1 / 2)` lie in it, whereas `(0, 1 / 2)` does not. -/
theorem not_isSRectangular_nonConvexSSPWitnessSet :
    ¬ IsSRectangular nonConvexSSPWitnessSet := by
  intro hrec
  have hmem : binaryTwoStateKernel 0 (1 / 2) ∈ sRectExt nonConvexSSPWitnessSet :=
    mem_sRectExt_iff.mpr fun s ↦ by
      fin_cases s
      · exact mem_sMarginal_iff.mpr ⟨binaryTwoStateKernel 0 0,
          mem_nonConvexSSPWitnessSet_iff.mpr (Or.inl rfl), by ext a; fin_cases a; rfl⟩
      · exact mem_sMarginal_iff.mpr ⟨binaryTwoStateKernel (1 / 2) (1 / 2),
          mem_nonConvexSSPWitnessSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
          by ext a; fin_cases a; rfl⟩
  exact binaryTwoStateKernel_zero_half_not_mem ((isSRectangular_iff_subset.mp hrec) hmem)
/-- The five-point witness set `nonConvexSSPWitnessSet` is not `(s, a)`-rectangular. -/
theorem not_isSARectangular_nonConvexSSPWitnessSet :
    ¬ IsSARectangular nonConvexSSPWitnessSet :=
  fun hSA ↦ not_isSRectangular_nonConvexSSPWitnessSet hSA.isSRectangular
/-- Whenever `(1 / 2, 1 / 2)` minimizes a linear form over `nonConvexSSPWitnessSet`, both
`(0, 0)` and `(1, 1)` also minimize that linear form over `nonConvexSSPWitnessSet`. -/
theorem binaryTwoStateKernel_midpoint_not_unique_minimizer
    (l : (Fin 2 → Fin 1 → Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (hmin : binaryTwoStateKernel (1 / 2) (1 / 2) ∈ sArgMin nonConvexSSPWitnessSet l) :
    binaryTwoStateKernel 0 0 ∈ sArgMin nonConvexSSPWitnessSet l ∧
      binaryTwoStateKernel 1 1 ∈ sArgMin nonConvexSSPWitnessSet l := by
  have hmid := mem_sArgMin_iff.mp hmin
  have h00 : binaryTwoStateKernel 0 0 ∈ nonConvexSSPWitnessSet := by simp
  have h11 : binaryTwoStateKernel 1 1 ∈ nonConvexSSPWitnessSet := by simp
  have hlin : l (binaryTwoStateKernel (1 / 2) (1 / 2)) =
      (1 / 2 : ℝ) * l (binaryTwoStateKernel 0 0) +
        (1 / 2 : ℝ) * l (binaryTwoStateKernel 1 1) := by
    rw [binaryTwoStateKernel_midpoint_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hle0 := hmid.2 _ h00; have hle1 := hmid.2 _ h11
  refine ⟨mem_sArgMin_iff.mpr ⟨h00, fun Q hQ ↦ ?_⟩, mem_sArgMin_iff.mpr ⟨h11, fun Q hQ ↦ ?_⟩⟩
  · have heq : l (binaryTwoStateKernel 0 0) = l (binaryTwoStateKernel (1 / 2) (1 / 2)) := by
      linarith
    exact heq.symm ▸ hmid.2 Q hQ
  · have heq : l (binaryTwoStateKernel 1 1) = l (binaryTwoStateKernel (1 / 2) (1 / 2)) := by
      linarith
    exact heq.symm ▸ hmid.2 Q hQ
/-- The midpoint `(1 / 2, 1 / 2)` is never the unique minimizer of a linear form over
`nonConvexSSPWitnessSet`. -/
theorem sArgMin_nonConvexSSPWitnessSet_ne_singleton_midpoint
    (l : (Fin 2 → Fin 1 → Fin 2 → ℝ) →ₗ[ℝ] ℝ) :
    sArgMin nonConvexSSPWitnessSet l ≠ {binaryTwoStateKernel (1 / 2) (1 / 2)} := by
  intro heq
  have hmid : binaryTwoStateKernel (1 / 2) (1 / 2) ∈ sArgMin nonConvexSSPWitnessSet l := by
    rw [heq]; exact Set.mem_singleton _
  have h00 := (binaryTwoStateKernel_midpoint_not_unique_minimizer l hmid).1
  rw [heq, Set.mem_singleton_iff] at h00
  have h0 := congrFun (congrFun (congrFun h00 0) 0) 0; norm_num at h0
/-- Removing `(1 / 2, 1 / 2)` from `nonConvexSSPWitnessSet` leaves the `(s, a)`-rectangular
vertex set `{(0, 0), (0, 1), (1, 0), (1, 1)}`. -/
theorem isSARectangular_nonConvexSSPWitnessSet_diff_midpoint :
    IsSARectangular (nonConvexSSPWitnessSet \ {binaryTwoStateKernel (1 / 2) (1 / 2)}) := by
  refine isSARectangular_iff_subset.mpr fun P hP ↦ ?_
  have hcoord : ∀ s : Fin 2, P s 0 = binaryPrior 0 ∨ P s 0 = binaryPrior 1 := fun s ↦ by
    obtain ⟨Q, ⟨hQ, hQne⟩, hQeq⟩ := mem_saMarginal_iff.mp (mem_saRectExt_iff.mp hP s 0)
    rw [← hQeq, mem_nonConvexSSPWitnessSet_iff] at *
    rcases hQ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by fin_cases s <;> simp)
    · fin_cases s <;> [exact Or.inl rfl; exact Or.inr rfl]
    · fin_cases s <;> [exact Or.inr rfl; exact Or.inl rfl]
    · exact Or.inr (by fin_cases s <;> simp)
    · exact False.elim (hQne (Set.mem_singleton _))
  have hmem : ∀ p q : ℝ, (p = 0 ∨ p = 1) → (q = 0 ∨ q = 1) →
      binaryTwoStateKernel p q ∈
        nonConvexSSPWitnessSet \ {binaryTwoStateKernel (1 / 2) (1 / 2)} := by
    rintro p q (rfl | rfl) (rfl | rfl) <;> refine ⟨by simp, fun h ↦ ?_⟩ <;>
      · have h0 := congrFun (congrFun (congrFun (Set.mem_singleton_iff.mp h) 0) 0) 0
        norm_num at h0
  have hPeq : ∀ p q : ℝ, P 0 0 = binaryPrior p → P 1 0 = binaryPrior q →
      P = binaryTwoStateKernel p q := fun p q h0 h1 ↦ by
    ext s a s'; fin_cases s <;> fin_cases a <;> simp [h0, h1]
  rcases hcoord 0 with h0 | h0 <;> rcases hcoord 1 with h1 | h1
  · rw [hPeq 0 0 h0 h1]; exact hmem 0 0 (Or.inl rfl) (Or.inl rfl)
  · rw [hPeq 0 1 h0 h1]; exact hmem 0 1 (Or.inl rfl) (Or.inr rfl)
  · rw [hPeq 1 0 h0 h1]; exact hmem 1 0 (Or.inr rfl) (Or.inl rfl)
  · rw [hPeq 1 1 h0 h1]; exact hmem 1 1 (Or.inr rfl) (Or.inr rfl)

/-- Despite failing convexity and rectangularity, `nonConvexSSPWitnessSet` satisfies strong
`(s, a)`-SSP. -/
theorem hasStrongSASSP_nonConvexSSPWitnessSet : HasStrongSASSP nonConvexSSPWitnessSet := by
  intro V
  let b : Fin 2 → ℝ := fun s ↦ if V s 0 0 ≤ V s 0 1 then 1 else 0
  have hb01 : ∀ s, b s = 0 ∨ b s = 1 := fun s ↦ by dsimp only [b]; split_ifs <;> simp
  have hPhat : binaryTwoStateKernel (b 0) (b 1) ∈ nonConvexSSPWitnessSet := by
    rw [mem_nonConvexSSPWitnessSet_iff]
    rcases hb01 0 with h0 | h0 <;> rcases hb01 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨binaryTwoStateKernel (b 0) (b 1), Set.mem_iInter.mpr fun s ↦
    Set.mem_iInter.mpr fun a ↦ mem_sArgMin_iff.mpr ⟨hPhat, fun Q hQ ↦ ?_⟩⟩
  fin_cases a; rw [mem_nonConvexSSPWitnessSet_iff] at hQ
  have hstep : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ∑ s', binaryTwoStateKernel (b 0) (b 1) s 0 s' * V s 0 s' ≤
        ∑ s', binaryTwoStateKernel p q s 0 s' * V s 0 s' := by
    intro p q hp0 hp1 hq0 hq1
    fin_cases s <;> simp [Fin.sum_univ_two] <;> dsimp only [b] <;> split_ifs <;> nlinarith
  rcases hQ with rfl | rfl | rfl | rfl | rfl <;>
    exact hstep (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The five-point witness set `nonConvexSSPWitnessSet` satisfies strong `s`-SSP. -/
theorem hasStrongSSSP_nonConvexSSPWitnessSet : HasStrongSSSP nonConvexSSPWitnessSet :=
  hasStrongSASSP_nonConvexSSPWitnessSet.hasStrongSSSP
/-- The five-point witness set `nonConvexSSPWitnessSet` is strongly `(s, a)`-DP-compatible. -/
theorem isStronglySADPCompatible_nonConvexSSPWitnessSet :
    IsStronglySADPCompatible nonConvexSSPWitnessSet :=
  hasStrongSASSP_nonConvexSSPWitnessSet.isStronglySADPCompatible
    nonempty_nonConvexSSPWitnessSet isMDPKernelSet_nonConvexSSPWitnessSet
/-- The five-point witness set `nonConvexSSPWitnessSet` is strongly `s`-DP-compatible. -/
theorem isStronglySDPCompatible_nonConvexSSPWitnessSet :
    IsStronglySDPCompatible nonConvexSSPWitnessSet :=
  isStronglySADPCompatible_nonConvexSSPWitnessSet.isStronglySDPCompatible

end NonConvexWitness

/-! ### 3. Convex Compact `s`-Rectangularity Characterization -/
section SRectangularCharacterization
variable {S A : Type*} [Fintype S] [Fintype A]

/-- A nonempty compact convex uncertainty set satisfies strong `s`-SSP if and only if it is
`s`-rectangular. -/
theorem strong_s_ssp_iff_s_rectangular_of_convex_compact {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps) :
    HasStrongSSSP Ps ↔ IsSRectangular Ps :=
  hasStrongSSSP_iff_isSRectangular hPs_ne hc hconv
/-- A nonempty compact convex MDP kernel set on finite state and action spaces is strongly
`s`-DP-compatible if and only if it is `s`-rectangular. -/
theorem strongly_s_dp_compatible_iff_s_rectangular_of_convex_compact {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps)
    (hPs : IsMDPKernelSet Ps) :
    IsStronglySDPCompatible Ps ↔ IsSRectangular Ps :=
  (isStronglySDPCompatible_iff_hasStrongSSSP hPs_ne hc hPs).trans
    (strong_s_ssp_iff_s_rectangular_of_convex_compact hPs_ne hc hconv)

end SRectangularCharacterization

/-! ### 4. Strong `(s, a)`-DP-Compatibility, Feasibility, SSP, and Rectangularity -/
section StrongSADPCompatibility
variable {S A : Type*} [Fintype S]

/-- Equivalence of strong `(s, a)`-DP-compatibility, uniform `(s, a)`-value feasibility, and
strong `(s, a)`-SSP for nonempty compact MDP kernel sets on finite state and action spaces. -/
theorem sa_dp_compatibility_tfae [Fintype A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    List.TFAE
      [ IsStronglySADPCompatible Ps,
        ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
          IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
            ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π,
        HasStrongSASSP Ps ] := by
  by_cases hS : Nonempty S
  · by_cases hA : Nonempty A
    · exact tfae_isStronglySADPCompatible hPs_ne hc hPs
    · have : IsEmpty A := not_nonempty_iff.mp hA
      obtain ⟨s₀⟩ := hS
      obtain ⟨P₀, hP₀⟩ := hPs_ne
      exact tfae_triple_of_true
        (fun π _ _ _ hπ _ _ _ ↦ False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty))
        (fun π _ _ hπ _ _ ↦ False.elim (hA (isStationaryPolicy_iff.mp hπ s₀).nonempty))
        (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter.mpr fun a ↦ isEmptyElim a⟩)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    obtain ⟨P₀, hP₀⟩ := hPs_ne
    exact tfae_triple_of_true
      (fun _ _ _ _ _ _ _ hμ ↦ False.elim (hS hμ.nonempty))
      (fun _ _ _ _ _ _ ↦ ⟨P₀, hP₀, funext fun s ↦ isEmptyElim s⟩)
      (fun _ ↦ ⟨P₀, Set.mem_iInter.mpr fun s ↦ isEmptyElim s⟩)

/-- For nonempty compact MDP kernel sets on finite state and action spaces, strong
`(s, a)`-DP-compatibility holds if and only if `rmdpSAValue` is uniformly attained in `Ps`. -/
theorem isStronglySADPCompatible_iff_feasible_rmdpSAValue [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySADPCompatible Ps ↔
      ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π :=
  (sa_dp_compatibility_tfae hPs_ne hc hPs).out 1 2
/-- For nonempty compact MDP kernel sets on finite state and action spaces, uniform feasibility of
`rmdpSAValue` holds if and only if strong `(s, a)`-SSP holds. -/
theorem feasible_rmdpSAValue_iff_hasStrongSASSP [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    (∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
        IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
          ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π) ↔
      HasStrongSASSP Ps :=
  (sa_dp_compatibility_tfae hPs_ne hc hPs).out 2 3
/-- For nonempty compact MDP kernel sets on finite state and action spaces, strong
`(s, a)`-DP-compatibility holds if and only if strong `(s, a)`-SSP holds. -/
theorem isStronglySADPCompatible_iff_hasStrongSASSP [Fintype A] {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySADPCompatible Ps ↔ HasStrongSASSP Ps :=
  (sa_dp_compatibility_tfae hPs_ne hc hPs).out 1 3
/-- A nonempty compact convex uncertainty set satisfies strong `(s, a)`-SSP if and only if it is
`(s, a)`-rectangular. -/
theorem strong_sa_ssp_iff_sa_rectangular_of_convex_compact {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps) (hconv : Convex ℝ Ps) :
    HasStrongSASSP Ps ↔ IsSARectangular Ps :=
  hasStrongSASSP_iff_isSARectangular hPs_ne hc hconv
/-- A nonempty compact convex MDP kernel set on finite state and action spaces is strongly
`(s, a)`-DP-compatible if and only if it is `(s, a)`-rectangular. -/
theorem strongly_sa_dp_compatible_iff_sa_rectangular_of_convex_compact [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hconv : Convex ℝ Ps) (hPs : IsMDPKernelSet Ps) :
    IsStronglySADPCompatible Ps ↔ IsSARectangular Ps :=
  (isStronglySADPCompatible_iff_hasStrongSASSP hPs_ne hc hPs).trans
    (strong_sa_ssp_iff_sa_rectangular_of_convex_compact hPs_ne hc hconv)

end StrongSADPCompatibility

/-! ### 5. Downward `sa`-to-`s` Feasibility Bridge -/
section DownwardBridges
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Whenever `rmdpSAValue Ps r γ π` is attained by a kernel in a nonempty MDP kernel set `Ps`,
it coincides with `rmdpSValue Ps r γ π`. -/
theorem rmdpSAValue_eq_rmdpSValue_of_feasible {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps) {r : S → A → S → ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (hFeas : ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π) :
    rmdpSAValue Ps r γ π = rmdpSValue Ps r γ π := by
  obtain ⟨P, hP, hPeq⟩ := hFeas
  exact le_antisymm (rmdpSAValue_le_rmdpSValue hPs_ne hPs r hγ₀ hγ₁ hπ)
    ((rmdpSValue_le_rmdpNominalValue hPs_ne hPs r hγ₀ hγ₁ hπ hP).trans_eq hPeq)
/-- Uniform feasibility of `rmdpSAValue` implies uniform feasibility of `rmdpSValue` for any
nonempty MDP kernel set. -/
theorem feasible_rmdpSValue_of_feasible_rmdpSAValue {Ps : Set (S → A → S → ℝ)}
    (hPs_ne : Ps.Nonempty) (hPs : IsMDPKernelSet Ps)
    (hFeas : ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
        ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSAValue Ps r γ π) :
    ∀ (π : S → A → ℝ) (r : S → A → S → ℝ) (γ : ℝ),
      IsStationaryPolicy π → 0 ≤ γ → γ < 1 →
        ∃ P ∈ Ps, rmdpNominalValue r γ π P = rmdpSValue Ps r γ π := by
  intro π r γ hπ hγ₀ hγ₁
  have hex := hFeas π r γ hπ hγ₀ hγ₁
  obtain ⟨P, hP, hPeq⟩ := hex
  exact ⟨P, hP, hPeq.trans (rmdpSAValue_eq_rmdpSValue_of_feasible hPs_ne hPs hγ₀ hγ₁ hπ
    ⟨P, hP, hPeq⟩)⟩

end DownwardBridges

end Papers.arxiv_2411_08435
