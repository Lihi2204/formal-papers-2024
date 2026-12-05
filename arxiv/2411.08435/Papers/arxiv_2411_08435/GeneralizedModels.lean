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

public import PaperLib.Probability.Decision.RobustMDP.Duality

/-!
# Generalized Rectangularity, `(s + r)`-Rectangularity, and Example 2

Formalization of Section 4.1.2 (`\label{sec:uncertainty sets for adv ssp}`), Section 4.2
Definition 5 (`\label{def:generalized r-rectangularity}`), and Example 2
(`\label{ex:(s+r)-rectangular}`) of Julien Grand-Clément, Nian Si, and Shengbo Wang, *Dynamic
Programming–Compatible Uncertainty Sets in Robust Markov Decision Processes* (`arXiv:2411.08435v1`,
`moor_arxiv.tex`), proved under standard Lean axioms over
`PaperLib.Probability.Decision.RobustMDP.{Basic,Bellman,Compatibility,Duality}`.

See `Papers/arxiv_2411_08435/GeneralizedRectExample.lean` for Example 3 (Figure 3) and
`Papers/arxiv_2411_08435/InclusionHierarchy.lean` for the Figure 4 inclusion hierarchy and
Remark 4 (`(ξ, η)`-rectangularity).

## Main declarations

- Inclusions, weak DP-compatibility, and convexity (Proposition 3, Lemmas 3–4, Definition 5, and
  Remark on `s + r` vs generalized rectangularity):
  `Papers.arxiv_2411_08435.generalizedRectangular_weakly_s_dp_compatible`,
  `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isGeneralizedRRectangular`,
  `Papers.arxiv_2411_08435.isSPlusRRectangular_of_isRRectangular`,
  `Papers.arxiv_2411_08435.isSPlusRRectangular_of_isSRectangular`,
  `Papers.arxiv_2411_08435.generalizedRRectangular_weakly_sa_dp_compatible`,
  `Papers.arxiv_2411_08435.rRectangular_weakly_sa_dp_compatible`,
  `Papers.arxiv_2411_08435.convex_sPlusRRectSet_of_convex`,
  `Papers.arxiv_2411_08435.exists_not_convex_isGeneralizedRectangular_convex_components`.
- Example 2 (`\label{ex:(s+r)-rectangular}`):
  `Papers.arxiv_2411_08435.exSPlusRKernel`, `Papers.arxiv_2411_08435.exSPlusRReward`,
  `Papers.arxiv_2411_08435.exSPlusRSet`,
  `Papers.arxiv_2411_08435.isSPlusRRectangular_exSPlusRSet`,
  `Papers.arxiv_2411_08435.not_isSRectangular_exSPlusRSet`,
  `Papers.arxiv_2411_08435.rmdpSOptValue_exSPlusRSet_zero`,
  `Papers.arxiv_2411_08435.not_isWeaklySADPCompatible_exSPlusRSet`,
  `Papers.arxiv_2411_08435.not_isGeneralizedRRectangular_exSPlusRSet`.

## Source correspondence

Corresponds to `moor_arxiv.tex` Section 4.1.2, Section 4.2
(Proposition 3 / Definition 5), and Example 2:
- `\label{def:generalized rectangularity}`, `\label{prop:part 2 weak ssp}`:
  `ProbabilityTheory.IsGeneralizedRectangular.hasWeakSSSP`,
  `ProbabilityTheory.IsGeneralizedRectangular.isWeaklySDPCompatible`,
  `Papers.arxiv_2411_08435.generalizedRectangular_weakly_s_dp_compatible`.
- `\label{lem:generalized rec implies s-rec and r-rec}`, `\label{eq:(s+r)-rec}`,
  `\label{lem:generalized rec implies (s+r)-rec}`, and convexity remark:
  `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isSRectangular`,
  `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isRRectangular`,
  `Papers.arxiv_2411_08435.isSPlusRRectangular_of_isRRectangular`,
  `Papers.arxiv_2411_08435.isSPlusRRectangular_of_isSRectangular`,
  `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isSPlusRRectangular`,
  `Papers.arxiv_2411_08435.convex_sPlusRRectSet_of_convex`,
  `Papers.arxiv_2411_08435.exists_not_convex_isGeneralizedRectangular_convex_components`.
- `\label{ex:(s+r)-rectangular}`: `Papers.arxiv_2411_08435.exSPlusRSet` and theorems below.
- `\label{def:generalized r-rectangularity}`:
  `Papers.arxiv_2411_08435.isGeneralizedRectangular_of_isGeneralizedRRectangular`,
  `Papers.arxiv_2411_08435.generalizedRRectangular_weakly_sa_dp_compatible`,
  `Papers.arxiv_2411_08435.rRectangular_weakly_sa_dp_compatible`.
-/

public section

namespace Papers.arxiv_2411_08435

open scoped BigOperators
open Finset ProbabilityTheory

/-! ### Private Compactness, Convexity, and Infimum Helpers -/

section PrivateHelpers

private lemma csInf_image_eq_of_forall_ge {α : Type*} {s : Set α} {f : α → ℝ} {v : ℝ}
    (hge : ∀ x ∈ s, v ≤ f x) (hatt : ∃ x ∈ s, f x = v) : sInf (f '' s) = v := by
  obtain ⟨x₀, hx₀, rfl⟩ := hatt
  exact le_antisymm (csInf_le ⟨f x₀, fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hge y hy)

private lemma isCompact_affine2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : ℝ → ℝ → E) (haff : ∀ ξ p, K ξ p = K 0 0 + ξ • (K 1 0 - K 0 0) + p • (K 0 1 - K 0 0)) :
    IsCompact {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K ξ p} := by
  have heq : {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K ξ p} =
      (fun xp : ℝ × ℝ ↦ K 0 0 + xp.1 • (K 1 0 - K 0 0) + xp.2 • (K 0 1 - K 0 0)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists, ← haff]
    exact ⟨fun ⟨ξ, hξ, p, hp, hP⟩ ↦ ⟨ξ, p, ⟨hξ, hp⟩, hP.symm⟩,
      fun ⟨ξ, p, ⟨hξ, hp⟩, hP⟩ ↦ ⟨ξ, hξ, p, hp, hP.symm⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))

private lemma convex_affine2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : ℝ → ℝ → E) (haff : ∀ ξ p, K ξ p = K 0 0 + ξ • (K 1 0 - K 0 0) + p • (K 0 1 - K 0 0)) :
    Convex ℝ {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = K ξ p} := by
  rintro _ ⟨ξ₁, hξ₁, p₁, hp₁, rfl⟩ _ ⟨ξ₂, hξ₂, p₂, hp₂, rfl⟩ x y hx hy hxy
  refine ⟨x * ξ₁ + y * ξ₂, convex_Icc (0 : ℝ) 1 hξ₁ hξ₂ hx hy hxy,
    x * p₁ + y * p₂, convex_Icc (0 : ℝ) 1 hp₁ hp₂ hx hy hxy, ?_⟩
  calc x • K ξ₁ p₁ + y • K ξ₂ p₂
      = (x + y) • K 0 0 + (x * ξ₁ + y * ξ₂) • (K 1 0 - K 0 0) +
          (x * p₁ + y * p₂) • (K 0 1 - K 0 0) := by
          rw [haff ξ₁ p₁, haff ξ₂ p₂]; simp only [smul_add, smul_smul, add_smul]; abel
    _ = K (x * ξ₁ + y * ξ₂) (x * p₁ + y * p₂) := by rw [hxy, one_smul, ← haff]

end PrivateHelpers

/-! ### 1. Generalized, `(s + r)`-, and Generalized `r`-Rectangularity Inclusions & Convexity -/

section RectangularInclusions

variable {S A : Type*}

/-- Every nonempty generalized rectangular uncertainty set satisfies weak `s`-SSP. -/
theorem generalizedRectangular_hasWeakSSSP [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRectangular Ps) :
    HasWeakSSSP Ps :=
  hrec.hasWeakSSSP hPs_ne

/-- Every nonempty generalized rectangular uncertainty set is weakly `s`-DP-compatible. -/
theorem generalizedRectangular_isWeaklySDPCompatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRectangular Ps) :
    IsWeaklySDPCompatible Ps :=
  hrec.isWeaklySDPCompatible hPs_ne

/-- Proposition 3: Every nonempty generalized rectangular uncertainty set satisfies both weak
`s`-SSP and weak `s`-DP-compatibility. -/
theorem generalizedRectangular_weakly_s_dp_compatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRectangular Ps) :
    HasWeakSSSP Ps ∧ IsWeaklySDPCompatible Ps :=
  ⟨hrec.hasWeakSSSP hPs_ne, hrec.isWeaklySDPCompatible hPs_ne⟩

/-- Every convex nonempty generalized rectangular uncertainty set enjoys minimax strong duality
and admits a `μ`-independent stationary optimal policy across history-dependent policies and
adversaries. -/
theorem generalizedRectangular_duality_and_optimality [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hconv : Convex ℝ Ps) (hrec : IsGeneralizedRectangular Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ πstar ∈ stationaryPolicySet S A,
      rmdpSValue Ps (stateActionReward r₀) γ πstar = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
          (stationaryHistPolicy πstar) P s) '' histAdversarySet Ps) =
          ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
          (stationaryHistPolicy πstar) P s) '' histAdversarySet Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
            histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s *
          rmdpNominalValue (stateActionReward r₀) γ πstar P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) :=
  exists_stationaryPolicy_optimal_of_isWeaklySDPCompatible hPs_ne hrec.isCompact hconv
    hrec.isMDPKernelSet (hrec.isWeaklySDPCompatible hPs_ne) r₀ hγ₀ hγ₁

/-- Every generalized `r`-rectangular uncertainty set is generalized rectangular. -/
theorem isGeneralizedRectangular_of_isGeneralizedRRectangular [Fintype S]
    {Ps : Set (S → A → S → ℝ)} (hrec : IsGeneralizedRRectangular Ps) :
    IsGeneralizedRectangular Ps := by
  obtain ⟨r, hr, W, U, hW, hU, rfl⟩ := hrec
  refine ⟨r, hr, W, U, hW, fun s ↦ ?_, rfl⟩
  obtain ⟨Usa, hUsa, hUs⟩ := hU s; rw [hUs]
  exact ⟨fun v hv a ↦ mem_probDistSet_iff.mp ((hUsa a).1 (hv a trivial)),
    isCompact_univ_pi fun a ↦ (hUsa a).2⟩

/-- Lemma 3(1): Every compact `s`-rectangular MDP kernel set on a nonempty finite state space is
generalized rectangular. -/
theorem isGeneralizedRectangular_of_isSRectangular [Fintype S] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSRectangular Ps) : IsGeneralizedRectangular Ps :=
  hrec.isGeneralizedRectangular hc hPs

/-- Every compact `r`-rectangular uncertainty set is generalized `r`-rectangular. -/
theorem isGeneralizedRRectangular_of_isRRectangular [Fintype S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hrec : IsRRectangular Ps) :
    IsGeneralizedRRectangular Ps :=
  hrec.isGeneralizedRRectangular hc

/-- Lemma 3(2): Every compact `r`-rectangular uncertainty set is generalized rectangular. -/
theorem isGeneralizedRectangular_of_isRRectangular [Fintype S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hrec : IsRRectangular Ps) :
    IsGeneralizedRectangular Ps :=
  isGeneralizedRectangular_of_isGeneralizedRRectangular (hrec.isGeneralizedRRectangular hc)

/-- Every compact `(s, a)`-rectangular MDP kernel set on nonempty finite `S` and finite `A` is
generalized `r`-rectangular. -/
theorem isGeneralizedRRectangular_of_isSARectangular [Fintype S] [Finite A] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSARectangular Ps) : IsGeneralizedRRectangular Ps :=
  hrec.isGeneralizedRRectangular hc hPs

/-- Every `(s, a)`-rectangular uncertainty set is `s`-rectangular. -/
theorem isSRectangular_of_isSARectangular {Ps : Set (S → A → S → ℝ)}
    (hrec : IsSARectangular Ps) : IsSRectangular Ps :=
  hrec.isSRectangular

/-- Every compact `(s, a)`-rectangular MDP kernel set on nonempty finite `S` is generalized
rectangular. -/
theorem isGeneralizedRectangular_of_isSARectangular [Fintype S] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSARectangular Ps) : IsGeneralizedRectangular Ps :=
  isGeneralizedRectangular_of_isSRectangular hc hPs hrec.isSRectangular

/-- Lemma 4: Every `(s + r)`-rectangular uncertainty set is generalized rectangular. -/
theorem isGeneralizedRectangular_of_isSPlusRRectangular [Fintype S]
    {Ps : Set (S → A → S → ℝ)} (hrec : IsSPlusRRectangular Ps) :
    IsGeneralizedRectangular Ps :=
  hrec.isGeneralizedRectangular

/-- Every compact `r`-rectangular uncertainty set is `(s + r)`-rectangular (with `S₁ = ∅`). -/
theorem isSPlusRRectangular_of_isRRectangular [Fintype S] {Ps : Set (S → A → S → ℝ)}
    (hc : IsCompact Ps) (hrec : IsRRectangular Ps) : IsSPlusRRectangular Ps := by
  obtain ⟨r, hr, u, W, hu, hW, rfl⟩ := hrec
  let W' : Fin r → Set (S → ℝ) := fun i ↦ closure (W i)
  have hW' : ∀ i, W' i ⊆ probDistSet S ∧ IsCompact (W' i) := fun i ↦ by
    have hsub : closure (W i) ⊆ probDistSet S := closure_minimal (hW i) (isClosed_probDistSet S)
    exact ⟨hsub, (isCompact_probDistSet S).of_isClosed_subset isClosed_closure hsub⟩
  let Φ : (Fin r → S → ℝ) → (S → A → S → ℝ) := fun w s a s' ↦ ∑ i, u s a i * w i s'
  have himg : ∀ X : Fin r → Set (S → ℝ), rRectangularSet r u X = Φ '' Set.univ.pi X := fun X ↦ by
    ext P; simp only [mem_rRectangularSet_iff, Set.mem_image, Φ]
    exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨w, hw, funext fun s ↦ funext fun a ↦ funext fun s' ↦
      (hP s a s').symm⟩, fun ⟨w, hw, hP⟩ ↦ ⟨w, hw, fun s a s' ↦ hP ▸ rfl⟩⟩
  have heq : rRectangularSet r u W = rRectangularSet r u W' := by
    rw [himg W, himg W']
    refine Set.Subset.antisymm (Set.image_mono (Set.pi_mono fun i _ ↦ subset_closure)) ?_
    rw [show Set.univ.pi W' = closure (Set.univ.pi W) from (closure_pi_set Set.univ W).symm]
    exact (image_closure_subset_closure_image (by dsimp only [Φ]; fun_prop)).trans
      (by rw [← himg W, hc.isClosed.closure_eq])
  refine ⟨∅, fun _ ↦ ∅, r, hr, u, W', fun _ hs ↦ False.elim hs, fun s _ ↦ hu s, hW', ?_⟩
  rw [heq]; ext P; simp only [mem_rRectangularSet_iff, mem_sPlusRRectSet_iff]
  exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨fun _ hs ↦ False.elim hs, w, hw, fun s _ a s' ↦ hP s a s'⟩,
    fun ⟨_, w, hw, hP⟩ ↦ ⟨w, hw, fun s a s' ↦ hP s (Set.notMem_empty s) a s'⟩⟩

/-- Every compact `s`-rectangular MDP kernel set on nonempty finite `S` is `(s + r)`-rectangular
(with `S₁ = Set.univ`). -/
theorem isSPlusRRectangular_of_isSRectangular [Fintype S] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSRectangular Ps) : IsSPlusRRectangular Ps := by
  refine ⟨Set.univ, fun s ↦ sMarginal Ps s, 1, Nat.one_pos, fun _ _ _ ↦ 1,
    fun _ ↦ probDistSet S, fun s _ ↦ ⟨hPs.sMarginal_subset s, isCompact_sMarginal hc s⟩,
    fun _ hs ↦ False.elim (hs (Set.mem_univ _)),
    fun _ ↦ ⟨Set.Subset.rfl, isCompact_probDistSet S⟩, ?_⟩
  obtain ⟨p₀, hp₀⟩ := nonempty_probDistSet S
  conv_lhs => rw [isSRectangular_iff.mp hrec]
  ext P; simp only [mem_sRectExt_iff, mem_sPlusRRectSet_iff, Set.mem_univ, forall_true_left,
    Set.mem_univ_pi]
  exact ⟨fun hP ↦ ⟨hP, fun _ ↦ p₀, fun _ ↦ hp₀, fun s hs ↦ False.elim (hs (Set.mem_univ s))⟩,
    fun ⟨hP, _⟩ ↦ hP⟩

/-- Every compact `(s, a)`-rectangular MDP kernel set on nonempty finite `S` is
`(s + r)`-rectangular. -/
theorem isSPlusRRectangular_of_isSARectangular [Fintype S] [Nonempty S]
    {Ps : Set (S → A → S → ℝ)} (hc : IsCompact Ps) (hPs : IsMDPKernelSet Ps)
    (hrec : IsSARectangular Ps) : IsSPlusRRectangular Ps :=
  isSPlusRRectangular_of_isSRectangular hc hPs hrec.isSRectangular

/-- Every nonempty `(s + r)`-rectangular uncertainty set satisfies weak `s`-SSP and weak
`s`-DP-compatibility. -/
theorem sPlusRRectangular_weakly_s_dp_compatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsSPlusRRectangular Ps) :
    HasWeakSSSP Ps ∧ IsWeaklySDPCompatible Ps :=
  ⟨hrec.hasWeakSSSP hPs_ne, hrec.isWeaklySDPCompatible hPs_ne⟩

/-- Every nonempty generalized `r`-rectangular uncertainty set satisfies weak `(s, a)`-SSP and
weak `(s, a)`-DP-compatibility. -/
theorem generalizedRRectangular_weakly_sa_dp_compatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hrec : IsGeneralizedRRectangular Ps) :
    HasWeakSASSP Ps ∧ IsWeaklySADPCompatible Ps :=
  ⟨hrec.hasWeakSASSP hPs_ne, hrec.isWeaklySADPCompatible hPs_ne⟩

/-- Every nonempty compact `r`-rectangular uncertainty set satisfies weak `(s, a)`-SSP and weak
`(s, a)`-DP-compatibility. -/
theorem rRectangular_weakly_sa_dp_compatible [Fintype S] [Fintype A]
    {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty) (hc : IsCompact Ps)
    (hrec : IsRRectangular Ps) : HasWeakSASSP Ps ∧ IsWeaklySADPCompatible Ps :=
  ⟨hrec.hasWeakSASSP hPs_ne hc, hrec.isWeaklySADPCompatible hPs_ne hc⟩

/-- Every convex nonempty generalized `r`-rectangular uncertainty set admits a deterministic
stationary optimal policy independent of the initial distribution `μ`. -/
theorem exists_detStationaryPolicy_optimal_of_isGeneralizedRRectangular [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {Ps : Set (S → A → S → ℝ)} (hPs_ne : Ps.Nonempty)
    (hconv : Convex ℝ Ps) (hrec : IsGeneralizedRRectangular Ps) (r₀ : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    rmdpSAOptValue Ps (stateActionReward r₀) γ = rmdpSOptValue Ps (stateActionReward r₀) γ ∧
    ∃ dstar : S → A,
      rmdpSValue Ps (stateActionReward r₀) γ (detStationaryPolicy dstar) =
        rmdpSOptValue Ps (stateActionReward r₀) γ ∧
      ∀ μ : S → ℝ, IsProbDist μ →
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
          (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          ∑ s, μ s * rmdpSOptValue Ps (stateActionReward r₀) γ s ∧
        sInf ((fun P ↦ ∑ s, μ s * rmdpHistValue (stateActionReward r₀) γ
          (stationaryHistPolicy (detStationaryPolicy dstar)) P s) '' histAdversarySet Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π P s) '' histAdversarySet Ps)) ''
            histPolicySet S A) ∧
        sInf ((fun P ↦ ∑ s, μ s *
          rmdpNominalValue (stateActionReward r₀) γ (detStationaryPolicy dstar) P s) '' Ps) =
          sSup ((fun π ↦ sInf ((fun P ↦ ∑ s, μ s *
            rmdpHistValue (stateActionReward r₀) γ π (stationaryHistAdversary P) s) '' Ps)) ''
            histPolicySet S A) :=
  exists_detStationaryPolicy_optimal_of_isWeaklySADPCompatible hPs_ne hrec.isCompact hconv
    hrec.isMDPKernelSet (hrec.isWeaklySADPCompatible hPs_ne) r₀ hγ₀ hγ₁

/-- Convexity of `(s + r)`-rectangular uncertainty sets whenever each `M s` (`s ∈ S₁`) and each
factor set `W i` are convex. -/
theorem convex_sPlusRRectSet_of_convex (S₁ : Set S) (M : S → Set (A → S → ℝ)) (r : ℕ)
    (u : S → A → Fin r → ℝ) (W : Fin r → Set (S → ℝ))
    (hM : ∀ s ∈ S₁, Convex ℝ (M s)) (hW : ∀ i, Convex ℝ (W i)) :
    Convex ℝ (sPlusRRectSet S₁ M r u W) := by
  rintro P hP Q hQ x y hx hy hxy
  obtain ⟨hP1, wP, hwP, hP2⟩ := mem_sPlusRRectSet_iff.mp hP
  obtain ⟨hQ1, wQ, hwQ, hQ2⟩ := mem_sPlusRRectSet_iff.mp hQ
  refine mem_sPlusRRectSet_iff.mpr ⟨fun s hs ↦ hM s hs (hP1 s hs) (hQ1 s hs) hx hy hxy,
    fun i ↦ x • wP i + y • wQ i, fun i _ ↦ hW i (hwP i trivial) (hwQ i trivial) hx hy hxy,
    fun s hs a s' ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hP2 s hs a s', hQ2 s hs a s']
  simp_rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Remark on convexity (Section 4.1.2): a generalized rectangular (indeed generalized
`r`-rectangular) set generated by convex compact simplex-valued components `W i` and `U s` need
not be convex, because of the bilinear product `u s a i * w i s'`. -/
theorem exists_not_convex_isGeneralizedRectangular_convex_components :
    ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Set (Fin 3 → ℝ))
      (U : Fin 3 → Set (Fin 1 → Fin r → ℝ)),
      (∀ i, W i ⊆ probDistSet (Fin 3) ∧ IsCompact (W i) ∧ Convex ℝ (W i)) ∧
      (∀ s, U s ⊆ {v | ∀ a, IsProbDist (v a)} ∧ IsCompact (U s) ∧ Convex ℝ (U s)) ∧
      IsGeneralizedRectangular (genRectSet r W U) ∧ ¬ Convex ℝ (genRectSet r W U) := by
  let φ : ℝ → Fin 3 → ℝ := fun p s' ↦ if s' = 0 then p else if s' = 1 then 1 - p else 0
  let e₂ : Fin 3 → ℝ := fun s' ↦ if s' = 2 then 1 else 0
  let W : Fin 2 → Set (Fin 3 → ℝ) := fun i ↦ if i = 0 then φ '' Set.Icc (0 : ℝ) 1 else {e₂}
  let U : Fin 3 → Set (Fin 1 → Fin 2 → ℝ) := fun _ ↦ {v | ∀ a, IsProbDist (v a)}
  have hW_prop : ∀ i, W i ⊆ probDistSet (Fin 3) ∧ IsCompact (W i) ∧ Convex ℝ (W i) := fun i ↦ by
    fin_cases i
    · refine ⟨fun _ ⟨p, ⟨hp0, hp1⟩, hp⟩ ↦ hp ▸ mem_probDistSet_iff.mpr (isProbDist_iff.mpr
          ⟨fun s' ↦ by fin_cases s' <;> simp [φ] <;> linarith, by simp [φ, Fin.sum_univ_three]⟩),
        isCompact_Icc.image (continuous_pi fun s' ↦ by dsimp only [φ]; split_ifs <;> fun_prop),
        fun _ ⟨p₁, hp₁, h₁⟩ _ ⟨p₂, hp₂, h₂⟩ x y hx hy hxy ↦ ⟨x * p₁ + y * p₂,
          convex_Icc (0 : ℝ) 1 hp₁ hp₂ hx hy hxy, by
            rw [← h₁, ← h₂]; ext s'; fin_cases s' <;> simp [φ]; linarith⟩⟩
    · exact ⟨Set.singleton_subset_iff.mpr (mem_probDistSet_iff.mpr (isProbDist_ite_eq 2)),
        isCompact_singleton, convex_singleton _⟩
  have hU_prop :
      ∀ s, U s ⊆ {v | ∀ a, IsProbDist (v a)} ∧ IsCompact (U s) ∧ Convex ℝ (U s) := fun s ↦ by
    have hUeq : U s = Set.univ.pi (fun _ : Fin 1 ↦ probDistSet (Fin 2)) := by ext v; simp [U]
    exact ⟨Set.Subset.rfl, hUeq ▸ isCompact_univ_pi fun _ ↦ isCompact_probDistSet (Fin 2),
      hUeq ▸ convex_pi fun _ _ ↦ convex_probDistSet (Fin 2)⟩
  let u₁ : Fin 3 → Fin 1 → Fin 2 → ℝ := fun s _ ↦
    if s = 0 then binaryPrior 1 else if s = 1 then binaryPrior 0 else binaryPrior 1
  let u₂ : Fin 3 → Fin 1 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then binaryPrior 0 else binaryPrior 1
  let P₁ : Fin 3 → Fin 1 → Fin 3 → ℝ := fun s a s' ↦
    ∑ i, u₁ s a i * (if i = 0 then φ 1 else e₂) s'
  let P₂ : Fin 3 → Fin 1 → Fin 3 → ℝ := fun s a s' ↦
    ∑ i, u₂ s a i * (if i = 0 then φ 0 else e₂) s'
  have hP₁ : P₁ ∈ genRectSet 2 W U := mem_genRectSet_iff.mpr
    ⟨fun i ↦ if i = 0 then φ 1 else e₂, fun i _ ↦ by
      fin_cases i <;> [exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩; exact rfl],
      u₁, fun s _ a ↦ by fin_cases s <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num),
      fun _ _ _ ↦ rfl⟩
  have hP₂ : P₂ ∈ genRectSet 2 W U := mem_genRectSet_iff.mpr
    ⟨fun i ↦ if i = 0 then φ 0 else e₂, fun i _ ↦ by
      fin_cases i <;> [exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩; exact rfl],
      u₂, fun s _ a ↦ by fin_cases s <;> exact isProbDist_binaryPrior (by norm_num) (by norm_num),
      fun _ _ _ ↦ rfl⟩
  refine ⟨2, by decide, W, U, hW_prop, hU_prop, ⟨2, by decide, W, U,
    fun i ↦ ⟨(hW_prop i).1, (hW_prop i).2.1⟩, fun s ↦ ⟨(hU_prop s).1, (hU_prop s).2.1⟩, rfl⟩,
    fun hconv ↦ ?_⟩
  obtain ⟨w, hw, u, hu, hmeq⟩ := mem_genRectSet_iff.mp
    (hconv hP₁ hP₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  obtain ⟨p, _, hp_eq⟩ := by simpa [W] using hw 0 trivial
  have hw1 : w 1 = e₂ := by simpa [W] using hw 1 trivial
  have hu0 : u 0 0 0 + u 0 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hu 0 trivial 0).sum_eq_one
  have hu1 : u 1 0 0 + u 1 0 1 = 1 := by simpa [Fin.sum_univ_two] using (hu 1 trivial 0).sum_eq_one
  have hm02 := hmeq 0 0 2; have hm00 := hmeq 0 0 0
  have hm12 := hmeq 1 0 2; have hm11 := hmeq 1 0 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P₁, P₂, u₁, u₂, Fin.sum_univ_two, φ, e₂,
    hw1, ← hp_eq] at hm02 hm00 hm12 hm11
  norm_num at hm02 hm00 hm12 hm11
  nlinarith

end RectangularInclusions

/-! ### 2. Example 2: `(s + r)`-Rectangular Model (`\label{ex:(s+r)-rectangular}`) -/

section ExampleTwo

/-- Transition kernel for Example 2 (`\label{ex:(s+r)-rectangular}`): 5 states (`0=a`, `1=b`,
`2=c`, `3=d`, `4=e`) and 2 actions (`0=a₁`, `1=a₂`), parametrized by `ξ, p ∈ [0, 1]`. -/
def exSPlusRKernel (ξ p : ℝ) (s : Fin 5) (a : Fin 2) (s' : Fin 5) : ℝ :=
  if s = 0 then
    if a = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
    else (if s' = 1 then 1 - ξ else if s' = 2 then ξ else 0)
  else if s = 1 then (if s' = 1 then 1 else 0)
  else if s = 2 then (if s' = 2 then 1 else 0)
  else (if s' = 3 then 1 - p else if s' = 4 then p else 0)

/-- Unfolding formula for `exSPlusRKernel`. -/
lemma exSPlusRKernel_def (ξ p : ℝ) : exSPlusRKernel ξ p = fun s a s' ↦
    if s = 0 then
      if a = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
      else (if s' = 1 then 1 - ξ else if s' = 2 then ξ else 0)
    else if s = 1 then (if s' = 1 then 1 else 0)
    else if s = 2 then (if s' = 2 then 1 else 0)
    else (if s' = 3 then 1 - p else if s' = 4 then p else 0) := by rfl

/-- Evaluation formula for `exSPlusRKernel`. -/
@[simp, grind =] lemma exSPlusRKernel_apply (ξ p : ℝ) (s : Fin 5) (a : Fin 2) (s' : Fin 5) :
    exSPlusRKernel ξ p s a s' =
      if s = 0 then
        if a = 0 then (if s' = 1 then ξ else if s' = 2 then 1 - ξ else 0)
        else (if s' = 1 then 1 - ξ else if s' = 2 then ξ else 0)
      else if s = 1 then (if s' = 1 then 1 else 0)
      else if s = 2 then (if s' = 2 then 1 else 0)
      else (if s' = 3 then 1 - p else if s' = 4 then p else 0) := by rfl

/-- State-action reward for Example 2: `1` at state `1` (`b`) and `0` elsewhere. -/
def exSPlusRReward (s : Fin 5) (_ : Fin 2) : ℝ := if s = 1 then 1 else 0

/-- Unfolding formula for `exSPlusRReward`. -/
lemma exSPlusRReward_def :
    exSPlusRReward = fun (s : Fin 5) (_ : Fin 2) ↦ if s = 1 then 1 else 0 := by rfl

/-- Evaluation formula for `exSPlusRReward`. -/
@[simp, grind =] lemma exSPlusRReward_apply (s : Fin 5) (a : Fin 2) :
    exSPlusRReward s a = if s = 1 then 1 else 0 := by rfl

/-- The `(s + r)`-rectangular uncertainty set of Example 2. -/
def exSPlusRSet : Set (Fin 5 → Fin 2 → Fin 5 → ℝ) :=
  {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = exSPlusRKernel ξ p}

/-- Unfolding formula for `exSPlusRSet`. -/
lemma exSPlusRSet_def : exSPlusRSet =
    {P | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = exSPlusRKernel ξ p} := by rfl

/-- Membership characterization for `exSPlusRSet`. -/
@[simp, grind =] lemma mem_exSPlusRSet_iff {P : Fin 5 → Fin 2 → Fin 5 → ℝ} :
    P ∈ exSPlusRSet ↔
      ∃ ξ ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ Set.Icc (0 : ℝ) 1, P = exSPlusRKernel ξ p := by rfl

private lemma exSPlusRKernel_affine (ξ p : ℝ) :
    exSPlusRKernel ξ p = exSPlusRKernel 0 0 + ξ • (exSPlusRKernel 1 0 - exSPlusRKernel 0 0) +
      p • (exSPlusRKernel 0 1 - exSPlusRKernel 0 0) := by
  ext s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> ring

/-- For `ξ, p ∈ [0, 1]`, `exSPlusRKernel ξ p` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_exSPlusRKernel {ξ p : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsMDPTransitionKernel (exSPlusRKernel ξ p) :=
  isMDPTransitionKernel_iff_forall_isProbDist.mpr fun s a ↦ isProbDist_iff.mpr
    ⟨fun s' ↦ by fin_cases s <;> fin_cases a <;> fin_cases s' <;> simp <;> linarith,
      by fin_cases s <;> fin_cases a <;> simp [Fin.sum_univ_five]⟩

/-- Every kernel in `exSPlusRSet` is a valid MDP transition kernel. -/
theorem isMDPKernelSet_exSPlusRSet : IsMDPKernelSet exSPlusRSet := by
  rintro _ ⟨ξ, ⟨hξ0, hξ1⟩, p, ⟨hp0, hp1⟩, rfl⟩
  exact isMDPTransitionKernel_exSPlusRKernel hξ0 hξ1 hp0 hp1

/-- `exSPlusRSet` is nonempty. -/
theorem nonempty_exSPlusRSet : exSPlusRSet.Nonempty :=
  ⟨exSPlusRKernel 0 0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- `exSPlusRSet` is compact. -/
theorem isCompact_exSPlusRSet : IsCompact exSPlusRSet :=
  isCompact_affine2 exSPlusRKernel exSPlusRKernel_affine

/-- `exSPlusRSet` is convex over `ℝ`. -/
theorem convex_exSPlusRSet : Convex ℝ exSPlusRSet :=
  convex_affine2 exSPlusRKernel exSPlusRKernel_affine

/-- Example 2: `exSPlusRSet` is `(s + r)`-rectangular with `S₁ = {0, 1, 2}` and `S₂ = {3, 4}`. -/
theorem isSPlusRRectangular_exSPlusRSet : IsSPlusRRectangular exSPlusRSet := by
  let S₁ : Set (Fin 5) := {0, 1, 2}
  let wVec : ℝ → Fin 5 → ℝ := fun p s' ↦ if s' = 3 then 1 - p else if s' = 4 then p else 0
  let W : Fin 1 → Set (Fin 5 → ℝ) := fun _ ↦ wVec '' Set.Icc (0 : ℝ) 1
  refine ⟨S₁, fun s ↦ sMarginal exSPlusRSet s, 1, Nat.one_pos, fun _ _ _ ↦ 1, W,
    fun s _ ↦ ⟨isMDPKernelSet_exSPlusRSet.sMarginal_subset s,
      isCompact_sMarginal isCompact_exSPlusRSet s⟩,
    fun _ _ _ ↦ isProbDist_const_one, fun _ ↦ ⟨fun _ ⟨p, ⟨hp0, hp1⟩, hp⟩ ↦ hp ▸
      mem_probDistSet_iff.mpr (isProbDist_iff.mpr ⟨fun s' ↦ by
        fin_cases s' <;> simp [wVec] <;> linarith, by simp [wVec, Fin.sum_univ_five]⟩),
      isCompact_Icc.image (continuous_pi fun s' ↦ by dsimp only [wVec]; split_ifs <;> fun_prop)⟩,
    ?_⟩
  ext P; simp only [mem_exSPlusRSet_iff, mem_sPlusRRectSet_iff, Set.mem_univ_pi]; constructor
  · rintro ⟨ξ, hξ, p, hp, rfl⟩
    refine ⟨fun s _ ↦ mem_sMarginal_iff.mpr ⟨exSPlusRKernel ξ p, ⟨ξ, hξ, p, hp, rfl⟩, rfl⟩,
      fun _ ↦ wVec p, fun _ ↦ ⟨p, hp, rfl⟩, fun s hs a s' ↦ ?_⟩
    have hs34 : s = 3 ∨ s = 4 := by fin_cases s <;> simp_all [S₁]
    rcases hs34 with rfl | rfl <;> fin_cases a <;> fin_cases s' <;> simp [wVec]
  · rintro ⟨hP1, w, hw, hP2⟩
    obtain ⟨Q₀, ⟨ξ, hξ, _, _, rfl⟩, hQ₀⟩ := mem_sMarginal_iff.mp (hP1 0 (by simp [S₁]))
    obtain ⟨Q₁, ⟨_, _, _, _, rfl⟩, hQ₁⟩ := mem_sMarginal_iff.mp (hP1 1 (by simp [S₁]))
    obtain ⟨Q₂, ⟨_, _, _, _, rfl⟩, hQ₂⟩ := mem_sMarginal_iff.mp (hP1 2 (by simp [S₁]))
    obtain ⟨p, hp, hw0⟩ := hw 0
    refine ⟨ξ, hξ, p, hp, ?_⟩
    ext s a s'; fin_cases s <;> dsimp
    · rw [← congrFun (congrFun hQ₀ a) s']; fin_cases a <;> fin_cases s' <;> simp
    · rw [← congrFun (congrFun hQ₁ a) s']; fin_cases s' <;> simp
    · rw [← congrFun (congrFun hQ₂ a) s']; fin_cases s' <;> simp
    · rw [hP2 3 (by simp [S₁]) a s', Fin.sum_univ_one, one_mul, ← hw0]; fin_cases s' <;> simp [wVec]
    · rw [hP2 4 (by simp [S₁]) a s', Fin.sum_univ_one, one_mul, ← hw0]; fin_cases s' <;> simp [wVec]

/-- Example 2: `exSPlusRSet` is generalized rectangular. -/
theorem isGeneralizedRectangular_exSPlusRSet : IsGeneralizedRectangular exSPlusRSet :=
  isSPlusRRectangular_exSPlusRSet.isGeneralizedRectangular

/-- Example 2: `exSPlusRSet` satisfies weak `s`-SSP. -/
theorem hasWeakSSSP_exSPlusRSet : HasWeakSSSP exSPlusRSet :=
  isSPlusRRectangular_exSPlusRSet.hasWeakSSSP nonempty_exSPlusRSet

/-- Example 2: `exSPlusRSet` is weakly `s`-DP-compatible. -/
theorem isWeaklySDPCompatible_exSPlusRSet : IsWeaklySDPCompatible exSPlusRSet :=
  isSPlusRRectangular_exSPlusRSet.isWeaklySDPCompatible nonempty_exSPlusRSet

/-- Example 2: `exSPlusRSet` is not `s`-rectangular because `p` couples states `3` and `4`. -/
theorem not_isSRectangular_exSPlusRSet : ¬ IsSRectangular exSPlusRSet := by
  intro hrec
  let Pmix : Fin 5 → Fin 2 → Fin 5 → ℝ :=
    fun s ↦ if s = 3 then exSPlusRKernel 0 0 3 else exSPlusRKernel 0 1 s
  have hmem : Pmix ∈ sRectExt exSPlusRSet := mem_sRectExt_iff.mpr fun s ↦ by
    by_cases hs : s = 3
    · subst hs; exact mem_sMarginal_iff.mpr ⟨exSPlusRKernel 0 0,
        ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by simp [Pmix]⟩
    · exact mem_sMarginal_iff.mpr ⟨exSPlusRKernel 0 1,
        ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩, by simp [Pmix, hs]⟩
  obtain ⟨ξ, _, p, _, heq⟩ := mem_exSPlusRSet_iff.mp ((isSRectangular_iff_subset.mp hrec) hmem)
  have h3 := congrFun (congrFun (congrFun heq 3) 0) 4
  have h4 := congrFun (congrFun (congrFun heq 4) 0) 4
  simp [Pmix] at h3 h4; linarith

/-- Example 2: `exSPlusRSet` does not satisfy weak `(s, a)`-SSP. -/
theorem not_hasWeakSASSP_exSPlusRSet : ¬ HasWeakSASSP exSPlusRSet := by
  intro hSSP
  obtain ⟨P, hP⟩ := hSSP (fun s' : Fin 5 ↦ if s' = 1 then 1 else 0)
  have h00 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP 0) 0)
  have h01 := mem_sArgMin_iff.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hP 0) 1)
  obtain ⟨ξ, ⟨hξ0, _⟩, p, _, rfl⟩ := mem_exSPlusRSet_iff.mp h00.1
  have hle0 := h00.2 (exSPlusRKernel 0 0)
    ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hle1 := h01.2 (exSPlusRKernel 1 0)
    ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  simp at hle0 hle1; linarith

/-- Closed-form nominal policy value for Example 2 at discount `γ = 1 / 2`. -/
theorem rmdpNominalValue_exSPlusRKernel {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π)
    {ξ p : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rmdpNominalValue (stateActionReward exSPlusRReward) (1 / 2) π (exSPlusRKernel ξ p) =
      fun s ↦ if s = 0 then π 0 0 * ξ + π 0 1 * (1 - ξ) else if s = 1 then 2 else 0 := by
  have hKer := isMDPTransitionKernel_exSPlusRKernel hξ0 hξ1 hp0 hp1
  refine (eq_rmdpNominalValue_of_fixedPt (stateActionReward exSPlusRReward) hπ hKer
    (by norm_num) (by norm_num) ?_).symm
  ext s; rw [rmdpNominalBellmanOp_stateActionReward hKer]
  have hπ0 : π 0 0 + π 0 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one 0
  have hπ1 : π 1 0 + π 1 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one 1
  fin_cases s <;> simp [Fin.sum_univ_two, Fin.sum_univ_five] <;> linarith

/-- Exact worst-case `s`-value at state `0` in Example 2 at `γ = 1 / 2`:
`min (π 0 0) (1 - π 0 0)`. -/
theorem sInf_rmdpNominalValue_exSPlusRSet_zero {π : Fin 5 → Fin 2 → ℝ}
    (hπ : IsStationaryPolicy π) :
    sInf ((fun P ↦ rmdpNominalValue (stateActionReward exSPlusRReward) (1 / 2) π P 0) ''
        exSPlusRSet) = min (π 0 0) (1 - π 0 0) := by
  have hπ0 : π 0 0 + π 0 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one 0
  have hπ1_eq : π 0 1 = 1 - π 0 0 := by linarith
  refine csInf_image_eq_of_forall_ge ?_ ?_
  · rintro _ ⟨ξ, ⟨hξ0, hξ1⟩, p, ⟨hp0, hp1⟩, rfl⟩
    rw [rmdpNominalValue_exSPlusRKernel hπ hξ0 hξ1 hp0 hp1]
    simp only [↓reduceIte, hπ1_eq]
    nlinarith [min_le_left (π 0 0) (1 - π 0 0), min_le_right (π 0 0) (1 - π 0 0)]
  · by_cases hle : π 0 0 ≤ 1 - π 0 0
    · refine ⟨exSPlusRKernel 1 0, ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [rmdpNominalValue_exSPlusRKernel hπ zero_le_one le_rfl le_rfl zero_le_one]
      simp [hπ1_eq, min_eq_left hle]
    · refine ⟨exSPlusRKernel 0 0, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [rmdpNominalValue_exSPlusRKernel hπ le_rfl zero_le_one le_rfl zero_le_one]
      simp [hπ1_eq, min_eq_right (le_of_not_ge hle)]

/-- Exact `s`-rectangular policy value at state `0` in Example 2 at `γ = 1 / 2`. -/
theorem rmdpSValue_exSPlusRSet_zero {π : Fin 5 → Fin 2 → ℝ} (hπ : IsStationaryPolicy π) :
    rmdpSValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) π 0 =
      min (π 0 0) (1 - π 0 0) := by
  let δ : Fin 5 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hcomp := isWeaklySDPCompatible_exSPlusRSet π exSPlusRReward (1 / 2) δ hπ
    (by norm_num) (by norm_num) (isProbDist_ite_eq 0)
  have hrhs : ((fun P ↦ ∑ s : Fin 5, δ s *
        rmdpNominalValue (stateActionReward exSPlusRReward) (1 / 2) π P s) '' exSPlusRSet) =
      ((fun P ↦ rmdpNominalValue (stateActionReward exSPlusRReward) (1 / 2) π P 0) ''
        exSPlusRSet) := by ext y; simp [δ]
  have hlhs : sInf ((fun P ↦ ∑ s : Fin 5, δ s *
        rmdpNominalValue (stateActionReward exSPlusRReward) (1 / 2) π P s) '' exSPlusRSet) =
      min (π 0 0) (1 - π 0 0) := by
    rw [hrhs, sInf_rmdpNominalValue_exSPlusRSet_zero hπ]
  have hrhs' : ∑ s : Fin 5, δ s *
        rmdpSValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) π s =
      rmdpSValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) π 0 := by simp [δ]
  rw [hlhs, hrhs'] at hcomp
  exact hcomp.symm

/-- Every deterministic stationary policy attains robust `s`-value `0` at state `0` in Example 2
at `γ = 1 / 2`. -/
theorem rmdpSValue_exSPlusRSet_det_zero (d : Fin 5 → Fin 2) :
    rmdpSValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2)
      (detStationaryPolicy d) 0 = 0 := by
  rw [rmdpSValue_exSPlusRSet_zero (isStationaryPolicy_detStationaryPolicy d)]
  by_cases h0 : d 0 = 0 <;> simp [detStationaryPolicy_apply, h0]

/-- The uniform randomized optimal stationary policy `a₁` (`1/2`) and `a₂` (`1/2`) for Example 2.
-/
noncomputable def exSPlusROptPolicy : Fin 5 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2

/-- Unfolding formula for `exSPlusROptPolicy`. -/
lemma exSPlusROptPolicy_def :
    exSPlusROptPolicy = fun (_ : Fin 5) (_ : Fin 2) ↦ (1 / 2 : ℝ) := by rfl

/-- Evaluation formula for `exSPlusROptPolicy`. -/
@[simp, grind =] lemma exSPlusROptPolicy_apply (s : Fin 5) (a : Fin 2) :
    exSPlusROptPolicy s a = 1 / 2 := by rfl

/-- `exSPlusROptPolicy` is a valid stationary policy. -/
theorem isStationaryPolicy_exSPlusROptPolicy : IsStationaryPolicy exSPlusROptPolicy := fun _ ↦
  isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩

/-- `exSPlusROptPolicy` achieves robust `s`-value `1 / 2` at state `0` in Example 2. -/
theorem rmdpSValue_exSPlusROptPolicy_zero :
    rmdpSValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) exSPlusROptPolicy 0 =
      1 / 2 := by
  rw [rmdpSValue_exSPlusRSet_zero isStationaryPolicy_exSPlusROptPolicy]; norm_num

/-- In Example 2 at `γ = 1 / 2`, `rmdpSOptValue` at state `0` is `1 / 2`, whereas `rmdpSAOptValue`
at state `0` is `0`, and any optimal stationary policy must randomize `π 0 0 = 1 / 2`. -/
theorem rmdpSOptValue_exSPlusRSet_zero :
    rmdpSOptValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) 0 = 1 / 2 := by
  obtain ⟨πstar, hπstar, _, hval, _⟩ := exists_stationary_rmdpSValue_eq_rmdpSOptValue
    nonempty_exSPlusRSet isMDPKernelSet_exSPlusRSet (stateActionReward exSPlusRReward)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hle : rmdpSOptValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) 0 ≤ 1 / 2 := by
    rw [← hval, rmdpSValue_exSPlusRSet_zero hπstar]
    linarith [min_le_left (πstar 0 0) (1 - πstar 0 0), min_le_right (πstar 0 0) (1 - πstar 0 0)]
  have hge :
      (1 / 2 : ℝ) ≤ rmdpSOptValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) 0 := by
    have hle' := rmdpSValue_le_rmdpSOptValue nonempty_exSPlusRSet
      isMDPKernelSet_exSPlusRSet (stateActionReward exSPlusRReward)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      isStationaryPolicy_exSPlusROptPolicy 0
    rwa [rmdpSValue_exSPlusROptPolicy_zero] at hle'
  exact le_antisymm hle hge

/-- In Example 2 at `γ = 1 / 2`, `rmdpSAOptValue` at state `0` equals `0`. -/
theorem rmdpSAOptValue_exSPlusRSet_zero :
    rmdpSAOptValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) 0 = 0 := by
  obtain ⟨dstar, _, hval, _⟩ := exists_det_rmdpSAValue_eq_rmdpSAOptValue
    nonempty_exSPlusRSet isMDPKernelSet_exSPlusRSet (stateActionReward exSPlusRReward)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [← hval, ← rmdpSValue_detStationaryPolicy_eq_rmdpSAValue, rmdpSValue_exSPlusRSet_det_zero]

/-- In Example 2 at `γ = 1 / 2`, any stationary policy attaining the optimal robust value `1 / 2`
starting at state `0` must satisfy `π 0 0 = 1 / 2` and `π 0 1 = 1 / 2`. -/
theorem optimal_stationaryPolicy_exSPlusRSet_eq_half {π : Fin 5 → Fin 2 → ℝ}
    (hπ : IsStationaryPolicy π)
    (hopt : rmdpSValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) π 0 =
      rmdpSOptValue exSPlusRSet (stateActionReward exSPlusRReward) (1 / 2) 0) :
    π 0 0 = 1 / 2 ∧ π 0 1 = 1 / 2 := by
  rw [rmdpSValue_exSPlusRSet_zero hπ, rmdpSOptValue_exSPlusRSet_zero] at hopt
  have h1 : (1 / 2 : ℝ) ≤ π 0 0 := hopt ▸ min_le_left _ _
  have h2 : (1 / 2 : ℝ) ≤ 1 - π 0 0 := hopt ▸ min_le_right _ _
  have hsum : π 0 0 + π 0 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one 0
  exact ⟨by linarith, by linarith⟩

/-- Example 2: `exSPlusRSet` is not weakly `(s, a)`-DP-compatible. -/
theorem not_isWeaklySADPCompatible_exSPlusRSet : ¬ IsWeaklySADPCompatible exSPlusRSet := by
  intro hCompat
  have heq := congr_fun (rmdpSAOptValue_eq_rmdpSOptValue_of_isWeaklySADPCompatible hCompat
    (isStateActionReward_stateActionReward exSPlusRReward) (1 / 2)) 0
  rw [rmdpSAOptValue_exSPlusRSet_zero, rmdpSOptValue_exSPlusRSet_zero] at heq
  norm_num at heq

/-- Example 2: `exSPlusRSet` is not `r`-rectangular. -/
theorem not_isRRectangular_exSPlusRSet : ¬ IsRRectangular exSPlusRSet := fun hrec ↦
  not_hasWeakSASSP_exSPlusRSet (hrec.hasWeakSASSP nonempty_exSPlusRSet isCompact_exSPlusRSet)

/-- Example 2: `exSPlusRSet` is not generalized `r`-rectangular. -/
theorem not_isGeneralizedRRectangular_exSPlusRSet :
    ¬ IsGeneralizedRRectangular exSPlusRSet := fun hrec ↦
  not_hasWeakSASSP_exSPlusRSet (hrec.hasWeakSASSP nonempty_exSPlusRSet)

end ExampleTwo

end Papers.arxiv_2411_08435
