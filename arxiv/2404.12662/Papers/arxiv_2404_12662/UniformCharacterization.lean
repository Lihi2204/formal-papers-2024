module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Tanimoto, "Best Simultaneous
   Approximation of Functions and a Generalized Minimax Theorem", arXiv:2404.12662 (v1),
   https://arxiv.org/abs/2404.12662v1. Original paper copyright (c) 2024 Shinji Tanimoto, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2404_12662.Minimax

/-!
# Characterization of Uniform Best Simultaneous Approximation

This module formalizes under standard Lean axioms the uniform best simultaneous approximation
(BSA) problem and its characterization theorem from Sections 1 and 2 of Shinji Tanimoto, *Best
Simultaneous Approximation of Functions and a Generalized Minimax Theorem* (`arXiv:2404.12662v1`).

Given a nonempty compact space `X`, a real normed space `Y`, a finite-dimensional subspace
`H ⊆ C(X, Y)` of dimension `n`, and a continuous family `F : A → C(X, Y)` indexed by a nonempty
compact space `A`, an element `fStar ∈ H` is a best simultaneous approximation to `F` from `H` if it
minimizes the simultaneous uniform error `maxUniformError F f = ⨆ a : A, ‖F a - f‖` over `H`. Using
the generalized minimax theorem on the closed unit ball `{f ∈ H | ‖f - fStar‖ ≤ 1}` in `H` against
the compact product `A × X`, `fStar ∈ H` is a uniform BSA if and only if there exist `1 ≤ k ≤ n + 1`
parameters `a : Fin k → A`, evaluation points `x : Fin k → X`, and strictly positive weights
`lam : Fin k → ℝ` summing to `1` such that `fStar` minimizes the weighted pointwise error
`f ↦ ∑ i, lam i * ‖F (a i) (x i) - f (x i)‖` over `H` and every `(a i, x i)` attains the full
simultaneous uniform error `maxUniformError F fStar`.

Nonemptiness of `X` and `A` (`[Nonempty X]`, `[Nonempty A]`) is made explicit wherever maximum
attainment on `X` or `A` is used. Neither `T2Space X` nor `T2Space A` is required because `C(X, Y)`
is already Hausdorff under its uniform norm whenever `Y` is a normed space; omitting Hausdorffness
on `X` and `A` strictly generalizes the source statements. Likewise, the characterization theorem
holds for arbitrary `n : ℕ` with `Module.finrank ℝ H = n`, encompassing `n = 0` as well as `1 ≤ n`.

## Main declarations

* `Papers.arxiv_2404_12662.exists_norm_apply_eq_norm` and
  `Papers.arxiv_2404_12662.isGreatest_range_norm_apply`: attainment of the uniform norm
  `‖f‖ = ⨆ x : X, ‖f x‖` on a nonempty compact space `X`.
* `Papers.arxiv_2404_12662.maxUniformError` and `Papers.arxiv_2404_12662.IsUniformBSA`:
  simultaneous uniform error functional and best simultaneous approximation predicate in `C(X, Y)`,
  with unconditional existence theorem `exists_isUniformBSA` for finite-dimensional subspaces `H`.
* `Papers.arxiv_2404_12662.uniformObjective`: the joint error payoff
  `J(f, (a, x)) = ‖F a x - f x‖`, together with joint continuity, slice-wise convexity, and
  double-supremum equivalence `isUniformBSA_iff_iSup_prod`.
* `Papers.arxiv_2404_12662.isUniformBSA_iff_exists_posSimplexWeight`: characterization theorem for
  uniform BSA in `C(X, Y)` via `1 ≤ k ≤ n + 1` extremal pairs `(a i, x i)` and positive simplex
  weights.
* `Papers.arxiv_2404_12662.SimplexParam`, `Papers.arxiv_2404_12662.convexCombFamily`,
  `Papers.arxiv_2404_12662.iSup_norm_sub_eq_maxUniformError_convexCombFamily`, and
  `Papers.arxiv_2404_12662.isUniformBSA_fin_iff_exists_posSimplexWeight`: simplex reduction and
  characterization for finite families `g : Fin ℓ → C(X, Y)`.
* `Papers.arxiv_2404_12662.iSup_abs_sub_eq_max_norm_envelopes`,
  `Papers.arxiv_2404_12662.iSup_iSup_abs_sub_eq_max_norm_envelopes`, and
  `Papers.arxiv_2404_12662.isUniformBSA_two_envelopes_iff`: pointwise lower/upper envelope
  reduction for uniformly bounded real-valued families `{f_a}_{a ∈ A}` on `X`.
* `Papers.arxiv_2404_12662.uniformBSABenchmark_nonvacuous`: concrete intended-domain benchmark on
  `C(Set.Icc (0 : ℝ) 1, ℝ)` with `A = Set.Icc (-1 : ℝ) 1` and `n = 1` witnessing joint
  satisfiability with strictly positive optimal error `3 / 2`.

## Source correspondence

* Section 1, pointwise envelope formulation for `C(X)` (`main.tex`, lines 39–51):
  `iInf_and_iSup_eq_envelopes`, `isGreatest_abs_sub_envelopes`,
  `iSup_abs_sub_eq_max_norm_envelopes`, `iSup_iSup_abs_sub_eq_max_norm_envelopes`, and
  `isUniformBSA_two_envelopes_iff`.
* Section 1, double-maximum BSA definition in `C(X, Y)` (`main.tex`, lines 56–64) and Section 2,
  uniform norm and BSA setup (`main.tex`, lines 97–114): `exists_norm_apply_eq_norm`,
  `isLUB_range_norm_apply`, `maxUniformError`, `IsUniformBSA`, `uniformObjective`,
  `continuous_uncurry_uniformObjective`, `convexOn_uniformObjective`,
  `iSup_uniformObjective_eq_maxUniformError`, and `isUniformBSA_iff_iSup_prod`.
* Section 2, Theorem 2 (`main.tex`, lines 116–164): `isUniformBSA_iff_exists_posSimplexWeight` and
  sufficiency lemma `isUniformBSA_of_posSimplexWeight`.
* Section 2, finite-family simplex reduction (`main.tex`, lines 166–176): `SimplexParam`,
  `convexCombFamily`, `continuous_convexCombFamily`,
  `iSup_norm_sub_eq_maxUniformError_convexCombFamily`, `isUniformBSA_convexCombFamily_iff`,
  `isUniformBSA_fin_iff_exists_simplexParam`, and `isUniformBSA_fin_iff_exists_posSimplexWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12662

/-! ### Uniform norm attainment and joint evaluation continuity on `C(X, Y)` -/

/-- Joint continuity of the evaluation map `(f, x) ↦ f x` on `C(X, Y) × X` when `X` is compact and
`Y` is a pseudometric space. -/
private theorem continuous_eval_continuousMap {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [PseudoMetricSpace Y] :
    Continuous (fun p : C(X, Y) × X ↦ p.1 p.2) :=
  BoundedContinuousFunction.instContinuousEval.continuous_eval.comp
    ((ContinuousMap.isometryEquivBoundedOfCompact X Y).continuous.prodMap continuous_id)

/-- On a nonempty compact space `X`, the uniform norm `‖f‖` of `f : C(X, Y)` equals the supremum
`⨆ x : X, ‖f x‖` and is attained at some point `x₀ : X`. -/
theorem exists_norm_apply_eq_norm {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [SeminormedAddCommGroup Y]
    (f : C(X, Y)) :
    ∃ x₀ : X, ‖f x₀‖ = ‖f‖ := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    f.continuous.norm.continuousOn
  refine ⟨x₀, le_antisymm (f.norm_coe_le_norm x₀) ?_⟩
  exact (f.norm_le_of_nonempty).mpr fun x ↦ hx₀ (Set.mem_univ x)

/-- On a nonempty compact space `X`, `‖f‖` is the greatest element of
`Set.range (fun x ↦ ‖f x‖)`. -/
theorem isGreatest_range_norm_apply {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [SeminormedAddCommGroup Y]
    (f : C(X, Y)) :
    IsGreatest (Set.range fun x : X ↦ ‖f x‖) ‖f‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_norm_apply_eq_norm f
  refine ⟨⟨x₀, hx₀⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact f.norm_coe_le_norm x

/-- On a nonempty compact space `X`, `‖f‖` is the least upper bound of
`Set.range (fun x ↦ ‖f x‖)`. -/
theorem isLUB_range_norm_apply {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [SeminormedAddCommGroup Y]
    (f : C(X, Y)) :
    IsLUB (Set.range fun x : X ↦ ‖f x‖) ‖f‖ :=
  (isGreatest_range_norm_apply f).isLUB

/-! ### Simultaneous uniform error and best simultaneous approximation -/

/-- Simultaneous uniform approximation error `⨆ a : A, ‖F a - f‖` of `f : C(X, Y)` with respect to
a family `F : A → C(X, Y)`. -/
@[expose]
noncomputable def maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) : ℝ :=
  ⨆ a : A, ‖F a - f‖

/-- Definitional unfolding of `maxUniformError`. -/
theorem maxUniformError_def {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) :
    maxUniformError F f = ⨆ a : A, ‖F a - f‖ :=
  rfl

/-- The simultaneous uniform error `maxUniformError F f` is always nonnegative. -/
theorem maxUniformError_nonneg {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) :
    0 ≤ maxUniformError F f :=
  Real.iSup_nonneg fun a ↦ norm_nonneg (F a - f)

/-- If `F : A → C(X, Y)` is continuous on a compact space `A`, the family of error norms
`a ↦ ‖F a - f‖` is bounded above. -/
theorem bddAbove_range_norm_sub {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, Y)} (hF : Continuous F) (f : C(X, Y)) :
    BddAbove (Set.range fun a : A ↦ ‖F a - f‖) :=
  (isCompact_range (hF.sub continuous_const).norm).bddAbove

/-- For a continuous family `F` on a compact space `A`, every individual uniform error `‖F a - f‖`
is bounded above by `maxUniformError F f`. -/
theorem norm_sub_le_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, Y)} (hF : Continuous F) (f : C(X, Y)) (a : A) :
    ‖F a - f‖ ≤ maxUniformError F f :=
  le_ciSup (bddAbove_range_norm_sub hF f) a

/-- Pointwise error bound `‖F a x - f x‖ ≤ maxUniformError F f` for a continuous family `F` on a
compact space `A`. -/
theorem norm_apply_sub_le_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, Y)} (hF : Continuous F) (f : C(X, Y)) (a : A) (x : X) :
    ‖F a x - f x‖ ≤ maxUniformError F f :=
  ((F a - f).norm_coe_le_norm x).trans (norm_sub_le_maxUniformError hF f a)

/-- Upper-bound characterization of `maxUniformError F f` when `A` is compact and nonempty and `F`
is continuous. -/
theorem maxUniformError_le_iff {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) {f : C(X, Y)} {M : ℝ} :
    maxUniformError F f ≤ M ↔ ∀ a : A, ‖F a - f‖ ≤ M :=
  ⟨fun h a ↦ (norm_sub_le_maxUniformError hF f a).trans h, fun h ↦ ciSup_le h⟩

/-- On a nonempty compact parameter space `A`, a continuous family `F : A → C(X, Y)` attains
`maxUniformError F f` at some index `a₀ : A`, and `maxUniformError F f` is the greatest element and
least upper bound of `Set.range (fun a ↦ ‖F a - f‖)`. -/
theorem exists_norm_sub_eq_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) (f : C(X, Y)) :
    (∃ a₀ : A, ‖F a₀ - f‖ = maxUniformError F f) ∧
      IsGreatest (Set.range fun a : A ↦ ‖F a - f‖) (maxUniformError F f) ∧
      IsLUB (Set.range fun a : A ↦ ‖F a - f‖) (maxUniformError F f) := by
  have hcont : Continuous (fun a : A ↦ ‖F a - f‖) := (hF.sub continuous_const).norm
  obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have ha₀_eq : ‖F a₀ - f‖ = maxUniformError F f :=
    le_antisymm (norm_sub_le_maxUniformError hF f a₀)
      (ciSup_le fun a ↦ ha₀ (Set.mem_univ a))
  have hgreat : IsGreatest (Set.range fun a : A ↦ ‖F a - f‖) (maxUniformError F f) := by
    refine ⟨⟨a₀, ha₀_eq⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact norm_sub_le_maxUniformError hF f a
  exact ⟨⟨a₀, ha₀_eq⟩, hgreat, hgreat.isLUB⟩

/-- For a continuous family `F` on a nonempty compact space `A`, `f ↦ maxUniformError F f` is
`1`-Lipschitz on `C(X, Y)`. -/
theorem lipschitzWith_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) :
    LipschitzWith 1 (maxUniformError F) := by
  refine LipschitzWith.mk_one fun f₁ f₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, maxUniformError_le_iff hF]
    intro a
    have hsub : F a - f₁ = (F a - f₂) - (f₁ - f₂) := by abel
    calc
      ‖F a - f₁‖ = ‖(F a - f₂) - (f₁ - f₂)‖ := by rw [hsub]
      _ ≤ ‖F a - f₂‖ + ‖f₁ - f₂‖ := norm_sub_le _ _
      _ ≤ ‖f₁ - f₂‖ + maxUniformError F f₂ := by
        linarith [norm_sub_le_maxUniformError hF f₂ a]
  · rw [sub_le_iff_le_add, maxUniformError_le_iff hF]
    intro a
    have hsub : F a - f₂ = (F a - f₁) + (f₁ - f₂) := by abel
    calc
      ‖F a - f₂‖ = ‖(F a - f₁) + (f₁ - f₂)‖ := by rw [hsub]
      _ ≤ ‖F a - f₁‖ + ‖f₁ - f₂‖ := norm_add_le _ _
      _ ≤ ‖f₁ - f₂‖ + maxUniformError F f₁ := by
        linarith [norm_sub_le_maxUniformError hF f₁ a]

/-- Continuity of the simultaneous uniform error functional `f ↦ maxUniformError F f`. -/
theorem continuous_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) :
    Continuous (maxUniformError F) :=
  (lipschitzWith_maxUniformError hF).continuous

/-- Convexity of `f ↦ maxUniformError F f` on any convex subset `S ⊆ C(X, Y)` when `A` is compact
and nonempty and `F` is continuous. -/
theorem convexOn_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) {S : Set C(X, Y)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (maxUniformError F) := by
  refine ⟨hS, fun f₁ _ f₂ _ c d hc hd hcd ↦ ?_⟩
  rw [maxUniformError_le_iff hF]
  intro a
  have hcomb : F a - (c • f₁ + d • f₂) = c • (F a - f₁) + d • (F a - f₂) := by
    calc
      F a - (c • f₁ + d • f₂) = (c + d) • F a - (c • f₁ + d • f₂) := by rw [hcd, one_smul]
      _ = c • (F a - f₁) + d • (F a - f₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc
    ‖F a - (c • f₁ + d • f₂)‖ = ‖c • (F a - f₁) + d • (F a - f₂)‖ := by rw [hcomb]
    _ ≤ ‖c • (F a - f₁)‖ + ‖d • (F a - f₂)‖ := norm_add_le _ _
    _ = c * ‖F a - f₁‖ + d * ‖F a - f₂‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
    _ ≤ c * maxUniformError F f₁ + d * maxUniformError F f₂ :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le_maxUniformError hF f₁ a) hc)
        (mul_le_mul_of_nonneg_left (norm_sub_le_maxUniformError hF f₂ a) hd)

/-- Global convexity of `f ↦ maxUniformError F f` on `C(X, Y)`. -/
theorem convexOn_univ_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) :
    ConvexOn ℝ Set.univ (maxUniformError F) :=
  convexOn_maxUniformError hF convex_univ

/-- Best simultaneous approximation (BSA) predicate in the uniform norm: `fStar ∈ H` minimizes
`maxUniformError F` over the subspace `H` of `C(X, Y)`. -/
@[expose]
def IsUniformBSA {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : Submodule ℝ C(X, Y)) (F : A → C(X, Y)) (fStar : C(X, Y)) : Prop :=
  fStar ∈ H ∧ ∀ f ∈ H, maxUniformError F fStar ≤ maxUniformError F f

/-- Definitional unfolding of `IsUniformBSA`. -/
theorem isUniformBSA_def {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : Submodule ℝ C(X, Y)) (F : A → C(X, Y)) (fStar : C(X, Y)) :
    IsUniformBSA H F fStar =
      (fStar ∈ H ∧ ∀ f ∈ H, maxUniformError F fStar ≤ maxUniformError F f) :=
  rfl

/-- Characterization of `IsUniformBSA` by membership in `H` and optimality of `maxUniformError`. -/
@[simp, grind =]
theorem isUniformBSA_iff {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Submodule ℝ C(X, Y)} {F : A → C(X, Y)} {fStar : C(X, Y)} :
    IsUniformBSA H F fStar ↔
      fStar ∈ H ∧ ∀ f ∈ H, maxUniformError F fStar ≤ maxUniformError F f :=
  Iff.rfl

/-- Any two best simultaneous approximations in `H` achieve the exact same simultaneous uniform
error. -/
theorem IsUniformBSA.maxUniformError_eq {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : Submodule ℝ C(X, Y)} {F : A → C(X, Y)} {f₁ f₂ : C(X, Y)}
    (hf₁ : IsUniformBSA H F f₁) (hf₂ : IsUniformBSA H F f₂) :
    maxUniformError F f₁ = maxUniformError F f₂ :=
  le_antisymm (hf₁.2 f₂ hf₂.1) (hf₂.2 f₁ hf₁.1)

/-- Unconditional existence of a uniform best simultaneous approximation in any finite-dimensional
subspace `H ⊆ C(X, Y)` for a continuous family `F` on a nonempty compact space `A`. -/
theorem exists_isUniformBSA {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (H : Submodule ℝ C(X, Y)) [FiniteDimensional ℝ H]
    {F : A → C(X, Y)} (hF : Continuous F) :
    ∃ fStar : C(X, Y), IsUniformBSA H F fStar := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let r : ℝ := maxUniformError F 0 + ‖F a₀‖
  have hr : 0 ≤ r := add_nonneg (maxUniformError_nonneg F 0) (norm_nonneg (F a₀))
  let K : Set C(X, Y) := {f ∈ (H : Set C(X, Y)) | ‖f - 0‖ ≤ r}
  have hK_compact : IsCompact K := isCompact_sub_norm_le H H.zero_mem r
  have hK_ne : K.Nonempty := nonempty_sub_norm_le H.zero_mem hr
  obtain ⟨fStar, hfStarK, hminK⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_maxUniformError hF).continuousOn
  refine ⟨fStar, hfStarK.1, fun f hf ↦ ?_⟩
  by_cases hle : ‖f - 0‖ ≤ r
  · exact hminK ⟨hf, hle⟩
  · have hgt : r < ‖f - 0‖ := not_le.mp hle
    have h0K : (0 : C(X, Y)) ∈ K := mem_sub_norm_le_self H.zero_mem hr
    have hfStar_le_zero : maxUniformError F fStar ≤ maxUniformError F 0 := hminK h0K
    have hnorm_f : ‖f‖ - ‖F a₀‖ ≤ ‖F a₀ - f‖ := by
      have htri : ‖f‖ ≤ ‖F a₀‖ + ‖F a₀ - f‖ := by
        calc
          ‖f‖ = ‖F a₀ - (F a₀ - f)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖F a₀‖ + ‖F a₀ - f‖ := norm_sub_le _ _
      linarith
    have ha₀_le : ‖F a₀ - f‖ ≤ maxUniformError F f := norm_sub_le_maxUniformError hF f a₀
    have hfnorm : ‖f - 0‖ = ‖f‖ := by rw [sub_zero]
    linarith

/-! ### Joint error payoff `J(f, a, x) = ‖F a x - f x‖` and double-supremum equivalence -/

/-- Joint error payoff `J(f, (a, x)) = ‖F a x - f x‖` for uniform simultaneous approximation. -/
@[expose]
def uniformObjective {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) (p : A × X) : ℝ :=
  ‖F p.1 p.2 - f p.2‖

/-- Definitional unfolding of `uniformObjective`. -/
theorem uniformObjective_def {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) (p : A × X) :
    uniformObjective F f p = ‖F p.1 p.2 - f p.2‖ :=
  rfl

/-- Evaluation of `uniformObjective` at a product pair `p : A × X`. -/
@[simp, grind =]
theorem uniformObjective_apply {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) (p : A × X) :
    uniformObjective F f p = ‖F p.1 p.2 - f p.2‖ :=
  rfl

/-- Evaluation of `uniformObjective` at an explicit pair `(a, x)`. -/
theorem uniformObjective_mk {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y]
    (F : A → C(X, Y)) (f : C(X, Y)) (a : A) (x : X) :
    uniformObjective F f (a, x) = ‖F a x - f x‖ :=
  rfl

/-- When `X` is compact and `F : A → C(X, Y)` is continuous, `uniformObjective F` is jointly
continuous on `C(X, Y) × (A × X)`. -/
theorem continuous_uncurry_uniformObjective {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [TopologicalSpace A]
    {F : A → C(X, Y)} (hF : Continuous F) :
    Continuous (Function.uncurry (uniformObjective F)) := by
  have hev : Continuous (fun r : C(X, Y) × X ↦ r.1 r.2) := continuous_eval_continuousMap
  have h1 : Continuous (fun q : C(X, Y) × (A × X) ↦ F q.2.1 q.2.2) :=
    hev.comp ((hF.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have h2 : Continuous (fun q : C(X, Y) × (A × X) ↦ q.1 q.2.2) :=
    hev.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact (h1.sub h2).norm

/-- Restriction of joint continuity of `uniformObjective F` to `H × A × X` for any submodule `H`. -/
theorem continuous_uniformObjective_submodule {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A]
    (H : Submodule ℝ C(X, Y)) {F : A → C(X, Y)} (hF : Continuous F) :
    Continuous (fun q : H × A × X ↦ uniformObjective F (q.1 : C(X, Y)) q.2) :=
  (continuous_uncurry_uniformObjective hF).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- For every parameter-point pair `p : A × X`, `f ↦ uniformObjective F f p` is convex on any
convex subset `S ⊆ C(X, Y)`. -/
theorem convexOn_uniformObjective {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : A → C(X, Y)) {S : Set C(X, Y)} (hS : Convex ℝ S) (p : A × X) :
    ConvexOn ℝ S (fun f : C(X, Y) ↦ uniformObjective F f p) := by
  refine ⟨hS, fun f₁ _ f₂ _ a b ha hb hab ↦ ?_⟩
  simp only [uniformObjective_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply]
  have hcomb : F p.1 p.2 - (a • f₁ p.2 + b • f₂ p.2) =
      a • (F p.1 p.2 - f₁ p.2) + b • (F p.1 p.2 - f₂ p.2) := by
    calc
      F p.1 p.2 - (a • f₁ p.2 + b • f₂ p.2) =
          (a + b) • F p.1 p.2 - (a • f₁ p.2 + b • f₂ p.2) := by rw [hab, one_smul]
      _ = a • (F p.1 p.2 - f₁ p.2) + b • (F p.1 p.2 - f₂ p.2) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  calc
    ‖F p.1 p.2 - (a • f₁ p.2 + b • f₂ p.2)‖ =
        ‖a • (F p.1 p.2 - f₁ p.2) + b • (F p.1 p.2 - f₂ p.2)‖ := by rw [hcomb]
    _ ≤ ‖a • (F p.1 p.2 - f₁ p.2)‖ + ‖b • (F p.1 p.2 - f₂ p.2)‖ := norm_add_le _ _
    _ = a * ‖F p.1 p.2 - f₁ p.2‖ + b * ‖F p.1 p.2 - f₂ p.2‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Global slice-wise convexity of `f ↦ uniformObjective F f p` on `C(X, Y)`. -/
theorem convexOn_univ_uniformObjective {X Y A : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : A → C(X, Y)) (p : A × X) :
    ConvexOn ℝ Set.univ (fun f : C(X, Y) ↦ uniformObjective F f p) :=
  convexOn_uniformObjective F convex_univ p

/-- When `X` and `A` are compact and nonempty and `F` is continuous, the double supremum
`⨆ p : A × X, uniformObjective F f p` coincides with `maxUniformError F f`. -/
theorem iSup_uniformObjective_eq_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) (f : C(X, Y)) :
    (⨆ p : A × X, uniformObjective F f p) = maxUniformError F f := by
  have hcont_on : ContinuousOn (Function.uncurry (uniformObjective F))
      ((Set.univ : Set C(X, Y)) ×ˢ Set.univ) :=
    (continuous_uncurry_uniformObjective hF).continuousOn
  have hbdd_prod : BddAbove (Set.range (uniformObjective F f)) :=
    bddAbove_range_of_continuousOn hcont_on (Set.mem_univ f)
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun p ↦ norm_apply_sub_le_maxUniformError hF f p.1 p.2
  · rw [maxUniformError_le_iff hF]
    intro a
    exact ((F a - f).norm_le_of_nonempty).mpr fun x ↦ le_ciSup hbdd_prod (a, x)

/-- Attainment and least-upper-bound property of `uniformObjective F f` over `A × X`. -/
theorem exists_uniformObjective_eq_maxUniformError {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [SeminormedAddCommGroup Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F) (f : C(X, Y)) :
    (∃ p : A × X, ‖F p.1 p.2 - f p.2‖ = maxUniformError F f) ∧
      IsLUB (Set.range fun p : A × X ↦ ‖F p.1 p.2 - f p.2‖) (maxUniformError F f) := by
  have hcont_on : ContinuousOn (Function.uncurry (uniformObjective F))
      ((Set.univ : Set C(X, Y)) ×ˢ Set.univ) :=
    (continuous_uncurry_uniformObjective hF).continuousOn
  obtain ⟨⟨p, hp⟩, hlub⟩ := exists_eq_ciSup_of_continuousOn hcont_on (Set.mem_univ f)
  rw [iSup_uniformObjective_eq_maxUniformError hF f] at hp hlub
  exact ⟨⟨p, hp⟩, hlub⟩

/-- Equivalence of `IsUniformBSA` with the double-supremum formulation over `A × X`. -/
theorem isUniformBSA_iff_iSup_prod {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {H : Submodule ℝ C(X, Y)} {F : A → C(X, Y)} (hF : Continuous F) {fStar : C(X, Y)} :
    IsUniformBSA H F fStar ↔
      fStar ∈ H ∧ ∀ f ∈ H,
        (⨆ p : A × X, ‖F p.1 p.2 - fStar p.2‖) ≤ ⨆ p : A × X, ‖F p.1 p.2 - f p.2‖ := by
  simp_rw [isUniformBSA_iff, ← uniformObjective_apply,
    iSup_uniformObjective_eq_maxUniformError hF]

/-! ### Characterization theorem for uniform best simultaneous approximation -/

/-- Sufficiency direction of the uniform BSA characterization: if positive simplex weights `lam`,
parameters `a : Fin k → A`, and evaluation points `x : Fin k → X` witness weighted pointwise
optimality of `fStar ∈ H` and full uniform-error attainment at `fStar`, then `fStar` is a uniform
BSA from `H`. -/
theorem isUniformBSA_of_posSimplexWeight {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A]
    {F : A → C(X, Y)} (hF : Continuous F)
    {H : Submodule ℝ C(X, Y)} {fStar : C(X, Y)} (hfStar : fStar ∈ H)
    {k : ℕ} {a : Fin k → A} {x : Fin k → X} {lam : Fin k → ℝ}
    (hlam : IsPosSimplexWeight lam)
    (hmin : ∀ f ∈ H,
      (∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖) ≤
        ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖)
    (hatt : ∀ i : Fin k,
      ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
        ‖F (a i) - fStar‖ = maxUniformError F fStar) :
    IsUniformBSA H F fStar := by
  refine ⟨hfStar, fun f hf ↦ ?_⟩
  have hpoint : ∀ i : Fin k, ‖F (a i) (x i) - fStar (x i)‖ = maxUniformError F fStar :=
    fun i ↦ (hatt i).1.trans (hatt i).2
  calc
    maxUniformError F fStar
      = (∑ i : Fin k, lam i) * maxUniformError F fStar := by rw [hlam.sum_eq_one, one_mul]
    _ = ∑ i : Fin k, lam i * maxUniformError F fStar := Finset.sum_mul ..
    _ = ∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖ := by simp_rw [hpoint]
    _ ≤ ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖ := hmin f hf
    _ ≤ maxUniformError F f :=
      hlam.sum_mul_le fun i ↦ norm_apply_sub_le_maxUniformError hF f (a i) (x i)

/-- Characterization of uniform best simultaneous approximation in `C(X, Y)` from an `n`-dimensional
subspace `H`: `fStar ∈ H` is a uniform BSA to a continuous family `F : A → C(X, Y)` if and only if
there exist `1 ≤ k ≤ n + 1` indices `a : Fin k → A`, points `x : Fin k → X`, and strictly positive
simplex weights `lam : Fin k → ℝ` such that `fStar` minimizes the weighted pointwise error over `H`
and every pair `(a i, x i)` attains both `‖F (a i) - fStar‖` and `maxUniformError F fStar`. -/
theorem isUniformBSA_iff_exists_posSimplexWeight {X Y A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {F : A → C(X, Y)} (hF : Continuous F)
    {H : Submodule ℝ C(X, Y)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : C(X, Y)} (hfStar : fStar ∈ H) :
    IsUniformBSA H F fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (a : Fin k → A) (x : Fin k → X) (lam : Fin k → ℝ),
          IsPosSimplexWeight lam ∧
          (∀ f ∈ H,
            (∑ i : Fin k, lam i * ‖F (a i) (x i) - fStar (x i)‖) ≤
              ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖) ∧
          (∀ i : Fin k,
            ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
              ‖F (a i) - fStar‖ = maxUniformError F fStar) := by
  refine ⟨fun hBSA ↦ ?_, ?_⟩
  · let U : Set C(X, Y) := {f ∈ (H : Set C(X, Y)) | ‖f - fStar‖ ≤ 1}
    have huStar : fStar ∈ U := mem_sub_norm_le_self hfStar zero_le_one
    have hU_compact : IsCompact U := isCompact_sub_norm_le H hfStar 1
    have hU_convex : Convex ℝ U := convex_sub_norm_le H fStar 1
    let _ : FiniteDimensional ℝ (vectorSpan ℝ U) :=
      finiteDimensional_vectorSpan_sub_norm_le hfStar zero_lt_one
    have hdim : Module.finrank ℝ (vectorSpan ℝ U) = n :=
      (finrank_vectorSpan_sub_norm_le_one hfStar).trans hn
    have hJ_cont : ContinuousOn (Function.uncurry (uniformObjective F)) (U ×ˢ Set.univ) :=
      (continuous_uncurry_uniformObjective hF).continuousOn
    have hJ_conv : ∀ p : A × X, ConvexOn ℝ U (fun f ↦ uniformObjective F f p) :=
      convexOn_uniformObjective F hU_convex
    have hminU : ∀ f ∈ U,
        (⨆ p : A × X, uniformObjective F fStar p) ≤ ⨆ p : A × X, uniformObjective F f p := by
      intro f hfU
      rw [iSup_uniformObjective_eq_maxUniformError hF fStar,
        iSup_uniformObjective_eq_maxUniformError hF f]
      exact hBSA.2 f hfU.1
    obtain ⟨k, hk1, hkn, lam, pStar, hlam, hineq⟩ :=
      (generalized_minimax_pos_weights_eq_dim_iff hdim hU_compact hU_convex hJ_cont hJ_conv
        huStar).mp hminU
    let a : Fin k → A := fun i ↦ (pStar i).1
    let x : Fin k → X := fun i ↦ (pStar i).2
    let Φ : C(X, Y) → ℝ := fun f ↦ ∑ i : Fin k, lam i * ‖F (a i) (x i) - f (x i)‖
    have hΦ_conv : ConvexOn ℝ (H : Set C(X, Y)) Φ := by
      refine ⟨H.convex, fun f₁ hf₁ f₂ hf₂ c d hc hd hcd ↦ ?_⟩
      change ∑ i : Fin k, lam i * uniformObjective F (c • f₁ + d • f₂) (pStar i) ≤
        c * (∑ i : Fin k, lam i * uniformObjective F f₁ (pStar i)) +
          d * (∑ i : Fin k, lam i * uniformObjective F f₂ (pStar i))
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : uniformObjective F (c • f₁ + d • f₂) (pStar i) ≤
          c * uniformObjective F f₁ (pStar i) + d * uniformObjective F f₂ (pStar i) := by
        simpa [smul_eq_mul] using
          (convexOn_uniformObjective F H.convex (pStar i)).2 hf₁ hf₂ hc hd hcd
      have hmul := mul_le_mul_of_nonneg_left hi (hlam.pos i).le
      linarith
    let mu₀ : Fin (n + 1) → ℝ := Pi.single 0 1
    have hmu₀ : IsSimplexWeight mu₀ := isSimplexWeight_single 0
    have hloc : ∀ f ∈ H, ‖f - fStar‖ ≤ 1 → Φ fStar ≤ Φ f := by
      intro f hf hnorm
      exact (hineq f ⟨hf, hnorm⟩ (fun _ ↦ pStar ⟨0, hk1⟩) mu₀ hmu₀).2
    have hglob : ∀ f ∈ H, Φ fStar ≤ Φ f :=
      le_of_convexOn_submodule_of_norm_sub_le_one hΦ_conv hfStar hloc
    have herr_le_sum : maxUniformError F fStar ≤ Φ fStar := by
      rw [maxUniformError_le_iff hF]
      intro b
      refine ((F b - fStar).norm_le_of_nonempty).mpr fun y ↦ ?_
      have hleft := (hineq fStar huStar (fun _ ↦ (b, y)) mu₀ hmu₀).1
      have heval : ∑ j : Fin (n + 1), mu₀ j * uniformObjective F fStar (b, y) =
          ‖F b y - fStar y‖ := by
        dsimp [mu₀]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      rw [ContinuousMap.sub_apply]
      change ‖F b y - fStar y‖ ≤ ∑ j : Fin k, lam j * uniformObjective F fStar (pStar j)
      linarith
    have hhatt : ∀ i : Fin k,
        ‖F (a i) (x i) - fStar (x i)‖ = ‖F (a i) - fStar‖ ∧
          ‖F (a i) - fStar‖ = maxUniformError F fStar := by
      intro i
      have hle_pt : ∀ j : Fin k, ‖F (a j) (x j) - fStar (x j)‖ ≤ maxUniformError F fStar :=
        fun j ↦ norm_apply_sub_le_maxUniformError hF fStar (a j) (x j)
      have heq_max : ‖F (a i) (x i) - fStar (x i)‖ = maxUniformError F fStar :=
        hlam.eq_of_le_of_le_sum_mul hle_pt herr_le_sum i
      have h1 : ‖F (a i) (x i) - fStar (x i)‖ ≤ ‖F (a i) - fStar‖ :=
        (F (a i) - fStar).norm_coe_le_norm (x i)
      have h2 : ‖F (a i) - fStar‖ ≤ maxUniformError F fStar :=
        norm_sub_le_maxUniformError hF fStar (a i)
      exact ⟨le_antisymm h1 (heq_max ▸ h2), le_antisymm h2 (heq_max ▸ h1)⟩
    exact ⟨k, hk1, hkn, a, x, lam, hlam, hglob, hhatt⟩
  · rintro ⟨k, -, -, a, x, lam, hlam, hmin, hatt⟩
    exact isUniformBSA_of_posSimplexWeight hF hfStar hlam hmin hatt

/-! ### Simplex reduction and characterization for finite families -/

/-- Standard simplex parameter space `{α : Fin ℓ → ℝ // IsSimplexWeight α}` equipped with the
subspace topology from `Fin ℓ → ℝ`, used to reduce finite-family uniform approximation to a
compact continuous family. -/
abbrev SimplexParam (ℓ : ℕ) : Type :=
  {α : Fin ℓ → ℝ // IsSimplexWeight α}

/-- Compactness of the standard simplex parameter space `SimplexParam ℓ`. -/
instance instCompactSpaceSimplexParam (ℓ : ℕ) : CompactSpace (SimplexParam ℓ) :=
  isCompact_iff_compactSpace.mp (isCompact_setOf_isSimplexWeight ℓ)

/-- The `j`-th vertex of `SimplexParam ℓ` given by `Pi.single j 1`. -/
@[expose]
def SimplexParam.single {ℓ : ℕ} (j : Fin ℓ) : SimplexParam ℓ :=
  ⟨Pi.single j 1, isSimplexWeight_single j⟩

/-- Coordinate evaluation of `SimplexParam.single`. -/
@[simp, grind =]
theorem SimplexParam.single_apply {ℓ : ℕ} (j i : Fin ℓ) :
    (SimplexParam.single j).1 i = (Pi.single j (1 : ℝ) : Fin ℓ → ℝ) i :=
  rfl

/-- Nonemptiness of `SimplexParam ℓ` when `1 ≤ ℓ` (`[NeZero ℓ]`). -/
instance instNonemptySimplexParam (ℓ : ℕ) [NeZero ℓ] : Nonempty (SimplexParam ℓ) :=
  ⟨SimplexParam.single ⟨0, NeZero.pos ℓ⟩⟩

/-- Continuity of the `j`-th coordinate projection on `SimplexParam ℓ`. -/
theorem continuous_apply_simplexParam {ℓ : ℕ} (j : Fin ℓ) :
    Continuous (fun α : SimplexParam ℓ ↦ α.1 j) :=
  (continuous_apply j).comp continuous_subtype_val

/-- Convex-combination family `α ↦ ∑ j : Fin ℓ, α.1 j • g j` over `SimplexParam ℓ` associated with
a finite tuple `g : Fin ℓ → C(X, Y)`. -/
@[expose]
def convexCombFamily {X Y : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} (g : Fin ℓ → C(X, Y)) (α : SimplexParam ℓ) : C(X, Y) :=
  ∑ j : Fin ℓ, α.1 j • g j

/-- Definitional unfolding of `convexCombFamily`. -/
theorem convexCombFamily_def {X Y : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} (g : Fin ℓ → C(X, Y)) (α : SimplexParam ℓ) :
    convexCombFamily g α = ∑ j : Fin ℓ, α.1 j • g j :=
  rfl

/-- Evaluating `convexCombFamily g` at the vertex `SimplexParam.single j` recovers `g j`. -/
@[simp, grind =]
theorem convexCombFamily_single {X Y : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} (g : Fin ℓ → C(X, Y)) (j : Fin ℓ) :
    convexCombFamily g (SimplexParam.single j) = g j := by
  rw [convexCombFamily_def, Finset.sum_eq_single j]
  · rw [SimplexParam.single_apply, Pi.single_eq_same, one_smul]
  · intro i _ hij
    rw [SimplexParam.single_apply, Pi.single_eq_of_ne hij, zero_smul]
  · simp

/-- Continuity of the convex-combination map `convexCombFamily g : SimplexParam ℓ → C(X, Y)`. -/
theorem continuous_convexCombFamily {X Y : Type*}
    [TopologicalSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} (g : Fin ℓ → C(X, Y)) :
    Continuous (convexCombFamily g) :=
  continuous_finsetSum _ fun j _ ↦ (continuous_apply_simplexParam j).smul continuous_const

/-- For `1 ≤ ℓ` (`[NeZero ℓ]`), the maximum uniform error `⨆ j : Fin ℓ, ‖g j - f‖` over a finite
family `g : Fin ℓ → C(X, Y)` coincides with `maxUniformError (convexCombFamily g) f` over the
simplex `SimplexParam ℓ`. -/
theorem iSup_norm_sub_eq_maxUniformError_convexCombFamily {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} [NeZero ℓ] (g : Fin ℓ → C(X, Y)) (f : C(X, Y)) :
    (⨆ j : Fin ℓ, ‖g j - f‖) = maxUniformError (convexCombFamily g) f := by
  have hcont : Continuous (convexCombFamily g) := continuous_convexCombFamily g
  have hbdd_fin : BddAbove (Set.range fun j : Fin ℓ ↦ ‖g j - f‖) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun j ↦ ?_
    simpa [convexCombFamily_single] using
      norm_sub_le_maxUniformError hcont f (SimplexParam.single j)
  · rw [maxUniformError_le_iff hcont]
    intro α
    have hα : IsSimplexWeight α.1 := α.2
    have hcomb : convexCombFamily g α - f = ∑ j : Fin ℓ, α.1 j • (g j - f) := by
      calc
        convexCombFamily g α - f
          = (∑ j : Fin ℓ, α.1 j • g j) - (1 : ℝ) • f := by rw [one_smul]; rfl
        _ = (∑ j : Fin ℓ, α.1 j • g j) - (∑ j : Fin ℓ, α.1 j) • f := by rw [hα.sum_eq_one]
        _ = (∑ j : Fin ℓ, α.1 j • g j) - ∑ j : Fin ℓ, α.1 j • f := by rw [Finset.sum_smul]
        _ = ∑ j : Fin ℓ, α.1 j • (g j - f) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ (smul_sub (α.1 j) (g j) f).symm
    calc
      ‖convexCombFamily g α - f‖ = ‖∑ j : Fin ℓ, α.1 j • (g j - f)‖ := by rw [hcomb]
      _ ≤ ∑ j : Fin ℓ, ‖α.1 j • (g j - f)‖ := norm_sum_le _ _
      _ = ∑ j : Fin ℓ, α.1 j * ‖g j - f‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hα.nonneg j)]
      _ ≤ ⨆ j : Fin ℓ, ‖g j - f‖ := hα.sum_mul_le fun j ↦ le_ciSup hbdd_fin j

/-- Equality of `maxUniformError (convexCombFamily g)` and `maxUniformError g` for `1 ≤ ℓ`. -/
theorem maxUniformError_convexCombFamily_eq {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} [NeZero ℓ] (g : Fin ℓ → C(X, Y)) (f : C(X, Y)) :
    maxUniformError (convexCombFamily g) f = maxUniformError g f :=
  (iSup_norm_sub_eq_maxUniformError_convexCombFamily g f).symm

/-- An element `fStar ∈ H` is a uniform BSA to a finite family `g : Fin ℓ → C(X, Y)` (`[NeZero ℓ]`)
if and only if it is a uniform BSA to the continuous simplex family `convexCombFamily g`. -/
theorem isUniformBSA_convexCombFamily_iff {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} [NeZero ℓ] (H : Submodule ℝ C(X, Y)) (g : Fin ℓ → C(X, Y)) (fStar : C(X, Y)) :
    IsUniformBSA H (convexCombFamily g) fStar ↔ IsUniformBSA H g fStar := by
  simp_rw [isUniformBSA_iff, maxUniformError_convexCombFamily_eq]

/-- Characterization of uniform BSA for a finite family `g : Fin ℓ → C(X, Y)` (`[NeZero ℓ]`) via
the simplex parameter family `convexCombFamily g : SimplexParam ℓ → C(X, Y)`. -/
theorem isUniformBSA_fin_iff_exists_simplexParam {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} [NeZero ℓ] (g : Fin ℓ → C(X, Y))
    {H : Submodule ℝ C(X, Y)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : C(X, Y)} (hfStar : fStar ∈ H) :
    IsUniformBSA H g fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (α : Fin k → SimplexParam ℓ) (x : Fin k → X) (lam : Fin k → ℝ),
          IsPosSimplexWeight lam ∧
          (∀ f ∈ H,
            (∑ i : Fin k, lam i * ‖convexCombFamily g (α i) (x i) - fStar (x i)‖) ≤
              ∑ i : Fin k, lam i * ‖convexCombFamily g (α i) (x i) - f (x i)‖) ∧
          (∀ i : Fin k,
            ‖convexCombFamily g (α i) (x i) - fStar (x i)‖ = ‖convexCombFamily g (α i) - fStar‖ ∧
              ‖convexCombFamily g (α i) - fStar‖ = maxUniformError g fStar) := by
  rw [← isUniformBSA_convexCombFamily_iff,
    isUniformBSA_iff_exists_posSimplexWeight (continuous_convexCombFamily g) hn hfStar]
  simp_rw [maxUniformError_convexCombFamily_eq]

/-- Vertex characterization of uniform BSA for a finite family `g : Fin ℓ → C(X, Y)` (`[NeZero ℓ]`):
`fStar ∈ H` is a uniform BSA to `g` if and only if there exist `1 ≤ k ≤ n + 1` indices
`idx : Fin k → Fin ℓ`, evaluation points `x : Fin k → X`, and positive simplex weights
`lam : Fin k → ℝ` satisfying weighted pointwise optimality and full uniform-error attainment. -/
theorem isUniformBSA_fin_iff_exists_posSimplexWeight {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ : ℕ} [NeZero ℓ] (g : Fin ℓ → C(X, Y))
    {H : Submodule ℝ C(X, Y)} [FiniteDimensional ℝ H]
    {n : ℕ} (hn : Module.finrank ℝ H = n)
    {fStar : C(X, Y)} (hfStar : fStar ∈ H) :
    IsUniformBSA H g fStar ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧
        ∃ (idx : Fin k → Fin ℓ) (x : Fin k → X) (lam : Fin k → ℝ),
          IsPosSimplexWeight lam ∧
          (∀ f ∈ H,
            (∑ i : Fin k, lam i * ‖g (idx i) (x i) - fStar (x i)‖) ≤
              ∑ i : Fin k, lam i * ‖g (idx i) (x i) - f (x i)‖) ∧
          (∀ i : Fin k,
            ‖g (idx i) (x i) - fStar (x i)‖ = ‖g (idx i) - fStar‖ ∧
              ‖g (idx i) - fStar‖ = maxUniformError g fStar) := by
  let _ : TopologicalSpace (Fin ℓ) := ⊥
  have _ : DiscreteTopology (Fin ℓ) := ⟨rfl⟩
  have _ : CompactSpace (Fin ℓ) := Finite.compactSpace
  have _ : Nonempty (Fin ℓ) := ⟨⟨0, NeZero.pos ℓ⟩⟩
  exact isUniformBSA_iff_exists_posSimplexWeight continuous_of_discreteTopology hn hfStar

/-! ### Pointwise lower/upper envelope reduction for bounded real-valued families -/

/-- Pointwise-attained lower and upper bounds `fLower` and `fUpper` of `f : A → X → ℝ` coincide
with `x ↦ ⨅ a : A, f a x` and `x ↦ ⨆ a : A, f a x`. -/
theorem iInf_and_iSup_eq_envelopes {X A : Type*}
    {f : A → X → ℝ} {fLower fUpper : X → ℝ}
    (hLower_le : ∀ a x, fLower x ≤ f a x)
    (hUpper_ge : ∀ a x, f a x ≤ fUpper x)
    (hLower_att : ∀ x, ∃ a, f a x = fLower x)
    (hUpper_att : ∀ x, ∃ a, f a x = fUpper x)
    (x : X) :
    (⨅ a : A, f a x) = fLower x ∧ (⨆ a : A, f a x) = fUpper x := by
  have hleast : IsLeast (Set.range fun a : A ↦ f a x) (fLower x) := by
    refine ⟨hLower_att x, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact hLower_le a x
  have hgreat : IsGreatest (Set.range fun a : A ↦ f a x) (fUpper x) := by
    refine ⟨hUpper_att x, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact hUpper_ge a x
  exact ⟨hleast.csInf_eq, hgreat.csSup_eq⟩

/-- If a real-valued family `f : A → X → ℝ` on a nonempty compact space `X` has continuous pointwise
lower and upper envelopes `fLower fUpper : C(X, ℝ)` attained at every `x : X`, then for any
`h : C(X, ℝ)` the joint error `|f a x - h x|` over `A × X` attains its greatest value
`max ‖fUpper - h‖ ‖fLower - h‖`. -/
theorem isGreatest_abs_sub_envelopes {X A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : A → X → ℝ} {fLower fUpper : C(X, ℝ)}
    (hLower_le : ∀ a x, fLower x ≤ f a x)
    (hUpper_ge : ∀ a x, f a x ≤ fUpper x)
    (hLower_att : ∀ x, ∃ a, f a x = fLower x)
    (hUpper_att : ∀ x, ∃ a, f a x = fUpper x)
    (h : C(X, ℝ)) :
    IsGreatest (Set.range fun p : A × X ↦ |f p.1 p.2 - h p.2|)
      (max ‖fUpper - h‖ ‖fLower - h‖) := by
  refine ⟨?_, ?_⟩
  · rcases le_total ‖fLower - h‖ ‖fUpper - h‖ with hle | hle
    · obtain ⟨x₁, hx₁⟩ := exists_norm_apply_eq_norm (fUpper - h)
      obtain ⟨a₁, ha₁⟩ := hUpper_att x₁
      refine ⟨(a₁, x₁), ?_⟩
      calc
        |f a₁ x₁ - h x₁| = ‖(fUpper - h) x₁‖ := by simp [ha₁, Real.norm_eq_abs]
        _ = ‖fUpper - h‖ := hx₁
        _ = max ‖fUpper - h‖ ‖fLower - h‖ := (max_eq_left hle).symm
    · obtain ⟨x₂, hx₂⟩ := exists_norm_apply_eq_norm (fLower - h)
      obtain ⟨a₂, ha₂⟩ := hLower_att x₂
      refine ⟨(a₂, x₂), ?_⟩
      calc
        |f a₂ x₂ - h x₂| = ‖(fLower - h) x₂‖ := by simp [ha₂, Real.norm_eq_abs]
        _ = ‖fLower - h‖ := hx₂
        _ = max ‖fUpper - h‖ ‖fLower - h‖ := (max_eq_right hle).symm
  · rintro _ ⟨⟨a, x⟩, rfl⟩
    have hL : fLower x - h x ≤ f a x - h x := sub_le_sub_right (hLower_le a x) (h x)
    have hU : f a x - h x ≤ fUpper x - h x := sub_le_sub_right (hUpper_ge a x) (h x)
    have hU_bound : fUpper x - h x ≤ ‖fUpper - h‖ := (fUpper - h).apply_le_norm x
    have hL_bound : -‖fLower - h‖ ≤ fLower x - h x := (fLower - h).neg_norm_le_apply x
    rw [abs_le]
    exact ⟨(le_max_right ‖fUpper - h‖ ‖fLower - h‖ |> neg_le_neg).trans (hL_bound.trans hL),
      (hU.trans hU_bound).trans (le_max_left ‖fUpper - h‖ ‖fLower - h‖)⟩

/-- Under continuous pointwise-attained lower and upper envelopes `fLower, fUpper : C(X, ℝ)`, the
double supremum `⨆ p : A × X, |f p.1 p.2 - h p.2|` equals `max ‖fUpper - h‖ ‖fLower - h‖`. -/
theorem iSup_abs_sub_eq_max_norm_envelopes {X A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : A → X → ℝ} {fLower fUpper : C(X, ℝ)}
    (hLower_le : ∀ a x, fLower x ≤ f a x)
    (hUpper_ge : ∀ a x, f a x ≤ fUpper x)
    (hLower_att : ∀ x, ∃ a, f a x = fLower x)
    (hUpper_att : ∀ x, ∃ a, f a x = fUpper x)
    (h : C(X, ℝ)) :
    (⨆ p : A × X, |f p.1 p.2 - h p.2|) = max ‖fUpper - h‖ ‖fLower - h‖ :=
  (isGreatest_abs_sub_envelopes hLower_le hUpper_ge hLower_att hUpper_att h).csSup_eq

/-- Iterated-supremum formulation `⨆ (a : A) (x : X), |f a x - h x| = max ‖fUpper - h‖ ‖fLower - h‖`
under continuous pointwise-attained lower and upper envelopes `fLower, fUpper : C(X, ℝ)`. -/
theorem iSup_iSup_abs_sub_eq_max_norm_envelopes {X A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : A → X → ℝ} {fLower fUpper : C(X, ℝ)}
    (hLower_le : ∀ a x, fLower x ≤ f a x)
    (hUpper_ge : ∀ a x, f a x ≤ fUpper x)
    (hLower_att : ∀ x, ∃ a, f a x = fLower x)
    (hUpper_att : ∀ x, ∃ a, f a x = fUpper x)
    (h : C(X, ℝ)) :
    (⨆ (a : A) (x : X), |f a x - h x|) = max ‖fUpper - h‖ ‖fLower - h‖ := by
  let M : ℝ := max ‖fUpper - h‖ ‖fLower - h‖
  have hgreat := isGreatest_abs_sub_envelopes hLower_le hUpper_ge hLower_att hUpper_att h
  obtain ⟨⟨a₀, x₀⟩, hpt⟩ := hgreat.1
  have _ : Nonempty A := ⟨a₀⟩
  have hbound : ∀ a x, |f a x - h x| ≤ M := fun a x ↦ hgreat.2 ⟨(a, x), rfl⟩
  have hbdd_x : ∀ a : A, BddAbove (Set.range fun x : X ↦ |f a x - h x|) := by
    intro a
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hbound a x
  have hbdd_a : BddAbove (Set.range fun a : A ↦ ⨆ x : X, |f a x - h x|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact ciSup_le fun x ↦ hbound a x
  refine le_antisymm (ciSup_le fun a ↦ ciSup_le fun x ↦ hbound a x) ?_
  calc
    M = |f a₀ x₀ - h x₀| := hpt.symm
    _ ≤ ⨆ x : X, |f a₀ x - h x| := le_ciSup (hbdd_x a₀) x₀
    _ ≤ ⨆ (a : A) (x : X), |f a x - h x| := le_ciSup hbdd_a a₀

/-- Equivalence between best simultaneous approximation for a real-valued family `f : A → X → ℝ`
with continuous pointwise-attained envelopes `fLower, fUpper ∈ C(X, ℝ)` and `IsUniformBSA` for the
two-element continuous family `![fLower, fUpper] : Fin 2 → C(X, ℝ)`. -/
theorem isUniformBSA_two_envelopes_iff {X A : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : A → X → ℝ} {fLower fUpper : C(X, ℝ)}
    (hLower_le : ∀ a x, fLower x ≤ f a x)
    (hUpper_ge : ∀ a x, f a x ≤ fUpper x)
    (hLower_att : ∀ x, ∃ a, f a x = fLower x)
    (hUpper_att : ∀ x, ∃ a, f a x = fUpper x)
    (H : Submodule ℝ C(X, ℝ)) (fStar : C(X, ℝ)) :
    (fStar ∈ H ∧
      ∀ h ∈ H, (⨆ p : A × X, |f p.1 p.2 - fStar p.2|) ≤ ⨆ p : A × X, |f p.1 p.2 - h p.2|) ↔
      IsUniformBSA H ![fLower, fUpper] fStar := by
  have htwo : ∀ h : C(X, ℝ),
      maxUniformError ![fLower, fUpper] h = max ‖fUpper - h‖ ‖fLower - h‖ := by
    intro h
    have hbdd :
        BddAbove (Set.range fun j : Fin 2 ↦ ‖(![fLower, fUpper] : Fin 2 → C(X, ℝ)) j - h‖) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun j ↦ ?_
      fin_cases j
      · exact le_max_right ‖fUpper - h‖ ‖fLower - h‖
      · exact le_max_left ‖fUpper - h‖ ‖fLower - h‖
    · exact max_le (le_ciSup_of_le hbdd 1 le_rfl) (le_ciSup_of_le hbdd 0 le_rfl)
  simp_rw [isUniformBSA_iff, htwo,
    iSup_abs_sub_eq_max_norm_envelopes hLower_le hUpper_ge hLower_att hUpper_att]

/-! ### Non-vacuous intended-domain benchmark on `C([0, 1], ℝ)` -/

/-- Continuous family `a ↦ (x ↦ x + a)` indexed by `Set.Icc (-1 : ℝ) 1` in
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
@[expose]
def uniformBenchmarkFamily (a : Set.Icc (-1 : ℝ) 1) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ContinuousMap.restrict (Set.Icc (0 : ℝ) 1) (ContinuousMap.id ℝ) +
    ContinuousMap.const (Set.Icc (0 : ℝ) 1) (a : ℝ)

/-- Pointwise evaluation of `uniformBenchmarkFamily`. -/
@[simp, grind =]
theorem uniformBenchmarkFamily_apply (a : Set.Icc (-1 : ℝ) 1) (x : Set.Icc (0 : ℝ) 1) :
    uniformBenchmarkFamily a x = (x : ℝ) + (a : ℝ) :=
  rfl

/-- Continuity of `uniformBenchmarkFamily : Set.Icc (-1 : ℝ) 1 → C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem continuous_uniformBenchmarkFamily :
    Continuous uniformBenchmarkFamily := by
  refine continuous_const.add ?_
  refine (LipschitzWith.mk_one fun a b ↦ ?_).continuous
  exact (ContinuousMap.dist_le dist_nonneg).mpr fun _ ↦ le_rfl

/-- Concrete intended-domain non-vacuity benchmark: on `X = [0, 1]` and `A = [-1, 1]`, the
`1`-dimensional constant-function subspace `H = ℝ ∙ 1 ⊆ C([0, 1], ℝ)` has unique simultaneous
uniform optimum `fStar = 1 / 2` for `uniformBenchmarkFamily` with strictly positive optimal error
`maxUniformError uniformBenchmarkFamily fStar = 3 / 2`, jointly satisfying all hypotheses of
`isUniformBSA_iff_exists_posSimplexWeight` (`n = 1`). -/
theorem uniformBSABenchmark_nonvacuous :
    let X := Set.Icc (0 : ℝ) 1
    let A := Set.Icc (-1 : ℝ) 1
    let H : Submodule ℝ C(X, ℝ) := ℝ ∙ (1 : C(X, ℝ))
    let fStar : C(X, ℝ) := ContinuousMap.const X (1 / 2 : ℝ)
    Continuous uniformBenchmarkFamily ∧
      Module.finrank ℝ H = 1 ∧
      fStar ∈ H ∧
      IsUniformBSA H uniformBenchmarkFamily fStar ∧
      maxUniformError uniformBenchmarkFamily fStar = 3 / 2 ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
        ∃ (a : Fin k → A) (x : Fin k → X) (lam : Fin k → ℝ),
          IsPosSimplexWeight lam ∧
          (∀ f ∈ H,
            (∑ i : Fin k, lam i * ‖uniformBenchmarkFamily (a i) (x i) - fStar (x i)‖) ≤
              ∑ i : Fin k, lam i * ‖uniformBenchmarkFamily (a i) (x i) - f (x i)‖) ∧
          (∀ i : Fin k,
            ‖uniformBenchmarkFamily (a i) (x i) - fStar (x i)‖ =
              ‖uniformBenchmarkFamily (a i) - fStar‖ ∧
            ‖uniformBenchmarkFamily (a i) - fStar‖ = 3 / 2) := by
  let X := Set.Icc (0 : ℝ) 1
  let A := Set.Icc (-1 : ℝ) 1
  let H : Submodule ℝ C(X, ℝ) := ℝ ∙ (1 : C(X, ℝ))
  let fStar : C(X, ℝ) := ContinuousMap.const X (1 / 2 : ℝ)
  let x₀ : X := ⟨0, by dsimp [X]; norm_num⟩
  let x₁ : X := ⟨1, by dsimp [X]; norm_num⟩
  let a_neg : A := ⟨-1, by dsimp [A]; norm_num⟩
  let a_pos : A := ⟨1, by dsimp [A]; norm_num⟩
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty A := ⟨a_neg⟩
  have hcont : Continuous uniformBenchmarkFamily := continuous_uniformBenchmarkFamily
  have hone_ne : (1 : C(X, ℝ)) ≠ 0 := by
    intro h0
    have hval := DFunLike.congr_fun h0 x₀
    norm_num at hval
  have hdim : Module.finrank ℝ H = 1 := finrank_span_singleton hone_ne
  have hfStar_eq : fStar = (1 / 2 : ℝ) • (1 : C(X, ℝ)) := by
    ext x
    simp [fStar]
  have hfStarH : fStar ∈ H := by
    rw [hfStar_eq]
    exact H.smul_mem (1 / 2 : ℝ) (Submodule.mem_span_singleton_self (1 : C(X, ℝ)))
  have herr_fStar : maxUniformError uniformBenchmarkFamily fStar = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxUniformError_le_iff hcont]
      intro a
      refine ((uniformBenchmarkFamily a - fStar).norm_le_of_nonempty).mpr fun x ↦ ?_
      have hx0 : (0 : ℝ) ≤ x.1 := x.2.1
      have hx1 : x.1 ≤ 1 := x.2.2
      have ha0 : (-1 : ℝ) ≤ a.1 := a.2.1
      have ha1 : a.1 ≤ 1 := a.2.2
      change |x.1 + a.1 - 1 / 2| ≤ 3 / 2
      rw [abs_le]
      constructor <;> linarith
    · have hpt := norm_apply_sub_le_maxUniformError hcont fStar a_pos x₁
      have hval : ‖uniformBenchmarkFamily a_pos x₁ - fStar x₁‖ = 3 / 2 := by
        simp only [uniformBenchmarkFamily_apply, fStar, ContinuousMap.const_apply,
          Real.norm_eq_abs, x₁, a_pos]
        norm_num
      linarith
  have hBSA : IsUniformBSA H uniformBenchmarkFamily fStar := by
    refine ⟨hfStarH, fun f hf ↦ ?_⟩
    rw [herr_fStar]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    have hlow := norm_apply_sub_le_maxUniformError hcont (c • (1 : C(X, ℝ))) a_neg x₀
    have hhigh := norm_apply_sub_le_maxUniformError hcont (c • (1 : C(X, ℝ))) a_pos x₁
    have hlow_val : |-1 - c| ≤ maxUniformError uniformBenchmarkFamily (c • (1 : C(X, ℝ))) := by
      simpa [a_neg, x₀, Real.norm_eq_abs] using hlow
    have hhigh_val : |2 - c| ≤ maxUniformError uniformBenchmarkFamily (c • (1 : C(X, ℝ))) := by
      have heq : ‖uniformBenchmarkFamily a_pos x₁ - (c • (1 : C(X, ℝ))) x₁‖ = |2 - c| := by
        simp only [uniformBenchmarkFamily_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one, Real.norm_eq_abs, a_pos, x₁]
        norm_num
      linarith
    have h1 : -1 - c ≥ -|-1 - c| := neg_abs_le (-1 - c)
    have h2 : 2 - c ≤ |2 - c| := le_abs_self (2 - c)
    have h3 : -( -1 - c) ≤ |-1 - c| := neg_le_abs (-1 - c)
    linarith
  obtain ⟨k, hk1, hk2, a, x, lam, hlam, hmin, hatt⟩ :=
    (isUniformBSA_iff_exists_posSimplexWeight hcont hdim hfStarH).mp hBSA
  refine ⟨hcont, hdim, hfStarH, hBSA, herr_fStar, k, hk1, hk2, a, x, lam, hlam, hmin, fun i ↦ ?_⟩
  exact ⟨(hatt i).1, (hatt i).2.trans herr_fStar⟩

end Papers.arxiv_2404_12662
