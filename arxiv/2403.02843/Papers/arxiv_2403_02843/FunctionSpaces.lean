module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Blas M. Caraballo,
   Udayan B. Darji, Vinícius V. Fávaro, Alfred Peris, "Generalized hyperbolicity, stability and
   expansivity for operators on locally convex spaces", arXiv:2403.02843 (arXiv:2403.02843v2),
   https://arxiv.org/abs/2403.02843, DOI: https://doi.org/10.1016/j.jfa.2024.110696. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Topology.CompactOpen.CompactSeminorm
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2403_02843.GeneralizedHyperbolicShadowing

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Multiplication Operators, Hyperbolicity, and Shadowing on Function Spaces

This module formalizes the function-space examples and counterexamples for generalized
hyperbolicity, hyperbolicity, finite shadowing, positive shadowing, and two-sided shadowing on
spaces of entire functions `H(ℂ)`, continuous functions `C(Ω, 𝕜)`, and holomorphic functions
`H(Ω)` under standard Lean axioms, following Nilson C. Bernardes, Blas M. Caraballo,
Udayan B. Darji, Vinícius V. Fávaro, and Alfred Peris (`arXiv:2403.02843v2`).

## Main declarations

- **Fréchet function spaces (`H(ℂ)`, `C(Ω, 𝕜)`, `H(Ω)`)**: `isFrechetSpace_continuousMap`,
  `isFrechetSpace_continuousMap_complex`, `isFrechetSpace_continuousMap_open`, `EntireMap`,
  `isClosed_entireMap`, `isFrechetSpace_entireMap`, `entireDiskSeminorm`,
  `withSeminorms_entireDiskSeminorm`, `HolomorphicMap`, `mem_holomorphicMap_iff_exists`,
  `isClosed_holomorphicMap`, `isFrechetSpace_holomorphicMap`, `entireMapEquivHolomorphicUniv`.
- **Multiplication operators on `H(ℂ)` and scalar shadowing separation**: `entireMulCLE`,
  `entireMulCLE_tfae`, `entireConstMulCLE`, `hasFiniteShadowingTVS_entireConstMulCLE_of_one_lt`,
  `not_hasPositiveShadowingTVS_entireConstMulCLE_of_one_lt`,
  `not_hasShadowingTVS_entireConstMulCLE_of_one_lt`,
  `hasPositiveShadowingTVS_entireConstMulCLE_of_lt_one`,
  `not_hasShadowingTVS_entireConstMulCLE_of_lt_one`, `not_hasShadowingTVS_entireConstMulCLE`,
  `not_isCompleteSeminorm_entireDiskSeminorm`.
- **Multiplication operators on `C(Ω, 𝕜)` and complete compact seminorms**:
  `isCompleteSeminorm_compactSeminorm`, `contMulCLE`, `contMulCLE_tfae`.
- **Multiplication operators on `H(Ω)` and non-trivial splitting witness**: `holoMulCLE`,
  `holoMulCLE_tfae`, `splitHalfPlanes`, `splitSymbol`,
  `holoMulCLE_splitSymbol_hyperbolic_nontrivial`.

## Source correspondence

Corresponds to `Manuscript.tex` (Section 2, lines 735–855):
- Example 8 (`\label{ExampleH}`, lines 735–769): `EntireMap`, `isFrechetSpace_entireMap`,
  `entireDiskSeminorm`, `withSeminorms_entireDiskSeminorm`, `entireMulCLE`, `entireMulCLE_tfae`.
- Remark 9 (`\label{NotShad}`, lines 771–785): `entireConstMulCLE` shadowing theorems and
  `not_isCompleteSeminorm_entireDiskSeminorm`.
- Example 10 (`\label{ExampleC}`, lines 790–832): `isFrechetSpace_continuousMap`,
  `isCompleteSeminorm_compactSeminorm`, `contMulCLE`, `contMulCLE_tfae`.
- Example 11 (lines 836–854): `HolomorphicMap`, `isFrechetSpace_holomorphicMap`, `holoMulCLE`,
  `holoMulCLE_tfae`, `splitHalfPlanes`, `splitSymbol`,
  `holoMulCLE_splitSymbol_hyperbolic_nontrivial`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Set TopologicalSpace Topology PaperLib
open scoped Uniformity

namespace Papers.arxiv_2403_02843

section SharedHelpers

private lemma clm_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X →L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl
private lemma cle_mul_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T₁ T₂ : X ≃L[𝕜] X) (x : X) : (T₁ * T₂) x = T₁ (T₂ x) := rfl
private lemma one_apply_eq_self {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X →L[𝕜] X) x = x := rfl
private lemma cle_one_apply {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (x : X) : (1 : X ≃L[𝕜] X) x = x := rfl

private lemma seminorm_sum_le {𝕜 X κ : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (q : Seminorm 𝕜 X) (s : Finset κ) (f : κ → X) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (map_add_le_add q _ _) (add_le_add_right ih _)

private lemma isUniformAddGroup_continuousMap {Ω 𝕜 : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup 𝕜] : IsUniformAddGroup C(Ω, 𝕜) :=
  let φ : C(Ω, 𝕜) →+ UniformOnFun Ω 𝕜 {K | IsCompact K} :=
    { toFun := ContinuousMap.toUniformOnFunIsCompact, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have huc : UniformContinuous fun p : C(Ω, 𝕜) × C(Ω, 𝕜) ↦ p.1 - p.2 :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous_iff.mpr <| by
      change UniformContinuous fun p : C(Ω, 𝕜) × C(Ω, 𝕜) ↦ φ p.1 - φ p.2
      exact uniformContinuous_sub.comp
        ((ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.comp
          uniformContinuous_fst).prodMk
          (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous.comp
            uniformContinuous_snd))
  ⟨huc⟩

private lemma withSeminorms_inducing {𝕜 X E ι : Type*} [NormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : SeminormFamily 𝕜 E ι}
    (hp : WithSeminorms p) (ι_map : X →L[𝕜] E) (h_ind : Topology.IsInducing ι_map) :
    WithSeminorms (fun i ↦ (p i).comp ι_map.toLinearMap) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, h_ind.nhds_eq_comap, map_zero,
    (SeminormFamily.withSeminorms_iff_nhds_eq_iInf p).mp hp, Filter.comap_iInf]
  exact iInf_congr fun i ↦ Filter.comap_comap

private lemma isDirected_compactSeminorm {Ω 𝕜 : Type*} [TopologicalSpace Ω] [NormedField 𝕜] :
    Dynamics.IsDirectedSeminormFamily
      (ContinuousMap.compactSeminorm 𝕜 𝕜 : SeminormFamily 𝕜 C(Ω, 𝕜) (Compacts Ω)) :=
  fun K₁ K₂ ↦ ⟨K₁ ⊔ K₂, ContinuousMap.compactSeminorm_mono le_sup_left,
    ContinuousMap.compactSeminorm_mono le_sup_right⟩

private lemma isTopDirectSum2_top_bot {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] :
    IsTopDirectSum2 (⊤ : Submodule 𝕜 X) (⊥ : Submodule 𝕜 X) :=
  IsTopDirectSum2.of_projections
    { toLinearMap := { toFun := fun x ↦ ⟨x, trivial⟩, map_add' := fun _ _ ↦ rfl,
                       map_smul' := fun _ _ ↦ rfl }
      cont := continuous_id.subtype_mk _ }
    0 (fun x ↦ add_zero x) (fun _ ↦ rfl) (fun z ↦ Subsingleton.elim _ z)
    (fun _ ↦ rfl) (fun z ↦ Subtype.ext z.2)

private lemma isTopDirectSum2_bot_top {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] :
    IsTopDirectSum2 (⊥ : Submodule 𝕜 X) (⊤ : Submodule 𝕜 X) :=
  isTopDirectSum2_top_bot.symm

/-- Two-sided shadowing of an automorphism `T : X ≃L[𝕜] X` passes to its inverse `T.symm`. -/
private lemma hasShadowingTVS_symm {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] {T : X ≃L[𝕜] X} (h : HasShadowingTVS T) :
    HasShadowingTVS T.symm := by
  intro V hV
  obtain ⟨U, hU, hshad⟩ := h V hV
  have hcont : Continuous (fun w : X ↦ -T w) := T.continuous.neg
  have hU' : (fun w : X ↦ -T w) ⁻¹' U ∈ 𝓝 (0 : X) :=
    hcont.continuousAt (by simpa only [map_zero, neg_zero] using hU)
  refine ⟨(fun w : X ↦ -T w) ⁻¹' U, hU', fun y hy ↦ ?_⟩
  let x : ℤ → X := fun m ↦ y (-m)
  have hx : ∀ m : ℤ, T (x m) - x (m + 1) ∈ U := fun m ↦ by
    have hm := hy (-m - 1)
    change -T (T.symm (y (-m - 1)) - y (-m - 1 + 1)) ∈ U at hm
    have hj : -m - 1 + 1 = -m := by omega
    have hneg : -(m + 1) = -m - 1 := by omega
    rw [hj, map_sub, T.apply_symm_apply, neg_sub] at hm
    dsimp [x]; rwa [hneg]
  obtain ⟨a, ha⟩ := hshad x hx
  refine ⟨a, fun j ↦ ?_⟩
  have hj := ha (-j)
  dsimp [x] at hj; rw [neg_neg] at hj
  have hzpow : T ^ (-j) = T.symm ^ j := by
    change T ^ (-j) = T⁻¹ ^ j; rw [zpow_neg, inv_zpow]
  rwa [hzpow] at hj

/-- Pointwise obstruction to finite shadowing: if `ev : X →L[𝕜] 𝕜` intertwines `T` with scalar
multiplication by `lam` of norm `1` and `ev u₁ = 1`, then `¬ HasFiniteShadowingTVS T`. -/
private lemma norm_ne_one_of_hasFiniteShadowingTVS {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X] {T : X →L[𝕜] X}
    (hfsp : HasFiniteShadowingTVS T) (ev : X →L[𝕜] 𝕜) {lam : 𝕜}
    (hevT : ∀ f : X, ev (T f) = lam * ev f) {u₁ : X} (hevu₁ : ev u₁ = 1) :
    ‖lam‖ ≠ 1 := by
  intro hlam
  have hV : ev ⁻¹' Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (0 : X) :=
    ev.continuous.continuousAt (by simpa only [map_zero] using Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨U, hU, hshad⟩ := hfsp (ev ⁻¹' Metric.ball 0 1) hV
  obtain ⟨q, _, hqU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 X).mem_iff.mp hU
  have hqu1_pos : 0 < q u₁ + 1 := add_pos_of_nonneg_of_pos (apply_nonneg q u₁) zero_lt_one
  let δ : ℝ := (q u₁ + 1)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hqu1_pos
  let x : ℕ → X := fun j ↦ Nat.rec 0 (fun i xi ↦ T xi + (lam ^ i * algebraMap ℝ 𝕜 δ) • u₁) j
  have hx0 : x 0 = 0 := rfl
  have hx_succ : ∀ j : ℕ, x (j + 1) = T (x j) + (lam ^ j * algebraMap ℝ 𝕜 δ) • u₁ := fun _ ↦ rfl
  have hchain_step : ∀ j : ℕ, T (x j) - x (j + 1) ∈ U := fun j ↦ hqU <| by
    rw [Seminorm.mem_ball_zero, show T (x j) - x (j + 1) = -((lam ^ j * algebraMap ℝ 𝕜 δ) • u₁) by
      rw [hx_succ]; abel, map_neg_eq_map, map_smul_eq_mul, norm_mul, norm_pow, hlam, one_pow,
      one_mul, RCLike.norm_ofReal, abs_of_pos hδ_pos]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos).trans_eq (inv_mul_cancel₀ hqu1_pos.ne')
  have hev_x : ∀ k : ℕ, lam * ev (x k) = (k : 𝕜) * lam ^ k * algebraMap ℝ 𝕜 δ := fun k ↦ by
    induction k with
    | zero => simp [hx0]
    | succ k ih =>
      rw [hx_succ, map_add, hevT, map_smul, hevu₁, smul_eq_mul, mul_one, mul_add, ih]
      push_cast; rw [pow_succ]; ring
  have hev_pow : ∀ (j : ℕ) (a : X), ev ((T ^ j) a) = lam ^ j * ev a := fun j a ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', clm_mul_apply, hevT, ih, pow_succ']; ring
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (2 / δ)
  have hk_ge : 1 ≤ k := by
    by_contra hk0; obtain rfl : k = 0 := by omega
    simp only [Nat.cast_zero] at hk_gt; linarith [div_pos zero_lt_two hδ_pos]
  obtain ⟨a, ha⟩ := hshad k x ⟨hk_ge, fun j _ ↦ hchain_step j⟩
  have ha0 := ha 0 (Nat.zero_le k)
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hx0, pow_zero, one_apply_eq_self,
    zero_sub, map_neg, norm_neg] at ha0
  have hak := ha k le_rfl
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_sub, hev_pow] at hak
  have hnorm_xk : ‖ev (x k)‖ = (k : ℝ) * δ := by
    have h1 := congrArg norm (hev_x k)
    rwa [norm_mul, hlam, one_mul, norm_mul, norm_mul, RCLike.norm_natCast, norm_pow, hlam, one_pow,
      mul_one, RCLike.norm_ofReal, abs_of_pos hδ_pos] at h1
  have htri : ‖ev (x k)‖ < 2 := calc
    ‖ev (x k)‖ = ‖(ev (x k) - lam ^ k * ev a) + lam ^ k * ev a‖ := by rw [sub_add_cancel]
    _ ≤ ‖ev (x k) - lam ^ k * ev a‖ + ‖lam‖ ^ k * ‖ev a‖ := by
          simpa [norm_mul, norm_pow] using norm_add_le (ev (x k) - lam ^ k * ev a) (lam ^ k * ev a)
    _ < 2 := by rw [hlam, one_pow, one_mul]; linarith
  linarith [(div_lt_iff₀ hδ_pos).mp hk_gt]

/-- Any nonzero scalar automorphism `c • id` with `‖c‖ ≠ 1` has a trivial hyperbolic splitting. -/
private lemma hasTrivialHyperbolicSplitting_of_smul {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] {T : X ≃L[𝕜] X} {c : 𝕜}
    (hc0 : c ≠ 0) (hc1 : ‖c‖ ≠ 1) (hT : ∀ x : X, T x = c • x) :
    HasTrivialHyperbolicSplitting (T : X →L[𝕜] X) := by
  have hpow : ∀ {S : X ≃L[𝕜] X} {d : 𝕜}, (∀ x, S x = d • x) → ∀ (n : ℕ) (x : X),
      (S ^ n) x = (d ^ n) • x := fun hd n x ↦ by
    induction n with
    | zero => simp [cle_one_apply]
    | succ n ih => rw [pow_succ', cle_mul_apply, hd, ih, smul_smul, ← pow_succ']
  have hTpow := hpow hT
  have hTsymmpow := hpow (S := T.symm) (d := c⁻¹) fun x ↦
    T.injective (by rw [T.apply_symm_apply, hT, smul_smul, mul_inv_cancel₀ hc0, one_smul])
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  rcases lt_or_gt_of_ne hc1 with hlt | hgt
  · refine ⟨⊤, ⊥, ?_, Or.inr rfl⟩
    rw [isHyperbolicSplitting_cle_iff]
    refine ⟨isTopDirectSum2_top_bot, fun _ _ ↦ trivial, fun z hz ↦ ?_, fun q hq ↦ ?_⟩
    · rw [Submodule.mem_bot] at hz ⊢; rw [hz, map_zero]
    · refine ⟨q, hq, 1, zero_lt_one, ‖c‖, ⟨hc_pos, hlt⟩, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
      · rw [hTpow, map_smul_eq_mul, norm_pow, one_mul]
      · rw [show (z : X) = 0 from z.2, map_zero, map_zero, mul_zero]
  · refine ⟨⊥, ⊤, ?_, Or.inl rfl⟩
    rw [isHyperbolicSplitting_cle_iff]
    have hinv_mem : ‖c‖⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hc_pos, inv_lt_one_of_one_lt₀ hgt⟩
    refine ⟨isTopDirectSum2_bot_top, fun y hy ↦ ?_, fun _ _ ↦ trivial, fun q hq ↦ ?_⟩
    · rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero]
    · refine ⟨q, hq, 1, zero_lt_one, ‖c‖⁻¹, hinv_mem, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
      · rw [show (y : X) = 0 from y.2, map_zero, map_zero, mul_zero]
      · rw [hTsymmpow, map_smul_eq_mul, norm_pow, norm_inv, one_mul]

end SharedHelpers

/-! ### Fréchet Function Spaces `C(Ω, 𝕜)`, `EntireMap`, and `HolomorphicMap Ω` -/

section FrechetFunctionSpaces

/-- Over a locally compact `σ`-compact topological space `Ω` and `[RCLike 𝕜]`, `C(Ω, 𝕜)` endowed
with the compact-open topology is a Fréchet space. -/
theorem isFrechetSpace_continuousMap (Ω 𝕜 : Type*) [TopologicalSpace Ω] [LocallyCompactSpace Ω]
    [SigmaCompactSpace Ω] [RCLike 𝕜] :
    IsFrechetSpace 𝕜 C(Ω, 𝕜) := by
  have : HemicompactSpace Ω := HemicompactSpace.of_weaklyLocallyCompactSpace_sigmaCompactSpace
  have : IsUniformAddGroup C(Ω, 𝕜) := isUniformAddGroup_continuousMap
  exact IsFrechetSpace.of_withSeminorms (ContinuousMap.withSeminorms_exhaustionSeminorm 𝕜 𝕜)

/-- The space `C(ℂ, ℂ)` with the compact-open topology is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace_continuousMap_complex : IsFrechetSpace ℂ C(ℂ, ℂ) :=
  isFrechetSpace_continuousMap ℂ ℂ

/-- For any open set `Ω ⊆ ℂ`, `C(Ω, ℂ)` with the compact-open topology is a Fréchet space. -/
theorem isFrechetSpace_continuousMap_open {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsFrechetSpace ℂ C(Ω, ℂ) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  exact isFrechetSpace_continuousMap Ω ℂ

/-- The `ℂ`-submodule `H(ℂ)` of entire functions inside `C(ℂ, ℂ)`, endowed with the compact-open
subspace topology. -/
def EntireMap : Submodule ℂ C(ℂ, ℂ) where
  carrier := {f : C(ℂ, ℂ) | Differentiable ℂ f}
  zero_mem' := differentiable_const 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

/-- Definitional equality for the carrier of `EntireMap`. -/
lemma entireMap_def : (EntireMap : Set C(ℂ, ℂ)) = {f : C(ℂ, ℂ) | Differentiable ℂ f} := by rfl

/-- Membership characterization for `EntireMap`. -/
@[simp, grind =]
lemma mem_entireMap_iff {f : C(ℂ, ℂ)} : f ∈ EntireMap ↔ Differentiable ℂ f := by rfl

instance : FunLike EntireMap ℂ ℂ where
  coe f := ⇑(f : C(ℂ, ℂ))
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[simp, grind =]
lemma EntireMap.coe_mk (f : C(ℂ, ℂ)) (hf : f ∈ EntireMap) (z : ℂ) :
    (⟨f, hf⟩ : EntireMap) z = f z := by rfl

@[simp] lemma EntireMap.zero_apply (z : ℂ) : (0 : EntireMap) z = 0 := by rfl
@[simp] lemma EntireMap.add_apply (f g : EntireMap) (z : ℂ) : (f + g) z = f z + g z := by rfl
@[simp] lemma EntireMap.sub_apply (f g : EntireMap) (z : ℂ) : (f - g) z = f z - g z := by rfl
@[simp] lemma EntireMap.neg_apply (f : EntireMap) (z : ℂ) : (-f) z = -f z := by rfl
@[simp] lemma EntireMap.smul_apply (c : ℂ) (f : EntireMap) (z : ℂ) : (c • f) z = c * f z := by rfl

@[ext]
lemma EntireMap.ext {f g : EntireMap} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h

/-- Every element of `EntireMap` is complex differentiable on `ℂ`. -/
lemma EntireMap.differentiable (f : EntireMap) : Differentiable ℂ f := f.2

/-- The subspace `EntireMap` of entire functions is closed in `C(ℂ, ℂ)` with the compact-open
topology. -/
theorem isClosed_entireMap : IsClosed (EntireMap : Set C(ℂ, ℂ)) := by
  refine closure_subset_iff_isClosed.mp fun f hf ↦ ?_
  rw [SetLike.mem_coe, mem_entireMap_iff]
  have hne : (𝓝[(EntireMap : Set C(ℂ, ℂ))] f).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hf
  have htend : Tendsto (id : C(ℂ, ℂ) → C(ℂ, ℂ)) (𝓝[(EntireMap : Set C(ℂ, ℂ))] f) (𝓝 f) :=
    nhdsWithin_le_nhds
  have hlu : TendstoLocallyUniformlyOn (fun (g : C(ℂ, ℂ)) (z : ℂ) ↦ g z) (f : ℂ → ℂ)
      (𝓝[(EntireMap : Set C(ℂ, ℂ))] f) Set.univ :=
    tendstoLocallyUniformlyOn_univ.mpr (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp htend)
  have hdiff : ∀ᶠ g in 𝓝[(EntireMap : Set C(ℂ, ℂ))] f,
      DifferentiableOn ℂ (fun z : ℂ ↦ g z) Set.univ :=
    eventually_nhdsWithin_of_forall fun _ hg ↦ (mem_entireMap_iff.mp hg).differentiableOn
  exact differentiableOn_univ.mp (hlu.differentiableOn hdiff isOpen_univ)

/-- The space `EntireMap` (`H(ℂ)`) of entire functions with the compact-open topology is a Fréchet
space over `ℂ`. -/
instance isFrechetSpace_entireMap : IsFrechetSpace ℂ EntireMap := by
  have : IsFrechetSpace ℂ C(ℂ, ℂ) := isFrechetSpace_continuousMap_complex
  exact IsFrechetSpace.submodule_of_isClosed isClosed_entireMap

/-- Closed disk of radius `k : ℕ` centered at `0` in `ℂ`. -/
def closedDiskCompacts (k : ℕ) : Compacts ℂ :=
  ⟨Metric.closedBall 0 k, isCompact_closedBall 0 k⟩

/-- Closed-disk supremum seminorm `‖f‖_k = sup_{|z| ≤ k} |f(z)|` on `EntireMap`. -/
def entireDiskSeminorm (k : ℕ) : Seminorm ℂ EntireMap :=
  (ContinuousMap.compactSeminorm ℂ ℂ (closedDiskCompacts k)).comp EntireMap.subtype

/-- Definitional equality for `entireDiskSeminorm`. -/
lemma entireDiskSeminorm_def (k : ℕ) :
    entireDiskSeminorm k =
      (ContinuousMap.compactSeminorm ℂ ℂ (closedDiskCompacts k)).comp EntireMap.subtype := rfl

/-- Evaluation of `entireDiskSeminorm k` via restriction to `Metric.closedBall 0 k`. -/
@[simp, grind =]
lemma entireDiskSeminorm_apply (k : ℕ) (f : EntireMap) :
    entireDiskSeminorm k f = ‖(f : C(ℂ, ℂ)).restrict (Metric.closedBall (0 : ℂ) k)‖ := rfl

/-- Pointwise bound `‖f z‖ ≤ entireDiskSeminorm k f` for `‖z‖ ≤ k`. -/
lemma norm_apply_le_entireDiskSeminorm {k : ℕ} (f : EntireMap) {z : ℂ} (hz : ‖z‖ ≤ k) :
    ‖f z‖ ≤ entireDiskSeminorm k f := by
  have hz' : z ∈ (closedDiskCompacts k : Set ℂ) := by
    change z ∈ Metric.closedBall (0 : ℂ) k
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact ContinuousMap.norm_apply_le_compactSeminorm (f : C(ℂ, ℂ)) hz'

/-- Closed-ball characterization of `entireDiskSeminorm k`. -/
lemma entireDiskSeminorm_le_iff {k : ℕ} {f : EntireMap} {C : ℝ} (hC : 0 ≤ C) :
    entireDiskSeminorm k f ≤ C ↔ ∀ z : ℂ, ‖z‖ ≤ k → ‖f z‖ ≤ C := by
  change ContinuousMap.compactSeminorm ℂ ℂ (closedDiskCompacts k) (f : C(ℂ, ℂ)) ≤ C ↔ _
  rw [ContinuousMap.compactSeminorm_le_iff hC]
  change (∀ z ∈ Metric.closedBall (0 : ℂ) k, ‖f z‖ ≤ C) ↔ _
  simp [Metric.mem_closedBall]

/-- Strict-inequality characterization of `entireDiskSeminorm k`. -/
lemma entireDiskSeminorm_lt_iff {k : ℕ} {f : EntireMap} {r : ℝ} (hr : 0 < r) :
    entireDiskSeminorm k f < r ↔ ∀ z : ℂ, ‖z‖ ≤ k → ‖f z‖ < r := by
  change ContinuousMap.compactSeminorm ℂ ℂ (closedDiskCompacts k) (f : C(ℂ, ℂ)) < r ↔ _
  rw [ContinuousMap.compactSeminorm_lt_iff hr]
  change (∀ z ∈ Metric.closedBall (0 : ℂ) k, ‖f z‖ < r) ↔ _
  simp [Metric.mem_closedBall]

/-- Monotonicity of `entireDiskSeminorm` in the radius `k : ℕ`. -/
lemma monotone_entireDiskSeminorm : Monotone entireDiskSeminorm := fun _ _ hmn f ↦
  ContinuousMap.compactSeminorm_mono
    (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) (f : C(ℂ, ℂ))

/-- The closed-disk seminorm sequence `entireDiskSeminorm` induces the compact-open topology on
`EntireMap`. -/
theorem withSeminorms_entireDiskSeminorm :
    WithSeminorms (entireDiskSeminorm : SeminormFamily ℂ EntireMap ℕ) := by
  have _ : IsUniformAddGroup C(ℂ, ℂ) := isUniformAddGroup_continuousMap
  let qFam : SeminormFamily ℂ EntireMap (Compacts ℂ) :=
    fun K ↦ (ContinuousMap.compactSeminorm ℂ ℂ K).comp EntireMap.subtype
  have hq : WithSeminorms qFam :=
    withSeminorms_inducing (ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ) EntireMap.subtypeL
      Topology.IsInducing.subtypeVal
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf,
    (SeminormFamily.withSeminorms_iff_nhds_eq_iInf qFam).mp hq]
  refine le_antisymm
    (le_iInf fun k ↦ by
      have h := iInf_le (fun K ↦ Filter.comap (qFam K) (𝓝 (0 : ℝ))) (closedDiskCompacts k)
      exact h)
    (le_iInf fun K ↦ ?_)
  obtain ⟨R, hKR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨k, hk⟩ := exists_nat_ge R
  have hle : qFam K ≤ entireDiskSeminorm k := fun f ↦
    ContinuousMap.compactSeminorm_mono
      (hKR.trans (Metric.closedBall_subset_closedBall hk)) (f : C(ℂ, ℂ))
  refine (iInf_le (fun n ↦ Filter.comap (entireDiskSeminorm n) (𝓝 0)) k).trans ?_
  refine ((Metric.nhds_basis_ball.comap _).le_basis_iff (Metric.nhds_basis_ball.comap _)).mpr ?_
  intro r hr
  refine ⟨r, hr, fun f hf ↦ ?_⟩
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right,
    Real.norm_of_nonneg (apply_nonneg _ f)] at hf ⊢
  exact (hle f).trans_lt hf

/-- Every closed-disk seminorm `entireDiskSeminorm k` is continuous on `EntireMap`. -/
@[fun_prop]
lemma continuous_entireDiskSeminorm (k : ℕ) : Continuous (entireDiskSeminorm k) :=
  withSeminorms_entireDiskSeminorm.continuous_seminorm k

private lemma not_exists_coe_eq_of_notMem {Ω : Set ℂ} {w : ℂ} (hw : w ∉ Ω) :
    ¬ ∃ z : Ω, (z : ℂ) = w := by rintro ⟨z, rfl⟩; exact hw z.2

private lemma extend_subtype_zero_eq {Ω : Set ℂ} :
    Function.extend (Subtype.val : Ω → ℂ) (0 : Ω → ℂ) 0 = 0 := by
  ext w
  by_cases hw : w ∈ Ω
  · exact Subtype.val_injective.extend_apply (0 : Ω → ℂ) 0 ⟨w, hw⟩
  · exact Function.extend_apply' _ _ _ (not_exists_coe_eq_of_notMem hw)

private lemma extend_subtype_add_eq {Ω : Set ℂ} (f g : Ω → ℂ) :
    Function.extend (Subtype.val : Ω → ℂ) (f + g) 0 =
      Function.extend Subtype.val f 0 + Function.extend Subtype.val g 0 := by
  ext w
  by_cases hw : w ∈ Ω
  · simp only [Pi.add_apply]
    rw [Subtype.val_injective.extend_apply (f + g) 0 ⟨w, hw⟩,
      Subtype.val_injective.extend_apply f 0 ⟨w, hw⟩,
      Subtype.val_injective.extend_apply g 0 ⟨w, hw⟩, Pi.add_apply]
  · simp [Function.extend_apply' _ _ _ (not_exists_coe_eq_of_notMem hw)]

private lemma extend_subtype_smul_eq {Ω : Set ℂ} (c : ℂ) (f : Ω → ℂ) :
    Function.extend (Subtype.val : Ω → ℂ) (c • f) 0 =
      c • Function.extend Subtype.val f 0 := by
  ext w
  by_cases hw : w ∈ Ω
  · simp only [Pi.smul_apply]
    rw [Subtype.val_injective.extend_apply (c • f) 0 ⟨w, hw⟩,
      Subtype.val_injective.extend_apply f 0 ⟨w, hw⟩, Pi.smul_apply]
  · simp [Function.extend_apply' _ _ _ (not_exists_coe_eq_of_notMem hw)]

/-- For `Ω : Set ℂ`, `HolomorphicMap Ω` (`H(Ω)`) is the `ℂ`-submodule of `C(Ω, ℂ)` consisting of
maps whose zero-extension `Function.extend Subtype.val f 0` is complex differentiable on `Ω`. -/
def HolomorphicMap (Ω : Set ℂ) : Submodule ℂ C(Ω, ℂ) where
  carrier := {f : C(Ω, ℂ) | DifferentiableOn ℂ (Function.extend Subtype.val f 0) Ω}
  zero_mem' := by
    change DifferentiableOn ℂ (Function.extend Subtype.val (0 : Ω → ℂ) 0) Ω
    rw [extend_subtype_zero_eq]; exact differentiableOn_const 0
  add_mem' {f g} hf hg := by
    change DifferentiableOn ℂ (Function.extend Subtype.val (⇑f + ⇑g) 0) Ω
    rw [extend_subtype_add_eq]; exact hf.add hg
  smul_mem' c {f} hf := by
    change DifferentiableOn ℂ (Function.extend Subtype.val (c • ⇑f) 0) Ω
    rw [extend_subtype_smul_eq]; exact hf.const_smul c

/-- Definitional equality for the carrier of `HolomorphicMap Ω`. -/
lemma holomorphicMap_def (Ω : Set ℂ) :
    (HolomorphicMap Ω : Set C(Ω, ℂ)) =
      {f : C(Ω, ℂ) | DifferentiableOn ℂ (Function.extend Subtype.val f 0) Ω} := by rfl

/-- Membership characterization for `HolomorphicMap Ω`. -/
@[simp, grind =]
lemma mem_holomorphicMap_iff {Ω : Set ℂ} {f : C(Ω, ℂ)} :
    f ∈ HolomorphicMap Ω ↔ DifferentiableOn ℂ (Function.extend Subtype.val f 0) Ω := by rfl

/-- Characterization of `HolomorphicMap Ω` via an ambient `DifferentiableOn ℂ F Ω` witness. -/
theorem mem_holomorphicMap_iff_exists {Ω : Set ℂ} {f : C(Ω, ℂ)} :
    f ∈ HolomorphicMap Ω ↔ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ z : Ω, f z = F z.1 := by
  rw [mem_holomorphicMap_iff]
  refine ⟨fun hf ↦ ⟨Function.extend Subtype.val f 0, hf,
    fun z ↦ (Subtype.val_injective.extend_apply f 0 z).symm⟩, fun ⟨F, hF, hFf⟩ ↦ ?_⟩
  refine hF.congr fun w hw ↦ ?_
  rw [Subtype.val_injective.extend_apply f 0 ⟨w, hw⟩, hFf ⟨w, hw⟩]

instance {Ω : Set ℂ} : FunLike (HolomorphicMap Ω) Ω ℂ where
  coe f := ⇑(f : C(Ω, ℂ))
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

@[simp, grind =]
lemma HolomorphicMap.coe_mk {Ω : Set ℂ} (f : C(Ω, ℂ)) (hf : f ∈ HolomorphicMap Ω) (z : Ω) :
    (⟨f, hf⟩ : HolomorphicMap Ω) z = f z := by rfl

@[simp] lemma HolomorphicMap.zero_apply {Ω : Set ℂ} (z : Ω) :
    (0 : HolomorphicMap Ω) z = 0 := by rfl
@[simp] lemma HolomorphicMap.add_apply {Ω : Set ℂ} (f g : HolomorphicMap Ω) (z : Ω) :
    (f + g) z = f z + g z := by rfl
@[simp] lemma HolomorphicMap.sub_apply {Ω : Set ℂ} (f g : HolomorphicMap Ω) (z : Ω) :
    (f - g) z = f z - g z := by rfl
@[simp] lemma HolomorphicMap.neg_apply {Ω : Set ℂ} (f : HolomorphicMap Ω) (z : Ω) :
    (-f) z = -f z := by rfl
@[simp] lemma HolomorphicMap.smul_apply {Ω : Set ℂ} (c : ℂ) (f : HolomorphicMap Ω) (z : Ω) :
    (c • f) z = c * f z := by rfl

@[ext]
lemma HolomorphicMap.ext {Ω : Set ℂ} {f g : HolomorphicMap Ω} (h : ∀ z : Ω, f z = g z) : f = g :=
  DFunLike.ext f g h

/-- For any open set `Ω ⊆ ℂ`, `HolomorphicMap Ω` is closed in `C(Ω, ℂ)` with respect to the
compact-open topology. -/
theorem isClosed_holomorphicMap {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsClosed (HolomorphicMap Ω : Set C(Ω, ℂ)) := by
  refine closure_subset_iff_isClosed.mp fun f hf ↦ ?_
  rw [SetLike.mem_coe, mem_holomorphicMap_iff]
  have hne : (𝓝[(HolomorphicMap Ω : Set C(Ω, ℂ))] f).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hf
  have htend : Tendsto (id : C(Ω, ℂ) → C(Ω, ℂ)) (𝓝[(HolomorphicMap Ω : Set C(Ω, ℂ))] f) (𝓝 f) :=
    nhdsWithin_le_nhds
  have hlu : TendstoLocallyUniformlyOn (fun g : C(Ω, ℂ) ↦ Function.extend Subtype.val (g : Ω → ℂ) 0)
      (Function.extend Subtype.val (f : Ω → ℂ) 0) (𝓝[(HolomorphicMap Ω : Set C(Ω, ℂ))] f) Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
    intro K hKΩ hK
    have himg : (Subtype.val : Ω → ℂ) '' (Subtype.val ⁻¹' K) = K :=
      image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe] using hKΩ)
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set Ω) :=
      IsEmbedding.subtypeVal.isCompact_iff.mpr (himg.symm ▸ hK)
    have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp htend)
      (Subtype.val ⁻¹' K) hK'
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with g hg w hw
    have hwΩ : w ∈ Ω := hKΩ hw
    rw [Subtype.val_injective.extend_apply (g : Ω → ℂ) 0 ⟨w, hwΩ⟩,
      Subtype.val_injective.extend_apply (f : Ω → ℂ) 0 ⟨w, hwΩ⟩]
    exact hg ⟨w, hwΩ⟩ hw
  have hdiff : ∀ᶠ g in 𝓝[(HolomorphicMap Ω : Set C(Ω, ℂ))] f,
      DifferentiableOn ℂ (Function.extend Subtype.val (fun z : Ω ↦ (g : C(Ω, ℂ)) z) 0) Ω :=
    eventually_nhdsWithin_of_forall fun _ hg ↦ hg
  exact hlu.differentiableOn hdiff hΩ

/-- For any open set `Ω ⊆ ℂ`, `HolomorphicMap Ω` (`H(Ω)`) with the compact-open topology is a
Fréchet space over `ℂ`. -/
theorem isFrechetSpace_holomorphicMap {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsFrechetSpace ℂ (HolomorphicMap Ω) := by
  have : IsFrechetSpace ℂ C(Ω, ℂ) := isFrechetSpace_continuousMap_open hΩ
  exact IsFrechetSpace.submodule_of_isClosed (isClosed_holomorphicMap hΩ)

/-- Canonical continuous linear equivalence `EntireMap ≃L[ℂ] HolomorphicMap Set.univ`. -/
def entireMapEquivHolomorphicUniv :
    EntireMap ≃L[ℂ] HolomorphicMap (Set.univ : Set ℂ) where
  toFun f := ⟨(f : C(ℂ, ℂ)).comp ⟨Subtype.val, by exact continuous_subtype_val⟩, by
    exact mem_holomorphicMap_iff_exists.mpr ⟨⇑f, f.2.differentiableOn, fun _ ↦ rfl⟩⟩
  invFun g :=
    ⟨(g : C(Set.univ, ℂ)).comp ⟨fun z ↦ ⟨z, trivial⟩, by exact continuous_id.subtype_mk _⟩, by
      rw [mem_entireMap_iff]
      obtain ⟨F, hF, hFg⟩ := mem_holomorphicMap_iff_exists.mp g.2
      have heq : (fun z : ℂ ↦ g ⟨z, trivial⟩) = F := funext fun z ↦ hFg ⟨z, trivial⟩
      change Differentiable ℂ (fun z : ℂ ↦ g ⟨z, trivial⟩)
      rw [heq]; exact differentiableOn_univ.mp hF⟩
  left_inv f := by exact EntireMap.ext fun _ ↦ rfl
  right_inv g := by exact HolomorphicMap.ext fun z ↦ by cases z; rfl
  map_add' _ _ := by exact HolomorphicMap.ext fun _ ↦ rfl
  map_smul' _ _ := by exact HolomorphicMap.ext fun _ ↦ rfl
  continuous_toFun := by
    exact ((ContinuousMap.continuous_precomp
      (⟨Subtype.val, continuous_subtype_val⟩ : C((Set.univ : Set ℂ), ℂ))).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((ContinuousMap.continuous_precomp
      (⟨fun z ↦ ⟨z, trivial⟩, continuous_id.subtype_mk _⟩ : C(ℂ, (Set.univ : Set ℂ)))).comp
      continuous_subtype_val).subtype_mk _

@[simp, grind =]
lemma entireMapEquivHolomorphicUniv_apply (f : EntireMap) (z : (Set.univ : Set ℂ)) :
    entireMapEquivHolomorphicUniv f z = f z.1 := by rfl

@[simp, grind =]
lemma entireMapEquivHolomorphicUniv_symm_apply (g : HolomorphicMap (Set.univ : Set ℂ)) (z : ℂ) :
    entireMapEquivHolomorphicUniv.symm g z = g ⟨z, trivial⟩ := by rfl

end FrechetFunctionSpaces

/-! ### Multiplication Operators on `EntireMap` (`H(ℂ)`) -/

section EntireMultiplication

private def entireInv (φ : EntireMap) (hφ : ∀ z : ℂ, φ z ≠ 0) : EntireMap :=
  ⟨⟨fun z ↦ (φ z)⁻¹, (φ : C(ℂ, ℂ)).continuous.inv₀ hφ⟩, φ.2.inv hφ⟩

/-- Invertible multiplication operator `M_φ : EntireMap ≃L[ℂ] EntireMap` (`f ↦ φ · f`) associated
to a zero-free entire function `φ`. -/
def entireMulCLE (φ : EntireMap) (hφ : ∀ z : ℂ, φ z ≠ 0) : EntireMap ≃L[ℂ] EntireMap where
  toFun f := ⟨(φ : C(ℂ, ℂ)) * (f : C(ℂ, ℂ)), by exact φ.2.mul f.2⟩
  invFun f := ⟨⟨fun z ↦ (φ z)⁻¹, by exact (φ : C(ℂ, ℂ)).continuous.inv₀ hφ⟩ * (f : C(ℂ, ℂ)),
    by exact (φ.2.inv hφ).mul f.2⟩
  left_inv f := by exact EntireMap.ext fun z ↦ inv_mul_cancel_left₀ (hφ z) (f z)
  right_inv f := by exact EntireMap.ext fun z ↦ mul_inv_cancel_left₀ (hφ z) (f z)
  map_add' f g := by exact EntireMap.ext fun z ↦ mul_add (φ z) (f z) (g z)
  map_smul' c f := by exact EntireMap.ext fun z ↦ mul_left_comm (φ z) c (f z)
  continuous_toFun := by exact (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := by exact (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- Definitional pointwise action of `entireMulCLE`. -/
lemma entireMulCLE_def (φ : EntireMap) (hφ : ∀ z : ℂ, φ z ≠ 0) (f : EntireMap) (z : ℂ) :
    entireMulCLE φ hφ f z = φ z * f z := by rfl

@[simp, grind =]
lemma entireMulCLE_apply (φ : EntireMap) (hφ : ∀ z : ℂ, φ z ≠ 0) (f : EntireMap) (z : ℂ) :
    entireMulCLE φ hφ f z = φ z * f z := by rfl

@[simp, grind =]
lemma entireMulCLE_symm_apply (φ : EntireMap) (hφ : ∀ z : ℂ, φ z ≠ 0) (f : EntireMap) (z : ℂ) :
    (entireMulCLE φ hφ).symm f z = (φ z)⁻¹ * f z := by rfl

private def entireEvalCLM (z₀ : ℂ) : EntireMap →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ z₀).comp EntireMap.subtypeL
private def entireConst (c : ℂ) : EntireMap := ⟨ContinuousMap.const ℂ c, differentiable_const c⟩

private lemma eq_apply_zero_of_norm_ne_one_of_lt (ψ : EntireMap) (hne1 : ∀ z : ℂ, ‖ψ z‖ ≠ 1)
    (hlt0 : ‖ψ 0‖ < 1) : ∀ z : ℂ, ψ z = ψ 0 := by
  have hcont : Continuous (fun z : ℂ ↦ ‖ψ z‖) := (ψ : C(ℂ, ℂ)).continuous.norm
  have hle : ∀ z : ℂ, ‖ψ z‖ ≤ 1 := fun z ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨w, _, hw⟩ := (isPreconnected_univ.image _ hcont.continuousOn).Icc_subset
      (mem_image_of_mem _ (mem_univ 0)) (mem_image_of_mem _ (mem_univ z)) ⟨hlt0.le, hnot.le⟩
    exact hne1 w hw
  have hbdd : Bornology.IsBounded (Set.range (⇑ψ : ℂ → ℂ)) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨z, rfl⟩; exact hle z⟩
  exact fun z ↦ ψ.2.apply_eq_apply_of_bounded hbdd z 0

/-- Four-way equivalence for zero-free multiplication operators `M_φ` on `EntireMap` (`H(ℂ)`):
finite shadowing, generalized hyperbolicity, trivial hyperbolic splitting, and constancy of `φ`
with modulus `≠ 1` are all equivalent. -/
theorem entireMulCLE_tfae (φ : EntireMap) (hφ : ∀ z : ℂ, φ z ≠ 0) :
    List.TFAE [
      HasFiniteShadowingTVS (entireMulCLE φ hφ : EntireMap →L[ℂ] EntireMap),
      IsGenHyperbolic (entireMulCLE φ hφ : EntireMap →L[ℂ] EntireMap),
      HasTrivialHyperbolicSplitting (entireMulCLE φ hφ : EntireMap →L[ℂ] EntireMap),
      ∃ c : ℂ, ‖c‖ ≠ 1 ∧ ∀ z : ℂ, φ z = c] := by
  tfae_have 4 → 3 := fun ⟨c, hc1, hφc⟩ ↦
    hasTrivialHyperbolicSplitting_of_smul (hφc 0 ▸ hφ 0) hc1 fun f ↦
      EntireMap.ext fun z ↦ by simp [hφc z]
  tfae_have 3 → 2 := fun h ↦ h.isHyperbolic.isGenHyperbolic
  tfae_have 2 → 1 := fun h ↦ h.hasFiniteShadowingTVS
  tfae_have 1 → 4 := fun hfsp ↦ by
    have hne1 : ∀ z₀ : ℂ, ‖φ z₀‖ ≠ 1 := fun z₀ ↦
      norm_ne_one_of_hasFiniteShadowingTVS hfsp (entireEvalCLM z₀) (fun _ ↦ rfl)
        (u₁ := entireConst 1) rfl
    rcases lt_or_gt_of_ne (hne1 0) with hlt0 | hgt0
    · exact ⟨φ 0, hne1 0, eq_apply_zero_of_norm_ne_one_of_lt φ hne1 hlt0⟩
    · have hne1_inv : ∀ z : ℂ, ‖entireInv φ hφ z‖ ≠ 1 := fun z ↦ by
        change ‖(φ z)⁻¹‖ ≠ 1; rw [norm_inv]; exact inv_ne_one.mpr (hne1 z)
      have hlt0_inv : ‖entireInv φ hφ 0‖ < 1 := by
        change ‖(φ 0)⁻¹‖ < 1; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt0
      have hconst := eq_apply_zero_of_norm_ne_one_of_lt (entireInv φ hφ) hne1_inv hlt0_inv
      exact ⟨φ 0, hne1 0, fun z ↦ inv_inj.mp (hconst z)⟩
  tfae_finish

end EntireMultiplication

/-! ### Scalar Multiplication Operators on `EntireMap` and Incomplete Disk Seminorms -/

section EntireScalarShadowing

/-- Invertible scalar multiplication operator `M_c : EntireMap ≃L[ℂ] EntireMap` (`f ↦ c • f`) for
`c ≠ 0`. -/
def entireConstMulCLE (c : ℂ) (hc : c ≠ 0) : EntireMap ≃L[ℂ] EntireMap :=
  entireMulCLE ⟨ContinuousMap.const ℂ c, by exact differentiable_const c⟩ fun _ ↦ hc

/-- Definitional pointwise action of `entireConstMulCLE`. -/
lemma entireConstMulCLE_def (c : ℂ) (hc : c ≠ 0) (f : EntireMap) (z : ℂ) :
    entireConstMulCLE c hc f z = c * f z := rfl

@[simp, grind =]
lemma entireConstMulCLE_apply (c : ℂ) (hc : c ≠ 0) (f : EntireMap) (z : ℂ) :
    entireConstMulCLE c hc f z = c * f z := rfl

@[simp, grind =]
lemma entireConstMulCLE_symm_apply (c : ℂ) (hc : c ≠ 0) (f : EntireMap) (z : ℂ) :
    (entireConstMulCLE c hc).symm f z = c⁻¹ * f z := rfl

/-- The inverse of `entireConstMulCLE c hc` is `entireConstMulCLE c⁻¹ (inv_ne_zero hc)`. -/
lemma entireConstMulCLE_symm (c : ℂ) (hc : c ≠ 0) :
    (entireConstMulCLE c hc).symm = entireConstMulCLE c⁻¹ (inv_ne_zero hc) := by
  ext f z; rfl

private lemma entireConstMulCLE_clm_eq_smul (c : ℂ) (hc : c ≠ 0) (f : EntireMap) :
    (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) f = c • f :=
  EntireMap.ext fun _ ↦ rfl

private lemma entireConstMulCLE_pow_apply (c : ℂ) (hc : c ≠ 0) (n : ℕ) (f : EntireMap) (z : ℂ) :
    (((entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) ^ n) f) z = c ^ n * f z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, entireConstMulCLE_clm_eq_smul, EntireMap.smul_apply, ih,
      pow_succ', mul_assoc]

/-- Whenever `1 < ‖c‖`, `entireConstMulCLE c hc` has the finite shadowing property on
`EntireMap`. -/
theorem hasFiniteShadowingTVS_entireConstMulCLE_of_one_lt {c : ℂ} (hc : c ≠ 0) (hc1 : 1 < ‖c‖) :
    HasFiniteShadowingTVS (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) := by
  have htfae : (∃ c' : ℂ, ‖c'‖ ≠ 1 ∧ ∀ z : ℂ, entireConst c z = c') ↔
      HasFiniteShadowingTVS (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) :=
    (entireMulCLE_tfae (entireConst c) fun _ ↦ hc).out 4 1 (h₁ := rfl) (h₂ := rfl)
  exact htfae.mp ⟨c, hc1.ne', fun _ ↦ rfl⟩

private lemma not_entire_eq_geometric_sum (f : EntireMap) {a c₀ : ℂ} (ha : a ≠ 0) (hc₀ : c₀ ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) r,
      Tendsto (fun m : ℕ ↦ c₀ * ∑ n ∈ Finset.range m, (z / a) ^ n) atTop (𝓝 (f z))) : False := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let r' : ℝ := min r ‖a‖
  have hr' : 0 < r' := lt_min hr ha_pos
  have hball_eq : ∀ z ∈ Metric.ball (0 : ℂ) r', (1 - z / a) * f z - c₀ = 0 := fun z hz ↦ by
    have hzr : z ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (min_le_left _ _) hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hza_lt : ‖z / a‖ < 1 := by
      rw [norm_div]; exact (div_lt_one ha_pos).mpr (hz.trans_le (min_le_right _ _))
    have hgeom : Tendsto (fun m : ℕ ↦ c₀ * ∑ n ∈ Finset.range m, (z / a) ^ n) atTop
        (𝓝 (c₀ * (1 - z / a)⁻¹)) :=
      (hasSum_geometric_of_norm_lt_one hza_lt).tendsto_sum_nat.const_mul c₀
    have hfeq := tendsto_nhds_unique (hlim z hzr) hgeom
    have h1z_ne : 1 - z / a ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) <| by
      rw [show z / a = 1 from (sub_eq_zero.mp h0).symm, norm_one] at hza_lt; exact hza_lt
    rw [hfeq, mul_left_comm, mul_inv_cancel₀ h1z_ne, mul_one, sub_self]
  let H : ℂ → ℂ := fun z ↦ (1 - z / a) * f z - c₀
  have hH_diff : Differentiable ℂ H :=
    (((differentiable_const 1).sub (differentiable_id.div_const a)).mul f.2).sub
      (differentiable_const c₀)
  have hH_ana : AnalyticOnNhd ℂ H Set.univ := fun z _ ↦ hH_diff.analyticAt z
  have hH_ev : H =ᶠ[𝓝 (0 : ℂ)] 0 := eventually_of_mem (Metric.ball_mem_nhds 0 hr') hball_eq
  have hH_a := hH_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ (0 : ℂ)) hH_ev (mem_univ a)
  dsimp [H] at hH_a
  rw [div_self ha, sub_self, zero_mul, zero_sub, neg_eq_zero] at hH_a
  exact hc₀ hH_a

/-- Whenever `1 < ‖c‖`, `entireConstMulCLE c hc` fails to have the positive shadowing property on
`EntireMap`. -/
theorem not_hasPositiveShadowingTVS_entireConstMulCLE_of_one_lt {c : ℂ} (hc : c ≠ 0)
    (hc1 : 1 < ‖c‖) :
    ¬ HasPositiveShadowingTVS (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) := by
  let T : EntireMap →L[ℂ] EntireMap := entireConstMulCLE c hc
  intro hpos
  have hV : (entireDiskSeminorm 1).ball 0 1 ∈ 𝓝 (0 : EntireMap) :=
    Seminorm.ball_mem_nhds (continuous_entireDiskSeminorm 1) zero_lt_one
  obtain ⟨U, hU, hshad⟩ := hpos _ hV
  obtain ⟨s, δ, hδ, hsU⟩ := (withSeminorms_entireDiskSeminorm.mem_nhds_iff 0 U).mp hU
  let R : ℕ := max 1 (s.sup id)
  have hR_sup : s.sup entireDiskSeminorm ≤ entireDiskSeminorm R :=
    Finset.sup_le fun i hi ↦
      monotone_entireDiskSeminorm ((Finset.le_sup (f := id) hi).trans (le_max_right _ _))
  have hRU : (entireDiskSeminorm R).ball 0 δ ⊆ U := fun f hf ↦ hsU <| by
    rw [Seminorm.mem_ball_zero] at hf ⊢; exact (hR_sup f).trans_lt hf
  let ρ : ℂ := ((R + 1 : ℕ) : ℂ)
  have hρ_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hρ_norm : ‖ρ‖ = (R : ℝ) + 1 := by
    change ‖((R + 1 : ℕ) : ℂ)‖ = _; rw [Complex.norm_natCast]; push_cast; rfl
  have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp (hρ_norm ▸ hρ_pos.ne')
  let cδ : ℂ := ((δ / 2 : ℝ) : ℂ)
  have hcδ_norm : ‖cδ‖ = δ / 2 := by
    change ‖((δ / 2 : ℝ) : ℂ)‖ = _; rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
  let g : ℕ → EntireMap := fun i ↦
    ⟨⟨fun z ↦ cδ * (z / ρ) ^ i, continuous_const.mul ((continuous_id.div_const ρ).pow i)⟩,
      ((differentiable_id.div_const ρ).pow i).const_mul cδ⟩
  have hg_mem : ∀ i : ℕ, -g i ∈ U := fun i ↦ hRU <| by
    rw [Seminorm.mem_ball_zero, map_neg_eq_map]
    refine lt_of_le_of_lt ?_ (half_lt_self hδ)
    rw [entireDiskSeminorm_le_iff (half_pos hδ).le]
    intro z hz
    have hzρ : ‖z / ρ‖ ≤ 1 := by
      rw [norm_div, hρ_norm]; exact div_le_one_of_le₀ (hz.trans (by linarith)) hρ_pos.le
    calc ‖g i z‖ = ‖cδ‖ * ‖z / ρ‖ ^ i := by change ‖cδ * (z / ρ) ^ i‖ = _; rw [norm_mul, norm_pow]
      _ = (δ / 2) * ‖z / ρ‖ ^ i := by rw [hcδ_norm]
      _ ≤ (δ / 2) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hzρ) (half_pos hδ).le
      _ = δ / 2 := mul_one _
  let x : ℕ → EntireMap := fun j ↦ Nat.rec 0 (fun i xi ↦ c • xi + g i) j
  have hx0 : x 0 = 0 := rfl
  have hx_succ : ∀ j : ℕ, x (j + 1) = c • x j + g j := fun _ ↦ rfl
  have hchain : ∀ j : ℕ, T (x j) - x (j + 1) ∈ U := fun j ↦ by
    change (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) (x j) - x (j + 1) ∈ U
    rw [entireConstMulCLE_clm_eq_smul, hx_succ]
    have hsub : c • x j - (c • x j + g j) = -g j := by abel
    rw [hsub]; exact hg_mem j
  obtain ⟨f, hf⟩ := hshad x hchain
  have hx_formula : ∀ (j : ℕ) (z : ℂ),
      (c⁻¹) ^ j * x j z = (cδ * c⁻¹) * ∑ i ∈ Finset.range j, (z / (c * ρ)) ^ i := fun j z ↦ by
    induction j with
    | zero => simp [hx0]
    | succ j ih =>
      rw [hx_succ, EntireMap.add_apply, EntireMap.smul_apply, pow_succ', mul_add]
      have h1 : c⁻¹ * (c⁻¹) ^ j * (c * x j z) = (c⁻¹) ^ j * x j z := by
        calc c⁻¹ * (c⁻¹) ^ j * (c * x j z) = (c⁻¹ * c) * ((c⁻¹) ^ j * x j z) := by ring
          _ = (c⁻¹) ^ j * x j z := by rw [inv_mul_cancel₀ hc, one_mul]
      have h2 : c⁻¹ * (c⁻¹) ^ j * g j z = (cδ * c⁻¹) * (z / (c * ρ)) ^ j := by
        change c⁻¹ * (c⁻¹) ^ j * (cδ * (z / ρ) ^ j) = _
        have hpow : (c⁻¹) ^ j * (z / ρ) ^ j = (z / (c * ρ)) ^ j := by
          rw [← mul_pow]; congr 1; field_simp [hc, hρ_ne]
        calc c⁻¹ * (c⁻¹) ^ j * (cδ * (z / ρ) ^ j)
            = (cδ * c⁻¹) * ((c⁻¹) ^ j * (z / ρ) ^ j) := by ring
          _ = (cδ * c⁻¹) * (z / (c * ρ)) ^ j := by rw [hpow]
      rw [h1, h2, ih, Finset.sum_range_succ, mul_add]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcδ_ne : cδ * c⁻¹ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hδ).ne') (inv_ne_zero hc)
  refine not_entire_eq_geometric_sum f (mul_ne_zero hc hρ_ne) hcδ_ne zero_lt_one fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp only [← hx_formula _ z]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hc_pos.le) (inv_lt_one_of_one_lt₀ hc1))
  have hfj := hf j
  rw [Seminorm.mem_ball_zero, entireDiskSeminorm_lt_iff zero_lt_one] at hfj
  have hbound := (hfj z (by simpa using hz.le)).le
  rw [EntireMap.sub_apply, entireConstMulCLE_pow_apply] at hbound
  have hfactor : (c⁻¹) ^ j * x j z - f z = (c⁻¹) ^ j * (x j z - c ^ j * f z) := by
    rw [mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
  rw [hfactor, norm_mul, norm_pow, norm_inv]
  exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hc_pos.le) j) hbound

/-- Whenever `1 < ‖c‖`, `entireConstMulCLE c hc` fails to have the two-sided shadowing property on
`EntireMap`. -/
theorem not_hasShadowingTVS_entireConstMulCLE_of_one_lt {c : ℂ} (hc : c ≠ 0) (hc1 : 1 < ‖c‖) :
    ¬ HasShadowingTVS (entireConstMulCLE c hc) :=
  fun h ↦ not_hasPositiveShadowingTVS_entireConstMulCLE_of_one_lt hc hc1 h.hasPositiveShadowingTVS

/-- Whenever `0 < ‖c‖ < 1` (`c ≠ 0` and `‖c‖ < 1`), `entireConstMulCLE c hc` has the positive
shadowing property on `EntireMap`. -/
theorem hasPositiveShadowingTVS_entireConstMulCLE_of_lt_one {c : ℂ} (hc : c ≠ 0)
    (hc1 : ‖c‖ < 1) :
    HasPositiveShadowingTVS (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) := by
  let T : EntireMap →L[ℂ] EntireMap := entireConstMulCLE c hc
  intro V hV
  obtain ⟨q, hq_cont, hqV⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ EntireMap).mem_iff.mp hV
  have h1c : 0 < 1 - ‖c‖ := sub_pos.mpr hc1
  let δ : ℝ := (1 - ‖c‖) / 2
  have hδ : 0 < δ := half_pos h1c
  refine ⟨q.ball 0 δ, Seminorm.ball_mem_nhds hq_cont hδ, fun x hx ↦ ⟨x 0, fun m ↦ hqV ?_⟩⟩
  rw [Seminorm.mem_ball_zero]
  let y : ℕ → EntireMap := fun j ↦ x (j + 1) - c • x j
  have hy_le : ∀ j : ℕ, q (y j) ≤ δ := fun j ↦ by
    have hj := hx j
    rw [Seminorm.mem_ball_zero] at hj
    have hneg : -(T (x j) - x (j + 1)) = y j := by
      change -(entireConstMulCLE c hc (x j) - x (j + 1)) = x (j + 1) - c • x j
      ext z; simp
    rw [← map_neg_eq_map, hneg] at hj
    exact hj.le
  have htel : ∀ n : ℕ, x n - (T ^ n) (x 0) =
      ∑ j ∈ Finset.range n, (c ^ j) • y (n - 1 - j) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : (T ^ (n + 1)) (x 0) = c • (T ^ n) (x 0) := by
        rw [pow_succ', clm_mul_apply]; exact entireConstMulCLE_clm_eq_smul c hc _
      have hstep : x (n + 1) - (T ^ (n + 1)) (x 0) = y n + c • (x n - (T ^ n) (x 0)) := by
        dsimp [y]; rw [hpow, smul_sub]; abel
      rw [hstep, ih, Finset.smul_sum,
        show ∑ j ∈ Finset.range (n + 1), (c ^ j) • y (n + 1 - 1 - j) =
          (∑ k ∈ Finset.range n, (c ^ (k + 1)) • y (n - (k + 1))) + (c ^ 0) • y (n - 0) from
          Finset.sum_range_succ' (fun j ↦ (c ^ j) • y (n - j)) n]
      simp only [Nat.sub_zero, pow_zero, one_smul]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n - (j + 1) = n - 1 - j by omega, pow_succ', mul_smul]
  rw [htel m]
  have hgeom : ∑ j ∈ Finset.range m, ‖c‖ ^ j ≤ (1 - ‖c‖)⁻¹ :=
    (summable_geometric_of_lt_one (norm_nonneg c) hc1).sum_le_tsum (Finset.range m)
      (fun j _ ↦ pow_nonneg (norm_nonneg c) j) |>.trans_eq
      (tsum_geometric_of_lt_one (norm_nonneg c) hc1)
  calc q (∑ j ∈ Finset.range m, (c ^ j) • y (m - 1 - j))
      ≤ ∑ j ∈ Finset.range m, q ((c ^ j) • y (m - 1 - j)) := seminorm_sum_le q _ _
    _ ≤ ∑ j ∈ Finset.range m, δ * ‖c‖ ^ j := Finset.sum_le_sum fun j _ ↦ by
        rw [map_smul_eq_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hy_le _) (pow_nonneg (norm_nonneg c) j)
    _ = δ * ∑ j ∈ Finset.range m, ‖c‖ ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * (1 - ‖c‖)⁻¹ := mul_le_mul_of_nonneg_left hgeom hδ.le
    _ = 1 / 2 := by dsimp [δ]; field_simp [h1c.ne']
    _ < 1 := by norm_num

/-- Whenever `0 < ‖c‖ < 1` (`c ≠ 0` and `‖c‖ < 1`), `entireConstMulCLE c hc` fails to have the
two-sided shadowing property on `EntireMap`. -/
theorem not_hasShadowingTVS_entireConstMulCLE_of_lt_one {c : ℂ} (hc : c ≠ 0) (hc1 : ‖c‖ < 1) :
    ¬ HasShadowingTVS (entireConstMulCLE c hc) := by
  have _ : IsTopologicalAddGroup EntireMap := withSeminorms_entireDiskSeminorm.isTopologicalAddGroup
  intro hshad
  have hsymm := hasShadowingTVS_symm hshad
  rw [entireConstMulCLE_symm] at hsymm
  have hinv1 : 1 < ‖c⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hc)).mpr hc1
  exact not_hasShadowingTVS_entireConstMulCLE_of_one_lt (inv_ne_zero hc) hinv1 hsymm

/-- No invertible scalar multiplication operator `entireConstMulCLE c hc` (`c ≠ 0`) on `EntireMap`
has the two-sided shadowing property. -/
theorem not_hasShadowingTVS_entireConstMulCLE (c : ℂ) (hc : c ≠ 0) :
    ¬ HasShadowingTVS (entireConstMulCLE c hc) := by
  rcases lt_trichotomy ‖c‖ 1 with hlt | heq | hgt
  · exact not_hasShadowingTVS_entireConstMulCLE_of_lt_one hc hlt
  · intro hshad
    have htfae : HasFiniteShadowingTVS (entireConstMulCLE c hc : EntireMap →L[ℂ] EntireMap) ↔
        (∃ c' : ℂ, ‖c'‖ ≠ 1 ∧ ∀ z : ℂ, entireConst c z = c') :=
      (entireMulCLE_tfae (entireConst c) fun _ ↦ hc).out 1 4
    obtain ⟨c', hc'1, hc'eq⟩ := htfae.mp hshad.hasPositiveShadowingTVS.hasFiniteShadowingTVS
    exact hc'1 ((hc'eq 0 : c = c') ▸ heq)
  · exact not_hasShadowingTVS_entireConstMulCLE_of_one_lt hc hgt

/-- None of the positive-radius closed-disk norms `entireDiskSeminorm k` (`1 ≤ k`) on `EntireMap`
is a complete seminorm. -/
theorem not_isCompleteSeminorm_entireDiskSeminorm {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsCompleteSeminorm (entireDiskSeminorm k) := by
  intro hcomp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let w₀ : ℂ := 2 * (k : ℂ)
  have hw₀_norm : ‖w₀‖ = 2 * (k : ℝ) := by
    dsimp [w₀]; rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hw₀_norm]; positivity)
  let g : ℕ → EntireMap := fun n ↦
    ⟨⟨fun z ↦ (z / w₀) ^ n, (continuous_id.div_const w₀).pow n⟩,
      (differentiable_id.div_const w₀).pow n⟩
  have hg_le : ∀ n : ℕ, entireDiskSeminorm k (g n) ≤ (2⁻¹ : ℝ) ^ n := fun n ↦ by
    rw [entireDiskSeminorm_le_iff (pow_nonneg (by norm_num) n)]
    intro z hz; change ‖(z / w₀) ^ n‖ ≤ _; rw [norm_pow, norm_div, hw₀_norm]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) n
  have hsum : Summable fun n : ℕ ↦ entireDiskSeminorm k (g n) :=
    Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) hg_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let u : ℕ → EntireMap := fun m ↦ ∑ n ∈ Finset.range m, g n
  have hu_cauchy : IsSeminormCauchy (entireDiskSeminorm k) u := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum.hasSum.tendsto_sum_nat.cauchySeq ε hε
    have hbound : ∀ a b : ℕ, a ≤ b → N ≤ a → entireDiskSeminorm k (u b - u a) < ε :=
      fun a b hab haN ↦ calc
        entireDiskSeminorm k (u b - u a)
            = entireDiskSeminorm k (∑ j ∈ Finset.Ico a b, g j) := by
                rw [← Finset.sum_Ico_eq_sub g hab]
          _ ≤ |∑ j ∈ Finset.Ico a b, entireDiskSeminorm k (g j)| :=
                (seminorm_sum_le _ _ _).trans (le_abs_self _)
          _ = dist (∑ j ∈ Finset.range b, entireDiskSeminorm k (g j))
                (∑ j ∈ Finset.range a, entireDiskSeminorm k (g j)) := by
                rw [Finset.sum_Ico_eq_sub _ hab, Real.dist_eq]
          _ < ε := hN b (haN.trans hab) a haN
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hbound m n hmn hm
    · rw [map_sub_rev]; exact hbound n m hnm hn
  obtain ⟨f, hf⟩ := hcomp u hu_cauchy
  have hum_eq : ∀ (m : ℕ) (z : ℂ), u m z = 1 * ∑ n ∈ Finset.range m, (z / w₀) ^ n := fun m z ↦ by
    rw [one_mul]; dsimp [u]
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, EntireMap.add_apply, ih, Finset.sum_range_succ]; rfl
  refine not_entire_eq_geometric_sum f hw₀_ne one_ne_zero hk_pos fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp only [← hum_eq _ z]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_apply_le_entireDiskSeminorm (u m - f) hz.le) hf

end EntireScalarShadowing

/-! ### Multiplication Operators on `C(Ω, 𝕜)` and Complete Compact Seminorms -/

section ContinuousMapMultiplication

private lemma rclike_tietzeExtension.{u, v} (𝕜 : Type v) [RCLike 𝕜] : TietzeExtension.{u, v} 𝕜 :=
  TietzeExtension.of_retract
    ⟨fun z ↦ (RCLike.re z, RCLike.im z), RCLike.continuous_re.prodMk RCLike.continuous_im⟩
    ⟨fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I,
      (RCLike.continuous_ofReal.comp continuous_fst).add
        ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)⟩
    (by ext z; exact RCLike.re_add_im z)

/-- On a locally compact Hausdorff space `Ω` and `[RCLike 𝕜]`, every compact supremum seminorm
`ContinuousMap.compactSeminorm 𝕜 𝕜 K` (`K : Compacts Ω`) on `C(Ω, 𝕜)` is a complete seminorm. -/
theorem isCompleteSeminorm_compactSeminorm {Ω 𝕜 : Type*} [TopologicalSpace Ω]
    [LocallyCompactSpace Ω] [T2Space Ω] [RCLike 𝕜] (K : Compacts Ω) :
    IsCompleteSeminorm (ContinuousMap.compactSeminorm 𝕜 𝕜 K) := by
  intro u hu
  let v : ℕ → C(K, 𝕜) := fun n ↦ (u n).restrict (K : Set Ω)
  have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]; exact hN n hn m hm
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  let e : K → OnePoint Ω := fun x ↦ ((x : Ω) : OnePoint Ω)
  have he_cont : Continuous e := OnePoint.continuous_coe.comp continuous_subtype_val
  have he_inj : Function.Injective e := OnePoint.coe_injective.comp Subtype.val_injective
  have he_closed : IsClosedEmbedding e :=
    .of_continuous_injective_isClosedMap he_cont he_inj he_cont.isClosedMap
  have _ : TietzeExtension 𝕜 := rclike_tietzeExtension 𝕜
  obtain ⟨G, hG⟩ := g₀.exists_extension he_closed
  let f : C(Ω, 𝕜) := G.comp ⟨((↑) : Ω → OnePoint Ω), OnePoint.continuous_coe⟩
  have hrestr : f.restrict (K : Set Ω) = g₀ := by ext x; exact DFunLike.congr_fun hG x
  refine ⟨f, (tendsto_iff_norm_sub_tendsto_zero.mp hg₀).congr' (Eventually.of_forall fun n ↦ ?_)⟩
  change ‖v n - g₀‖ = ContinuousMap.compactSeminorm 𝕜 𝕜 K (u n - f)
  rw [ContinuousMap.compactSeminorm_apply]
  have hsub : (u n - f).restrict (K : Set Ω) = v n - g₀ := by rw [← hrestr]; ext x; rfl
  rw [hsub]

private def contMulCLM {Ω 𝕜 : Type*} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [RCLike 𝕜]
    (ψ : C(Ω, 𝕜)) : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜) where
  toFun f := ψ * f
  map_add' f g := mul_add ψ f g
  map_smul' c f := by ext x; exact mul_left_comm (ψ x) c (f x)
  cont := continuous_const.mul continuous_id

/-- Invertible multiplication operator `M_φ : C(Ω, 𝕜) ≃L[𝕜] C(Ω, 𝕜)` (`f ↦ φ · f`) associated to a
zero-free continuous map `φ : C(Ω, 𝕜)` on a locally compact space `Ω`. -/
def contMulCLE {Ω 𝕜 : Type*} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [RCLike 𝕜]
    (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) : C(Ω, 𝕜) ≃L[𝕜] C(Ω, 𝕜) where
  toFun f := φ * f
  invFun f := ⟨fun x ↦ (φ x)⁻¹, by exact φ.continuous.inv₀ hφ⟩ * f
  left_inv f := by exact ContinuousMap.ext fun x ↦ inv_mul_cancel_left₀ (hφ x) (f x)
  right_inv f := by exact ContinuousMap.ext fun x ↦ mul_inv_cancel_left₀ (hφ x) (f x)
  map_add' f g := by exact mul_add φ f g
  map_smul' c f := by ext x; exact mul_left_comm (φ x) c (f x)
  continuous_toFun := by exact continuous_const.mul continuous_id
  continuous_invFun := by exact continuous_const.mul continuous_id

/-- Definitional pointwise action of `contMulCLE`. -/
lemma contMulCLE_def {Ω 𝕜 : Type*} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [RCLike 𝕜]
    (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) (f : C(Ω, 𝕜)) (x : Ω) :
    contMulCLE φ hφ f x = φ x * f x := rfl

@[simp, grind =]
lemma contMulCLE_apply {Ω 𝕜 : Type*} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [RCLike 𝕜]
    (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) (f : C(Ω, 𝕜)) (x : Ω) :
    contMulCLE φ hφ f x = φ x * f x := rfl

@[simp, grind =]
lemma contMulCLE_symm_apply {Ω 𝕜 : Type*} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [RCLike 𝕜]
    (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) (f : C(Ω, 𝕜)) (x : Ω) :
    (contMulCLE φ hφ).symm f x = (φ x)⁻¹ * f x := rfl

private def clopenSublevelIndicator {Ω 𝕜 : Type*} [TopologicalSpace Ω] [RCLike 𝕜]
    (φ : C(Ω, 𝕜)) (h1 : ∀ x : Ω, ‖φ x‖ ≠ 1) : C(Ω, 𝕜) where
  toFun x := if ‖φ x‖ < 1 then 1 else 0
  continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : ‖φ x‖ < 1
    · have hopen : IsOpen {y : Ω | ‖φ y‖ < 1} := isOpen_lt φ.continuous.norm continuous_const
      exact (continuousAt_const : ContinuousAt (fun _ : Ω ↦ (1 : 𝕜)) x).congr
        (Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ by simp [show ‖φ y‖ < 1 from hy])
    · have hxB : 1 < ‖φ x‖ := lt_of_le_of_ne (not_lt.mp hx) (h1 x).symm
      have hopen : IsOpen {y : Ω | 1 < ‖φ y‖} := isOpen_lt continuous_const φ.continuous.norm
      exact (continuousAt_const : ContinuousAt (fun _ : Ω ↦ (0 : 𝕜)) x).congr
        (Filter.eventually_of_mem (hopen.mem_nhds hxB) fun y hy ↦
          by simp [not_lt.mpr (show 1 < ‖φ y‖ from hy).le])

private lemma exists_compact_contraction_rate {Ω 𝕜 : Type*} [TopologicalSpace Ω] [RCLike 𝕜]
    (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) (h1 : ∀ x : Ω, ‖φ x‖ ≠ 1) (K : Compacts Ω) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x ∈ (K : Set Ω), ‖φ x‖ < 1 → ‖φ x‖ ≤ t) ∧
      (∀ x ∈ (K : Set Ω), 1 < ‖φ x‖ → ‖φ x‖⁻¹ ≤ t) := by
  let A : Set Ω := {x : Ω | ‖φ x‖ < 1}
  let B : Set Ω := {x : Ω | 1 < ‖φ x‖}
  have hB_compl : Aᶜ = B := by
    ext x; simp only [mem_compl_iff, mem_ofPred_eq, not_lt, A, B]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (h1 x).symm, le_of_lt⟩
  have hA_closed : IsClosed A :=
    isOpen_compl_iff.mp (hB_compl.symm ▸ isOpen_lt continuous_const φ.continuous.norm)
  have hB_closed : IsClosed B := isOpen_compl_iff.mp
    (by rw [← hB_compl, compl_compl]; exact isOpen_lt φ.continuous.norm continuous_const)
  have htA : ∃ tA ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ (K : Set Ω) ∩ A, ‖φ x‖ ≤ tA := by
    by_cases hne : ((K : Set Ω) ∩ A).Nonempty
    · obtain ⟨x₁, hx₁, hmax⟩ := (K.isCompact.inter_right hA_closed).exists_isMaxOn hne
        φ.continuous.norm.continuousOn
      exact ⟨max (2⁻¹ : ℝ) ‖φ x₁‖, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) hx₁.2⟩, fun x hx ↦ (hmax hx).trans (le_max_right _ _)⟩
    · exact ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  have htB : ∃ tB ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ (K : Set Ω) ∩ B, ‖φ x‖⁻¹ ≤ tB := by
    by_cases hne : ((K : Set Ω) ∩ B).Nonempty
    · have hinv_cont : Continuous (fun x : Ω ↦ ‖φ x‖⁻¹) :=
        φ.continuous.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hφ x)
      obtain ⟨x₂, hx₂, hmax⟩ := (K.isCompact.inter_right hB_closed).exists_isMaxOn hne
        hinv_cont.continuousOn
      exact ⟨max (2⁻¹ : ℝ) ‖φ x₂‖⁻¹, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (inv_lt_one_of_one_lt₀ hx₂.2)⟩,
        fun x hx ↦ (hmax hx).trans (le_max_right _ _)⟩
    · exact ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨tA, htA_mem, htA_le⟩ := htA; obtain ⟨tB, htB_mem, htB_le⟩ := htB
  exact ⟨max tA tB, ⟨lt_of_lt_of_le htA_mem.1 (le_max_left _ _), max_lt htA_mem.2 htB_mem.2⟩,
    fun x hxK hxA ↦ (htA_le x ⟨hxK, hxA⟩).trans (le_max_left _ _),
    fun x hxK hxB ↦ (htB_le x ⟨hxK, hxB⟩).trans (le_max_right _ _)⟩

/-- Shared hyperbolicity constructor for multiplication operators on spaces embedded in `C(Ω, 𝕜)`
admitting the clopen sublevel projection `P_M`. -/
private lemma isHyperbolic_of_clopen_projection {Ω 𝕜 X : Type*} [TopologicalSpace Ω] [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (ι_map : X →L[𝕜] C(Ω, 𝕜)) (h_ind : Topology.IsInducing ι_map) (h_inj : Function.Injective ι_map)
    (T : X ≃L[𝕜] X) (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) (h1 : ∀ x : Ω, ‖φ x‖ ≠ 1)
    (hT : ∀ (f : X) (x : Ω), ι_map (T f) x = φ x * ι_map f x)
    (hTsymm : ∀ (f : X) (x : Ω), ι_map (T.symm f) x = (φ x)⁻¹ * ι_map f x)
    (P_M : X →L[𝕜] X)
    (hPM : ∀ (f : X) (x : Ω), ι_map (P_M f) x = clopenSublevelIndicator φ h1 x * ι_map f x) :
    IsHyperbolic (T : X →L[𝕜] X) := by
  have _ : IsTopologicalAddGroup C(Ω, 𝕜) :=
    let _ : IsUniformAddGroup C(Ω, 𝕜) := isUniformAddGroup_continuousMap
    inferInstance
  let p : SeminormFamily 𝕜 X (Compacts Ω) :=
    fun K ↦ (ContinuousMap.compactSeminorm 𝕜 𝕜 K).comp ι_map.toLinearMap
  have hp : WithSeminorms p :=
    withSeminorms_inducing (ContinuousMap.withSeminorms_compactSeminorm 𝕜 𝕜) ι_map h_ind
  have hdir : Dynamics.IsDirectedSeminormFamily p := fun K₁ K₂ ↦
    ⟨K₁ ⊔ K₂, fun f ↦ ContinuousMap.compactSeminorm_mono le_sup_left (ι_map f),
      fun f ↦ ContinuousMap.compactSeminorm_mono le_sup_right (ι_map f)⟩
  have hAB_iff : ∀ x : Ω, ¬ ‖φ x‖ < 1 ↔ 1 < ‖φ x‖ := fun x ↦
    ⟨fun hle ↦ lt_of_le_of_ne (not_lt.mp hle) (h1 x).symm, fun hgt ↦ not_lt.mpr hgt.le⟩
  let P_N : X →L[𝕜] X := ContinuousLinearMap.id 𝕜 X - P_M
  let M : Submodule 𝕜 X :=
    { carrier := {f : X | ∀ x : Ω, 1 < ‖φ x‖ → ι_map f x = 0}
      zero_mem' := fun _ _ ↦ by rw [map_zero]; rfl
      add_mem' := fun hf hg x hx ↦ by rw [map_add]; simp [hf x hx, hg x hx]
      smul_mem' := fun c _ hf x hx ↦ by rw [map_smul]; simp [hf x hx] }
  let N : Submodule 𝕜 X :=
    { carrier := {f : X | ∀ x : Ω, ‖φ x‖ < 1 → ι_map f x = 0}
      zero_mem' := fun _ _ ↦ by rw [map_zero]; rfl
      add_mem' := fun hf hg x hx ↦ by rw [map_add]; simp [hf x hx, hg x hx]
      smul_mem' := fun c _ hf x hx ↦ by rw [map_smul]; simp [hf x hx] }
  let projM : X →L[𝕜] M := P_M.codRestrict M fun f x hxB ↦ by
    rw [hPM]; dsimp [clopenSublevelIndicator]; simp [(hAB_iff x).mpr hxB]
  let projN : X →L[𝕜] N := P_N.codRestrict N fun f x hxA ↦ by
    change ι_map (f - P_M f) x = 0
    rw [map_sub, ContinuousMap.sub_apply, hPM]; dsimp [clopenSublevelIndicator]; simp [hxA]
  have hM_self : ∀ y : M, projM (y : X) = y := fun y ↦ Subtype.ext <| h_inj <|
    ContinuousMap.ext fun x ↦ by
      change ι_map (P_M y) x = ι_map y x; rw [hPM]; dsimp [clopenSublevelIndicator]
      by_cases hx : ‖φ x‖ < 1; · simp [hx]
      · simp [hx, y.2 x ((hAB_iff x).mp hx)]
  have hM_right : ∀ z : N, projM (z : X) = 0 := fun z ↦ Subtype.ext <| h_inj <|
    ContinuousMap.ext fun x ↦ by
      rw [Submodule.coe_zero, map_zero, ContinuousMap.zero_apply]
      change ι_map (P_M z) x = 0; rw [hPM]; dsimp [clopenSublevelIndicator]
      by_cases hx : ‖φ x‖ < 1; · simp [hx, z.2 x hx]
      · simp [hx]
  have hsum : IsTopDirectSum2 M N := IsTopDirectSum2.of_projections projM projN
    (fun f ↦ add_sub_cancel (P_M f) f) hM_self
    (fun z ↦ Subtype.ext <| by
      have hz0 : P_M (z : X) = 0 := congrArg Subtype.val (hM_right z)
      change (z : X) - P_M (z : X) = (z : X); rw [hz0, sub_zero])
    (fun y ↦ Subtype.ext <| by
      have hy_eq : P_M (y : X) = (y : X) := congrArg Subtype.val (hM_self y)
      change (y : X) - P_M (y : X) = 0; rw [hy_eq, sub_self]) hM_right
  have hpow : ∀ {S : X ≃L[𝕜] X} {ψ : Ω → 𝕜}, (∀ f x, ι_map (S f) x = ψ x * ι_map f x) →
      ∀ (n : ℕ) (f : X) (x : Ω), ι_map ((S ^ n) f) x = ψ x ^ n * ι_map f x := fun hS n f x ↦ by
    induction n with
    | zero => simp [cle_one_apply]
    | succ n ih => rw [pow_succ', cle_mul_apply, hS, ih, pow_succ', mul_assoc]
  have hTpow := hpow hT; have hTsymmpow := hpow hTsymm
  refine ⟨M, N, (isHyperbolicSplitting_iff_with hp hdir _ M N).mpr ?_⟩
  rw [isHyperbolicSplittingWith_iff, isGenHyperbolicSplittingWith_cle_iff]
  refine ⟨⟨hsum, fun y hy x hxB ↦ by rw [hT, hy x hxB, mul_zero],
    fun z hz x hxA ↦ by rw [hTsymm, hz x hxA, mul_zero],
    fun K ↦ ?_⟩, fun z hz x hxA ↦ by change ι_map (T z) x = 0; rw [hT, hz x hxA, mul_zero]⟩
  obtain ⟨t, ht, htA, htB⟩ := exists_compact_contraction_rate φ hφ h1 K
  refine ⟨K, 1, zero_lt_one, t, ht, fun n ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩⟩
  · rw [one_mul]
    refine (ContinuousMap.compactSeminorm_le_iff
      (mul_nonneg (pow_nonneg ht.1.le n) (apply_nonneg (p K) (y : X)))).mpr fun x hxK ↦ ?_
    change ‖ι_map ((T ^ n) (y : X)) x‖ ≤ _; rw [hTpow, norm_mul, norm_pow]
    by_cases hxA : ‖φ x‖ < 1
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (htA x hxK hxA) n)
        (ContinuousMap.norm_apply_le_compactSeminorm (ι_map (y : X)) hxK)
        (norm_nonneg _) (pow_nonneg ht.1.le n)
    · rw [y.2 x ((hAB_iff x).mp hxA), norm_zero, mul_zero]
      exact mul_nonneg (pow_nonneg ht.1.le n) (apply_nonneg (p K) (y : X))
  · rw [one_mul]
    refine (ContinuousMap.compactSeminorm_le_iff
      (mul_nonneg (pow_nonneg ht.1.le n) (apply_nonneg (p K) (z : X)))).mpr fun x hxK ↦ ?_
    change ‖ι_map ((T.symm ^ n) (z : X)) x‖ ≤ _; rw [hTsymmpow, norm_mul, norm_pow, norm_inv]
    by_cases hxA : ‖φ x‖ < 1
    · rw [z.2 x hxA, norm_zero, mul_zero]
      exact mul_nonneg (pow_nonneg ht.1.le n) (apply_nonneg (p K) (z : X))
    · exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        (htB x hxK ((hAB_iff x).mp hxA)) n)
        (ContinuousMap.norm_apply_le_compactSeminorm (ι_map (z : X)) hxK)
        (norm_nonneg _) (pow_nonneg ht.1.le n)

/-- Five-way equivalence for zero-free multiplication operators `M_φ` on `C(Ω, 𝕜)` over any locally
compact Hausdorff space `Ω` and `[RCLike 𝕜]`: finite shadowing, two-sided shadowing, generalized
hyperbolicity, hyperbolicity, and `∀ x : Ω, ‖φ x‖ ≠ 1` all coincide. -/
theorem contMulCLE_tfae {Ω 𝕜 : Type*} [TopologicalSpace Ω] [LocallyCompactSpace Ω] [T2Space Ω]
    [RCLike 𝕜] (φ : C(Ω, 𝕜)) (hφ : ∀ x : Ω, φ x ≠ 0) :
    List.TFAE [
      HasFiniteShadowingTVS (contMulCLE φ hφ : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)),
      HasShadowingTVS (contMulCLE φ hφ),
      IsGenHyperbolic (contMulCLE φ hφ : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)),
      IsHyperbolic (contMulCLE φ hφ : C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)),
      ∀ x : Ω, ‖φ x‖ ≠ 1] := by
  have _ : IsTopologicalAddGroup C(Ω, 𝕜) :=
    let _ : IsUniformAddGroup C(Ω, 𝕜) := isUniformAddGroup_continuousMap
    inferInstance
  let p : SeminormFamily 𝕜 C(Ω, 𝕜) (Compacts Ω) := ContinuousMap.compactSeminorm 𝕜 𝕜
  have hp : WithSeminorms p := ContinuousMap.withSeminorms_compactSeminorm 𝕜 𝕜
  have hdir : Dynamics.IsDirectedSeminormFamily p := isDirected_compactSeminorm
  tfae_have 4 → 3 := fun h ↦ h.isGenHyperbolic
  tfae_have 3 → 2 := fun hgh ↦ by
    refine hasShadowingTVS_of_isCompleteSeminorm hp hdir isCompleteSeminorm_compactSeminorm
      (contMulCLE φ hφ) hgh fun K ↦ ?_
    have hker_iff : ∀ g : C(Ω, 𝕜), g ∈ seminormKer (p K) ↔ ∀ x ∈ K, g x = 0 := fun g ↦ by
      rw [mem_seminormKer_iff]
      refine ⟨fun h0 x hx ↦ norm_le_zero_iff.mp
        (h0 ▸ ContinuousMap.norm_apply_le_compactSeminorm g hx), fun hall ↦ ?_⟩
      exact le_antisymm ((ContinuousMap.compactSeminorm_le_iff le_rfl).mpr
        fun x hx ↦ by simp [hall x hx]) (apply_nonneg (p K) g)
    ext f; simp only [Set.mem_image, SetLike.mem_coe, hker_iff]
    refine ⟨fun ⟨g, hg, hgf⟩ x hx ↦ ?_, fun hf ↦ ⟨(contMulCLE φ hφ).symm f, ?_,
      (contMulCLE φ hφ).apply_symm_apply f⟩⟩
    · rw [← hgf, contMulCLE_apply, hg x hx, mul_zero]
    · intro x hx; rw [contMulCLE_symm_apply, hf x hx, mul_zero]
  tfae_have 2 → 1 := fun h ↦ h.hasPositiveShadowingTVS.hasFiniteShadowingTVS
  tfae_have 1 → 5 := fun hfsp x ↦
    norm_ne_one_of_hasFiniteShadowingTVS hfsp (ContinuousMap.evalCLM 𝕜 x)
      (fun f ↦ by rw [ContinuousMap.evalCLM_apply]; exact contMulCLE_apply φ hφ f x)
      (u₁ := 1) rfl
  tfae_have 5 → 4 := fun h1 ↦
    isHyperbolic_of_clopen_projection (ContinuousLinearMap.id 𝕜 C(Ω, 𝕜)) Topology.IsInducing.id
      Function.injective_id (contMulCLE φ hφ) φ hφ h1
      (fun f x ↦ contMulCLE_apply φ hφ f x) (fun f x ↦ contMulCLE_symm_apply φ hφ f x)
      (contMulCLM (clopenSublevelIndicator φ h1)) (fun _ _ ↦ rfl)
  tfae_finish

end ContinuousMapMultiplication

/-! ### Multiplication Operators on `HolomorphicMap Ω` (`H(Ω)`) and Non-Trivial Splitting Witness -/

section HolomorphicMultiplication

private lemma holoMulMem {Ω : Set ℂ} (ψ f : HolomorphicMap Ω) :
    (ψ : C(Ω, ℂ)) * (f : C(Ω, ℂ)) ∈ HolomorphicMap Ω := by
  obtain ⟨Ψ, hΨ, hΨψ⟩ := mem_holomorphicMap_iff_exists.mp ψ.2
  obtain ⟨F, hF, hFf⟩ := mem_holomorphicMap_iff_exists.mp f.2
  exact mem_holomorphicMap_iff_exists.mpr
    ⟨fun w ↦ Ψ w * F w, hΨ.mul hF, fun z ↦ by simp [hΨψ z, hFf z]⟩

private def holoMulCLM {Ω : Set ℂ} (hΩ : IsOpen Ω) (ψ : HolomorphicMap Ω) :
    HolomorphicMap Ω →L[ℂ] HolomorphicMap Ω :=
  have _ : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  { toFun := fun f ↦ ⟨(ψ : C(Ω, ℂ)) * (f : C(Ω, ℂ)), holoMulMem ψ f⟩
    map_add' := fun f g ↦ HolomorphicMap.ext fun z ↦ mul_add (ψ z) (f z) (g z)
    map_smul' := fun c f ↦ HolomorphicMap.ext fun z ↦ mul_left_comm (ψ z) c (f z)
    cont := ((continuous_const.mul continuous_subtype_val) :
      Continuous fun f : HolomorphicMap Ω ↦ (ψ : C(Ω, ℂ)) * (f : C(Ω, ℂ))).subtype_mk _ }

private def holoInv {Ω : Set ℂ} (φ : HolomorphicMap Ω) (hφ : ∀ z : Ω, φ z ≠ 0) :
    HolomorphicMap Ω :=
  ⟨⟨fun z ↦ (φ z)⁻¹, (φ : C(Ω, ℂ)).continuous.inv₀ hφ⟩, by
    obtain ⟨Φ, hΦ, hΦφ⟩ := mem_holomorphicMap_iff_exists.mp φ.2
    exact mem_holomorphicMap_iff_exists.mpr
      ⟨fun w ↦ (Φ w)⁻¹, hΦ.inv fun w hw ↦ hΦφ ⟨w, hw⟩ ▸ hφ ⟨w, hw⟩,
        fun z ↦ congrArg Inv.inv (hΦφ z)⟩⟩

/-- Invertible multiplication operator `M_φ : HolomorphicMap Ω ≃L[ℂ] HolomorphicMap Ω` (`f ↦ φ · f`)
on an open set `Ω ⊆ ℂ` associated to a zero-free holomorphic function `φ`. -/
def holoMulCLE {Ω : Set ℂ} (hΩ : IsOpen Ω) (φ : HolomorphicMap Ω) (hφ : ∀ z : Ω, φ z ≠ 0) :
    HolomorphicMap Ω ≃L[ℂ] HolomorphicMap Ω where
  toFun f := ⟨(φ : C(Ω, ℂ)) * (f : C(Ω, ℂ)), by exact holoMulMem φ f⟩
  invFun f := ⟨⟨fun z ↦ (φ z)⁻¹, by exact (φ : C(Ω, ℂ)).continuous.inv₀ hφ⟩ * (f : C(Ω, ℂ)),
    by exact holoMulMem (holoInv φ hφ) f⟩
  left_inv f := by exact HolomorphicMap.ext fun z ↦ inv_mul_cancel_left₀ (hφ z) (f z)
  right_inv f := by exact HolomorphicMap.ext fun z ↦ mul_inv_cancel_left₀ (hφ z) (f z)
  map_add' f g := by exact HolomorphicMap.ext fun z ↦ mul_add (φ z) (f z) (g z)
  map_smul' c f := by exact HolomorphicMap.ext fun z ↦ mul_left_comm (φ z) c (f z)
  continuous_toFun := by
    have _ : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
    exact ((continuous_const.mul continuous_subtype_val) :
      Continuous fun f : HolomorphicMap Ω ↦ (φ : C(Ω, ℂ)) * (f : C(Ω, ℂ))).subtype_mk _
  continuous_invFun := by
    have _ : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
    exact ((continuous_const.mul continuous_subtype_val) :
      Continuous fun f : HolomorphicMap Ω ↦
        (⟨fun z ↦ (φ z)⁻¹, (φ : C(Ω, ℂ)).continuous.inv₀ hφ⟩ : C(Ω, ℂ)) *
          (f : C(Ω, ℂ))).subtype_mk _
/-- Definitional pointwise action of `holoMulCLE`. -/
lemma holoMulCLE_def {Ω : Set ℂ} (hΩ : IsOpen Ω) (φ : HolomorphicMap Ω) (hφ : ∀ z : Ω, φ z ≠ 0)
    (f : HolomorphicMap Ω) (z : Ω) : holoMulCLE hΩ φ hφ f z = φ z * f z := rfl
@[simp, grind =]
lemma holoMulCLE_apply {Ω : Set ℂ} (hΩ : IsOpen Ω) (φ : HolomorphicMap Ω) (hφ : ∀ z : Ω, φ z ≠ 0)
    (f : HolomorphicMap Ω) (z : Ω) : holoMulCLE hΩ φ hφ f z = φ z * f z := rfl
@[simp, grind =]
lemma holoMulCLE_symm_apply {Ω : Set ℂ} (hΩ : IsOpen Ω) (φ : HolomorphicMap Ω)
    (hφ : ∀ z : Ω, φ z ≠ 0) (f : HolomorphicMap Ω) (z : Ω) :
    (holoMulCLE hΩ φ hφ).symm f z = (φ z)⁻¹ * f z := rfl

private def holoConst {Ω : Set ℂ} (c : ℂ) : HolomorphicMap Ω :=
  ⟨ContinuousMap.const Ω c,
    mem_holomorphicMap_iff_exists.mpr ⟨fun _ ↦ c, differentiableOn_const c, fun _ ↦ rfl⟩⟩
private def holoEvalCLM {Ω : Set ℂ} (z₀ : Ω) : HolomorphicMap Ω →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ z₀).comp (HolomorphicMap Ω).subtypeL

private def clopenHoloMap {Ω : Set ℂ} (p : Ω → Prop) [DecidablePred p]
    (hp : IsOpen {z : Ω | p z}) (hnp : IsOpen {z : Ω | ¬ p z}) (a b : ℂ) : C(Ω, ℂ) where
  toFun z := if p z then a else b
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : p z
    · exact (continuousAt_const : ContinuousAt (fun _ : Ω ↦ a) z).congr
        (Filter.eventually_of_mem (hp.mem_nhds hz) fun w hw ↦ by simp [show p w from hw])
    · exact (continuousAt_const : ContinuousAt (fun _ : Ω ↦ b) z).congr
        (Filter.eventually_of_mem (hnp.mem_nhds hz) fun w hw ↦ by simp [show ¬ p w from hw])

private lemma clopenHoloMem {Ω : Set ℂ} (hΩ : IsOpen Ω) (p : Ω → Prop) [DecidablePred p]
    (hp : IsOpen {z : Ω | p z}) (hnp : IsOpen {z : Ω | ¬ p z}) (a b : ℂ) :
    clopenHoloMap p hp hnp a b ∈ HolomorphicMap Ω := by
  rw [mem_holomorphicMap_iff]
  intro w hw
  by_cases hwU : p ⟨w, hw⟩
  · have hO : IsOpen ((Subtype.val : Ω → ℂ) '' {z : Ω | p z}) := hΩ.isOpenMap_subtype_val _ hp
    have hev : Function.extend Subtype.val ⇑(clopenHoloMap p hp hnp a b) 0 =ᶠ[𝓝 w] fun _ ↦ a :=
      Filter.eventually_of_mem (hO.mem_nhds ⟨⟨w, hw⟩, hwU, rfl⟩) <| by
        rintro w' ⟨z', hz', rfl⟩
        rw [Subtype.val_injective.extend_apply ⇑(clopenHoloMap p hp hnp a b) 0 z']
        change (if p z' then a else b) = a; simp [show p z' from hz']
    exact ((differentiableAt_const a).congr_of_eventuallyEq hev).differentiableWithinAt
  · have hO : IsOpen ((Subtype.val : Ω → ℂ) '' {z : Ω | ¬ p z}) := hΩ.isOpenMap_subtype_val _ hnp
    have hev : Function.extend Subtype.val ⇑(clopenHoloMap p hp hnp a b) 0 =ᶠ[𝓝 w] fun _ ↦ b :=
      Filter.eventually_of_mem (hO.mem_nhds ⟨⟨w, hw⟩, hwU, rfl⟩) <| by
        rintro w' ⟨z', hz', rfl⟩
        rw [Subtype.val_injective.extend_apply ⇑(clopenHoloMap p hp hnp a b) 0 z']
        change (if p z' then a else b) = b; simp [show ¬ p z' from hz']
    exact ((differentiableAt_const b).congr_of_eventuallyEq hev).differentiableWithinAt

private def clopenHoloPiecewise {Ω : Set ℂ} (hΩ : IsOpen Ω) (p : Ω → Prop) [DecidablePred p]
    (hp : IsOpen {z : Ω | p z}) (hnp : IsOpen {z : Ω | ¬ p z}) (a b : ℂ) : HolomorphicMap Ω :=
  ⟨clopenHoloMap p hp hnp a b, clopenHoloMem hΩ p hp hnp a b⟩

/-- Four-way equivalence for zero-free multiplication operators `M_φ` on `HolomorphicMap Ω`
(`H(Ω)`) over any open set `Ω ⊆ ℂ`: finite shadowing, generalized hyperbolicity, hyperbolicity,
and `∀ z : Ω, ‖φ z‖ ≠ 1` all coincide. -/
theorem holoMulCLE_tfae {Ω : Set ℂ} (hΩ : IsOpen Ω) (φ : HolomorphicMap Ω)
    (hφ : ∀ z : Ω, φ z ≠ 0) :
    List.TFAE [
      HasFiniteShadowingTVS (holoMulCLE hΩ φ hφ : HolomorphicMap Ω →L[ℂ] HolomorphicMap Ω),
      IsGenHyperbolic (holoMulCLE hΩ φ hφ : HolomorphicMap Ω →L[ℂ] HolomorphicMap Ω),
      IsHyperbolic (holoMulCLE hΩ φ hφ : HolomorphicMap Ω →L[ℂ] HolomorphicMap Ω),
      ∀ z : Ω, ‖φ z‖ ≠ 1] := by
  have _ : IsFrechetSpace ℂ (HolomorphicMap Ω) := isFrechetSpace_holomorphicMap hΩ
  tfae_have 3 → 2 := fun h ↦ h.isGenHyperbolic
  tfae_have 2 → 1 := fun h ↦ h.hasFiniteShadowingTVS
  tfae_have 1 → 4 := fun hfsp z ↦
    norm_ne_one_of_hasFiniteShadowingTVS hfsp (holoEvalCLM z)
      (fun f ↦ by change holoMulCLE hΩ φ hφ f z = φ z * f z; exact holoMulCLE_apply hΩ φ hφ f z)
      (u₁ := holoConst 1) rfl
  tfae_have 4 → 3 := fun h1 ↦ by
    have hnp_eq : {z : Ω | ¬ ‖φ z‖ < 1} = {z : Ω | 1 < ‖φ z‖} := by
      ext z; simp only [mem_ofPred_eq, not_lt]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle (h1 z).symm, le_of_lt⟩
    let indA : HolomorphicMap Ω := clopenHoloPiecewise hΩ (fun z ↦ ‖φ z‖ < 1)
      (isOpen_lt (φ : C(Ω, ℂ)).continuous.norm continuous_const)
      (hnp_eq.symm ▸ isOpen_lt continuous_const (φ : C(Ω, ℂ)).continuous.norm) 1 0
    exact isHyperbolic_of_clopen_projection (HolomorphicMap Ω).subtypeL
      Topology.IsInducing.subtypeVal Subtype.val_injective (holoMulCLE hΩ φ hφ) (φ : C(Ω, ℂ)) hφ h1
      (fun f z ↦ holoMulCLE_apply hΩ φ hφ f z) (fun f z ↦ holoMulCLE_symm_apply hΩ φ hφ f z)
      (holoMulCLM hΩ indA) (fun _ _ ↦ rfl)
  tfae_finish

/-- Disconnected open domain `Ω = {z ∈ ℂ | Re(z) < -1 ∨ 1 < Re(z)}`. -/
def splitHalfPlanes : Set ℂ := {z : ℂ | z.re < -1 ∨ 1 < z.re}

/-- Definitional equality for `splitHalfPlanes`. -/
lemma splitHalfPlanes_def : splitHalfPlanes = {z : ℂ | z.re < -1 ∨ 1 < z.re} := rfl

@[simp, grind =]
lemma mem_splitHalfPlanes_iff {z : ℂ} : z ∈ splitHalfPlanes ↔ z.re < -1 ∨ 1 < z.re := Iff.rfl

/-- `splitHalfPlanes` is an open subset of `ℂ`. -/
theorem isOpen_splitHalfPlanes : IsOpen splitHalfPlanes :=
  (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)

private def splitSymbolMap : C(splitHalfPlanes, ℂ) where
  toFun z := if z.1.re < -1 then (2⁻¹ : ℂ) else 2
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : z.1.re < -1
    · have ho : IsOpen {w : splitHalfPlanes | w.1.re < -1} :=
        isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
      exact (continuousAt_const : ContinuousAt (fun _ : splitHalfPlanes ↦ (2⁻¹ : ℂ)) z).congr
        (Filter.eventually_of_mem (ho.mem_nhds hz) fun w hw ↦ by simp [show w.1.re < -1 from hw])
    · have hgt : 1 < z.1.re := z.2.resolve_left hz
      have ho : IsOpen {w : splitHalfPlanes | 1 < w.1.re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
      exact (continuousAt_const : ContinuousAt (fun _ : splitHalfPlanes ↦ (2 : ℂ)) z).congr
        (Filter.eventually_of_mem (ho.mem_nhds hgt) fun w hw ↦ by
          have hnot : ¬ w.1.re < -1 := by linarith [show 1 < w.1.re from hw]
          simp [hnot])

/-- Non-constant zero-free holomorphic symbol `φ` on `splitHalfPlanes` equal to `1/2` on
`{Re(z) < -1}` and `2` on `{1 < Re(z)}`. -/
def splitSymbol : HolomorphicMap splitHalfPlanes :=
  ⟨⟨fun z ↦ if z.1.re < -1 then (2⁻¹ : ℂ) else 2, by exact splitSymbolMap.continuous⟩, by
    have hnp_eq : {z : splitHalfPlanes | ¬ z.1.re < -1} =
        {z : splitHalfPlanes | 1 < z.1.re} := by
      ext z; simp only [mem_ofPred_eq, not_lt]
      exact ⟨fun hle ↦ z.2.resolve_left (not_lt.mpr hle), fun hgt ↦ by linarith⟩
    exact clopenHoloMem isOpen_splitHalfPlanes (fun z ↦ z.1.re < -1)
      (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const)
      (hnp_eq.symm ▸ isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val))
      (2⁻¹) 2⟩

/-- Pointwise formula for `splitSymbol`. -/
@[simp, grind =]
lemma splitSymbol_apply (z : splitHalfPlanes) :
    splitSymbol z = if z.1.re < -1 then (2⁻¹ : ℂ) else 2 := rfl

/-- `splitSymbol` is zero-free on `splitHalfPlanes`. -/
lemma splitSymbol_ne_zero (z : splitHalfPlanes) : splitSymbol z ≠ 0 := by
  rw [splitSymbol_apply]; split_ifs <;> norm_num

private lemma not_exp_decay_of_eval_two {U : HolomorphicMap splitHalfPlanes ≃L[ℂ]
    HolomorphicMap splitHalfPlanes} (z₀ : splitHalfPlanes)
    (hU : ∀ f : HolomorphicMap splitHalfPlanes, (U f) z₀ = 2 * f z₀)
    (hdec : ∀ q : Seminorm ℂ (HolomorphicMap splitHalfPlanes), Continuous q →
      ∃ r : Seminorm ℂ (HolomorphicMap splitHalfPlanes), Continuous r ∧
        ∃ c > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
          q ((U ^ n) (holoConst 1)) ≤ c * t ^ n * r (holoConst 1)) : False := by
  let q : Seminorm ℂ (HolomorphicMap splitHalfPlanes) :=
    (ContinuousMap.compactSeminorm ℂ ℂ ({z₀} : Compacts splitHalfPlanes)).comp
      (HolomorphicMap splitHalfPlanes).subtype
  have hq_cont : Continuous q :=
    (ContinuousMap.continuous_compactSeminorm ℂ ℂ {z₀}).comp continuous_subtype_val
  obtain ⟨r, _, c, _, t, ht, hb⟩ := hdec q hq_cont
  have hlim : Tendsto (fun n : ℕ ↦ c * t ^ n * r (holoConst 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (c * r (holoConst 1)) * t ^ n) atTop
        (𝓝 ((c * r (holoConst 1)) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul _
    rw [mul_zero] at h0; exact h0.congr fun _ ↦ by ring
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  have hpow : ∀ n : ℕ, ((U ^ n) (holoConst 1)) z₀ = (2 : ℂ) ^ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', cle_mul_apply, hU, ih, pow_succ']
  have hq_val : q ((U ^ N₀) (holoConst 1)) = (2 : ℝ) ^ N₀ := by
    change ContinuousMap.compactSeminorm ℂ ℂ {z₀} (((U ^ N₀) (holoConst 1)) : C(_, ℂ)) = _
    rw [ContinuousMap.compactSeminorm_singleton]
    change ‖((U ^ N₀) (holoConst 1)) z₀‖ = _; rw [hpow, norm_pow, Complex.norm_ofNat]
  linarith [hb N₀, (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ N₀),
    hN₀ N₀ le_rfl]

/-- On the disconnected open domain `splitHalfPlanes`, the multiplication operator by `splitSymbol`
is hyperbolic, yet `splitSymbol` is non-constant and the operator admits no trivial hyperbolic
splitting. -/
theorem holoMulCLE_splitSymbol_hyperbolic_nontrivial :
    let T := holoMulCLE isOpen_splitHalfPlanes splitSymbol splitSymbol_ne_zero
    IsHyperbolic (T : HolomorphicMap splitHalfPlanes →L[ℂ] HolomorphicMap splitHalfPlanes) ∧
      ¬ HasTrivialHyperbolicSplitting
          (T : HolomorphicMap splitHalfPlanes →L[ℂ] HolomorphicMap splitHalfPlanes) ∧
      ¬ ∃ c : ℂ, ∀ z : splitHalfPlanes, splitSymbol z = c := by
  let T := holoMulCLE isOpen_splitHalfPlanes splitSymbol splitSymbol_ne_zero
  let zL : splitHalfPlanes := ⟨-2, Or.inl (by norm_num)⟩
  let zR : splitHalfPlanes := ⟨2, Or.inr (by norm_num)⟩
  have hzL_val : splitSymbol zL = 2⁻¹ := by rw [splitSymbol_apply]; simp [zL]
  have hzR_val : splitSymbol zR = 2 := by rw [splitSymbol_apply]; simp [zR]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have htfae : (∀ z : splitHalfPlanes, ‖splitSymbol z‖ ≠ 1) ↔
        IsHyperbolic (T : HolomorphicMap splitHalfPlanes →L[ℂ] HolomorphicMap splitHalfPlanes) :=
      (holoMulCLE_tfae isOpen_splitHalfPlanes splitSymbol splitSymbol_ne_zero).out 4 3
        (h₁ := rfl) (h₂ := rfl)
    refine htfae.mp fun z ↦ ?_
    rw [splitSymbol_apply]; split_ifs <;> norm_num
  · rintro ⟨M, N, hMN, htriv⟩
    obtain ⟨hsum, _, _, hdec⟩ := (isHyperbolicSplitting_cle_iff T M N).mp hMN
    let u₁ : HolomorphicMap splitHalfPlanes := holoConst 1
    rcases htriv with rfl | rfl
    · have hu₁_N : u₁ ∈ N := by
        have h := hsum.pM_add_pN u₁
        rw [show hsum.pM u₁ = 0 from hsum.pM_mem u₁, zero_add] at h; exact h ▸ hsum.pN_mem u₁
      exact not_exp_decay_of_eval_two (U := T.symm) zL
        (fun f ↦ by rw [holoMulCLE_symm_apply, hzL_val, inv_inv]) fun q hq ↦
          let ⟨r, hr, c, hc, t, ht, hb⟩ := hdec q hq
          ⟨r, hr, c, hc, t, ht, fun n ↦ (hb n).2 ⟨u₁, hu₁_N⟩⟩
    · have hu₁_M : u₁ ∈ M := by
        have h := hsum.pM_add_pN u₁
        rw [show hsum.pN u₁ = 0 from hsum.pN_mem u₁, add_zero] at h; exact h ▸ hsum.pM_mem u₁
      exact not_exp_decay_of_eval_two (U := T) zR
        (fun f ↦ by rw [holoMulCLE_apply, hzR_val]) fun q hq ↦
          let ⟨r, hr, c, hc, t, ht, hb⟩ := hdec q hq
          ⟨r, hr, c, hc, t, ht, fun n ↦ (hb n).1 ⟨u₁, hu₁_M⟩⟩
  · rintro ⟨c, hc⟩
    have hLR : splitSymbol zL = splitSymbol zR := (hc zL).trans (hc zR).symm
    rw [hzL_val, hzR_val] at hLR; norm_num at hLR

end HolomorphicMultiplication

end Papers.arxiv_2403_02843

end
