module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Arnau, Jose M. Calabuig, Ezgi
   Erdoğan, Enrique A. Sánchez Pérez, "Lattice Lipschitz superposition operators on Banach
   function spaces", arXiv:2406.03895, https://arxiv.org/abs/2406.03895. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.KoetheBochner
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Multiplier
public import Papers.arxiv_2406_03895.LatticeLipschitz

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Multiplier Characterization, Constructive Superposition, and Regularity Counterexamples

Formalization of linear lattice Lipschitz operator characterization, Köthe–Bochner embedding of
pointwise multipliers, constructive superposition from simple `LipZero` approximations, and
non-Lipschitz / discontinuous counterexamples from R. Arnau, J. M. Calabuig, E. Erdoğan, and
E. A. Sánchez Pérez, *Lattice Lipschitz superposition operators on Banach function spaces*
(`main.tex`):

1. **Linear lattice Lipschitz operators and automatic continuity**: every
   `h : MultiplierSpace μ X Y` induces a lattice Lipschitz operator `h.mulOp` with bound
   `ω ↦ |h.val ω|`; conversely, over any Banach function space `X`, an unbundled linear map
   `T : X →ₗ[ℝ] Y` (and hence any `T : X →L[ℝ] Y`) is lattice Lipschitz if and only if
   `T = h.mulLinearMap` (`T = h.mulOp`) for a multiplier `h`, yielding automatic continuity of
   linear lattice Lipschitz maps without finite-measure or `L¹` hypotheses.
2. **Köthe–Bochner embedding of linear multipliers**: linear isometric embedding
   `MultiplierSpace.toLipZeroKoetheBochner` into
   `KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)` with norm element `|h|`
   and `μ`-a.e. agreement between pointwise superposition and `h.mulOp`.
3. **Constructive superposition from simple approximations**: guarded `μ`-a.e. boundedness and
   measurability of `ω ↦ ⨆ n, ‖ψ n ω‖` for `LipZero`-valued simple approximations `ψ n → Φ`
   `μ`-a.e., the supremum class `supBoundAEEqFun`, and the unique lattice Lipschitz superposition
   operator `superpositionOfSimpleApprox : X → Y` when `supBoundAEEqFun` lies in
   `MultiplierSpace μ X Y`.
4. **Non-Lipschitz and discontinuous counterexamples on `([0, 1], dx)`**:
   `sqTruncInvSqrtOp : Lp ℝ 1 μ₀ → Lp ℝ 1 μ₀` (`w ↦ min (f(w)², 1 / √w)`) is lattice Lipschitz with
   bound `2 / √w` on `(0, 1]` yet fails every global metric Lipschitz bound; and
   `clampLpOneToTopOp : Lp ℝ 1 μ₀ → Lp ℝ ∞ μ₀` (`w ↦ max (min (f w) 1) (-1)`) is `1`-lattice
   Lipschitz with strongly measurable constant kernel yet discontinuous at `0`, with trivial
   `MultiplierSpace μ₀ (Lp ℝ 1 μ₀) (Lp ℝ ∞ μ₀)`.

## Main declarations

- `MultiplierSpace.isLatticeLipschitzWith_mulOp`,
  `MultiplierSpace.isLatticeLipschitz_mulOp`,
  `MultiplierSpace.isLatticeLipschitzWith_mulLinearMap`,
  `MultiplierSpace.isLatticeLipschitz_mulLinearMap`.
- `isLatticeLipschitz_linearMap_iff_exists_multiplier`,
  `continuous_of_isLatticeLipschitz_linearMap`,
  `isLatticeLipschitz_clm_iff_exists_multiplier`.
- `MultiplierSpace.toLipZeroKoetheBochner`,
  `MultiplierSpace.coeFn_val_toLipZeroKoetheBochner`,
  `MultiplierSpace.normElement_toLipZeroKoetheBochner`,
  `MultiplierSpace.coeFn_val_toLipZeroKoetheBochner_apply`.
- `ae_bddAbove_norm_simpleFunc_of_ae_tendsto`,
  `ae_iSup_norm_simpleFunc_eq_toReal`,
  `aestronglyMeasurable_iSup_norm_simpleFunc`,
  `aestronglyMeasurable_of_ae_tendsto_simpleFunc`,
  `supBoundAEEqFun`, `ae_norm_le_supBoundAEEqFun`,
  `superpositionOfSimpleApprox`,
  `coeFn_toAEEqFun_superpositionOfSimpleApprox`,
  `existsUnique_superpositionOfSimpleApprox`,
  `isLatticeLipschitzWith_max_val_superpositionOfSimpleApprox`,
  `isLatticeLipschitzWith_norm_superpositionOfSimpleApprox`,
  `isLatticeLipschitz_superpositionOfSimpleApprox`.
- `sqTruncInvSqrtOp`, `coeFn_sqTruncInvSqrtOp`,
  `sqTruncInvSqrtOp_zero`,
  `isLatticeLipschitzWith_sqTruncInvSqrtOp`,
  `isLatticeLipschitz_sqTruncInvSqrtOp`,
  `not_exists_lipschitzWith_sqTruncInvSqrtOp`.
- `clampLipZero`, `stronglyMeasurable_const_clampLipZero`,
  `clampLpOneToTopOp`, `coeFn_clampLpOneToTopOp`,
  `clampLpOneToTopOp_zero`,
  `isLatticeLipschitzWith_one_clampLpOneToTopOp`,
  `isLatticeLipschitz_clampLpOneToTopOp`,
  `not_continuousAt_zero_clampLpOneToTopOp`,
  `not_continuous_clampLpOneToTopOp`,
  `clampLpOneToTopOp_counterexample`.

## Source correspondence

- `\label{proplin}` (`lines 248–312`): `MultiplierSpace.isLatticeLipschitzWith_mulOp`,
  `MultiplierSpace.isLatticeLipschitz_mulOp`,
  `isLatticeLipschitz_linearMap_iff_exists_multiplier`,
  `continuous_of_isLatticeLipschitz_linearMap`,
  `isLatticeLipschitz_clm_iff_exists_multiplier`.
- `lines 363–377`: `MultiplierSpace.toLipZeroKoetheBochner`,
  `MultiplierSpace.coeFn_val_toLipZeroKoetheBochner`,
  `MultiplierSpace.normElement_toLipZeroKoetheBochner`,
  `MultiplierSpace.coeFn_val_toLipZeroKoetheBochner_apply`.
- `\label{lemma:rep}`(ii) (`lines 443–490`): `ae_bddAbove_norm_simpleFunc_of_ae_tendsto`,
  `ae_iSup_norm_simpleFunc_eq_toReal`, `aestronglyMeasurable_iSup_norm_simpleFunc`,
  `supBoundAEEqFun`, `ae_norm_le_supBoundAEEqFun`, `superpositionOfSimpleApprox`,
  `existsUnique_superpositionOfSimpleApprox`,
  `isLatticeLipschitzWith_max_val_superpositionOfSimpleApprox`,
  `isLatticeLipschitzWith_norm_superpositionOfSimpleApprox`,
  `isLatticeLipschitz_superpositionOfSimpleApprox`.
- `lines 1084–1088`: `sqTruncInvSqrtOp`, `coeFn_sqTruncInvSqrtOp`, `sqTruncInvSqrtOp_zero`,
  `isLatticeLipschitzWith_sqTruncInvSqrtOp`, `isLatticeLipschitz_sqTruncInvSqrtOp`,
  `not_exists_lipschitzWith_sqTruncInvSqrtOp`.
- `lines 1091–1095`: `clampLipZero`, `stronglyMeasurable_const_clampLipZero`, `clampLpOneToTopOp`,
  `isLatticeLipschitzWith_one_clampLpOneToTopOp`, `not_continuousAt_zero_clampLpOneToTopOp`,
  `not_continuous_clampLpOneToTopOp`, `clampLpOneToTopOp_counterexample`.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_03895

/-! ### 1. Characterization of Linear Lattice Lipschitz Operators -/

namespace MultiplierSpace

section KoethePair
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

/-- Every continuous multiplication operator `h.mulOp` associated to `h : MultiplierSpace μ X Y` is
lattice Lipschitz with bound function `ω ↦ |h.val ω|`. -/
theorem isLatticeLipschitzWith_mulOp (h : MultiplierSpace μ X Y) :
    IsLatticeLipschitzWith μ (fun ω ↦ |h.val ω|) h.mulOp := by
  rw [isLatticeLipschitzWith_iff]
  refine ⟨fun ω ↦ abs_nonneg (h.val ω), fun f g ↦ ?_⟩
  have hsub : KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp f) -
      KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp g) =
      KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp (f - g)) := by
    rw [← map_sub, ← map_sub]
  filter_upwards [AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp f))
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp g)),
    hsub ▸ h.coeFn_toAEEqFun_mulOp_apply (f - g),
    (map_sub (KoetheFunctionSpace.toAEEqFun (μ := μ)) f g) ▸
      AEEqFun.coeFn_sub (KoetheFunctionSpace.toAEEqFun (μ := μ) f)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g)] with ω h1 h2 h3
  rw [← Pi.sub_apply (KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp f) : Ω → ℝ), ← h1, h2, h3,
    Pi.sub_apply, abs_mul]

/-- Every continuous multiplication operator `h.mulOp` is lattice Lipschitz. -/
theorem isLatticeLipschitz_mulOp (h : MultiplierSpace μ X Y) :
    IsLatticeLipschitz μ h.mulOp := by
  rw [isLatticeLipschitz_def]
  exact ⟨fun ω ↦ |h.val ω|, isLatticeLipschitzWith_mulOp h⟩

/-- Every unbundled linear multiplication operator `h.mulLinearMap` is lattice Lipschitz with bound
function `ω ↦ |h.val ω|`. -/
theorem isLatticeLipschitzWith_mulLinearMap (h : MultiplierSpace μ X Y) :
    IsLatticeLipschitzWith μ (fun ω ↦ |h.val ω|) h.mulLinearMap :=
  (funext h.mulLinearMap_apply).symm ▸ isLatticeLipschitzWith_mulOp h

/-- Every unbundled linear multiplication operator `h.mulLinearMap` is lattice Lipschitz. -/
theorem isLatticeLipschitz_mulLinearMap (h : MultiplierSpace μ X Y) :
    IsLatticeLipschitz μ h.mulLinearMap :=
  (funext h.mulLinearMap_apply).symm ▸ isLatticeLipschitz_mulOp h

end KoethePair
end MultiplierSpace

section LinearCharacterization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

private def approxSimpleFuncReal (g : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  (SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal (max (g ω) 0)) n).map ENNReal.toReal -
    (SimpleFunc.eapprox (fun ω ↦ ENNReal.ofReal (max (-g ω) 0)) n).map ENNReal.toReal

private lemma tendsto_approxSimpleFuncReal {g : Ω → ℝ} (hg : Measurable g) (ω : Ω) :
    Tendsto (fun n ↦ approxSimpleFuncReal g n ω) atTop (nhds (g ω)) := by
  have hp : Measurable fun ω' ↦ ENNReal.ofReal (max (g ω') 0) :=
    (hg.max measurable_const).ennreal_ofReal
  have hn : Measurable fun ω' ↦ ENNReal.ofReal (max (-g ω') 0) :=
    (hg.neg.max measurable_const).ennreal_ofReal
  have h1 : Tendsto (fun n ↦
      ((SimpleFunc.eapprox (fun ω' ↦ ENNReal.ofReal (max (g ω') 0)) n).map ENNReal.toReal) ω)
      atTop (nhds (max (g ω) 0)) := by
    simpa only [SimpleFunc.map_apply, Function.comp_def,
      ENNReal.toReal_ofReal (le_max_right (g ω) 0)] using
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
        (SimpleFunc.tendsto_eapprox hp ω)
  have h2 : Tendsto (fun n ↦
      ((SimpleFunc.eapprox (fun ω' ↦ ENNReal.ofReal (max (-g ω') 0)) n).map ENNReal.toReal) ω)
      atTop (nhds (max (-g ω) 0)) := by
    simpa only [SimpleFunc.map_apply, Function.comp_def,
      ENNReal.toReal_ofReal (le_max_right (-g ω) 0)] using
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
        (SimpleFunc.tendsto_eapprox hn ω)
  have hdiff : max (g ω) 0 - max (-g ω) 0 = g ω := by
    rcases le_total 0 (g ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  exact hdiff ▸ (h1.sub h2)

private lemma ofSimpleFunc_eq_sum_indicatorConst (s : SimpleFunc Ω ℝ) :
    KoetheFunctionSpace.ofSimpleFunc μ X s =
      ∑ r ∈ s.range, KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r := by
  apply KoetheFunctionSpace.ext_ae (μ := μ)
  rw [map_sum]
  filter_upwards [KoetheFunctionSpace.coeFn_toAEEqFun_ofSimpleFunc (μ := μ) (X := X) s,
    AEEqFun.coeFn_fun_finsetSum s.range (fun r ↦ KoetheFunctionSpace.toAEEqFun (μ := μ)
      (KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r)),
    s.range.eventually_all.mpr fun r _ ↦ KoetheFunctionSpace.coeFn_toAEEqFun_indicatorConst
      (μ := μ) (X := X) (s.measurableSet_fiber r) r] with ω hs hsum hterms
  rw [hs, hsum, Finset.sum_congr rfl fun r hr ↦ hterms r hr, Finset.sum_eq_single (s ω)]
  · simp
  · intro r _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
  · intro hnot; exact (hnot (s.mem_range_self ω)).elim

private lemma toAEEqFun_linearMap_ofSimpleFunc {T : X →ₗ[ℝ] Y} (hT : IsLatticeLipschitz μ T)
    (s : SimpleFunc Ω ℝ) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (T (KoetheFunctionSpace.ofSimpleFunc μ X s)) =
      KoetheFunctionSpace.toAEEqFun (μ := μ) (T (KoetheFunctionSpace.constOne μ X)) *
        KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.ofSimpleFunc μ X s) := by
  let h_ae : Ω →ₘ[μ] ℝ :=
    KoetheFunctionSpace.toAEEqFun (μ := μ) (T (KoetheFunctionSpace.constOne μ X))
  have hind (A : Set Ω) (hA : MeasurableSet A) (c : ℝ) :
      (KoetheFunctionSpace.toAEEqFun (μ := μ)
        (T (KoetheFunctionSpace.indicatorConst μ X hA c)) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ h_ae ω * A.indicator (fun _ ↦ c) ω := by
    have heq : T (KoetheFunctionSpace.indicatorConst μ X hA c) =
        c • (KoetheFunctionSpace.indicator (μ := μ) hA) (T (KoetheFunctionSpace.constOne μ X)) := by
      rw [KoetheFunctionSpace.indicatorConst_def, KoetheFunctionSpace.const_def, map_smul, map_smul,
        hT.apply_indicator (map_zero T) hA]
    rw [heq, map_smul]
    filter_upwards [AEEqFun.coeFn_smul c (KoetheFunctionSpace.toAEEqFun (μ := μ)
        ((KoetheFunctionSpace.indicator (μ := μ) hA) (T (KoetheFunctionSpace.constOne μ X)))),
      KoetheFunctionSpace.coeFn_toAEEqFun_indicator (μ := μ) hA
        (T (KoetheFunctionSpace.constOne μ X))] with ω hsm hiω
    rw [hsm, Pi.smul_apply, smul_eq_mul, hiω]
    by_cases hωA : ω ∈ A
    · simp [hωA, h_ae, mul_comm]
    · simp [hωA]
  rw [ofSimpleFunc_eq_sum_indicatorConst (μ := μ) (X := X) s, map_sum, map_sum]
  rw [← ofSimpleFunc_eq_sum_indicatorConst (μ := μ) (X := X) s]
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_fun_finsetSum s.range
      (fun r ↦ KoetheFunctionSpace.toAEEqFun (μ := μ)
        (T (KoetheFunctionSpace.indicatorConst μ X (s.measurableSet_fiber r) r))),
    s.range.eventually_all.mpr (fun r _ ↦ hind (s ⁻¹' {r}) (s.measurableSet_fiber r) r),
    AEEqFun.coeFn_mul h_ae
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.ofSimpleFunc μ X s)),
    KoetheFunctionSpace.coeFn_toAEEqFun_ofSimpleFunc (μ := μ) (X := X) s]
    with ω hsum hterms hmul hsω
  rw [hsum, Finset.sum_congr rfl fun r hr ↦ hterms r hr, ← Finset.mul_sum, hmul, Pi.mul_apply, hsω]
  congr 1
  rw [Finset.sum_eq_single (s ω)]
  · simp
  · intro r _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
  · intro hnot; exact (hnot (s.mem_range_self ω)).elim

/-- **Multiplier characterization of linear lattice Lipschitz operators**: over a Banach function
space `X` and a Köthe function space `Y`, an unbundled linear map `T : X →ₗ[ℝ] Y` is lattice
Lipschitz if and only if `T = h.mulLinearMap` for some `h : MultiplierSpace μ X Y`. -/
theorem isLatticeLipschitz_linearMap_iff_exists_multiplier {T : X →ₗ[ℝ] Y} :
    IsLatticeLipschitz μ T ↔ ∃ h : MultiplierSpace μ X Y, T = h.mulLinearMap := by
  refine ⟨fun hT ↦ ?_, fun ⟨h, hEq⟩ ↦ hEq ▸ MultiplierSpace.isLatticeLipschitz_mulLinearMap h⟩
  let h_ae : Ω →ₘ[μ] ℝ :=
    KoetheFunctionSpace.toAEEqFun (μ := μ) (T (KoetheFunctionSpace.constOne μ X))
  obtain ⟨K, hK_lip⟩ := isLatticeLipschitz_def μ T ▸ hT
  obtain ⟨-, hK⟩ := (isLatticeLipschitzWith_iff μ).mp hK_lip
  have hTf (f : X) : KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) =
      h_ae * KoetheFunctionSpace.toAEEqFun (μ := μ) f := by
    let g : Ω → ℝ := KoetheFunctionSpace.toAEEqFun (μ := μ) f
    let s : ℕ → SimpleFunc Ω ℝ := approxSimpleFuncReal g
    have hs_eval (n : ℕ) :
        (KoetheFunctionSpace.toAEEqFun (μ := μ)
          (T (KoetheFunctionSpace.ofSimpleFunc μ X (s n))) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ h_ae ω * s n ω := by
      rw [toAEEqFun_linearMap_ofSimpleFunc hT (s n)]
      filter_upwards [AEEqFun.coeFn_mul h_ae
          (KoetheFunctionSpace.toAEEqFun (μ := μ) (KoetheFunctionSpace.ofSimpleFunc μ X (s n))),
        KoetheFunctionSpace.coeFn_toAEEqFun_ofSimpleFunc (μ := μ) (X := X) (s n)]
        with ω hmul hsω
      rw [hmul, Pi.mul_apply, hsω]
    apply AEEqFun.ext
    filter_upwards [ae_all_iff.mpr fun n ↦ hK f (KoetheFunctionSpace.ofSimpleFunc μ X (s n)),
      ae_all_iff.mpr hs_eval,
      ae_all_iff.mpr fun n ↦
        KoetheFunctionSpace.coeFn_toAEEqFun_ofSimpleFunc (μ := μ) (X := X) (s n),
      AEEqFun.coeFn_mul h_ae (KoetheFunctionSpace.toAEEqFun (μ := μ) f)]
      with ω hlipω hevalω hsω hmulω
    have hstep (n : ℕ) : |KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) ω - h_ae ω * s n ω| ≤
        K ω * |g ω - s n ω| := by
      simpa only [hevalω n, hsω n] using hlipω n
    have hlim_s : Tendsto (fun n ↦ s n ω) atTop (nhds (g ω)) :=
      tendsto_approxSimpleFuncReal (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable ω
    have hlim_lhs : Tendsto
        (fun n ↦ |KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) ω - h_ae ω * s n ω|) atTop
        (nhds |KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) ω - h_ae ω * g ω|) :=
      (tendsto_const_nhds.sub (hlim_s.const_mul (h_ae ω))).abs
    have hlim_rhs : Tendsto (fun n ↦ K ω * |g ω - s n ω|) atTop (nhds 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using
        (((tendsto_const_nhds (x := g ω)).sub hlim_s).abs.const_mul (K ω))
    have hle0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)
    rw [hmulω, Pi.mul_apply, sub_eq_zero.mp (abs_nonpos_iff.mp hle0)]
  let h : MultiplierSpace μ X Y := ⟨h_ae, fun f ↦ ⟨T f, hTf f⟩⟩
  refine ⟨h, LinearMap.ext fun f ↦ KoetheFunctionSpace.ext (μ := μ) ?_⟩
  rw [hTf f, h.toAEEqFun_mulLinearMap_apply]

/-- **Automatic continuity of linear lattice Lipschitz operators**: every unbundled linear map
`T : X →ₗ[ℝ] Y` from a Banach function space `X` into a Köthe function space `Y` that is lattice
Lipschitz is automatically continuous. -/
theorem continuous_of_isLatticeLipschitz_linearMap {T : X →ₗ[ℝ] Y}
    (hT : IsLatticeLipschitz μ T) : Continuous T := by
  obtain ⟨h, rfl⟩ := isLatticeLipschitz_linearMap_iff_exists_multiplier.mp hT
  exact (funext h.mulLinearMap_apply).symm ▸ h.mulOp.continuous

/-- **Multiplier characterization of continuous linear lattice Lipschitz operators**: over a Banach
function space `X` and a Köthe function space `Y`, a continuous linear operator `T : X →L[ℝ] Y` is
lattice Lipschitz if and only if `T = h.mulOp` for some `h : MultiplierSpace μ X Y`. -/
theorem isLatticeLipschitz_clm_iff_exists_multiplier {T : X →L[ℝ] Y} :
    IsLatticeLipschitz μ T ↔ ∃ h : MultiplierSpace μ X Y, T = h.mulOp := by
  change IsLatticeLipschitz μ (T : X →ₗ[ℝ] Y) ↔ ∃ h : MultiplierSpace μ X Y, T = h.mulOp
  rw [isLatticeLipschitz_linearMap_iff_exists_multiplier]
  refine ⟨fun ⟨h, hEq⟩ ↦ ⟨h, ContinuousLinearMap.ext fun f ↦ ?_⟩,
    fun ⟨h, hEq⟩ ↦ ⟨h, LinearMap.ext fun f ↦ ?_⟩⟩
  · exact (DFunLike.congr_fun hEq f).trans (h.mulLinearMap_apply f)
  · exact (DFunLike.congr_fun hEq f).trans (h.mulLinearMap_apply f).symm

end LinearCharacterization

/-! ### 2. Isometric Embedding of Multipliers into `KoetheBochner` over `LipZero ℝ 0` -/

namespace MultiplierSpace
open MeasureTheory.MultiplierSpace

section LipZeroKoetheBochner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

private lemma toAEEqFun_abs_eq_normProfile_linearEmbed (h : MultiplierSpace μ X Y) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) |h| =
      AEEqFun.normProfile (AEEqFun.comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous h.val) := by
  rw [toAEEqFun_eq_val, val_abs]
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_abs h.val,
    AEEqFun.coeFn_normProfile (AEEqFun.comp OptimalTransport.LipZero.linearEmbed
      OptimalTransport.LipZero.linearEmbed.continuous h.val),
    AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
      OptimalTransport.LipZero.linearEmbed.continuous h.val] with ω habs hnp hcomp
  rw [habs, hnp, hcomp, Function.comp_apply, OptimalTransport.LipZero.norm_linearEmbed]

/-- Canonical linear isometric embedding of `MultiplierSpace μ X Y` into the Köthe–Bochner space
`KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0)` sending `h` to
`ω ↦ (x ↦ h(ω) * x)`. -/
def toLipZeroKoetheBochner : MultiplierSpace μ X Y →ₗᵢ[ℝ]
    KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0) where
  toFun h := ⟨AEEqFun.comp OptimalTransport.LipZero.linearEmbed
    OptimalTransport.LipZero.linearEmbed.continuous h.val,
    ⟨|h|, toAEEqFun_abs_eq_normProfile_linearEmbed h⟩⟩
  map_add' h₁ h₂ := KoetheBochner.ext_ae <| by
    rw [KoetheBochner.val_add]
    filter_upwards [AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous (h₁ + h₂).val,
      AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous h₁.val,
      AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous h₂.val,
      val_add h₁ h₂ ▸ AEEqFun.coeFn_add h₁.val h₂.val,
      AEEqFun.coeFn_add
        (AEEqFun.comp OptimalTransport.LipZero.linearEmbed
          OptimalTransport.LipZero.linearEmbed.continuous h₁.val)
        (AEEqFun.comp OptimalTransport.LipZero.linearEmbed
          OptimalTransport.LipZero.linearEmbed.continuous h₂.val)] with ω hc12 hc1 hc2 ha1 ha2
    rw [hc12, Function.comp_apply, ha1, Pi.add_apply, map_add, ha2, Pi.add_apply, hc1, hc2,
      Function.comp_apply, Function.comp_apply]
  map_smul' c h := KoetheBochner.ext_ae <| by
    rw [RingHom.id_apply, KoetheBochner.val_smul]
    filter_upwards [AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous (c • h).val,
      AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous h.val,
      val_smul c h ▸ AEEqFun.coeFn_smul c h.val,
      AEEqFun.coeFn_smul c (AEEqFun.comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous h.val)] with ω hcs hc hs1 hs2
    rw [hcs, Function.comp_apply, hs1, Pi.smul_apply,
      OptimalTransport.LipZero.linearEmbed.map_smul, hs2, Pi.smul_apply, hc, Function.comp_apply]
  norm_map' h := by
    let Φ : KoetheBochner μ (MultiplierSpace μ X Y) (OptimalTransport.LipZero ℝ 0) :=
      ⟨AEEqFun.comp OptimalTransport.LipZero.linearEmbed
        OptimalTransport.LipZero.linearEmbed.continuous h.val,
        ⟨|h|, toAEEqFun_abs_eq_normProfile_linearEmbed h⟩⟩
    have hne : Φ.normElement = |h| := KoetheFunctionSpace.ext (μ := μ)
      (Φ.toAEEqFun_normElement.trans (toAEEqFun_abs_eq_normProfile_linearEmbed h).symm)
    change ‖Φ‖ = ‖h‖
    rw [KoetheBochner.norm_def, hne, norm_def, norm_def, norm_abs_mulOp]

@[simp, grind =]
theorem val_toLipZeroKoetheBochner (h : MultiplierSpace μ X Y) :
    (toLipZeroKoetheBochner h).val = AEEqFun.comp OptimalTransport.LipZero.linearEmbed
      OptimalTransport.LipZero.linearEmbed.continuous h.val := by
  rfl

/-- Almost-everywhere representative of `(toLipZeroKoetheBochner h).val`. -/
theorem coeFn_val_toLipZeroKoetheBochner (h : MultiplierSpace μ X Y) :
    ((toLipZeroKoetheBochner h).val : Ω → OptimalTransport.LipZero ℝ 0) =ᵐ[μ]
      fun ω ↦ OptimalTransport.LipZero.linearEmbed (h.val ω) :=
  AEEqFun.coeFn_comp OptimalTransport.LipZero.linearEmbed
    OptimalTransport.LipZero.linearEmbed.continuous h.val

/-- The Köthe–Bochner norm element of `toLipZeroKoetheBochner h` is `|h|`. -/
@[simp, grind =]
theorem normElement_toLipZeroKoetheBochner (h : MultiplierSpace μ X Y) :
    (toLipZeroKoetheBochner h).normElement = |h| :=
  KoetheFunctionSpace.ext (μ := μ) <|
    (toLipZeroKoetheBochner h).toAEEqFun_normElement.trans
      (toAEEqFun_abs_eq_normProfile_linearEmbed h).symm

/-- Pointwise superposition by `(toLipZeroKoetheBochner h).val` agrees `μ`-almost everywhere with
the multiplication operator `h.mulOp`. -/
theorem coeFn_val_toLipZeroKoetheBochner_apply (h : MultiplierSpace μ X Y) (f : X) :
    (fun ω ↦ (toLipZeroKoetheBochner h).val ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) =ᵐ[μ]
      KoetheFunctionSpace.toAEEqFun (μ := μ) (h.mulOp f) := by
  filter_upwards [coeFn_val_toLipZeroKoetheBochner h, h.coeFn_toAEEqFun_mulOp_apply f]
    with ω hval hmul
  rw [hval, OptimalTransport.LipZero.linearEmbed_apply, hmul]

end LipZeroKoetheBochner
end MultiplierSpace

/-! ### 3. Constructive Superposition Operators from Simple `LipZero` Approximations -/

section ConstructiveSuperposition
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Φ : Ω → OptimalTransport.LipZero ℝ 0} {ψ : ℕ → SimpleFunc Ω (OptimalTransport.LipZero ℝ 0)}

/-- If a sequence `ψ` of `LipZero ℝ 0`-valued simple functions converges `μ`-almost everywhere to
`Φ`, then the pointwise norm sequence `n ↦ ‖ψ n ω‖` is bounded above `μ`-almost everywhere. -/
theorem ae_bddAbove_norm_simpleFunc_of_ae_tendsto
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ‖ψ n ω‖) :=
  hlim.mono fun _ hω ↦ hω.norm.bddAbove_range

/-- Under `μ`-almost-everywhere convergence of `ψ n` to `Φ`, the conditional real supremum
`⨆ n : ℕ, ‖ψ n ω‖` agrees `μ`-almost everywhere with `(⨆ n : ℕ, ENNReal.ofReal ‖ψ n ω‖).toReal`. -/
theorem ae_iSup_norm_simpleFunc_eq_toReal
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    (fun ω ↦ ⨆ n : ℕ, ‖ψ n ω‖) =ᵐ[μ] fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal ‖ψ n ω‖).toReal := by
  filter_upwards [ae_bddAbove_norm_simpleFunc_of_ae_tendsto hlim] with ω hbdd
  obtain ⟨C, hC⟩ := hbdd
  have hS_nn : 0 ≤ ⨆ n : ℕ, ‖ψ n ω‖ := (norm_nonneg (ψ 0 ω)).trans (le_ciSup ⟨C, hC⟩ 0)
  have htop : (⨆ n : ℕ, ENNReal.ofReal ‖ψ n ω‖) ≠ ∞ :=
    ((iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hC (Set.mem_range_self n))).trans_lt
      ENNReal.ofReal_lt_top).ne
  refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
  · have hle := ENNReal.toReal_mono htop (le_iSup (fun k : ℕ ↦ ENNReal.ofReal ‖ψ k ω‖) n)
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  · have hle : (⨆ n : ℕ, ENNReal.ofReal ‖ψ n ω‖) ≤ ENNReal.ofReal (⨆ n : ℕ, ‖ψ n ω‖) :=
      iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup ⟨C, hC⟩ n)
    simpa only [ENNReal.toReal_ofReal hS_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Pointwise countable supremum of Lipschitz norms `ω ↦ ⨆ n : ℕ, ‖ψ n ω‖` of a `μ`-almost
everywhere convergent sequence of `LipZero ℝ 0`-valued simple functions is `μ`-almost-everywhere
strongly measurable. -/
theorem aestronglyMeasurable_iSup_norm_simpleFunc
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    AEStronglyMeasurable (fun ω ↦ ⨆ n : ℕ, ‖ψ n ω‖) μ :=
  (Measurable.iSup fun n ↦
    ((ψ n).map norm).measurable.ennreal_ofReal).ennreal_toReal.aestronglyMeasurable.congr
      (ae_iSup_norm_simpleFunc_eq_toReal hlim).symm

/-- Almost-everywhere convergence of a sequence of `LipZero ℝ 0`-valued simple functions implies
`μ`-almost-everywhere strong measurability of the limit map `Φ`. -/
theorem aestronglyMeasurable_of_ae_tendsto_simpleFunc
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    AEStronglyMeasurable Φ μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (ψ n).aestronglyMeasurable) hlim

/-- The `L⁰(μ)` supremum-bound class `ω ↦ ⨆ n : ℕ, ‖ψ n ω‖` associated to a sequence of
`LipZero ℝ 0`-valued simple functions converging `μ`-almost everywhere to `Φ`. -/
def supBoundAEEqFun (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (fun ω ↦ ⨆ n : ℕ, ‖ψ n ω‖) (aestronglyMeasurable_iSup_norm_simpleFunc hlim)

theorem supBoundAEEqFun_def (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    supBoundAEEqFun hlim =
      AEEqFun.mk (fun ω ↦ ⨆ n : ℕ, ‖ψ n ω‖) (aestronglyMeasurable_iSup_norm_simpleFunc hlim) := by
  rfl

/-- Representative characterization of `supBoundAEEqFun hlim`. -/
theorem coeFn_supBoundAEEqFun (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    (supBoundAEEqFun hlim : Ω → ℝ) =ᵐ[μ] fun ω ↦ ⨆ n : ℕ, ‖ψ n ω‖ :=
  AEEqFun.coeFn_mk _ _

/-- The `L⁰(μ)` supremum bound `supBoundAEEqFun hlim` is nonnegative. -/
theorem supBoundAEEqFun_nonneg (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    0 ≤ supBoundAEEqFun hlim := by
  rw [← AEEqFun.coeFn_le]
  filter_upwards [(AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0),
    coeFn_supBoundAEEqFun hlim, ae_bddAbove_norm_simpleFunc_of_ae_tendsto hlim]
    with ω h0 hmk hbdd
  rw [h0, Pi.zero_apply, hmk]; exact (norm_nonneg (ψ 0 ω)).trans (le_ciSup hbdd 0)

/-- The pointwise Lipschitz norm `‖Φ ω‖` of the limit map `Φ` is bounded `μ`-almost everywhere by
`supBoundAEEqFun hlim ω`. -/
theorem ae_norm_le_supBoundAEEqFun (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω))) :
    ∀ᵐ ω ∂μ, ‖Φ ω‖ ≤ supBoundAEEqFun hlim ω := by
  filter_upwards [hlim, ae_bddAbove_norm_simpleFunc_of_ae_tendsto hlim, coeFn_supBoundAEEqFun hlim]
    with ω hω hbdd hmk
  rw [hmk]; exact le_of_tendsto hω.norm (Eventually.of_forall fun n ↦ le_ciSup hbdd n)

section OperatorConstruction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [Lattice Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [KoetheFunctionSpace μ Y]

private lemma superpositionL0_abs_le_mulOp
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) (f : X) :
    |superpositionL0 μ X Φ
        (aemeasurable_eval_of_aestronglyMeasurable
          (aestronglyMeasurable_of_ae_tendsto_simpleFunc hlim)) f| ≤
      |KoetheFunctionSpace.toAEEqFun (μ := μ) (hsup.mulOp f)| := by
  let hΦm := aemeasurable_eval_of_aestronglyMeasurable
    (aestronglyMeasurable_of_ae_tendsto_simpleFunc hlim)
  rw [← AEEqFun.coeFn_le]
  filter_upwards [AEEqFun.coeFn_abs (superpositionL0 μ X Φ hΦm f),
    coeFn_superpositionL0 μ X Φ hΦm f, ae_norm_le_supBoundAEEqFun hlim,
    AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) (hsup.mulOp f)),
    hsup.coeFn_toAEEqFun_mulOp_apply f] with ω ha1 hsup_f hle ha2 hmul
  rw [ha1, hsup_f, ha2, hmul, abs_mul]
  have h1 : |Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)| ≤
      ‖Φ ω‖ * |KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| := by
    simpa only [OptimalTransport.LipZero.norm_def, Real.dist_eq, sub_zero] using
      OptimalTransport.LipZero.abs_apply_le_lipschitzConst_mul_dist (Φ ω)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)
  have h2 : ‖Φ ω‖ ≤ |hsup.val ω| := hhsup ▸ hle.trans (le_abs_self _)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- Constructive superposition operator `T_Φ : X → Y` induced by a `LipZero ℝ 0`-valued map `Φ`
approximated `μ`-almost everywhere by simple functions `ψ n` whose pointwise Lipschitz-norm supremum
`supBoundAEEqFun hlim` belongs to `MultiplierSpace μ X Y`. -/
def superpositionOfSimpleApprox (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) (f : X) : Y :=
  KoetheFunctionSpace.ofAbsLe (superpositionL0_abs_le_mulOp hlim hsup hhsup f)

@[simp, grind =]
theorem toAEEqFun_superpositionOfSimpleApprox
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) (f : X) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (superpositionOfSimpleApprox hlim hsup hhsup f) =
      superpositionL0 μ X Φ
        (aemeasurable_eval_of_aestronglyMeasurable
          (aestronglyMeasurable_of_ae_tendsto_simpleFunc hlim)) f :=
  KoetheFunctionSpace.toAEEqFun_ofAbsLe (superpositionL0_abs_le_mulOp hlim hsup hhsup f)

/-- Almost-everywhere evaluation of `superpositionOfSimpleApprox hlim hsup hhsup f`. -/
theorem coeFn_toAEEqFun_superpositionOfSimpleApprox
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) (f : X) :
    (KoetheFunctionSpace.toAEEqFun (μ := μ)
      (superpositionOfSimpleApprox hlim hsup hhsup f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) := by
  rw [toAEEqFun_superpositionOfSimpleApprox]; exact coeFn_superpositionL0 μ X Φ _ f

/-- `superpositionOfSimpleApprox` maps `0` to `0`. -/
@[simp, grind =]
theorem superpositionOfSimpleApprox_zero
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) :
    superpositionOfSimpleApprox hlim hsup hhsup 0 = 0 := by
  apply KoetheFunctionSpace.ext (μ := μ)
  rw [toAEEqFun_superpositionOfSimpleApprox, superpositionL0_zero, map_zero]

/-- Any operator `T : X → Y` agreeing `μ`-almost everywhere with `ω ↦ Φ ω (toAEEqFun f ω)` equals
`superpositionOfSimpleApprox hlim hsup hhsup`. -/
theorem eq_superpositionOfSimpleApprox (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim)
    {T : X → Y} (hT : ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω)) :
    T = superpositionOfSimpleApprox hlim hsup hhsup :=
  funext fun f ↦ KoetheFunctionSpace.ext_ae (μ := μ) <|
    (hT f).trans (coeFn_toAEEqFun_superpositionOfSimpleApprox hlim hsup hhsup f).symm

/-- Existence and uniqueness of the superposition operator `T_Φ : X → Y` when `supBoundAEEqFun hlim`
belongs to `MultiplierSpace μ X Y`. -/
theorem existsUnique_superpositionOfSimpleApprox
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) :
    ∃! T : X → Y, ∀ f : X, (KoetheFunctionSpace.toAEEqFun (μ := μ) (T f) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ Φ ω (KoetheFunctionSpace.toAEEqFun (μ := μ) f ω) :=
  ⟨superpositionOfSimpleApprox hlim hsup hhsup,
    coeFn_toAEEqFun_superpositionOfSimpleApprox hlim hsup hhsup,
    fun _ hT ↦ eq_superpositionOfSimpleApprox hlim hsup hhsup hT⟩

/-- `superpositionOfSimpleApprox hlim hsup hhsup` is lattice Lipschitz with bound `ω ↦ ‖Φ ω‖`. -/
theorem isLatticeLipschitzWith_norm_superpositionOfSimpleApprox
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) :
    IsLatticeLipschitzWith μ (fun ω ↦ ‖Φ ω‖) (superpositionOfSimpleApprox hlim hsup hhsup) := by
  rw [isLatticeLipschitzWith_iff_comp_toAEEqFun, Function.comp_def,
    funext (toAEEqFun_superpositionOfSimpleApprox hlim hsup hhsup)]
  exact isLatticeLipschitzL0With_superpositionL0 μ X Φ _

/-- `superpositionOfSimpleApprox hlim hsup hhsup` is lattice Lipschitz with multiplier bound
`ω ↦ max (hsup.val ω) 0`. -/
theorem isLatticeLipschitzWith_max_val_superpositionOfSimpleApprox
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) :
    IsLatticeLipschitzWith μ (fun ω ↦ max (hsup.val ω) 0)
      (superpositionOfSimpleApprox hlim hsup hhsup) := by
  obtain ⟨-, hfg⟩ := (isLatticeLipschitzWith_iff μ).mp
    (isLatticeLipschitzWith_norm_superpositionOfSimpleApprox hlim hsup hhsup)
  rw [isLatticeLipschitzWith_iff]
  refine ⟨fun _ ↦ le_max_right _ _, fun f g ↦ ?_⟩
  filter_upwards [hfg f g, ae_norm_le_supBoundAEEqFun hlim] with ω hω hle
  exact hω.trans (mul_le_mul_of_nonneg_right (hhsup ▸ hle.trans (le_max_left _ _)) (abs_nonneg _))

/-- `superpositionOfSimpleApprox hlim hsup hhsup` is a lattice Lipschitz operator `X → Y`. -/
theorem isLatticeLipschitz_superpositionOfSimpleApprox
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ψ n ω) atTop (nhds (Φ ω)))
    (hsup : MultiplierSpace μ X Y) (hhsup : hsup.val = supBoundAEEqFun hlim) :
    IsLatticeLipschitz μ (superpositionOfSimpleApprox hlim hsup hhsup) := by
  rw [isLatticeLipschitz_def]
  exact ⟨fun ω ↦ ‖Φ ω‖, isLatticeLipschitzWith_norm_superpositionOfSimpleApprox hlim hsup hhsup⟩

end OperatorConstruction
end ConstructiveSuperposition

/-! ### 4. Non-Lipschitz and Discontinuous Lattice Lipschitz Counterexamples on `[0, 1]` -/

section Counterexamples

/-! #### 4.1 Non-Lipschitz Lattice Lipschitz Operator `f ↦ min (f², 1 / √·)` on `L¹[0, 1]` -/

private lemma memLp_one_invSqrt_Icc :
    MemLp (fun w : ℝ ↦ if 0 < w then 1 / Real.sqrt w else 0) 1
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hint_rpow : Integrable (fun w : ℝ ↦ w ^ (-(1 / 2 : ℝ))) μ₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one' ℝ)).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        (a := 0) (b := 1))
  have hzero : ∀ᵐ w ∂μ₀, w ≠ 0 := by
    rw [ae_iff, show {w : ℝ | ¬ w ≠ 0} = {0} by ext; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
  have hae : (fun w : ℝ ↦ w ^ (-(1 / 2 : ℝ))) =ᵐ[μ₀]
      fun w : ℝ ↦ if 0 < w then 1 / Real.sqrt w else 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hzero] with w hw hw0
    have hw_pos : 0 < w := lt_of_le_of_ne hw.1 hw0.symm
    simp only [hw_pos, ↓reduceIte]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hw_pos.le, one_div, one_div]
  exact memLp_one_iff_integrable.mpr (hint_rpow.congr hae)

private lemma memLp_one_sqTruncInvSqrt
    (f : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp (fun w : ℝ ↦ if 0 < w then min ((f w) ^ 2) (1 / Real.sqrt w) else 0) 1
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have heq : (fun w : ℝ ↦ if 0 < w then min ((f w) ^ 2) (1 / Real.sqrt w) else 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun w ↦ min ((f w) ^ 2) (1 / Real.sqrt w)) := by
    funext w; by_cases hw : 0 < w <;> simp [hw]
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ ↦ if 0 < w then min ((f w) ^ 2) (1 / Real.sqrt w) else 0)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [heq]
    exact (AEStronglyMeasurable.inf ((Lp.aestronglyMeasurable f).pow 2)
      (measurable_const.div
        Real.continuous_sqrt.measurable).aestronglyMeasurable).indicator measurableSet_Ioi
  refine memLp_one_invSqrt_Icc.mono' hmeas (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : 0 < w
  · have hnn : 0 ≤ min ((f w) ^ 2) (1 / Real.sqrt w) := le_min (sq_nonneg _) (by positivity)
    simp only [hw, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_right _ _
  · simp [hw]

/-- Nonlinear operator `T(f)(w) = min (f(w)², 1 / √w)` on `L¹([0, 1])` witnessing that a lattice
Lipschitz operator between Banach function spaces need not be globally Lipschitz. -/
def sqTruncInvSqrtOp
    (f : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_one_sqTruncInvSqrt f).toLp
    (fun w : ℝ ↦ if 0 < w then min ((f w) ^ 2) (1 / Real.sqrt w) else 0)

/-- Almost-everywhere evaluation of `sqTruncInvSqrtOp f` on `([0, 1], dx)`. -/
theorem coeFn_sqTruncInvSqrtOp
    (f : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    (sqTruncInvSqrtOp f : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)]
      fun w : ℝ ↦ if 0 < w then min ((f w) ^ 2) (1 / Real.sqrt w) else 0 :=
  (memLp_one_sqTruncInvSqrt f).coeFn_toLp

/-- `sqTruncInvSqrtOp` maps `0` to `0`. -/
@[simp, grind =]
theorem sqTruncInvSqrtOp_zero : sqTruncInvSqrtOp 0 = 0 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  apply Lp.ext
  filter_upwards [coeFn_sqTruncInvSqrtOp 0, Lp.coeFn_zero ℝ 1 μ₀] with w hw h0
  rw [hw, h0, Pi.zero_apply]
  by_cases hpos : 0 < w
  · simp only [hpos, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact min_eq_left (by positivity)
  · simp [hpos]

private lemma abs_min_const_sub_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [hac, hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · simp [hca, hcb]

private lemma abs_min_sq_inv_sqrt_sub_le {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) (x y : ℝ) :
    |min (x ^ 2) (1 / Real.sqrt w) - min (y ^ 2) (1 / Real.sqrt w)| ≤
      (2 / Real.sqrt w) * |x - y| := by
  let s : ℝ := Real.sqrt w
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw.1
  have hs_le_one : s ≤ 1 := Real.sqrt_le_one.mpr hw.2
  let r : ℝ := 1 / Real.sqrt s
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 = 1 / s := by dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt hs_pos.le]
  have hmin_sq (t : ℝ) (ht : 0 ≤ t) : min (t ^ 2) (r ^ 2) = (min t r) ^ 2 := by
    rcases le_total t r with htr | hrt
    · rw [min_eq_left htr, min_eq_left (pow_le_pow_left₀ ht htr 2)]
    · rw [min_eq_right hrt, min_eq_right (pow_le_pow_left₀ hr_nn hrt 2)]
  have hx_eq : min (x ^ 2) (1 / Real.sqrt w) = (min |x| r) ^ 2 := by
    rw [← sq_abs x, ← hr_sq]; exact hmin_sq |x| (abs_nonneg x)
  have hy_eq : min (y ^ 2) (1 / Real.sqrt w) = (min |y| r) ^ 2 := by
    rw [← sq_abs y, ← hr_sq]; exact hmin_sq |y| (abs_nonneg y)
  let u : ℝ := min |x| r
  let v : ℝ := min |y| r
  have hu_nn : 0 ≤ u := le_min (abs_nonneg x) hr_nn
  have hv_nn : 0 ≤ v := le_min (abs_nonneg y) hr_nn
  have huv_sum : u + v ≤ 2 * r := by linarith [min_le_right |x| r, min_le_right |y| r]
  have huv_diff : |u - v| ≤ |x - y| :=
    (abs_min_const_sub_le |x| |y| r).trans (abs_abs_sub_abs_le x y)
  have hs_le_sqrt : s ≤ Real.sqrt s := by
    have hsq : s ^ 2 ≤ s := by nlinarith
    simpa only [Real.sqrt_sq hs_pos.le] using Real.sqrt_le_sqrt hsq
  have hr_le : 2 * r ≤ 2 / s := by
    dsimp only [r]
    calc 2 * (1 / Real.sqrt s)
        ≤ 2 * (1 / s) := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hs_pos hs_le_sqrt) (by norm_num)
      _ = 2 / s := mul_one_div 2 s
  calc |min (x ^ 2) (1 / Real.sqrt w) - min (y ^ 2) (1 / Real.sqrt w)|
      = |(u + v) * (u - v)| := by rw [hx_eq, hy_eq, show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring]
    _ = (u + v) * |u - v| := by rw [abs_mul, abs_of_nonneg (add_nonneg hu_nn hv_nn)]
    _ ≤ (2 * r) * |x - y| := mul_le_mul huv_sum huv_diff (abs_nonneg _) (by positivity)
    _ ≤ (2 / Real.sqrt w) * |x - y| := mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)

/-- `sqTruncInvSqrtOp` is lattice Lipschitz on `L¹([0, 1])` with bound `2 / √w` on `(0, 1]`. -/
theorem isLatticeLipschitzWith_sqTruncInvSqrtOp :
    IsLatticeLipschitzWith ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (fun w : ℝ ↦ if w ∈ Set.Ioc (0 : ℝ) 1 then 2 / Real.sqrt w else 0) sqTruncInvSqrtOp := by
  rw [isLatticeLipschitzWith_iff]
  refine ⟨fun w ↦ by split_ifs <;> positivity, fun f g ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, coeFn_sqTruncInvSqrtOp f,
    coeFn_sqTruncInvSqrtOp g] with w hw hfw hgw
  rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp,
    KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, hfw, hgw]
  by_cases hw_pos : 0 < w
  · have hw_ioc : w ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw_pos, hw.2⟩
    simp only [hw_pos, hw_ioc, ↓reduceIte]
    exact abs_min_sq_inv_sqrt_sub_le hw_ioc (f w) (g w)
  · simp [hw_pos, Set.mem_Ioc]

/-- `sqTruncInvSqrtOp` is lattice Lipschitz on `L¹([0, 1])`. -/
theorem isLatticeLipschitz_sqTruncInvSqrtOp :
    IsLatticeLipschitz ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) sqTruncInvSqrtOp := by
  rw [isLatticeLipschitz_def]
  exact ⟨_, isLatticeLipschitzWith_sqTruncInvSqrtOp⟩

/-- `sqTruncInvSqrtOp` is not globally Lipschitz with any constant `K : ℝ≥0` on `L¹([0, 1])`. -/
theorem not_exists_lipschitzWith_sqTruncInvSqrtOp :
    ¬ ∃ K : ℝ≥0, LipschitzWith K sqTruncInvSqrtOp := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  rintro ⟨K, hK⟩
  let n : ℕ := ⌊(K : ℝ)⌋₊ + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hK_lt : (K : ℝ) < (n : ℝ) := by
    have heq : (n : ℝ) = (⌊(K : ℝ)⌋₊ : ℝ) + 1 := by dsimp only [n]; push_cast; rfl
    linarith [Nat.lt_floor_add_one (K : ℝ)]
  let a : ℝ := 1 / (n : ℝ) ^ 4
  have ha_pos : 0 < a := by positivity
  have ha_le_one : a ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hn1) (by positivity)
  have hA_meas : MeasurableSet (Set.Icc (0 : ℝ) a) := measurableSet_Icc
  have hμA_top : μ₀ (Set.Icc (0 : ℝ) a) ≠ ∞ := (measure_lt_top μ₀ _).ne
  have hμA_real : μ₀.real (Set.Icc (0 : ℝ) a) = a := by
    rw [measureReal_def, Measure.restrict_apply hA_meas,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ha_le_one), Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal ha_pos.le]
  let f : Lp ℝ 1 μ₀ := indicatorConstLp 1 hA_meas hμA_top (n : ℝ)
  let g : Lp ℝ 1 μ₀ := indicatorConstLp 1 hA_meas hμA_top ((n : ℝ) ^ 2)
  have hzero : ∀ᵐ w ∂μ₀, w ≠ 0 := by
    rw [ae_iff, show {w : ℝ | ¬ w ≠ 0} = {0} by ext; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton) bot_le
  have hTf_eq : sqTruncInvSqrtOp f = g := by
    apply Lp.ext
    filter_upwards [coeFn_sqTruncInvSqrtOp f,
      indicatorConstLp_coeFn (p := 1) (hs := hA_meas) (hμs := hμA_top) (c := (n : ℝ)),
      indicatorConstLp_coeFn (p := 1) (hs := hA_meas) (hμs := hμA_top) (c := (n : ℝ) ^ 2),
      hzero] with w hTw hfw hgw hw0
    rw [hTw, hfw, hgw]
    by_cases hwA : w ∈ Set.Icc (0 : ℝ) a
    · have hw_pos : 0 < w := lt_of_le_of_ne hwA.1 hw0.symm
      have hsqrt_le : Real.sqrt w ≤ 1 / (n : ℝ) ^ 2 := calc
        Real.sqrt w ≤ Real.sqrt a := Real.sqrt_le_sqrt hwA.2
        _ = 1 / (n : ℝ) ^ 2 := by
          have hsq : (1 / (n : ℝ) ^ 2) ^ 2 = a := by dsimp only [a]; ring
          rw [← hsq, Real.sqrt_sq (by positivity)]
      have hnsq_le : (n : ℝ) ^ 2 ≤ 1 / Real.sqrt w := by
        have hdiv := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hw_pos) hsqrt_le
        rwa [one_div_one_div] at hdiv
      rw [Set.indicator_of_mem hwA, Set.indicator_of_mem hwA]
      simp only [hw_pos, ↓reduceIte]
      exact min_eq_left hnsq_le
    · rw [Set.indicator_of_notMem hwA, Set.indicator_of_notMem hwA]
      by_cases hw_pos : 0 < w
      · simp only [hw_pos, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact min_eq_left (by positivity)
      · simp [hw_pos]
  have hf_norm : ‖f‖ = 1 / (n : ℝ) ^ 3 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), ENNReal.toReal_one, div_one,
      Real.rpow_one, hμA_real, Real.norm_eq_abs, abs_of_pos hn_pos]
    dsimp only [a]; field_simp
  have hg_norm : ‖g‖ = 1 / (n : ℝ) ^ 2 := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), ENNReal.toReal_one, div_one,
      Real.rpow_one, hμA_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hn_pos)]
    dsimp only [a]; field_simp
  have hlip := hK.dist_le_mul f 0
  rw [sqTruncInvSqrtOp_zero, dist_zero_right, dist_zero_right, hTf_eq, hg_norm, hf_norm] at hlip
  have hn_le_K : (n : ℝ) ≤ (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hlip (pow_nonneg hn_pos.le 3)
    have h1 : (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 3 = (n : ℝ) := by field_simp
    have h2 : (K : ℝ) * (1 / (n : ℝ) ^ 3) * (n : ℝ) ^ 3 = (K : ℝ) := by field_simp
    linarith
  exact hK_lt.not_ge hn_le_K

/-! #### 4.2 Discontinuous Lattice Lipschitz Operator `f ↦ clamp(f)` (`L¹[0, 1] → L^∞[0, 1]`) -/

private lemma abs_clamp_sub_le (x y : ℝ) :
    |max (min x 1) (-1) - max (min y 1) (-1)| ≤ |x - y| := by
  have hmax (a b : ℝ) : |max a (-1) - max b (-1)| ≤ |a - b| := by
    have h (t : ℝ) : max t (-1) = -min (-t) 1 := by
      rw [← neg_neg (1 : ℝ), min_neg_neg, neg_neg, neg_neg]
    rw [h a, h b, neg_sub_neg]
    exact (abs_min_const_sub_le (-b) (-a) 1).trans_eq (by rw [neg_sub_neg])
  exact (hmax (min x 1) (min y 1)).trans (abs_min_const_sub_le x y 1)

/-- The `1`-Lipschitz clamping function `r ↦ max (min r 1) (-1)` in `OptimalTransport.LipZero ℝ 0`.
-/
def clampLipZero : OptimalTransport.LipZero ℝ 0 where
  toFun r := max (min r 1) (-1)
  lipschitz := ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_clamp_sub_le x y⟩
  map_zero_pt := by norm_num

@[simp, grind =]
theorem clampLipZero_apply (r : ℝ) : clampLipZero r = max (min r 1) (-1) := by rfl

/-- Pointwise bound `|clampLipZero r| ≤ 1` for all `r : ℝ`. -/
theorem abs_clampLipZero_le_one (r : ℝ) : |clampLipZero r| ≤ 1 :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right r 1) (by norm_num)⟩

/-- The `LipZero` norm of `clampLipZero` equals `1`. -/
@[simp, grind =]
theorem norm_clampLipZero : ‖clampLipZero‖ = 1 := by
  rw [OptimalTransport.LipZero.norm_def]
  refine le_antisymm ((clampLipZero.lipschitzConst_le_iff zero_le_one).mpr fun x y ↦ ?_) ?_
  · rw [clampLipZero_apply, clampLipZero_apply, one_mul, Real.dist_eq]
    exact abs_clamp_sub_le x y
  · have h := OptimalTransport.LipZero.abs_apply_le_lipschitzConst_mul_dist clampLipZero 1
    rw [clampLipZero_apply, Real.dist_eq, sub_zero, abs_one, mul_one] at h
    norm_num at h
    exact h

/-- The constant kernel `ℝ → OptimalTransport.LipZero ℝ 0` with value `clampLipZero` is strongly
measurable. -/
theorem stronglyMeasurable_const_clampLipZero :
    StronglyMeasurable (fun _ : ℝ ↦ clampLipZero) :=
  stronglyMeasurable_const

private lemma memLp_top_clamp
    (f : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp (fun w : ℝ ↦ clampLipZero (f w)) ∞
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_top_of_bound
    ((OptimalTransport.LipZero.lipschitzWith_lipschitzConst
      clampLipZero).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    1 (Eventually.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact abs_clampLipZero_le_one (f w))

/-- Clamping superposition operator `T(f)(w) = max (min (f w) 1) (-1)` from `L¹([0, 1])` into
`L^∞([0, 1])`. -/
def clampLpOneToTopOp
    (f : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    Lp ℝ ∞ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_top_clamp f).toLp (fun w : ℝ ↦ clampLipZero (f w))

/-- Almost-everywhere evaluation of `clampLpOneToTopOp f` on `([0, 1], dx)`. -/
theorem coeFn_clampLpOneToTopOp
    (f : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :
    (clampLpOneToTopOp f : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)]
      fun w : ℝ ↦ clampLipZero (f w) :=
  (memLp_top_clamp f).coeFn_toLp

/-- `clampLpOneToTopOp` maps `0` to `0`. -/
@[simp, grind =] theorem clampLpOneToTopOp_zero : clampLpOneToTopOp 0 = 0 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  apply Lp.ext
  filter_upwards [coeFn_clampLpOneToTopOp 0, Lp.coeFn_zero ℝ 1 μ₀, Lp.coeFn_zero ℝ ∞ μ₀]
    with w hw h0₁ h0₂
  rw [hw, h0₁, h0₂, Pi.zero_apply, clampLipZero_apply]; norm_num

/-- `clampLpOneToTopOp` is `1`-lattice Lipschitz from `L¹([0, 1])` into `L^∞([0, 1])`. -/
theorem isLatticeLipschitzWith_one_clampLpOneToTopOp :
    IsLatticeLipschitzWith ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) 1
      clampLpOneToTopOp := by
  rw [isLatticeLipschitzWith_iff]; refine ⟨fun _ ↦ zero_le_one, fun f g ↦ ?_⟩
  filter_upwards [coeFn_clampLpOneToTopOp f, coeFn_clampLpOneToTopOp g] with w hfw hgw
  rw [KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp,
    KoetheFunctionSpace.toAEEqFun_lp, KoetheFunctionSpace.toAEEqFun_lp, hfw, hgw, Pi.one_apply]
  simpa only [OptimalTransport.LipZero.norm_def, Real.dist_eq, ← OptimalTransport.LipZero.norm_def,
    norm_clampLipZero] using
    OptimalTransport.LipZero.abs_sub_le_lipschitzConst_mul_dist clampLipZero (f w) (g w)

/-- `clampLpOneToTopOp` is lattice Lipschitz from `L¹([0, 1])` into `L^∞([0, 1])`. -/
theorem isLatticeLipschitz_clampLpOneToTopOp :
    IsLatticeLipschitz ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) clampLpOneToTopOp := by
  rw [isLatticeLipschitz_def]; exact ⟨1, isLatticeLipschitzWith_one_clampLpOneToTopOp⟩

/-- `clampLpOneToTopOp : L¹([0, 1]) → L^∞([0, 1])` is discontinuous at `0`. -/
theorem not_continuousAt_zero_clampLpOneToTopOp : ¬ ContinuousAt clampLpOneToTopOp 0 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  intro hcont
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_pos (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have ha_le_one (n : ℕ) : a n ≤ 1 := by
    dsimp only [a]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hμA_eq (n : ℕ) : μ₀ (Set.Icc 0 (a n)) = ENNReal.ofReal (a n) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (ha_le_one n)), Real.volume_Icc, sub_zero]
  let u : ℕ → Lp ℝ 1 μ₀ := fun n ↦
    indicatorConstLp 1 measurableSet_Icc (measure_lt_top μ₀ (Set.Icc 0 (a n))).ne (1 : ℝ)
  have hu_norm (n : ℕ) : ‖u n‖ = 1 / ((n : ℝ) + 1) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), ENNReal.toReal_one, div_one,
      Real.rpow_one, norm_one, one_mul, measureReal_def, hμA_eq n,
      ENNReal.toReal_ofReal (ha_pos n).le]
  have hu_lim : Tendsto u atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, hu_norm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hTu_norm (n : ℕ) : ‖clampLpOneToTopOp (u n)‖ = 1 := by
    have hTu_eq : clampLpOneToTopOp (u n) =
        indicatorConstLp ∞ measurableSet_Icc (measure_lt_top μ₀ (Set.Icc 0 (a n))).ne (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [coeFn_clampLpOneToTopOp (u n),
        indicatorConstLp_coeFn (p := 1) (hs := measurableSet_Icc (a := (0 : ℝ)) (b := a n))
          (hμs := (measure_lt_top μ₀ _).ne) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := ∞) (hs := measurableSet_Icc (a := (0 : ℝ)) (b := a n))
          (hμs := (measure_lt_top μ₀ _).ne) (c := (1 : ℝ))] with w hTw huw hvw
      rw [hTw, huw, hvw]
      by_cases hw : w ∈ Set.Icc (0 : ℝ) (a n) <;> simp [hw]
    have hμ_ne : μ₀ (Set.Icc 0 (a n)) ≠ 0 := by
      rw [hμA_eq n]; exact (ENNReal.ofReal_pos.mpr (ha_pos n)).ne'
    rw [hTu_eq, norm_indicatorConstLp_top hμ_ne, norm_one]
  have hlim_norm : Tendsto (fun n ↦ ‖clampLpOneToTopOp (u n)‖) atTop (nhds 0) := by
    simpa only [Function.comp_def, clampLpOneToTopOp_zero, norm_zero] using
      (hcont.tendsto.comp hu_lim).norm
  have hlim_one : Tendsto (fun n ↦ ‖clampLpOneToTopOp (u n)‖) atTop (nhds 1) := by
    simpa only [hTu_norm] using (tendsto_const_nhds (x := (1 : ℝ)))
  exact one_ne_zero (tendsto_nhds_unique hlim_one hlim_norm)

/-- `clampLpOneToTopOp : L¹([0, 1]) → L^∞([0, 1])` is discontinuous. -/
theorem not_continuous_clampLpOneToTopOp : ¬ Continuous clampLpOneToTopOp :=
  fun h ↦ not_continuousAt_zero_clampLpOneToTopOp h.continuousAt

/-- Combined discontinuity and trivial-multiplier witness on `([0, 1], dx)`: `clampLpOneToTopOp` is
induced by a strongly measurable `LipZero ℝ 0`-valued kernel and is `1`-lattice Lipschitz from
`L¹([0, 1])` to `L^∞([0, 1])`, yet is discontinuous at `0` while
`MultiplierSpace μ₀ (Lp ℝ 1 μ₀) (Lp ℝ ∞ μ₀)` is a subsingleton. -/
theorem clampLpOneToTopOp_counterexample :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    StronglyMeasurable (fun _ : ℝ ↦ clampLipZero) ∧
      IsLatticeLipschitzWith μ₀ 1 clampLpOneToTopOp ∧
      ¬ ContinuousAt clampLpOneToTopOp 0 ∧
      ¬ Continuous clampLpOneToTopOp ∧
      Subsingleton (MultiplierSpace μ₀ (Lp ℝ 1 μ₀) (Lp ℝ ∞ μ₀)) :=
  ⟨stronglyMeasurable_const_clampLipZero, isLatticeLipschitzWith_one_clampLpOneToTopOp,
    not_continuousAt_zero_clampLpOneToTopOp, not_continuous_clampLpOneToTopOp,
    MultiplierSpace.subsingleton_lp_Icc_of_lt (by norm_num)⟩

end Counterexamples

end Papers.arxiv_2406_03895
