module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.RosenthalProperty
public import PaperLib.Analysis.LocallyConvex.StrictInductive.DieudonneSchwartz
public import Papers.arxiv_2403_02016.CoarseLimited
public import Papers.arxiv_2403_02016.MackeyAndDualLimited

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Coarse `p`-Limited Sets, `p-(V*)` Coincidence, and Rosenthal `ℓ₁` Criteria (`arXiv:2403.02016`)

This module formalizes Theorem 5.11 through Corollary 5.19 of Saak Gabriyelyan, *Limited type
subsets of locally convex spaces*, `arXiv:2403.02016v1` (Section 5, lines 1492–1613):

1. **Theorem 5.11**:
   - Class `IsLInftyVPBarrelled` (`ℓ_∞-V_p`-barrelled spaces) and instance from `BarrelledSpace`.
   - Coincidence `IsPVStarSet 𝕜 p A ↔ IsCoarsePLimited 𝕜 p A` for $1 < p < \infty$ on any
     quasibarrelled locally convex space `E` (both with `[IsLInftyVPBarrelled 𝕜 p (StrongDual 𝕜 E)]`
     matching the paper's statement, and unconditionally under `[QuasibarrelledSpace 𝕜 E]` via
     Mackey's dual boundedness theorem).
2. **Lemma 5.12 and Example 5.13**:
   - Finite-dimensionality of every continuous linear operator from a weak locally convex space into
     a normed space (`finiteDimensional_range_of_weakTopology`,
     `finiteDimensional_range_weakSpace`).
   - Separation on $E = (\ell_q)_w$ ($1 < q \le p < \infty$): $E$ is not quasibarrelled while
     $E'_\beta \simeq \ell_{q^\ast}$ is a Banach space, and $B_{\ell_q}$ is coarse $p$-limited in
     $E$ yet not a $p$-$(V^\ast)$ set (`example_weakSpace_lp_coarsePLimited_not_isPVStarSet`).
3. **Theorem 5.14, Theorem 5.15, Corollaries 5.16–5.17**:
   - Ruess's Rosenthal-property theorem (`hasRosenthalProperty_of_isLocallyComplete_of_metrizable`),
     surjectivity onto $\ell_1$ (`ruess_onto_of_isLocallyComplete`), and verification for strict
     `(LF)`-spaces (`hasRosenthalProperty_of_strictLF`).
   - Complemented-$\ell_1$ characterization of coarse $1$-limited sets (and $(1, \infty)$-limited
     sets when barrelled), with specializations to strict `(LF)`-spaces and Banach spaces.
4. **Example 5.18 and Cor 5.19**:
   - Pointwise-topologized null-sequence space `PointwiseC0 𝕜` (`(c_0)_p`) and quadratic box
     `pointwiseC0QuadBox 𝕜`, coarse $p$-limited for all $p \in [1, \infty]$ yet not $(1, \infty)$-
     limited (`pointwiseC0QuadBox_isCoarsePLimited_not_isPQLimited_one_top`).
   - Complete Banach-space identifications for $p = 1$ and $1 < p < \infty$
     (`banach_isCoarsePLimited_one_iff`, `banach_isCoarsePLimited_iff_isPVStarSet`).

## Main declarations

- `Papers.arxiv_2403_02016.IsLInftyVPBarrelled`
- `Papers.arxiv_2403_02016.isPVStarSet_iff_isCoarsePLimited`
- `Papers.arxiv_2403_02016.isPVStarSet_iff_isCoarsePLimited_of_quasibarrelled`
- `Papers.arxiv_2403_02016.finiteDimensional_range_of_weakTopology`
- `Papers.arxiv_2403_02016.example_weakSpace_lp_coarsePLimited_not_isPVStarSet`
- `Papers.arxiv_2403_02016.hasRosenthalProperty_of_isLocallyComplete_of_metrizable`
- `Papers.arxiv_2403_02016.hasRosenthalProperty_of_strictLF`
- `Papers.arxiv_2403_02016.HasComplementedSubspace`
- `Papers.arxiv_2403_02016.isCoarsePLimited_one_iff_not_exists_isEllOneSeq_complemented`
- `Papers.arxiv_2403_02016.tfae_isCoarsePLimited_one_of_barrelled`
- `Papers.arxiv_2403_02016.isCoarsePLimited_and_isPQLimited_of_strictLF`
- `Papers.arxiv_2403_02016.isBounded_iff_isCoarsePLimited_one_of_banach`
- `Papers.arxiv_2403_02016.isCompactOperator_lp_one_of_banach`
- `Papers.arxiv_2403_02016.PointwiseC0`, `Papers.arxiv_2403_02016.pointwiseC0QuadBox`
- `Papers.arxiv_2403_02016.pointwiseC0QuadBox_isCoarsePLimited_not_isPQLimited_one_top`
- `Papers.arxiv_2403_02016.banach_isCoarsePLimited_one_iff`
- `Papers.arxiv_2403_02016.banach_isCoarsePLimited_iff_isPVStarSet`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`, Section 5):
- `\label{t:p-V*-set}`: `IsLInftyVPBarrelled`, `isPVStarSet_iff_isCoarsePLimited`,
  `isPVStarSet_iff_isCoarsePLimited_of_quasibarrelled`
- `\label{l:weak-to-norm}`: `finiteDimensional_range_of_weakTopology`,
  `finiteDimensional_range_weakSpace`
- `\label{exa:coarse-p-lim-not-pV*}`: `example_weakSpace_lp_coarsePLimited_not_isPVStarSet`,
  `example_weakSpace_lp_two_witness`
- `\label{ruess}`: `hasRosenthalProperty_of_isLocallyComplete_of_metrizable`,
  `ruess_onto_of_isLocallyComplete`, `hasRosenthalProperty_of_strictLF`
- `\label{t:image-l1}`: `HasComplementedSubspace`,
  `not_exists_isEllOneSeq_complemented_of_isCoarsePLimited_one`,
  `isCoarsePLimited_one_iff_not_exists_isEllOneSeq_complemented`,
  `tfae_isCoarsePLimited_one_of_barrelled`
- `\label{c:operator-strict-LF-L1}`: `isCoarsePLimited_and_isPQLimited_of_strictLF`
- `\label{c:operator-Banach-l1}`: `isBounded_iff_isCoarsePLimited_one_of_banach`,
  `isCompactOperator_lp_one_of_banach`
- `\label{exa:1-lim-coarse}`: `PointwiseC0`, `pointwiseC0QuadBox`,
  `pointwiseC0QuadBox_isCoarsePLimited_not_isPQLimited_one_top`
- `\label{c:Banach-p-coarse-limited}`: `banach_isCoarsePLimited_one_iff`,
  `banach_isCoarsePLimited_iff_isPVStarSet`

## Formalization Notes

None in Theorem 5.11 – Corollary 5.19 (note that in Theorem 5.11, Mackey's dual boundedness theorem
on $E'_\beta$ shows that the hypothesis that $E'_\beta$ is $\ell_\infty$-$V_p$-barrelled is
redundant once $E$ is quasibarrelled; both the exact paper-stated version and the stronger
quasibarrelled-only version are proved below).
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM Uniformity
  ZeroAtInfty

/-! ### 1. Theorem 5.11, Lemma 5.12, and Example 5.13 -/

section Theorem511

/-- A topological vector space `F` is *`ℓ_∞-V_p`-barrelled* if every weak-`*` bounded sequence
`S : ℕ → StrongDual 𝕜 F` whose range is a `p`-`(V)` set in `StrongDual 𝕜 F` is equicontinuous. -/
class IsLInftyVPBarrelled (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (F : Type*) [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] : Prop where
  equicontinuous_of_isPVSet :
    ∀ S : ℕ → StrongDual 𝕜 F, (∀ x : F, IsBounded (Set.range fun n ↦ S n x)) →
      IsPVSet 𝕜 p (Set.range S) → Equicontinuous (fun (n : ℕ) (x : F) ↦ S n x)

theorem isLInftyVPBarrelled_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (F : Type*) [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] :
    IsLInftyVPBarrelled 𝕜 p F =
      (∀ S : ℕ → StrongDual 𝕜 F, (∀ x : F, IsBounded (Set.range fun n ↦ S n x)) →
        IsPVSet 𝕜 p (Set.range S) → Equicontinuous (fun (n : ℕ) (x : F) ↦ S n x)) :=
  propext ⟨(·.1), (⟨·⟩)⟩

theorem isLInftyVPBarrelled_iff {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {p : ℝ≥0∞} :
    IsLInftyVPBarrelled 𝕜 p F ↔
      ∀ S : ℕ → StrongDual 𝕜 F, (∀ x : F, IsBounded (Set.range fun n ↦ S n x)) →
        IsPVSet 𝕜 p (Set.range S) → Equicontinuous (fun (n : ℕ) (x : F) ↦ S n x) :=
  ⟨(·.1), (⟨·⟩)⟩

/-- Every barrelled topological vector space (in particular, every Banach space) is
`ℓ_∞-V_p`-barrelled for every `p : ℝ≥0∞`. -/
instance instIsLInftyVPBarrelledOfBarrelledSpace {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [BarrelledSpace 𝕜 F] (p : ℝ≥0∞) : IsLInftyVPBarrelled 𝕜 p F where
  equicontinuous_of_isPVSet S hS _ := by
    let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
    have hbdd : ∀ x : F, IsVonNBounded 𝕜 (Set.range fun n ↦ S n x) := fun x ↦
      (NormedSpace.isVonNBounded_iff 𝕜).2 (hS x)
    exact (PolynormableSpace.banach_steinhaus (σ₁₂ := RingHom.id 𝕜) hbdd).equicontinuous

private noncomputable def lpTruncCLM (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (I : Finset ℕ) : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  ∑ k ∈ I, .smulRight (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p k) (lp.single p k 1)

private lemma lpTruncCLM_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (I : Finset ℕ) (y : lp (fun _ : ℕ ↦ 𝕜) p) (m : ℕ) :
    lpTruncCLM 𝕜 I y m = if m ∈ I then y m else 0 := by
  simp only [lpTruncCLM, sum_apply, ContinuousLinearMap.smulRight_apply, lp.evalCLM_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  by_cases hm : m ∈ I
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hnm)])
      (fun h ↦ absurd hm h)]; simp
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun n hn ↦ by simp [Pi.single_eq_of_ne (fun h : m = n ↦ hm (h ▸ hn))]

private lemma norm_lpTruncCLM_rpow {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (I : Finset ℕ) (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖lpTruncCLM 𝕜 I y‖ ^ p.toReal = ∑ k ∈ I, ‖y k‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lp.norm_rpow_eq_tsum hp_pos, tsum_eq_sum (s := I)]
  · exact Finset.sum_congr rfl fun m hm ↦ by simp [lpTruncCLM_apply, hm]
  · intro m hm; simp [lpTruncCLM_apply, hm, Real.zero_rpow hp_pos.ne']

private noncomputable def strongDualPrecompNormedCLM {𝕜 E Y : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : E →L[𝕜] Y) :
    StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 E where
  toLinearMap :=
    { toFun := fun ψ ↦ ψ.comp T
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := by
    let g : StrongDual 𝕜 Y →+ StrongDual 𝕜 E :=
      { toFun := fun ψ ↦ ψ.comp T, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine continuous_of_continuousAt_zero g ?_
    change Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [map_zero]
    have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
      (σ := RingHom.id 𝕜) (E := E) (F := 𝕜) Metric.nhds_basis_closedBall
    refine (hbasis.tendsto_right_iff).2 ?_
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    obtain ⟨R, hR_pos, hR⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).1 (hB.image T)).exists_pos_norm_le
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : StrongDual 𝕜 Y) (div_pos hε hR_pos))
      fun ψ hψ x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hψ
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖(ψ.comp T) x‖ ≤ ‖ψ‖ * ‖T x‖ := ψ.le_opNorm (T x)
      _ ≤ (ε / R) * R := mul_le_mul hψ.le (hR _ (mem_image_of_mem T hx)) (norm_nonneg _)
          (div_pos hε hR_pos).le
      _ = ε := div_mul_cancel₀ ε hR_pos.ne'

private lemma isWeaklyPSummable_single_zero {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : F) :
    WeakSpace.IsWeaklyPSummable 𝕜 p (fun n : ℕ ↦ if n = 0 then v else 0) := fun Φ ↦ by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [lp.isSeqInLpOrC0_top_iff]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hne : n ≠ 0 := by omega
    simp [hne]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    refine lp.IsSeqInLpOrC0.of_ne_top hp (memℓp_gen ?_)
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hne : n ≠ 0 := Finset.notMem_singleton.1 hn
    simp [hne, Real.zero_rpow hp_pos.ne']

/-- Every `p`-`(V*)` subset (`1 ≤ p ≤ ∞`) of a locally convex space is von Neumann bounded. -/
theorem IsPVStarSet.isVonNBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set E}
    (hA : IsPVStarSet 𝕜 p A) : IsVonNBounded 𝕜 A :=
  (isPVStarSet_iff.1 hA).isVonNBounded Fact.out

private lemma isBounded_image_of_isPVStarSet_of_isLInftyVPBarrelled {𝕜 E Y : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsLInftyVPBarrelled 𝕜 p (StrongDual 𝕜 E)] {A : Set E} (hA : IsPVStarSet 𝕜 p A)
    (T : E →L[𝕜] Y) : IsBounded (T '' A) := by
  by_contra hunb
  have hex (n : ℕ) : ∃ a ∈ A, (n : ℝ) < ‖T a‖ := by
    by_contra! hle
    exact hunb (isBounded_iff_forall_norm_le.2 ⟨n, by rintro _ ⟨a, ha, rfl⟩; exact hle a ha⟩)
  choose a haA hgt using hex
  let S : ℕ → StrongDual 𝕜 (StrongDual 𝕜 E) := fun n ↦
    { toLinearMap := { toFun := fun φ ↦ φ (a n), map_add' := fun _ _ ↦ rfl,
                       map_smul' := fun _ _ ↦ rfl }
      cont := continuous_eval_const (a n) }
  have hS_bdd (φ : StrongDual 𝕜 E) : IsBounded (Set.range fun n ↦ S n φ) := by
    obtain ⟨hfin, _⟩ := isPQVStarSet_iff.1 (isPVStarSet_iff.1 hA)
      (fun k ↦ if k = 0 then φ else 0) (isWeaklyPSummable_single_zero p φ)
    have hfin0 : dualSupENorm A φ ≠ ⊤ := by simpa using hfin 0
    exact isBounded_iff_forall_norm_le.2 ⟨dualSupNorm A φ, by
      rintro _ ⟨n, rfl⟩; exact norm_apply_le_dualSupNorm hfin0 (haA n)⟩
  have hS_pv : IsPVSet 𝕜 p (Set.range S) := by
    rw [isPVSet_iff, isPQVSet_iff]
    intro χ hχ
    obtain ⟨hfin, hlp⟩ := isPQVStarSet_iff.1 (isPVStarSet_iff.1 hA) χ hχ
    have hle_sup (n : ℕ) : dualEvalSupENorm (Set.range S) (χ n) ≤ dualSupENorm A (χ n) :=
      dualEvalSupENorm_le_iff.2 (by rintro _ ⟨k, rfl⟩; exact le_dualSupENorm (haA k))
    have hfin' (n : ℕ) : dualEvalSupENorm (Set.range S) (χ n) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin n) (hle_sup n)
    refine ⟨hfin', lp.isSeqInLpOrC0_top_iff.2 ?_⟩
    refine squeeze_zero (fun n ↦ dualEvalSupNorm_nonneg _ _) (fun n ↦ ?_)
      (lp.isSeqInLpOrC0_top_iff.1 hlp)
    rw [dualEvalSupNorm_def, dualSupNorm_def]
    exact ENNReal.toReal_mono (hfin n) (hle_sup n)
  have heq := IsLInftyVPBarrelled.equicontinuous_of_isPVSet (p := p) S hS_bdd hS_pv
  have heq0 : ∀ᶠ φ in 𝓝 (0 : StrongDual 𝕜 E), ∀ n : ℕ, dist (S n 0) (S n φ) < 1 :=
    Metric.equicontinuousAt_iff_right.1 (heq 0) 1 one_pos
  have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
    (σ := RingHom.id 𝕜) (E := E) (F := 𝕜) Metric.nhds_basis_closedBall
  obtain ⟨⟨B, ε⟩, ⟨hB, hε⟩, hsub⟩ := hbasis.mem_iff.1 heq0
  obtain ⟨R, hR_pos, hR⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).1 (hB.image T)).exists_pos_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt (R / ε)
  obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector'' 𝕜 (T (a k))
  let c : 𝕜 := ((ε / R : ℝ) : 𝕜)
  have hc_pos : 0 < ε / R := div_pos hε hR_pos
  let φ : StrongDual 𝕜 E := c • (ψ.comp T)
  have hφ_mem : φ ∈ {f : StrongDual 𝕜 E | ∀ x ∈ B, f x ∈ Metric.closedBall (0 : 𝕜) ε} :=
    fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖φ x‖ = (ε / R) * ‖ψ (T x)‖ := by
            simp only [φ, c, smul_apply, ContinuousLinearMap.comp_apply,
              norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos]
        _ ≤ (ε / R) * (1 * R) := mul_le_mul_of_nonneg_left
            ((ψ.le_opNorm (T x)).trans (mul_le_mul hψ_norm (hR _ (mem_image_of_mem T hx))
              (norm_nonneg _) zero_le_one)) hc_pos.le
        _ = ε := by field_simp [hR_pos.ne']
  have hle1 : ‖S k φ‖ ≤ 1 := by
    have hm := hsub hφ_mem k
    rw [map_zero, dist_zero_left] at hm
    exact hm.le
  have heval : ‖S k φ‖ = (ε / R) * ‖T (a k)‖ := by
    change ‖c * ψ (T (a k))‖ = _
    rw [norm_mul, show c = ((ε / R : ℝ) : 𝕜) from rfl, RCLike.norm_ofReal, abs_of_pos hc_pos,
      hψ_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [heval, div_mul_eq_mul_div, div_le_one hR_pos] at hle1
  have hgt_k : R / ε < ‖T (a k)‖ := hk.trans (hgt k)
  rw [div_lt_iff₀ hε] at hgt_k
  linarith

private lemma isCoarsePLimited_of_isPVStarSet_of_isBounded_lp {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {A : Set E} (hA : IsPVStarSet 𝕜 p A)
    (hbdd : ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, IsBounded (T '' A)) :
    IsCoarsePLimited 𝕜 p A := by
  refine (isCoarsePLimited_of_ne_top hp_top).2 fun T ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hTbdd : IsBounded (T '' A) := hbdd T
  obtain ⟨M, hM_pos, hM⟩ := hTbdd.exists_pos_norm_le
  by_contra hnot_cpt
  have hnot_tail := mt (isRelCompact_lp_iff hp_top hTbdd).2 hnot_cpt
  rw [Metric.tendsto_atTop] at hnot_tail
  push Not at hnot_tail
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot_tail
  have htail_bdd (m : ℕ) :
      BddAbove ((fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖y (n + m)‖ ^ p.toReal) '' (T '' A)) :=
    ⟨M ^ p.toReal, by
      rintro _ ⟨y, hy, rfl⟩
      refine (((lp.memℓp y).summable hp_pos).comp_injective
        (add_left_injective m)).tsum_le_of_sum_le fun s ↦ ?_
      have hinj : ∀ a ∈ s, ∀ b ∈ s, a + m = b + m → a = b := fun _ _ _ _ h ↦ by omega
      have himg : ∑ i ∈ s, ‖(y : ℕ → 𝕜) (i + m)‖ ^ p.toReal =
          ∑ k ∈ s.image (fun x ↦ x + m), ‖(y : ℕ → 𝕜) k‖ ^ p.toReal :=
        (Finset.sum_image (f := fun k ↦ ‖(y : ℕ → 𝕜) k‖ ^ p.toReal) hinj).symm
      dsimp only [Function.comp_apply]
      rw [himg]
      exact (((lp.memℓp y).summable hp_pos).sum_le_tsum _
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans
        ((lp.hasSum_norm hp_pos y).tsum_eq.trans_le
          (Real.rpow_le_rpow (norm_nonneg y) (hM y hy) hp_pos.le))⟩
  let δ : ℝ := (ε / 2) ^ p.toReal⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (half_pos hε_pos) _
  have hex_step (R : ℕ) :
      ∃ t : ℕ × ℕ × E × StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p),
        R ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.2.1 ∈ A ∧ ‖t.2.2.2‖ ≤ 1 ∧
          δ < ‖t.2.2.2 (lpTruncCLM 𝕜 (Finset.Ico t.1 t.2.1) (T t.2.2.1))‖ := by
    obtain ⟨m, hmR, hdist⟩ := hfreq R
    have hsSup_nn : 0 ≤ sSup
        ((fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖y (n + m)‖ ^ p.toReal) '' (T '' A)) :=
      Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦
        heq ▸ tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsSup_nn] at hdist
    obtain ⟨_, ⟨y, ⟨a, haA, rfl⟩, rfl⟩, hgt_half⟩ :=
      (lt_csSup_iff (htail_bdd m) (((hAne.image T)).image _)).1
        ((half_lt_self hε_pos).trans_le hdist)
    have hhas := (((lp.memℓp (T a)).summable hp_pos).comp_injective (add_left_injective m)).hasSum
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
      ((tendsto_order.1 hhas.tendsto_sum_nat).1 (ε / 2) hgt_half)
    let K := max K₀ 1
    have hsum_gt := hK₀ K (le_max_left K₀ 1)
    dsimp only [Function.comp_apply] at hsum_gt
    have hico_eq : ∑ n ∈ Finset.range K, ‖T a (n + m)‖ ^ p.toReal =
        ∑ k ∈ Finset.Ico m (m + K), ‖T a k‖ ^ p.toReal := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [add_comm m n]
    rw [hico_eq, ← norm_lpTruncCLM_rpow hp_top] at hsum_gt
    have hnorm_gt : δ < ‖lpTruncCLM 𝕜 (Finset.Ico m (m + K)) (T a)‖ := by
      dsimp only [δ]
      exact (Real.rpow_lt_rpow (by positivity) hsum_gt (inv_pos.2 hp_pos)).trans_eq
        (by rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one])
    obtain ⟨ψ, hψ_le, hψ_val⟩ :=
      exists_dual_vector'' 𝕜 (lpTruncCLM 𝕜 (Finset.Ico m (m + K)) (T a))
    have hK_pos : 1 ≤ K := le_max_right K₀ 1
    refine ⟨(m, m + K, a, ψ), hmR, by dsimp only; omega, haA, hψ_le, ?_⟩
    rw [hψ_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact hnorm_gt
  let recSeq : ℕ → ℕ × ℕ × E × StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
    Nat.rec (Classical.choose (hex_step 0)) fun _ prev ↦ Classical.choose (hex_step prev.2.1)
  have hrec (j : ℕ) : (if j = 0 then 0 else (recSeq (j - 1)).2.1) ≤ (recSeq j).1 ∧
      (recSeq j).1 < (recSeq j).2.1 ∧ (recSeq j).2.2.1 ∈ A ∧ ‖(recSeq j).2.2.2‖ ≤ 1 ∧
      δ < ‖(recSeq j).2.2.2
        (lpTruncCLM 𝕜 (Finset.Ico (recSeq j).1 (recSeq j).2.1) (T (recSeq j).2.2.1))‖ := by
    cases j with
    | zero =>
      dsimp only [recSeq, ↓reduceIte]
      exact Classical.choose_spec (hex_step 0)
    | succ i =>
      dsimp only [recSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact Classical.choose_spec (hex_step (recSeq i).2.1)
  let sSeq (j : ℕ) := (recSeq j).2.1
  have hs_mono : StrictMono sSeq := strictMono_nat_of_lt_succ fun j ↦
    lt_of_le_of_lt (by simpa using (hrec (j + 1)).1) (hrec (j + 1)).2.1
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Ico (recSeq j).1 (recSeq j).2.1
  have hI_disj : Pairwise (Disjoint on I) := fun j₁ j₂ hj ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro k hk₁ hk₂
    have h₁ := Finset.mem_Ico.1 hk₁; have h₂ := Finset.mem_Ico.1 hk₂
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · cases j₂ with
      | zero => omega
      | succ r =>
        have hle1 : sSeq j₁ ≤ sSeq r := hs_mono.monotone (Nat.le_of_lt_succ hlt)
        have hle2 : sSeq r ≤ (recSeq (r + 1)).1 := by simpa using (hrec (r + 1)).1
        dsimp only [sSeq] at hle1 hle2; omega
    · cases j₁ with
      | zero => omega
      | succ r =>
        have hle1 : sSeq j₂ ≤ sSeq r := hs_mono.monotone (Nat.le_of_lt_succ hgt)
        have hle2 : sSeq r ≤ (recSeq (r + 1)).1 := by simpa using (hrec (r + 1)).1
        dsimp only [sSeq] at hle1 hle2; omega
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
    fun j ↦ (recSeq j).2.2.2.comp (lpTruncCLM 𝕜 (I j))
  have hf_sum : WeakSpace.IsWeaklyPSummable 𝕜 p f := fun Φ ↦ by
    obtain ⟨y, rfl⟩ := lp.surjective_inclusionInDoubleDual (𝕜 := 𝕜) (ι := ℕ) hp1 hp_top Φ
    refine lp.IsSeqInLpOrC0.of_ne_top hp_top (memℓp_gen ?_)
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := ‖y‖ ^ p.toReal) fun S ↦ ?_
    have hpt (j : ℕ) : ‖(NormedSpace.inclusionInDoubleDual 𝕜 _ y) (f j)‖ ^ p.toReal ≤
        ∑ k ∈ I j, ‖y k‖ ^ p.toReal := by
      have hle : ‖f j y‖ ≤ ‖lpTruncCLM 𝕜 (I j) y‖ :=
        ((recSeq j).2.2.2.le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right (hrec j).2.2.2.1 (norm_nonneg _)).trans_eq (one_mul _))
      exact (Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le).trans_eq
        (norm_lpTruncCLM_rpow hp_top (I j) y)
    calc ∑ j ∈ S, ‖(NormedSpace.inclusionInDoubleDual 𝕜 _ y) (f j)‖ ^ p.toReal
        ≤ ∑ j ∈ S, ∑ k ∈ I j, ‖y k‖ ^ p.toReal := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = ∑ k ∈ S.biUnion I, ‖y k‖ ^ p.toReal :=
          (Finset.sum_biUnion fun i _ j _ hij ↦ hI_disj hij).symm
      _ ≤ ‖y‖ ^ p.toReal := (((lp.memℓp y).summable hp_pos).sum_le_tsum _
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans_eq (lp.hasSum_norm hp_pos y).tsum_eq
  let χ : ℕ → StrongDual 𝕜 E := strongDualPrecompNormedCLM T ∘ f
  have hχ_sum : WeakSpace.IsWeaklyPSummable 𝕜 p χ := hf_sum.comp_clm (strongDualPrecompNormedCLM T)
  obtain ⟨hfin, hlp⟩ := isPQVStarSet_iff.1 (isPVStarSet_iff.1 hA) χ hχ_sum
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (lp.isSeqInLpOrC0_top_iff.1 hlp)) δ hδ_pos)
  have hlt := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)] at hlt
  have hge : δ < dualSupNorm A (χ J) :=
    (hrec J).2.2.2.2.trans_le (norm_apply_le_dualSupNorm (hfin J) (hrec J).2.2.1)
  linarith

/-- Forward inclusion for $1 < p < \infty$: in any locally convex space, every $p$-$(V^\ast)$ set is
coarse $p$-limited. -/
theorem IsPVStarSet.isCoarsePLimited_of_one_lt_lt_top {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {A : Set E} (hA : IsPVStarSet 𝕜 p A) : IsCoarsePLimited 𝕜 p A :=
  isCoarsePLimited_of_isPVStarSet_of_isBounded_lp hp1 hp_top hA fun T ↦
    (NormedSpace.isVonNBounded_iff 𝕜).1 (hA.isVonNBounded.image T)

/-- Reverse inclusion for $1 < p < \infty$: on a quasibarrelled locally convex space, every coarse
$p$-limited set is a $p$-$(V^\ast)$ set. -/
theorem IsCoarsePLimited.isPVStarSet_of_quasibarrelled {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [QuasibarrelledSpace 𝕜 E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) {A : Set E} (hA : IsCoarsePLimited 𝕜 p A) :
    IsPVStarSet 𝕜 p A := by
  have : IsScalarTower ℝ 𝕜 (StrongDual 𝕜 E) := ⟨fun c a φ ↦ by ext x; exact smul_assoc c a (φ x)⟩
  let q : ℝ≥0∞ := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hp_real : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp_pos : 0 < p.toReal := hp_real.pos
  have hq_pos : 0 < q.toReal := hp_real.symm.pos
  rw [isPVStarSet_iff, isPQVStarSet_iff]
  intro χ hχ
  have hmem_p (x : E) : Memℓp (fun n ↦ χ n x) p := by
    let evx : StrongDual 𝕜 (StrongDual 𝕜 E) :=
      { toLinearMap := { toFun := fun φ ↦ φ x, map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
        cont := continuous_eval_const x }
    exact (lp.isSeqInLpOrC0_of_ne_top hp_top).1 (hχ evx)
  let M : Set (StrongDual 𝕜 E) :=
    {μ | ∃ (s : Finset ℕ) (c : lp (fun _ : ℕ ↦ 𝕜) q), ‖c‖ ≤ 1 ∧ μ = ∑ n ∈ s, c n • χ n}
  have hM_bdd : IsVonNBounded 𝕜 M := by
    refine Bornology.isVonNBounded_iff_forall_strongDual_isBounded.2 fun Φ ↦ ?_
    let gΦ : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun n ↦ Φ (χ n), (lp.isSeqInLpOrC0_of_ne_top hp_top).1 (hχ Φ)⟩
    refine isBounded_iff_forall_norm_le.2 ⟨‖gΦ‖, ?_⟩
    rintro _ ⟨μ, ⟨s, c, hc1, rfl⟩, rfl⟩
    rw [map_sum]
    have hhold := Real.inner_le_Lp_mul_Lq s (fun n ↦ ‖c n‖) (fun n ↦ ‖gΦ n‖) hp_real.symm
    have hcs : (∑ n ∈ s, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal) ≤ 1 := by
      rw [one_div]
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        ((((lp.memℓp c).summable hq_pos).sum_le_tsum s
          fun _ _ ↦ by positivity).trans_eq (lp.hasSum_norm hq_pos c).tsum_eq)
        (inv_nonneg.2 hq_pos.le)).trans ?_
      rw [← Real.rpow_mul (norm_nonneg c), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
      exact hc1
    have hgs : (∑ n ∈ s, ‖gΦ n‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖gΦ‖ := by
      rw [one_div]
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        ((((lp.memℓp gΦ).summable hp_pos).sum_le_tsum s
          fun _ _ ↦ by positivity).trans_eq (lp.hasSum_norm hp_pos gΦ).tsum_eq)
        (inv_nonneg.2 hp_pos.le)).trans_eq
        (by rw [← Real.rpow_mul (norm_nonneg gΦ), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one])
    calc ‖∑ n ∈ s, Φ (c n • χ n)‖
        ≤ ∑ n ∈ s, ‖c n‖ * ‖gΦ n‖ := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ ↦ by rw [map_smul, norm_smul])
      _ ≤ (∑ n ∈ s, ‖c n‖ ^ q.toReal) ^ (1 / q.toReal) *
            (∑ n ∈ s, ‖gΦ n‖ ^ p.toReal) ^ (1 / p.toReal) := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hhold
      _ ≤ 1 * ‖gΦ‖ := mul_le_mul hcs hgs
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          zero_le_one
      _ = ‖gΦ‖ := one_mul _
  obtain ⟨U, hU_nhds, hM_pol⟩ := StrongDual.exists_mem_nhds_polar_of_isVonNBounded hM_bdd
  let Tlin : E →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun x ↦ ⟨fun n ↦ χ n x, hmem_p x⟩
      map_add' := fun x y ↦ by ext n; exact map_add (χ n) x y
      map_smul' := fun c x ↦ by ext n; exact map_smul (χ n) c x }
  have hTU_le : ∀ x ∈ U, ‖Tlin x‖ ≤ 1 := fun x hxU ↦ by
    refine lp.norm_le_of_forall_sum_le hp_pos zero_le_one fun s ↦ ?_
    let fx : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) :=
      ∑ n ∈ s, (χ n x) • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) q n
    have hfx_norm : ‖fx‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
      rw [one_mul]
      rcases (norm_nonneg c).eq_or_lt with hc0 | hc_pos
      · rw [norm_eq_zero.1 hc0.symm, map_zero, norm_zero]; exact norm_nonneg _
      · let c₁ : lp (fun _ : ℕ ↦ 𝕜) q := (‖c‖⁻¹ : ℝ) • c
        have hc₁_le : ‖c₁‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
        have hμ : ∑ n ∈ s, c₁ n • χ n ∈ M := ⟨s, c₁, hc₁_le, rfl⟩
        have hpol := (StrongDual.mem_polar_iff 𝕜 U).1 (hM_pol hμ) x hxU
        have heq_fx : fx c₁ = (∑ n ∈ s, c₁ n • χ n) x := by
          dsimp only [fx]
          rw [sum_apply, sum_apply]
          exact Finset.sum_congr rfl fun n _ ↦ by
            simp [smul_eq_mul, mul_comm]
        rw [← heq_fx] at hpol
        have hc_eq : c = (‖c‖ : ℝ) • c₁ := by
          dsimp only [c₁]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
        calc ‖fx c‖ = ‖fx ((‖c‖ : ℝ) • c₁)‖ := by rw [← hc_eq]
          _ = ‖c‖ * ‖fx c₁‖ := by
              rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul,
                RCLike.norm_ofReal, abs_of_pos hc_pos]
          _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hpol hc_pos.le
          _ = ‖c‖ := mul_one _
    have hsum_le := ContinuousLinearMap.sum_norm_lp_single_rpow_le hp_top fx s
    have hfx_single (n : ℕ) (hn : n ∈ s) : fx (lp.single q n 1) = χ n x := by
      dsimp only [fx]
      rw [sum_apply, Finset.sum_eq_single n
        (fun k _ hkn ↦ by simp [lp.single_apply, hkn.symm])
        (fun hnot ↦ False.elim (hnot hn))]
      simp [lp.single_apply]
    have hlhs : ∑ n ∈ s, ‖χ n x‖ ^ p.toReal = ∑ n ∈ s, ‖fx (lp.single q n 1)‖ ^ p.toReal :=
      Finset.sum_congr rfl fun n hn ↦ by rw [hfx_single n hn]
    exact (hlhs ▸ hsum_le).trans (Real.rpow_le_rpow (norm_nonneg _) hfx_norm hp_pos.le)
  have hT_cont : Continuous Tlin := by
    refine continuous_of_continuousAt_zero Tlin ?_
    change Tendsto Tlin (𝓝 0) (𝓝 (Tlin 0))
    rw [map_zero, Metric.tendsto_nhds]
    intro ε hε
    let c : 𝕜 := ((2 / ε : ℝ) : 𝕜)
    have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.2 (by positivity : (0 : ℝ) < 2 / ε).ne'
    have hc_pos : 0 < 2 / ε := by positivity
    refine Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff (inv_ne_zero hc_ne)).2 hU_nhds) ?_
    rintro _ ⟨x, hxU, rfl⟩
    change dist (Tlin (c⁻¹ • x)) 0 < ε
    rw [dist_zero_right, map_smul, norm_smul, norm_inv, show c = ((2 / ε : ℝ) : 𝕜) from rfl,
      RCLike.norm_ofReal, abs_of_pos hc_pos, inv_div]
    calc (ε / 2) * ‖Tlin x‖ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left (hTU_le x hxU) (by positivity)
      _ < ε := by linarith
  let T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p := { toLinearMap := Tlin, cont := hT_cont }
  have hcpt : IsCompact (closure (T '' A)) := (isCoarsePLimited_of_ne_top hp_top).1 hA T
  have hA_bdd : IsVonNBounded 𝕜 A := hA.isVonNBounded
  have hfin (n : ℕ) : dualSupENorm A (χ n) ≠ ⊤ := dualSupENorm_ne_top_of_isVonNBounded hA_bdd (χ n)
  refine ⟨hfin, lp.isSeqInLpOrC0_top_iff.2 ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hTbdd : IsBounded (T '' A) := (NormedSpace.isVonNBounded_iff 𝕜).1 (hA_bdd.image T)
  have htail := (isRelCompact_lp_iff hp_top hTbdd).1 hcpt
  have hrpow_tend : Tendsto (fun m ↦ dualSupNorm A (χ m) ^ p.toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ Real.rpow_nonneg (dualSupNorm_nonneg _ _) _) (fun m ↦ ?_) htail
    have hsSup_nn : 0 ≤ sSup
        ((fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖y (n + m)‖ ^ p.toReal) '' (T '' A)) :=
      Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦
        heq ▸ tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    obtain ⟨M, _, hM⟩ := hTbdd.exists_pos_norm_le
    have hbdd_m : BddAbove
        ((fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖y (n + m)‖ ^ p.toReal) '' (T '' A)) :=
      ⟨M ^ p.toReal, by
        rintro _ ⟨y, hy, rfl⟩
        refine (((lp.memℓp y).summable hp_pos).comp_injective
          (add_left_injective m)).tsum_le_of_sum_le fun s ↦ ?_
        have hinj : ∀ a ∈ s, ∀ b ∈ s, a + m = b + m → a = b := fun _ _ _ _ h ↦ by omega
        have himg : ∑ i ∈ s, ‖(y : ℕ → 𝕜) (i + m)‖ ^ p.toReal =
            ∑ k ∈ s.image (fun x ↦ x + m), ‖(y : ℕ → 𝕜) k‖ ^ p.toReal :=
          (Finset.sum_image (f := fun k ↦ ‖(y : ℕ → 𝕜) k‖ ^ p.toReal) hinj).symm
        dsimp only [Function.comp_apply]
        rw [himg]
        exact (((lp.memℓp y).summable hp_pos).sum_le_tsum _
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).trans
          ((lp.hasSum_norm hp_pos y).tsum_eq.trans_le
            (Real.rpow_le_rpow (norm_nonneg y) (hM y hy) hp_pos.le))⟩
    have hbound : dualSupNorm A (χ m) ≤
        (sSup ((fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖y (n + m)‖ ^ p.toReal) ''
          (T '' A))) ^ p.toReal⁻¹ := by
      refine (dualSupNorm_le_iff (hfin m) (Real.rpow_nonneg hsSup_nn _)).2 fun a haA ↦ ?_
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg hsSup_nn _) hp_pos).1 ?_
      rw [← Real.rpow_mul hsSup_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      have hterm0 : ‖χ m a‖ ^ p.toReal ≤ ∑' n : ℕ, ‖(T a) (n + m)‖ ^ p.toReal := by
        have h0 : ‖χ m a‖ ^ p.toReal = ∑ n ∈ ({0} : Finset ℕ), ‖(T a) (n + m)‖ ^ p.toReal := by
          simp [T, Tlin]
        rw [h0]
        exact (((lp.memℓp (T a)).summable hp_pos).comp_injective
          (add_left_injective m)).sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      exact hterm0.trans (le_csSup hbdd_m (mem_image_of_mem _ (mem_image_of_mem T haA)))
    exact (Real.rpow_le_rpow (dualSupNorm_nonneg _ _) hbound hp_pos.le).trans_eq
      (by rw [← Real.rpow_mul hsSup_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one])
  have hcont_inv : ContinuousAt (fun t : ℝ ↦ t ^ p.toReal⁻¹) 0 :=
    Real.continuousAt_rpow_const 0 p.toReal⁻¹ (Or.inr (inv_pos.2 hp_pos).le)
  have ht0 := (hcont_inv.tendsto.comp hrpow_tend)
  rw [Real.zero_rpow (inv_pos.2 hp_pos).ne'] at ht0
  exact ht0.congr fun m ↦ by
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (dualSupNorm_nonneg _ _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- **Theorem 5.11 (`\label{t:p-V*-set}`, quasibarrelled-only form)**: for $1 < p < \infty$ and any
quasibarrelled locally convex space $E$, a subset $A \subseteq E$ is a $p$-$(V^\ast)$ set if and
only if $A$ is coarse $p$-limited. -/
theorem isPVStarSet_iff_isCoarsePLimited_of_quasibarrelled {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [QuasibarrelledSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {A : Set E} : IsPVStarSet 𝕜 p A ↔ IsCoarsePLimited 𝕜 p A :=
  ⟨fun hA ↦ hA.isCoarsePLimited_of_one_lt_lt_top hp1 hp_top,
    fun hA ↦ hA.isPVStarSet_of_quasibarrelled hp1 hp_top⟩

/-- **Theorem 5.11**: for $1 < p < \infty$ and a quasibarrelled locally
convex space $E$ whose strong dual $E'_\beta$ is $\ell_\infty$-$V_p$-barrelled, the class of
$p$-$(V^\ast)$ sets in $E$ coincides with the class of coarse $p$-limited sets. -/
theorem isPVStarSet_iff_isCoarsePLimited {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [QuasibarrelledSpace 𝕜 E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [IsLInftyVPBarrelled 𝕜 p (StrongDual 𝕜 E)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {A : Set E} : IsPVStarSet 𝕜 p A ↔ IsCoarsePLimited 𝕜 p A :=
  ⟨fun hA ↦ isCoarsePLimited_of_isPVStarSet_of_isBounded_lp hp1 hp_top hA
      (isBounded_image_of_isPVStarSet_of_isLInftyVPBarrelled hA),
    fun hA ↦ hA.isPVStarSet_of_quasibarrelled hp1 hp_top⟩

end Theorem511

section Lemma512AndExample513

/-- **Lemma 5.12**: if a locally convex space $E$ carries its weak
topology (i.e., `(toWeakSpace 𝕜 E).symm : WeakSpace 𝕜 E → E` is continuous), then every continuous
linear operator $T : E \to L$ into a normed space $L$ has finite-dimensional range. -/
theorem finiteDimensional_range_of_weakTopology {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    (hE : Continuous ((toWeakSpace 𝕜 E).symm : WeakSpace 𝕜 E → E)) (T : E →L[𝕜] L) :
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
  T.finiteDimensional_range_of_le_weakSpace hE

/-- **Lemma 5.12 (`\label{l:weak-to-norm}` on `WeakSpace 𝕜 E`)**: every continuous linear operator
$T : E_w \to L$ into a normed space $L$ has finite-dimensional range. -/
theorem finiteDimensional_range_weakSpace {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [NormedAddCommGroup L] [NormedSpace 𝕜 L] (T : WeakSpace 𝕜 E →L[𝕜] L) :
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
  T.finiteDimensional_range_of_weakSpace

private lemma weakSpaceStrongDualEquiv_symm_apply {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (ψ : StrongDual 𝕜 E) (w : WeakSpace 𝕜 E) :
    (weakSpaceStrongDualEquiv 𝕜 E).symm ψ w = ψ ((toWeakSpace 𝕜 E).symm w) := by
  have h := weakSpaceStrongDualEquiv_apply ((weakSpaceStrongDualEquiv 𝕜 E).symm ψ)
    ((toWeakSpace 𝕜 E).symm w)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Topological linear isomorphism identifying `(E_w)'_\beta` with `E'_\beta` for any locally convex
space `E`. -/
noncomputable def weakSpaceStrongDualCLE (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    StrongDual 𝕜 (WeakSpace 𝕜 E) ≃L[𝕜] StrongDual 𝕜 E := by
  let e := weakSpaceStrongDualEquiv 𝕜 E
  have hbasisW := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
    (σ := RingHom.id 𝕜) (E := WeakSpace 𝕜 E) (F := 𝕜) Metric.nhds_basis_closedBall
  have hbasisE := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
    (σ := RingHom.id 𝕜) (E := E) (F := 𝕜) Metric.nhds_basis_closedBall
  have hcont_to : Continuous e := by
    refine continuous_of_continuousAt_zero e.toAddMonoidHom ?_
    change Tendsto e.toAddMonoidHom (𝓝 0) (𝓝 (e.toAddMonoidHom 0))
    rw [map_zero]
    refine (hbasisE.tendsto_right_iff).2 ?_
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    have hBW : IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' B) := hB.image (toWeakSpaceCLM 𝕜 E)
    refine Filter.mem_of_superset (hbasisW.mem_of_mem (i := (toWeakSpace 𝕜 E '' B, ε)) ⟨hBW, hε⟩)
      fun φ hφ x hx ↦ ?_
    change (weakSpaceStrongDualEquiv 𝕜 E φ) x ∈ Metric.closedBall (0 : 𝕜) ε
    simpa only [weakSpaceStrongDualEquiv_apply] using hφ _ (mem_image_of_mem _ hx)
  have hcont_inv : Continuous e.symm := by
    refine continuous_of_continuousAt_zero e.symm.toAddMonoidHom ?_
    change Tendsto e.symm.toAddMonoidHom (𝓝 0) (𝓝 (e.symm.toAddMonoidHom 0))
    rw [map_zero]
    refine (hbasisW.tendsto_right_iff).2 ?_
    rintro ⟨Bw, ε⟩ ⟨hBw, hε⟩
    let B : Set E := (toWeakSpace 𝕜 E).symm '' Bw
    have himg : toWeakSpace 𝕜 E '' B = Bw := (toWeakSpace 𝕜 E).image_symm_image Bw
    have hB : IsVonNBounded 𝕜 B :=
      Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace.2 (himg.symm ▸ hBw)
    refine Filter.mem_of_superset (hbasisE.mem_of_mem (i := (B, ε)) ⟨hB, hε⟩)
      fun ψ hψ w hw ↦ ?_
    change ((weakSpaceStrongDualEquiv 𝕜 E).symm ψ) w ∈ Metric.closedBall (0 : 𝕜) ε
    simpa only [weakSpaceStrongDualEquiv_symm_apply] using
      hψ ((toWeakSpace 𝕜 E).symm w) (mem_image_of_mem _ hw)
  exact { e with continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

/-- **Example 5.13**: for $1 < q \le p < \infty$, the space
$E := (\ell_q)_w = \mathrm{WeakSpace}\;\mathbb{K}\;\ell_q(\mathbb{N}, \mathbb{K})$ satisfies:
(i) $E$ is not quasibarrelled, while $E'_\beta$ is topologically isomorphic to the Banach space
$\ell_{q^\ast}(\mathbb{N}, \mathbb{K})$ (and hence complete);
(ii) the image of the closed unit ball $B_{\ell_q}$ in $E$ is coarse $p$-limited yet not a
$p$-$(V^\ast)$ set. -/
theorem example_weakSpace_lp_coarsePLimited_not_isPVStarSet {𝕜 : Type*} [RCLike 𝕜] {q p : ℝ≥0∞}
    [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hq1 : 1 < q) (hqp : q ≤ p) (hp_top : p ≠ ∞) :
    let F := lp (fun _ : ℕ ↦ 𝕜) q
    let E := WeakSpace 𝕜 F
    let B : Set E := toWeakSpace 𝕜 F '' Metric.closedBall (0 : F) 1
    have : Fact (1 ≤ q.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
    ¬ QuasibarrelledSpace 𝕜 E ∧
      Nonempty (StrongDual 𝕜 E ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) q.conjExponent) ∧
      @CompleteSpace (StrongDual 𝕜 E)
        (IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)) ∧
      IsCoarsePLimited 𝕜 p B ∧
      ¬ IsPVStarSet 𝕜 p B := by
  dsimp only
  let F := lp (fun _ : ℕ ↦ 𝕜) q
  let E := WeakSpace 𝕜 F
  let B : Set E := toWeakSpace 𝕜 F '' Metric.closedBall (0 : F) 1
  have : Fact (1 ≤ q.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
  have hq_top : q ≠ ∞ := ne_top_of_le_ne_top hp_top hqp
  have hp1 : 1 < p := hq1.trans_le hqp
  let eDual : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F := weakSpaceStrongDualCLE 𝕜 F
  let iso : StrongDual 𝕜 E ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) q.conjExponent :=
    eDual.trans (lp.dualEquiv 𝕜 ℕ q.conjExponent q hq_top).symm.toContinuousLinearEquiv
  have hcomp : @CompleteSpace (StrongDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)) := by
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    refine ⟨fun {𝒢} h𝒢 ↦ ?_⟩
    have huc_to : UniformContinuous iso.toLinearMap.toAddMonoidHom :=
      uniformContinuous_of_continuousAt_zero iso.toLinearMap.toAddMonoidHom
        iso.continuous.continuousAt
    obtain ⟨z, hz⟩ := CompleteSpace.complete (h𝒢.map huc_to)
    refine ⟨iso.symm z, ?_⟩
    have hlim := (iso.symm.continuous.tendsto z).comp hz
    have hfun : (iso.symm ∘ iso.toLinearMap.toAddMonoidHom) = id :=
      funext fun φ ↦ iso.symm_apply_apply φ
    simpa only [hfun, Tendsto, Filter.map_id] using hlim
  have hB_coarse : IsCoarsePLimited 𝕜 p B :=
    isCoarsePLimited_toWeakSpace_of_isVonNBounded (NormedSpace.isVonNBounded_closedBall 𝕜 F 1)
  have hB_not_vstar : ¬ IsPVStarSet 𝕜 p B := fun hBV ↦ by
    let eF : ℕ → StrongDual 𝕜 F := fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) q n
    have heF_sum : WeakSpace.IsWeaklyPSummable 𝕜 p eF := fun Φ ↦ by
      obtain ⟨x, rfl⟩ := lp.surjective_inclusionInDoubleDual (𝕜 := 𝕜) (ι := ℕ) hq1 hq_top Φ
      exact lp.IsSeqInLpOrC0.of_ne_top hp_top ((lp.memℓp x).of_exponent_ge hqp)
    let χ : ℕ → StrongDual 𝕜 E := eDual.symm ∘ eF
    have hχ_sum : WeakSpace.IsWeaklyPSummable 𝕜 p χ :=
      heF_sum.comp_clm eDual.symm.toContinuousLinearMap
    obtain ⟨hfin, hlp⟩ := isPQVStarSet_iff.1 (isPVStarSet_iff.1 hBV) χ hχ_sum
    have hge1 (n : ℕ) : 1 ≤ dualSupNorm B (χ n) := by
      let u_n : F := lp.single q n (1 : 𝕜)
      have hu_mem : toWeakSpace 𝕜 F u_n ∈ B := mem_image_of_mem _ (by
        rw [mem_closedBall_zero_iff, lp.norm_single (zero_lt_one.trans hq1), norm_one])
      have hval : ‖χ n (toWeakSpace 𝕜 F u_n)‖ = 1 := by
        have happ : χ n (toWeakSpace 𝕜 F u_n) = eF n u_n := by
          change ((weakSpaceStrongDualEquiv 𝕜 F).symm (eF n)) (toWeakSpace 𝕜 F u_n) = _
          simp [weakSpaceStrongDualEquiv_symm_apply]
        rw [happ]
        change ‖(u_n : ℕ → 𝕜) n‖ = 1
        simp [u_n, lp.single_apply]
      exact hval ▸ norm_apply_le_dualSupNorm (hfin n) hu_mem
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 (lp.isSeqInLpOrC0_top_iff.1 hlp) (1 / 2) (by norm_num))
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)] at hlt
    linarith [hge1 N]
  have hnot_qb : ¬ QuasibarrelledSpace 𝕜 E := fun hqb ↦ by
    let _ : LocallyConvexSpace ℝ E := WeakBilin.locallyConvexSpace
    have : IsTopologicalAddGroup E :=
      (LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 F).flip).isTopologicalAddGroup
    have : ContinuousSMul 𝕜 E := by
      have hw := LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 F).flip
      exact hw.continuousSMul
    exact hB_not_vstar
      ((isPVStarSet_iff_isCoarsePLimited_of_quasibarrelled (E := E) hp1 hp_top).2 hB_coarse)
  exact ⟨hnot_qb, ⟨iso⟩, hcomp, hB_coarse, hB_not_vstar⟩

/-- Concrete non-vacuity witness for Example 5.13 at $q = p = 2$ over $\mathbb{R}$. -/
theorem example_weakSpace_lp_two_witness :
    let F := lp (fun _ : ℕ ↦ ℝ) 2
    let E := WeakSpace ℝ F
    let B : Set E := toWeakSpace ℝ F '' Metric.closedBall (0 : F) 1
    ¬ QuasibarrelledSpace ℝ E ∧
      IsCoarsePLimited ℝ 2 B ∧
      ¬ IsPVStarSet ℝ 2 B := by
  have h := example_weakSpace_lp_coarsePLimited_not_isPVStarSet (𝕜 := ℝ) (q := 2) (p := 2)
    (by norm_num) le_rfl (by norm_num)
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

end Lemma512AndExample513

/-! ### 2. Ruess's Theorem, Strict `(LF)`-Spaces, and Complemented `ℓ₁` Criteria (5.14 – 5.17) -/

section RosenthalAndComplementedLpOne

/-- **Theorem 5.14**: every Hausdorff locally complete locally convex space $E$
whose separable bounded subsets are metrizable has the Rosenthal property. -/
theorem hasRosenthalProperty_of_isLocallyComplete_of_metrizable {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    [IsLocallyComplete 𝕜 E]
    (hmetr : ∀ s : Set E, SeparableSpace s → IsVonNBounded 𝕜 s → MetrizableSpace s) :
    HasRosenthalProperty 𝕜 E :=
  HasRosenthalProperty.of_isLocallyComplete_of_metrizable hmetr

/-- **Theorem 5.14 (`onto` note, `main.tex`, line 1528)**: in any Hausdorff locally complete locally
convex space $E$, every $\ell_1$-sequence $x : \mathbb{N} \to E$ has closed span topologically
isomorphic **onto** $\ell_1(\mathbb{N}, \mathbb{K})$ sending $x_n \mapsto e_n$. -/
theorem ruess_onto_of_isLocallyComplete {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [IsLocallyComplete 𝕜 E]
    {x : ℕ → E} (hx : lp.IsEllOneSeq 𝕜 x) :
    ∃ R : (Submodule.span 𝕜 (Set.range x)).topologicalClosure ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1,
      ∀ n : ℕ, R ⟨x n, Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self n))⟩ = lp.single 1 n 1 := by
  have : ConvenientSpace E := (isLocallyComplete_iff_convenientSpace (𝕜 := 𝕜)).1 inferInstance
  obtain ⟨e, he, _⟩ := hx.onto_of_convenientSpace
  exact ⟨e, he⟩

/-- **Strict `(LF)`-space properties (`main.tex`, line 1528)**: if $E$ carries the strict inductive
limit topology of an increasing sequence of Fréchet steps `(S n, u n)`, then $E$ is Hausdorff,
barrelled, locally complete, every bounded subset of $E$ is metrizable, and $E$ has the Rosenthal
property. -/
theorem hasRosenthalProperty_of_strictLF {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {S : ℕ → Submodule 𝕜 E}
    {u : ∀ n, UniformSpace (S n)}
    (hS : LocallyConvex.IsStrictInductiveSystem S (fun n ↦ (u n).toTopologicalSpace))
    (hFrechet : ∀ n, @IsFrechetSpace 𝕜 (S n) _ _ _ (u n))
    (htE : (inferInstance : TopologicalSpace E) =
      LocallyConvex.strictInductiveTopology S (fun n ↦ (u n).toTopologicalSpace)) :
    T2Space E ∧ BarrelledSpace 𝕜 E ∧ IsLocallyComplete 𝕜 E ∧
      (∀ B : Set E, IsVonNBounded 𝕜 B → MetrizableSpace B) ∧
      HasRosenthalProperty 𝕜 E := by
  let τ : ∀ n, TopologicalSpace (S n) := fun n ↦ (u n).toTopologicalSpace
  have hcomp_step : ∀ n, @CompleteSpace (S n)
      (@IsTopologicalAddGroup.rightUniformSpace (S n) _ (τ n) (hS.isTopologicalAddGroup n)) :=
    fun n ↦ by
      let _ := u n; have hf := hFrechet n
      have := hf.isUniformAddGroup; have := hf.completeSpace
      rwa [@IsUniformAddGroup.rightUniformSpace_eq (S n) (u n) _ _]
  have ht2_step : ∀ n, @T2Space (S n) (τ n) := fun n ↦ (hFrechet n).t2Space
  have hclosed : LocallyConvex.HasClosedSteps S τ :=
    LocallyConvex.HasClosedSteps.of_completeSpace hS hcomp_step ht2_step
  have ht2 : T2Space E := by
    convert hS.t2Space hclosed ht2_step
  have hbar : BarrelledSpace 𝕜 E := by
    have hbar0 : @BarrelledSpace 𝕜 E _ _ _ (LocallyConvex.strictInductiveTopology S τ) :=
      hS.barrelledSpace fun n ↦ @IsFrechetSpace.barrelledSpace 𝕜 (S n) _ _ _ (u n) (hFrechet n)
    rwa [← htE] at hbar0
  have hcompE : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E) := by
    have hcomp0 : @CompleteSpace E (@IsTopologicalAddGroup.rightUniformSpace E _
        (LocallyConvex.strictInductiveTopology S τ)
        (LocallyConvex.strictInductiveTopology_isTopologicalAddGroup S τ)) :=
      hS.completeSpace hclosed hcomp_step
    convert hcomp0
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hconvE : ConvenientSpace E := by
    let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    exact CompleteSpace.convenientSpace
  have hloc : IsLocallyComplete 𝕜 E := (isLocallyComplete_iff_convenientSpace (𝕜 := 𝕜)).2 hconvE
  have hmetr_bdd : ∀ B : Set E, IsVonNBounded 𝕜 B → MetrizableSpace B := fun B hB ↦ by
    have hB' : @IsVonNBounded 𝕜 E _ _ _ (LocallyConvex.strictInductiveTopology S τ) B := by
      rwa [← htE]
    obtain ⟨N, hBN, _⟩ := (hS.isRegularInductiveLimit hclosed B).1 hB'
    let _ : UniformSpace (S N) := u N
    have hfN := hFrechet N
    have : IsCompletelyMetrizableSpace (S N) := hfN.isCompletelyMetrizableSpace
    have hind0 : @Topology.IsInducing (S N) E (τ N)
        (LocallyConvex.strictInductiveTopology S τ) (S N).subtype :=
      hS.isInducing_subtype hclosed N
    have hind : @Topology.IsInducing (S N) E (τ N) inferInstance (S N).subtype := by
      rwa [htE]
    let emb : B → {x : S N | (x : E) ∈ B} := fun b ↦ ⟨⟨b.1, hBN b.2⟩, b.2⟩
    have hemb : Topology.IsEmbedding emb := by
      refine ⟨?_, fun b₁ b₂ h ↦ Subtype.ext (congrArg (fun z ↦ (z.1 : E)) h)⟩
      exact (hind.comp Topology.IsInducing.subtypeVal).of_comp_iff.1
        Topology.IsInducing.subtypeVal
    exact hemb.metrizableSpace
  have hros : HasRosenthalProperty 𝕜 E :=
    HasRosenthalProperty.of_isLocallyComplete_of_metrizable fun s _ hs ↦ hmetr_bdd s hs
  exact ⟨ht2, hbar, hloc, hmetr_bdd, hros⟩

/-- A submodule `H ≤ E` is *complemented* in `E` if there exists a continuous linear retraction
`P : E →L[𝕜] H` fixing every `h : H`. -/
def HasComplementedSubspace {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (H : Submodule 𝕜 E) : Prop :=
  ∃ P : E →L[𝕜] H, ∀ h : H, P (h : E) = h

theorem hasComplementedSubspace_def {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (H : Submodule 𝕜 E) :
    HasComplementedSubspace H = (∃ P : E →L[𝕜] H, ∀ h : H, P (h : E) = h) := by rfl

theorem hasComplementedSubspace_iff {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] {H : Submodule 𝕜 E} :
    HasComplementedSubspace H ↔ ∃ P : E →L[𝕜] H, ∀ h : H, P (h : E) = h := Iff.rfl

private noncomputable def lpOneSubseqProjCLM (𝕜 : Type*) [RCLike 𝕜] {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := by
  have hbound (z : lp (fun _ : ℕ ↦ 𝕜) 1) (s : Finset ℕ) :
      ∑ k ∈ s, ‖(z : ℕ → 𝕜) (φ k)‖ ≤ ‖z‖ := by
    have himg : ∑ k ∈ s, ‖(z : ℕ → 𝕜) (φ k)‖ = ∑ m ∈ s.image φ, ‖(z : ℕ → 𝕜) m‖ :=
      (Finset.sum_image (f := fun m ↦ ‖(z : ℕ → 𝕜) m‖) fun a _ b _ hab ↦ hφ.injective hab).symm
    rw [himg]
    exact ((lp.hasSum_norm_one z).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans_eq
      (lp.hasSum_norm_one z).tsum_eq
  exact LinearMap.mkContinuous
    { toFun := fun z ↦ ⟨fun k ↦ z (φ k),
        memℓp_gen' fun s ↦ by simpa using hbound z s⟩
      map_add' := fun z₁ z₂ ↦ by ext k; rfl
      map_smul' := fun c z ↦ by ext k; rfl }
    1 fun z ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le zero_lt_one (norm_nonneg z) fun s ↦ by
        simpa using hbound z s

private lemma lpOneSubseqProjCLM_single {𝕜 : Type*} [RCLike 𝕜] {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (k : ℕ) :
    lpOneSubseqProjCLM 𝕜 hφ (lp.single 1 (φ k) 1) = lp.single 1 k 1 := by
  ext m
  change (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (φ k) (1 : 𝕜)) (φ m) =
    (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 k (1 : 𝕜)) m
  by_cases hmk : m = k
  · subst hmk; simp [lp.single_apply]
  · have hne : φ m ≠ φ k := hφ.injective.ne hmk
    simp [lp.single_apply, hmk, hne]

/-- **Theorem 5.15 `(i) → (ii)`**: no coarse $1$-limited subset $A$ of a
topological vector space $E$ contains an $\ell_1$-sequence whose closed span is complemented in
$E$. -/
theorem not_exists_isEllOneSeq_complemented_of_isCoarsePLimited_one {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
    {A : Set E} (hA : IsCoarsePLimited 𝕜 1 A) :
    ¬ ∃ x : ℕ → E, (∀ n, x n ∈ A) ∧ lp.IsEllOneSeq 𝕜 x ∧
      HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure := by
  rintro ⟨x, hxA, ⟨S, R, hR⟩, P, hP⟩
  let T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := S.subtypeL.comp (R.toContinuousLinearMap.comp P)
  have hTx (n : ℕ) : T (x n) = lp.single 1 n 1 := by
    let xn : (Submodule.span 𝕜 (Set.range x)).topologicalClosure :=
      ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
    change (R (P (xn : E)) : lp (fun _ : ℕ ↦ 𝕜) 1) = _
    rw [hP xn, hR n]
  have hcpt : IsCompact (closure (T '' A)) :=
    (isCoarsePLimited_of_ne_top ENNReal.one_ne_top).1 hA T
  have hseq : ∀ n : ℕ, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n 1 ∈ closure (T '' A) := fun n ↦
    subset_closure (hTx n ▸ mem_image_of_mem T (hxA n))
  obtain ⟨z, _, ψ, hψ, hlim⟩ := hcpt.isSeqCompact hseq
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
  have hlt := hK K le_rfl (K + 1) (Nat.le_succ K)
  dsimp only [Function.comp_apply] at hlt
  have hne : ψ K ≠ ψ (K + 1) := (hψ (Nat.lt_succ_self K)).ne
  have hge : (1 : ℝ) ≤ dist (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (ψ K) 1)
      (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 (ψ (K + 1)) 1) := by
    let diff : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 (ψ K) 1 - lp.single 1 (ψ (K + 1)) 1
    rw [dist_eq_norm, ← (lp.hasSum_norm_one diff).tsum_eq]
    have hterm : ‖diff (ψ K)‖ = 1 := by simp [diff, lp.single_apply, hne]
    exact hterm ▸ (lp.hasSum_norm_one diff).summable.le_tsum (ψ K) fun _ _ ↦ norm_nonneg _
  linarith

/-- **Theorem 5.15 `(i) ↔ (ii)`**: in a Hausdorff locally complete locally
convex space $E$ whose separable bounded sets are metrizable, a bounded subset $A \subseteq E$ is
coarse $1$-limited if and only if $A$ contains no $\ell_1$-sequence whose closed span is
complemented in $E$. -/
theorem isCoarsePLimited_one_iff_not_exists_isEllOneSeq_complemented {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    [IsLocallyComplete 𝕜 E]
    (hmetr : ∀ s : Set E, SeparableSpace s → IsVonNBounded 𝕜 s → MetrizableSpace s)
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    IsCoarsePLimited 𝕜 1 A ↔
      ¬ ∃ x : ℕ → E, (∀ n, x n ∈ A) ∧ lp.IsEllOneSeq 𝕜 x ∧
        HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure := by
  refine ⟨not_exists_isEllOneSeq_complemented_of_isCoarsePLimited_one, fun hno ↦ ?_⟩
  by_contra hnot_coarse
  rw [isCoarsePLimited_of_ne_top ENNReal.one_ne_top] at hnot_coarse
  push Not at hnot_coarse
  obtain ⟨T, hT_ncpt⟩ := hnot_coarse
  have hTA_bdd : IsBounded (T '' A) := (NormedSpace.isVonNBounded_iff 𝕜).1 (hA.image T)
  obtain ⟨y, P₀, hy_mem, hy_ell1, _, hP₀_range, hP₀_fix⟩ :=
    lp.exists_isEllOneSeq_complemented_of_not_isCompact_closure hTA_bdd hT_ncpt
  choose x hxA hTx using hy_mem
  have hx_bdd : IsVonNBounded 𝕜 (Set.range x) :=
    hA.subset (by rintro _ ⟨n, rfl⟩; exact hxA n)
  have hros := HasRosenthalProperty.of_isLocallyComplete_of_metrizable hmetr
  obtain ⟨φ, hφ, hwc_or_l1⟩ := hros.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq x hx_bdd
  have hxφ_ell1 : lp.IsEllOneSeq 𝕜 (x ∘ φ) := hwc_or_l1.resolve_left fun hwc ↦ by
    have hyφ_wc : WeakSpace.IsWeaklyCauchySeq 𝕜 (y ∘ φ) := by
      have heq : T ∘ (x ∘ φ) = y ∘ φ := funext fun k ↦ hTx (φ k)
      exact heq ▸ hwc.comp_clm T
    exact (hy_ell1.comp_strictMono hφ).not_isWeaklyCauchySeq hyφ_wc
  obtain ⟨R, hR⟩ := ruess_onto_of_isLocallyComplete hxφ_ell1
  obtain ⟨R₀, hR₀⟩ := hy_ell1.onto_of_completeSpace
  let H₀ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  let Lx : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range (x ∘ φ))).topologicalClosure
  have hP₀_mem (z : lp (fun _ : ℕ ↦ 𝕜) 1) : P₀ z ∈ H₀ := by
    change P₀ z ∈ (Submodule.span 𝕜 (Set.range y)).topologicalClosure
    rw [← hP₀_range]
    exact LinearMap.mem_range_self P₀.toLinearMap z
  let Jφ : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 :=
    (lpOneSubseqProjCLM 𝕜 hφ).comp (R₀.toContinuousLinearMap.comp (P₀.codRestrict H₀ hP₀_mem))
  let PE : E →L[𝕜] Lx := R.symm.toContinuousLinearMap.comp (Jφ.comp T)
  have hPE_xk (k : ℕ) : PE (x (φ k)) =
      ⟨x (φ k), Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self k))⟩ := by
    have hyk_mem : y (φ k) ∈ H₀ :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self (φ k)))
    have hcod : P₀.codRestrict H₀ hP₀_mem (T (x (φ k))) = ⟨y (φ k), hyk_mem⟩ :=
      Subtype.ext (by change P₀ (T (x (φ k))) = y (φ k); rw [hTx (φ k), hP₀_fix _ hyk_mem])
    have hJ : Jφ (T (x (φ k))) = lp.single 1 k 1 := by
      dsimp only [Jφ]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hcod]
      change lpOneSubseqProjCLM 𝕜 hφ (R₀ ⟨y (φ k), hyk_mem⟩) = _
      rw [hR₀ (φ k), lpOneSubseqProjCLM_single hφ k]
    dsimp only [PE]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ]
    exact R.symm_apply_eq.2 (hR k).symm
  have hPE_fix : ∀ v : Lx, PE (v : E) = v := by
    have hspan : ∀ u (hu : u ∈ Submodule.span 𝕜 (Set.range (x ∘ φ))),
        PE u = ⟨u, Submodule.le_topologicalClosure _ hu⟩ := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ hm => obtain ⟨k, rfl⟩ := hm; exact hPE_xk k
      | zero =>
        have h0 : (⟨0, Submodule.le_topologicalClosure _ (Submodule.zero_mem _)⟩ : Lx) = 0 := rfl
        rw [map_zero, h0]
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        have hadd : (⟨u₁ + u₂, Submodule.le_topologicalClosure _ (add_mem hu₁ hu₂)⟩ : Lx) =
            ⟨u₁, Submodule.le_topologicalClosure _ hu₁⟩ +
              ⟨u₂, Submodule.le_topologicalClosure _ hu₂⟩ := rfl
        rw [map_add, ih₁, ih₂, hadd]
      | smul c u hu ih =>
        have hsm : (⟨c • u, Submodule.le_topologicalClosure _ (Submodule.smul_mem _ c hu)⟩ : Lx) =
            c • ⟨u, Submodule.le_topologicalClosure _ hu⟩ := rfl
        rw [map_smul, ih, hsm]
    let S_sub : Set Lx := Subtype.val ⁻¹' (Submodule.span 𝕜 (Set.range (x ∘ φ)) : Set E)
    have hcl_sub : closure S_sub = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      have himg : (Subtype.val : Lx → E) '' S_sub =
          (Submodule.span 𝕜 (Set.range (x ∘ φ)) : Set E) :=
        Subset.antisymm (image_preimage_subset _ _) fun z hz ↦
          ⟨⟨z, Submodule.le_topologicalClosure _ hz⟩, hz, rfl⟩
      change (v : E) ∈ closure ((Subtype.val : Lx → E) '' S_sub)
      rw [himg]; exact v.2
    have hcl_eq : IsClosed {v : Lx | PE (v : E) = v} :=
      isClosed_eq (PE.continuous.comp continuous_subtype_val) continuous_id
    have hsub_eq : S_sub ⊆ {v : Lx | PE (v : E) = v} := fun v hv ↦ hspan v.1 hv
    intro v
    exact (hcl_eq.closure_subset_iff.2 hsub_eq) (hcl_sub.symm ▸ Set.mem_univ v)
  exact hno ⟨x ∘ φ, fun k ↦ hxA (φ k), hxφ_ell1, PE, hPE_fix⟩

/-- **Theorem 5.15 (`\label{t:image-l1}`, barrelled equivalence `(i) ↔ (ii) ↔ (iii)`)**: if in
addition $E$ is barrelled, then coarse $1$-limitedness, absence of complemented $\ell_1$-sequences,
and $(1, \infty)$-limitedness are all equivalent for bounded subsets $A \subseteq E$. -/
theorem tfae_isCoarsePLimited_one_of_barrelled {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [IsLocallyComplete 𝕜 E]
    [BarrelledSpace 𝕜 E]
    (hmetr : ∀ s : Set E, SeparableSpace s → IsVonNBounded 𝕜 s → MetrizableSpace s)
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    List.TFAE
      [ IsCoarsePLimited 𝕜 1 A,
        ¬ ∃ x : ℕ → E, (∀ n, x n ∈ A) ∧ lp.IsEllOneSeq 𝕜 x ∧
          HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure,
        IsPQLimited 𝕜 1 ∞ A ] := by
  tfae_have 1 ↔ 2 := isCoarsePLimited_one_iff_not_exists_isEllOneSeq_complemented hmetr hA
  tfae_have 3 ↔ 1 := isPQLimited_one_top_iff_isCoarsePLimited_one hA
  tfae_finish

/-- **Corollary 5.16**: if $E$ is a strict `(LF)`-space
containing no complemented $\ell_1$-sequence, then every bounded subset $A \subseteq E$ is both
coarse $1$-limited and $(1, \infty)$-limited. -/
theorem isCoarsePLimited_and_isPQLimited_of_strictLF {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    {S : ℕ → Submodule 𝕜 E} {u : ∀ n, UniformSpace (S n)}
    (hS : LocallyConvex.IsStrictInductiveSystem S (fun n ↦ (u n).toTopologicalSpace))
    (hFrechet : ∀ n, @IsFrechetSpace 𝕜 (S n) _ _ _ (u n))
    (htE : (inferInstance : TopologicalSpace E) =
      LocallyConvex.strictInductiveTopology S (fun n ↦ (u n).toTopologicalSpace))
    (hno_l1 : ¬ ∃ x : ℕ → E, lp.IsEllOneSeq 𝕜 x ∧
      HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure)
    {A : Set E} (hA : IsVonNBounded 𝕜 A) :
    IsCoarsePLimited 𝕜 1 A ∧ IsPQLimited 𝕜 1 ∞ A := by
  obtain ⟨ht2, hbar, hloc, hmetr, _⟩ :=
    hasRosenthalProperty_of_strictLF hS hFrechet htE
  have := ht2; have := hbar; have := hloc
  have htfae := tfae_isCoarsePLimited_one_of_barrelled (fun s _ hs ↦ hmetr s hs) hA
  have h2 : ¬ ∃ x : ℕ → E, (∀ n, x n ∈ A) ∧ lp.IsEllOneSeq 𝕜 x ∧
      HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure :=
    fun ⟨x, _, hx_l1, hcomp⟩ ↦ hno_l1 ⟨x, hx_l1, hcomp⟩
  have hcoarse : IsCoarsePLimited 𝕜 1 A := (htfae.out 2 1).1 h2
  exact ⟨hcoarse, (htfae.out 1 3).1 hcoarse⟩

/-- **Corollary 5.17 (`\label{c:operator-Banach-l1}`, set equality)**: in a Banach space $E$
containing no complemented $\ell_1$-sequence, a subset $A \subseteq E$ is bounded if and only if
$A$ is coarse $1$-limited. -/
theorem isBounded_iff_isCoarsePLimited_one_of_banach {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hno_l1 : ¬ ∃ x : ℕ → E, lp.IsEllOneSeq 𝕜 x ∧
      HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure)
    {A : Set E} : IsBounded A ↔ IsCoarsePLimited 𝕜 1 A := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
  have : ConvenientSpace E := CompleteSpace.convenientSpace
  have : IsLocallyComplete 𝕜 E := (isLocallyComplete_iff_convenientSpace (𝕜 := 𝕜)).2 inferInstance
  refine ⟨fun hAbdd ↦ ?_, fun hAc ↦ (NormedSpace.isVonNBounded_iff 𝕜).1 hAc.isVonNBounded⟩
  have hAvon : IsVonNBounded 𝕜 A := (NormedSpace.isVonNBounded_iff 𝕜).2 hAbdd
  exact (isCoarsePLimited_one_iff_not_exists_isEllOneSeq_complemented
    (fun s _ _ ↦ inferInstance) hAvon).2 fun ⟨x, _, hx_l1, hcomp⟩ ↦ hno_l1 ⟨x, hx_l1, hcomp⟩

/-- **Corollary 5.17 (`\label{c:operator-Banach-l1}`, operator compactness)**: if $E$ is a Banach
space containing no complemented $\ell_1$-sequence, then every operator
$T \in \mathcal{L}(E, \ell_1(\mathbb{N}, \mathbb{K}))$ is compact. -/
theorem isCompactOperator_lp_one_of_banach {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E]
    (hno_l1 : ¬ ∃ x : ℕ → E, lp.IsEllOneSeq 𝕜 x ∧
      HasComplementedSubspace (Submodule.span 𝕜 (Set.range x)).topologicalClosure)
    (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    IsCompactOperator T ∧ IsCompactLCSOp T := by
  have hball_coarse : IsCoarsePLimited 𝕜 1 (Metric.closedBall (0 : E) 1) :=
    (isBounded_iff_isCoarsePLimited_one_of_banach hno_l1).1 isBounded_closedBall
  have hcpt : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    (isCoarsePLimited_of_ne_top ENNReal.one_ne_top).1 hball_coarse T
  refine ⟨⟨closure (T '' Metric.closedBall (0 : E) 1), hcpt, ?_⟩,
    isCompactLCSOp_iff.2 ⟨Metric.closedBall (0 : E) 1, Metric.closedBall_mem_nhds 0 one_pos, hcpt⟩⟩
  exact Filter.mem_map.2 (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos)
    fun x hx ↦ subset_closure (mem_image_of_mem T hx))

end RosenthalAndComplementedLpOne

/-! ### 3. Pointwise `(c₀)_p` Counterexample and Banach Corollary (5.18 – 5.19) -/

section Example518AndCorollary519

/-- The space `(c₀)_p` of null sequences `C₀(ℕ, 𝕜)` endowed with the pointwise topology induced
from `ℕ → 𝕜` (**Example 5.18**). -/
@[ext]
structure PointwiseC0 (𝕜 : Type*) [NormedField 𝕜] where
  /-- Underlying null sequence in `C₀(ℕ, 𝕜)`. -/
  toC0 : C₀(ℕ, 𝕜)

namespace PointwiseC0

section Instances
variable {𝕜 : Type*} [RCLike 𝕜]

instance instAddCommGroup : AddCommGroup (PointwiseC0 𝕜) where
  add x y := ⟨x.toC0 + y.toC0⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toC0⟩
  sub x y := ⟨x.toC0 - y.toC0⟩
  nsmul n x := ⟨n • x.toC0⟩
  zsmul n x := ⟨n • x.toC0⟩
  add_assoc x y z := PointwiseC0.ext (add_assoc x.toC0 y.toC0 z.toC0)
  zero_add x := PointwiseC0.ext (zero_add x.toC0)
  add_zero x := PointwiseC0.ext (add_zero x.toC0)
  neg_add_cancel x := PointwiseC0.ext (neg_add_cancel x.toC0)
  add_comm x y := PointwiseC0.ext (add_comm x.toC0 y.toC0)
  sub_eq_add_neg x y := PointwiseC0.ext (sub_eq_add_neg x.toC0 y.toC0)
  nsmul_zero x := PointwiseC0.ext (zero_smul ℕ x.toC0)
  nsmul_succ n x := PointwiseC0.ext (succ_nsmul x.toC0 n)
  zsmul_zero' x := PointwiseC0.ext (zero_smul ℤ x.toC0)
  zsmul_succ' n x := PointwiseC0.ext (SubNegMonoid.zsmul_succ' n x.toC0)
  zsmul_neg' n x := PointwiseC0.ext (SubNegMonoid.zsmul_neg' n x.toC0)

instance instModule : Module 𝕜 (PointwiseC0 𝕜) where
  smul c x := ⟨c • x.toC0⟩
  one_smul x := PointwiseC0.ext (one_smul 𝕜 x.toC0)
  mul_smul a b x := PointwiseC0.ext (mul_smul a b x.toC0)
  smul_zero c := PointwiseC0.ext (smul_zero c)
  smul_add c x y := PointwiseC0.ext (smul_add c x.toC0 y.toC0)
  add_smul a b x := PointwiseC0.ext (add_smul a b x.toC0)
  zero_smul x := PointwiseC0.ext (zero_smul 𝕜 x.toC0)

instance instModuleReal : Module ℝ (PointwiseC0 𝕜) where
  smul r x := ⟨(r : 𝕜) • x.toC0⟩
  one_smul x := PointwiseC0.ext (by change ((1 : ℝ) : 𝕜) • x.toC0 = x.toC0; simp)
  mul_smul r s x := PointwiseC0.ext (by
    change (((r * s : ℝ) : 𝕜) • x.toC0) = (r : 𝕜) • (s : 𝕜) • x.toC0
    push_cast; exact mul_smul _ _ _)
  smul_zero r := PointwiseC0.ext (smul_zero (r : 𝕜))
  smul_add r x y := PointwiseC0.ext (smul_add (r : 𝕜) x.toC0 y.toC0)
  add_smul r s x := PointwiseC0.ext (by
    change (((r + s : ℝ) : 𝕜) • x.toC0) = (r : 𝕜) • x.toC0 + (s : 𝕜) • x.toC0
    push_cast; exact add_smul _ _ _)
  zero_smul x := PointwiseC0.ext (by change ((0 : ℝ) : 𝕜) • x.toC0 = 0; simp)

instance instIsScalarTower : IsScalarTower ℝ 𝕜 (PointwiseC0 𝕜) :=
  ⟨fun r c x ↦ PointwiseC0.ext (by
    change ((r • c : 𝕜) • x.toC0) = (r : 𝕜) • c • x.toC0
    rw [RCLike.real_smul_eq_coe_mul, mul_smul])⟩

/-- Pointwise topology on `PointwiseC0 𝕜` induced from `ℕ → 𝕜`. -/
instance instTopologicalSpace : TopologicalSpace (PointwiseC0 𝕜) :=
  TopologicalSpace.induced (fun x : PointwiseC0 𝕜 ↦ (x.toC0 : ℕ → 𝕜)) Pi.topologicalSpace

private def toPiLinear : PointwiseC0 𝕜 →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x n := x.toC0 n
  map_add' x y := FunLike.coe_add x.toC0 y.toC0
  map_smul' c x := FunLike.coe_smul c x.toC0

private lemma isInducing_toPi : Topology.IsInducing (toPiLinear (𝕜 := 𝕜)) := ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (PointwiseC0 𝕜) :=
  Topology.IsInducing.isTopologicalAddGroup (toPiLinear (𝕜 := 𝕜)).toAddMonoidHom isInducing_toPi

instance instContinuousSMul : ContinuousSMul 𝕜 (PointwiseC0 𝕜) :=
  Topology.IsInducing.continuousSMul isInducing_toPi continuous_id
    fun {c} {x} ↦ FunLike.coe_smul c x.toC0

instance instT2Space : T2Space (PointwiseC0 𝕜) :=
  (Topology.IsEmbedding.mk isInducing_toPi fun _ _ h ↦
    PointwiseC0.ext (DFunLike.ext _ _ (congr_fun h))).t2Space

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (PointwiseC0 𝕜) :=
  LocallyConvexSpace.induced ((toPiLinear (𝕜 := 𝕜)).restrictScalars ℝ)

end Instances
end PointwiseC0

/-- Quadratic box $B = \{ x \in (c_0)_p : \|x_n\| \le (n + 1)^2 \;\forall n \in \mathbb{N} \}$
of **Example 5.18**. -/
def pointwiseC0QuadBox (𝕜 : Type*) [RCLike 𝕜] : Set (PointwiseC0 𝕜) :=
  {x : PointwiseC0 𝕜 | ∀ n : ℕ, ‖x.toC0 n‖ ≤ ((n + 1 : ℝ) ^ 2)}

theorem pointwiseC0QuadBox_def (𝕜 : Type*) [RCLike 𝕜] :
    pointwiseC0QuadBox 𝕜 = {x : PointwiseC0 𝕜 | ∀ n : ℕ, ‖x.toC0 n‖ ≤ ((n + 1 : ℝ) ^ 2)} := by
  rfl

@[simp] theorem mem_pointwiseC0QuadBox {𝕜 : Type*} [RCLike 𝕜] {x : PointwiseC0 𝕜} :
    x ∈ pointwiseC0QuadBox 𝕜 ↔ ∀ n : ℕ, ‖x.toC0 n‖ ≤ ((n + 1 : ℝ) ^ 2) := Iff.rfl

private lemma finiteDimensional_range_pointwiseC0_to_normed {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : PointwiseC0 𝕜 →L[𝕜] Y) :
    FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) := by
  have hpre : T ⁻¹' Metric.ball (0 : Y) 1 ∈ 𝓝 (0 : PointwiseC0 𝕜) :=
    T.continuous.continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds (0 : Y) one_pos)
  rw [nhds_induced, show (0 : PointwiseC0 𝕜).toC0 = 0 from rfl, FunLike.coe_zero,
    nhds_pi, Filter.mem_comap] at hpre
  obtain ⟨W, hW, hW_sub⟩ := hpre
  obtain ⟨F, hF_fin, U_fam, hU_nhds, hFU⟩ := Filter.mem_pi.1 hW
  have : Finite ↥F := hF_fin.to_subtype
  have hker : {x : PointwiseC0 𝕜 | ∀ i ∈ F, x.toC0 i = 0} ⊆ LinearMap.ker T.toLinearMap := by
    intro x hx; by_contra hTx
    have hTx0 : T x ≠ 0 := hTx
    have hpos : 0 < ‖T x‖ := norm_pos_iff.2 hTx0
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (‖T x‖⁻¹)
    have hmem_pi : ((c • x).toC0 : ℕ → 𝕜) ∈ Set.pi F U_fam := fun i hi ↦ by
      have h0 : (c • x).toC0 i = 0 := by
        change c * x.toC0 i = 0; rw [hx i hi, mul_zero]
      rw [h0]; exact mem_of_mem_nhds (hU_nhds i)
    have hball : T (c • x) ∈ Metric.ball (0 : Y) 1 := hW_sub (hFU hmem_pi)
    rw [Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc1 : 1 < ‖c‖ * ‖T x‖ := by
      simpa [inv_mul_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_right hc hpos
    linarith
  let Φ : PointwiseC0 𝕜 →ₗ[𝕜] (↥F → 𝕜) :=
    { toFun := fun x i ↦ x.toC0 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hkerΦ : LinearMap.ker Φ ≤ LinearMap.ker T.toLinearMap := fun x hx ↦
    hker fun i hi ↦ congr_fun hx ⟨i, hi⟩
  have : FiniteDimensional 𝕜 (LinearMap.range Φ) := Submodule.finiteDimensional_of_le le_top
  have : FiniteDimensional 𝕜 (PointwiseC0 𝕜 ⧸ LinearMap.ker Φ) :=
    Φ.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional 𝕜 (PointwiseC0 𝕜 ⧸ LinearMap.ker T.toLinearMap) :=
    Module.Finite.of_surjective _ (Submodule.factor_surjective hkerΦ)
  exact T.toLinearMap.quotKerEquivRange.finiteDimensional

/-- **Example 5.18**: in $E = (c_0)_p$ (`PointwiseC0 𝕜`),
the box $B = \mathrm{pointwiseC0QuadBox}\;\mathbb{K}$ is von Neumann bounded and coarse $p$-limited
for every $p \in [1, \infty]$, yet $B$ is **not** $(1, \infty)$-limited (and hence $(c_0)_p$ is not
barrelled). -/
theorem pointwiseC0QuadBox_isCoarsePLimited_not_isPQLimited_one_top.{u} {𝕜 : Type u} [RCLike 𝕜] :
    IsVonNBounded 𝕜 (pointwiseC0QuadBox 𝕜) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsCoarsePLimited 𝕜 p (pointwiseC0QuadBox 𝕜)) ∧
      ¬ IsPQLimited 𝕜 1 ∞ (pointwiseC0QuadBox 𝕜) ∧
      ¬ BarrelledSpace 𝕜 (PointwiseC0 𝕜) := by
  have hB_bdd : IsVonNBounded 𝕜 (pointwiseC0QuadBox 𝕜) := fun U hU ↦ by
    rw [nhds_induced, show (0 : PointwiseC0 𝕜).toC0 = 0 from rfl, FunLike.coe_zero, nhds_pi,
      Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨F, hF_fin, U_fam, hU_nhds, hFU⟩ := Filter.mem_pi.1 hW
    have hex_r (i : ℕ) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : 𝕜) r ⊆ U_fam i :=
      Metric.nhds_basis_closedBall.mem_iff.1 (hU_nhds i)
    choose r hr_pos hr_sub using hex_r
    let M : ℝ := ∑ i ∈ hF_fin.toFinset, ((i : ℝ) + 1) ^ 2 / r i + 1
    filter_upwards [eventually_ne_cobounded (0 : 𝕜),
      (isBounded_closedBall (x := (0 : 𝕜)) (r := M))] with c hc0 hcM x hx
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hcM
    rw [mem_smul_set_iff_inv_smul_mem₀ hc0]
    refine hWU (hFU fun i hi ↦ hr_sub i ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖c⁻¹ * x.toC0 i‖ ≤ r i
    rw [norm_mul, norm_inv]
    have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.2 hc0
    rw [inv_mul_le_iff₀ hnorm_pos, ← div_le_iff₀ (hr_pos i)]
    have hle_sum : ((i : ℝ) + 1) ^ 2 / r i ≤ ∑ j ∈ hF_fin.toFinset, ((j : ℝ) + 1) ^ 2 / r j :=
      Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 / r j)
        (fun j _ ↦ div_nonneg (by positivity) (hr_pos j).le) (hF_fin.mem_toFinset.2 hi)
    have hx_le : ‖x.toC0 i‖ / r i ≤ ((i : ℝ) + 1) ^ 2 / r i :=
      div_le_div_of_nonneg_right (by simpa using hx i) (hr_pos i).le
    linarith
  have hcompact_normed {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
      (T : PointwiseC0 𝕜 →L[𝕜] Y) : IsCompact (closure (T '' pointwiseC0QuadBox 𝕜)) := by
    let V : Submodule 𝕜 Y := LinearMap.range T.toLinearMap
    have : FiniteDimensional 𝕜 V := finiteDimensional_range_pointwiseC0_to_normed T
    have : ProperSpace V := FiniteDimensional.proper 𝕜 V
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      ((NormedSpace.isVonNBounded_iff 𝕜).1 (hB_bdd.image T))
    have hVcpt : IsCompact ((Subtype.val : V → Y) ''
        closure (Subtype.val ⁻¹' (T '' pointwiseC0QuadBox 𝕜))) :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure
        (isBounded_iff_forall_norm_le.2 ⟨C, fun v hv ↦ hC v.1 hv⟩).closure).image
        continuous_subtype_val
    exact hVcpt.of_isClosed_subset isClosed_closure <| closure_minimal
      (by rintro _ ⟨w, hw, rfl⟩
          exact ⟨⟨T w, ⟨w, rfl⟩⟩, subset_closure (mem_image_of_mem T hw), rfl⟩)
      hVcpt.isClosed
  have hcoarse : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsCoarsePLimited 𝕜 p (pointwiseC0QuadBox 𝕜) :=
    fun p _ ↦ by
      rcases eq_or_ne p ∞ with rfl | hp
      · exact isCoarsePLimited_top_iff.2 fun T ↦ hcompact_normed T
      · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦ hcompact_normed T
  have hnot_lim : ¬ IsPQLimited 𝕜 1 ∞ (pointwiseC0QuadBox 𝕜) := fun hlim ↦ by
    let χ : ℕ → StrongDual 𝕜 (PointwiseC0 𝕜) := fun n ↦
      { toLinearMap :=
          { toFun := fun x ↦ ((((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) • x.toC0 n
            map_add' := fun x y ↦ by
              change ((((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) • (x.toC0 n + y.toC0 n) = _
              exact smul_add _ _ _
            map_smul' := fun c x ↦ by
              change ((((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) • (c * x.toC0 n) =
                c * (((((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) • x.toC0 n)
              rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
              ring }
        cont := continuous_const.smul ((continuous_apply n).comp continuous_induced_dom) }
    have hχ_w1 : WeakDual.IsWeakStarPSummable 𝕜 1 χ := fun x ↦ by
      refine lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_gen ?_)
      simp_rw [ENNReal.toReal_one, Real.rpow_one]
      have hsq : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.2 one_lt_two
      have hshift : Summable (fun n : ℕ ↦ ‖x.toC0‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) := by
        have hs := (summable_nat_add_iff 1).2 hsq
        exact (hs.mul_left ‖x.toC0‖).congr fun n ↦ by push_cast; ring
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hshift
      change ‖((((n : ℝ) + 1) ^ 2)⁻¹ : ℝ) • x.toC0 n‖ ≤ ‖x.toC0‖ * (((n : ℝ) + 1) ^ 2)⁻¹
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm x.toC0 n)
        (by positivity)
    obtain ⟨hfin, hlp⟩ := isPQLimited_iff.1 hlim χ hχ_w1
    have hge1 (n : ℕ) : 1 ≤ dualSupNorm (pointwiseC0QuadBox 𝕜) (χ n) := by
      let r_n : ℝ := ((n : ℝ) + 1) ^ 2
      have hr_pos : 0 < r_n := by positivity
      let xn : PointwiseC0 𝕜 := ⟨(r_n : 𝕜) • ZeroAtInftyContinuousMap.single n (1 : 𝕜)⟩
      have hxn_mem : xn ∈ pointwiseC0QuadBox 𝕜 := fun k ↦ by
        change ‖(r_n : 𝕜) * ZeroAtInftyContinuousMap.single n (1 : 𝕜) k‖ ≤ ((k : ℝ) + 1) ^ 2
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
        by_cases hkn : k = n
        · subst hkn; simp [r_n]
        · rw [ZeroAtInftyContinuousMap.coe_single, Pi.single_eq_of_ne hkn, norm_zero, mul_zero]
          positivity
      have hval : ‖χ n xn‖ = 1 := by
        change ‖r_n⁻¹ • ((r_n : 𝕜) * ZeroAtInftyContinuousMap.single n (1 : 𝕜) n)‖ = 1
        rw [ZeroAtInftyContinuousMap.single_eq_same, mul_one, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.2 hr_pos.le), RCLike.norm_ofReal, abs_of_pos hr_pos,
          inv_mul_cancel₀ hr_pos.ne']
      exact hval ▸ norm_apply_le_dualSupNorm (hfin n) hxn_mem
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 (lp.isSeqInLpOrC0_top_iff.1 hlp) (1 / 2) (by norm_num))
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)] at hlt
    linarith [hge1 N]
  have hnot_bar : ¬ BarrelledSpace 𝕜 (PointwiseC0 𝕜) := fun hbar ↦ by
    have := hbar
    exact hnot_lim ((isPQLimited_one_top_iff_isCoarsePLimited_one hB_bdd).2 (hcoarse 1))
  exact ⟨hB_bdd, hcoarse, hnot_lim, hnot_bar⟩

/-- **Corollary 5.19(i)**: in a Banach space $E$, a subset
$A \subseteq E$ is coarse $1$-limited if and only if $A$ is $(1, \infty)$-limited. -/
theorem banach_isCoarsePLimited_one_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {A : Set E} :
    IsCoarsePLimited 𝕜 1 A ↔ IsPQLimited 𝕜 1 ∞ A := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
  constructor
  · intro hA
    exact (isPQLimited_one_top_iff_isCoarsePLimited_one hA.isVonNBounded).2 hA
  · intro hA
    exact (isPQLimited_one_top_iff_isCoarsePLimited_one (hA.isVonNBounded le_rfl)).1 hA

/-- **Corollary 5.19(ii)**: in a normed (in particular Banach)
space $E$, for $1 < p < \infty$, a subset $A \subseteq E$ is coarse $p$-limited if and only if $A$
is a $p$-$(V^\ast)$ set. -/
theorem banach_isCoarsePLimited_iff_isPVStarSet {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {A : Set E} : IsCoarsePLimited 𝕜 p A ↔ IsPVStarSet 𝕜 p A := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
  exact (isPVStarSet_iff_isCoarsePLimited hp1 hp_top).symm

end Example518AndCorollary519

end Papers.arxiv_2403_02016
