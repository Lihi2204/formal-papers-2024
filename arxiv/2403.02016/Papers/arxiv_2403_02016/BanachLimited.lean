module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.InjectiveBanach
public import PaperLib.Analysis.Normed.BourgainDiestel
public import Papers.arxiv_2403_02016.CoarseRosenthal
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Factorization

import PaperLib.Analysis.LocallyConvex.WeakAngelic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Injective Banach Extensions, Weak Sequential Precompactness, and Theorem 1.2 (`arXiv:2403.02016`)

This module formalizes Lemma 5.20, Theorem 5.21 (including the Pietsch--Grothendieck
$\ell_1 \to L_\infty(\mu) \to L_2(\mu) \to \ell_p / c_0$ factorization diagram), Corollary 5.22,
Remark 5.23, and the Bourgain--Diestel summary Theorem 1.2(i)--(iv) of Saak Gabriyelyan, *Limited
type subsets of locally convex spaces*, `arXiv:2403.02016v1` (Section 1, lines 299--314, and
Section 5, lines 1626--1682):

1. **Definition 1.1 and Lemma 5.20**:
   - Equivalence `isLimited_iff_isLimitedSet_normed` identifying `IsLimited 𝕜 A` with
     `NormedSpace.IsLimitedSet 𝕜 A` on any normed space over $\mathbb{K} \in \{\mathbb{R},
     \mathbb{C}\}$.
   - Injectivity of injective Banach spaces in the category of locally convex spaces
     (`isInjectiveLCS_of_isInjectiveNormed`).
2. **Theorem 5.21 (`\label{t:coarse-p-lim-wsc}` and diagram `main.tex:1650-1651`)**:
   - Pietsch--Hilbert--$L_\infty$ factorization `exists_factorization_lp_top_two_of_two_summing` of
     any $2$-summing operator $J : \ell_1(\mathbb{N}, \mathbb{K}) \to Y$ into a Banach space $Y$ as
     $J = Q \circ J_2^\infty \circ R$ through $L_\infty(\nu) \to L_2(\nu)$ for a regular Borel
     probability measure $\nu$.
   - Weak sequential precompactness of every coarse $p$-limited subset ($2 \le p \le \infty$) in any
     locally convex space with the Rosenthal property
     (`isWeaklySeqPrecompact_of_isCoarsePLimited_of_hasRosenthalProperty`).
3. **Corollary 5.22 and Remark 5.23**:
   - Weak sequential precompactness of $p$-limited sets ($2 \le p \le \infty$) under the Rosenthal
     property (`isWeaklySeqPrecompact_of_isPLimited_of_hasRosenthalProperty`).
   - Relative weak (and weak sequential) compactness of every $(p, p)$-$(V^\ast)$ and every
     $p$-limited subset ($1 \le p < \infty$) of a Banach space under standard Lean axioms
     (`isCompact_closure_toWeakSpace_of_isPQVStarSet`,
     `isCompact_closure_toWeakSpace_of_isPLimited`,
     `isRelSeqCompact_toWeakSpace_of_isPLimited`), plus the $p = \infty$ Bourgain--Diestel note
     when $E$ contains no copy of $\ell_1$
     (`isCompact_closure_toWeakSpace_of_isLimited_of_not_isEllOneSeq`, using
     `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq`).
   - Non-Banach counterexample on $\mathbb{R}^{\mathfrak{c}} \cong ((\mathbb{N} \to \mathrm{Bool})
     \to \mathbb{R})$ (`cantorSignSeq_isPQLimited_not_isWeaklySeqPrecompact`).
4. **Theorem 1.2**:
   - Closure of $\mathsf{L}(E)$ under subsets, finite sums, and (closed) absolutely convex hulls
     (`banach_isLimited_closure_properties`).
   - Relative weak compactness when $E$ contains no copy of $\ell_1$
     (`banach_isCompact_closure_toWeakSpace_of_isLimited`), weak
     sequential precompactness in general (`banach_isWeaklySeqPrecompact_of_isLimited`, under
     standard Lean axioms), and norm relative compactness when $E$ is separable or reflexive
     (`banach_isCompact_closure_iff_isLimited_of_separable_or_reflexive`, under standard Lean
     axioms).

## Main declarations

- `Papers.arxiv_2403_02016.isLimited_iff_isLimitedSet_normed`
- `Papers.arxiv_2403_02016.isInjectiveLCS_of_isInjectiveNormed`
- `Papers.arxiv_2403_02016.exists_factorization_lp_top_two_of_two_summing`
- `Papers.arxiv_2403_02016.isWeaklySeqPrecompact_of_isCoarsePLimited_of_hasRosenthalProperty`
- `Papers.arxiv_2403_02016.isWeaklySeqPrecompact_of_isPLimited_of_hasRosenthalProperty`
- `Papers.arxiv_2403_02016.isCompact_closure_toWeakSpace_of_isPQVStarSet`
- `Papers.arxiv_2403_02016.isCompact_closure_toWeakSpace_of_isPLimited`
- `Papers.arxiv_2403_02016.isCompact_closure_toWeakSpace_of_isLimited_of_not_isEllOneSeq`
- `Papers.arxiv_2403_02016.cantorSignSeq`
- `Papers.arxiv_2403_02016.cantorSignSeq_isPQLimited_not_isWeaklySeqPrecompact`
- `Papers.arxiv_2403_02016.banach_isLimited_closure_properties`
- `Papers.arxiv_2403_02016.banach_isCompact_closure_toWeakSpace_of_isLimited`
- `Papers.arxiv_2403_02016.banach_isWeaklySeqPrecompact_of_isLimited`
- `Papers.arxiv_2403_02016.banach_isCompact_closure_iff_isLimited_of_separable_or_reflexive`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{def:limited-Banach-BD}`: `isLimited_iff_isLimitedSet_normed`
- `\label{t:limited-BD}`: `banach_isLimited_closure_properties`,
  `banach_isCompact_closure_toWeakSpace_of_isLimited`,
  `banach_isWeaklySeqPrecompact_of_isLimited`,
  `banach_isCompact_closure_iff_isLimited_of_separable_or_reflexive`,
  `banach_isCompact_closure_of_isLimited_of_separable_or_reflexive`
- `\label{l:injective-Banach-lcs}`: `isInjectiveLCS_of_isInjectiveNormed`
- `\label{t:coarse-p-lim-wsc}` (and diagram `main.tex:1650-1651`):
  `exists_factorization_lp_top_two_of_two_summing`,
  `isWeaklySeqPrecompact_of_isCoarsePLimited_of_hasRosenthalProperty`
- `\label{c:Banach-lim-wsp}` (and line 1675 note):
  `isWeaklySeqPrecompact_of_isPLimited_of_hasRosenthalProperty`,
  `isCompact_closure_toWeakSpace_of_isPQVStarSet`,
  `isCompact_closure_toWeakSpace_of_isPLimited`,
  `isRelSeqCompact_toWeakSpace_of_isPLimited`,
  `isCompact_closure_toWeakSpace_of_isLimited_of_not_isEllOneSeq`
- `\label{rem:limited-not-weakly-seq-precompact}`: `cantorSignSeq`,
  `cantorSignSeq_isPQLimited_not_isWeaklySeqPrecompact`

## Formalization Notes

None in Theorem 1.2 or Lemma 5.20 – Remark 5.23 (note that only Theorem 1.2(ii) and the $p = \infty$
remark after Corollary 5.22 depend on the published Odell--Rosenthal--Haydon / Bourgain--Diestel
megatheorem `NormedSpace.tendsto_toWeakSpace_of_isWeaklyCauchySeq_of_not_isEllOneSeq`; Theorem
1.2(i), (iii), (iv), Lemma 5.20, Theorem 5.21, Corollary 5.22(i)--(ii), and Remark 5.23 are proved
under standard Lean axioms alone).
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise ZeroAtInfty

/-! ### 1. Normed Identification of Limited Sets and Injective Banach Spaces (Def 1.1 & Lem 5.20) -/

section Def11AndLemma520

/-- On any normed space `E` over `𝕜 ∈ {ℝ, ℂ}`, the general locally convex predicate `IsLimited 𝕜 A`
coincides with the normed Bourgain--Diestel predicate `NormedSpace.IsLimitedSet 𝕜 A`
(**Definition 1.1**). -/
theorem isLimited_iff_isLimitedSet_normed {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : Set E} :
    IsLimited 𝕜 A ↔ NormedSpace.IsLimitedSet 𝕜 A := by
  rw [isLimited_iff, isPQLimited_iff, NormedSpace.isLimitedSet_iff]
  constructor
  · intro hA χ hχ ε hε
    have hχ_ws : WeakDual.IsWeakStarPSummable 𝕜 ∞ χ := fun x ↦ by
      rw [lp.isSeqInLpOrC0_top_iff]
      exact ((WeakDual.eval_continuous x).tendsto 0).comp hχ
    obtain ⟨hfin, hlp⟩ := hA χ hχ_ws
    filter_upwards [(Metric.tendsto_nhds.1 (lp.isSeqInLpOrC0_top_iff.1 hlp)) ε hε] with m hm a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)] at hm
    exact (norm_apply_le_dualSupNorm (hfin m) ha).trans_lt hm
  · intro hA χ hχ_ws
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
    have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
    have hAbdd : IsVonNBounded 𝕜 A :=
      (NormedSpace.isVonNBounded_iff 𝕜).2 (NormedSpace.IsLimitedSet.isBounded hA)
    have hfin (m : ℕ) : dualSupENorm A (χ m) ≠ ⊤ :=
      dualSupENorm_ne_top_of_isVonNBounded hAbdd (χ m)
    refine ⟨hfin, lp.isSeqInLpOrC0_top_iff.2 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)⟩
    have hχ : Tendsto (fun m ↦ StrongDual.toWeakDual (χ m)) atTop (𝓝 0) :=
      ((Topology.IsInducing.induced _).tendsto_nhds_iff.trans tendsto_pi_nhds).2 fun x ↦
        lp.isSeqInLpOrC0_top_iff.1 (hχ_ws x)
    filter_upwards [hA χ hχ (ε / 2) (half_pos hε)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)]
    have hle : dualSupNorm A (χ m) ≤ ε / 2 :=
      (dualSupNorm_le_iff (hfin m) (half_pos hε).le).2 fun a ha ↦ (hm a ha).le
    linarith

/-- **Lemma 5.20**: every normed space `X` over
`𝕜 ∈ {ℝ, ℂ}` that is injective in the category of normed spaces (hence automatically complete) is
also injective in the category of locally convex spaces. -/
theorem isInjectiveLCS_of_isInjectiveNormed.{u, u_𝕜, v} {𝕜 : Type u_𝕜} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hX : LocallyConvex.IsInjectiveNormed.{max u_𝕜 v, u_𝕜, v} 𝕜 X) :
    LocallyConvex.IsInjectiveLCS.{u, u_𝕜, v} 𝕜 X :=
  hX.isInjectiveLCS

end Def11AndLemma520

/-! ### 2. Pietsch–Hilbert–`L_∞` Factorization and Theorem 5.21 (`2 ≤ p ≤ ∞`) -/

section Theorem521

private noncomputable def lpMonoTwoCLM {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    Lp 𝕜 p ν →L[𝕜] Lp 𝕜 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hp).toLp f
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (f + g)).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent hp).toLp f)
            (((Lp.memLp g).mono_exponent hp).toLp g),
          ((Lp.memLp f).mono_exponent hp).coeFn_toLp,
          ((Lp.memLp g).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_add f g] with ω hfg hadd hf hg hfg_top
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_top, Pi.add_apply]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • f)).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).mono_exponent hp).toLp f),
          ((Lp.memLp f).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_smul c f] with ω hcf hsm hf hcf_top
        simp only [RingHom.id_apply] at hsm ⊢
        rw [hcf, hsm, Pi.smul_apply, hf, hcf_top, Pi.smul_apply] }
    1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := ν) (f := f)
        hp zero_lt_two
      simpa [measure_univ] using hle

private lemma coeFn_lpMonoTwoCLM {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) (f : Lp 𝕜 p ν) :
    (lpMonoTwoCLM ν p hp f : α → 𝕜) =ᵐ[ν] (f : α → 𝕜) :=
  ((Lp.memLp f).mono_exponent hp).coeFn_toLp

private noncomputable def lpTwoToC0CLM (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ ZeroAtInftyContinuousMap.mkOfDiscrete z <| by
        simpa only [Nat.cofinite_eq_atTop] using lp.isSeqInLpOrC0_top_iff.1
          ((lp.IsSeqInLpOrC0.of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (lp.memℓp z)).mono le_top)
      map_add' := fun x y ↦ ZeroAtInftyContinuousMap.ext fun n ↦ by
        rw [_root_.add_apply, congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n,
          congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n,
          congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n,
          lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c x ↦ ZeroAtInftyContinuousMap.ext fun n ↦ by
        rw [RingHom.id_apply, _root_.smul_apply,
          congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n,
          congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n,
          lp.coeFn_smul, Pi.smul_apply] }
    1 fun z ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg z)).2 fun n ↦ ?_
      change ‖(ZeroAtInftyContinuousMap.mkOfDiscrete z _ : ℕ → 𝕜) n‖ ≤ ‖z‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact lp.norm_apply_le_norm two_ne_zero z n

private lemma lpTwoToC0CLM_apply {𝕜 : Type*} [RCLike 𝕜] (z : lp (fun _ : ℕ ↦ 𝕜) 2) (n : ℕ) :
    lpTwoToC0CLM 𝕜 z n = z n :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n

private lemma exists_pietsch_closure_factorization.{u₁, u₂, u₃}
    {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [MeasurableSpace (WeakDual 𝕜 X)] [BorelSpace (WeakDual 𝕜 X)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {J : X →L[𝕜] Y} (hJ : J.summingENorm 2 < ⊤) :
    ∃ (K : Type (max u₁ u₂)) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K)
      (_ : IsProbabilityMeasure μ), μ.Regular ∧
      ∃ (R : X →L[𝕜] Lp 𝕜 p μ) (j2 : X →L[𝕜] Lp 𝕜 2 μ)
        (S₀ : (LinearMap.range (j2 : X →ₗ[𝕜] Lp 𝕜 2 μ)).topologicalClosure →L[𝕜] Y),
        (∀ u : X, (R u : K → 𝕜) =ᵐ[μ] (j2 u : K → 𝕜)) ∧
        (∀ u : X, J u = S₀ ⟨j2 u,
          Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)⟩) := by
  have hle : J.summingENorm 2 ≤ ENNReal.ofReal (J.summingENorm 2).toReal :=
    (ENNReal.ofReal_toReal hJ.ne).ge
  obtain ⟨μ, hprob, hreg, S₀, _, hJ_eq⟩ :=
    (ContinuousLinearMap.summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure
      (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ENNReal.toReal_nonneg).1 hle
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, μ, hprob, hreg,
    WeakDual.evalLp p μ, WeakDual.evalLp 2 μ, S₀, fun u ↦ ?_, fun u ↦ ?_⟩
  · filter_upwards [WeakDual.coeFn_evalLp (p := p) μ u,
      WeakDual.coeFn_evalLp (p := 2) μ u] with ω h₁ h₂
    rw [h₁, h₂]
  · have hu := DFunLike.congr_fun hJ_eq u
    rw [ContinuousLinearMap.comp_apply] at hu
    exact hu

private lemma exists_compact_factorization_lp_p_two.{u₁, u₂, u₃}
    {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [MeasurableSpace (WeakDual 𝕜 X)] [BorelSpace (WeakDual 𝕜 X)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p)
    {J : X →L[𝕜] Y} (hJ : J.summingENorm 2 < ⊤) :
    ∃ (K : Type (max u₁ u₂)) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K)
      (_ : IsProbabilityMeasure μ), μ.Regular ∧
      ∃ (R : X →L[𝕜] Lp 𝕜 p μ)
        (J2 : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 2 μ)
        (Q : Lp 𝕜 2 μ →L[𝕜] Y),
        J = Q.comp (J2.comp R) := by
  obtain ⟨K, _, _, _, _, μ, hprob, hreg, R, j2, S₀, hRj2, hJ_S₀⟩ :=
    exists_pietsch_closure_factorization p hJ
  let R₂ : Submodule 𝕜 (Lp 𝕜 2 μ) := LinearMap.range (j2 : X →ₗ[𝕜] Lp 𝕜 2 μ)
  let H_cl : Submodule 𝕜 (Lp 𝕜 2 μ) := R₂.topologicalClosure
  have : CompleteSpace H_cl := R₂.isClosed_topologicalClosure.completeSpace_coe
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, μ, hprob, hreg,
    R, lpMonoTwoCLM μ p hp, S₀.comp H_cl.orthogonalProjectionOnto,
    ContinuousLinearMap.ext fun u ↦ ?_⟩
  have hJ2R : lpMonoTwoCLM μ p hp (R u) = j2 u := Lp.ext <| by
    filter_upwards [coeFn_lpMonoTwoCLM μ p hp (R u), hRj2 u] with ω h₁ h₂
    rw [h₁, h₂]
  have hmem : j2 u ∈ H_cl := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)
  have hproj : H_cl.orthogonalProjectionOnto (j2 u) = ⟨j2 u, hmem⟩ :=
    Subtype.ext ((H_cl.coe_orthogonalProjectionOnto_apply _).trans
      (H_cl.eq_starProjection_of_mem_orthogonal hmem (by simp)))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hJ2R, hproj]
  exact hJ_S₀ u

/-- **Pietsch--Hilbert--$L_\infty$ Factorization (`main.tex`, inline diagram lines 1650--1653)**:
every absolutely $2$-summing operator $J : X \to Y$ from a seminormed space $X$ (in particular
$X = \ell_1(\mathbb{N}, \mathbb{K})$) into a Banach space $Y$ factors as
$J = Q \circ J_2^\infty \circ R$ through the natural inclusion
$J_2^\infty : L_\infty(\mu) \to L_2(\mu)$ for a regular Borel probability measure $\mu$ on some
compact space $K$. -/
theorem exists_factorization_lp_top_two_of_two_summing.{u₁, u₂, u₃}
    {𝕜 : Type u₁} {X : Type u₂} {Y : Type u₃} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {J : X →L[𝕜] Y} (hJ : J.summingENorm 2 < ⊤) :
    ∃ (K : Type (max u₁ u₂)) (_ : TopologicalSpace K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K)
      (_ : IsProbabilityMeasure μ), μ.Regular ∧
      ∃ (R : X →L[𝕜] Lp 𝕜 ∞ μ)
        (J2 : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 2 μ)
        (Q : Lp 𝕜 2 μ →L[𝕜] Y),
        J = Q.comp (J2.comp R) := by
  let _ : MeasurableSpace (WeakDual 𝕜 X) := borel (WeakDual 𝕜 X)
  have : BorelSpace (WeakDual 𝕜 X) := ⟨rfl⟩
  exact exists_compact_factorization_lp_p_two ∞ le_top hJ

/-- **Theorem 5.21**: if `2 ≤ p ≤ ∞` and `E` is a locally convex
space with the Rosenthal property, then every coarse `p`-limited subset `A ⊆ E` is weakly
sequentially precompact (`WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A`). -/
theorem isWeaklySeqPrecompact_of_isCoarsePLimited_of_hasRosenthalProperty {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [HasRosenthalProperty 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) {A : Set E}
    (hA : IsCoarsePLimited 𝕜 p A) :
    WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A := fun x hxA ↦ by
  have hx_bdd : IsVonNBounded 𝕜 (Set.range x) :=
    hA.isVonNBounded.subset (by rintro _ ⟨n, rfl⟩; exact hxA n)
  obtain ⟨φ, hφ, hwc_or_l1⟩ :=
    HasRosenthalProperty.exists_subseq_isWeaklyCauchySeq_or_isEllOneSeq x hx_bdd
  refine ⟨φ, hφ, WeakSpace.isWeaklyPCauchySeq_top_iff.2 (hwc_or_l1.resolve_right fun hl1 ↦ ?_)⟩
  let y : ℕ → E := x ∘ φ
  have hyA (n : ℕ) : y n ∈ A := hxA (φ n)
  obtain ⟨S, P_iso, hP_iso⟩ := hl1
  let H : Submodule 𝕜 E := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  let P : H →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := S.subtypeL.comp P_iso.toContinuousLinearMap
  have hPy (n : ℕ) :
      P ⟨y n, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩ =
        lp.single 1 n 1 := hP_iso n
  let I₁ : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 :=
    lp.ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hI₁ : I₁ ∈ TauCeti.absolutelySummingOperators 𝕜 1 _ _ :=
    TauCeti.mem_absolutelySummingOperators.2 lp.ofLECLM_one_two_summingENorm_lt_top
  rcases eq_or_ne p ∞ with rfl | hp_top
  · let J : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] C₀(ℕ, 𝕜) := (lpTwoToC0CLM 𝕜).comp I₁
    have hJ2 : J.summingENorm 2 < ⊤ := TauCeti.mem_absolutelySummingOperators.1 <|
      TauCeti.absolutelySummingOperators_le_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (TauCeti.comp_left_mem_absolutelySummingOperators (lpTwoToC0CLM 𝕜) hI₁)
    obtain ⟨_, _, _, _, _, ν, _, _, R, J2, Q, hJ_eq⟩ :=
      exists_factorization_lp_top_two_of_two_summing hJ2
    obtain ⟨T_top, hT_top⟩ := MeasureTheory.Lp.isInjectiveLCS_top ν E H (R.comp P)
    let T : E →L[𝕜] C₀(ℕ, 𝕜) := Q.comp (J2.comp T_top)
    have hTy (n : ℕ) : T (y n) = ZeroAtInftyContinuousMap.single n (1 : 𝕜) := by
      let yn : H := ⟨y n, Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self n))⟩
      calc T (y n) = Q (J2 (T_top yn)) := rfl
        _ = Q (J2 (R (P yn))) := by rw [hT_top yn]; rfl
        _ = J (P yn) := (DFunLike.congr_fun hJ_eq (P yn)).symm
        _ = J (lp.single 1 n 1) := by rw [hPy n]
        _ = ZeroAtInftyContinuousMap.single n (1 : 𝕜) := by
            ext m
            by_cases hmn : m = n <;>
              simp [J, I₁, lpTwoToC0CLM_apply, lp.single_apply, hmn]
    have hcpt : IsCompact (closure (T '' A)) := isCoarsePLimited_top_iff.1 hA T
    obtain ⟨z, _, ψ, hψ, hlim⟩ := hcpt.isSeqCompact fun n ↦
      subset_closure (hTy n ▸ mem_image_of_mem T (hyA n))
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
    have hlt := hK K le_rfl (K + 1) (Nat.le_succ K)
    dsimp only [Function.comp_apply] at hlt
    have hne : ψ K ≠ ψ (K + 1) := (hψ (Nat.lt_succ_self K)).ne
    have hge : (1 : ℝ) ≤ dist (ZeroAtInftyContinuousMap.single (ψ K) (1 : 𝕜))
        (ZeroAtInftyContinuousMap.single (ψ (K + 1)) (1 : 𝕜)) := by
      rw [dist_eq_norm]
      have h1 : ‖(ZeroAtInftyContinuousMap.single (ψ K) (1 : 𝕜) -
          ZeroAtInftyContinuousMap.single (ψ (K + 1)) (1 : 𝕜)) (ψ K)‖ = 1 := by simp [hne]
      exact h1 ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm _ (ψ K)
    linarith
  · let I₂ : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
      lp.ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) hp2
    let J : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p := I₂.comp I₁
    have hJ2 : J.summingENorm 2 < ⊤ := TauCeti.mem_absolutelySummingOperators.1 <|
      TauCeti.absolutelySummingOperators_le_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (TauCeti.comp_left_mem_absolutelySummingOperators I₂ hI₁)
    obtain ⟨_, _, _, _, _, ν, _, _, R, J2, Q, hJ_eq⟩ :=
      exists_factorization_lp_top_two_of_two_summing hJ2
    obtain ⟨T_top, hT_top⟩ := MeasureTheory.Lp.isInjectiveLCS_top ν E H (R.comp P)
    let T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p := Q.comp (J2.comp T_top)
    have hTy (n : ℕ) : T (y n) = lp.single p n 1 := by
      let yn : H := ⟨y n, Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self n))⟩
      calc T (y n) = Q (J2 (T_top yn)) := rfl
        _ = Q (J2 (R (P yn))) := by rw [hT_top yn]; rfl
        _ = J (P yn) := (DFunLike.congr_fun hJ_eq (P yn)).symm
        _ = J (lp.single 1 n 1) := by rw [hPy n]
        _ = lp.single p n 1 := by
            simp [J, I₁, I₂]
    have hcpt : IsCompact (closure (T '' A)) := (isCoarsePLimited_of_ne_top hp_top).1 hA T
    obtain ⟨z, _, ψ, hψ, hlim⟩ := hcpt.isSeqCompact fun n ↦
      subset_closure (hTy n ▸ mem_image_of_mem T (hyA n))
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
    have hlt := hK K le_rfl (K + 1) (Nat.le_succ K)
    dsimp only [Function.comp_apply] at hlt
    have hne : ψ K ≠ ψ (K + 1) := (hψ (Nat.lt_succ_self K)).ne
    have hp0 : 0 < p := zero_lt_two.trans_le hp2
    have hge : (1 : ℝ) ≤ dist (lp.single (E := fun _ : ℕ ↦ 𝕜) p (ψ K) 1)
        (lp.single (E := fun _ : ℕ ↦ 𝕜) p (ψ (K + 1)) 1) := by
      rw [dist_eq_norm]
      let d : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p (ψ K) 1 - lp.single p (ψ (K + 1)) 1
      have h1 : ‖d (ψ K)‖ = 1 := by simp [d, lp.single_apply, hne]
      exact h1 ▸ lp.norm_apply_le_norm hp0.ne' d (ψ K)
    linarith

end Theorem521

/-! ### 3. Corollary 5.22 and Remark 5.23 -/

section Corollary522AndRemark523

/-- **Corollary 5.22(i)**: if `2 ≤ p ≤ ∞` and `E` is a locally convex
space with the Rosenthal property, then every `p`-limited subset `A ⊆ E` is weakly sequentially
precompact. -/
theorem isWeaklySeqPrecompact_of_isPLimited_of_hasRosenthalProperty {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [HasRosenthalProperty 𝕜 E] {p : ℝ≥0∞} (hp2 : 2 ≤ p) {A : Set E} (hA : IsPLimited 𝕜 p A) :
    WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp2⟩
  exact isWeaklySeqPrecompact_of_isCoarsePLimited_of_hasRosenthalProperty hp2 hA.isCoarsePLimited

private lemma mem_absolutelySummingOperators_of_forall_isWeaklyPSummable {𝕜 X Y : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {M : X →L[𝕜] Y}
    (hM : ∀ χ : ℕ → X, WeakSpace.IsWeaklyPSummable 𝕜 p χ → Memℓp (fun n ↦ ‖M (χ n)‖) p) :
    M ∈ TauCeti.absolutelySummingOperators 𝕜 p X Y := by
  classical
  by_contra hnot
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hex (k : ℕ) : ∃ (n : ℕ) (v : Fin n → X),
      ‖WithLp.toLp p (fun i ↦ M (v i))‖ = 1 ∧
        TauCeti.weakLpNorm (𝕜 := 𝕜) p v ≤ (1 / 2 : ℝ) ^ k := by
    have hfail : ¬ ∀ (n : ℕ) (u : Fin n → X),
        ‖WithLp.toLp p (fun i ↦ M (u i))‖ ≤ (2 : ℝ) ^ k * TauCeti.weakLpNorm (𝕜 := 𝕜) p u :=
      fun h ↦ hnot (TauCeti.mem_absolutelySummingOperators_iff.2 ⟨(2 : ℝ) ^ k, by positivity, h⟩)
    push Not at hfail
    obtain ⟨n, u, hu⟩ := hfail
    set a := ‖WithLp.toLp p (fun i ↦ M (u i))‖
    have ha : 0 < a := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k * _).trans_lt hu
    refine ⟨n, ((a⁻¹ : ℝ) : 𝕜) • u, ?_, ?_⟩
    · have hMu : (fun i ↦ M ((((a⁻¹ : ℝ) : 𝕜) • u) i)) = ((a⁻¹ : ℝ) : 𝕜) • fun i ↦ M (u i) :=
        funext fun i ↦ by simp
      rw [hMu, WithLp.toLp_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ha),
        inv_mul_cancel₀ ha.ne']
    · rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha]
      calc TauCeti.weakLpNorm (𝕜 := 𝕜) p u
          = (2 : ℝ) ^ k * TauCeti.weakLpNorm (𝕜 := 𝕜) p u * (1 / 2 : ℝ) ^ k := by
              rw [mul_comm, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ a * (1 / 2 : ℝ) ^ k := by gcongr
  choose n v hv_norm hv_weak using hex
  have hne (k : ℕ) : Nonempty (Fin (n k)) := by
    by_contra hk; rw [not_nonempty_iff] at hk
    have h0 : ‖WithLp.toLp p (fun i : Fin (n k) ↦ M (v k i))‖ = 0 := by
      rw [PiLp.norm_eq_sum hp_pos]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, one_div]
      exact Real.zero_rpow (inv_pos.2 hp_pos).ne'
    linarith [hv_norm k]
  have : Infinite (Σ k : ℕ, Fin (n k)) :=
    Infinite.of_injective (fun k ↦ ⟨k, Classical.arbitrary (Fin (n k))⟩)
      fun _ _ h ↦ congrArg Sigma.fst h
  have : Denumerable (Σ k : ℕ, Fin (n k)) := (nonempty_denumerable _).some
  let e : ℕ ≃ Σ k : ℕ, Fin (n k) := (Denumerable.eqv _).symm
  let χ : ℕ → X := fun m ↦ v (e m).1 (e m).2
  have hχ_ws : WeakSpace.IsWeaklyPSummable 𝕜 p χ := fun Φ ↦ by
    have hsig_sum : Summable (fun j : Σ k : ℕ, Fin (n k) ↦ ‖Φ (v j.1 j.2)‖ ^ p.toReal) := by
      refine (summable_sigma_of_nonneg fun j ↦ Real.rpow_nonneg (norm_nonneg _) _).2
        ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
      have hr_lt : (1 / 2 : ℝ) ^ p.toReal < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) hp_pos
      have hgeom : Summable (fun k : ℕ ↦ (((1 / 2 : ℝ) ^ p.toReal) ^ k) * ‖Φ‖ ^ p.toReal) :=
        (summable_geometric_of_lt_one (by positivity) hr_lt).mul_right _
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
      rw [tsum_fintype]
      calc ∑ i : Fin (n k), ‖Φ (v k i)‖ ^ p.toReal
          ≤ (TauCeti.weakLpNorm (𝕜 := 𝕜) p (v k) * ‖Φ‖) ^ p.toReal :=
              TauCeti.sum_norm_eval_rpow_le_weakLpNorm p hp_top (v k) Φ
        _ ≤ (((1 / 2 : ℝ) ^ k) * ‖Φ‖) ^ p.toReal := Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_right (hv_weak k) (norm_nonneg Φ)) hp_pos.le
        _ = (((1 / 2 : ℝ) ^ p.toReal) ^ k) * ‖Φ‖ ^ p.toReal := by
              rw [Real.mul_rpow (by positivity) (norm_nonneg Φ), ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) p.toReal,
                Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact lp.IsSeqInLpOrC0.of_ne_top hp_top (memℓp_gen (e.summable_iff.2 hsig_sum))
  have hMχ := (hM χ hχ_ws).summable hp_pos
  have hsig : Summable (fun j : Σ k : ℕ, Fin (n k) ↦ ‖M (v j.1 j.2)‖ ^ p.toReal) :=
    e.summable_iff.1 (hMχ.congr fun m ↦ by simp [χ])
  have hsum1 (k : ℕ) : ∑' i : Fin (n k), ‖M (v k i)‖ ^ p.toReal = 1 := by
    rw [tsum_fintype]
    have hn := hv_norm k
    rw [PiLp.norm_eq_sum hp_pos, one_div] at hn
    have h1 := congrArg (fun t : ℝ ↦ t ^ p.toReal) hn
    dsimp only at h1
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.one_rpow] at h1
  have hconst := ((summable_sigma_of_nonneg fun _ ↦ by positivity).1 hsig).2
  simp only [hsum1, summable_const_iff] at hconst
  exact one_ne_zero hconst

private lemma mem_range_inclusionInDoubleDual_of_continuousOn_closedBall {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {Ψ : StrongDual 𝕜 (StrongDual 𝕜 E)}
    (hcont : ContinuousOn (fun φ : WeakDual 𝕜 E ↦ Ψ (WeakDual.toStrongDual φ))
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1)) :
    ∃ a : E, NormedSpace.inclusionInDoubleDual 𝕜 E a = Ψ := by
  let f : WeakDual 𝕜 E →ₗ[𝕜] 𝕜 :=
    Ψ.toLinearMap.comp (WeakDual.toStrongDual (𝕜 := 𝕜) (E := E)).toLinearMap
  let B : Set (WeakDual 𝕜 E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
  have hslice : ((LinearMap.ker f : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)) ∩ B =
      B ∩ f ⁻¹' {(0 : 𝕜)} := by
    ext φ
    simp [Set.mem_inter_iff, LinearMap.mem_ker, and_comm]
  have hcl_slice : IsClosed
      (((LinearMap.ker f : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)) ∩ B) := by
    rw [hslice]
    exact hcont.preimage_isClosed_of_isClosed (WeakDual.isClosed_closedBall 0 1)
      isClosed_singleton
  have hcl_ker : IsClosed
      ((LinearMap.ker f : Submodule 𝕜 (WeakDual 𝕜 E)) : Set (WeakDual 𝕜 E)) :=
    (Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one (LinearMap.ker f)).2 hcl_slice
  have hf_cont : Continuous f := f.continuous_of_isClosed_ker hcl_ker
  obtain ⟨a, ha⟩ := WeakDual.exists_forall_apply_eq_apply ⟨f, hf_cont⟩
  exact ⟨a, ContinuousLinearMap.ext fun φ ↦ (ha (StrongDual.toWeakDual φ)).symm⟩

private lemma exists_reflexive_factorization_inner.{u₁, u₂, u₃}
    {𝕜 : Type u₁} {X : Type u₂} {Z : Type u₃} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    [MeasurableSpace (WeakDual 𝕜 X)] [BorelSpace (WeakDual 𝕜 X)]
    (hZ : LocallyConvex.IsInjectiveNormed.{max u₁ u₂, u₁, u₃} 𝕜 Z)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ∞)
    {M : X →L[𝕜] Z} (hMr : M.summingENorm r < ⊤) :
    ∃ (L : Type (max u₁ u₂)) (_ : NormedAddCommGroup L) (_ : NormedSpace 𝕜 L),
      Surjective (NormedSpace.inclusionInDoubleDual 𝕜 L) ∧
      ∃ (jr : X →L[𝕜] L) (S : L →L[𝕜] Z), ‖jr‖ ≤ 1 ∧ ∀ ψ : X, M ψ = S (jr ψ) := by
  obtain ⟨ν, hprob, _, S₀, _, hM_eq⟩ :=
    (ContinuousLinearMap.summingENorm_le_ofReal_iff_exists_eq_comp_codRestrict_topologicalClosure
      (p := r) hr_top ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal hMr.ne).ge
  let L := Lp 𝕜 r ν
  let jr : X →L[𝕜] L := WeakDual.evalLp r ν
  let H_cl : Submodule 𝕜 L := (LinearMap.range (jr : X →ₗ[𝕜] L)).topologicalClosure
  obtain ⟨S, hS_ext⟩ := hZ L H_cl S₀
  refine ⟨L, inferInstance, inferInstance,
    MeasureTheory.Lp.surjective_inclusionInDoubleDual hr1 hr_top, jr, S,
    WeakDual.norm_evalLp_le ν, fun ψ ↦ ?_⟩
  have hmem : jr ψ ∈ H_cl := Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ ψ)
  have h1 := DFunLike.congr_fun hM_eq ψ
  rw [ContinuousLinearMap.comp_apply] at h1
  exact h1.trans (hS_ext ⟨jr ψ, hmem⟩).symm

private lemma exists_reflexive_factorization_of_summingENorm_lt_top.{u₁, u₂, u₃}
    {𝕜 : Type u₁} {X : Type u₂} {Z : Type u₃} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (hZ : LocallyConvex.IsInjectiveNormed.{max u₁ u₂, u₁, u₃} 𝕜 Z)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ∞)
    {M : X →L[𝕜] Z} (hMr : M.summingENorm r < ⊤) :
    ∃ (L : Type (max u₁ u₂)) (_ : NormedAddCommGroup L) (_ : NormedSpace 𝕜 L),
      Surjective (NormedSpace.inclusionInDoubleDual 𝕜 L) ∧
      ∃ (jr : X →L[𝕜] L) (S : L →L[𝕜] Z), ‖jr‖ ≤ 1 ∧ ∀ ψ : X, M ψ = S (jr ψ) :=
  @exists_reflexive_factorization_inner 𝕜 X Z _ _ _ _ _ _
    (borel (WeakDual 𝕜 X)) (@BorelSpace.mk _ _ (borel (WeakDual 𝕜 X)) rfl)
    hZ r _ hr1 hr_top M hMr

private lemma exists_subseq_tendsto_toWeakSpace_of_reflexive_factorization
    {𝕜 E L Z : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hL_refl : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 L))
    (coord : ℕ → StrongDual 𝕜 Z)
    (hcoord_le : ∀ (n : ℕ) (z : Z), ‖coord n z‖ ≤ ‖z‖)
    (hcoord_inj : ∀ z₁ z₂ : Z, (∀ n, coord n z₁ = coord n z₂) → z₁ = z₂)
    (M : StrongDual 𝕜 E →L[𝕜] Z)
    (jr : StrongDual 𝕜 E →L[𝕜] L) (hjr_norm : ‖jr‖ ≤ 1)
    (S : L →L[𝕜] Z) (hM_fac : ∀ ψ : StrongDual 𝕜 E, M ψ = S (jr ψ))
    (x : ℕ → E) (hM_coord : ∀ (ψ : StrongDual 𝕜 E) (n : ℕ), coord n (M ψ) = ψ (x n)) :
    ∃ (a : E) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace 𝕜 E (x (φ k))) atTop (𝓝 (toWeakSpace 𝕜 E a)) := by
  classical
  let X := StrongDual 𝕜 E
  let ℓ (n : ℕ) : StrongDual 𝕜 L := (coord n).comp S
  have hℓ_ball (n : ℕ) : StrongDual.toWeakDual (ℓ n) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 L) ‖S‖ := by
    rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
      dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w ↦ ?_
    exact (hcoord_le n (S w)).trans (S.le_opNorm w)
  have hball_sc : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 L) ‖S‖) :=
    (WeakDual.isWeakStarSeqCompactBall_of_surjective_inclusionInDoubleDual hL_refl)
      |>.isSeqCompact_closedBall 0 ‖S‖
  obtain ⟨ℓ_lim, _, φ, hφ, hℓ_tend⟩ := hball_sc hℓ_ball
  have hℓ_eval (w : L) : Tendsto (fun k ↦ coord (φ k) (S w)) atTop (𝓝 (ℓ_lim w)) :=
    ((WeakDual.eval_continuous w).tendsto ℓ_lim).comp hℓ_tend
  have hℓ_le_norm (w : L) : ‖ℓ_lim w‖ ≤ ‖S w‖ :=
    le_of_tendsto' (hℓ_eval w).norm fun k ↦ hcoord_le (φ k) (S w)
  let R_S : Submodule 𝕜 Z := LinearMap.range S.toLinearMap
  let pre (z : R_S) : L := (LinearMap.mem_range.1 z.2).choose
  have hpre (z : R_S) : S (pre z) = z.1 := (LinearMap.mem_range.1 z.2).choose_spec
  have hℓ_eq {w₁ w₂ : L} (hw : S w₁ = S w₂) : ℓ_lim w₁ = ℓ_lim w₂ := by
    have h0 : ‖ℓ_lim (w₁ - w₂)‖ ≤ 0 :=
      (hℓ_le_norm (w₁ - w₂)).trans_eq (by rw [map_sub, hw, sub_self, norm_zero])
    have heq : ℓ_lim (w₁ - w₂) = 0 := norm_le_zero_iff.1 h0
    rwa [map_sub, sub_eq_zero] at heq
  let g₀ : Module.Dual 𝕜 R_S :=
    { toFun := fun z ↦ ℓ_lim (pre z)
      map_add' := fun z₁ z₂ ↦
        (hℓ_eq (by rw [hpre, Submodule.coe_add, ← hpre z₁, ← hpre z₂, ← map_add])).trans
          (map_add ℓ_lim (pre z₁) (pre z₂))
      map_smul' := fun c z ↦
        (hℓ_eq (by rw [hpre, SetLike.val_smul, ← hpre z, ← map_smul])).trans
          (map_smul ℓ_lim c (pre z)) }
  have hg₀_le (z : R_S) : ‖g₀ z‖ ≤ normSeminorm 𝕜 Z z.1 := by
    rw [coe_normSeminorm]
    exact (hℓ_le_norm (pre z)).trans_eq (congrArg norm (hpre z))
  obtain ⟨Γ_lin, hΓ_ext, hΓ_le⟩ :=
    Module.Dual.exists_extension_of_le_seminorm R_S g₀ hg₀_le
  let Γ : StrongDual 𝕜 Z := Γ_lin.mkContinuous 1 fun z ↦ by simpa using hΓ_le z
  have hΓ_S (w : L) : Γ (S w) = ℓ_lim w :=
    (hΓ_ext ⟨S w, LinearMap.mem_range_self _ w⟩).trans
      (hℓ_eq (hpre ⟨S w, LinearMap.mem_range_self _ w⟩))
  let Ψ : StrongDual 𝕜 X := Γ.comp M
  have hΨ_tend (ψ : X) : Tendsto (fun k ↦ ψ (x (φ k))) atTop (𝓝 (Ψ ψ)) := by
    have heq : Ψ ψ = ℓ_lim (jr ψ) := by
      change Γ (M ψ) = ℓ_lim (jr ψ)
      rw [hM_fac ψ, hΓ_S]
    rw [heq]
    exact (hℓ_eval (jr ψ)).congr fun k ↦ by
      rw [← hM_fac ψ, hM_coord ψ (φ k)]
  let Sw : WeakSpace 𝕜 L →L[𝕜] WeakSpace 𝕜 Z :=
    { toLinearMap := (toWeakSpace 𝕜 Z).toLinearMap.comp
        (S.toLinearMap.comp (toWeakSpace 𝕜 L).symm.toLinearMap)
      cont := WeakBilin.continuous_of_continuous_eval _ fun η ↦
        WeakBilin.eval_continuous (topDualPairing 𝕜 L).flip (η.comp S) }
  have hKL_cpt : IsCompact (closure (toWeakSpace 𝕜 L '' Metric.closedBall (0 : L) 1)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hL_refl isBounded_closedBall
  let W₀ : Set (WeakSpace 𝕜 Z) :=
    Sw '' closure (toWeakSpace 𝕜 L '' Metric.closedBall (0 : L) 1)
  have hW₀_cpt : IsCompact W₀ := hKL_cpt.image Sw.continuous
  have : CompactSpace W₀ := isCompact_iff_compactSpace.1 hW₀_cpt
  let π : W₀ → (ℕ → 𝕜) := fun w n ↦ coord n ((toWeakSpace 𝕜 Z).symm w.1)
  have hπ_cont : Continuous π := continuous_pi fun n ↦
    (WeakBilin.eval_continuous (topDualPairing 𝕜 Z).flip (coord n)).comp continuous_subtype_val
  have hπ_inj : Function.Injective π := fun w₁ w₂ h ↦ Subtype.ext <|
    (toWeakSpace 𝕜 Z).symm.injective (hcoord_inj _ _ fun n ↦ congr_fun h n)
  have hπ_emb : Topology.IsEmbedding π := hπ_cont.isClosedEmbedding hπ_inj |>.isEmbedding
  let BE' : Set (WeakDual 𝕜 E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
  have hM_in_W₀ (ψ : BE') : toWeakSpace 𝕜 Z (M (WeakDual.toStrongDual ψ.1)) ∈ W₀ := by
    have hjr_le : ‖jr (WeakDual.toStrongDual ψ.1)‖ ≤ 1 :=
      (jr.le_opNorm _).trans ((mul_le_mul hjr_norm
        (mem_closedBall_zero_iff.1 ψ.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    refine ⟨toWeakSpace 𝕜 L (jr (WeakDual.toStrongDual ψ.1)),
      subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hjr_le)), ?_⟩
    change toWeakSpace 𝕜 Z (S (jr (WeakDual.toStrongDual ψ.1))) = _
    rw [← hM_fac]
  let μ_map : BE' → W₀ := fun ψ ↦ ⟨toWeakSpace 𝕜 Z (M (WeakDual.toStrongDual ψ.1)), hM_in_W₀ ψ⟩
  have hμ_cont : Continuous μ_map := by
    rw [hπ_emb.continuous_iff]
    refine continuous_pi fun n ↦ ?_
    have heq : (fun ψ : BE' ↦ (π ∘ μ_map) ψ n) = fun ψ : BE' ↦ ψ.1 (x n) := funext fun ψ ↦ by
      dsimp only [Function.comp_apply, π, μ_map]
      rw [LinearEquiv.symm_apply_apply, hM_coord]
      rfl
    rw [heq]
    exact (WeakDual.eval_continuous (x n)).comp continuous_subtype_val
  have hΨ_cont : ContinuousOn (fun φ : WeakDual 𝕜 E ↦ Ψ (WeakDual.toStrongDual φ)) BE' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : BE'.domRestrict (fun φ : WeakDual 𝕜 E ↦ Ψ (WeakDual.toStrongDual φ)) =
        (fun w : W₀ ↦ (topDualPairing 𝕜 Z).flip w.1 Γ) ∘ μ_map := funext fun ψ ↦ by
      dsimp only [Set.domRestrict_apply, Function.comp_apply, μ_map, Ψ]
      change Γ (M (WeakDual.toStrongDual ψ.1)) =
        Γ ((toWeakSpace 𝕜 Z).symm (toWeakSpace 𝕜 Z (M (WeakDual.toStrongDual ψ.1))))
      rw [LinearEquiv.symm_apply_apply]
    rw [heq]
    exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 Z).flip Γ).comp
      continuous_subtype_val).comp hμ_cont
  obtain ⟨a, ha⟩ := mem_range_inclusionInDoubleDual_of_continuousOn_closedBall hΨ_cont
  refine ⟨a, φ, hφ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun ψ ↦ ?_⟩
  have haψ : ψ a = Ψ ψ :=
    (NormedSpace.dual_def 𝕜 E a ψ).symm.trans (DFunLike.congr_fun ha ψ)
  rw [haψ]; exact hΨ_tend ψ

/-- **Theorem 17.19 of Gabriyelyan--Pełczyński (used in Corollary 5.22(ii))**: in a Banach space `E`
over `𝕜 ∈ {ℝ, ℂ}`, for `1 ≤ p < ∞`, every `(p, p)`-`(V*)` subset `A ⊆ E` has compact weak closure
`IsCompact (closure (toWeakSpace 𝕜 E '' A))` (under standard Lean axioms). -/
theorem isCompact_closure_toWeakSpace_of_isPQVStarSet.{u₁, u₂} {𝕜 : Type u₁} {E : Type u₂}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {A : Set E} (hA : IsPQVStarSet 𝕜 p p A) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) := by
  classical
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
  refine isRelCompact_iff.1 (((WeakSpace.isRelCompact_tfae (toWeakSpace 𝕜 E '' A)).out 3 1).1 ?_)
  intro u hu
  choose x hxA hux using hu
  have hAbdd : IsVonNBounded 𝕜 A := hA.isVonNBounded Fact.out
  obtain ⟨C, hC_pos, hC⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).1 hAbdd).exists_pos_norm_le
  let M : StrongDual 𝕜 E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ ⟨fun n ↦ φ (x n), memℓp_infty ⟨‖φ‖ * C, by
          rintro _ ⟨n, rfl⟩
          exact (φ.le_opNorm (x n)).trans
            (mul_le_mul_of_nonneg_left (hC _ (hxA n)) (norm_nonneg φ))⟩⟩
        map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
        map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl) }
      C fun φ ↦ lp.norm_le_of_forall_le (mul_nonneg hC_pos.le (norm_nonneg φ)) fun n ↦ by
        rw [mul_comm]
        exact (φ.le_opNorm (x n)).trans
          (mul_le_mul_of_nonneg_left (hC _ (hxA n)) (norm_nonneg φ))
  have hM_sum : M ∈ TauCeti.absolutelySummingOperators 𝕜 p (StrongDual 𝕜 E)
      (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
    refine mem_absolutelySummingOperators_of_forall_isWeaklyPSummable hp_top fun χ hχ ↦ ?_
    obtain ⟨hfin, hlp⟩ := isPQVStarSet_iff.1 hA χ hχ
    have hmem : Memℓp (fun k ↦ dualSupNorm A (χ k)) p := (lp.isSeqInLpOrC0_of_ne_top hp_top).1 hlp
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hmem.summable hp_pos))
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (dualSupNorm_nonneg _ _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
    exact lp.norm_le_of_forall_le (dualSupNorm_nonneg _ _) fun n ↦
      norm_apply_le_dualSupNorm (hfin k) (hxA n)
  let r : ℝ≥0∞ := max p 2
  have hr2 : 2 ≤ r := le_max_right p 2
  have hr1 : 1 < r := (by norm_num : (1 : ℝ≥0∞) < 2).trans_le hr2
  have : Fact (1 ≤ r) := ⟨hr1.le⟩
  have hr_top : r ≠ ∞ := (max_lt (lt_top_iff_ne_top.2 hp_top) (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
  have hMr : M.summingENorm r < ⊤ := TauCeti.mem_absolutelySummingOperators.1
    (TauCeti.absolutelySummingOperators_le_of_exponent_le (le_max_left p 2) hM_sum)
  obtain ⟨L, _, _, hL_refl, jr, S, hjr_norm, hM_fac⟩ :=
    exists_reflexive_factorization_of_summingENorm_lt_top.{u₁, max u₁ u₂, u₁}
      (lp.isInjectiveNormed_top.{max u₁ (max u₁ u₂), u₁, 0} ℕ) hr1 hr_top hMr
  obtain ⟨a, φ, hφ, hw_tend⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_reflexive_factorization hL_refl
      (fun n ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ n)
      (fun n z ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero z n)
      (fun _ _ h ↦ lp.ext (funext h)) M jr hjr_norm S hM_fac x (fun _ _ ↦ rfl)
  exact ⟨toWeakSpace 𝕜 E a, φ, hφ, hw_tend.congr fun k ↦ hux (φ k)⟩

/-- **Corollary 5.22(ii) (`\label{c:Banach-lim-wsp}`, relative weak compactness)**: in a Banach
space `E` over `𝕜 ∈ {ℝ, ℂ}`, for `1 ≤ p < ∞`, every `p`-limited subset `A ⊆ E` has compact weak
closure `IsCompact (closure (toWeakSpace 𝕜 E '' A))` (under standard Lean axioms). -/
theorem isCompact_closure_toWeakSpace_of_isPLimited {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {A : Set E} (hA : IsPLimited 𝕜 p A) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) :=
  isCompact_closure_toWeakSpace_of_isPQVStarSet hp_top (isPLimited_iff.1 hA).isPQVStarSet

/-- **Corollary 5.22(ii) (`\label{c:Banach-lim-wsp}`, relative weak sequential compactness)**: in a
Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, for `1 ≤ p < ∞`, every `p`-limited subset `A ⊆ E` is relatively
sequentially compact in `WeakSpace 𝕜 E` and satisfies `WeakSpace.IsRelWeaklySeqPCompact 𝕜 ∞ A`
(under standard Lean axioms). -/
theorem isRelSeqCompact_toWeakSpace_of_isPLimited {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {A : Set E} (hA : IsPLimited 𝕜 p A) :
    IsRelSeqCompact (toWeakSpace 𝕜 E '' A) ∧ WeakSpace.IsRelWeaklySeqPCompact 𝕜 ∞ A := by
  have hcpt := isCompact_closure_toWeakSpace_of_isPLimited hp_top hA
  have hsc : IsRelSeqCompact (toWeakSpace 𝕜 E '' A) :=
    ((WeakSpace.isRelCompact_tfae (toWeakSpace 𝕜 E '' A)).out 1 3).1 (isRelCompact_iff.2 hcpt)
  refine ⟨hsc, WeakSpace.isRelWeaklySeqPCompact_iff.2 fun x hxA ↦ ?_⟩
  obtain ⟨w, φ, hφ, hlim⟩ := hsc (fun n ↦ toWeakSpace 𝕜 E (x n))
    (fun n ↦ mem_image_of_mem _ (hxA n))
  refine ⟨(toWeakSpace 𝕜 E).symm w, φ, hφ, ?_⟩
  rw [WeakSpace.isWeaklyPConvergent_top_iff, LinearEquiv.apply_symm_apply]
  exact hlim

/-- **Post-Corollary 5.22 Bourgain--Diestel note (`main.tex`, line 1675)**: if `E` is a Banach space
containing no `ℓ₁`-sequence, then every limited subset `A ⊆ E` is relatively weakly compact and
relatively weakly sequentially compact. -/
theorem isCompact_closure_toWeakSpace_of_isLimited_of_not_isEllOneSeq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) {A : Set E} (hA : IsLimited 𝕜 A) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) ∧ IsRelSeqCompact (toWeakSpace 𝕜 E '' A) := by
  have hlim : NormedSpace.IsLimitedSet 𝕜 A := isLimited_iff_isLimitedSet_normed.1 hA
  exact ⟨hlim.isCompact_closure_toWeakSpace hno, hlim.isRelSeqCompact_toWeakSpace hno⟩

/-- Coordinate sign sequence $f_n : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ in
$\mathbb{R}^{\mathfrak{c}}$ witnessing **Remark 5.23**. -/
@[expose] def cantorSignSeq (n : ℕ) (c : ℕ → Bool) : ℝ := if c n then 1 else -1

@[simp] theorem cantorSignSeq_apply (n : ℕ) (c : ℕ → Bool) :
    cantorSignSeq n c = if c n then 1 else -1 := rfl

/-- **Remark 5.23**: in the non-Banach product
locally convex space $E = ((\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}) \cong
\mathbb{R}^{\mathfrak{c}}$, the sequence `S = Set.range cantorSignSeq` is von Neumann bounded and
is both a `(p, q)`-limited set and a `(p, q)`-`(V*)` set for all `1 ≤ p ≤ q ≤ ∞`, yet `S` is neither
weakly sequentially precompact nor sequentially precompact. -/
theorem cantorSignSeq_isPQLimited_not_isWeaklySeqPrecompact :
    let E := (ℕ → Bool) → ℝ
    let S : Set E := Set.range cantorSignSeq
    IsVonNBounded ℝ S ∧
      (∀ (p q : ℝ≥0∞), 1 ≤ p → p ≤ q → IsPQLimited ℝ p q S ∧ IsPQVStarSet ℝ p q S) ∧
      ¬ WeakSpace.IsWeaklySeqPPrecompact ℝ ∞ S ∧
      ¬ @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) S := by
  classical
  dsimp only
  let E := (ℕ → Bool) → ℝ
  let S : Set E := Set.range cantorSignSeq
  have hproj_sub (c : ℕ → Bool) :
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ → Bool ↦ ℝ) c '' S ⊆
        ({(1 : ℝ), (-1 : ℝ)} : Set ℝ) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change cantorSignSeq n c ∈ ({(1 : ℝ), (-1 : ℝ)} : Set ℝ)
    by_cases hcn : c n = true <;> simp [cantorSignSeq, hcn]
  have hfin_two : ({(1 : ℝ), (-1 : ℝ)} : Set ℝ).Finite :=
    (Set.finite_singleton (-1 : ℝ)).insert 1
  have hpq : ∀ (p q : ℝ≥0∞), 1 ≤ p → p ≤ q → IsPQLimited ℝ p q S ∧ IsPQVStarSet ℝ p q S :=
    fun p q _ hpq_le ↦ by
      have hlim : IsPQLimited ℝ p q S :=
        (isPQLimited_pi_iff (𝕜 := ℝ) (E := fun _ : ℕ → Bool ↦ ℝ) (p := p) (q := q)).2 fun c ↦
          (isPQLimited_of_finite hpq_le hfin_two).mono (hproj_sub c)
      exact ⟨hlim, hlim.isPQVStarSet⟩
  have hbdd : IsVonNBounded ℝ S := (hpq 1 1 le_rfl le_rfl).1.isVonNBounded le_rfl
  have hnot_wsp : ¬ WeakSpace.IsWeaklySeqPPrecompact ℝ ∞ S := fun hwsp ↦ by
    obtain ⟨φ, hφ, hwc⟩ := hwsp cantorSignSeq fun n ↦ ⟨n, rfl⟩
    have hwc' : WeakSpace.IsWeaklyCauchySeq ℝ (cantorSignSeq ∘ φ) :=
      WeakSpace.isWeaklyPCauchySeq_top_iff.1 hwc
    let c : ℕ → Bool := fun m ↦ decide (∃ k : ℕ, m = φ (2 * k))
    have hc_even (k : ℕ) : cantorSignSeq (φ (2 * k)) c = 1 := by
      have htrue : c (φ (2 * k)) = true := decide_eq_true ⟨k, rfl⟩
      simp [cantorSignSeq, htrue]
    have hc_odd (k : ℕ) : cantorSignSeq (φ (2 * k + 1)) c = -1 := by
      have hfalse : c (φ (2 * k + 1)) = false := decide_eq_false fun ⟨j, hj⟩ ↦ by
        have := hφ.injective hj; omega
      simp [cantorSignSeq, hfalse]
    have hcau : CauchySeq (fun r ↦ cantorSignSeq (φ r) c) :=
      hwc' (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ → Bool ↦ ℝ) c)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcau 1 zero_lt_one
    have hlt := hN (2 * N) (by omega) (2 * N + 1) (by omega)
    rw [hc_even N, hc_odd N, Real.dist_eq] at hlt
    norm_num at hlt
  have hnot_sp : ¬ @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) S := fun hsp ↦ by
    let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    refine hnot_wsp fun x hxS ↦ ?_
    obtain ⟨φ, hφ, hcau⟩ := hsp x hxS
    refine ⟨φ, hφ, WeakSpace.isWeaklyPCauchySeq_top_iff.2 fun ψ ↦ ?_⟩
    exact (uniformContinuous_of_continuousAt_zero ψ.toLinearMap.toAddMonoidHom
      ψ.continuous.continuousAt).comp_cauchySeq hcau
  exact ⟨hbdd, hpq, hnot_wsp, hnot_sp⟩

end Corollary522AndRemark523

/-! ### 4. Bourgain–Diestel Summary Theorem 1.2 -/

section Theorem12

/-- **Theorem 1.2(i)**: in a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`, the family
of limited subsets is closed under subsets, finite sums, absolutely convex hulls, and closed
absolutely convex hulls (and contains every norm-precompact subset). -/
theorem banach_isLimited_closure_properties {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    (∀ {A B : Set E}, IsLimited 𝕜 A → B ⊆ A → IsLimited 𝕜 B) ∧
      (∀ {A B : Set E}, IsLimited 𝕜 A → IsLimited 𝕜 B → IsLimited 𝕜 (A + B)) ∧
      (∀ {ι : Type*} (s : Finset ι) {f : ι → Set E},
        (∀ i ∈ s, IsLimited 𝕜 (f i)) → IsLimited 𝕜 (∑ i ∈ s, f i)) ∧
      (∀ {A : Set E}, IsLimited 𝕜 A → IsLimited 𝕜 (absConvexHull 𝕜 A)) ∧
      (∀ {A : Set E}, IsLimited 𝕜 A → IsLimited 𝕜 (closedAbsConvexHull 𝕜 A)) := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  refine ⟨fun hA hBA ↦ isLimited_iff.2 ((isLimited_iff.1 hA).mono hBA),
    fun hA hB ↦ isLimited_iff.2 ((isLimited_iff.1 hA).add (isLimited_iff.1 hB)),
    fun {_} s {_} hf ↦ isLimited_iff.2 (isPQLimited_sum_finset s fun i hi ↦
      isLimited_iff.1 (hf i hi)),
    fun hA ↦ isLimited_iff.2 (isLimited_iff.1 hA).absConvexHull,
    fun hA ↦ isLimited_iff.2 (isLimited_iff.1 hA).closedAbsConvexHull⟩

/-- **Theorem 1.2(ii)**: if a Banach space `E` contains no isomorphic copy
of `ℓ₁` (i.e., no `ℓ₁`-sequence), then every limited subset `A ⊆ E` is relatively weakly compact. -/
theorem banach_isCompact_closure_toWeakSpace_of_isLimited {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hno : ∀ y : ℕ → E, ¬ lp.IsEllOneSeq 𝕜 y) {A : Set E} (hA : IsLimited 𝕜 A) :
    IsCompact (closure (toWeakSpace 𝕜 E '' A)) :=
  (isCompact_closure_toWeakSpace_of_isLimited_of_not_isEllOneSeq hno hA).1

/-- **Theorem 1.2(iii)**: every limited subset `A` of a Banach space `E` is
weakly sequentially precompact (proved under standard Lean axioms via Ruess's Rosenthal-property
theorem and Theorem 5.21 at `p = ∞`). -/
theorem banach_isWeaklySeqPrecompact_of_isLimited {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {A : Set E} (hA : IsLimited 𝕜 A) :
    WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
  have : ConvenientSpace E := CompleteSpace.convenientSpace
  have : IsLocallyComplete 𝕜 E := (isLocallyComplete_iff_convenientSpace (𝕜 := 𝕜)).2 inferInstance
  have : HasRosenthalProperty 𝕜 E :=
    hasRosenthalProperty_of_isLocallyComplete_of_metrizable fun _ _ _ ↦ inferInstance
  exact isWeaklySeqPrecompact_of_isPLimited_of_hasRosenthalProperty le_top
    (isPLimited_iff.2 (isLimited_iff.1 hA))

/-- **Theorem 1.2(iv) (`\label{t:limited-BD}`, full equivalence)**: if a Banach space `E` is
separable or reflexive (`Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)`), then a subset
`A ⊆ E` has compact norm closure `IsCompact (closure A)` if and only if `A` is limited (proved under
standard Lean axioms via Corollary 3.19 and weak-$*$ angelicity). -/
theorem banach_isCompact_closure_iff_isLimited_of_separable_or_reflexive {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hE : SeparableSpace E ∨ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {A : Set E} :
    IsCompact (closure A) ↔ IsLimited 𝕜 A := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace
  have hmackey :
      (inferInstance : TopologicalSpace E) = ((topDualPairing 𝕜 E).flip).mackeyTopology :=
    QuasibarrelledSpace.mackeySpace (𝕜 := 𝕜)
  have hang_wd : AngelicSpace (WeakDual 𝕜 E) := by
    rcases hE with hsep | hrefl
    · exact WeakDual.instAngelicSpace_of_separableSpace
    · exact WeakDual.angelicSpace_of_surjective_inclusionInDoubleDual hrefl
  have hang_ws : AngelicSpace (WeakSpace 𝕜 (WeakDual 𝕜 E)) :=
    (weakDualEquivWeakSpace 𝕜 E).angelicSpace_iff.1 hang_wd
  have : IsVonNComplete 𝕜 E := isVonNComplete_iff_of_uniformSpace.2 fun _ hs _ ↦
    hs.closure.isCompact_of_isComplete isClosed_closure.isComplete
  constructor
  · intro hcpt
    have hA_bdd : IsVonNBounded 𝕜 A :=
      (NormedSpace.isVonNBounded_iff 𝕜).2 (hcpt.isBounded.subset subset_closure)
    exact (isCompact_closure_iff_isLimited_of_mackey_or_reflexive_or_separable
      (Or.inl ⟨hmackey, inferInstance, hang_ws⟩) hA_bdd).1 hcpt
  · intro hA
    have hA_bdd : IsVonNBounded 𝕜 A := (isLimited_iff.1 hA).isVonNBounded le_top
    exact (isCompact_closure_iff_isLimited_of_mackey_or_reflexive_or_separable
      (Or.inl ⟨hmackey, inferInstance, hang_ws⟩) hA_bdd).2 hA

/-- **Theorem 1.2(iv)**: if a Banach space `E` is separable or reflexive,
then every limited subset `A ⊆ E` is relatively compact (`IsCompact (closure A)`). -/
theorem banach_isCompact_closure_of_isLimited_of_separable_or_reflexive {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hE : SeparableSpace E ∨ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    {A : Set E} (hA : IsLimited 𝕜 A) :
    IsCompact (closure A) :=
  (banach_isCompact_closure_iff_isLimited_of_separable_or_reflexive hE).2 hA

end Theorem12

end Papers.arxiv_2403_02016
