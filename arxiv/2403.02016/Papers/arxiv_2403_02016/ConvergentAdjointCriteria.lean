module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import Papers.arxiv_2403_02016.PolarAndConvergentOps

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Operator Criteria for $p$-Convergent Adjoints (`arXiv:2403.02016`, Theorem 5.5(iii) – Cor 5.8)

This module formalizes the sequential (pre)compactness characterizations of Theorem 5.5(iii)–(v),
Remark 5.6, Corollary 5.7 (including its Case 1 counterexample on $\ell_2$), and Corollary 5.8 of
Saak Gabriyelyan, *Limited type subsets of locally convex spaces* (`arXiv:2403.02016v1`, Section 5):

1. **Theorem 5.5(iii)–(v)**:
   - Repaired equivalences `(i) ↔ (ii) ↔ (iii) ↔ (iv)` for Hölder conjugate exponents
     $1 < p, p^\ast < \infty$ (`tfae_isPQLimited_image_of_holderConjugate`).
   - Repaired equivalences `(i) ↔ (ii) ↔ (iii)` and `(v)` for $p = 1$ ($S : C_0(\mathbb{N},
     \mathbb{K}) \to L'_{w^\ast}$, `tfae_isPQLimited_image_one`,
     `tfae_isPQLimited_image_one_seqCompact`).
2. **Remark 5.6**:
   - On a Hausdorff feral locally convex space $E$, $\beta(E', E) = \sigma(E', E)$ and
     $T^\ast : L'_{w^\ast} \to E'_\beta$ is continuous
     (`strongDual_topology_eq_weakDual_of_isFeralSpace`,
     `continuous_weakDualAdjoint_of_isFeralSpace`).
3. **Corollary 5.7 and Corollary 5.8**:
   - Unconditional equivalence `(i) ↔ (ii)`
     (`forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id`).
   - Case 1 counterexample refuting literal Corollary 5.7(iii)–(iv) on $E = \ell_2(\mathbb{N},
     \mathbb{R})$ at $p = 2$ (`corollary5_7_iii_iv_weakDual_counterexample`), and sharp repaired
     equivalences with $\mathrm{Id}_{E'} \circ S : X \to E'_\beta$ for $1 \le p < \infty$
     (`tfae_forall_isVonNBounded_isPQLimited_of_holderConjugate`,
     `tfae_forall_isVonNBounded_isPQLimited_one`,
     `tfae_forall_isVonNBounded_isPQLimited_one_seqCompact`).
   - Complete continuity of $\mathrm{Id}_{E'} : E'_{w^\ast} \to E'_\beta$ iff every bounded set in
     $E$ is limited, implying the Grothendieck property (`forall_isVonNBounded_isLimited_iff`,
     `isGrothendieckSpace_of_forall_isVonNBounded_isLimited`).

## Main declarations

- `Papers.arxiv_2403_02016.tfae_isPQLimited_image_of_holderConjugate`
- `Papers.arxiv_2403_02016.tfae_isPQLimited_image_one`
- `Papers.arxiv_2403_02016.tfae_isPQLimited_image_one_seqCompact`
- `Papers.arxiv_2403_02016.strongDual_topology_eq_weakDual_of_isFeralSpace`
- `Papers.arxiv_2403_02016.continuous_weakDualAdjoint_of_isFeralSpace`
- `Papers.arxiv_2403_02016.forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id`
- `Papers.arxiv_2403_02016.corollary5_7_iii_iv_weakDual_counterexample`
- `Papers.arxiv_2403_02016.tfae_forall_isVonNBounded_isPQLimited_of_holderConjugate`
- `Papers.arxiv_2403_02016.tfae_forall_isVonNBounded_isPQLimited_one`
- `Papers.arxiv_2403_02016.tfae_forall_isVonNBounded_isPQLimited_one_seqCompact`
- `Papers.arxiv_2403_02016.forall_isVonNBounded_isLimited_iff`
- `Papers.arxiv_2403_02016.isGrothendieckSpace_of_forall_isVonNBounded_isLimited`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{t:bounded-to-p-lim}` (parts `(iii)–(v)`): `tfae_isPQLimited_image_of_holderConjugate`,
  `tfae_isPQLimited_image_one`, `tfae_isPQLimited_image_one_seqCompact`
- `\label{rem:Lw-Eb-cont}`: `strongDual_topology_eq_weakDual_of_isFeralSpace`,
  `continuous_weakDualAdjoint_of_isFeralSpace`
- `\label{c:Bo=Lim-2}`: `forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id`,
  `corollary5_7_iii_iv_weakDual_counterexample`,
  `tfae_forall_isVonNBounded_isPQLimited_of_holderConjugate`,
  `tfae_forall_isVonNBounded_isPQLimited_one`,
  `tfae_forall_isVonNBounded_isPQLimited_one_seqCompact`
- `\label{c:Bo=Lim-infty}`: `forall_isVonNBounded_isLimited_iff`,
  `isGrothendieckSpace_of_forall_isVonNBounded_isLimited`

## Formalization Notes

1. **Theorem 5.5(iii), (v) (`main.tex`, lines 1313, 1320, 1326)**: `(iii)` requires $1 \le p <
   \infty$ (refuted at $p = \infty$ by `theorem5_5_iii_infty_counterexample`), and in `(v)` weak
   sequential $1$-completeness of $L'_{w^\ast}$ is redundant once $E'_\beta$ is sequentially
   complete.
2. **Corollary 5.7(iii)–(v) (`main.tex`, lines 1365, 1369, 1373)**: omits composition with
   $\mathrm{Id}_{E'} : E'_{w^\ast} \to E'_\beta$ and omits $p < \infty$ in `(iii)`; refuted on
   $E = \ell_2(\mathbb{N}, \mathbb{R})$ at $p = 2$ by `corollary5_7_iii_iv_weakDual_counterexample`
   and repaired with $\mathrm{Id}_{E'} \circ S : X \to E'_\beta$ for $1 \le p < \infty$.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM Uniformity
  ZeroAtInfty

/-! ### 1. Gliding-Hump Extraction and Operator Synthesis Helpers -/

section Helpers

private lemma tendsto_of_cauchySeq_of_tendsto_toWeakSpace {𝕜 F : Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F] {u : ℕ → F} {a : F}
    (hcau : @CauchySeq F ℕ (IsTopologicalAddGroup.rightUniformSpace F) _ u)
    (hw : Tendsto (fun n ↦ toWeakSpace 𝕜 F (u n)) atTop (𝓝 (toWeakSpace 𝕜 F a))) :
    Tendsto u atTop (𝓝 a) := by
  have _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  rw [← tendsto_sub_nhds_zero_iff]
  have hw0 : Tendsto (fun n ↦ toWeakSpace 𝕜 F (u n - a)) atTop (𝓝 (toWeakSpace 𝕜 F 0)) := by
    simpa only [map_sub, map_zero] using tendsto_sub_nhds_zero_iff.2 hw
  refine ((nhds_hasBasis_absConvex_closed 𝕜 F).tendsto_right_iff).2 ?_
  rintro V ⟨hV_nhds, hV_cl, hV_abs⟩
  have hent : {pq : F × F | pq.1 - pq.2 ∈ V} ∈ 𝓤 F := by
    rw [uniformity_eq_comap_nhds_zero F]
    refine Filter.mem_of_superset (Filter.preimage_mem_comap hV_nhds) fun ⟨p₁, p₂⟩ hp ↦ ?_
    change p₁ - p₂ ∈ V
    have hneg : p₁ - p₂ = (-1 : 𝕜) • (p₂ - p₁) := by simp [neg_sub]
    rw [hneg]
    exact hV_abs.1.smul_mem (by simp) hp
  obtain ⟨K, hK⟩ := cauchySeq_iff.1 hcau _ hent
  refine eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩
  let Sk : Set F := {z : F | (u k - a) - z ∈ V}
  have hSk_cl : IsClosed Sk := hV_cl.preimage ((continuous_const).sub continuous_id)
  have hSk_conv : Convex ℝ Sk := fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hc12 ↦ by
    change (u k - a) - (c₁ • z₁ + c₂ • z₂) ∈ V
    have heq : (u k - a) - (c₁ • z₁ + c₂ • z₂) =
        c₁ • ((u k - a) - z₁) + c₂ • ((u k - a) - z₂) := by
      calc (u k - a) - (c₁ • z₁ + c₂ • z₂)
          = (c₁ + c₂) • (u k - a) - (c₁ • z₁ + c₂ • z₂) := by rw [hc12, one_smul]
        _ = c₁ • ((u k - a) - z₁) + c₂ • ((u k - a) - z₂) := by
            simp only [add_smul, smul_sub]; abel
    rw [heq]; exact (convex_RCLike_iff_convex_real.1 hV_abs.2) hz₁ hz₂ hc₁ hc₂ hc12
  have hmem_cl : toWeakSpace 𝕜 F 0 ∈ closure (toWeakSpace 𝕜 F '' Sk) :=
    mem_closure_of_tendsto hw0 (eventually_atTop.2 ⟨K, fun m hm ↦
      ⟨u m - a, by change (u k - a) - (u m - a) ∈ V; rw [sub_sub_sub_cancel_right]
                   exact hK k hk m hm, rfl⟩⟩)
  have hSk_wcl : IsClosed (toWeakSpace 𝕜 F '' Sk) := by
    let _ : LocallyConvexSpace ℝ (WeakSpace 𝕜 F) := WeakBilin.locallyConvexSpace
    rw [← closure_subset_iff_isClosed]
    intro w hw_cl
    let x : F := (toWeakSpace 𝕜 F).symm w
    have hx_Sk : x ∈ Sk := by
      by_contra hnot
      obtain ⟨f, u_bd, hfu, hux⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
        hSk_conv hSk_cl hnot
      have hcl_sub : closure (toWeakSpace 𝕜 F '' Sk) ⊆
          {z : WeakSpace 𝕜 F | RCLike.re (f ((toWeakSpace 𝕜 F).symm z)) ≤ u_bd} :=
        closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact (hfu y hy).le)
          (isClosed_le (RCLike.continuous_re.comp
            (WeakBilin.eval_continuous (topDualPairing 𝕜 F).flip f)) continuous_const)
      exact hux.not_ge (hcl_sub hw_cl)
    exact ⟨x, hx_Sk, LinearEquiv.apply_symm_apply _ w⟩
  rw [hSk_wcl.closure_eq] at hmem_cl
  obtain ⟨z, hzSk, hz0⟩ := hmem_cl
  have hz_eq : z = 0 := (toWeakSpace 𝕜 F).injective hz0
  change (u k - a) - z ∈ V at hzSk
  rw [hz_eq, sub_zero] at hzSk
  exact hzSk

private lemma cauchySeq_weakDual_of_forall_eval {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L]
    [Module 𝕜 L] [TopologicalSpace L] {u : ℕ → WeakDual 𝕜 L}
    (h : ∀ y : L, CauchySeq (fun n ↦ u n y)) :
    @CauchySeq (WeakDual 𝕜 L) ℕ (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)) _ u := by
  let _ : UniformSpace (WeakDual 𝕜 L) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)
  have _ : IsUniformAddGroup (WeakDual 𝕜 L) := isUniformAddGroup_of_addCommGroup
  have hw := LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 L)
  change Cauchy (map u atTop)
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance, (hw.tendsto_nhds _ 0).2 fun y ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h y) ε hε
  refine Filter.mem_prod_iff.2 ⟨Set.Ici N, Ici_mem_atTop N, Set.Ici N, Ici_mem_atTop N, ?_⟩
  rintro ⟨m, n⟩ ⟨hm, hn⟩
  have hlt := hN m hm n hn
  rw [dist_eq_norm] at hlt
  change ‖(u m - u n - 0) y‖ < ε
  have hsub_app : (u m - u n - 0) y = u m y - u n y := by
    rw [sub_zero]; rfl
  rw [hsub_app]
  exact hlt

private lemma weakDual_finset_sum_apply {𝕜 L ι : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L] (s : Finset ι) (f : ι → WeakDual 𝕜 L) (y : L) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a y + ·) ih

private lemma exists_weakDualSeqCLM_lp {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L]
    (hL_seq : @IsSeqComplete (WeakDual 𝕜 L)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)))
    {p pStar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [p.HolderConjugate pStar]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (χ : ℕ → WeakDual 𝕜 L)
    (hχ : WeakSpace.IsWeaklyPSummable 𝕜 p χ) :
    ∃ S : lp (fun _ : ℕ ↦ 𝕜) pStar →L[𝕜] WeakDual 𝕜 L,
      ∀ n : ℕ, S (lp.single pStar n 1) = χ n := by
  have hpStar_top : pStar ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt pStar p).2 hp1).ne
  have hp_real : p.toReal.HolderConjugate pStar.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hpStar_top
  have hp_pos : 0 < p.toReal := hp_real.pos
  have hpStar_pos : 0 < pStar.toReal := hp_real.symm.pos
  have hmem_p (y : L) : Memℓp (fun n ↦ χ n y) p := by
    let evy : StrongDual 𝕜 (WeakDual 𝕜 L) :=
      { toLinearMap := { toFun := fun φ ↦ φ y, map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
        cont := WeakDual.eval_continuous y }
    exact (lp.isSeqInLpOrC0_of_ne_top hp_top).1 (hχ evy)
  have hfinite_bound (c : lp (fun _ : ℕ ↦ 𝕜) pStar) (y : L) (s : Finset ℕ) :
      ∑ n ∈ s, ‖c n * χ n y‖ ≤
        ‖c‖ * ‖(⟨fun n ↦ χ n y, hmem_p y⟩ : lp (fun _ : ℕ ↦ 𝕜) p)‖ := by
    let gp : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun n ↦ χ n y, hmem_p y⟩
    have hhold := Real.inner_le_Lp_mul_Lq s (fun n ↦ ‖c n‖) (fun n ↦ ‖gp n‖) hp_real.symm
    have h1 := (lp.memℓp c).summable hpStar_pos
    have h2 := (lp.memℓp gp).summable hp_pos
    have hcs : (∑ n ∈ s, ‖c n‖ ^ pStar.toReal) ^ (1 / pStar.toReal) ≤ ‖c‖ := by
      rw [one_div]
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        ((h1.sum_le_tsum s fun _ _ ↦ by positivity).trans_eq (lp.hasSum_norm hpStar_pos c).tsum_eq)
        (inv_nonneg.2 hpStar_pos.le)).trans_eq
        (by rw [← Real.rpow_mul (norm_nonneg c), mul_inv_cancel₀ hpStar_pos.ne', Real.rpow_one])
    have hgs : (∑ n ∈ s, ‖gp n‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖gp‖ := by
      rw [one_div]
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        ((h2.sum_le_tsum s fun _ _ ↦ by positivity).trans_eq (lp.hasSum_norm hp_pos gp).tsum_eq)
        (inv_nonneg.2 hp_pos.le)).trans_eq
        (by rw [← Real.rpow_mul (norm_nonneg gp), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one])
    calc ∑ n ∈ s, ‖c n * χ n y‖ = ∑ n ∈ s, ‖c n‖ * ‖gp n‖ :=
          Finset.sum_congr rfl fun n _ ↦ norm_mul (c n) (χ n y)
      _ ≤ (∑ n ∈ s, ‖c n‖ ^ pStar.toReal) ^ (1 / pStar.toReal) *
            (∑ n ∈ s, ‖gp n‖ ^ p.toReal) ^ (1 / p.toReal) := by
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using hhold
      _ ≤ ‖c‖ * ‖gp‖ := mul_le_mul hcs hgs
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          (norm_nonneg c)
  have hsum_mul (c : lp (fun _ : ℕ ↦ 𝕜) pStar) (y : L) :
      Summable (fun n : ℕ ↦ ‖c n * χ n y‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (hfinite_bound c y)
  let part (c : lp (fun _ : ℕ ↦ 𝕜) pStar) (N : ℕ) : WeakDual 𝕜 L :=
    ∑ n ∈ Finset.range N, c n • χ n
  have hpart_apply (c : lp (fun _ : ℕ ↦ 𝕜) pStar) (N : ℕ) (y : L) :
      part c N y = ∑ n ∈ Finset.range N, c n * χ n y :=
    weakDual_finset_sum_apply (Finset.range N) (fun n ↦ c n • χ n) y
  have hex_lim (c : lp (fun _ : ℕ ↦ 𝕜) pStar) :
      ∃ φ : WeakDual 𝕜 L, ∀ y : L, φ y = ∑' n : ℕ, c n * χ n y := by
    have hcau := cauchySeq_weakDual_of_forall_eval (u := part c) fun y ↦ by
      have hhas := (Summable.of_norm (hsum_mul c y)).hasSum
      have heq : (fun N ↦ part c N y) = fun N ↦ ∑ n ∈ Finset.range N, c n * χ n y :=
        funext fun N ↦ hpart_apply c N y
      rw [heq]; exact hhas.tendsto_sum_nat.cauchySeq
    obtain ⟨φ, hφ⟩ := hL_seq.1 _ hcau
    refine ⟨φ, fun y ↦ tendsto_nhds_unique (((WeakDual.eval_continuous y).tendsto φ).comp hφ) ?_⟩
    exact (Summable.of_norm (hsum_mul c y)).hasSum.tendsto_sum_nat.congr fun N ↦
      (hpart_apply c N y).symm
  choose Sfun hSfun using hex_lim
  refine ⟨{
    toFun := Sfun
    map_add' := fun c₁ c₂ ↦ DFunLike.ext _ _ fun y ↦ by
      change Sfun (c₁ + c₂) y = Sfun c₁ y + Sfun c₂ y
      rw [hSfun, hSfun, hSfun, ← (Summable.of_norm (hsum_mul c₁ y)).tsum_add
        (Summable.of_norm (hsum_mul c₂ y))]
      exact tsum_congr fun n ↦ by simp [add_mul]
    map_smul' := fun r c ↦ DFunLike.ext _ _ fun y ↦ by
      change Sfun (r • c) y = r * Sfun c y
      rw [hSfun, hSfun, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp [mul_assoc]
    cont := WeakDual.continuous_of_continuous_eval fun y ↦ by
      let gp : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun n ↦ χ n y, hmem_p y⟩
      let fy : lp (fun _ : ℕ ↦ 𝕜) pStar →L[𝕜] 𝕜 :=
        LinearMap.mkContinuous
          { toFun := fun c ↦ Sfun c y
            map_add' := fun c₁ c₂ ↦ by
              rw [hSfun, hSfun, hSfun, ← (Summable.of_norm (hsum_mul c₁ y)).tsum_add
                (Summable.of_norm (hsum_mul c₂ y))]
              exact tsum_congr fun n ↦ by simp [add_mul]
            map_smul' := fun r c ↦ by
              rw [hSfun, hSfun, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
              exact tsum_congr fun n ↦ by simp [mul_assoc] }
          ‖gp‖ fun c ↦ by
            rw [LinearMap.coe_mk, AddHom.coe_mk, hSfun]
            refine (norm_tsum_le_tsum_norm (hsum_mul c y)).trans ?_
            exact ((hsum_mul c y).tsum_le_of_sum_le (hfinite_bound c y)).trans_eq (mul_comm _ _)
      exact fy.continuous }, fun n ↦ DFunLike.ext _ _ fun y ↦ ?_⟩
  change Sfun (lp.single pStar n 1) y = χ n y
  rw [hSfun, tsum_eq_single n fun k hkn ↦ by simp [lp.single_apply, hkn]]
  simp [lp.single_apply]

private lemma exists_weakDualSeqCLM_c0 {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L]
    (hL_seq : @IsSeqComplete (WeakDual 𝕜 L)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)))
    (χ : ℕ → WeakDual 𝕜 L) (hχ : WeakSpace.IsWeaklyPSummable 𝕜 1 χ) :
    ∃ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 L,
      ∀ n : ℕ, S (ZeroAtInftyContinuousMap.single n 1) = χ n := by
  have hmem_1 (y : L) : Memℓp (fun n ↦ χ n y) 1 := by
    let evy : StrongDual 𝕜 (WeakDual 𝕜 L) :=
      { toLinearMap := { toFun := fun φ ↦ φ y, map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
        cont := WeakDual.eval_continuous y }
    exact (lp.isSeqInLpOrC0_of_ne_top ENNReal.one_ne_top).1 (hχ evy)
  have hsum_mul (c : C₀(ℕ, 𝕜)) (y : L) : Summable (fun n : ℕ ↦ ‖c n * χ n y‖) := by
    have h1 : Summable (fun n : ℕ ↦ ‖χ n y‖) := by
      simpa [ENNReal.toReal_one, Real.rpow_one] using (hmem_1 y).summable zero_lt_one
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1.mul_left ‖c‖)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm c n) (norm_nonneg _)
  let part (c : C₀(ℕ, 𝕜)) (N : ℕ) : WeakDual 𝕜 L := ∑ n ∈ Finset.range N, c n • χ n
  have hpart_apply (c : C₀(ℕ, 𝕜)) (N : ℕ) (y : L) :
      part c N y = ∑ n ∈ Finset.range N, c n * χ n y :=
    weakDual_finset_sum_apply (Finset.range N) (fun n ↦ c n • χ n) y
  have hex_lim (c : C₀(ℕ, 𝕜)) :
      ∃ φ : WeakDual 𝕜 L, ∀ y : L, φ y = ∑' n : ℕ, c n * χ n y := by
    have hcau := cauchySeq_weakDual_of_forall_eval (u := part c) fun y ↦ by
      have hhas := (Summable.of_norm (hsum_mul c y)).hasSum
      have heq : (fun N ↦ part c N y) = fun N ↦ ∑ n ∈ Finset.range N, c n * χ n y :=
        funext fun N ↦ hpart_apply c N y
      rw [heq]; exact hhas.tendsto_sum_nat.cauchySeq
    obtain ⟨φ, hφ⟩ := hL_seq.1 _ hcau
    refine ⟨φ, fun y ↦ tendsto_nhds_unique (((WeakDual.eval_continuous y).tendsto φ).comp hφ) ?_⟩
    exact (Summable.of_norm (hsum_mul c y)).hasSum.tendsto_sum_nat.congr fun N ↦
      (hpart_apply c N y).symm
  choose Sfun hSfun using hex_lim
  refine ⟨{
    toFun := Sfun
    map_add' := fun c₁ c₂ ↦ DFunLike.ext _ _ fun y ↦ by
      change Sfun (c₁ + c₂) y = Sfun c₁ y + Sfun c₂ y
      rw [hSfun, hSfun, hSfun, ← (Summable.of_norm (hsum_mul c₁ y)).tsum_add
        (Summable.of_norm (hsum_mul c₂ y))]
      exact tsum_congr fun n ↦ by simp [add_mul]
    map_smul' := fun r c ↦ DFunLike.ext _ _ fun y ↦ by
      change Sfun (r • c) y = r * Sfun c y
      rw [hSfun, hSfun, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by simp [mul_assoc]
    cont := WeakDual.continuous_of_continuous_eval fun y ↦ by
      let gp : lp (fun _ : ℕ ↦ 𝕜) 1 := ⟨fun n ↦ χ n y, hmem_1 y⟩
      let fy : C₀(ℕ, 𝕜) →L[𝕜] 𝕜 :=
        LinearMap.mkContinuous
          { toFun := fun c ↦ Sfun c y
            map_add' := fun c₁ c₂ ↦ by
              rw [hSfun, hSfun, hSfun, ← (Summable.of_norm (hsum_mul c₁ y)).tsum_add
                (Summable.of_norm (hsum_mul c₂ y))]
              exact tsum_congr fun n ↦ by simp [add_mul]
            map_smul' := fun r c ↦ by
              rw [hSfun, hSfun, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
              exact tsum_congr fun n ↦ by simp [mul_assoc] }
          ‖gp‖ fun c ↦ by
            rw [LinearMap.coe_mk, AddHom.coe_mk, hSfun]
            refine (norm_tsum_le_tsum_norm (hsum_mul c y)).trans ?_
            calc ∑' n : ℕ, ‖c n * χ n y‖
                ≤ ∑' n : ℕ, ‖c‖ * ‖gp n‖ :=
                  (hsum_mul c y).tsum_le_tsum
                    (fun n ↦ by
                      rw [norm_mul]
                      exact mul_le_mul_of_nonneg_right
                        (ZeroAtInftyContinuousMap.norm_coe_le_norm c n) (norm_nonneg _))
                    ((lp.hasSum_norm_one gp).summable.mul_left ‖c‖)
              _ = ‖gp‖ * ‖c‖ := by
                  rw [tsum_mul_left, (lp.hasSum_norm_one gp).tsum_eq, mul_comm]
      exact fy.continuous }, fun n ↦ DFunLike.ext _ _ fun y ↦ ?_⟩
  change Sfun (ZeroAtInftyContinuousMap.single n 1) y = χ n y
  rw [hSfun, tsum_eq_single n fun k hkn ↦ by simp [hkn]]
  simp

private noncomputable def lpSingleGenCLM (𝕜 : Type*) [RCLike 𝕜] (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ℕ) :
    𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) q :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ lp.single q n c
      map_add' := fun a b ↦ by ext k; simp [lp.single_apply]
      map_smul' := fun r a ↦ by ext k; by_cases h : k = n <;> simp [lp.single_apply, h] }
    1 fun c ↦ by simp [lp.norm_single (zero_lt_one.trans_le Fact.out)]

/-- Gliding-hump subsequence extraction in $\ell_{p^\ast}(\mathbb{N}, \mathbb{K})$
($1 < p < \infty$, $p$ and $p^\ast$ Hölder conjugate): every bounded coordinatewise null sequence
in $\ell_{p^\ast}$ admits a weakly $p$-summable subsequence. -/
private lemma exists_subseq_isWeaklyPSummable_lp {𝕜 : Type*} [RCLike 𝕜] {p pStar : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pStar)] [p.HolderConjugate pStar] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {y : ℕ → lp (fun _ : ℕ ↦ 𝕜) pStar} (hbdd : IsBounded (Set.range y))
    (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ y k i) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakSpace.IsWeaklyPSummable 𝕜 p (y ∘ ψ) := by
  have hpStar_top : pStar ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt pStar p).2 hp1).ne
  have hp_real : p.toReal.HolderConjugate pStar.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hpStar_top
  have hp_pos : 0 < p.toReal := hp_real.pos
  have hpStar_pos : 0 < pStar.toReal := hp_real.symm.pos
  obtain ⟨C, hC_pos, hC⟩ := hbdd.exists_pos_norm_le
  let blockProj (a b : ℕ) (z : lp (fun _ : ℕ ↦ 𝕜) pStar) : lp (fun _ : ℕ ↦ 𝕜) pStar :=
    ∑ i ∈ Finset.Ico a b, lp.single pStar i (z i)
  have htail_ex (z : lp (fun _ : ℕ ↦ 𝕜) pStar) (M : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ N > M, ‖z - ∑ i ∈ Finset.range N, lp.single pStar i (z i)‖ < δ := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 (lp.hasSum_single hpStar_top z).tendsto_sum_nat δ hδ))
    refine ⟨max N₀ (M + 1), by omega, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hN₀ _ (le_max_left _ _)
  have hhead_ex (N K₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ k > K₀, ‖∑ i ∈ Finset.range N, lp.single pStar i (y k i)‖ < δ := by
    have hcont : Continuous (fun v : Fin N → 𝕜 ↦ ∑ i : Fin N, lpSingleGenCLM 𝕜 pStar i.1 (v i)) :=
      continuous_finsetSum _ fun i _ ↦ (lpSingleGenCLM 𝕜 pStar i.1).continuous.comp
        (continuous_apply i)
    have htend : Tendsto (fun k ↦ ∑ i ∈ Finset.range N, lp.single pStar i (y k i)) atTop (𝓝 0) := by
      have heq : (fun k ↦ ∑ i ∈ Finset.range N, lp.single pStar i (y k i)) =
          fun k ↦ ∑ i : Fin N, lpSingleGenCLM 𝕜 pStar i.1 (y k i.1) :=
        funext fun k ↦ (Fin.sum_univ_eq_sum_range (fun i ↦ lp.single pStar i (y k i)) N).symm
      have h0_sum : (∑ i : Fin N, lpSingleGenCLM 𝕜 pStar i.1 (0 : 𝕜)) = 0 := by simp
      rw [heq, ← h0_sum]
      exact ((hcont.tendsto 0).comp (tendsto_pi_nhds.2 fun i ↦ hcoord i.1)).congr fun _ ↦ rfl
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htend δ hδ)
    refine ⟨max K₁ (K₀ + 1), by omega, ?_⟩
    simpa [dist_zero_right] using hK₁ _ (le_max_left _ _)
  let step : ℕ → ℕ × ℕ × ℕ :=
    Nat.rec
      (0, 0, Classical.choose (htail_ex (y 0) 0 ((1 / 2 : ℝ) ^ (0 : ℕ)) (by positivity)))
      fun j prev ↦
        let δ : ℝ := (1 / 2 : ℝ) ^ (j + 1)
        let k_next := Classical.choose (hhead_ex prev.2.2 prev.1 δ (by positivity))
        let b_next := Classical.choose (htail_ex (y k_next) prev.2.2 δ (by positivity))
        (k_next, prev.2.2, b_next)
  let ψ : ℕ → ℕ := fun j ↦ (step j).1
  let a_seq : ℕ → ℕ := fun j ↦ (step j).2.1
  let b_seq : ℕ → ℕ := fun j ↦ (step j).2.2
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hhead_ex (b_seq j) (ψ j) ((1 / 2 : ℝ) ^ (j + 1)) (by positivity))).1
  have hab_lt (j : ℕ) : a_seq j < b_seq j := by
    cases j with
    | zero =>
      exact (Classical.choose_spec (htail_ex (y 0) 0 ((1 / 2 : ℝ) ^ (0 : ℕ)) (by positivity))).1
    | succ i =>
      exact (Classical.choose_spec
        (htail_ex (y (ψ (i + 1))) (b_seq i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity))).1
  have ha_succ (j : ℕ) : a_seq (j + 1) = b_seq j := rfl
  have hb_mono : StrictMono b_seq := strictMono_nat_of_lt_succ fun j ↦ ha_succ j ▸ hab_lt (j + 1)
  let blk : ℕ → lp (fun _ : ℕ ↦ 𝕜) pStar := fun j ↦ blockProj (a_seq j) (b_seq j) (y (ψ j))
  let rem : ℕ → lp (fun _ : ℕ ↦ 𝕜) pStar := fun j ↦ y (ψ j) - blk j
  have hrem_norm (j : ℕ) : ‖rem j‖ ≤ 2 * (1 / 2 : ℝ) ^ j := by
    cases j with
    | zero =>
      have hlt : ‖y 0 - ∑ i ∈ Finset.range (b_seq 0), lp.single pStar i (y 0 i)‖ <
          (1 / 2 : ℝ) ^ (0 : ℕ) :=
        (Classical.choose_spec (htail_ex (y 0) 0 ((1 / 2 : ℝ) ^ (0 : ℕ)) (by positivity))).2
      change ‖y 0 - ∑ i ∈ Finset.Ico 0 (b_seq 0), lp.single pStar i (y 0 i)‖ ≤
        2 * (1 / 2 : ℝ) ^ (0 : ℕ)
      rw [Nat.Ico_zero_eq_range (b_seq 0)]
      linarith [pow_zero (1 / 2 : ℝ)]
    | succ i =>
      have hsplit : Finset.range (b_seq (i + 1)) =
          Finset.range (b_seq i) ∪ Finset.Ico (b_seq i) (b_seq (i + 1)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have h1 := hab_lt (i + 1); have h2 := ha_succ i; omega
      have hdisj : Disjoint (Finset.range (b_seq i)) (Finset.Ico (b_seq i) (b_seq (i + 1))) := by
        rw [Finset.disjoint_left]; intro m hm₁ hm₂
        have := Finset.mem_range.1 hm₁; have := Finset.mem_Ico.1 hm₂; omega
      have hsum_split : ∑ m ∈ Finset.range (b_seq (i + 1)), lp.single pStar m (y (ψ (i + 1)) m) =
          (∑ m ∈ Finset.range (b_seq i), lp.single pStar m (y (ψ (i + 1)) m)) + blk (i + 1) := by
        rw [hsplit, Finset.sum_union hdisj]
      have heq_rem : rem (i + 1) =
          (y (ψ (i + 1)) -
            ∑ m ∈ Finset.range (b_seq (i + 1)), lp.single pStar m (y (ψ (i + 1)) m)) +
          ∑ m ∈ Finset.range (b_seq i), lp.single pStar m (y (ψ (i + 1)) m) := by
        dsimp only [rem]; rw [hsum_split]; abel
      have h1 : ‖y (ψ (i + 1)) -
            ∑ m ∈ Finset.range (b_seq (i + 1)), lp.single pStar m (y (ψ (i + 1)) m)‖ <
          (1 / 2 : ℝ) ^ (i + 1) :=
        (Classical.choose_spec
          (htail_ex (y (ψ (i + 1))) (b_seq i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity))).2
      have h2 : ‖∑ m ∈ Finset.range (b_seq i), lp.single pStar m (y (ψ (i + 1)) m)‖ <
          (1 / 2 : ℝ) ^ (i + 1) :=
        (Classical.choose_spec
          (hhead_ex (b_seq i) (ψ i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity))).2
      rw [heq_rem]
      exact (norm_add_le _ _).trans ((add_le_add h1.le h2.le).trans_eq (by ring))
  have hrem_weak : WeakSpace.IsWeaklyPSummable 𝕜 p rem := by
    have hrem_1 : IsStronglyPSummable 𝕜 1 rem := by
      rw [isStronglyPSummable_iff_norm]
      refine lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_gen ?_)
      simp_rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _)]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrem_norm
        ((summable_geometric_two).mul_left 2)
    exact (hrem_1.mono Fact.out).isWeaklyPSummable
  have hblk_weak : WeakSpace.IsWeaklyPSummable 𝕜 p blk := fun Φ ↦ by
    let g : lp (fun _ : ℕ ↦ 𝕜) p := (lp.dualEquiv 𝕜 ℕ p pStar hpStar_top).symm Φ
    have hΦ_eq : lp.dualEquiv 𝕜 ℕ p pStar hpStar_top g = Φ :=
      (lp.dualEquiv 𝕜 ℕ p pStar hpStar_top).apply_symm_apply Φ
    refine lp.IsSeqInLpOrC0.of_ne_top hp_top (memℓp_gen ?_)
    have hg_sum := (lp.memℓp g).summable hp_pos
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := C ^ p.toReal * ‖g‖ ^ p.toReal)
      fun S ↦ ?_
    let I : ℕ → Finset ℕ := fun j ↦ Finset.Ico (a_seq j) (b_seq j)
    have hI_disj : Pairwise (Disjoint on I) := fun j₁ j₂ hj ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro m hm₁ hm₂
      have h₁ := Finset.mem_Ico.1 hm₁; have h₂ := Finset.mem_Ico.1 hm₂
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hle : b_seq j₁ ≤ a_seq j₂ := by
          cases j₂ with
          | zero => omega
          | succ r => rw [ha_succ]; exact hb_mono.monotone (Nat.le_of_lt_succ hlt)
        omega
      · have hle : b_seq j₂ ≤ a_seq j₁ := by
          cases j₁ with
          | zero => omega
          | succ r => rw [ha_succ]; exact hb_mono.monotone (Nat.le_of_lt_succ hgt)
        omega
    have hterm (j : ℕ) : ‖Φ (blk j)‖ ^ p.toReal ≤
        C ^ p.toReal * ∑ m ∈ I j, ‖g m‖ ^ p.toReal := by
      have hval : Φ (blk j) = ∑ m ∈ I j, g m * y (ψ j) m := by
        dsimp only [blk, blockProj]
        rw [← hΦ_eq, map_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [lp.dualEquiv_apply_single]
      have hhold := Real.inner_le_Lp_mul_Lq (I j) (fun m ↦ ‖g m‖) (fun m ↦ ‖y (ψ j) m‖) hp_real
      have hy_le : (∑ m ∈ I j, ‖y (ψ j) m‖ ^ pStar.toReal) ^ (1 / pStar.toReal) ≤ C := by
        rw [one_div]
        have hsum_y := ((lp.memℓp (y (ψ j))).summable hpStar_pos).sum_le_tsum (I j)
          fun _ _ ↦ by positivity
        rw [(lp.hasSum_norm hpStar_pos (y (ψ j))).tsum_eq] at hsum_y
        have hrpow_id : (‖y (ψ j)‖ ^ pStar.toReal) ^ pStar.toReal⁻¹ = ‖y (ψ j)‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpStar_pos.ne', Real.rpow_one]
        exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_y
          (inv_nonneg.2 hpStar_pos.le)).trans (hrpow_id.trans_le (hC _ (mem_range_self _)))
      have hsum_g_nn : 0 ≤ (∑ m ∈ I j, ‖g m‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
      have hnorm_le : ‖Φ (blk j)‖ ≤
          (∑ m ∈ I j, ‖g m‖ ^ p.toReal) ^ (1 / p.toReal) * C := by
        rw [hval]
        calc ‖∑ m ∈ I j, g m * y (ψ j) m‖
            ≤ ∑ m ∈ I j, ‖g m‖ * ‖y (ψ j) m‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ (norm_mul _ _).le)
          _ ≤ (∑ m ∈ I j, ‖g m‖ ^ p.toReal) ^ (1 / p.toReal) *
                (∑ m ∈ I j, ‖y (ψ j) m‖ ^ pStar.toReal) ^ (1 / pStar.toReal) := by
              simpa [Real.norm_of_nonneg (norm_nonneg _)] using hhold
          _ ≤ (∑ m ∈ I j, ‖g m‖ ^ p.toReal) ^ (1 / p.toReal) * C :=
              mul_le_mul_of_nonneg_left hy_le hsum_g_nn
      calc ‖Φ (blk j)‖ ^ p.toReal
          ≤ ((∑ m ∈ I j, ‖g m‖ ^ p.toReal) ^ (1 / p.toReal) * C) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le
        _ = C ^ p.toReal * ∑ m ∈ I j, ‖g m‖ ^ p.toReal := by
            rw [Real.mul_rpow hsum_g_nn hC_pos.le, one_div, ← Real.rpow_mul
              (Finset.sum_nonneg fun _ _ ↦ by positivity), inv_mul_cancel₀ hp_pos.ne',
              Real.rpow_one, mul_comm]
    calc ∑ j ∈ S, ‖Φ (blk j)‖ ^ p.toReal
        ≤ ∑ j ∈ S, C ^ p.toReal * ∑ m ∈ I j, ‖g m‖ ^ p.toReal :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = C ^ p.toReal * ∑ m ∈ S.biUnion I, ‖g m‖ ^ p.toReal := by
          rw [← Finset.mul_sum, Finset.sum_biUnion fun i _ j _ hij ↦ hI_disj hij]
      _ ≤ C ^ p.toReal * ‖g‖ ^ p.toReal := mul_le_mul_of_nonneg_left
          ((hg_sum.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
            (lp.hasSum_norm hp_pos g).tsum_eq) (by positivity)
  refine ⟨ψ, hψ_mono, ?_⟩
  have heq : y ∘ ψ = blk + rem := funext fun j ↦ by simp [rem]
  rw [heq]; exact hblk_weak.add hrem_weak

/-- Gliding-hump subsequence extraction in $C_0(\mathbb{N}, \mathbb{K})$: every bounded
coordinatewise null sequence in $C_0(\mathbb{N}, \mathbb{K})$ admits a weakly $1$-summable
subsequence. -/
private lemma exists_subseq_isWeaklyPSummable_c0 {𝕜 : Type*} [RCLike 𝕜]
    {y : ℕ → C₀(ℕ, 𝕜)} (hbdd : IsBounded (Set.range y))
    (hcoord : ∀ i : ℕ, Tendsto (fun k ↦ y k i) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakSpace.IsWeaklyPSummable 𝕜 1 (y ∘ ψ) := by
  obtain ⟨C, hC_pos, hC⟩ := hbdd.exists_pos_norm_le
  let blockProj (a b : ℕ) (z : C₀(ℕ, 𝕜)) : C₀(ℕ, 𝕜) :=
    ∑ i ∈ Finset.Ico a b, ZeroAtInftyContinuousMap.single i (z i)
  have htail_ex (z : C₀(ℕ, 𝕜)) (M : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ N > M, ‖z - ∑ i ∈ Finset.range N, ZeroAtInftyContinuousMap.single i (z i)‖ < δ := by
    have hhas : HasSum (fun i : ℕ ↦ ZeroAtInftyContinuousMap.single i (z i)) z :=
      (ZeroAtInftyContinuousMap.hasSum_smul_single_one z).congr_fun fun i ↦
        (ZeroAtInftyContinuousMap.smul_single_one i (z i)).symm
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (Metric.tendsto_nhds.1 hhas.tendsto_sum_nat δ hδ)
    refine ⟨max N₀ (M + 1), by omega, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hN₀ _ (le_max_left _ _)
  have hhead_ex (N K₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ k > K₀, ‖∑ i ∈ Finset.range N, ZeroAtInftyContinuousMap.single i (y k i)‖ < δ := by
    have htend : Tendsto (fun k ↦
        ∑ i ∈ Finset.range N, ZeroAtInftyContinuousMap.single i (y k i)) atTop (𝓝 0) := by
      have hsum_tend : ∀ s : Finset ℕ,
          Tendsto (fun k ↦ ∑ i ∈ s, ZeroAtInftyContinuousMap.single i (y k i)) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have ha0 : Tendsto (fun k ↦ ZeroAtInftyContinuousMap.single a (y k a)) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.2
              (by simpa only [ZeroAtInftyContinuousMap.norm_single, norm_zero] using
                (hcoord a).norm)
          simpa using ha0.add ih
      exact hsum_tend (Finset.range N)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htend δ hδ)
    refine ⟨max K₁ (K₀ + 1), by omega, ?_⟩
    simpa [dist_zero_right] using hK₁ _ (le_max_left _ _)
  let step : ℕ → ℕ × ℕ × ℕ :=
    Nat.rec
      (0, 0, Classical.choose (htail_ex (y 0) 0 ((1 / 2 : ℝ) ^ (0 : ℕ)) (by positivity)))
      fun j prev ↦
        let δ : ℝ := (1 / 2 : ℝ) ^ (j + 1)
        let k_next := Classical.choose (hhead_ex prev.2.2 prev.1 δ (by positivity))
        let b_next := Classical.choose (htail_ex (y k_next) prev.2.2 δ (by positivity))
        (k_next, prev.2.2, b_next)
  let ψ : ℕ → ℕ := fun j ↦ (step j).1
  let a_seq : ℕ → ℕ := fun j ↦ (step j).2.1
  let b_seq : ℕ → ℕ := fun j ↦ (step j).2.2
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hhead_ex (b_seq j) (ψ j) ((1 / 2 : ℝ) ^ (j + 1)) (by positivity))).1
  have hab_lt (j : ℕ) : a_seq j < b_seq j := by
    cases j with
    | zero =>
      exact (Classical.choose_spec (htail_ex (y 0) 0 ((1 / 2 : ℝ) ^ (0 : ℕ)) (by positivity))).1
    | succ i =>
      exact (Classical.choose_spec
        (htail_ex (y (ψ (i + 1))) (b_seq i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity))).1
  have ha_succ (j : ℕ) : a_seq (j + 1) = b_seq j := rfl
  have hb_mono : StrictMono b_seq := strictMono_nat_of_lt_succ fun j ↦ ha_succ j ▸ hab_lt (j + 1)
  let blk : ℕ → C₀(ℕ, 𝕜) := fun j ↦ blockProj (a_seq j) (b_seq j) (y (ψ j))
  let rem : ℕ → C₀(ℕ, 𝕜) := fun j ↦ y (ψ j) - blk j
  have hrem_norm (j : ℕ) : ‖rem j‖ ≤ 2 * (1 / 2 : ℝ) ^ j := by
    cases j with
    | zero =>
      have hlt : ‖y 0 - ∑ i ∈ Finset.range (b_seq 0),
          ZeroAtInftyContinuousMap.single i (y 0 i)‖ < (1 / 2 : ℝ) ^ (0 : ℕ) :=
        (Classical.choose_spec (htail_ex (y 0) 0 ((1 / 2 : ℝ) ^ (0 : ℕ)) (by positivity))).2
      change ‖y 0 - ∑ i ∈ Finset.Ico 0 (b_seq 0),
        ZeroAtInftyContinuousMap.single i (y 0 i)‖ ≤ 2 * (1 / 2 : ℝ) ^ (0 : ℕ)
      rw [Nat.Ico_zero_eq_range (b_seq 0)]
      linarith [pow_zero (1 / 2 : ℝ)]
    | succ i =>
      have hsplit : Finset.range (b_seq (i + 1)) =
          Finset.range (b_seq i) ∪ Finset.Ico (b_seq i) (b_seq (i + 1)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have h1 := hab_lt (i + 1); have h2 := ha_succ i; omega
      have hdisj : Disjoint (Finset.range (b_seq i)) (Finset.Ico (b_seq i) (b_seq (i + 1))) := by
        rw [Finset.disjoint_left]; intro m hm₁ hm₂
        have := Finset.mem_range.1 hm₁; have := Finset.mem_Ico.1 hm₂; omega
      have hsum_split : ∑ m ∈ Finset.range (b_seq (i + 1)),
            ZeroAtInftyContinuousMap.single m (y (ψ (i + 1)) m) =
          (∑ m ∈ Finset.range (b_seq i),
            ZeroAtInftyContinuousMap.single m (y (ψ (i + 1)) m)) + blk (i + 1) := by
        rw [hsplit, Finset.sum_union hdisj]
      have heq_rem : rem (i + 1) =
          (y (ψ (i + 1)) - ∑ m ∈ Finset.range (b_seq (i + 1)),
            ZeroAtInftyContinuousMap.single m (y (ψ (i + 1)) m)) +
          ∑ m ∈ Finset.range (b_seq i), ZeroAtInftyContinuousMap.single m (y (ψ (i + 1)) m) := by
        dsimp only [rem]; rw [hsum_split]; abel
      have h1 : ‖y (ψ (i + 1)) - ∑ m ∈ Finset.range (b_seq (i + 1)),
            ZeroAtInftyContinuousMap.single m (y (ψ (i + 1)) m)‖ < (1 / 2 : ℝ) ^ (i + 1) :=
        (Classical.choose_spec
          (htail_ex (y (ψ (i + 1))) (b_seq i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity))).2
      have h2 : ‖∑ m ∈ Finset.range (b_seq i),
            ZeroAtInftyContinuousMap.single m (y (ψ (i + 1)) m)‖ < (1 / 2 : ℝ) ^ (i + 1) :=
        (Classical.choose_spec
          (hhead_ex (b_seq i) (ψ i) ((1 / 2 : ℝ) ^ (i + 1)) (by positivity))).2
      rw [heq_rem]
      exact (norm_add_le _ _).trans ((add_le_add h1.le h2.le).trans_eq (by ring))
  have hrem_weak : WeakSpace.IsWeaklyPSummable 𝕜 1 rem := by
    have hrem_1 : IsStronglyPSummable 𝕜 1 rem := by
      rw [isStronglyPSummable_iff_norm]
      refine lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_gen ?_)
      simp_rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _)]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hrem_norm
        ((summable_geometric_two).mul_left 2)
    exact hrem_1.isWeaklyPSummable
  have hblk_weak : WeakSpace.IsWeaklyPSummable 𝕜 1 blk := fun Λ ↦ by
    refine lp.IsSeqInLpOrC0.of_ne_top ENNReal.one_ne_top (memℓp_gen ?_)
    simp_rw [ENNReal.toReal_one, Real.rpow_one]
    let I : ℕ → Finset ℕ := fun j ↦ Finset.Ico (a_seq j) (b_seq j)
    have hI_disj : Pairwise (Disjoint on I) := fun j₁ j₂ hj ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro m hm₁ hm₂
      have h₁ := Finset.mem_Ico.1 hm₁; have h₂ := Finset.mem_Ico.1 hm₂
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hle : b_seq j₁ ≤ a_seq j₂ := by
          cases j₂ with
          | zero => omega
          | succ r => rw [ha_succ]; exact hb_mono.monotone (Nat.le_of_lt_succ hlt)
        omega
      · have hle : b_seq j₂ ≤ a_seq j₁ := by
          cases j₁ with
          | zero => omega
          | succ r => rw [ha_succ]; exact hb_mono.monotone (Nat.le_of_lt_succ hgt)
        omega
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := C * ‖Λ‖) fun S ↦ ?_
    have hterm (j : ℕ) :
        ‖Λ (blk j)‖ ≤ C * ∑ m ∈ I j, ‖Λ (ZeroAtInftyContinuousMap.single m 1)‖ := by
      dsimp only [blk, blockProj]
      rw [map_sum]
      calc ‖∑ m ∈ I j, Λ (ZeroAtInftyContinuousMap.single m (y (ψ j) m))‖
          ≤ ∑ m ∈ I j, ‖Λ (ZeroAtInftyContinuousMap.single m (y (ψ j) m))‖ := norm_sum_le _ _
        _ = ∑ m ∈ I j, ‖y (ψ j) m‖ * ‖Λ (ZeroAtInftyContinuousMap.single m 1)‖ :=
            Finset.sum_congr rfl fun m _ ↦ by
              rw [← ZeroAtInftyContinuousMap.smul_single_one, map_smul, norm_smul]
        _ ≤ ∑ m ∈ I j, C * ‖Λ (ZeroAtInftyContinuousMap.single m 1)‖ :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
              ((ZeroAtInftyContinuousMap.norm_coe_le_norm (y (ψ j)) m).trans
                (hC _ (mem_range_self _))) (norm_nonneg _)
        _ = C * ∑ m ∈ I j, ‖Λ (ZeroAtInftyContinuousMap.single m 1)‖ :=
            (Finset.mul_sum _ _ _).symm
    calc ∑ j ∈ S, ‖Λ (blk j)‖
        ≤ ∑ j ∈ S, C * ∑ m ∈ I j, ‖Λ (ZeroAtInftyContinuousMap.single m 1)‖ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = C * ∑ m ∈ S.biUnion I, ‖Λ (ZeroAtInftyContinuousMap.single m 1)‖ := by
          rw [← Finset.mul_sum, Finset.sum_biUnion fun i _ j _ hij ↦ hI_disj hij]
      _ ≤ C * ‖Λ‖ := mul_le_mul_of_nonneg_left
          (ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le Λ _) hC_pos.le
  refine ⟨ψ, hψ_mono, ?_⟩
  have heq : y ∘ ψ = blk + rem := funext fun j ↦ by simp [rem]
  rw [heq]; exact hblk_weak.add hrem_weak

private lemma cauchySeq_of_forall_strictMono_sub_tendsto {G : Type*} [AddCommGroup G]
    [UniformSpace G] [IsUniformAddGroup G] {u : ℕ → G}
    (h : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
      Tendsto (fun n ↦ u (a n) - u (b n)) atTop (𝓝 0)) : CauchySeq u := by
  by_contra hnot
  change ¬ Cauchy (map u atTop) at hnot
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto] at hnot
  have hnot_t : ¬ Tendsto (fun p : ℕ × ℕ ↦ u p.1 - u p.2) (atTop ×ˢ atTop) (𝓝 0) :=
    fun ht ↦ hnot ⟨inferInstance, ht⟩
  obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot_t
  have hex (N : ℕ) : ∃ p : ℕ × ℕ, N ≤ p.1 ∧ N ≤ p.2 ∧ u p.1 - u p.2 ∉ V := by
    by_contra! hall
    exact hfreq (Filter.mem_prod_iff.2
      ⟨Set.Ici N, Ici_mem_atTop N, Set.Ici N, Ici_mem_atTop N,
        fun ⟨i, j⟩ ⟨hi, hj⟩ hnotV ↦ hnotV (hall (i, j) hi hj)⟩)
  let step : ℕ → ℕ × ℕ :=
    Nat.rec (Classical.choose (hex 0)) fun _ prev ↦
      Classical.choose (hex (max prev.1 prev.2 + 1))
  have ha_mono : StrictMono (fun n ↦ (step n).1) := strictMono_nat_of_lt_succ fun n ↦ by
    have h1 := (Classical.choose_spec (hex (max (step n).1 (step n).2 + 1))).1
    change (step n).1 < (Classical.choose (hex (max (step n).1 (step n).2 + 1))).1
    omega
  have hb_mono : StrictMono (fun n ↦ (step n).2) := strictMono_nat_of_lt_succ fun n ↦ by
    have h1 := (Classical.choose_spec (hex (max (step n).1 (step n).2 + 1))).2.1
    change (step n).2 < (Classical.choose (hex (max (step n).1 (step n).2 + 1))).2
    omega
  have hbad (n : ℕ) : u (step n).1 - u (step n).2 ∉ V := by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0)).2.2
    | succ k => exact (Classical.choose_spec (hex (max (step k).1 (step k).2 + 1))).2.2
  obtain ⟨n₀, hn₀⟩ := ((h _ _ ha_mono hb_mono).eventually hV).exists
  exact hbad n₀ hn₀

end Helpers

/-! ### 2. Theorem 5.5(iii)–(v), Remark 5.6, and Corollaries 5.7–5.8 -/

section MainTheorems

/-- **Theorem 5.5 (`1 < p < ∞`)**: for Hölder conjugate exponents $1 < p, p^\ast < \infty$, if
$L'_{w^\ast}$ is sequentially complete and $T^\ast : L'_{w^\ast} \to (E'_\beta)_w$ is sequentially
continuous, then `(i)`, `(ii)`, `(iii)`, and `(iv)` are equivalent. -/
theorem tfae_isPQLimited_image_of_holderConjugate {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L] {p pStar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    [p.HolderConjugate pStar] (hp1 : 1 < p) (hp_top : p ≠ ∞) (T : E →L[𝕜] L)
    (hL_seq : @IsSeqComplete (WeakDual 𝕜 L)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)))
    (hT_seq : SeqContinuous
      (fun φ : WeakDual 𝕜 L ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T φ))) :
    List.TFAE
      [ ∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p ∞ (T '' B),
        (weakDualAdjoint T).IsQPConvergent ∞ p,
        ∀ S : lp (fun _ : ℕ ↦ 𝕜) pStar →L[𝕜] WeakDual 𝕜 L,
          IsSeqPrecompactOp (weakDualAdjointCompCLM T hT_seq S),
        ∀ S : lp (fun _ : ℕ ↦ 𝕜) pStar →L[𝕜] WeakDual 𝕜 L,
          IsSeqCompactOp (weakDualAdjointCompCLM T hT_seq S) ] := by
  have hpStar_top : pStar ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt pStar p).2 hp1).ne
  have hpStar1 : 1 < pStar :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p pStar).1 hp_top.lt_top
  tfae_have 1 ↔ 2 := forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent p T
  tfae_have 2 → 4 := fun hconv S ↦ by
    let M := weakDualAdjointCompCLM T hT_seq S
    rw [isSeqCompactOp_iff]
    refine ⟨Metric.closedBall (0 : lp (fun _ : ℕ ↦ 𝕜) pStar) 1,
      Metric.closedBall_mem_nhds 0 one_pos, fun u hu ↦ ?_⟩
    choose x hx_ball hxu using hu
    have hrefl := lp.surjective_inclusionInDoubleDual (𝕜 := 𝕜) (ι := ℕ) hpStar1 hpStar_top
    have hcpt_w : IsCompact (closure (toWeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) pStar) ''
        Metric.closedBall 0 1)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl isBounded_closedBall
    obtain ⟨x₀, φ, hφ, hx_weak⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt_w hx_ball
    let y : ℕ → lp (fun _ : ℕ ↦ 𝕜) pStar := fun k ↦ x (φ k) - x₀
    have hy_bdd : IsBounded (Set.range y) := by
      have hx_bdd : IsBounded (Set.range (x ∘ φ)) :=
        isBounded_closedBall.subset (by rintro _ ⟨k, rfl⟩; exact hx_ball (φ k))
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hx_bdd
      exact isBounded_iff_forall_norm_le.2 ⟨R + ‖x₀‖, by
        rintro _ ⟨k, rfl⟩
        exact (norm_sub_le _ _).trans (add_le_add (hR _ ⟨k, rfl⟩) le_rfl)⟩
    have hy_coord : ∀ i : ℕ, Tendsto (fun k ↦ y k i) atTop (𝓝 0) := fun i ↦ by
      have hev := WeakBilin.eval_continuous
        (topDualPairing 𝕜 (lp (fun _ : ℕ ↦ 𝕜) pStar)).flip
        (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) pStar i)
      have hlim : Tendsto (fun k ↦ x (φ k) i) atTop (𝓝 (x₀ i)) := (hev.tendsto _).comp hx_weak
      exact tendsto_sub_nhds_zero_iff.2 hlim
    obtain ⟨ψ, hψ, hy_sum⟩ := exists_subseq_isWeaklyPSummable_lp hp1 hp_top hy_bdd hy_coord
    have hMy_tend : Tendsto (fun j ↦ M (y (ψ j))) atTop (𝓝 0) := by
      have h := isStronglyPSummable_top_iff.1 (hconv (S ∘ (y ∘ ψ)) (hy_sum.comp_clm S))
      exact h.congr fun j ↦ by simp [M]
    refine ⟨M x₀, φ ∘ ψ, hφ.comp hψ, ?_⟩
    have heq : u ∘ (φ ∘ ψ) = fun j ↦ M (y (ψ j)) + M x₀ := funext fun j ↦ by
      dsimp only [Function.comp_apply, y]
      rw [← hxu (φ (ψ j)), map_sub, sub_add_cancel]
    rw [heq]; simpa using hMy_tend.add_const (M x₀)
  tfae_have 4 → 3 := fun h S ↦ by
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have _ : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    obtain ⟨U, hU, hrel⟩ := isSeqCompactOp_iff.1 (h S)
    refine isSeqPrecompactOp_iff_of_uniformSpace.2 ⟨U, hU, fun u hu ↦ ?_⟩
    obtain ⟨_, φ, hφ, hlim⟩ := hrel u hu
    exact ⟨φ, hφ, hlim.cauchySeq⟩
  tfae_have 3 → 2 := fun hpre χ hχ ↦ by
    rw [isStronglyPSummable_top_iff]
    obtain ⟨S, hS⟩ := exists_weakDualSeqCLM_lp (pStar := pStar) hL_seq hp1 hp_top χ hχ
    let M := weakDualAdjointCompCLM T hT_seq S
    let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) pStar := fun n ↦ lp.single pStar n 1
    have hMe (n : ℕ) : M (e n) = weakDualAdjoint T (χ n) := by simp [M, e, hS]
    have hχ_null : Tendsto χ atTop (𝓝 0) := by
      have hw := WeakSpace.isWeaklyPSummable_top_iff.1 (hχ.mono le_top)
      refine tendsto_iff_forall_eval_tendsto_topDualPairing.2 fun y ↦ ?_
      let evy : StrongDual 𝕜 (WeakDual 𝕜 L) :=
        { toLinearMap := { toFun := fun φ ↦ φ y, map_add' := fun _ _ ↦ rfl,
                           map_smul' := fun _ _ ↦ rfl }
          cont := WeakDual.eval_continuous y }
      have hcont_ev : Continuous fun w : WeakSpace 𝕜 (WeakDual 𝕜 L) ↦
          (topDualPairing 𝕜 (WeakDual 𝕜 L)).flip w evy :=
        WeakBilin.eval_continuous (topDualPairing 𝕜 (WeakDual 𝕜 L)).flip evy
      exact (hcont_ev.tendsto 0).comp hw
    have hMe_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (M (e n))) atTop (𝓝 0) := by
      have h0_eq : toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T 0) = 0 := by simp
      have ht := hT_seq hχ_null
      dsimp only at ht
      rw [h0_eq] at ht
      exact ht.congr fun n ↦ (congrArg (toWeakSpace 𝕜 (StrongDual 𝕜 E)) (hMe n)).symm
    by_contra hnot
    have _ : ContinuousSMul ℝ (StrongDual 𝕜 E) := IsScalarTower.continuousSMul 𝕜
    have _ : LocallyConvexSpace 𝕜 (StrongDual 𝕜 E) := LocallyConvexSpace.of_real
    rw [(nhds_hasBasis_absConvex_closed 𝕜 (StrongDual 𝕜 E)).tendsto_right_iff] at hnot
    push Not at hnot
    obtain ⟨V, ⟨hV_nhds, _, _⟩, hfreq⟩ := hnot
    obtain ⟨σ, hσ, hnotV⟩ := Filter.extraction_of_frequently_atTop hfreq
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have _ : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    obtain ⟨U, hU, hU_pre⟩ := isSeqPrecompactOp_iff_of_uniformSpace.1 (hpre S)
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.1 hU
    let c : 𝕜 := ((r / 2 : ℝ) : 𝕜)
    have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.2 (half_pos hr_pos).ne'
    have hc_mem (k : ℕ) : c • e (σ k) ∈ U := hrU (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (half_pos hr_pos), lp.norm_single (zero_lt_one.trans hpStar1), norm_one, mul_one]
      exact half_lt_self hr_pos)
    obtain ⟨τ, hτ, hcau_c⟩ := hU_pre (fun k ↦ M (c • e (σ k)))
      fun k ↦ mem_image_of_mem M (hc_mem k)
    have hcau : CauchySeq (fun j ↦ M (e (σ (τ j)))) := by
      let smulHom : StrongDual 𝕜 E →+ StrongDual 𝕜 E :=
        { toFun := fun ψ ↦ c⁻¹ • ψ, map_zero' := smul_zero _, map_add' := smul_add _ }
      have hsmul_uc : UniformContinuous smulHom :=
        uniformContinuous_of_continuousAt_zero smulHom (continuous_const_smul c⁻¹).continuousAt
      have heq : (fun j ↦ smulHom (M (c • e (σ (τ j))))) = fun j ↦ M (e (σ (τ j))) :=
        funext fun j ↦ by
          change c⁻¹ • M (c • e (σ (τ j))) = M (e (σ (τ j)))
          rw [map_smul, inv_smul_smul₀ hc_ne]
      exact heq ▸ hsmul_uc.comp_cauchySeq hcau_c
    have hlim0 : Tendsto (fun j ↦ M (e (σ (τ j)))) atTop (𝓝 0) :=
      tendsto_of_cauchySeq_of_tendsto_toWeakSpace (𝕜 := 𝕜) hcau
        (by
          rw [map_zero]
          exact (hMe_weak.comp (hσ.comp hτ).tendsto_atTop).congr fun _ ↦ rfl)
    have hnotV' (k : ℕ) : M (e (σ k)) ∉ V := fun hmem ↦ hnotV k (by simpa [hMe] using hmem)
    obtain ⟨J, hJ⟩ := (hlim0.eventually hV_nhds).exists
    exact hnotV' (τ J) hJ
  tfae_finish

/-- **Theorem 5.5(i)–(iii) at $p = 1$**: if $L'_{w^\ast}$ is sequentially complete and
$T^\ast : L'_{w^\ast} \to (E'_\beta)_w$ is sequentially continuous, then `(i)`, `(ii)`, and `(iii)`
(for operators $S : C_0(\mathbb{N}, \mathbb{K}) \to L'_{w^\ast}$) are equivalent. -/
theorem tfae_isPQLimited_image_one {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (T : E →L[𝕜] L)
    (hL_seq : @IsSeqComplete (WeakDual 𝕜 L)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)))
    (hT_seq : SeqContinuous
      (fun φ : WeakDual 𝕜 L ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T φ))) :
    List.TFAE
      [ ∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 1 ∞ (T '' B),
        (weakDualAdjoint T).IsQPConvergent ∞ 1,
        ∀ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 L,
          IsSeqPrecompactOp (weakDualAdjointCompCLM T hT_seq S) ] := by
  tfae_have 1 ↔ 2 := forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent 1 T
  tfae_have 2 → 3 := fun hconv S ↦ by
    let M := weakDualAdjointCompCLM T hT_seq S
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have _ : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    refine isSeqPrecompactOp_iff_of_uniformSpace.2
      ⟨Metric.closedBall (0 : C₀(ℕ, 𝕜)) 1, Metric.closedBall_mem_nhds 0 one_pos, fun u hu ↦ ?_⟩
    choose x hx_ball hxu using hu
    let K_pi : Set (ℕ → 𝕜) := Set.pi Set.univ (fun _ ↦ Metric.closedBall (0 : 𝕜) 1)
    have hK_cpt : IsCompact K_pi := isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall 0 1
    have hx_K (n : ℕ) : (fun i ↦ x n i) ∈ K_pi := fun i _ ↦ mem_closedBall_zero_iff.2
      ((ZeroAtInftyContinuousMap.norm_coe_le_norm (x n) i).trans
        (mem_closedBall_zero_iff.1 (hx_ball n)))
    obtain ⟨w₀, _, φ, hφ, hw₀_lim⟩ := hK_cpt.isSeqCompact hx_K
    have hxφ_coord (i : ℕ) : Tendsto (fun k ↦ x (φ k) i) atTop (𝓝 (w₀ i)) :=
      (tendsto_pi_nhds.1 hw₀_lim) i
    refine ⟨φ, hφ, ?_⟩
    have hcau_M : CauchySeq (fun k ↦ M (x (φ k))) :=
      cauchySeq_of_forall_strictMono_sub_tendsto fun a b ha hb ↦ by
        let y : ℕ → C₀(ℕ, 𝕜) := fun n ↦ x (φ (a n)) - x (φ (b n))
        have hy_bdd : IsBounded (Set.range y) := isBounded_iff_forall_norm_le.2 ⟨2, by
          rintro _ ⟨n, rfl⟩
          calc ‖x (φ (a n)) - x (φ (b n))‖ ≤ ‖x (φ (a n))‖ + ‖x (φ (b n))‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.1 (hx_ball _))
                (mem_closedBall_zero_iff.1 (hx_ball _))
            _ = 2 := by norm_num⟩
        have hy_coord : ∀ i : ℕ, Tendsto (fun n ↦ y n i) atTop (𝓝 0) := fun i ↦ by
          simpa [y, sub_self] using ((hxφ_coord i).comp ha.tendsto_atTop).sub
            ((hxφ_coord i).comp hb.tendsto_atTop)
        by_contra hnot
        obtain ⟨W, hW, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
        obtain ⟨σ, hσ, hnotW⟩ := Filter.extraction_of_frequently_atTop hfreq
        have hyσ_bdd : IsBounded (Set.range (y ∘ σ)) :=
          hy_bdd.subset (by rintro _ ⟨n, rfl⟩; exact ⟨σ n, rfl⟩)
        obtain ⟨ψ, hψ, hy_sum⟩ := exists_subseq_isWeaklyPSummable_c0 hyσ_bdd
          fun i ↦ (hy_coord i).comp hσ.tendsto_atTop
        have hlim0 : Tendsto (fun j ↦ M (y (σ (ψ j)))) atTop (𝓝 0) := by
          have h := isStronglyPSummable_top_iff.1
            (hconv (S ∘ ((y ∘ σ) ∘ ψ)) (hy_sum.comp_clm S))
          exact h.congr fun j ↦ by simp [M]
        obtain ⟨j₀, hj₀⟩ := (hlim0.eventually hW).exists
        exact hnotW (ψ j₀) (by simpa [y, map_sub] using hj₀)
    have hfun : (fun k ↦ M (x (φ k))) = u ∘ φ := funext fun k ↦ hxu (φ k)
    exact hfun ▸ hcau_M
  tfae_have 3 → 2 := fun hpre χ hχ ↦ by
    rw [isStronglyPSummable_top_iff]
    obtain ⟨S, hS⟩ := exists_weakDualSeqCLM_c0 hL_seq χ hχ
    let M := weakDualAdjointCompCLM T hT_seq S
    let e : ℕ → C₀(ℕ, 𝕜) := fun n ↦ ZeroAtInftyContinuousMap.single n 1
    have hMe (n : ℕ) : M (e n) = weakDualAdjoint T (χ n) := by simp [M, e, hS]
    have hχ_null : Tendsto χ atTop (𝓝 0) := by
      have hw := WeakSpace.isWeaklyPSummable_top_iff.1 (hχ.mono le_top)
      refine tendsto_iff_forall_eval_tendsto_topDualPairing.2 fun y ↦ ?_
      let evy : StrongDual 𝕜 (WeakDual 𝕜 L) :=
        { toLinearMap := { toFun := fun φ ↦ φ y, map_add' := fun _ _ ↦ rfl,
                           map_smul' := fun _ _ ↦ rfl }
          cont := WeakDual.eval_continuous y }
      have hcont_ev : Continuous fun w : WeakSpace 𝕜 (WeakDual 𝕜 L) ↦
          (topDualPairing 𝕜 (WeakDual 𝕜 L)).flip w evy :=
        WeakBilin.eval_continuous (topDualPairing 𝕜 (WeakDual 𝕜 L)).flip evy
      exact (hcont_ev.tendsto 0).comp hw
    have hMe_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (M (e n))) atTop (𝓝 0) := by
      have h0_eq : toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T 0) = 0 := by simp
      have ht := hT_seq hχ_null
      dsimp only at ht
      rw [h0_eq] at ht
      exact ht.congr fun n ↦ (congrArg (toWeakSpace 𝕜 (StrongDual 𝕜 E)) (hMe n)).symm
    by_contra hnot
    have _ : ContinuousSMul ℝ (StrongDual 𝕜 E) := IsScalarTower.continuousSMul 𝕜
    have _ : LocallyConvexSpace 𝕜 (StrongDual 𝕜 E) := LocallyConvexSpace.of_real
    rw [(nhds_hasBasis_absConvex_closed 𝕜 (StrongDual 𝕜 E)).tendsto_right_iff] at hnot
    push Not at hnot
    obtain ⟨V, ⟨hV_nhds, _, _⟩, hfreq⟩ := hnot
    obtain ⟨σ, hσ, hnotV⟩ := Filter.extraction_of_frequently_atTop hfreq
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have _ : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    obtain ⟨U, hU, hU_pre⟩ := isSeqPrecompactOp_iff_of_uniformSpace.1 (hpre S)
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.1 hU
    let c : 𝕜 := ((r / 2 : ℝ) : 𝕜)
    have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.2 (half_pos hr_pos).ne'
    have hc_mem (k : ℕ) : c • e (σ k) ∈ U := hrU (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (half_pos hr_pos), ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one]
      exact half_lt_self hr_pos)
    obtain ⟨τ, hτ, hcau_c⟩ := hU_pre (fun k ↦ M (c • e (σ k)))
      fun k ↦ mem_image_of_mem M (hc_mem k)
    have hcau : CauchySeq (fun j ↦ M (e (σ (τ j)))) := by
      let smulHom : StrongDual 𝕜 E →+ StrongDual 𝕜 E :=
        { toFun := fun ψ ↦ c⁻¹ • ψ, map_zero' := smul_zero _, map_add' := smul_add _ }
      have hsmul_uc : UniformContinuous smulHom :=
        uniformContinuous_of_continuousAt_zero smulHom (continuous_const_smul c⁻¹).continuousAt
      have heq : (fun j ↦ smulHom (M (c • e (σ (τ j))))) = fun j ↦ M (e (σ (τ j))) :=
        funext fun j ↦ by
          change c⁻¹ • M (c • e (σ (τ j))) = M (e (σ (τ j)))
          rw [map_smul, inv_smul_smul₀ hc_ne]
      exact heq ▸ hsmul_uc.comp_cauchySeq hcau_c
    have hlim0 : Tendsto (fun j ↦ M (e (σ (τ j)))) atTop (𝓝 0) :=
      tendsto_of_cauchySeq_of_tendsto_toWeakSpace (𝕜 := 𝕜) hcau
        (by
          rw [map_zero]
          exact (hMe_weak.comp (hσ.comp hτ).tendsto_atTop).congr fun _ ↦ rfl)
    have hnotV' (k : ℕ) : M (e (σ k)) ∉ V := fun hmem ↦ hnotV k (by simpa [hMe] using hmem)
    obtain ⟨J, hJ⟩ := (hlim0.eventually hV_nhds).exists
    exact hnotV' (τ J) hJ
  tfae_finish

/-- **Theorem 5.5(v) at $p = 1$**: if in addition $E'_\beta$ is sequentially complete, then `(i)`,
`(ii)`, `(iii)`, and `(v)` (sequential compactness of $T^\ast \circ S$ for all
$S : C_0(\mathbb{N}, \mathbb{K}) \to L'_{w^\ast}$) are equivalent. -/
theorem tfae_isPQLimited_image_one_seqCompact {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L] (T : E →L[𝕜] L)
    (hE_seq : @IsSeqComplete (StrongDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)))
    (hL_seq : @IsSeqComplete (WeakDual 𝕜 L)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 L)))
    (hT_seq : SeqContinuous
      (fun φ : WeakDual 𝕜 L ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T φ))) :
    List.TFAE
      [ ∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 1 ∞ (T '' B),
        (weakDualAdjoint T).IsQPConvergent ∞ 1,
        ∀ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 L,
          IsSeqPrecompactOp (weakDualAdjointCompCLM T hT_seq S),
        ∀ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 L,
          IsSeqCompactOp (weakDualAdjointCompCLM T hT_seq S) ] := by
  have htfae := tfae_isPQLimited_image_one T hL_seq hT_seq
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 2 ↔ 3 := htfae.out 2 3
  tfae_have 3 → 4 := fun hpre S ↦ by
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have _ : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    obtain ⟨U, hU, hU_pre⟩ := isSeqPrecompactOp_iff_of_uniformSpace.1 (hpre S)
    refine isSeqCompactOp_iff.2 ⟨U, hU, fun u hu ↦ ?_⟩
    obtain ⟨φ, hφ, hcau⟩ := hU_pre u hu
    obtain ⟨a, ha⟩ := hE_seq.1 _ hcau
    exact ⟨a, φ, hφ, ha⟩
  tfae_have 4 → 3 := fun h S ↦ by
    let _ : UniformSpace (StrongDual 𝕜 E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)
    have _ : IsUniformAddGroup (StrongDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
    obtain ⟨U, hU, hrel⟩ := isSeqCompactOp_iff.1 (h S)
    refine isSeqPrecompactOp_iff_of_uniformSpace.2 ⟨U, hU, fun u hu ↦ ?_⟩
    obtain ⟨_, φ, hφ, hlim⟩ := hrel u hu
    exact ⟨φ, hφ, hlim.cauchySeq⟩
  tfae_finish

/-- **Remark 5.6**: on a Hausdorff feral locally convex space $E$, the
strong dual topology $\beta(E', E)$ and the weak-$\ast$ topology $\sigma(E', E)$ coincide. -/
theorem strongDual_topology_eq_weakDual_of_isFeralSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [IsFeralSpace 𝕜 E] :
    (ContinuousLinearMap.topologicalSpace : TopologicalSpace (StrongDual 𝕜 E)) =
      WeakBilin.instTopologicalSpace (topDualPairing 𝕜 E) := by
  refine le_antisymm ?_ ?_
  · have hc := pqLimitedPolarTopology_chain (𝕜 := 𝕜) (E := E) (p := 1) (q := 1) le_rfl le_rfl
    exact (hc.1.trans hc.2.1).trans hc.2.2
  · have : IsTopologicalAddGroup (WeakDual 𝕜 E) :=
      (LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 E)).isTopologicalAddGroup
    let g : WeakDual 𝕜 E →+ StrongDual 𝕜 E :=
      { toFun := WeakDual.toStrongDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hcont_g : Continuous g := by
      refine continuous_of_continuousAt_zero g ?_
      change Tendsto g (𝓝 0) (𝓝 (g 0))
      rw [map_zero]
      have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
        (σ := RingHom.id 𝕜) (E := E) (F := 𝕜) Metric.nhds_basis_closedBall
      refine (hbasis.tendsto_right_iff).2 ?_
      rintro ⟨B, ε⟩ ⟨hB, hε⟩
      let V : Submodule 𝕜 E := Submodule.span 𝕜 B
      have : FiniteDimensional 𝕜 V := IsFeralSpace.finiteDimensional_span_of_isVonNBounded B hB
      let b := Module.finBasis 𝕜 V
      let n := Module.finrank 𝕜 V
      have hcoord_bdd (i : Fin n) : ∃ M : ℝ, ∀ x : B,
          ‖b.repr ⟨x.1, Submodule.subset_span x.2⟩ i‖ ≤ M := by
        let ci : V →L[𝕜] 𝕜 := (b.coord i).toContinuousLinearMap
        have hB_V : IsVonNBounded 𝕜 (Subtype.val ⁻¹' B : Set V) := fun U hU ↦ by
          rw [mem_nhds_induced] at hU
          obtain ⟨W, hW, hWU⟩ := hU
          filter_upwards [hB hW, eventually_ne_cobounded (0 : 𝕜)] with c hc hc0 v hv
          rw [mem_smul_set_iff_inv_smul_mem₀ hc0]
          refine hWU ?_
          change ((c⁻¹ • v : V) : E) ∈ W
          rw [SetLike.val_smul, ← mem_smul_set_iff_inv_smul_mem₀ hc0]
          exact hc hv
        obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' 𝕜).1 (hB_V.image ci)
        exact ⟨M, fun x ↦ hM _ (mem_image_of_mem ci x.2)⟩
      choose M hM using hcoord_bdd
      let R : ℝ := ∑ i : Fin n, max (M i) 0 + 1
      have hR_pos : 0 < R := by
        have : 0 ≤ ∑ i : Fin n, max (M i) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
        linarith
      let δ : ℝ := ε / R
      have hδ_pos : 0 < δ := div_pos hε hR_pos
      have hW_nhds : (⋂ i : Fin n, {φ : WeakDual 𝕜 E | ‖φ (b i : E)‖ < δ}) ∈
          𝓝 (0 : WeakDual 𝕜 E) :=
        Filter.iInter_mem.2 fun i ↦
          (isOpen_lt (WeakDual.eval_continuous (b i : E)).norm continuous_const).mem_nhds
            (by change ‖(0 : E →L[𝕜] 𝕜) (b i : E)‖ < δ; simpa using hδ_pos)
      refine Filter.mem_of_superset hW_nhds fun φ hφ x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      let vx : V := ⟨x, Submodule.subset_span hx⟩
      have hx_sum : x = ∑ i : Fin n, b.repr vx i • (b i : E) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr vx).symm
      change ‖(WeakDual.toStrongDual φ) x‖ ≤ ε
      rw [hx_sum, map_sum]
      calc ‖∑ i : Fin n, (WeakDual.toStrongDual φ) (b.repr vx i • (b i : E))‖
          ≤ ∑ i : Fin n, ‖b.repr vx i‖ * ‖φ (b i : E)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [map_smul, norm_smul]; rfl)
        _ ≤ ∑ i : Fin n, max (M i) 0 * δ := Finset.sum_le_sum fun i _ ↦
            mul_le_mul ((hM i ⟨x, hx⟩).trans (le_max_left _ _))
              (Set.mem_iInter.1 hφ i).le (norm_nonneg _) (le_max_right _ _)
        _ = (∑ i : Fin n, max (M i) 0) * δ := (Finset.sum_mul _ _ _).symm
        _ ≤ R * δ := mul_le_mul_of_nonneg_right (by dsimp only [R]; linarith) hδ_pos.le
        _ = ε := mul_div_cancel₀ ε hR_pos.ne'
    exact (@continuous_id_iff_le (StrongDual 𝕜 E)
      (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 E))
      ContinuousLinearMap.topologicalSpace).1 hcont_g

/-- **Remark 5.6**: if $E$ is a Hausdorff feral locally convex space, then for every continuous
linear operator $T : E \to L$, the adjoint $T^\ast : L'_{w^\ast} \to E'_\beta$ is continuous. -/
theorem continuous_weakDualAdjoint_of_isFeralSpace {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] [IsFeralSpace 𝕜 E] [AddCommGroup L]
    [Module 𝕜 L] [TopologicalSpace L] (T : E →L[𝕜] L) :
    Continuous (weakDualAdjoint T) := by
  have heq := strongDual_topology_eq_weakDual_of_isFeralSpace (𝕜 := 𝕜) (E := E)
  have hcont_id : Continuous (WeakDual.toStrongDual : WeakDual 𝕜 E → StrongDual 𝕜 E) :=
    (@continuous_id_iff_le (StrongDual 𝕜 E) (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 E))
      ContinuousLinearMap.topologicalSpace).2 heq.ge
  have hcont_w : Continuous (fun φ : WeakDual 𝕜 L ↦
      StrongDual.toWeakDual (weakDualAdjoint T φ)) :=
    WeakDual.continuous_of_continuous_eval fun x ↦ by
      have h := WeakDual.eval_continuous (𝕜 := 𝕜) (E := L) (T x)
      exact h.congr fun φ ↦ by simp [weakDualAdjoint_apply]
  exact (hcont_id.comp hcont_w).congr fun φ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

/-- **Corollary 5.7 `(i) ↔ (ii)`**: for any $p \in [1, \infty]$ and locally
convex space $E$, every bounded subset of $E$ is $(p, \infty)$-limited if and only if
$\mathrm{Id}_{E'} : E'_{w^\ast} \to E'_\beta$ is $p$-convergent. -/
theorem forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (p : ℝ≥0∞) :
    (∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p ∞ B) ↔
      (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E)).IsQPConvergent ∞ p := by
  have himg (B : Set E) : (ContinuousLinearMap.id 𝕜 E) '' B = B := by ext x; simp
  have h := forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent p (ContinuousLinearMap.id 𝕜 E)
  simp_rw [himg] at h
  exact h

/-- **Case 1 Counterexample to literal Corollary 5.7(iii)–(iv) (`main.tex`, lines 1365, 1369)**: on
the reflexive Hilbert space $E = \ell_2(\mathbb{N}, \mathbb{R})$ at $p = 2$ ($p^\ast = 2$),
$E'_{w^\ast}$ and $E'_\beta$ are sequentially complete, $E$ has the Grothendieck property, and
every operator $S : \ell_2(\mathbb{N}, \mathbb{R}) \to E'_{w^\ast}$ is sequentially compact (and
sequentially precompact) **into $E'_{w^\ast}$**, yet the closed unit ball of $E$ is **not**
$(2, \infty)$-limited. -/
theorem corollary5_7_iii_iv_weakDual_counterexample :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    IsGrothendieckSpace ℝ E ∧
      @IsSeqComplete (WeakDual ℝ E)
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)) ∧
      (∀ S : E →L[ℝ] WeakDual ℝ E, IsSeqCompactOp S ∧ IsSeqPrecompactOp S) ∧
      ¬ (∀ B : Set E, IsVonNBounded ℝ B → IsPQLimited ℝ 2 ∞ B) := by
  dsimp only
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  have hrefl_surj := lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ)
    (p := 2) (by norm_num) (by norm_num)
  have _ : IsReflexiveLCS ℝ E :=
    LocallyConvex.isReflexiveLCS_iff_surjective_inclusionInDoubleDual.2 hrefl_surj
  have hgroth : IsGrothendieckSpace ℝ E :=
    isGrothendieckSpace_iff.2 fun u φ₀ hu ↦ by
      refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ (StrongDual ℝ E)).flip
        fun ψ₁ ψ₂ hψ ↦ ?_).2 fun Φ ↦ ?_
      · exact ContinuousLinearMap.ext fun x ↦ by
          have h1 := LinearMap.congr_fun hψ (NormedSpace.inclusionInDoubleDual ℝ E x)
          exact h1
      · obtain ⟨x, rfl⟩ := hrefl_surj Φ
        exact ((WeakDual.eval_continuous x).tendsto φ₀).comp hu
  have hseq_W : @IsSeqComplete (WeakDual ℝ E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)) := by
    let _ : UniformSpace (WeakDual ℝ E) :=
      IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)
    have _ : IsUniformAddGroup (WeakDual ℝ E) := isUniformAddGroup_of_addCommGroup
    refine ⟨fun u hu ↦ ?_⟩
    have hex_lim (x : E) : ∃ c : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 c) := by
      let evx : WeakDual ℝ E →+ ℝ :=
        { toFun := fun φ ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have hev_uc : UniformContinuous evx :=
        uniformContinuous_of_continuousAt_zero evx (WeakDual.eval_continuous x).continuousAt
      exact CompleteSpace.complete (hev_uc.comp_cauchySeq hu)
    choose lim_val hlim_val using hex_lim
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n ↦ WeakDual.toStrongDual (u n)) fun x ↦ by
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hlim_val x).cauchySeq.isBounded_range
      exact ⟨M, fun n ↦ hM _ ⟨n, rfl⟩⟩
    let ψ_lin : E →ₗ[ℝ] ℝ :=
      { toFun := lim_val
        map_add' := fun x y ↦ tendsto_nhds_unique (hlim_val (x + y))
          (by simpa [map_add] using (hlim_val x).add (hlim_val y))
        map_smul' := fun r x ↦ tendsto_nhds_unique (hlim_val (r • x))
          (by simpa [map_smul] using (hlim_val x).const_smul r) }
    let ψ : StrongDual ℝ E := LinearMap.mkContinuous ψ_lin (max C 0) fun x ↦
      le_of_tendsto (hlim_val x).norm (Eventually.of_forall fun n ↦
        ((WeakDual.toStrongDual (u n)).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (norm_nonneg x)))
    exact ⟨StrongDual.toWeakDual ψ,
      tendsto_iff_forall_eval_tendsto_topDualPairing.2 fun x ↦ hlim_val x⟩
  have hall_S (S : E →L[ℝ] WeakDual ℝ E) : IsSeqCompactOp S ∧ IsSeqPrecompactOp S := by
    have hsc : IsSeqCompactOp S := isSeqCompactOp_iff.2
      ⟨Metric.closedBall (0 : E) 1, Metric.closedBall_mem_nhds 0 one_pos, fun u hu ↦ by
        choose x hx_ball hxu using hu
        have hcpt_w : IsCompact (closure (toWeakSpace ℝ E '' Metric.closedBall (0 : E) 1)) :=
          TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl_surj isBounded_closedBall
        obtain ⟨x₀, φ, hφ, hx_w⟩ :=
          TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt_w hx_ball
        have hS_weak : Continuous (fun z : WeakSpace ℝ E ↦ S ((toWeakSpace ℝ E).symm z)) :=
          WeakDual.continuous_of_continuous_eval fun y ↦ by
            let fy : StrongDual ℝ E :=
              { toLinearMap := { toFun := fun z ↦ (S z) y,
                                 map_add' := fun z₁ z₂ ↦ by
                                   change (S (z₁ + z₂)) y = (S z₁) y + (S z₂) y
                                   rw [map_add]; rfl,
                                 map_smul' := fun c z ↦ by
                                   change (S (c • z)) y = c • (S z) y; rw [map_smul]; rfl }
                cont := (WeakDual.eval_continuous y).comp S.continuous }
            exact WeakBilin.eval_continuous (topDualPairing ℝ E).flip fy
        refine ⟨S x₀, φ, hφ, ?_⟩
        have h0_eq : S ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E x₀)) = S x₀ :=
          congrArg S ((toWeakSpace ℝ E).symm_apply_apply x₀)
        have hlim := (hS_weak.tendsto (toWeakSpace ℝ E x₀)).comp hx_w
        rw [h0_eq] at hlim
        exact hlim.congr fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [(toWeakSpace ℝ E).symm_apply_apply, hxu]⟩
    have hspre : IsSeqPrecompactOp S := by
      let _ : UniformSpace (WeakDual ℝ E) :=
        IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)
      have _ : IsUniformAddGroup (WeakDual ℝ E) := isUniformAddGroup_of_addCommGroup
      obtain ⟨U, hU, hrel⟩ := isSeqCompactOp_iff.1 hsc
      refine isSeqPrecompactOp_iff_of_uniformSpace.2 ⟨U, hU, fun u hu ↦ ?_⟩
      obtain ⟨_, φ, hφ, ha⟩ := hrel u hu
      exact ⟨φ, hφ, ha.cauchySeq⟩
    exact ⟨hsc, hspre⟩
  have hnot_lim : ¬ (∀ B : Set E, IsVonNBounded ℝ B → IsPQLimited ℝ 2 ∞ B) := fun hall ↦ by
    have hconv := (forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id (𝕜 := ℝ) (E := E) 2).1
      hall
    let D := lp.dualEquiv ℝ ℕ 2 2 (by norm_num)
    let χ : ℕ → WeakDual ℝ E := fun n ↦ StrongDual.toWeakDual (D (lp.single 2 n 1))
    have hχ : WeakSpace.IsWeaklyPSummable ℝ 2 χ :=
      WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.1 fun x ↦
        lp.IsSeqInLpOrC0.of_ne_top (by norm_num) (by
          have heq : (fun n ↦ D (lp.single 2 n 1) x) = fun n ↦ x n :=
            funext fun n ↦ by
              rw [lp.dualEquiv_apply, tsum_eq_single n fun i hin ↦ by simp [lp.single_apply, hin]]
              simp [lp.single_apply]
          rw [heq]; exact lp.memℓp x)
    have htend : Tendsto (fun n ↦ weakDualAdjoint (ContinuousLinearMap.id ℝ E) (χ n))
        atTop (𝓝 0) := isStronglyPSummable_top_iff.1 (hconv χ hχ)
    have hnorm1 (n : ℕ) : ‖weakDualAdjoint (ContinuousLinearMap.id ℝ E) (χ n)‖ = 1 := by
      have hid : weakDualAdjoint (ContinuousLinearMap.id ℝ E) (χ n) = D (lp.single 2 n 1) :=
        ContinuousLinearMap.ext fun x ↦ by simp [weakDualAdjoint_apply, χ]
      rw [hid, D.norm_map, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have h0 := htend.norm
    simp only [hnorm1, norm_zero] at h0
    exact one_ne_zero (tendsto_const_nhds_iff.1 h0)
  exact ⟨hgroth, hseq_W, hall_S, hnot_lim⟩

/-- Sequential continuity of $\mathrm{Id}_{E'}^\ast : E'_{w^\ast} \to (E'_\beta)_w$ on any
Grothendieck locally convex space $E$. -/
theorem seqContinuous_id_of_isGrothendieckSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsGrothendieckSpace 𝕜 E] :
    SeqContinuous (fun φ : WeakDual 𝕜 E ↦
      toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E) φ)) := by
  intro u φ₀ hu
  have h := IsGrothendieckSpace.seqContinuous_weakDual_to_weakSpace hu
  have h0_eq : toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ₀) =
      toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E) φ₀) :=
    congrArg (toWeakSpace 𝕜 (StrongDual 𝕜 E))
      (ContinuousLinearMap.ext fun x ↦ by simp [weakDualAdjoint_apply])
  dsimp only at h
  rw [h0_eq] at h
  exact h.congr fun n ↦
    congrArg (toWeakSpace 𝕜 (StrongDual 𝕜 E))
      (ContinuousLinearMap.ext fun x ↦ by simp [weakDualAdjoint_apply])

/-- **Repaired Corollary 5.7 (`1 < p < ∞`)**: on a Grothendieck locally convex space $E$ with
sequentially complete $E'_{w^\ast}$, `(i)` $\mathrm{Bo}(E) = \mathsf{L}_{(p, \infty)}(E)$, `(ii)`
$\mathrm{Id}_{E'} : E'_{w^\ast} \to E'_\beta$ is $p$-convergent, `(iii)` $\mathrm{Id}_{E'} \circ S :
\ell_{p^\ast} \to E'_\beta$ is sequentially precompact for every $S : \ell_{p^\ast} \to
E'_{w^\ast}$, and `(iv)` $\mathrm{Id}_{E'} \circ S : \ell_{p^\ast} \to E'_\beta$ is sequentially
compact for every $S : \ell_{p^\ast} \to E'_{w^\ast}$ are equivalent. -/
theorem tfae_forall_isVonNBounded_isPQLimited_of_holderConjugate {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsGrothendieckSpace 𝕜 E] {p pStar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    [p.HolderConjugate pStar] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hE_wseq : @IsSeqComplete (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E))) :
    let hId := seqContinuous_id_of_isGrothendieckSpace (𝕜 := 𝕜) (E := E)
    List.TFAE
      [ ∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p ∞ B,
        (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E)).IsQPConvergent ∞ p,
        ∀ S : lp (fun _ : ℕ ↦ 𝕜) pStar →L[𝕜] WeakDual 𝕜 E,
          IsSeqPrecompactOp (weakDualAdjointCompCLM (ContinuousLinearMap.id 𝕜 E) hId S),
        ∀ S : lp (fun _ : ℕ ↦ 𝕜) pStar →L[𝕜] WeakDual 𝕜 E,
          IsSeqCompactOp (weakDualAdjointCompCLM (ContinuousLinearMap.id 𝕜 E) hId S) ] := by
  intro hId
  have himg (B : Set E) : (ContinuousLinearMap.id 𝕜 E) '' B = B := by ext x; simp
  have ht := tfae_isPQLimited_image_of_holderConjugate (p := p) (pStar := pStar) hp1 hp_top
    (ContinuousLinearMap.id 𝕜 E) hE_wseq hId
  simp_rw [himg] at ht
  exact ht

/-- **Repaired Corollary 5.7(i)–(iii) at $p = 1$**: on a Grothendieck locally convex space $E$ with
sequentially complete $E'_{w^\ast}$, `(i)`, `(ii)`, and `(iii)` (sequential precompactness of
$\mathrm{Id}_{E'} \circ S : C_0(\mathbb{N}, \mathbb{K}) \to E'_\beta$) are equivalent. -/
theorem tfae_forall_isVonNBounded_isPQLimited_one {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsGrothendieckSpace 𝕜 E]
    (hE_wseq : @IsSeqComplete (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E))) :
    let hId := seqContinuous_id_of_isGrothendieckSpace (𝕜 := 𝕜) (E := E)
    List.TFAE
      [ ∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 1 ∞ B,
        (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E)).IsQPConvergent ∞ 1,
        ∀ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 E,
          IsSeqPrecompactOp (weakDualAdjointCompCLM (ContinuousLinearMap.id 𝕜 E) hId S) ] := by
  intro hId
  have himg (B : Set E) : (ContinuousLinearMap.id 𝕜 E) '' B = B := by ext x; simp
  have ht := tfae_isPQLimited_image_one (ContinuousLinearMap.id 𝕜 E) hE_wseq hId
  simp_rw [himg] at ht
  exact ht

/-- **Repaired Corollary 5.7(v) at $p = 1$**: if in addition $E'_\beta$ is sequentially complete,
then `(i)`, `(ii)`, `(iii)`, and `(v)` (sequential compactness of $\mathrm{Id}_{E'} \circ S :
C_0(\mathbb{N}, \mathbb{K}) \to E'_\beta$) are equivalent. -/
theorem tfae_forall_isVonNBounded_isPQLimited_one_seqCompact {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsGrothendieckSpace 𝕜 E]
    (hE_sseq : @IsSeqComplete (StrongDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (StrongDual 𝕜 E)))
    (hE_wseq : @IsSeqComplete (WeakDual 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E))) :
    let hId := seqContinuous_id_of_isGrothendieckSpace (𝕜 := 𝕜) (E := E)
    List.TFAE
      [ ∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 1 ∞ B,
        (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E)).IsQPConvergent ∞ 1,
        ∀ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 E,
          IsSeqPrecompactOp (weakDualAdjointCompCLM (ContinuousLinearMap.id 𝕜 E) hId S),
        ∀ S : C₀(ℕ, 𝕜) →L[𝕜] WeakDual 𝕜 E,
          IsSeqCompactOp (weakDualAdjointCompCLM (ContinuousLinearMap.id 𝕜 E) hId S) ] := by
  intro hId
  have himg (B : Set E) : (ContinuousLinearMap.id 𝕜 E) '' B = B := by ext x; simp
  have ht := tfae_isPQLimited_image_one_seqCompact (ContinuousLinearMap.id 𝕜 E) hE_sseq hE_wseq hId
  simp_rw [himg] at ht
  exact ht

/-- **Corollary 5.8**: every bounded subset of a locally convex space
$E$ is limited if and only if $\mathrm{Id}_{E'} : E'_{w^\ast} \to E'_\beta$ is completely continuous
(`(∞, ∞)`-convergent). -/
theorem forall_isVonNBounded_isLimited_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    (∀ B : Set E, IsVonNBounded 𝕜 B → IsLimited 𝕜 B) ↔
      (weakDualAdjoint (ContinuousLinearMap.id 𝕜 E)).IsQPConvergent ∞ ∞ := by
  simp_rw [isLimited_iff]
  exact forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id ∞

/-- **Corollary 5.8 (`in particular` clause)**: if every bounded subset of $E$ is limited, then $E$
is a Grothendieck space. -/
theorem isGrothendieckSpace_of_forall_isVonNBounded_isLimited {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (h : ∀ B : Set E, IsVonNBounded 𝕜 B → IsLimited 𝕜 B) : IsGrothendieckSpace 𝕜 E := by
  have hconv := forall_isVonNBounded_isLimited_iff.1 h
  refine isGrothendieckSpace_iff_isWeaklyPSummable.2 fun χ hχ ↦ ?_
  have hstrong := hconv (fun n ↦ StrongDual.toWeakDual (χ n))
    (WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.1 hχ)
  have hfun : χ =
      weakDualAdjoint (ContinuousLinearMap.id 𝕜 E) ∘ fun n ↦ StrongDual.toWeakDual (χ n) :=
    funext fun n ↦ ContinuousLinearMap.ext fun x ↦ by simp [weakDualAdjoint_apply]
  rw [hfun]; exact hstrong.isWeaklyPSummable

end MainTheorems

end Papers.arxiv_2403_02016
