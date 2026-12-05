module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import Papers.arxiv_2403_02016.FreeAndCpLimited
public import Papers.arxiv_2403_02016.LimitedOperators
public import Papers.arxiv_2403_02016.MackeyAndDualLimited

import PaperLib.Analysis.LocallyConvex.Bornological
import PaperLib.Analysis.LocallyConvex.MackeyTopology
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Polar Topologies and $p$-Convergent Adjoints (`arXiv:2403.02016`, Lemma 5.2 – Theorem 5.5(ii))

This module formalizes Lemma 5.2, Remark 5.3, Proposition 5.4, Theorem 5.5 `(i) ↔ (ii)`, automatic
strong continuity of $T^\ast \circ S$ on normed domains, and the Case 1 counterexample refuting
literal Theorem 5.5(iii) at $p = \infty$ (`arXiv:2403.02016v1`, Section 5):

1. **Lemma 5.2 and Remark 5.3**:
   - Comparison chain $\sigma(E', E) \subseteq L_{(p,q)}(E', E) \subseteq V^\ast_{(p,q)}(E', E)
     \subseteq \beta(E', E)$ (`pqLimitedPolarTopology_chain`; in Mathlib's `TopologicalSpace`
     lattice, `t₁ ≤ t₂` means `t₁` is *finer* than `t₂`, i.e., `t₂ ⊆ t₁` on open sets).
   - Mackey–Arens criteria for $L_{(p,q)}(E', E) \subseteq \mu(E', E)$ and
     $L_{(p,q)}(E', E) = \mu(E', E)$ (`mackeyTopology_le_pqLimitedPolarTopology_iff`,
     `pqLimitedPolarTopology_eq_mackeyTopology_iff`).
   - Strict inequality $L_{(p,q)}(E', E) \subsetneq V^\ast_{(p,q)}(E', E)$ on $C_p(X, \mathbb{K})$
     when $X$ has an infinite functionally bounded subset
     (`pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap`,
     `pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap_real`).
2. **Proposition 5.4**:
   - Continuity of $T^\ast : (L', L_{(p,q)}(L', L)) \to (E', L_{(p,q)}(E', E))$
     (`pqLimitedDualAdjoint`) and $p$-convergence of
     $T^\ast : L'_{w^\ast} \to (E', L_{(p,q)}(E', E))$
     (`isQPConvergent_weakDualToPQLimitedDualAdjoint`).
3. **Theorem 5.5 `(i) ↔ (ii)` and $p = \infty$ counterexample**:
   - Unconditional equivalence `(i) ↔ (ii)` for all $p \in [1, \infty]$
     (`forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent`).
   - Automatic strong continuity of $T^\ast \circ S : X \to E'_\beta$ on normed domains $X$
     (`weakDualAdjointCompCLM`).
   - Case 1 counterexample refuting literal Theorem 5.5(iii) at $p = \infty$ ($p^\ast = 1$) on
     $E = L = (\ell_\infty(\mathbb{N}, \mathbb{R}), \sigma(\ell_\infty, \ell_1))$, $T = \mathrm{Id}$
     (`theorem5_5_iii_infty_counterexample`).

## Main declarations

- `Papers.arxiv_2403_02016.pqLimitedPolarTopology_chain`
- `Papers.arxiv_2403_02016.mackeyTopology_le_pqLimitedPolarTopology_iff`
- `Papers.arxiv_2403_02016.pqLimitedPolarTopology_eq_mackeyTopology_iff`
- `Papers.arxiv_2403_02016.pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap`
- `Papers.arxiv_2403_02016.pqLimitedDualAdjoint`
- `Papers.arxiv_2403_02016.isQPConvergent_weakDualToPQLimitedDualAdjoint`
- `Papers.arxiv_2403_02016.forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent`
- `Papers.arxiv_2403_02016.weakDualAdjointCompCLM`
- `Papers.arxiv_2403_02016.theorem5_5_iii_infty_counterexample`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{l:V*-topology}`: `pqLimitedPolarTopology_chain`,
  `mackeyTopology_le_pqLimitedPolarTopology_iff`, `pqLimitedPolarTopology_eq_mackeyTopology_iff`
- `\label{rem:V*-not-L-top}`:
  `pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap`,
  `pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap_real`
- `\label{p:T*-p-convergent}`: `pqLimitedDualAdjoint`,
  `isQPConvergent_weakDualToPQLimitedDualAdjoint`
- `\label{t:bounded-to-p-lim}` (parts `(i) ↔ (ii)` and $p = \infty$ analysis):
  `forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent`, `weakDualAdjointCompCLM`,
  `theorem5_5_iii_infty_counterexample`

## Formalization Notes

**Theorem 5.5(iii) (`main.tex`, lines 1313, 1320)**: claims `(i)–(ii) <=> (iii)` for all
$p \in [1, \infty]$, but at $p = \infty$ ($p^\ast = 1$) this fails on
$E = L = (\ell_\infty(\mathbb{N}, \mathbb{R}), \sigma(\ell_\infty, \ell_1))$ with
$T = \mathrm{Id}_E$ (`theorem5_5_iii_infty_counterexample`). Repaired for $1 \le p < \infty$ in
`Papers.arxiv_2403_02016.ConvergentAdjointCriteria`.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Polar Topologies $L_{(p,q)}(E', E)$ and $V^\ast_{(p,q)}(E', E)$ (Lem 5.2, Rem 5.3) -/

section PolarTopologies

private lemma hasBasis_pqLimitedDual_closedBall {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (p q : ℝ≥0∞) :
    (𝓝 (0 : PQLimitedDual 𝕜 p q E)).HasBasis
      (fun Ar : Set E × ℝ ↦ Ar.1 ∈ {A : Set E | IsPQLimited 𝕜 p q A} ∧ 0 < Ar.2)
      (fun Ar ↦ {φ : PQLimitedDual 𝕜 p q E | ∀ x ∈ Ar.1, ‖φ x‖ ≤ Ar.2}) := by
  have hb := UniformConvergenceCLM.hasBasis_nhds_zero_of_basis (RingHom.id 𝕜) 𝕜
    {A : Set E | IsPQLimited 𝕜 p q A} ⟨{(0 : E)}, isPQLimited_singleton_zero⟩
    (directedOn_of_sup_mem fun _ _ ↦ IsPQLimited.union) Metric.nhds_basis_closedBall
  convert hb using 1
  funext Ar; ext φ; simp [Metric.mem_closedBall, dist_zero_right]

/-- **Lemma 5.2(i)**: for $1 \le p \le q \le \infty$ and a locally convex space $E$,
$\sigma(E', E) \subseteq L_{(p,q)}(E', E) \subseteq V^\ast_{(p,q)}(E', E) \subseteq \beta(E', E)$.
In Mathlib's `TopologicalSpace` order (`t₁ ≤ t₂` means `t₁` is finer than `t₂`, i.e., `t₂ ⊆ t₁` on
open sets), this is `β(E', E) ≤ V*_{(p,q)}(E', E) ≤ L_{(p,q)}(E', E) ≤ σ(E', E)`. -/
theorem pqLimitedPolarTopology_chain {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    (ContinuousLinearMap.topologicalSpace : TopologicalSpace (StrongDual 𝕜 E)) ≤
        pqVStarPolarTopology 𝕜 p q E ∧
      pqVStarPolarTopology 𝕜 p q E ≤ pqLimitedPolarTopology 𝕜 p q E ∧
      pqLimitedPolarTopology 𝕜 p q E ≤ WeakBilin.instTopologicalSpace (topDualPairing 𝕜 E) := by
  refine ⟨UniformConvergenceCLM.topologicalSpace_mono (RingHom.id 𝕜) 𝕜 fun A hA ↦
      hA.isVonNBounded hp,
    UniformConvergenceCLM.topologicalSpace_mono (RingHom.id 𝕜) 𝕜 fun A hA ↦ hA.isPQVStarSet, ?_⟩
  refine (@continuous_id_iff_le (StrongDual 𝕜 E) (pqLimitedPolarTopology 𝕜 p q E)
    (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 E))).1 ?_
  have hsU : ⋃₀ {A : Set E | IsPQLimited 𝕜 p q A} = Set.univ :=
    Set.eq_univ_iff_forall.2 fun x ↦
      ⟨{x}, isPQLimited_of_finite hpq (Set.finite_singleton x), Set.mem_singleton x⟩
  have hEval := UniformConvergenceCLM.continuousEvalConst (RingHom.id 𝕜) 𝕜
    {A : Set E | IsPQLimited 𝕜 p q A} hsU
  exact WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 E)
    (g := (id : PQLimitedDual 𝕜 p q E → StrongDual 𝕜 E)) fun x ↦ hEval.continuous_eval_const x

/-- **Lemma 5.2(ii)**: $L_{(p,q)}(E', E) \subseteq \mu(E', E)$ (in Mathlib's `TopologicalSpace`
order, `(topDualPairing 𝕜 E).mackeyTopology ≤ pqLimitedPolarTopology 𝕜 p q E`) if and only if every
$(p, q)$-limited subset $A \subseteq E$ is relatively weakly compact. -/
theorem mackeyTopology_le_pqLimitedPolarTopology_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {p q : ℝ≥0∞} :
    (topDualPairing 𝕜 E).mackeyTopology ≤ pqLimitedPolarTopology 𝕜 p q E ↔
      ∀ A : Set E, IsPQLimited 𝕜 p q A → IsCompact (closure (toWeakSpace 𝕜 E '' A)) := by
  let P := topDualPairing 𝕜 E
  let toPQ : MackeySpace P →+ PQLimitedDual 𝕜 p q E :=
    { toFun := fun φ ↦
        ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜
          {B : Set E | IsPQLimited 𝕜 p q B} ((toMackeySpace P).symm φ)
      map_zero' := by ext x; rfl
      map_add' := fun _ _ ↦ by ext x; rfl }
  constructor
  · intro hle A hA
    have hcont : Continuous toPQ :=
      (@continuous_id_iff_le (StrongDual 𝕜 E) P.mackeyTopology (pqLimitedPolarTopology 𝕜 p q E)).2
        hle
    have hpol_nhds : {φ : PQLimitedDual 𝕜 p q E | ∀ a ∈ A, ‖φ a‖ ≤ 1} ∈
        𝓝 (0 : PQLimitedDual 𝕜 p q E) :=
      (hasBasis_pqLimitedDual_closedBall p q).mem_of_mem (i := (A, 1)) ⟨hA, one_pos⟩
    have h0 : toPQ 0 = 0 := map_zero toPQ
    have hM_nhds : toPQ ⁻¹' {φ : PQLimitedDual 𝕜 p q E | ∀ a ∈ A, ‖φ a‖ ≤ 1} ∈
        𝓝 (0 : MackeySpace P) :=
      (hcont.tendsto 0) (h0.symm ▸ hpol_nhds)
    obtain ⟨s, r, hr, hs_sub⟩ := (MackeySpace.withSeminorms P).mem_nhds_iff 0 _ |>.1 hM_nhds
    have hr_pos : (0 : ℝ) < r := hr
    obtain ⟨K₀, hK₀, hK₀_sup⟩ := P.exists_isMackeyDisk_superset_finset s
    let c : 𝕜 := ((2 / (r : ℝ) : ℝ) : 𝕜)
    have hc_pos : 0 < (2 / (r : ℝ)) := by positivity
    let K : Set E := c • K₀
    have hK : P.IsMackeyDisk K := hK₀.smul c
    have hpol_sub : StrongDual.polar 𝕜 K ⊆ StrongDual.polar 𝕜 A := fun φ hφ ↦ by
      rw [StrongDual.mem_polar_iff] at hφ ⊢
      have hmem_ball : toMackeySpace P φ ∈ (s.sup (MackeySpace.seminormFamily P)).ball 0 r := by
        refine (s.sup (MackeySpace.seminormFamily P)).mem_ball_zero.2
          (Seminorm.finset_sup_apply_lt hr fun J hJ ↦ ?_)
        rw [MackeySpace.seminormFamily_apply, toMackeySpace_symm_apply]
        have hle1 : P.mackeySeminorm J.1 J.2 φ ≤ P.mackeySeminorm K₀ hK₀ φ :=
          (P.mackeySeminorm_le_iff J.2).2 fun z hz ↦
            P.norm_apply_le_mackeySeminorm hK₀ φ (hK₀_sup J hJ hz)
        have hle2 : P.mackeySeminorm K₀ hK₀ φ ≤ (r : ℝ) / 2 :=
          (P.mackeySeminorm_le_iff hK₀).2 fun z hz ↦ by
            change ‖φ z‖ ≤ (r : ℝ) / 2
            have hzK : c • z ∈ K := smul_mem_smul_set hz
            have h1 : ‖φ (c • z)‖ ≤ 1 := hφ (c • z) hzK
            rw [map_smul, norm_smul, show c = ((2 / (r : ℝ) : ℝ) : 𝕜) from rfl,
              RCLike.norm_ofReal, abs_of_pos hc_pos] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 hr_pos.le
            field_simp [hr_pos.ne'] at h2; linarith
        exact hle1.trans_lt (hle2.trans_lt (half_lt_self hr_pos))
      exact hs_sub hmem_ball
    let _ : LocallyConvexSpace ℝ (WeakSpace 𝕜 E) := WeakBilin.locallyConvexSpace
    let Kw : Set (WeakSpace 𝕜 E) := toWeakSpace 𝕜 E '' K
    have hKw_abs : AbsConvex 𝕜 Kw :=
      ⟨balanced_iff_smul_mem.2 fun a ha w hw ↦ by
          rcases hw with ⟨x, hx, rfl⟩
          exact ⟨a • x, hK.balanced.smul_mem ha hx, map_smul (toWeakSpace 𝕜 E) a x⟩,
        convex_RCLike_iff_convex_real.2
          (hK.convex.linear_image ((toWeakSpace 𝕜 E).restrictScalars ℝ).toLinearMap)⟩
    have hKw_ne : Kw.Nonempty := ⟨0, 0, hK.zero_mem, map_zero _⟩
    have hsub_cl : toWeakSpace 𝕜 E '' A ⊆ closure Kw := by
      rintro _ ⟨a, ha, rfl⟩
      by_contra hnot
      obtain ⟨ψ, hψ_pol, hψ_gt⟩ := hKw_abs.exists_mem_polar_norm_apply_gt_one hKw_ne hnot
      let φ : StrongDual 𝕜 E := ψ.comp (toWeakSpaceCLM 𝕜 E)
      have hφK : φ ∈ StrongDual.polar 𝕜 K := (StrongDual.mem_polar_iff 𝕜 K).2 fun x hx ↦
        (StrongDual.mem_polar_iff 𝕜 Kw).1 hψ_pol _ (mem_image_of_mem _ hx)
      exact hψ_gt.not_ge ((StrongDual.mem_polar_iff 𝕜 A).1 (hpol_sub hφK) a ha)
    have hKw_cpt : IsCompact Kw := hK.isCompact
    exact hKw_cpt.closure.of_isClosed_subset isClosed_closure
      (closure_minimal hsub_cl isClosed_closure)
  · intro hcpt
    refine (@continuous_id_iff_le (StrongDual 𝕜 E) P.mackeyTopology
      (pqLimitedPolarTopology 𝕜 p q E)).1 ?_
    refine continuous_of_continuousAt_zero toPQ ?_
    change Tendsto toPQ (𝓝 0) (𝓝 (toPQ 0))
    rw [map_zero]
    refine ((hasBasis_pqLimitedDual_closedBall p q).tendsto_right_iff).2 ?_
    rintro ⟨A, ε⟩ ⟨hA, hε⟩
    let S₀ : Set E := {(0 : E)} ∪ A
    let K : Set E := closedAbsConvexHull 𝕜 S₀
    have hK_lim : IsPQLimited 𝕜 p q K := (isPQLimited_singleton_zero.union hA).closedAbsConvexHull
    have hK_abs : AbsConvex 𝕜 K := absConvex_convexClosedHull
    have hKw_cl : IsClosed (toWeakSpace 𝕜 E '' K) := by
      rw [← closure_subset_iff_isClosed]
      intro w hw
      let x : E := (toWeakSpace 𝕜 E).symm w
      have hxK : x ∈ K := by
        by_contra hnot
        have hnot_cl : x ∉ closure K := by rwa [isClosed_closedAbsConvexHull.closure_eq]
        obtain ⟨f, hf_pol, hf_gt⟩ := hK_abs.exists_mem_polar_norm_apply_gt_one
          ⟨0, subset_closedAbsConvexHull (Or.inl rfl)⟩ hnot_cl
        have hcl_sub : closure (toWeakSpace 𝕜 E '' K) ⊆
            {u : WeakSpace 𝕜 E | ‖f ((toWeakSpace 𝕜 E).symm u)‖ ≤ 1} :=
          closure_minimal
            (by rintro _ ⟨z, hz, rfl⟩; simpa using (StrongDual.mem_polar_iff 𝕜 K).1 hf_pol z hz)
            (isClosed_le (WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip f).norm
              continuous_const)
        exact hf_gt.not_ge (hcl_sub hw)
      exact ⟨x, hxK, LinearEquiv.apply_symm_apply _ w⟩
    have hK_disk : P.IsMackeyDisk K :=
      ⟨subset_closedAbsConvexHull (Or.inl rfl), hK_abs.1,
        convex_RCLike_iff_convex_real.1 hK_abs.2, hKw_cl.closure_eq ▸ hcpt K hK_lim⟩
    have hball : (MackeySpace.seminormFamily P ⟨K, hK_disk⟩).ball 0 ε ∈ 𝓝 (0 : MackeySpace P) :=
      Seminorm.ball_mem_nhds ((MackeySpace.withSeminorms P).continuous_seminorm ⟨K, hK_disk⟩) hε
    refine Filter.mem_of_superset hball fun φ hφ x hx ↦ ?_
    have hlt : P.mackeySeminorm K hK_disk ((toMackeySpace P).symm φ) < ε := by
      simpa only [Seminorm.mem_ball_zero, MackeySpace.seminormFamily_apply] using hφ
    exact (P.norm_apply_le_mackeySeminorm hK_disk ((toMackeySpace P).symm φ)
      (subset_closedAbsConvexHull (Or.inr hx))).trans hlt.le

/-- **Lemma 5.2(iii)**: $L_{(p,q)}(E', E) = \mu(E', E)$ if and only if every $(p, q)$-limited
subset $A \subseteq E$ is relatively weakly compact and every weakly compact absolutely convex
subset $K \subseteq E$ is $(p, q)$-limited. -/
theorem pqLimitedPolarTopology_eq_mackeyTopology_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {p q : ℝ≥0∞} :
    pqLimitedPolarTopology 𝕜 p q E = (topDualPairing 𝕜 E).mackeyTopology ↔
      (∀ A : Set E, IsPQLimited 𝕜 p q A → IsCompact (closure (toWeakSpace 𝕜 E '' A))) ∧
        ∀ K : Set E, AbsConvex 𝕜 K → IsCompact (toWeakSpace 𝕜 E '' K) → IsPQLimited 𝕜 p q K := by
  let P := topDualPairing 𝕜 E
  let fromPQ : PQLimitedDual 𝕜 p q E →ₗ[𝕜] MackeySpace P :=
    { toFun := fun φ ↦
        toMackeySpace P ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜
          {B : Set E | IsPQLimited 𝕜 p q B}).symm φ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [le_antisymm_iff, and_comm, mackeyTopology_le_pqLimitedPolarTopology_iff]
  refine and_congr_right fun _ ↦ ⟨fun hle K hK_abs hK_cpt ↦ ?_, fun hall ↦ ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact isPQLimited_empty
    have hK_disk : P.IsMackeyDisk K :=
      ⟨hK_abs.1.zero_mem hKne, hK_abs.1, hK_abs.2.lift ℝ, hK_cpt⟩
    have hcont : Continuous fromPQ :=
      (@continuous_id_iff_le (StrongDual 𝕜 E) (pqLimitedPolarTopology 𝕜 p q E)
        P.mackeyTopology).2 hle
    have hM_nhds : (MackeySpace.seminormFamily P ⟨K, hK_disk⟩).ball 0 1 ∈ 𝓝 (0 : MackeySpace P) :=
      Seminorm.ball_mem_nhds ((MackeySpace.withSeminorms P).continuous_seminorm ⟨K, hK_disk⟩)
        one_pos
    have h0 : fromPQ 0 = 0 := map_zero fromPQ
    have hL_nhds : fromPQ ⁻¹' (MackeySpace.seminormFamily P ⟨K, hK_disk⟩).ball 0 1 ∈
        𝓝 (0 : PQLimitedDual 𝕜 p q E) :=
      (hcont.tendsto 0) (h0.symm ▸ hM_nhds)
    obtain ⟨⟨A, ε⟩, ⟨hA, hε⟩, hsub⟩ := (hasBasis_pqLimitedDual_closedBall p q).mem_iff.1 hL_nhds
    let c : 𝕜 := ((2 / ε : ℝ) : 𝕜)
    have hc_pos : 0 < 2 / ε := by positivity
    let B : Set E := c • A
    have hB_lim : IsPQLimited 𝕜 p q B := hA.smul c
    have hpol_sub : StrongDual.polar 𝕜 B ⊆ StrongDual.polar 𝕜 K := fun φ hφ ↦ by
      rw [StrongDual.mem_polar_iff] at hφ ⊢
      have hA_bound : ∀ a ∈ A, ‖φ a‖ ≤ ε := fun a ha ↦ by
        have h1 : ‖φ (c • a)‖ ≤ 1 := hφ (c • a) (smul_mem_smul_set ha)
        rw [map_smul, norm_smul, show c = ((2 / ε : ℝ) : 𝕜) from rfl, RCLike.norm_ofReal,
          abs_of_pos hc_pos] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hε.le
        field_simp [hε.ne'] at h2; linarith
      have hmem_pre : fromPQ φ ∈ (MackeySpace.seminormFamily P ⟨K, hK_disk⟩).ball 0 1 :=
        hsub hA_bound
      rw [(MackeySpace.seminormFamily P ⟨K, hK_disk⟩).mem_ball_zero,
        MackeySpace.seminormFamily_apply] at hmem_pre
      have hlt : P.mackeySeminorm K hK_disk φ < 1 := hmem_pre
      exact fun x hx ↦ (P.norm_apply_le_mackeySeminorm hK_disk φ hx).trans hlt.le
    have hK_sub : K ⊆ closedAbsConvexHull 𝕜 (insert (0 : E) B) := by
      rw [← StrongDual.bipolar_eq_closedAbsConvexHull 𝕜 B]
      exact ((topDualPairing 𝕜 E).flip.subset_bipolar K).trans
        ((topDualPairing 𝕜 E).polar_antitone hpol_sub)
    have hB0 : insert (0 : E) B = {(0 : E)} ∪ B := Set.singleton_union.symm
    exact ((hB0 ▸ isPQLimited_singleton_zero.union hB_lim).closedAbsConvexHull).mono hK_sub
  · refine (@continuous_id_iff_le (StrongDual 𝕜 E) (pqLimitedPolarTopology 𝕜 p q E)
      P.mackeyTopology).1 ?_
    refine WithSeminorms.continuous_of_continuous_comp (MackeySpace.withSeminorms P)
      fromPQ fun ⟨K, hK⟩ ↦ ?_
    have hK_lim : IsPQLimited 𝕜 p q K :=
      hall K ⟨hK.balanced, convex_RCLike_iff_convex_real.2 hK.convex⟩ hK.isCompact
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset
      ((hasBasis_pqLimitedDual_closedBall p q).mem_of_mem (i := (K, 1)) ⟨hK_lim, one_pos⟩)
      fun φ hφ ↦ ?_)
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply, MackeySpace.seminormFamily_apply]
    exact (P.mackeySeminorm_le_iff hK).2 hφ

/-- **Remark 5.3**: for $1 \le p \le q \le \infty$ and any Tychonoff space $X$ containing an
infinite functionally bounded subset, $L_{(p,q)}(E', E) \subsetneq V^\ast_{(p,q)}(E', E)$ on
$E = C_p(X, \mathbb{K})$ (`pqVStarPolarTopology < pqLimitedPolarTopology` in Mathlib's order). -/
theorem pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap {𝕜 X : Type*}
    [RCLike 𝕜] [TopologicalSpace X] [T35Space X] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hs : ∃ s : Set X, s.Infinite ∧ IsFunctionallyBounded s) :
    pqVStarPolarTopology 𝕜 p q (PointwiseContinuousMap X 𝕜) <
      pqLimitedPolarTopology 𝕜 p q (PointwiseContinuousMap X 𝕜) := by
  let E := PointwiseContinuousMap X 𝕜
  have hle : pqVStarPolarTopology 𝕜 p q E ≤ pqLimitedPolarTopology 𝕜 p q E :=
    (pqLimitedPolarTopology_chain (E := E) hp hpq).2.1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨B, hBV, hB_not_lim⟩ :=
    exists_isPQVStarSet_and_not_isPQLimited_pointwiseContinuousMap (𝕜 := 𝕜) hp hpq hs
  have hV_nhds : {φ : PQVStarDual 𝕜 p q E | ∀ f ∈ B, ‖φ f‖ ≤ 1} ∈
      𝓝 (0 : PQVStarDual 𝕜 p q E) :=
    (UniformConvergenceCLM.eventually_nhds_zero_mapsTo (RingHom.id 𝕜) (F := 𝕜) hBV
      (Metric.closedBall_mem_nhds (0 : 𝕜) one_pos)).mono fun φ hφ f hf ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hφ hf
  let tr : PQLimitedDual 𝕜 p q E →+ PQVStarDual 𝕜 p q E :=
    { toFun := fun φ ↦ φ, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous tr :=
    (@continuous_id_iff_le (StrongDual 𝕜 E) (pqLimitedPolarTopology 𝕜 p q E)
      (pqVStarPolarTopology 𝕜 p q E)).2 heq.symm.le
  have h0 : tr 0 = 0 := rfl
  have hL_nhds : tr ⁻¹' {φ : PQVStarDual 𝕜 p q E | ∀ f ∈ B, ‖φ f‖ ≤ 1} ∈
      𝓝 (0 : PQLimitedDual 𝕜 p q E) :=
    (hcont.tendsto 0) (h0.symm ▸ hV_nhds)
  obtain ⟨⟨A, ε⟩, ⟨hA, hε⟩, hsub⟩ := (hasBasis_pqLimitedDual_closedBall p q).mem_iff.1 hL_nhds
  let c : 𝕜 := ((2 / ε : ℝ) : 𝕜)
  have hc_pos : 0 < 2 / ε := by positivity
  let A' : Set E := c • A
  have hA'_lim : IsPQLimited 𝕜 p q A' := hA.smul c
  have hpol_sub : StrongDual.polar 𝕜 A' ⊆ StrongDual.polar 𝕜 B := fun φ hφ ↦ by
    rw [StrongDual.mem_polar_iff] at hφ ⊢
    refine hsub fun a ha ↦ ?_
    change ‖φ a‖ ≤ ε
    have h1 : ‖φ (c • a)‖ ≤ 1 := hφ (c • a) (smul_mem_smul_set ha)
    rw [map_smul, norm_smul, show c = ((2 / ε : ℝ) : 𝕜) from rfl, RCLike.norm_ofReal,
      abs_of_pos hc_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    field_simp [hε.ne'] at h2
    linarith [norm_nonneg (φ a)]
  have hB_sub : B ⊆ closedAbsConvexHull 𝕜 (insert (0 : E) A') := by
    rw [← StrongDual.bipolar_eq_closedAbsConvexHull 𝕜 A']
    exact ((topDualPairing 𝕜 E).flip.subset_bipolar B).trans
      ((topDualPairing 𝕜 E).polar_antitone hpol_sub)
  have hA0 : insert (0 : E) A' = {(0 : E)} ∪ A' := Set.singleton_union.symm
  exact hB_not_lim (((hA0 ▸ isPQLimited_singleton_zero.union hA'_lim).closedAbsConvexHull).mono
    hB_sub)

/-- Concrete witness for Remark 5.3 on $C_p(\mathbb{R}, \mathbb{K})$ for all $1 \le p \le q \le
\infty$. -/
theorem pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap_real {𝕜 : Type*}
    [RCLike 𝕜] {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    pqVStarPolarTopology 𝕜 p q (PointwiseContinuousMap ℝ 𝕜) <
      pqLimitedPolarTopology 𝕜 p q (PointwiseContinuousMap ℝ 𝕜) :=
  pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap hp hpq
    ⟨Set.Icc (0 : ℝ) 1, Set.Icc_infinite zero_lt_one,
      fun f ↦ (isCompact_Icc.image f.continuous).isBounded⟩

end PolarTopologies

/-! ### 2. Adjoint Continuity and $p$-Convergence on $L_{(p,q)}(E', E)$ (Proposition 5.4) -/

section Prop54

/-- **Proposition 5.4(i)**: for a continuous linear operator $T : E \to L$, the adjoint
$T^\ast : (L', L_{(p,q)}(L', L)) \to (E', L_{(p,q)}(E', E))$ is a continuous linear map. -/
noncomputable def pqLimitedDualAdjoint {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] (p q : ℝ≥0∞)
    (T : E →L[𝕜] L) : PQLimitedDual 𝕜 p q L →L[𝕜] PQLimitedDual 𝕜 p q E :=
  ContinuousLinearMap.precompUniformConvergenceCLM (E := E) (F := L) 𝕜
    {A : Set E | IsPQLimited 𝕜 p q A} {B : Set L | IsPQLimited 𝕜 p q B} T fun _ hA ↦ hA.image T

theorem pqLimitedDualAdjoint_def {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] (p q : ℝ≥0∞)
    (T : E →L[𝕜] L) : pqLimitedDualAdjoint p q T =
      ContinuousLinearMap.precompUniformConvergenceCLM (E := E) (F := L) 𝕜
        {A : Set E | IsPQLimited 𝕜 p q A} {B : Set L | IsPQLimited 𝕜 p q B} T
        fun _ hA ↦ hA.image T := by rfl

@[simp, grind =] theorem pqLimitedDualAdjoint_apply {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (p q : ℝ≥0∞) (T : E →L[𝕜] L) (ψ : PQLimitedDual 𝕜 p q L) (x : E) :
    pqLimitedDualAdjoint p q T ψ x = ψ (T x) := by rfl

/-- Adjoint linear map $T^\ast : L'_{w^\ast} \to (E', L_{(p,q)}(E', E))$. -/
noncomputable def weakDualToPQLimitedDualAdjoint {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]
    (p q : ℝ≥0∞) (T : E →L[𝕜] L) : WeakDual 𝕜 L →ₗ[𝕜] PQLimitedDual 𝕜 p q E :=
  (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜
    {A : Set E | IsPQLimited 𝕜 p q A}).toLinearMap.comp (weakDualAdjoint T)

theorem weakDualToPQLimitedDualAdjoint_def {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] (p q : ℝ≥0∞)
    (T : E →L[𝕜] L) : weakDualToPQLimitedDualAdjoint p q T =
      (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id 𝕜) 𝕜
        {A : Set E | IsPQLimited 𝕜 p q A}).toLinearMap.comp (weakDualAdjoint T) := by rfl

@[simp, grind =] theorem weakDualToPQLimitedDualAdjoint_apply {𝕜 E L : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L] (p q : ℝ≥0∞) (T : E →L[𝕜] L) (φ : WeakDual 𝕜 L) (x : E) :
    weakDualToPQLimitedDualAdjoint p q T φ x = φ (T x) := by
  simp [weakDualToPQLimitedDualAdjoint, weakDualAdjoint_apply]

/-- **Proposition 5.4(ii)**: for $1 \le p \le q \le \infty$ and any operator $T : E \to L$, the
adjoint $T^\ast : L'_{w^\ast} \to (E', L_{(p,q)}(E', E))$ is $p$-convergent
(`(∞, p)`-convergent). -/
theorem isQPConvergent_weakDualToPQLimitedDualAdjoint {𝕜 E L : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [AddCommGroup L] [Module 𝕜 L]
    [TopologicalSpace L] {p q : ℝ≥0∞} (hp : 1 ≤ p) (T : E →L[𝕜] L) :
    (weakDualToPQLimitedDualAdjoint p q T).IsQPConvergent ∞ p := by
  let _ : ContinuousSMul 𝕜 (PQLimitedDual 𝕜 p q E) :=
    UniformConvergenceCLM.continuousSMul (RingHom.id 𝕜) 𝕜 {A : Set E | IsPQLimited 𝕜 p q A}
      fun _ hA ↦ hA.isVonNBounded hp
  have _ : LocallyConvexSpace ℝ (PQLimitedDual 𝕜 p q E) :=
    UniformConvergenceCLM.locallyConvexSpace ℝ {A : Set E | IsPQLimited 𝕜 p q A}
      ⟨{(0 : E)}, isPQLimited_singleton_zero⟩ (directedOn_of_sup_mem fun _ _ ↦ IsPQLimited.union)
  intro φ hφ
  rw [isStronglyPSummable_top_iff]
  refine ((hasBasis_pqLimitedDual_closedBall p q).tendsto_right_iff).2 ?_
  rintro ⟨B, ε⟩ ⟨hB, hε⟩
  have hB_top : IsPQLimited 𝕜 p ∞ (T '' B) := (hB.image T).mono_params le_rfl le_top
  have hχ : WeakDual.IsWeakStarPSummable 𝕜 p (fun n ↦ WeakDual.toStrongDual (φ n)) :=
    WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.2 hφ
  obtain ⟨hfin, hlp⟩ := isPQLimited_iff.1 hB_top _ hχ
  have htend := lp.isSeqInLpOrC0_top_iff.1 hlp
  filter_upwards [htend.eventually (Iio_mem_nhds hε)] with n hn x hx
  rw [Function.comp_apply, weakDualToPQLimitedDualAdjoint_apply]
  exact (norm_apply_le_dualSupNorm (hfin n) (mem_image_of_mem T hx)).trans hn.le

end Prop54

/-! ### 3. Theorem 5.5 `(i) ↔ (ii)`, Strong Continuity of $T^\ast \circ S$, and $p = \infty$ -/

section Theorem55Base

/-- **Theorem 5.5 `(i) ↔ (ii)`**: for any $p \in [1, \infty]$ and continuous linear operator
$T : E \to L$ between locally convex spaces, $T(B)$ is $(p, \infty)$-limited in $L$ for every
bounded subset $B \subseteq E$ if and only if $T^\ast : L'_{w^\ast} \to E'_\beta$ is
$p$-convergent. -/
theorem forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent {𝕜 E L : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L]
    [Module 𝕜 L] [TopologicalSpace L] (p : ℝ≥0∞) (T : E →L[𝕜] L) :
    (∀ B : Set E, IsVonNBounded 𝕜 B → IsPQLimited 𝕜 p ∞ (T '' B)) ↔
      (weakDualAdjoint T).IsQPConvergent ∞ p := by
  have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
    (σ := RingHom.id 𝕜) (E := E) (F := 𝕜) Metric.nhds_basis_closedBall
  constructor
  · intro hTB φ hφ
    rw [isStronglyPSummable_top_iff]
    refine (hbasis.tendsto_right_iff).2 ?_
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    have hχ : WeakDual.IsWeakStarPSummable 𝕜 p (fun n ↦ WeakDual.toStrongDual (φ n)) :=
      WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.2 hφ
    obtain ⟨hfin, hlp⟩ := isPQLimited_iff.1 (hTB B hB) _ hχ
    filter_upwards [(lp.isSeqInLpOrC0_top_iff.1 hlp).eventually (Iio_mem_nhds hε)] with n hn x hx
    rw [Metric.mem_closedBall, dist_zero_right, Function.comp_apply, weakDualAdjoint_apply]
    exact (norm_apply_le_dualSupNorm (hfin n) (mem_image_of_mem T hx)).trans hn.le
  · intro hconv B hB
    refine isPQLimited_iff.2 fun χ hχ ↦ ?_
    have hφ : WeakSpace.IsWeaklyPSummable 𝕜 p (fun n ↦ StrongDual.toWeakDual (χ n)) :=
      WeakDual.isWeakStarPSummable_iff_isWeaklyPSummable_toWeakDual.1 hχ
    have htend : Tendsto (fun n ↦ weakDualAdjoint T (StrongDual.toWeakDual (χ n))) atTop (𝓝 0) :=
      isStronglyPSummable_top_iff.1 (hconv _ hφ)
    have hfin : ∀ n, dualSupENorm (T '' B) (χ n) ≠ ⊤ :=
      fun n ↦ dualSupENorm_ne_top_of_isVonNBounded (hB.image T) (χ n)
    refine ⟨hfin, lp.isSeqInLpOrC0_top_iff.2 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)⟩
    have hev := (hbasis.tendsto_right_iff.1 htend) (B, ε / 2) ⟨hB, half_pos hε⟩
    filter_upwards [hev] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dualSupNorm_nonneg _ _)]
    refine ((dualSupNorm_le_iff (hfin n) (half_pos hε).le).2 ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨b, hb, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, weakDualAdjoint_apply] using hn b hb

/-- Automatic strong continuity of $T^\ast \circ S : X \to E'_\beta$ whenever $X$ is a normed space,
$S : X \toL[𝕜] L'_{w^\ast}$, and $T^\ast : L'_{w^\ast} \to (E'_\beta)_w$ is sequentially
continuous. -/
noncomputable def weakDualAdjointCompCLM {𝕜 X E L : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] (T : E →L[𝕜] L)
    (hT_seq : SeqContinuous
      (fun φ : WeakDual 𝕜 L ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T φ)))
    (S : X →L[𝕜] WeakDual 𝕜 L) : X →L[𝕜] StrongDual 𝕜 E where
  toLinearMap := (weakDualAdjoint T).comp S.toLinearMap
  cont := by
    have hseq_w : SeqContinuous
        (fun x : X ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T (S x))) :=
      fun u x₀ hu ↦ hT_seq (S.continuous.seqContinuous hu)
    let W : X →L[𝕜] WeakSpace 𝕜 (StrongDual 𝕜 E) :=
      { toLinearMap :=
          (toWeakSpace 𝕜 (StrongDual 𝕜 E)).toLinearMap.comp ((weakDualAdjoint T).comp S.toLinearMap)
        cont := hseq_w.continuous }
    have hball_w : IsVonNBounded 𝕜 (W '' Metric.closedBall (0 : X) 1) :=
      (NormedSpace.isVonNBounded_closedBall 𝕜 X 1).image W
    have himg_eq : W '' Metric.closedBall (0 : X) 1 =
        toWeakSpace 𝕜 (StrongDual 𝕜 E) ''
          (((weakDualAdjoint T).comp S.toLinearMap) '' Metric.closedBall (0 : X) 1) := by
      ext z; simp [W]
    have hball_strong :
        IsVonNBounded 𝕜
          (((weakDualAdjoint T).comp S.toLinearMap) '' Metric.closedBall (0 : X) 1) :=
      Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace.2 (himg_eq ▸ hball_w)
    refine continuous_of_continuousAt_zero ((weakDualAdjoint T).comp S.toLinearMap) ?_
    change Tendsto ((weakDualAdjoint T).comp S.toLinearMap) (𝓝 0)
      (𝓝 (((weakDualAdjoint T).comp S.toLinearMap) 0))
    rw [map_zero, Filter.tendsto_def]
    intro U hU
    obtain ⟨c, hc_sub, hc_ne⟩ := ((hball_strong hU).and (eventually_ne_cobounded (0 : 𝕜))).exists
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc_ne
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : X) (inv_pos.2 hc_pos)) fun x hx ↦ ?_
    have hcx : c • x ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      exact (mul_lt_mul_of_pos_left hx hc_pos).le.trans_eq (mul_inv_cancel₀ hc_pos.ne')
    have hmem : weakDualAdjoint T (S (c • x)) ∈ c • U := hc_sub (mem_image_of_mem _ hcx)
    rw [map_smul, map_smul, mem_smul_set_iff_inv_smul_mem₀ hc_ne, inv_smul_smul₀ hc_ne] at hmem
    exact hmem

@[simp, grind =] theorem weakDualAdjointCompCLM_apply {𝕜 X E L : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] (T : E →L[𝕜] L)
    (hT_seq : SeqContinuous
      (fun φ : WeakDual 𝕜 L ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (weakDualAdjoint T φ)))
    (S : X →L[𝕜] WeakDual 𝕜 L) (x : X) :
    weakDualAdjointCompCLM T hT_seq S x = weakDualAdjoint T (S x) := by rfl

section Counterexample55

private noncomputable def evalWeakDualLpOneCLM (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    StrongDual ℝ (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) where
  toFun φ := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := WeakDual.eval_continuous x

private noncomputable def weakDualLpOneStrongDualCLE :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃L[ℝ] StrongDual ℝ (WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  let F := lp (fun _ : ℕ ↦ ℝ) 1
  let P := topDualPairing ℝ F
  have hsurj : Surjective evalWeakDualLpOneCLM := fun Ψ ↦ by
    obtain ⟨s, C, hC_ne, hle⟩ := Seminorm.bound_of_continuous
      (LinearMap.weakBilin_withSeminorms P)
      ((normSeminorm ℝ ℝ).comp Ψ.toLinearMap) Ψ.continuous.norm
    have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hC_ne)
    let K₀ : Set F := closedAbsConvexHull ℝ (s : Set F)
    have hK₀_cpt : IsCompact K₀ := by
      let V : Submodule ℝ F := Submodule.span ℝ (s : Set F)
      have _ : FiniteDimensional ℝ V := Module.Finite.span_of_finite ℝ s.finite_toSet
      have _ : ProperSpace V := FiniteDimensional.proper ℝ V
      have hV_cl : IsClosed (V : Set F) := V.isClosed_of_finiteDimensional
      have hK₀_sub : K₀ ⊆ (V : Set F) :=
        closedAbsConvexHull_min Submodule.subset_span
          ⟨balanced_iff_smul_mem.2 fun c _ _ hv ↦ V.smul_mem c hv, V.convex⟩ hV_cl
      obtain ⟨R, _, hR⟩ := s.finite_toSet.isBounded.exists_pos_norm_le
      have hK₀_ball : K₀ ⊆ Metric.closedBall (0 : F) R :=
        closedAbsConvexHull_min (fun x hx ↦ mem_closedBall_zero_iff.2 (hR x hx))
          ⟨balanced_closedBall_zero, convex_closedBall 0 R⟩ isClosed_closedBall
      let preK : Set V := Subtype.val ⁻¹' K₀
      have hpre_cl : IsClosed preK := isClosed_closedAbsConvexHull.preimage continuous_subtype_val
      have hpre_bdd : IsBounded preK := isBounded_iff_forall_norm_le.2
        ⟨R, fun v hv ↦ mem_closedBall_zero_iff.1 (hK₀_ball hv)⟩
      have himg : Subtype.val '' preK = K₀ := Subset.antisymm (image_preimage_subset _ _)
        fun x hx ↦ ⟨⟨x, hK₀_sub hx⟩, hx, rfl⟩
      exact himg ▸ (Metric.isCompact_of_isClosed_isBounded hpre_cl hpre_bdd).image
        continuous_subtype_val
    by_cases hs_empty : s = ∅
    · subst hs_empty
      refine ⟨0, ContinuousLinearMap.ext fun φ ↦ ?_⟩
      have hle0 : ‖Ψ φ‖ ≤ 0 := (hle φ).trans_eq (by
        change (C • (∅ : Finset F).sup (LinearMap.toSeminormFamily P))
          (WeakDual.toStrongDual φ) = 0
        simp)
      have h0 : Ψ φ = 0 := norm_le_zero_iff.1 hle0
      simp [evalWeakDualLpOneCLM, h0]
    · have hsne : (s : Set F).Nonempty :=
        Finset.coe_nonempty.2 (Finset.nonempty_iff_ne_empty.2 hs_empty)
      have hK₀_abs : AbsConvex ℝ K₀ := absConvex_convexClosedHull
      have hK₀_disk : P.IsMackeyDisk K₀ :=
        ⟨hK₀_abs.1.zero_mem (hsne.mono subset_closedAbsConvexHull), hK₀_abs.1, hK₀_abs.2,
          hK₀_cpt.image (toWeakSpaceCLM ℝ F).continuous⟩
      let K : Set F := (C : ℝ) • K₀
      have hK : P.IsMackeyDisk K := hK₀_disk.smul (C : ℝ)
      obtain ⟨x, _, hx⟩ := hK.exists_mem_forall_apply_eq (φ := Ψ.toLinearMap) fun φ hφ ↦ by
        have h1 : (s.sup (LinearMap.toSeminormFamily P)) φ ≤ P.mackeySeminorm K₀ hK₀_disk φ :=
          (Finset.sup_le fun y hy ↦ show P.toSeminormFamily y ≤ P.mackeySeminorm K₀ hK₀_disk from
            fun ψ ↦ P.norm_apply_le_mackeySeminorm hK₀_disk ψ
              (subset_closedAbsConvexHull hy)) φ
        have h2 : P.mackeySeminorm K₀ hK₀_disk φ ≤ (C : ℝ)⁻¹ :=
          (P.mackeySeminorm_le_iff hK₀_disk).2 fun y hy ↦ by
            have hbd := (P.mackeySeminorm_le_iff hK).1 hφ _ (smul_mem_smul_set hy)
            rw [map_smul, smul_eq_mul, norm_mul, Real.norm_of_nonneg hC_pos.le] at hbd
            exact (le_inv_mul_iff₀ hC_pos).2 hbd |>.trans_eq (mul_one _)
        exact (hle φ).trans ((mul_le_mul_of_nonneg_left (h1.trans h2) hC_pos.le).trans_eq
          (mul_inv_cancel₀ hC_pos.ne'))
      exact ⟨x, ContinuousLinearMap.ext fun φ ↦ (hx (WeakDual.toStrongDual φ)).symm⟩
  let eLin : F ≃ₗ[ℝ] StrongDual ℝ (WeakDual ℝ F) := LinearEquiv.ofBijective
    { toFun := evalWeakDualLpOneCLM
      map_add' := fun x y ↦ ContinuousLinearMap.ext fun φ ↦ map_add φ x y
      map_smul' := fun c x ↦ ContinuousLinearMap.ext fun φ ↦ by
        change φ (c • x) = c • φ x; exact map_smul φ c x }
    ⟨fun x y hxy ↦ by
        have h0 : ∀ φ : StrongDual ℝ F, φ (x - y) = 0 := fun φ ↦ by
          have h1 := DFunLike.congr_fun hxy (StrongDual.toWeakDual φ)
          change φ x = φ y at h1
          rw [map_sub, sub_eq_zero]; exact h1
        exact sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero h0),
      hsurj⟩
  have hcont_to : Continuous eLin := by
    refine continuous_of_continuousAt_zero eLin.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := ℝ) (𝕜₂ := ℝ)
      (σ := RingHom.id ℝ) (E := WeakDual ℝ F) (F := ℝ) Metric.nhds_basis_closedBall
    refine (hbasis.tendsto_right_iff).2 ?_
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    have hB_norm : IsBounded (WeakDual.toStrongDual '' B) := by
      have hpt : ∀ x : F, ∃ M : ℝ, ∀ ψ ∈ WeakDual.toStrongDual '' B, ‖ψ x‖ ≤ M := fun x ↦ by
        obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' ℝ).1 (hB.image (eLin x))
        exact ⟨M, by rintro _ ⟨φ, hφ, rfl⟩; exact hM _ ⟨φ, hφ, rfl⟩⟩
      choose M hM using hpt
      obtain ⟨C, hC⟩ := banach_steinhaus (g := fun b : WeakDual.toStrongDual '' B ↦ b.1)
        fun x ↦ ⟨M x, fun b ↦ hM x b.1 b.2⟩
      exact isBounded_iff_forall_norm_le.2 ⟨C, fun ψ hψ ↦ hC ⟨ψ, hψ⟩⟩
    obtain ⟨R, hR_pos, hR⟩ := hB_norm.exists_pos_norm_le
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : F) (div_pos hε hR_pos))
      fun x hx φ hφ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hφR : ‖WeakDual.toStrongDual φ‖ ≤ R := hR _ (mem_image_of_mem _ hφ)
    calc ‖(eLin x) φ‖ = ‖(WeakDual.toStrongDual φ) x‖ := rfl
      _ ≤ ‖WeakDual.toStrongDual φ‖ * ‖x‖ := (WeakDual.toStrongDual φ).le_opNorm x
      _ ≤ R * (ε / R) := mul_le_mul hφR hx.le (norm_nonneg x) hR_pos.le
      _ = ε := mul_div_cancel₀ ε hR_pos.ne'
  have hcont_inv : Continuous eLin.symm := by
    refine continuous_of_continuousAt_zero eLin.symm.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    let B₁ : Set (WeakDual ℝ F) :=
      StrongDual.toWeakDual '' Metric.closedBall (0 : StrongDual ℝ F) 1
    have hB₁ : IsVonNBounded ℝ B₁ :=
      (NormedSpace.isVonNBounded_closedBall ℝ (StrongDual ℝ F) 1).image
        { toLinearMap := (StrongDual.toWeakDual (𝕜 := ℝ) (E := F)).toLinearMap
          cont := WeakBilin.continuous_of_continuous_eval P fun x ↦ continuous_eval_const x }
    have hbasis := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := ℝ) (𝕜₂ := ℝ)
      (σ := RingHom.id ℝ) (E := WeakDual ℝ F) (F := ℝ) Metric.nhds_basis_closedBall
    refine Filter.mem_of_superset (hbasis.mem_of_mem (i := (B₁, ε / 2)) ⟨hB₁, half_pos hε⟩)
      fun Ψ hΨ ↦ ?_
    change dist (eLin.symm Ψ) 0 < ε
    rw [dist_zero_right]
    set x : F := eLin.symm Ψ
    have hx_le : ‖x‖ ≤ ε / 2 := by
      refine NormedSpace.norm_le_dual_bound ℝ x (half_pos hε).le fun φ ↦ ?_
      rcases (norm_nonneg φ).eq_or_lt with h0 | hpos
      · have hφ0 : φ = 0 := norm_eq_zero.1 h0.symm; simp [hφ0]
      · let ψ : StrongDual ℝ F := (‖φ‖⁻¹ : ℝ) • φ
        have hψ1 : ψ ∈ Metric.closedBall (0 : StrongDual ℝ F) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
            inv_mul_cancel₀ hpos.ne']
        have hle1 : ‖Ψ (StrongDual.toWeakDual ψ)‖ ≤ ε / 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            hΨ _ (mem_image_of_mem _ hψ1)
        have heval : Ψ (StrongDual.toWeakDual ψ) = ψ x :=
          DFunLike.congr_fun (eLin.apply_symm_apply Ψ).symm (StrongDual.toWeakDual ψ)
        rw [heval] at hle1
        have hφx : ‖φ x‖ = ‖φ‖ * ‖ψ x‖ := by
          dsimp only [ψ]; rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
            ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        rw [hφx, mul_comm]
        exact mul_le_mul_of_nonneg_right hle1 hpos.le
    exact hx_le.trans_lt (half_lt_self hε)
  exact { eLin with continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

/-- **Case 1 Counterexample to literal Theorem 5.5(iii) at $p = \infty$ (`main.tex`, lines 1313,
1320)**: on $E = L = (\ell_\infty(\mathbb{N}, \mathbb{R}), \sigma(\ell_\infty, \ell_1)) =
\mathrm{WeakDual}\;\mathbb{R}\;\ell_1$, $T = \mathrm{Id}_E$, $L'_{w^\ast}$ is sequentially
complete, $T^\ast : L'_{w^\ast} \to (E'_\beta)_w$ is sequentially continuous, and conditions `(i)`
and `(ii)` of Theorem 5.5 hold at $p = \infty$, yet there exists a continuous linear operator
$S : \ell_1(\mathbb{N}, \mathbb{R}) \to L'_{w^\ast}$ ($p^\ast = 1$) such that $T^\ast \circ S$ is
**not** sequentially precompact into $E'_\beta$. -/
theorem theorem5_5_iii_infty_counterexample :
    let F := lp (fun _ : ℕ ↦ ℝ) 1
    let E := WeakDual ℝ F
    let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    @IsSeqComplete (WeakDual ℝ E)
        (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)) ∧
      (∃ hT_seq : SeqContinuous
          (fun φ : WeakDual ℝ E ↦ toWeakSpace ℝ (StrongDual ℝ E) (weakDualAdjoint T φ)),
        (∀ B : Set E, IsVonNBounded ℝ B → IsPQLimited ℝ ∞ ∞ (T '' B)) ∧
        (weakDualAdjoint T).IsQPConvergent ∞ ∞ ∧
        ∃ S : F →L[ℝ] WeakDual ℝ E, ¬ IsSeqPrecompactOp (weakDualAdjointCompCLM T hT_seq S)) := by
  dsimp only
  let F := lp (fun _ : ℕ ↦ ℝ) 1
  let E := WeakDual ℝ F
  let T : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let e : F ≃L[ℝ] StrongDual ℝ E := weakDualLpOneStrongDualCLE
  have _ : HasSchurProperty ℝ F := LocallyConvex.weakSequence_witness_lp_one.2.2.1
  have he_apply (x : F) (φ : E) : (e x) φ = φ x := rfl
  let invLin : WeakDual ℝ E →ₗ[ℝ] WeakSpace ℝ F :=
    (toWeakSpace ℝ F).toLinearMap.comp
      (e.symm.toLinearMap.comp (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap)
  let wHomeo : WeakSpace ℝ F ≃ₜ WeakDual ℝ E :=
    { toFun := fun x ↦ StrongDual.toWeakDual (e ((toWeakSpace ℝ F).symm x))
      invFun := invLin
      left_inv := fun x ↦ by simp [invLin]
      right_inv := fun Φ ↦ DFunLike.ext _ _ fun φ ↦
        DFunLike.congr_fun (e.apply_symm_apply (WeakDual.toStrongDual Φ)) φ
      continuous_toFun := WeakDual.continuous_of_continuous_eval fun φ ↦ by
        have heq : (fun x : WeakSpace ℝ F ↦
            (StrongDual.toWeakDual (e ((toWeakSpace ℝ F).symm x))) φ) =
            fun x ↦ (WeakDual.toStrongDual φ) ((toWeakSpace ℝ F).symm x) :=
          funext fun x ↦ he_apply ((toWeakSpace ℝ F).symm x) φ
        rw [heq]
        exact WeakBilin.eval_continuous (topDualPairing ℝ F).flip (WeakDual.toStrongDual φ)
      continuous_invFun := WeakBilin.continuous_of_continuous_eval _ fun ψ ↦ by
        have heq : (fun Φ : WeakDual ℝ E ↦
            (topDualPairing ℝ F).flip (invLin Φ) ψ) =
            fun Φ ↦ Φ (StrongDual.toWeakDual ψ) := funext fun Φ ↦
          DFunLike.congr_fun (e.apply_symm_apply (WeakDual.toStrongDual Φ))
            (StrongDual.toWeakDual ψ)
        rw [heq]; exact WeakDual.eval_continuous (StrongDual.toWeakDual ψ) }
  have hinv_symm : (wHomeo.symm : WeakDual ℝ E → WeakSpace ℝ F) = invLin := rfl
  have hseq_comp : @IsSeqComplete (WeakDual ℝ E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)) := by
    let _ : UniformSpace (WeakSpace ℝ F) :=
      IsTopologicalAddGroup.rightUniformSpace (WeakSpace ℝ F)
    let _ : UniformSpace (WeakDual ℝ E) :=
      IsTopologicalAddGroup.rightUniformSpace (WeakDual ℝ E)
    have _ : IsUniformAddGroup (WeakSpace ℝ F) := isUniformAddGroup_of_addCommGroup
    have _ : IsUniformAddGroup (WeakDual ℝ E) := isUniformAddGroup_of_addCommGroup
    have hF_seq : @IsSeqComplete F (IsTopologicalAddGroup.rightUniformSpace F) := by
      rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance
    have hW_seq := isSeqComplete_weakSpace_of_hasSchurProperty (𝕜 := ℝ) hF_seq
    refine ⟨fun u hu ↦ ?_⟩
    have hcont_inv : Continuous invLin.toAddMonoidHom :=
      hinv_symm ▸ wHomeo.symm.continuous
    have huc_inv : UniformContinuous invLin.toAddMonoidHom :=
      uniformContinuous_of_continuousAt_zero invLin.toAddMonoidHom hcont_inv.continuousAt
    obtain ⟨w₀, hw₀⟩ := hW_seq.1 _ (huc_inv.comp_cauchySeq hu)
    exact ⟨wHomeo w₀, ((wHomeo.continuous.tendsto w₀).comp hw₀).congr fun n ↦
      wHomeo.apply_symm_apply (u n)⟩
  have hid_adj (Φ : WeakDual ℝ E) : weakDualAdjoint T Φ = WeakDual.toStrongDual Φ :=
    ContinuousLinearMap.ext fun x ↦ by simp [T, weakDualAdjoint_apply]
  have hstrong_cont : SeqContinuous (fun Φ : WeakDual ℝ E ↦ weakDualAdjoint T Φ) := by
    intro u Φ₀ hu
    have hw : Tendsto (fun n ↦ invLin (u n)) atTop (𝓝 (invLin Φ₀)) :=
      ((hinv_symm ▸ wHomeo.symm.continuous : Continuous invLin).tendsto Φ₀).comp hu
    have hw_sub : Tendsto (fun n ↦ toWeakSpace ℝ F
        (e.symm (WeakDual.toStrongDual (u n)) - e.symm (WeakDual.toStrongDual Φ₀)))
        atTop (𝓝 0) :=
      (tendsto_sub_nhds_zero_iff.2 hw).congr fun n ↦ by simp [invLin, map_sub]
    have hF_lim : Tendsto (fun n ↦ e.symm (WeakDual.toStrongDual (u n))) atTop
        (𝓝 (e.symm (WeakDual.toStrongDual Φ₀))) :=
      tendsto_sub_nhds_zero_iff.1
        (HasSchurProperty.tendsto_zero_of_tendsto_toWeakSpace (𝕜 := ℝ) _ hw_sub)
    have he_lim := (e.continuous.tendsto _).comp hF_lim
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, hid_adj] using he_lim
  have hT_seq : SeqContinuous
      (fun φ : WeakDual ℝ E ↦ toWeakSpace ℝ (StrongDual ℝ E) (weakDualAdjoint T φ)) :=
    fun u Φ₀ hu ↦ (toWeakSpaceCLM ℝ (StrongDual ℝ E)).continuous.seqContinuous (hstrong_cont hu)
  have hconv : (weakDualAdjoint T).IsQPConvergent ∞ ∞ := fun u hu ↦ by
    rw [isStronglyPSummable_top_iff]
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have hw := WeakSpace.isWeaklyPSummable_top_iff.1 hu
      refine tendsto_iff_forall_eval_tendsto_topDualPairing.2 fun x ↦ ?_
      let evx : StrongDual ℝ (WeakDual ℝ E) :=
        { toFun := fun Φ ↦ Φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          cont := WeakDual.eval_continuous x }
      have hcont_ev : Continuous fun w : WeakSpace ℝ (WeakDual ℝ E) ↦
          (topDualPairing ℝ (WeakDual ℝ E)).flip w evx :=
        WeakBilin.eval_continuous (topDualPairing ℝ (WeakDual ℝ E)).flip evx
      exact (hcont_ev.tendsto 0).comp hw
    simpa [Function.comp_def, map_zero] using hstrong_cont hu0
  have hTB : ∀ B : Set E, IsVonNBounded ℝ B → IsPQLimited ℝ ∞ ∞ (T '' B) :=
    (forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent ∞ T).2 hconv
  let S : F →L[ℝ] WeakDual ℝ E :=
    { toLinearMap := (StrongDual.toWeakDual (𝕜 := ℝ) (E := E)).toLinearMap.comp
        e.toContinuousLinearMap.toLinearMap
      cont := wHomeo.continuous.comp (toWeakSpaceCLM ℝ F).continuous }
  have hnot_pre : ¬ IsSeqPrecompactOp (weakDualAdjointCompCLM T hT_seq S) := by
    let _ : UniformSpace (StrongDual ℝ E) :=
      IsTopologicalAddGroup.rightUniformSpace (StrongDual ℝ E)
    have _ : IsUniformAddGroup (StrongDual ℝ E) := isUniformAddGroup_of_addCommGroup
    rw [isSeqPrecompactOp_iff_of_uniformSpace]
    rintro ⟨U, hU, hpre⟩
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.1 hU
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    let x : ℕ → F := fun n ↦ δ • lp.single 1 n (1 : ℝ)
    have hxU : ∀ n, x n ∈ U := fun n ↦ hrU (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ_pos.le,
        lp.norm_single zero_lt_one, norm_one, mul_one]
      exact half_lt_self hr_pos)
    obtain ⟨φ, hφ, hcau⟩ := hpre (fun n ↦ weakDualAdjointCompCLM T hT_seq S (x n))
      fun n ↦ mem_image_of_mem _ (hxU n)
    let symmHom : StrongDual ℝ E →+ F := e.symm.toLinearMap.toAddMonoidHom
    have huc_symm : UniformContinuous symmHom :=
      uniformContinuous_of_continuousAt_zero symmHom e.symm.continuous.continuousAt
    have hcau_F : CauchySeq (fun k ↦ x (φ k)) := by
      have hc := huc_symm.comp_cauchySeq hcau
      have hfun : (⇑symmHom ∘ (fun n ↦ weakDualAdjointCompCLM T hT_seq S (x n)) ∘ φ) =
          fun k ↦ x (φ k) := funext fun k ↦ by
        change e.symm (weakDualAdjointCompCLM T hT_seq S (x (φ k))) = x (φ k)
        rw [weakDualAdjointCompCLM_apply, hid_adj]
        exact e.symm_apply_apply (x (φ k))
      exact hfun ▸ hc
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hcau_F δ hδ_pos
    have hlt := hK K le_rfl (K + 1) (Nat.le_succ K)
    have hne : φ K ≠ φ (K + 1) := (hφ (Nat.lt_succ_self K)).ne
    have hge : δ ≤ dist (x (φ K)) (x (φ (K + 1))) := by
      rw [dist_eq_norm, ← (lp.hasSum_norm_one (x (φ K) - x (φ (K + 1)))).tsum_eq]
      have hterm : ‖(x (φ K) - x (φ (K + 1))) (φ K)‖ = δ := by
        change ‖(δ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 (φ K) (1 : ℝ) -
          δ • lp.single (E := fun _ : ℕ ↦ ℝ) 1 (φ (K + 1)) (1 : ℝ)) (φ K)‖ = δ
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
          Pi.smul_apply, lp.single_apply, lp.single_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hne]
        simp [abs_of_pos hδ_pos]
      exact hterm ▸ (lp.hasSum_norm_one _).summable.le_tsum (φ K) fun _ _ ↦ norm_nonneg _
    linarith
  exact ⟨hseq_comp, hT_seq, hTB, hconv, S, hnot_pre⟩

end Counterexample55

end Theorem55Base

end Papers.arxiv_2403_02016
