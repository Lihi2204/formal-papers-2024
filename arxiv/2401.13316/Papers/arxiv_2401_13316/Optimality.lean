module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-wen Zhou, Ling-ling Liu, Chao Min,
   Yao-jia Zhang, Nan-Jing Huang, "On the supporting quasi-hyperplane and separation theorem of
   geodesic convex sets with applications on Riemannian manifolds", arXiv:2401.13316,
   https://arxiv.org/abs/2401.13316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2401_13316.ConeDuality

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Necessary Optimality Conditions for Constrained Riemannian Optimization

This module formalizes Section 4.2 of Zhou, Liu, Min, Zhang, and Huang (`arXiv:2401.13316v1`):

1. **Directional differentiation along radial geodesics**:
   `hasDerivAt_comp_riemannianExp_smul`.
2. **First-order necessary condition for manifold optimization problems (MOP)**
   (Theorem 4.2, `\label{t4.2}`): `neg_mgradient_mem_normalCone_of_isLocalMinOn`.
3. **Active constraints and linearization cone** (`activeConstraints`, `linearizationCone`) and
   inclusion of the tangent cone (Lemma 4.3, `\label{l4.3}`):
   `tangentCone_subset_linearizationCone`.
4. **Farkas' lemma for the polar of the linearization cone** (Lemma 4.4, `\label{l4.4}`):
   `polarCone_linearizationCone_eq_finset` and `polarCone_linearizationCone_eq`.
5. **Fritz John necessary optimality conditions for inequality-constrained MOP (IEQMOP)**
   (Theorem 4.3): `fritzJohn_of_isLocalMinOn_ieqmop`.
6. **Karush–Kuhn–Tucker (KKT) necessary optimality conditions for IEQMOP** (Theorem 4.4):
   `kkt_of_isLocalMinOn_ieqmop`, together with a concrete non-vacuity witness
   `kkt_nonvacuity_witness_plane`.

## Main declarations

* `Papers.«arxiv-2401.13316».neg_mgradient_mem_normalCone_of_isLocalMinOn`
* `Papers.«arxiv-2401.13316».activeConstraints`, `Papers.«arxiv-2401.13316».linearizationCone`
* `Papers.«arxiv-2401.13316».tangentCone_subset_linearizationCone`
* `Papers.«arxiv-2401.13316».polarCone_linearizationCone_eq`
* `Papers.«arxiv-2401.13316».fritzJohn_of_isLocalMinOn_ieqmop`
* `Papers.«arxiv-2401.13316».kkt_of_isLocalMinOn_ieqmop`
* `Papers.«arxiv-2401.13316».kkt_nonvacuity_witness_plane`

## Source correspondence

* `main.tex` (`arXiv:2401.13316v1`), Section 4.2:
  * Theorem 4.2 (`\label{t4.2}`): `neg_mgradient_mem_normalCone_of_isLocalMinOn`
  * Lemma 4.3 (`\label{l4.3}`): `tangentCone_subset_linearizationCone`
  * Lemma 4.4 (`\label{l4.4}`): `polarCone_linearizationCone_eq`
  * Theorem 4.3 (Fritz John): `fritzJohn_of_isLocalMinOn_ieqmop`
  * Theorem 4.4 (KKT): `kkt_of_isLocalMinOn_ieqmop`.
-/

@[expose] public section

open Bundle Filter Function GeodesicConvex Manifold Metric Set TauCeti.Manifold Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

noncomputable section

namespace Papers.arxiv_2401_13316

section OptimalityPart1

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- Directional derivative along a geodesic ray `t ↦ exp_x (t • v)` at `t = 0` equals
`⟪mgradient I f x, v⟫_ℝ` for any function `f` differentiable at `x`. -/
theorem hasDerivAt_comp_riemannianExp_smul {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (v : TangentSpace I x) :
    HasDerivAt (fun t : ℝ ↦ f (riemannianExp I M x (t • v))) (⟪mgradient I f x, v⟫_ℝ) 0 := by
  have hd_exp : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0 :=
    (contMDiffAt_riemannianExp (zero_mem_expDomain x)).mdifferentiableAt (by simp)
  have hf_exp0 : HasMFDerivAt I 𝓘(ℝ, ℝ) f (riemannianExp I M x 0)
      (mfderiv I 𝓘(ℝ, ℝ) f (riemannianExp I M x 0)) := by
    rw [riemannianExp_zero]
    exact hf.hasMFDerivAt
  have hcomp_exp : HasFDerivAt (f ∘ riemannianExp I M x)
      ((mfderiv I 𝓘(ℝ, ℝ) f (riemannianExp I M x 0)).comp
        (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hf_exp0.comp (0 : TangentSpace I x) hd_exp.hasMFDerivAt)
  have hcomp_exp0 : HasFDerivAt (f ∘ riemannianExp I M x)
      ((mfderiv I 𝓘(ℝ, ℝ) f (riemannianExp I M x 0)).comp
        (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0)) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact hcomp_exp
  let w0 : TangentSpace 𝓘(ℝ, TangentSpace I x) (0 : TangentSpace I x) := v
  have hray_d : HasDerivAt (fun t : ℝ ↦ t • v) w0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  refine (hcomp_exp0.comp_hasDerivAt (0 : ℝ) hray_d).congr_deriv ?_
  change (mfderiv I 𝓘(ℝ, ℝ) f (riemannianExp I M x 0))
    ((mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) 0) v) = ⟪mgradient I f x, v⟫_ℝ
  rw [mfderiv_riemannianExp_apply_zero]
  generalize hy : riemannianExp I M x 0 = y
  have hyx : y = x := hy.symm.trans (riemannianExp_zero x)
  subst hyx
  rw [inner_mgradient, mvfderiv]
  rfl

/-- **First-order necessary condition for manifold optimization problems**: if `x_bar ∈ S` is a
local optimal solution of `min_{x ∈ S} f(x)` over `S ⊆ M`, and `f` is differentiable at `x_bar`,
then `-mgradient I f x_bar ∈ N_S(x_bar)`. -/
theorem neg_mgradient_mem_normalCone_of_isLocalMinOn {f : M → ℝ} {S : Set M} {x_bar : M}
    (hx_bar : x_bar ∈ S) (hmin : IsLocalMinOn f S x_bar)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x_bar) :
    -mgradient I f x_bar ∈ normalCone I S x_bar := by
  rintro y (hy_rad | rfl)
  · obtain ⟨ε, hε, hε_rad, hconv, t₀, ht₀_pos, ht₀_lt, hmem⟩ := hy_rad
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hN := isNormalDomain_of_lt_convexityRadius hε hε_rad
      let w : TangentSpace I x_bar := (t₀ / ‖y‖) • y
      have hw_norm : ‖w‖ = t₀ := by
        dsimp [w]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht₀_pos.le (norm_nonneg y)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
      have hw_ball : w ∈ Metric.ball (0 : TangentSpace I x_bar) ε := by
        rw [mem_ball_zero_iff, hw_norm]; exact ht₀_lt
      have hz_ball : riemannianExp I M x_bar w ∈ Metric.ball x_bar ε := by
        have hmem_e : riemannianExp I M x_bar w ∈ Metric.eball x_bar (ENNReal.ofReal ε) := by
          rw [← hN.image_riemannianExp_ball Subset.rfl]; exact ⟨w, hw_ball, rfl⟩
        rw [Metric.mem_eball', edist_dist] at hmem_e
        rw [Metric.mem_ball, dist_comm]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hmem_e
      let c : ℝ := t₀ / ‖y‖
      have hc_pos : 0 < c := div_pos ht₀_pos (norm_pos_iff.mpr hy0)
      have hray_S : ∀ t : ℝ, 0 < t → t ≤ c → riemannianExp I M x_bar (t • y) ∈ S := by
        intro t ht_pos ht_le
        have hseg := riemannianExp_smul_mem_interior_of_mem_interior hx_bar hε hε_rad hconv
          hmem hz_ball (div_pos ht_pos hc_pos) ((div_le_one hc_pos).mpr ht_le)
        rw [hN.riemannianLog_riemannianExp hw_ball] at hseg
        have hdir : (t / c) • w = t • y := by
          dsimp [w, c]; rw [smul_smul]; congr 1
          field_simp [ht₀_pos.ne', (norm_ne_zero_iff.mpr hy0)]
        rw [hdir] at hseg
        exact interior_subset hseg
      have hexp_cont : ContinuousAt (fun t : ℝ ↦ riemannianExp I M x_bar (t • y)) 0 := by
        have hray_cont : ContinuousAt (fun t : ℝ ↦ t • y) 0 :=
          continuousAt_id.smul continuousAt_const
        have hexp0 : ContinuousAt (riemannianExp I M x_bar) ((0 : ℝ) • y) := by
          rw [zero_smul]
          exact (contMDiffOn_riemannianExp (I := I) (M := M) (p := x_bar)).continuousOn.continuousAt
            ((isOpen_expDomain (I := I) (M := M) (p := x_bar)).mem_nhds
              (zero_mem_expDomain x_bar))
        exact hexp0.comp (x := (0 : ℝ)) hray_cont
      have hexp0_eq : riemannianExp I M x_bar ((0 : ℝ) • y) = x_bar := by
        rw [zero_smul, riemannianExp_zero]
      have hexp_tend : Tendsto (fun t : ℝ ↦ riemannianExp I M x_bar (t • y)) (𝓝 0) (𝓝 x_bar) := by
        simpa [hexp0_eq] using hexp_cont.tendsto
      have hev_min : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          f x_bar ≤ f (riemannianExp I M x_bar (t • y)) := by
        have hev_nhds := hexp_tend.eventually (eventually_nhdsWithin_iff.mp hmin)
        have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) c := Ioo_mem_nhdsGT hc_pos
        filter_upwards [hev_nhds.filter_mono nhdsWithin_le_nhds, hev_pos] with t ht_min ht_Ioo
        exact ht_min (hray_S t ht_Ioo.1 ht_Ioo.2.le)
      have hsl := (hasDerivAt_comp_riemannianExp_smul hf y).tendsto_slope_zero
      simp only [zero_add, zero_smul, riemannianExp_zero] at hsl
      have hsl_gt : Tendsto
          (fun t : ℝ ↦ t⁻¹ • (f (riemannianExp I M x_bar (t • y)) - f x_bar))
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪mgradient I f x_bar, y⟫_ℝ) :=
        hsl.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun _ ht ↦ ne_of_gt ht)
      have hev_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 ≤ t⁻¹ • (f (riemannianExp I M x_bar (t • y)) - f x_bar) := by
        have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        filter_upwards [hev_pos, hev_min] with t ht_pos ht_le
        rw [smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr ht_le)
      have hnonneg : 0 ≤ ⟪mgradient I f x_bar, y⟫_ℝ := ge_of_tendsto hsl_gt hev_nonneg
      rw [inner_neg_left, neg_nonpos]
      exact hnonneg
  · simp

end OptimalityPart1

section LinearizationConeBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **active constraint index set** $I(\bar{x}) := \{i \mid g_i(\bar{x}) = 0\}$ at a point
`x : M` (Section 4.2). -/
def activeConstraints {ι : Type*} (g : ι → M → ℝ) (x : M) : Set ι :=
  {i : ι | g i x = 0}

omit [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
@[simp]
theorem mem_activeConstraints_iff {ι : Type*} {g : ι → M → ℝ} {x : M} {i : ι} :
    i ∈ activeConstraints g x ↔ g i x = 0 :=
  Iff.rfl

variable (I) in
/-- The **linearization cone**
$$C_S(\bar{x}) := \{y \in T_{\bar{x}} M \mid
  \langle \mathrm{grad}\, g_i(\bar{x}), y \rangle_{T_{\bar{x}} M} \le 0,\;
  \forall i \in I(\bar{x})\}$$
for inequality constraints `g i x ≤ 0` at `x : M` (Section 4.2). -/
def linearizationCone {ι : Type*} (g : ι → M → ℝ) (x : M) : Set (TangentSpace I x) :=
  {y : TangentSpace I x | ∀ i ∈ activeConstraints g x, ⟪mgradient I (g i) x, y⟫_ℝ ≤ 0}

@[simp]
theorem mem_linearizationCone_iff {ι : Type*} {g : ι → M → ℝ} {x : M}
    {y : TangentSpace I x} :
    y ∈ linearizationCone I g x ↔
      ∀ i ∈ activeConstraints g x, ⟪mgradient I (g i) x, y⟫_ℝ ≤ 0 :=
  Iff.rfl

end LinearizationConeBasic

section OptimalityConditions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Tangent-cone inclusion in the linearization cone**: for the inequality-constrained feasible
set `S = {x : M | ∀ i, g i x ≤ 0}` and `x_bar ∈ S`, if each active constraint `g i`
(`i ∈ activeConstraints g x_bar`) is differentiable at `x_bar`, then
`T_S(x_bar) ⊆ C_S(x_bar)`. -/
theorem tangentCone_subset_linearizationCone {ι : Type*} {g : ι → M → ℝ} {x_bar : M}
    (hx_bar : x_bar ∈ {x : M | ∀ i, g i x ≤ 0})
    (hg_diff : ∀ i ∈ activeConstraints g x_bar, MDifferentiableAt I 𝓘(ℝ, ℝ) (g i) x_bar) :
    tangentCone I {x : M | ∀ i, g i x ≤ 0} x_bar ⊆ linearizationCone I g x_bar := by
  intro y hy i hi
  have hmax_i : IsLocalMinOn (fun x ↦ -g i x) {x : M | ∀ j, g j x ≤ 0} x_bar :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x hx ↦ by
      have hgi0 : g i x_bar = 0 := hi
      have hgx := hx i
      dsimp only
      linarith)
  have hneg_i := neg_mgradient_mem_normalCone_of_isLocalMinOn hx_bar hmax_i (hg_diff i hi).neg
  have hgrad_neg : mgradient I (fun x ↦ -g i x) x_bar = -mgradient I (g i) x_bar := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [inner_mgradient, inner_neg_left, inner_mgradient]
    have hcomp : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x ↦ -g i x) x_bar (-mfderiv I 𝓘(ℝ, ℝ) (g i) x_bar) :=
      (hg_diff i hi).hasMFDerivAt.neg
    rw [show mvfderiv I (fun x ↦ -g i x) x_bar = mfderiv I 𝓘(ℝ, ℝ) (fun x ↦ -g i x) x_bar from rfl,
      hcomp.mfderiv]
    rfl
  rw [hgrad_neg, neg_neg] at hneg_i
  exact hneg_i y hy

/-- Finitely generated conic hulls in a real inner-product space are closed
(Weyl–Minkowski / Farkas closedness lemma). -/
private theorem isClosed_conicHull_finset :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {ι : Type*} (s : Finset ι) (a : ι → V),
      IsClosed {u : V | ∃ lam : ι → ℝ, (∀ i ∈ s, 0 ≤ lam i) ∧ u = ∑ i ∈ s, lam i • a i} := by
  classical
  intro V _ _ ι s
  induction s using Finset.induction_on with
  | empty =>
      intro a
      have heq : {u : V | ∃ lam : ι → ℝ, (∀ i ∈ (∅ : Finset ι), 0 ≤ lam i) ∧
          u = ∑ i ∈ (∅ : Finset ι), lam i • a i} = {0} := by
        ext u
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty,
          true_and, exists_const, Set.mem_ofPred_eq, mem_singleton_iff]
      rw [heq]
      exact isClosed_singleton
  | @insert j s hj ih =>
      intro a
      let K_s : Set V :=
        {u : V | ∃ lam : ι → ℝ, (∀ i ∈ s, 0 ≤ lam i) ∧ u = ∑ i ∈ s, lam i • a i}
      let K' : Set V :=
        {u : V | ∃ lam : ι → ℝ, (∀ i ∈ insert j s, 0 ≤ lam i) ∧
          u = ∑ i ∈ insert j s, lam i • a i}
      have hK_s_closed : IsClosed K_s := ih a
      have hK'_eq : K' = {u : V | ∃ (c : ℝ) (w : V), 0 ≤ c ∧ w ∈ K_s ∧ u = c • a j + w} := by
        ext u
        simp only [K', K_s, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
          Finset.sum_insert hj]
        constructor
        · rintro ⟨lam, ⟨hlam_j, hlam_s⟩, rfl⟩
          exact ⟨lam j, ∑ i ∈ s, lam i • a i, hlam_j, ⟨lam, hlam_s, rfl⟩, rfl⟩
        · rintro ⟨c, w, hc, ⟨lam, hlam_s, rfl⟩, rfl⟩
          refine ⟨Function.update lam j c, ⟨?_, ?_⟩, ?_⟩
          · simp [hc]
          · intro i hi
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [hij, hlam_s i hi]
          · simp only [Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [hij]
      change IsClosed K'
      rw [hK'_eq]
      by_cases hneg_mem : -a j ∈ K_s
      · let L : Submodule ℝ V := Submodule.span ℝ {a j}
        let W : Submodule ℝ V := Lᗮ
        let P : V →L[ℝ] W := W.orthogonalProjectionOnto
        have hpre_eq : {u : V | ∃ (c : ℝ) (w : V), 0 ≤ c ∧ w ∈ K_s ∧ u = c • a j + w} =
            P ⁻¹' (P '' K_s) := by
          ext u
          simp only [Set.mem_ofPred_eq, mem_preimage, mem_image]
          constructor
          · rintro ⟨c, w, _, hw, rfl⟩
            refine ⟨w, hw, ?_⟩
            rw [map_add]
            have hcaj_mem_L : c • a j ∈ L :=
              L.smul_mem c (Submodule.subset_span (mem_singleton (a j)))
            have hP_zero : P (c • a j) = 0 :=
              (W.orthogonalProjectionOnto_eq_zero_iff).mpr (by
                rw [Submodule.orthogonal_orthogonal]
                exact hcaj_mem_L)
            rw [hP_zero, zero_add]
          · rintro ⟨w, hw, hPu⟩
            have hsub_orth : u - w ∈ Wᗮ := by
              rw [← W.orthogonalProjectionOnto_eq_zero_iff, map_sub, hPu, sub_self]
            rw [Submodule.orthogonal_orthogonal] at hsub_orth
            obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hsub_orth
            by_cases hc0 : 0 ≤ c
            · exact ⟨c, w, hc0, hw, by rw [hc_eq, sub_add_cancel]⟩
            · push Not at hc0
              obtain ⟨lam_neg, hlam_neg, hneg_eq⟩ := hneg_mem
              obtain ⟨lam_w, hlam_w, hw_eq⟩ := hw
              refine ⟨0, (-c) • (-a j) + w, le_rfl, ?_, ?_⟩
              · refine ⟨fun i ↦ (-c) * lam_neg i + lam_w i, fun i hi ↦ ?_, ?_⟩
                · exact add_nonneg (mul_nonneg (by linarith) (hlam_neg i hi)) (hlam_w i hi)
                · rw [hneg_eq, hw_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [add_smul, smul_smul]
              · have hu_eq : u = w + c • a j := by rw [hc_eq, add_sub_cancel]
                rw [hu_eq, zero_smul, zero_add, neg_smul, smul_neg, neg_neg, add_comm]
        rw [hpre_eq]
        have himg_eq : P '' K_s =
            Subtype.val ⁻¹'
              {v : V | ∃ lam : ι → ℝ,
                (∀ i ∈ s, 0 ≤ lam i) ∧ v = ∑ i ∈ s, lam i • (P (a i) : V)} := by
          ext y
          simp only [mem_image, K_s, Set.mem_ofPred_eq, mem_preimage, Subtype.ext_iff]
          constructor
          · rintro ⟨u, ⟨lam, hlam, rfl⟩, hy⟩
            refine ⟨lam, hlam, ?_⟩
            rw [← hy, map_sum]
            simp [map_smul]
          · rintro ⟨lam, hlam, hy⟩
            refine ⟨∑ i ∈ s, lam i • a i, ⟨lam, hlam, rfl⟩, ?_⟩
            rw [hy, map_sum]
            simp [map_smul]
        rw [himg_eq]
        exact (ih (fun i ↦ (P (a i) : V))).preimage (continuous_subtype_val.comp P.continuous)
      · have haj_ne : a j ≠ 0 := by
          intro h0
          apply hneg_mem
          rw [h0, neg_zero]
          exact ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩
        refine isSeqClosed_iff_isClosed.mp fun x x₀ hx_mem hx_lim ↦ ?_
        choose c w hc hw hx_eq using hx_mem
        have hc_bdd : ∃ B : ℝ, ∀ n, c n ≤ B := by
          by_contra hunbdd
          push Not at hunbdd
          let thr : ℕ → ℝ := fun k ↦ (∑ i ∈ Finset.range (k + 1), c i) + (k : ℝ) + 1
          have hthr_spec : ∀ k n, thr k < c n → k < n ∧ (k : ℝ) + 1 < c n := by
            intro k n hlt
            have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), c i :=
              Finset.sum_nonneg fun i _ ↦ hc i
            refine ⟨?_, by dsimp [thr] at hlt; linarith⟩
            by_contra hnk
            push Not at hnk
            have hmem_rng : n ∈ Finset.range (k + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le hnk)
            have hle_sum : c n ≤ ∑ i ∈ Finset.range (k + 1), c i :=
              Finset.single_le_sum (fun i _ ↦ hc i) hmem_rng
            dsimp [thr] at hlt
            linarith [Nat.cast_nonneg (α := ℝ) k]
          let φ : ℕ → ℕ := Nat.rec (Nat.find (hunbdd (thr 0))) fun k prev ↦
            Nat.find (hunbdd (thr (max k prev)))
          have hφ_mono : StrictMono φ := by
            refine strictMono_nat_of_lt_succ fun k ↦ ?_
            have hspec := Nat.find_spec (hunbdd (thr (max k (φ k))))
            exact (le_max_right k (φ k)).trans_lt (hthr_spec (max k (φ k)) (φ (k + 1)) hspec).1
          have hc_gt : ∀ k : ℕ, (k : ℝ) + 1 < c (φ (k + 1)) := by
            intro k
            have hspec := Nat.find_spec (hunbdd (thr (max k (φ k))))
            have h1 := (hthr_spec (max k (φ k)) (φ (k + 1)) hspec).2
            have hmax_le : (k : ℝ) ≤ ((max k (φ k) : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_max_left k (φ k))
            linarith
          have hinv_lim : Tendsto (fun k : ℕ ↦ (c (φ (k + 1)))⁻¹) atTop (𝓝 0) := by
            refine squeeze_zero (fun k ↦ inv_nonneg.mpr (hc _)) (fun k ↦ ?_)
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
            rw [one_div]
            exact inv_anti₀ (by positivity) (hc_gt k).le
          have hx_sub_lim : Tendsto (fun k : ℕ ↦ x (φ (k + 1))) atTop (𝓝 x₀) :=
            hx_lim.comp ((hφ_mono.comp
              (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _)).tendsto_atTop)
          have hscaled_x : Tendsto (fun k : ℕ ↦ (c (φ (k + 1)))⁻¹ • x (φ (k + 1)))
              atTop (𝓝 (0 : V)) := by
            simpa using hinv_lim.smul hx_sub_lim
          have hw_scaled_eq : ∀ k : ℕ,
              (c (φ (k + 1)))⁻¹ • w (φ (k + 1)) =
                (c (φ (k + 1)))⁻¹ • x (φ (k + 1)) - a j := by
            intro k
            have hc_pos : 0 < c (φ (k + 1)) :=
              (by positivity : (0 : ℝ) < (k : ℝ) + 1).trans (hc_gt k)
            rw [hx_eq (φ (k + 1)), smul_add, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul,
              add_sub_cancel_left]
          have hw_scaled_lim : Tendsto (fun k : ℕ ↦ (c (φ (k + 1)))⁻¹ • w (φ (k + 1)))
              atTop (𝓝 (-a j)) := by
            simp_rw [hw_scaled_eq]
            simpa using hscaled_x.sub tendsto_const_nhds
          have hw_scaled_mem : ∀ k : ℕ, (c (φ (k + 1)))⁻¹ • w (φ (k + 1)) ∈ K_s := by
            intro k
            obtain ⟨lam, hlam, hweq⟩ := hw (φ (k + 1))
            refine ⟨fun i ↦ (c (φ (k + 1)))⁻¹ * lam i, fun i hi ↦
              mul_nonneg (inv_nonneg.mpr (hc _)) (hlam i hi), ?_⟩
            rw [hweq, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul]
          exact hneg_mem (hK_s_closed.mem_of_tendsto hw_scaled_lim
            (Eventually.of_forall hw_scaled_mem))
        obtain ⟨B, hB⟩ := hc_bdd
        obtain ⟨c₀, hc₀_mem, φ, hφ_mono, hc_sub_lim⟩ :=
          (isCompact_Icc (a := (0 : ℝ)) (b := B)).tendsto_subseq fun n ↦ ⟨hc n, hB n⟩
        have hw_sub_lim : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 (x₀ - c₀ • a j)) := by
          have heq : ∀ k, w (φ k) = x (φ k) - c (φ k) • a j := fun k ↦ by
            rw [hx_eq (φ k), add_sub_cancel_left]
          simp_rw [heq]
          exact (hx_lim.comp hφ_mono.tendsto_atTop).sub (hc_sub_lim.smul tendsto_const_nhds)
        have hw₀_mem : x₀ - c₀ • a j ∈ K_s :=
          hK_s_closed.mem_of_tendsto hw_sub_lim (Eventually.of_forall fun k ↦ hw (φ k))
        exact ⟨c₀, x₀ - c₀ • a j, hc₀_mem.1, hw₀_mem, by rw [add_sub_cancel]⟩

/-- **Farkas' lemma for finitely generated dual cones**: for any finite
set of active constraints `s : Finset ι` and vectors `a : ι → V` in a finite-dimensional real
inner-product space `V`, the polar cone of `{y : V | ∀ i ∈ s, ⟪a i, y⟫_ℝ ≤ 0}` is the
finitely generated conic hull `{\sum_{i \in s} \lambda_i a_i \mid \lambda_i \ge 0}`. -/
theorem polarCone_linearizationCone_eq_finset
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} (s : Finset ι) (a : ι → V) :
    polarCone {y : V | ∀ i ∈ s, ⟪a i, y⟫_ℝ ≤ 0} =
      {u : V | ∃ lam : ι → ℝ, (∀ i ∈ s, 0 ≤ lam i) ∧ u = ∑ i ∈ s, lam i • a i} := by
  classical
  let K_set : Set V :=
    {u : V | ∃ lam : ι → ℝ, (∀ i ∈ s, 0 ≤ lam i) ∧ u = ∑ i ∈ s, lam i • a i}
  let K : ProperCone ℝ V :=
    { toSubmodule :=
        { carrier := K_set
          add_mem' := by
            rintro _ _ ⟨lam₁, h₁, rfl⟩ ⟨lam₂, h₂, rfl⟩
            exact ⟨fun i ↦ lam₁ i + lam₂ i, fun i hi ↦ add_nonneg (h₁ i hi) (h₂ i hi), by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [add_smul]⟩
          zero_mem' := ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simp⟩
          smul_mem' := by
            rintro c _ ⟨lam, hlam, rfl⟩
            exact ⟨fun i ↦ (c : ℝ) * lam i, fun i hi ↦ mul_nonneg c.2 (hlam i hi), by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _⟩ }
      isClosed' := isClosed_conicHull_finset s a }
  have hdual_eq : {y : V | ∀ i ∈ s, ⟪a i, y⟫_ℝ ≤ 0} =
      {y : V | -y ∈ (ProperCone.innerDual (K : Set V) : Set V)} := by
    ext y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, ProperCone.mem_innerDual, K, K_set]
    constructor
    · intro hy u ⟨lam, hlam, hu⟩
      rw [hu, sum_inner]
      exact Finset.sum_nonneg fun i hi ↦ by
        rw [inner_smul_left, inner_neg_right, starRingEnd_apply, star_trivial]
        exact mul_nonneg (hlam i hi) (neg_nonneg.mpr (hy i hi))
    · intro hy i hi
      have h0 := hy ⟨Pi.single i (1 : ℝ), fun j _ ↦ by
        by_cases hji : j = i <;> simp [hji], by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hni ↦ absurd hi hni)]⟩
      simp only [Pi.single_apply, ↓reduceIte, one_smul, inner_neg_right, neg_nonneg] at h0
      exact h0
  ext u
  rw [hdual_eq, mem_polarCone_iff]
  have hbipolar : u ∈ (K : Set V) ↔
      u ∈ (ProperCone.innerDual (ProperCone.innerDual (K : Set V) : Set V) : Set V) := by
    rw [ProperCone.innerDual_innerDual]
  rw [show u ∈ K_set ↔ u ∈ (K : Set V) from Iff.rfl, hbipolar, SetLike.mem_coe,
    ProperCone.mem_innerDual]
  constructor
  · intro hu z hz
    have h0 := hu (-z) (by simpa using hz)
    rwa [inner_neg_right, neg_nonpos, real_inner_comm] at h0
  · intro hu y hy
    have h0 := hu hy
    rwa [inner_neg_left, neg_nonneg, real_inner_comm] at h0

end OptimalityConditions

section LinearizationConeGlobal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Polar of the linearization cone**: for a finite family of constraints `g : ι → M → ℝ`
(`[Fintype ι]`), the polar cone of `linearizationCone I g x_bar` is the conic hull of the
active constraint gradients `mgradient I (g i) x_bar` (`i ∈ activeConstraints g x_bar`). -/
theorem polarCone_linearizationCone_eq {ι : Type*} [Fintype ι]
    (g : ι → M → ℝ) (x_bar : M) :
    polarCone (linearizationCone I g x_bar) =
      {u : TangentSpace I x_bar |
        ∃ lam : ι → ℝ,
          (∀ i ∈ activeConstraints g x_bar, 0 ≤ lam i) ∧
          u = ∑ i ∈ Finset.univ.filter (fun i ↦ g i x_bar = 0),
            lam i • mgradient I (g i) x_bar} := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i ↦ g i x_bar = 0)
  have hlin_eq : linearizationCone I g x_bar =
      {y : TangentSpace I x_bar | ∀ i ∈ s, ⟪mgradient I (g i) x_bar, y⟫_ℝ ≤ 0} := by
    ext y
    simp [linearizationCone, activeConstraints, s]
  rw [hlin_eq, polarCone_linearizationCone_eq_finset s (fun i ↦ mgradient I (g i) x_bar)]
  ext u
  simp [s, activeConstraints]

end LinearizationConeGlobal

section OptimalityMain

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- **Fritz John necessary optimality conditions for IEQMOP**: let `x_bar ∈ S` be
a local optimal solution of `min_{x ∈ S} f(x)` over `S = {x : M | ∀ i, g i x ≤ 0}` with
`[Fintype ι]`, where `f` and the active constraints `g i` (`i ∈ activeConstraints g x_bar`) are
differentiable at `x_bar` and the inactive constraints `g i` (`i ∉ activeConstraints g x_bar`)
are continuous at `x_bar`. Then there exist multipliers `lam₀ ≥ 0` and `lam : ι → ℝ` with
`lam i ≥ 0`, `g i x_bar ≤ 0`, `lam i * g i x_bar = 0`, `lam₀ + ∑ i, lam i = 1`, and
`lam₀ • mgradient I f x_bar + ∑ i, lam i • mgradient I (g i) x_bar = 0`. -/
theorem fritzJohn_of_isLocalMinOn_ieqmop {ι : Type*} [Fintype ι]
    {f : M → ℝ} {g : ι → M → ℝ} {x_bar : M}
    (hx_bar : x_bar ∈ {x : M | ∀ i, g i x ≤ 0})
    (hmin : IsLocalMinOn f {x : M | ∀ i, g i x ≤ 0} x_bar)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x_bar)
    (hg_diff : ∀ i ∈ activeConstraints g x_bar, MDifferentiableAt I 𝓘(ℝ, ℝ) (g i) x_bar)
    (hg_cont : ∀ i ∉ activeConstraints g x_bar, ContinuousAt (g i) x_bar) :
    ∃ (lam₀ : ℝ) (lam : ι → ℝ),
      0 ≤ lam₀ ∧
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, g i x_bar ≤ 0) ∧
      (∀ i, lam i * g i x_bar = 0) ∧
      lam₀ + ∑ i, lam i = 1 ∧
      lam₀ • mgradient I f x_bar + ∑ i, lam i • mgradient I (g i) x_bar = 0 := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i ↦ g i x_bar = 0)
  let W := WithLp 2 (TangentSpace I x_bar × ℝ)
  let a : Option ι → W := fun k ↦
    match k with
    | none => WithLp.toLp 2 (mgradient I f x_bar, (1 : ℝ))
    | some i => WithLp.toLp 2 (mgradient I (g i) x_bar, (1 : ℝ))
  let s_opt : Finset (Option ι) := insert none (s.image some)
  let C_fj : Set W := {w : W | ∀ k ∈ s_opt, ⟪a k, w⟫_ℝ ≤ 0}
  have hno_strict : ¬ ∃ y : TangentSpace I x_bar,
      ⟪mgradient I f x_bar, y⟫_ℝ < 0 ∧
      ∀ i ∈ s, ⟪mgradient I (g i) x_bar, y⟫_ℝ < 0 := by
    rintro ⟨y, hfy, hgy⟩
    let γ : ℝ → M := fun t ↦ riemannianExp I M x_bar (t • y)
    have hγ_cont : ContinuousAt γ 0 := by
      have hray : ContinuousAt (fun t : ℝ ↦ t • y) 0 :=
        continuousAt_id.smul continuousAt_const
      have hexp0 : ContinuousAt (riemannianExp I M x_bar) ((0 : ℝ) • y) := by
        rw [zero_smul]
        exact (contMDiffOn_riemannianExp (I := I) (M := M) (p := x_bar)).continuousOn.continuousAt
          ((isOpen_expDomain (I := I) (M := M) (p := x_bar)).mem_nhds
            (zero_mem_expDomain x_bar))
      exact hexp0.comp (x := (0 : ℝ)) hray
    have hγ0 : γ 0 = x_bar := by simp [γ]
    have hγ_tend : Tendsto γ (𝓝 0) (𝓝 x_bar) := by
      simpa [hγ0] using hγ_cont.tendsto
    have hev_f : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (γ t) < f x_bar := by
      have hd := hasDerivAt_comp_riemannianExp_smul hf y
      have hsl := hd.tendsto_slope_zero
      simp only [zero_add, zero_smul, riemannianExp_zero] at hsl
      have hev_neg := (hsl.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ))
        fun _ ht ↦ ne_of_gt ht)).eventually (gt_mem_nhds hfy)
      have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      filter_upwards [hev_neg, hev_pos] with t ht_sl ht_pos
      rw [smul_eq_mul, inv_mul_lt_iff₀ ht_pos, mul_zero, sub_neg] at ht_sl
      exact ht_sl
    have hev_g : ∀ i : ι, ∀ᶠ t in 𝓝[>] (0 : ℝ), g i (γ t) ≤ 0 := by
      intro i
      by_cases hi : i ∈ s
      · have hgi0 : g i x_bar = 0 := (Finset.mem_filter.mp hi).2
        have hd := hasDerivAt_comp_riemannianExp_smul (hg_diff i hgi0) y
        have hsl := hd.tendsto_slope_zero
        simp only [zero_add, zero_smul, riemannianExp_zero, hgi0, sub_zero] at hsl
        have hev_neg := (hsl.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ))
          fun _ ht ↦ ne_of_gt ht)).eventually (gt_mem_nhds (hgy i hi))
        have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        filter_upwards [hev_neg, hev_pos] with t ht_sl ht_pos
        rw [smul_eq_mul, inv_mul_lt_iff₀ ht_pos, mul_zero] at ht_sl
        exact ht_sl.le
      · have hgi_not_act : i ∉ activeConstraints g x_bar := by
          intro hact; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hact⟩)
        have hgi_lt : g i x_bar < 0 := lt_of_le_of_ne (hx_bar i) hgi_not_act
        have hev_lt := ((hg_cont i hgi_not_act).tendsto.comp
          (hγ_tend.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).eventually
            (gt_mem_nhds hgi_lt)
        filter_upwards [hev_lt] with t ht; exact ht.le
    have hev_all_g : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ {x : M | ∀ i, g i x ≤ 0} := by
      simpa [eventually_all] using hev_g
    have hev_min : ∀ᶠ t in 𝓝[>] (0 : ℝ), f x_bar ≤ f (γ t) := by
      have h1 := (hγ_tend.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
        (eventually_nhdsWithin_iff.mp hmin)
      filter_upwards [h1, hev_all_g] with t ht1 ht2
      exact ht1 ht2
    obtain ⟨t, hlt, hge⟩ := (hev_f.and hev_min).exists
    linarith
  let e₀ : W := WithLp.toLp 2 ((0 : TangentSpace I x_bar), (1 : ℝ))
  have he₀_polar : e₀ ∈ polarCone C_fj := by
    intro w hw
    have hinner_e₀ : ⟪e₀, w⟫_ℝ = (WithLp.ofLp w).2 := by
      rw [WithLp.prod_inner_apply]
      simp [e₀]
    rw [hinner_e₀]
    by_contra hr_pos
    push Not at hr_pos
    apply hno_strict
    refine ⟨(WithLp.ofLp w).1, ?_, fun i hi ↦ ?_⟩
    · have h0 := hw none (Finset.mem_insert_self none _)
      rw [WithLp.prod_inner_apply] at h0
      simp only [a, RCLike.inner_apply, conj_trivial, mul_one] at h0
      have hcomm := real_inner_comm (mgradient I f x_bar) (WithLp.ofLp w).1
      linarith
    · have hi' := hw (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi))
      rw [WithLp.prod_inner_apply] at hi'
      simp only [a, RCLike.inner_apply, conj_trivial, mul_one] at hi'
      have hcomm := real_inner_comm (mgradient I (g i) x_bar) (WithLp.ofLp w).1
      linarith
  rw [polarCone_linearizationCone_eq_finset s_opt a] at he₀_polar
  obtain ⟨mu, hmu_nonneg, he₀_eq⟩ := he₀_polar
  have hsum_opt : ∑ k ∈ s_opt, mu k • a k =
      mu none • a none + ∑ i ∈ s, mu (some i) • a (some i) := by
    dsimp [s_opt]
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  rw [hsum_opt] at he₀_eq
  let lam₀ : ℝ := mu none
  let lam : ι → ℝ := fun i ↦ if i ∈ s then mu (some i) else 0
  have hlam₀_nonneg : 0 ≤ lam₀ := hmu_nonneg none (Finset.mem_insert_self none _)
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    dsimp [lam]
    split_ifs with hi
    · exact hmu_nonneg (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi))
    · exact le_rfl
  have hofLp_sum : ∀ (t : Finset ι) (g' : ι → W),
      WithLp.ofLp (∑ i ∈ t, g' i) = ∑ i ∈ t, WithLp.ofLp (g' i) := by
    intro t g'
    induction t using Finset.induction_on with
    | empty => rfl
    | @insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact congrArg (WithLp.ofLp (g' j) + ·) ih
  have he₀_pair : ((0 : TangentSpace I x_bar), (1 : ℝ)) =
      (lam₀ • mgradient I f x_bar + ∑ i ∈ s, mu (some i) • mgradient I (g i) x_bar,
        lam₀ + ∑ i ∈ s, mu (some i)) := by
    have h := congrArg WithLp.ofLp he₀_eq
    change ((0 : TangentSpace I x_bar), (1 : ℝ)) =
      (lam₀ • mgradient I f x_bar, lam₀ * (1 : ℝ)) +
        WithLp.ofLp (∑ i ∈ s, mu (some i) • a (some i)) at h
    rw [hofLp_sum] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, a] at h1 h2
    have h1' : (0 : TangentSpace I x_bar) =
        lam₀ • mgradient I f x_bar + ∑ i ∈ s, mu (some i) • mgradient I (g i) x_bar :=
      h1
    have h2' : (1 : ℝ) = lam₀ + ∑ i ∈ s, mu (some i) := by
      rw [h2, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact mul_one (mu (some c))
    exact Prod.ext h1' h2'
  have hcomp1 : (0 : TangentSpace I x_bar) =
      lam₀ • mgradient I f x_bar + ∑ i ∈ s, mu (some i) • mgradient I (g i) x_bar :=
    congrArg Prod.fst he₀_pair
  have hcomp2 : (1 : ℝ) = lam₀ + ∑ i ∈ s, mu (some i) :=
    congrArg Prod.snd he₀_pair
  have hsum_lam_grad : ∑ i : ι, lam i • mgradient I (g i) x_bar =
      ∑ i ∈ s, mu (some i) • mgradient I (g i) x_bar := by
    simp [lam, Finset.sum_ite_mem]
  have hsum_lam_real : ∑ i : ι, lam i = ∑ i ∈ s, mu (some i) := by
    simp [lam, Finset.sum_ite_mem]
  refine ⟨lam₀, lam, hlam₀_nonneg, hlam_nonneg, hx_bar, ?_, ?_, ?_⟩
  · intro i
    dsimp [lam]
    split_ifs with hi
    · have hgi0 : g i x_bar = 0 := (Finset.mem_filter.mp hi).2
      simp [hgi0]
    · simp
  · rw [hsum_lam_real]
    linarith
  · rw [hsum_lam_grad]
    exact hcomp1.symm

/-- **Karush–Kuhn–Tucker necessary optimality conditions for IEQMOP**:
let `x_bar ∈ S` be a local optimal solution of `min_{x ∈ S} f(x)` over
`S = {x : M | ∀ i, g i x ≤ 0}` with `[Fintype ι]`, where `f` and the active constraints `g i`
(`i ∈ activeConstraints g x_bar`) are differentiable at `x_bar`. Under the Abadie-type
constraint qualification `C_S(x_bar) ⊆ conv(T_S(x_bar))`
(`linearizationCone I g x_bar ⊆ convexHull ℝ (tangentCone I S x_bar)`), there exist
multipliers `lam : ι → ℝ` such that `lam i ≥ 0`, `g i x_bar ≤ 0`, `lam i * g i x_bar = 0`, and
`mgradient I f x_bar + ∑ i, lam i • mgradient I (g i) x_bar = 0`. -/
theorem kkt_of_isLocalMinOn_ieqmop {ι : Type*} [Fintype ι]
    {f : M → ℝ} {g : ι → M → ℝ} {x_bar : M}
    (hx_bar : x_bar ∈ {x : M | ∀ i, g i x ≤ 0})
    (hmin : IsLocalMinOn f {x : M | ∀ i, g i x ≤ 0} x_bar)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x_bar)
    (hCQ : linearizationCone I g x_bar ⊆
      convexHull ℝ (tangentCone I {x : M | ∀ i, g i x ≤ 0} x_bar)) :
    ∃ lam : ι → ℝ,
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, g i x_bar ≤ 0) ∧
      (∀ i, lam i * g i x_bar = 0) ∧
      mgradient I f x_bar + ∑ i, lam i • mgradient I (g i) x_bar = 0 := by
  classical
  let S : Set M := {x : M | ∀ i, g i x ≤ 0}
  have hneg_grad : -mgradient I f x_bar ∈ normalCone I S x_bar :=
    neg_mgradient_mem_normalCone_of_isLocalMinOn hx_bar hmin hf
  have hnorm_conv : normalCone I S x_bar = polarCone (convexHull ℝ (tangentCone I S x_bar)) :=
    (polarCone_convexHull (tangentCone I S x_bar)).symm
  have hneg_lin : -mgradient I f x_bar ∈ polarCone (linearizationCone I g x_bar) := by
    rw [hnorm_conv] at hneg_grad
    exact polarCone_anti hCQ hneg_grad
  rw [polarCone_linearizationCone_eq g x_bar] at hneg_lin
  obtain ⟨lam₀, hlam₀_nonneg, hneg_eq⟩ := hneg_lin
  let s : Finset ι := Finset.univ.filter (fun i ↦ g i x_bar = 0)
  let lam : ι → ℝ := fun i ↦ if i ∈ s then lam₀ i else 0
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    dsimp [lam]
    split_ifs with hi
    · exact hlam₀_nonneg i (Finset.mem_filter.mp hi).2
    · exact le_rfl
  have hsum_eq : ∑ i : ι, lam i • mgradient I (g i) x_bar =
      ∑ i ∈ s, lam₀ i • mgradient I (g i) x_bar := by
    simp [lam, Finset.sum_ite_mem]
  refine ⟨lam, hlam_nonneg, hx_bar, ?_, ?_⟩
  · intro i
    dsimp [lam]
    split_ifs with hi
    · have hgi0 : g i x_bar = 0 := (Finset.mem_filter.mp hi).2
      simp [hgi0]
    · simp
  · rw [hsum_eq, ← hneg_eq, add_neg_cancel]

end OptimalityMain

/-! ### Concrete Non-Vacuity Witness for KKT Optimality -/

section NonVacuityWitness

/-- Concrete non-degenerate constrained optimization problem on `Plane`
(`min_{x₀ ≥ 0} ((x₀ - 1)² + x₁²)` at `x_bar = (1, 0)`) witnessing that all hypotheses of
KKT optimality (`kkt_of_isLocalMinOn_ieqmop`) are jointly consistent and yield KKT multipliers. -/
theorem kkt_nonvacuity_witness_plane :
    let f : Plane → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
    let g : Fin 1 → Plane → ℝ := fun _ x ↦ -x 0
    let x_bar : Plane := EuclideanSpace.single 0 1
    let S : Set Plane := {x : Plane | ∀ i, g i x ≤ 0}
    x_bar ∈ S ∧
      IsLocalMinOn f S x_bar ∧
      MDifferentiableAt planeModel 𝓘(ℝ, ℝ) f x_bar ∧
      linearizationCone planeModel g x_bar ⊆ convexHull ℝ (tangentCone planeModel S x_bar) ∧
      ∃ lam : Fin 1 → ℝ,
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, g i x_bar ≤ 0) ∧
        (∀ i, lam i * g i x_bar = 0) ∧
        mgradient planeModel f x_bar + ∑ i, lam i • mgradient planeModel (g i) x_bar = 0 := by
  intro f g x_bar S
  have hx_bar : x_bar ∈ S := by
    intro i; fin_cases i
    dsimp [g, x_bar]
    simp
  have hmin : IsLocalMinOn f S x_bar :=
    eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun x _ ↦ by
      have hnonneg : 0 ≤ (x 0 - 1) ^ 2 + (x 1) ^ 2 := by positivity
      simpa [f, x_bar] using hnonneg)
  have h0_fd : HasFDerivAt (fun x : Plane ↦ x 0 - 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap x_bar :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const 1
  have h0_sq : HasFDerivAt (fun x : Plane ↦ (x 0 - 1) ^ 2) (0 : Plane →L[ℝ] ℝ) x_bar :=
    (h0_fd.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [x_bar])
  have h1_fd : HasFDerivAt (fun x : Plane ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap x_bar :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h1_sq : HasFDerivAt (fun x : Plane ↦ (x 1) ^ 2) (0 : Plane →L[ℝ] ℝ) x_bar :=
    (h1_fd.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [x_bar])
  have hf_fderiv : HasFDerivAt f (0 : Plane →L[ℝ] ℝ) x_bar := by
    have hsum := h0_sq.add h1_sq
    rw [add_zero] at hsum
    exact hsum
  have hf_mdiff : MDifferentiableAt planeModel 𝓘(ℝ, ℝ) f x_bar :=
    ((hasMFDerivAt_iff_hasFDerivAt (𝕜 := ℝ) (E := Plane) (E' := ℝ)).2
      hf_fderiv).mdifferentiableAt
  have hopen : IsOpen {z : Plane | 0 < z 0} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hsub : {z : Plane | 0 < z 0} ⊆ S := fun z hz i ↦ by
    fin_cases i; simp only [g, neg_nonpos]; exact hz.le
  have hx_bar_int : x_bar ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hopen.mem_nhds (by dsimp [x_bar]; simp)) hsub)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx_bar_int)
  obtain ⟨r₀, hr₀⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (convexityRadius_pos (I := planeModel) (M := Plane) x_bar)
  have hr₀_real : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀.2.1
  let ε : ℝ := min δ (r₀ / 2)
  have hε : 0 < ε := lt_min hδ_pos (half_pos hr₀_real)
  have hε_lt_r₀ : ε < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀_real)
  have hε_rad : ENNReal.ofReal ε < convexityRadius planeModel Plane x_bar :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).mpr hε_lt_r₀).trans hr₀.2.2
  have hball_sub : Metric.ball x_bar ε ⊆ S :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hδ_sub
  have htan_univ : tangentCone planeModel S x_bar = univ := by
    ext y
    refine ⟨fun _ ↦ mem_univ y, fun _ ↦ ?_⟩
    by_cases hy0 : y = 0
    · exact Or.inr hy0
    · refine Or.inl ⟨ε, hε, hε_rad, ?_, ε / 2, half_pos hε, half_lt_self hε, ?_⟩
      · rw [inter_eq_right.mpr hball_sub]
        exact isStronglyGeodesicConvex_ball_of_lt_convexityRadius hε hε_rad
      · apply interior_mono hball_sub
        rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, riemannianExp_model_space,
          dist_self_add_left, map_smul, norm_smul,
          Real.norm_of_nonneg (div_nonneg (half_pos hε).le (norm_nonneg y)),
          norm_tangentSpace_vectorSpace,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (by simpa using hy0))]
        exact half_lt_self hε
  have hCQ : linearizationCone planeModel g x_bar ⊆
      convexHull ℝ (tangentCone planeModel S x_bar) := by
    intro y _
    rw [htan_univ]
    exact subset_convexHull ℝ univ (mem_univ y)
  exact ⟨hx_bar, hmin, hf_mdiff, hCQ,
    kkt_of_isLocalMinOn_ieqmop hx_bar hmin hf_mdiff hCQ⟩

end NonVacuityWitness

end Papers.arxiv_2401_13316
