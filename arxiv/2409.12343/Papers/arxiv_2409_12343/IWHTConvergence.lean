module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12343.BregmanPrelims
public import Papers.arxiv_2409_12343.SparseProjection

import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Diagonal Smoothness, $D$-Stationarity, and Convergence of IWHT and CIWHT

This module formalizes Sections 4.1 and 4.2 (up to $s$-sparse coercivity) of Fatih Selim Aktaş and
Mustafa Çelebi Pınar, "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization"
(`arXiv:2409.12343`).

## Main declarations

- **Diagonal $H$-smoothness**:
  `Papers.arxiv_2409_12343.IsDiagSmooth`,
  `Papers.arxiv_2409_12343.isRelativelySmooth_half_diagQuad_iff`.
- **$D$-stationarity and gradient threshold characterization**:
  `Papers.arxiv_2409_12343.IsDStationary`,
  `Papers.arxiv_2409_12343.isDStationary_iff_isMinOn`,
  `Papers.arxiv_2409_12343.isDStationary_of_isBregmanStationary_half_diagQuad`,
  `Papers.arxiv_2409_12343.isDStationary_iff_gradient`,
  `Papers.arxiv_2409_12343.IsDStationary.gradient_eq_zero_of_lt`.
- **IWHT algorithm and subsequential convergence**:
  `Papers.arxiv_2409_12343.IsIwhtStep`, `Papers.arxiv_2409_12343.iwhtStep`,
  `Papers.arxiv_2409_12343.IsIwhtSeq`, `Papers.arxiv_2409_12343.iwhtSeq`,
  `Papers.arxiv_2409_12343.iwhtStep_sufficient_decrease`,
  `Papers.arxiv_2409_12343.iwht_sufficient_decrease`,
  `Papers.arxiv_2409_12343.iwht_antitone`,
  `Papers.arxiv_2409_12343.iwht_summable_and_tendsto`,
  `Papers.arxiv_2409_12343.iwht_min_stationarity_gap_rate`,
  `Papers.arxiv_2409_12343.iwht_subsequential_convergence`,
  `Papers.arxiv_2409_12343.isDStationary_of_subseq_iwhtStep`,
  `Papers.arxiv_2409_12343.isDStationary_of_iwht_limit_point`.
- **Cyclic IWHT (CIWHT) algorithm and limit-point stationarity**:
  `Papers.arxiv_2409_12343.IsCiwhtSeq`, `Papers.arxiv_2409_12343.ciwhtSeq`,
  `Papers.arxiv_2409_12343.isDStationary_of_ciwht_limit_point`.
- **Restricted strong convexity, full-sequence convergence, and $s$-sparse coercivity**:
  `Papers.arxiv_2409_12343.IsRestrictedStronglyConvex`,
  `Papers.arxiv_2409_12343.iwht_bddAbove_norm_of_rsc`,
  `Papers.arxiv_2409_12343.iwht_tendsto_of_rsc`,
  `Papers.arxiv_2409_12343.iwhtStep_obj_and_diagQuad_contraction`,
  `Papers.arxiv_2409_12343.iwht_subseq_obj_and_diagQuad_contraction`,
  `Papers.arxiv_2409_12343.iwht_tendsto_of_limit_point`,
  `Papers.arxiv_2409_12343.IsSparseCoercive`,
  `Papers.arxiv_2409_12343.iwht_bddAbove_norm_of_isSparseCoercive`,
  `Papers.arxiv_2409_12343.iwht_tendsto_of_isSparseCoercive`.

## Source correspondence

- Section 4: `IsDiagSmooth`,
  `isRelativelySmooth_half_diagQuad_iff`.
- Section 4, Definition 4.1 and Lemma 4.2: `IsDStationary`,
  `isDStationary_iff_isMinOn`, `isDStationary_of_isBregmanStationary_half_diagQuad`,
  `isDStationary_iff_gradient`, `IsDStationary.gradient_eq_zero_of_lt`.
- Section 4, Algorithm 1: `IsIwhtStep`, `iwhtStep`, `IsIwhtSeq`, `iwhtSeq`.
- Section 4.1, Lemma 4.3 and Lemma 4.4: `iwht_sufficient_decrease`, `iwht_antitone`,
  `iwht_summable_and_tendsto`, `iwht_min_stationarity_gap_rate`,
  `iwht_subsequential_convergence`, `isDStationary_of_subseq_iwhtStep`,
  `isDStationary_of_iwht_limit_point`.
- Section 4.1, Algorithm 2 and Theorem 4.5: `IsCiwhtSeq`, `ciwhtSeq`,
  `isDStationary_of_ciwht_limit_point`.
- Section 4.2, Definition 4.6, Proposition 4.7, Theorem 4.8, and
  `\label{eq:sparse_coercive}`: `IsRestrictedStronglyConvex`, `iwht_bddAbove_norm_of_rsc`,
  `iwht_tendsto_of_rsc`, `iwht_subseq_obj_and_diagQuad_contraction`,
  `iwht_tendsto_of_limit_point`, `IsSparseCoercive`,
  `iwht_bddAbove_norm_of_isSparseCoercive`, `iwht_tendsto_of_isSparseCoercive`.

## Formalization Notes

- In `main.tex` (proof of Lemma 4.2), the text writes "since $x_i$
  is positive" for $i \in I_1(x)$ (meaning $x_i \neq 0$) and omits absolute-value bars around
  $\nabla_j f(x)$ in one intermediate sentence; the stated characterization
  `(\ref{eq:D_stationary_point_characterization})` and `isDStationary_iff_gradient` use
  $|\nabla_j f(x)|$.
- In Theorem 4.5, the statement writes "$H_i$-stationary" for "$H_i$-smooth"
  (`IsDiagSmooth (hSeq m) f`); in Proposition 4.7, `(\ref{eq:rsc_convergence})` omits the $1/2$
  factor from Definition `(\ref{eq:restricted_strong_convexity})`; in Theorem 4.8, the standing
  convexity hypothesis on $f$ from Section 1 (`ConvexOn ℝ Set.univ f`) is used in the proof and
  made explicit in `iwht_tendsto_of_limit_point`.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2409_12343

/-! ### Private Helpers -/

private noncomputable def coordCLM' {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z : EuclideanSpace ℝ ι ↦ z i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      have h := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at h
      exact h.trans_eq (one_mul _).symm)

@[simp]
private lemma coordCLM'_apply {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℝ ι) :
    coordCLM' i z = z i :=
  rfl

private lemma contDiff_one_iff_diff_and_cont_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} :
    ContDiff ℝ 1 f ↔ Differentiable ℝ f ∧ Continuous (gradient f) := by
  rw [contDiff_one_iff_fderiv]
  refine and_congr_right fun _ ↦ ⟨fun h ↦
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp h, fun h ↦ ?_⟩
  rw [show fderiv ℝ f = fun x ↦ InnerProductSpace.toDual ℝ E (gradient f x) from
    funext fun _ ↦ toDual_gradient.symm]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp h

private lemma convexOn_univ_sum' {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (g : ι → E → ℝ) (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, g j x) = (fun x ↦ g i x) + (fun x ↦ ∑ j ∈ s, g j x)
      from funext fun x ↦ Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma antitone_le_of_mapClusterPt {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {f : α → ℝ} (hf : Continuous f) {x : ℕ → α}
    (hanti : Antitone (f ∘ x)) {xbar : α} (hxbar : MapClusterPt xbar atTop x) (k : ℕ) :
    f xbar ≤ f (x k) := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxbar.tendsto_subseq
  refine le_of_tendsto ((hf.tendsto xbar).comp hφ_lim) ?_
  rw [eventually_atTop]
  exact ⟨k, fun m hm ↦ hanti ((hφ_mono.id_le k).trans (hφ_mono.monotone hm))⟩

private lemma tendsto_of_antitone_of_mapClusterPt {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {f : α → ℝ} (hf : Continuous f) {x : ℕ → α}
    (hanti : Antitone (f ∘ x)) {xbar : α} (hxbar : MapClusterPt xbar atTop x) :
    Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar)) := by
  obtain ⟨φ, _, hφ_lim⟩ := hxbar.tendsto_subseq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ((hf.tendsto xbar).comp hφ_lim) ε hε
  refine ⟨φ M, fun k hk ↦ ?_⟩
  have hlow := antitone_le_of_mapClusterPt hf hanti hxbar k
  have hhigh : f (x k) ≤ f (x (φ M)) := hanti hk
  have hM0 : dist (f (x (φ M))) (f xbar) < ε := hM M le_rfl
  rw [Real.dist_eq] at hM0
  have hMlt : f (x (φ M)) < f xbar + ε := by linarith [(abs_lt.mp hM0).2]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

private lemma exists_mapClusterPt_of_bddAbove_norm {ι : Type*} [Fintype ι]
    {x : ℕ → EuclideanSpace ℝ ι} (hbdd : BddAbove (Set.range fun k ↦ ‖x k‖)) :
    ∃ xbar : EuclideanSpace ℝ ι, MapClusterPt xbar atTop x := by
  obtain ⟨R₀, hR₀⟩ := hbdd
  let R : ℝ := max R₀ 0
  have hball :
      Filter.map x atTop ≤ Filter.principal (Metric.closedBall (0 : EuclideanSpace ℝ ι) R) :=
    Filter.le_principal_iff.mpr <| Filter.eventually_map.mpr <| Eventually.of_forall fun k ↦ by
      rw [dist_zero_right]
      exact (hR₀ ⟨k, rfl⟩).trans (le_max_left R₀ 0)
  obtain ⟨xbar, _, hxbar⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_clusterPt hball
  exact ⟨xbar, hxbar⟩

/-! ### 1. Diagonal $H$-Smoothness -/

section DiagSmooth

variable {ι : Type*} [Fintype ι]

/-- A function `f : EuclideanSpace ℝ ι → ℝ` is `h`-diagonally smooth (`H`-smooth) if `f` is `C^1`
and `f y ≤ f x + ⟪∇f(x), y - x⟫_ℝ + (1 / 2) * ‖y - x‖_h²` for all `x, y`. -/
def IsDiagSmooth (h : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
    ∀ x y : EuclideanSpace ℝ ι,
      f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad h (y - x)

/-- Definitional unfolding of `IsDiagSmooth`. -/
theorem isDiagSmooth_def (h : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    IsDiagSmooth h f =
      (ContDiff ℝ 1 f ∧
        ∀ x y : EuclideanSpace ℝ ι,
          f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad h (y - x)) := rfl

/-- Characterization of `IsDiagSmooth`. -/
@[simp, grind =]
theorem isDiagSmooth_iff {h : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsDiagSmooth h f ↔
      ContDiff ℝ 1 f ∧
        ∀ x y : EuclideanSpace ℝ ι,
          f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad h (y - x) := Iff.rfl

/-- Continuous differentiability (`ContDiff ℝ 1`) of a diagonally smooth function. -/
theorem IsDiagSmooth.contDiff {h : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsDiagSmooth h f) : ContDiff ℝ 1 f := hf.1

/-- Global differentiability of a diagonally smooth function. -/
theorem IsDiagSmooth.differentiable {h : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsDiagSmooth h f) : Differentiable ℝ f := hf.1.differentiable one_ne_zero

/-- Quadratic descent inequality for a diagonally smooth function. -/
theorem IsDiagSmooth.descent {h : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsDiagSmooth h f) (x y : EuclideanSpace ℝ ι) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad h (y - x) := hf.2 x y

/-- Monotonicity of `IsDiagSmooth` under coordinatewise domination `h ≤ d`. -/
theorem IsDiagSmooth.mono {h d : ι → ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsDiagSmooth h f) (hhd : ∀ i : ι, h i ≤ d i) : IsDiagSmooth d f := by
  refine ⟨hf.contDiff, fun x y ↦ ?_⟩
  have hq : diagQuad h (y - x) ≤ diagQuad d (y - x) := by
    rw [diagQuad_def, diagQuad_def]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hhd i) (sq_nonneg ((y - x) i))
  linarith [hf.descent x y]

/-- Continuous differentiability of `z ↦ (1 / 2) * diagQuad h z`. -/
theorem contDiff_half_diagQuad (h : ι → ℝ) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ ι ↦ (1 / 2) * diagQuad h z) := by
  have heq : (fun z : EuclideanSpace ℝ ι ↦ (1 / 2) * diagQuad h z) =
      fun z ↦ ∑ i : ι, ((1 / 2) * h i * (coordCLM' i z) ^ 2) := by
    ext z
    rw [diagQuad_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [coordCLM'_apply]; ring
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((coordCLM' i).contDiff.pow 2)

/-- Bregman divergence generated by `z ↦ (1 / 2) * diagQuad h z`. -/
theorem bregmanDivergence_half_diagQuad (h : ι → ℝ) (y x : EuclideanSpace ℝ ι) :
    bregmanDivergence (fun z : EuclideanSpace ℝ ι ↦ (1 / 2) * diagQuad h z) y x =
      (1 / 2) * diagQuad h (y - x) := by
  let φi : ι → ℝ → ℝ := fun i t ↦ (1 / 2) * h i * t ^ 2
  have hφi_diff : ∀ i : ι, Differentiable ℝ (φi i) :=
    fun i _ ↦ (differentiableAt_pow 2).const_mul ((1 / 2) * h i)
  have heq : ∀ z : EuclideanSpace ℝ ι, (1 / 2) * diagQuad h z = ∑ i : ι, φi i (z i) := fun z ↦ by
    rw [diagQuad_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [φi]; ring
  rw [bregmanDivergence_separable_of_eq φi heq hφi_diff y x, diagQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : HasDerivAt (φi i) (h i * x i) (x i) := by
    convert (hasDerivAt_pow 2 (x i)).const_mul ((1 / 2) * h i) using 1
    ring
  rw [hd.hasFDerivAt.bregmanDivergence_eq (y i)]
  simp only [φi, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, PiLp.sub_apply]
  ring

private lemma convexOn_half_diagQuad {h : ι → ℝ} (hh : ∀ i : ι, 0 ≤ h i) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ ι ↦ (1 / 2) * diagQuad h z) := by
  have heq : (fun z : EuclideanSpace ℝ ι ↦ (1 / 2) * diagQuad h z) =
      fun z ↦ ∑ i : ι, ((1 / 2) * h i) • ((coordCLM' i).toLinearMap z ^ 2) := by
    ext z
    rw [diagQuad_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (1 / 2) * (h i * (z i) ^ 2) = ((1 / 2) * h i) * ((z i) ^ 2)
    ring
  rw [heq]
  refine convexOn_univ_sum' Finset.univ _ fun i _ ↦ ?_
  have hcomp := (Even.convexOn_pow (by decide : Even 2)).comp_linearMap (coordCLM' i).toLinearMap
  rw [Set.preimage_univ] at hcomp
  exact hcomp.smul (mul_nonneg (by norm_num) (hh i))

/-- For convex `f` and `∀ i, 0 < h i`, `1`-relative smoothness of `f` with respect to
`z ↦ (1 / 2) * diagQuad h z` is equivalent to `IsDiagSmooth h f`. -/
theorem isRelativelySmooth_half_diagQuad_iff {h : ι → ℝ} (hh : ∀ i : ι, 0 < h i)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsRelativelySmooth 1 (fun z ↦ (1 / 2) * diagQuad h z) f ↔ IsDiagSmooth h f := by
  let φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 / 2) * diagQuad h z
  have hφ_c1 : ContDiff ℝ 1 φ := contDiff_half_diagQuad h
  constructor
  · intro hrel
    have hsub_conv : ConvexOn ℝ Set.univ (fun z ↦ φ z - f z) := by
      simpa only [φ, one_mul] using hrel.convexOn
    have hdiff : Differentiable ℝ f := fun x ↦ by
      obtain ⟨g₁, hg₁⟩ := hf.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
      obtain ⟨g₂, hg₂⟩ := hsub_conv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
      let gφ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ h i * x i)
      have hφ_exp : ∀ y : EuclideanSpace ℝ ι,
          φ y - φ x - ⟪y - x, gφ⟫_ℝ = (1 / 2) * diagQuad h (y - x) := fun y ↦ by
        simp only [φ, diagQuad_def, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
          conj_trivial, gφ]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hcomb : ∀ y : EuclideanSpace ℝ ι,
          ⟪y - x, g₁ + g₂ - gφ⟫_ℝ ≤ (1 / 2) * diagQuad h (y - x) := fun y ↦ by
        rw [inner_sub_right, inner_add_right]
        linarith [hg₁ y (Set.mem_univ y), hg₂ y (Set.mem_univ y), hφ_exp y]
      let w : EuclideanSpace ℝ ι := g₁ + g₂ - gφ
      have hw_zero : w = 0 := by
        have hw_le : ∀ t : ℝ, 0 < t → ‖w‖ ^ 2 ≤ (t / 2) * diagQuad h w := fun t ht ↦ by
          have htest := hcomb (x + t • w)
          rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
            diagQuad_smul] at htest
          have hmul := mul_le_mul_of_nonneg_left htest (inv_nonneg.mpr ht.le)
          have hl : t⁻¹ * (t * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by field_simp [ht.ne']
          have hr : t⁻¹ * ((1 / 2) * (t ^ 2 * diagQuad h w)) = (t / 2) * diagQuad h w := by
            field_simp [ht.ne']
          linarith
        have hlim : Tendsto (fun t : ℝ ↦ (t / 2) * diagQuad h w) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun t : ℝ ↦ (t / 2) * diagQuad h w).tendsto
            0).mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w‖ ^ 2 ≤ (t / 2) * diagQuad h w := by
          filter_upwards [eventually_mem_nhdsWithin] with t ht
          exact hw_le t (Set.mem_Ioi.mp ht)
        exact norm_eq_zero.mp
          (sq_eq_zero_iff.mp (le_antisymm (ge_of_tendsto hlim hev) (sq_nonneg _)))
      have hg2_eq : g₂ = gφ - g₁ := by
        have hw0 : g₁ + g₂ - gφ = 0 := hw_zero
        rw [← sub_eq_zero.mp hw0]
        abel
      have habs : ∀ y : EuclideanSpace ℝ ι,
          |f y - f x - ⟪g₁, y - x⟫_ℝ| ≤ (1 / 2) * diagQuad h (y - x) := fun y ↦ by
        have h1 := hg₁ y (Set.mem_univ y)
        have h2 := hg₂ y (Set.mem_univ y)
        have h3 := hφ_exp y
        have hcomm : ⟪y - x, g₁⟫_ℝ = ⟪g₁, y - x⟫_ℝ := real_inner_comm _ _
        rw [hg2_eq, inner_sub_right] at h2
        rw [hcomm] at h1 h2
        exact abs_le.mpr ⟨by linarith [diagQuad_nonneg (fun i ↦ (hh i).le) (y - x)], by linarith⟩
      let Hsum : ℝ := ∑ i : ι, h i
      have hHpos : 0 < Hsum + 1 := by
        have : 0 ≤ Hsum := Finset.sum_nonneg fun i _ ↦ (hh i).le
        linarith
      have hquad_le : ∀ z : EuclideanSpace ℝ ι, diagQuad h z ≤ Hsum * ‖z‖ ^ 2 :=
        diagQuad_le_mul_norm_sq fun i ↦
          Finset.single_le_sum (fun j _ ↦ (hh j).le) (Finset.mem_univ i)
      refine HasFDerivAt.differentiableAt (f' := innerSL ℝ g₁) ?_
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
        (by positivity : 0 < (Hsum + 1)⁻¹ * (2 * c))] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 : |f (x + z) - f x - ⟪g₁, z⟫_ℝ| ≤ (1 / 2) * diagQuad h z := by
        simpa using habs (x + z)
      have h2 : (1 / 2) * diagQuad h z ≤ ((Hsum + 1) / 2) * ‖z‖ ^ 2 := by
        linarith [(hquad_le z).trans (mul_le_mul_of_nonneg_right (by linarith : Hsum ≤ Hsum + 1)
          (sq_nonneg _))]
      have h3 : ((Hsum + 1) / 2) * ‖z‖ ^ 2 ≤ c * ‖z‖ := by
        have hlt : ‖z‖ < (2 * c) / (Hsum + 1) := by simpa [div_eq_inv_mul] using hz
        have hmul : ((Hsum + 1) / 2) * ‖z‖ ≤ c := by linarith [(lt_div_iff₀' hHpos).mp hlt]
        calc ((Hsum + 1) / 2) * ‖z‖ ^ 2 = (((Hsum + 1) / 2) * ‖z‖) * ‖z‖ := by ring
          _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg z)
      simpa [Real.norm_eq_abs, innerSL_apply_apply] using h1.trans (h2.trans h3)
    have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_diff_and_cont_grad.mpr
      ⟨hdiff, continuous_of_convexOn_of_hasGradientAt hf fun x ↦ (hdiff x).hasGradientAt⟩
    refine ⟨hf_c1, fun x y ↦ ?_⟩
    have hdesc := (isRelativelySmooth_iff_bregman_descent zero_lt_one hφ_c1 hf_c1).mp hrel x y
    dsimp only [φ] at hdesc
    rw [bregmanDivergence_half_diagQuad] at hdesc
    linarith
  · intro hdiag
    rw [isRelativelySmooth_iff_bregman_descent zero_lt_one hφ_c1 hdiag.contDiff]
    intro x y
    dsimp only [φ]
    rw [bregmanDivergence_half_diagQuad]
    linarith [hdiag.descent x y]

end DiagSmooth

/-! ### 2. $D$-Stationarity and Gradient Threshold Characterization -/

section DStationary

variable {ι : Type*} [Fintype ι]

/-- A vector `x` is `d`-stationary (`D`-stationary) for `f` at sparsity level `s` if `x ∈ C_s`
and `D^{1/2} x ∈ \mathcal{P}_{C_s}(D^{1/2} x - D^{-1/2} ∇f(x))`. -/
def IsDStationary (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ sparseSet ι s ∧
    IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x))
      (diagScaleSqrt d x)

/-- Definitional unfolding of `IsDStationary`. -/
theorem isDStationary_def (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) :
    IsDStationary f d s x =
      (x ∈ sparseSet ι s ∧
        IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x))
          (diagScaleSqrt d x)) := rfl

/-- Characterization of `IsDStationary`. -/
@[simp, grind =]
theorem isDStationary_iff {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} :
    IsDStationary f d s x ↔
      x ∈ sparseSet ι s ∧
        IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x))
          (diagScaleSqrt d x) := Iff.rfl

/-- A `D`-stationary point belongs to `sparseSet ι s`. -/
theorem IsDStationary.mem_sparseSet {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hx : IsDStationary f d s x) : x ∈ sparseSet ι s := hx.1

/-- A `D`-stationary point satisfies `‖x‖_0 ≤ s`. -/
theorem IsDStationary.l0Norm_le {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hx : IsDStationary f d s x) :
    EuclideanSpace.l0Norm x ≤ s := hx.1

/-- Projection membership of a `D`-stationary point. -/
theorem IsDStationary.isSparseProj {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hx : IsDStationary f d s x) :
    IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x))
      (diagScaleSqrt d x) := hx.2

/-- Quadratic subproblem characterization of `D`-stationarity for positive weights `d > 0`. -/
theorem isDStationary_iff_isMinOn {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x : EuclideanSpace ℝ ι} :
    IsDStationary f d s x ↔
      x ∈ sparseSet ι s ∧
        IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x))
          (sparseSet ι s) x := by
  rw [isDStationary_iff]
  exact and_congr_right fun hx ↦ (IsMinOn.diagQuad_subproblem_iff_isSparseProj hd hx).symm

/-- Equivalence between `1`-Bregman stationarity with respect to `z ↦ (1 / 2) * diagQuad d z`
and `D`-stationarity for positive weights `d > 0`. -/
theorem isDStationary_iff_isBregmanStationary_half_diagQuad {f : EuclideanSpace ℝ ι → ℝ}
    {d : ι → ℝ} (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x : EuclideanSpace ℝ ι} :
    IsDStationary f d s x ↔
      IsBregmanStationary f (fun z ↦ (1 / 2) * diagQuad d z) 1 s x := by
  rw [isDStationary_iff_isMinOn hd, isBregmanStationary_iff]
  simp only [one_mul, bregmanDivergence_half_diagQuad]
  rfl

/-- `1`-Bregman stationarity with respect to `z ↦ (1 / 2) * diagQuad d z` implies
`D`-stationarity for positive weights `d > 0`. -/
theorem isDStationary_of_isBregmanStationary_half_diagQuad {f : EuclideanSpace ℝ ι → ℝ}
    {d : ι → ℝ} (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : IsBregmanStationary f (fun z ↦ (1 / 2) * diagQuad d z) 1 s x) :
    IsDStationary f d s x :=
  (isDStationary_iff_isBregmanStationary_half_diagQuad hd).mpr hx

/-- **First-order $D$-stationarity necessary condition**. -/
theorem isDStationary_of_isMinOn {f : EuclideanSpace ℝ ι → ℝ} {h d : ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i)
    (hhd : ∀ i : ι, h i ≤ d i) (hx : x ∈ sparseSet ι s)
    (hmin : IsMinOn f (sparseSet ι s) x) :
    IsDStationary f d s x := by
  rw [isDStationary_iff_isMinOn hd]
  refine ⟨hx, fun y hy ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  simp only [sub_self, inner_zero_right, diagQuad_zero, mul_zero, add_zero]
  have h1 : f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x) :=
    (hf.mono hhd).descent x y
  have h2 : f x ≤ f y := hmin hy
  linarith

/-- **Gradient characterization of $D$-stationarity**: for `0 < s`, `∀ i, 0 < d i`, and
`x ∈ sparseSet ι s`, `IsDStationary f d s x` iff `∇_i f(x) = 0` on `I_1(x)` and
`|∇_j f(x)| ≤ √(d_j) M_s(D^{1/2} x)` on `I_0(x)`. -/
theorem isDStationary_iff_gradient {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x : EuclideanSpace ℝ ι} (hs : 0 < s) (hd : ∀ i : ι, 0 < d i)
    (hx : x ∈ sparseSet ι s) :
    IsDStationary f d s x ↔
      (∀ i ∈ activeSupport x, gradient f x i = 0) ∧
        (∀ j ∈ zeroSupport x,
          |gradient f x j| ≤ Real.sqrt (d j) * sLargestAbs s (diagScaleSqrt d x)) := by
  rw [isDStationary_iff, and_iff_right hx,
    isSparseProj_self_iff hs ((mem_sparseSet_diagScaleSqrt_iff hd s x).mpr hx),
    activeSupport_diagScaleSqrt hd x, zeroSupport_diagScaleSqrt hd x]
  refine and_congr (forall₂_congr fun i _ ↦ ?_) (forall₂_congr fun j hj ↦ ?_)
  · have hsq : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
    simp only [PiLp.sub_apply, diagScaleSqrt_apply, diagScaleInvSqrt_apply]
    exact ⟨fun heq ↦ (div_eq_zero_iff.mp (by linarith)).resolve_right hsq, fun h0 ↦ by simp [h0]⟩
  · have hsq_pos : 0 < Real.sqrt (d j) := Real.sqrt_pos.mpr (hd j)
    have hxj : x j = 0 := mem_zeroSupport_iff.mp hj
    simp only [PiLp.sub_apply, diagScaleSqrt_apply, diagScaleInvSqrt_apply, hxj, mul_zero,
      zero_sub, abs_neg, abs_div, abs_of_pos hsq_pos]
    rw [div_le_iff₀ hsq_pos, mul_comm]

/-- At a strictly sub-sparse `D`-stationary point (`‖x‖_0 < s`, `0 < s`), `∇f(x) = 0`. -/
theorem IsDStationary.gradient_eq_zero_of_lt {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    {s : ℕ} {x : EuclideanSpace ℝ ι} (hs : 0 < s) (hd : ∀ i : ι, 0 < d i)
    (hx : IsDStationary f d s x) (hlt : EuclideanSpace.l0Norm x < s) :
    gradient f x = 0 := by
  obtain ⟨hact, hzero⟩ := (isDStationary_iff_gradient hs hd hx.mem_sparseSet).mp hx
  have hM : sLargestAbs s (diagScaleSqrt d x) = 0 :=
    sLargestAbs_eq_zero_of_l0Norm_lt hs (by rwa [l0Norm_diagScaleSqrt hd x])
  ext i
  by_cases hi : i ∈ activeSupport x
  · exact hact i hi
  · exact abs_nonpos_iff.mp (by simpa [hM] using hzero i (notMem_activeSupport_iff.mp hi))

end DStationary

/-! ### 3. IWHT Algorithm and Subsequential Convergence -/

section IWHT

variable {ι : Type*} [Fintype ι]

/-- Relational IWHT step predicate `IsIwhtStep f d s x xNext`. -/
def IsIwhtStep (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x xNext : EuclideanSpace ℝ ι) : Prop :=
  ∃ z : EuclideanSpace ℝ ι,
    IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x)) z ∧
      xNext = diagScaleInvSqrt d z

/-- Definitional unfolding of `IsIwhtStep`. -/
theorem isIwhtStep_def (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x xNext : EuclideanSpace ℝ ι) :
    IsIwhtStep f d s x xNext =
      (∃ z : EuclideanSpace ℝ ι,
        IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x)) z ∧
          xNext = diagScaleInvSqrt d z) := rfl

/-- Characterization of `IsIwhtStep`. -/
@[simp, grind =]
theorem isIwhtStep_iff {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x xNext : EuclideanSpace ℝ ι} :
    IsIwhtStep f d s x xNext ↔
      ∃ z : EuclideanSpace ℝ ι,
        IsSparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x)) z ∧
          xNext = diagScaleInvSqrt d z := Iff.rfl

/-- The output of an IWHT step belongs to `sparseSet ι s` when `d > 0`. -/
theorem IsIwhtStep.mem_sparseSet {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x xNext : EuclideanSpace ℝ ι}
    (hstep : IsIwhtStep f d s x xNext) : xNext ∈ sparseSet ι s := by
  obtain ⟨z, hz, rfl⟩ := hstep
  exact (mem_sparseSet_diagScaleInvSqrt_iff hd s z).mpr hz.1

/-- Canonical single-step IWHT operator using `sparseProj`. -/
noncomputable def iwhtStep (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  diagScaleInvSqrt d (sparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x)))

/-- Definitional unfolding of `iwhtStep`. -/
theorem iwhtStep_def (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) :
    iwhtStep f d s x =
      diagScaleInvSqrt d
        (sparseProj s (diagScaleSqrt d x - diagScaleInvSqrt d (gradient f x))) := rfl

/-- `iwhtStep f d s x` satisfies `IsIwhtStep f d s x`. -/
theorem isIwhtStep_iwhtStep (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) : IsIwhtStep f d s x (iwhtStep f d s x) :=
  ⟨_, isSparseProj_sparseProj _ _, rfl⟩

/-- `iwhtStep f d s x` always lies in `sparseSet ι s` when `d > 0`. -/
theorem iwhtStep_mem_sparseSet {d : ι → ℝ} (hd : ∀ i : ι, 0 < d i)
    (f : EuclideanSpace ℝ ι → ℝ) (s : ℕ) (x : EuclideanSpace ℝ ι) :
    iwhtStep f d s x ∈ sparseSet ι s :=
  (isIwhtStep_iwhtStep f d s x).mem_sparseSet hd

/-- Variational subproblem equivalence for an IWHT step when `d > 0`. -/
theorem isIwhtStep_iff_isMinOn {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x xNext : EuclideanSpace ℝ ι} :
    IsIwhtStep f d s x xNext ↔
      xNext ∈ sparseSet ι s ∧
        IsMinOn (fun y ↦ ⟪gradient f x, y - x⟫_ℝ + (1 / 2) * diagQuad d (y - x))
          (sparseSet ι s) xNext := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (isSparseProj_iff_isMinOn_diagQuad_subproblem hd s (gradient f x) x z).mp hz
  · intro hmin
    exact ⟨diagScaleSqrt d xNext,
      (isMinOn_diagQuad_subproblem_iff_isSparseProj hd s (gradient f x) x xNext).mp hmin,
      (diagScaleInvSqrt_diagScaleSqrt hd xNext).symm⟩

/-- A fixed point of `IsIwhtStep f d s` is `D`-stationary when `d > 0`. -/
theorem IsDStationary.of_isIwhtStep_self {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : IsIwhtStep f d s x x) : IsDStationary f d s x :=
  (isDStationary_iff_isMinOn hd).mpr ((isIwhtStep_iff_isMinOn hd).mp hx)

/-- Any fixed point `iwhtStep f d s x = x` is `D`-stationary when `d > 0`. -/
theorem IsDStationary.of_iwhtStep_eq {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : iwhtStep f d s x = x) : IsDStationary f d s x :=
  IsDStationary.of_isIwhtStep_self hd (by simpa only [hx] using isIwhtStep_iwhtStep f d s x)

/-- Sequence predicate for Iterative Weighted Hard Thresholding (IWHT). -/
def IsIwhtSeq (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 ∈ sparseSet ι s ∧ ∀ k : ℕ, IsIwhtStep f d s (x k) (x (k + 1))

/-- Definitional unfolding of `IsIwhtSeq`. -/
theorem isIwhtSeq_def (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : ℕ → EuclideanSpace ℝ ι) :
    IsIwhtSeq f d s x =
      (x 0 ∈ sparseSet ι s ∧ ∀ k : ℕ, IsIwhtStep f d s (x k) (x (k + 1))) := rfl

/-- Characterization of `IsIwhtSeq`. -/
@[simp, grind =]
theorem isIwhtSeq_iff {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} :
    IsIwhtSeq f d s x ↔
      x 0 ∈ sparseSet ι s ∧ ∀ k : ℕ, IsIwhtStep f d s (x k) (x (k + 1)) := Iff.rfl

/-- Every iterate of an IWHT sequence lies in `sparseSet ι s` when `d > 0`. -/
theorem IsIwhtSeq.mem_sparseSet {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ}
    (hd : ∀ i : ι, 0 < d i) {s : ℕ} {x : ℕ → EuclideanSpace ℝ ι}
    (hx : IsIwhtSeq f d s x) (k : ℕ) : x k ∈ sparseSet ι s := by
  cases k with
  | zero => exact hx.1
  | succ k => exact (hx.2 k).mem_sparseSet hd

/-- Canonical IWHT sequence starting from `x₀`. -/
noncomputable def iwhtSeq (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | k + 1 => iwhtStep f d s (iwhtSeq f d s x₀ k)

/-- Initial iterate of `iwhtSeq`. -/
@[simp]
theorem iwhtSeq_zero (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) : iwhtSeq f d s x₀ 0 = x₀ := rfl

/-- Recursive step of `iwhtSeq`. -/
@[simp]
theorem iwhtSeq_succ (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    iwhtSeq f d s x₀ (k + 1) = iwhtStep f d s (iwhtSeq f d s x₀ k) := rfl

/-- `iwhtSeq f d s x₀` is an `IsIwhtSeq` whenever `x₀ ∈ sparseSet ι s`. -/
theorem isIwhtSeq_iwhtSeq (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ sparseSet ι s) :
    IsIwhtSeq f d s (iwhtSeq f d s x₀) :=
  ⟨hx₀, fun k ↦ isIwhtStep_iwhtStep f d s (iwhtSeq f d s x₀ k)⟩

/-- **One-step sufficient decrease for IWHT**. -/
theorem iwhtStep_sufficient_decrease {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x xNext : EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i)
    (hx : x ∈ sparseSet ι s) (hstep : IsIwhtStep f d s x xNext) :
    f xNext ≤ f x - (1 / 2) * diagQuad (fun i ↦ d i - h i) (xNext - x) := by
  have hdesc := hf.descent x xNext
  have hmin := ((isIwhtStep_iff_isMinOn hd).mp hstep).2 hx
  dsimp only [Set.mem_ofPred_eq] at hmin
  simp only [sub_self, inner_zero_right, diagQuad_zero, mul_zero, add_zero] at hmin
  have hquad_split : diagQuad h (xNext - x) + diagQuad (fun i ↦ d i - h i) (xNext - x) =
      diagQuad d (xNext - x) := by
    rw [diagQuad_def, diagQuad_def, diagQuad_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Sufficient decrease along IWHT iterates**. -/
theorem iwht_sufficient_decrease {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i)
    (hx : IsIwhtSeq f d s x) (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) - (1 / 2) * diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k) :=
  iwhtStep_sufficient_decrease hf hd (hx.mem_sparseSet hd k) (hx.2 k)

/-- **Monotone objective decrease along IWHT iterates**. -/
theorem iwht_antitone {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i)
    (hhd : ∀ i : ι, h i < d i) (hx : IsIwhtSeq f d s x) :
    Antitone (f ∘ x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  change f (x (k + 1)) ≤ f (x k)
  have hnn := diagQuad_nonneg (fun i ↦ sub_nonneg.mpr (hhd i).le) (x (k + 1) - x k)
  linarith [iwht_sufficient_decrease hf hd hx k]

private lemma iwht_partial_sum_le {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hx : IsIwhtSeq f d s x) (N : ℕ) :
    ∑ k ∈ Finset.range N, diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k) ≤
      2 * (f (x 0) - f (x N)) := by
  calc ∑ k ∈ Finset.range N, diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)
      ≤ ∑ k ∈ Finset.range N, (2 * f (x k) - 2 * f (x (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ by linarith [iwht_sufficient_decrease hf hd hx k]
    _ = 2 * f (x 0) - 2 * f (x N) := by
        simpa using (Finset.sum_range_sub' (fun k ↦ 2 * f (x k)) N)
    _ = 2 * (f (x 0) - f (x N)) := by ring

private lemma iwht_summable_and_tendsto_of_bddBelow {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hB : ∀ k : ℕ, B ≤ f (x k)) :
    Summable (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ∧
      Tendsto (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have ha_nn : ∀ k : ℕ, 0 ≤ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k) :=
    fun k ↦ diagQuad_nonneg (fun i ↦ sub_nonneg.mpr (hhd i).le) _
  have ha_sum : Summable (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) :=
    summable_of_sum_range_le (c := 2 * (f (x 0) - B)) ha_nn fun N ↦ by
      linarith [iwht_partial_sum_le hf hd hx N, hB N]
  have ha_tend := ha_sum.tendsto_atTop_zero
  have hnorm_tend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    by_cases hne : Nonempty ι
    · let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d i - h i)
      have hsq_tend : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun k ↦ norm_sq_le_diagQuad_of_pos (fun i ↦ sub_pos.mpr (hhd i)) _)
          (by simpa using ha_tend.const_mul cMin⁻¹)
      have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖x (k + 1) - x k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    · rw [not_nonempty_iff] at hne
      rw [show (fun k ↦ ‖x (k + 1) - x k‖) = fun _ ↦ (0 : ℝ) from
        funext fun k ↦ by rw [Subsingleton.elim (x (k + 1) - x k) 0, norm_zero]]
      exact tendsto_const_nhds
  exact ⟨ha_sum, ha_tend, hnorm_tend⟩

/-- **Summability and vanishing of consecutive IWHT step norms**. -/
theorem iwht_summable_and_tendsto {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hB : ∀ y ∈ sparseSet ι s, B ≤ f y) :
    Summable (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ∧
      Tendsto (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
  iwht_summable_and_tendsto_of_bddBelow hf hd hhd hx fun k ↦ hB (x k) (hx.mem_sparseSet hd k)

/-- **Sublinear `O(1/n)` minimum stationarity gap rate for IWHT**. -/
theorem iwht_min_stationarity_gap_rate {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hB : ∀ y ∈ sparseSet ι s, B ≤ f y) (n : ℕ) :
    0 ≤ (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ∧
      (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
          (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ≤
        2 * (f (x 0) - B) / (n + 1) := by
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hnn : 0 ≤ (Finset.range (n + 1)).inf' hne
      (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) :=
    Finset.le_inf' hne _ fun k _ ↦ diagQuad_nonneg (fun i ↦ sub_nonneg.mpr (hhd i).le) _
  have hmul : ((n : ℝ) + 1) *
      (Finset.range (n + 1)).inf' hne
        (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ≤
      ∑ k ∈ Finset.range (n + 1), diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k) := by
    calc ((n : ℝ) + 1) *
          (Finset.range (n + 1)).inf' hne
            (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k))
        = ∑ _k ∈ Finset.range (n + 1),
            (Finset.range (n + 1)).inf' hne
              (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (n + 1), diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k) :=
          Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
  have hpart := iwht_partial_sum_le hf hd hx (n + 1)
  have hBn : B ≤ f (x (n + 1)) := hB (x (n + 1)) (hx.mem_sparseSet hd (n + 1))
  refine ⟨hnn, ?_⟩
  rw [le_div_iff₀' (Nat.cast_add_one_pos n)]
  linarith

/-- **Subsequential convergence properties of IWHT**. -/
theorem iwht_subsequential_convergence {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι} {B : ℝ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hB : ∀ y ∈ sparseSet ι s, B ≤ f y) :
    (∀ k : ℕ, f (x (k + 1)) ≤
        f (x k) - (1 / 2) * diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ∧
      Antitone (f ∘ x) ∧
      Summable (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ∧
      Tendsto (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
      (∀ n : ℕ, (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
          (fun k ↦ diagQuad (fun i ↦ d i - h i) (x (k + 1) - x k)) ≤
        2 * (f (x 0) - B) / (n + 1)) := by
  obtain ⟨hsum, htend1, htend2⟩ := iwht_summable_and_tendsto hf hd hhd hx hB
  exact ⟨iwht_sufficient_decrease hf hd hx, iwht_antitone hf hd hhd hx, hsum, htend1, htend2,
    fun n ↦ (iwht_min_stationarity_gap_rate hf hd hhd hx hB n).2⟩

private lemma continuous_diagQuad (d : ι → ℝ) :
    Continuous (diagQuad d : EuclideanSpace ℝ ι → ℝ) := by
  rw [show (diagQuad d : EuclideanSpace ℝ ι → ℝ) = fun z ↦ ∑ i : ι, d i * (z i) ^ 2 from
    funext (diagQuad_def d)]
  fun_prop

/-- **Limit-point $D$-stationarity for general IWHT step sequences**. -/
theorem isDStationary_of_subseq_iwhtStep {f : EuclideanSpace ℝ ι → ℝ} {d : ι → ℝ} {s : ℕ}
    {u uNext : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hf : ContDiff ℝ 1 f) (hd : ∀ i : ι, 0 < d i) (hu : Tendsto u atTop (𝓝 xbar))
    (hdiff : Tendsto (fun k ↦ uNext k - u k) atTop (𝓝 0))
    (hstep : ∀ k : ℕ, IsIwhtStep f d s (u k) (uNext k)) :
    IsDStationary f d s xbar := by
  have huNext : Tendsto uNext atTop (𝓝 xbar) := by simpa [add_sub_cancel] using hu.add hdiff
  have hxbar_mem : xbar ∈ sparseSet ι s :=
    (isClosed_sparseSet ι s).mem_of_tendsto huNext
      (Eventually.of_forall fun k ↦ (hstep k).mem_sparseSet hd)
  rw [isDStationary_iff_isMinOn hd]
  refine ⟨hxbar_mem, fun y hy ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  simp only [sub_self, inner_zero_right, diagQuad_zero, mul_zero, add_zero]
  have hgrad_cont : Continuous (gradient f) := (contDiff_one_iff_diff_and_cont_grad.mp hf).2
  have hlhs : Tendsto (fun k ↦ ⟪gradient f (u k), uNext k - u k⟫_ℝ +
      (1 / 2) * diagQuad d (uNext k - u k)) atTop (𝓝 0) := by
    simpa using ((hgrad_cont.continuousAt.tendsto.comp hu).inner hdiff).add
      (tendsto_const_nhds.mul ((continuous_diagQuad d).continuousAt.tendsto.comp hdiff))
  have hrhs : Tendsto (fun k ↦ ⟪gradient f (u k), y - u k⟫_ℝ +
      (1 / 2) * diagQuad d (y - u k)) atTop
      (𝓝 (⟪gradient f xbar, y - xbar⟫_ℝ + (1 / 2) * diagQuad d (y - xbar))) :=
    ((hgrad_cont.continuousAt.tendsto.comp hu).inner (tendsto_const_nhds.sub hu)).add
      (tendsto_const_nhds.mul
        ((continuous_diagQuad d).continuousAt.tendsto.comp (tendsto_const_nhds.sub hu)))
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun k ↦ ((isIwhtStep_iff_isMinOn hd).mp (hstep k)).2 hy)

/-- **Limit-point $D$-stationarity for IWHT**. -/
theorem isDStationary_of_iwht_limit_point {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {xbar : EuclideanSpace ℝ ι} (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i)
    (hhd : ∀ i : ι, h i < d i) (hx : IsIwhtSeq f d s x)
    (hxbar : MapClusterPt xbar atTop x) :
    IsDStationary f d s xbar := by
  have hbdd := antitone_le_of_mapClusterPt hf.contDiff.continuous (iwht_antitone hf hd hhd hx) hxbar
  have hstep_tend := (iwht_summable_and_tendsto_of_bddBelow hf hd hhd hx hbdd).2.2
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxbar.tendsto_subseq
  have hdiff_tend : Tendsto (fun k ↦ x (φ k + 1) - x (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hstep_tend.comp hφ_mono.tendsto_atTop
  exact isDStationary_of_subseq_iwhtStep hf.contDiff hd hφ_lim hdiff_tend (fun k ↦ hx.2 (φ k))

end IWHT

/-! ### 4. Cyclic IWHT (CIWHT) and Limit-Point Stationarity -/

section CIWHT

variable {ι : Type*} [Fintype ι]

/-- Sequence predicate for Cyclic Iterative Weighted Hard Thresholding (CIWHT). -/
def IsCiwhtSeq {P : ℕ} (hP : 0 < P) (f : EuclideanSpace ℝ ι → ℝ)
    (dSeq : Fin P → ι → ℝ) (s : ℕ) (x : ℕ → EuclideanSpace ℝ ι) : Prop :=
  x 0 ∈ sparseSet ι s ∧
    ∀ t : ℕ, IsIwhtStep f (dSeq ⟨t % P, Nat.mod_lt t hP⟩) s (x t) (x (t + 1))

/-- Definitional unfolding of `IsCiwhtSeq`. -/
theorem isCiwhtSeq_def {P : ℕ} (hP : 0 < P) (f : EuclideanSpace ℝ ι → ℝ)
    (dSeq : Fin P → ι → ℝ) (s : ℕ) (x : ℕ → EuclideanSpace ℝ ι) :
    IsCiwhtSeq hP f dSeq s x =
      (x 0 ∈ sparseSet ι s ∧
        ∀ t : ℕ, IsIwhtStep f (dSeq ⟨t % P, Nat.mod_lt t hP⟩) s (x t) (x (t + 1))) := rfl

/-- Characterization of `IsCiwhtSeq`. -/
@[simp, grind =]
theorem isCiwhtSeq_iff {P : ℕ} (hP : 0 < P) {f : EuclideanSpace ℝ ι → ℝ}
    {dSeq : Fin P → ι → ℝ} {s : ℕ} {x : ℕ → EuclideanSpace ℝ ι} :
    IsCiwhtSeq hP f dSeq s x ↔
      x 0 ∈ sparseSet ι s ∧
        ∀ t : ℕ, IsIwhtStep f (dSeq ⟨t % P, Nat.mod_lt t hP⟩) s (x t) (x (t + 1)) := Iff.rfl

/-- Every iterate of a CIWHT sequence belongs to `sparseSet ι s` when `dSeq > 0`. -/
theorem IsCiwhtSeq.mem_sparseSet {P : ℕ} {hP : 0 < P} {f : EuclideanSpace ℝ ι → ℝ}
    {dSeq : Fin P → ι → ℝ} (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i) {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} (hx : IsCiwhtSeq hP f dSeq s x) (t : ℕ) :
    x t ∈ sparseSet ι s := by
  cases t with
  | zero => exact hx.1
  | succ t => exact (hx.2 t).mem_sparseSet (hd _)

/-- Canonical CIWHT sequence starting from `x₀`. -/
noncomputable def ciwhtSeq {P : ℕ} (hP : 0 < P) (f : EuclideanSpace ℝ ι → ℝ)
    (dSeq : Fin P → ι → ℝ) (s : ℕ) (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | t + 1 => iwhtStep f (dSeq ⟨t % P, Nat.mod_lt t hP⟩) s (ciwhtSeq hP f dSeq s x₀ t)

/-- Initial iterate of `ciwhtSeq`. -/
@[simp]
theorem ciwhtSeq_zero {P : ℕ} (hP : 0 < P) (f : EuclideanSpace ℝ ι → ℝ)
    (dSeq : Fin P → ι → ℝ) (s : ℕ) (x₀ : EuclideanSpace ℝ ι) :
    ciwhtSeq hP f dSeq s x₀ 0 = x₀ := rfl

/-- Recursive step of `ciwhtSeq`. -/
@[simp]
theorem ciwhtSeq_succ {P : ℕ} (hP : 0 < P) (f : EuclideanSpace ℝ ι → ℝ)
    (dSeq : Fin P → ι → ℝ) (s : ℕ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    ciwhtSeq hP f dSeq s x₀ (t + 1) =
      iwhtStep f (dSeq ⟨t % P, Nat.mod_lt t hP⟩) s (ciwhtSeq hP f dSeq s x₀ t) := rfl

/-- `ciwhtSeq hP f dSeq s x₀` is an `IsCiwhtSeq` whenever `x₀ ∈ sparseSet ι s`. -/
theorem isCiwhtSeq_ciwhtSeq {P : ℕ} (hP : 0 < P) (f : EuclideanSpace ℝ ι → ℝ)
    (dSeq : Fin P → ι → ℝ) (s : ℕ) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ sparseSet ι s) :
    IsCiwhtSeq hP f dSeq s (ciwhtSeq hP f dSeq s x₀) :=
  ⟨hx₀, fun t ↦ isIwhtStep_iwhtStep f _ s (ciwhtSeq hP f dSeq s x₀ t)⟩

/-- **Limit-point $D$-stationarity for CIWHT**. -/
theorem isDStationary_of_ciwht_limit_point {P : ℕ} (hP : 0 < P)
    {f : EuclideanSpace ℝ ι → ℝ} {hSeq dSeq : Fin P → ι → ℝ} {s : ℕ}
    {x : ℕ → EuclideanSpace ℝ ι} {xbar : EuclideanSpace ℝ ι}
    (hf : ∀ m : Fin P, IsDiagSmooth (hSeq m) f)
    (hd : ∀ (m : Fin P) (i : ι), 0 < dSeq m i)
    (hhd : ∀ (m : Fin P) (i : ι), hSeq m i < dSeq m i)
    (hx : IsCiwhtSeq hP f dSeq s x) (hxbar : MapClusterPt xbar atTop x) :
    ∀ m : Fin P, IsDStationary f (dSeq m) s xbar := by
  let m₀ : Fin P := ⟨0, hP⟩
  have hf_c1 : ContDiff ℝ 1 f := (hf m₀).contDiff
  have hdec : ∀ t : ℕ, f (x (t + 1)) ≤ f (x t) - (1 / 2) *
      diagQuad (fun i ↦ dSeq ⟨t % P, Nat.mod_lt t hP⟩ i - hSeq ⟨t % P, Nat.mod_lt t hP⟩ i)
        (x (t + 1) - x t) :=
    fun t ↦ iwhtStep_sufficient_decrease (hf _) (hd _) (hx.mem_sparseSet hd t) (hx.2 t)
  have hanti : Antitone (f ∘ x) := antitone_nat_of_succ_le fun t ↦ by
    change f (x (t + 1)) ≤ f (x t)
    linarith [hdec t, diagQuad_nonneg
      (fun i ↦ sub_nonneg.mpr (hhd ⟨t % P, Nat.mod_lt t hP⟩ i).le) (x (t + 1) - x t)]
  have hbdd := antitone_le_of_mapClusterPt hf_c1.continuous hanti hxbar
  have hstep_tend : Tendsto (fun t ↦ ‖x (t + 1) - x t‖) atTop (𝓝 0) := by
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      let S : Finset (Fin P × ι) := Finset.univ ×ˢ Finset.univ
      have hS_ne : S.Nonempty :=
        ⟨(m₀, i₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      let cMin : ℝ := S.inf' hS_ne (fun p ↦ dSeq p.1 p.2 - hSeq p.1 p.2)
      have hcMin_pos : 0 < cMin :=
        (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ sub_pos.mpr (hhd p.1 p.2)
      have hsq_le : ∀ t : ℕ,
          ‖x (t + 1) - x t‖ ^ 2 ≤ 2 * cMin⁻¹ * (f (x t) - f (x (t + 1))) := fun t ↦ by
        let mt : Fin P := ⟨t % P, Nat.mod_lt t hP⟩
        have h1 := norm_sq_le_mul_diagQuad hcMin_pos
          (fun i ↦ Finset.inf'_le (fun p : Fin P × ι ↦ dSeq p.1 p.2 - hSeq p.1 p.2)
            (Finset.mem_product.mpr ⟨Finset.mem_univ mt, Finset.mem_univ i⟩ : (mt, i) ∈ S))
          (x (t + 1) - x t)
        have h2 : diagQuad (fun i ↦ dSeq mt i - hSeq mt i) (x (t + 1) - x t) ≤
            2 * (f (x t) - f (x (t + 1))) := by linarith [hdec t]
        linarith [mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcMin_pos.le)]
      have hsum := summable_of_sum_range_le (c := 2 * cMin⁻¹ * (f (x 0) - f xbar))
        (fun _ ↦ sq_nonneg _) fun N ↦ by
          have h1 : ∑ t ∈ Finset.range N, ‖x (t + 1) - x t‖ ^ 2 ≤
              2 * cMin⁻¹ * (f (x 0) - f (x N)) := by
            calc ∑ t ∈ Finset.range N, ‖x (t + 1) - x t‖ ^ 2
                ≤ ∑ t ∈ Finset.range N, (2 * cMin⁻¹ * f (x t) - 2 * cMin⁻¹ * f (x (t + 1))) :=
                  Finset.sum_le_sum fun t _ ↦ by linarith [hsq_le t]
              _ = 2 * cMin⁻¹ * (f (x 0) - f (x N)) := by
                  simpa [mul_sub] using (Finset.sum_range_sub' (fun t ↦ 2 * cMin⁻¹ * f (x t)) N)
          exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hbdd N) _) (by positivity))
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsum.tendsto_atTop_zero
    · rw [not_nonempty_iff] at hne
      rw [show (fun t ↦ ‖x (t + 1) - x t‖) = fun _ ↦ (0 : ℝ) from
        funext fun t ↦ by rw [Subsingleton.elim (x (t + 1) - x t) 0, norm_zero]]
      exact tendsto_const_nhds
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxbar.tendsto_subseq
  intro m
  let r : ℕ → ℕ := fun k ↦ (m.val + P - φ k % P) % P
  let t : ℕ → ℕ := fun k ↦ φ k + r k
  have ht_mod : ∀ k : ℕ, t k % P = m.val := fun k ↦ by
    have hmod_lt : φ k % P < P := Nat.mod_lt (φ k) hP
    have hsub_add : φ k % P + (m.val + P - φ k % P) = m.val + P := by omega
    have hsum : φ k + (m.val + P - φ k % P) = m.val + P * (φ k / P + 1) := by
      have hdiv := (Nat.div_add_mod (φ k) P).symm
      nlinarith
    dsimp only [t, r]
    rw [Nat.add_mod_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]
  have ht_tend_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hφ_mono.id_le k).trans (Nat.le_add_right _ _)) tendsto_id
  have hshift_tend : Tendsto (fun k ↦ x (t k) - x (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hPr_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_tend (ε / (P : ℝ)) (div_pos hε hPr_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    have htel : x (t k) - x (φ k) =
        ∑ j ∈ Finset.range (r k), (x (φ k + j + 1) - x (φ k + j)) := by
      simpa [t, add_assoc] using (Finset.sum_range_sub (fun j ↦ x (φ k + j)) (r k)).symm
    have hterm_le : ∑ j ∈ Finset.range (r k), ‖x (φ k + j + 1) - x (φ k + j)‖ ≤
        ((r k : ℕ) : ℝ) * (ε / (P : ℝ)) := by
      calc ∑ j ∈ Finset.range (r k), ‖x (φ k + j + 1) - x (φ k + j)‖
          ≤ ∑ _j ∈ Finset.range (r k), (ε / (P : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
            have hd0 := hN (φ k + j) (hk.trans ((hφ_mono.id_le k).trans (Nat.le_add_right _ _)))
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd0
            exact hd0.le
        _ = ((r k : ℕ) : ℝ) * (ε / (P : ℝ)) := by simp [nsmul_eq_mul]
    have hr_lt : ((r k : ℕ) : ℝ) * (ε / (P : ℝ)) < ε := by
      have hmul := mul_lt_mul_of_pos_right
        (Nat.cast_lt.mpr (Nat.mod_lt (m.val + P - φ k % P) hP)) (div_pos hε hPr_pos)
      rwa [mul_div_cancel₀ ε hPr_pos.ne'] at hmul
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), htel]
    exact (norm_sum_le _ _).trans_lt (hterm_le.trans_lt hr_lt)
  have hut_tend : Tendsto (fun k ↦ x (t k)) atTop (𝓝 xbar) := by simpa using hφ_lim.add hshift_tend
  have hdiff_tend : Tendsto (fun k ↦ x (t k + 1) - x (t k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hstep_tend.comp ht_tend_top)
  have hstep_m : ∀ k : ℕ, IsIwhtStep f (dSeq m) s (x (t k)) (x (t k + 1)) := fun k ↦ by
    have hm_eq : (⟨t k % P, Nat.mod_lt (t k) hP⟩ : Fin P) = m := Fin.ext (ht_mod k)
    simpa only [hm_eq] using hx.2 (t k)
  exact isDStationary_of_subseq_iwhtStep hf_c1 (hd m) hut_tend hdiff_tend hstep_m

end CIWHT

/-! ### 5. Restricted Strong Convexity, Full Convergence, and $s$-Sparse Coercivity -/

section GlobalConvergence

variable {ι : Type*} [Fintype ι]

/-- A function `f : EuclideanSpace ℝ ι → ℝ` is `s`-restricted strongly convex (`s`-RSC) with
parameter `σ > 0` if `f y ≥ f x + ⟪∇f(x), y - x⟫_ℝ + (σ / 2) * ‖x - y‖²` whenever
`‖x - y‖_0 ≤ s`. -/
def IsRestrictedStronglyConvex (s : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < σ ∧
    ∀ x y : EuclideanSpace ℝ ι,
      EuclideanSpace.l0Norm (x - y) ≤ s →
        f x + ⟪gradient f x, y - x⟫_ℝ + (σ / 2) * ‖x - y‖ ^ 2 ≤ f y

/-- Definitional unfolding of `IsRestrictedStronglyConvex`. -/
theorem isRestrictedStronglyConvex_def (s : ℕ) (σ : ℝ) (f : EuclideanSpace ℝ ι → ℝ) :
    IsRestrictedStronglyConvex s σ f =
      (0 < σ ∧
        ∀ x y : EuclideanSpace ℝ ι,
          EuclideanSpace.l0Norm (x - y) ≤ s →
            f x + ⟪gradient f x, y - x⟫_ℝ + (σ / 2) * ‖x - y‖ ^ 2 ≤ f y) :=
  rfl

/-- Characterization of `IsRestrictedStronglyConvex`. -/
@[simp, grind =]
theorem isRestrictedStronglyConvex_iff {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsRestrictedStronglyConvex s σ f ↔
      0 < σ ∧
        ∀ x y : EuclideanSpace ℝ ι,
          EuclideanSpace.l0Norm (x - y) ≤ s →
            f x + ⟪gradient f x, y - x⟫_ℝ + (σ / 2) * ‖x - y‖ ^ 2 ≤ f y :=
  Iff.rfl

/-- Strict positivity of the restricted strong convexity parameter `σ`. -/
theorem IsRestrictedStronglyConvex.pos {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsRestrictedStronglyConvex s σ f) : 0 < σ :=
  hf.1

/-- **Boundedness of IWHT iterates under `s`-RSC**. -/
theorem iwht_bddAbove_norm_of_rsc {h d : ι → ℝ} {s : ℕ} {σ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hrsc : IsRestrictedStronglyConvex s σ f) (hx : IsIwhtSeq f d s x) :
    BddAbove (Set.range fun k ↦ ‖x k‖) := by
  have hanti := iwht_antitone hf hd hhd hx
  have hσ := hrsc.pos
  refine ⟨Real.sqrt (max ((4 / σ) * (f (x 0) - f 0 + (1 / σ) * ‖gradient f 0‖ ^ 2)) 0), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hl0 : EuclideanSpace.l0Norm (0 - x k) ≤ s := by
    rw [zero_sub, EuclideanSpace.l0Norm_neg]
    exact mem_sparseSet_iff.mp (hx.mem_sparseSet hd k)
  have hrsc0 := hrsc.2 0 (x k) hl0
  rw [zero_sub, norm_neg] at hrsc0
  have hfxk : f (x k) ≤ f (x 0) := hanti (Nat.zero_le k)
  have hcs : -‖gradient f 0‖ * ‖x k‖ ≤ ⟪gradient f 0, x k - 0⟫_ℝ := by
    rw [sub_zero]; linarith [(abs_le.mp (abs_real_inner_le_norm (gradient f 0) (x k))).1]
  have hquad_ineq :
      ‖gradient f 0‖ * ‖x k‖ ≤ (σ / 4) * ‖x k‖ ^ 2 + (1 / σ) * ‖gradient f 0‖ ^ 2 := by
    have hmul : 0 ≤ (1 / (4 * σ)) * (σ * ‖x k‖ - 2 * ‖gradient f 0‖) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hid : (1 / (4 * σ)) * (σ * ‖x k‖ - 2 * ‖gradient f 0‖) ^ 2 =
        (σ / 4) * ‖x k‖ ^ 2 + (1 / σ) * ‖gradient f 0‖ ^ 2 - ‖gradient f 0‖ * ‖x k‖ := by
      field_simp [hσ.ne']; ring
    linarith
  have hnorm_sq_le : (σ / 4) * ‖x k‖ ^ 2 ≤ f (x 0) - f 0 + (1 / σ) * ‖gradient f 0‖ ^ 2 := by
    linarith
  have hsq_le :
      ‖x k‖ ^ 2 ≤ max ((4 / σ) * (f (x 0) - f 0 + (1 / σ) * ‖gradient f 0‖ ^ 2)) 0 := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq_le (by positivity : 0 ≤ 4 / σ)
    have hcancel : (4 / σ) * ((σ / 4) * ‖x k‖ ^ 2) = ‖x k‖ ^ 2 := by field_simp [hσ.ne']
    exact (hcancel ▸ hmul).trans (le_max_left _ _)
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma rsc_sub_and_inner_zero_near_dStationary {f : EuclideanSpace ℝ ι → ℝ}
    {d : ι → ℝ} {s : ℕ} (hs : 0 < s) (hd : ∀ i : ι, 0 < d i)
    {xbar : EuclideanSpace ℝ ι} (hxbar : IsDStationary f d s xbar) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ y ∈ sparseSet ι s, ‖y - xbar‖ < r₀ →
        EuclideanSpace.l0Norm (xbar - y) ≤ s ∧ ⟪gradient f xbar, y - xbar⟫_ℝ = 0 := by
  by_cases hxbar0 : xbar = 0
  · subst hxbar0
    refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    rw [zero_sub, sub_zero, EuclideanSpace.l0Norm_neg,
      hxbar.gradient_eq_zero_of_lt hs hd (by simp [hs])]
    simp [mem_sparseSet_iff.mp hy]
  · have hne := activeSupport_nonempty_of_ne_zero hxbar0
    let r₀ : ℝ := (activeSupport xbar).inf' hne (fun i ↦ |xbar i|)
    refine ⟨r₀, (Finset.lt_inf'_iff hne).mpr fun i hi ↦ abs_pos.mpr (mem_activeSupport_iff.mp hi),
      fun y hy hydist ↦ ?_⟩
    have hsub := activeSupport_subset_of_norm_sub_lt hne hydist
    have hl0 : EuclideanSpace.l0Norm (xbar - y) ≤ s := by
      have hact_sub : activeSupport (xbar - y) ⊆ activeSupport y := fun i hi ↦ by
        by_contra hnot
        have hyi := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hnot)
        have hxi := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun h ↦ hnot (hsub h))
        exact (mem_activeSupport_iff.mp hi) (by simp [hxi, hyi])
      rw [← card_activeSupport_eq_l0Norm]
      exact (Finset.card_le_card hact_sub).trans
        (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hy)
    have hinner : ⟪gradient f xbar, y - xbar⟫_ℝ = 0 := by
      rcases lt_or_eq_of_le (mem_sparseSet_iff.mp hxbar.mem_sparseSet) with hlt | heq
      · rw [hxbar.gradient_eq_zero_of_lt hs hd hlt, inner_zero_left]
      · have hact_eq := activeSupport_eq_of_norm_sub_lt hne heq hy hydist
        obtain ⟨hact_grad, _⟩ := (isDStationary_iff_gradient hs hd hxbar.mem_sparseSet).mp hxbar
        rw [PiLp.inner_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
        by_cases hi : i ∈ activeSupport xbar
        · simp [hact_grad i hi]
        · have hxi := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi)
          have hyi := mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp (hact_eq ▸ hi))
          simp [hxi, hyi]
    exact ⟨hl0, hinner⟩

/-- **Global convergence of IWHT under `s`-restricted strong convexity**. -/
theorem iwht_tendsto_of_rsc {h d : ι → ℝ} {s : ℕ} {σ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hrsc : IsRestrictedStronglyConvex s σ f) (hx : IsIwhtSeq f d s x) :
    ∃ xbar : EuclideanSpace ℝ ι, IsDStationary f d s xbar ∧ Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨xbar, hxbar_clust⟩ :=
    exists_mapClusterPt_of_bddAbove_norm (iwht_bddAbove_norm_of_rsc hf hd hhd hrsc hx)
  have hxbar_stat := isDStationary_of_iwht_limit_point hf hd hhd hx hxbar_clust
  refine ⟨xbar, hxbar_stat, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [show x = fun _ ↦ (0 : EuclideanSpace ℝ ι) from funext fun k ↦
        (EuclideanSpace.l0Norm_eq_zero_iff (x k)).mp
          (Nat.eq_zero_of_le_zero (hx.mem_sparseSet hd k)),
      (EuclideanSpace.l0Norm_eq_zero_iff xbar).mp (Nat.eq_zero_of_le_zero hxbar_stat.l0Norm_le)]
    exact tendsto_const_nhds
  · have hanti := iwht_antitone hf hd hhd hx
    have hf_tend := tendsto_of_antitone_of_mapClusterPt hf.contDiff.continuous hanti hxbar_clust
    have hbdd := antitone_le_of_mapClusterPt hf.contDiff.continuous hanti hxbar_clust
    have hstep_tend := (iwht_summable_and_tendsto_of_bddBelow hf hd hhd hx hbdd).2.2
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxbar_clust.tendsto_subseq
    obtain ⟨r₀, hr₀, hrsc_loc⟩ := rsc_sub_and_inner_zero_near_dStationary hs hd hxbar_stat
    have hσ := hrsc.pos
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := min ε (r₀ / 2)
    have hη_pos : 0 < η := lt_min hε (half_pos hr₀)
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hf_tend ((σ / 2) * (η / 2) ^ 2) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hstep_tend (r₀ / 2) (half_pos hr₀)
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hφ_lim (η / 2) (half_pos hη_pos)
    let K : ℕ := max (max K₁ K₂) K₃
    let k₀ : ℕ := φ K
    have hk₀_K₁ : K₁ ≤ k₀ := (le_max_left K₁ K₂).trans ((le_max_left _ K₃).trans (hφ_mono.id_le K))
    have hk₀_K₂ : K₂ ≤ k₀ := (le_max_right K₁ K₂).trans ((le_max_left _ K₃).trans (hφ_mono.id_le K))
    have hind : ∀ m : ℕ, ‖x (k₀ + m) - xbar‖ < η / 2 := fun m ↦ by
      induction m with
      | zero => simpa [k₀, dist_eq_norm] using hK₃ K (le_max_right _ K₃)
      | @succ m ih =>
        have hstep_m : ‖x (k₀ + m + 1) - x (k₀ + m)‖ < r₀ / 2 := by
          have hd0 := hK₂ (k₀ + m) (hk₀_K₂.trans (Nat.le_add_right k₀ m))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd0
        have htri : ‖x (k₀ + m + 1) - xbar‖ < r₀ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (x (k₀ + m + 1)) (x (k₀ + m)) xbar
          linarith [min_le_right ε (r₀ / 2)]
        obtain ⟨hl0, hinner⟩ := hrsc_loc (x (k₀ + m + 1)) (hx.mem_sparseSet hd (k₀ + m + 1)) htri
        have hrsc_m := hrsc.2 xbar (x (k₀ + m + 1)) hl0
        rw [hinner, add_zero, norm_sub_rev xbar (x (k₀ + m + 1))] at hrsc_m
        have hf_m : f (x (k₀ + m + 1)) - f xbar < (σ / 2) * (η / 2) ^ 2 := by
          have hd0 := hK₁ (k₀ + m + 1) (hk₀_K₁.trans (Nat.le_add_right k₀ (m + 1)))
          rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hbdd (k₀ + m + 1)))] at hd0
        exact lt_of_pow_lt_pow_left₀ 2 (half_pos hη_pos).le (lt_of_mul_lt_mul_left
          (by linarith : (σ / 2) * ‖x (k₀ + m + 1) - xbar‖ ^ 2 < (σ / 2) * (η / 2) ^ 2)
          (half_pos hσ).le)
    refine ⟨k₀, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [dist_eq_norm]
    exact (hind m).trans_le (by linarith [min_le_left ε (r₀ / 2)])

/-- **Single-step Bregman three-point contraction on the active subspace**. -/
theorem iwhtStep_obj_and_diagQuad_contraction {d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {xCurr xNext xbar : EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth d f)
    (hd : ∀ i : ι, 0 < d i) (hstep : IsIwhtStep f d s xCurr xNext)
    (hsupp : activeSupport xbar ⊆ activeSupport xNext) :
    f xNext - f xbar ≤ (1 / 2) * (diagQuad d (xCurr - xbar) - diagQuad d (xNext - xbar)) := by
  let Φ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (1 / 2) * diagQuad d z
  have hΦ_conv : ConvexOn ℝ Set.univ Φ := convexOn_half_diagQuad fun i ↦ (hd i).le
  have hΦ_diff : DifferentiableAt ℝ Φ xNext :=
    (contDiff_half_diagQuad d).differentiable one_ne_zero xNext
  let X : Set (EuclideanSpace ℝ ι) := {z : EuclideanSpace ℝ ι | ∀ i ∉ activeSupport xNext, z i = 0}
  have hX_conv : Convex ℝ X := fun z₁ hz₁ z₂ hz₂ a b _ _ _ i hi ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz₁ i hi, hz₂ i hi, mul_zero, add_zero]
  have hxNext_X : xNext ∈ X := fun i hi ↦ mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hi)
  have hxbar_X : xbar ∈ X := fun i hi ↦
    mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp fun hact ↦ hi (hsupp hact))
  have hxNext_sparse : xNext ∈ sparseSet ι s := hstep.mem_sparseSet hd
  have hX_sub : X ⊆ sparseSet ι s := fun z hz ↦ by
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
    have hact_sub : activeSupport z ⊆ activeSupport xNext := fun i hi ↦ by
      by_contra hnot; exact (mem_activeSupport_iff.mp hi) (hz i hnot)
    exact (Finset.card_le_card hact_sub).trans
      (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hxNext_sparse)
  let v : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (gradient f xCurr)
  have hmin_X : IsMinOn (Optimization.bregmanProxObj Φ v 1 xCurr) X xNext := fun z hz ↦ by
    have hz_sparse := ((isIwhtStep_iff_isMinOn hd).mp hstep).2 (hX_sub hz)
    dsimp only [Set.mem_ofPred_eq] at hz_sparse
    change Optimization.bregmanProxObj Φ v 1 xCurr xNext ≤
      Optimization.bregmanProxObj Φ v 1 xCurr z
    simp only [Optimization.bregmanProxObj_def, Φ, v, innerSL_apply_apply, one_mul,
      bregmanDivergence_half_diagQuad]
    have h1 : ⟪gradient f xCurr, xNext⟫_ℝ =
        ⟪gradient f xCurr, xNext - xCurr⟫_ℝ + ⟪gradient f xCurr, xCurr⟫_ℝ := by
      rw [inner_sub_right]; ring
    have h2 : ⟪gradient f xCurr, z⟫_ℝ =
        ⟪gradient f xCurr, z - xCurr⟫_ℝ + ⟪gradient f xCurr, xCurr⟫_ℝ := by
      rw [inner_sub_right]; ring
    linarith
  have h3 := Optimization.bregman_three_point_prox_le
    (hΦ_conv.subset (Set.subset_univ X) hX_conv) zero_le_one hxNext_X hxbar_X hmin_X hΦ_diff
  simp only [Φ, v, innerSL_apply_apply, one_mul, bregmanDivergence_half_diagQuad] at h3
  have hq1 : diagQuad d (xbar - xCurr) = diagQuad d (xCurr - xbar) := by
    rw [← neg_sub xCurr xbar, diagQuad_neg]
  have hq2 : diagQuad d (xbar - xNext) = diagQuad d (xNext - xbar) := by
    rw [← neg_sub xNext xbar, diagQuad_neg]
  have hq3 : 0 ≤ diagQuad d (xNext - xCurr) := diagQuad_nonneg (fun i ↦ (hd i).le) _
  have hdesc := hf.descent xCurr xNext
  have htan := hf_conv.add_inner_le_of_hasFDerivAt
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf.differentiable xCurr).hasGradientAt) xbar
  have hinner_split : ⟪gradient f xCurr, xCurr - xbar⟫_ℝ + ⟪gradient f xCurr, xNext - xCurr⟫_ℝ =
      ⟪gradient f xCurr, xNext - xbar⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hneg_inner : ⟪gradient f xCurr, xbar - xCurr⟫_ℝ = -⟪gradient f xCurr, xCurr - xbar⟫_ℝ := by
    rw [← neg_sub xCurr xbar, inner_neg_right]
  rw [hneg_inner] at htan
  linarith

/-- **Subsequence objective and weighted-norm contraction along IWHT iterates**. -/
theorem iwht_subseq_obj_and_diagQuad_contraction {d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {xbar : EuclideanSpace ℝ ι} (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth d f)
    (hd : ∀ i : ι, 0 < d i) (hx : IsIwhtSeq f d s x) (m : ℕ)
    (hsupp : activeSupport xbar ⊆ activeSupport (x (m + 1))) :
    f (x (m + 1)) - f xbar ≤
      (1 / 2) * (diagQuad d (x m - xbar) - diagQuad d (x (m + 1) - xbar)) :=
  iwhtStep_obj_and_diagQuad_contraction hf_conv hf hd (hx.2 m) hsupp

/-- **Full-sequence convergence of IWHT from any cluster point for convex objectives**. -/
theorem iwht_tendsto_of_limit_point {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {xbar : EuclideanSpace ℝ ι} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hx : IsIwhtSeq f d s x) (hxbar : MapClusterPt xbar atTop x) :
    Tendsto x atTop (𝓝 xbar) := by
  have hfd := hf.mono fun i ↦ (hhd i).le
  have hanti := iwht_antitone hf hd hhd hx
  have hbdd := antitone_le_of_mapClusterPt hf.contDiff.continuous hanti hxbar
  have hstep_tend := (iwht_summable_and_tendsto_of_bddBelow hf hd hhd hx hbdd).2.2
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxbar.tendsto_subseq
  by_cases hne : Nonempty ι
  · have hdMin : 0 < Finset.univ.inf' Finset.univ_nonempty d :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd i
    let dMin : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hdQuad_low : ∀ z : EuclideanSpace ℝ ι, dMin * ‖z‖ ^ 2 ≤ diagQuad d z :=
      fun z ↦ mul_norm_sq_le_diagQuad (fun i ↦ Finset.inf'_le d (Finset.mem_univ i)) z
    by_cases hxbar0 : xbar = 0
    · subst hxbar0
      have hq_anti : Antitone (fun k ↦ diagQuad d (x k)) := antitone_nat_of_succ_le fun m ↦ by
        have hsupp : activeSupport (0 : EuclideanSpace ℝ ι) ⊆ activeSupport (x (m + 1)) := by
          rw [activeSupport_zero]; exact Finset.empty_subset _
        have hcon := iwht_subseq_obj_and_diagQuad_contraction hf_conv hfd hd hx m hsupp
        simp only [sub_zero] at hcon
        linarith [hbdd (m + 1)]
      have hq_tend : Tendsto (fun k ↦ diagQuad d (x k)) atTop (𝓝 0) := by
        have hqφ : Tendsto (fun m ↦ diagQuad d (x (φ m))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, diagQuad_zero] using
            (continuous_diagQuad d).continuousAt.tendsto.comp hφ_lim
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hqφ ε hε
        refine ⟨φ M, fun k hk ↦ ?_⟩
        have hMlt := hM M le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (diagQuad_nonneg (fun i ↦ (hd i).le) _)] at hMlt
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (diagQuad_nonneg (fun i ↦ (hd i).le) (x k))]
        exact (hq_anti hk).trans_lt hMlt
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq_tend : Tendsto (fun k ↦ ‖x k‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ norm_sq_le_diagQuad_of_pos hd (x k))
          (by simpa using hq_tend.const_mul dMin⁻¹)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    · have hne_supp := activeSupport_nonempty_of_ne_zero hxbar0
      let r₀ : ℝ := (activeSupport xbar).inf' hne_supp (fun i ↦ |xbar i|)
      have hr₀ : 0 < r₀ :=
        (Finset.lt_inf'_iff hne_supp).mpr fun i hi ↦ abs_pos.mpr (mem_activeSupport_iff.mp hi)
      have hq_lim : Tendsto (fun m ↦ diagQuad d (x (φ m) - xbar)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun m ↦ x (φ m) - xbar) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, sub_self] using hφ_lim.sub_const xbar
        simpa only [Function.comp_def, diagQuad_zero] using
          (continuous_diagQuad d).continuousAt.tendsto.comp hsub
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min ε (r₀ / 2)
      have hδ_pos : 0 < δ := lt_min hε (half_pos hr₀)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hstep_tend (r₀ / 2) (half_pos hr₀)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hq_lim (dMin * (δ / 2) ^ 2) (by positivity)
      let K : ℕ := max K₁ K₂
      let k₀ : ℕ := φ K
      have hk₀_K₁ : K₁ ≤ k₀ := (le_max_left K₁ K₂).trans (hφ_mono.id_le K)
      have hind : ∀ m : ℕ, diagQuad d (x (k₀ + m) - xbar) < dMin * (δ / 2) ^ 2 := fun m ↦ by
        induction m with
        | zero =>
          have hd0 := hK₂ K (le_max_right K₁ K₂)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (diagQuad_nonneg (fun i ↦ (hd i).le) _)] at hd0
        | @succ m ih =>
          have hnorm_m : ‖x (k₀ + m) - xbar‖ < δ / 2 := lt_of_pow_lt_pow_left₀ 2
            (half_pos hδ_pos).le (lt_of_mul_lt_mul_left
              ((hdQuad_low (x (k₀ + m) - xbar)).trans_lt ih) hdMin.le)
          have hstep_m : ‖x (k₀ + m + 1) - x (k₀ + m)‖ < r₀ / 2 := by
            have hd0 := hK₁ (k₀ + m) (hk₀_K₁.trans (Nat.le_add_right k₀ m))
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd0
          have htri : ‖x (k₀ + m + 1) - xbar‖ < r₀ := by
            have h1 := norm_sub_le_norm_sub_add_norm_sub (x (k₀ + m + 1)) (x (k₀ + m)) xbar
            linarith [min_le_right ε (r₀ / 2)]
          have hcon := iwht_subseq_obj_and_diagQuad_contraction hf_conv hfd hd hx (k₀ + m)
            (activeSupport_subset_of_norm_sub_lt hne_supp htri)
          exact (by linarith [hbdd (k₀ + m + 1)] :
            diagQuad d (x (k₀ + m + 1) - xbar) ≤ diagQuad d (x (k₀ + m) - xbar)).trans_lt ih
      refine ⟨k₀, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [dist_eq_norm]
      exact (lt_of_pow_lt_pow_left₀ 2 (half_pos hδ_pos).le (lt_of_mul_lt_mul_left
        ((hdQuad_low (x (k₀ + m) - xbar)).trans_lt (hind m)) hdMin.le)).trans_le
        (by linarith [min_le_left ε (r₀ / 2)])
  · rw [not_nonempty_iff] at hne
    rw [show x = fun _ ↦ xbar from funext fun _ ↦ Subsingleton.elim _ _]
    exact tendsto_const_nhds

/-- A function `f : EuclideanSpace ℝ ι → ℝ` is `s`-sparse coercive if for every `N : ℝ` there exists
`M : ℝ` such that `f x > N` for all `x ∈ sparseSet ι s` with `‖x‖ > M`. -/
def IsSparseCoercive (s : ℕ) (f : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ N : ℝ, ∃ M : ℝ, ∀ x ∈ sparseSet ι s, M < ‖x‖ → N < f x

/-- Definitional unfolding of `IsSparseCoercive`. -/
theorem isSparseCoercive_def (s : ℕ) (f : EuclideanSpace ℝ ι → ℝ) :
    IsSparseCoercive s f =
      (∀ N : ℝ, ∃ M : ℝ, ∀ x ∈ sparseSet ι s, M < ‖x‖ → N < f x) :=
  rfl

/-- Characterization of `IsSparseCoercive`. -/
@[simp, grind =]
theorem isSparseCoercive_iff {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} :
    IsSparseCoercive s f ↔
      ∀ N : ℝ, ∃ M : ℝ, ∀ x ∈ sparseSet ι s, M < ‖x‖ → N < f x :=
  Iff.rfl

/-- **Boundedness of IWHT iterates under `s`-sparse coercivity**. -/
theorem iwht_bddAbove_norm_of_isSparseCoercive {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hcoerc : IsSparseCoercive s f) (hx : IsIwhtSeq f d s x) :
    BddAbove (Set.range fun k ↦ ‖x k‖) := by
  have hanti := iwht_antitone hf hd hhd hx
  obtain ⟨M, hM⟩ := hcoerc (f (x 0))
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_contra hlt
  push Not at hlt
  exact (hM (x k) (hx.mem_sparseSet hd k) hlt).not_ge (hanti (Nat.zero_le k))

/-- **Global convergence of IWHT under convexity and `s`-sparse coercivity**. -/
theorem iwht_tendsto_of_isSparseCoercive {h d : ι → ℝ} {s : ℕ}
    {f : EuclideanSpace ℝ ι → ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : IsDiagSmooth h f)
    (hd : ∀ i : ι, 0 < d i) (hhd : ∀ i : ι, h i < d i)
    (hcoerc : IsSparseCoercive s f) (hx : IsIwhtSeq f d s x) :
    ∃ xbar : EuclideanSpace ℝ ι, IsDStationary f d s xbar ∧ Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨xbar, hxbar_clust⟩ := exists_mapClusterPt_of_bddAbove_norm
    (iwht_bddAbove_norm_of_isSparseCoercive hf hd hhd hcoerc hx)
  exact ⟨xbar, isDStationary_of_iwht_limit_point hf hd hhd hx hxbar_clust,
    iwht_tendsto_of_limit_point hf_conv hf hd hhd hx hxbar_clust⟩

end GlobalConvergence

/-! ### 6. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2` witness confirming joint consistency and non-vacuity of `IsDiagSmooth`,
`IsDStationary`, `IsIwhtSeq`, `IsCiwhtSeq`, `IsRestrictedStronglyConvex`, and
`IsSparseCoercive` on `f(x) = (1 / 2) * (x_0 + x_1 - 1)² + x_0² + (1 / 2) * (x_1 - 1)²` with
distinct diagonal weights `h = (4, 3)` and `d = (5, 4)` at sparsity `s = 1`. -/
theorem exists_fin_two_iwht_convergence_witness :
    ∃ (h d : Fin 2 → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (xbar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < d i) ∧ (∀ i, h i < d i) ∧
      ConvexOn ℝ Set.univ f ∧ IsDiagSmooth h f ∧
      IsRestrictedStronglyConvex 1 1 f ∧ IsSparseCoercive 1 f ∧
      IsDStationary f d 1 xbar ∧
      IsIwhtSeq f d 1 (iwhtSeq f d 1 0) ∧
      IsCiwhtSeq Nat.zero_lt_one f (fun _ ↦ d) 1
        (ciwhtSeq Nat.zero_lt_one f (fun _ ↦ d) 1 0) := by
  let h : Fin 2 → ℝ := ![4, 3]
  let d : Fin 2 → ℝ := ![5, 4]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (1 / 2) * (z 0 + z 1 - 1) ^ 2 + (z 0) ^ 2 + (1 / 2) * (z 1 - 1) ^ 2
  let xbar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hhd : ∀ i : Fin 2, h i < d i := fun i ↦ by fin_cases i <;> norm_num [h, d]
  have hf_c1 : ContDiff ℝ 1 f := by
    change ContDiff ℝ 1 fun z ↦ (1 / 2) * (coordCLM' 0 z + coordCLM' 1 z - 1) ^ 2 +
      (coordCLM' 0 z) ^ 2 + (1 / 2) * (coordCLM' 1 z - 1) ^ 2
    fun_prop
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradient f z = WithLp.toLp 2 ![3 * z 0 + z 1 - 1, z 0 + 2 * z 1 - 2] := fun z ↦ by
    have hfd : HasFDerivAt f
        (innerSL ℝ (WithLp.toLp 2 ![3 * z 0 + z 1 - 1, z 0 + 2 * z 1 - 2] :
          EuclideanSpace ℝ (Fin 2))) z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (by positivity : 0 < c / 2)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hdiff : f (z + w) - f z -
          innerSL ℝ (WithLp.toLp 2 ![3 * z 0 + z 1 - 1, z 0 + 2 * z 1 - 2] :
            EuclideanSpace ℝ (Fin 2)) w =
          (1 / 2) * (w 0 + w 1) ^ 2 + (w 0) ^ 2 + (1 / 2) * (w 1) ^ 2 := by
        simp only [f, PiLp.add_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      have hnorm : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hid : (1 / 2) * (w 0 + w 1) ^ 2 + (w 0) ^ 2 + (1 / 2) * (w 1) ^ 2 =
          2 * ‖w‖ ^ 2 - (1 / 2) * (w 0 - w 1) ^ 2 - (1 / 2) * (w 1) ^ 2 := by
        rw [hnorm]; ring
      have hquad_le :
          |(1 / 2) * (w 0 + w 1) ^ 2 + (w 0) ^ 2 + (1 / 2) * (w 1) ^ 2| ≤ 2 * ‖w‖ ^ 2 := by
        rw [abs_of_nonneg (by positivity), hid]
        linarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 1)]
      rw [Real.norm_eq_abs, hdiff]
      exact hquad_le.trans (by nlinarith [norm_nonneg w])
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient
  have htaylor : ∀ u v : EuclideanSpace ℝ (Fin 2), f v - f u - ⟪gradient f u, v - u⟫_ℝ =
      (1 / 2) * ((v 0 - u 0) + (v 1 - u 1)) ^ 2 + (v 0 - u 0) ^ 2 +
        (1 / 2) * (v 1 - u 1) ^ 2 := fun u v ↦ by
    rw [hf_grad u, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [f, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hf_smooth : IsDiagSmooth h f := ⟨hf_c1, fun u v ↦ by
    have ht := htaylor u v
    rw [diagQuad_def, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, h, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith [sq_nonneg ((v 0 - u 0) - (v 1 - u 1))]⟩
  have hsc_all : ∀ u v : EuclideanSpace ℝ (Fin 2),
      f u + ⟪gradient f u, v - u⟫_ℝ + (1 / 2) * ‖u - v‖ ^ 2 ≤ f v := fun u v ↦ by
    have ht := htaylor u v
    have hnorm : ‖u - v‖ ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]; ring
    linarith [sq_nonneg ((v 0 - u 0) + (v 1 - u 1)), sq_nonneg (v 0 - u 0)]
  have hf_conv : ConvexOn ℝ Set.univ f :=
    (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ (hf_c1.differentiable one_ne_zero z).hasGradientAt)).mpr fun u _ v _ ↦ by
      linarith [hsc_all u v, sq_nonneg ‖u - v‖]
  have hf_coerc : IsSparseCoercive 1 f := fun N ↦ by
    let M : ℝ := Real.sqrt (4 * max N 0 + 4)
    refine ⟨M, fun z _ hz ↦ ?_⟩
    have hsq : M ^ 2 < ‖z‖ ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (4 * max N 0 + 4)]) hz
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    have hlow : (1 / 4) * ((z 0) ^ 2 + (z 1) ^ 2) - 1 ≤ f z := by
      simp only [f]; linarith [sq_nonneg (z 0 + z 1 - 1), sq_nonneg (z 0), sq_nonneg (z 1 - 2)]
    linarith [le_max_left N 0]
  have hxbar_stat : IsDStationary f d 1 xbar := by
    have hxbar_mem : xbar ∈ sparseSet (Fin 2) 1 := by
      rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
      have hsub : activeSupport xbar ⊆ ({1} : Finset (Fin 2)) := fun i hi ↦ by
        fin_cases i
        · simp [xbar] at hi
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [isDStationary_iff]
    refine ⟨hxbar_mem, ?_⟩
    have hgrad0 : gradient f xbar = 0 := by
      rw [hf_grad xbar]; ext i; fin_cases i <;> simp [xbar]
    rw [hgrad0, diagScaleInvSqrt_zero, sub_zero]
    exact isSparseProj_self ((mem_sparseSet_diagScaleSqrt_iff hd 1 xbar).mpr hxbar_mem)
  exact ⟨h, d, f, xbar, hd, hhd, hf_conv, hf_smooth,
    ⟨zero_lt_one, fun u v _ ↦ hsc_all u v⟩, hf_coerc, hxbar_stat,
    isIwhtSeq_iwhtSeq f d 1 (zero_mem_sparseSet (Fin 2) 1),
    isCiwhtSeq_ciwhtSeq Nat.zero_lt_one f (fun _ ↦ d) 1 (zero_mem_sparseSet (Fin 2) 1)⟩

end Witnesses

end Papers.arxiv_2409_12343
