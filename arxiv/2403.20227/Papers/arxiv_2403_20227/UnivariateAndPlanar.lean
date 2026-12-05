module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan
   Enrique Martínez-Legaz, Boris S. Mordukhovich, "Relationships between Global and Local
   Monotonicity of Operators", arXiv:2403.20227, https://arxiv.org/abs/2403.20227. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_20227/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2403_20227.MonotoneDefs
public import Papers.arxiv_2403_20227.PlanarPaths

import PaperLib.Topology.Path.ArcConnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Univariate Global Monotonicity and the Planar Counterexample

This module establishes the global monotonicity theorem for univariate set-valued operators with
path-connected graphs and constructs the two-dimensional counterexample showing that path
connectedness of the graph no longer upgrades local monotonicity to global monotonicity on the
Euclidean plane, formalized under standard Lean axioms.

1. **Univariate local-to-global monotonicity**: every univariate set-valued mapping
   $T : \mathbb{R} \rightrightarrows \mathbb{R}$ whose graph is path-connected (or pairwise joined
   by paths inside $\mathrm{gph}(T)$) and locally monotone around every point of its graph is
   globally monotone on $\mathbb{R}$, together with the equivalence characterization and the
   `StrongDual ℝ ℝ` formulation.
2. **Classical real analysis comparisons and univariate sharpness witnesses**: equivalence between
   global and local nondecreasing behavior of $f : \mathbb{R} \to \mathbb{R}$, equivalence between
   path-connectedness of $\mathrm{gph}(f)$ and continuity of $f : \mathbb{R} \to \mathbb{R}$, the
   step-operator counterexample showing that convexity of $\mathrm{dom}(T)$ cannot replace
   path-connectedness of $\mathrm{gph}(T)$, and the subdifferential multifunction of $|\cdot|$ as a
   genuinely multi-valued witness satisfying all hypotheses of the univariate theorem.
3. **Planar counterexample on $\mathbb{R}^2$**: the Martínez-Legaz planar operator
   `legazPlanarOp` on `EuclideanSpace ℝ (Fin 2)` whose graph in $\mathbb{R}^2 \times \mathbb{R}^2$
   is nonempty and path-connected and locally monotone around every graph point, yet fails to be
   globally monotone, together with its dual-pairing counterpart via `MonotoneOperator.toDualOp`.

## Main declarations

* `hasLocalQuadrantOrder_of_image_subset_graph`: local monotonicity of
  $T : \mathbb{R} \rightrightarrows \mathbb{R}$ around every graph point implies
  `HasLocalQuadrantOrder` along any injective continuous arc in $\mathrm{gph}(T)$.
* `isSetMonotone_of_joinedIn_graph`: pairwise path-joining in $\mathrm{gph}(T)$ and graphwise local
  monotonicity imply global monotonicity on $\mathbb{R}$.
* `isSetMonotone_of_isPathConnected_graph`,
  `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_of_isPathConnected_graph`,
  `isGlobalMonotone_of_isPathConnected_graph_real`: path-connected graph local-to-global
  monotonicity on $\mathbb{R}$ in primal and `StrongDual ℝ ℝ` forms.
* `monotone_iff_locally_nondecreasing`: classical equivalence between global and pointwise local
  nondecreasing behavior for $f : \mathbb{R} \to \mathbb{R}$.
* `isPathConnected_graph_ofFun_iff_continuous`: path-connectedness of the graph of
  $f : \mathbb{R} \to \mathbb{R}$ is equivalent to continuity of $f$.
* `convexDomStepOp`: univariate operator with convex effective domain $\mathbb{R}$ and graphwise
  local monotonicity whose disconnected graph prevents global monotonicity.
* `absSubdiffMultifunction`: genuinely multi-valued univariate operator with path-connected graph
  satisfying local and global monotonicity.
* `legazPlanarOp`, `isProper_legazPlanarOp`, `isPathConnected_graph_legazPlanarOp`,
  `isHilbertLocallyMonotoneAt_legazPlanarOp`, `not_isSetMonotone_legazPlanarOp`,
  `exists_planar_pathConnected_locallyMonotone_not_isSetMonotone`,
  `exists_planar_pathConnected_locallyMonotone_not_isGlobalMonotone`: the planar operator
  counterexample on `EuclideanSpace ℝ (Fin 2)` and its `StrongDual` corollary.

## Source correspondence

Anchored to `draft-monotone.tex`:
* Section 4, Theorem 4.4 (lines 374–396):
  `hasLocalQuadrantOrder_of_image_subset_graph`,
  `planar_path_eventually_notMem_sub_nonnegQuadrant_one_of_snd_gt`,
  `isSetMonotone_of_joinedIn_graph`, `isSetMonotone_of_isPathConnected_graph`,
  `isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_of_isPathConnected_graph`,
  `isGlobalMonotone_of_isPathConnected_graph_real`,
  `isLocallyMonotoneAt_forall_iff_isGlobalMonotone_of_isPathConnected_graph_real`.
* Section 4, Remark 4.5 (lines 398–402): `monotone_iff_locally_nondecreasing`,
  `isPathConnected_graph_ofFun_iff_continuous`, `isSetMonotone_ofFun_real_iff`,
  `exists_locally_nondecreasing_of_continuousAt_of_isHilbertLocallyMonotoneAt`,
  `absSubdiffMultifunction`, `not_isAtMostSingleValued_absSubdiffMultifunction`,
  `isPathConnected_graph_absSubdiffMultifunction`,
  `isHilbertLocallyMonotoneAt_absSubdiffMultifunction`,
  `isSetMonotone_absSubdiffMultifunction`.
* Section 4, Remark 4.6 (lines 404–417): `convexDomStepOp`,
  `convex_effectiveDomain_convexDomStepOp`,
  `isHilbertLocallyMonotoneAt_convexDomStepOp`, `not_isPathConnected_graph_convexDomStepOp`,
  `not_isSetMonotone_convexDomStepOp`, `convexDomStepOp_counterexample`.
* Section 5, Example 5.1 (lines 419–496): `legazPlanarOp`,
  `legazPlanarOp_def`, `mem_legazPlanarOp_iff`, `legazPlanarOp_fst_axis`, `legazPlanarOp_snd_axis`,
  `legazPlanarOp_eq_empty`, `isProper_legazPlanarOp`, `isPathConnected_graph_legazPlanarOp`,
  `isHilbertLocallyMonotoneAt_legazPlanarOp`, `not_isSetMonotone_legazPlanarOp`,
  `exists_planar_pathConnected_locallyMonotone_not_isSetMonotone`,
  `exists_planar_pathConnected_locallyMonotone_not_isGlobalMonotone`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped InnerProductSpace Pointwise unitInterval

namespace Papers.arxiv_2403_20227

/-! ### Univariate Set-Valued Operators with Path-Connected Graphs -/

section UnivariatePathConnected

/-- If $T : \mathbb{R} \rightrightarrows \mathbb{R}$ is locally monotone around every point of its
graph, then every injective continuous planar path $\varphi : [0, 1] \to \mathbb{R}^2$ whose image
on $[0, 1]$ lies in $\mathrm{gph}(T)$ satisfies `HasLocalQuadrantOrder`. -/
theorem hasLocalQuadrantOrder_of_image_subset_graph {T : ℝ → Set ℝ} {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (himg : φ '' Set.Icc 0 1 ⊆ MonotoneOperator.graph T)
    (hloc : ∀ x xStar : ℝ, xStar ∈ T x → IsHilbertLocallyMonotoneAt T x xStar) :
    HasLocalQuadrantOrder φ := by
  intro tBar htBar
  rw [hasLocalQuadrantOrderAt_iff_locallyMonotone_image hcont hinj htBar]
  have hmem : φ tBar ∈ MonotoneOperator.graph T := himg ⟨tBar, htBar, rfl⟩
  obtain ⟨W, hW, hmono⟩ :=
    isHilbertLocallyMonotoneAt_real_iff.mp (hloc (φ tBar).1 (φ tBar).2 hmem)
  exact ⟨W, hW, fun p₁ hp₁ p₂ hp₂ ↦ hmono ⟨himg hp₁.2, hp₁.1⟩ ⟨himg hp₂.2, hp₂.1⟩⟩

/-- If $\varphi$ is an injective continuous planar path on $[0, 1]$ with local quadrant order and
$\varphi_2(1) < \varphi_2(0)$, then $\varphi(t) \notin \{\varphi(1)\} - \mathbb{R}^2_+$ for all
$t \in [0, 1)$ sufficiently close to $1$. -/
theorem planar_path_eventually_notMem_sub_nonnegQuadrant_one_of_snd_gt {φ : ℝ → ℝ × ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hinj : Set.InjOn φ (Set.Icc 0 1))
    (hloc : HasLocalQuadrantOrder φ)
    (h10 : (φ 1).2 < (φ 0).2) :
    ∀ᶠ t in 𝓝[Set.Ico 0 1] 1, φ t ∉ ({φ 1} : Set (ℝ × ℝ)) - nonnegQuadrant := by
  let ψ : ℝ → ℝ × ℝ := fun t ↦ (-(φ t).2, -(φ t).1)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    ((continuous_snd.neg).prodMk (continuous_fst.neg)).comp_continuousOn hcont
  have hψ_inj : Set.InjOn ψ (Set.Icc 0 1) := by
    intro s hs t ht hEq
    exact hinj hs ht (Prod.ext (neg_inj.mp (congrArg Prod.snd hEq))
      (neg_inj.mp (congrArg Prod.fst hEq)))
  have hψ_lt : (ψ 0).1 < (ψ 1).1 := neg_lt_neg h10
  filter_upwards [planar_path_eventually_notMem_add_nonnegQuadrant_one
    hψ_cont hψ_inj hloc.neg_swap hψ_lt] with t ht hsub
  apply ht
  rw [mem_singleton_sub_nonnegQuadrant_iff] at hsub
  rw [mem_singleton_add_nonnegQuadrant_iff]
  exact ⟨neg_le_neg hsub.2, neg_le_neg hsub.1⟩

private lemma le_of_lt_of_joinedIn_graph {T : ℝ → Set ℝ}
    (hjoin : ∀ p ∈ MonotoneOperator.graph T, ∀ q ∈ MonotoneOperator.graph T,
      JoinedIn (MonotoneOperator.graph T) p q)
    (hloc : ∀ x xStar : ℝ, xStar ∈ T x → IsHilbertLocallyMonotoneAt T x xStar)
    {x y xStar yStar : ℝ} (hxy : x < y) (hx : xStar ∈ T x) (hy : yStar ∈ T y) :
    xStar ≤ yStar := by
  have hne : ((x, xStar) : ℝ × ℝ) ≠ (y, yStar) := fun h ↦ hxy.ne (congrArg Prod.fst h)
  obtain ⟨γ₀, hγ₀⟩ := hjoin (x, xStar) hx (y, yStar) hy
  obtain ⟨γ, hγ_inj, hγ_sub⟩ := γ₀.exists_injective_of_ne hne
  have hγ_gra : Set.range γ ⊆ MonotoneOperator.graph T :=
    hγ_sub.trans (Set.range_subset_iff.mpr hγ₀)
  let φ : ℝ → ℝ × ℝ := fun t ↦ γ (Set.projIcc 0 1 zero_le_one t)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    (γ.continuous.comp continuous_projIcc).continuousOn
  have hφ_inj : Set.InjOn φ (Set.Icc 0 1) := by
    intro s hs t ht hEq
    have hproj := congrArg Subtype.val (hγ_inj hEq)
    rwa [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht] at hproj
  have hφ0 : φ 0 = (x, xStar) := by
    change γ (Set.projIcc 0 1 zero_le_one 0) = (x, xStar)
    rw [Set.projIcc_left]
    exact γ.source
  have hφ1 : φ 1 = (y, yStar) := by
    change γ (Set.projIcc 0 1 zero_le_one 1) = (y, yStar)
    rw [Set.projIcc_right]
    exact γ.target
  have hφ_img : φ '' Set.Icc 0 1 ⊆ MonotoneOperator.graph T := by
    rintro _ ⟨t, _, rfl⟩
    exact hγ_gra (Set.mem_range_self _)
  have hφ_loc : HasLocalQuadrantOrder φ :=
    hasLocalQuadrantOrder_of_image_subset_graph hφ_cont hφ_inj hφ_img hloc
  by_contra hlt
  push Not at hlt
  have h01 : (φ 0).1 < (φ 1).1 := by simpa only [hφ0, hφ1] using hxy
  have h10 : (φ 1).2 < (φ 0).2 := by simpa only [hφ0, hφ1] using hlt
  have hev_mem := planar_path_eventually_mem_sub_nonnegQuadrant_one hφ_cont hφ_inj hφ_loc h01
  have hev_not :=
    planar_path_eventually_notMem_sub_nonnegQuadrant_one_of_snd_gt hφ_cont hφ_inj hφ_loc h10
  have hneBot : (𝓝[Set.Ico (0 : ℝ) 1] 1).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ico (zero_ne_one' ℝ)]
    exact ⟨zero_le_one, le_rfl⟩
  rcases (hev_mem.and hev_not).exists with ⟨t, ht_mem, ht_not⟩
  exact ht_not ht_mem

/-- If every pair of points in the graph of $T : \mathbb{R} \rightrightarrows \mathbb{R}$ is joined
by a path in $\mathrm{gph}(T)$ and $T$ is locally monotone around every point of its graph, then
$T$ is globally monotone on $\mathbb{R}$. -/
theorem isSetMonotone_of_joinedIn_graph {T : ℝ → Set ℝ}
    (hjoin : ∀ p ∈ MonotoneOperator.graph T, ∀ q ∈ MonotoneOperator.graph T,
      JoinedIn (MonotoneOperator.graph T) p q)
    (hloc : ∀ x xStar : ℝ, xStar ∈ T x → IsHilbertLocallyMonotoneAt T x xStar) :
    MonotoneOperator.IsSetMonotone T := by
  rw [isSetMonotone_real_iff]
  intro x y xStar yStar hx hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hle := le_of_lt_of_joinedIn_graph hjoin hloc hxy hx hy
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy.le) (sub_nonpos.mpr hle)
  · simp
  · have hle := le_of_lt_of_joinedIn_graph hjoin hloc hyx hy hx
    exact mul_nonneg (sub_nonneg.mpr hyx.le) (sub_nonneg.mpr hle)

/-- For a univariate set-valued mapping $T : \mathbb{R} \rightrightarrows \mathbb{R}$ whose graph
is path-connected, local monotonicity around every point of $\mathrm{gph}(T)$ implies global
monotonicity on $\mathbb{R}$. -/
theorem isSetMonotone_of_isPathConnected_graph {T : ℝ → Set ℝ}
    (hconn : IsPathConnected (MonotoneOperator.graph T))
    (hloc : ∀ x xStar : ℝ, xStar ∈ T x → IsHilbertLocallyMonotoneAt T x xStar) :
    MonotoneOperator.IsSetMonotone T :=
  isSetMonotone_of_joinedIn_graph hconn.joinedIn hloc

/-- Equivalence between graphwise local monotonicity and global monotonicity for any univariate
set-valued mapping $T : \mathbb{R} \rightrightarrows \mathbb{R}$ with path-connected graph. -/
theorem isHilbertLocallyMonotoneAt_forall_iff_isSetMonotone_of_isPathConnected_graph
    {T : ℝ → Set ℝ} (hconn : IsPathConnected (MonotoneOperator.graph T)) :
    (∀ x xStar : ℝ, xStar ∈ T x → IsHilbertLocallyMonotoneAt T x xStar) ↔
      MonotoneOperator.IsSetMonotone T :=
  ⟨isSetMonotone_of_isPathConnected_graph hconn,
    fun hT x xStar _ ↦ MonotoneOperator.IsSetMonotone.isHilbertLocallyMonotoneAt hT x xStar⟩

/-- Dual-pairing formulation on $\mathbb{R}$: if $T : \mathbb{R} \rightrightarrows \mathbb{R}^*$
has a path-connected graph and is locally monotone around every point of its graph, then $T$ is
globally monotone. -/
theorem isGlobalMonotone_of_isPathConnected_graph_real {T : ℝ → Set (StrongDual ℝ ℝ)}
    (hconn : IsPathConnected (MonotoneOperator.graph T))
    (hloc : ∀ (x : ℝ) (xStar : StrongDual ℝ ℝ), xStar ∈ T x → IsLocallyMonotoneAt T x xStar) :
    IsGlobalMonotone T := by
  let Φ := InnerProductSpace.toDual ℝ ℝ
  let T₀ : ℝ → Set ℝ := fun x ↦ Φ ⁻¹' T x
  have htoDual : MonotoneOperator.toDualOp T₀ = T := by
    funext x
    ext xStar
    simp only [MonotoneOperator.toDualOp_def, T₀, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu,
      fun hx ↦ ⟨Φ.symm xStar, by simpa only [Φ.apply_symm_apply] using hx,
        Φ.apply_symm_apply xStar⟩⟩
  have hgra₀ : MonotoneOperator.graph T₀ = Prod.map id Φ.symm '' MonotoneOperator.graph T := by
    ext ⟨x, u⟩
    simp only [MonotoneOperator.mem_graph_iff, T₀, Set.mem_preimage, Set.mem_image, Prod.ext_iff]
    refine ⟨fun hu ↦ ⟨(x, Φ u), hu, rfl, Φ.symm_apply_apply u⟩, ?_⟩
    rintro ⟨⟨y, yStar⟩, hy, rfl, rfl⟩
    change Φ (Φ.symm yStar) ∈ T y
    simpa only [Φ.apply_symm_apply] using hy
  have hconn₀ : IsPathConnected (MonotoneOperator.graph T₀) := by
    rw [hgra₀]
    exact hconn.image (continuous_id.prodMap Φ.symm.continuous)
  have hloc₀ : ∀ x u : ℝ, u ∈ T₀ x → IsHilbertLocallyMonotoneAt T₀ x u := by
    intro x u hu
    rw [isHilbertLocallyMonotoneAt_iff_toDualOp, htoDual]
    exact hloc x (Φ u) hu
  have hmono₀ : MonotoneOperator.IsSetMonotone T₀ :=
    isSetMonotone_of_isPathConnected_graph hconn₀ hloc₀
  rwa [isGlobalMonotone_iff_isDualMonotone, ← htoDual, MonotoneOperator.isDualMonotone_toDualOp_iff]

/-- Equivalence between graphwise local monotonicity and global monotonicity for dual operators
$T : \mathbb{R} \rightrightarrows \mathbb{R}^*$ with path-connected graph. -/
theorem isLocallyMonotoneAt_forall_iff_isGlobalMonotone_of_isPathConnected_graph_real
    {T : ℝ → Set (StrongDual ℝ ℝ)} (hconn : IsPathConnected (MonotoneOperator.graph T)) :
    (∀ (x : ℝ) (xStar : StrongDual ℝ ℝ), xStar ∈ T x → IsLocallyMonotoneAt T x xStar) ↔
      IsGlobalMonotone T :=
  ⟨isGlobalMonotone_of_isPathConnected_graph_real hconn,
    fun hT x xStar _ ↦ hT.isLocallyMonotoneAt x xStar⟩

end UnivariatePathConnected

/-! ### Classical Real Analysis Comparisons and Univariate Witnesses -/

section UnivariateRemarksAndWitnesses

/-- Classical real-analysis characterization: a function $f : \mathbb{R} \to \mathbb{R}$ is
globally nondecreasing if and only if around every point $x_0 \in \mathbb{R}$ there exists
$\delta > 0$ such that $f(x) \le f(x_0) \le f(y)$ for all $x \in (x_0 - \delta, x_0)$ and
$y \in (x_0, x_0 + \delta)$. -/
theorem monotone_iff_locally_nondecreasing {f : ℝ → ℝ} :
    Monotone f ↔ ∀ x₀ : ℝ, ∃ δ > (0 : ℝ),
      (∀ x ∈ Set.Ioo (x₀ - δ) x₀, f x ≤ f x₀) ∧
        (∀ y ∈ Set.Ioo x₀ (x₀ + δ), f x₀ ≤ f y) := by
  constructor
  · intro hf x₀
    exact ⟨1, zero_lt_one, fun x hx ↦ hf hx.2.le, fun y hy ↦ hf hy.1.le⟩
  · intro hloc a b hab
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact le_rfl
    let S : Set ℝ := {x ∈ Set.Icc a b | f a ≤ f x}
    have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, le_rfl⟩
    have hS_ne : S.Nonempty := ⟨a, haS⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
    let c : ℝ := sSup S
    have ha_le_c : a ≤ c := le_csSup hS_bdd haS
    have hc_le_b : c ≤ b := csSup_le hS_ne fun _ hx ↦ hx.1.2
    have hfac : f a ≤ f c := by
      rcases eq_or_lt_of_le ha_le_c with hca | hac
      · rw [← hca]
      · obtain ⟨δ, hδ, hleft, _⟩ := hloc c
        have hlt_c : max a (c - δ / 2) < c := max_lt hac (by linarith)
        obtain ⟨x, hxS, hrx⟩ := exists_lt_of_lt_csSup hS_ne hlt_c
        have hx_le_c : x ≤ c := le_csSup hS_bdd hxS
        rcases eq_or_lt_of_le hx_le_c with rfl | hxc
        · exact hxS.2
        · have hx_gt : c - δ < x := by linarith [le_max_right a (c - δ / 2)]
          exact hxS.2.trans (hleft x ⟨hx_gt, hxc⟩)
    have hcb : c = b := by
      by_contra hne
      have hcb_lt : c < b := lt_of_le_of_ne hc_le_b hne
      obtain ⟨δ, hδ, _, hright⟩ := hloc c
      let y : ℝ := min b (c + δ / 2)
      have hcy : c < y := lt_min hcb_lt (by linarith)
      have hy_lt : y < c + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hyS : y ∈ S := ⟨⟨ha_le_c.trans hcy.le, min_le_left _ _⟩,
        hfac.trans (hright y ⟨hcy, hy_lt⟩)⟩
      exact (le_csSup hS_bdd hyS).not_gt hcy
    exact hcb ▸ hfac

/-- The single-valued lift `MonotoneOperator.ofFun f` of $f : \mathbb{R} \to \mathbb{R}$ is
globally monotone as a set-valued operator if and only if $f$ is nondecreasing. -/
theorem isSetMonotone_ofFun_real_iff {f : ℝ → ℝ} :
    MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun f) ↔ Monotone f := by
  rw [isSetMonotone_real_iff]
  constructor
  · intro h a b hab
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact le_rfl
    · have hineq := h (x := a) (y := b) (u := f a) (v := f b) rfl rfl
      nlinarith
  · intro hf x y u v hu hv
    rw [MonotoneOperator.mem_ofFun_iff] at hu hv
    subst hu hv
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr (hf hxy))
    · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (hf hyx))

/-- For a univariate function $f : \mathbb{R} \to \mathbb{R}$ continuous at $x_0$, local
monotonicity of `MonotoneOperator.ofFun f` around $(x_0, f(x_0))$ implies that $f$ is locally
nondecreasing around $x_0$. -/
theorem exists_locally_nondecreasing_of_continuousAt_of_isHilbertLocallyMonotoneAt
    {f : ℝ → ℝ} {x₀ : ℝ} (hcont : ContinuousAt f x₀)
    (hloc : IsHilbertLocallyMonotoneAt (MonotoneOperator.ofFun f) x₀ (f x₀)) :
    ∃ δ > (0 : ℝ), (∀ x ∈ Set.Ioo (x₀ - δ) x₀, f x ≤ f x₀) ∧
      (∀ y ∈ Set.Ioo x₀ (x₀ + δ), f x₀ ≤ f y) := by
  obtain ⟨W, hW, hmono⟩ := isHilbertLocallyMonotoneAt_real_iff.mp hloc
  have hpre : (fun x ↦ (x, f x)) ⁻¹' W ∈ 𝓝 x₀ :=
    (continuousAt_id.prodMk hcont).preimage_mem_nhds hW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hx₀W : (x₀, f x₀) ∈ MonotoneOperator.graph (MonotoneOperator.ofFun f) ∩ W :=
    ⟨MonotoneOperator.mem_graph_iff.mpr rfl, hball (Metric.mem_ball_self hδ)⟩
  refine ⟨δ, hδ, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_ball : x ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxW : (x, f x) ∈ MonotoneOperator.graph (MonotoneOperator.ofFun f) ∩ W :=
      ⟨MonotoneOperator.mem_graph_iff.mpr rfl, hball hx_ball⟩
    have hineq := hmono hxW hx₀W
    nlinarith [hx.2]
  · have hy_ball : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyW : (y, f y) ∈ MonotoneOperator.graph (MonotoneOperator.ofFun f) ∩ W :=
      ⟨MonotoneOperator.mem_graph_iff.mpr rfl, hball hy_ball⟩
    have hineq := hmono hyW hx₀W
    nlinarith [hy.1]

/-- For a single-valued mapping $f : \mathbb{R} \to \mathbb{R}$, the graph of
`MonotoneOperator.ofFun f` is path-connected in $\mathbb{R}^2$ if and only if $f$ is continuous. -/
theorem isPathConnected_graph_ofFun_iff_continuous {f : ℝ → ℝ} :
    IsPathConnected (MonotoneOperator.graph (MonotoneOperator.ofFun f)) ↔ Continuous f := by
  constructor
  · intro hconn
    have hIcc : ∀ {a b : ℝ}, a < b → ContinuousOn f (Set.Icc a b) := by
      intro a b hab
      obtain ⟨γ, hγ⟩ := hconn.joinedIn (a, f a) rfl (b, f b) rfl
      let g : I → ℝ := fun t ↦ (γ t).1
      have hg_cont : Continuous g := continuous_fst.comp γ.continuous
      let q : I → Set.range g := Set.rangeFactorization g
      have hq_cont : Continuous q := hg_cont.rangeFactorization
      have hq_quot : Topology.IsQuotientMap q :=
        hq_cont.isClosedMap.isQuotientMap hq_cont Set.rangeFactorization_surjective
      have hcomp : (Set.range g).domRestrict f ∘ q = fun t ↦ (γ t).2 := by
        funext t
        exact (MonotoneOperator.mem_ofFun_iff.mp (hγ t)).symm
      have hf_range : ContinuousOn f (Set.range g) := by
        rw [continuousOn_iff_continuous_domRestrict, hq_quot.continuous_iff, hcomp]
        exact continuous_snd.comp γ.continuous
      have hsub : Set.Icc a b ⊆ Set.range g :=
        (isPreconnected_range hg_cont).Icc_subset
          ⟨0, congrArg Prod.fst γ.source⟩ ⟨1, congrArg Prod.fst γ.target⟩
      exact hf_range.mono hsub
    rw [continuous_iff_continuousAt]
    intro x₀
    exact (hIcc (a := x₀ - 1) (b := x₀ + 1) (by linarith)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  · intro hf
    have hgra : MonotoneOperator.graph (MonotoneOperator.ofFun f) =
        (fun x : ℝ ↦ (x, f x)) '' Set.univ := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [hgra]
    exact isPathConnected_univ.image (continuous_id.prodMk hf)

/-- Univariate step operator $T(x) = \{0\}$ for $x \le 0$ and $T(x) = \{-1\}$ for $x > 0$,
demonstrating that convexity of $\mathrm{dom}(T)$ does not suffice for global monotonicity of
locally monotone univariate operators when $\mathrm{gph}(T)$ is disconnected. -/
noncomputable def convexDomStepOp (x : ℝ) : Set ℝ :=
  if x ≤ 0 then {0} else {-1}

theorem convexDomStepOp_def (x : ℝ) :
    convexDomStepOp x = if x ≤ 0 then {0} else {-1} :=
  rfl

@[simp, grind =]
theorem mem_convexDomStepOp_iff {x y : ℝ} :
    y ∈ convexDomStepOp x ↔ (x ≤ 0 ∧ y = 0) ∨ (0 < x ∧ y = -1) := by
  rw [convexDomStepOp_def]
  split_ifs with hx
  · simp [hx, not_lt.mpr hx]
  · simp [hx, lt_of_not_ge hx]

/-- The effective domain of `convexDomStepOp` is all of $\mathbb{R}$. -/
@[simp]
theorem effectiveDomain_convexDomStepOp :
    MonotoneOperator.effectiveDomain convexDomStepOp = Set.univ := by
  ext x
  simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.mem_univ, iff_true]
  by_cases hx : x ≤ 0
  · exact ⟨0, mem_convexDomStepOp_iff.mpr (Or.inl ⟨hx, rfl⟩)⟩
  · exact ⟨-1, mem_convexDomStepOp_iff.mpr (Or.inr ⟨lt_of_not_ge hx, rfl⟩)⟩

/-- The effective domain of `convexDomStepOp` is convex. -/
theorem convex_effectiveDomain_convexDomStepOp :
    Convex ℝ (MonotoneOperator.effectiveDomain convexDomStepOp) := by
  rw [effectiveDomain_convexDomStepOp]
  exact convex_univ

/-- `convexDomStepOp` is locally monotone around every point of its graph. -/
theorem isHilbertLocallyMonotoneAt_convexDomStepOp :
    ∀ u v : ℝ, v ∈ convexDomStepOp u → IsHilbertLocallyMonotoneAt convexDomStepOp u v := by
  intro u v huv
  rw [isHilbertLocallyMonotoneAt_real_iff]
  rcases mem_convexDomStepOp_iff.mp huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · refine ⟨Set.univ ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by norm_num, by norm_num⟩, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨hx₁, -, hy₁⟩ ⟨hx₂, -, hy₂⟩
    have h₁ : y₁ = 0 := by
      rcases mem_convexDomStepOp_iff.mp hx₁ with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · linarith [hy₁.1]
    have h₂ : y₂ = 0 := by
      rcases mem_convexDomStepOp_iff.mp hx₂ with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · linarith [hy₂.1]
    simp [h₁, h₂]
  · refine ⟨Set.univ ×ˢ Set.Ioo (-3 / 2 : ℝ) (-1 / 2),
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by norm_num, by norm_num⟩, ?_⟩
    rintro x₁ x₂ y₁ y₂ ⟨hx₁, -, hy₁⟩ ⟨hx₂, -, hy₂⟩
    have h₁ : y₁ = -1 := by
      rcases mem_convexDomStepOp_iff.mp hx₁ with ⟨_, h⟩ | ⟨_, h⟩
      · linarith [hy₁.2]
      · exact h
    have h₂ : y₂ = -1 := by
      rcases mem_convexDomStepOp_iff.mp hx₂ with ⟨_, h⟩ | ⟨_, h⟩
      · linarith [hy₂.2]
      · exact h
    simp [h₁, h₂]

/-- The graph of `convexDomStepOp` is not path-connected. -/
theorem not_isPathConnected_graph_convexDomStepOp :
    ¬ IsPathConnected (MonotoneOperator.graph convexDomStepOp) := by
  intro hconn
  have hpre : IsPreconnected (Prod.snd '' MonotoneOperator.graph convexDomStepOp) :=
    hconn.isConnected.isPreconnected.image Prod.snd continuous_snd.continuousOn
  have h0 : (0 : ℝ) ∈ Prod.snd '' MonotoneOperator.graph convexDomStepOp :=
    ⟨(0, 0), mem_convexDomStepOp_iff.mpr (Or.inl ⟨le_rfl, rfl⟩), rfl⟩
  have hm1 : (-1 : ℝ) ∈ Prod.snd '' MonotoneOperator.graph convexDomStepOp :=
    ⟨(1, -1), mem_convexDomStepOp_iff.mpr (Or.inr ⟨zero_lt_one, rfl⟩), rfl⟩
  have hhalf : (-1 / 2 : ℝ) ∈ Prod.snd '' MonotoneOperator.graph convexDomStepOp :=
    hpre.Icc_subset hm1 h0 ⟨by norm_num, by norm_num⟩
  rcases hhalf with ⟨⟨x, y⟩, hxy, hy⟩
  change y = -1 / 2 at hy
  rcases mem_convexDomStepOp_iff.mp hxy with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

/-- `convexDomStepOp` is not globally monotone on $\mathbb{R}$. -/
theorem not_isSetMonotone_convexDomStepOp :
    ¬ MonotoneOperator.IsSetMonotone convexDomStepOp := by
  rw [isSetMonotone_real_iff]
  intro h
  have h0 : (0 : ℝ) ∈ convexDomStepOp 0 := mem_convexDomStepOp_iff.mpr (Or.inl ⟨le_rfl, rfl⟩)
  have h1 : (-1 : ℝ) ∈ convexDomStepOp 1 := mem_convexDomStepOp_iff.mpr (Or.inr ⟨zero_lt_one, rfl⟩)
  have hineq := h h0 h1
  linarith

/-- Summary of the `convexDomStepOp` sharpness counterexample: convex effective domain and
graphwise local monotonicity without path-connected graph fail to imply global monotonicity. -/
theorem convexDomStepOp_counterexample :
    Convex ℝ (MonotoneOperator.effectiveDomain convexDomStepOp) ∧
      (∀ u v : ℝ, v ∈ convexDomStepOp u → IsHilbertLocallyMonotoneAt convexDomStepOp u v) ∧
      ¬ IsPathConnected (MonotoneOperator.graph convexDomStepOp) ∧
      ¬ MonotoneOperator.IsSetMonotone convexDomStepOp :=
  ⟨convex_effectiveDomain_convexDomStepOp, isHilbertLocallyMonotoneAt_convexDomStepOp,
    not_isPathConnected_graph_convexDomStepOp, not_isSetMonotone_convexDomStepOp⟩

/-- Subdifferential multifunction of the absolute value on $\mathbb{R}$, sending $x < 0$ to
$\{-1\}$, $0$ to $[-1, 1]$, and $x > 0$ to $\{1\}$, serving as a genuinely multi-valued witness
with path-connected graph for the univariate local-to-global monotonicity theorem. -/
noncomputable def absSubdiffMultifunction (x : ℝ) : Set ℝ :=
  if x < 0 then {-1} else if x = 0 then Set.Icc (-1) 1 else {1}

theorem absSubdiffMultifunction_def (x : ℝ) :
    absSubdiffMultifunction x =
      if x < 0 then {-1} else if x = 0 then Set.Icc (-1) 1 else {1} :=
  rfl

@[simp, grind =]
theorem mem_absSubdiffMultifunction_iff {x y : ℝ} :
    y ∈ absSubdiffMultifunction x ↔
      (x < 0 ∧ y = -1) ∨ (x = 0 ∧ y ∈ Set.Icc (-1) 1) ∨ (0 < x ∧ y = 1) := by
  rw [absSubdiffMultifunction_def]
  split_ifs with hxlt hxeq
  · simp [hxlt, hxlt.ne, not_lt.mpr hxlt.le]
  · simp [hxeq]
  · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxlt) (Ne.symm hxeq)
    simp [hxlt, hxeq, hxpos]

/-- `absSubdiffMultifunction` is genuinely multi-valued (`0` has values `-1` and `1`). -/
theorem not_isAtMostSingleValued_absSubdiffMultifunction :
    ¬ MonotoneOperator.IsAtMostSingleValued absSubdiffMultifunction := by
  rw [MonotoneOperator.isAtMostSingleValued_iff]
  intro h
  have hm1 : (-1 : ℝ) ∈ absSubdiffMultifunction 0 := by simp
  have hp1 : (1 : ℝ) ∈ absSubdiffMultifunction 0 := by simp
  have heq : (-1 : ℝ) = 1 := h 0 hm1 hp1
  norm_num at heq

private lemma joinedIn_origin_vertical_absSubdiff {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    JoinedIn (MonotoneOperator.graph absSubdiffMultifunction) (0, 0) (0, y) := by
  refine ⟨{
    toFun := fun t : I ↦ ((0 : ℝ), (t : ℝ) * y)
    continuous_toFun := continuous_const.prodMk (continuous_subtype_val.mul continuous_const)
    source' := by simp
    target' := by simp }, fun t ↦ ?_⟩
  rw [MonotoneOperator.mem_graph_iff, mem_absSubdiffMultifunction_iff]
  dsimp only [Path.coe_mk_mk]
  exact Or.inr (Or.inl ⟨rfl, by nlinarith [t.2.1, t.2.2, hy.1], by nlinarith [t.2.1, t.2.2, hy.2]⟩)

/-- The graph of `absSubdiffMultifunction` is path-connected in $\mathbb{R}^2$. -/
theorem isPathConnected_graph_absSubdiffMultifunction :
    IsPathConnected (MonotoneOperator.graph absSubdiffMultifunction) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ MonotoneOperator.graph absSubdiffMultifunction := by simp
  refine ⟨(0, 0), h00, ?_⟩
  rintro ⟨x, y⟩ hxy
  rcases mem_absSubdiffMultifunction_iff.mp (MonotoneOperator.mem_graph_iff.mp hxy) with
    ⟨hx, rfl⟩ | ⟨rfl, hy⟩ | ⟨hx, rfl⟩
  · refine (joinedIn_origin_vertical_absSubdiff ⟨le_rfl, by norm_num⟩).trans ⟨{
      toFun := fun t : I ↦ ((t : ℝ) * x, (-1 : ℝ))
      continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk continuous_const
      source' := by simp
      target' := by simp }, fun t ↦ ?_⟩
    rw [MonotoneOperator.mem_graph_iff, mem_absSubdiffMultifunction_iff]
    dsimp only [Path.coe_mk_mk]
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · exact Or.inr (Or.inl ⟨by simp [← ht0], le_rfl, by norm_num⟩)
    · exact Or.inl ⟨mul_neg_of_pos_of_neg htpos hx, rfl⟩
  · exact joinedIn_origin_vertical_absSubdiff hy
  · refine (joinedIn_origin_vertical_absSubdiff ⟨by norm_num, le_rfl⟩).trans ⟨{
      toFun := fun t : I ↦ ((t : ℝ) * x, (1 : ℝ))
      continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk continuous_const
      source' := by simp
      target' := by simp }, fun t ↦ ?_⟩
    rw [MonotoneOperator.mem_graph_iff, mem_absSubdiffMultifunction_iff]
    dsimp only [Path.coe_mk_mk]
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · exact Or.inr (Or.inl ⟨by simp [← ht0], by norm_num, le_rfl⟩)
    · exact Or.inr (Or.inr ⟨mul_pos htpos hx, rfl⟩)

/-- `absSubdiffMultifunction` is globally monotone on $\mathbb{R}$. -/
theorem isSetMonotone_absSubdiffMultifunction :
    MonotoneOperator.IsSetMonotone absSubdiffMultifunction := by
  rw [isSetMonotone_real_iff]
  intro x y u v hu hv
  rcases mem_absSubdiffMultifunction_iff.mp hu with ⟨hx, rfl⟩ | ⟨rfl, hu0⟩ | ⟨hx, rfl⟩ <;>
    rcases mem_absSubdiffMultifunction_iff.mp hv with ⟨hy, rfl⟩ | ⟨rfl, hv0⟩ | ⟨hy, rfl⟩
  · simp
  · nlinarith [hv0.1]
  · nlinarith
  · nlinarith [hu0.1]
  · simp
  · nlinarith [hu0.2]
  · nlinarith
  · nlinarith [hv0.2]
  · simp

/-- `absSubdiffMultifunction` is locally monotone around every point of its graph. -/
theorem isHilbertLocallyMonotoneAt_absSubdiffMultifunction :
    ∀ u v : ℝ, v ∈ absSubdiffMultifunction u →
      IsHilbertLocallyMonotoneAt absSubdiffMultifunction u v :=
  fun u v _ ↦
    MonotoneOperator.IsSetMonotone.isHilbertLocallyMonotoneAt
      isSetMonotone_absSubdiffMultifunction u v

end UnivariateRemarksAndWitnesses

/-! ### Planar Counterexample: Local Monotonicity Is Not Global on $\mathbb{R}^2$ -/

section LegazPlanarCounterexample

private lemma ext_iff_fin_two {u v : EuclideanSpace ℝ (Fin 2)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two]

private lemma toLp_two_zero_zero :
    (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 :=
  ext_iff_fin_two.mpr ⟨rfl, rfl⟩

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma continuous_coord_fin_two (i : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma continuous_toLp_two {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (WithLp.toLp 2 ![f x, g x] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- Planar set-valued operator $T : \mathbb{R}^2 \rightrightarrows \mathbb{R}^2$ on
`EuclideanSpace ℝ (Fin 2)` sending $(x, 0)$ with $x \ge 0$ to $\{(0, \max(3x - 1, 0))\}$,
$(0, y)$ with $y \ge 0$ to $\{(-y, 0)\}$, and all other points to $\varnothing$. -/
def legazPlanarOp (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | (0 ≤ p 0 ∧ p 1 = 0 ∧ q = WithLp.toLp 2 ![0, max (3 * p 0 - 1) 0]) ∨
    (p 0 = 0 ∧ 0 ≤ p 1 ∧ q = WithLp.toLp 2 ![-p 1, 0])}

theorem legazPlanarOp_def (p : EuclideanSpace ℝ (Fin 2)) :
    legazPlanarOp p =
      {q | (0 ≤ p 0 ∧ p 1 = 0 ∧ q = WithLp.toLp 2 ![0, max (3 * p 0 - 1) 0]) ∨
        (p 0 = 0 ∧ 0 ≤ p 1 ∧ q = WithLp.toLp 2 ![-p 1, 0])} :=
  rfl

@[simp, grind =]
theorem mem_legazPlanarOp_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ legazPlanarOp p ↔
      (0 ≤ p 0 ∧ p 1 = 0 ∧ q = WithLp.toLp 2 ![0, max (3 * p 0 - 1) 0]) ∨
        (p 0 = 0 ∧ 0 ≤ p 1 ∧ q = WithLp.toLp 2 ![-p 1, 0]) :=
  Iff.rfl

/-- Evaluation of `legazPlanarOp` along the nonnegative first coordinate axis $(x, 0)$, $x \ge 0$.
-/
theorem legazPlanarOp_fst_axis {x : ℝ} (hx : 0 ≤ x) :
    legazPlanarOp (WithLp.toLp 2 ![x, 0]) = {WithLp.toLp 2 ![0, max (3 * x - 1) 0]} := by
  ext q
  simp only [mem_legazPlanarOp_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨-, -, rfl⟩ | ⟨hx0, -, rfl⟩)
    · change WithLp.toLp 2 ![0, max (3 * x - 1) 0] = WithLp.toLp 2 ![0, max (3 * x - 1) 0]
      rfl
    · change x = 0 at hx0
      subst hx0
      refine ext_iff_fin_two.mpr ⟨by norm_num, ?_⟩
      change (0 : ℝ) = max (3 * 0 - 1) 0
      norm_num
  · rintro rfl
    exact Or.inl ⟨hx, rfl, rfl⟩

/-- Evaluation of `legazPlanarOp` along the nonnegative second coordinate axis $(0, y)$, $y \ge 0$.
-/
theorem legazPlanarOp_snd_axis {y : ℝ} (hy : 0 ≤ y) :
    legazPlanarOp (WithLp.toLp 2 ![0, y]) = {WithLp.toLp 2 ![-y, 0]} := by
  ext q
  simp only [mem_legazPlanarOp_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨-, hy0, rfl⟩ | ⟨-, -, rfl⟩)
    · change y = 0 at hy0
      subst hy0
      refine ext_iff_fin_two.mpr ⟨by norm_num, ?_⟩
      change max (3 * (0 : ℝ) - 1) 0 = 0
      norm_num
    · change WithLp.toLp 2 ![-y, 0] = WithLp.toLp 2 ![-y, 0]
      rfl
  · rintro rfl
    exact Or.inr ⟨rfl, hy, rfl⟩

/-- Outside the two nonnegative coordinate half-axes, `legazPlanarOp` evaluates to $\varnothing$. -/
theorem legazPlanarOp_eq_empty {p : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ¬ (0 ≤ p 0 ∧ p 1 = 0)) (h₂ : ¬ (p 0 = 0 ∧ 0 ≤ p 1)) :
    legazPlanarOp p = ∅ := by
  ext q
  simp only [mem_legazPlanarOp_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨hp0, hp1, -⟩ | ⟨hp0, hp1, -⟩)
  · exact h₁ ⟨hp0, hp1⟩
  · exact h₂ ⟨hp0, hp1⟩

/-- `legazPlanarOp` is proper (its graph contains the origin $(0, 0)$). -/
theorem isProper_legazPlanarOp : IsProper legazPlanarOp := by
  rw [isProper_iff_graph_nonempty]
  refine ⟨(0, 0), MonotoneOperator.mem_graph_iff.mpr ?_⟩
  rw [mem_legazPlanarOp_iff]
  refine Or.inr ⟨rfl, le_rfl, ?_⟩
  simp [toLp_two_zero_zero]

/-- The graph of `legazPlanarOp` is path-connected in $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem isPathConnected_graph_legazPlanarOp :
    IsPathConnected (MonotoneOperator.graph legazPlanarOp) := by
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) ∈
      MonotoneOperator.graph legazPlanarOp := by
    rw [MonotoneOperator.mem_graph_iff, mem_legazPlanarOp_iff]
    exact Or.inr ⟨rfl, le_rfl, by simp [toLp_two_zero_zero]⟩
  refine ⟨(0, 0), h00, ?_⟩
  rintro ⟨p, q⟩ hpq
  change q ∈ legazPlanarOp p at hpq
  rcases mem_legazPlanarOp_iff.mp hpq with ⟨hp0, hp1, rfl⟩ | ⟨hp0, hp1, rfl⟩
  · have hcont₁ : Continuous (fun s : I ↦
        (WithLp.toLp 2 ![(s : ℝ) * p 0, 0] : EuclideanSpace ℝ (Fin 2))) :=
      continuous_toLp_two (continuous_subtype_val.mul continuous_const) continuous_const
    have hcont₂ : Continuous (fun s : I ↦
        (WithLp.toLp 2 ![0, max (3 * ((s : ℝ) * p 0) - 1) 0] : EuclideanSpace ℝ (Fin 2))) :=
      continuous_toLp_two continuous_const
        (((continuous_const.mul (continuous_subtype_val.mul continuous_const)).sub
          continuous_const).max continuous_const)
    refine ⟨{
      toFun := fun s : I ↦
        (WithLp.toLp 2 ![(s : ℝ) * p 0, 0],
          WithLp.toLp 2 ![0, max (3 * ((s : ℝ) * p 0) - 1) 0])
      continuous_toFun := hcont₁.prodMk hcont₂
      source' := by
        refine Prod.ext (ext_iff_fin_two.mpr ⟨by simp, rfl⟩) ?_
        refine ext_iff_fin_two.mpr ⟨rfl, ?_⟩
        change max (3 * (((0 : I) : ℝ) * p 0) - 1) 0 = 0
        simp only [Icc.coe_zero, zero_mul, mul_zero, zero_sub]
        norm_num
      target' := by
        refine Prod.ext ?_ ?_
        · exact ext_iff_fin_two.mpr ⟨by simp, hp1.symm⟩
        · simp [Icc.coe_one] }, fun s ↦ ?_⟩
    rw [MonotoneOperator.mem_graph_iff, mem_legazPlanarOp_iff]
    dsimp only [Path.coe_mk_mk]
    exact Or.inl ⟨mul_nonneg s.2.1 hp0, rfl, rfl⟩
  · have hcont₁ : Continuous (fun s : I ↦
        (WithLp.toLp 2 ![0, (s : ℝ) * p 1] : EuclideanSpace ℝ (Fin 2))) :=
      continuous_toLp_two continuous_const (continuous_subtype_val.mul continuous_const)
    have hcont₂ : Continuous (fun s : I ↦
        (WithLp.toLp 2 ![-((s : ℝ) * p 1), 0] : EuclideanSpace ℝ (Fin 2))) :=
      continuous_toLp_two ((continuous_subtype_val.mul continuous_const).neg) continuous_const
    refine ⟨{
      toFun := fun s : I ↦
        (WithLp.toLp 2 ![0, (s : ℝ) * p 1], WithLp.toLp 2 ![-((s : ℝ) * p 1), 0])
      continuous_toFun := hcont₁.prodMk hcont₂
      source' := by
        exact Prod.ext
          (ext_iff_fin_two.mpr ⟨rfl, by simp⟩)
          (ext_iff_fin_two.mpr ⟨by simp, rfl⟩)
      target' := by
        refine Prod.ext ?_ ?_
        · exact ext_iff_fin_two.mpr ⟨hp0.symm, by simp⟩
        · simp [Icc.coe_one] }, fun s ↦ ?_⟩
    rw [MonotoneOperator.mem_graph_iff, mem_legazPlanarOp_iff]
    dsimp only [Path.coe_mk_mk]
    exact Or.inr ⟨rfl, mul_nonneg s.2.1 hp1, rfl⟩

private lemma isHilbertMonotoneRel_legazPlanarOp_pos_fst :
    IsHilbertMonotoneRel legazPlanarOp
      {r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | 0 < r.1 0} := by
  rw [isHilbertMonotoneRel_iff]
  rintro p₁ p₂ q₁ q₂ ⟨hp₁, hpos₁⟩ ⟨hp₂, hpos₂⟩
  change q₁ ∈ legazPlanarOp p₁ at hp₁
  change q₂ ∈ legazPlanarOp p₂ at hp₂
  change 0 < p₁ 0 at hpos₁
  change 0 < p₂ 0 at hpos₂
  have h₁ : p₁ 1 = 0 ∧ q₁ 0 = 0 := by
    rcases mem_legazPlanarOp_iff.mp hp₁ with ⟨-, hp1, rfl⟩ | ⟨hp0, -, -⟩
    · exact ⟨hp1, rfl⟩
    · linarith
  have h₂ : p₂ 1 = 0 ∧ q₂ 0 = 0 := by
    rcases mem_legazPlanarOp_iff.mp hp₂ with ⟨-, hp1, rfl⟩ | ⟨hp0, -, -⟩
    · exact ⟨hp1, rfl⟩
    · linarith
  rw [inner_fin_two]
  simp [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma isHilbertMonotoneRel_legazPlanarOp_pos_snd :
    IsHilbertMonotoneRel legazPlanarOp
      {r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | 0 < r.1 1} := by
  rw [isHilbertMonotoneRel_iff]
  rintro p₁ p₂ q₁ q₂ ⟨hp₁, hpos₁⟩ ⟨hp₂, hpos₂⟩
  change q₁ ∈ legazPlanarOp p₁ at hp₁
  change q₂ ∈ legazPlanarOp p₂ at hp₂
  change 0 < p₁ 1 at hpos₁
  change 0 < p₂ 1 at hpos₂
  have h₁ : p₁ 0 = 0 ∧ q₁ 1 = 0 := by
    rcases mem_legazPlanarOp_iff.mp hp₁ with ⟨-, hp1, -⟩ | ⟨hp0, -, rfl⟩
    · linarith
    · exact ⟨hp0, rfl⟩
  have h₂ : p₂ 0 = 0 ∧ q₂ 1 = 0 := by
    rcases mem_legazPlanarOp_iff.mp hp₂ with ⟨-, hp1, -⟩ | ⟨hp0, -, rfl⟩
    · linarith
    · exact ⟨hp0, rfl⟩
  rw [inner_fin_two]
  simp [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma mem_legazPlanarOp_small_fst {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : q ∈ legazPlanarOp p) (habs : |p 0| < 1 / 3) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 * p 1 = 0 ∧ q 0 = -p 1 ∧ q 1 = 0 := by
  have hp0_lt : p 0 < 1 / 3 := (abs_lt.mp habs).2
  rcases mem_legazPlanarOp_iff.mp hpq with ⟨hp0, hp1, rfl⟩ | ⟨hp0, hp1, rfl⟩
  · have hmax : max (3 * p 0 - 1) 0 = 0 := max_eq_right (by linarith)
    refine ⟨hp0, hp1.ge, by simp [hp1], ?_, ?_⟩
    · change (0 : ℝ) = -p 1
      simp [hp1]
    · change max (3 * p 0 - 1) 0 = 0
      exact hmax
  · exact ⟨hp0.ge, hp1, by simp [hp0], rfl, rfl⟩

private lemma isHilbertMonotoneRel_legazPlanarOp_small_fst :
    IsHilbertMonotoneRel legazPlanarOp
      {r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | |r.1 0| < 1 / 3} := by
  rw [isHilbertMonotoneRel_iff]
  rintro p₁ p₂ q₁ q₂ ⟨hp₁, habs₁⟩ ⟨hp₂, habs₂⟩
  rcases mem_legazPlanarOp_small_fst (MonotoneOperator.mem_graph_iff.mp hp₁) habs₁ with
    ⟨hp₁0, hp₁1, hmul₁, hq₁0, hq₁1⟩
  rcases mem_legazPlanarOp_small_fst (MonotoneOperator.mem_graph_iff.mp hp₂) habs₂ with
    ⟨hp₂0, hp₂1, hmul₂, hq₂0, hq₂1⟩
  rw [inner_fin_two]
  change 0 ≤ (q₁ 0 - q₂ 0) * (p₁ 0 - p₂ 0) + (q₁ 1 - q₂ 1) * (p₁ 1 - p₂ 1)
  rw [hq₁0, hq₂0, hq₁1, hq₂1]
  nlinarith

/-- `legazPlanarOp` is locally monotone around every point of its graph. -/
theorem isHilbertLocallyMonotoneAt_legazPlanarOp :
    ∀ u v : EuclideanSpace ℝ (Fin 2),
      v ∈ legazPlanarOp u → IsHilbertLocallyMonotoneAt legazPlanarOp u v := by
  intro u v huv
  by_cases hu0 : 0 < u 0
  · exact isHilbertMonotoneRel_legazPlanarOp_pos_fst.isHilbertLocallyMonotoneAt_of_isOpen
      (isOpen_lt continuous_const ((continuous_coord_fin_two 0).comp continuous_fst)) hu0
  · by_cases hu1 : 0 < u 1
    · exact isHilbertMonotoneRel_legazPlanarOp_pos_snd.isHilbertLocallyMonotoneAt_of_isOpen
        (isOpen_lt continuous_const ((continuous_coord_fin_two 1).comp continuous_fst)) hu1
    · have hu0_eq : u 0 = 0 := by
        rcases mem_legazPlanarOp_iff.mp huv with ⟨h0, -, -⟩ | ⟨h0, -, -⟩
        · linarith
        · exact h0
      have habs : |u 0| < 1 / 3 := by
        rw [hu0_eq, abs_zero]
        norm_num
      exact isHilbertMonotoneRel_legazPlanarOp_small_fst.isHilbertLocallyMonotoneAt_of_isOpen
        (isOpen_lt (((continuous_coord_fin_two 0).comp continuous_fst).abs) continuous_const) habs

/-- `legazPlanarOp` fails to be globally monotone on $\mathbb{R}^2$, witnessed at $(1, 0)$ and
$(0, 1)$ where $\langle (1, 0) - (0, 1), (0, 2) - (-1, 0) \rangle = -1 < 0$. -/
theorem not_isSetMonotone_legazPlanarOp :
    ¬ MonotoneOperator.IsSetMonotone legazPlanarOp := by
  rw [MonotoneOperator.isSetMonotone_iff]
  intro h
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let q₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have h₁ : q₁ ∈ legazPlanarOp p₁ := by
    rw [mem_legazPlanarOp_iff]
    refine Or.inl ⟨zero_le_one, rfl, ext_iff_fin_two.mpr ⟨rfl, ?_⟩⟩
    change (2 : ℝ) = max (3 * 1 - 1) 0
    norm_num
  have h₂ : q₂ ∈ legazPlanarOp p₂ := by
    rw [mem_legazPlanarOp_iff]
    exact Or.inr ⟨rfl, zero_le_one, rfl⟩
  have hineq : 0 ≤ ⟪p₁ - p₂, q₁ - q₂⟫_ℝ := h h₁ h₂
  rw [inner_fin_two] at hineq
  change 0 ≤ ((1 : ℝ) - 0) * (0 - -1) + (0 - 1) * (2 - 0) at hineq
  norm_num at hineq

/-- There exists a proper planar set-valued operator on `EuclideanSpace ℝ (Fin 2)` whose graph is
path-connected and locally monotone around every graph point, yet which is not globally monotone. -/
theorem exists_planar_pathConnected_locallyMonotone_not_isSetMonotone :
    ∃ T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsProper T ∧
        IsPathConnected (MonotoneOperator.graph T) ∧
        (∀ u v : EuclideanSpace ℝ (Fin 2), v ∈ T u → IsHilbertLocallyMonotoneAt T u v) ∧
        ¬ MonotoneOperator.IsSetMonotone T :=
  ⟨legazPlanarOp, isProper_legazPlanarOp, isPathConnected_graph_legazPlanarOp,
    isHilbertLocallyMonotoneAt_legazPlanarOp, not_isSetMonotone_legazPlanarOp⟩

/-- Dual-pairing planar counterexample on `EuclideanSpace ℝ (Fin 2)` obtained via the
Fréchet–Riesz pushforward `MonotoneOperator.toDualOp legazPlanarOp`. -/
theorem exists_planar_pathConnected_locallyMonotone_not_isGlobalMonotone :
    ∃ T : EuclideanSpace ℝ (Fin 2) → Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsProper T ∧
        IsPathConnected (MonotoneOperator.graph T) ∧
        (∀ (u : EuclideanSpace ℝ (Fin 2)) (uStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
          uStar ∈ T u → IsLocallyMonotoneAt T u uStar) ∧
        ¬ IsGlobalMonotone T := by
  refine ⟨MonotoneOperator.toDualOp legazPlanarOp, ?_, ?_, ?_, ?_⟩
  · rw [isProper_iff, MonotoneOperator.effectiveDomain_toDualOp]
    exact isProper_legazPlanarOp
  · rw [MonotoneOperator.graph_toDualOp]
    exact isPathConnected_graph_legazPlanarOp.image
      (continuous_id.prodMap
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous)
  · rintro u _ ⟨v, hv, rfl⟩
    exact isHilbertLocallyMonotoneAt_iff_toDualOp.mp
      (isHilbertLocallyMonotoneAt_legazPlanarOp u v hv)
  · rw [isGlobalMonotone_iff_isDualMonotone, MonotoneOperator.isDualMonotone_toDualOp_iff]
    exact not_isSetMonotone_legazPlanarOp

end LegazPlanarCounterexample

end Papers.arxiv_2403_20227
