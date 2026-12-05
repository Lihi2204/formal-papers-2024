module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, O. Zavarzina, "Strong Law of
   Large Numbers for Random Sets in Banach spaces", arXiv:2410.04832,
   https://arxiv.org/abs/2410.04832v1, DOI: https://doi.org/10.1007/s13398-025-01776-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ClosedBoundedConvex
public import PaperLib.Geometry.Convex.RadstromEmbedding
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Quotient Cone `BC(X)` and Rådström Embedding on the Dual Unit Sphere

This module formalizes the Hausdorff metric cone preliminaries and the dual-unit-sphere Rådström
embedding from V. Kadets and O. Zavarzina, *"Strong Law of Large Numbers for Random Sets in Banach
spaces"*, `arXiv:2410.04832v1` (`arXiv:2410.04832`).

## Main declarations

- `Papers.arxiv_2410_04832.isBounded_add_sets`,
  `Papers.arxiv_2410_04832.oneSidedHausdorffDist_le_iff_forall_exists_norm_sub_lt`,
  `Papers.arxiv_2410_04832.hausdorffDist_eq_zero_iff_closure_eq_closure`,
  `Papers.arxiv_2410_04832.closure_eq_closure_iff_ofBoundedConvex_eq`,
  `Papers.arxiv_2410_04832.hausdorffDist_eq_zero_iff_ofBoundedConvex_eq`,
  `Papers.arxiv_2410_04832.ofBoundedConvex_add`,
  `Papers.arxiv_2410_04832.ofBoundedConvex_smul`,
  `Papers.arxiv_2410_04832.ofBoundedConvex_smul_of_pos`: Hausdorff geometry and identification of
  the quotient cone $BC(X) = bc(X) / {\approx}$ with `ClosedBoundedConvex X`.
- `Papers.arxiv_2410_04832.RadstromSpace`,
  `Papers.arxiv_2410_04832.singletonToRadstromL`,
  `Papers.arxiv_2410_04832.radstromEmb`,
  `Papers.arxiv_2410_04832.radstromPushforwardL`: the Rådström target space
  $Z(X) = C_b(S_{X^*}, \mathbb{R})$, the Rådström embedding $R : BC(X) \to Z(X)$, singleton
  embedding, and continuous linear pushforward, together with cone linearity, unconditional
  Hausdorff isometry, and closed convex range.

## Source correspondence

- `main.tex` (`\label{prelim}`, `main.tex:151-206`):
  - `main.tex:151-188`: `isBounded_add_sets`,
    `oneSidedHausdorffDist_le_iff_forall_exists_norm_sub_lt`,
    `hausdorffDist_eq_zero_iff_closure_eq_closure`,
    `closure_eq_closure_iff_ofBoundedConvex_eq`,
    `hausdorffDist_eq_zero_iff_ofBoundedConvex_eq`, `ofBoundedConvex_add`,
    `ofBoundedConvex_smul`, `ofBoundedConvex_smul_of_pos`.
  - `\label{def-radstr}` (`main.tex:192-206`): `RadstromSpace`, `radstromEmb`, `radstromEmb_apply`,
    `radstromEmb_ofBoundedConvex_apply`, `radstromEmb_linear_comb`, `isometry_radstromEmb`,
    `dist_radstromEmb`, `norm_radstromEmb_sub`, `norm_radstromEmb`, `convex_range_radstromEmb`,
    `isClosed_range_radstromEmb`, `singletonToRadstromL`, `radstromPushforwardL`.

## Formalization Notes

None. Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_04832

open Filter Metric Set
open scoped Topology ENNReal NNReal Pointwise

/-! ### 1. Basic Facts, Hausdorff Distance, and the Quotient Cone `BC(X)` -/

section QuotientCone

/-- Minkowski sum of two bounded subsets of a seminormed group is bounded. -/
theorem isBounded_add_sets {X : Type*} [SeminormedAddCommGroup X] {A B : Set X}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (A + B) := by
  obtain ⟨M₁, _, hM₁⟩ := hA.exists_pos_norm_le
  obtain ⟨M₂, _, hM₂⟩ := hB.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : X)) (r := M₁ + M₂)).subset ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le a b).trans (add_le_add (hM₁ a ha) (hM₂ b hb))

private lemma closure_add_closure_eq {X : Type*} [SeminormedAddCommGroup X] (A B : Set X) :
    closure (closure A + closure B) = closure (A + B) := by
  refine subset_antisymm ?_ (closure_mono (add_subset_add subset_closure subset_closure))
  refine closure_minimal ?_ isClosed_closure
  calc
    closure A + closure B
      = (fun p : X × X ↦ p.1 + p.2) '' (closure A ×ˢ closure B) := by rw [← add_image_prod]
    _ = (fun p : X × X ↦ p.1 + p.2) '' closure (A ×ˢ B) := by rw [closure_prod_eq]
    _ ⊆ closure ((fun p : X × X ↦ p.1 + p.2) '' (A ×ˢ B)) :=
        image_closure_subset_closure_image continuous_add
    _ = closure (A + B) := by rw [add_image_prod]

/-- Epsilon-approximation characterization of the one-sided Hausdorff distance. -/
theorem oneSidedHausdorffDist_le_iff_forall_exists_norm_sub_lt {X : Type*}
    [SeminormedAddCommGroup X] {A B : Set X} (hA : A.Nonempty) (hB : Bornology.IsBounded B)
    {r : ℝ} (hr : 0 ≤ r) :
    Metric.oneSidedHausdorffDist A B ≤ r ↔
      ∀ b ∈ B, ∀ ε > 0, ∃ a ∈ A, ‖a - b‖ < r + ε := by
  rw [Metric.oneSidedHausdorffDist_le_iff hA hB hr]
  refine forall₂_congr fun b _ ↦ ⟨fun hle ε hε ↦ ?_, fun h ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  · obtain ⟨a, ha, hd⟩ :=
      (Metric.infDist_lt_iff hA).mp (lt_of_le_of_lt hle (lt_add_of_pos_right r hε))
    exact ⟨a, ha, by rwa [dist_comm, dist_eq_norm] at hd⟩
  · obtain ⟨a, ha, hd⟩ := h ε hε
    exact (Metric.infDist_lt_iff hA).mpr ⟨a, ha, by rwa [dist_comm, dist_eq_norm]⟩

/-- Nonempty bounded subsets of a normed space have Hausdorff distance zero iff their closures
coincide. -/
theorem hausdorffDist_eq_zero_iff_closure_eq_closure {X : Type*} [NormedAddCommGroup X]
    {A B : Set X} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B) :
    Metric.hausdorffDist A B = 0 ↔ closure A = closure B :=
  Metric.hausdorffDist_zero_iff_closure_eq_closure
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd)

/-- Nonempty bounded convex subsets have equal closures iff they agree under `ofBoundedConvex`. -/
theorem closure_eq_closure_iff_ofBoundedConvex_eq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {A B : Set X}
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_ne : A.Nonempty)
    (hB_conv : Convex ℝ B) (hB_bdd : Bornology.IsBounded B) (hB_ne : B.Nonempty) :
    closure A = closure B ↔
      ClosedBoundedConvex.ofBoundedConvex A hA_conv hA_bdd hA_ne =
        ClosedBoundedConvex.ofBoundedConvex B hB_conv hB_bdd hB_ne := by
  rw [← ClosedBoundedConvex.coe_injective.eq_iff, ClosedBoundedConvex.coe_ofBoundedConvex,
    ClosedBoundedConvex.coe_ofBoundedConvex]

/-- Quotient identification of bounded nonempty convex sets by Hausdorff distance zero. -/
theorem hausdorffDist_eq_zero_iff_ofBoundedConvex_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A B : Set X}
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_ne : A.Nonempty)
    (hB_conv : Convex ℝ B) (hB_bdd : Bornology.IsBounded B) (hB_ne : B.Nonempty) :
    Metric.hausdorffDist A B = 0 ↔
      ClosedBoundedConvex.ofBoundedConvex A hA_conv hA_bdd hA_ne =
        ClosedBoundedConvex.ofBoundedConvex B hB_conv hB_bdd hB_ne :=
  (hausdorffDist_eq_zero_iff_closure_eq_closure hA_ne hB_ne hA_bdd hB_bdd).trans
    (closure_eq_closure_iff_ofBoundedConvex_eq hA_conv hA_bdd hA_ne hB_conv hB_bdd hB_ne)

/-- Compatibility of `ofBoundedConvex` with Minkowski addition: `[A] + [B] = [A + B]`. -/
theorem ofBoundedConvex_add {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : Set X}
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_ne : A.Nonempty)
    (hB_conv : Convex ℝ B) (hB_bdd : Bornology.IsBounded B) (hB_ne : B.Nonempty) :
    ClosedBoundedConvex.ofBoundedConvex A hA_conv hA_bdd hA_ne +
        ClosedBoundedConvex.ofBoundedConvex B hB_conv hB_bdd hB_ne =
      ClosedBoundedConvex.ofBoundedConvex (A + B) (hA_conv.add hB_conv)
        (isBounded_add_sets hA_bdd hB_bdd) (hA_ne.add hB_ne) := by
  apply ClosedBoundedConvex.ext
  rw [ClosedBoundedConvex.coe_add, ClosedBoundedConvex.coe_ofBoundedConvex,
    ClosedBoundedConvex.coe_ofBoundedConvex, ClosedBoundedConvex.coe_ofBoundedConvex]
  exact closure_add_closure_eq A B

/-- Compatibility of `ofBoundedConvex` with real scalar dilation: `t • [A] = [t • A]`. -/
theorem ofBoundedConvex_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : ℝ) {A : Set X}
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_ne : A.Nonempty) :
    t • ClosedBoundedConvex.ofBoundedConvex A hA_conv hA_bdd hA_ne =
      ClosedBoundedConvex.ofBoundedConvex (t • A) (hA_conv.smul t)
        (hA_bdd.smul₀ t) hA_ne.smul_set := by
  refine ClosedBoundedConvex.ext ?_
  rw [ClosedBoundedConvex.coe_smul, ClosedBoundedConvex.coe_ofBoundedConvex,
    ClosedBoundedConvex.coe_ofBoundedConvex]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Set.zero_smul_set hA_ne.closure, Set.zero_smul_set hA_ne]
    exact (isClosed_singleton (x := (0 : X))).closure_eq.symm
  · exact (Homeomorph.smulOfNeZero t ht).image_closure A

/-- Compatibility of `ofBoundedConvex` with positive scalar dilation (`0 < t`). -/
theorem ofBoundedConvex_smul_of_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : ℝ} (_ht : 0 < t) {A : Set X}
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hA_ne : A.Nonempty) :
    t • ClosedBoundedConvex.ofBoundedConvex A hA_conv hA_bdd hA_ne =
      ClosedBoundedConvex.ofBoundedConvex (t • A) (hA_conv.smul t)
        (hA_bdd.smul₀ t) hA_ne.smul_set :=
  ofBoundedConvex_smul t hA_conv hA_bdd hA_ne

end QuotientCone

/-! ### 2. Rådström Embedding on the Dual Unit Sphere -/

/-- The Rådström target Banach space $Z(X) = C_b(S_{X^*}, \mathbb{R})$ with the supremum norm. -/
abbrev RadstromSpace (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Type _ :=
  BoundedContinuousFunction (Metric.sphere (0 : StrongDual ℝ X) 1) ℝ

/-- Continuous linear map embedding vectors $x \in X$ into `RadstromSpace X` as
$x^* \mapsto x^*(x)$. -/
noncomputable def singletonToRadstromL (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →L[ℝ] RadstromSpace X :=
  ClosedBoundedConvex.radstromToSphereL.comp
    (ClosedBoundedConvex.singletonRadstromLI (V := X)).toContinuousLinearMap

/-- Definitional unfolding of `singletonToRadstromL`. -/
theorem singletonToRadstromL_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    singletonToRadstromL X =
      ClosedBoundedConvex.radstromToSphereL.comp
        (ClosedBoundedConvex.singletonRadstromLI (V := X)).toContinuousLinearMap := by rfl

section RadstromSeminormed

variable {X Y ι : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Zero scalar dilation in `ClosedBoundedConvex X` gives `0` (`{0}`). -/
@[simp]
theorem zero_smul_closedBoundedConvex [T1Space X] (A : ClosedBoundedConvex X) :
    (0 : ℝ) • A = 0 :=
  ClosedBoundedConvex.ext (by simp [Set.zero_smul_set A.nonempty])

/-- The Rådström embedding $R : BC(X) \to Z(X)$, $(R(A))(x^*) = \sup_{a \in A} x^*(a)$. -/
noncomputable def radstromEmb (A : ClosedBoundedConvex X) : RadstromSpace X :=
  A.sphereRadstromEmbedding

/-- Definitional unfolding of `radstromEmb`. -/
theorem radstromEmb_def (A : ClosedBoundedConvex X) :
    radstromEmb A = A.sphereRadstromEmbedding := by rfl

/-- Pointwise evaluation of `radstromEmb`: $(R(A))(x^*) = \sup_{a \in A} x^*(a)$. -/
@[simp]
theorem radstromEmb_apply (A : ClosedBoundedConvex X)
    (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    radstromEmb A xStar = sSup (xStar.1 '' (A : Set X)) := by
  rw [radstromEmb_def, ClosedBoundedConvex.sphereRadstromEmbedding_apply,
    ClosedBoundedConvex.supportFun_def]

/-- Pointwise evaluation of `radstromEmb` via `ClosedBoundedConvex.supportFun`. -/
theorem radstromEmb_apply_eq_supportFun (A : ClosedBoundedConvex X)
    (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    radstromEmb A xStar = A.supportFun xStar.1 := by
  rw [radstromEmb_def, ClosedBoundedConvex.sphereRadstromEmbedding_apply]

/-- Consistency across closure: $\sup_{a \in \overline{s}} x^*(a) = \sup_{a \in s} x^*(a)$. -/
theorem radstromEmb_ofBoundedConvex_apply (s : Set X) (hs_conv : Convex ℝ s)
    (hs_bdd : Bornology.IsBounded s) (hs_ne : s.Nonempty)
    (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    radstromEmb (ClosedBoundedConvex.ofBoundedConvex s hs_conv hs_bdd hs_ne) xStar =
      sSup (xStar.1 '' s) := by
  rw [radstromEmb_apply_eq_supportFun, ClosedBoundedConvex.supportFun_ofBoundedConvex]

/-- `radstromEmb` maps `{0}` to `0`. -/
@[simp]
theorem radstromEmb_zero [T1Space X] : radstromEmb (0 : ClosedBoundedConvex X) = 0 :=
  ClosedBoundedConvex.sphereRadstromEmbedding_zero

/-- `radstromEmb` is additive under closure-Minkowski addition. -/
@[simp]
theorem radstromEmb_add (A B : ClosedBoundedConvex X) :
    radstromEmb (A + B) = radstromEmb A + radstromEmb B :=
  ClosedBoundedConvex.sphereRadstromEmbedding_add A B

/-- `radstromEmb` commutes with finite closure-Minkowski sums. -/
theorem radstromEmb_finset_sum [T1Space X] (s : Finset ι) (F : ι → ClosedBoundedConvex X) :
    radstromEmb (∑ i ∈ s, F i) = ∑ i ∈ s, radstromEmb (F i) :=
  ClosedBoundedConvex.sphereRadstromEmbedding_finset_sum s F

/-- `radstromEmb` commutes with nonnegative real scalar dilation (`0 ≤ t`). -/
theorem radstromEmb_smul_of_nonneg [T1Space X] {t : ℝ} (ht : 0 ≤ t) (A : ClosedBoundedConvex X) :
    radstromEmb (t • A) = t • radstromEmb A :=
  ClosedBoundedConvex.sphereRadstromEmbedding_smul_of_nonneg ht A

/-- Cone-linearity of `radstromEmb`: $R(tA + sB) = t R(A) + s R(B)$ for $t, s \ge 0$. -/
theorem radstromEmb_linear_comb [T1Space X] {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (A B : ClosedBoundedConvex X) :
    radstromEmb (t • A + s • B) = t • radstromEmb A + s • radstromEmb B := by
  rw [radstromEmb_add, radstromEmb_smul_of_nonneg ht, radstromEmb_smul_of_nonneg hs]

/-- Continuous linear operator on Rådström spaces induced by $T : X \to Y$. -/
noncomputable def radstromPushforwardL (T : X →L[ℝ] Y) : RadstromSpace X →L[ℝ] RadstromSpace Y :=
  ClosedBoundedConvex.radstromToSphereL.comp
    ((ClosedBoundedConvex.radstromMapL T).comp
      (ClosedBoundedConvex.sphereToRadstromLI (V := X)).toContinuousLinearMap)

/-- Definitional unfolding of `radstromPushforwardL`. -/
theorem radstromPushforwardL_def (T : X →L[ℝ] Y) :
    radstromPushforwardL T =
      ClosedBoundedConvex.radstromToSphereL.comp
        ((ClosedBoundedConvex.radstromMapL T).comp
          (ClosedBoundedConvex.sphereToRadstromLI (V := X)).toContinuousLinearMap) := by rfl

/-- `radstromPushforwardL T` intertwines `radstromEmb` with `ClosedBoundedConvex.map T`. -/
@[simp]
theorem radstromPushforwardL_radstromEmb (T : X →L[ℝ] Y) (A : ClosedBoundedConvex X) :
    radstromPushforwardL T (radstromEmb A) = radstromEmb (A.map T) := by
  simp [radstromPushforwardL_def, radstromEmb_def]

/-- The operator norm of `radstromPushforwardL T` is bounded by `‖T‖`. -/
theorem norm_radstromPushforwardL_le (T : X →L[ℝ] Y) : ‖radstromPushforwardL T‖ ≤ ‖T‖ := by
  let S := (ClosedBoundedConvex.sphereToRadstromLI (V := X)).toContinuousLinearMap
  let M := ClosedBoundedConvex.radstromMapL T
  let R := ClosedBoundedConvex.radstromToSphereL (V := Y)
  have h1 : ‖R.comp (M.comp S)‖ ≤ ‖R‖ * ‖M.comp S‖ := ContinuousLinearMap.opNorm_comp_le R _
  have h2 : ‖M.comp S‖ ≤ ‖M‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le M S
  have hR : ‖R‖ ≤ 1 := ClosedBoundedConvex.norm_radstromToSphereL_le
  have hM : ‖M‖ ≤ ‖T‖ := ClosedBoundedConvex.norm_radstromMapL_le T
  have hS : ‖S‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  change ‖R.comp (M.comp S)‖ ≤ ‖T‖
  have hMS : ‖M.comp S‖ ≤ ‖T‖ :=
    h2.trans ((mul_le_mul hM hS (norm_nonneg S) (norm_nonneg T)).trans_eq (mul_one _))
  exact h1.trans ((mul_le_mul hR hMS (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

end RadstromSeminormed

section RadstromNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Evaluating `singletonToRadstromL X x` at $x^* \in S_{X^*}$ gives $x^*(x)$. -/
@[simp]
theorem singletonToRadstromL_apply (x : X) (xStar : Metric.sphere (0 : StrongDual ℝ X) 1) :
    singletonToRadstromL X x xStar = xStar.1 x := by
  rw [singletonToRadstromL_def, ContinuousLinearMap.comp_apply,
    ClosedBoundedConvex.radstromToSphereL_apply, LinearIsometry.coe_toContinuousLinearMap,
    ClosedBoundedConvex.singletonRadstromLI_apply]

/-- `radstromEmb` on a singleton `{x}` equals `singletonToRadstromL X x`. -/
theorem radstromEmb_singleton (x : X) :
    radstromEmb (ClosedBoundedConvex.singleton x) = singletonToRadstromL X x := by
  ext xStar
  simp [ClosedBoundedConvex.coe_singleton]

/-- Unconditional Rådström isometry into `RadstromSpace X`. -/
theorem isometry_radstromEmb : Isometry (radstromEmb (X := X)) :=
  ClosedBoundedConvex.isometry_sphereRadstromEmbedding

/-- `radstromEmb` is injective on `ClosedBoundedConvex X`. -/
theorem radstromEmb_injective : Function.Injective (radstromEmb (X := X)) :=
  ClosedBoundedConvex.sphereRadstromEmbedding_injective

/-- Two closed bounded convex sets have equal Rådström embeddings iff they are equal. -/
@[simp]
theorem radstromEmb_inj {A B : ClosedBoundedConvex X} : radstromEmb A = radstromEmb B ↔ A = B :=
  radstromEmb_injective.eq_iff

/-- Subset inclusion on `ClosedBoundedConvex X` corresponds to pointwise inequality of
`radstromEmb`. -/
theorem le_iff_radstromEmb_le {A B : ClosedBoundedConvex X} :
    A ≤ B ↔ radstromEmb A ≤ radstromEmb B :=
  ClosedBoundedConvex.le_iff_sphereRadstromEmbedding_le

/-- Distance in `RadstromSpace X` equals Hausdorff distance on `ClosedBoundedConvex X`. -/
@[simp]
theorem dist_radstromEmb (A B : ClosedBoundedConvex X) :
    dist (radstromEmb A) (radstromEmb B) = dist A B :=
  ClosedBoundedConvex.dist_sphereRadstromEmbedding A B

/-- Uniform norm of `radstromEmb A - radstromEmb B` equals `dist A B`. -/
@[simp]
theorem norm_radstromEmb_sub (A B : ClosedBoundedConvex X) :
    ‖radstromEmb A - radstromEmb B‖ = dist A B :=
  ClosedBoundedConvex.norm_sphereRadstromEmbedding_sub A B

/-- Uniform norm of `radstromEmb A` equals `ClosedBoundedConvex.normSet (A : Set X)`. -/
@[simp]
theorem norm_radstromEmb (A : ClosedBoundedConvex X) :
    ‖radstromEmb A‖ = ClosedBoundedConvex.normSet (A : Set X) :=
  ClosedBoundedConvex.norm_sphereRadstromEmbedding_eq_normSet A

/-- Hausdorff distance from `A` to `0` (`{0}`) equals `ClosedBoundedConvex.normSet (A : Set X)`. -/
@[simp]
theorem dist_zero_right_eq_normSet (A : ClosedBoundedConvex X) :
    dist A 0 = ClosedBoundedConvex.normSet (A : Set X) := by
  rw [← dist_radstromEmb, radstromEmb_zero, dist_zero_right, norm_radstromEmb]

/-- Hausdorff distance from `0` (`{0}`) to `A` equals `ClosedBoundedConvex.normSet (A : Set X)`. -/
@[simp]
theorem dist_zero_left_eq_normSet (A : ClosedBoundedConvex X) :
    dist 0 A = ClosedBoundedConvex.normSet (A : Set X) := by
  rw [dist_comm, dist_zero_right_eq_normSet]

/-- For a singleton `{x}`, `normSet` equals `‖x‖`. -/
@[simp]
theorem normSet_singleton (x : X) :
    ClosedBoundedConvex.normSet ({x} : Set X) = ‖x‖ := by
  have h := dist_zero_right_eq_normSet (ClosedBoundedConvex.singleton x)
  rw [← ClosedBoundedConvex.singleton_zero, ClosedBoundedConvex.dist_singleton, dist_zero_right,
    ClosedBoundedConvex.coe_singleton] at h
  exact h.symm

/-- For the zero set `(0 : Set X) = {0}`, `normSet` equals `0`. -/
@[simp]
theorem normSet_zero_set : ClosedBoundedConvex.normSet (0 : Set X) = 0 := by
  change ClosedBoundedConvex.normSet ({(0 : X)} : Set X) = 0
  simp

/-- The image cone `Set.range radstromEmb` is convex in `RadstromSpace X`. -/
theorem convex_range_radstromEmb : Convex ℝ (Set.range (radstromEmb (X := X))) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ a b ha hb _
  exact ⟨a • A + b • B, radstromEmb_linear_comb ha hb A B⟩

/-- When $X$ is a Banach space, `Set.range radstromEmb` is closed in `RadstromSpace X`. -/
theorem isClosed_range_radstromEmb [CompleteSpace X] :
    IsClosed (Set.range (radstromEmb (X := X))) :=
  ClosedBoundedConvex.isClosed_range_sphereRadstromEmbedding

end RadstromNormed

end Papers.arxiv_2410_04832
