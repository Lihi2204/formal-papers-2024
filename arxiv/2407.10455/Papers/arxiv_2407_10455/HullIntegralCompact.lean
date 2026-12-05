module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively L-weakly
   compact sets of operators", arXiv:2407.10455, https://arxiv.org/abs/2407.10455v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_10455.Defs

import PaperLib.Analysis.NormedSpace.WeakCompactHull
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Module.WeakSpace.Approximation

/-!
# Hulls, Closures, Bochner Integrals, and Totally Bounded Collective Sets

Formalization of `arXiv:2407.10455v1` (Eduard Emelyanov, *On collectively L-weakly compact sets
of operators*, Section 2, up to Theorem `CLWC-compact`), proved under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers in `namespace Papers.arxiv_2407_10455`.

## Main declarations

- Set & pooled-ball stability: `isLimited_{absConvexHull,biUnion_finset}`,
  `isAlmostLimitedSet_{absConvexHull,biUnion_finset}`, `isRelWeaklyCompactSet_empty`,
  `IsRelWeaklyCompactSet.union`, `isRelWeaklyCompactSet_{biUnion_finset,closure,absConvexHull}`,
  `isLwcSet_biUnion_finset`, `isLwcBoundedSet_{empty,biUnion_finset}`, `IsLwcBoundedSet.union`,
  `pooledUnitBallImage_{absConvexHull,smul}_subset`, `closure_subset_strongClosure`.
- Collective stability: `.strongClosure_absConvexHull`, `.absConvexHull`, `.strongClosure`,
  `.closure`, `.smul`, `.subset`, `.union`, `*_empty`, `*_biUnion_finset` for all four classes.
- Lwc hull & closure: `isLwcBoundedSet_iff_disjoint_closedBall_orderedDual`,
  `IsLwcBoundedSet.absConvexHull`, `isLwcBoundedSet_closure_iff`.
- Bochner integrals & totally bounded sets: `range_setIntegral_Icc_subset`, `*_setIntegral_Icc`,
  `*_intervalIntegral`, and `*_of_totallyBounded`.

## Source correspondence (`main.tex`)

- `\label{CL-prop}` (`136-152`): `IsCollectivelyLimited.strongClosure_absConvexHull`,
  `IsCollectivelyAlmostLimited.strongClosure_absConvexHull`,
  `IsCollectivelyWeaklyCompact.strongClosure_absConvexHull`
- `\label{abs convex hull of LWS-sets}` (`158-180`):
  `isLwcBoundedSet_iff_disjoint_closedBall_orderedDual`, `IsLwcBoundedSet.absConvexHull`
- `\label{closure of LWS-sets}` (`182-208`): `isLwcBoundedSet_closure_iff`
- `\label{CLWC-prop}` (`214-226`): `IsCollectivelyLwc.strongClosure_absConvexHull`
- `\label{CLWC-int}` (`237-256`): `*_setIntegral_Icc`, `*_intervalIntegral`
- `\label{CLWC-compact}` (`264-278`): `*_of_totallyBounded`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10455

open Bornology Filter Function LatticeOrderedAddCommGroup MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal Pointwise

/-! ### Private Helpers -/

section PrivateHelpers

private lemma absConvex_abs_linear_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E →ₗ[ℝ] ℝ) {r : ℝ} : AbsConvex ℝ {y : E | |g y| ≤ r} := by
  refine ⟨?_, ?_⟩
  · rintro c hc _ ⟨y, hy, rfl⟩
    change |g y| ≤ r at hy; change |g (c • y)| ≤ r
    rw [map_smul, smul_eq_mul, abs_mul, ← Real.norm_eq_abs]
    exact (mul_le_mul hc hy (abs_nonneg _) zero_le_one).trans_eq (one_mul r)
  · have hsub : {y : E | |g y| ≤ r} = g ⁻¹' Metric.closedBall (0 : ℝ) r := by
      ext y; simp [Metric.mem_closedBall]
    rw [hsub]; exact (convex_closedBall (0 : ℝ) r).linear_preimage g

private lemma absConvexHull_abs_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (g : E →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) (hA : ∀ z ∈ A, |g z| < ε / 2) :
    ∀ y ∈ absConvexHull ℝ A, |g y| < ε := fun _ hy ↦
  (absConvexHull_min (fun z hz ↦ (hA z hz).le) (absConvex_abs_linear_le g) hy).trans_lt
    (half_lt_self hε)

private lemma riesz_split_le_add {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {d a b : G} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : d ≤ a + b) :
    0 ≤ d ⊓ a ∧ d ⊓ a ≤ a ∧ 0 ≤ d - d ⊓ a ∧ d - d ⊓ a ≤ b ∧ d = (d ⊓ a) + (d - d ⊓ a) := by
  refine ⟨le_inf hd ha, inf_le_right, sub_nonneg.mpr inf_le_left, ?_, (add_sub_cancel _ _).symm⟩
  rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
  exact sup_le hb (sub_le_iff_le_add'.mpr hle)

private lemma isBounded_absConvexHull_of_isBounded {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (absConvexHull ℝ A) := by
  rw [← convexHull_union_neg_eq_absConvexHull, isBounded_convexHull]; exact hA.union hA.neg

private lemma set_biUnion_finset_of_union {α ι : Type*} (P : Set α → Prop)
    (h0 : P ∅) (hu : ∀ ⦃A B : Set α⦄, P A → P B → P (A ∪ B))
    (s : Finset ι) (f : ι → Set α) (hf : ∀ i ∈ s, P (f i)) : P (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hu (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pooledUnitBallImage_union {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (𝒮 𝒯 : Set (X →L[ℝ] Y)) :
    pooledUnitBallImage (𝒮 ∪ 𝒯) = pooledUnitBallImage 𝒮 ∪ pooledUnitBallImage 𝒯 := by
  ext y; simp [mem_pooledUnitBallImage_iff]; aesop

private lemma pooledUnitBallImage_finset_eq {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {t : Set (X →L[ℝ] Y)}
    (ht : t.Finite) :
    pooledUnitBallImage t = ⋃ S ∈ ht.toFinset, (S : X → Y) '' Metric.closedBall 0 1 := by
  ext y; simp [mem_pooledUnitBallImage_iff]

private lemma pooledUnitBallImage_singleton_zero_subset {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    pooledUnitBallImage ({0} : Set (X →L[ℝ] Y)) ⊆ ({0} : Set Y) := by
  intro y hy; obtain ⟨T, hT, _, _, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  rw [Set.mem_singleton_iff.mp hT]; exact Set.mem_singleton _

private lemma norm_sub_apply_lt_of_mem_closedBall {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T S : X →L[ℝ] Y} {x : X} {δ : ℝ} (hx : x ∈ Metric.closedBall (0 : X) 1)
    (hTS : T ∈ Metric.ball S δ) : ‖T x - S x‖ < δ := by
  rw [Metric.mem_ball, dist_eq_norm] at hTS
  calc ‖T x - S x‖ = ‖(T - S) x‖ := rfl
    _ ≤ ‖T - S‖ * ‖x‖ := (T - S).le_opNorm x
    _ ≤ ‖T - S‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
    _ < δ := by simpa using hTS

private lemma uniform_norm_bound_of_tendsto_zero {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : ℕ → Y →L[ℝ] ℝ} (hg : ∀ y : Y, Tendsto (fun n ↦ g n y) atTop (𝓝 0)) :
    ∃ M' : ℝ, 0 < M' ∧ ∀ n, ‖g n‖ ≤ M' := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) fun y ↦ by
    obtain ⟨C, hC⟩ := (hg y).norm.bddAbove_range; exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  exact ⟨max M 0 + 1, by positivity, fun n ↦ (hM n).trans ((le_max_left M 0).trans (by linarith))⟩

private lemma totallyBounded_uniform_null {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : TotallyBounded 𝒯)
    {g : ℕ → Y →L[ℝ] ℝ} (hg : ∀ y : Y, Tendsto (fun n ↦ g n y) atTop (𝓝 0))
    (hfin : ∀ t ⊆ 𝒯, t.Finite →
      ∀ δ' > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ pooledUnitBallImage t, |g n y| < δ')
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ y ∈ pooledUnitBallImage 𝒯, |g n y| < ε := by
  obtain ⟨M', hM'pos, hleM'⟩ := uniform_norm_bound_of_tendsto_zero hg
  let δ : ℝ := ε / (2 * M')
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded h𝒯 δ (by positivity)
  obtain ⟨N, hN⟩ := hfin t ht_sub ht_fin (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  obtain ⟨S, hSt, hTS⟩ := mem_iUnion₂.mp (ht_cov hT)
  calc |g n (T x)| = |g n (T x - S x) + g n (S x)| := by rw [← map_add, sub_add_cancel]
    _ ≤ |g n (T x - S x)| + |g n (S x)| := abs_add_le _ _
    _ ≤ ‖g n‖ * ‖T x - S x‖ + |g n (S x)| :=
      add_le_add ((Real.norm_eq_abs _).symm.trans_le ((g n).le_opNorm _)) le_rfl
    _ < M' * δ + ε / 2 := add_lt_add_of_le_of_lt ((mul_le_mul_of_nonneg_right (hleM' n)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (norm_sub_apply_lt_of_mem_closedBall hx hTS).le hM'pos.le))
      (hN n hn _ (mem_pooledUnitBallImage_iff.mpr ⟨S, hSt, x, hx, rfl⟩))
    _ = ε := by simp only [δ]; field_simp; ring

end PrivateHelpers

/-! ### Set Hull, Closure, and Finite Union Stability -/

section SetStability

/-- The absolute convex hull of a limited set is limited. -/
lemma isLimited_absConvexHull {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set Y} (hA : NormedSpace.IsLimited ℝ A) : NormedSpace.IsLimited ℝ (absConvexHull ℝ A) := by
  rw [NormedSpace.isLimited_iff] at hA ⊢
  refine ⟨isBounded_absConvexHull_of_isBounded hA.1, fun f hf ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 f hf (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn y hy ↦ ?_⟩
  simpa [Real.norm_eq_abs] using absConvexHull_abs_lt (f n : Y →ₗ[ℝ] ℝ) hε
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hN n hn z hz) y hy

/-- A finite union of limited sets is limited. -/
lemma isLimited_biUnion_finset {ι Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Finset ι) (f : ι → Set Y) (hf : ∀ i ∈ s, NormedSpace.IsLimited ℝ (f i)) :
    NormedSpace.IsLimited ℝ (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union (NormedSpace.IsLimited ℝ) (NormedSpace.isLimited_empty ℝ)
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- The absolute convex hull of an almost limited set is almost limited. -/
lemma isAlmostLimitedSet_absConvexHull {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] {A : Set F} (hA : IsAlmostLimitedSet A) :
    IsAlmostLimitedSet (absConvexHull ℝ A) := by
  rw [isAlmostLimitedSet_iff] at hA ⊢
  refine ⟨isBounded_absConvexHull_of_isBounded hA.1, fun f hf hdisj ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 f hf hdisj (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn y hy ↦
    absConvexHull_abs_lt (OrderedDual.ofOrderedDual (f n)).toLinearMap hε (hN n hn) y hy⟩

/-- A finite union of almost limited sets is almost limited. -/
lemma isAlmostLimitedSet_biUnion_finset {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] (s : Finset ι) (f : ι → Set F)
    (hf : ∀ i ∈ s, IsAlmostLimitedSet (f i)) : IsAlmostLimitedSet (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsAlmostLimitedSet isAlmostLimitedSet_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- The empty set is relatively weakly compact. -/
lemma isRelWeaklyCompactSet_empty {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsRelWeaklyCompactSet (∅ : Set Y) := by
  rw [isRelWeaklyCompactSet_iff, image_empty, closure_empty]; exact isCompact_empty

/-- The union of two relatively weakly compact sets is relatively weakly compact. -/
lemma IsRelWeaklyCompactSet.union {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B : Set Y} (hA : IsRelWeaklyCompactSet A) (hB : IsRelWeaklyCompactSet B) :
    IsRelWeaklyCompactSet (A ∪ B) := by
  rw [isRelWeaklyCompactSet_iff] at hA hB ⊢; rw [image_union, closure_union]; exact hA.union hB

/-- A finite union of relatively weakly compact sets is relatively weakly compact. -/
lemma isRelWeaklyCompactSet_biUnion_finset {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : Finset ι) (f : ι → Set Y) (hf : ∀ i ∈ s, IsRelWeaklyCompactSet (f i)) :
    IsRelWeaklyCompactSet (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsRelWeaklyCompactSet isRelWeaklyCompactSet_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- The norm closure of a relatively weakly compact set is relatively weakly compact. -/
lemma isRelWeaklyCompactSet_closure {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set Y} (hA : IsRelWeaklyCompactSet A) : IsRelWeaklyCompactSet (_root_.closure A) := by
  rw [isRelWeaklyCompactSet_iff] at hA ⊢
  exact hA.of_isClosed_subset isClosed_closure (closure_minimal
    (image_closure_subset_closure_image (toWeakSpaceCLM ℝ Y).continuous) isClosed_closure)

/-- The absolute convex hull of a relatively weakly compact set is relatively weakly compact. -/
lemma isRelWeaklyCompactSet_absConvexHull {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {A : Set Y}
    (hA : IsRelWeaklyCompactSet A) : IsRelWeaklyCompactSet (absConvexHull ℝ A) :=
  isRelWeaklyCompactSet_iff.mpr
    (NormedSpace.isCompact_closure_toWeakSpace_absConvexHull (isRelWeaklyCompactSet_iff.mp hA))

/-- A finite union of `Lwc`-sets is an `Lwc`-set. -/
lemma isLwcSet_biUnion_finset {ι F : Type*}
    [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    (s : Finset ι) (f : ι → Set F) (hf : ∀ i ∈ s, NormedSpace.IsLwcSet (f i)) :
    NormedSpace.IsLwcSet (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union NormedSpace.IsLwcSet NormedSpace.isLwcSet_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- The empty set is a bounded L-weakly compact set. -/
lemma isLwcBoundedSet_empty {F : Type*} [NormedAddCommGroup F] [Lattice F] :
    IsLwcBoundedSet (∅ : Set F) :=
  isLwcBoundedSet_iff.mpr ⟨Bornology.isBounded_empty, NormedSpace.isLwcSet_empty⟩

/-- The union of two bounded L-weakly compact sets is bounded L-weakly compact. -/
lemma IsLwcBoundedSet.union {F : Type*} [NormedAddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] {A B : Set F} (hA : IsLwcBoundedSet A)
    (hB : IsLwcBoundedSet B) : IsLwcBoundedSet (A ∪ B) :=
  isLwcBoundedSet_iff.mpr ⟨hA.isBounded.union hB.isBounded, hA.isLwcSet.union hB.isLwcSet⟩

/-- A finite union of bounded L-weakly compact sets is bounded L-weakly compact. -/
lemma isLwcBoundedSet_biUnion_finset {ι F : Type*} [NormedAddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] [HasSolidNorm F] (s : Finset ι) (f : ι → Set F)
    (hf : ∀ i ∈ s, IsLwcBoundedSet (f i)) : IsLwcBoundedSet (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsLwcBoundedSet isLwcBoundedSet_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

end SetStability

/-! ### Pooled Unit-Ball Image and Strong Closure Helpers -/

section PooledAndStrongHelpers

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The pooled unit-ball image of `absConvexHull ℝ 𝒯` lies in `absConvexHull ℝ` of the pooled
unit-ball image of `𝒯`. -/
lemma pooledUnitBallImage_absConvexHull_subset (𝒯 : Set (X →L[ℝ] Y)) :
    pooledUnitBallImage (absConvexHull ℝ 𝒯) ⊆ absConvexHull ℝ (pooledUnitBallImage 𝒯) := by
  intro y hy
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  let ev : (X →L[ℝ] Y) →ₗ[ℝ] Y :=
    { toFun := fun S ↦ S x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpre : AbsConvex ℝ (ev ⁻¹' absConvexHull ℝ (pooledUnitBallImage 𝒯)) := by
    refine ⟨?_, (convex_absConvexHull (𝕜 := ℝ)).linear_preimage ev⟩
    rintro r hr _ ⟨S, hS, rfl⟩
    rw [Set.mem_preimage, map_smul]; exact balanced_absConvexHull.smul_mem hr hS
  have hsub : 𝒯 ⊆ ev ⁻¹' absConvexHull ℝ (pooledUnitBallImage 𝒯) := fun S hS ↦
    subset_absConvexHull (mem_pooledUnitBallImage_iff.mpr ⟨S, hS, x, hx, rfl⟩)
  exact absConvexHull_min hsub hpre hT

/-- The pooled unit-ball image of `c • 𝒮` is contained in `c • pooledUnitBallImage 𝒮`. -/
lemma pooledUnitBallImage_smul_subset (c : ℝ) (𝒮 : Set (X →L[ℝ] Y)) :
    pooledUnitBallImage (c • 𝒮) ⊆ c • pooledUnitBallImage 𝒮 := by
  intro y hy
  obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
  obtain ⟨S, hS, rfl⟩ := Set.mem_smul_set.mp hT
  exact Set.mem_smul_set.mpr ⟨S x, mem_pooledUnitBallImage_iff.mpr ⟨S, hS, x, hx, rfl⟩, rfl⟩

/-- The norm closure of a set of operators is contained in its strong operator closure. -/
lemma closure_subset_strongClosure (𝒮 : Set (X →L[ℝ] Y)) : _root_.closure 𝒮 ⊆ strongClosure 𝒮 :=
  fun _ hT ↦ mem_strongClosure_iff.mpr (image_closure_subset_closure_image
    (ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) X Y).continuous
    (mem_image_of_mem _ hT))

private lemma pooledUnitBallImage_strongClosure_absConvexHull_subset (𝒯 : Set (X →L[ℝ] Y)) :
    pooledUnitBallImage (strongClosure (absConvexHull ℝ 𝒯)) ⊆
      _root_.closure (absConvexHull ℝ (pooledUnitBallImage 𝒯)) :=
  (pooledUnitBallImage_strongClosure_subset _).trans
    (_root_.closure_mono (pooledUnitBallImage_absConvexHull_subset 𝒯))

end PooledAndStrongHelpers

/-! ### Collective Hull, Closure, Union, and Scaling API (`Lemma \ref{CL-prop}`) -/

section CollectiveCLProp

section Limited

variable {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The empty operator set is collectively limited. -/
lemma isCollectivelyLimited_empty : IsCollectivelyLimited (∅ : Set (X →L[ℝ] Y)) := by
  rw [isCollectivelyLimited_iff, pooledUnitBallImage_empty]; exact NormedSpace.isLimited_empty ℝ

/-- Any subset of a collectively limited operator set is collectively limited. -/
lemma IsCollectivelyLimited.subset {𝒮 𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyLimited 𝒯) (hsub : 𝒮 ⊆ 𝒯) : IsCollectivelyLimited 𝒮 :=
  isCollectivelyLimited_iff.mpr ((isCollectivelyLimited_iff.mp h𝒯).subset
    (pooledUnitBallImage_mono hsub))

/-- The union of two collectively limited operator sets is collectively limited. -/
lemma IsCollectivelyLimited.union {𝒮 𝒯 : Set (X →L[ℝ] Y)}
    (h𝒮 : IsCollectivelyLimited 𝒮) (h𝒯 : IsCollectivelyLimited 𝒯) :
    IsCollectivelyLimited (𝒮 ∪ 𝒯) := by
  rw [isCollectivelyLimited_iff, pooledUnitBallImage_union]
  exact (isCollectivelyLimited_iff.mp h𝒮).union (isCollectivelyLimited_iff.mp h𝒯)

/-- A finite union of collectively limited operator sets is collectively limited. -/
lemma isCollectivelyLimited_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set (X →L[ℝ] Y))
    (hf : ∀ i ∈ s, IsCollectivelyLimited (f i)) : IsCollectivelyLimited (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsCollectivelyLimited isCollectivelyLimited_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- Scalar multiples of a collectively limited set are collectively limited. -/
lemma IsCollectivelyLimited.smul {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyLimited 𝒯) (c : ℝ) :
    IsCollectivelyLimited (c • 𝒯) :=
  isCollectivelyLimited_iff.mpr
    (((isCollectivelyLimited_iff.mp h𝒯).smul c).subset (pooledUnitBallImage_smul_subset c 𝒯))

/-- Strong closure of the absolute convex hull of a collectively limited set. -/
theorem IsCollectivelyLimited.strongClosure_absConvexHull {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyLimited 𝒯) :
    IsCollectivelyLimited (strongClosure (absConvexHull ℝ 𝒯)) :=
  isCollectivelyLimited_iff.mpr ((isLimited_absConvexHull (isCollectivelyLimited_iff.mp h𝒯)).closure
    |>.subset (pooledUnitBallImage_strongClosure_absConvexHull_subset 𝒯))

/-- The absolute convex hull of a collectively limited set is collectively limited. -/
lemma IsCollectivelyLimited.absConvexHull {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyLimited 𝒯) :
    IsCollectivelyLimited (absConvexHull ℝ 𝒯) :=
  h𝒯.strongClosure_absConvexHull.subset (subset_strongClosure _)

/-- The strong operator closure of a collectively limited set is collectively limited. -/
lemma IsCollectivelyLimited.strongClosure {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyLimited 𝒯) :
    IsCollectivelyLimited (strongClosure 𝒯) :=
  isCollectivelyLimited_iff.mpr
    ((isCollectivelyLimited_iff.mp h𝒯).closure.subset (pooledUnitBallImage_strongClosure_subset 𝒯))

/-- The operator-norm closure of a collectively limited set is collectively limited. -/
lemma IsCollectivelyLimited.closure {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyLimited 𝒯) :
    IsCollectivelyLimited (_root_.closure 𝒯) :=
  h𝒯.strongClosure.subset (closure_subset_strongClosure 𝒯)

end Limited

section AlmostLimited

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- The empty operator set is collectively almost limited. -/
lemma isCollectivelyAlmostLimited_empty : IsCollectivelyAlmostLimited (∅ : Set (X →L[ℝ] F)) := by
  rw [isCollectivelyAlmostLimited_iff, pooledUnitBallImage_empty]; exact isAlmostLimitedSet_empty

/-- Any subset of a collectively almost limited set is collectively almost limited. -/
lemma IsCollectivelyAlmostLimited.subset {𝒮 𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) (hsub : 𝒮 ⊆ 𝒯) : IsCollectivelyAlmostLimited 𝒮 :=
  isCollectivelyAlmostLimited_iff.mpr
    ((isCollectivelyAlmostLimited_iff.mp h𝒯).subset (pooledUnitBallImage_mono hsub))

/-- The union of two collectively almost limited sets is collectively almost limited. -/
lemma IsCollectivelyAlmostLimited.union {𝒮 𝒯 : Set (X →L[ℝ] F)}
    (h𝒮 : IsCollectivelyAlmostLimited 𝒮) (h𝒯 : IsCollectivelyAlmostLimited 𝒯) :
    IsCollectivelyAlmostLimited (𝒮 ∪ 𝒯) := by
  rw [isCollectivelyAlmostLimited_iff, pooledUnitBallImage_union]
  exact (isCollectivelyAlmostLimited_iff.mp h𝒮).union (isCollectivelyAlmostLimited_iff.mp h𝒯)

/-- A finite union of collectively almost limited sets is collectively almost limited. -/
lemma isCollectivelyAlmostLimited_biUnion_finset {ι : Type*} (s : Finset ι)
    (f : ι → Set (X →L[ℝ] F)) (hf : ∀ i ∈ s, IsCollectivelyAlmostLimited (f i)) :
    IsCollectivelyAlmostLimited (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsCollectivelyAlmostLimited isCollectivelyAlmostLimited_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- Scalar multiples of a collectively almost limited set are collectively almost limited. -/
lemma IsCollectivelyAlmostLimited.smul {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) (c : ℝ) : IsCollectivelyAlmostLimited (c • 𝒯) :=
  isCollectivelyAlmostLimited_iff.mpr
    (((isCollectivelyAlmostLimited_iff.mp h𝒯).smul c).subset (pooledUnitBallImage_smul_subset c 𝒯))

/-- Strong closure of the absolute convex hull of a collectively almost limited set. -/
theorem IsCollectivelyAlmostLimited.strongClosure_absConvexHull {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) :
    IsCollectivelyAlmostLimited (strongClosure (absConvexHull ℝ 𝒯)) :=
  isCollectivelyAlmostLimited_iff.mpr
    ((isAlmostLimitedSet_absConvexHull (isCollectivelyAlmostLimited_iff.mp h𝒯)).closure.subset
      (pooledUnitBallImage_strongClosure_absConvexHull_subset 𝒯))

/-- Absolute convex hull of a collectively almost limited set. -/
lemma IsCollectivelyAlmostLimited.absConvexHull {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) : IsCollectivelyAlmostLimited (absConvexHull ℝ 𝒯) :=
  h𝒯.strongClosure_absConvexHull.subset (subset_strongClosure _)

/-- Strong operator closure of a collectively almost limited set. -/
lemma IsCollectivelyAlmostLimited.strongClosure {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) : IsCollectivelyAlmostLimited (strongClosure 𝒯) :=
  isCollectivelyAlmostLimited_iff.mpr ((isCollectivelyAlmostLimited_iff.mp h𝒯).closure.subset
    (pooledUnitBallImage_strongClosure_subset 𝒯))

/-- Operator-norm closure of a collectively almost limited set. -/
lemma IsCollectivelyAlmostLimited.closure {𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyAlmostLimited 𝒯) : IsCollectivelyAlmostLimited (_root_.closure 𝒯) :=
  h𝒯.strongClosure.subset (closure_subset_strongClosure 𝒯)

end AlmostLimited

section WeaklyCompact

variable {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The empty operator set is collectively weakly compact. -/
lemma isCollectivelyWeaklyCompact_empty : IsCollectivelyWeaklyCompact (∅ : Set (X →L[ℝ] Y)) := by
  rw [isCollectivelyWeaklyCompact_iff, pooledUnitBallImage_empty]; exact isRelWeaklyCompactSet_empty

/-- Any subset of a collectively weakly compact set is collectively weakly compact. -/
lemma IsCollectivelyWeaklyCompact.subset {𝒮 𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) (hsub : 𝒮 ⊆ 𝒯) : IsCollectivelyWeaklyCompact 𝒮 :=
  isCollectivelyWeaklyCompact_iff.mpr
    ((isCollectivelyWeaklyCompact_iff.mp h𝒯).subset (pooledUnitBallImage_mono hsub))

/-- The union of two collectively weakly compact sets is collectively weakly compact. -/
lemma IsCollectivelyWeaklyCompact.union {𝒮 𝒯 : Set (X →L[ℝ] Y)}
    (h𝒮 : IsCollectivelyWeaklyCompact 𝒮) (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) :
    IsCollectivelyWeaklyCompact (𝒮 ∪ 𝒯) := by
  rw [isCollectivelyWeaklyCompact_iff, pooledUnitBallImage_union]
  exact (isCollectivelyWeaklyCompact_iff.mp h𝒮).union (isCollectivelyWeaklyCompact_iff.mp h𝒯)

/-- A finite union of collectively weakly compact sets is collectively weakly compact. -/
lemma isCollectivelyWeaklyCompact_biUnion_finset {ι : Type*} (s : Finset ι)
    (f : ι → Set (X →L[ℝ] Y)) (hf : ∀ i ∈ s, IsCollectivelyWeaklyCompact (f i)) :
    IsCollectivelyWeaklyCompact (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsCollectivelyWeaklyCompact isCollectivelyWeaklyCompact_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- Scalar multiples of a collectively weakly compact set are collectively weakly compact. -/
lemma IsCollectivelyWeaklyCompact.smul {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) (c : ℝ) : IsCollectivelyWeaklyCompact (c • 𝒯) :=
  isCollectivelyWeaklyCompact_iff.mpr
    (((isCollectivelyWeaklyCompact_iff.mp h𝒯).smul c).subset (pooledUnitBallImage_smul_subset c 𝒯))

/-- Strong closure of the absolute convex hull of a collectively weakly compact set. -/
theorem IsCollectivelyWeaklyCompact.strongClosure_absConvexHull [CompleteSpace Y]
    {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) :
    IsCollectivelyWeaklyCompact (strongClosure (absConvexHull ℝ 𝒯)) :=
  isCollectivelyWeaklyCompact_iff.mpr ((isRelWeaklyCompactSet_closure
    (isRelWeaklyCompactSet_absConvexHull (isCollectivelyWeaklyCompact_iff.mp h𝒯))).subset
    (pooledUnitBallImage_strongClosure_absConvexHull_subset 𝒯))

/-- Absolute convex hull of a collectively weakly compact set into a Banach space. -/
lemma IsCollectivelyWeaklyCompact.absConvexHull [CompleteSpace Y]
    {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) :
    IsCollectivelyWeaklyCompact (absConvexHull ℝ 𝒯) :=
  h𝒯.strongClosure_absConvexHull.subset (subset_strongClosure _)

/-- Strong operator closure of a collectively weakly compact set. -/
lemma IsCollectivelyWeaklyCompact.strongClosure {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) : IsCollectivelyWeaklyCompact (strongClosure 𝒯) :=
  isCollectivelyWeaklyCompact_iff.mpr ((isRelWeaklyCompactSet_closure
    (isCollectivelyWeaklyCompact_iff.mp h𝒯)).subset (pooledUnitBallImage_strongClosure_subset 𝒯))

/-- Operator-norm closure of a collectively weakly compact set. -/
lemma IsCollectivelyWeaklyCompact.closure {𝒯 : Set (X →L[ℝ] Y)}
    (h𝒯 : IsCollectivelyWeaklyCompact 𝒯) : IsCollectivelyWeaklyCompact (_root_.closure 𝒯) :=
  h𝒯.strongClosure.subset (closure_subset_strongClosure 𝒯)

end WeaklyCompact

end CollectiveCLProp

/-! ### Lwc Hull, Closure, and Collectively Lwc Stability (`CLWC-prop`) -/

section LwcHullAndClosure

/-- Bounded L-weakly compact sets in a Banach lattice characterized via uniform nullity of
disjoint sequences in the closed unit ball of `OrderedDual F`. -/
theorem isLwcBoundedSet_iff_disjoint_closedBall_orderedDual
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] {A : Set F} :
    IsLwcBoundedSet A ↔ Bornology.IsBounded A ∧
      ∀ f : ℕ → OrderedDual F, (∀ n, f n ∈ Metric.closedBall (0 : OrderedDual F) 1) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (f m) (f n)) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ a ∈ A, |OrderedDual.ofOrderedDual (f n) a| < ε := by
  let B : Set (OrderedDual F) := Metric.closedBall (0 : OrderedDual F) 1
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hBbdd : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hBsolid_iff (b : OrderedDual F) :
      b ∈ LatticeOrderedAddCommGroup.solidClosure B ↔
        b ∈ Metric.closedBall (0 : OrderedDual F) 1 := by
    refine ⟨fun ⟨g, hg, hle⟩ ↦ ?_, fun hb ↦ ⟨b, hb, le_rfl⟩⟩
    rw [mem_closedBall_zero_iff] at hg ⊢; exact (HasSolidNorm.solid hle).trans hg
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun h ↦ ⟨h.isBounded, fun _ _ _ _ _ ↦ ⟨0, fun _ _ _ hx ↦ hx.elim⟩⟩,
      fun _ ↦ isLwcBoundedSet_empty⟩
  · rw [isLwcBoundedSet_iff]
    constructor
    · rintro ⟨hAbdd, hAlwc⟩
      refine ⟨hAbdd, fun f hf hdisj ε hε ↦ (NormedSpace.burkinshaw_dodds hAne hAbdd hBne hBbdd).mp
        (fun a ha hdisj' ε' hε' ↦ ?_) f (fun n ↦ (hBsolid_iff (f n)).mpr (hf n)) hdisj ε hε⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hAlwc a ha hdisj')) ε' hε')
      refine ⟨N, fun n hn b hb ↦ ?_⟩
      have han : ‖a n‖ < ε' := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n hn
      calc |OrderedDual.ofOrderedDual b (a n)|
          ≤ ‖OrderedDual.ofOrderedDual b‖ * ‖a n‖ :=
            (Real.norm_eq_abs _).symm.trans_le ((OrderedDual.ofOrderedDual b).le_opNorm (a n))
        _ = ‖b‖ * ‖a n‖ := by rw [OrderedDual.norm_ofOrderedDual]
        _ ≤ 1 * ‖a n‖ := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hb) (norm_nonneg _)
        _ < ε' := by simpa using han
    · rintro ⟨hAbdd, hfun⟩
      refine ⟨hAbdd, fun a ha hdisj ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := (NormedSpace.burkinshaw_dodds hAne hAbdd hBne hBbdd).mpr
        (fun b hb hdisj' ε' hε' ↦ hfun b (fun n ↦ (hBsolid_iff (b n)).mp (hb n)) hdisj' ε' hε')
        a ha hdisj (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      by_cases han : ‖a n‖ = 0
      · simpa [han] using hε
      · obtain ⟨g, hg1, hga⟩ := exists_dual_vector ℝ (a n) han
        let b : OrderedDual F := OrderedDual.toOrderedDual g
        have hb : b ∈ B := mem_closedBall_zero_iff.mpr (by rw [OrderedDual.norm_toOrderedDual, hg1])
        have hval : |OrderedDual.ofOrderedDual b (a n)| = ‖a n‖ := by
          rw [show OrderedDual.ofOrderedDual b = g from OrderedDual.ofOrderedDual_toOrderedDual g,
            hga, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
        linarith [hval ▸ hN n hn b hb]

/-- Absolute convex hull of a bounded L-weakly compact set in a Banach lattice is bounded Lwc. -/
theorem IsLwcBoundedSet.absConvexHull
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {A : Set F} (hA : IsLwcBoundedSet A) : IsLwcBoundedSet (absConvexHull ℝ A) := by
  rw [isLwcBoundedSet_iff_disjoint_closedBall_orderedDual] at hA ⊢
  refine ⟨isBounded_absConvexHull_of_isBounded hA.1, fun f hf hdisj ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hA.2 f hf hdisj (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn y hy ↦
    absConvexHull_abs_lt (OrderedDual.ofOrderedDual (f n)).toLinearMap hε (hN n hn) y hy⟩

/-- A set is bounded L-weakly compact iff its norm closure is bounded L-weakly compact. -/
theorem isLwcBoundedSet_closure_iff
    {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {A : Set F} : IsLwcBoundedSet (_root_.closure A) ↔ IsLwcBoundedSet A :=
  ⟨fun h ↦ h.subset _root_.subset_closure, fun h ↦ h.closure⟩

section CollectivelyLwc

variable {X F : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- The empty operator set is collectively L-weakly compact. -/
lemma isCollectivelyLwc_empty : IsCollectivelyLwc (∅ : Set (X →L[ℝ] F)) := by
  rw [isCollectivelyLwc_iff, pooledUnitBallImage_empty]; exact isLwcBoundedSet_empty

/-- Any subset of a collectively L-weakly compact set is collectively L-weakly compact. -/
lemma IsCollectivelyLwc.subset {𝒮 𝒯 : Set (X →L[ℝ] F)}
    (h𝒯 : IsCollectivelyLwc 𝒯) (hsub : 𝒮 ⊆ 𝒯) : IsCollectivelyLwc 𝒮 :=
  isCollectivelyLwc_iff.mpr ((isCollectivelyLwc_iff.mp h𝒯).subset (pooledUnitBallImage_mono hsub))

/-- The union of two collectively L-weakly compact sets is collectively L-weakly compact. -/
lemma IsCollectivelyLwc.union [IsOrderedAddMonoid F] [HasSolidNorm F]
    {𝒮 𝒯 : Set (X →L[ℝ] F)} (h𝒮 : IsCollectivelyLwc 𝒮) (h𝒯 : IsCollectivelyLwc 𝒯) :
    IsCollectivelyLwc (𝒮 ∪ 𝒯) := by
  rw [isCollectivelyLwc_iff, pooledUnitBallImage_union]
  exact (isCollectivelyLwc_iff.mp h𝒮).union (isCollectivelyLwc_iff.mp h𝒯)

/-- A finite union of collectively L-weakly compact sets is collectively L-weakly compact. -/
lemma isCollectivelyLwc_biUnion_finset [IsOrderedAddMonoid F] [HasSolidNorm F] {ι : Type*}
    (s : Finset ι) (f : ι → Set (X →L[ℝ] F)) (hf : ∀ i ∈ s, IsCollectivelyLwc (f i)) :
    IsCollectivelyLwc (⋃ i ∈ s, f i) :=
  set_biUnion_finset_of_union IsCollectivelyLwc isCollectivelyLwc_empty
    (fun _ _ hA hB ↦ hA.union hB) s f hf

/-- Scalar multiples of a collectively L-weakly compact set are collectively L-weakly compact. -/
lemma IsCollectivelyLwc.smul [IsOrderedAddMonoid F] [PosSMulMono ℝ F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) (c : ℝ) : IsCollectivelyLwc (c • 𝒯) :=
  isCollectivelyLwc_iff.mpr
    (((isCollectivelyLwc_iff.mp h𝒯).smul c).subset (pooledUnitBallImage_smul_subset c 𝒯))

/-- Strong closure of the absolute convex hull of a collectively Lwc set in a Banach lattice. -/
theorem IsCollectivelyLwc.strongClosure_absConvexHull
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) :
    IsCollectivelyLwc (strongClosure (absConvexHull ℝ 𝒯)) :=
  isCollectivelyLwc_iff.mpr ((isCollectivelyLwc_iff.mp h𝒯).absConvexHull.closure.subset
    (pooledUnitBallImage_strongClosure_absConvexHull_subset 𝒯))

/-- Absolute convex hull of a collectively L-weakly compact set into a Banach lattice. -/
lemma IsCollectivelyLwc.absConvexHull
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) : IsCollectivelyLwc (absConvexHull ℝ 𝒯) :=
  h𝒯.strongClosure_absConvexHull.subset (subset_strongClosure _)

/-- The strong operator closure of a collectively L-weakly compact set is collectively Lwc. -/
lemma IsCollectivelyLwc.strongClosure [IsOrderedAddMonoid F] [HasSolidNorm F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) : IsCollectivelyLwc (strongClosure 𝒯) :=
  isCollectivelyLwc_iff.mpr
    ((isCollectivelyLwc_iff.mp h𝒯).closure.subset (pooledUnitBallImage_strongClosure_subset 𝒯))

/-- The operator-norm closure of a collectively L-weakly compact set is collectively Lwc. -/
lemma IsCollectivelyLwc.closure [IsOrderedAddMonoid F] [HasSolidNorm F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : IsCollectivelyLwc 𝒯) : IsCollectivelyLwc (_root_.closure 𝒯) :=
  h𝒯.strongClosure.subset (closure_subset_strongClosure 𝒯)

end CollectivelyLwc

end LwcHullAndClosure

/-! ### Bochner Integral Stability (`Proposition \ref{CLWC-int}`) -/

section BochnerIntegrals

section CommonBochner

variable {Ξ X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For `a < b`, Bochner integrals `∫ t in Icc a b, K ξ t` lie in
`(b - a) • closure (absConvexHull ℝ (⋃ ξ, K ξ '' Icc a b))`. -/
lemma range_setIntegral_Icc_subset [CompleteSpace Y] {a b : ℝ} (hab : a < b)
    (K : Ξ → ℝ → (X →L[ℝ] Y)) (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume) :
    range (fun ξ ↦ ∫ t in Icc a b, K ξ t ∂volume) ⊆
      (b - a) • _root_.closure (absConvexHull ℝ (⋃ ξ : Ξ, K ξ '' Icc a b)) := by
  rintro _ ⟨ξ, rfl⟩
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hvol0 : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hba_pos
  have hvol_top : volume (Icc a b) ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfs : ∀ᵐ t ∂(volume.restrict (Icc a b)),
      K ξ t ∈ absConvexHull ℝ (⋃ η : Ξ, K η '' Icc a b) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact subset_absConvexHull (mem_iUnion.mpr ⟨ξ, mem_image_of_mem (K ξ) ht⟩)
  refine Set.mem_smul_set.mpr ⟨⨍ t in Icc a b, K ξ t ∂volume,
    (convex_absConvexHull (𝕜 := ℝ)).set_average_mem_closure hvol0 hvol_top hfs (hK ξ), ?_⟩
  rw [setAverage_eq, Real.volume_real_Icc_of_le hab.le, smul_inv_smul₀ hba_pos.ne']

private lemma setIntegral_Icc_prop [CompleteSpace Y] {P : Set (X →L[ℝ] Y) → Prop}
    (hmono : ∀ ⦃𝒮₁ 𝒮₂ : Set (X →L[ℝ] Y)⦄, P 𝒮₂ → 𝒮₁ ⊆ 𝒮₂ → P 𝒮₁)
    (hzero : P ({0} : Set (X →L[ℝ] Y))) {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] Y))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (hstep : P ((b - a) • _root_.closure (absConvexHull ℝ (⋃ ξ : Ξ, K ξ '' Icc a b)))) :
    P (range fun ξ : Ξ ↦ ∫ t in Icc a b, K ξ t ∂volume) := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine hmono hzero fun _ ⟨ξ, hξ⟩ ↦ ?_; subst hξ; dsimp only
    rw [mem_singleton_iff, Icc_self, Measure.restrict_eq_zero.mpr Real.volume_singleton,
      integral_zero_measure]
  · exact hmono hstep (range_setIntegral_Icc_subset hlt K hK)

private lemma isCollectivelyLimited_singleton_zero :
    IsCollectivelyLimited ({0} : Set (X →L[ℝ] Y)) :=
  isCollectivelyLimited_iff.mpr
    ((NormedSpace.isLimited_singleton ℝ (0 : Y)).subset pooledUnitBallImage_singleton_zero_subset)

private lemma isCollectivelyWeaklyCompact_singleton_zero :
    IsCollectivelyWeaklyCompact ({0} : Set (X →L[ℝ] Y)) :=
  isCollectivelyWeaklyCompact_iff.mpr ((isRelWeaklyCompactSet_iff.mpr (by
    rw [image_singleton, closure_singleton]; exact isCompact_singleton)).subset
    pooledUnitBallImage_singleton_zero_subset)

/-- Bochner integrals on `[a, b]` of a collectively limited family are collectively limited. -/
theorem isCollectivelyLimited_setIntegral_Icc [CompleteSpace Y]
    {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] Y))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyLimited (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyLimited (range fun ξ : Ξ ↦ ∫ t in Icc a b, K ξ t ∂volume) :=
  setIntegral_Icc_prop (fun _ _ h hsub ↦ h.subset hsub) isCollectivelyLimited_singleton_zero hab
    K hK ((h𝒯.strongClosure_absConvexHull.subset (closure_subset_strongClosure _)).smul (b - a))

/-- Interval integrals on `[a, b]` of a collectively limited family are collectively limited. -/
theorem isCollectivelyLimited_intervalIntegral [CompleteSpace Y]
    {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] Y))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyLimited (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyLimited (range fun ξ : Ξ ↦ ∫ t in a..b, K ξ t) := by
  simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    using isCollectivelyLimited_setIntegral_Icc hab K hK h𝒯

/-- Bochner integrals on `[a, b]` of a collectively weakly compact family. -/
theorem isCollectivelyWeaklyCompact_setIntegral_Icc [CompleteSpace Y]
    {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] Y))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyWeaklyCompact (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyWeaklyCompact (range fun ξ : Ξ ↦ ∫ t in Icc a b, K ξ t ∂volume) :=
  setIntegral_Icc_prop (fun _ _ h hsub ↦ h.subset hsub) isCollectivelyWeaklyCompact_singleton_zero
    hab K hK
    ((h𝒯.strongClosure_absConvexHull.subset (closure_subset_strongClosure _)).smul (b - a))

/-- Interval integrals on `[a, b]` of a collectively weakly compact family. -/
theorem isCollectivelyWeaklyCompact_intervalIntegral [CompleteSpace Y]
    {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] Y))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyWeaklyCompact (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyWeaklyCompact (range fun ξ : Ξ ↦ ∫ t in a..b, K ξ t) := by
  simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    using isCollectivelyWeaklyCompact_setIntegral_Icc hab K hK h𝒯

end CommonBochner

section LatticeBochner

variable {Ξ X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]

/-- Bochner integrals on `[a, b]` of a collectively almost limited family. -/
theorem isCollectivelyAlmostLimited_setIntegral_Icc {a b : ℝ} (hab : a ≤ b)
    (K : Ξ → ℝ → (X →L[ℝ] F)) (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyAlmostLimited (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyAlmostLimited (range fun ξ : Ξ ↦ ∫ t in Icc a b, K ξ t ∂volume) :=
  setIntegral_Icc_prop (fun _ _ h hsub ↦ h.subset hsub) (isCollectivelyAlmostLimited_iff.mpr
    ((isAlmostLimitedSet_of_isLimited (NormedSpace.isLimited_singleton ℝ (0 : F))).subset
      pooledUnitBallImage_singleton_zero_subset)) hab K hK
    ((h𝒯.strongClosure_absConvexHull.subset (closure_subset_strongClosure _)).smul (b - a))

/-- Interval integrals on `[a, b]` of a collectively almost limited family. -/
theorem isCollectivelyAlmostLimited_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (K : Ξ → ℝ → (X →L[ℝ] F)) (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyAlmostLimited (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyAlmostLimited (range fun ξ : Ξ ↦ ∫ t in a..b, K ξ t) := by
  simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    using isCollectivelyAlmostLimited_setIntegral_Icc hab K hK h𝒯

/-- Bochner integrals on `[a, b]` of a collectively L-weakly compact family. -/
theorem isCollectivelyLwc_setIntegral_Icc {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] F))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyLwc (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyLwc (range fun ξ : Ξ ↦ ∫ t in Icc a b, K ξ t ∂volume) :=
  setIntegral_Icc_prop (fun _ _ h hsub ↦ h.subset hsub) (isCollectivelyLwc_iff.mpr
    ((isLwcBoundedSet_iff.mpr ⟨Bornology.isBounded_singleton,
      NormedSpace.isLwcSet_singleton_zero⟩).subset pooledUnitBallImage_singleton_zero_subset))
    hab K hK
    ((h𝒯.strongClosure_absConvexHull.subset (closure_subset_strongClosure _)).smul (b - a))

/-- Interval integrals on `[a, b]` of a collectively L-weakly compact family. -/
theorem isCollectivelyLwc_intervalIntegral {a b : ℝ} (hab : a ≤ b) (K : Ξ → ℝ → (X →L[ℝ] F))
    (hK : ∀ ξ, IntegrableOn (K ξ) (Icc a b) volume)
    (h𝒯 : IsCollectivelyLwc (⋃ ξ : Ξ, K ξ '' Icc a b)) :
    IsCollectivelyLwc (range fun ξ : Ξ ↦ ∫ t in a..b, K ξ t) := by
  simpa only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    using isCollectivelyLwc_setIntegral_Icc hab K hK h𝒯

end LatticeBochner

end BochnerIntegrals

/-! ### Totally Bounded Sets of Operators (`Theorem \ref{CLWC-compact}`) -/

section TotallyBoundedCollective

/-- Every totally bounded set of limited operators into a Banach space is collectively limited. -/
theorem isCollectivelyLimited_of_totallyBounded
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : TotallyBounded 𝒯) (hmem : ∀ T ∈ 𝒯, IsLimitedOp T) :
    IsCollectivelyLimited 𝒯 := by
  rw [isCollectivelyLimited_iff, NormedSpace.isLimited_iff_forall_tendsto]
  refine ⟨isBounded_pooledUnitBallImage_iff.mpr h𝒯.isBounded, fun f hf ε hε ↦ ?_⟩
  have hfin : ∀ t ⊆ 𝒯, t.Finite →
      ∀ δ' > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ pooledUnitBallImage t, |f n y| < δ' := fun t hts htf δ' hδ' ↦ by
    have hlim : NormedSpace.IsLimited ℝ (pooledUnitBallImage t) := by
      rw [pooledUnitBallImage_finset_eq htf]
      exact isLimited_biUnion_finset htf.toFinset _ fun S hS ↦
        isLimitedOp_iff.mp (hmem S (hts (htf.mem_toFinset.mp hS)))
    simpa only [Real.norm_eq_abs] using
      (NormedSpace.isLimited_iff_forall_tendsto.mp hlim).2 f hf δ' hδ'
  simpa only [Real.norm_eq_abs] using totallyBounded_uniform_null h𝒯 hf hfin hε

/-- Every totally bounded set of almost limited operators is collectively almost limited. -/
theorem isCollectivelyAlmostLimited_of_totallyBounded
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : TotallyBounded 𝒯) (hmem : ∀ T ∈ 𝒯, IsAlmostLimitedOp T) :
    IsCollectivelyAlmostLimited 𝒯 := by
  rw [isCollectivelyAlmostLimited_iff, isAlmostLimitedSet_iff]
  refine ⟨isBounded_pooledUnitBallImage_iff.mpr h𝒯.isBounded, fun f hf hdisj ε hε ↦ ?_⟩
  have hfin : ∀ t ⊆ 𝒯, t.Finite → ∀ δ' > 0, ∃ N, ∀ n ≥ N, ∀ y ∈ pooledUnitBallImage t,
      |(OrderedDual.ofOrderedDual (f n)) y| < δ' := fun t hts htf δ' hδ' ↦ by
    have halim : IsAlmostLimitedSet (pooledUnitBallImage t) := by
      rw [pooledUnitBallImage_finset_eq htf]
      exact isAlmostLimitedSet_biUnion_finset htf.toFinset _ fun S hS ↦
        isAlmostLimitedOp_iff.mp (hmem S (hts (htf.mem_toFinset.mp hS)))
    exact (isAlmostLimitedSet_iff.mp halim).2 f hf hdisj δ' hδ'
  exact totallyBounded_uniform_null h𝒯 hf hfin hε

/-- Every totally bounded set of weakly compact operators is collectively weakly compact. -/
theorem isCollectivelyWeaklyCompact_of_totallyBounded
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {𝒯 : Set (X →L[ℝ] Y)} (h𝒯 : TotallyBounded 𝒯) (hmem : ∀ T ∈ 𝒯, T.IsWeaklyCompact) :
    IsCollectivelyWeaklyCompact 𝒯 := by
  rw [isCollectivelyWeaklyCompact_iff, isRelWeaklyCompactSet_iff]
  refine TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact fun ε hε ↦ ?_
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded h𝒯 ε hε
  have hwc_fin : IsRelWeaklyCompactSet (pooledUnitBallImage t) := by
    rw [pooledUnitBallImage_finset_eq ht_fin]
    refine isRelWeaklyCompactSet_biUnion_finset ht_fin.toFinset _ fun S hS ↦ ?_
    rw [isRelWeaklyCompactSet_iff, ← ContinuousLinearMap.isWeaklyCompact_def]
    exact hmem S (ht_sub (ht_fin.mem_toFinset.mp hS))
  let K : Set Y :=
    (toWeakSpace ℝ Y) ⁻¹' _root_.closure (toWeakSpace ℝ Y '' pooledUnitBallImage t)
  refine ⟨K, ?_, fun y hy ↦ ?_⟩
  · rw [Set.image_preimage_eq _ (toWeakSpace ℝ Y).surjective]
    exact isRelWeaklyCompactSet_iff.mp hwc_fin
  · obtain ⟨T, hT, x, hx, rfl⟩ := mem_pooledUnitBallImage_iff.mp hy
    obtain ⟨S, hSt, hTS⟩ := mem_iUnion₂.mp (ht_cov hT)
    exact ⟨S x, (_root_.subset_closure : (toWeakSpace ℝ Y '' pooledUnitBallImage t : _) ⊆ _)
      (mem_image_of_mem _ (mem_pooledUnitBallImage_iff.mpr ⟨S, hSt, x, hx, rfl⟩)),
      (norm_sub_apply_lt_of_mem_closedBall hx hTS).le⟩

/-- Every totally bounded set of L-weakly compact operators is collectively L-weakly compact. -/
theorem isCollectivelyLwc_of_totallyBounded
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {𝒯 : Set (X →L[ℝ] F)} (h𝒯 : TotallyBounded 𝒯)
    (hmem : ∀ T ∈ 𝒯, ContinuousLinearMap.IsLwcOp T) :
    IsCollectivelyLwc 𝒯 := by
  rw [isCollectivelyLwc_iff, isLwcBoundedSet_iff]
  refine ⟨isBounded_pooledUnitBallImage_iff.mpr h𝒯.isBounded,
    NormedSpace.isLwcSet_iff_nonneg.mpr fun d hd0 hd hdisj ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    Metric.finite_approx_of_totallyBounded h𝒯 (ε / 2) (half_pos hε)
  have hlwc_fin : NormedSpace.IsLwcSet (pooledUnitBallImage t) := by
    rw [pooledUnitBallImage_finset_eq ht_fin]
    exact isLwcSet_biUnion_finset ht_fin.toFinset _ fun S hS ↦
      ContinuousLinearMap.isLwcOp_iff.mp (hmem S (ht_sub (ht_fin.mem_toFinset.mp hS)))
  have happrox : ∀ n, ∃ z ∈ pooledUnitBallImage t, d n ≤ |z| + |Classical.choose (hd n) - z| ∧
      ‖Classical.choose (hd n) - z‖ < ε / 2 := fun n ↦ by
    let y : F := Classical.choose (hd n)
    have hy : y ∈ pooledUnitBallImage 𝒯 ∧ |d n| ≤ |y| := Classical.choose_spec (hd n)
    obtain ⟨T, hT, x, hx, hTy⟩ := mem_pooledUnitBallImage_iff.mp hy.1
    obtain ⟨S, hSt, hTS⟩ := mem_iUnion₂.mp (ht_cov hT)
    have hdiff : ‖y - S x‖ < ε / 2 := hTy ▸ norm_sub_apply_lt_of_mem_closedBall hx hTS
    have hyle : |y| ≤ |S x| + |y - S x| := by
      simpa [add_sub_cancel] using abs_add_le (S x) (y - S x)
    exact ⟨S x, mem_pooledUnitBallImage_iff.mpr ⟨S, hSt, x, hx, rfl⟩,
      ((abs_of_nonneg (hd0 n)).symm.trans_le hy.2).trans hyle, hdiff⟩
  choose z hzmem hdle hznorm using happrox
  let u : ℕ → F := fun n ↦ d n ⊓ |z n|
  have hsplit := fun n ↦ riesz_split_le_add (hd0 n) (abs_nonneg (z n)) (abs_nonneg _) (hdle n)
  have hu_mem : ∀ n, u n ∈ LatticeOrderedAddCommGroup.solidClosure (pooledUnitBallImage t) :=
    fun n ↦ ⟨z n, hzmem n, (abs_of_nonneg (hsplit n).1).trans_le (hsplit n).2.1⟩
  have hu_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n) := fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left
      ((abs_of_nonneg (hsplit m).1).trans_le (inf_le_left.trans (le_abs_self _)))
      (VectorLattice.disjoint_of_abs_le_right
        ((abs_of_nonneg (hsplit n).1).trans_le (inf_le_left.trans (le_abs_self _))) (hdisj m n hmn))
  refine (Metric.tendsto_nhds.mp (hlwc_fin u hu_mem hu_disj) (ε / 2) (half_pos hε)).mono
    fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have hvn : ‖d n - u n‖ < ε / 2 := ((norm_le_norm_of_nonneg_of_le (hsplit n).2.2.1
    (hsplit n).2.2.2.1).trans_eq (norm_abs_eq_norm _)).trans_lt (hznorm n)
  calc ‖d n‖ = ‖u n + (d n - u n)‖ := congrArg norm (hsplit n).2.2.2.2
    _ ≤ ‖u n‖ + ‖d n - u n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn hvn
    _ = ε := add_halves ε

end TotallyBoundedCollective

end Papers.arxiv_2407_10455

end
