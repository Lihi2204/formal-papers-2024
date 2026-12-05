module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.DirectSum
public import Papers.arxiv_2403_02016.OperatorsAndPolars

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Coarse `p`-Limited Subsets of Locally Convex Spaces

Complete formalization of Section 4 of Saak Gabriyelyan, *Limited type
subsets of locally convex spaces*, `arXiv:2403.02016v1`:

1. **Permanence, countable reduction, exponent monotonicity, and dual pairs** (Lemma 4.1): von
Neumann boundedness, closure of `coarsePLimitedSets 𝕜 p E`
   under subsets, finite unions, Minkowski sums, scalar multiples, absolutely convex hulls, closed
   absolutely convex hulls, and continuous linear images, countable-subset reduction, repaired
   exponent monotonicity (`p ≤ q` implies `CL_q(E) ⊆ CL_p(E)`) with strictness on Banach spaces for
   `1 ≤ p < q ≤ ∞`, and non-invariance under passing from `E` to `WeakSpace 𝕜 E`.
2. **Comparison with `(p, p)`-`(V*)` and `p`-limited sets** (Proposition 4.2): criteria via
`seqAdjointLp` / `seqAdjointC0`, unconditional
   inclusion for `1 < p < ∞`, coincidence at `p = ∞` when `Set.range seqAdjointC0` exhausts weakly
   null dual sequences, and inclusion of `p`-limited sets and finite sets.
3. **Products and locally convex direct sums** (Proposition 4.3):
   coordinatewise characterizations in `Π i, E i` and `LCVSDirectSum ι E`.

## Main declarations

- `Papers.arxiv_2403_02016.coarsePLimitedSets`,
  `Papers.arxiv_2403_02016.IsCoarsePLimited.isVonNBounded`,
  `Papers.arxiv_2403_02016.IsCoarsePLimited.closedAbsConvexHull`,
  `Papers.arxiv_2403_02016.IsCoarsePLimited.image`,
  `Papers.arxiv_2403_02016.isCoarsePLimited_iff_forall_countable`
- `Papers.arxiv_2403_02016.isCoarsePLimited_of_le`,
  `Papers.arxiv_2403_02016.coarsePLimitedSets_antitone`,
  `Papers.arxiv_2403_02016.coarsePLimitedSets_lp_two_subset_one_counterexample`,
  `Papers.arxiv_2403_02016.exists_banach_isCoarsePLimited_not_isCoarsePLimited_of_lt`,
  `Papers.arxiv_2403_02016.weakSpaceStrongDualEquiv`,
  `Papers.arxiv_2403_02016.isCoarsePLimited_toWeakSpace_of_isVonNBounded`,
  `Papers.arxiv_2403_02016.exists_weakSpace_isCoarsePLimited_not_isCoarsePLimited`
- `Papers.arxiv_2403_02016.IsPQVStarSet.isCoarsePLimited`,
  `Papers.arxiv_2403_02016.IsPQVStarSet.isCoarsePLimited_of_one_lt`,
  `Papers.arxiv_2403_02016.isPVStarSet_top_iff_isCoarsePLimited`,
  `Papers.arxiv_2403_02016.IsPLimited.isCoarsePLimited`
- `Papers.arxiv_2403_02016.isCoarsePLimited_pi_iff`,
  `Papers.arxiv_2403_02016.isCoarsePLimited_locallyConvexDirectSum_iff`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`, Section 4):
- `\label{l:coarse-p-limited}`: `coarsePLimitedSets`, `IsCoarsePLimited.isVonNBounded`,
  `IsCoarsePLimited.subset`, `IsCoarsePLimited.union`, `IsCoarsePLimited.biUnion_finset`,
  `isCoarsePLimited_of_finite`, `IsCoarsePLimited.add`, `IsCoarsePLimited.smul_set`,
  `IsCoarsePLimited.absConvexHull`, `IsCoarsePLimited.closedAbsConvexHull`,
  `IsCoarsePLimited.image`, `isCoarsePLimited_iff_forall_countable`, `isCoarsePLimited_of_le`,
  `coarsePLimitedSets_antitone`, `coarsePLimitedSets_lp_two_subset_one_counterexample`,
  `exists_banach_isCoarsePLimited_not_isCoarsePLimited_of_lt`, `weakSpaceStrongDualEquiv`,
  `isCoarsePLimited_toWeakSpace_of_isVonNBounded`,
  `exists_weakSpace_isCoarsePLimited_not_isCoarsePLimited`
- `\label{p:pV*-coarse-p-lim}`: `IsPQVStarSet.isCoarsePLimited_of_ne_top`,
  `IsPVStarSet.isCoarsePLimited_top`, `IsPQVStarSet.isCoarsePLimited`,
  `isWeaklyPSummable_seqAdjointLp_of_one_lt`, `IsPQVStarSet.isCoarsePLimited_of_one_lt`,
  `isPVStarSet_top_iff_isCoarsePLimited`, `IsPLimited.isCoarsePLimited`, `isPLimited_of_finite`
- `\label{p:product-coarse-p-lim}`: `isCoarsePLimited_pi_iff`,
  `isCoarsePLimited_locallyConvexDirectSum_iff`

## Formalization Notes

In `arXiv:2403.02016v1`, Lemma 4.1(v) (`main.tex:1132`, citing Galindo--Miranda, Remark 2) states
that even on Banach spaces there is no inclusion relationship between $\mathsf{CL}_p(E)$ and
$\mathsf{CL}_q(E)$ for $p \neq q$. In fact, for every topological vector space $E$ and all
$1 \le p \le q \le \infty$, one always has $\mathsf{CL}_q(E) \subseteq \mathsf{CL}_p(E)$
(`isCoarsePLimited_of_le`, `coarsePLimitedSets_antitone`), witnessed on
$\ell_2(\mathbb{N}, \mathbb{R})$ at $p = 1 \neq 2 = q$
(`coarsePLimitedSets_lp_two_subset_one_counterexample`). Only the reverse inclusion fails in general
when $1 \le p < q \le \infty$
(`exists_banach_isCoarsePLimited_not_isCoarsePLimited_of_lt`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Permanence, Countable Reduction, Exponent Monotonicity, and Dual Pairs (Lemma 4.1) -/

section Lemma41

/-- Family `CL_p(E)` of all coarse `p`-limited subsets of `E` (`1 ≤ p ≤ ∞`). -/
def coarsePLimitedSets (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type*)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Set (Set E) :=
  {A : Set E | IsCoarsePLimited 𝕜 p A}

theorem coarsePLimitedSets_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type*)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    coarsePLimitedSets 𝕜 p E = {A : Set E | IsCoarsePLimited 𝕜 p A} := by rfl

@[simp] theorem mem_coarsePLimitedSets {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set E} :
    A ∈ coarsePLimitedSets 𝕜 p E ↔ IsCoarsePLimited 𝕜 p A := Iff.rfl

private def c0Single (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : C₀(ℕ, 𝕜) where
  toFun m := if m = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n + 1, fun m hm ↦ by
      simp [Nat.ne_of_gt hm]⟩)

@[simp] private lemma c0Single_apply_same {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) :
    c0Single 𝕜 n n = 1 := by change (if n = n then (1 : 𝕜) else 0) = 1; simp

private lemma c0Single_apply_of_ne {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} (h : m ≠ n) :
    c0Single 𝕜 n m = 0 := by change (if m = n then (1 : 𝕜) else 0) = 0; simp [h]

private lemma norm_c0Single {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) : ‖c0Single 𝕜 n‖ = 1 := by
  refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun m ↦ ?_)
    (by simpa using ZeroAtInftyContinuousMap.norm_coe_le_norm (c0Single 𝕜 n) n)
  by_cases h : m = n; · subst h; simp
  simp [c0Single_apply_of_ne h]

private lemma isBounded_strongDual_image_of_isCoarsePLimited {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set E}
    (hA : IsCoarsePLimited 𝕜 p A) (χ : StrongDual 𝕜 E) : IsBounded (χ '' A) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · let ι₀ : 𝕜 →L[𝕜] C₀(ℕ, 𝕜) := .smulRight (.id 𝕜 𝕜) (c0Single 𝕜 0)
    exact ((ZeroAtInftyContinuousMap.evalCLM 𝕜 (β := 𝕜) 0).lipschitzWith.isBounded_image
      ((isCoarsePLimited_top_iff.1 hA (ι₀.comp χ)).isBounded.subset subset_closure)).subset
      fun _ ⟨x, hx, heq⟩ ↦ ⟨(ι₀.comp χ) x, mem_image_of_mem _ hx, by simp [← heq, ι₀]⟩
  · let ι₀ : 𝕜 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p := .smulRight (.id 𝕜 𝕜) (lp.single p 0 1)
    exact ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p 0).lipschitzWith.isBounded_image
      (((isCoarsePLimited_of_ne_top hp).1 hA (ι₀.comp χ)).isBounded.subset subset_closure)).subset
      fun _ ⟨x, hx, heq⟩ ↦
        ⟨(ι₀.comp χ) x, mem_image_of_mem _ hx, by simp [← heq, ι₀, lp.single_apply]⟩

/-- **Lemma 4.1(i)**: In a locally convex space, every coarse `p`-limited subset is von Neumann
bounded. -/
theorem IsCoarsePLimited.isVonNBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set E}
    (hA : IsCoarsePLimited 𝕜 p A) : IsVonNBounded 𝕜 A :=
  (Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)).2
    (isBounded_strongDual_image_of_isCoarsePLimited hA)

private lemma isCompact_closure_image_iff_countable {X Y : Type*} [MetricSpace Y] (f : X → Y)
    {A : Set X} : IsCompact (closure (f '' A)) ↔
      ∀ C ⊆ A, C.Countable → IsCompact (closure (f '' C)) := by
  refine ⟨fun h C hCA _ ↦ h.of_isClosed_subset isClosed_closure (closure_mono (image_mono hCA)),
    fun h ↦ isCompact_iff_isSeqCompact.2 fun y hy ↦ ?_⟩
  have hex (n : ℕ) : ∃ a ∈ A, dist (y n) (f a) < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.1 (hy n) (((n : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨a, ha, hd⟩
  choose a haA hdist using hex
  obtain ⟨z, hz, φ, hφ, hlim⟩ := (h (Set.range a) (range_subset_iff.2 haA)
    (countable_range a)).isSeqCompact fun n ↦ subset_closure (mem_image_of_mem f ⟨n, rfl⟩)
  refine ⟨z, closure_mono (image_mono (range_subset_iff.2 haA)) hz, φ, hφ,
    Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (tendsto_inv_atTop_zero.comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ (dist_triangle (y (φ k)) (f (a (φ k))) z).trans_lt <|
    (add_lt_add ((hdist (φ k)).trans ?_) (hN₁ k (le_of_max_le_left hk))).trans_eq (add_halves ε)⟩
  have hlt := hN₂ k (le_of_max_le_right hk)
  dsimp only [Function.comp_def] at hlt
  rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt

section Permanence
universe u₁
variable {𝕜 : Type u₁} {E L : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : Set E}

private lemma lift_unary (hA : IsCoarsePLimited 𝕜 p A)
    (h : ∀ {Y : Type u₁} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
      [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] (T : E →L[𝕜] Y),
      IsCompact (closure (T '' A)) → IsCompact (closure (T '' B))) : IsCoarsePLimited 𝕜 p B := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦ h T (isCoarsePLimited_top_iff.1 hA T)
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦ h T ((isCoarsePLimited_of_ne_top hp).1 hA T)

private lemma lift_binary (hA : IsCoarsePLimited 𝕜 p A) (hB : IsCoarsePLimited 𝕜 p B) {C : Set E}
    (h : ∀ {Y : Type u₁} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : E →L[𝕜] Y),
      IsCompact (closure (T '' A)) → IsCompact (closure (T '' B)) → IsCompact (closure (T '' C))) :
    IsCoarsePLimited 𝕜 p C := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦
      h T (isCoarsePLimited_top_iff.1 hA T) (isCoarsePLimited_top_iff.1 hB T)
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦
      h T ((isCoarsePLimited_of_ne_top hp).1 hA T) ((isCoarsePLimited_of_ne_top hp).1 hB T)

/-- **Lemma 4.1(ii) (subsets)**: Subsets of coarse `p`-limited sets are coarse `p`-limited. -/
theorem IsCoarsePLimited.subset (hB : IsCoarsePLimited 𝕜 p B) (hAB : A ⊆ B) :
    IsCoarsePLimited 𝕜 p A :=
  lift_unary hB fun _ hc ↦ hc.of_isClosed_subset isClosed_closure (closure_mono (image_mono hAB))

/-- **Lemma 4.1(ii) (binary unions)**: Finite unions of coarse `p`-limited sets are coarse
`p`-limited. -/
theorem IsCoarsePLimited.union (hA : IsCoarsePLimited 𝕜 p A) (hB : IsCoarsePLimited 𝕜 p B) :
    IsCoarsePLimited 𝕜 p (A ∪ B) :=
  lift_binary hA hB fun _ hcA hcB ↦ by rw [image_union, closure_union]; exact hcA.union hcB

/-- **Lemma 4.1(ii) (indexed finite unions)**: Finite unions of coarse `p`-limited sets are coarse
`p`-limited. -/
theorem IsCoarsePLimited.biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsCoarsePLimited 𝕜 p (f i)) : IsCoarsePLimited 𝕜 p (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every finite subset of `E` is coarse `p`-limited. -/
theorem isCoarsePLimited_of_finite (hA : A.Finite) : IsCoarsePLimited 𝕜 p A := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦ by
      rw [(hA.image T).isClosed.closure_eq]; exact (hA.image T).isCompact
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦ by
      rw [(hA.image T).isClosed.closure_eq]; exact (hA.image T).isCompact

@[simp] theorem isCoarsePLimited_singleton (x : E) : IsCoarsePLimited 𝕜 p ({x} : Set E) :=
  isCoarsePLimited_of_finite (finite_singleton x)

theorem IsCoarsePLimited.insert (hA : IsCoarsePLimited 𝕜 p A) (x : E) :
    IsCoarsePLimited 𝕜 p (insert x A) := by
  rw [← singleton_union]; exact (isCoarsePLimited_singleton x).union hA

/-- **Lemma 4.1(ii) (Minkowski sums)**: Minkowski sums of coarse `p`-limited sets are coarse
`p`-limited. -/
theorem IsCoarsePLimited.add (hA : IsCoarsePLimited 𝕜 p A) (hB : IsCoarsePLimited 𝕜 p B) :
    IsCoarsePLimited 𝕜 p (A + B) :=
  lift_binary hA hB fun T hcA hcB ↦ (hcA.add hcB).of_isClosed_subset isClosed_closure <|
    closure_minimal (by
      rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; rw [map_add]
      exact add_mem_add (subset_closure (mem_image_of_mem T ha))
        (subset_closure (mem_image_of_mem T hb))) (hcA.add hcB).isClosed

/-- **Lemma 4.1(ii) (scalar multiples)**: Scalar multiples of coarse `p`-limited sets are coarse
`p`-limited. -/
theorem IsCoarsePLimited.smul_set (c : 𝕜) (hA : IsCoarsePLimited 𝕜 p A) :
    IsCoarsePLimited 𝕜 p (c • A) :=
  lift_unary hA fun T hcpt ↦ (hcpt.image (continuous_const_smul c)).of_isClosed_subset
    isClosed_closure <| closure_minimal (by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [map_smul]
      exact smul_mem_smul_set (subset_closure (mem_image_of_mem T ha)))
      (hcpt.image (continuous_const_smul c)).isClosed

/-- **Lemma 4.1(ii) (closed absolutely convex hulls)**: The closed `𝕜`-absolutely convex hull of a
coarse `p`-limited set is coarse `p`-limited. -/
theorem IsCoarsePLimited.closedAbsConvexHull (hA : IsCoarsePLimited 𝕜 p A) :
    IsCoarsePLimited 𝕜 p (closedAbsConvexHull 𝕜 A) :=
  lift_unary hA fun {Y} _ _ _ _ _ T hcpt ↦ by
    let D : Set 𝕜 := Metric.closedBall (0 : 𝕜) 1
    let B₀ : Set Y := (fun q : 𝕜 × Y ↦ q.1 • q.2) '' (D ×ˢ closure (T '' A))
    have hBcpt : IsCompact B₀ := ((isCompact_closedBall (0 : 𝕜) 1).prod hcpt).image continuous_smul
    have hBbal : Balanced 𝕜 B₀ := by
      rintro c hc _ ⟨_, ⟨⟨d, z⟩, ⟨hd, hz⟩, rfl⟩, rfl⟩
      refine ⟨(c * d, z), ⟨?_, hz⟩, mul_smul c d z⟩; rw [mem_closedBall_zero_iff] at hd ⊢
      exact (norm_mul c d).le.trans ((mul_le_mul hc hd (norm_nonneg d) zero_le_one).trans_eq
        (one_mul 1))
    let C : Set Y := convexHull ℝ B₀
    have hMabs : AbsConvex 𝕜 (closure C) := AbsConvex.closure ⟨fun c hc ↦ by
        rw [← image_smul, image_subset_iff]
        exact convexHull_min (fun _ hy ↦ subset_convexHull ℝ B₀ (hBbal c hc (smul_mem_smul_set hy)))
          ((convex_convexHull ℝ B₀).linear_preimage ((LinearMap.lsmul 𝕜 Y c).restrictScalars ℝ)),
      fun x hx y hy a b ha hb hab ↦ by
        have ha' := RCLike.nonneg_iff.1 ha; have hb' := RCLike.nonneg_iff.1 hb
        have haeq : a = algebraMap ℝ 𝕜 (RCLike.re a) := by
          nth_rw 1 [← RCLike.re_add_im a]; simp [ha'.2, RCLike.algebraMap_eq_ofReal]
        have hbeq : b = algebraMap ℝ 𝕜 (RCLike.re b) := by
          nth_rw 1 [← RCLike.re_add_im b]; simp [hb'.2, RCLike.algebraMap_eq_ofReal]
        rw [haeq, hbeq, algebraMap_smul, algebraMap_smul]
        exact (convex_convexHull ℝ B₀) hx hy ha'.1 hb'.1 (by simpa using congrArg RCLike.re hab)⟩
    have hsub := closedAbsConvexHull_min (𝕜 := 𝕜) (s := A) (t := T ⁻¹' closure C)
      (fun x hx ↦ subset_closure (subset_convexHull ℝ B₀
        ⟨(1, T x), ⟨by simp [D], subset_closure (mem_image_of_mem T hx)⟩, one_smul 𝕜 (T x)⟩))
      ⟨by rintro c hc _ ⟨w, hw, rfl⟩; change T (c • w) ∈ closure C; rw [map_smul]
          exact hMabs.1 c hc (smul_mem_smul_set hw),
        fun x hx y hy a b ha hb hab ↦ by
          change T (a • x + b • y) ∈ closure C; rw [map_add, map_smul, map_smul]
          exact hMabs.2 hx hy ha hb hab⟩ (isClosed_closure.preimage T.continuous)
    exact ((TotallyBounded.convexHull hBcpt.totallyBounded).closure.isCompact_of_isComplete
      isClosed_closure.isComplete).of_isClosed_subset isClosed_closure
      (closure_minimal (image_subset_iff.2 hsub) isClosed_closure)

/-- **Lemma 4.1(ii) (absolutely convex hulls)**: The `𝕜`-absolutely convex hull of a coarse
`p`-limited set is coarse `p`-limited. -/
theorem IsCoarsePLimited.absConvexHull (hA : IsCoarsePLimited 𝕜 p A) :
    IsCoarsePLimited 𝕜 p (absConvexHull 𝕜 A) :=
  hA.closedAbsConvexHull.subset absConvexHull_subset_closedAbsConvexHull

/-- **Lemma 4.1(iii)**: Continuous linear images of coarse `p`-limited sets are coarse
`p`-limited. -/
theorem IsCoarsePLimited.image (T : E →L[𝕜] L) (hA : IsCoarsePLimited 𝕜 p A) :
    IsCoarsePLimited 𝕜 p (T '' A) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun S ↦ by
      rw [← image_comp]; exact isCoarsePLimited_top_iff.1 hA (S.comp T)
  · exact (isCoarsePLimited_of_ne_top hp).2 fun S ↦ by
      rw [← image_comp]; exact (isCoarsePLimited_of_ne_top hp).1 hA (S.comp T)

/-- **Lemma 4.1(iv)**: A subset `A ⊆ E` is coarse `p`-limited if and only if every countable
subset `C ⊆ A` is coarse `p`-limited. -/
theorem isCoarsePLimited_iff_forall_countable :
    IsCoarsePLimited 𝕜 p A ↔ ∀ C ⊆ A, C.Countable → IsCoarsePLimited 𝕜 p C := by
  refine ⟨fun hA C hCA _ ↦ hA.subset hCA, fun h ↦ ?_⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦ (isCompact_closure_image_iff_countable T).2
      fun C hCA hCc ↦ isCoarsePLimited_top_iff.1 (h C hCA hCc) T
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦ (isCompact_closure_image_iff_countable T).2
      fun C hCA hCc ↦ (isCoarsePLimited_of_ne_top hp).1 (h C hCA hCc) T

end Permanence

section ExponentAndDualPair

private def natFinRec {α : Type*} (step : ∀ j : ℕ, (Fin j → α) → α) : ℕ → α :=
  let pref : ∀ r : ℕ, Fin r → α :=
    Nat.rec Fin.elim0 fun r prev i ↦ if h : i.1 < r then prev ⟨i.1, h⟩ else step r prev
  fun j ↦ step j (pref j)

private lemma natFinRec_eq {α : Type*} (step : ∀ j : ℕ, (Fin j → α) → α) (j : ℕ) :
    natFinRec step j = step j (fun i : Fin j ↦ natFinRec step i.1) := by
  let pref : ∀ r : ℕ, Fin r → α :=
    Nat.rec Fin.elim0 fun r prev i ↦ if h : i.1 < r then prev ⟨i.1, h⟩ else step r prev
  suffices hall : ∀ r : ℕ, pref r = fun i : Fin r ↦ natFinRec step i.1 by
    change step j (pref j) = _; rw [hall j]
  intro r; induction r with
  | zero => ext i; exact i.elim0
  | succ r ih =>
    ext ⟨i, hi⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · change (if h' : i < r then pref r ⟨i, h'⟩ else step r (pref r)) = natFinRec step i
      simp [h, ih]
    · change (if h' : i < i then pref i ⟨i, h'⟩ else step i (pref i)) = natFinRec step i
      simp; rfl

private lemma not_isCompact_closure_range_of_dist_ge_one {Y : Type*} [PseudoMetricSpace Y]
    {e : ℕ → Y} (hdist : ∀ n m, n ≠ m → 1 ≤ dist (e n) (e m)) :
    ¬ IsCompact (closure (Set.range e)) := fun hcpt ↦ by
  obtain ⟨z, _, φ, hφ, hlim⟩ := hcpt.isSeqCompact fun n ↦ subset_closure ⟨n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num)
  have hd : dist (e (φ N)) (e (φ (N + 1))) < 1 := (dist_triangle_right _ _ z).trans_lt
    ((add_lt_add (hN N le_rfl) (hN (N + 1) (Nat.le_succ N))).trans_eq (by norm_num))
  linarith [hdist (φ N) (φ (N + 1)) (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))]

private lemma not_isCoarsePLimited_range_c0Single {𝕜 : Type*} [RCLike 𝕜] :
    ¬ IsCoarsePLimited 𝕜 ∞ (Set.range (c0Single 𝕜)) := fun h ↦ by
  have hcpt := isCoarsePLimited_top_iff.1 h (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜))
  rw [show ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) '' _ = _ from image_id _] at hcpt
  refine not_isCompact_closure_range_of_dist_ge_one (fun n m hnm ↦ ?_) hcpt
  rw [dist_eq_norm]
  have h1 : ‖(c0Single 𝕜 n - c0Single 𝕜 m) n‖ = 1 := by simp [c0Single_apply_of_ne hnm]
  exact h1 ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm _ n

private lemma not_isCoarsePLimited_range_single_lp {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) :
    ¬ IsCoarsePLimited 𝕜 q (Set.range fun n : ℕ ↦ lp.single q n (1 : 𝕜)) := fun h ↦ by
  have hcpt := (isCoarsePLimited_of_ne_top hq).1 h (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q))
  rw [show ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) '' _ = _ from image_id _] at hcpt
  refine not_isCompact_closure_range_of_dist_ge_one (fun n m hnm ↦ ?_) hcpt
  rw [dist_eq_norm]
  let d : lp (fun _ : ℕ ↦ 𝕜) q := lp.single q n 1 - lp.single q m 1
  have h1 : ‖d n‖ = 1 := by simp [d, lp.single_apply, Pi.single_eq_of_ne hnm]
  exact h1 ▸ lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' d n

private noncomputable def lpBlockTruncCLM (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (I : Finset ℕ) : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  ∑ n ∈ I, .smulRight (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n) (lp.single p n 1)

private lemma lpBlockTruncCLM_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (I : Finset ℕ) (y : lp (fun _ : ℕ ↦ 𝕜) p) (m : ℕ) :
    lpBlockTruncCLM 𝕜 I y m = if m ∈ I then y m else 0 := by
  simp only [lpBlockTruncCLM, sum_apply, ContinuousLinearMap.smulRight_apply, lp.evalCLM_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  by_cases hm : m ∈ I
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hnm)])
      (fun h ↦ absurd hm h)]; simp
  · simp only [hm, ↓reduceIte]
    exact Finset.sum_eq_zero fun n hn ↦ by simp [Pi.single_eq_of_ne (fun h : m = n ↦ hm (h ▸ hn))]

private lemma norm_lpBlockTruncCLM_rpow {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (I : Finset ℕ) (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖lpBlockTruncCLM 𝕜 I y‖ ^ p.toReal = ∑ m ∈ I, ‖y m‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lp.norm_rpow_eq_tsum hp_pos, tsum_eq_sum (s := I)]
  · exact Finset.sum_congr rfl fun m hm ↦ by simp [lpBlockTruncCLM_apply, hm]
  · intro m hm; simp [lpBlockTruncCLM_apply, hm, Real.zero_rpow hp_pos.ne']

private noncomputable def lpBlockContraction {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r s : ℕ → ℕ) (hdisj : Pairwise (Disjoint on fun j ↦ Finset.Ico (r j) (s j)))
    (ψ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (hψ : ∀ j, ‖ψ j‖ ≤ 1) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  let hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let f (j : ℕ) : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
    (ψ j).comp (lpBlockTruncCLM 𝕜 (Finset.Ico (r j) (s j)))
  let hsum_le (y : lp (fun _ : ℕ ↦ 𝕜) p) (F : Finset ℕ) :
      ∑ j ∈ F, ‖f j y‖ ^ p.toReal ≤ ‖y‖ ^ p.toReal := by
    have hstep (j : ℕ) : ‖f j y‖ ^ p.toReal ≤ ∑ m ∈ Finset.Ico (r j) (s j), ‖y m‖ ^ p.toReal :=
      (Real.rpow_le_rpow (norm_nonneg _) (((ψ j).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (hψ j) (norm_nonneg _)).trans_eq (one_mul _)))
        hp_pos.le).trans_eq (norm_lpBlockTruncCLM_rpow hp _ y)
    exact ((Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq
      (Finset.sum_biUnion (hdisj.set_pairwise ↑F)).symm).trans
      (((lp.hasSum_norm hp_pos y).summable.sum_le_tsum _ fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _).trans_eq (lp.hasSum_norm hp_pos y).tsum_eq)
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun j ↦ f j y, memℓp_gen' (hsum_le y)⟩
      map_add' := fun x y ↦ by ext j; exact map_add (f j) x y
      map_smul' := fun c x ↦ by ext j; exact map_smul (f j) c x }
    1 fun y ↦ by rw [one_mul]; exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg y) (hsum_le y)

private lemma lpBlockContraction_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r s : ℕ → ℕ) (hdisj : Pairwise (Disjoint on fun j ↦ Finset.Ico (r j) (s j)))
    (ψ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (hψ : ∀ j, ‖ψ j‖ ≤ 1)
    (y : lp (fun _ : ℕ ↦ 𝕜) p) (j : ℕ) :
    lpBlockContraction hp r s hdisj ψ hψ y j =
      ψ j (lpBlockTruncCLM 𝕜 (Finset.Ico (r j) (s j)) y) := rfl

private lemma norm_lpBlockContraction_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r s : ℕ → ℕ) (hdisj : Pairwise (Disjoint on fun j ↦ Finset.Ico (r j) (s j)))
    (ψ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)) (hψ : ∀ j, ‖ψ j‖ ≤ 1) :
    ‖lpBlockContraction hp r s hdisj ψ hψ‖ ≤ 1 := by
  dsimp only [lpBlockContraction]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def lpToC0CLM (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨⟨fun n ↦ y n, continuous_of_discreteTopology⟩, by
        rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
        exact lp.isSeqInLpOrC0_top_iff.1 ((lp.IsSeqInLpOrC0.of_ne_top hp (lp.memℓp y)).mono le_top)⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun y ↦ by
      rw [one_mul]; exact (ZeroAtInftyContinuousMap.norm_le (norm_nonneg y)).2 fun n ↦
        lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' y n

@[simp] private lemma lpToC0CLM_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (y : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) : lpToC0CLM 𝕜 hp y n = y n := rfl

private lemma pairwise_disjoint_Ico {r s : ℕ → ℕ} (hrs : ∀ j, r j < s j)
    (hstep : ∀ j, s j ≤ r (j + 1)) : Pairwise (Disjoint on fun j ↦ Finset.Ico (r j) (s j)) := by
  have hmono : Monotone r := monotone_nat_of_le_succ fun j ↦ (hrs j).le.trans (hstep j)
  have hlt_le : ∀ {i j : ℕ}, i < j → s i ≤ r j := fun hij ↦
    (hstep _).trans (hmono (Nat.succ_le_of_lt hij))
  intro i j hij; rcases lt_or_gt_of_ne hij with h | h
  · exact Finset.disjoint_left.2 fun m hm₁ hm₂ ↦
      not_lt_of_ge ((hlt_le h).trans (Finset.mem_Ico.1 hm₂).1) (Finset.mem_Ico.1 hm₁).2
  · exact Finset.disjoint_left.2 fun m hm₁ hm₂ ↦
      not_lt_of_ge ((hlt_le h).trans (Finset.mem_Ico.1 hm₁).1) (Finset.mem_Ico.1 hm₂).2

private lemma lp_tail_anti {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    (∑' k : ℕ, ‖y (k + m₂)‖ ^ p.toReal) ≤ ∑' k : ℕ, ‖y (k + m₁)‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have h1 := (((lp.memℓp y).summable hp_pos).comp_injective
    (add_left_injective m₁)).sum_add_tsum_nat_add (m₂ - m₁)
  dsimp only [Function.comp_def] at h1; simp_rw [add_assoc, Nat.sub_add_cancel hm] at h1
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (m₂ - m₁)) ↦
    Real.rpow_nonneg (norm_nonneg (y (i + m₁))) p.toReal]

private lemma lp_tail_tendsto_zero {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (y : lp (fun _ : ℕ ↦ 𝕜) p) :
    Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal) atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have heq (m : ℕ) : (∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal) =
      ‖y‖ ^ p.toReal - ∑ i ∈ Finset.range m, ‖y i‖ ^ p.toReal := by
    linarith [(((lp.memℓp y).summable hp_pos).sum_add_tsum_nat_add m).trans
      (lp.hasSum_norm hp_pos y).tsum_eq]
  simpa [heq, sub_self] using
    (tendsto_const_nhds (x := ‖y‖ ^ p.toReal)).sub (lp.hasSum_norm hp_pos y).tendsto_sum_nat

private lemma bddAbove_lp_tail_image {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {B : Set (lp (fun _ : ℕ ↦ 𝕜) p)} (hbdd : IsBounded B) (m : ℕ) :
    BddAbove ((fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal) '' B) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
  refine ⟨(max C 0) ^ p.toReal, fun _ ⟨y, hy, heq⟩ ↦ heq ▸
    (lp_tail_anti hp (Nat.zero_le m) y).trans ?_⟩
  have h0 : (∑' k : ℕ, ‖y (k + 0)‖ ^ p.toReal) = ‖y‖ ^ p.toReal := by
    simpa using (lp.hasSum_norm hp_pos y).tsum_eq
  exact h0.trans_le
    (Real.rpow_le_rpow (norm_nonneg _) ((hC y hy).trans (le_max_left _ _)) hp_pos.le)

private lemma exists_tail_gt_of_not_isCompact_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {B : Set (lp (fun _ : ℕ ↦ 𝕜) p)} (hbdd : IsBounded B)
    (hnot : ¬ IsCompact (closure B)) :
    ∃ η > 0, ∀ M : ℕ, ∃ m ≥ M, ∃ y ∈ B, η < ∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal := by
  have hBne : B.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.1 hemp] at hnot; simp at hnot
  have hnot_lim := mt (isRelCompact_lp_iff hp hbdd).2 hnot
  rw [Metric.tendsto_atTop] at hnot_lim; push Not at hnot_lim
  obtain ⟨ε, hε, hex_m⟩ := hnot_lim
  refine ⟨ε / 2, half_pos hε, fun M ↦ ?_⟩
  obtain ⟨m, hmM, hdist⟩ := hex_m M
  let tail (y : lp (fun _ : ℕ ↦ 𝕜) p) : ℝ := ∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal
  have h0 : 0 ≤ sSup (tail '' B) := Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦
    heq ▸ tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hdist
  obtain ⟨_, ⟨y, hyB, rfl⟩, hy_gt⟩ := (lt_csSup_iff (bddAbove_lp_tail_image hp hbdd m)
    (hBne.image tail)).1 ((half_lt_self hε).trans_le hdist)
  exact ⟨m, hmM, y, hyB, hy_gt⟩

private lemma exists_Ico_lpBlockTruncCLM_gt {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {η : ℝ} (hη : 0 < η) {m : ℕ} {y : lp (fun _ : ℕ ↦ 𝕜) p}
    (hy : η < ∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal) :
    ∃ s > m, (η / 2) ^ p.toReal⁻¹ < ‖lpBlockTruncCLM 𝕜 (Finset.Ico m s) y‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum := ((lp.memℓp y).summable hp_pos).comp_injective (add_left_injective m)
  have htsum : (∑' k : ℕ, ((fun i ↦ ‖y i‖ ^ p.toReal) ∘ fun k ↦ k + m) k) =
      ∑' k : ℕ, ‖y (k + m)‖ ^ p.toReal := rfl
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hsum.hasSum.tendsto_sum_nat).1 (η / 2)
    (by linarith [hsum.hasSum.tsum_eq, htsum, half_lt_self hη, hy]))
  let K' := max K 1
  have hK' : η / 2 < ‖lpBlockTruncCLM 𝕜 (Finset.Ico m (m + K')) y‖ ^ p.toReal := by
    rw [norm_lpBlockTruncCLM_rpow hp, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simpa only [Function.comp_def, add_comm m] using hK K' (le_max_left K 1)
  refine ⟨m + K', by omega, (Real.rpow_lt_rpow_iff (by positivity) (norm_nonneg _) hp_pos).1 ?_⟩
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]; exact hK'

/-- **Lemma 4.1(v) (repaired always-true inclusion)**: For every topological module `E` over `𝕜` and
all `1 ≤ p ≤ q ≤ ∞`, every coarse `q`-limited subset of `E` is coarse `p`-limited. -/
theorem isCoarsePLimited_of_le {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) {A : Set E}
    (hAq : IsCoarsePLimited 𝕜 q A) : IsCoarsePLimited 𝕜 p A := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · exact hAq
  have hp : p ≠ ∞ := (hpq_lt.trans_le le_top).ne
  refine (isCoarsePLimited_of_ne_top hp).2 fun T ↦ ?_
  have hbdd : IsBounded (T '' A) := (NormedSpace.isVonNBounded_iff 𝕜).1
    ((Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)).2 fun φ ↦ by
      rw [← image_comp]; exact isBounded_strongDual_image_of_isCoarsePLimited hAq (φ.comp T))
  by_contra hnot_cpt
  obtain ⟨η, hη, hex_m⟩ := exists_tail_gt_of_not_isCompact_lp hp hbdd hnot_cpt
  set δ : ℝ := (η / 2) ^ p.toReal⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hstep_ex (M : ℕ) : ∃ blk : ℕ × ℕ × E,
      M ≤ blk.1 ∧ blk.1 < blk.2.1 ∧ blk.2.2 ∈ A ∧
        δ < ‖lpBlockTruncCLM 𝕜 (Finset.Ico blk.1 blk.2.1) (T blk.2.2)‖ := by
    obtain ⟨m, hmM, _, ⟨a, haA, rfl⟩, ha_gt⟩ := hex_m M
    obtain ⟨s, hs, hgt⟩ := exists_Ico_lpBlockTruncCLM_gt hp hη ha_gt
    exact ⟨(m, s, a), hmM, hs, haA, hgt⟩
  let M_seq : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (Classical.choose (hstep_ex prev)).2.1
  let r (j : ℕ) := (Classical.choose (hstep_ex (M_seq j))).1
  let s (j : ℕ) := (Classical.choose (hstep_ex (M_seq j))).2.1
  let a (j : ℕ) := (Classical.choose (hstep_ex (M_seq j))).2.2
  have hspec (j : ℕ) := Classical.choose_spec (hstep_ex (M_seq j))
  have hdisj := pairwise_disjoint_Ico (fun j ↦ (hspec j).2.1) (fun j ↦ (hspec (j + 1)).1)
  choose ψ hψ_le hψ_eq using fun j ↦
    exists_dual_vector'' 𝕜 (lpBlockTruncCLM 𝕜 (Finset.Ico (r j) (s j)) (T (a j)))
  let P := lpBlockContraction hp r s hdisj ψ hψ_le
  have hPT_gt (j : ℕ) : δ < ‖P (T (a j)) j‖ := by
    rw [lpBlockContraction_apply, hψ_eq j, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact (hspec j).2.2.2
  rcases eq_or_ne q ∞ with rfl | hq
  · let S : E →L[𝕜] C₀(ℕ, 𝕜) := (lpToC0CLM 𝕜 hp).comp (P.comp T)
    have hcpt := isCoarsePLimited_top_iff.1 hAq S
    have hSbdd : IsBounded (S '' A) := hcpt.isBounded.subset subset_closure
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ((isRelCompact_c0_iff hSbdd).1 hcpt) δ hδ_pos
    have hlt := hN N le_rfl
    have h0 : 0 ≤ sSup ((fun x : C₀(ℕ, 𝕜) ↦ ‖x N‖) '' (S '' A)) :=
      Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hlt
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hSbdd
    have hbdd_c : BddAbove ((fun x : C₀(ℕ, 𝕜) ↦ ‖x N‖) '' (S '' A)) := ⟨C, fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ (ZeroAtInftyContinuousMap.norm_coe_le_norm x N).trans (hC x hx)⟩
    have hle := le_csSup hbdd_c ⟨S (a N), mem_image_of_mem S (hspec N).2.2.1, rfl⟩
    have hval : ‖S (a N) N‖ = ‖P (T (a N)) N‖ := by simp [S]
    linarith [hPT_gt N]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
    let S : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) q :=
      (lp.ofLECLM 𝕜 (fun _ : ℕ ↦ 𝕜) hpq).comp (P.comp T)
    have hcpt := (isCoarsePLimited_of_ne_top hq).1 hAq S
    have hSbdd : IsBounded (S '' A) := hcpt.isBounded.subset subset_closure
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      ((isRelCompact_lp_iff hq hSbdd).1 hcpt) (δ ^ q.toReal) (by positivity)
    have hlt := hN N le_rfl
    let tailQ (x : lp (fun _ : ℕ ↦ 𝕜) q) : ℝ := ∑' n : ℕ, ‖x (n + N)‖ ^ q.toReal
    have h0 : 0 ≤ sSup (tailQ '' (S '' A)) := Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦
      heq ▸ tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    dsimp only at hlt; rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hlt
    have hle := le_csSup (bddAbove_lp_tail_image hq hSbdd N)
      ⟨S (a N), mem_image_of_mem S (hspec N).2.2.1, rfl⟩
    have hterm : ‖P (T (a N)) N‖ ^ q.toReal ≤ tailQ (S (a N)) := by
      simpa [S, tailQ] using (((lp.memℓp (S (a N))).summable hq_pos).comp_injective
        (add_left_injective N)).sum_le_tsum ({0} : Finset ℕ)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    linarith [Real.rpow_lt_rpow hδ_pos.le (hPT_gt N) hq_pos]

/-- Antitonicity of `coarsePLimitedSets 𝕜 p E` in `p ≤ q`. -/
theorem coarsePLimitedSets_antitone {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    coarsePLimitedSets 𝕜 q E ⊆ coarsePLimitedSets 𝕜 p E :=
  fun _ hA ↦ isCoarsePLimited_of_le hpq hA

/-- **Lemma 4.1(v) (genuine-carrier refutation of mutual non-inclusion)**: On the infinite-
dimensional Hilbert/Banach space `ℓ_2(ℕ, ℝ)` at `p = 1 ≠ 2 = q`, `coarsePLimitedSets ℝ 2` is
contained in `coarsePLimitedSets ℝ 1`. -/
theorem coarsePLimitedSets_lp_two_subset_one_counterexample :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧ (1 : ℝ≥0∞) ≠ 2 ∧
      coarsePLimitedSets ℝ 2 (lp (fun _ : ℕ ↦ ℝ) 2) ⊆
        coarsePLimitedSets ℝ 1 (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨⟨lp.single 2 (0 : ℕ) (1 : ℝ), 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [lp.single_apply] using congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h)⟩,
    by norm_num, coarsePLimitedSets_antitone (by norm_num : (1 : ℝ≥0∞) ≤ 2)⟩

private lemma sum_inv_two_pow_le_one (K : ℕ) :
    ∑ i ∈ Finset.range K, ((2 : ℝ) ^ (i + 1))⁻¹ ≤ 1 := by
  have heq (k : ℕ) : ∑ i ∈ Finset.range k, ((2 : ℝ) ^ (i + 1))⁻¹ = 1 - ((2 : ℝ) ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]; linarith [inv_nonneg.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K)]

private lemma isCoarsePLimited_lp_single_of_lt {𝕜 : Type*} [RCLike 𝕜] {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ r)] (hpr : p < r) (hr : r ≠ ∞) :
    IsCoarsePLimited 𝕜 p (Set.range fun n : ℕ ↦ lp.single r n (1 : 𝕜)) := by
  have hp : p ≠ ∞ := (hpr.trans_le le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hr0 : 0 < r := zero_lt_one.trans_le Fact.out
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hr
  have hr1_lt : 1 < r := (Fact.out : 1 ≤ p).trans_lt hpr
  let e (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) r := lp.single r n 1
  have he_weak (φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) r)) :
      Tendsto (fun n ↦ φ (e n)) atTop (𝓝 0) := by
    let r' := ENNReal.conjExponent r
    have hconj : r.HolderConjugate r' := ENNReal.HolderConjugate.conjExponent hr1_lt.le
    have hconj' : r'.HolderConjugate r := hconj.symm
    have hr' : r' ≠ ∞ := fun htop ↦ hr1_lt.ne' <| ENNReal.inv_eq_one.1 <| by
      simpa [htop] using hconj.inv_add_inv_eq_one
    exact lp.isSeqInLpOrC0_top_iff.1
      ((lp.IsSeqInLpOrC0.of_ne_top hr'
        (memℓp_gen' (ContinuousLinearMap.sum_norm_lp_single_rpow_le hr' φ))).mono
        le_top)
  refine (isCoarsePLimited_of_ne_top hp).2 fun T ↦ ?_
  have hbdd : IsBounded (T '' Set.range e) := isBounded_iff_forall_norm_le.2 ⟨‖T‖, by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact (T.le_opNorm (e n)).trans
      (mul_le_of_le_one_right (norm_nonneg T) (by simp [e, lp.norm_single hr0]))⟩
  by_contra hnot_cpt
  obtain ⟨η, hη, hex_m⟩ := exists_tail_gt_of_not_isCompact_lp hp hbdd hnot_cpt
  set δ : ℝ := (η / 2) ^ p.toReal⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hex_block (N R : ℕ) : ∃ ns : ℕ × ℕ,
      N ≤ ns.1 ∧ R < ns.2 ∧ δ < ‖lpBlockTruncCLM 𝕜 (Finset.Ico R ns.2) (T (e ns.1))‖ := by
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 ((Finset.range N).eventually_all.2 fun k _ ↦
      (tendsto_order.1 (lp_tail_tendsto_zero hp (T (e k)))).2 η hη)
    obtain ⟨m, hm, _, ⟨_, ⟨n, rfl⟩, rfl⟩, hn_gt⟩ := hex_m (max R R₁)
    have hn_ge : N ≤ n := by_contra fun hlt ↦ lt_irrefl η
      (hn_gt.trans_le ((lp_tail_anti hp hm (T (e n))).trans
        (hR₁ (max R R₁) (le_max_right R R₁) n (Finset.mem_range.2 (not_le.1 hlt))).le))
    obtain ⟨s, hs, hgt⟩ := exists_Ico_lpBlockTruncCLM_gt hp hη
      (hn_gt.trans_le (lp_tail_anti hp (le_of_max_le_left hm) (T (e n))))
    exact ⟨(n, s), hn_ge, hs, hgt⟩
  let Tuple := ℕ × ℕ × ℕ × StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)
  have hstep_ex (j : ℕ) (prev : Fin j → Tuple) :
      ∃ t : Tuple,
        (∀ m : Fin j, (prev m).2.2.1 < t.2.1 ∧ (∑' k : ℕ, ‖T (e (prev m).1) (k + t.2.1)‖ ^
          p.toReal) < ((δ / 2) * ((2 : ℝ) ^ ((m : ℕ) + 1))⁻¹) ^ p.toReal) ∧
        (∀ m : Fin j, (prev m).1 < t.1 ∧ ‖(prev m).2.2.2
          (lpBlockTruncCLM 𝕜 (Finset.Ico (prev m).2.1 (prev m).2.2.1) (T (e t.1)))‖ <
            (δ / 2) * ((2 : ℝ) ^ (j + 1))⁻¹) ∧
        t.2.1 < t.2.2.1 ∧ ‖t.2.2.2‖ ≤ 1 ∧
        δ < ‖t.2.2.2 (lpBlockTruncCLM 𝕜 (Finset.Ico t.2.1 t.2.2.1) (T (e t.1)))‖ := by
    have hw_pos (k : ℕ) : 0 < (δ / 2) * ((2 : ℝ) ^ (k + 1))⁻¹ :=
      mul_pos (half_pos hδ_pos) (inv_pos.2 (pow_pos (by norm_num) _))
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 ((Finset.univ : Finset (Fin j)).eventually_all.2
      fun m _ ↦ (tendsto_order.1 (lp_tail_tendsto_zero hp (T (e (prev m).1)))).2 _
        (Real.rpow_pos_of_pos (hw_pos m) _))
    let R_j := max R₀ (∑ m : Fin j, ((prev m).2.2.1 + 1))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((Finset.univ : Finset (Fin j)).eventually_all.2
      fun m _ ↦ (tendsto_order.1 (tendsto_zero_iff_norm_tendsto_zero.1 (he_weak
        (((prev m).2.2.2.comp (lpBlockTruncCLM 𝕜 (Finset.Ico (prev m).2.1 (prev m).2.2.1))).comp
          T)))).2 _ (hw_pos j))
    let N_j := max N₀ (∑ m : Fin j, ((prev m).1 + 1))
    obtain ⟨⟨n_j, s_j⟩, hn_ge, hs_gt, hnorm_gt⟩ := hex_block N_j R_j
    obtain ⟨ψ_j, hψ_le, hψ_eq⟩ :=
      exists_dual_vector'' 𝕜 (lpBlockTruncCLM 𝕜 (Finset.Ico R_j s_j) (T (e n_j)))
    refine ⟨(n_j, R_j, s_j, ψ_j), fun m ↦ ⟨?_, hR₀ R_j (le_max_left _ _) m (Finset.mem_univ m)⟩,
      fun m ↦ ⟨?_, hN₀ n_j ((le_max_left _ _).trans hn_ge) m (Finset.mem_univ m)⟩, hs_gt, hψ_le, ?_⟩
    · dsimp only; exact Nat.lt_of_succ_le ((Finset.single_le_sum
        (f := fun m : Fin j ↦ (prev m).2.2.1 + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ m)).trans (le_max_right _ _))
    · dsimp only; exact Nat.lt_of_succ_le (((Finset.single_le_sum
        (f := fun m : Fin j ↦ (prev m).1 + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ m)).trans (le_max_right _ _)).trans hn_ge)
    · dsimp only; rw [hψ_eq, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]; exact hnorm_gt
  let seq := natFinRec fun j prev ↦ Classical.choose (hstep_ex j prev)
  have hseq (j : ℕ) := natFinRec_eq (fun j prev ↦ Classical.choose (hstep_ex j prev)) j ▸
    Classical.choose_spec (hstep_ex j fun i : Fin j ↦ seq i.1)
  let nSeq (j : ℕ) := (seq j).1; let rSeq (j : ℕ) := (seq j).2.1
  let sSeq (j : ℕ) := (seq j).2.2.1; let ψSeq (j : ℕ) := (seq j).2.2.2
  have hn_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦
    ((hseq (j + 1)).2.1 ⟨j, Nat.lt_succ_self j⟩).1
  have hdisj := pairwise_disjoint_Ico (fun j ↦ (hseq j).2.2.1)
    (fun j ↦ ((hseq (j + 1)).1 ⟨j, Nat.lt_succ_self j⟩).1.le)
  let P := lpBlockContraction hp rSeq sSeq hdisj ψSeq (fun j ↦ (hseq j).2.2.2.1)
  have hnorm_PT (K : ℕ) (hK : 1 ≤ K) :
      (δ / 2) * (K : ℝ) ^ p.toReal⁻¹ ≤ ‖T‖ * (K : ℝ) ^ r.toReal⁻¹ := by
    let xK : lp (fun _ : ℕ ↦ 𝕜) r := ∑ i ∈ Finset.range K, e (nSeq i)
    have hcoord (j : ℕ) (hj : j ∈ Finset.range K) : δ / 2 ≤ ‖P (T xK) j‖ := by
      let f_j : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
        (ψSeq j).comp (lpBlockTruncCLM 𝕜 (Finset.Ico (rSeq j) (sSeq j)))
      have hexp : P (T xK) j = f_j (T (e (nSeq j))) +
          ∑ i ∈ (Finset.range K).erase j, f_j (T (e (nSeq i))) := by
        change f_j (T xK) = _; rw [map_sum, map_sum, ← Finset.add_sum_erase _ _ hj]
      have hterm (i : ℕ) (hi : i ∈ (Finset.range K).erase j) :
          ‖f_j (T (e (nSeq i)))‖ ≤ (δ / 2) * ((2 : ℝ) ^ (i + 1))⁻¹ := by
        have hw0 : 0 ≤ (δ / 2) * ((2 : ℝ) ^ (i + 1))⁻¹ :=
          mul_nonneg (half_pos hδ_pos).le (inv_nonneg.2 (pow_nonneg (by norm_num) _))
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hij | hji
        · have h1 : ‖f_j (T (e (nSeq i)))‖ ≤
              ‖lpBlockTruncCLM 𝕜 (Finset.Ico (rSeq j) (sSeq j)) (T (e (nSeq i)))‖ :=
            ((ψSeq j).le_opNorm _).trans
              ((mul_le_mul_of_nonneg_right (hseq j).2.2.2.1 (norm_nonneg _)).trans_eq (one_mul _))
          refine h1.trans ((Real.rpow_le_rpow_iff (norm_nonneg _) hw0 hp_pos).1 ?_)
          rw [norm_lpBlockTruncCLM_rpow hp, Finset.sum_Ico_eq_sum_range]
          have hcomp := (((lp.memℓp (T (e (nSeq i)))).summable hp_pos).comp_injective
            (add_left_injective (rSeq j))).sum_le_tsum (Finset.range (sSeq j - rSeq j))
            fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
          exact ((by simpa only [Function.comp_def, add_comm (rSeq j)] using hcomp :
            ∑ k ∈ Finset.range (sSeq j - rSeq j), ‖T (e (nSeq i)) (rSeq j + k)‖ ^ p.toReal ≤
              ∑' k : ℕ, ‖T (e (nSeq i)) (k + rSeq j)‖ ^ p.toReal)).trans ((hseq j).1 ⟨i, hij⟩).2.le
        · exact ((hseq i).2.1 ⟨j, hji⟩).2.le
      have hoff : ‖∑ i ∈ (Finset.range K).erase j, f_j (T (e (nSeq i)))‖ ≤ δ / 2 :=
        (((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) fun i _ _ ↦
            mul_nonneg (half_pos hδ_pos).le (inv_nonneg.2 (pow_nonneg (by norm_num) _)))).trans
          (by rw [← Finset.mul_sum]
              exact mul_le_of_le_one_right (half_pos hδ_pos).le (sum_inv_two_pow_le_one K))
      have htri := norm_sub_norm_le (f_j (T (e (nSeq j))))
        (-∑ i ∈ (Finset.range K).erase j, f_j (T (e (nSeq i))))
      rw [sub_neg_eq_add, norm_neg, ← hexp] at htri
      have hdiag : δ < ‖f_j (T (e (nSeq j)))‖ := (hseq j).2.2.2.2; linarith [hdiag]
    have hxK_le : ‖xK‖ ≤ (K : ℝ) ^ r.toReal⁻¹ := by
      have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hr_pos).1 ?_
      rw [← Real.rpow_mul hKpos.le, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one,
        lp.norm_rpow_eq_tsum hr_pos, tsum_eq_sum (s := (Finset.range K).image nSeq)]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ hn_mono.injective h]
        have ht (i : ℕ) (hi : i ∈ Finset.range K) : ‖xK (nSeq i)‖ ^ r.toReal = 1 := by
          rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i (fun k _ hki ↦ by
            simp [e, lp.single_apply, Pi.single_eq_of_ne (hn_mono.injective.ne hki.symm)])
            (fun h ↦ absurd hi h)]; simp [e, lp.single_apply]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · intro m hm
        have hz : xK m = 0 := by
          rw [lp.coeFn_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hmk : m ≠ nSeq k := fun h ↦ hm (h ▸ Finset.mem_image_of_mem nSeq hk)
            simp [e, lp.single_apply, Pi.single_eq_of_ne hmk]
        rw [hz, norm_zero, Real.zero_rpow hr_pos.ne']
    have hrpow : ((δ / 2) * (K : ℝ) ^ p.toReal⁻¹) ^ p.toReal ≤ ‖P (T xK)‖ ^ p.toReal := by
      have hlhs : ((δ / 2) * (K : ℝ) ^ p.toReal⁻¹) ^ p.toReal =
          ∑ _ ∈ Finset.range K, (δ / 2) ^ p.toReal := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.mul_rpow (by positivity)
          (by positivity), ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne',
          Real.rpow_one, mul_comm]
      rw [hlhs]; exact (Finset.sum_le_sum fun j hj ↦
        Real.rpow_le_rpow (by positivity) (hcoord j hj) hp_pos.le).trans
        (((lp.hasSum_norm hp_pos (P (T xK))).summable.sum_le_tsum _ fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _).trans_eq (lp.hasSum_norm hp_pos (P (T xK))).tsum_eq)
    exact ((Real.rpow_le_rpow_iff (by positivity) (norm_nonneg _) hp_pos).1 hrpow).trans <|
      (P.le_opNorm (T xK)).trans <| ((mul_le_mul_of_nonneg_right
        (norm_lpBlockContraction_le hp rSeq sSeq hdisj ψSeq _) (norm_nonneg _)).trans_eq
        (one_mul _)).trans <| (T.le_opNorm xK).trans <|
        mul_le_mul_of_nonneg_left hxK_le (norm_nonneg T)
  have hθ_lt : r.toReal⁻¹ < p.toReal⁻¹ :=
    inv_strictAnti₀ hp_pos ((ENNReal.toReal_lt_toReal hp hr).2 hpr)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (sub_pos.2 hθ_lt)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop ((‖T‖ + 1) / (δ / 2)))
  let K := max K₀ 1
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hgt := hK₀ K (le_max_left K₀ 1)
  dsimp only [Function.comp_def] at hgt
  rw [div_lt_iff₀ (half_pos hδ_pos), mul_comm] at hgt
  have hle_div : (δ / 2) * (K : ℝ) ^ (p.toReal⁻¹ - r.toReal⁻¹) ≤ ‖T‖ := by
    rw [Real.rpow_sub hKpos, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hKpos _)]
    exact hnorm_PT K (le_max_right K₀ 1)
  linarith

/-- **Lemma 4.1(v) (sharp one-way non-inclusion on Banach spaces)**: For any `1 ≤ p < q ≤ ∞`, there
exists a Banach space `X` over `𝕜` (`ℓ_r(ℕ, 𝕜)` for `r = min q (p + 1)`) and a bounded subset
`B ⊆ X` that is coarse `p`-limited in `X` yet not coarse `q`-limited in `X`. -/
theorem exists_banach_isCoarsePLimited_not_isCoarsePLimited_of_lt.{u} {𝕜 : Type u} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (B : Set X), IsBounded B ∧ IsCoarsePLimited 𝕜 p B ∧ ¬ IsCoarsePLimited 𝕜 q B := by
  have hp : p ≠ ∞ := (hpq.trans_le le_top).ne
  let r : ℝ≥0∞ := min q (p + 1)
  have hpr : p < r := lt_min hpq (ENNReal.lt_add_right hp one_ne_zero)
  have hr1 : 1 < r := (Fact.out : 1 ≤ p).trans_lt hpr
  have : Fact (1 ≤ r) := ⟨hr1.le⟩
  have hr : r ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hp, ENNReal.one_ne_top⟩) (min_le_right q (p + 1))
  exact ⟨lp (fun _ : ℕ ↦ 𝕜) r, inferInstance, inferInstance, inferInstance,
    Set.range fun n : ℕ ↦ lp.single r n 1,
    isBounded_iff_forall_norm_le.2
      ⟨1, by rintro _ ⟨n, rfl⟩; simp [lp.norm_single (zero_lt_one.trans hr1)]⟩,
    isCoarsePLimited_lp_single_of_lt hpr hr, fun hBq ↦
      not_isCoarsePLimited_range_single_lp hr (isCoarsePLimited_of_le (min_le_left _ _) hBq)⟩

/-- Canonical `𝕜`-linear isomorphism identifying the continuous dual of `WeakSpace 𝕜 E` with
`StrongDual 𝕜 E` (witnessing that `E` and `WeakSpace 𝕜 E` form the same dual pair `(E, E')`). -/
noncomputable def weakSpaceStrongDualEquiv (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : StrongDual 𝕜 (WeakSpace 𝕜 E) ≃ₗ[𝕜] StrongDual 𝕜 E where
  toFun φ := φ.comp (toWeakSpaceCLM 𝕜 E)
  invFun ψ := { toLinearMap := ψ.toLinearMap.comp (toWeakSpace 𝕜 E).symm.toLinearMap
                cont := WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip ψ }
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp] theorem weakSpaceStrongDualEquiv_apply {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (φ : StrongDual 𝕜 (WeakSpace 𝕜 E)) (x : E) :
    weakSpaceStrongDualEquiv 𝕜 E φ x = φ (toWeakSpace 𝕜 E x) := by rfl

private lemma isCompact_closure_of_isBounded_finiteDimensional_range {𝕜 W Y : Type*} [RCLike 𝕜]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {B : Set W} (hBbdd : IsVonNBounded 𝕜 B) (T : W →L[𝕜] Y)
    [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] : IsCompact (closure (T '' B)) := by
  let V : Submodule 𝕜 Y := LinearMap.range T.toLinearMap
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.1 ((NormedSpace.isVonNBounded_iff 𝕜).1 (hBbdd.image T))
  have hScpt : IsCompact ((Subtype.val : V → Y) '' closure (Subtype.val ⁻¹' (T '' B))) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_iff_forall_norm_le.2 ⟨C, fun v hv ↦ hC v.1 hv⟩).closure).image
      continuous_subtype_val
  exact hScpt.of_isClosed_subset isClosed_closure <| closure_minimal
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨T w, ⟨w, rfl⟩⟩, subset_closure (mem_image_of_mem T hw), rfl⟩)
    hScpt.isClosed

/-- Every von Neumann bounded subset `A ⊆ E` becomes coarse `p`-limited in `WeakSpace 𝕜 E`. -/
theorem isCoarsePLimited_toWeakSpace_of_isVonNBounded {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set E}
    (hA : IsVonNBounded 𝕜 A) : IsCoarsePLimited 𝕜 p (toWeakSpace 𝕜 E '' A) := by
  have hW : IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' A) := hA.image (toWeakSpaceCLM 𝕜 E)
  rcases eq_or_ne p ∞ with rfl | hp
  · refine isCoarsePLimited_top_iff.2 fun T ↦ ?_
    have := T.finiteDimensional_range_of_weakSpace
    exact isCompact_closure_of_isBounded_finiteDimensional_range hW T
  · refine (isCoarsePLimited_of_ne_top hp).2 fun T ↦ ?_
    have := T.finiteDimensional_range_of_weakSpace
    exact isCompact_closure_of_isBounded_finiteDimensional_range hW T

/-- **Lemma 4.1(vi)**: Coarse `p`-limitedness is not a property of the dual pair `(E, E')`: for
every `1 ≤ p ≤ ∞`, there exists a Banach space `X` over `𝕜` (`ℓ_p(ℕ, 𝕜)` for `p < ∞`, `C₀(ℕ, 𝕜)`
for `p = ∞`) whose closed unit ball is not coarse `p`-limited in `X`, yet becomes coarse
`p`-limited in `WeakSpace 𝕜 X`. -/
theorem exists_weakSpace_isCoarsePLimited_not_isCoarsePLimited.{u} {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X),
      Nonempty (StrongDual 𝕜 (WeakSpace 𝕜 X) ≃ₗ[𝕜] StrongDual 𝕜 X) ∧
        ¬ IsCoarsePLimited 𝕜 p (Metric.closedBall (0 : X) 1) ∧
        IsCoarsePLimited 𝕜 p (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine ⟨C₀(ℕ, 𝕜), inferInstance, inferInstance, inferInstance,
      ⟨weakSpaceStrongDualEquiv 𝕜 C₀(ℕ, 𝕜)⟩, fun hc ↦ not_isCoarsePLimited_range_c0Single
        (hc.subset ?_),
      isCoarsePLimited_toWeakSpace_of_isVonNBounded (NormedSpace.isVonNBounded_closedBall 𝕜 _ 1)⟩
    rintro _ ⟨n, rfl⟩; simp [norm_c0Single]
  · have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
    refine ⟨lp (fun _ : ℕ ↦ 𝕜) p, inferInstance, inferInstance, inferInstance,
      ⟨weakSpaceStrongDualEquiv 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)⟩,
      fun hc ↦ not_isCoarsePLimited_range_single_lp hp (hc.subset ?_),
      isCoarsePLimited_toWeakSpace_of_isVonNBounded (NormedSpace.isVonNBounded_closedBall 𝕜 _ 1)⟩
    rintro _ ⟨n, rfl⟩; simp [lp.norm_single hp0]

end ExponentAndDualPair
end Lemma41

/-! ### 2. `(p, p)`-`(V*)` and `p`-Limited Sets vs. Coarse `p`-Limited Sets (Proposition 4.2) -/

section Proposition42

private lemma isCompact_closure_c0_of_seqAdjoint {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {A : Set E} (T : E →L[𝕜] C₀(ℕ, 𝕜))
    (hfin : ∀ n, dualSupENorm A (seqAdjointC0 T n) ≠ ⊤)
    (hseq : lp.IsSeqInLpOrC0 ∞ (fun n ↦ dualSupNorm A (seqAdjointC0 T n))) :
    IsCompact (closure (T '' A)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  obtain ⟨C, hC⟩ := hseq.bddAbove
  have hbdd : IsBounded (T '' A) := isBounded_iff_forall_norm_le.2 ⟨max C 0, by
    rintro _ ⟨x, hx, rfl⟩
    refine (ZeroAtInftyContinuousMap.norm_le (le_max_right C 0)).2 fun n ↦ ?_
    have hle : ‖T x n‖ ≤ dualSupNorm A (seqAdjointC0 T n) := by
      simpa using norm_apply_le_dualSupNorm (hfin n) hx
    exact hle.trans ((le_abs_self _).trans ((hC ⟨n, rfl⟩).trans (le_max_left C 0)))⟩
  refine (isRelCompact_c0_iff hbdd).2 ((lp.isSeqInLpOrC0_top_iff.1 hseq).congr fun n ↦ ?_)
  rw [dualSupNorm_eq_sSup_of_nonempty hAne (hfin n)]; congr 1; ext r; simp

private lemma isCompact_closure_lp_of_seqAdjoint {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {A : Set E}
    (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) (hfin : ∀ n, dualSupENorm A (seqAdjointLp T n) ≠ ⊤)
    (hseq : lp.IsSeqInLpOrC0 p (fun n ↦ dualSupNorm A (seqAdjointLp T n))) :
    IsCompact (closure (T '' A)) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let d (n : ℕ) : ℝ := dualSupNorm A (seqAdjointLp T n)
  have hd_sum : Summable (fun n : ℕ ↦ d n ^ p.toReal) := by
    simpa [d, abs_of_nonneg (dualSupNorm_nonneg A _)] using
      ((lp.isSeqInLpOrC0_of_ne_top hp).1 hseq).summable hp_pos
  have hpt (x : E) (hx : x ∈ A) (n : ℕ) : ‖T x n‖ ^ p.toReal ≤ d n ^ p.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (by simpa using norm_apply_le_dualSupNorm (hfin n) hx)
      hp_pos.le
  have hbdd : IsBounded (T '' A) := isBounded_iff_forall_norm_le.2
    ⟨(∑' n : ℕ, d n ^ p.toReal) ^ p.toReal⁻¹, by
      rintro _ ⟨x, hx, rfl⟩
      have htsum_nn : 0 ≤ ∑' n : ℕ, d n ^ p.toReal :=
        tsum_nonneg fun _ ↦ Real.rpow_nonneg (dualSupNorm_nonneg A _) _
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).1 ?_
      rw [← Real.rpow_mul htsum_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
        lp.norm_rpow_eq_tsum hp_pos]
      exact (lp.memℓp (T x)).summable hp_pos |>.tsum_le_tsum (hpt x hx) hd_sum⟩
  refine (isRelCompact_lp_iff hp hbdd).2 <| squeeze_zero
    (fun m ↦ Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦
      heq ▸ tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun m ↦ csSup_le ((hAne.image T).image _) <| by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (((lp.memℓp (T x)).summable hp_pos).comp_injective (add_left_injective m)).tsum_le_tsum
        (fun n ↦ hpt x hx (n + m)) (hd_sum.comp_injective (add_left_injective m))) ?_
  have heq (m : ℕ) : (∑' n : ℕ, d (n + m) ^ p.toReal) =
      (∑' n : ℕ, d n ^ p.toReal) - ∑ i ∈ Finset.range m, d i ^ p.toReal := by
    linarith [hd_sum.sum_add_tsum_nat_add m]
  simpa [heq, sub_self] using
    (tendsto_const_nhds (x := ∑' n : ℕ, d n ^ p.toReal)).sub hd_sum.hasSum.tendsto_sum_nat

/-- **Proposition 4.2(i) (`p < ∞`)**: If `seqAdjointLp T` is weakly `p`-summable in `StrongDual 𝕜 E`
for every `T : E →L[𝕜] ℓ_p(ℕ, 𝕜)`, then every `(p, p)`-`(V*)` subset of `E` is coarse
`p`-limited. -/
theorem IsPQVStarSet.isCoarsePLimited_of_ne_top {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hS : ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, WeakSpace.IsWeaklyPSummable 𝕜 p (seqAdjointLp T))
    {A : Set E} (hA : IsPQVStarSet 𝕜 p p A) : IsCoarsePLimited 𝕜 p A :=
  (Papers.arxiv_2403_02016.isCoarsePLimited_of_ne_top hp).2 fun T ↦
    let ⟨hfin, hseq⟩ := isPQVStarSet_iff.1 hA (seqAdjointLp T) (hS T)
    isCompact_closure_lp_of_seqAdjoint hp T hfin hseq

/-- **Proposition 4.2(i) (`p = ∞`)**: If `seqAdjointC0 T` is weakly null in `StrongDual 𝕜 E` for
every `T : E →L[𝕜] C₀(ℕ, 𝕜)`, then every `∞`-`(V*)` subset of `E` is coarse `∞`-limited. -/
theorem IsPVStarSet.isCoarsePLimited_top {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E]
    (hS : ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), WeakSpace.IsWeaklyPSummable 𝕜 ∞ (seqAdjointC0 T)) {A : Set E}
    (hA : IsPVStarSet 𝕜 ∞ A) : IsCoarsePLimited 𝕜 ∞ A :=
  isCoarsePLimited_top_iff.2 fun T ↦
    let ⟨hfin, hseq⟩ := isPQVStarSet_iff.1 (isPVStarSet_iff.1 hA) (seqAdjointC0 T) (hS T)
    isCompact_closure_c0_of_seqAdjoint T hfin hseq

/-- **Proposition 4.2(i) (unified `1 ≤ p ≤ ∞`)**: Under `S_p(L(E, ℓ_p)) ⊆ ℓ_p^w(E'_β)` (or
`S_∞(L(E, c₀)) ⊆ c₀^w(E'_β)` at `p = ∞`), every `(p, p)`-`(V*)` subset of `E` is coarse
`p`-limited. -/
theorem IsPQVStarSet.isCoarsePLimited {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hS : if p = ∞ then ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), WeakSpace.IsWeaklyPSummable 𝕜 ∞ (seqAdjointC0 T)
      else ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, WeakSpace.IsWeaklyPSummable 𝕜 p (seqAdjointLp T))
    {A : Set E} (hA : IsPQVStarSet 𝕜 p p A) : IsCoarsePLimited 𝕜 p A := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [↓reduceIte] at hS; exact IsPVStarSet.isCoarsePLimited_top hS (isPVStarSet_iff.2 hA)
  · simp only [hp, ↓reduceIte] at hS; exact hA.isCoarsePLimited_of_ne_top hp hS

/-- For `1 < p < ∞`, the sequence adjoint `seqAdjointLp T` of every `T : E →L[𝕜] ℓ_p(ℕ, 𝕜)` is
weakly `p`-summable in `StrongDual 𝕜 E` (`S_p(L(E, ℓ_p)) ⊆ ℓ_p^w(E'_β)`). -/
theorem isWeaklyPSummable_seqAdjointLp_of_one_lt {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) : WeakSpace.IsWeaklyPSummable 𝕜 p (seqAdjointLp T) := by
  let q := ENNReal.conjExponent p
  have hconj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1.le
  have hconj' : q.HolderConjugate p := hconj.symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let e := lp.dualEquiv 𝕜 ℕ q p hp
  have he_single (n : ℕ) : e (lp.single q n 1) = lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n := by
    ext x; rw [lp.dualEquiv_apply hp, lp.evalCLM_apply, tsum_eq_single n
      (fun m hmn ↦ by simp [lp.single_apply, Pi.single_eq_of_ne hmn])]; simp [lp.single_apply]
  intro Ψ
  let ψ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) q) :=
    (Ψ.comp (T.precomp 𝕜)).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun : (fun n : ℕ ↦ Ψ (seqAdjointLp T n)) = fun n ↦ ψ (lp.single q n 1) := funext fun n ↦ by
    change Ψ (seqAdjointLp T n) = Ψ ((T.precomp 𝕜) (e (lp.single q n 1)))
    rw [he_single, seqAdjointLp_def, ContinuousLinearMap.precomp_apply]
  rw [hfun]
  exact lp.IsSeqInLpOrC0.of_ne_top hp
    (memℓp_gen' (ContinuousLinearMap.sum_norm_lp_single_rpow_le hp ψ))

/-- **Proposition 4.2(ii)**: For `1 < p < ∞`, every `(p, p)`-`(V*)` subset `A ⊆ E` is coarse
`p`-limited. -/
theorem IsPQVStarSet.isCoarsePLimited_of_one_lt {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    {A : Set E} (hA : IsPQVStarSet 𝕜 p p A) : IsCoarsePLimited 𝕜 p A :=
  hA.isCoarsePLimited_of_ne_top hp (isWeaklyPSummable_seqAdjointLp_of_one_lt hp1 hp)

/-- **Proposition 4.2(iii)**: If `Set.range seqAdjointC0` coincides with the weakly null sequences
`c₀^w(E'_β)` in `StrongDual 𝕜 E`, then `A ⊆ E` is an `∞`-`(V*)` set iff it is coarse
`∞`-limited. -/
theorem isPVStarSet_top_iff_isCoarsePLimited {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E]
    (hsurj : Set.range (seqAdjointC0 (𝕜 := 𝕜) (E := E)) =
      {χ : ℕ → StrongDual 𝕜 E | WeakSpace.IsWeaklyPSummable 𝕜 ∞ χ})
    (A : Set E) : IsPVStarSet 𝕜 ∞ A ↔ IsCoarsePLimited 𝕜 ∞ A := by
  refine ⟨IsPVStarSet.isCoarsePLimited_top fun T ↦ by
      change seqAdjointC0 T ∈ {χ | WeakSpace.IsWeaklyPSummable 𝕜 ∞ χ}; rw [← hsurj]; exact ⟨T, rfl⟩,
    fun hA ↦ isPVStarSet_iff.2 (isPQVStarSet_iff.2 fun χ hχ ↦ ?_)⟩
  have hmem : χ ∈ Set.range (seqAdjointC0 (𝕜 := 𝕜) (E := E)) := by rw [hsurj]; exact hχ
  obtain ⟨T, rfl⟩ := hmem
  have hcpt := isCoarsePLimited_top_iff.1 hA T
  have hbdd : IsBounded (T '' A) := hcpt.isBounded.subset subset_closure
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
  have hfin (n : ℕ) : dualSupENorm A (seqAdjointC0 T n) ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ENNReal.ofReal (max C 0)) ENNReal.ofReal_lt_top.ne
      (dualSupENorm_le_iff.2 fun x hx ↦ by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, seqAdjointC0_apply]
        exact ENNReal.ofReal_le_ofReal ((ZeroAtInftyContinuousMap.norm_coe_le_norm (T x) n).trans
          ((hC (T x) (mem_image_of_mem T hx)).trans (le_max_left C 0))))
  refine ⟨hfin, lp.IsSeqInLpOrC0.of_top ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · refine ((isRelCompact_c0_iff hbdd).1 hcpt).congr fun n ↦ ?_
    rw [dualSupNorm_eq_sSup_of_nonempty hAne (hfin n)]; congr 1; ext r; simp

/-- **Proposition 4.2(iv)**: Every `p`-limited subset `A ⊆ E` (`1 ≤ p ≤ ∞`) is coarse
`p`-limited. -/
theorem IsPLimited.isCoarsePLimited {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set E} (hA : IsPLimited 𝕜 p A) :
    IsCoarsePLimited 𝕜 p A := by
  have hA' := isPQLimited_iff.1 (isPLimited_iff.1 hA)
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦
      let ⟨hfin, hseq⟩ := hA' (seqAdjointC0 T) (isWeakStarPSummable_seqAdjointC0 T)
      isCompact_closure_c0_of_seqAdjoint T hfin hseq
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦
      let ⟨hfin, hseq⟩ := hA' (seqAdjointLp T) (isWeakStarPSummable_seqAdjointLp hp T)
      isCompact_closure_lp_of_seqAdjoint hp T hfin hseq

/-- Every finite subset of `E` is `p`-limited (hence coarse `p`-limited). -/
theorem isPLimited_of_finite {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : ℝ≥0∞} {A : Set E} (hA : A.Finite) : IsPLimited 𝕜 p A := by
  classical
  rw [← hA.coe_toFinset]
  induction hA.toFinset using Finset.induction with
  | empty => simpa using isPLimited_iff.2 isPQLimited_empty
  | insert x s _ ih =>
    rw [Finset.coe_insert]; refine isPLimited_iff.2 (isPQLimited_iff.2 fun χ hχ ↦ ?_)
    obtain ⟨hfin_s, hseq_s⟩ := isPQLimited_iff.1 (isPLimited_iff.1 ih) χ hχ
    have hfin (n : ℕ) : dualSupENorm (insert x (↑s : Set E)) (χ n) ≠ ⊤ := by
      rw [← singleton_union, dualSupENorm_union, dualSupENorm_singleton]
      exact (sup_lt_iff.2 ⟨ENNReal.coe_lt_top, (hfin_s n).lt_top⟩).ne
    refine ⟨hfin, ((lp.isSeqInLpOrC0_norm_iff.2 (hχ x)).add hseq_s).norm_le fun n ↦ ?_⟩
    have hnn : 0 ≤ ‖χ n x‖ + dualSupNorm (↑s : Set E) (χ n) :=
      add_nonneg (norm_nonneg _) (dualSupNorm_nonneg _ _)
    rw [Real.norm_of_nonneg (dualSupNorm_nonneg _ _), Pi.add_apply, Real.norm_of_nonneg hnn]
    refine (dualSupNorm_le_iff (hfin n) hnn).2 ?_; rintro y (rfl | hy)
    · exact le_add_of_nonneg_right (dualSupNorm_nonneg _ (χ n))
    · exact (norm_apply_le_dualSupNorm (hfin_s n) hy).trans (le_add_of_nonneg_left (norm_nonneg _))

end Proposition42

/-! ### 3. Products and Locally Convex Direct Sums (Proposition 4.3) -/

section Proposition43

private lemma isCompact_finset_sum {ι Y : Type*} [NormedAddCommGroup Y] (S : Finset ι)
    (B : ι → Set Y) (hB : ∀ i ∈ S, IsCompact (B i)) : IsCompact (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hB i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))

private lemma sum_mem_finset_sum {ι Y : Type*} [AddCommMonoid Y] (S : Finset ι) (B : ι → Set Y)
    {v : ι → Y} (hv : ∀ i ∈ S, v i ∈ B i) : (∑ i ∈ S, v i) ∈ ∑ i ∈ S, B i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_mem_add (hv i (Finset.mem_insert_self i S))
      (ih fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))

private lemma isCompact_closure_of_eq_finset_sum {ι 𝕜 F : Type*} {E : ι → Type*} [RCLike 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [∀ i, AddCommGroup (E i)]
    [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {K : Set F} (g : ∀ i, E i →L[𝕜] F) (π : ∀ i, F → E i) (T : F →L[𝕜] Y)
    (S : Finset ι) (hdecomp : ∀ x ∈ K, T x = ∑ i ∈ S, T (g i (π i x)))
    (hcpt : ∀ i ∈ S, IsCompact (closure ((T.comp (g i)) '' (π i '' K)))) :
    IsCompact (closure (T '' K)) := by
  let B (i : ι) : Set Y := closure ((T.comp (g i)) '' (π i '' K))
  have hMcpt : IsCompact (∑ i ∈ S, B i) := isCompact_finset_sum S B hcpt
  refine hMcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hMcpt.isClosed)
  rintro _ ⟨x, hx, rfl⟩; rw [hdecomp x hx]
  exact sum_mem_finset_sum S B fun i _ ↦
    subset_closure (mem_image_of_mem (T.comp (g i)) (mem_image_of_mem (π i) hx))

private noncomputable def piSingleCLM {ι 𝕜 : Type*} {E : ι → Type*} [DecidableEq ι] [Semiring 𝕜]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)] (i : ι) :
    E i →L[𝕜] Π j, E j where
  toLinearMap := LinearMap.single 𝕜 E i
  cont := continuous_pi fun j ↦ by
    by_cases hij : j = i
    · subst hij
      have hid : (fun v : E j ↦ Pi.single j v j) = id := funext fun v ↦ Pi.single_eq_same j v
      change Continuous fun v : E j ↦ Pi.single j v j; rw [hid]; exact continuous_id
    · have h0 : (fun v : E i ↦ Pi.single i v j) = fun _ ↦ 0 :=
        funext fun v ↦ Pi.single_eq_of_ne hij v
      change Continuous fun v : E i ↦ Pi.single i v j; rw [h0]; exact continuous_const

private lemma piSingleCLM_apply {ι 𝕜 : Type*} {E : ι → Type*} [DecidableEq ι] [Semiring 𝕜]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    (i : ι) (v : E i) (j : ι) : piSingleCLM (𝕜 := 𝕜) i v j = Pi.single i v j := rfl

private lemma isCompact_closure_pi_of_coord {ι 𝕜 : Type*} {E : ι → Type*} [DecidableEq ι]
    [RCLike 𝕜] [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {K : Set (Π i, E i)}
    (T : (Π i, E i) →L[𝕜] Y)
    (hc : ∀ i, IsCompact (closure ((T.comp (piSingleCLM (𝕜 := 𝕜) i)) '' (Function.eval i '' K)))) :
    IsCompact (closure (T '' K)) := by
  obtain ⟨S, hS⟩ := Pi.exists_finset_ker_of_clm_normed T
  refine isCompact_closure_of_eq_finset_sum (fun i ↦ piSingleCLM (𝕜 := 𝕜) (E := E) i)
    (fun i x ↦ x i) T S (fun x _ ↦ ?_) fun i _ ↦ hc i
  have hker : T (x - ∑ i ∈ S, piSingleCLM (𝕜 := 𝕜) i (x i)) = 0 := hS _ fun j hj ↦ by
    rw [Pi.sub_apply, Finset.sum_apply]; simp_rw [piSingleCLM_apply]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ Pi.single_eq_of_ne hij.symm _)
      (fun h ↦ absurd hj h), Pi.single_eq_same, sub_self]
  rw [map_sub, map_sum, sub_eq_zero] at hker; exact hker

/-- **Proposition 4.3(i)**: A subset `K` of a topological product `Π i : ι, E i` is coarse
`p`-limited if and only if all of its coordinate projections `Function.eval i '' K` are coarse
`p`-limited. -/
theorem isCoarsePLimited_pi_iff {ι 𝕜 : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set (Π i, E i)} :
    IsCoarsePLimited 𝕜 p K ↔ ∀ i, IsCoarsePLimited 𝕜 p (Function.eval i '' K) := by
  classical
  refine ⟨fun hK i ↦ hK.image (ContinuousLinearMap.proj i), fun hK ↦ ?_⟩
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦ isCompact_closure_pi_of_coord T
      fun i ↦ isCoarsePLimited_top_iff.1 (hK i) (T.comp (piSingleCLM (𝕜 := 𝕜) i))
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦ isCompact_closure_pi_of_coord T
      fun i ↦ (isCoarsePLimited_of_ne_top hp).1 (hK i) (T.comp (piSingleCLM (𝕜 := 𝕜) i))

/-- **Proposition 4.3(ii)**: A subset `K` of `LCVSDirectSum ι E` (with Hausdorff locally
convex summands) is coarse `p`-limited iff all of its coordinate projections are coarse `p`-limited
and `K` has finite support. -/
theorem isCoarsePLimited_locallyConvexDirectSum_iff {ι 𝕜 : Type*} {E : ι → Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, ContinuousSMul 𝕜 (E i)] [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set (LCVSDirectSum ι E)} :
    IsCoarsePLimited 𝕜 p K ↔
      (∀ i, IsCoarsePLimited 𝕜 p (LCVSDirectSum.projCLM 𝕜 i '' K)) ∧
        {i : ι | ∃ x ∈ K, x i ≠ 0}.Finite := by
  refine ⟨fun hK ↦ ⟨fun i ↦ hK.image (LCVSDirectSum.projCLM 𝕜 i),
      LCVSDirectSum.finite_support_of_isVonNBounded hK.isVonNBounded⟩, ?_⟩
  rintro ⟨hK, hfin⟩
  let S : Finset ι := hfin.toFinset
  have hdecomp {Y : Type _} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
      (T : LCVSDirectSum ι E →L[𝕜] Y) (x : LCVSDirectSum ι E) (hx : x ∈ K) :
      T x = ∑ i ∈ S, T (LCVSDirectSum.iotaCLM 𝕜 i
        (LCVSDirectSum.projCLM 𝕜 i x)) := by
    have hsum := LCVSDirectSum.sum_iotaLinear_of_subset (R := 𝕜) (s := S) (x := x)
      fun i hxi ↦ hfin.mem_toFinset.2 ⟨x, hx, hxi⟩
    conv_lhs => rw [← hsum]
    rw [map_sum]; rfl
  rcases eq_or_ne p ∞ with rfl | hp
  · exact isCoarsePLimited_top_iff.2 fun T ↦ isCompact_closure_of_eq_finset_sum
      (LCVSDirectSum.iotaCLM 𝕜) (fun i ↦ LCVSDirectSum.projCLM 𝕜 i) T S
      (hdecomp T) fun i _ ↦ isCoarsePLimited_top_iff.1 (hK i) _
  · exact (isCoarsePLimited_of_ne_top hp).2 fun T ↦ isCompact_closure_of_eq_finset_sum
      (LCVSDirectSum.iotaCLM 𝕜) (fun i ↦ LCVSDirectSum.projCLM 𝕜 i) T S
      (hdecomp T) fun i _ ↦ (isCoarsePLimited_of_ne_top hp).1 (hK i) _

end Proposition43

end Papers.arxiv_2403_02016
