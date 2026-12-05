module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.CubeNeighborhoods
public import Papers.arxiv_2406_06249.InfiniteProducts

/-!
# Activities and Grand-Canonical Partition Functions for Hierarchical Cubes

Activity families on `HierCube d`, dyadic scale-slice cardinalities and homogeneous subcube sums,
and the grand-canonical partition function `Ξ_Λ(z)` with its summability characterization,
homogeneous scale invariance, disjoint-cone factorization, and tree recurrence.

## Main declarations

* `Papers.arxiv_2406_06249.IsHomogeneous`, `Papers.arxiv_2406_06249.homActivity`,
  `Papers.arxiv_2406_06249.restrictActivity`, `Papers.arxiv_2406_06249.truncActivity`,
  `Papers.arxiv_2406_06249.restrictTruncActivity`: activity predicates and truncations.
* `Papers.arxiv_2406_06249.card_truncBlocksBelow_filter_scale`,
  `Papers.arxiv_2406_06249.tsum_blocksBelow_of_isHomogeneous`,
  `Papers.arxiv_2406_06249.summable_blocksBelow_iff_of_isHomogeneous`: scale-slice
  cardinalities and homogeneous subcube summability equivalence.
* `Papers.arxiv_2406_06249.partitionFn`, `Papers.arxiv_2406_06249.one_add_tsum_le_partitionFn`,
  `Papers.arxiv_2406_06249.partitionFn_le_tprod_one_add`,
  `Papers.arxiv_2406_06249.partitionFn_lt_top_iff_summable`,
  `Papers.arxiv_2406_06249.partitionFn_eq_tsum_set`,
  `Papers.arxiv_2406_06249.partitionFn_hom_eq`,
  `Papers.arxiv_2406_06249.prod_partitionFn_eq_tsum_biUnion`,
  `Papers.arxiv_2406_06249.partitionFn_recurrence`,
  `Papers.arxiv_2406_06249.partitionFn_eq_sum_truncBlocksBelow`,
  `Papers.arxiv_2406_06249.partitionFn_trunc_tendsto`: grand-canonical partition function API.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Sections 2.1, 2.2, and 3.1 (`eq:xifi-zfi`, `eq:pfr`),
together with scale-slice cardinality and homogeneous summability reductions for
`thm:existence-hom` and `cor:fragmentation-hom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter Set
open scoped ENNReal NNReal Topology

section Activities

variable {d : ℕ}

/-- Scale-wise constant (homogeneous) activity on hierarchical dyadic cubes. -/
def IsHomogeneous (z : HierCube d → ℝ≥0) : Prop :=
  ∀ ⦃B B' : HierCube d⦄, B.scale = B'.scale → z B = z B'

theorem isHomogeneous_def (z : HierCube d → ℝ≥0) :
    IsHomogeneous z ↔ ∀ ⦃B B' : HierCube d⦄, B.scale = B'.scale → z B = z B' := Iff.rfl

/-- A homogeneous activity agrees on any two cubes of equal scale. -/
theorem IsHomogeneous.eq_of_scale_eq {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    {B B' : HierCube d} (h : B.scale = B'.scale) : z B = z B' := hz h

/-- Activity induced by a scale-dependent sequence `a : ℤ → ℝ≥0`. -/
def homActivity (a : ℤ → ℝ≥0) (B : HierCube d) : ℝ≥0 := a B.scale

theorem homActivity_def (a : ℤ → ℝ≥0) (B : HierCube d) : homActivity a B = a B.scale := by
  rw [homActivity]
@[simp, grind =] theorem homActivity_apply (a : ℤ → ℝ≥0) (B : HierCube d) :
    homActivity a B = a B.scale := homActivity_def a B
@[simp] theorem isHomogeneous_homActivity (a : ℤ → ℝ≥0) :
    IsHomogeneous (homActivity a (d := d)) := fun _ _ h ↦ by simp only [homActivity_apply, h]

/-- Upward-truncated activity `z_Λ(B) = z(B) 1_{B ≤ Λ}` supported on cubes below `Λ`. -/
def restrictActivity [NeZero d] (z : HierCube d → ℝ≥0) (Λ B : HierCube d) : ℝ≥0 :=
  if B ≤ Λ then z B else 0

theorem restrictActivity_def [NeZero d] (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    restrictActivity z Λ B = if B ≤ Λ then z B else 0 := by rw [restrictActivity]
@[simp, grind =] theorem restrictActivity_of_le [NeZero d] (z : HierCube d → ℝ≥0)
    {Λ B : HierCube d} (h : B ≤ Λ) : restrictActivity z Λ B = z B := by
  simp [restrictActivity_def, h]
@[simp, grind =] theorem restrictActivity_of_not_le [NeZero d] (z : HierCube d → ℝ≥0)
    {Λ B : HierCube d} (h : ¬ B ≤ Λ) : restrictActivity z Λ B = 0 := by
  simp [restrictActivity_def, h]

/-- Upward truncation does not increase activity values. -/
theorem restrictActivity_le [NeZero d] (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    restrictActivity z Λ B ≤ z B := by by_cases h : B ≤ Λ <;> simp [h]

/-- Upward truncation is monotone in the bounding cube `Λ`. -/
theorem restrictActivity_mono [NeZero d] (z : HierCube d → ℝ≥0) {Λ₁ Λ₂ : HierCube d}
    (h : Λ₁ ≤ Λ₂) (B : HierCube d) : restrictActivity z Λ₁ B ≤ restrictActivity z Λ₂ B := by
  by_cases h₁ : B ≤ Λ₁
  · rw [restrictActivity_of_le z h₁, restrictActivity_of_le z (h₁.trans h)]
  · rw [restrictActivity_of_not_le z h₁]; exact zero_le

/-- Downward-truncated activity `z^{(n)}(B) = z(B) 1_{-n ≤ B.scale}` vanishing below `-n`. -/
def truncActivity (z : HierCube d → ℝ≥0) (n : ℤ) (B : HierCube d) : ℝ≥0 :=
  if -n ≤ B.scale then z B else 0

theorem truncActivity_def (z : HierCube d → ℝ≥0) (n : ℤ) (B : HierCube d) :
    truncActivity z n B = if -n ≤ B.scale then z B else 0 := by rw [truncActivity]
@[simp, grind =] theorem truncActivity_of_le (z : HierCube d → ℝ≥0) {n : ℤ} {B : HierCube d}
    (h : -n ≤ B.scale) : truncActivity z n B = z B := by simp [truncActivity_def, h]
@[simp, grind =] theorem truncActivity_of_lt (z : HierCube d → ℝ≥0) {n : ℤ} {B : HierCube d}
    (h : B.scale < -n) : truncActivity z n B = 0 := by simp [truncActivity_def, not_le_of_gt h]

/-- Downward truncation does not increase activity values. -/
theorem truncActivity_le (z : HierCube d → ℝ≥0) (n : ℤ) (B : HierCube d) :
    truncActivity z n B ≤ z B := by by_cases h : -n ≤ B.scale <;> simp [h, not_le.1]

/-- Downward truncation is monotone in the truncation index `n`. -/
theorem truncActivity_mono (z : HierCube d → ℝ≥0) {m n : ℤ} (h : m ≤ n) (B : HierCube d) :
    truncActivity z m B ≤ truncActivity z n B := by
  by_cases hm : -m ≤ B.scale
  · rw [truncActivity_of_le z hm, truncActivity_of_le z (by omega)]
  · rw [truncActivity_of_lt z (not_le.1 hm)]; exact zero_le

/-- Downward-truncated activities converge pointwise to `z` as `n → ∞`. -/
theorem tendsto_truncActivity (z : HierCube d → ℝ≥0) (B : HierCube d) :
    Tendsto (fun n : ℤ ↦ truncActivity z n B) atTop (𝓝 (z B)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (-B.scale)] with n hn
  exact (truncActivity_of_le z (by omega)).symm

/-- Downward truncation preserves homogeneity of an activity. -/
theorem IsHomogeneous.truncActivity {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (n : ℤ) : IsHomogeneous (truncActivity z n) := fun B B' hs ↦ by
  by_cases h : -n ≤ B.scale
  · rw [truncActivity_of_le z h, truncActivity_of_le z (hs ▸ h), hz hs]
  · rw [truncActivity_of_lt z (not_le.1 h), truncActivity_of_lt z (hs ▸ not_le.1 h)]

/-- Downward truncation commutes with indicator restriction to a set `S`. -/
theorem truncActivity_indicator (S : Set (HierCube d)) (z : HierCube d → ℝ≥0) (n : ℤ) :
    truncActivity (S.indicator z) n = S.indicator (truncActivity z n) := by
  ext B; by_cases hS : B ∈ S <;> by_cases h : -n ≤ B.scale <;> simp [hS, h, not_le.1]

/-- Two-sidedly truncated activity `z_Λ^{(n)}(B) = z(B) 1_{B ≤ Λ ∧ -n ≤ B.scale}`. -/
def restrictTruncActivity [NeZero d] (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) (B : HierCube d) : ℝ≥0 := if B ≤ Λ ∧ -n ≤ B.scale then z B else 0

theorem restrictTruncActivity_def [NeZero d] (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) (B : HierCube d) :
    restrictTruncActivity z Λ n B = if B ≤ Λ ∧ -n ≤ B.scale then z B else 0 := by
  rw [restrictTruncActivity]
@[simp, grind =] theorem restrictTruncActivity_of_le [NeZero d] (z : HierCube d → ℝ≥0)
    {Λ B : HierCube d} {n : ℤ} (h₁ : B ≤ Λ) (h₂ : -n ≤ B.scale) :
    restrictTruncActivity z Λ n B = z B := by simp [restrictTruncActivity_def, h₁, h₂]
@[simp, grind =] theorem restrictTruncActivity_of_not_le [NeZero d] (z : HierCube d → ℝ≥0)
    {Λ B : HierCube d} (n : ℤ) (h : ¬ B ≤ Λ) :
    restrictTruncActivity z Λ n B = 0 := by simp [restrictTruncActivity_def, h]
@[simp, grind =] theorem restrictTruncActivity_of_lt [NeZero d] (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) {n : ℤ} {B : HierCube d} (h : B.scale < -n) :
    restrictTruncActivity z Λ n B = 0 := by simp [restrictTruncActivity_def, not_le_of_gt h]

/-- Two-sided truncation equals upward truncation of `truncActivity z n`. -/
theorem restrictTruncActivity_eq_restrict_trunc [NeZero d] (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (n : ℤ) :
    restrictTruncActivity z Λ n = restrictActivity (truncActivity z n) Λ := by
  ext B; by_cases h₁ : B ≤ Λ <;> by_cases h₂ : -n ≤ B.scale <;> simp [h₁, h₂, not_le.1]

/-- Two-sided truncation equals downward truncation of `restrictActivity z Λ`. -/
theorem restrictTruncActivity_eq_trunc_restrict [NeZero d] (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (n : ℤ) :
    restrictTruncActivity z Λ n = truncActivity (restrictActivity z Λ) n := by
  ext B; by_cases h₁ : B ≤ Λ <;> by_cases h₂ : -n ≤ B.scale <;> simp [h₁, h₂, not_le.1]

/-- Two-sided truncation does not increase activity values. -/
theorem restrictTruncActivity_le [NeZero d] (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) (B : HierCube d) : restrictTruncActivity z Λ n B ≤ z B :=
  (restrictTruncActivity_eq_restrict_trunc z Λ n ▸ restrictActivity_le _ Λ B).trans
    (truncActivity_le z n B)

/-- Two-sided truncation is monotone in the downward truncation index `n`. -/
theorem restrictTruncActivity_mono [NeZero d] (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    {m n : ℤ} (h : m ≤ n) (B : HierCube d) :
    restrictTruncActivity z Λ m B ≤ restrictTruncActivity z Λ n B := by
  simp_rw [restrictTruncActivity_eq_trunc_restrict]; exact truncActivity_mono _ h B

/-- Two-sidedly truncated activities converge pointwise to `restrictActivity z Λ`. -/
theorem tendsto_restrictTruncActivity [NeZero d] (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    Tendsto (fun n : ℤ ↦ restrictTruncActivity z Λ n B) atTop (𝓝 (restrictActivity z Λ B)) := by
  simp_rw [restrictTruncActivity_eq_trunc_restrict]; exact tendsto_truncActivity _ B

end Activities

section HomogeneousScaleSums

variable {d : ℕ} [NeZero d]

/-- The number of cubes below `Λ` at scale `j ≤ Λ.scale` is `2 ^ (d * (Λ.scale - j).toNat)`. -/
theorem card_truncBlocksBelow_filter_scale (Λ : HierCube d) {j : ℤ} (hj : j ≤ Λ.scale) :
    ((truncBlocksBelow Λ j).filter (fun B ↦ B.scale = j)).card =
      2 ^ (d * (Λ.scale - j).toNat) := by
  classical
  let slice (m : ℤ) : Finset (HierCube d) := (truncBlocksBelow Λ m).filter (fun B ↦ B.scale = m)
  have hmem (m : ℤ) (B : HierCube d) : B ∈ slice m ↔ B ≤ Λ ∧ B.scale = m := by
    simp only [slice, Finset.mem_filter, mem_truncBlocksBelow]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.ge⟩, h2⟩⟩
  have aux : ∀ k : ℕ, (slice (Λ.scale - k)).card = 2 ^ (d * k) := by
    intro k; induction k with
    | zero =>
      have hsl : slice (Λ.scale - (0 : ℕ)) = {Λ} := by
        ext B; rw [hmem, Finset.mem_singleton]
        exact ⟨fun ⟨hB, hs⟩ ↦ eq_of_le_of_scale_eq hB (by omega),
          fun h ↦ by subst h; exact ⟨le_rfl, by omega⟩⟩
      rw [hsl, Finset.card_singleton, mul_zero, pow_zero]
    | succ k ih =>
      have hch :
          slice (Λ.scale - (k + 1 : ℕ)) = (slice (Λ.scale - k)).biUnion HierCube.children := by
        ext C; simp only [hmem, Finset.mem_biUnion, HierCube.mem_children]
        exact ⟨fun ⟨hCΛ, hCs⟩ ↦ ⟨C.parent, ⟨HierCube.parent_le_of_lt
            (lt_of_le_of_ne hCΛ fun h ↦ by rw [h] at hCs; omega),
            by simp only [HierCube.parent_scale]; omega⟩, rfl⟩,
          fun ⟨B, ⟨hBΛ, hBs⟩, hCB⟩ ↦ by subst hCB; exact ⟨C.le_parent.trans hBΛ,
            by simp only [HierCube.parent_scale] at hBs; omega⟩⟩
      have hpair : (slice (Λ.scale - k) : Set (HierCube d)).PairwiseDisjoint HierCube.children :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.2 fun _ h₁ h₂ ↦
          hne ((HierCube.mem_children.1 h₁).symm.trans (HierCube.mem_children.1 h₂))
      rw [hch, Finset.card_biUnion hpair]
      simp_rw [HierCube.card_children]
      rw [Finset.sum_const, smul_eq_mul, ih, ← pow_add, mul_add, mul_one]
  simpa only [show Λ.scale - ((Λ.scale - j).toNat : ℤ) = j by omega] using aux (Λ.scale - j).toNat

/-- Scale-slice decomposition of the total activity below `Λ` for a homogeneous activity. -/
theorem tsum_blocksBelow_of_isHomogeneous {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (Λ : HierCube d) :
    ∑' B : blocksBelow Λ, (z B.1 : ℝ≥0∞) =
      ∑' k : ℕ, (2 : ℝ≥0∞) ^ (d * k) * (z (originCube d (Λ.scale - k)) : ℝ≥0∞) := by
  let slice (k : ℕ) : Finset (HierCube d) :=
    (truncBlocksBelow Λ (Λ.scale - k)).filter (fun B ↦ B.scale = Λ.scale - k)
  have hunion : blocksBelow Λ = ⋃ k ∈ (Set.univ : Set ℕ), (slice k : Set (HierCube d)) := by
    ext B; simp only [mem_blocksBelow, mem_iUnion₂, mem_univ, exists_prop, true_and,
      Finset.mem_coe, slice, Finset.mem_filter, mem_truncBlocksBelow]
    exact ⟨fun hB ↦ ⟨(Λ.scale - B.scale).toNat,
        ⟨hB, by have := scale_le_of_le hB; omega⟩, by have := scale_le_of_le hB; omega⟩,
      fun ⟨_, ⟨hB, _⟩, _⟩ ↦ hB⟩
  have hdisj : (Set.univ : Set ℕ).PairwiseDisjoint fun k ↦ (slice k : Set (HierCube d)) :=
    fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.2 fun B h₁ h₂ ↦ by
      have hs₁ := (Finset.mem_filter.1 h₁).2; have hs₂ := (Finset.mem_filter.1 h₂).2; omega
  rw [tsum_congr_set_coe (fun B ↦ (z B : ℝ≥0∞)) hunion,
    tsum_biUnion (f := fun B : HierCube d ↦ (z B : ℝ≥0∞)) hdisj,
    tsum_univ (f := fun k : ℕ ↦ ∑' x : (slice k : Set (HierCube d)), (z x.1 : ℝ≥0∞))]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.tsum_subtype' (slice k) fun B ↦ (z B : ℝ≥0∞),
    Finset.sum_congr rfl fun B hB ↦ congrArg ENNReal.ofNNReal
      (hz ((Finset.mem_filter.1 hB).2.trans (originCube_scale d (Λ.scale - k)).symm)),
    Finset.sum_const, nsmul_eq_mul,
    card_truncBlocksBelow_filter_scale Λ (show Λ.scale - k ≤ Λ.scale by omega),
    show (Λ.scale - (Λ.scale - (k : ℤ))).toNat = k by omega]
  push_cast; rfl

/-- For a homogeneous activity, summability on `blocksBelow Λ` is independent of `Λ` and reduces
to the scale-indexed series `∑_{k ≥ 0} 2^{d k} z(originCube d (-k))`. -/
theorem summable_blocksBelow_iff_of_isHomogeneous {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (Λ : HierCube d) :
    Summable (fun B : blocksBelow Λ ↦ z B.1) ↔
      Summable (fun k : ℕ ↦ (2 : ℝ≥0) ^ (d * k) * z (originCube d (-(k : ℤ)))) := by
  have h1 : Summable (fun B : blocksBelow Λ ↦ z B.1) ↔
      Summable (fun k : ℕ ↦ (2 : ℝ≥0) ^ (d * k) * z (originCube d (Λ.scale - k))) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable, tsum_blocksBelow_of_isHomogeneous hz Λ,
      ← ENNReal.tsum_coe_ne_top_iff_summable]
    simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [h1, ← NNReal.summable_coe, ← NNReal.summable_coe]; push_cast
  have hshift (m : ℕ) (f : ℤ → ℝ) (a b : ℤ) (hab : a - m = b) :
      Summable (fun k : ℕ ↦ (2 : ℝ) ^ (d * k) * f (a - k)) ↔
        Summable (fun k : ℕ ↦ (2 : ℝ) ^ (d * k) * f (b - k)) := by
    rw [← summable_nat_add_iff m, show (fun k : ℕ ↦ (2 : ℝ) ^ (d * (k + m)) * f (a - ↑(k + m))) =
        fun k : ℕ ↦ (2 : ℝ) ^ (d * m) * ((2 : ℝ) ^ (d * k) * f (b - k)) from funext fun k ↦ by
      rw [show a - ((k + m : ℕ) : ℤ) = b - k by omega, mul_add, pow_add,
        mul_comm ((2 : ℝ) ^ (d * k)), mul_assoc]]
    exact summable_mul_left_iff (by positivity)
  have hzero : (fun k : ℕ ↦ (2 : ℝ) ^ (d * k) * (z (originCube d (-(k : ℤ))) : ℝ)) =
      fun k : ℕ ↦ (2 : ℝ) ^ (d * k) * (z (originCube d (0 - k)) : ℝ) := by simp
  rw [hzero]
  rcases le_or_gt 0 Λ.scale with hs | hs
  · exact hshift Λ.scale.toNat (fun j ↦ (z (originCube d j) : ℝ)) Λ.scale 0 (by omega)
  · exact (hshift (-Λ.scale).toNat (fun j ↦ (z (originCube d j) : ℝ)) 0 Λ.scale (by omega)).symm

end HomogeneousScaleSums

section PartitionFunction

variable {d : ℕ} [NeZero d]

private abbrev CfgSub (S : Set (HierCube d)) :=
  {ℬ : Finset (HierCube d) // (ℬ : Set (HierCube d)) ⊆ S ∧ IsNonOverlap (ℬ : Set (HierCube d))}

private lemma tsum_eq_tsum_of_injective_support {α β : Type*} {f : β → ℝ≥0∞}
    {emb : α → β} (hemb : Function.Injective emb) (hzero : ∀ b, b ∉ Set.range emb → f b = 0) :
    ∑' b, f b = ∑' a, f (emb a) := by
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range emb) (f := f)
    fun b hb ↦ by by_contra hnot; exact hb (hzero b hnot)]
  exact ((Equiv.ofBijective _ ⟨fun _ _ h ↦ hemb (congrArg Subtype.val h),
    Set.rangeFactorization_surjective⟩).tsum_eq (fun x : Set.range emb ↦ f x.1)).symm

private lemma tsum_option_eq {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  let e : α ≃ {x : Option α // x ≠ none} :=
    ⟨fun a ↦ ⟨some a, Option.some_ne_none a⟩,
      fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.2 x.2),
      fun _ ↦ rfl, fun ⟨x, hx⟩ ↦ by cases x with | none => exact absurd rfl hx | some _ => rfl⟩
  rw [← singleton_add_tsum_ne (i := none) (f := f), ← Equiv.tsum_eq e]; rfl

omit [NeZero d] in
private lemma tsum_cfgSub_le_of_subset (S T : Set (HierCube d)) (hST : S ⊆ T)
    (f : Finset (HierCube d) → ℝ≥0∞) : ∑' ℬ : CfgSub S, f ℬ.1 ≤ ∑' ℬ : CfgSub T, f ℬ.1 :=
  tsum_comp_le_tsum_of_injective
    (f := fun ℬ : CfgSub S ↦ (⟨ℬ.1, ℬ.2.1.trans hST, ℬ.2.2⟩ : CfgSub T))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : CfgSub T → _) h)) fun ℬ ↦ f ℬ.1

/-- The grand-canonical partition function `Ξ_Λ(z)` of a cube `Λ`, defined as the sum over finite
non-overlapping cube configurations contained in `Λ`. -/
noncomputable def partitionFn (z : HierCube d → ℝ≥0) (Λ : HierCube d) : ℝ≥0∞ :=
  ∑' ℬ : {ℬ : Finset (HierCube d) //
      (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ ∧ IsNonOverlap (ℬ : Set (HierCube d))},
    ∏ B ∈ ℬ.1, (z B : ℝ≥0∞)

theorem partitionFn_def (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ =
      ∑' ℬ : {ℬ : Finset (HierCube d) //
          (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ ∧ IsNonOverlap (ℬ : Set (HierCube d))},
        ∏ B ∈ ℬ.1, (z B : ℝ≥0∞) := by rw [partitionFn]

/-- Lower bound on the partition function by the activity sum over subcubes:
`1 + ∑_{B ⊆ Λ} z(B) ≤ Ξ_Λ(z)`. -/
theorem one_add_tsum_le_partitionFn (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    1 + ∑' B : blocksBelow Λ, (z B.1 : ℝ≥0∞) ≤ partitionFn z Λ := by
  let f : Option (blocksBelow Λ) → CfgSub (blocksBelow Λ) := fun x ↦
    Option.elim x ⟨∅, by simp, by simpa using isNonOverlap_empty d⟩
      (fun B ↦ ⟨{B.1}, by simp [B.2], by simpa using isNonOverlap_singleton B.1⟩)
  have hf_inj : Function.Injective f := by
    rintro (_ | B₁) (_ | B₂) hxy
    · rfl
    · exact absurd (congrArg (Finset.card ∘ Subtype.val) hxy) (by simp [f])
    · exact absurd (congrArg (Finset.card ∘ Subtype.val) hxy) (by simp [f])
    · exact congrArg some (Subtype.ext (Finset.singleton_injective (by
        simpa [f] using congrArg Subtype.val hxy)))
  calc 1 + ∑' B : blocksBelow Λ, (z B.1 : ℝ≥0∞)
      = ∑' x : Option (blocksBelow Λ), ∏ B ∈ (f x).1, (z B : ℝ≥0∞) := by
        rw [tsum_option_eq (fun x ↦ ∏ B ∈ (f x).1, (z B : ℝ≥0∞))]; simp [f]
    _ ≤ partitionFn z Λ := partitionFn_def z Λ ▸ tsum_comp_le_tsum_of_injective hf_inj
        fun ℬ : CfgSub (blocksBelow Λ) ↦ ∏ B ∈ ℬ.1, (z B : ℝ≥0∞)

/-- Upper bound on the partition function by the product over subcubes:
`Ξ_Λ(z) ≤ ∏_{B ⊆ Λ} (1 + z(B))`. -/
theorem partitionFn_le_tprod_one_add (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ ≤ ∏' B : blocksBelow Λ, (1 + (z B.1 : ℝ≥0∞)) := by
  classical
  rw [partitionFn_def, tsum_eq_iSup_sum]; refine iSup_le fun T ↦ ?_
  let F : Finset (blocksBelow Λ) := (T.biUnion Subtype.val).subtype (· ∈ blocksBelow Λ)
  let emb (ℬ : CfgSub (blocksBelow Λ)) : Finset (blocksBelow Λ) := ℬ.1.subtype (· ∈ blocksBelow Λ)
  have himg (ℬ : CfgSub (blocksBelow Λ)) : (emb ℬ).image Subtype.val = ℬ.1 := by
    ext B; simp only [Finset.mem_image, emb, Finset.mem_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hB⟩ ↦ hB, fun hB ↦ ⟨ℬ.2.1 hB, hB⟩⟩
  have hemb_inj : Set.InjOn emb (T : Set _) := fun ℬ₁ _ ℬ₂ _ h ↦
    Subtype.ext (by rw [← himg ℬ₁, ← himg ℬ₂, h])
  calc ∑ ℬ ∈ T, ∏ B ∈ ℬ.1, (z B : ℝ≥0∞)
      = ∑ ℬ ∈ T, ∏ x ∈ emb ℬ, (z x.1 : ℝ≥0∞) := Finset.sum_congr rfl fun ℬ _ ↦ by
        rw [← himg ℬ, Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    _ = ∑ s ∈ T.image emb, ∏ x ∈ s, (z x.1 : ℝ≥0∞) :=
        (Finset.sum_image (f := fun s : Finset (blocksBelow Λ) ↦ ∏ x ∈ s, (z x.1 : ℝ≥0∞))
          hemb_inj).symm
    _ ≤ ∑ s ∈ F.powerset, ∏ x ∈ s, (z x.1 : ℝ≥0∞) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs ↦ Finset.mem_powerset.2 fun x hx ↦ by
          rcases Finset.mem_image.1 hs with ⟨ℬ, hℬ, rfl⟩
          simp only [emb, Finset.mem_subtype, F, Finset.mem_biUnion] at hx ⊢; exact ⟨ℬ, hℬ, hx⟩)
        (fun _ _ _ ↦ zero_le)
    _ = ∏ x ∈ F, (1 + (z x.1 : ℝ≥0∞)) := by rw [Finset.prod_one_add]
    _ ≤ ∏' B : blocksBelow Λ, (1 + (z B.1 : ℝ≥0∞)) := ennreal_prod_le_tprod (fun _ ↦ le_self_add) F

/-- The partition function `Ξ_Λ(z)` is finite iff `z` is summable on `blocksBelow Λ`. -/
theorem partitionFn_lt_top_iff_summable (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ < ⊤ ↔ Summable (fun B : blocksBelow Λ ↦ z B.1) := by
  refine ⟨fun hlt ↦ ?_, fun hs ↦ (partitionFn_le_tprod_one_add z Λ).trans_lt
    ((ennreal_tprod_one_add_coe_lt_top_iff_summable fun B : blocksBelow Λ ↦ z B.1).2 hs)⟩
  rw [← ENNReal.tsum_coe_ne_top_iff_summable, ← lt_top_iff_ne_top]
  exact le_add_self.trans_lt ((one_add_tsum_le_partitionFn z Λ).trans_lt hlt)

/-- The partition function `Ξ_Λ(z)` is `≠ ⊤` iff `z` is summable on `blocksBelow Λ`. -/
theorem partitionFn_ne_top_iff_summable (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ ≠ ⊤ ↔ Summable (fun B : blocksBelow Λ ↦ z B.1) := by
  rw [← lt_top_iff_ne_top]; exact partitionFn_lt_top_iff_summable z Λ

private lemma tprod_eq_zero_of_summable_of_infinite {β : Type*} [Infinite β]
    {z : β → ℝ≥0} (hz : Summable z) : ∏' b, (z b : ℝ≥0∞) = 0 := by
  classical
  have hF0 : {b : β | (1 / 2 : ℝ≥0∞) ≤ (z b : ℝ≥0∞)}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.2 hz) (by norm_num)
  let s0 : Finset β := hF0.toFinset; let M : ℝ≥0∞ := ∏ b ∈ s0, (z b : ℝ≥0∞)
  have hM_ne : M ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top
  refine HasProd.tprod_eq (tendsto_order.2 ⟨fun _ h ↦ absurd h not_lt_zero, fun ε hε ↦ ?_⟩)
  have hpow : Tendsto (fun k : ℕ ↦ M * (1 / 2 : ℝ≥0∞) ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr hM_ne)
  obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
  obtain ⟨t, ht_sub, ht_card⟩ := s0.finite_toSet.infinite_compl.exists_subset_card_eq k
  refine eventually_atTop.2 ⟨s0 ∪ t, fun s hs ↦ ?_⟩
  have hk_card : k ≤ (s \ s0).card := ht_card ▸ Finset.card_le_card fun x hx ↦
    Finset.mem_sdiff.2 ⟨hs (Finset.mem_union_right _ hx), fun hm ↦
      ht_sub (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hm)⟩
  rw [← Finset.prod_sdiff (Finset.subset_union_left.trans hs), mul_comm]
  have hle_half : ∀ b ∈ s \ s0, (z b : ℝ≥0∞) ≤ 1 / 2 := fun b hb ↦ by
    have hn : b ∉ hF0.toFinset := (Finset.mem_sdiff.1 hb).2
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn; exact hn.le
  calc M * ∏ b ∈ s \ s0, (z b : ℝ≥0∞) ≤ M * ∏ _ ∈ s \ s0, (1 / 2 : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod hle_half) zero_le
    _ = M * (1 / 2 : ℝ≥0∞) ^ (s \ s0).card := by simp
    _ ≤ M * (1 / 2 : ℝ≥0∞) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le (by norm_num) hk_card) zero_le
    _ < ε := hk

/-- Equivalence connecting `partitionFn z Λ` to the sum over all (finite or infinite)
non-overlapping `Set (HierCube d)` configurations contained in `blocksBelow Λ`. -/
theorem partitionFn_eq_tsum_set (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ =
      ∑' ℬ : {ℬ : Set (HierCube d) // ℬ ⊆ blocksBelow Λ ∧ IsNonOverlap ℬ},
        ∏' B : ℬ.1, (z B.1 : ℝ≥0∞) := by
  classical
  let SetConfig := {ℬ : Set (HierCube d) // ℬ ⊆ blocksBelow Λ ∧ IsNonOverlap ℬ}
  let emb : CfgSub (blocksBelow Λ) → SetConfig := fun ℬ ↦ ⟨(ℬ.1 : Set (HierCube d)), ℬ.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (Finset.coe_injective (congrArg (fun x ↦ x.1) h))
  have hemb_prod (ℬ : CfgSub (blocksBelow Λ)) :
      ∏' B : (emb ℬ).1, (z B.1 : ℝ≥0∞) = ∏ B ∈ ℬ.1, (z B : ℝ≥0∞) :=
    Finset.tprod_subtype ℬ.1 fun B ↦ (z B : ℝ≥0∞)
  have hle : partitionFn z Λ ≤ ∑' ℬ : SetConfig, ∏' B : ℬ.1, (z B.1 : ℝ≥0∞) := by
    rw [partitionFn_def]; exact (tsum_congr fun ℬ ↦ (hemb_prod ℬ).symm).le.trans
      (tsum_comp_le_tsum_of_injective hemb_inj fun ℬ : SetConfig ↦ ∏' B : ℬ.1, (z B.1 : ℝ≥0∞))
  by_cases htop : partitionFn z Λ = ⊤
  · rw [htop] at hle ⊢; exact (top_le_iff.1 hle).symm
  · have hsum := (partitionFn_ne_top_iff_summable z Λ).1 htop
    have hzero : ∀ ℬ : SetConfig, ℬ ∉ Set.range emb → ∏' B : ℬ.1, (z B.1 : ℝ≥0∞) = 0 := by
      intro ℬ hnot
      have hinf : ℬ.1.Infinite := fun hfin ↦ hnot
        ⟨⟨hfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using ℬ.2⟩,
          Subtype.ext (by simp [emb])⟩
      have : Infinite ℬ.1 := hinf.to_subtype
      have hsum' : Summable (fun B : ℬ.1 ↦ z B.1) := ENNReal.tsum_coe_ne_top_iff_summable.1 <|
        ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.2 hsum)
          (tsum_comp_le_tsum_of_injective (Set.inclusion_injective ℬ.2.1)
            fun B : blocksBelow Λ ↦ (z B.1 : ℝ≥0∞))
      exact tprod_eq_zero_of_summable_of_infinite hsum'
    rw [tsum_eq_tsum_of_injective_support hemb_inj hzero, partitionFn_def]
    exact tsum_congr fun ℬ ↦ (hemb_prod ℬ).symm

/-- Every partition function is at least `1` (from the empty configuration). -/
theorem one_le_partitionFn (z : HierCube d → ℝ≥0) (Λ : HierCube d) : 1 ≤ partitionFn z Λ :=
  le_self_add.trans (one_add_tsum_le_partitionFn z Λ)

/-- Every partition function is strictly nonzero. -/
theorem partitionFn_ne_zero (z : HierCube d → ℝ≥0) (Λ : HierCube d) : partitionFn z Λ ≠ 0 :=
  (zero_lt_one.trans_le (one_le_partitionFn z Λ)).ne'

/-- Monotonicity of `partitionFn z Λ` in the activity `z` on cubes below `Λ`. -/
theorem partitionFn_mono_activity {z₁ z₂ : HierCube d → ℝ≥0} (Λ : HierCube d)
    (h : ∀ B ≤ Λ, z₁ B ≤ z₂ B) : partitionFn z₁ Λ ≤ partitionFn z₂ Λ := by
  rw [partitionFn_def, partitionFn_def]
  exact tsum_le_tsum (f := fun ℬ : CfgSub (blocksBelow Λ) ↦ ∏ B ∈ ℬ.1, (z₁ B : ℝ≥0∞))
    (g := fun ℬ : CfgSub (blocksBelow Λ) ↦ ∏ B ∈ ℬ.1, (z₂ B : ℝ≥0∞)) fun ℬ ↦
      Finset.prod_le_prod fun B hB ↦ ENNReal.coe_le_coe.2 (h B (mem_blocksBelow.1 (ℬ.2.1 hB)))

/-- Monotonicity of `partitionFn z B` in the bounding cube `B`. -/
theorem partitionFn_mono_cube (z : HierCube d → ℝ≥0) {B Λ : HierCube d} (h : B ≤ Λ) :
    partitionFn z B ≤ partitionFn z Λ := by
  rw [partitionFn_def, partitionFn_def]
  exact tsum_cfgSub_le_of_subset (blocksBelow B) (blocksBelow Λ)
    (fun _ hA ↦ mem_blocksBelow.2 (le_trans (mem_blocksBelow.1 hA) h))
    (fun ℬ ↦ ∏ A ∈ ℬ, (z A : ℝ≥0∞))

/-- For `B ≤ Λ`, restricting the activity to `Λ` leaves `partitionFn · B` unchanged. -/
theorem partitionFn_restrict_of_le (z : HierCube d → ℝ≥0) {Λ B : HierCube d} (h : B ≤ Λ) :
    partitionFn (restrictActivity z Λ) B = partitionFn z B := by
  rw [partitionFn_def, partitionFn_def]
  exact tsum_congr fun ℬ ↦ Finset.prod_congr rfl fun A hA ↦ by
    rw [restrictActivity_of_le z ((mem_blocksBelow.1 (ℬ.2.1 hA)).trans h)]

/-- Monotone convergence of finite-volume partition functions under downward truncation:
`lim_{n → ∞} Ξ_Λ(z^{(n)}) = Ξ_Λ(z)`. -/
theorem partitionFn_trunc_tendsto (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    Tendsto (fun n : ℤ ↦ partitionFn (truncActivity z n) Λ) atTop (𝓝 (partitionFn z Λ)) := by
  have hmono : Monotone fun n : ℤ ↦ partitionFn (truncActivity z n) Λ := fun m n hmn ↦
    partitionFn_mono_activity Λ fun B _ ↦ truncActivity_mono z hmn B
  have hsup : ⨆ n : ℤ, partitionFn (truncActivity z n) Λ = partitionFn z Λ := by
    refine le_antisymm
      (iSup_le fun n ↦ partitionFn_mono_activity Λ fun B _ ↦ truncActivity_le z n B) ?_
    rw [partitionFn_def, tsum_eq_iSup_sum]; refine iSup_le fun T ↦ ?_
    let n : ℤ := ((T.biUnion Subtype.val).sup fun B ↦ (-B.scale).toNat : ℕ)
    have hsum : ∑ ℬ ∈ T, ∏ B ∈ ℬ.1, (z B : ℝ≥0∞) =
        ∑ ℬ ∈ T, ∏ B ∈ ℬ.1, (truncActivity z n B : ℝ≥0∞) :=
      Finset.sum_congr rfl fun ℬ hℬ ↦ Finset.prod_congr rfl fun B hB ↦ by
        have hle := Finset.le_sup (f := fun B : HierCube d ↦ (-B.scale).toNat)
          (Finset.mem_biUnion.2 ⟨ℬ, hℬ, hB⟩)
        rw [truncActivity_of_le z (by omega)]
    rw [hsum]; exact le_iSup_of_le n (by rw [partitionFn_def]; exact sum_le_tsum T)
  rw [← hsup]; exact tendsto_atTop_iSup hmono

private def shiftCube (B₁ B₂ A : HierCube d) : HierCube d :=
  ⟨A.scale, fun i ↦
    2 ^ (B₁.scale - A.scale).toNat * B₂.coord i + A.coord i % 2 ^ (B₁.scale - A.scale).toNat⟩

private lemma shiftCube_le (B₁ B₂ A : HierCube d) (hs : B₁.scale = B₂.scale) (hA : A ≤ B₁) :
    shiftCube B₁ B₂ A ≤ B₂ := by
  rw [le_iff_scale_div]; refine ⟨(scale_le_of_le hA).trans hs.le, fun i ↦ ?_⟩
  simp only [shiftCube, ← hs]
  rw [Nat.mul_add_div (pow_pos two_pos _), Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos two_pos _)),
    add_zero]

private lemma shiftCube_inv (B₁ B₂ A : HierCube d) (hs : B₁.scale = B₂.scale) (hA : A ≤ B₁) :
    shiftCube B₂ B₁ (shiftCube B₁ B₂ A) = A := by
  ext i; · rfl
  simp only [shiftCube, ← hs]
  rw [Nat.mul_add_mod, Nat.mod_mod, ← (le_iff_scale_div.1 hA).2 i, Nat.div_add_mod]

private lemma shiftCube_mono (B₁ B₂ A A' : HierCube d) (hs : B₁.scale = B₂.scale)
    (hA' : A' ≤ B₁) (hle : A ≤ A') : shiftCube B₁ B₂ A ≤ shiftCube B₁ B₂ A' := by
  have hs1 := scale_le_of_le hle; have hs2 := scale_le_of_le hA'
  rw [le_iff_scale_div]; refine ⟨hs1, fun i ↦ ?_⟩; simp only [shiftCube]
  rw [show (B₁.scale - A.scale).toNat = (A'.scale - A.scale).toNat + (B₁.scale - A'.scale).toNat by
    omega, pow_add, mul_assoc, Nat.mul_add_div (pow_pos two_pos _), Nat.mod_mul_right_div_self,
    (le_iff_scale_div.1 hle).2 i]

private lemma shiftCube_config_valid {B B' : HierCube d} (hs : B.scale = B'.scale)
    (ℬ : CfgSub (blocksBelow B)) :
    ((ℬ.1.image (shiftCube B B') : Finset (HierCube d)) : Set (HierCube d)) ⊆ blocksBelow B' ∧
      IsNonOverlap ((ℬ.1.image (shiftCube B B') : Finset (HierCube d)) : Set (HierCube d)) := by
  classical
  refine ⟨fun A' hA' ↦ ?_, isNonOverlap_iff.2 fun A₁' hA₁' A₂' hA₂' hne ↦ ?_⟩
  · rcases Finset.mem_image.1 (Finset.mem_coe.1 hA') with ⟨A, hA, rfl⟩
    exact mem_blocksBelow.2 (shiftCube_le B B' A hs (mem_blocksBelow.1 (ℬ.2.1 hA)))
  · rcases Finset.mem_image.1 (Finset.mem_coe.1 hA₁') with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hA₂') with ⟨A₂, hA₂, rfl⟩
    have hdisj := (isNonOverlap_iff.1 ℬ.2.2) _ hA₁ _ hA₂ (fun h ↦ hne (congrArg _ h))
    have hpull {X Y : HierCube d} (hX : X ∈ ℬ.1) (hY : Y ∈ ℬ.1)
        (hle : shiftCube B B' X ≤ shiftCube B B' Y) : X ≤ Y := by
      have h1 := shiftCube_mono B' B _ _ hs.symm
        (shiftCube_le B B' Y hs (mem_blocksBelow.1 (ℬ.2.1 hY))) hle
      rwa [shiftCube_inv B B' X hs (mem_blocksBelow.1 (ℬ.2.1 hX)),
        shiftCube_inv B B' Y hs (mem_blocksBelow.1 (ℬ.2.1 hY))] at h1
    by_contra hnd; rcases not_disjoint_iff_comparable.1 hnd with h12 | h21
    · exact not_disjoint_iff_comparable.2 (Or.inl (hpull hA₁ hA₂ h12)) hdisj
    · exact not_disjoint_iff_comparable.2 (Or.inr (hpull hA₂ hA₁ h21)) hdisj

/-- Scale-invariance of the partition function for homogeneous activities. -/
theorem partitionFn_hom_eq {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z) {B B' : HierCube d}
    (hs : B.scale = B'.scale) : partitionFn z B = partitionFn z B' := by
  classical
  let mapCfg {C₁ C₂ : HierCube d} (h : C₁.scale = C₂.scale) (ℬ : CfgSub (blocksBelow C₁)) :
      CfgSub (blocksBelow C₂) := ⟨ℬ.1.image (shiftCube C₁ C₂), shiftCube_config_valid h ℬ⟩
  have hinv {C₁ C₂ : HierCube d} (h : C₁.scale = C₂.scale) (ℬ : CfgSub (blocksBelow C₁)) :
      mapCfg h.symm (mapCfg h ℬ) = ℬ := Subtype.ext <| Finset.ext fun A ↦ by
    simp only [mapCfg, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨A₁, hA₁, rfl⟩, hA⟩ ↦ by
      rw [shiftCube_inv C₁ C₂ A₁ h (mem_blocksBelow.1 (ℬ.2.1 hA₁))] at hA; exact hA ▸ hA₁,
      fun hA ↦ ⟨shiftCube C₁ C₂ A, ⟨A, hA, rfl⟩,
        shiftCube_inv C₁ C₂ A h (mem_blocksBelow.1 (ℬ.2.1 hA))⟩⟩
  rw [partitionFn_def, partitionFn_def,
    ← Equiv.tsum_eq (⟨mapCfg hs, mapCfg hs.symm, hinv hs, hinv hs.symm⟩ :
      CfgSub (blocksBelow B) ≃ CfgSub (blocksBelow B'))]
  refine tsum_congr fun ℬ ↦ ?_
  have hinj : Set.InjOn (shiftCube B B') (ℬ.1 : Set (HierCube d)) := fun A₁ h₁ A₂ h₂ heq ↦ by
    rw [← shiftCube_inv B B' A₁ hs (mem_blocksBelow.1 (ℬ.2.1 h₁)),
      ← shiftCube_inv B B' A₂ hs (mem_blocksBelow.1 (ℬ.2.1 h₂)), heq]
  change ∏ A ∈ ℬ.1, (z A : ℝ≥0∞) = ∏ A' ∈ ℬ.1.image (shiftCube B B'), (z A' : ℝ≥0∞)
  rw [Finset.prod_image hinj]
  exact Finset.prod_congr rfl fun _ _ ↦ congrArg ENNReal.ofNNReal (hz rfl)

private lemma ennreal_finset_prod_tsum {ι : Type*} (s : Finset ι) (κ : ι → Type*)
    (f : (i : ι) → κ i → ℝ≥0∞) :
    ∏ i ∈ s, ∑' x : κ i, f i x = ∑' g : ((i : s) → κ i.1), ∏ i : s, f i.1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod' (f := fun p : κ a × ((i : s) → κ i.1) ↦ f a p.1 * ∏ i : s, f i.1 (p.2 i))]
    have hne : ∀ i : s, i.1 ≠ a := fun i h ↦ ha (h ▸ i.2)
    let e : κ a × ((i : s) → κ i.1) ≃ ((i : (insert a s : Finset ι)) → κ i.1) :=
      ⟨fun ⟨x, g⟩ ⟨i, hi⟩ ↦
          if h : i = a then h ▸ x else g ⟨i, (Finset.mem_insert.1 hi).resolve_left h⟩,
        fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩, fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
        fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [hne i]),
        fun g ↦ funext fun ⟨i, hi⟩ ↦ by dsimp; by_cases h : i = a <;> simp [h]; subst h; rfl⟩
    let e' : Unit ⊕ s ≃ (insert a s : Finset ι) :=
      ⟨Sum.elim (fun _ ↦ ⟨a, Finset.mem_insert_self a s⟩)
          (fun i ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
        fun i ↦ if h : i.1 = a then Sum.inl ()
          else Sum.inr ⟨i.1, (Finset.mem_insert.1 i.2).resolve_left h⟩,
        fun | Sum.inl () => by simp | Sum.inr i => by simp [hne i],
        fun ⟨i, hi⟩ ↦ by dsimp; by_cases h : i = a <;> simp [h]⟩
    rw [← Equiv.tsum_eq e]; refine tsum_congr fun ⟨x, g⟩ ↦ ?_
    rw [← Equiv.prod_comp e' (fun i ↦ f i.1 (e (x, g) i))]
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr, e', e,
      Equiv.coe_fn_mk]
    exact congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun i _ ↦ by simp [hne i])

/-- The product of partition functions over cubes with pairwise disjoint subcube cones equals
the sum of configuration weights over finite non-overlapping configurations in the union. -/
theorem prod_partitionFn_eq_tsum_biUnion {ι : Type*} (S : Finset ι) (M : ι → HierCube d)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun i ↦ blocksBelow (M i)))
    (z : HierCube d → ℝ≥0) :
    ∏ i ∈ S, partitionFn z (M i) =
      ∑' ℬ : {ℬ : Finset (HierCube d) //
          (ℬ : Set (HierCube d)) ⊆ (⋃ i ∈ S, blocksBelow (M i)) ∧
            IsNonOverlap (ℬ : Set (HierCube d))},
        ∏ B ∈ ℬ.1, (z B : ℝ≥0∞) := by
  classical
  have hprod_tsum : ∏ i ∈ S, partitionFn z (M i) =
      ∑' g : ((i : S) → CfgSub (blocksBelow (M i.1))), ∏ i : S, ∏ B ∈ (g i).1, (z B : ℝ≥0∞) := by
    simp_rw [partitionFn_def]
    exact ennreal_finset_prod_tsum S (fun i ↦ CfgSub (blocksBelow (M i)))
      (fun _ ℬ ↦ ∏ B ∈ ℬ.1, (z B : ℝ≥0∞))
  have hdisj_elem (g : (i : S) → CfgSub (blocksBelow (M i.1))) {i₁ i₂ : S} {B : HierCube d}
      (h₁ : B ∈ (g i₁).1) (h₂ : B ≤ M i₂.1) : i₁ = i₂ := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj i₁.2 i₂.2 fun h ↦ hne (Subtype.ext h))
      ((g i₁).2.1 h₁) (mem_blocksBelow.2 h₂)
  let F (g : (i : S) → CfgSub (blocksBelow (M i.1))) : CfgSub (⋃ i ∈ S, blocksBelow (M i)) :=
    ⟨S.attach.biUnion (fun i ↦ (g i).1),
      fun _ hB ↦ by rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hB) with ⟨i, _, hBi⟩
                    exact Set.mem_biUnion i.2 ((g i).2.1 hBi),
      isNonOverlap_iff.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
        rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hB₁) with ⟨i₁, _, h₁⟩
        rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hB₂) with ⟨i₂, _, h₂⟩
        by_cases hi : i₁ = i₂
        · subst hi; exact (isNonOverlap_iff.1 (g i₁).2.2) _ h₁ _ h₂ hne
        · have hdi := hdisj i₁.2 i₂.2 fun h ↦ hi (Subtype.ext h)
          by_contra hnd; rcases not_disjoint_iff_comparable.1 hnd with h12 | h21
          · exact Set.disjoint_left.1 hdi ((g i₁).2.1 h₁)
              (mem_blocksBelow.2 (h12.trans (mem_blocksBelow.1 ((g i₂).2.1 h₂))))
          · exact Set.disjoint_left.1 hdi
              (mem_blocksBelow.2 (h21.trans (mem_blocksBelow.1 ((g i₁).2.1 h₁)))) ((g i₂).2.1 h₂)⟩
  let G (ℬ : CfgSub (⋃ i ∈ S, blocksBelow (M i))) (i : S) : CfgSub (blocksBelow (M i.1)) :=
    ⟨ℬ.1.filter (· ≤ M i.1), fun _ h ↦ mem_blocksBelow.2 (Finset.mem_filter.1 h).2,
      isNonOverlap_subset (fun _ h ↦ (Finset.mem_filter.1 h).1) ℬ.2.2⟩
  let e : ((i : S) → CfgSub (blocksBelow (M i.1))) ≃ CfgSub (⋃ i ∈ S, blocksBelow (M i)) :=
    ⟨F, G,
      fun g ↦ funext fun i ↦ Subtype.ext <| Finset.ext fun B ↦ by
        simp only [G, F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and]
        exact ⟨fun ⟨⟨i', hBi'⟩, hBM⟩ ↦ hdisj_elem g hBi' hBM ▸ hBi',
          fun hBi ↦ ⟨⟨i, hBi⟩, mem_blocksBelow.1 ((g i).2.1 hBi)⟩⟩,
      fun ℬ ↦ Subtype.ext <| Finset.ext fun B ↦ by
        simp only [F, G, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, hB, _⟩ ↦ hB, fun hB ↦ by
          obtain ⟨i, hiS, hBM⟩ := Set.mem_iUnion₂.1 (ℬ.2.1 hB)
          exact ⟨⟨i, hiS⟩, hB, mem_blocksBelow.1 hBM⟩⟩⟩
  rw [hprod_tsum, ← Equiv.tsum_eq e]; refine tsum_congr fun g ↦ ?_
  change ∏ i : S, ∏ B ∈ (g i).1, (z B : ℝ≥0∞) =
    ∏ B ∈ S.attach.biUnion (fun i ↦ (g i).1), (z B : ℝ≥0∞)
  exact (Finset.prod_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.2 fun B h₁ h₂ ↦
    hne (hdisj_elem g h₁ (mem_blocksBelow.1 ((g i₂).2.1 h₂)))).symm

/-- Recurrence relation for the partition function:
`Ξ_Λ(z) = z(Λ) + ∏_{C ∈ Λ.children} Ξ_C(z)`. -/
theorem partitionFn_recurrence (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    partitionFn z Λ = (z Λ : ℝ≥0∞) + ∏ C ∈ Λ.children, partitionFn z C := by
  classical
  have hdisj : (Λ.children : Set (HierCube d)).PairwiseDisjoint blocksBelow :=
    fun C₁ hC₁ C₂ hC₂ hne ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦
      not_disjoint_iff_comparable.2 (comparable_of_le (mem_blocksBelow.1 h₁) (mem_blocksBelow.1 h₂))
        (Λ.children_pairwiseDisjoint hC₁ hC₂ hne)
  rw [prod_partitionFn_eq_tsum_biUnion Λ.children (fun C ↦ C) hdisj z]
  let SubCfg := CfgSub (⋃ C ∈ Λ.children, blocksBelow C)
  let F : Option SubCfg → CfgSub (blocksBelow Λ) := fun x ↦
    Option.elim x ⟨{Λ}, by simp, by simpa using isNonOverlap_singleton Λ⟩
      (fun ℬ ↦ ⟨ℬ.1, ℬ.2.1.trans (Set.iUnion₂_subset fun C hC _ hB ↦
        mem_blocksBelow.2 ((mem_blocksBelow.1 hB).trans
          ((HierCube.mem_children.1 hC) ▸ C.le_parent))), ℬ.2.2⟩)
  let G : CfgSub (blocksBelow Λ) → Option SubCfg := fun ℬ ↦
    if h : Λ ∈ ℬ.1 then none
    else some ⟨ℬ.1, fun B hB ↦ by
      obtain ⟨C, ⟨hC, hBC⟩, _⟩ := HierCube.existsUnique_mem_children_ge_of_lt
        (lt_of_le_of_ne (mem_blocksBelow.1 (ℬ.2.1 hB)) fun heq ↦ h (heq ▸ hB))
      exact Set.mem_biUnion hC (mem_blocksBelow.2 hBC), ℬ.2.2⟩
  let e : Option SubCfg ≃ CfgSub (blocksBelow Λ) :=
    ⟨F, G,
      fun x ↦ by
        rcases x with _ | ℬ; · simp [F, G]
        have hnot : Λ ∉ ℬ.1 := fun hmem ↦ by
          obtain ⟨C, hC, hΛC⟩ := Set.mem_iUnion₂.1 (ℬ.2.1 hmem)
          exact lt_irrefl Λ
            ((mem_blocksBelow.1 hΛC).trans_lt ((HierCube.mem_children.1 hC) ▸ C.lt_parent))
        simp [F, G, hnot],
      fun ℬ ↦ by
        by_cases h : Λ ∈ ℬ.1
        · simp only [G, dite_true, h, F, Option.elim_none]; apply Subtype.ext; ext B
          simp only [Finset.mem_singleton]
          refine ⟨fun hB ↦ hB ▸ h, fun hB ↦ ?_⟩; by_contra hne
          exact not_disjoint_iff_comparable.2 (Or.inl (mem_blocksBelow.1 (ℬ.2.1 hB)))
            ((isNonOverlap_iff.1 ℬ.2.2) _ hB _ h hne)
        · simp only [G, dite_false, h]; rfl⟩
  rw [partitionFn_def, ← Equiv.tsum_eq e]; dsimp only [e, Equiv.coe_fn_mk]
  rw [tsum_option_eq (fun x ↦ ∏ B ∈ (F x).1, (z B : ℝ≥0∞))]; simp [F]; rfl

/-- When `z` vanishes on cubes below `Λ` of scale `< -n`, `partitionFn z Λ` reduces to the sum
over finite non-overlapping subsets of `truncBlocksBelow Λ (-n)`. -/
theorem partitionFn_eq_sum_truncBlocksBelow (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ)
    (hz : ∀ B ≤ Λ, B.scale < -n → z B = 0) :
    partitionFn z Λ =
      ∑' ℬ : {ℬ : Finset (HierCube d) //
          ℬ ⊆ truncBlocksBelow Λ (-n) ∧ IsNonOverlap (ℬ : Set (HierCube d))},
        ∏ B ∈ ℬ.1, (z B : ℝ≥0∞) := by
  let emb : {ℬ : Finset (HierCube d) //
      ℬ ⊆ truncBlocksBelow Λ (-n) ∧ IsNonOverlap (ℬ : Set (HierCube d))} →
      CfgSub (blocksBelow Λ) :=
    fun ℬ ↦ ⟨ℬ.1, fun B hB ↦ mem_blocksBelow.2 (mem_truncBlocksBelow.1 (ℬ.2.1 hB)).1, ℬ.2.2⟩
  refine partitionFn_def z Λ ▸ tsum_eq_tsum_of_injective_support
    (emb := emb) (fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1) h)) fun ℬ hnot ↦ ?_
  have hmem : ∃ B ∈ ℬ.1, B.scale < -n := by
    by_contra hno; push Not at hno
    exact hnot ⟨⟨ℬ.1, fun B hB ↦
      mem_truncBlocksBelow.2 ⟨mem_blocksBelow.1 (ℬ.2.1 hB), hno B hB⟩, ℬ.2.2⟩, rfl⟩
  rcases hmem with ⟨B, hB, hlt⟩
  exact Finset.prod_eq_zero hB (by simp [hz B (mem_blocksBelow.1 (ℬ.2.1 hB)) hlt])

/-- If `z` vanishes on all cubes below `Λ`, then `partitionFn z Λ = 1`. -/
theorem partitionFn_eq_one_of_forall_eq_zero (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (hz : ∀ B ≤ Λ, z B = 0) : partitionFn z Λ = 1 :=
  le_antisymm ((partitionFn_le_tprod_one_add z Λ).trans_eq <| by
    simp_rw [show ∀ B : blocksBelow Λ, z B.1 = 0 from fun B ↦ hz B.1 (mem_blocksBelow.1 B.2)]
    simp) (one_le_partitionFn z Λ)

/-- Partition functions of downward-truncated activities are finite. -/
theorem partitionFn_trunc_lt_top (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ) :
    partitionFn (truncActivity z n) Λ < ⊤ := by
  classical
  exact (partitionFn_lt_top_iff_summable _ Λ).2 <|
    summable_of_ne_finset_zero (s := (truncBlocksBelow Λ (-n)).subtype (· ∈ blocksBelow Λ))
      fun B hB ↦ truncActivity_of_lt z <| by
        by_contra hle; exact hB (Finset.mem_subtype.2 (mem_truncBlocksBelow.2
          ⟨mem_blocksBelow.1 B.2, not_lt.1 hle⟩))

/-- Partition functions of two-sidedly truncated activities are finite. -/
theorem partitionFn_restrictTrunc_lt_top (z : HierCube d → ℝ≥0) (Λ B : HierCube d) (n : ℤ) :
    partitionFn (restrictTruncActivity z Λ n) B < ⊤ :=
  (restrictTruncActivity_eq_trunc_restrict z Λ n).symm ▸
    partitionFn_trunc_lt_top (restrictActivity z Λ) B n

end PartitionFunction

end Papers.arxiv_2406_06249
