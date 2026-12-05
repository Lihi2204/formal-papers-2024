module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation

import PaperLib.Analysis.Normed.JamesNormAttainment
import TauCeti.Analysis.Convex.Join
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James

/-!
# Rolewicz Drop Property, Approximative Compactness, and Best Approximations

Appendix B (`main.tex` lines 2519--2546) of `arXiv:2411.09430`: the Rolewicz drop (`drop`), the
drop property (`HasDropProperty`), approximative compactness (`IsApproximativelyCompactSet`,
`IsApproximativelyCompact`), hereditary permanence on closed linear subspaces, links to
`NormedSpace.IsProximinal`, `NormedSpace.IsChebyshev`, and continuity of
`NormedSpace.chebyshevProj`, plus geometric helper lemmas for Theorem B.1.

## Formalization notes

- `main.tex` line 2538 asserts that approximative compactness of a set guarantees existence of a
  best approximation without assuming the set is closed; `IsApproximativelyCompactSet.isProximinal`
  assumes `IsClosed C` (`Set.Ioo (0 : ℝ) 1` satisfies `isApproximativelyCompactSet_Ioo_zero_one`
  while failing `not_isProximinal_Ioo_zero_one`).
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set TopologicalSpace Topology

/-! ### 1. Drops, Drop Property, Approximative Compactness, and Best Approximations -/

section DropAndApproxCompact

section SeminormedDrops
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Rolewicz **drop** `D(x, Ball(X)) = conv({x} ∪ closedBall 0 1)` (`main.tex` L2527). -/
def drop (x : X) : Set X := convexHull ℝ (insert x (Metric.closedBall (0 : X) 1))

@[simp, grind =] theorem drop_def (x : X) :
    drop x = convexHull ℝ (insert x (Metric.closedBall (0 : X) 1)) := by rfl

theorem convex_drop (x : X) : Convex ℝ (drop x) := convex_convexHull ℝ _

theorem self_mem_drop (x : X) : x ∈ drop x := subset_convexHull ℝ _ (Set.mem_insert x _)

theorem closedBall_subset_drop (x : X) : Metric.closedBall (0 : X) 1 ⊆ drop x :=
  (Set.subset_insert x _).trans (subset_convexHull ℝ _)

/-- Explicit convex-combination characterization of `drop x`. -/
theorem mem_drop_iff {x y : X} : y ∈ drop x ↔
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Metric.closedBall (0 : X) 1, y = t • x + (1 - t) • b := by
  rw [drop_def, TauCeti.mem_convexHull_insert, (convex_closedBall (0 : X) 1).convexHull_eq]
  constructor
  · rintro (rfl | ⟨b, hb, a, c, ha, hc, hac, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, by simp, by simp⟩
    · exact ⟨a, ⟨ha, by linarith⟩, b, hb, by rw [show 1 - a = c by linarith]⟩
  · rintro ⟨t, ht, b, hb, rfl⟩
    exact .inr ⟨b, hb, t, 1 - t, ht.1, sub_nonneg.mpr ht.2, add_sub_cancel t 1, rfl⟩

theorem drop_subset_drop_of_mem {x y : X} (hy : y ∈ drop x) : drop y ⊆ drop x :=
  convexHull_min (Set.insert_subset_iff.mpr ⟨hy, closedBall_subset_drop x⟩) (convex_drop x)

theorem norm_le_of_mem_drop {x y : X} (hy : y ∈ drop x) : ‖y‖ ≤ max ‖x‖ 1 := by
  obtain ⟨t, ht, b, hb, rfl⟩ := mem_drop_iff.mp hy
  rw [mem_closedBall_zero_iff] at hb
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [ht.1, ht.2, le_max_left ‖x‖ 1, le_max_right ‖x‖ 1]

end SeminormedDrops

theorem isClosed_drop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    IsClosed (drop x) := by
  refine IsSeqClosed.isClosed fun y z hy hz ↦ ?_
  choose t ht b hb hy_eq using fun n ↦ mem_drop_iff.mp (hy n)
  obtain ⟨t₀, ht₀, φ, hφ, ht_lim⟩ := isCompact_Icc.isSeqCompact (fun n ↦ ht n)
  have hy_lim : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 z) := hz.comp hφ.tendsto_atTop
  rcases eq_or_lt_of_le ht₀.2 with rfl | ht₀_lt
  · have hrem : Tendsto (fun k ↦ (1 - t (φ k)) • b (φ k)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (g := fun k ↦ 1 - t (φ k)) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ht (φ k)).2)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr (ht (φ k)).2)
          (mem_closedBall_zero_iff.mp (hb (φ k)))
      · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim
    have hsum : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x) := by
      simpa [← hy_eq] using (ht_lim.smul_const x).add hrem
    exact (tendsto_nhds_unique hy_lim hsum) ▸ self_mem_drop x
  · have h1t_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt
    let b₀ : X := (1 - t₀)⁻¹ • (z - t₀ • x)
    have hb_lim : Tendsto (fun k ↦ b (φ k)) atTop (𝓝 b₀) := by
      have hlim : Tendsto (fun k ↦ (1 - t (φ k))⁻¹ • (y (φ k) - t (φ k) • x)) atTop (𝓝 b₀) :=
        ((tendsto_const_nhds.sub ht_lim).inv₀ h1t_pos.ne').smul
          (hy_lim.sub (ht_lim.smul_const x))
      refine hlim.congr' ((ht_lim.eventually (Iio_mem_nhds ht₀_lt)).mono fun k hk ↦ ?_)
      change t (φ k) < 1 at hk
      rw [hy_eq (φ k), add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hk).ne',
        one_smul]
    refine mem_drop_iff.mpr ⟨t₀, ht₀, b₀, isClosed_closedBall.mem_of_tendsto hb_lim
      (Eventually.of_forall fun k ↦ hb (φ k)), ?_⟩
    dsimp only [b₀]; rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul]; abel

/-- A Banach space `X` has the **drop property** (`main.tex` L2529--2530) if every nonempty
closed set disjoint from `closedBall (0 : X) 1` has a minimal element wrt the drop order. -/
def HasDropProperty (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ C : Set X, C.Nonempty → IsClosed C → Disjoint C (Metric.closedBall (0 : X) 1) →
    ∃ x ∈ C, drop x ∩ C = {x}

@[simp, grind =] theorem hasDropProperty_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : HasDropProperty X ↔
      ∀ C : Set X, C.Nonempty → IsClosed C → Disjoint C (Metric.closedBall (0 : X) 1) →
        ∃ x ∈ C, drop x ∩ C = {x} := by rfl

/-- The drop property passes to closed linear subspaces. -/
theorem hasDropProperty_submodule {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X)) (hX : HasDropProperty X) :
    HasDropProperty S := by
  intro C hC_ne hC_cl hC_disj
  have hC'_cl : IsClosed (Subtype.val '' C : Set X) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ hC_cl
  have hC'_disj : Disjoint (Subtype.val '' C : Set X) (Metric.closedBall (0 : X) 1) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hxB
    exact Set.disjoint_left.mp hC_disj hx (by simpa using hxB)
  obtain ⟨_, ⟨x, hxC, rfl⟩, hx_drop⟩ := hX (Subtype.val '' C) (hC_ne.image _) hC'_cl hC'_disj
  refine ⟨x, hxC,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨self_mem_drop x, hxC⟩, fun y ⟨hy_d, hyC⟩ ↦ ?_⟩⟩
  obtain ⟨t, ht, b, hb, rfl⟩ := mem_drop_iff.mp hy_d
  have hy_in : (t • (x : X) + (1 - t) • (b : X)) ∈ drop (x : X) ∩ (Subtype.val '' C) :=
    ⟨mem_drop_iff.mpr ⟨t, ht, (b : X), by simpa using hb, rfl⟩,
      ⟨t • x + (1 - t) • b, hyC, rfl⟩⟩
  rw [hx_drop, Set.mem_singleton_iff] at hy_in
  exact Subtype.ext hy_in

/-- A subset `C` is **approximatively compact** (`main.tex` L2533--2536) if every minimizing
sequence in `C` has a Cauchy subsequence. -/
def IsApproximativelyCompactSet {X : Type*} [SeminormedAddCommGroup X] (C : Set X) : Prop :=
  C.Nonempty ∧ ∀ (y : X) (x : ℕ → X), (∀ n, x n ∈ C) →
    Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 (Metric.infDist y C)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ)

@[simp, grind =] theorem isApproximativelyCompactSet_iff {X : Type*} [SeminormedAddCommGroup X]
    {C : Set X} : IsApproximativelyCompactSet C ↔ C.Nonempty ∧ ∀ (y : X) (x : ℕ → X),
      (∀ n, x n ∈ C) → Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 (Metric.infDist y C)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ) := by rfl

/-- A Banach space `X` is **approximatively compact** (`main.tex` L2539) if every nonempty
closed convex subset of `X` is approximatively compact. -/
def IsApproximativelyCompact (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ C : Set X, C.Nonempty → IsClosed C → Convex ℝ C → IsApproximativelyCompactSet C

@[simp, grind =] theorem isApproximativelyCompact_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] : IsApproximativelyCompact X ↔
      ∀ C : Set X, C.Nonempty → IsClosed C → Convex ℝ C → IsApproximativelyCompactSet C := by rfl

/-- Approximative compactness passes to closed linear subspaces. -/
theorem isApproximativelyCompact_submodule {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) (hS : IsClosed (S : Set X)) (hX : IsApproximativelyCompact X) :
    IsApproximativelyCompact S := by
  intro C hC_ne hC_cl hC_cv
  refine ⟨hC_ne, fun y x hx hlim ↦ ?_⟩
  have hinf : Metric.infDist (y : X) (Subtype.val '' C) = Metric.infDist y C :=
    le_antisymm
      ((Metric.le_infDist hC_ne).mpr fun z hz ↦
        Metric.infDist_le_dist_of_mem (s := Subtype.val '' C) ⟨z, hz, rfl⟩)
      ((Metric.le_infDist (hC_ne.image Subtype.val)).mpr fun _ ⟨z, hz, hzx⟩ ↦
        hzx ▸ Metric.infDist_le_dist_of_mem (s := C) hz)
  have hC'_cl : IsClosed (Subtype.val '' C : Set X) :=
    hS.isClosedEmbedding_subtypeVal.isClosedMap _ hC_cl
  have hAC' := hX (Subtype.val '' C) (hC_ne.image _) hC'_cl (hC_cv.linear_image S.subtype)
  obtain ⟨φ, hφ, hcauchy⟩ := hAC'.2 (y : X) (fun n ↦ (x n : X))
    (fun n ↦ ⟨x n, hx n, rfl⟩) (hinf ▸ hlim)
  exact ⟨φ, hφ, Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hcauchy ε hε⟩

/-- Any **closed** approximatively compact set in a complete normed space is proximinal. -/
theorem IsApproximativelyCompactSet.isProximinal {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {C : Set X} (hC : IsClosed C) (hAC : IsApproximativelyCompactSet C) :
    NormedSpace.IsProximinal C := by
  rw [NormedSpace.isProximinal_iff]; intro y
  have hseq : ∀ n : ℕ, ∃ x ∈ C, dist y x < Metric.infDist y C + 1 / (n + 1 : ℝ) := fun n ↦
    (Metric.infDist_lt_iff hAC.1).mp (lt_add_of_pos_right _ (by positivity))
  choose x hx_mem hx_dist using hseq
  have hupper : Tendsto (fun n : ℕ ↦ Metric.infDist y C + 1 / (n + 1 : ℝ)) atTop
      (𝓝 (Metric.infDist y C)) := by
    simpa using (tendsto_const_nhds (x := Metric.infDist y C)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n ↦ ‖y - x n‖) atTop (𝓝 (Metric.infDist y C)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hx_mem n))
      (fun n ↦ by simpa [dist_eq_norm] using (hx_dist n).le)
  obtain ⟨φ, hφ, hcauchy⟩ := hAC.2 y x hx_mem hlim
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, hC.mem_of_tendsto hz (Eventually.of_forall fun k ↦ hx_mem (φ k)), ?_⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.dist hz)
    ((hlim.comp hφ.tendsto_atTop).congr fun k ↦ (dist_eq_norm y (x (φ k))).symm)

/-- In a complete normed space, the Chebyshev projection onto an approximatively compact Chebyshev
set is continuous (`main.tex` L2540--2542). -/
theorem continuous_chebyshevProj_of_isApproximativelyCompactSet {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {C : Set X} (hAC : IsApproximativelyCompactSet C)
    (hCheb : NormedSpace.IsChebyshev C) : Continuous (NormedSpace.chebyshevProj hCheb) := by
  refine continuous_iff_seqContinuous.mpr fun y y₀ hy ↦ Filter.tendsto_of_subseq_tendsto
    fun ns hns ↦ ?_
  let P := NormedSpace.chebyshevProj hCheb
  let u : ℕ → X := fun k ↦ P (y (ns k))
  have hu_mem : ∀ k, u k ∈ C := fun k ↦ NormedSpace.chebyshevProj_mem hCheb _
  have hupper : Tendsto (fun k ↦ Metric.infDist y₀ C + 2 * dist (y (ns k)) y₀) atTop
      (𝓝 (Metric.infDist y₀ C)) := by
    have h0 : Tendsto (fun k ↦ 2 * dist (y (ns k)) y₀) atTop (𝓝 0) := by
      simpa using ((hy.comp hns).dist (tendsto_const_nhds (x := y₀))).const_mul (2 : ℝ)
    simpa using (tendsto_const_nhds (x := Metric.infDist y₀ C)).add h0
  have hu_dist : Tendsto (fun k ↦ ‖y₀ - u k‖) atTop (𝓝 (Metric.infDist y₀ C)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hu_mem k))
      fun k ↦ ?_
    rw [← dist_eq_norm]
    have h1 := NormedSpace.dist_chebyshevProj_eq_infDist hCheb (y (ns k))
    have h2 : Metric.infDist (y (ns k)) C ≤ dist (y (ns k)) (P y₀) :=
      Metric.infDist_le_dist_of_mem (NormedSpace.chebyshevProj_mem hCheb y₀)
    have h3 := NormedSpace.dist_chebyshevProj_eq_infDist hCheb y₀
    linarith [dist_triangle y₀ (y (ns k)) (u k), dist_triangle (y (ns k)) y₀ (P y₀),
      dist_comm y₀ (y (ns k))]
  obtain ⟨φ, hφ, hcauchy⟩ := hAC.2 y₀ u hu_mem hu_dist
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z ∈ C :=
    hCheb.isClosed.mem_of_tendsto hz (Eventually.of_forall fun k ↦ hu_mem (φ k))
  have hz_dist : dist y₀ z = Metric.infDist y₀ C := tendsto_nhds_unique (tendsto_const_nhds.dist hz)
    ((hu_dist.comp hφ.tendsto_atTop).congr fun k ↦ (dist_eq_norm y₀ (u (φ k))).symm)
  have hzeq : z = P y₀ := (NormedSpace.eq_chebyshevProj_iff hCheb).mpr ⟨hz_mem, hz_dist⟩
  exact ⟨φ, by simpa [Function.comp_def, u, P, ← hzeq] using hz⟩

theorem IsApproximativelyCompact.isProximinal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hX : IsApproximativelyCompact X) {C : Set X} (hne : C.Nonempty)
    (hcl : IsClosed C) (hcv : Convex ℝ C) : NormedSpace.IsProximinal C :=
  (hX C hne hcl hcv).isProximinal hcl

theorem IsApproximativelyCompact.isChebyshev {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [StrictConvexSpace ℝ X] (hX : IsApproximativelyCompact X) {C : Set X}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) : NormedSpace.IsChebyshev C :=
  (NormedSpace.isChebyshev_iff_isProximinal_of_convex hcv).mpr (hX.isProximinal hne hcl hcv)

theorem IsApproximativelyCompact.continuous_chebyshevProj {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [StrictConvexSpace ℝ X] (hX : IsApproximativelyCompact X)
    {C : Set X} (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    Continuous (NormedSpace.chebyshevProj (hX.isChebyshev hne hcl hcv)) :=
  continuous_chebyshevProj_of_isApproximativelyCompactSet (hX C hne hcl hcv)
    (hX.isChebyshev hne hcl hcv)

/-- Counterexample to the omission of closedness in `main.tex` line 2538: `(0, 1) ⊆ ℝ` is
approximatively compact but fails to be proximinal. -/
theorem isApproximativelyCompactSet_Ioo_zero_one :
    IsApproximativelyCompactSet (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, fun _ x hx _ ↦ ?_⟩
  obtain ⟨_, _, φ, hφ, hconv⟩ :=
    isCompact_Icc.isSeqCompact (fun n ↦ Set.Ioo_subset_Icc_self (hx n))
  exact ⟨φ, hφ, hconv.cauchySeq⟩

theorem not_isProximinal_Ioo_zero_one : ¬ NormedSpace.IsProximinal (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have hmem : ∀ n : ℕ, (1 / (n + 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hlim : Tendsto (fun n : ℕ ↦ (1 / (n + 2 : ℝ))) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp only [Function.comp_def]; push_cast; ring_nf
  linarith [(h.isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem)).1]

end DropAndApproxCompact

/-! ### 2. Geometric and Subsequence Helpers for Theorem B.1 -/

section Helpers

private lemma extract_subseq_nat {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose step hge hp using h
  let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hge (φ k + 1),
    fun k ↦ by cases k with | zero => exact hp 0 | succ k => exact hp (φ k + 1)⟩

private lemma exists_strictMono_or_const_subseq (m : ℕ → ℕ) :
    (∃ i : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, m (φ k) = i) ∨
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (m ∘ φ)) := by
  by_cases hbdd : BddAbove (Set.range m)
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber
      (fun n : ℕ ↦ (⟨m n, Nat.lt_succ_of_le (hM ⟨n, rfl⟩)⟩ : Fin (M + 1)))
    obtain ⟨φ, hφ, hφ_eq⟩ := extract_subseq_nat fun N ↦ by
      obtain ⟨n, hn, hgt⟩ := (Set.infinite_coe_iff.mp hi).exists_gt N
      exact ⟨n, hgt.le, congrArg Fin.val hn⟩
    exact .inl ⟨i.1, φ, hφ, hφ_eq⟩
  · rw [not_bddAbove_iff] at hbdd
    have hex : ∀ p : ℕ × ℕ, ∃ k, p.1 ≤ k ∧ p.2 < m k := fun p ↦ by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hbdd (max p.2 ((Finset.range p.1).sup m))
      have hkp : p.1 ≤ k := by
        by_contra! hlt
        exact hk.not_ge ((Finset.le_sup (Finset.mem_range.mpr hlt)).trans (le_max_right _ _))
      exact ⟨k, hkp, (le_max_left _ _).trans_lt hk⟩
    choose step hstep_ge hstep_lt using hex
    let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ step (prev + 1, m prev)
    exact .inr ⟨φ,
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep_ge (φ k + 1, m (φ k))),
      strictMono_nat_of_lt_succ fun k ↦ hstep_lt (φ k + 1, m (φ k))⟩

theorem isClosed_range_of_no_subseq_limit {V : Type*} [TopologicalSpace V] [T2Space V]
    [FirstCountableTopology V] {w : ℕ → V}
    (hno : ∀ z : V, ∀ ψ : ℕ → ℕ, StrictMono ψ → ¬ Tendsto (fun k ↦ w (ψ k)) atTop (𝓝 z)) :
    IsClosed (Set.range w) :=
  IsSeqClosed.isClosed fun y z hy hz ↦ by
    choose m hm using hy
    rcases exists_strictMono_or_const_subseq m with ⟨i, ψ, hψ, hψ_eq⟩ | ⟨ψ, hψ, hψ_mono⟩
    · have hconst : Tendsto (fun k ↦ y (ψ k)) atTop (𝓝 (w i)) :=
        tendsto_const_nhds.congr fun k ↦ by rw [← hm (ψ k), hψ_eq k]
      exact (tendsto_nhds_unique (hz.comp hψ.tendsto_atTop) hconst) ▸ ⟨i, rfl⟩
    · exact False.elim (hno z (m ∘ ψ) hψ_mono
        ((hz.comp hψ.tendsto_atTop).congr fun k ↦ (hm (ψ k)).symm))

theorem exists_closedBall_apply_gt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : StrongDual ℝ V} (hf : ‖f‖ = 1) {r : ℝ} (hr : r < 1) :
    ∃ u : V, ‖u‖ ≤ 1 ∧ r < f u := by
  by_contra hnone; push Not at hnone
  have hop : ‖f‖ ≤ max r 0 := ContinuousLinearMap.opNorm_le_bound' f (le_max_right _ _)
    fun v hv0 ↦ by
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hv0.symm
      let v' : V := ‖v‖⁻¹ • v
      have hv'1 : ‖v'‖ ≤ 1 := by
        dsimp [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hpos := (hnone v' hv'1).trans (le_max_left r 0)
      have hneg := (hnone (-v') (by simpa using hv'1)).trans (le_max_left r 0)
      have habs : |f v'| ≤ max r 0 := abs_le.mpr ⟨by simpa using neg_le_neg hneg, hpos⟩
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_le_iff₀ hv_pos, mul_comm] at habs
      simpa [Real.norm_eq_abs] using habs
  rw [hf] at hop
  exact hr.not_ge (by rcases max_cases r 0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)

theorem exists_nonAttaining_unit_dual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (hnot : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    ∃ (S : Submodule ℝ X), IsClosed (S : Set X) ∧
      ∃ g' : StrongDual ℝ S, ‖g'‖ = 1 ∧ ∀ z ∈ Metric.closedBall (0 : S) 1, |g' z| < 1 := by
  obtain ⟨S, hS_cl, hS_sep, hS_nr⟩ :=
    TauCeti.exists_isClosed_isSeparable_not_surjective_inclusionInDoubleDual hnot
  have _ : CompleteSpace S := hS_cl.completeSpace_coe
  have _ : SeparableSpace S := hS_sep.separableSpace
  have hnot_na : ¬ ∀ g : StrongDual ℝ S, ∃ z ∈ Metric.closedBall (0 : S) 1, ‖g z‖ = ‖g‖ :=
    fun hNA ↦ hS_nr
      (NormedSpace.surjective_inclusionInDoubleDual_of_separableSpace_of_forall_exists_norm_eq_real
        hNA)
  push Not at hnot_na; obtain ⟨g, hg⟩ := hnot_na
  have hg0 : g ≠ 0 := fun h ↦ hg 0 (by simp) (by simp [h])
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hg'_norm : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  refine ⟨S, hS_cl, ‖g‖⁻¹ • g, hg'_norm, fun z hz ↦ ?_⟩
  have hle : |(‖g‖⁻¹ • g) z| ≤ 1 := by
    simpa [Real.norm_eq_abs, hg'_norm] using ((‖g‖⁻¹ • g).le_opNorm z).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))
  refine lt_of_le_of_ne hle fun hEq ↦ hg z hz ?_
  have hEq' : ‖g‖⁻¹ * |g z| = 1 := by
    simpa [abs_mul, abs_of_pos (inv_pos.mpr hg_pos)] using hEq
  have habs : |g z| = ‖g‖ := by
    calc |g z| = ‖g‖ * (‖g‖⁻¹ * |g z|) := by field_simp [hg_pos.ne']
      _ = ‖g‖ := by rw [hEq', mul_one]
  simpa [Real.norm_eq_abs] using habs

theorem le_norm_of_apply_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : StrongDual ℝ V} (hf : ‖f‖ = 1) {z : V} (hz : f z = 1) : 1 ≤ ‖z‖ :=
  (le_of_eq hz.symm).trans ((le_abs_self _).trans ((f.le_opNorm z).trans_eq (by rw [hf, one_mul])))

theorem convex_hyperplane_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : StrongDual ℝ V) : Convex ℝ {z : V | f z = 1} := fun a ha b hb s t _ _ hst ↦ by
  change f (s • a + t • b) = 1
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb]; linarith

end Helpers

end Papers.arxiv_2411_09430
