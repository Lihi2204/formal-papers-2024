module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.AsymptoticNSA

/-!
# Utz's and Schwartzman's Theorems on Asymptotic Points

This module formalizes the minimal-separation-time nonstandard remark and the two classical
existence theorems for asymptotic points from Section 3 (`\ref{rmkExpInfinitesimos}`,
`\ref{thmExistAsymptUtz}`, and Schwartzman's theorem) of Alfonso Artigue, Luis Ferrari, and Jorge
Groisman, *Nonstandard analysis of asymptotic points of expansive systems* (`arXiv:2412.10201`,
CC0 1.0):

1. **Minimal separation times and nonstandard expansivity (`\ref{rmkExpInfinitesimos}`)**:
   `exists_min_abs_dist_gt`, `exists_min_abs_starDist_gt`, `exists_starDist_gt`,
   `isInfiniteInt_of_starInfClose_of_starDist_gt`, and
   `exists_isInfiniteInt_starDist_gt_of_starInfClose_ne`.
2. **Utz's theorem (`\ref{thmExistAsymptUtz}`)**: `exists_asymptotic_of_starInfClose_ne` and
   `exists_asymptotic_pts` (every two-sided expansive homeomorphism on an infinite compact metric
   space admits distinct points `x ≠ y` asymptotic in at least one time direction).
3. **Schwartzman's theorem (1952)**: `finite_of_isPositivelyExpansive_homeomorph` (every compact
   metric space admitting a positively expansive homeomorphism is finite) and
   `exists_stable_and_unstable_pts` (every two-sided expansive homeomorphism on an infinite
   compact metric space admits both a distinct forward asymptotic pair and a distinct backward
   asymptotic pair).

## Main declarations

- `Papers.«arxiv-2412.10201».exists_min_abs_dist_gt`,
  `Papers.«arxiv-2412.10201».exists_min_abs_starDist_gt`,
  `Papers.«arxiv-2412.10201».exists_starDist_gt`,
  `Papers.«arxiv-2412.10201».isInfiniteInt_of_starInfClose_of_starDist_gt`,
  `Papers.«arxiv-2412.10201».exists_isInfiniteInt_starDist_gt_of_starInfClose_ne`.
- `Papers.«arxiv-2412.10201».exists_asymptotic_of_starInfClose_ne`,
  `Papers.«arxiv-2412.10201».exists_asymptotic_pts`.
- `Papers.«arxiv-2412.10201».finite_of_isPositivelyExpansive_homeomorph`,
  `Papers.«arxiv-2412.10201».exists_stable_and_unstable_pts`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §3 Remark `\ref{rmkExpInfinitesimos}` (lines 421–426):
  `exists_min_abs_starDist_gt`, `exists_starDist_gt`,
  `isInfiniteInt_of_starInfClose_of_starDist_gt`,
  `exists_isInfiniteInt_starDist_gt_of_starInfClose_ne`.
- §3 Theorem `\ref{thmExistAsymptUtz}` (lines 428–457):
  `exists_asymptotic_of_starInfClose_ne`, `exists_asymptotic_pts`.
- §3 Schwartzman's theorem (lines 458–462):
  `finite_of_isPositivelyExpansive_homeomorph`, `exists_stable_and_unstable_pts`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric
open scoped Topology

/-! ### 1. Minimal separation times and nonstandard expansivity (`rmkExpInfinitesimos`) -/

section NonstandardExpansivityRemark

/-- For any two distinct points `x ≠ y` under a two-sided expansive homeomorphism with constant
`c`, there exists an integer time `n_min : ℤ` of minimal absolute value at which
`c < dist ((f ^ n_min) x) ((f ^ n_min) y)`. -/
theorem exists_min_abs_dist_gt
    {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) {x y : X} (hxy : x ≠ y) :
    ∃ n_min : ℤ, c < dist ((f ^ n_min) x) ((f ^ n_min) y) ∧
      ∀ n : ℤ, c < dist ((f ^ n) x) ((f ^ n) y) → |n_min| ≤ |n| := by
  classical
  obtain ⟨n₀, hn₀⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp hf).2 hxy
  let P : ℕ → Prop := fun k ↦
    c < dist ((f ^ (k : ℤ)) x) ((f ^ (k : ℤ)) y) ∨
      c < dist ((f ^ (-(k : ℤ))) x) ((f ^ (-(k : ℤ))) y)
  have hex : ∃ k : ℕ, P k := by
    refine ⟨n₀.natAbs, ?_⟩
    rcases Int.natAbs_eq n₀ with h | h
    · left; rwa [← h]
    · right; rwa [show -(n₀.natAbs : ℤ) = n₀ by omega]
  let k_min := Nat.find hex
  have hk_min : P k_min := Nat.find_spec hex
  have hmin_bound : ∀ n : ℤ, c < dist ((f ^ n) x) ((f ^ n) y) → (k_min : ℤ) ≤ |n| := fun n hn ↦ by
    have hP : P n.natAbs := by
      rcases Int.natAbs_eq n with h | h
      · left; rwa [← h]
      · right; rwa [show -(n.natAbs : ℤ) = n by omega]
    have hle : k_min ≤ n.natAbs := Nat.find_min' hex hP
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hle
  rcases hk_min with hpos | hneg
  · exact ⟨(k_min : ℤ), hpos, fun n hn ↦ by
      rw [abs_of_nonneg (Int.natCast_nonneg k_min)]; exact hmin_bound n hn⟩
  · exact ⟨-(k_min : ℤ), hneg, fun n hn ↦ by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k_min)]; exact hmin_bound n hn⟩

private lemma starInt_abs_coe (f : ℕ → ℤ) :
    |(f : StarInt)| = ((fun i ↦ |f i|) : StarInt) := by
  change max (f : StarInt) (-(f : StarInt)) = ((fun i ↦ |f i|) : StarInt)
  exact congrArg Germ.ofFun (funext fun _ ↦ rfl)

/-- Internal transfer of `exists_min_abs_dist_gt` to `StarSpace X`: for any distinct
nonstandard points `x ≠ y`, there exists `n_min : StarInt` of minimal absolute value in `StarInt`
such that `(c : ℝ*) < starDist (starZPow f n_min x) (starZPow f n_min y)`. -/
theorem exists_min_abs_starDist_gt
    {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) {x y : StarSpace X} (hxy : x ≠ y) :
    ∃ n_min : StarInt, (c : ℝ*) < starDist (starZPow f n_min x) (starZPow f n_min y) ∧
      ∀ n : StarInt, (c : ℝ*) < starDist (starZPow f n x) (starZPow f n y) → |n_min| ≤ |n| := by
  classical
  induction x using Germ.inductionOn with | h fx =>
  induction y using Germ.inductionOn with | h fy =>
  have hne : ∀ᶠ i in hyperfilter ℕ, fx i ≠ fy i := by
    rw [ne_eq, Germ.coe_eq] at hxy
    exact Ultrafilter.eventually_not.mpr hxy
  have hex : ∀ i : ℕ, ∃ m : ℤ, fx i ≠ fy i →
      c < dist ((f ^ m) (fx i)) ((f ^ m) (fy i)) ∧
        ∀ n : ℤ, c < dist ((f ^ n) (fx i)) ((f ^ n) (fy i)) → |m| ≤ |n| := fun i ↦ by
    by_cases hi : fx i ≠ fy i
    · obtain ⟨m, hm, hmin⟩ := exists_min_abs_dist_gt hf hi
      exact ⟨m, fun _ ↦ ⟨hm, hmin⟩⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose fn hfn using hex
  refine ⟨(fn : StarInt), ?_, fun n hn ↦ ?_⟩
  · rw [starZPow_coe, starZPow_coe, starDist_coe]
    exact ofSeq_lt_ofSeq.mpr (hne.mono fun i hi ↦ (hfn i hi).1)
  · induction n using Germ.inductionOn with | h gn =>
    rw [starZPow_coe, starZPow_coe, starDist_coe] at hn
    have hn_ev : ∀ᶠ i in hyperfilter ℕ, c < dist ((f ^ gn i) (fx i)) ((f ^ gn i) (fy i)) :=
      ofSeq_lt_ofSeq.mp hn
    rw [starInt_abs_coe, starInt_abs_coe]
    exact Germ.coe_le.mpr ((hne.and hn_ev).mono fun i ⟨hnei, hni⟩ ↦ (hfn i hnei).2 (gn i) hni)

/-- **Nonstandard expansivity on `StarSpace X`**: if `f : X ≃ₜ X` is two-sided expansive
with constant `c`, then for any distinct `x ≠ y` in `StarSpace X`, there exists
`n : StarInt` such that `(c : ℝ*) < starDist (starZPow f n x) (starZPow f n y)`. -/
theorem exists_starDist_gt
    {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) {x y : StarSpace X} (hxy : x ≠ y) :
    ∃ n : StarInt, (c : ℝ*) < starDist (starZPow f n x) (starZPow f n y) :=
  let ⟨n_min, hn_min, _⟩ := exists_min_abs_starDist_gt hf hxy
  ⟨n_min, hn_min⟩

/-- On a compact metric space, if `f` is two-sided expansive with constant `c`, `x` and `y` are
infinitesimally close in `StarSpace X`, and
`(c : ℝ*) < starDist (starZPow f n x) (starZPow f n y)`, then `n` must be infinite. -/
theorem isInfiniteInt_of_starInfClose_of_starDist_gt
    {X : Type*} [MetricSpace X] [CompactSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) {x y : StarSpace X} {n : StarInt}
    (hxy : starInfClose x y)
    (hdist : (c : ℝ*) < starDist (starZPow f n x) (starZPow f n y)) :
    IsInfiniteInt n := by
  by_contra hnot
  obtain ⟨k, rfl⟩ := exists_int_of_not_isInfiniteInt hnot
  have hclose := starInfClose_starZPow_const f k hxy
  have hc_pos : 0 < c := (isTwoSidedExpansiveWith_iff.mp hf).1
  have hlt := starInfClose_iff_forall_lt.mp hclose c hc_pos
  exact (hdist.trans hlt).false

/-- On a compact metric space, if `f` is two-sided expansive with constant `c` and `x ≠ y` are
infinitesimally close in `StarSpace X`, then there exists an infinite nonstandard integer
`n` such that `(c : ℝ*) < starDist (starZPow f n x) (starZPow f n y)`. -/
theorem exists_isInfiniteInt_starDist_gt_of_starInfClose_ne
    {X : Type*} [MetricSpace X] [CompactSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) {x y : StarSpace X} (hne : x ≠ y)
    (hxy : starInfClose x y) :
    ∃ n : StarInt, IsInfiniteInt n ∧ (c : ℝ*) < starDist (starZPow f n x) (starZPow f n y) := by
  obtain ⟨n, hn⟩ := exists_starDist_gt hf hne
  exact ⟨n, isInfiniteInt_of_starInfClose_of_starDist_gt hf hxy hn, hn⟩

end NonstandardExpansivityRemark

/-! ### 2. Utz's theorem on the existence of asymptotic points (`thmExistAsymptUtz`) -/

section UtzTheorem

private lemma dist_zpow_le_of_abs_add_lt {X : Type*} [MetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    {x y : StarSpace X} {x' y' : X} {m : StarInt}
    (hx' : starInfClose (x' : StarSpace X) (starZPow f m x))
    (hy' : starInfClose (y' : StarSpace X) (starZPow f m y))
    (hm_min : ∀ k : StarInt,
      (c : ℝ*) < starDist (starZPow f k x) (starZPow f k y) → |m| ≤ |k|)
    {s : ℤ} (hs : |(s : StarInt) + m| < |m|) :
    dist ((f ^ s) x') ((f ^ s) y') ≤ c := by
  have hle : starDist (starZPow f ((s : StarInt) + m) x)
      (starZPow f ((s : StarInt) + m) y) ≤ (c : ℝ*) := by
    by_contra! hgt
    exact (hs.trans_le (hm_min ((s : StarInt) + m) hgt)).false
  have hxs : starInfClose (starZPow f ((s : StarInt) + m) x) (((f ^ s) x') : StarSpace X) := by
    rw [starZPow_add]
    exact continuous_starZPow_const_infClose f s (starInfClose_symm hx')
  have hys : starInfClose (starZPow f ((s : StarInt) + m) y) (((f ^ s) y') : StarSpace X) := by
    rw [starZPow_add]
    exact continuous_starZPow_const_infClose f s (starInfClose_symm hy')
  exact dist_le_of_starInfClose hxs hys hle

/-- **Nonstandard extractor for asymptotic points**: on a compact metric space, if `f` is
two-sided expansive with constant `c` and `x ≠ y` are infinitesimally close in `StarSpace X`,
then taking standard parts at a minimal-absolute-value separation time yields standard points
`x', y' : X` with `c ≤ dist x' y'` that are forward or backward asymptotic under `f`. -/
theorem exists_asymptotic_of_starInfClose_ne
    {X : Type*} [MetricSpace X] [CompactSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) {x y : StarSpace X}
    (hne : x ≠ y) (hxy : starInfClose x y) :
    ∃ x' y' : X, c ≤ dist x' y' ∧ (y' ∈ stableSet f x' ∨ y' ∈ unstableSet f x') := by
  obtain ⟨m, hm_gt, hm_min⟩ := exists_min_abs_starDist_gt hf hne
  have hm_inf : IsInfiniteInt m := isInfiniteInt_of_starInfClose_of_starDist_gt hf hxy hm_gt
  obtain ⟨x', hx'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m x)
  obtain ⟨y', hy'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m y)
  have hc_dist : c ≤ dist x' y' :=
    le_dist_of_starInfClose (starInfClose_symm hx') (starInfClose_symm hy') hm_gt.le
  refine ⟨x', y', hc_dist, ?_⟩
  rcases isInfiniteInt_iff_pos_or_neg.mp hm_inf with hm_pos | hm_neg
  · right
    refine mem_unstableSet_of_forall_pos_dist_le hf fun n _ ↦
      dist_zpow_le_of_abs_add_lt hx' hy' hm_min ?_
    have hn_lt : ((n : ℤ) : StarInt) < m := isInfinitePosInt_iff.mp hm_pos n
    have hn_pos : (0 : StarInt) < ((n : ℤ) : StarInt) := Int.cast_pos.mpr (by omega)
    have hsum_pos : (0 : StarInt) < ((-(n : ℤ) : ℤ) : StarInt) + m := by
      rw [Int.cast_neg]; linarith
    have hsum_lt : ((-(n : ℤ) : ℤ) : StarInt) + m < m := by
      rw [Int.cast_neg]; linarith
    rwa [abs_of_pos hsum_pos, abs_of_pos hm_pos.pos]
  · left
    refine mem_stableSet_of_forall_pos_dist_le hf fun n _ ↦
      dist_zpow_le_of_abs_add_lt hx' hy' hm_min ?_
    have hm_lt : m < ((-((n : ℤ)) : ℤ) : StarInt) := isInfiniteNegInt_iff.mp hm_neg (-n)
    have hsum_neg : ((n : ℤ) : StarInt) + m < 0 := by
      rw [Int.cast_neg] at hm_lt; linarith
    have hm_lt_sum : m < ((n : ℤ) : StarInt) + m := by
      have : (0 : StarInt) < ((n : ℤ) : StarInt) := Int.cast_pos.mpr (by omega)
      linarith
    rw [abs_of_neg hsum_neg, abs_of_neg hm_neg.neg]
    linarith

/-- **Utz's theorem** (Utz, 1950): every two-sided expansive homeomorphism on an infinite
compact metric space admits distinct points `x ≠ y` that are asymptotic for `f` or for `f⁻¹`. -/
theorem exists_asymptotic_pts
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    ∃ x y : X, x ≠ y ∧ (y ∈ stableSet f x ∨ y ∈ unstableSet f x) := by
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hf
  let u : ℕ → X := Infinite.natEmbedding X
  have hu_inj : Function.Injective u := (Infinite.natEmbedding X).injective
  obtain ⟨x, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := u) (fun _ ↦ Set.mem_univ _)
  let y : StarSpace X := ((fun n ↦ u (φ n)) : StarSpace X)
  have hne : (x : StarSpace X) ≠ y := by
    intro heq
    have hev : ∀ᶠ n in hyperfilter ℕ, x = u (φ n) := Germ.coe_eq.mp heq
    obtain ⟨n₁, hn₁⟩ := hev.exists
    obtain ⟨n₂, hn₂, hgt⟩ :=
      (hev.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop n₁))).exists
    have heq_n : n₁ = n₂ := hφ_mono.injective (hu_inj (hn₁.symm.trans hn₂))
    omega
  have hyx : starInfClose (x : StarSpace X) y := by
    have htend_hyp : Tendsto (fun n ↦ u (φ n)) (hyperfilter ℕ) (𝓝 x) :=
      hφ_tend.mono_left Nat.hyperfilter_le_atTop
    exact starInfClose_symm
      (starInfClose_const_iff_mem_monadSet.mpr
        ((Ultrafilter.coe_mem_monadSet_iff_tendsto_nhds (hyperfilter ℕ)
          (fun n ↦ u (φ n))).mpr htend_hyp))
  obtain ⟨x', y', hcdist, hasymp⟩ := exists_asymptotic_of_starInfClose_ne hc hne hyx
  have hc_pos : 0 < c := (isTwoSidedExpansiveWith_iff.mp hc).1
  have hne' : x' ≠ y' := fun h ↦ by
    rw [h, dist_self] at hcdist
    linarith
  exact ⟨x', y', hne', hasymp⟩

end UtzTheorem

/-! ### 3. Schwartzman's theorem on asymptotic points for both `f` and `f⁻¹` -/

section SchwartzmanTheorem

private lemma exists_nat_forall_le_imp_dist_lt_of_isPositivelyExpansiveWith
    {X : Type*} [MetricSpace X] [CompactSpace X] {c : ℝ} {f : X → X}
    (hf_cont : Continuous f) (hf : IsPositivelyExpansiveWith c f) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ x y : X, (∀ n : ℕ, n ≤ N → dist (f^[n] x) (f^[n] y) ≤ c) → dist x y < η := by
  by_contra! hbad
  choose xseq yseq hxyle hdist using hbad
  let u : ℕ → X × X := fun k ↦ (xseq k, yseq k)
  obtain ⟨⟨x, y⟩, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := u) (fun _ ↦ Set.mem_univ _)
  have hx_tend : Tendsto (fun k ↦ xseq (φ k)) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hy_tend : Tendsto (fun k ↦ yseq (φ k)) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hxy_ge : η ≤ dist x y :=
    ge_of_tendsto (hx_tend.dist hy_tend) (Eventually.of_forall fun k ↦ hdist (φ k))
  have hall : ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ c := fun n ↦ by
    have hcont_n : Continuous fun z : X ↦ f^[n] z := hf_cont.iterate n
    refine le_of_tendsto ((hcont_n.continuousAt.tendsto.comp hx_tend).dist
      (hcont_n.continuousAt.tendsto.comp hy_tend)) ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hxyle (φ k) n (hk.trans (hφ_mono.id_le k))
  have hxy_eq : x = y := (isPositivelyExpansiveWith_iff.mp hf).2 hall
  rw [hxy_eq, dist_self] at hxy_ge
  linarith

/-- **Schwartzman's theorem (1952)**: any compact metric space admitting a positively expansive
homeomorphism `f : X ≃ₜ X` is finite. -/
theorem finite_of_isPositivelyExpansive_homeomorph
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hf : IsPositivelyExpansive ⇑f) : Finite X := by
  classical
  by_contra hnot_fin
  have : Infinite X := not_finite_iff_infinite.mp hnot_fin
  obtain ⟨c, hc⟩ := isPositivelyExpansive_iff.mp hf
  have hc_pos : 0 < c := (isPositivelyExpansiveWith_iff.mp hc).1
  have huc_symm : UniformContinuous f.symm :=
    CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  have hV_symm : {p : X × X | dist p.1 p.2 ≤ c} ∈ uniformity X :=
    Metric.mem_uniformity_dist.mpr ⟨c, hc_pos, fun {_ _} h ↦ h.le⟩
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_uniformity_dist.mp (huc_symm hV_symm)
  obtain ⟨N₀, hN₀⟩ :=
    exists_nat_forall_le_imp_dist_lt_of_isPositivelyExpansiveWith f.continuous hc hη₀_pos
  have huc_f : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  let W : Set (X × X) :=
    ⋂ n ∈ Finset.range (N₀ + 1), Prod.map (f^[n]) (f^[n]) ⁻¹' {p : X × X | dist p.1 p.2 ≤ c}
  have hW : W ∈ uniformity X :=
    (Filter.biInter_finset_mem (Finset.range (N₀ + 1))).mpr fun n _ ↦
      (UniformContinuous.iterate (⇑f) n huc_f) hV_symm
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_uniformity_dist.mp hW
  have hback_le : ∀ x y : X, dist x y < δ₀ →
      ∀ k n : ℕ, n ≤ N₀ → dist (f^[n] ((f.symm ^ k) x)) (f^[n] ((f.symm ^ k) y)) ≤ c := by
    intro x y hxy k
    induction k with
    | zero =>
      intro n hn
      have hmem := hδ₀ hxy
      simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Prod.map_apply,
        Set.mem_ofPred_eq] at hmem
      simpa only [pow_zero, Homeomorph.one_apply] using hmem n (Nat.lt_succ_of_le hn)
    | succ k ih =>
      intro n hn
      simp_rw [pow_succ', Homeomorph.mul_apply]
      cases n with
      | zero => exact hη₀ (hN₀ _ _ ih)
      | succ n =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, f.apply_symm_apply,
          f.apply_symm_apply]
        exact ih n (Nat.le_of_succ_le hn)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Metric.ball z (δ₀ / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hδ₀_pos)⟩)
  let g : Fin (t.card + 1) → X := fun i ↦ Infinite.natEmbedding X i.1
  have hg_inj : Function.Injective g := fun i j hij ↦
    Fin.ext ((Infinite.natEmbedding X).injective hij)
  have ht_ne : t.Nonempty := by
    have hx0 := ht (Set.mem_univ (Infinite.natEmbedding X 0))
    simp only [Set.mem_iUnion, exists_prop] at hx0
    exact ⟨hx0.choose, hx0.choose_spec.1⟩
  let off := (Finset.univ : Finset (Fin (t.card + 1))).offDiag
  have hoff_ne : off.Nonempty := by
    refine ⟨(⟨0, Nat.zero_lt_succ _⟩, ⟨1, Nat.succ_lt_succ ht_ne.card_pos⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
    intro h; simp only [Fin.mk.injEq] at h; omega
  let dists := off.image fun p : Fin (t.card + 1) × Fin (t.card + 1) ↦ dist (g p.1) (g p.2)
  let tol : ℝ := dists.min' (hoff_ne.image _)
  have htol_pos : 0 < tol := by
    obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hoff_ne.image _))
    change 0 < dists.min' (hoff_ne.image _)
    rw [← hmin]
    exact dist_pos.mpr fun heq ↦ (Finset.mem_offDiag.mp hp).2.2 (hg_inj heq)
  obtain ⟨M, hM⟩ :=
    exists_nat_forall_le_imp_dist_lt_of_isPositivelyExpansiveWith f.continuous hc htol_pos
  have hball : ∀ i : Fin (t.card + 1), ∃ z : t, (f ^ (M : ℤ)) (g i) ∈ Metric.ball z.1 (δ₀ / 2) :=
    fun i ↦ by
      have hi := ht (Set.mem_univ ((f ^ (M : ℤ)) (g i)))
      simp only [Set.mem_iUnion, exists_prop] at hi
      exact ⟨⟨hi.choose, hi.choose_spec.1⟩, hi.choose_spec.2⟩
  choose idx hidx using hball
  obtain ⟨i, j, hij, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  have hcloseM : dist ((f ^ (M : ℤ)) (g i)) ((f ^ (M : ℤ)) (g j)) < δ₀ := by
    have hi := Metric.mem_ball.mp (hidx i)
    have hj := Metric.mem_ball.mp (hij_eq ▸ hidx j)
    calc dist ((f ^ (M : ℤ)) (g i)) ((f ^ (M : ℤ)) (g j))
        ≤ dist ((f ^ (M : ℤ)) (g i)) (idx i).1 + dist ((f ^ (M : ℤ)) (g j)) (idx i).1 :=
          dist_triangle_right _ _ _
      _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hi hj
      _ = δ₀ := add_halves δ₀
  have hall_M : ∀ n : ℕ, n ≤ M → dist (f^[n] (g i)) (f^[n] (g j)) ≤ c := fun n hn ↦ by
    have hstep : ∀ z : X, f^[n] z = (f.symm ^ (M - n)) ((f ^ (M : ℤ)) z) := fun z ↦ by
      rw [← homeomorph_zpow_natCast_eq_iterate, ← zpow_natCast, homeomorph_symm_zpow_apply,
        ← homeomorph_zpow_add_apply, show -((M - n : ℕ) : ℤ) + (M : ℤ) = (n : ℤ) by omega]
    rw [hstep (g i), hstep (g j)]
    simpa only [Function.iterate_zero, id_eq] using
      hback_le ((f ^ (M : ℤ)) (g i)) ((f ^ (M : ℤ)) (g j)) hcloseM (M - n) 0 (Nat.zero_le N₀)
  have hlt_tol : dist (g i) (g j) < tol := hM (g i) (g j) hall_M
  have hle_tol : tol ≤ dist (g i) (g j) := Finset.min'_le dists (dist (g i) (g j))
    (Finset.mem_image_of_mem (fun p : Fin (t.card + 1) × Fin (t.card + 1) ↦ dist (g p.1) (g p.2))
      (Finset.mem_offDiag (x := (i, j)).mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩))
  exact (hle_tol.trans_lt hlt_tol).false

private lemma exists_stable_pt_of_isTwoSidedExpansive
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    ∃ x y : X, x ≠ y ∧ y ∈ stableSet f x := by
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hf
  by_contra hno_fwd
  push Not at hno_fwd
  have hpos : IsPositivelyExpansiveWith c ⇑f := by
    refine isPositivelyExpansiveWith_iff.mpr
      ⟨(isTwoSidedExpansiveWith_iff.mp hc).1, fun x y hxy ↦ ?_⟩
    by_contra hne
    have hs : y ∈ stableSet f x := mem_stableSet_of_forall_pos_dist_le hc fun n _ ↦ by
      rw [homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
      exact hxy n
    exact hno_fwd x y hne hs
  have : Finite X :=
    finite_of_isPositivelyExpansive_homeomorph (isPositivelyExpansive_iff.mpr ⟨c, hpos⟩)
  exact not_finite X

/-- **Schwartzman's theorem (1952)**: every two-sided expansive homeomorphism on an infinite
compact metric space admits both a distinct forward asymptotic pair (`y ∈ stableSet f x`) and a
distinct backward asymptotic pair (`y' ∈ unstableSet f x'`). -/
theorem exists_stable_and_unstable_pts
    {X : Type*} [MetricSpace X] [CompactSpace X] [Infinite X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) :
    (∃ x y : X, x ≠ y ∧ y ∈ stableSet f x) ∧
      (∃ x' y' : X, x' ≠ y' ∧ y' ∈ unstableSet f x') := by
  refine ⟨exists_stable_pt_of_isTwoSidedExpansive hf, ?_⟩
  obtain ⟨x', y', hne, hs⟩ :=
    exists_stable_pt_of_isTwoSidedExpansive (isTwoSidedExpansive_symm_iff.mpr hf)
  rw [← unstableSet_eq_stableSet_symm] at hs
  exact ⟨x', y', hne, hs⟩

end SchwartzmanTheorem

end Papers.arxiv_2412_10201
