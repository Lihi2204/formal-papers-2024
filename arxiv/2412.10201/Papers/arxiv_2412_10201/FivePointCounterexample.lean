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
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Topology.CantorBendixson

import Papers.arxiv_2412_10201.CountableExpansive

/-!
# Five-Point Limit-Cycle Witness for Theorem 5.1

This module constructs the explicit countable infinite compact metric system
`(FivePointOrbitCarrier, fivePointOrbitShift)` illustrating Section 5 of Alfonso Artigue, Luis
Ferrari, and Jorge Groisman, *Nonstandard analysis of asymptotic points of expansive systems*
(`arXiv:2412.10201v1`, CC0 1.0):

- `FivePointOrbitCarrier` is an infinite countable compact metric subspace of `ℝ × ℝ` whose first
  Cantor–Bendixson derivative `(Set.univ : Set FivePointOrbitCarrier)ᵈ[1]` has cardinality `n = 5`
  and splits under `fivePointOrbitShift` into a 2-cycle (`0 ↔ 1`) and a 3-cycle (`2 → 3 → 4 → 2`).
- `fivePointOrbitShift` is two-sided expansive (`isTwoSidedExpansive_fivePointOrbitShift`) and
  admits doubly asymptotic points (`hasDoublyAsymptoticPts_fivePointOrbitShift`), providing a
  concrete non-vacuity witness for `hasDoublyAsymptoticPts_of_countable`.
- `exists_not_fixed_pow_five_fivePointOrbitShift` verifies that `fivePointOrbitShift ^ 5` fails to
  fix `(0, 0) ∈ Xᵈ[1]`, whereas `fivePointOrbitShift ^ (5!)` fixes every point of `Xᵈ[1]`,
  witnessing why `f ^ (n!)` rather than `f ^ n` is required in the proof of Theorem 5.1.

## Main declarations

- `Papers.arxiv_2412_10201.zToReal`, `kRealSet`, `fiveIndexSet`, `FivePointOrbitCarrier`,
  `compactSpace_fivePointOrbitCarrier`, `countable_fivePointOrbitCarrier`,
  `infinite_fivePointOrbitCarrier`, `fivePointOrbitShift`.
- `Papers.arxiv_2412_10201.isTwoSidedExpansive_fivePointOrbitShift`,
  `exists_not_fixed_pow_five_fivePointOrbitShift`,
  `hasDoublyAsymptoticPts_fivePointOrbitShift`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §5 proof of Theorem 5.1 (lines 777 and 785): non-vacuity witness and the
  `f ^ n` vs `f ^ (n!)` counterexample on `X^{(β + 1)}`.
-/

public section

namespace Papers.arxiv_2412_10201

open Filter Set CantorBendixson Dynamics
open scoped CantorBendixson Topology

/-! ### Non-vacuity witness and `f ^ n` vs `f ^ (n!)` proof-step counterexample -/

section FivePointCounterexample

/-- Embedding `ℤ → ℝ` sending nonnegative `k` to `1 / (k + 2)` and negative `k` to
`-1 / (-k + 2)`, converging to `0` along `Filter.cofinite`. -/
@[expose] noncomputable def zToReal (k : ℤ) : ℝ :=
  if 0 ≤ k then 1 / ((k : ℝ) + 2) else -1 / (-(k : ℝ) + 2)

private lemma zToReal_ne_zero (k : ℤ) : zToReal k ≠ 0 := by
  dsimp only [zToReal]
  split_ifs with hk
  · have : (0 : ℝ) < (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    positivity
  · have : (0 : ℝ) < -(k : ℝ) + 2 := by
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
      linarith
    exact div_ne_zero (by norm_num) this.ne'

private lemma zToReal_injective : Function.Injective zToReal := by
  intro a b hab
  dsimp only [zToReal] at hab
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [ite_eq_left ha, ite_eq_left hb] at hab
    have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb0 : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have hinv := congrArg Inv.inv hab
    simp only [one_div, inv_inv] at hinv
    have hcast : (a : ℝ) = (b : ℝ) := by linarith
    exact Int.cast_injective hcast
  · rw [ite_eq_left ha, ite_eq_right hb] at hab
    have ha_pos : (0 : ℝ) < 1 / ((a : ℝ) + 2) := by
      have : (0 : ℝ) ≤ a := by exact_mod_cast ha
      positivity
    have hb_neg : -1 / (-(b : ℝ) + 2) < 0 := by
      have : (b : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hb).le
      exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    linarith
  · rw [ite_eq_right ha, ite_eq_left hb] at hab
    have ha_neg : -1 / (-(a : ℝ) + 2) < 0 := by
      have : (a : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp ha).le
      exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    have hb_pos : (0 : ℝ) < 1 / ((b : ℝ) + 2) := by
      have : (0 : ℝ) ≤ b := by exact_mod_cast hb
      positivity
    linarith
  · rw [ite_eq_right ha, ite_eq_right hb] at hab
    have ha0 : (a : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp ha).le
    have hb0 : (b : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hb).le
    have hinv := congrArg (fun t : ℝ ↦ (-t)⁻¹) hab
    have h1 : (-(-1 / (-(a : ℝ) + 2)))⁻¹ = -(a : ℝ) + 2 := by
      have : (0 : ℝ) < -(a : ℝ) + 2 := by linarith
      field_simp [this.ne']
    have h2 : (-(-1 / (-(b : ℝ) + 2)))⁻¹ = -(b : ℝ) + 2 := by
      have : (0 : ℝ) < -(b : ℝ) + 2 := by linarith
      field_simp [this.ne']
    rw [h1, h2] at hinv
    have hcast : (a : ℝ) = (b : ℝ) := by linarith
    exact Int.cast_injective hcast

private lemma tendsto_zToReal_cofinite :
    Tendsto zToReal Filter.cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro tol htol
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt htol
  have hfin : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun k hk ↦ ?_
  by_contra hnot
  have hbig : (N : ℤ) < |k| := by
    simp only [Set.mem_Icc] at hnot
    cases abs_cases k <;> omega
  apply hk
  rw [Real.dist_eq, sub_zero]
  dsimp only [zToReal]
  split_ifs with hkn
  · have hge : (N : ℝ) + 1 ≤ (k : ℝ) := by
      have h1 : (N : ℤ) + 1 ≤ k := by rw [abs_of_nonneg hkn] at hbig; omega
      exact_mod_cast h1
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [abs_of_pos (div_pos one_pos hpos)]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hN
  · have hge : (N : ℝ) + 1 ≤ -(k : ℝ) := by
      have h1 : (N : ℤ) + 1 ≤ -k := by rw [abs_of_neg (not_le.mp hkn)] at hbig; omega
      exact_mod_cast h1
    have hpos : (0 : ℝ) < -(k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hneg : -1 / (-(k : ℝ) + 2) < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
    rw [abs_of_neg hneg, neg_div, neg_neg]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hN

/-- Compact countable subset `{0} ∪ Set.range zToReal` of `ℝ` with a unique accumulation point at
`0`. -/
@[expose] noncomputable def kRealSet : Set ℝ := {0} ∪ Set.range zToReal

private lemma zToReal_isolated (k : ℤ) :
    ∃ δ > 0, ∀ y ∈ kRealSet, dist y (zToReal k) < δ → y = zToReal k := by
  classical
  have hev := Metric.tendsto_nhds.mp tendsto_zToReal_cofinite (|zToReal k| / 2)
    (half_pos (abs_pos.mpr (zToReal_ne_zero k)))
  rw [Filter.eventually_cofinite] at hev
  have hfin : {m : ℤ | ¬ dist (zToReal m) 0 < |zToReal k| / 2}.Finite := hev
  let bad := hfin.toFinset.erase k
  let δ : ℝ := if h : bad.Nonempty then
    min (|zToReal k| / 2) ((bad.image fun m : ℤ ↦ |zToReal m - zToReal k|).min' (h.image _))
    else |zToReal k| / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine lt_min (half_pos (abs_pos.mpr (zToReal_ne_zero k))) ?_
      obtain ⟨m, hm, hm_min⟩ := Finset.mem_image.mp
        (Finset.min'_mem (bad.image fun m : ℤ ↦ |zToReal m - zToReal k|) (h.image _))
      rw [← hm_min]
      have hm_ne : m ≠ k := (Finset.mem_erase.mp hm).1
      exact abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hm_ne (zToReal_injective heq))
    · exact half_pos (abs_pos.mpr (zToReal_ne_zero k))
  have hδ_half : δ ≤ |zToReal k| / 2 := by
    dsimp only [δ]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  refine ⟨δ, hδ_pos, fun y hy hyd ↦ ?_⟩
  rcases hy with rfl | ⟨m, rfl⟩
  · rw [Real.dist_eq, zero_sub, abs_neg] at hyd
    linarith [abs_pos.mpr (zToReal_ne_zero k)]
  · by_contra hmk_val
    have hmk : m ≠ k := fun h ↦ hmk_val (congrArg zToReal h)
    have hmem_fin : m ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
      intro hlt
      rw [Real.dist_eq] at hyd
      have htri : |zToReal k| - |zToReal m| ≤ |zToReal m - zToReal k| := by
        simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub (zToReal k) (zToReal m)
      linarith
    have hmem_bad : m ∈ bad := Finset.mem_erase.mpr ⟨hmk, hmem_fin⟩
    have hne_bad : bad.Nonempty := ⟨m, hmem_bad⟩
    have hle : δ ≤ |zToReal m - zToReal k| := by
      dsimp only [δ]; rw [dite_eq_left hne_bad]
      exact (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem_bad))
    rw [Real.dist_eq] at hyd
    linarith

private lemma isClosed_kRealSet : IsClosed kRealSet := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  by_cases hx0 : x = 0
  · exact hx0 ▸ Set.mem_union_left _ rfl
  · rw [← mem_closure_iff_clusterPt] at hx
    have hx_ne0 : 0 < |x| / 2 := half_pos (abs_pos.mpr hx0)
    have hfin : {k : ℤ | |zToReal k| ≥ |x| / 2}.Finite := by
      have hev := Metric.tendsto_nhds.mp tendsto_zToReal_cofinite (|x| / 2) hx_ne0
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun k hk ↦ ?_
      simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] using hk
    have himg : (zToReal '' {k : ℤ | |zToReal k| ≥ |x| / 2}).Finite := hfin.image zToReal
    have hsub : kRealSet ∩ Metric.ball x (|x| / 2) ⊆
        zToReal '' {k : ℤ | |zToReal k| ≥ |x| / 2} := by
      rintro y ⟨hyK, hyB⟩
      rcases hyK with rfl | ⟨k, rfl⟩
      · rw [Metric.mem_ball, Real.dist_eq, zero_sub, abs_neg] at hyB
        linarith
      · refine ⟨k, ?_, rfl⟩
        rw [Metric.mem_ball, Real.dist_eq] at hyB
        have htri : |x| - |zToReal k| ≤ |zToReal k - x| := by
          have := abs_sub_abs_le_abs_sub x (zToReal k)
          rwa [abs_sub_comm] at this
        change |x| / 2 ≤ |zToReal k|
        linarith
    have hx_cl : x ∈ closure (zToReal '' {k : ℤ | |zToReal k| ≥ |x| / 2}) := by
      rw [Metric.mem_closure_iff]
      intro tol htol
      obtain ⟨y, hyK, hy_dist⟩ := Metric.mem_closure_iff.mp hx (min tol (|x| / 2))
        (lt_min htol hx_ne0)
      refine ⟨y, hsub ⟨hyK, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_comm]; exact hy_dist.trans_le (min_le_right _ _)
      · exact hy_dist.trans_le (min_le_left _ _)
    rw [himg.isClosed.closure_eq] at hx_cl
    obtain ⟨k, _, rfl⟩ := hx_cl
    exact Set.mem_union_right _ (mem_range_self k)

private lemma isCompact_kRealSet : IsCompact kRealSet := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_kRealSet ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  rcases hy with rfl | ⟨k, rfl⟩
  · norm_num
  · dsimp only [zToReal]
    split_ifs with hk
    · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
      have hpos : (0 : ℝ) < -(k : ℝ) + 2 := by linarith
      rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hpos), neg_div, neg_neg]
      exact (div_le_one hpos).mpr (by linarith)

private noncomputable def kRealShift (d : ℤ) (x : ℝ) : ℝ := by
  classical exact if h : ∃ k : ℤ, zToReal k = x then zToReal (Classical.choose h + d) else 0

private lemma kRealShift_zero (d : ℤ) : kRealShift d 0 = 0 := by
  classical
  have hnot : ¬ ∃ k : ℤ, zToReal k = 0 := fun ⟨k, hk⟩ ↦ zToReal_ne_zero k hk
  exact dite_eq_right hnot

private lemma kRealShift_zToReal (d k : ℤ) : kRealShift d (zToReal k) = zToReal (k + d) := by
  classical
  have hex : ∃ m : ℤ, zToReal m = zToReal k := ⟨k, rfl⟩
  rw [kRealShift, dite_eq_left hex, zToReal_injective (Classical.choose_spec hex)]

private lemma kRealShift_mem (d : ℤ) {x : ℝ} (hx : x ∈ kRealSet) :
    kRealShift d x ∈ kRealSet := by
  rcases hx with rfl | ⟨k, rfl⟩
  · rw [kRealShift_zero]; exact Set.mem_union_left _ rfl
  · rw [kRealShift_zToReal]; exact Set.mem_union_right _ (mem_range_self (k + d))

private lemma continuousOn_kRealShift (d : ℤ) : ContinuousOn (kRealShift d) kRealSet := by
  classical
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  rintro ⟨x, hx⟩ tol htol
  rcases hx with rfl | ⟨k, rfl⟩
  · have hev := Metric.tendsto_nhds.mp tendsto_zToReal_cofinite tol htol
    rw [Filter.eventually_cofinite] at hev
    let bad := {k : ℤ | ¬ dist (zToReal (k + d)) 0 < tol}
    have hbad_fin : bad.Finite := by
      have hpre : bad = (fun k : ℤ ↦ k + d) ⁻¹' {m : ℤ | ¬ dist (zToReal m) 0 < tol} := rfl
      rw [hpre]
      exact hev.preimage (add_left_injective d).injOn
    by_cases hbe : bad.Nonempty
    · let S : Finset ℝ := hbad_fin.toFinset.image fun k : ℤ ↦ |zToReal k|
      have hS_ne : S.Nonempty := ⟨|zToReal hbe.some|,
        Finset.mem_image_of_mem _ (hbad_fin.mem_toFinset.mpr hbe.some_mem)⟩
      refine ⟨S.min' hS_ne, ?_, fun ⟨y, hy⟩ hy_dist ↦ ?_⟩
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        rw [← hk]; exact abs_pos.mpr (zToReal_ne_zero k)
      · change dist y 0 < S.min' hS_ne at hy_dist
        rw [Real.dist_eq, sub_zero] at hy_dist
        change dist (kRealShift d y) (kRealShift d 0) < tol
        rw [kRealShift_zero]
        rcases hy with rfl | ⟨k, rfl⟩
        · simpa only [kRealShift_zero, dist_self] using htol
        · rw [kRealShift_zToReal]
          by_contra hbad_k
          exact not_lt_of_ge (Finset.min'_le S _
            (Finset.mem_image_of_mem _ (hbad_fin.mem_toFinset.mpr hbad_k))) hy_dist
    · refine ⟨1, zero_lt_one, fun ⟨y, hy⟩ _ ↦ ?_⟩
      change dist (kRealShift d y) (kRealShift d 0) < tol
      rw [kRealShift_zero]
      rcases hy with rfl | ⟨k, rfl⟩
      · simpa only [kRealShift_zero, dist_self] using htol
      · rw [kRealShift_zToReal]
        by_contra hbad_k
        exact hbe ⟨k, hbad_k⟩
  · obtain ⟨δ, hδ_pos, hδ_iso⟩ := zToReal_isolated k
    refine ⟨δ, hδ_pos, fun ⟨y, hy⟩ hyd ↦ ?_⟩
    have hy_eq : y = zToReal k := hδ_iso y hy hyd
    subst hy_eq
    simpa only [dist_self] using htol

private lemma countable_kRealSet : kRealSet.Countable :=
  (Set.countable_singleton 0).union (Set.countable_range zToReal)

/-- Discrete five-point fiber index set `{0, 1, 2, 3, 4} ⊆ ℝ`. -/
@[expose] def fiveIndexSet : Set ℝ := {0, 1, 2, 3, 4}

private lemma isCompact_fiveIndexSet : IsCompact fiveIndexSet := by
  refine Set.Finite.isCompact ?_
  exact (((Set.finite_singleton (4 : ℝ)).insert 3).insert 2).insert 1 |>.insert 0

private lemma countable_fiveIndexSet : fiveIndexSet.Countable :=
  ((((Set.countable_singleton (4 : ℝ)).insert 3).insert 2).insert 1).insert 0

/-- Explicit countable infinite compact metric space in `ℝ × ℝ` realizing a 2-cycle and a
3-cycle in the first Cantor–Bendixson derivative `X^{(1)}`. -/
abbrev FivePointOrbitCarrier : Type :=
  {p : ℝ × ℝ // p.1 ∈ fiveIndexSet ∧ p.2 ∈ kRealSet}

/-- `FivePointOrbitCarrier` is compact. -/
theorem compactSpace_fivePointOrbitCarrier : CompactSpace FivePointOrbitCarrier := by
  have hsub : {p : ℝ × ℝ | p.1 ∈ fiveIndexSet ∧ p.2 ∈ kRealSet} = fiveIndexSet ×ˢ kRealSet := by
    ext p; simp
  have hcomp : IsCompact {p : ℝ × ℝ | p.1 ∈ fiveIndexSet ∧ p.2 ∈ kRealSet} := by
    rw [hsub]; exact isCompact_fiveIndexSet.prod isCompact_kRealSet
  exact isCompact_iff_compactSpace.mp hcomp

/-- `FivePointOrbitCarrier` is countable. -/
theorem countable_fivePointOrbitCarrier : Countable FivePointOrbitCarrier := by
  have hsub : {p : ℝ × ℝ | p.1 ∈ fiveIndexSet ∧ p.2 ∈ kRealSet} = fiveIndexSet ×ˢ kRealSet := by
    ext p; simp
  have hcnt : {p : ℝ × ℝ | p.1 ∈ fiveIndexSet ∧ p.2 ∈ kRealSet}.Countable := by
    rw [hsub]; exact countable_fiveIndexSet.prod countable_kRealSet
  exact hcnt.to_subtype

/-- `FivePointOrbitCarrier` is infinite. -/
theorem infinite_fivePointOrbitCarrier : Infinite FivePointOrbitCarrier := by
  refine Infinite.of_injective
    (fun k : ℤ ↦ (⟨(0, zToReal k), Or.inl rfl,
      Set.mem_union_right _ (mem_range_self k)⟩ : FivePointOrbitCarrier))
    fun a b hab ↦ zToReal_injective (by simpa using congrArg (fun p ↦ p.1.2) hab)

local instance instCompactSpaceFivePointOrbitCarrier : CompactSpace FivePointOrbitCarrier :=
  compactSpace_fivePointOrbitCarrier

local instance instCountableFivePointOrbitCarrier : Countable FivePointOrbitCarrier :=
  countable_fivePointOrbitCarrier

local instance instInfiniteFivePointOrbitCarrier : Infinite FivePointOrbitCarrier :=
  infinite_fivePointOrbitCarrier

private noncomputable def rotFive (x : ℝ) : ℝ :=
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else if x = 3 then 4 else 2

private noncomputable def rotFiveBack (x : ℝ) : ℝ :=
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 4 else if x = 3 then 2 else 3

private lemma rotFive_mem {x : ℝ} (hx : x ∈ fiveIndexSet) : rotFive x ∈ fiveIndexSet := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [rotFive, fiveIndexSet]

private lemma rotFiveBack_mem {x : ℝ} (hx : x ∈ fiveIndexSet) :
    rotFiveBack x ∈ fiveIndexSet := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [rotFiveBack, fiveIndexSet]

private lemma rotFiveBack_rotFive {x : ℝ} (hx : x ∈ fiveIndexSet) :
    rotFiveBack (rotFive x) = x := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [rotFive, rotFiveBack]

private lemma rotFive_rotFiveBack {x : ℝ} (hx : x ∈ fiveIndexSet) :
    rotFive (rotFiveBack x) = x := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [rotFive, rotFiveBack]

private lemma continuousOn_fiveIndexSet (g : ℝ → ℝ) : ContinuousOn g fiveIndexSet := by
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  rintro ⟨x, hx⟩ tol htol
  refine ⟨1 / 2, by norm_num, fun ⟨y, hy⟩ hyd ↦ ?_⟩
  change dist y x < 1 / 2 at hyd
  have hyx : y = x := by
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (rw [Real.dist_eq] at hyd; norm_num at hyd)
  subst hyx
  simpa using htol

/-- Homeomorphism on `FivePointOrbitCarrier` acting as a 2-cycle (`0 ↔ 1`) plus 3-cycle
(`2 → 3 → 4 → 2`) on the five limit points and shifting `zToReal k ↦ zToReal (k + 1)` on the
isolated points. -/
noncomputable def fivePointOrbitShift :
    FivePointOrbitCarrier ≃ₜ FivePointOrbitCarrier where
  toFun p := ⟨(rotFive p.1.1, kRealShift 1 p.1.2), rotFive_mem p.2.1, kRealShift_mem 1 p.2.2⟩
  invFun p :=
    ⟨(rotFiveBack p.1.1, kRealShift (-1) p.1.2), rotFiveBack_mem p.2.1,
      kRealShift_mem (-1) p.2.2⟩
  left_inv p := by
    apply Subtype.ext
    ext1
    · exact rotFiveBack_rotFive p.2.1
    · rcases p.2.2 with h0 | ⟨k, hk⟩
      · simp only [Set.mem_singleton_iff] at h0
        simp [h0, kRealShift_zero]
      · dsimp only
        rw [← hk, kRealShift_zToReal, kRealShift_zToReal, add_assoc, add_neg_cancel, add_zero]
  right_inv p := by
    apply Subtype.ext
    ext1
    · exact rotFive_rotFiveBack p.2.1
    · rcases p.2.2 with h0 | ⟨k, hk⟩
      · simp only [Set.mem_singleton_iff] at h0
        simp [h0, kRealShift_zero]
      · dsimp only
        rw [← hk, kRealShift_zToReal, kRealShift_zToReal, add_assoc, neg_add_cancel, add_zero]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_fiveIndexSet rotFive)).comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.1)
    · exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_kRealShift 1)).comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_fiveIndexSet rotFiveBack)).comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.1)
    · exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_kRealShift (-1))).comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p ↦ p.2.2)

private lemma fivePointOrbitShift_apply_fst (p : FivePointOrbitCarrier) :
    (fivePointOrbitShift p).1.1 = rotFive p.1.1 := rfl

private lemma fivePointOrbitShift_apply_snd (p : FivePointOrbitCarrier) :
    (fivePointOrbitShift p).1.2 = kRealShift 1 p.1.2 := rfl

private lemma fivePointOrbitShift_symm_apply_fst (p : FivePointOrbitCarrier) :
    (fivePointOrbitShift.symm p).1.1 = rotFiveBack p.1.1 := rfl

private lemma fivePointOrbitShift_symm_apply_snd (p : FivePointOrbitCarrier) :
    (fivePointOrbitShift.symm p).1.2 = kRealShift (-1) p.1.2 := rfl

private lemma fivePointOrbitShift_zpow_snd_zero (n : ℤ) (s : ℝ) (hs : s ∈ fiveIndexSet) :
    ((fivePointOrbitShift ^ n) ⟨(s, 0), hs, Set.mem_union_left _ rfl⟩).1.2 = 0 := by
  have hstep : ∀ (f : FivePointOrbitCarrier ≃ₜ FivePointOrbitCarrier),
      (∀ p : FivePointOrbitCarrier, p.1.2 = 0 → (f p).1.2 = 0) →
      ∀ (m : ℕ) (s' : ℝ) (hs' : s' ∈ fiveIndexSet),
        ((f ^ m) ⟨(s', 0), hs', Set.mem_union_left _ rfl⟩).1.2 = 0 := fun f hf0 m ↦ by
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro s' hs'
      rw [pow_succ', Homeomorph.mul_apply]
      exact hf0 _ (ihm s' hs')
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hstep fivePointOrbitShift (fun p hp ↦ by
      rw [fivePointOrbitShift_apply_snd, hp, kRealShift_zero]) m s hs
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      zpow_natCast]
    exact hstep fivePointOrbitShift.symm (fun p hp ↦ by
      rw [fivePointOrbitShift_symm_apply_snd, hp, kRealShift_zero]) (m + 1) s hs

private lemma fivePointOrbitShift_zpow_snd_zToReal (n : ℤ) (s : ℝ) (hs : s ∈ fiveIndexSet)
    (k : ℤ) :
    ((fivePointOrbitShift ^ n)
      ⟨(s, zToReal k), hs, Set.mem_union_right _ (mem_range_self k)⟩).1.2 = zToReal (k + n) := by
  have hstep_pos : ∀ (m : ℕ) (s' : ℝ) (hs' : s' ∈ fiveIndexSet) (k' : ℤ),
      ((fivePointOrbitShift ^ m) ⟨(s', zToReal k'), hs',
        Set.mem_union_right _ (mem_range_self k')⟩).1.2 = zToReal (k' + m) := fun m ↦ by
    induction m with
    | zero => intro _ _ _; simp
    | succ m ihm =>
      intro s' hs' k'
      rw [pow_succ, Homeomorph.mul_apply]
      have hEq : fivePointOrbitShift ⟨(s', zToReal k'), hs',
          Set.mem_union_right _ (mem_range_self k')⟩ =
          ⟨(rotFive s', zToReal (k' + 1)), rotFive_mem hs',
            Set.mem_union_right _ (mem_range_self (k' + 1))⟩ :=
        Subtype.ext (Prod.ext (fivePointOrbitShift_apply_fst _)
          ((fivePointOrbitShift_apply_snd _).trans (kRealShift_zToReal 1 k')))
      rw [hEq, ihm (rotFive s') (rotFive_mem hs') (k' + 1)]
      congr 1; push_cast; ring
  have hstep_neg : ∀ (m : ℕ) (s' : ℝ) (hs' : s' ∈ fiveIndexSet) (k' : ℤ),
      ((fivePointOrbitShift.symm ^ m) ⟨(s', zToReal k'), hs',
        Set.mem_union_right _ (mem_range_self k')⟩).1.2 = zToReal (k' - m) := fun m ↦ by
    induction m with
    | zero => intro _ _ _; simp
    | succ m ihm =>
      intro s' hs' k'
      rw [pow_succ, Homeomorph.mul_apply]
      have hEq : fivePointOrbitShift.symm ⟨(s', zToReal k'), hs',
          Set.mem_union_right _ (mem_range_self k')⟩ =
          ⟨(rotFiveBack s', zToReal (k' - 1)), rotFiveBack_mem hs',
            Set.mem_union_right _ (mem_range_self (k' - 1))⟩ :=
        Subtype.ext (Prod.ext (fivePointOrbitShift_symm_apply_fst _)
          ((fivePointOrbitShift_symm_apply_snd _).trans
            (by rw [kRealShift_zToReal, sub_eq_add_neg])))
      rw [hEq, ihm (rotFiveBack s') (rotFiveBack_mem hs') (k' - 1)]
      congr 1; push_cast; ring
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hstep_pos m s hs k
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      zpow_natCast]
    simpa only [sub_eq_add_neg] using hstep_neg (m + 1) s hs k

private lemma fiveIndexSet_dist_ge_one {x y : ℝ} (hx : x ∈ fiveIndexSet)
    (hy : y ∈ fiveIndexSet) (hne : x ≠ y) : 1 ≤ dist x y := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (rw [Real.dist_eq]; norm_num)

private lemma fivePointOrbitShift_sep_zero_zToReal {p q : FivePointOrbitCarrier}
    (hp0 : p.1.2 = 0) {k : ℤ} (hqk : zToReal k = q.1.2) :
    1 / 8 < dist ((fivePointOrbitShift ^ (-k)) p) ((fivePointOrbitShift ^ (-k)) q) := by
  have hpsub : (⟨(p.1.1, 0), p.2.1, Set.mem_union_left _ rfl⟩ : FivePointOrbitCarrier) = p :=
    Subtype.ext (Prod.ext rfl hp0.symm)
  have hqsub : (⟨(q.1.1, zToReal k), q.2.1, Set.mem_union_right _ (mem_range_self k)⟩ :
      FivePointOrbitCarrier) = q :=
    Subtype.ext (Prod.ext rfl hqk)
  have hp_val := fivePointOrbitShift_zpow_snd_zero (-k) p.1.1 p.2.1
  have hq_val := fivePointOrbitShift_zpow_snd_zToReal (-k) q.1.1 q.2.1 k
  rw [hpsub] at hp_val
  rw [hqsub, add_neg_cancel, show zToReal 0 = 1 / 2 by simp [zToReal]] at hq_val
  rw [Subtype.dist_eq]
  refine lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 2) (le_trans ?_ (le_max_right _ _))
  rw [Real.dist_eq, hp_val, hq_val]
  norm_num

/-- `fivePointOrbitShift` is two-sided expansive with constant `1 / 8` (on the infinite countable
compact metric space `FivePointOrbitCarrier`). -/
theorem isTwoSidedExpansive_fivePointOrbitShift :
    IsTwoSidedExpansive fivePointOrbitShift := by
  refine ⟨1 / 8, isTwoSidedExpansiveWith_iff_exists_gt.mpr ⟨by norm_num, fun p q hpq ↦ ?_⟩⟩
  by_cases hs : p.1.1 ≠ q.1.1
  · refine ⟨0, ?_⟩
    rw [zpow_zero, Homeomorph.one_apply, Homeomorph.one_apply, Subtype.dist_eq]
    have hd1 : (1 : ℝ) ≤ dist p.1.1 q.1.1 := fiveIndexSet_dist_ge_one p.2.1 q.2.1 hs
    exact lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < 1) (hd1.trans (le_max_left _ _))
  · push Not at hs
    have hneq_r : p.1.2 ≠ q.1.2 := fun hr ↦ hpq (Subtype.ext (Prod.ext hs hr))
    rcases p.2.2 with hp0 | ⟨kp, hkp⟩ <;> rcases q.2.2 with hq0 | ⟨kq, hkq⟩
    · exact (hneq_r (hp0.trans hq0.symm)).elim
    · exact ⟨-kq, fivePointOrbitShift_sep_zero_zToReal hp0 hkq⟩
    · exact ⟨-kp, by rw [dist_comm]; exact fivePointOrbitShift_sep_zero_zToReal hq0 hkp⟩
    · refine ⟨-kp, ?_⟩
      have hkp_ne_kq : kp ≠ kq := fun h ↦ hneq_r (hkp.symm.trans (h ▸ hkq))
      have hp_val := fivePointOrbitShift_zpow_snd_zToReal (-kp) p.1.1 p.2.1 kp
      have hq_val := fivePointOrbitShift_zpow_snd_zToReal (-kp) q.1.1 q.2.1 kq
      have hpsub : (⟨(p.1.1, zToReal kp), p.2.1, Set.mem_union_right _ (mem_range_self kp)⟩ :
          FivePointOrbitCarrier) = p := Subtype.ext (Prod.ext rfl hkp)
      have hqsub : (⟨(q.1.1, zToReal kq), q.2.1, Set.mem_union_right _ (mem_range_self kq)⟩ :
          FivePointOrbitCarrier) = q := Subtype.ext (Prod.ext rfl hkq)
      rw [hpsub, add_neg_cancel] at hp_val
      rw [hqsub] at hq_val
      have hdiff_ne : kq + -kp ≠ 0 := by omega
      have hgap : (1 / 8 : ℝ) < |zToReal 0 - zToReal (kq + -kp)| := by
        dsimp only [zToReal]
        simp only [le_refl, ↓reduceIte, Int.cast_zero, zero_add]
        split_ifs with h
        · have hge1 : (1 : ℤ) ≤ kq + -kp := by omega
          have hge1r : (1 : ℝ) ≤ (kq + -kp : ℤ) := by exact_mod_cast hge1
          have hle : 1 / (((kq + -kp : ℤ) : ℝ) + 2) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          rw [abs_of_pos (by linarith)]; linarith
        · have hpos : (0 : ℝ) < -((kq + -kp : ℤ) : ℝ) + 2 := by
            have : ((kq + -kp : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
            linarith
          have hneg : -1 / (-((kq + -kp : ℤ) : ℝ) + 2) < 0 :=
            div_neg_of_neg_of_pos (by norm_num) hpos
          rw [abs_of_pos (by linarith)]; linarith
      rw [Subtype.dist_eq]
      refine lt_of_lt_of_le hgap (le_trans ?_ (le_max_right _ _))
      rw [Real.dist_eq, hp_val, hq_val]

/-- The first Cantor–Bendixson derivative `(Set.univ : Set FivePointOrbitCarrier)ᵈ[1]` consists
precisely of the five limit points `(s, 0)` for `s ∈ {0, 1, 2, 3, 4}`, has cardinality `5`, is
not pointwise fixed by `fivePointOrbitShift ^ 5`, and is pointwise fixed by
`fivePointOrbitShift ^ (Nat.factorial 5)`. -/
theorem exists_not_fixed_pow_five_fivePointOrbitShift :
    let F : Set FivePointOrbitCarrier := (Set.univ : Set FivePointOrbitCarrier)ᵈ[1]
    F = {p : FivePointOrbitCarrier | p.1.2 = 0} ∧
      F.ncard = 5 ∧
      (∃ p ∈ F, (fivePointOrbitShift ^ (5 : ℕ)) p ≠ p) ∧
      (∀ p ∈ F, (fivePointOrbitShift ^ (Nat.factorial 5)) p = p) := by
  have hFeq : (Set.univ : Set FivePointOrbitCarrier)ᵈ[1] =
      {p : FivePointOrbitCarrier | p.1.2 = 0} := by
    rw [show (1 : Ordinal) = 0 + 1 by simp, _root_.iteratedDerivedSet_succ,
      _root_.iteratedDerivedSet_zero, isClosed_univ.relDerivedSet_eq]
    ext p
    rw [mem_derivedSet, accPt_iff_nhds]
    constructor
    · intro hacc
      by_contra hp0
      obtain ⟨kp, hkp⟩ : ∃ kp : ℤ, zToReal kp = p.1.2 := by
        rcases p.2.2 with h0 | ⟨k, hk⟩
        · exact absurd h0 hp0
        · exact ⟨k, hk⟩
      obtain ⟨δ, hδ_pos, hδ_iso⟩ := zToReal_isolated kp
      obtain ⟨q, ⟨hq_ball, -⟩, hqp⟩ := hacc (Metric.ball p (min δ (1 / 2)))
        (Metric.ball_mem_nhds p (lt_min hδ_pos (by norm_num)))
      rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq] at hq_ball
      have hqs : q.1.1 = p.1.1 := by
        by_contra hne
        have hd1 : (1 : ℝ) ≤ dist q.1.1 p.1.1 := fiveIndexSet_dist_ge_one q.2.1 p.2.1 hne
        have hle := hd1.trans (le_max_left (dist q.1.1 p.1.1) (dist q.1.2 p.1.2))
        linarith [hq_ball.trans_le (min_le_right _ _)]
      have hqr : q.1.2 = p.1.2 := by
        have hq_dist : dist q.1.2 (zToReal kp) < δ := by
          rw [hkp]
          exact (le_max_right (dist q.1.1 p.1.1) (dist q.1.2 p.1.2)).trans_lt
            (hq_ball.trans_le (min_le_left _ _))
        exact (hδ_iso q.1.2 q.2.2 hq_dist).trans hkp
      exact hqp (Subtype.ext (Prod.ext hqs hqr))
    · intro hp0 U hU
      have hp0' : p.1.2 = 0 := hp0
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
      have hev := Metric.tendsto_nhds.mp tendsto_zToReal_cofinite r hr_pos
      rw [Filter.eventually_cofinite] at hev
      obtain ⟨k, hk⟩ := ((hev.union (Set.finite_empty)).infinite_compl).nonempty
      have hk_dist : dist (zToReal k) 0 < r := by
        by_contra hnot; exact hk (Or.inl hnot)
      let q : FivePointOrbitCarrier :=
        ⟨(p.1.1, zToReal k), p.2.1, Set.mem_union_right _ (mem_range_self k)⟩
      refine ⟨q, ⟨hr_sub ?_, Set.mem_univ _⟩, fun hqp ↦ ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq]
        change max (dist p.1.1 p.1.1) (dist (zToReal k) p.1.2) < r
        rw [dist_self, hp0', max_eq_right dist_nonneg]
        exact hk_dist
      · exact zToReal_ne_zero k (hp0' ▸ congrArg (fun x : FivePointOrbitCarrier ↦ x.1.2) hqp)
  have hncard :
      ({p : FivePointOrbitCarrier | p.1.2 = 0} : Set FivePointOrbitCarrier).ncard = 5 := by
    have hidx : fiveIndexSet.ncard = 5 := by
      dsimp only [fiveIndexSet]
      rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
        Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
        Set.ncard_singleton]
    rw [← hidx]
    refine Set.ncard_congr (fun p _ ↦ p.1.1) (fun p _ ↦ p.2.1) ?_ ?_
    · intro p q hp hq heq
      have hp0 : p.1.2 = 0 := hp
      have hq0 : q.1.2 = 0 := hq
      exact Subtype.ext (Prod.ext heq (hp0.trans hq0.symm))
    · intro s hs
      exact ⟨⟨(s, 0), hs, Set.mem_union_left _ rfl⟩, rfl, rfl⟩
  have hpow_apply : ∀ (m : ℕ) (s : ℝ) (hs : s ∈ fiveIndexSet),
      (fivePointOrbitShift ^ m) ⟨(s, 0), hs, Set.mem_union_left _ rfl⟩ =
        ⟨(rotFive^[m] s, 0),
          (by induction m generalizing s with
          | zero => simpa
          | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm _ (rotFive_mem hs)),
          Set.mem_union_left _ rfl⟩ := fun m ↦ by
    induction m with
    | zero => intro s hs; rfl
    | succ m ihm =>
      intro s hs
      rw [pow_succ, Homeomorph.mul_apply]
      have h0 : fivePointOrbitShift ⟨(s, 0), hs, Set.mem_union_left _ rfl⟩ =
          ⟨(rotFive s, 0), rotFive_mem hs, Set.mem_union_left _ rfl⟩ :=
        Subtype.ext (Prod.ext (fivePointOrbitShift_apply_fst _)
          ((fivePointOrbitShift_apply_snd _).trans (kRealShift_zero 1)))
      rw [h0, ihm (rotFive s) (rotFive_mem hs)]
      exact Subtype.ext (Prod.ext (Function.iterate_succ_apply rotFive m s).symm rfl)
  have hnot5 : ∃ p ∈ ({p : FivePointOrbitCarrier | p.1.2 = 0} : Set FivePointOrbitCarrier),
      (fivePointOrbitShift ^ (5 : ℕ)) p ≠ p := by
    refine ⟨⟨(0, 0), Or.inl rfl, Set.mem_union_left _ rfl⟩, rfl, ?_⟩
    rw [hpow_apply 5 0 (Or.inl rfl)]
    intro heq
    have hval := congrArg (fun p : FivePointOrbitCarrier ↦ p.1.1) heq
    norm_num [rotFive] at hval
  have hfix120 : ∀ p ∈ ({p : FivePointOrbitCarrier | p.1.2 = 0} : Set FivePointOrbitCarrier),
      (fivePointOrbitShift ^ (Nat.factorial 5)) p = p := by
    have hrot2 : ∀ x ∈ ({0, 1} : Set ℝ), rotFive^[2] x = x := by
      intro x hx; rcases hx with rfl | rfl <;> norm_num [rotFive]
    have hrot3 : ∀ x ∈ ({2, 3, 4} : Set ℝ), rotFive^[3] x = x := by
      intro x hx; rcases hx with rfl | rfl | rfl <;> norm_num [rotFive]
    have hrot120 : ∀ x ∈ fiveIndexSet, rotFive^[Nat.factorial 5] x = x := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · have : Nat.factorial 5 = 2 * 60 := by decide
        rw [this, Function.iterate_mul]; exact Function.IsFixedPt.iterate (hrot2 0 (Or.inl rfl)) 60
      · have : Nat.factorial 5 = 2 * 60 := by decide
        rw [this, Function.iterate_mul]; exact Function.IsFixedPt.iterate (hrot2 1 (Or.inr rfl)) 60
      · have : Nat.factorial 5 = 3 * 40 := by decide
        rw [this, Function.iterate_mul]; exact Function.IsFixedPt.iterate (hrot3 2 (Or.inl rfl)) 40
      · have : Nat.factorial 5 = 3 * 40 := by decide
        rw [this, Function.iterate_mul]
        exact Function.IsFixedPt.iterate (hrot3 3 (Or.inr (Or.inl rfl))) 40
      · have : Nat.factorial 5 = 3 * 40 := by decide
        rw [this, Function.iterate_mul]
        exact Function.IsFixedPt.iterate (hrot3 4 (Or.inr (Or.inr rfl))) 40
    intro p hp
    have hp0 : p.1.2 = 0 := hp
    have hpeq : p = ⟨(p.1.1, 0), p.2.1, Set.mem_union_left _ rfl⟩ :=
      Subtype.ext (Prod.ext rfl hp0)
    rw [hpeq, hpow_apply (Nat.factorial 5) p.1.1 p.2.1]
    exact Subtype.ext (Prod.ext (hrot120 p.1.1 p.2.1) rfl)
  exact ⟨hFeq, by rw [hFeq]; exact hncard, by rw [hFeq]; exact hnot5, by rw [hFeq]; exact hfix120⟩

/-- Non-vacuity witness: `fivePointOrbitShift` on `FivePointOrbitCarrier` satisfies all
hypotheses of Theorem 5.1 and admits doubly asymptotic points. -/
theorem hasDoublyAsymptoticPts_fivePointOrbitShift :
    HasDoublyAsymptoticPts fivePointOrbitShift :=
  hasDoublyAsymptoticPts_of_countable isTwoSidedExpansive_fivePointOrbitShift

end FivePointCounterexample

end Papers.arxiv_2412_10201
