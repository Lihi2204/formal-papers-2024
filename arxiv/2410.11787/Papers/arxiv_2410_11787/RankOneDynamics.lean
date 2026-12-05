module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.GroupSystem
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_2410_11787.RankOne

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cutting-and-Stacking Rank-One Automorphism, Totality, Ergodicity, and Nullity

Constructs the cutting-and-stacking measurable automorphism `p.equiv : PhaseSpace ≃ᵐ PhaseSpace`
for any `p : RankOneParams`, proves measure preservation `p.measurePreserving`, exact iterate
formulas on tower floors, $L^2(\mathrm{phaseVol})$ totality of tower-floor indicator functions,
ergodicity `p.ergodic`, and nullity `p.isNullFamily` / `p.isNullFamily_zpow`.

## Main declarations

- `Papers.«arxiv-2410.11787».RankOneParams.equiv`,
  `Papers.«arxiv-2410.11787».RankOneParams.equiv_symm`: the invertible cutting-and-stacking
  transformation on `PhaseSpace`.
- `Papers.«arxiv-2410.11787».RankOneParams.measurePreserving`,
  `Papers.«arxiv-2410.11787».RankOneParams.measurePreserving_symm`: measure preservation on
  `(PhaseSpace, phaseVol)`.
- `Papers.«arxiv-2410.11787».RankOneParams.iterate_apply_floorSetIoi`,
  `Papers.«arxiv-2410.11787».RankOneParams.image_iterate_floorSetIoi`,
  `Papers.«arxiv-2410.11787».RankOneParams.preimage_iterate_floorSetIoi`: exact shift action of
  iterates on stage floors.
- `Papers.«arxiv-2410.11787».RankOneParams.dense_span_floorSetIoi_indicator`:
  $L^2(\mathrm{phaseVol})$ totality of stage-floor indicators.
- `Papers.«arxiv-2410.11787».RankOneParams.ergodic`,
  `Papers.«arxiv-2410.11787».RankOneParams.isNullFamily`,
  `Papers.«arxiv-2410.11787».RankOneParams.isNullFamily_zpow`: ergodicity and nullity of `p.equiv`.

## Source correspondence

Corresponds to Section 2 (`\bf Rank-one constructions. \rm`) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

namespace RankOneParams

variable (p : RankOneParams)

/-! ### 1. Stage-Compatible Floor Shift and Automorphism Construction -/

private lemma exists_stage_floor_fwd (x : PhaseSpace) :
    ∃ j k : ℕ, k + 1 < p.height j ∧ x ∈ p.floorSetIoi j k := by
  obtain ⟨j, hj⟩ := (p.htend.eventually (eventually_ge_atTop (x : ℝ))).exists
  have hxt : x ∈ p.towerSet j := ⟨x.2, hj⟩
  rw [← p.biUnion_floorSetIoi j, Set.mem_iUnion₂] at hxt
  obtain ⟨i, hi, hxi⟩ := hxt
  rw [Finset.mem_range] at hi
  rw [p.floorSetIoi_eq_biUnion_cols j hi, Set.mem_iUnion₂] at hxi
  obtain ⟨c, hc, hxc⟩ := hxi
  rw [Finset.mem_range] at hc
  exact ⟨j + 1, p.colStart j c + i, p.colStart_add_lt_top j ⟨c, hc⟩ hi, hxc⟩

private lemma exists_stage_floor_bwd (y : PhaseSpace) :
    ∃ j k : ℕ, k + 1 < p.height j ∧ y ∈ p.floorSetIoi j (k + 1) := by
  have hev : ∀ᶠ j in atTop, p.floorLen j < (y : ℝ) ∧ (y : ℝ) ≤ p.totalLen j :=
    (p.tendsto_floorLen.eventually (eventually_lt_nhds y.2)).and
      (p.htend.eventually (eventually_ge_atTop (y : ℝ)))
  obtain ⟨j, hjL, hjM⟩ := hev.exists
  have hyt : y ∈ p.towerSet j := ⟨y.2, hjM⟩
  rw [← p.biUnion_floorSetIoi j, Set.mem_iUnion₂] at hyt
  obtain ⟨i, hi, hyi⟩ := hyt
  rw [Finset.mem_range] at hi
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [p.floorSetIoi_zero_eq j, Set.mem_preimage, Set.mem_Ioc] at hyi
    linarith [hyi.2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  exact ⟨j, k, hi, hyi⟩

private lemma stage_refine_step (j : ℕ) {j' : ℕ} (hle : j ≤ j') :
    ∀ {k : ℕ}, k + 1 < p.height j → ∀ {x : PhaseSpace}, x ∈ p.floorSetIoi j k →
      ∃ k' : ℕ, k' + 1 < p.height j' ∧ x ∈ p.floorSetIoi j' k' ∧
        (x : ℝ) - p.floorStart j' k' + p.floorStart j' (k' + 1) =
          (x : ℝ) - p.floorStart j k + p.floorStart j (k + 1) := by
  induction j', hle using Nat.le_induction with
  | base =>
    intro k hk x hx
    exact ⟨k, hk, hx, rfl⟩
  | succ m hm ih =>
    intro k hk x hx
    obtain ⟨k', hk', hx', heq'⟩ := ih hk hx
    have hk'_lt : k' < p.height m := Nat.lt_of_succ_lt hk'
    rw [p.floorSetIoi_eq_biUnion_cols m hk'_lt, Set.mem_iUnion₂] at hx'
    obtain ⟨c, hc, hxc⟩ := hx'
    rw [Finset.mem_range] at hc
    let cFin : Fin (p.r m) := ⟨c, hc⟩
    have hlt' : p.colStart m c + k' + 1 < p.height (m + 1) := by
      have hmono := (StrictMono.monotone (f := p.colStart m) (by
        refine strictMono_nat_of_lt_succ fun q ↦ ?_
        change colStartNat (p.height m) (p.r m) (p.s m) q <
          colStartNat (p.height m) (p.r m) (p.s m) (q + 1)
        rw [colStartNat_succ]
        have hh := p.height_pos m
        omega))
      have h1 : p.colStart m c + (k' + 1) < p.colStart m (c + 1) := by
        change colStartNat (p.height m) (p.r m) (p.s m) c + (k' + 1) <
          colStartNat (p.height m) (p.r m) (p.s m) (c + 1)
        rw [colStartNat_succ, dite_eq_left hc]
        omega
      have h2 : p.colStart m (c + 1) ≤ p.colStart m (p.r m) := hmono hc
      have htop : p.colStart m (p.r m) = p.height (m + 1) := p.colStart_top m
      omega
    refine ⟨p.colStart m c + k', hlt', hxc, ?_⟩
    have hs1 := p.floorStart_col m cFin hk'_lt
    have hs2 : p.floorStart (m + 1) (p.colStart m c + k' + 1) =
        p.floorStart m (k' + 1) + (cFin : ℝ) * p.floorLen (m + 1) := by
      simpa [cFin, add_assoc] using p.floorStart_col m cFin hk'
    have hs1' : p.floorStart (m + 1) (p.colStart m c + k') =
        p.floorStart m k' + (cFin : ℝ) * p.floorLen (m + 1) := hs1
    linarith

private lemma stage_next_val_unique {j₁ j₂ k₁ k₂ : ℕ}
    (hk₁ : k₁ + 1 < p.height j₁) (hk₂ : k₂ + 1 < p.height j₂)
    {x : PhaseSpace} (hx₁ : x ∈ p.floorSetIoi j₁ k₁) (hx₂ : x ∈ p.floorSetIoi j₂ k₂) :
    (x : ℝ) - p.floorStart j₁ k₁ + p.floorStart j₁ (k₁ + 1) =
      (x : ℝ) - p.floorStart j₂ k₂ + p.floorStart j₂ (k₂ + 1) := by
  let j := max j₁ j₂
  obtain ⟨m₁, hm₁, hxm₁, hval₁⟩ := p.stage_refine_step j₁ (le_max_left j₁ j₂) hk₁ hx₁
  obtain ⟨m₂, hm₂, hxm₂, hval₂⟩ := p.stage_refine_step j₂ (le_max_right j₁ j₂) hk₂ hx₂
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    have hdisj := p.pairwiseDisjoint_floorSetIoi j
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_succ_lt hm₁)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_succ_lt hm₂))) hne
    exact Set.disjoint_left.mp hdisj hxm₁ hxm₂
  subst hm_eq
  exact hval₁.symm.trans hval₂

private lemma stage_prev_val_unique {j₁ j₂ k₁ k₂ : ℕ}
    (hk₁ : k₁ + 1 < p.height j₁) (hk₂ : k₂ + 1 < p.height j₂)
    {y : PhaseSpace} (hy₁ : y ∈ p.floorSetIoi j₁ (k₁ + 1))
    (hy₂ : y ∈ p.floorSetIoi j₂ (k₂ + 1)) :
    (y : ℝ) - p.floorStart j₁ (k₁ + 1) + p.floorStart j₁ k₁ =
      (y : ℝ) - p.floorStart j₂ (k₂ + 1) + p.floorStart j₂ k₂ := by
  let j := max j₁ j₂
  let x₁ : PhaseSpace := ⟨(y : ℝ) - p.floorStart j₁ (k₁ + 1) + p.floorStart j₁ k₁, by
    rw [mem_floorSetIoi_iff] at hy₁
    exact lt_of_le_of_lt (p.floorStart_nonneg j₁ (Nat.lt_of_succ_lt hk₁)) (by linarith [hy₁.1])⟩
  have hx₁_mem : x₁ ∈ p.floorSetIoi j₁ k₁ := by
    rw [mem_floorSetIoi_iff] at hy₁ ⊢
    exact ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  obtain ⟨m₁, hm₁, hym₁, hval₁⟩ := p.stage_refine_step j₁ (le_max_left j₁ j₂) hk₁ hx₁_mem
  have hy_in_m₁ : y ∈ p.floorSetIoi j (m₁ + 1) := by
    rw [mem_floorSetIoi_iff] at hym₁ ⊢
    have hy_eq : (y : ℝ) = (x₁ : ℝ) - p.floorStart j m₁ + p.floorStart j (m₁ + 1) := by
      have : (x₁ : ℝ) - p.floorStart j m₁ + p.floorStart j (m₁ + 1) =
          (x₁ : ℝ) - p.floorStart j₁ k₁ + p.floorStart j₁ (k₁ + 1) := hval₁
      have hx₁_def : (x₁ : ℝ) = (y : ℝ) - p.floorStart j₁ (k₁ + 1) + p.floorStart j₁ k₁ := rfl
      linarith
    rw [hy_eq]
    exact ⟨by linarith [hym₁.1], by linarith [hym₁.2]⟩
  let x₂ : PhaseSpace := ⟨(y : ℝ) - p.floorStart j₂ (k₂ + 1) + p.floorStart j₂ k₂, by
    rw [mem_floorSetIoi_iff] at hy₂
    exact lt_of_le_of_lt (p.floorStart_nonneg j₂ (Nat.lt_of_succ_lt hk₂)) (by linarith [hy₂.1])⟩
  have hx₂_mem : x₂ ∈ p.floorSetIoi j₂ k₂ := by
    rw [mem_floorSetIoi_iff] at hy₂ ⊢
    exact ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
  obtain ⟨m₂, hm₂, hym₂, hval₂⟩ := p.stage_refine_step j₂ (le_max_right j₁ j₂) hk₂ hx₂_mem
  have hy_in_m₂ : y ∈ p.floorSetIoi j (m₂ + 1) := by
    rw [mem_floorSetIoi_iff] at hym₂ ⊢
    have hy_eq : (y : ℝ) = (x₂ : ℝ) - p.floorStart j m₂ + p.floorStart j (m₂ + 1) := by
      have : (x₂ : ℝ) - p.floorStart j m₂ + p.floorStart j (m₂ + 1) =
          (x₂ : ℝ) - p.floorStart j₂ k₂ + p.floorStart j₂ (k₂ + 1) := hval₂
      have hx₂_def : (x₂ : ℝ) = (y : ℝ) - p.floorStart j₂ (k₂ + 1) + p.floorStart j₂ k₂ := rfl
      linarith
    rw [hy_eq]
    exact ⟨by linarith [hym₂.1], by linarith [hym₂.2]⟩
  have hm_eq : m₁ + 1 = m₂ + 1 := by
    by_contra hne
    have hdisj := p.pairwiseDisjoint_floorSetIoi j
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hm₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hm₂)) hne
    exact Set.disjoint_left.mp hdisj hy_in_m₁ hy_in_m₂
  have hm12 : m₁ = m₂ := Nat.succ.inj hm_eq
  subst hm12
  have hx₁_eq : (x₁ : ℝ) = (y : ℝ) - p.floorStart j (m₁ + 1) + p.floorStart j m₁ := by
    have : (x₁ : ℝ) - p.floorStart j m₁ + p.floorStart j (m₁ + 1) =
        (x₁ : ℝ) - p.floorStart j₁ k₁ + p.floorStart j₁ (k₁ + 1) := hval₁
    have hx₁_def : (x₁ : ℝ) = (y : ℝ) - p.floorStart j₁ (k₁ + 1) + p.floorStart j₁ k₁ := rfl
    linarith
  have hx₂_eq : (x₂ : ℝ) = (y : ℝ) - p.floorStart j (m₁ + 1) + p.floorStart j m₁ := by
    have : (x₂ : ℝ) - p.floorStart j m₁ + p.floorStart j (m₁ + 1) =
        (x₂ : ℝ) - p.floorStart j₂ k₂ + p.floorStart j₂ (k₂ + 1) := hval₂
    have hx₂_def : (x₂ : ℝ) = (y : ℝ) - p.floorStart j₂ (k₂ + 1) + p.floorStart j₂ k₂ := rfl
    linarith
  exact hx₁_eq.trans hx₂_eq.symm

private def fwdFun (x : PhaseSpace) : PhaseSpace :=
  let h := p.exists_stage_floor_fwd x
  let j := Classical.choose h
  let k := Classical.choose (Classical.choose_spec h)
  let spec := Classical.choose_spec (Classical.choose_spec h)
  ⟨(x : ℝ) - p.floorStart j k + p.floorStart j (k + 1), by
    have hx := spec.2
    rw [mem_floorSetIoi_iff] at hx
    exact lt_of_le_of_lt (p.floorStart_nonneg j spec.1) (by linarith [hx.1])⟩

private def bwdFun (y : PhaseSpace) : PhaseSpace :=
  let h := p.exists_stage_floor_bwd y
  let j := Classical.choose h
  let k := Classical.choose (Classical.choose_spec h)
  let spec := Classical.choose_spec (Classical.choose_spec h)
  ⟨(y : ℝ) - p.floorStart j (k + 1) + p.floorStart j k, by
    have hy := spec.2
    rw [mem_floorSetIoi_iff] at hy
    exact lt_of_le_of_lt (p.floorStart_nonneg j (Nat.lt_of_succ_lt spec.1)) (by linarith [hy.1])⟩

private lemma fwdFun_spec {j k : ℕ} (hk : k + 1 < p.height j) {x : PhaseSpace}
    (hx : x ∈ p.floorSetIoi j k) :
    (p.fwdFun x : ℝ) = (x : ℝ) - p.floorStart j k + p.floorStart j (k + 1) ∧
      p.fwdFun x ∈ p.floorSetIoi j (k + 1) := by
  let h := p.exists_stage_floor_fwd x
  let spec := Classical.choose_spec (Classical.choose_spec h)
  have hval : (p.fwdFun x : ℝ) = (x : ℝ) - p.floorStart j k + p.floorStart j (k + 1) :=
    p.stage_next_val_unique spec.1 hk spec.2 hx
  refine ⟨hval, ?_⟩
  rw [mem_floorSetIoi_iff] at hx ⊢
  rw [hval]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma bwdFun_spec {j k : ℕ} (hk : k + 1 < p.height j) {y : PhaseSpace}
    (hy : y ∈ p.floorSetIoi j (k + 1)) :
    (p.bwdFun y : ℝ) = (y : ℝ) - p.floorStart j (k + 1) + p.floorStart j k ∧
      p.bwdFun y ∈ p.floorSetIoi j k := by
  let h := p.exists_stage_floor_bwd y
  let spec := Classical.choose_spec (Classical.choose_spec h)
  have hval : (p.bwdFun y : ℝ) = (y : ℝ) - p.floorStart j (k + 1) + p.floorStart j k :=
    p.stage_prev_val_unique spec.1 hk spec.2 hy
  refine ⟨hval, ?_⟩
  rw [mem_floorSetIoi_iff] at hy ⊢
  rw [hval]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma bwdFun_fwdFun (x : PhaseSpace) : p.bwdFun (p.fwdFun x) = x := by
  obtain ⟨j, k, hk, hx⟩ := p.exists_stage_floor_fwd x
  obtain ⟨hfval, hfmem⟩ := p.fwdFun_spec hk hx
  obtain ⟨hbval, _⟩ := p.bwdFun_spec hk hfmem
  ext1
  linarith

private lemma fwdFun_bwdFun (y : PhaseSpace) : p.fwdFun (p.bwdFun y) = y := by
  obtain ⟨j, k, hk, hy⟩ := p.exists_stage_floor_bwd y
  obtain ⟨hbval, hbmem⟩ := p.bwdFun_spec hk hy
  obtain ⟨hfval, _⟩ := p.fwdFun_spec hk hbmem
  ext1
  linarith

private lemma measurable_fwdFun : Measurable p.fwdFun := by
  have hcoe : Measurable (fun x : PhaseSpace ↦ (p.fwdFun x : ℝ)) := by
    intro s hs
    have hcov : (fun x : PhaseSpace ↦ (p.fwdFun x : ℝ)) ⁻¹' s =
        ⋃ (j : ℕ) (k : ℕ), if hk : k + 1 < p.height j then
          p.floorSetIoi j k ∩
            ((fun x : PhaseSpace ↦ (x : ℝ) + (p.floorStart j (k + 1) - p.floorStart j k)) ⁻¹' s)
        else ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hfx
        obtain ⟨j, k, hk, hx⟩ := p.exists_stage_floor_fwd x
        refine ⟨j, k, ?_⟩
        rw [dite_eq_left hk]
        refine ⟨hx, ?_⟩
        rw [Set.mem_preimage]
        rwa [show (x : ℝ) + (p.floorStart j (k + 1) - p.floorStart j k) = (p.fwdFun x : ℝ) by
          linarith [(p.fwdFun_spec hk hx).1]]
      · rintro ⟨j, k, hmem⟩
        split_ifs at hmem with hk
        · rcases hmem with ⟨hx, hxs⟩
          rw [Set.mem_preimage] at hxs
          rwa [show (p.fwdFun x : ℝ) = (x : ℝ) + (p.floorStart j (k + 1) - p.floorStart j k) by
            linarith [(p.fwdFun_spec hk hx).1]]
        · exact False.elim hmem
    rw [hcov]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ ?_
    split_ifs with hk
    · exact (p.measurableSet_floorSetIoi j k).inter ((measurable_subtype_coe.add_const _) hs)
    · exact MeasurableSet.empty
  exact hcoe.subtype_mk

private lemma measurable_bwdFun : Measurable p.bwdFun := by
  have hcoe : Measurable (fun y : PhaseSpace ↦ (p.bwdFun y : ℝ)) := by
    intro s hs
    have hcov : (fun y : PhaseSpace ↦ (p.bwdFun y : ℝ)) ⁻¹' s =
        ⋃ (j : ℕ) (k : ℕ), if hk : k + 1 < p.height j then
          p.floorSetIoi j (k + 1) ∩
            ((fun y : PhaseSpace ↦ (y : ℝ) + (p.floorStart j k - p.floorStart j (k + 1))) ⁻¹' s)
        else ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hby
        obtain ⟨j, k, hk, hy⟩ := p.exists_stage_floor_bwd y
        refine ⟨j, k, ?_⟩
        rw [dite_eq_left hk]
        refine ⟨hy, ?_⟩
        rw [Set.mem_preimage]
        rwa [show (y : ℝ) + (p.floorStart j k - p.floorStart j (k + 1)) = (p.bwdFun y : ℝ) by
          linarith [(p.bwdFun_spec hk hy).1]]
      · rintro ⟨j, k, hmem⟩
        split_ifs at hmem with hk
        · rcases hmem with ⟨hy, hys⟩
          rw [Set.mem_preimage] at hys
          rwa [show (p.bwdFun y : ℝ) = (y : ℝ) + (p.floorStart j k - p.floorStart j (k + 1)) by
            linarith [(p.bwdFun_spec hk hy).1]]
        · exact False.elim hmem
    rw [hcov]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ ?_
    split_ifs with hk
    · exact (p.measurableSet_floorSetIoi j (k + 1)).inter
        ((measurable_subtype_coe.add_const _) hs)
    · exact MeasurableSet.empty
  exact hcoe.subtype_mk

/-- The cutting-and-stacking measurable automorphism of `PhaseSpace` associated with `p`. -/
def equiv (p : RankOneParams) : PhaseSpace ≃ᵐ PhaseSpace where
  toFun := p.fwdFun
  invFun := p.bwdFun
  left_inv := p.bwdFun_fwdFun
  right_inv := p.fwdFun_bwdFun
  measurable_toFun := measurable_fwdFun p
  measurable_invFun := measurable_bwdFun p

theorem equiv_apply_floorSetIoi (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j)
    {x : PhaseSpace} (hx : x ∈ p.floorSetIoi j k) :
    (p.equiv x : ℝ) = (x : ℝ) - p.floorStart j k + p.floorStart j (k + 1) := by
  exact (p.fwdFun_spec hk hx).1

theorem equiv_mem_floorSetIoi (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j)
    {x : PhaseSpace} (hx : x ∈ p.floorSetIoi j k) :
    p.equiv x ∈ p.floorSetIoi j (k + 1) := by
  exact (p.fwdFun_spec hk hx).2

theorem equiv_symm_apply_floorSetIoi (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j)
    {y : PhaseSpace} (hy : y ∈ p.floorSetIoi j (k + 1)) :
    (p.equiv.symm y : ℝ) = (y : ℝ) - p.floorStart j (k + 1) + p.floorStart j k := by
  exact (p.bwdFun_spec hk hy).1

theorem equiv_symm_mem_floorSetIoi (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j)
    {y : PhaseSpace} (hy : y ∈ p.floorSetIoi j (k + 1)) :
    p.equiv.symm y ∈ p.floorSetIoi j k := by
  exact (p.bwdFun_spec hk hy).2

theorem image_equiv_floorSetIoi (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j) :
    (p.equiv : PhaseSpace → PhaseSpace) '' p.floorSetIoi j k = p.floorSetIoi j (k + 1) := by
  ext y
  refine ⟨?_,
    fun hy ↦ ⟨p.equiv.symm y, p.equiv_symm_mem_floorSetIoi j hk hy, p.equiv.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact p.equiv_mem_floorSetIoi j hk hx

private lemma phaseVol_preimage_floor_eq (j : ℕ) {k : ℕ} (hk : k + 1 < p.height j)
    {E : Set PhaseSpace} (_hEm : MeasurableSet E) :
    phaseVol (((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ p.floorSetIoi j k) =
      phaseVol (E ∩ p.floorSetIoi j (k + 1)) := by
  let c : ℝ := p.floorStart j (k + 1) - p.floorStart j k
  rw [phaseVol_apply, phaseVol_apply]
  have himg : (Subtype.val : PhaseSpace → ℝ) ''
      (((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ p.floorSetIoi j k) =
      (fun r : ℝ ↦ r + c) ⁻¹'
        ((Subtype.val : PhaseSpace → ℝ) '' (E ∩ p.floorSetIoi j (k + 1))) := by
    ext r
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxE, hxk⟩, rfl⟩
      refine ⟨p.equiv x, ⟨hxE, p.equiv_mem_floorSetIoi j hk hxk⟩, ?_⟩
      dsimp only [c]
      linarith [p.equiv_apply_floorSetIoi j hk hxk]
    · rintro ⟨y, ⟨hyE, hyk⟩, hrc⟩
      have hxb := p.equiv_symm_mem_floorSetIoi j hk hyk
      have hxval := p.equiv_symm_apply_floorSetIoi j hk hyk
      have hxeq : (p.equiv.symm y : ℝ) = r := by dsimp only [c] at hrc; linarith
      refine ⟨p.equiv.symm y, ⟨?_, hxb⟩, hxeq⟩
      simpa using hyE
  rw [himg, measure_preimage_add_right volume c]

/-- The cutting-and-stacking transformation `p.equiv` preserves `phaseVol`. -/
theorem measurePreserving : MeasurePreserving p.equiv phaseVol phaseVol := by
  refine ⟨p.equiv.measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply p.equiv.measurable hE]
  let dom : ℕ → Set PhaseSpace := fun j ↦
    ⋃ k ∈ Finset.range (p.height j - 1), p.floorSetIoi j k
  let cod : ℕ → Set PhaseSpace := fun j ↦
    ⋃ k ∈ Finset.range (p.height j - 1), p.floorSetIoi j (k + 1)
  have hdom_union : (⋃ j : ℕ, dom j) = Set.univ := by
    ext x
    simp only [dom, Set.mem_iUnion, Set.mem_univ, iff_true, Finset.mem_range, exists_prop]
    obtain ⟨j, k, hk, hx⟩ := p.exists_stage_floor_fwd x
    exact ⟨j, k, by omega, hx⟩
  have hcod_union : (⋃ j : ℕ, cod j) = Set.univ := by
    ext y
    simp only [cod, Set.mem_iUnion, Set.mem_univ, iff_true, Finset.mem_range, exists_prop]
    obtain ⟨j, k, hk, hy⟩ := p.exists_stage_floor_bwd y
    exact ⟨j, k, by omega, hy⟩
  have hdom_mono : Monotone dom := by
    refine monotone_nat_of_le_succ fun j x hx ↦ ?_
    simp only [dom, Set.mem_iUnion, Finset.mem_range, exists_prop] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    rw [p.floorSetIoi_eq_biUnion_cols j (by omega), Set.mem_iUnion₂] at hxk
    obtain ⟨c, hc, hxc⟩ := hxk
    rw [Finset.mem_range] at hc
    have hlt : p.colStart j c + k + 1 < p.height (j + 1) :=
      p.colStart_add_lt_top j ⟨c, hc⟩ (by omega : k < p.height j)
    exact ⟨p.colStart j c + k, by omega, hxc⟩
  have hcod_mono : Monotone cod := by
    refine monotone_nat_of_le_succ fun j y hy ↦ ?_
    simp only [cod, Set.mem_iUnion, Finset.mem_range, exists_prop] at hy ⊢
    obtain ⟨k, hk, hyk⟩ := hy
    have hk1 : k + 1 < p.height j := by omega
    rw [p.floorSetIoi_eq_biUnion_cols j hk1, Set.mem_iUnion₂] at hyk
    obtain ⟨c, hc, hyc⟩ := hyk
    rw [Finset.mem_range] at hc
    have hlt : p.colStart j c + (k + 1) + 1 < p.height (j + 1) :=
      p.colStart_add_lt_top j ⟨c, hc⟩ hk1
    refine ⟨p.colStart j c + k, by omega, ?_⟩
    simpa [add_assoc] using hyc
  have hstage_eq : ∀ j : ℕ,
      phaseVol (((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ dom j) =
        phaseVol (E ∩ cod j) := fun j ↦ by
    have h1 : (((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ dom j) =
        ⋃ k ∈ Finset.range (p.height j - 1),
          ((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ p.floorSetIoi j k := by
      simp only [dom, Set.inter_iUnion]
    have h2 : (E ∩ cod j) =
        ⋃ k ∈ Finset.range (p.height j - 1), E ∩ p.floorSetIoi j (k + 1) := by
      simp only [cod, Set.inter_iUnion]
    have hd1 : ((Finset.range (p.height j - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun k ↦ ((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ p.floorSetIoi j k := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      exact (p.pairwiseDisjoint_floorSetIoi j
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) hne).mono
        Set.inter_subset_right Set.inter_subset_right
    have hd2 : ((Finset.range (p.height j - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun k ↦ E ∩ p.floorSetIoi j (k + 1) := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      exact (p.pairwiseDisjoint_floorSetIoi j
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (by omega : k₁ + 1 ≠ k₂ + 1)).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [h1, h2, measure_biUnion_finset hd1
        (fun k _ ↦ (hE.preimage p.equiv.measurable).inter (p.measurableSet_floorSetIoi j k)),
      measure_biUnion_finset hd2
        (fun k _ ↦ hE.inter (p.measurableSet_floorSetIoi j (k + 1)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact p.phaseVol_preimage_floor_eq j (by omega) hE
  have ht1 : Tendsto (fun j ↦ phaseVol (((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ dom j))
      atTop (𝓝 (phaseVol ((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E))) := by
    have hconv : (⋃ j : ℕ, ((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ dom j) =
        ((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) := by
      rw [← Set.inter_iUnion, hdom_union, Set.inter_univ]
    have ht := tendsto_measure_iUnion_atTop (μ := phaseVol)
      (s := fun j ↦ ((p.equiv : PhaseSpace → PhaseSpace) ⁻¹' E) ∩ dom j)
      fun j₁ j₂ hj ↦ Set.inter_subset_inter_right _ (hdom_mono hj)
    rwa [hconv] at ht
  have ht2 : Tendsto (fun j ↦ phaseVol (E ∩ cod j)) atTop (𝓝 (phaseVol E)) := by
    have hconv : (⋃ j : ℕ, E ∩ cod j) = E := by
      rw [← Set.inter_iUnion, hcod_union, Set.inter_univ]
    have ht := tendsto_measure_iUnion_atTop (μ := phaseVol)
      (s := fun j ↦ E ∩ cod j)
      fun j₁ j₂ hj ↦ Set.inter_subset_inter_right _ (hcod_mono hj)
    rwa [hconv] at ht
  exact tendsto_nhds_unique ht1 (ht2.congr' (Eventually.of_forall fun j ↦ (hstage_eq j).symm))

/-- The inverse automorphism `p.equiv.symm` also preserves `phaseVol`. -/
theorem measurePreserving_symm : MeasurePreserving p.equiv.symm phaseVol phaseVol :=
  p.measurePreserving.symm p.equiv

/-! ### 2. Action of Iterates on Tower Floors -/

theorem iterate_apply_floorSetIoi (j : ℕ) :
    ∀ {i k : ℕ}, i + k < p.height j → ∀ {x : PhaseSpace}, x ∈ p.floorSetIoi j i →
      ((p.equiv^[k] x : PhaseSpace) : ℝ) = (x : ℝ) - p.floorStart j i + p.floorStart j (i + k) ∧
        (p.equiv^[k] x : PhaseSpace) ∈ p.floorSetIoi j (i + k) := by
  intro i k
  induction k generalizing i with
  | zero =>
    intro _ x hx
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, sub_add_cancel]
    exact ⟨by simp, hx⟩
  | succ k ih =>
    intro hik x hx
    have hi1 : i + 1 < p.height j := by omega
    have hx1 := p.equiv_mem_floorSetIoi j hi1 hx
    have hxval := p.equiv_apply_floorSetIoi j hi1 hx
    rw [Function.iterate_succ_apply]
    obtain ⟨hval', hmem'⟩ := ih (by omega : (i + 1) + k < p.height j) hx1
    rw [show i + 1 + k = i + (k + 1) by omega] at hval' hmem'
    exact ⟨by linarith, hmem'⟩

theorem image_iterate_floorSetIoi (j : ℕ) {i k : ℕ} (hik : i + k < p.height j) :
    ((p.equiv : PhaseSpace → PhaseSpace)^[k]) '' p.floorSetIoi j i =
      p.floorSetIoi j (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, Set.image_comp]
    have hi1 : i + 1 < p.height j := by omega
    have himg1 : (p.equiv : PhaseSpace → PhaseSpace) '' p.floorSetIoi j i =
        p.floorSetIoi j (i + 1) := p.image_equiv_floorSetIoi j hi1
    rw [himg1, ih (by omega), show i + 1 + k = i + (k + 1) by omega]

theorem preimage_iterate_floorSetIoi (j : ℕ) {i k : ℕ} (hik : i + k < p.height j) :
    ((p.equiv : PhaseSpace → PhaseSpace)^[k]) ⁻¹' p.floorSetIoi j (i + k) =
      p.floorSetIoi j i := by
  rw [← p.image_iterate_floorSetIoi j hik, (p.equiv.bijective.iterate k).injective.preimage_image]

/-! ### 3. $L^2(\mathrm{phaseVol})$ Totality of Stage-Floor Indicators -/

theorem volume_floorSetIoi_ne_top (j i : ℕ) : phaseVol (p.floorSetIoi j i) ≠ ⊤ := by
  rw [p.volume_floorSetIoi]
  exact ENNReal.ofReal_ne_top

private lemma indicatorConstLp_eq_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (f : ℕ → Set α) (hd : (s : Set ℕ).PairwiseDisjoint f)
    (hm : ∀ i, MeasurableSet (f i)) (hfin : ∀ i, μ (f i) ≠ ∞)
    (hunm : MeasurableSet (⋃ i ∈ s, f i)) (hunfin : μ (⋃ i ∈ s, f i) ≠ ∞) (c : ℂ) :
    indicatorConstLp 2 hunm hunfin c =
      ∑ i ∈ s, indicatorConstLp 2 (hm i) (hfin i) c := by
  induction s using Finset.induction_on with
  | empty =>
    have hun : (⋃ i ∈ (∅ : Finset ℕ), f i) = ∅ := by simp
    simp only [hun, indicatorConstLp_empty, Finset.sum_empty]
  | @insert a s ha ih =>
    have hdisj : (s : Set ℕ).PairwiseDisjoint f :=
      hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hunm' : MeasurableSet (⋃ i ∈ s, f i) :=
      Finset.measurableSet_biUnion s fun i _ ↦ hm i
    have hunfin' : μ (⋃ i ∈ s, f i) ≠ ∞ :=
      ne_top_of_le_ne_top hunfin
        (measure_mono (Set.biUnion_subset_biUnion_left (Finset.subset_insert a s)))
    have hda : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    have hunfin_u : μ (f a ∪ ⋃ i ∈ s, f i) ≠ ∞ := by rwa [← Finset.set_biUnion_insert]
    have hsplit : indicatorConstLp 2 hunm hunfin c =
        indicatorConstLp 2 ((hm a).union hunm') hunfin_u c := by
      congr 1
      exact Finset.set_biUnion_insert a s f
    rw [hsplit, indicatorConstLp_disjoint_union (hm a) hunm' (hfin a) hunfin' hda c,
      Finset.sum_insert ha, ih hdisj hunm' hunfin']

theorem dense_span_floorSetIoi_indicator :
    Dense (Submodule.span ℂ { f : Lp ℂ 2 phaseVol |
      ∃ (j i : ℕ), i < p.height j ∧
        f = indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
          (p.volume_floorSetIoi_ne_top j i) (1 : ℂ) } : Set (Lp ℂ 2 phaseVol)) := by
  classical
  let F : Set (Lp ℂ 2 phaseVol) := { f : Lp ℂ 2 phaseVol |
    ∃ (j i : ℕ), i < p.height j ∧
      f = indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
        (p.volume_floorSetIoi_ne_top j i) (1 : ℂ) }
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ F
  have hIoc_mem : ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b),
      indicatorConstLp 2
        ((measurableSet_Ioc.preimage measurable_subtype_coe :
          MeasurableSet ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b)))
        (by rw [phaseVol_preimage_Ioc ha hab]; exact ENNReal.ofReal_ne_top) (1 : ℂ) ∈
        S.topologicalClosure := by
    intro a b ha hab
    let E : Set PhaseSpace := (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b
    have hEm : MeasurableSet E := measurableSet_Ioc.preimage measurable_subtype_coe
    have hEfin : phaseVol E ≠ ⊤ := by
      rw [phaseVol_preimage_Ioc ha hab]; exact ENNReal.ofReal_ne_top
    change indicatorConstLp 2 hEm hEfin (1 : ℂ) ∈ (S.topologicalClosure : Set (Lp ℂ 2 phaseVol))
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hev : ∀ᶠ j in atTop,
        b ≤ p.totalLen j ∧ Real.sqrt (3 * p.floorLen j) < ε := by
      refine (p.htend.eventually (eventually_ge_atTop b)).and ?_
      have hmul : Tendsto (fun j ↦ (3 : ℝ) * p.floorLen j) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul p.tendsto_floorLen
      have h0 : Tendsto (fun j ↦ Real.sqrt (3 * p.floorLen j)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmul
      exact h0.eventually (eventually_lt_nhds hε)
    obtain ⟨j, hjB, hjε⟩ := hev.exists
    let idx : Finset ℕ := (Finset.range (p.height j)).filter fun i ↦
      p.floorStart j i + p.floorLen j ≤ b ∧ a ≤ p.floorStart j i
    let approx : Lp ℂ 2 phaseVol := ∑ i ∈ idx,
      indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
        (p.volume_floorSetIoi_ne_top j i) (1 : ℂ)
    have happrox_mem : approx ∈ S := S.sum_mem fun i hi ↦
      Submodule.subset_span ⟨j, i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, rfl⟩
    refine ⟨approx, happrox_mem, ?_⟩
    rw [dist_eq_norm]
    let U : Set PhaseSpace := ⋃ i ∈ idx, p.floorSetIoi j i
    have hUm : MeasurableSet U :=
      Finset.measurableSet_biUnion idx fun i _ ↦ p.measurableSet_floorSetIoi j i
    have hUsub : U ⊆ E := Set.iUnion₂_subset fun i hi x hx ↦ by
      have hfl := (Finset.mem_filter.mp hi).2
      rw [mem_floorSetIoi_iff] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hUfin : phaseVol U ≠ ⊤ := ne_top_of_le_ne_top hEfin (measure_mono hUsub)
    have happrox_eq : approx = indicatorConstLp 2 hUm hUfin (1 : ℂ) := by
      have hdisj : (idx : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) :=
        fun i₁ h₁ i₂ h₂ hne ↦ p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_filter.mp h₁).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp h₂).1) hne
      exact (indicatorConstLp_eq_sum_finset idx (p.floorSetIoi j) hdisj
        (p.measurableSet_floorSetIoi j) (p.volume_floorSetIoi_ne_top j) hUm hUfin (1 : ℂ)).symm
    have hDUfin : phaseVol (E \ U) ≠ ⊤ :=
      ne_top_of_le_ne_top hEfin (measure_mono Set.sdiff_subset)
    have hsplit : indicatorConstLp 2 hEm hEfin (1 : ℂ) =
        indicatorConstLp 2 hUm hUfin (1 : ℂ) +
        indicatorConstLp 2 (hEm.diff hUm) hDUfin (1 : ℂ) := by
      rw [← indicatorConstLp_disjoint_union hUm (hEm.diff hUm) hUfin hDUfin
        disjoint_sdiff_self_right]
      congr 1
      exact (Set.union_sdiff_cancel hUsub).symm
    have hsub_ind : indicatorConstLp 2 hEm hEfin (1 : ℂ) - approx =
        indicatorConstLp 2 (hEm.diff hUm) hDUfin (1 : ℂ) := by
      rw [happrox_eq, hsplit]
      abel
    rw [hsub_ind, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      measureReal_def, ENNReal.toReal_ofNat,
      (Real.sqrt_eq_rpow (phaseVol (E \ U)).toReal).symm]
    have hdiff_sub : (E \ U) ⊆
        (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a (a + p.floorLen j) ∪
        (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc (b - p.floorLen j) (b + p.floorLen j) := by
      intro x ⟨hxE, hxU⟩
      rw [Set.mem_preimage, Set.mem_Ioc] at hxE
      have hxt : x ∈ p.towerSet j := ⟨x.2, hxE.2.trans hjB⟩
      rw [← p.biUnion_floorSetIoi j, Set.mem_iUnion₂] at hxt
      obtain ⟨i, hi, hxi⟩ := hxt
      rw [Finset.mem_range] at hi
      have hnot_idx : i ∉ idx := fun hmem ↦ hxU (Set.mem_iUnion₂.mpr ⟨i, hmem, hxi⟩)
      rw [Finset.mem_filter, Finset.mem_range, not_and, not_and] at hnot_idx
      rw [mem_floorSetIoi_iff] at hxi
      by_cases ha_lt : a ≤ p.floorStart j i
      · have hgt : b < p.floorStart j i + p.floorLen j := by
          by_contra hle
          exact hnot_idx hi (not_lt.mp hle) ha_lt
        exact Or.inr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      · exact Or.inl ⟨hxE.1, by linarith [hxi.2]⟩
    have hmeas_diff : (phaseVol (E \ U)).toReal ≤ 3 * p.floorLen j := by
      have hL := (p.floorLen_pos j).le
      have h1 : phaseVol ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a (a + p.floorLen j)) =
          ENNReal.ofReal (p.floorLen j) := by
        simpa [add_sub_cancel_left] using
          phaseVol_preimage_Ioc ha (le_add_of_nonneg_right hL)
      have h2 : phaseVol
          ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc (b - p.floorLen j) (b + p.floorLen j)) ≤
          ENNReal.ofReal (2 * p.floorLen j) := by
        rw [phaseVol_apply]
        refine (measure_mono (Set.image_preimage_subset _ _)).trans ?_
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hle : phaseVol (E \ U) ≤ ENNReal.ofReal (3 * p.floorLen j) := by
        refine (measure_mono hdiff_sub).trans ((measure_union_le _ _).trans ?_)
        rw [h1]
        calc ENNReal.ofReal (p.floorLen j) + phaseVol ((Subtype.val : PhaseSpace → ℝ) ⁻¹'
              Set.Ioc (b - p.floorLen j) (b + p.floorLen j))
            ≤ ENNReal.ofReal (p.floorLen j) + ENNReal.ofReal (2 * p.floorLen j) :=
              add_le_add le_rfl h2
          _ = ENNReal.ofReal (3 * p.floorLen j) := by
            rw [← ENNReal.ofReal_add hL (by positivity)]
            congr 1
            ring
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    exact (Real.sqrt_le_sqrt hmeas_diff).trans_lt hjε
  have hS_eq_top : S.topologicalClosure = ⊤ := by
    have horth_bot : S.topologicalClosureᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro φ hφ
      have hφ_Ioc : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
          ∫ x in (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b, (φ x : ℂ) ∂phaseVol = 0 := by
        intro a b ha hab
        have hmem := hIoc_mem a b ha hab
        have horth := (Submodule.mem_orthogonal' S.topologicalClosure φ).mp hφ _ hmem
        have hEm : MeasurableSet ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b) :=
          measurableSet_Ioc.preimage measurable_subtype_coe
        have hEfin : phaseVol ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b) ≠ ⊤ := by
          rw [phaseVol_preimage_Ioc ha hab]; exact ENNReal.ofReal_ne_top
        have horth' : ⟪indicatorConstLp 2 hEm hEfin (1 : ℂ), φ⟫_ℂ = 0 := by
          rw [← inner_conj_symm, horth, map_zero]
        rw [L2.inner_indicatorConstLp_one hEm hEfin φ] at horth'
        exact horth'
      have hφ_ae_Tn : ∀ n : ℕ,
          (φ : PhaseSpace → ℂ) =ᵐ[phaseVol.restrict
            ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (n : ℝ))] 0 := by
        intro n
        let T : Set PhaseSpace := (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (n : ℝ)
        have hTm : MeasurableSet T := measurableSet_Ioc.preimage measurable_subtype_coe
        have hTfin : phaseVol T ≠ ⊤ := by
          rw [phaseVol_preimage_Ioc le_rfl (Nat.cast_nonneg n)]; exact ENNReal.ofReal_ne_top
        have hIntT : IntegrableOn (fun x : PhaseSpace ↦ (φ x : ℂ)) T phaseVol :=
          integrableOn_Lp_of_measure_ne_top φ fact_one_le_two_ennreal.elim hTfin
        have hborel_zero : ∀ s : Set ℝ, MeasurableSet s →
            ∫ x in T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' s), (φ x : ℂ) ∂phaseVol = 0 := by
          intro s hs
          induction s, hs using MeasurableSpace.induction_on_inter
              (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc (id : ℝ → ℝ) id) with
          | empty => simp
          | basic s hs =>
            rcases hs with ⟨a, b, _, rfl⟩
            have hinter : T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc a b) =
                (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc (max a 0) (min b (n : ℝ)) := by
              ext x
              simp only [T, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc,
                max_lt_iff, le_min_iff]
              tauto
            rw [hinter]
            rcases le_total (min b (n : ℝ)) (max a 0) with hle | hge
            · rw [Set.Ioc_eq_empty_of_le hle, Set.preimage_empty, setIntegral_empty]
            · exact hφ_Ioc (max a 0) (min b (n : ℝ)) (le_max_right a 0) hge
          | compl s hs ih =>
            have hdisj : Disjoint (T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' s))
                (T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' sᶜ)) :=
              disjoint_left.mpr fun x ⟨_, hx⟩ ⟨_, hxc⟩ ↦ hxc hx
            have hunion : T = (T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' s)) ∪
                (T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' sᶜ)) := by
              ext x
              simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
              tauto
            have hT_eq : ∫ x in T, (φ x : ℂ) ∂phaseVol = 0 := by
              simpa [T] using hφ_Ioc 0 (n : ℝ) le_rfl (Nat.cast_nonneg n)
            have hadd : ∫ x in T, (φ x : ℂ) ∂phaseVol =
                (∫ x in T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' s), (φ x : ℂ) ∂phaseVol) +
                (∫ x in T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' sᶜ), (φ x : ℂ) ∂phaseVol) := by
              nth_rw 1 [hunion]
              exact setIntegral_union hdisj
                (hTm.inter (hs.compl.preimage measurable_subtype_coe))
                (hIntT.mono_set Set.inter_subset_left) (hIntT.mono_set Set.inter_subset_left)
            rw [hT_eq, ih, zero_add] at hadd
            exact hadd.symm
          | iUnion f hdisj hf ih =>
            have hunion : T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' ⋃ k, f k) =
                ⋃ k, (T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' f k)) := by
              simp only [Set.preimage_iUnion, Set.inter_iUnion]
            have hdisj' : Pairwise
                (Function.onFun Disjoint fun k ↦ T ∩ ((Subtype.val : PhaseSpace → ℝ) ⁻¹' f k)) :=
              fun i j hij ↦ (hdisj hij).preimage (Subtype.val : PhaseSpace → ℝ) |>.mono
                Set.inter_subset_right Set.inter_subset_right
            rw [hunion, integral_iUnion
              (fun k ↦ hTm.inter ((hf k).preimage measurable_subtype_coe))
              hdisj' (by rw [← hunion]; exact hIntT.mono_set Set.inter_subset_left)]
            simp [ih]
        have hae_res : (φ : PhaseSpace → ℂ) =ᵐ[(phaseVol.restrict T).restrict Set.univ] 0 := by
          refine ae_eq_zero_restrict_of_forall_setIntegral_eq_zero (μ := phaseVol.restrict T)
            (fun A hAm _ ↦ by
              rw [IntegrableOn, Measure.restrict_restrict hAm]
              exact hIntT.mono_set Set.inter_subset_right)
            (fun A hAm _ ↦ by
              have hs : MeasurableSet ((Subtype.val : PhaseSpace → ℝ) '' A) :=
                (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hAm
              have hpre : (Subtype.val : PhaseSpace → ℝ) ⁻¹'
                  ((Subtype.val : PhaseSpace → ℝ) '' A) = A :=
                Subtype.coe_injective.preimage_image A
              rw [Measure.restrict_restrict hAm, Set.inter_comm _ T, ← hpre]
              exact hborel_zero _ hs)
            MeasurableSet.univ (by
              rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
              exact hTfin)
        rwa [Measure.restrict_univ] at hae_res
      have hae0 : (φ : PhaseSpace → ℂ) =ᵐ[phaseVol] 0 := by
        rw [EventuallyEq, ae_iff]
        have hnull : {x : PhaseSpace | ¬(φ x : ℂ) = (0 : PhaseSpace → ℂ) x} =
            ⋃ n : ℕ, {x : PhaseSpace |
              x ∈ (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (n : ℝ) ∧
                ¬(φ x : ℂ) = (0 : PhaseSpace → ℂ) x} := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioc]
          exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge (x : ℝ); ⟨n, ⟨x.2, hn⟩, hx⟩,
            fun ⟨_, _, hx⟩ ↦ hx⟩
        rw [hnull]
        refine measure_iUnion_null fun n ↦ ?_
        have hn := hφ_ae_Tn n
        rw [EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.preimage measurable_subtype_coe),
          ae_iff] at hn
        convert hn using 2
        ext x
        simp [not_imp, and_assoc]
      exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 phaseVol).symm)
    rw [← S.topologicalClosure.orthogonal_orthogonal, horth_bot, Submodule.bot_orthogonal_eq_top]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hS_eq_top

/-! ### 4. Ergodicity and Nullity -/

private lemma memLp_indicator_of_memLp {f : Lp ℂ 2 phaseVol}
    {B : Set PhaseSpace} (hBm : MeasurableSet B) :
    MemLp (B.indicator (f : PhaseSpace → ℂ)) 2 phaseVol :=
  (Lp.memLp f).indicator hBm.nullMeasurableSet

private noncomputable def indicatorCLM (B : Set PhaseSpace) (hBm : MeasurableSet B) :
    Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_indicator_of_memLp hBm).toLp (B.indicator (f : PhaseSpace → ℂ))
      map_add' := fun f g ↦ by
        ext1
        have hfg := (memLp_indicator_of_memLp (f := f + g) hBm).coeFn_toLp
        have hf := (memLp_indicator_of_memLp (f := f) hBm).coeFn_toLp
        have hg := (memLp_indicator_of_memLp (f := g) hBm).coeFn_toLp
        filter_upwards [hfg, Lp.coeFn_add
            ((memLp_indicator_of_memLp (f := f) hBm).toLp (B.indicator (f : PhaseSpace → ℂ)))
            ((memLp_indicator_of_memLp (f := g) hBm).toLp (B.indicator (g : PhaseSpace → ℂ))),
          hf, hg, Lp.coeFn_add f g] with x hfg' hadd hf' hg' hadd'
        rw [hfg', hadd]
        change B.indicator ((f + g : Lp ℂ 2 phaseVol) : PhaseSpace → ℂ) x =
          ((memLp_indicator_of_memLp (f := f) hBm).toLp (B.indicator (f : PhaseSpace → ℂ)) :
            PhaseSpace → ℂ) x +
          ((memLp_indicator_of_memLp (f := g) hBm).toLp (B.indicator (g : PhaseSpace → ℂ)) :
            PhaseSpace → ℂ) x
        rw [hf', hg']
        by_cases hx : x ∈ B
        · simp only [hx, Set.indicator_of_mem]
          exact hadd'
        · simp [hx]
      map_smul' := fun c f ↦ by
        ext1
        have hcf := (memLp_indicator_of_memLp (f := c • f) hBm).coeFn_toLp
        have hf := (memLp_indicator_of_memLp (f := f) hBm).coeFn_toLp
        filter_upwards [hcf, Lp.coeFn_smul c
            ((memLp_indicator_of_memLp (f := f) hBm).toLp (B.indicator (f : PhaseSpace → ℂ))),
          hf, Lp.coeFn_smul c f] with x hcf' hsm hf' hcf''
        simp only [RingHom.id_apply]
        rw [hcf', hsm]
        change B.indicator ((c • f : Lp ℂ 2 phaseVol) : PhaseSpace → ℂ) x =
          c • ((memLp_indicator_of_memLp (f := f) hBm).toLp (B.indicator (f : PhaseSpace → ℂ)) :
            PhaseSpace → ℂ) x
        rw [hf']
        by_cases hx : x ∈ B <;> simp [hx, hcf''] }
    1
    (fun f ↦ by
      rw [one_mul]
      change ‖(memLp_indicator_of_memLp hBm).toLp (B.indicator (f : PhaseSpace → ℂ))‖ ≤ ‖f‖
      rw [Lp.norm_toLp (B.indicator (f : PhaseSpace → ℂ)) (memLp_indicator_of_memLp hBm),
        Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (f : PhaseSpace → ℂ) hBm.nullMeasurableSet))

private lemma inner_indicatorCLM_indicatorConstLp {B G : Set PhaseSpace}
    (hBm : MeasurableSet B) (hGm : MeasurableSet G) (hGfin : phaseVol G ≠ ⊤) :
    ⟪indicatorCLM B hBm (indicatorConstLp 2 hGm hGfin (1 : ℂ)),
      indicatorConstLp 2 hGm hGfin (1 : ℂ)⟫_ℂ =
      ((phaseVol (G ∩ B)).toReal : ℂ) := by
  let g := indicatorConstLp 2 hGm hGfin (1 : ℂ)
  change ⟪indicatorCLM B hBm g, g⟫_ℂ = _
  rw [L2.inner_def]
  have hae : (fun x : PhaseSpace ↦ ⟪(indicatorCLM B hBm g x : ℂ), (g x : ℂ)⟫_ℂ) =ᵐ[phaseVol]
      fun x : PhaseSpace ↦ (((G ∩ B).indicator (1 : PhaseSpace → ℝ) x : ℝ) : ℂ) := by
    have h1 := (memLp_indicator_of_memLp (f := g) hBm).coeFn_toLp
    have h2 : (g : PhaseSpace → ℂ) =ᵐ[phaseVol] G.indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hGm) (hμs := hGfin) (c := (1 : ℂ))
    filter_upwards [h1, h2] with x h1' h2'
    rw [RCLike.inner_apply]
    have h1'' : ((indicatorCLM B hBm g : Lp ℂ 2 phaseVol) : PhaseSpace → ℂ) x =
        B.indicator (g : PhaseSpace → ℂ) x := h1'
    by_cases hxG : x ∈ G <;> by_cases hxB : x ∈ B <;> simp [h1'', h2', hxG, hxB]
  rw [integral_congr_ae hae, integral_complex_ofReal, integral_indicator_one (hGm.inter hBm),
    Measure.real]

private lemma indicatorCLM_univ (f : Lp ℂ 2 phaseVol) :
    indicatorCLM Set.univ MeasurableSet.univ f = f := by
  ext1
  have h1 := (memLp_indicator_of_memLp (f := f) MeasurableSet.univ).coeFn_toLp
  filter_upwards [h1] with x hx
  dsimp only [indicatorCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hx, Set.indicator_univ]

private lemma inner_indicatorConstLp_self {G : Set PhaseSpace}
    (hGm : MeasurableSet G) (hGfin : phaseVol G ≠ ⊤) :
    ⟪indicatorConstLp 2 hGm hGfin (1 : ℂ), indicatorConstLp 2 hGm hGfin (1 : ℂ)⟫_ℂ =
      ((phaseVol G).toReal : ℂ) := by
  have h := inner_indicatorCLM_indicatorConstLp MeasurableSet.univ hGm hGfin
  simp only [Set.inter_univ, indicatorCLM_univ] at h
  exact h

private lemma iterate_preimage_ae_eq (B : Set PhaseSpace)
    (hBinv : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' B =ᵐ[phaseVol] B) (i : ℕ) :
    ((p.equiv : PhaseSpace → PhaseSpace)^[i]) ⁻¹' B =ᵐ[phaseVol] B := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ']
    exact ((p.measurePreserving.iterate i).quasiMeasurePreserving.preimage_ae_eq hBinv).trans ih

private lemma measure_inter_floorSetIoi_eq (B : Set PhaseSpace) (hBm : MeasurableSet B)
    (hBinv : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' B =ᵐ[phaseVol] B)
    (j : ℕ) {i : ℕ} (hi : i < p.height j) :
    phaseVol (p.floorSetIoi j i ∩ B) = phaseVol (p.floorSetIoi j 0 ∩ B) := by
  have himp : MeasurePreserving ((p.equiv : PhaseSpace → PhaseSpace)^[i]) phaseVol phaseVol :=
    p.measurePreserving.iterate i
  have hinv_i : ((p.equiv : PhaseSpace → PhaseSpace)^[i]) ⁻¹' B =ᵐ[phaseVol] B :=
    p.iterate_preimage_ae_eq B hBinv i
  have hpre : ((p.equiv : PhaseSpace → PhaseSpace)^[i]) ⁻¹' (p.floorSetIoi j i ∩ B) =ᵐ[phaseVol]
      (p.floorSetIoi j 0 ∩ B) := by
    rw [Set.preimage_inter]
    have hfl : ((p.equiv : PhaseSpace → PhaseSpace)^[i]) ⁻¹' p.floorSetIoi j i =
        p.floorSetIoi j 0 := by
      simpa using p.preimage_iterate_floorSetIoi j (i := 0) (k := i) (by omega)
    rw [hfl]
    filter_upwards [hinv_i] with x hx
    simp only [Set.mem_inter_iff]
    exact and_congr_right fun _ ↦ hx
  rw [← himp.measure_preimage ((p.measurableSet_floorSetIoi j i).inter hBm).nullMeasurableSet,
    measure_congr hpre]

private lemma inner_indicatorCLM_floorSetIoi (B : Set PhaseSpace) (hBm : MeasurableSet B)
    (hBinv : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' B =ᵐ[phaseVol] B)
    (J k₁ k₂ : ℕ) (hk₁ : k₁ < p.height J) (hk₂ : k₂ < p.height J) :
    ⟪indicatorCLM B hBm (indicatorConstLp 2 (p.measurableSet_floorSetIoi J k₁)
        (p.volume_floorSetIoi_ne_top J k₁) (1 : ℂ)),
      indicatorConstLp 2 (p.measurableSet_floorSetIoi J k₂)
        (p.volume_floorSetIoi_ne_top J k₂) (1 : ℂ)⟫_ℂ =
      if k₁ = k₂ then ((phaseVol (p.floorSetIoi J 0 ∩ B)).toReal : ℂ) else 0 := by
  by_cases h12 : k₁ = k₂
  · subst h12
    simp only [↓reduceIte]
    rw [inner_indicatorCLM_indicatorConstLp hBm (p.measurableSet_floorSetIoi J k₁)
      (p.volume_floorSetIoi_ne_top J k₁), p.measure_inter_floorSetIoi_eq B hBm hBinv J hk₁]
  · simp only [h12, ↓reduceIte]
    let f₁ := indicatorConstLp 2 (p.measurableSet_floorSetIoi J k₁)
      (p.volume_floorSetIoi_ne_top J k₁) (1 : ℂ)
    let f₂ := indicatorConstLp 2 (p.measurableSet_floorSetIoi J k₂)
      (p.volume_floorSetIoi_ne_top J k₂) (1 : ℂ)
    change ⟪indicatorCLM B hBm f₁, f₂⟫_ℂ = 0
    rw [L2.inner_def]
    have hdisj := p.pairwiseDisjoint_floorSetIoi J
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hk₁))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hk₂)) h12
    have hae : (fun x : PhaseSpace ↦ ⟪(indicatorCLM B hBm f₁ x : ℂ), (f₂ x : ℂ)⟫_ℂ) =ᵐ[phaseVol]
        fun _ : PhaseSpace ↦ (0 : ℂ) := by
      have hq : ((indicatorCLM B hBm f₁ : Lp ℂ 2 phaseVol) : PhaseSpace → ℂ) =ᵐ[phaseVol]
          B.indicator (f₁ : PhaseSpace → ℂ) :=
        (memLp_indicator_of_memLp (f := f₁) hBm).coeFn_toLp
      have h1 : (f₁ : PhaseSpace → ℂ) =ᵐ[phaseVol]
          (p.floorSetIoi J k₁).indicator (fun _ ↦ (1 : ℂ)) :=
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi J k₁)
          (hμs := p.volume_floorSetIoi_ne_top J k₁) (c := (1 : ℂ))
      have h2 : (f₂ : PhaseSpace → ℂ) =ᵐ[phaseVol]
          (p.floorSetIoi J k₂).indicator (fun _ ↦ (1 : ℂ)) :=
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi J k₂)
          (hμs := p.volume_floorSetIoi_ne_top J k₂) (c := (1 : ℂ))
      filter_upwards [hq, h1, h2] with x hq' h1' h2'
      rw [RCLike.inner_apply]
      by_cases hx1 : x ∈ p.floorSetIoi J k₁
      · have hx2 : x ∉ p.floorSetIoi J k₂ := Set.disjoint_left.mp hdisj hx1
        simp [hq', h2', hx2]
      · simp [hq', h1', hx1]
    rw [integral_congr_ae hae, integral_zero]

private lemma inner_indicatorCLM_mul_eq (B : Set PhaseSpace) (hBm : MeasurableSet B)
    (hBinv : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' B =ᵐ[phaseVol] B) :
    ∀ f g : Lp ℂ 2 phaseVol,
      ⟪indicatorCLM B hBm f, f⟫_ℂ * ⟪g, g⟫_ℂ = ⟪f, f⟫_ℂ * ⟪indicatorCLM B hBm g, g⟫_ℂ := by
  let Q : Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol := indicatorCLM B hBm
  let F : Set (Lp ℂ 2 phaseVol) := { f : Lp ℂ 2 phaseVol |
    ∃ (j i : ℕ), i < p.height j ∧
      f = indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
        (p.volume_floorSetIoi_ne_top j i) (1 : ℂ) }
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ F
  have hgen : ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ f₃ ∈ F, ∀ f₄ ∈ F,
      ⟪Q f₁, f₂⟫_ℂ * ⟪f₃, f₄⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪Q f₃, f₄⟫_ℂ := by
    rintro _ ⟨j₁, i₁, hi₁, rfl⟩ _ ⟨j₂, i₂, hi₂, rfl⟩ _ ⟨j₃, i₃, hi₃, rfl⟩ _ ⟨j₄, i₄, hi₄, rfl⟩
    let J := max (max j₁ j₂) (max j₃ j₄)
    obtain ⟨S₁, hS₁, hE₁⟩ := p.floorSetIoi_sub_floorSetIoi j₁
      ((le_max_left _ _).trans (le_max_left _ _)) hi₁
    obtain ⟨S₂, hS₂, hE₂⟩ := p.floorSetIoi_sub_floorSetIoi j₂
      ((le_max_right _ _).trans (le_max_left _ _)) hi₂
    obtain ⟨S₃, hS₃, hE₃⟩ := p.floorSetIoi_sub_floorSetIoi j₃
      ((le_max_left _ _).trans (le_max_right _ _)) hi₃
    obtain ⟨S₄, hS₄, hE₄⟩ := p.floorSetIoi_sub_floorSetIoi j₄
      ((le_max_right _ _).trans (le_max_right _ _)) hi₄
    let e : ℕ → Lp ℂ 2 phaseVol := fun k ↦
      indicatorConstLp 2 (p.measurableSet_floorSetIoi J k)
        (p.volume_floorSetIoi_ne_top J k) (1 : ℂ)
    have hsum_of : ∀ (j i : ℕ) (hi : i < p.height j) (A : Finset ℕ)
        (hA : ∀ k ∈ A, k < p.height J)
        (hEq : p.floorSetIoi j i = ⋃ k ∈ A, p.floorSetIoi J k),
        indicatorConstLp 2 (p.measurableSet_floorSetIoi j i)
          (p.volume_floorSetIoi_ne_top j i) (1 : ℂ) = ∑ k ∈ A, e k := by
      intro j i hi A hA hEq
      have hdisj : (A : Set ℕ).PairwiseDisjoint (p.floorSetIoi J) := fun _ h₁ _ h₂ ↦
        p.pairwiseDisjoint_floorSetIoi J
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hA _ h₁)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hA _ h₂)))
      have hUm : MeasurableSet (⋃ k ∈ A, p.floorSetIoi J k) :=
        Finset.measurableSet_biUnion A fun k _ ↦ p.measurableSet_floorSetIoi J k
      have hUfin : phaseVol (⋃ k ∈ A, p.floorSetIoi J k) ≠ ⊤ :=
        hEq ▸ p.volume_floorSetIoi_ne_top j i
      have hbi := indicatorConstLp_eq_sum_finset A (p.floorSetIoi J) hdisj
        (p.measurableSet_floorSetIoi J) (p.volume_floorSetIoi_ne_top J) hUm hUfin (1 : ℂ)
      rw [← hbi]
      congr 1
    rw [hsum_of j₁ i₁ hi₁ S₁ hS₁ hE₁, hsum_of j₂ i₂ hi₂ S₂ hS₂ hE₂,
      hsum_of j₃ i₃ hi₃ S₃ hS₃ hE₃, hsum_of j₄ i₄ hi₄ S₄ hS₄ hE₄]
    have hpair : ∀ (B' : Set PhaseSpace) (hB'm : MeasurableSet B')
        (hB'inv : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' B' =ᵐ[phaseVol] B')
        (A C : Finset ℕ), (∀ k ∈ A, k < p.height J) → (∀ k ∈ C, k < p.height J) →
        ⟪indicatorCLM B' hB'm (∑ k₁ ∈ A, e k₁), ∑ k₂ ∈ C, e k₂⟫_ℂ =
          ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ) *
            (((A ∩ C).card : ℕ) : ℂ) := by
      intro B' hB'm hB'inv A C hA hC
      simp only [map_sum, sum_inner, inner_sum]
      rw [Finset.sum_congr rfl fun k₂ hk₂ ↦ Finset.sum_congr rfl fun k₁ hk₁ ↦
        p.inner_indicatorCLM_floorSetIoi B' hB'm hB'inv J k₁ k₂ (hA k₁ hk₁) (hC k₂ hk₂)]
      rw [Finset.sum_comm]
      have hinner : ∀ k₁ ∈ A, (∑ k₂ ∈ C,
          if k₁ = k₂ then ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ) else 0) =
          if k₁ ∈ C then ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ) else 0 :=
        fun k₁ _ ↦ Finset.sum_ite_eq C k₁ fun _ ↦
          ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ)
      rw [Finset.sum_congr rfl hinner]
      have hfilt : (∑ k₁ ∈ A,
          if k₁ ∈ C then ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ) else 0) =
          ∑ _k ∈ A.filter (· ∈ C), ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ) :=
        (Finset.sum_filter (fun k₁ ↦ k₁ ∈ C) fun _ ↦
          ((phaseVol (p.floorSetIoi J 0 ∩ B')).toReal : ℂ)).symm
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter]
      ring
    have hI : ∀ A C : Finset ℕ, (∀ k ∈ A, k < p.height J) → (∀ k ∈ C, k < p.height J) →
        ⟪∑ k₁ ∈ A, e k₁, ∑ k₂ ∈ C, e k₂⟫_ℂ =
          ((phaseVol (p.floorSetIoi J 0)).toReal : ℂ) *
            (((A ∩ C).card : ℕ) : ℂ) := by
      intro A C hA hC
      have h := hpair Set.univ MeasurableSet.univ (by simp) A C hA hC
      simpa only [indicatorCLM_univ, Set.inter_univ] using h
    change ⟪Q (∑ k₁ ∈ S₁, e k₁), ∑ k₂ ∈ S₂, e k₂⟫_ℂ * ⟪∑ k₁ ∈ S₃, e k₁, ∑ k₂ ∈ S₄, e k₂⟫_ℂ =
      ⟪∑ k₁ ∈ S₁, e k₁, ∑ k₂ ∈ S₂, e k₂⟫_ℂ * ⟪Q (∑ k₁ ∈ S₃, e k₁), ∑ k₂ ∈ S₄, e k₂⟫_ℂ
    rw [hpair B hBm hBinv S₁ S₂ hS₁ hS₂, hI S₃ S₄ hS₃ hS₄,
      hI S₁ S₂ hS₁ hS₂, hpair B hBm hBinv S₃ S₄ hS₃ hS₄]
    ring
  have h1 : ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ f₃ ∈ F, ∀ f₄ ∈ S,
      ⟪Q f₁, f₂⟫_ℂ * ⟪f₃, f₄⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪Q f₃, f₄⟫_ℂ := by
    intro f₁ hf₁ f₂ hf₂ f₃ hf₃ f₄ hf₄
    induction hf₄ using Submodule.span_induction with
    | mem _ hx => exact hgen f₁ hf₁ f₂ hf₂ f₃ hf₃ _ hx
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [inner_add_right, mul_add]
      rw [ihx, ihy]
    | smul c x _ ihx =>
      simp only [inner_smul_right]
      rw [mul_left_comm, ihx, mul_left_comm]
  have h2 : ∀ f₁ ∈ F, ∀ f₂ ∈ F, ∀ f₃ ∈ S, ∀ f₄ ∈ S,
      ⟪Q f₁, f₂⟫_ℂ * ⟪f₃, f₄⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪Q f₃, f₄⟫_ℂ := by
    intro f₁ hf₁ f₂ hf₂ f₃ hf₃ f₄ hf₄
    induction hf₃ using Submodule.span_induction with
    | mem _ hx => exact h1 f₁ hf₁ f₂ hf₂ _ hx f₄ hf₄
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [map_add, inner_add_left, mul_add]
      rw [ihx, ihy]
    | smul c x _ ihx =>
      simp only [map_smul, inner_smul_left]
      rw [mul_left_comm, ihx, mul_left_comm]
  have h3 : ∀ f₁ ∈ F, ∀ f₂ ∈ S, ∀ f₃ ∈ S, ∀ f₄ ∈ S,
      ⟪Q f₁, f₂⟫_ℂ * ⟪f₃, f₄⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪Q f₃, f₄⟫_ℂ := by
    intro f₁ hf₁ f₂ hf₂ f₃ hf₃ f₄ hf₄
    induction hf₂ using Submodule.span_induction with
    | mem _ hx => exact h2 f₁ hf₁ _ hx f₃ hf₃ f₄ hf₄
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [inner_add_right, add_mul]
      rw [ihx, ihy]
    | smul c x _ ihx =>
      simp only [inner_smul_right]
      rw [mul_assoc, ihx, mul_assoc]
  have hsesqui : ∀ f₁ ∈ S, ∀ f₂ ∈ S, ∀ f₃ ∈ S, ∀ f₄ ∈ S,
      ⟪Q f₁, f₂⟫_ℂ * ⟪f₃, f₄⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪Q f₃, f₄⟫_ℂ := by
    intro f₁ hf₁ f₂ hf₂ f₃ hf₃ f₄ hf₄
    induction hf₁ using Submodule.span_induction with
    | mem _ hx => exact h3 _ hx f₂ hf₂ f₃ hf₃ f₄ hf₄
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [map_add, inner_add_left, add_mul]
      rw [ihx, ihy]
    | smul c x _ ihx =>
      simp only [map_smul, inner_smul_left]
      rw [mul_assoc, ihx, mul_assoc]
  have hdense : Dense (S : Set (Lp ℂ 2 phaseVol)) := p.dense_span_floorSetIoi_indicator
  have hstep : ∀ (f : Lp ℂ 2 phaseVol) (g₀ : Lp ℂ 2 phaseVol), g₀ ∈ S →
      ⟪Q f, f⟫_ℂ * ⟪g₀, g₀⟫_ℂ = ⟪f, f⟫_ℂ * ⟪Q g₀, g₀⟫_ℂ := by
    intro f g₀ hg₀
    have heq : (fun x : Lp ℂ 2 phaseVol ↦ ⟪Q x, x⟫_ℂ * ⟪g₀, g₀⟫_ℂ) =
        fun x : Lp ℂ 2 phaseVol ↦ ⟪x, x⟫_ℂ * ⟪Q g₀, g₀⟫_ℂ :=
      Continuous.ext_on hdense ((Q.continuous.inner continuous_id).mul continuous_const)
        ((continuous_id.inner continuous_id).mul continuous_const)
        fun x hx ↦ hsesqui x hx x hx g₀ hg₀ g₀ hg₀
    exact congrFun heq f
  intro f g
  have heq : (fun y : Lp ℂ 2 phaseVol ↦ ⟪Q f, f⟫_ℂ * ⟪y, y⟫_ℂ) =
      fun y : Lp ℂ 2 phaseVol ↦ ⟪f, f⟫_ℂ * ⟪Q y, y⟫_ℂ :=
    Continuous.ext_on hdense (continuous_const.mul (continuous_id.inner continuous_id))
      (continuous_const.mul (Q.continuous.inner continuous_id))
      fun y hy ↦ hstep f y hy
  exact congrFun heq g

/-- Every cutting-and-stacking automorphism `p.equiv` is ergodic with respect to `phaseVol`. -/
theorem ergodic : Ergodic p.equiv phaseVol := by
  refine Ergodic.of_preimage_eq p.measurePreserving fun B hBm hBinv_eq ↦ ?_
  have hBinv : (p.equiv : PhaseSpace → PhaseSpace) ⁻¹' B =ᵐ[phaseVol] B :=
    Filter.Eventually.of_forall fun x ↦ by rw [hBinv_eq]
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  by_cases hB0 : phaseVol B = 0
  · exact Or.inl hB0
  right
  let spanSet : ℕ → Set PhaseSpace := fun n ↦
    (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioc 0 (n : ℝ)
  have hB_union : (⋃ n : ℕ, B ∩ spanSet n) = B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, spanSet, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨_, hxB, _⟩; exact hxB
    · intro hxB
      obtain ⟨n, hn⟩ := exists_nat_ge (x : ℝ)
      exact ⟨n, hxB, x.2, hn⟩
  have hex_n : ∃ n : ℕ, 0 < phaseVol (B ∩ spanSet n) := by
    by_contra hnone
    push Not at hnone
    exact hB0 (hB_union ▸ measure_iUnion_null fun n ↦ le_zero_iff.mp (hnone n))
  obtain ⟨n₀, hn₀⟩ := hex_n
  let A₁ := B ∩ spanSet n₀
  have hA₁m : MeasurableSet A₁ := hBm.inter (measurableSet_Ioc.preimage measurable_subtype_coe)
  have hA₁fin : phaseVol A₁ ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [phaseVol_preimage_Ioc le_rfl (Nat.cast_nonneg n₀)]
    exact ENNReal.ofReal_lt_top.ne) (measure_mono Set.inter_subset_right)
  have hrel : ∀ (E F : Set PhaseSpace), MeasurableSet E → phaseVol E ≠ ⊤ →
      MeasurableSet F → phaseVol F ≠ ⊤ →
      phaseVol (E ∩ B) * phaseVol F = phaseVol E * phaseVol (F ∩ B) := by
    intro E F hEm hEfin hFm hFfin
    have hEBfin : phaseVol (E ∩ B) ≠ ⊤ :=
      ne_top_of_le_ne_top hEfin (measure_mono Set.inter_subset_left)
    have hFBfin : phaseVol (F ∩ B) ≠ ⊤ :=
      ne_top_of_le_ne_top hFfin (measure_mono Set.inter_subset_left)
    have hid := p.inner_indicatorCLM_mul_eq B hBm hBinv
      (indicatorConstLp 2 hEm hEfin 1) (indicatorConstLp 2 hFm hFfin 1)
    rw [inner_indicatorCLM_indicatorConstLp hBm hEm hEfin,
      inner_indicatorConstLp_self hFm hFfin,
      inner_indicatorConstLp_self hEm hEfin,
      inner_indicatorCLM_indicatorConstLp hBm hFm hFfin] at hid
    have hreal : (phaseVol (E ∩ B)).toReal * (phaseVol F).toReal =
        (phaseVol E).toReal * (phaseVol (F ∩ B)).toReal := by
      exact_mod_cast hid
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top hEBfin hFfin)
      (ENNReal.mul_ne_top hEfin hFBfin)).mp hreal
  have hBc_union : (⋃ k : ℕ, spanSet k \ B) = Bᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_sdiff, spanSet, Set.mem_preimage, Set.mem_Ioc,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨_, _, hxB⟩; exact hxB
    · intro hxB
      obtain ⟨k, hk⟩ := exists_nat_ge (x : ℝ)
      exact ⟨k, ⟨x.2, hk⟩, hxB⟩
  rw [← hBc_union]
  refine measure_iUnion_null fun k ↦ ?_
  have hFk_fin : phaseVol (spanSet k \ B) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [phaseVol_preimage_Ioc le_rfl (Nat.cast_nonneg k)]
    exact ENNReal.ofReal_lt_top.ne) (measure_mono Set.sdiff_subset)
  have heq := hrel A₁ (spanSet k \ B) hA₁m hA₁fin
    ((measurableSet_Ioc.preimage measurable_subtype_coe).diff hBm) hFk_fin
  dsimp only [A₁] at heq
  have hdisj_empty : (spanSet k \ B) ∩ B = ∅ := by ext x; simp
  rw [Set.inter_eq_left.mpr Set.inter_subset_left, hdisj_empty, measure_empty,
    mul_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left hn₀.ne'

/-- Family ergodicity of `p.equiv` on `(PhaseSpace, phaseVol)`. -/
theorem isFamilyErgodic :
    IsFamilyErgodic (fun _ : Unit ↦ (p.equiv : PhaseSpace → PhaseSpace)) phaseVol :=
  isFamilyErgodic_unit_iff.mpr p.ergodic

/-- Nullity of `p.equiv` on `(PhaseSpace, phaseVol)`. -/
theorem isNullFamily :
    IsNullFamily (fun _ : Unit ↦ (p.equiv : PhaseSpace → PhaseSpace)) phaseVol :=
  p.isFamilyErgodic.isNullFamily_of_measure_univ_eq_top phaseVol_univ

/-- Nullity of the `ℤ`-action `k ↦ p.equiv^[k]` on `(PhaseSpace, phaseVol)`. -/
theorem isNullFamily_zpow :
    IsNullFamily
      (fun k : ℤ ↦ ((p.equiv.toEquiv ^ k : Equiv.Perm PhaseSpace) : PhaseSpace → PhaseSpace))
      phaseVol := by
  intro B hBm hBinv
  exact p.isNullFamily B hBm fun _ ↦ by simpa using hBinv 1

end RankOneParams

end Papers.arxiv_2410_11787

