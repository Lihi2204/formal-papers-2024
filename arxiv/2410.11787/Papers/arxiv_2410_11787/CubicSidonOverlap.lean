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

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Papers.arxiv_2410_11787.CubicSidonRankOne
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Cubic $B_3$ Sidon Rank-One Floor Overlap, Strong Mixing, and Weak Convergence

Establishes stage-`(j + 1)` floor intersection identities (`cubicSidon_preimage_floor_step`,
`cubicSidon_image_floor_step`), column-pair uniqueness (`cubicSidon_colPair_unique`), the
uniform single-pair floor overlap bound (`cubicSidon_floor_overlap_le`), weak operator
convergence to `0` of the Koopman unitary powers (`cubicSidon_tendsto_inner_zero`), and strong
mixing (`cubicSidon_mixing`) for `cubicSidonParams.equiv` on `(PhaseSpace, phaseVol)`.

## Main declarations

- `Papers.«arxiv-2410.11787».cubicSidon_preimage_floor_step`,
  `Papers.«arxiv-2410.11787».cubicSidon_image_floor_step`: exact stage-`(j + 1)` shift identity
  when `T^[n]` maps a stage-`j` subfloor into another stage-`j` subfloor for
  `n ∈ [height j, height (j + 1))`.
- `Papers.«arxiv-2410.11787».cubicSidon_colPair_unique`: uniqueness of the matching column pair
  `(c₁, c₂)` deduced from `cubic_colDiff_sep`.
- `Papers.«arxiv-2410.11787».cubicSidon_floor_overlap_le`: uniform $O(1 / r_j)$ overlap bound
  for stage floors on `[height j, height (j + 1))`.
- `Papers.«arxiv-2410.11787».cubicSidon_tendsto_inner_zero`: weak operator convergence of
  `koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving ^ n` to `0`.
- `Papers.«arxiv-2410.11787».cubicSidon_mixing`: strong mixing of `cubicSidonParams.equiv` on
  `(PhaseSpace, phaseVol)`.

## Source correspondence

Supports the mixing and $B_3$ Sidon rank-one construction in Section 4 (`main.tex` line 204,
citing Ryzhikov, *Mat. Sb.* 215:7 (2024)) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Stage-$(j+1)$ Floor Intersections, Column-Pair Uniqueness, and Overlap Bound -/

section CubicSidonOverlap

private lemma cubicSidon_colStart_gap_succ {j c c' : ℕ}
    (hcc' : c < c') (hc' : c' ≤ cubicSidonParams.r (j + 1)) :
    cubicSidonParams.colStart (j + 1) c + 3 * cubicSidonParams.height (j + 1) ≤
      cubicSidonParams.colStart (j + 1) c' := by
  have hc : c < cubicSidonParams.r (j + 1) := lt_of_lt_of_le hcc' hc'
  have hs_ge := cubicSidonParams_spacer_ge (j + 1) c hc
  have hstep : cubicSidonParams.colStart (j + 1) (c + 1) =
      cubicSidonParams.colStart (j + 1) c + cubicSidonParams.height (j + 1) +
        cubicSidonParams.s (j + 1) ⟨c, hc⟩ := by
    rw [cubicSidonParams.colStart_succ (j + 1) c, dite_eq_left hc]
  have hmono : cubicSidonParams.colStart (j + 1) (c + 1) ≤
      cubicSidonParams.colStart (j + 1) c' :=
    (colStartNat_mono_of_pos (cubicSidonParams.height_pos (j + 1))
      (cubicSidonParams.r (j + 1)) (cubicSidonParams.s (j + 1))).monotone
      (Nat.succ_le_of_lt hcc')
  omega

/-- Stage-`(j + 1)` preimage intersection identity for `cubicSidonParams`: when a shift
`n ∈ [height j, height (j + 1))` yields a nonempty intersection of
`T^[n] ⁻¹' F_{j+1, col c₁ + i₁}` and `F_{j+1, col c₂ + i₂}`, necessarily `c₂ < c₁` and
`colStart j c₂ + i₂ + n = colStart j c₁ + i₁`. -/
theorem cubicSidon_preimage_floor_step (j n : ℕ) {c₁ c₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < cubicSidonParams.height j) (hi₂ : i₂ < cubicSidonParams.height j)
    (hn_lo : cubicSidonParams.height j ≤ n) (hn_hi : n < cubicSidonParams.height (j + 1))
    (hc₁ : c₁ < cubicSidonParams.r j) (hc₂ : c₂ < cubicSidonParams.r j)
    (hne : (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        cubicSidonParams.floorSetIoi (j + 1) (cubicSidonParams.colStart j c₁ + i₁) ∩
        cubicSidonParams.floorSetIoi (j + 1) (cubicSidonParams.colStart j c₂ + i₂)).Nonempty) :
    c₂ < c₁ ∧ cubicSidonParams.colStart j c₂ + i₂ + n = cubicSidonParams.colStart j c₁ + i₁ := by
  set p := cubicSidonParams
  obtain ⟨x, hxn, hx₂⟩ := hne
  have h1 : p.colStart j c₁ + i₁ < p.height (j + 1) :=
    Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₁, hc₁⟩ hi₁)
  rw [Set.mem_preimage, p.floorSetIoi_eq_biUnion_cols (j + 1) h1, Set.mem_iUnion₂] at hxn
  obtain ⟨c₄, hc₄, hxn'⟩ := hxn
  rw [Finset.mem_range] at hc₄
  have hlt1 : p.colStart (j + 1) c₄ + (p.colStart j c₁ + i₁) < p.height (j + 2) :=
    Nat.lt_of_succ_lt (p.colStart_add_lt_top (j + 1) ⟨c₄, hc₄⟩ h1)
  have hlt2 : p.colStart j c₂ + i₂ < p.height (j + 1) :=
    Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₂, hc₂⟩ hi₂)
  rw [p.floorSetIoi_eq_biUnion_cols (j + 1) hlt2, Set.mem_iUnion₂] at hx₂
  obtain ⟨c₃, hc₃, hx₂'⟩ := hx₂
  rw [Finset.mem_range] at hc₃
  have hlt2' : p.colStart (j + 1) c₃ + (p.colStart j c₂ + i₂) + n < p.height (j + 2) := by
    have hgap : p.colStart (j + 1) c₃ + 3 * p.height (j + 1) ≤
        p.colStart (j + 1) (p.r (j + 1)) := cubicSidon_colStart_gap_succ hc₃ le_rfl
    have htop : p.colStart (j + 1) (p.r (j + 1)) = p.height (j + 2) := p.colStart_top (j + 1)
    omega
  have himg_x₂ : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) x ∈
      p.floorSetIoi (j + 2) (p.colStart (j + 1) c₃ + (p.colStart j c₂ + i₂) + n) :=
    (p.image_iterate_floorSetIoi (j + 2)
      (i := p.colStart (j + 1) c₃ + (p.colStart j c₂ + i₂)) (k := n) hlt2') ▸ ⟨x, hx₂', rfl⟩
  have hidx_eq : p.colStart (j + 1) c₄ + (p.colStart j c₁ + i₁) =
      p.colStart (j + 1) c₃ + (p.colStart j c₂ + i₂) + n := by
    by_contra hne_idx
    exact Set.disjoint_left.mp
      (p.pairwiseDisjoint_floorSetIoi (j + 2) (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt1))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2')) hne_idx) hxn' himg_x₂
  have hc43 : c₄ = c₃ := by
    by_contra hne_c
    rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
    · have hgap : p.colStart (j + 1) c₄ + 3 * p.height (j + 1) ≤ p.colStart (j + 1) c₃ :=
        cubicSidon_colStart_gap_succ hlt_c hc₃.le
      omega
    · have hgap : p.colStart (j + 1) c₃ + 3 * p.height (j + 1) ≤ p.colStart (j + 1) c₄ :=
        cubicSidon_colStart_gap_succ hgt_c hc₄.le
      omega
  subst hc43
  have heq_inner : p.colStart j c₂ + i₂ + n = p.colStart j c₁ + i₁ := by omega
  have hc₂₁ : c₂ < c₁ := by
    by_contra hle
    have hcs : p.colStart j c₁ ≤ p.colStart j c₂ :=
      (colStartNat_mono_of_pos (p.height_pos j) (p.r j) (p.s j)).monotone (Nat.not_lt.mp hle)
    change p.colStart j c₁ ≤ p.colStart j c₂ at hcs
    omega
  exact ⟨hc₂₁, heq_inner⟩

/-- Dual image form of `cubicSidon_preimage_floor_step` for `y` and `T^[n] y` lying in
stage-`(j + 1)` column subfloors. -/
theorem cubicSidon_image_floor_step (j n : ℕ) {a b c₁ c₂ : ℕ} {y : PhaseSpace}
    (ha : a < cubicSidonParams.height j) (hb : b < cubicSidonParams.height j)
    (hn_lo : cubicSidonParams.height j ≤ n) (hn_hi : n < cubicSidonParams.height (j + 1))
    (hc₁ : c₁ < cubicSidonParams.r j) (hc₂ : c₂ < cubicSidonParams.r j)
    (hy : y ∈ cubicSidonParams.floorSetIoi (j + 1) (cubicSidonParams.colStart j c₁ + a))
    (hTy : ((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) y ∈
      cubicSidonParams.floorSetIoi (j + 1) (cubicSidonParams.colStart j c₂ + b)) :
    c₁ < c₂ ∧ cubicSidonParams.colStart j c₁ + a + n = cubicSidonParams.colStart j c₂ + b :=
  cubicSidon_preimage_floor_step j n hb ha hn_lo hn_hi hc₂ hc₁ ⟨y, hTy, hy⟩

/-- Uniqueness of the stage-`j` column pair `(c₁, c₂)` satisfying a shift equation
`colStart j c₂ + i₂ + n = colStart j c₁ + i₁` with `i₁, i₂ < height j`. -/
theorem cubicSidon_colPair_unique (j n : ℕ) {c₁ c₂ c₁' c₂' i₁ i₂ i₁' i₂' : ℕ}
    (hc₂₁ : c₂ < c₁) (hc₁ : c₁ < cubicSidonParams.r j)
    (hc₂₁' : c₂' < c₁') (hc₁' : c₁' < cubicSidonParams.r j)
    (hi₁ : i₁ < cubicSidonParams.height j) (hi₂ : i₂ < cubicSidonParams.height j)
    (hi₁' : i₁' < cubicSidonParams.height j) (hi₂' : i₂' < cubicSidonParams.height j)
    (heq₁ : cubicSidonParams.colStart j c₂ + i₂ + n = cubicSidonParams.colStart j c₁ + i₁)
    (heq₂ : cubicSidonParams.colStart j c₂' + i₂' + n = cubicSidonParams.colStart j c₁' + i₁') :
    c₁ = c₁' ∧ c₂ = c₂' := by
  by_contra hpair
  have hsep := cubic_colDiff_sep j hc₂₁ hc₁ hc₂₁' hc₁'
    (fun hp ↦ hpair ⟨congrArg Prod.snd hp, congrArg Prod.fst hp⟩)
  have hdiff_small : |((cubicSidonParams.colStart j c₁ : ℤ) - cubicSidonParams.colStart j c₂) -
      ((cubicSidonParams.colStart j c₁' : ℤ) - cubicSidonParams.colStart j c₂')| <
      2 * (cubicSidonParams.height j : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  omega

/-- For any stage `j`, any two stage-`j` floors `i₁, i₂ < height j`, and any shift
`n ∈ [height j, height (j + 1))`, the overlap of `T^n (floor i₁)` and `floor i₂` for
`cubicSidonParams` has measure at most `floorLen (j + 1)` and vanishes unless `n` lies within
`height j` of some column offset difference `colStart j c₂ - colStart j c₁` with
`c₁ < c₂ < r j`. -/
theorem cubicSidon_floor_overlap_le (j i₁ i₂ n : ℕ)
    (hi₁ : i₁ < cubicSidonParams.height j) (hi₂ : i₂ < cubicSidonParams.height j)
    (hn_lo : cubicSidonParams.height j ≤ n) (hn_hi : n < cubicSidonParams.height (j + 1)) :
    phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        cubicSidonParams.floorSetIoi j i₁ ∩ cubicSidonParams.floorSetIoi j i₂) ≤
      ENNReal.ofReal (cubicSidonParams.floorLen (j + 1)) ∧
    ((((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        cubicSidonParams.floorSetIoi j i₁ ∩ cubicSidonParams.floorSetIoi j i₂).Nonempty →
      ∃ c₁ c₂ : ℕ, c₁ < c₂ ∧ c₂ < cubicSidonParams.r j ∧
        cubicSidonParams.colStart j c₂ - cubicSidonParams.colStart j c₁ ≤
          n + cubicSidonParams.height j ∧
        n ≤ cubicSidonParams.colStart j c₂ - cubicSidonParams.colStart j c₁ +
          cubicSidonParams.height j) := by
  let p := cubicSidonParams
  have hinter_eq :
      ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹' p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂ =
      ⋃ c₁ ∈ Finset.range (p.r j), ⋃ c₂ ∈ Finset.range (p.r j),
        ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁ + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂) := by
    rw [p.floorSetIoi_eq_biUnion_cols j hi₁, p.floorSetIoi_eq_biUnion_cols j hi₂,
      Set.preimage_iUnion₂]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact ⟨fun ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩ ↦ ⟨c₁, hc₁, c₂, hc₂, hx₁, hx₂⟩,
      fun ⟨c₁, hc₁, c₂, hc₂, hx₁, hx₂⟩ ↦ ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩⟩
  by_cases hex : ∃ (c₁ c₂ : ℕ), c₁ < p.r j ∧ c₂ < p.r j ∧
      (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁ + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂)).Nonempty
  · obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := hex
    obtain ⟨hc₂₁, heq⟩ :=
      cubicSidon_preimage_floor_step j n hi₁ hi₂ hn_lo hn_hi hc₁ hc₂ hne
    have hsub : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂ ⊆
        p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂) := by
      rw [hinter_eq]
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨c₁', hc₁', hx'⟩ := hx
      rw [Set.mem_iUnion₂] at hx'
      obtain ⟨c₂', hc₂', hx''⟩ := hx'
      rw [Finset.mem_range] at hc₁' hc₂'
      obtain ⟨hc₂₁', heq'⟩ :=
        cubicSidon_preimage_floor_step j n hi₁ hi₂ hn_lo hn_hi hc₁' hc₂' ⟨x, hx''⟩
      obtain ⟨rfl, rfl⟩ :=
        cubicSidon_colPair_unique j n hc₂₁ hc₁ hc₂₁' hc₁' hi₁ hi₂ hi₁ hi₂ heq heq'
      exact hx''.2
    have hle : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂) ≤ ENNReal.ofReal (p.floorLen (j + 1)) :=
      (measure_mono hsub).trans (le_of_eq (p.volume_floorSetIoi (j + 1) _))
    exact ⟨hle, fun _ ↦ ⟨c₂, c₁, hc₂₁, hc₁, by omega, by omega⟩⟩
  · have hemp : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂ = ∅ := by
      rw [hinter_eq, Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨c₁, hc₁, hx'⟩ := hx
      rw [Set.mem_iUnion₂] at hx'
      obtain ⟨c₂, hc₂, hx''⟩ := hx'
      rw [Finset.mem_range] at hc₁ hc₂
      exact hex ⟨c₁, c₂, hc₁, hc₂, x, hx''⟩
    rw [hemp, measure_empty]
    exact ⟨zero_le, fun hne ↦ absurd hne Set.not_nonempty_empty⟩

end CubicSidonOverlap

/-! ### 2. Weak Operator Convergence to Zero and Strong Mixing -/

section CubicSidonMixing

private lemma biUnion_floorSetIoi_indicator_eq {j_sub i_sub j₀ : ℕ}
    (S_sub : Finset ℕ) (hS_sub : ∀ a ∈ S_sub, a < cubicSidonParams.height j₀)
    (hE_sub : cubicSidonParams.floorSetIoi j_sub i_sub =
      ⋃ a ∈ S_sub, cubicSidonParams.floorSetIoi j₀ a) :
    indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j_sub i_sub)
        (cubicSidonParams.volume_floorSetIoi_ne_top j_sub i_sub) (1 : ℂ) =
      ∑ a ∈ S_sub, indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j₀ a)
        (cubicSidonParams.volume_floorSetIoi_ne_top j₀ a) (1 : ℂ) := by
  let p := cubicSidonParams
  have hdisj : (S_sub : Set ℕ).PairwiseDisjoint (p.floorSetIoi j₀) := fun a ha b hb hne ↦
    p.pairwiseDisjoint_floorSetIoi j₀
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_sub a ha)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_sub b hb))) hne
  apply Lp.ext
  have h1 := indicatorConstLp_coeFn (E := ℂ) (p := 2)
    (hs := p.measurableSet_floorSetIoi j_sub i_sub)
    (hμs := p.volume_floorSetIoi_ne_top j_sub i_sub) (c := (1 : ℂ))
  have h2 := Lp.coeFn_finsetSum S_sub fun a ↦ indicatorConstLp 2
    (p.measurableSet_floorSetIoi j₀ a) (p.volume_floorSetIoi_ne_top j₀ a) (1 : ℂ)
  have h3 : ∀ᵐ x ∂phaseVol, ∀ a ∈ S_sub,
      (indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ a)
        (p.volume_floorSetIoi_ne_top j₀ a) (1 : ℂ) : PhaseSpace → ℂ) x =
        (p.floorSetIoi j₀ a).indicator (fun _ ↦ (1 : ℂ)) x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun a _ ↦
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := p.measurableSet_floorSetIoi j₀ a)
        (hμs := p.volume_floorSetIoi_ne_top j₀ a) (c := (1 : ℂ))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, Finset.sum_apply, Finset.sum_congr rfl fun a ha ↦ hx3 a ha]
  by_cases hx : x ∈ p.floorSetIoi j_sub i_sub
  · rw [Set.indicator_of_mem hx]
    have hxU : x ∈ ⋃ a ∈ S_sub, p.floorSetIoi j₀ a := hE_sub ▸ hx
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨a₀, ha₀, hxa₀⟩ := hxU
    symm
    rw [Finset.sum_eq_single a₀]
    · exact Set.indicator_of_mem hxa₀ _
    · exact fun a ha hne ↦ Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj ha ha₀ hne) hxa₀) _
    · exact fun h ↦ absurd ha₀ h
  · rw [Set.indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem ?_ _
    exact fun hxa ↦ hx (hE_sub.symm ▸ Set.mem_iUnion₂.mpr ⟨a, ha, hxa⟩)

private lemma cubicSidon_tendsto_inner_floor (j₀ i₁ i₂ : ℕ)
    (hi₁ : i₁ < cubicSidonParams.height j₀) (hi₂ : i₂ < cubicSidonParams.height j₀) :
    Tendsto (fun n : ℕ ↦
      ⟪(koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving ^ n)
          (indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j₀ i₁)
            (cubicSidonParams.volume_floorSetIoi_ne_top j₀ i₁) (1 : ℂ)),
        indicatorConstLp 2 (cubicSidonParams.measurableSet_floorSetIoi j₀ i₂)
          (cubicSidonParams.volume_floorSetIoi_ne_top j₀ i₂) (1 : ℂ)⟫_ℂ)
      atTop (𝓝 0) := by
  let p := cubicSidonParams
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let stageIdx : ℕ → ℕ :=
    fun n ↦ if hn1 : 1 ≤ n then (cubicSidonParams_stage_for_shift hn1).choose else 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hbound : ∀ n ≥ p.height j₀,
      ‖⟪(U ^ n) (indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₁)
            (p.volume_floorSetIoi_ne_top j₀ i₁) (1 : ℂ)),
          indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₂)
            (p.volume_floorSetIoi_ne_top j₀ i₂) (1 : ℂ)⟫_ℂ‖ ≤
        p.floorLen j₀ * (1 / 2 : ℝ) ^ (stageIdx n) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (p.height_pos j₀) hn
    rw [show stageIdx n = (cubicSidonParams_stage_for_shift hn1).choose from dite_eq_left hn1]
    let j := (cubicSidonParams_stage_for_shift hn1).choose
    have hj_lo : p.height j ≤ n := (cubicSidonParams_stage_for_shift hn1).choose_spec.1
    have hj_hi : n < p.height (j + 1) := (cubicSidonParams_stage_for_shift hn1).choose_spec.2
    have hj₀_le : j₀ ≤ j := by
      by_contra hlt
      have hle : p.height (j + 1) ≤ p.height j₀ :=
        cubicSidonParams_height_strictMono.monotone (Nat.succ_le_of_lt (Nat.not_le.mp hlt))
      omega
    obtain ⟨S₁, hS₁, hE₁⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀_le hi₁
    obtain ⟨S₂, hS₂, hE₂⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀_le hi₂
    have hcard : ∀ {i : ℕ} {S : Finset ℕ}, (∀ a ∈ S, a < p.height j) →
        p.floorSetIoi j₀ i = ⋃ a ∈ S, p.floorSetIoi j a →
        (S.card : ℝ) * p.floorLen j = p.floorLen j₀ := by
      intro i S hS hE
      have hvol := congrArg phaseVol hE
      rw [p.volume_floorSetIoi, measure_biUnion_finset
        (fun a ha b hb hne ↦ p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS a ha)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS b hb))) hne)
        (fun a _ ↦ p.measurableSet_floorSetIoi j a)] at hvol
      simp only [p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul] at hvol
      have hcast := congrArg ENNReal.toReal hvol
      rw [ENNReal.toReal_ofReal (p.floorLen_pos j₀).le, ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal (p.floorLen_pos j).le] at hcast
      exact hcast.symm
    have hcard₁ := hcard hS₁ hE₁
    have hcard₂ := hcard hS₂ hE₂
    rw [p.inner_koopman_pow_indicator n (p.measurableSet_floorSetIoi j₀ i₁)
      (p.volume_floorSetIoi_ne_top j₀ i₁) (p.measurableSet_floorSetIoi j₀ i₂)
      (p.volume_floorSetIoi_ne_top j₀ i₂), Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hinter_sub : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j₀ i₁ ∩ p.floorSetIoi j₀ i₂ =
        ⋃ a ∈ S₁, ⋃ b ∈ S₂,
          ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
            p.floorSetIoi j a ∩ p.floorSetIoi j b := by
      rw [hE₁, hE₂, Set.preimage_iUnion₂]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      exact ⟨fun ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩ ↦ ⟨a, ha, b, hb, hxa, hxb⟩,
        fun ⟨a, ha, b, hb, hxa, hxb⟩ ↦ ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩⟩
    have hmeas_le : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j₀ i₁ ∩ p.floorSetIoi j₀ i₂) ≤
        ∑ a ∈ S₁, ∑ b ∈ S₂, ENNReal.ofReal (p.floorLen (j + 1)) := by
      rw [hinter_sub]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
      exact (cubicSidon_floor_overlap_le j a b n (hS₁ a ha) (hS₂ b hb) hj_lo hj_hi).1
    have hfin_rhs : ∑ a ∈ S₁, ∑ b ∈ S₂, ENNReal.ofReal (p.floorLen (j + 1)) ≠ ⊤ := by
      simp [ENNReal.mul_eq_top]
    have hreal_le : (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j₀ i₁ ∩ p.floorSetIoi j₀ i₂)).toReal ≤
        (S₁.card : ℝ) * ((S₂.card : ℝ) * p.floorLen (j + 1)) := by
      simpa [ENNReal.toReal_sum, ENNReal.toReal_ofReal (p.floorLen_pos (j + 1)).le,
        Finset.sum_const, nsmul_eq_mul] using ENNReal.toReal_mono hfin_rhs hmeas_le
    have hr_pos : (0 : ℝ) < p.r j := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
    have hprod_eq : (S₁.card : ℝ) * ((S₂.card : ℝ) * p.floorLen (j + 1)) =
        p.floorLen j₀ * (p.floorLen j₀ / ((p.r j : ℝ) * p.floorLen j)) := by
      rw [p.floorLen_succ j, eq_div_of_mul_eq (p.floorLen_pos j).ne' hcard₁,
        eq_div_of_mul_eq (p.floorLen_pos j).ne' hcard₂]
      field_simp
    have hS₂_le_h : (S₂.card : ℝ) ≤ (p.height j : ℝ) := by
      have hsub : S₂ ⊆ Finset.range (p.height j) := fun b hb ↦ Finset.mem_range.mpr (hS₂ b hb)
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hr_eq : (p.r j : ℝ) = (8 : ℝ) * (2 : ℝ) ^ j * (p.height j : ℝ) := by
      exact_mod_cast cubicSidonParams_r_eq j
    have hdiv_le : p.floorLen j₀ * (p.floorLen j₀ / ((p.r j : ℝ) * p.floorLen j)) ≤
        p.floorLen j₀ * (1 / 2 : ℝ) ^ j := by
      rw [← hcard₂, mul_div_mul_right _ _ (p.floorLen_pos j).ne', div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos j).le)
      have h1 : (S₂.card : ℝ) * (p.r j : ℝ)⁻¹ ≤ (p.height j : ℝ) * (p.r j : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hS₂_le_h (inv_nonneg.mpr hr_pos.le)
      have h2 : (p.height j : ℝ) * (p.r j : ℝ)⁻¹ = ((8 : ℝ) * (2 : ℝ) ^ j)⁻¹ := by
        rw [hr_eq]
        have hh_ne : (p.height j : ℝ) ≠ 0 := by exact_mod_cast (p.height_pos j).ne'
        have hp_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
        field_simp [hh_ne, hp_ne]
      have h3 : ((8 : ℝ) * (2 : ℝ) ^ j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
      linarith
    linarith
  have hstage_tend : Tendsto stageIdx atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro J
    rw [Filter.eventually_atTop]
    refine ⟨p.height (J + 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (p.height_pos (J + 1)) hn
    dsimp only [stageIdx]
    rw [dite_eq_left hn1]
    have hj_hi : n < p.height ((cubicSidonParams_stage_for_shift hn1).choose + 1) :=
      (cubicSidonParams_stage_for_shift hn1).choose_spec.2
    by_contra hlt
    have hle : p.height ((cubicSidonParams_stage_for_shift hn1).choose + 1) ≤ p.height J :=
      cubicSidonParams_height_strictMono.monotone (Nat.succ_le_of_lt (Nat.not_le.mp hlt))
    have hJ_le : p.height J ≤ p.height (J + 1) :=
      cubicSidonParams_height_strictMono.monotone (Nat.le_succ J)
    omega
  have hrhs_tend : Tendsto (fun n : ℕ ↦ p.floorLen j₀ * (1 / 2 : ℝ) ^ (stageIdx n))
      atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).comp hstage_tend
    simpa [Function.comp_def] using tendsto_const_nhds.mul hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (p.height j₀)).mono hbound)

/-- Weak operator convergence to `0` of the Koopman unitary powers for `cubicSidonParams` on
`Lp ℂ 2 phaseVol`. -/
theorem cubicSidon_tendsto_inner_zero (f g : Lp ℂ 2 phaseVol) :
    Tendsto
      (fun n : ℕ ↦
        ⟪(koopmanL2CLM cubicSidonParams.equiv cubicSidonParams.measurePreserving ^ n) f, g⟫_ℂ)
      atTop (𝓝 0) := by
  let p := cubicSidonParams
  let U := koopmanL2CLM p.equiv p.measurePreserving
  have h0 : (0 : ℂ) = ⟪(0 : Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol) f, g⟫_ℂ := by simp
  rw [h0]
  let S : Submodule ℂ (Lp ℂ 2 phaseVol) := Submodule.span ℂ
    {u : Lp ℂ 2 phaseVol | ∃ (j₀ i₀ : ℕ), i₀ < p.height j₀ ∧
      u = indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₀)
        (p.volume_floorSetIoi_ne_top j₀ i₀) (1 : ℂ)}
  refine tendsto_inner_of_dense_bounded (fun n ↦ U ^ n) 1 (fun n ↦ ?_) 0 S
    (Submodule.dense_iff_topologicalClosure_eq_top.mp p.dense_span_floorSetIoi_indicator) ?_ f g
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, norm_koopmanL2CLM_pow_apply]
  · intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨j₁, i₁, hi₁, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hv =>
        rcases hv with ⟨j₂, i₂, hi₂, rfl⟩
        simp only [zero_apply, inner_zero_left]
        let j₀ := max j₁ j₂
        obtain ⟨S₁, hS₁, hE₁⟩ := p.floorSetIoi_sub_floorSetIoi j₁ (le_max_left j₁ j₂) hi₁
        obtain ⟨S₂, hS₂, hE₂⟩ := p.floorSetIoi_sub_floorSetIoi j₂ (le_max_right j₁ j₂) hi₂
        rw [biUnion_floorSetIoi_indicator_eq S₁ hS₁ hE₁,
          biUnion_floorSetIoi_indicator_eq S₂ hS₂ hE₂]
        simp only [map_sum, sum_inner, inner_sum]
        have htend_fin : ∀ (T : Finset ℕ) (f_seq : ℕ → ℕ → ℂ),
            (∀ a ∈ T, Tendsto (fun n ↦ f_seq n a) atTop (𝓝 0)) →
            Tendsto (fun n ↦ ∑ a ∈ T, f_seq n a) atTop (𝓝 0) := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert a T ha ih =>
            intro f_seq hf
            simp only [Finset.sum_insert ha]
            simpa using (hf a (Finset.mem_insert_self a T)).add
              (ih f_seq fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        exact htend_fin S₂ _ fun b hb ↦ htend_fin S₁ _ fun a ha ↦
          cubicSidon_tendsto_inner_floor j₀ a b (hS₁ a ha) (hS₂ b hb)
      | zero => simp
      | add a b _ _ iha ihb =>
        simp only [inner_add_right, zero_apply, inner_zero_left] at iha ihb ⊢
        simpa using iha.add ihb
      | smul c a _ iha =>
        simp only [inner_smul_right, zero_apply, inner_zero_left] at iha ⊢
        simpa using tendsto_const_nhds.mul iha
    | zero => simp
    | add a b _ _ iha ihb =>
      simp only [map_add, inner_add_left, zero_apply, inner_zero_left] at iha ihb ⊢
      simpa using iha.add ihb
    | smul c a _ iha =>
      simp only [map_smul, inner_smul_left, zero_apply, inner_zero_left] at iha ⊢
      simpa using tendsto_const_nhds.mul iha

/-- Strong mixing of the cubic $B_3$ Sidon rank-one automorphism `cubicSidonParams.equiv` on
`(PhaseSpace, phaseVol)`: for all finite-measure measurable sets `A, B`,
`phaseVol (T^[n] '' A ∩ B) → 0` as `n → ∞`. -/
theorem cubicSidon_mixing :
    ∀ A B : Set PhaseSpace, MeasurableSet A → phaseVol A < ⊤ →
      MeasurableSet B → phaseVol B < ⊤ →
      Tendsto (fun n : ℕ ↦
        phaseVol (((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[n]) '' A ∩ B))
        atTop (𝓝 0) := by
  intro A B hAm hAfin hBm hBfin
  let p := cubicSidonParams
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let fA := indicatorConstLp 2 hAm hAfin.ne (1 : ℂ)
  let fB := indicatorConstLp 2 hBm hBfin.ne (1 : ℂ)
  have hreal : Tendsto (fun n : ℕ ↦
      (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' A ∩ B)).toReal) atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp (cubicSidon_tendsto_inner_zero fB fA)
    refine hre.congr fun n ↦ ?_
    change (⟪(U ^ n) fB, fA⟫_ℂ).re = _
    rw [p.inner_koopman_pow_indicator n hBm hBfin.ne hAm hAfin.ne, Complex.ofReal_re]
    congr 1
    have himg_meas : MeasurableSet (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' A) := by
      rw [Set.image_eq_preimage_of_inverse
        (Function.LeftInverse.iterate p.equiv.symm_apply_apply n)
        (Function.RightInverse.iterate p.equiv.apply_symm_apply n)]
      exact (p.equiv.symm.measurable.iterate n) hAm
    have hpre : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' A ∩ B) =
        ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹' B ∩ A := by
      rw [Set.preimage_inter, (p.equiv.bijective.iterate n).injective.preimage_image,
        Set.inter_comm]
    rw [← hpre,
      (p.measurePreserving.iterate n).measure_preimage (himg_meas.inter hBm).nullMeasurableSet]
  have henn := ENNReal.tendsto_ofReal hreal
  have hfin_inter : ∀ n : ℕ,
      phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' A ∩ B) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hBfin.ne (measure_mono Set.inter_subset_right)
  simpa [ENNReal.ofReal_toReal (hfin_inter _)] using henn

end CubicSidonMixing

end Papers.arxiv_2410_11787
