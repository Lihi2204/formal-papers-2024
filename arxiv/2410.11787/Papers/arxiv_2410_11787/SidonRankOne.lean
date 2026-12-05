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
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Explicit Sidon Rank-One Construction: Mixing and Fourth-Power Overlap Summability

Constructs an explicit Sidon cutting-and-stacking rank-one transformation `sidonRankOneParams`
using quadratic Sidon column offsets $(8 \cdot 2^j + 2)(r_j^2 c + c^2)$ with
$r_j = 8 \cdot 2^j h_j$, proves unique-pair column overlap separation, deduces strong mixing
`sidonRankOne_mixing`, and establishes fourth-power correlation summability
`sidonRankOne_summable_fourth` for any finite union of stage floors.

## Main declarations

- `Papers.«arxiv-2410.11787».sidonRankOneParams`: explicit Sidon cutting-and-stacking parameters.
- `Papers.«arxiv-2410.11787».sidonRankOne_floor_overlap_le`: uniform $O(1 / r_j)$ overlap bound
  for stage floors on $[h_j, h_{j+1})$.
- `Papers.«arxiv-2410.11787».sidonRankOne_mixing`: strong mixing of `sidonRankOneParams.equiv`
  on `(PhaseSpace, phaseVol)`.
- `Papers.«arxiv-2410.11787».sidonRankOne_summable_fourth`: summability of
  $\sum_{n=0}^\infty \mathrm{phaseVol}(\mathbf{T}^n F \cap F)^4$ for any finite union $F$ of
  stage floors.

## Source correspondence

Corresponds to the Sidon rank-one mixing transformation $\mathbf{T}$ with
$\sum_n \mu(\mathbf{T}^n F \cap F)^4 < \infty$ in Section 4 (`main.tex` line 204, citing
Ryzhikov, *Mat. Sb.* 215:7 (2024)) of `arXiv:2410.11787`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Quadratic Sidon Column Offsets and Unique-Pair Separation -/

section SidonCombinatorics

private def sidonGridScale (j : ℕ) : ℕ := 8 * 2 ^ j + 2

private def sidonCutCount (j h : ℕ) : ℕ := 8 * 2 ^ j * h

private def sidonBasePos (j r c : ℕ) : ℕ := sidonGridScale j * (r ^ 2 * c + c ^ 2)

private lemma sidonGridScale_pos (j : ℕ) : 2 ≤ sidonGridScale j := by
  dsimp only [sidonGridScale]
  omega

private lemma sidonCutCount_ge_eight (j : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    8 ≤ sidonCutCount j h := by
  dsimp only [sidonCutCount]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  nlinarith

private lemma sidonBasePos_strictMono (j r : ℕ) : StrictMono (sidonBasePos j r) := by
  refine strictMono_nat_of_lt_succ fun c ↦ ?_
  dsimp only [sidonBasePos]
  have hs := sidonGridScale_pos j
  nlinarith

private lemma quad_sidon_injective {r c₁ c₂ c₁' c₂' : ℕ} (hr : 2 ≤ r)
    (hc₁ : c₁ < c₂) (hc₂ : c₂ < r) (hc₁' : c₁' < c₂') (hc₂' : c₂' < r)
    (heq : (r ^ 2 * c₂ + c₂ ^ 2) - (r ^ 2 * c₁ + c₁ ^ 2) =
      (r ^ 2 * c₂' + c₂' ^ 2) - (r ^ 2 * c₁' + c₁' ^ 2)) :
    c₁ = c₁' ∧ c₂ = c₂' := by
  have h1 : r ^ 2 * c₁ + c₁ ^ 2 ≤ r ^ 2 * c₂ + c₂ ^ 2 := by nlinarith
  have h2 : r ^ 2 * c₁' + c₁' ^ 2 ≤ r ^ 2 * c₂' + c₂' ^ 2 := by nlinarith
  have hz : (r * r : ℤ) * ((c₂ : ℤ) - c₁) + ((c₂ : ℤ) - c₁) * ((c₂ : ℤ) + c₁) =
      (r * r : ℤ) * ((c₂' : ℤ) - c₁') + ((c₂' : ℤ) - c₁') * ((c₂' : ℤ) + c₁') := by
    zify [h1, h2] at heq
    linarith [show (r : ℤ) ^ 2 = (r : ℤ) * r by ring,
      show ((c₂ : ℤ) - c₁) * ((c₂ : ℤ) + c₁) = (c₂ : ℤ) ^ 2 - (c₁ : ℤ) ^ 2 by ring,
      show ((c₂' : ℤ) - c₁') * ((c₂' : ℤ) + c₁') = (c₂' : ℤ) ^ 2 - (c₁' : ℤ) ^ 2 by ring]
  have hsum_lt1 : (c₂ : ℤ) + c₁ < (r : ℤ) * r := by nlinarith
  have hsum_lt2 : (c₂' : ℤ) + c₁' < (r : ℤ) * r := by nlinarith
  have hd_eq : (c₂ : ℤ) - c₁ = (c₂' : ℤ) - c₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (c₂ : ℤ) - c₁ + 1 ≤ (c₂' : ℤ) - c₁' := by omega
      nlinarith
    · have hle : (c₂' : ℤ) - c₁' + 1 ≤ (c₂ : ℤ) - c₁ := by omega
      nlinarith
  have hfac : ((c₂ : ℤ) - c₁) * ((c₂ : ℤ) + c₁) = ((c₂' : ℤ) - c₁') * ((c₂' : ℤ) + c₁') := by
    rw [hd_eq] at hz ⊢
    linarith
  rw [hd_eq] at hfac
  have hd_pos : (c₂' : ℤ) - c₁' ≠ 0 := by omega
  have hsum_eq : (c₂ : ℤ) + c₁ = (c₂' : ℤ) + c₁' := mul_left_cancel₀ hd_pos hfac
  exact ⟨by omega, by omega⟩

private lemma sidon_colDiff_sep {j h c₁ c₂ c₁' c₂' : ℕ} (hh : 1 ≤ h)
    (hc₁ : c₁ < c₂) (hc₂ : c₂ < sidonCutCount j h)
    (hc₁' : c₁' < c₂') (hc₂' : c₂' < sidonCutCount j h)
    (hne : (c₁, c₂) ≠ (c₁', c₂')) :
    2 * (h : ℤ) ≤
      |((sidonBasePos j (sidonCutCount j h) c₂ * h + c₂ : ℤ) -
          (sidonBasePos j (sidonCutCount j h) c₁ * h + c₁ : ℤ)) -
        ((sidonBasePos j (sidonCutCount j h) c₂' * h + c₂' : ℤ) -
          (sidonBasePos j (sidonCutCount j h) c₁' * h + c₁' : ℤ))| := by
  let r := sidonCutCount j h
  have hr2 : 2 ≤ r := le_trans (by decide) (sidonCutCount_ge_eight j hh)
  have hne_q : (r ^ 2 * c₂ + c₂ ^ 2) - (r ^ 2 * c₁ + c₁ ^ 2) ≠
      (r ^ 2 * c₂' + c₂' ^ 2) - (r ^ 2 * c₁' + c₁' ^ 2) := by
    intro heq
    obtain ⟨h1, h2⟩ := quad_sidon_injective hr2 hc₁ hc₂ hc₁' hc₂' heq
    exact hne (Prod.ext h1 h2)
  have hmono := sidonBasePos_strictMono j r
  have hb1 : sidonBasePos j r c₁ ≤ sidonBasePos j r c₂ := (hmono.monotone hc₁.le)
  have hb2 : sidonBasePos j r c₁' ≤ sidonBasePos j r c₂' := (hmono.monotone hc₁'.le)
  have hq1 : r ^ 2 * c₁ + c₁ ^ 2 ≤ r ^ 2 * c₂ + c₂ ^ 2 := by nlinarith
  have hq2 : r ^ 2 * c₁' + c₁' ^ 2 ≤ r ^ 2 * c₂' + c₂' ^ 2 := by nlinarith
  have hq_ne : (((r ^ 2 * c₂ + c₂ ^ 2 : ℕ) : ℤ) - ((r ^ 2 * c₁ + c₁ ^ 2 : ℕ) : ℤ)) ≠
      (((r ^ 2 * c₂' + c₂' ^ 2 : ℕ) : ℤ) - ((r ^ 2 * c₁' + c₁' ^ 2 : ℕ) : ℤ)) := by
    intro heq
    apply hne_q
    zify [hq1, hq2]
    exact heq
  have hc_bound : |((c₂ : ℤ) - c₁) - ((c₂' : ℤ) - c₁')| ≤ (r : ℤ) := by
    rw [abs_le]
    constructor <;> omega
  have hscale_eq : (sidonGridScale j : ℤ) * (h : ℤ) - (sidonCutCount j h : ℤ) = 2 * (h : ℤ) := by
    dsimp only [sidonGridScale, sidonCutCount]
    push_cast
    ring
  rcases lt_or_gt_of_ne hq_ne with hlt | hgt
  · have hq_step : (((r ^ 2 * c₂ + c₂ ^ 2 : ℕ) : ℤ) - ((r ^ 2 * c₁ + c₁ ^ 2 : ℕ) : ℤ)) + 1 ≤
        (((r ^ 2 * c₂' + c₂' ^ 2 : ℕ) : ℤ) - ((r ^ 2 * c₁' + c₁' ^ 2 : ℕ) : ℤ)) := by omega
    have hb_step : ((sidonBasePos j r c₂ : ℤ) - sidonBasePos j r c₁) + (sidonGridScale j : ℤ) ≤
        ((sidonBasePos j r c₂' : ℤ) - sidonBasePos j r c₁') := by
      dsimp only [sidonBasePos]
      push_cast
      have hmul_s := mul_le_mul_of_nonneg_left hq_step (Nat.cast_nonneg (sidonGridScale j))
      push_cast at hmul_s
      linarith
    have hmul_le : (((sidonBasePos j r c₂ : ℤ) - sidonBasePos j r c₁) + (sidonGridScale j : ℤ)) *
        (h : ℤ) ≤ (((sidonBasePos j r c₂' : ℤ) - sidonBasePos j r c₁')) * (h : ℤ) :=
      mul_le_mul_of_nonneg_right hb_step (Nat.cast_nonneg h)
    rw [add_mul, sub_mul, sub_mul] at hmul_le
    dsimp only [r] at hmul_le
    have hneg : ((sidonBasePos j r c₂ * h + c₂ : ℤ) - (sidonBasePos j r c₁ * h + c₁ : ℤ)) -
        ((sidonBasePos j r c₂' * h + c₂' : ℤ) - (sidonBasePos j r c₁' * h + c₁' : ℤ)) ≤
        -(2 * (h : ℤ)) := by
      rw [abs_le] at hc_bound
      dsimp only [r] at hc_bound ⊢
      linarith
    exact le_abs.mpr (Or.inr (by linarith))
  · have hq_step : (((r ^ 2 * c₂' + c₂' ^ 2 : ℕ) : ℤ) - ((r ^ 2 * c₁' + c₁' ^ 2 : ℕ) : ℤ)) + 1 ≤
        (((r ^ 2 * c₂ + c₂ ^ 2 : ℕ) : ℤ) - ((r ^ 2 * c₁ + c₁ ^ 2 : ℕ) : ℤ)) := by omega
    have hb_step : ((sidonBasePos j r c₂' : ℤ) - sidonBasePos j r c₁') + (sidonGridScale j : ℤ) ≤
        ((sidonBasePos j r c₂ : ℤ) - sidonBasePos j r c₁) := by
      dsimp only [sidonBasePos]
      push_cast
      have hmul_s := mul_le_mul_of_nonneg_left hq_step (Nat.cast_nonneg (sidonGridScale j))
      push_cast at hmul_s
      linarith
    have hmul_le : (((sidonBasePos j r c₂' : ℤ) - sidonBasePos j r c₁') + (sidonGridScale j : ℤ)) *
        (h : ℤ) ≤ (((sidonBasePos j r c₂ : ℤ) - sidonBasePos j r c₁)) * (h : ℤ) :=
      mul_le_mul_of_nonneg_right hb_step (Nat.cast_nonneg h)
    rw [add_mul, sub_mul, sub_mul] at hmul_le
    dsimp only [r] at hmul_le
    have hpos : 2 * (h : ℤ) ≤
        ((sidonBasePos j r c₂ * h + c₂ : ℤ) - (sidonBasePos j r c₁ * h + c₁ : ℤ)) -
        ((sidonBasePos j r c₂' * h + c₂' : ℤ) - (sidonBasePos j r c₁' * h + c₁' : ℤ)) := by
      rw [abs_le] at hc_bound
      dsimp only [r] at hc_bound ⊢
      linarith
    exact le_abs.mpr (Or.inl hpos)

private def sidonSpacers (j h : ℕ) (c : Fin (sidonCutCount j h)) : ℕ :=
  (sidonBasePos j (sidonCutCount j h) (c.1 + 1) -
    sidonBasePos j (sidonCutCount j h) c.1 - 1) * h + 1

private lemma colStartNat_sidonSpacers (j h : ℕ) {c : ℕ} (hc : c ≤ sidonCutCount j h) :
    colStartNat h (sidonCutCount j h) (sidonSpacers j h) c =
      sidonBasePos j (sidonCutCount j h) c * h + c := by
  induction c with
  | zero =>
    change 0 = sidonBasePos j (sidonCutCount j h) 0 * h + 0
    simp [sidonBasePos]
  | succ m ih =>
    have hm_lt : m < sidonCutCount j h := hc
    rw [colStartNat_succ, dite_eq_left hm_lt, ih hm_lt.le]
    dsimp only [sidonSpacers]
    have hstep : sidonBasePos j (sidonCutCount j h) m + 1 ≤
        sidonBasePos j (sidonCutCount j h) (m + 1) :=
      (sidonBasePos_strictMono j (sidonCutCount j h)).lt_iff_lt.mpr (Nat.lt_succ_self m)
    have hsub : (sidonBasePos j (sidonCutCount j h) (m + 1) -
        sidonBasePos j (sidonCutCount j h) m - 1) * h + h =
        (sidonBasePos j (sidonCutCount j h) (m + 1) -
          sidonBasePos j (sidonCutCount j h) m) * h := by
      cases h with
      | zero => simp
      | succ h' =>
        rw [← Nat.succ_mul]
        congr 1
        omega
    have hadd : sidonBasePos j (sidonCutCount j h) m * h +
        (sidonBasePos j (sidonCutCount j h) (m + 1) -
          sidonBasePos j (sidonCutCount j h) m) * h =
        sidonBasePos j (sidonCutCount j h) (m + 1) * h := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    omega

private lemma colStartNat_eq_mul_add_sum (h r : ℕ) (s : Fin r → ℕ) :
    colStartNat h r s r = r * h + ∑ c : Fin r, s c := by
  have hgen : ∀ k ≤ r,
      colStartNat h r s k = k * h + ∑ c : Fin r, if (c : ℕ) < k then s c else 0 := by
    intro k hk
    induction k with
    | zero =>
      change 0 = 0 * h + ∑ c : Fin r, if (c : ℕ) < 0 then s c else 0
      simp
    | succ k ihk =>
      rw [colStartNat_succ, dite_eq_left (Nat.lt_of_succ_le hk), ihk (Nat.le_of_succ_le hk)]
      have hterm : ∀ c : Fin r,
          (if (c : ℕ) < k + 1 then s c else 0) =
            (if (c : ℕ) < k then s c else 0) + if (c : ℕ) = k then s c else 0 := fun c ↦ by
        split_ifs <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsing : (∑ c : Fin r, if (c : ℕ) = k then s c else 0) = s ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro c _ hc
          have hne : (c : ℕ) ≠ k := fun h ↦ hc (Fin.ext h)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsing, Nat.succ_mul]
      omega
  simpa using hgen r le_rfl

private def sidonHeightRec : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let h := sidonHeightRec j
    let r := sidonCutCount j h
    colStartNat h r (sidonSpacers j h) r

private lemma sidonHeightRec_pos (j : ℕ) : 1 ≤ sidonHeightRec j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp only [sidonHeightRec]
    rw [colStartNat_sidonSpacers j _ le_rfl]
    have hp := (sidonBasePos_strictMono j (sidonCutCount j (sidonHeightRec j))).lt_iff_lt.mpr
      (lt_of_lt_of_le (by decide : 0 < 8) (sidonCutCount_ge_eight j ih))
    have h0 : sidonBasePos j (sidonCutCount j (sidonHeightRec j)) 0 = 0 := by
      simp [sidonBasePos]
    nlinarith

/-- Explicit Sidon cutting-and-stacking parameters `(r, s)` on `(PhaseSpace, phaseVol)`. -/
def sidonRankOneParams : RankOneParams where
  r j := sidonCutCount j (sidonHeightRec j)
  hr j := le_trans (by decide) (sidonCutCount_ge_eight j (sidonHeightRec_pos j))
  s j := sidonSpacers j (sidonHeightRec j)
  hs_top j := by
    dsimp only [sidonSpacers]
    omega
  htend := by
    have hheight : ∀ j : ℕ, (stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
        (fun k ↦ sidonSpacers k (sidonHeightRec k)) j).height = sidonHeightRec j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        change (sidonCutCount j (sidonHeightRec j)) *
          (stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
            (fun k ↦ sidonSpacers k (sidonHeightRec k)) j).height +
          ∑ c : Fin (sidonCutCount j (sidonHeightRec j)), sidonSpacers j (sidonHeightRec j) c = _
        rw [ih]
        dsimp only [sidonHeightRec]
        exact (colStartNat_eq_mul_add_sum (sidonHeightRec j)
          (sidonCutCount j (sidonHeightRec j)) (sidonSpacers j (sidonHeightRec j))).symm
    have htot_eq : ∀ j : ℕ, (stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
        (fun k ↦ sidonSpacers k (sidonHeightRec k)) j).totalLen =
        (sidonHeightRec j : ℝ) * (stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
          (fun k ↦ sidonSpacers k (sidonHeightRec k)) j).floorLen := by
      intro j
      induction j with
      | zero =>
        change (1 : ℝ) = (sidonHeightRec 0 : ℝ) * 1
        simp [sidonHeightRec]
      | succ j ih =>
        let g := stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
          (fun k ↦ sidonSpacers k (sidonHeightRec k)) j
        let r := sidonCutCount j (sidonHeightRec j)
        let s := sidonSpacers j (sidonHeightRec j)
        have hr_pos : (0 : ℝ) < r := by
          exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8)
            (sidonCutCount_ge_eight j (sidonHeightRec_pos j))
        have hstep_tot : (nextStageGeom r s g).totalLen =
            g.totalLen + ((∑ c : Fin r, s c : ℕ) : ℝ) * (g.floorLen / (r : ℝ)) := rfl
        have hstep_h : (nextStageGeom r s g).height = r * g.height + ∑ c : Fin r, s c := rfl
        have hh_next : (nextStageGeom r s g).height = sidonHeightRec (j + 1) := hheight (j + 1)
        change (nextStageGeom r s g).totalLen =
          (sidonHeightRec (j + 1) : ℝ) * (g.floorLen / (r : ℝ))
        rw [hstep_tot, ih, ← hh_next, hstep_h, hheight j]
        push_cast
        rw [add_mul, mul_comm (r : ℝ), mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
    have hL_pos : ∀ j : ℕ, 0 < (stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
        (fun k ↦ sidonSpacers k (sidonHeightRec k)) j).floorLen := by
      intro j
      induction j with
      | zero => exact zero_lt_one
      | succ j ih =>
        have hr_pos : (0 : ℝ) < sidonCutCount j (sidonHeightRec j) := by
          exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8)
            (sidonCutCount_ge_eight j (sidonHeightRec_pos j))
        exact div_pos ih hr_pos
    have hlin : ∀ j : ℕ, (j + 1 : ℝ) ≤ (stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
        (fun k ↦ sidonSpacers k (sidonHeightRec k)) j).totalLen := by
      intro j
      induction j with
      | zero =>
        change ((0 : ℕ) + 1 : ℝ) ≤ 1
        norm_num
      | succ j ih =>
        let g := stageRec (fun k ↦ sidonCutCount k (sidonHeightRec k))
          (fun k ↦ sidonSpacers k (sidonHeightRec k)) j
        let r := sidonCutCount j (sidonHeightRec j)
        let s := sidonSpacers j (sidonHeightRec j)
        have hsum_ge : r * sidonHeightRec j ≤ ∑ c : Fin r, s c := by
          have hterm : ∀ c : Fin r, sidonHeightRec j ≤ s c := by
            rintro ⟨c_val, hc_val⟩
            dsimp only [s, sidonSpacers, sidonBasePos]
            set R := sidonCutCount j (sidonHeightRec j)
            have hs_ge := sidonGridScale_pos j
            have hq_ge : 1 ≤ (R ^ 2 * (c_val + 1) + (c_val + 1) ^ 2) -
                (R ^ 2 * c_val + c_val ^ 2) := by
              have : R ^ 2 * c_val + c_val ^ 2 < R ^ 2 * (c_val + 1) + (c_val + 1) ^ 2 := by
                nlinarith
              omega
            have hmul_sub : sidonGridScale j *
                ((R ^ 2 * (c_val + 1) + (c_val + 1) ^ 2) - (R ^ 2 * c_val + c_val ^ 2)) =
                sidonGridScale j * (R ^ 2 * (c_val + 1) + (c_val + 1) ^ 2) -
                  sidonGridScale j * (R ^ 2 * c_val + c_val ^ 2) :=
              Nat.mul_sub _ _ _
            have hsub : 1 ≤ sidonGridScale j * (R ^ 2 * (c_val + 1) + (c_val + 1) ^ 2) -
                sidonGridScale j * (R ^ 2 * c_val + c_val ^ 2) - 1 := by
              have h2 : 2 ≤ sidonGridScale j *
                  ((R ^ 2 * (c_val + 1) + (c_val + 1) ^ 2) - (R ^ 2 * c_val + c_val ^ 2)) := by
                nlinarith
              omega
            nlinarith [sidonHeightRec_pos j]
          calc
            r * sidonHeightRec j = ∑ _c : Fin r, sidonHeightRec j := by simp
            _ ≤ ∑ c : Fin r, s c := Finset.sum_le_sum fun c _ ↦ hterm c
        have h1 : (1 : ℝ) ≤ (∑ x : Fin r, (s x : ℝ)) * (g.floorLen / (r : ℝ)) := by
          have hr_pos : (0 : ℝ) < r := by
            exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8)
              (sidonCutCount_ge_eight j (sidonHeightRec_pos j))
          have hsum_cast : (r : ℝ) * (sidonHeightRec j : ℝ) ≤ (∑ x : Fin r, (s x : ℝ)) := by
            exact_mod_cast hsum_ge
          calc
            (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
            _ ≤ g.totalLen := ih
            _ = (sidonHeightRec j : ℝ) * g.floorLen := htot_eq j
            _ = ((r : ℝ) * (sidonHeightRec j : ℝ)) * (g.floorLen / (r : ℝ)) := by
              rw [mul_comm (r : ℝ), mul_assoc, mul_div_cancel₀ _ hr_pos.ne']
            _ ≤ (∑ x : Fin r, (s x : ℝ)) * (g.floorLen / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hsum_cast (div_nonneg (hL_pos j).le hr_pos.le)
        change g.totalLen + ((∑ x : Fin r, s x : ℕ) : ℝ) * (g.floorLen / (r : ℝ)) ≥ _
        push_cast
        linarith
    exact tendsto_atTop_mono hlin
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr
        fun j ↦ by simp)

private lemma sidonRankOneParams_height_eq (j : ℕ) :
    sidonRankOneParams.height j = sidonHeightRec j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [RankOneParams.height_succ, ih]
    change sidonCutCount j (sidonHeightRec j) * sidonHeightRec j +
      ∑ c : Fin (sidonCutCount j (sidonHeightRec j)), sidonSpacers j (sidonHeightRec j) c =
      sidonHeightRec (j + 1)
    dsimp only [sidonHeightRec]
    exact (colStartNat_eq_mul_add_sum (sidonHeightRec j)
      (sidonCutCount j (sidonHeightRec j)) (sidonSpacers j (sidonHeightRec j))).symm

private lemma sidonRankOneParams_colStart_eq (j : ℕ) {c : ℕ}
    (hc : c ≤ sidonRankOneParams.r j) :
    sidonRankOneParams.colStart j c =
      sidonBasePos j (sidonRankOneParams.r j) c * sidonRankOneParams.height j + c := by
  rw [RankOneParams.colStart_def, sidonRankOneParams_height_eq j]
  exact colStartNat_sidonSpacers j (sidonHeightRec j) hc

private lemma sidonRankOneParams_r_eq (j : ℕ) :
    sidonRankOneParams.r j = sidonCutCount j (sidonRankOneParams.height j) := by
  change sidonCutCount j (sidonHeightRec j) = sidonCutCount j (sidonRankOneParams.height j)
  rw [sidonRankOneParams_height_eq j]

private lemma sidonRankOneParams_height_succ_le (j : ℕ) :
    sidonRankOneParams.height (j + 1) ≤
      (16 * 2 ^ j + 5) * sidonRankOneParams.r j ^ 3 * sidonRankOneParams.height j := by
  have hr_eq : sidonRankOneParams.r j = sidonCutCount j (sidonRankOneParams.height j) :=
    sidonRankOneParams_r_eq j
  have hcol := sidonRankOneParams_colStart_eq j (c := sidonRankOneParams.r j) le_rfl
  rw [sidonRankOneParams.colStart_top j] at hcol
  rw [hcol]
  dsimp only [sidonBasePos, sidonGridScale]
  have hr_ge : 8 ≤ sidonRankOneParams.r j := by
    rw [hr_eq]
    exact sidonCutCount_ge_eight j (sidonRankOneParams.height_pos j)
  have hh_pos : 1 ≤ sidonRankOneParams.height j := sidonRankOneParams.height_pos j
  have hp_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [show sidonRankOneParams.r j ^ 3 = sidonRankOneParams.r j ^ 2 * sidonRankOneParams.r j by ring]
  have hr2_le : sidonRankOneParams.r j ^ 2 ≤
      sidonRankOneParams.r j ^ 2 * sidonRankOneParams.r j :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hcoef : (8 * 2 ^ j + 2) * (sidonRankOneParams.r j ^ 2 * sidonRankOneParams.r j +
      sidonRankOneParams.r j ^ 2) + 1 ≤
      (16 * 2 ^ j + 5) * (sidonRankOneParams.r j ^ 2 * sidonRankOneParams.r j) := by
    nlinarith
  nlinarith

private lemma sidonRankOneParams_height_strictMono : StrictMono sidonRankOneParams.height := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [sidonRankOneParams.height_succ j]
  have hr : 2 ≤ sidonRankOneParams.r j := sidonRankOneParams.hr j
  have hh : 1 ≤ sidonRankOneParams.height j := sidonRankOneParams.height_pos j
  have hsum : 0 ≤ ∑ c : Fin (sidonRankOneParams.r j), sidonRankOneParams.s j c := Nat.zero_le _
  nlinarith

private lemma sidonRankOne_spacer_ge (j c : ℕ) (hc : c < sidonRankOneParams.r (j + 1)) :
    2 * sidonRankOneParams.height (j + 1) ≤ sidonRankOneParams.s (j + 1) ⟨c, hc⟩ := by
  have hr_eq : sidonRankOneParams.r (j + 1) =
      sidonCutCount (j + 1) (sidonHeightRec (j + 1)) := rfl
  have hs_eq : sidonRankOneParams.s (j + 1) ⟨c, hc⟩ =
      sidonSpacers (j + 1) (sidonHeightRec (j + 1)) ⟨c, hr_eq ▸ hc⟩ := rfl
  rw [hs_eq, sidonRankOneParams_height_eq (j + 1)]
  unfold sidonSpacers sidonBasePos
  have hs_ge : 3 ≤ sidonGridScale (j + 1) := by
    unfold sidonGridScale
    have := @Nat.one_le_two_pow (j + 1)
    omega
  set R := sidonCutCount (j + 1) (sidonHeightRec (j + 1))
  have hpos_ge : 1 ≤ (R ^ 2 * (c + 1) + (c + 1) ^ 2) - (R ^ 2 * c + c ^ 2) := by
    have hlt : R ^ 2 * c + c ^ 2 < R ^ 2 * (c + 1) + (c + 1) ^ 2 := by nlinarith
    omega
  have hmul_sub : sidonGridScale (j + 1) *
      ((R ^ 2 * (c + 1) + (c + 1) ^ 2) - (R ^ 2 * c + c ^ 2)) =
      sidonGridScale (j + 1) * (R ^ 2 * (c + 1) + (c + 1) ^ 2) -
        sidonGridScale (j + 1) * (R ^ 2 * c + c ^ 2) :=
    Nat.mul_sub _ _ _
  have hsub_ge : 2 ≤ sidonGridScale (j + 1) * (R ^ 2 * (c + 1) + (c + 1) ^ 2) -
      sidonGridScale (j + 1) * (R ^ 2 * c + c ^ 2) - 1 := by
    have h3 : 3 ≤ sidonGridScale (j + 1) *
        ((R ^ 2 * (c + 1) + (c + 1) ^ 2) - (R ^ 2 * c + c ^ 2)) := by nlinarith
    omega
  nlinarith [sidonHeightRec_pos (j + 1)]

/-! ### 2. Single-Pair Floor Overlap Bound, Mixing, and Fourth-Power Summability -/

/-- For any stage `j`, any two stage-`j` floors `i₁, i₂ < height j`, and any shift
`n ∈ [height j, height (j + 1))`, the overlap of `T^n (floor i₁)` and `floor i₂` has measure at
most `floorLen (j + 1)` and vanishes unless `n` lies within `height j` of some column offset
difference `colStart j c₂ - colStart j c₁` with `c₁ < c₂ < r j`. -/
theorem sidonRankOne_floor_overlap_le (j i₁ i₂ n : ℕ)
    (hi₁ : i₁ < sidonRankOneParams.height j) (hi₂ : i₂ < sidonRankOneParams.height j)
    (hn_lo : sidonRankOneParams.height j ≤ n) (hn_hi : n < sidonRankOneParams.height (j + 1)) :
    phaseVol (((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        sidonRankOneParams.floorSetIoi j i₁ ∩ sidonRankOneParams.floorSetIoi j i₂) ≤
      ENNReal.ofReal (sidonRankOneParams.floorLen (j + 1)) ∧
    ((((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        sidonRankOneParams.floorSetIoi j i₁ ∩ sidonRankOneParams.floorSetIoi j i₂).Nonempty →
      ∃ c₁ c₂ : ℕ, c₁ < c₂ ∧ c₂ < sidonRankOneParams.r j ∧
        sidonRankOneParams.colStart j c₂ - sidonRankOneParams.colStart j c₁ ≤
          n + sidonRankOneParams.height j ∧
        n ≤ sidonRankOneParams.colStart j c₂ - sidonRankOneParams.colStart j c₁ +
          sidonRankOneParams.height j) := by
  let p := sidonRankOneParams
  have h1_cols := p.floorSetIoi_eq_biUnion_cols j hi₁
  have h2_cols := p.floorSetIoi_eq_biUnion_cols j hi₂
  have hinter_eq :
      ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹' p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂ =
      ⋃ c₁ ∈ Finset.range (p.r j), ⋃ c₂ ∈ Finset.range (p.r j),
        ((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁ + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂) := by
    rw [h1_cols, h2_cols, Set.preimage_iUnion₂]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact ⟨fun ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩ ↦ ⟨c₁, hc₁, c₂, hc₂, hx₁, hx₂⟩,
      fun ⟨c₁, hc₁, c₂, hc₂, hx₁, hx₂⟩ ↦ ⟨⟨c₁, hc₁, hx₁⟩, ⟨c₂, hc₂, hx₂⟩⟩⟩
  have hterm_empty : ∀ {c₁ c₂ : ℕ}, c₁ < p.r j → c₂ < p.r j →
      (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁ + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂)).Nonempty →
      c₂ < c₁ ∧ p.colStart j c₂ + i₂ + n = p.colStart j c₁ + i₁ := by
    intro c₁ c₂ hc₁ hc₂ ⟨x, hxn, hx₂⟩
    dsimp only [p] at hc₁ hc₂ hxn hx₂ ⊢
    have h1 : sidonRankOneParams.colStart j c₁ + i₁ < sidonRankOneParams.height (j + 1) :=
      Nat.lt_of_succ_lt (sidonRankOneParams.colStart_add_lt_top j ⟨c₁, hc₁⟩ hi₁)
    rw [Set.mem_preimage, sidonRankOneParams.floorSetIoi_eq_biUnion_cols (j + 1) h1,
      Set.mem_iUnion₂] at hxn
    obtain ⟨c₄, hc₄, hxn'⟩ := hxn
    rw [Finset.mem_range] at hc₄
    have hlt1 : sidonRankOneParams.colStart (j + 1) c₄ +
        (sidonRankOneParams.colStart j c₁ + i₁) < sidonRankOneParams.height (j + 2) :=
      Nat.lt_of_succ_lt (sidonRankOneParams.colStart_add_lt_top (j + 1) ⟨c₄, hc₄⟩ h1)
    have hlt2 : sidonRankOneParams.colStart j c₂ + i₂ < sidonRankOneParams.height (j + 1) :=
      Nat.lt_of_succ_lt (sidonRankOneParams.colStart_add_lt_top j ⟨c₂, hc₂⟩ hi₂)
    have hcol2 := sidonRankOneParams.floorSetIoi_eq_biUnion_cols (j + 1) hlt2
    rw [hcol2, Set.mem_iUnion₂] at hx₂
    obtain ⟨c₃, hc₃, hx₂'⟩ := hx₂
    rw [Finset.mem_range] at hc₃
    have hlt2' : sidonRankOneParams.colStart (j + 1) c₃ +
        (sidonRankOneParams.colStart j c₂ + i₂) + n < sidonRankOneParams.height (j + 2) := by
      have hs_ge := sidonRankOne_spacer_ge j c₃ hc₃
      have hstep_c : sidonRankOneParams.colStart (j + 1) (c₃ + 1) =
          sidonRankOneParams.colStart (j + 1) c₃ + sidonRankOneParams.height (j + 1) +
            sidonRankOneParams.s (j + 1) ⟨c₃, hc₃⟩ := by
        rw [sidonRankOneParams.colStart_succ (j + 1) c₃, dite_eq_left hc₃]
      have hmono : sidonRankOneParams.colStart (j + 1) (c₃ + 1) ≤
          sidonRankOneParams.colStart (j + 1) (sidonRankOneParams.r (j + 1)) :=
        (colStartNat_mono_of_pos (sidonRankOneParams.height_pos (j + 1))
          (sidonRankOneParams.r (j + 1)) (sidonRankOneParams.s (j + 1))).monotone
          (Nat.succ_le_of_lt hc₃)
      have htop : sidonRankOneParams.colStart (j + 1) (sidonRankOneParams.r (j + 1)) =
          sidonRankOneParams.height (j + 2) := sidonRankOneParams.colStart_top (j + 1)
      omega
    have himg_x₂ : ((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) x ∈
        sidonRankOneParams.floorSetIoi (j + 2)
          (sidonRankOneParams.colStart (j + 1) c₃ +
            (sidonRankOneParams.colStart j c₂ + i₂) + n) :=
      (sidonRankOneParams.image_iterate_floorSetIoi (j + 2)
        (i := sidonRankOneParams.colStart (j + 1) c₃ +
          (sidonRankOneParams.colStart j c₂ + i₂)) (k := n) hlt2') ▸
        ⟨x, hx₂', rfl⟩
    have hidx_eq : sidonRankOneParams.colStart (j + 1) c₄ +
        (sidonRankOneParams.colStart j c₁ + i₁) =
        sidonRankOneParams.colStart (j + 1) c₃ +
          (sidonRankOneParams.colStart j c₂ + i₂) + n := by
      by_contra hne
      exact Set.disjoint_left.mp
        (sidonRankOneParams.pairwiseDisjoint_floorSetIoi (j + 2)
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt1))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2')) hne) hxn' himg_x₂
    have hc43 : c₄ = c₃ := by
      by_contra hne_c
      have hh_pos := sidonRankOneParams.height_pos j
      have hmono := colStartNat_mono_of_pos (sidonRankOneParams.height_pos (j + 1))
        (sidonRankOneParams.r (j + 1)) (sidonRankOneParams.s (j + 1))
      rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
      · have hs_ge := sidonRankOne_spacer_ge j c₄ hc₄
        have hstep_c : sidonRankOneParams.colStart (j + 1) (c₄ + 1) ≤
            sidonRankOneParams.colStart (j + 1) c₃ :=
          hmono.monotone (Nat.succ_le_of_lt hlt_c)
        rw [sidonRankOneParams.colStart_succ (j + 1) c₄, dite_eq_left hc₄] at hstep_c
        change sidonRankOneParams.colStart (j + 1) c₄ + sidonRankOneParams.height (j + 1) +
          sidonRankOneParams.s (j + 1) ⟨c₄, hc₄⟩ ≤
          sidonRankOneParams.colStart (j + 1) c₃ at hstep_c
        omega
      · have hs_ge := sidonRankOne_spacer_ge j c₃ hc₃
        have hstep_c : sidonRankOneParams.colStart (j + 1) (c₃ + 1) ≤
            sidonRankOneParams.colStart (j + 1) c₄ :=
          hmono.monotone (Nat.succ_le_of_lt hgt_c)
        rw [sidonRankOneParams.colStart_succ (j + 1) c₃, dite_eq_left hc₃] at hstep_c
        change sidonRankOneParams.colStart (j + 1) c₃ + sidonRankOneParams.height (j + 1) +
          sidonRankOneParams.s (j + 1) ⟨c₃, hc₃⟩ ≤
          sidonRankOneParams.colStart (j + 1) c₄ at hstep_c
        omega
    subst hc43
    have heq_inner : sidonRankOneParams.colStart j c₂ + i₂ + n =
        sidonRankOneParams.colStart j c₁ + i₁ := by omega
    have hc21 : c₂ < c₁ := by
      by_contra hle
      have hcs : sidonRankOneParams.colStart j c₁ ≤ sidonRankOneParams.colStart j c₂ :=
        (colStartNat_mono_of_pos (sidonRankOneParams.height_pos j)
          (sidonRankOneParams.r j) (sidonRankOneParams.s j)).monotone (Nat.not_lt.mp hle)
      change sidonRankOneParams.colStart j c₁ ≤ sidonRankOneParams.colStart j c₂ at hcs
      omega
    exact ⟨hc21, heq_inner⟩
  have hunique : ∀ (c₁ c₂ c₁' c₂' : ℕ), c₁ < p.r j → c₂ < p.r j → c₁' < p.r j → c₂' < p.r j →
      (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁ + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂)).Nonempty →
      (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁' + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂' + i₂)).Nonempty →
      c₁ = c₁' ∧ c₂ = c₂' := by
    intro c₁ c₂ c₁' c₂' hc₁ hc₂ hc₁' hc₂' hne1 hne2
    obtain ⟨hc21, heq1⟩ := hterm_empty hc₁ hc₂ hne1
    obtain ⟨hc21', heq2⟩ := hterm_empty hc₁' hc₂' hne2
    by_contra hpair
    have hr_def : p.r j = sidonCutCount j (p.height j) := sidonRankOneParams_r_eq j
    have hcs_z : ∀ c ≤ p.r j, (p.colStart j c : ℤ) =
        (sidonBasePos j (sidonCutCount j (p.height j)) c : ℤ) * (p.height j : ℤ) + (c : ℤ) := by
      intro c hc
      have h := sidonRankOneParams_colStart_eq j hc
      rw [hr_def] at h
      exact_mod_cast h
    have hc₁_cut : c₁ < sidonCutCount j (p.height j) := hr_def ▸ hc₁
    have hc₁'_cut : c₁' < sidonCutCount j (p.height j) := hr_def ▸ hc₁'
    have hsep := sidon_colDiff_sep (j := j) (h := p.height j) (p.height_pos j)
      hc21 hc₁_cut hc21' hc₁'_cut (fun hp ↦ hpair ⟨congrArg Prod.snd hp, congrArg Prod.fst hp⟩)
    rw [← hcs_z c₂ hc₂.le, ← hcs_z c₁ hc₁.le,
      ← hcs_z c₂' hc₂'.le, ← hcs_z c₁' hc₁'.le] at hsep
    have hdiff_small : |((p.colStart j c₁ : ℤ) - (p.colStart j c₂ : ℤ)) -
        ((p.colStart j c₁' : ℤ) - (p.colStart j c₂' : ℤ))| < 2 * (p.height j : ℤ) := by
      rw [abs_lt]
      have := p.height_pos j
      constructor <;> omega
    rw [← not_lt] at hsep
    exact hsep hdiff_small
  by_cases hex : ∃ (c₁ c₂ : ℕ), c₁ < p.r j ∧ c₂ < p.r j ∧
      (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi (j + 1) (p.colStart j c₁ + i₁) ∩
          p.floorSetIoi (j + 1) (p.colStart j c₂ + i₂)).Nonempty
  · obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := hex
    obtain ⟨hc21, heq⟩ := hterm_empty hc₁ hc₂ hne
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
      obtain ⟨rfl, rfl⟩ := hunique c₁ c₂ c₁' c₂' hc₁ hc₂ hc₁' hc₂' hne ⟨x, hx''⟩
      exact hx''.2
    have hle : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂) ≤ ENNReal.ofReal (p.floorLen (j + 1)) :=
      (measure_mono hsub).trans (le_of_eq (p.volume_floorSetIoi (j + 1) _))
    refine ⟨hle, fun _ ↦ ?_⟩
    dsimp only [p] at hc₁ heq
    exact ⟨c₂, c₁, hc21, hc₁, by omega, by omega⟩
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
    have hmeas0 : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
        p.floorSetIoi j i₁ ∩ p.floorSetIoi j i₂) ≤ ENNReal.ofReal (p.floorLen (j + 1)) := by
      rw [hemp, measure_empty]
      exact zero_le
    exact ⟨hmeas0, fun hne ↦ absurd (hemp ▸ hne) Set.not_nonempty_empty⟩

private lemma sidonRankOne_stage_for_shift {n : ℕ} (hn : 1 ≤ n) :
    ∃ j : ℕ, sidonRankOneParams.height j ≤ n ∧ n < sidonRankOneParams.height (j + 1) := by
  have htend : Tendsto sidonRankOneParams.height atTop atTop :=
    sidonRankOneParams_height_strictMono.tendsto_atTop
  have hex : ∃ j : ℕ, n < sidonRankOneParams.height j :=
    (htend.eventually (eventually_gt_atTop n)).exists
  let J := Nat.find hex
  have hJ_gt : n < sidonRankOneParams.height J := Nat.find_spec hex
  have hJ_ne : J ≠ 0 := by
    intro h0
    rw [h0, sidonRankOneParams.height_zero] at hJ_gt
    omega
  obtain ⟨j, hjJ⟩ := Nat.exists_eq_succ_of_ne_zero hJ_ne
  rw [hjJ] at hJ_gt
  have hj_le : sidonRankOneParams.height j ≤ n :=
    Nat.not_lt.mp (Nat.find_min hex (show j < J by omega))
  exact ⟨j, hj_le, hJ_gt⟩

/-- Strong mixing of the Sidon rank-one automorphism `sidonRankOneParams.equiv` on
`(PhaseSpace, phaseVol)`: for all finite-measure measurable sets `A, B`,
`phaseVol (T^[n] '' A ∩ B) → 0` as `n → ∞`. -/
theorem sidonRankOne_mixing :
    ∀ A B : Set PhaseSpace, MeasurableSet A → phaseVol A < ⊤ →
      MeasurableSet B → phaseVol B < ⊤ →
      Tendsto (fun n : ℕ ↦
        phaseVol (((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) '' A ∩ B))
        atTop (𝓝 0) := by
  let p := sidonRankOneParams
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let stageIdx : ℕ → ℕ :=
    fun n ↦ if hn1 : 1 ≤ n then (sidonRankOne_stage_for_shift hn1).choose else 0
  have hweak_floor : ∀ (j₀ i₁ i₂ : ℕ), i₁ < p.height j₀ → i₂ < p.height j₀ →
      Tendsto (fun n : ℕ ↦
        ⟪(U ^ n) (indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₁)
            (p.volume_floorSetIoi_ne_top j₀ i₁) (1 : ℂ)),
          indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ i₂)
            (p.volume_floorSetIoi_ne_top j₀ i₂) (1 : ℂ)⟫_ℂ) atTop (𝓝 0) := by
    intro j₀ i₁ i₂ hi₁ hi₂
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
      have hstage_eq : stageIdx n = (sidonRankOne_stage_for_shift hn1).choose := dite_eq_left hn1
      rw [hstage_eq]
      let j := (sidonRankOne_stage_for_shift hn1).choose
      have hj_lo : p.height j ≤ n :=
        (sidonRankOne_stage_for_shift hn1).choose_spec.1
      have hj_hi : n < p.height (j + 1) :=
        (sidonRankOne_stage_for_shift hn1).choose_spec.2
      have hj₀_le : j₀ ≤ j := by
        by_contra hlt
        have hle : p.height (j + 1) ≤ p.height j₀ :=
          sidonRankOneParams_height_strictMono.monotone (Nat.succ_le_of_lt (Nat.not_le.mp hlt))
        omega
      obtain ⟨S₁, hS₁, hE₁⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀_le hi₁
      obtain ⟨S₂, hS₂, hE₂⟩ := p.floorSetIoi_sub_floorSetIoi j₀ hj₀_le hi₂
      have hcard₁ : (S₁.card : ℝ) * p.floorLen j = p.floorLen j₀ := by
        have hvol := congrArg phaseVol hE₁
        rw [p.volume_floorSetIoi, measure_biUnion_finset
          (fun a ha b hb hne ↦ p.pairwiseDisjoint_floorSetIoi j
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₁ a ha)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₁ b hb))) hne)
          (fun a _ ↦ p.measurableSet_floorSetIoi j a)] at hvol
        simp only [p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul] at hvol
        have hcast := congrArg ENNReal.toReal hvol
        rw [ENNReal.toReal_ofReal (p.floorLen_pos j₀).le, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_ofReal (p.floorLen_pos j).le] at hcast
        exact hcast.symm
      have hcard₂ : (S₂.card : ℝ) * p.floorLen j = p.floorLen j₀ := by
        have hvol := congrArg phaseVol hE₂
        rw [p.volume_floorSetIoi, measure_biUnion_finset
          (fun a ha b hb hne ↦ p.pairwiseDisjoint_floorSetIoi j
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₂ a ha)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS₂ b hb))) hne)
          (fun a _ ↦ p.measurableSet_floorSetIoi j a)] at hvol
        simp only [p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul] at hvol
        have hcast := congrArg ENNReal.toReal hvol
        rw [ENNReal.toReal_ofReal (p.floorLen_pos j₀).le, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_ofReal (p.floorLen_pos j).le] at hcast
        exact hcast.symm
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
        exact (sidonRankOne_floor_overlap_le j a b n (hS₁ a ha) (hS₂ b hb) hj_lo hj_hi).1
      have hfin_rhs : ∑ a ∈ S₁, ∑ b ∈ S₂, ENNReal.ofReal (p.floorLen (j + 1)) ≠ ⊤ := by
        simp only [Finset.sum_const, nsmul_eq_mul, ne_eq, ENNReal.mul_eq_top,
          ENNReal.natCast_ne_top, false_and, ENNReal.ofReal_ne_top, and_false, or_self,
          not_false_eq_true]
      have hreal_le : (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) ⁻¹'
          p.floorSetIoi j₀ i₁ ∩ p.floorSetIoi j₀ i₂)).toReal ≤
          (S₁.card : ℝ) * ((S₂.card : ℝ) * p.floorLen (j + 1)) := by
        have htr := ENNReal.toReal_mono hfin_rhs hmeas_le
        simpa [ENNReal.toReal_sum, ENNReal.toReal_ofReal (p.floorLen_pos (j + 1)).le,
          Finset.sum_const, nsmul_eq_mul] using htr
      have hr_pos : (0 : ℝ) < p.r j := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
      have hprod_eq : (S₁.card : ℝ) * ((S₂.card : ℝ) * p.floorLen (j + 1)) =
          p.floorLen j₀ * (p.floorLen j₀ / ((p.r j : ℝ) * p.floorLen j)) := by
        rw [p.floorLen_succ j]
        have hS₁_eq : (S₁.card : ℝ) = p.floorLen j₀ / p.floorLen j :=
          eq_div_of_mul_eq (p.floorLen_pos j).ne' hcard₁
        have hS₂_eq : (S₂.card : ℝ) = p.floorLen j₀ / p.floorLen j :=
          eq_div_of_mul_eq (p.floorLen_pos j).ne' hcard₂
        rw [hS₁_eq, hS₂_eq]
        field_simp
      have hS₂_le_h : (S₂.card : ℝ) ≤ (p.height j : ℝ) := by
        have hsub : S₂ ⊆ Finset.range (p.height j) := fun b hb ↦ Finset.mem_range.mpr (hS₂ b hb)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        exact_mod_cast hle
      have hr_eq : (p.r j : ℝ) = (8 : ℝ) * (2 : ℝ) ^ j * (p.height j : ℝ) := by
        have hr_nat : p.r j = 8 * 2 ^ j * p.height j := sidonRankOneParams_r_eq j
        exact_mod_cast hr_nat
      have hdiv_le : p.floorLen j₀ * (p.floorLen j₀ / ((p.r j : ℝ) * p.floorLen j)) ≤
          p.floorLen j₀ * (1 / 2 : ℝ) ^ j := by
        rw [← hcard₂, mul_div_mul_right _ _ (p.floorLen_pos j).ne', div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos j).le)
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
      have hj_hi : n < p.height ((sidonRankOne_stage_for_shift hn1).choose + 1) :=
        (sidonRankOne_stage_for_shift hn1).choose_spec.2
      by_contra hlt
      have hle : p.height ((sidonRankOne_stage_for_shift hn1).choose + 1) ≤ p.height J :=
        sidonRankOneParams_height_strictMono.monotone (Nat.succ_le_of_lt (Nat.not_le.mp hlt))
      have hJ_le : p.height J ≤ p.height (J + 1) :=
        sidonRankOneParams_height_strictMono.monotone (Nat.le_succ J)
      omega
    have hrhs_tend : Tendsto (fun n : ℕ ↦ p.floorLen j₀ * (1 / 2 : ℝ) ^ (stageIdx n))
        atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).comp hstage_tend
      simpa [Function.comp_def] using tendsto_const_nhds.mul hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (p.height j₀)).mono hbound)
  have hweak_all : ∀ f g : Lp ℂ 2 phaseVol, Tendsto (fun n : ℕ ↦ ⟪(U ^ n) f, g⟫_ℂ) atTop (𝓝 0) := by
    intro f g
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
      | mem u hu =>
        rcases hu with ⟨j₁, i₁, hi₁, rfl⟩
        induction hy using Submodule.span_induction with
        | mem v hv =>
          rcases hv with ⟨j₂, i₂, hi₂, rfl⟩
          simp only [zero_apply, inner_zero_left]
          let j₀ := max j₁ j₂
          obtain ⟨S₁, hS₁, hE₁⟩ := p.floorSetIoi_sub_floorSetIoi j₁ (le_max_left j₁ j₂) hi₁
          obtain ⟨S₂, hS₂, hE₂⟩ := p.floorSetIoi_sub_floorSetIoi j₂ (le_max_right j₁ j₂) hi₂
          have hbi_eq : ∀ {j_sub i_sub : ℕ} (hi_sub : i_sub < p.height j_sub) (S_sub : Finset ℕ)
              (hS_sub : ∀ a ∈ S_sub, a < p.height j₀)
              (hE_sub : p.floorSetIoi j_sub i_sub = ⋃ a ∈ S_sub, p.floorSetIoi j₀ a),
              indicatorConstLp 2 (p.measurableSet_floorSetIoi j_sub i_sub)
                (p.volume_floorSetIoi_ne_top j_sub i_sub) (1 : ℂ) =
                ∑ a ∈ S_sub, indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ a)
                  (p.volume_floorSetIoi_ne_top j₀ a) (1 : ℂ) := by
            intro j_sub i_sub _ S_sub hS_sub hE_sub
            have hsum_eq : ∀ T : Finset ℕ, (∀ a ∈ T, a < p.height j₀) →
                ∀ (hTm : MeasurableSet (⋃ a ∈ T, p.floorSetIoi j₀ a))
                  (hTfin : phaseVol (⋃ a ∈ T, p.floorSetIoi j₀ a) ≠ ⊤),
                indicatorConstLp 2 hTm hTfin (1 : ℂ) =
                  ∑ a ∈ T, indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ a)
                    (p.volume_floorSetIoi_ne_top j₀ a) (1 : ℂ) := by
              intro T
              induction T using Finset.induction_on with
              | empty =>
                intro _ hTm hTfin
                simp only [Finset.sum_empty]
                apply Lp.ext
                filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2)
                  (hs := hTm) (hμs := hTfin) (c := (1 : ℂ)), Lp.coeFn_zero ℂ 2 phaseVol]
                  with z hz1 hz2
                rw [hz1, hz2]
                simp
              | @insert a T ha ih =>
                intro hT_lt hTm hTfin
                rw [Finset.sum_insert ha]
                have hTm' : MeasurableSet (⋃ b ∈ T, p.floorSetIoi j₀ b) :=
                  Finset.measurableSet_biUnion T fun b _ ↦ p.measurableSet_floorSetIoi j₀ b
                have hTfin' : phaseVol (⋃ b ∈ T, p.floorSetIoi j₀ b) ≠ ⊤ :=
                  ne_top_of_le_ne_top
                    (ENNReal.sum_lt_top.mpr fun b _ ↦
                      lt_top_iff_ne_top.mpr (p.volume_floorSetIoi_ne_top j₀ b)).ne
                    (measure_biUnion_finset_le T _)
                rw [← ih (fun b hb ↦ hT_lt b (Finset.mem_insert_of_mem hb)) hTm' hTfin']
                apply Lp.ext
                filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2)
                    (hs := hTm) (hμs := hTfin) (c := (1 : ℂ)),
                  Lp.coeFn_add (indicatorConstLp 2 (p.measurableSet_floorSetIoi j₀ a)
                      (p.volume_floorSetIoi_ne_top j₀ a) (1 : ℂ))
                    (indicatorConstLp 2 hTm' hTfin' (1 : ℂ)),
                  indicatorConstLp_coeFn (E := ℂ) (p := 2)
                    (hs := p.measurableSet_floorSetIoi j₀ a)
                    (hμs := p.volume_floorSetIoi_ne_top j₀ a) (c := (1 : ℂ)),
                  indicatorConstLp_coeFn (E := ℂ) (p := 2)
                    (hs := hTm') (hμs := hTfin') (c := (1 : ℂ))] with z hz1 hz2 hz3 hz4
                rw [hz1, hz2, Pi.add_apply, hz3, hz4]
                by_cases hza : z ∈ p.floorSetIoi j₀ a
                · have hz_not : z ∉ ⋃ b ∈ T, p.floorSetIoi j₀ b := by
                    rw [Set.mem_iUnion₂]
                    rintro ⟨b, hbT, hzb⟩
                    have hne : a ≠ b := fun h ↦ ha (h ▸ hbT)
                    exact Set.disjoint_left.mp
                      (p.pairwiseDisjoint_floorSetIoi j₀
                        (Finset.mem_coe.mpr (Finset.mem_range.mpr
                          (hT_lt a (Finset.mem_insert_self a T))))
                        (Finset.mem_coe.mpr (Finset.mem_range.mpr
                          (hT_lt b (Finset.mem_insert_of_mem hbT)))) hne) hza hzb
                  simp [hza, hz_not]
                · by_cases hzT : z ∈ ⋃ b ∈ T, p.floorSetIoi j₀ b
                  · simp [hza, hzT]
                  · simp [hza, hzT]
            have hbi := hsum_eq S_sub hS_sub
              (Finset.measurableSet_biUnion S_sub fun a _ ↦ p.measurableSet_floorSetIoi j₀ a)
              (by rw [← hE_sub]; exact p.volume_floorSetIoi_ne_top j_sub i_sub)
            rw [← hbi]
            apply Lp.ext
            filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2)
                (hs := p.measurableSet_floorSetIoi j_sub i_sub)
                (hμs := p.volume_floorSetIoi_ne_top j_sub i_sub) (c := (1 : ℂ)),
              indicatorConstLp_coeFn (E := ℂ) (p := 2)
                (hs := Finset.measurableSet_biUnion S_sub
                  fun a _ ↦ p.measurableSet_floorSetIoi j₀ a)
                (hμs := by rw [← hE_sub]; exact p.volume_floorSetIoi_ne_top j_sub i_sub)
                (c := (1 : ℂ))] with z hz1 hz2
            rw [hz1, hz2, hE_sub]
          have hind₁ := hbi_eq hi₁ S₁ hS₁ hE₁
          have hind₂ := hbi_eq hi₂ S₂ hS₂ hE₂
          rw [hind₁, hind₂]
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
            hweak_floor j₀ a b (hS₁ a ha) (hS₂ b hb)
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
  intro A B hAm hAfin hBm hBfin
  let fA := indicatorConstLp 2 hAm hAfin.ne (1 : ℂ)
  let fB := indicatorConstLp 2 hBm hBfin.ne (1 : ℂ)
  have hconv := hweak_all fB fA
  have hreal : Tendsto (fun n : ℕ ↦
      (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' A ∩ B)).toReal) atTop (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp hconv
    refine hre.congr fun n ↦ ?_
    change (⟪(U ^ n) fB, fA⟫_ℂ).re = _
    rw [p.inner_koopman_pow_indicator n hBm hBfin.ne hAm hAfin.ne, Complex.ofReal_re]
    congr 1
    have himg_meas : MeasurableSet (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' A) := by
      rw [iterate_image_eq_preimage p.equiv.symm_apply_apply p.equiv.apply_symm_apply n A]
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

/-- Fourth-power correlation summability
$\sum_{n=0}^\infty \mathrm{phaseVol}(\mathbf{T}^n F \cap F)^4 < \infty$ for any finite union `F` of
stage-`j₀` floors of the Sidon rank-one transformation. -/
theorem sidonRankOne_summable_fourth (j₀ : ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < sidonRankOneParams.height j₀) :
    Summable (fun n : ℕ ↦
      (phaseVol (((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) ''
        (⋃ i ∈ S, sidonRankOneParams.floorSetIoi j₀ i) ∩
        (⋃ i ∈ S, sidonRankOneParams.floorSetIoi j₀ i))).toReal ^ 4) := by
  let p := sidonRankOneParams
  let F : Set PhaseSpace := ⋃ i ∈ S, p.floorSetIoi j₀ i
  have hFm : MeasurableSet F :=
    Finset.measurableSet_biUnion S fun i _ ↦ p.measurableSet_floorSetIoi j₀ i
  have hFfin : phaseVol F < ⊤ :=
    lt_of_le_of_lt (measure_biUnion_finset_le S _)
      (ENNReal.sum_lt_top.mpr fun i _ ↦ lt_top_iff_ne_top.mpr (p.volume_floorSetIoi_ne_top j₀ i))
  have hvolF : phaseVol F = ENNReal.ofReal ((S.card : ℝ) * p.floorLen j₀) := by
    have hdisj : (S : Set ℕ).PairwiseDisjoint (p.floorSetIoi j₀) := fun a ha b hb hne ↦
      p.pairwiseDisjoint_floorSetIoi j₀
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS a ha)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS b hb))) hne
    rw [measure_biUnion_finset hdisj fun i _ ↦ p.measurableSet_floorSetIoi j₀ i]
    simp only [p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hvolF_real : (phaseVol F).toReal = (S.card : ℝ) * p.floorLen j₀ := by
    rw [hvolF, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos j₀).le)]
  let C : ℝ := (phaseVol F).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hstage_sum : ∀ j ≥ j₀,
      (∑ n ∈ Finset.Ico (p.height j) (p.height (j + 1)),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) ≤
      C ^ 4 * (1 / 4 : ℝ) ^ j := by
    intro j hj
    obtain ⟨Sj, hSj, hFj⟩ := by
      have hbi : ∃ Sj : Finset ℕ, (∀ a ∈ Sj, a < p.height j) ∧
          F = ⋃ a ∈ Sj, p.floorSetIoi j a := by
        classical
        choose T hT_lt hT_eq using fun (i : ℕ) (hi : i ∈ S) ↦
          p.floorSetIoi_sub_floorSetIoi j₀ hj (hS i hi)
        refine ⟨S.attach.biUnion fun i ↦ T i.1 i.2, fun a ha ↦ ?_, ?_⟩
        · rw [Finset.mem_biUnion] at ha
          obtain ⟨i, _, hai⟩ := ha
          exact hT_lt i.1 i.2 a hai
        · ext x
          simp only [F, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists, exists_prop]
          constructor
          · rintro ⟨i, hi, hxi⟩
            rw [hT_eq i hi, Set.mem_iUnion₂] at hxi
            obtain ⟨a, hai, hxa⟩ := hxi
            exact ⟨a, ⟨i, hi, hai⟩, hxa⟩
          · rintro ⟨a, ⟨i, hi, hai⟩, hxa⟩
            exact ⟨i, hi, (hT_eq i hi) ▸ Set.mem_iUnion₂.mpr ⟨a, hai, hxa⟩⟩
      exact hbi
    have hcardSj : (Sj.card : ℝ) * p.floorLen j = C := by
      have hdisj : (Sj : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) := fun a ha b hb hne ↦
        p.pairwiseDisjoint_floorSetIoi j
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSj a ha)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (hSj b hb))) hne
      have hv := congrArg phaseVol hFj
      rw [measure_biUnion_finset hdisj fun a _ ↦ p.measurableSet_floorSetIoi j a] at hv
      simp only [p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul] at hv
      have htr := congrArg ENNReal.toReal hv
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (p.floorLen_pos j).le] at htr
      exact htr.symm
    let active : Finset ℕ := (Finset.range (p.r j) ×ˢ Finset.range (p.r j)).biUnion
      fun q ↦ Finset.Icc (p.colStart j q.2 - p.colStart j q.1 - p.height j)
        (p.colStart j q.2 - p.colStart j q.1 + p.height j)
    have hactive_card : active.card ≤ p.r j ^ 2 * (2 * p.height j + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ q ∈ Finset.range (p.r j) ×ˢ Finset.range (p.r j),
          (Finset.Icc (p.colStart j q.2 - p.colStart j q.1 - p.height j)
            (p.colStart j q.2 - p.colStart j q.1 + p.height j)).card ≤ 2 * p.height j + 1 := by
        intro q _
        rw [Nat.card_Icc]
        omega
      refine (Finset.sum_le_sum hterm).trans ?_
      simp only [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      ring_nf
      exact le_rfl
    have hterm_zero : ∀ n ∈ Finset.Ico (p.height j) (p.height (j + 1)),
        n ∉ active →
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4 = 0 := by
      intro n hn hn_not
      rw [Finset.mem_Ico] at hn
      have hemp : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x ⟨⟨y, hyF, hyx⟩, hxF⟩
        rw [hFj, Set.mem_iUnion₂] at hyF hxF
        obtain ⟨a, ha, hya⟩ := hyF
        obtain ⟨b, hb, hxb⟩ := hxF
        rw [← hyx] at hxb
        obtain ⟨c₁, c₂, hc12, hc₂, hlo, hhi⟩ :=
          (sidonRankOne_floor_overlap_le j b a n (hSj b hb) (hSj a ha) hn.1 hn.2).2
            ⟨y, hxb, hya⟩
        change sidonRankOneParams.colStart j c₂ - sidonRankOneParams.colStart j c₁ ≤
          n + sidonRankOneParams.height j at hlo
        change n ≤ sidonRankOneParams.colStart j c₂ - sidonRankOneParams.colStart j c₁ +
          sidonRankOneParams.height j at hhi
        apply hn_not
        rw [Finset.mem_biUnion]
        refine ⟨(c₁, c₂), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_trans hc12 hc₂),
          Finset.mem_range.mpr hc₂⟩, ?_⟩
        rw [Finset.mem_Icc]
        dsimp only [p]
        omega
      rw [hemp, measure_empty, ENNReal.toReal_zero]
      norm_num
    have hterm_le : ∀ n ∈ Finset.Ico (p.height j) (p.height (j + 1)),
        (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ≤
          C / (p.r j : ℝ) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hr_pos : (0 : ℝ) < p.r j := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)
      by_cases hemp : (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F).Nonempty
      · obtain ⟨x₀, ⟨y₀, hy₀F, hy₀x₀⟩, hx₀F⟩ := hemp
        rw [hFj, Set.mem_iUnion₂] at hy₀F hx₀F
        obtain ⟨a₀, ha₀, hy₀a₀⟩ := hy₀F
        obtain ⟨b₀, hb₀, hx₀b₀⟩ := hx₀F
        obtain ⟨c₁₀, hc₁₀, hy₀a₀'⟩ := by
          rw [p.floorSetIoi_eq_biUnion_cols j (hSj a₀ ha₀), Set.mem_iUnion₂] at hy₀a₀
          exact hy₀a₀
        obtain ⟨c₂₀, hc₂₀, hx₀b₀'⟩ := by
          rw [p.floorSetIoi_eq_biUnion_cols j (hSj b₀ hb₀), Set.mem_iUnion₂] at hx₀b₀
          exact hx₀b₀
        rw [Finset.mem_range] at hc₁₀ hc₂₀
        have hn_lo : sidonRankOneParams.height j ≤ n := hn.1
        have hn_hi : n < sidonRankOneParams.height (j + 1) := hn.2
        have hlt1_bound : ∀ {c₄' idx : ℕ}, c₄' < sidonRankOneParams.r (j + 1) →
            idx < sidonRankOneParams.height (j + 1) →
            sidonRankOneParams.colStart (j + 1) c₄' + idx + n <
              sidonRankOneParams.height (j + 2) := by
          intro c₄' idx hc₄' hidx
          have hs_ge := sidonRankOne_spacer_ge j c₄' hc₄'
          have hstep_c : sidonRankOneParams.colStart (j + 1) (c₄' + 1) =
              sidonRankOneParams.colStart (j + 1) c₄' + sidonRankOneParams.height (j + 1) +
                sidonRankOneParams.s (j + 1) ⟨c₄', hc₄'⟩ := by
            rw [sidonRankOneParams.colStart_succ (j + 1) c₄', dite_eq_left hc₄']
          have hmono : sidonRankOneParams.colStart (j + 1) (c₄' + 1) ≤
              sidonRankOneParams.colStart (j + 1) (sidonRankOneParams.r (j + 1)) :=
            (colStartNat_mono_of_pos (sidonRankOneParams.height_pos (j + 1))
              (sidonRankOneParams.r (j + 1)) (sidonRankOneParams.s (j + 1))).monotone
              (Nat.succ_le_of_lt hc₄')
          have htop : sidonRankOneParams.colStart (j + 1) (sidonRankOneParams.r (j + 1)) =
              sidonRankOneParams.height (j + 2) := sidonRankOneParams.colStart_top (j + 1)
          omega
        have hstep_idx : ∀ {a' b' c₁' c₂' : ℕ} {y' : PhaseSpace},
            a' ∈ Sj → b' ∈ Sj → c₁' < sidonRankOneParams.r j → c₂' < sidonRankOneParams.r j →
            y' ∈ sidonRankOneParams.floorSetIoi (j + 1) (sidonRankOneParams.colStart j c₁' + a') →
            ((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) y' ∈
              sidonRankOneParams.floorSetIoi (j + 1) (sidonRankOneParams.colStart j c₂' + b') →
            c₁' < c₂' ∧
              sidonRankOneParams.colStart j c₁' + a' + n =
                sidonRankOneParams.colStart j c₂' + b' := by
          intro a' b' c₁' c₂' y' ha' hb' hc₁' hc₂' hy' hxy'
          have h1 : sidonRankOneParams.colStart j c₁' + a' < sidonRankOneParams.height (j + 1) :=
            Nat.lt_of_succ_lt (sidonRankOneParams.colStart_add_lt_top j ⟨c₁', hc₁'⟩ (hSj a' ha'))
          have hcol1_y := sidonRankOneParams.floorSetIoi_eq_biUnion_cols (j + 1) h1
          rw [hcol1_y, Set.mem_iUnion₂] at hy'
          obtain ⟨c₄', hc₄', hy''⟩ := hy'
          rw [Finset.mem_range] at hc₄'
          have hlt1 : sidonRankOneParams.colStart (j + 1) c₄' +
              (sidonRankOneParams.colStart j c₁' + a') + n < sidonRankOneParams.height (j + 2) :=
            hlt1_bound hc₄' h1
          have himg_y' : ((sidonRankOneParams.equiv : PhaseSpace → PhaseSpace)^[n]) y' ∈
              sidonRankOneParams.floorSetIoi (j + 2)
                (sidonRankOneParams.colStart (j + 1) c₄' +
                  (sidonRankOneParams.colStart j c₁' + a') + n) :=
            (sidonRankOneParams.image_iterate_floorSetIoi (j + 2)
              (i := sidonRankOneParams.colStart (j + 1) c₄' +
                (sidonRankOneParams.colStart j c₁' + a')) (k := n) hlt1) ▸
              ⟨y', hy'', rfl⟩
          have hlt2 : sidonRankOneParams.colStart j c₂' + b' < sidonRankOneParams.height (j + 1) :=
            Nat.lt_of_succ_lt (sidonRankOneParams.colStart_add_lt_top j ⟨c₂', hc₂'⟩ (hSj b' hb'))
          have hcol2 := sidonRankOneParams.floorSetIoi_eq_biUnion_cols (j + 1) hlt2
          rw [hcol2, Set.mem_iUnion₂] at hxy'
          obtain ⟨c₃', hc₃', hxy''⟩ := hxy'
          rw [Finset.mem_range] at hc₃'
          have hlt2' : sidonRankOneParams.colStart (j + 1) c₃' +
              (sidonRankOneParams.colStart j c₂' + b') < sidonRankOneParams.height (j + 2) :=
            Nat.lt_of_succ_lt (sidonRankOneParams.colStart_add_lt_top (j + 1) ⟨c₃', hc₃'⟩ hlt2)
          have hidx_eq : sidonRankOneParams.colStart (j + 1) c₄' +
              (sidonRankOneParams.colStart j c₁' + a') + n =
              sidonRankOneParams.colStart (j + 1) c₃' +
                (sidonRankOneParams.colStart j c₂' + b') := by
            by_contra hne
            exact Set.disjoint_left.mp
              (sidonRankOneParams.pairwiseDisjoint_floorSetIoi (j + 2)
                (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt1))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2')) hne) himg_y' hxy''
          have hc43 : c₄' = c₃' := by
            by_contra hne_c
            have hh_pos := sidonRankOneParams.height_pos j
            have hmono := colStartNat_mono_of_pos (sidonRankOneParams.height_pos (j + 1))
              (sidonRankOneParams.r (j + 1)) (sidonRankOneParams.s (j + 1))
            rcases lt_or_gt_of_ne hne_c with hlt_c | hgt_c
            · have hs_ge := sidonRankOne_spacer_ge j c₄' hc₄'
              have hstep_c : sidonRankOneParams.colStart (j + 1) (c₄' + 1) ≤
                  sidonRankOneParams.colStart (j + 1) c₃' :=
                hmono.monotone (Nat.succ_le_of_lt hlt_c)
              rw [sidonRankOneParams.colStart_succ (j + 1) c₄', dite_eq_left hc₄'] at hstep_c
              change sidonRankOneParams.colStart (j + 1) c₄' + sidonRankOneParams.height (j + 1) +
                sidonRankOneParams.s (j + 1) ⟨c₄', hc₄'⟩ ≤
                sidonRankOneParams.colStart (j + 1) c₃' at hstep_c
              omega
            · have hs_ge := sidonRankOne_spacer_ge j c₃' hc₃'
              have hstep_c : sidonRankOneParams.colStart (j + 1) (c₃' + 1) ≤
                  sidonRankOneParams.colStart (j + 1) c₄' :=
                hmono.monotone (Nat.succ_le_of_lt hgt_c)
              rw [sidonRankOneParams.colStart_succ (j + 1) c₃', dite_eq_left hc₃'] at hstep_c
              change sidonRankOneParams.colStart (j + 1) c₃' + sidonRankOneParams.height (j + 1) +
                sidonRankOneParams.s (j + 1) ⟨c₃', hc₃'⟩ ≤
                sidonRankOneParams.colStart (j + 1) c₄' at hstep_c
              omega
          subst hc43
          have heq_inner : sidonRankOneParams.colStart j c₁' + a' + n =
              sidonRankOneParams.colStart j c₂' + b' := by omega
          have hc12 : c₁' < c₂' := by
            by_contra hle
            have ha'_lt : a' < sidonRankOneParams.height j := hSj a' ha'
            have hb'_lt : b' < sidonRankOneParams.height j := hSj b' hb'
            have hcs : sidonRankOneParams.colStart j c₂' ≤ sidonRankOneParams.colStart j c₁' :=
              (colStartNat_mono_of_pos (sidonRankOneParams.height_pos j)
                (sidonRankOneParams.r j) (sidonRankOneParams.s j)).monotone (Nat.not_lt.mp hle)
            change sidonRankOneParams.colStart j c₂' ≤ sidonRankOneParams.colStart j c₁' at hcs
            omega
          exact ⟨hc12, heq_inner⟩
        obtain ⟨hc12₀, heq₀⟩ := hstep_idx ha₀ hb₀ hc₁₀ hc₂₀ hy₀a₀' (hy₀x₀.symm ▸ hx₀b₀')
        have hsub_col : ((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F ⊆
            ⋃ a' ∈ Sj, ⋃ c₄' ∈ Finset.range (p.r (j + 1)),
              p.floorSetIoi (j + 2) (p.colStart (j + 1) c₄' + (p.colStart j c₁₀ + a' + n)) := by
          intro x ⟨⟨y, hyF, hyx⟩, hxF⟩
          rw [hFj, Set.mem_iUnion₂] at hyF hxF
          obtain ⟨a', ha', hya'⟩ := hyF
          obtain ⟨b', hb', hxb'⟩ := hxF
          obtain ⟨c₁', hc₁', hya''⟩ := by
            rw [p.floorSetIoi_eq_biUnion_cols j (hSj a' ha'), Set.mem_iUnion₂] at hya'
            exact hya'
          obtain ⟨c₂', hc₂', hxb''⟩ := by
            rw [p.floorSetIoi_eq_biUnion_cols j (hSj b' hb'), Set.mem_iUnion₂] at hxb'
            exact hxb'
          rw [Finset.mem_range] at hc₁' hc₂'
          obtain ⟨hc12', heq'⟩ := hstep_idx ha' hb' hc₁' hc₂' hya'' (hyx.symm ▸ hxb'')
          have hc_eq : c₁' = c₁₀ ∧ c₂' = c₂₀ := by
            by_contra hpair
            have hr_def : p.r j = sidonCutCount j (p.height j) := sidonRankOneParams_r_eq j
            have hcs_z : ∀ c ≤ p.r j, (p.colStart j c : ℤ) =
                (sidonBasePos j (sidonCutCount j (p.height j)) c : ℤ) * (p.height j : ℤ) +
                  (c : ℤ) := by
              intro c hc
              have h := sidonRankOneParams_colStart_eq j hc
              rw [hr_def] at h
              exact_mod_cast h
            have hc₂₀' : c₂₀ < sidonCutCount j (p.height j) := hr_def ▸ hc₂₀
            have hc₂'' : c₂' < sidonCutCount j (p.height j) := hr_def ▸ hc₂'
            have hsep := sidon_colDiff_sep (j := j) (h := p.height j) (p.height_pos j)
              hc12' hc₂'' hc12₀ hc₂₀' (fun hp ↦ hpair ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
            rw [← hcs_z c₁₀ hc₁₀.le, ← hcs_z c₂₀ hc₂₀.le,
              ← hcs_z c₁' hc₁'.le, ← hcs_z c₂' hc₂'.le] at hsep
            have hsmall : |((p.colStart j c₂' : ℤ) - (p.colStart j c₁' : ℤ)) -
                ((p.colStart j c₂₀ : ℤ) - (p.colStart j c₁₀ : ℤ))| < 2 * (p.height j : ℤ) := by
              rw [abs_lt]
              have := hSj a₀ ha₀
              have := hSj b₀ hb₀
              have := hSj a' ha'
              have := hSj b' hb'
              dsimp only [p] at *
              constructor <;> omega
            rw [← not_lt] at hsep
            exact hsep hsmall
          rcases hc_eq with ⟨rfl, rfl⟩
          have h1 : p.colStart j c₁' + a' < p.height (j + 1) :=
            Nat.lt_of_succ_lt (p.colStart_add_lt_top j ⟨c₁', hc₁'⟩ (hSj a' ha'))
          rw [p.floorSetIoi_eq_biUnion_cols (j + 1) h1, Set.mem_iUnion₂] at hya''
          obtain ⟨c₄', hc₄', hya'''⟩ := hya''
          rw [Finset.mem_range] at hc₄'
          have hlt1 : p.colStart (j + 1) c₄' + (p.colStart j c₁' + a') + n < p.height (j + 2) :=
            hlt1_bound hc₄' h1
          rw [Set.mem_iUnion₂]
          refine ⟨a', ha', Set.mem_iUnion₂.mpr ⟨c₄', Finset.mem_range.mpr hc₄', ?_⟩⟩
          rw [← hyx, ← add_assoc]
          exact (p.image_iterate_floorSetIoi (j + 2)
            (i := p.colStart (j + 1) c₄' + (p.colStart j c₁' + a')) (k := n) hlt1) ▸
            ⟨y, hya''', rfl⟩
        have hmeas_le : phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F) ≤
            ∑ a' ∈ Sj, ∑ _c₄' ∈ Finset.range (p.r (j + 1)), ENNReal.ofReal (p.floorLen (j + 2)) :=
          (measure_mono hsub_col).trans ((measure_biUnion_finset_le Sj _).trans
            (Finset.sum_le_sum fun a' _ ↦ (measure_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ le_of_eq (p.volume_floorSetIoi (j + 2) _))))
        have hfin_rhs :
            ∑ a' ∈ Sj, ∑ _c₄' ∈ Finset.range (p.r (j + 1)), ENNReal.ofReal (p.floorLen (j + 2)) ≠
              ⊤ := by
          simp [ENNReal.mul_eq_top]
        have htr := ENNReal.toReal_mono hfin_rhs hmeas_le
        have hrhs_eq :
            (∑ a' ∈ Sj, ∑ _c₄' ∈ Finset.range (p.r (j + 1)),
              ENNReal.ofReal (p.floorLen (j + 2))).toReal = C / (p.r j : ℝ) := by
          have hr1_ne : (p.r (j + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_two (p.hr (j + 1))).ne'
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul,
            ENNReal.toReal_natCast]
          rw [ENNReal.toReal_ofReal (p.floorLen_pos (j + 2)).le,
            p.floorLen_succ (j + 1), p.floorLen_succ j, mul_div_cancel₀ _ hr1_ne, ← hcardSj]
          ring
        rwa [hrhs_eq] at htr
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, measure_empty, ENNReal.toReal_zero]
        exact div_nonneg hC_nonneg hr_pos.le
    let block := Finset.Ico (p.height j) (p.height (j + 1))
    have hsplit_sum :
        (∑ n ∈ block, (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) =
        (∑ n ∈ block.filter (· ∈ active),
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) +
        (∑ n ∈ block.filter (· ∉ active),
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) :=
      (Finset.sum_filter_add_sum_filter_not block (· ∈ active) _).symm
    have hzero_part :
        (∑ n ∈ block.filter (· ∉ active),
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_filter] at hn
      exact hterm_zero n hn.1 hn.2
    have hcard_filt : (block.filter (· ∈ active)).card ≤ p.r j ^ 2 * (2 * p.height j + 1) := by
      have hsub : block.filter (· ∈ active) ⊆ active := fun n hn ↦ (Finset.mem_filter.mp hn).2
      exact (Finset.card_le_card hsub).trans hactive_card
    have hact_part :
        (∑ n ∈ block.filter (· ∈ active),
          (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4) ≤
        ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 := by
      calc
        (∑ n ∈ block.filter (· ∈ active),
            (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4)
            ≤ ∑ _n ∈ block.filter (· ∈ active), (C / (p.r j : ℝ)) ^ 4 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_filter] at hn
          exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hterm_le n hn.1) 4
        _ = ((block.filter (· ∈ active)).card : ℝ) * (C / (p.r j : ℝ)) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_
            (pow_nonneg (div_nonneg hC_nonneg (Nat.cast_nonneg _)) 4)
          exact_mod_cast hcard_filt
    have hgeom_bound :
        ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 ≤
          C ^ 4 * (1 / 4 : ℝ) ^ j := by
      have hr_eq : (p.r j : ℝ) = (8 : ℝ) * (2 : ℝ) ^ j * (p.height j : ℝ) := by
        have hr_nat : p.r j = 8 * 2 ^ j * p.height j := sidonRankOneParams_r_eq j
        exact_mod_cast hr_nat
      have hr_ne : (p.r j : ℝ) ≠ 0 := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two (p.hr j)).ne'
      have hh_pos : (1 : ℝ) ≤ (p.height j : ℝ) := by exact_mod_cast p.height_pos j
      have hp_pos : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hsimp : ((p.r j ^ 2 * (2 * p.height j + 1) : ℕ) : ℝ) * (C / (p.r j : ℝ)) ^ 4 =
          C ^ 4 * ((2 * (p.height j : ℝ) + 1) / (p.r j : ℝ) ^ 2) := by
        push_cast
        field_simp [hr_ne]
      rw [hsimp]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC_nonneg 4)
      have hnum : (2 * (p.height j : ℝ) + 1) * (4 : ℝ) ^ j ≤ (3 * (p.height j : ℝ)) * (4 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) j)
      have hden : (4 : ℝ) ^ j * (3 * (p.height j : ℝ)) ≤ (p.r j : ℝ) ^ 2 := by
        rw [hr_eq]
        have h4j : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
          rw [← pow_mul, mul_comm j 2, pow_mul]
          norm_num
        rw [h4j]
        nlinarith
      rw [div_le_iff₀ (pow_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (p.hr j)) 2)]
      have h14 : ((1 / 4 : ℝ) ^ j) * (p.r j : ℝ) ^ 2 = (p.r j : ℝ) ^ 2 / (4 : ℝ) ^ j := by
        rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
      rw [h14, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4) j)]
      linarith
    rw [hsplit_sum, hzero_part, add_zero]
    exact hact_part.trans hgeom_bound
  let B₀ : ℝ := ∑ n ∈ Finset.range (p.height j₀),
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4
  have hB₀_nonneg : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg 4
  have hgeom_sum : Summable (fun j : ℕ ↦ C ^ 4 * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine summable_of_sum_range_le (fun _ ↦ pow_nonneg ENNReal.toReal_nonneg 4)
    (c := B₀ + ∑' j : ℕ, C ^ 4 * (1 / 4 : ℝ) ^ j) fun N ↦ ?_
  have hmono : StrictMono p.height := sidonRankOneParams_height_strictMono
  have hN_le : N ≤ p.height (j₀ + N) := by
    have h1 : N + j₀ ≤ p.height (j₀ + N) := by
      rw [Nat.add_comm N j₀]
      exact hmono.id_le (j₀ + N)
    omega
  have hrange_sub : Finset.range N ⊆
      Finset.range (p.height j₀) ∪
        (Finset.Ico j₀ (j₀ + N)).biUnion fun j ↦ Finset.Ico (p.height j) (p.height (j + 1)) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rcases lt_or_ge n (p.height j₀) with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      have hn1 : 1 ≤ n := le_trans (p.height_pos j₀) hge
      obtain ⟨j, hj_lo, hj_hi⟩ := sidonRankOne_stage_for_shift hn1
      change p.height j ≤ n at hj_lo
      change n < p.height (j + 1) at hj_hi
      have hj_ge : j₀ ≤ j := by
        by_contra hltj
        have hstep : j + 1 ≤ j₀ := Nat.succ_le_of_lt (Nat.not_le.mp hltj)
        have hle := hmono.monotone hstep
        omega
      have hj_lt : j < j₀ + N := by
        by_contra hgej
        have hle := hmono.monotone (Nat.not_lt.mp hgej)
        omega
      exact ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩, Finset.mem_Ico.mpr ⟨hj_lo, hj_hi⟩⟩
  have hdisj_blocks : (Finset.Ico j₀ (j₀ + N) : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.Ico (p.height j) (p.height (j + 1))) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Finset.Ico (p.height j₁) (p.height (j₁ + 1)))
      (Finset.Ico (p.height j₂) (p.height (j₂ + 1)))
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_Ico] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : p.height (j₁ + 1) ≤ p.height j₂ := hmono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have hle : p.height (j₂ + 1) ≤ p.height j₁ := hmono.monotone (Nat.succ_le_of_lt hgt)
      omega
  let f4 : ℕ → ℝ := fun n ↦
    (phaseVol (((p.equiv : PhaseSpace → PhaseSpace)^[n]) '' F ∩ F)).toReal ^ 4
  have hf4_nonneg : ∀ n, 0 ≤ f4 n := fun _ ↦ pow_nonneg ENNReal.toReal_nonneg 4
  let U_fin : Finset ℕ := Finset.range (p.height j₀) ∪
    (Finset.Ico j₀ (j₀ + N)).biUnion fun j ↦ Finset.Ico (p.height j) (p.height (j + 1))
  calc
    (∑ n ∈ Finset.range N, f4 n)
        ≤ ∑ n ∈ U_fin, f4 n :=
      Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun _ _ _ ↦ hf4_nonneg _
    _ ≤ (∑ n ∈ U_fin, f4 n) +
          ∑ n ∈ Finset.range (p.height j₀) ∩
            ((Finset.Ico j₀ (j₀ + N)).biUnion fun j ↦ Finset.Ico (p.height j) (p.height (j + 1))),
            f4 n :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hf4_nonneg _)
    _ = (∑ n ∈ Finset.range (p.height j₀), f4 n) +
          ∑ n ∈ (Finset.Ico j₀ (j₀ + N)).biUnion fun j ↦ Finset.Ico (p.height j) (p.height (j + 1)),
            f4 n :=
      Finset.sum_union_inter
    _ = B₀ + ∑ j ∈ Finset.Ico j₀ (j₀ + N),
          ∑ n ∈ Finset.Ico (p.height j) (p.height (j + 1)), f4 n := by
      rw [Finset.sum_biUnion hdisj_blocks]
    _ ≤ B₀ + ∑ j ∈ Finset.Ico j₀ (j₀ + N), C ^ 4 * (1 / 4 : ℝ) ^ j := by
      gcongr with j hj
      exact hstage_sum j (Finset.mem_Ico.mp hj).1
    _ ≤ B₀ + ∑' j : ℕ, C ^ 4 * (1 / 4 : ℝ) ^ j := by
      gcongr
      exact hgeom_sum.sum_le_tsum _ fun j _ ↦
        mul_nonneg (pow_nonneg hC_nonneg 4) (pow_nonneg (by norm_num) j)

end SidonCombinatorics

end Papers.arxiv_2410_11787
