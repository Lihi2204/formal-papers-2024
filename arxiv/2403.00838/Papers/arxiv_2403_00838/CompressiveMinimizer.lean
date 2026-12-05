module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Papers.arxiv_2403_00838.StoredEnergy
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Regularized Functionals and Compressive Global Minimizers (Section 2)

This module formalizes the regularized inverse-deformation functionals `E_ε[H]` (`\label{eq3}`)
and `U_ε[h]` (`\label{eq5}`) with boundary conditions `h(0) = 0, h(λ) = 1` (`\label{eq6}`),
the convex envelope `W*_c` of the inverse stored energy `W*` on `[0, ∞)`, and Proposition 1
(`\label{prop1}`): under compressive loading `0 < λ ≤ 1`, both `E_ε` and `U_ε` attain their
global minima at the homogeneous deformation `h(y) = y / λ` (inverse stretch `H(y) = 1 / λ`)
with minimum energy `λ W*(1 / λ) = W(λ)`.

## Main declarations

* `Papers.«arxiv-2403.00838».H1Interval`, `Papers.«arxiv-2403.00838».H2Interval`: canonical 1D
  Sobolev spaces `H¹(0, λ)` and `H²(0, λ)` built on `TauCeti.W1p` and `TauCeti.Wkp`.
* `Papers.«arxiv-2403.00838».IsAdmissibleFreeBar`, `Papers.«arxiv-2403.00838».freeBarEnergy`:
  admissibility (`H ≥ 0` a.e., `∫_0^λ H dy = 1`) and regularized functional `E_ε[H]`
  (`\label{eq3}`).
* `Papers.«arxiv-2403.00838».IsAdmissibleFoundation`,
  `Papers.«arxiv-2403.00838».foundationEnergy`: admissibility (`h' ≥ 0` a.e., `h(0) = 0`,
  `h(λ) = 1`) and regularized elastic-foundation functional `U_ε[h]` (`\label{eq5}`).
* `Papers.«arxiv-2403.00838».convexEnvelopeNonneg`,
  `Papers.«arxiv-2403.00838».convexOn_convexEnvelopeNonneg`,
  `Papers.«arxiv-2403.00838».convexEnvelopeNonneg_inverseStoredEnergy_eq_of_one_le`: convex
  envelope `W*_c` on `[0, ∞)` and agreement `W*_c(H) = W*(H)` for `H ≥ 1`.
* `Papers.«arxiv-2403.00838».homogeneousInverseStretch`,
  `Papers.«arxiv-2403.00838».homogeneousInverseDeformation`,
  `Papers.«arxiv-2403.00838».proposition_1_free_bar`,
  `Papers.«arxiv-2403.00838».proposition_1_foundation`: global minimality of the homogeneous
  state in compression `0 < λ ≤ 1` (`\label{prop1}`).

## Source correspondence

In `paper_jmps_5.tex`:
* Section 2, `\label{eq3}` and `\label{eq4}`: `IsAdmissibleFreeBar`, `freeBarEnergy`.
* Section 2, `\label{eq5}` and `\label{eq6}`: `IsAdmissibleFoundation`, `foundationEnergy`.
* Section 2, `\label{prop1}` (lines 350–378): `convexEnvelopeNonneg`,
  `convexEnvelopeNonneg_inverseStoredEnergy_eq_of_one_le`, `proposition_1_free_bar`,
  `proposition_1_foundation`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Sobolev Spaces on `(0, λ)` and Regularized Functionals -/

/-- The first-order Sobolev space `H¹(0, λ) = W^{1,2}(0, λ)` on `(0, λ)`. -/
abbrev H1Interval (lam : ℝ) : Type :=
  TauCeti.W1p volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2

/-- The second-order Sobolev space `H²(0, λ) = W^{2,2}(0, λ)` on `(0, λ)`. -/
abbrev H2Interval (lam : ℝ) : Type :=
  TauCeti.Wkp volume ⟨Ioo 0 lam, isOpen_Ioo⟩ 2 2

/-- Admissibility for the free-bar inverse-stretch problem (`\label{eq4}`): `H ≥ 0` a.e. on
`(0, λ)` and `∫_0^λ H(y) dy = 1`. -/
def IsAdmissibleFreeBar (lam : ℝ) (H : H1Interval lam) : Prop :=
  (∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 ≤ TauCeti.W1p.value H y) ∧
    (∫ y in (0 : ℝ)..lam, TauCeti.W1p.value H y) = 1

/-- Regularized free-bar energy functional `E_ε[H]` (`\label{eq3}`), extended by `+∞` outside
admissible inverse-stretch fields. -/
def freeBarEnergy (W : ℝ → ℝ) (eps lam : ℝ) (H : H1Interval lam) : EReal := by
  classical
  exact if IsAdmissibleFreeBar lam H then
    ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
      ((eps ^ 2 / 2) * (TauCeti.W1p.gradient H y) ^ 2 +
        inverseStoredEnergy W (TauCeti.W1p.value H y))) : EReal)
  else
    ⊤

/-- Admissibility for the foundation-coupled inverse-deformation problem
(`\label{eq5}`–`\label{eq6}`): `h' ≥ 0` a.e. on `(0, λ)` and continuous-representative
boundary conditions `h(0) = 0, h(λ) = 1`. -/
def IsAdmissibleFoundation (lam : ℝ) (hlam : 0 < lam) (h : H2Interval lam) : Prop :=
  (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      0 ≤ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 h) y) ∧
    TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.firstOrder 1 h)
      ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
    TauCeti.W1p.intervalRepresentativeL hlam (TauCeti.Wkp.firstOrder 1 h)
      ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1

/-- Regularized foundation-coupled energy functional `U_ε[h]` (`\label{eq5}`), extended by `+∞`
outside admissible inverse deformations. -/
def foundationEnergy (W : ℝ → ℝ) (eps k lam : ℝ) (hlam : 0 < lam)
    (h : H2Interval lam) : EReal := by
  classical
  exact if IsAdmissibleFoundation lam hlam h then
    ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
      ((eps ^ 2 / 2) * (TauCeti.Wkp.iteratedGradient 1 h y 1) ^ 2 +
        inverseStoredEnergy W (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 h) y) +
        (k * TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 h) y / 2) *
          (y - lam * TauCeti.Wkp.value 2 h y) ^ 2)) : EReal)
  else
    ⊤

/-! ### Convex Envelope `W*_c` on `[0, ∞)` -/

/-- Greatest affine minorant (convex envelope) of `g : ℝ → ℝ` on `[0, ∞)` (`W*_c`, line 362). -/
def convexEnvelopeNonneg (g : ℝ → ℝ) (H : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ a b : ℝ, (∀ x, 0 ≤ x → a * x + b ≤ g x) ∧ y = a * H + b }

/-- Unfolding identity for `convexEnvelopeNonneg`. -/
theorem convexEnvelopeNonneg_def (g : ℝ → ℝ) (H : ℝ) :
    convexEnvelopeNonneg g H =
      sSup { y : ℝ | ∃ a b : ℝ, (∀ x, 0 ≤ x → a * x + b ≤ g x) ∧ y = a * H + b } := rfl

private lemma affineMinorantSet_nonempty {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) (H : ℝ) :
    { y : ℝ | ∃ a b : ℝ, (∀ x, 0 ≤ x → a * x + b ≤ g x) ∧ y = a * H + b }.Nonempty := by
  refine ⟨0, 0, 0, fun x hx ↦ ?_, by ring⟩
  simpa using hg0 x hx

private lemma affineMinorantSet_bddAbove (g : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    BddAbove { y : ℝ | ∃ a b : ℝ, (∀ x, 0 ≤ x → a * x + b ≤ g x) ∧ y = a * H + b } := by
  refine ⟨g H, ?_⟩
  rintro y ⟨a, b, hab, rfl⟩
  exact hab H hH

/-- `0 ≤ convexEnvelopeNonneg g H` whenever `g ≥ 0` on `[0, ∞)`. -/
theorem convexEnvelopeNonneg_nonneg {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) {H : ℝ}
    (hH : 0 ≤ H) : 0 ≤ convexEnvelopeNonneg g H := by
  refine le_csSup (affineMinorantSet_bddAbove g hH) ?_
  refine ⟨0, 0, fun x hx ↦ ?_, by ring⟩
  simpa using hg0 x hx

/-- `convexEnvelopeNonneg g H ≤ g H` for all `H ≥ 0` whenever `g ≥ 0` on `[0, ∞)`. -/
theorem convexEnvelopeNonneg_le {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) {H : ℝ}
    (hH : 0 ≤ H) : convexEnvelopeNonneg g H ≤ g H := by
  refine csSup_le (affineMinorantSet_nonempty hg0 H) ?_
  rintro y ⟨a, b, hab, rfl⟩
  exact hab H hH

/-- Convexity of `convexEnvelopeNonneg g` on `[0, ∞)`. -/
theorem convexOn_convexEnvelopeNonneg {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ConvexOn ℝ (Ici 0) (convexEnvelopeNonneg g) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [smul_eq_mul, smul_eq_mul]
  refine csSup_le (affineMinorantSet_nonempty hg0 _) ?_
  rintro w ⟨a, b, hab, rfl⟩
  have h1 : a * x + b ≤ convexEnvelopeNonneg g x :=
    le_csSup (affineMinorantSet_bddAbove g hx0) ⟨a, b, hab, rfl⟩
  have h2 : a * y + b ≤ convexEnvelopeNonneg g y :=
    le_csSup (affineMinorantSet_bddAbove g hy0) ⟨a, b, hab, rfl⟩
  calc
    a * (u * x + v * y) + b
        = u * (a * x + b) + v * (a * y + b) + (1 - (u + v)) * b := by ring
    _ = u * (a * x + b) + v * (a * y + b) := by rw [huv]; ring
    _ ≤ u * convexEnvelopeNonneg g x + v * convexEnvelopeNonneg g y :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)

/-- Continuity of `convexEnvelopeNonneg (inverseStoredEnergy W)` on `[0, ∞)`. -/
theorem continuousOn_convexEnvelopeNonneg_inverseStoredEnergy {W : ℝ → ℝ}
    (hW : IsStoredEnergy W) :
    ContinuousOn (convexEnvelopeNonneg (inverseStoredEnergy W)) (Ici 0) := by
  set Wc := convexEnvelopeNonneg (inverseStoredEnergy W)
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ inverseStoredEnergy W x :=
    fun x _ ↦ inverseStoredEnergy_nonneg hW x
  have hconv : ConvexOn ℝ (Ici 0) Wc := convexOn_convexEnvelopeNonneg hnonneg
  intro H hH
  rcases eq_or_lt_of_le hH with rfl | hpos
  · have hWc0 : Wc 0 = 0 := by
      refine le_antisymm ?_ (convexEnvelopeNonneg_nonneg hnonneg le_rfl)
      have hle := convexEnvelopeNonneg_le hnonneg le_rfl
      simpa [Wc] using hle
    rw [Metric.continuousWithinAt_iff, hWc0]
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (tendsto_inverseStoredEnergy_nhdsGT_zero hW) ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simpa [hWc0] using hε
    · have hW_dist := hlim hxpos hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (inverseStoredEnergy_nonneg hW x)] at hW_dist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (convexEnvelopeNonneg_nonneg hnonneg hxpos.le)]
      exact (convexEnvelopeNonneg_le hnonneg hxpos.le).trans_lt hW_dist
  · have hopen : ContinuousOn Wc (Ioi 0) := by
      simpa [interior_Ici] using hconv.continuousOn_interior
    exact (hopen.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt

/-- Supporting-line slope of `W*` at any `H ≥ 1` on `[1, ∞)`. -/
private lemma exists_supporting_slope_Ici_one {W : ℝ → ℝ} (hW : IsStoredEnergy W) {H : ℝ}
    (hH : 1 ≤ H) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∀ x, 1 ≤ x → inverseStoredEnergy W H + a * (x - H) ≤ inverseStoredEnergy W x) ∧
      inverseStoredEnergy W H + a * (1 - H) ≤ 0 := by
  have hconv := convexOn_inverseStoredEnergy_Ici_one hW
  let S : Set ℝ := { s : ℝ | ∃ y : ℝ, H < y ∧
    s = (inverseStoredEnergy W y - inverseStoredEnergy W H) / (y - H) }
  have hS_ne : S.Nonempty := by
    refine ⟨(inverseStoredEnergy W (H + 1) - inverseStoredEnergy W H) / ((H + 1) - H),
      H + 1, by linarith, rfl⟩
  have hS_nonneg : ∀ s ∈ S, 0 ≤ s := by
    rintro s ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le hH with rfl | hH1
    · rw [inverseStoredEnergy_one hW, sub_zero]
      exact div_nonneg (inverseStoredEnergy_nonneg hW y) (sub_nonneg.mpr hy.le)
    · have hy1 : (1 : ℝ) ≤ y := by linarith
      have hslope := hconv.slope_mono_adjacent (show (1 : ℝ) ∈ Ici 1 from le_rfl)
        (show y ∈ Ici 1 from hy1) hH1 hy
      simp only [inverseStoredEnergy_one hW, sub_zero] at hslope
      have h0 : 0 ≤ inverseStoredEnergy W H / (H - 1) :=
        div_nonneg (inverseStoredEnergy_nonneg hW H) (by linarith)
      exact h0.trans hslope
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hS_nonneg s hs⟩
  refine ⟨sInf S, le_csInf hS_ne hS_nonneg, ?_, ?_⟩
  · intro x hx
    rcases lt_trichotomy x H with hxH | rfl | hHx
    · have hslope_le : (inverseStoredEnergy W H - inverseStoredEnergy W x) / (H - x) ≤ sInf S := by
        refine le_csInf hS_ne ?_
        rintro s ⟨y, hy, rfl⟩
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have hslope := hconv.slope_mono_adjacent (show x ∈ Ici 1 from hx)
          (show y ∈ Ici 1 from hy1) hxH hy
        simpa only [slope_def_field] using hslope
      have hHx_pos : 0 < H - x := sub_pos.mpr hxH
      have hmul := (div_le_iff₀ hHx_pos).mp hslope_le
      nlinarith
    · simp
    · have ha_le : sInf S ≤ (inverseStoredEnergy W x - inverseStoredEnergy W H) / (x - H) :=
        csInf_le hS_bdd ⟨x, hHx, rfl⟩
      have hxH_pos : 0 < x - H := sub_pos.mpr hHx
      have hmul := (le_div_iff₀ hxH_pos).mp ha_le
      nlinarith
  · rcases eq_or_lt_of_le hH with rfl | hH1
    · rw [inverseStoredEnergy_one hW]
      norm_num
    · have hslope_le : (inverseStoredEnergy W H - inverseStoredEnergy W 1) / (H - 1) ≤ sInf S := by
        refine le_csInf hS_ne ?_
        rintro s ⟨y, hy, rfl⟩
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have hslope := hconv.slope_mono_adjacent (show (1 : ℝ) ∈ Ici 1 from le_rfl)
          (show y ∈ Ici 1 from hy1) hH1 hy
        simpa only [slope_def_field] using hslope
      rw [inverseStoredEnergy_one hW, sub_zero] at hslope_le
      have hH1_pos : 0 < H - 1 := sub_pos.mpr hH1
      have hmul := (div_le_iff₀ hH1_pos).mp hslope_le
      nlinarith

/-- On `[1, ∞)`, the convex envelope `W*_c` coincides with `W*` (Proposition 1, line 372). -/
theorem convexEnvelopeNonneg_inverseStoredEnergy_eq_of_one_le {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {H : ℝ} (hH : 1 ≤ H) :
    convexEnvelopeNonneg (inverseStoredEnergy W) H = inverseStoredEnergy W H := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ inverseStoredEnergy W x :=
    fun x _ ↦ inverseStoredEnergy_nonneg hW x
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  refine le_antisymm (convexEnvelopeNonneg_le hnonneg hH0) ?_
  obtain ⟨a, ha0, hsup1, h1_le⟩ := exists_supporting_slope_Ici_one hW hH
  refine le_csSup (affineMinorantSet_bddAbove (inverseStoredEnergy W) hH0) ?_
  refine ⟨a, inverseStoredEnergy W H - a * H, fun x hx ↦ ?_, by ring⟩
  by_cases hx1 : 1 ≤ x
  · calc
      a * x + (inverseStoredEnergy W H - a * H)
          = inverseStoredEnergy W H + a * (x - H) := by ring
      _ ≤ inverseStoredEnergy W x := hsup1 x hx1
  · push Not at hx1
    have hx1_nonpos : x - 1 ≤ 0 := sub_nonpos.mpr hx1.le
    calc
      a * x + (inverseStoredEnergy W H - a * H)
          = (inverseStoredEnergy W H + a * (1 - H)) + a * (x - 1) := by ring
      _ ≤ 0 + 0 := add_le_add h1_le (mul_nonpos_of_nonneg_of_nonpos ha0 hx1_nonpos)
      _ = 0 := add_zero 0
      _ ≤ inverseStoredEnergy W x := inverseStoredEnergy_nonneg hW x

/-! ### Homogeneous Configurations and Proposition 1 (`\label{prop1}`) -/

/-- The homogeneous inverse-stretch field `H(y) = 1 / λ` on `(0, λ)`. -/
def homogeneousInverseStretch (lam : ℝ) : H1Interval lam := by
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  exact TauCeti.W1p.const (1 / lam)

/-- Existence witness for the homogeneous inverse deformation `h(y) = y / λ` in `H²(0, λ)`. -/
theorem exists_homogeneousInverseDeformation (lam : ℝ) :
    ∃ w : H2Interval lam,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo 0 lam)] (fun y : ℝ ↦ y / lam) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 lam)] (fun _ : ℝ ↦ (1 / lam : ℝ)) ∧
      (fun y : ℝ ↦ TauCeti.Wkp.iteratedGradient 1 w y 1) =ᵐ[volume.restrict (Ioo 0 lam)]
        (fun _ : ℝ ↦ (0 : ℝ)) := by
  have h1 : deriv (fun y : ℝ ↦ y / lam) = fun _ : ℝ ↦ (1 / lam : ℝ) := by
    ext y; simp [div_eq_mul_inv]
  have h2 : iteratedDeriv 2 (fun y : ℝ ↦ y / lam) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext y
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const]
  rw [← h1, ← h2]
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn (a := 0) (b := lam) (p := 2)
    (u := fun y : ℝ ↦ y / lam) (by fun_prop)
    (by
      have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y / lam)
          (volume.restrict ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
        (by fun_prop : Continuous fun y : ℝ ↦ y / lam).aestronglyMeasurable
      refine MemLp.of_bound hmeas (|lam| / |lam| + 1) ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with y hy
      change y ∈ Ioo 0 lam at hy
      rw [Real.norm_eq_abs, abs_div]
      have hlam_pos : 0 < lam := hy.1.trans hy.2
      have hy_le : |y| ≤ |lam| := by
        rw [abs_of_pos hy.1, abs_of_pos hlam_pos]
        exact hy.2.le
      calc
        |y| / |lam| ≤ |lam| / |lam| := div_le_div_of_nonneg_right hy_le (abs_nonneg lam)
        _ ≤ |lam| / |lam| + 1 := by linarith)
    (by rw [h1]; exact memLp_const (1 / lam))
    (by rw [h2]; exact memLp_const 0)
  have hfo : TauCeti.Wkp.firstOrder 1 w = TauCeti.Wkp.lowerOrder 1 w :=
    TauCeti.W1p.ext_value (by rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_lowerOrder_one])
  rw [← hfo] at hw1
  exact ⟨w, hw0, hw1, hw2⟩

/-- The homogeneous inverse deformation `h(y) = y / λ` in `H²(0, λ)`. -/
def homogeneousInverseDeformation (lam : ℝ) : H2Interval lam :=
  (exists_homogeneousInverseDeformation lam).choose

private lemma homogeneousInverseDeformation_spec (lam : ℝ) :
    TauCeti.Wkp.value 2 (homogeneousInverseDeformation lam) =ᵐ[volume.restrict (Ioo 0 lam)]
      (fun y : ℝ ↦ y / lam) ∧
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (homogeneousInverseDeformation lam)) :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] (fun _ : ℝ ↦ (1 / lam : ℝ)) ∧
    (fun y : ℝ ↦ TauCeti.Wkp.iteratedGradient 1 (homogeneousInverseDeformation lam) y 1) =ᵐ[
      volume.restrict (Ioo 0 lam)] (fun _ : ℝ ↦ (0 : ℝ)) :=
  (exists_homogeneousInverseDeformation lam).choose_spec

/-- Core Jensen lower bound on `(0, λ)` for `0 < λ ≤ 1`: any nonnegative `g ∈ L¹(0, λ)` with
`∫_0^λ g(y) dy = 1` satisfies `λ W*(1 / λ) ≤ ∫⁻ y in (0, λ), ENNReal.ofReal (W*(g(y)))`. -/
private lemma jensen_inverseStoredEnergy_lower_bound {W : ℝ → ℝ} (hW : IsStoredEnergy W)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Ioo 0 lam) volume)
    (hg_nonneg : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 ≤ g y)
    (hg_mean : (∫ y in Ioo 0 lam, g y) = 1) :
    ENNReal.ofReal (lam * inverseStoredEnergy W (1 / lam)) ≤
      ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (inverseStoredEnergy W (g y)) := by
  set Wc := convexEnvelopeNonneg (inverseStoredEnergy W)
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ inverseStoredEnergy W x :=
    fun x _ ↦ inverseStoredEnergy_nonneg hW x
  have h1lam_ge : 1 ≤ 1 / lam := (one_le_div hlam0).mpr hlam1
  have hWc_cont : ContinuousOn Wc (Ici 0) :=
    continuousOn_convexEnvelopeNonneg_inverseStoredEnergy hW
  have hWc_le : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      ENNReal.ofReal (Wc (g y)) ≤ ENNReal.ofReal (inverseStoredEnergy W (g y)) := by
    filter_upwards [hg_nonneg] with y hy
    exact ENNReal.ofReal_le_ofReal (convexEnvelopeNonneg_le hnonneg hy)
  have hlint_mono : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (Wc (g y))) ≤
      ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (inverseStoredEnergy W (g y)) :=
    lintegral_mono_ae hWc_le
  by_cases htop : (∫⁻ y in Ioo 0 lam, ENNReal.ofReal (Wc (g y))) = ⊤
  · rw [htop] at hlint_mono
    exact le_top.trans hlint_mono
  · have hWc_meas : AEStronglyMeasurable (fun y ↦ Wc (g y)) (volume.restrict (Ioo 0 lam)) := by
      have hcont_ext : Continuous (fun x : ℝ ↦ Wc (max x 0)) :=
        hWc_cont.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
      have hae : (fun y ↦ Wc (g y)) =ᵐ[volume.restrict (Ioo 0 lam)]
          fun y ↦ Wc (max (g y) 0) := by
        filter_upwards [hg_nonneg] with y hy
        rw [max_eq_left hy]
      exact (hcont_ext.measurable.comp_aemeasurable
        hg_int.aemeasurable).aestronglyMeasurable.congr hae.symm
    have hWc_nonneg : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 ≤ Wc (g y) := by
      filter_upwards [hg_nonneg] with y hy
      exact convexEnvelopeNonneg_nonneg hnonneg hy
    have hWc_int : IntegrableOn (fun y ↦ Wc (g y)) (Ioo 0 lam) volume :=
      ⟨hWc_meas, (hasFiniteIntegral_iff_ofReal hWc_nonneg).mpr (lt_top_iff_ne_top.mpr htop)⟩
    obtain ⟨a, ha0, hsup1, h1_le⟩ := exists_supporting_slope_Ici_one hW h1lam_ge
    have hminor : ∀ x, 0 ≤ x →
        a * x + (inverseStoredEnergy W (1 / lam) - a * (1 / lam)) ≤ inverseStoredEnergy W x := by
      intro x hx
      by_cases hx1 : 1 ≤ x
      · calc
          a * x + (inverseStoredEnergy W (1 / lam) - a * (1 / lam))
              = inverseStoredEnergy W (1 / lam) + a * (x - 1 / lam) := by ring
          _ ≤ inverseStoredEnergy W x := hsup1 x hx1
      · push Not at hx1
        calc
          a * x + (inverseStoredEnergy W (1 / lam) - a * (1 / lam))
              = (inverseStoredEnergy W (1 / lam) + a * (1 - 1 / lam)) + a * (x - 1) := by ring
          _ ≤ 0 + 0 := add_le_add h1_le (mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.mpr hx1.le))
          _ = 0 := add_zero 0
          _ ≤ inverseStoredEnergy W x := hnonneg x hx
    have hL_le : (fun y ↦ a * g y + (inverseStoredEnergy W (1 / lam) - a * (1 / lam))) ≤ᵐ[
        volume.restrict (Ioo 0 lam)] fun y ↦ Wc (g y) := by
      filter_upwards [hg_nonneg] with y hy
      exact le_csSup (affineMinorantSet_bddAbove (inverseStoredEnergy W) hy)
        ⟨a, inverseStoredEnergy W (1 / lam) - a * (1 / lam), hminor, rfl⟩
    have hL_int : IntegrableOn
        (fun y ↦ a * g y + (inverseStoredEnergy W (1 / lam) - a * (1 / lam)))
        (Ioo 0 lam) volume :=
      (hg_int.const_mul a).add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    have hmono_int := integral_mono_ae hL_int hWc_int hL_le
    rw [integral_add (hg_int.const_mul a) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      integral_const_mul, hg_mean, mul_one, setIntegral_const, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hlam0.le, smul_eq_mul] at hmono_int
    have hmul : lam * inverseStoredEnergy W (1 / lam) ≤ ∫ y in Ioo 0 lam, Wc (g y) := by
      have hid : a * 1 + lam * (inverseStoredEnergy W (1 / lam) - a * (1 / lam)) =
          lam * inverseStoredEnergy W (1 / lam) := by
        field_simp [hlam0.ne']
        ring
      linarith
    calc
      ENNReal.ofReal (lam * inverseStoredEnergy W (1 / lam))
          ≤ ENNReal.ofReal (∫ y in Ioo 0 lam, Wc (g y)) := ENNReal.ofReal_le_ofReal hmul
      _ = ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (Wc (g y)) :=
          ofReal_integral_eq_lintegral_ofReal hWc_int hWc_nonneg
      _ ≤ ∫⁻ y in Ioo 0 lam, ENNReal.ofReal (inverseStoredEnergy W (g y)) := hlint_mono

/-- **Proposition 1 (`\label{prop1}`, free-bar case)**: For compressive loading `0 < λ ≤ 1`,
the homogeneous inverse stretch `H(y) = 1 / λ` is admissible and attains the global minimum
of `E_ε` with value `λ W*(1 / λ) = W(λ)`. -/
theorem proposition_1_free_bar {W : ℝ → ℝ} (hW : IsStoredEnergy W) (eps : ℝ) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsAdmissibleFreeBar lam (homogeneousInverseStretch lam) ∧
      freeBarEnergy W eps lam (homogeneousInverseStretch lam) =
        ((lam * inverseStoredEnergy W (1 / lam) : ℝ) : EReal) ∧
      lam * inverseStoredEnergy W (1 / lam) = W lam ∧
      ∀ H : H1Interval lam,
        freeBarEnergy W eps lam (homogeneousInverseStretch lam) ≤ freeBarEnergy W eps lam H := by
  classical
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  have h1lam_nonneg : 0 ≤ 1 / lam := by positivity
  have hW_rel : lam * inverseStoredEnergy W (1 / lam) = W lam := by
    rw [inverseStoredEnergy_of_pos W (by positivity), one_div, inv_inv]
    field_simp [hlam0.ne']
  have hval_ae : (TauCeti.W1p.value (homogeneousInverseStretch lam) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] fun _ ↦ 1 / lam := by
    rw [homogeneousInverseStretch, TauCeti.W1p.value_const (mu := volume)
      (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2)]
    exact Lp.coeFn_const (p := 2) (volume.restrict (Ioo 0 lam)) (1 / lam)
  have hgrad_ae : (TauCeti.W1p.gradient (homogeneousInverseStretch lam) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 lam)] fun _ ↦ 0 := by
    rw [homogeneousInverseStretch, TauCeti.W1p.gradient_const (mu := volume)
      (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2)]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 lam))
  have hadm_hom : IsAdmissibleFreeBar lam (homogeneousInverseStretch lam) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hval_ae] with y hy
      rw [hy]
      exact h1lam_nonneg
    · rw [intervalIntegral.integral_of_le hlam0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hval_ae, setIntegral_const, Measure.real,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hlam0.le, smul_eq_mul,
        mul_one_div_cancel hlam0.ne']
  have henergy_hom : freeBarEnergy W eps lam (homogeneousInverseStretch lam) =
      ((lam * inverseStoredEnergy W (1 / lam) : ℝ) : EReal) := by
    unfold freeBarEnergy
    rw [ite_eq_left_of_eq_true _ _ (eq_true hadm_hom)]
    have hae : (fun y : ℝ ↦ ENNReal.ofReal
        ((eps ^ 2 / 2) * (TauCeti.W1p.gradient (homogeneousInverseStretch lam) y) ^ 2 +
          inverseStoredEnergy W (TauCeti.W1p.value (homogeneousInverseStretch lam) y))) =ᵐ[
        volume.restrict (Ioo 0 lam)]
        fun _ ↦ ENNReal.ofReal (inverseStoredEnergy W (1 / lam)) := by
      filter_upwards [hval_ae, hgrad_ae] with y hy1 hy2
      rw [hy1, hy2]
      ring_nf
    rw [lintegral_congr_ae hae, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (inverseStoredEnergy_nonneg hW (1 / lam)), mul_comm,
      EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hlam0.le (inverseStoredEnergy_nonneg hW (1 / lam)))]
  refine ⟨hadm_hom, henergy_hom, hW_rel, fun H ↦ ?_⟩
  rw [henergy_hom]
  unfold freeBarEnergy
  by_cases hadm : IsAdmissibleFreeBar lam H
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hadm)]
    have hint_H : IntegrableOn (TauCeti.W1p.value H) (Ioo 0 lam) volume :=
      (Lp.memLp (TauCeti.W1p.value H)).integrable one_le_two
    have hmean_H : (∫ y in Ioo 0 lam, TauCeti.W1p.value H y) = 1 := by
      have h := hadm.2
      rwa [intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
    have hj := jensen_inverseStoredEnergy_lower_bound hW hlam0 hlam1 hint_H hadm.1 hmean_H
    rw [← max_eq_left (mul_nonneg hlam0.le (inverseStoredEnergy_nonneg hW (1 / lam))),
      ← EReal.coe_ennreal_ofReal]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hj.trans (lintegral_mono fun y ↦ ?_))
    refine ENNReal.ofReal_le_ofReal ?_
    have hgrad_sq : 0 ≤ (eps ^ 2 / 2) * (TauCeti.W1p.gradient H y) ^ 2 := by positivity
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hadm)]
    exact le_top

/-- **Proposition 1 (`\label{prop1}`, foundation-coupled case)**: For compressive loading
`0 < λ ≤ 1` and `k ≥ 0`, the homogeneous inverse deformation `h(y) = y / λ` is admissible and
attains the global minimum of `U_ε` with value `λ W*(1 / λ) = W(λ)`. -/
theorem proposition_1_foundation {W : ℝ → ℝ} (hW : IsStoredEnergy W) (eps : ℝ) {k lam : ℝ}
    (hk : 0 ≤ k) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsAdmissibleFoundation lam hlam0 (homogeneousInverseDeformation lam) ∧
      foundationEnergy W eps k lam hlam0 (homogeneousInverseDeformation lam) =
        ((lam * inverseStoredEnergy W (1 / lam) : ℝ) : EReal) ∧
      lam * inverseStoredEnergy W (1 / lam) = W lam ∧
      ∀ h : H2Interval lam,
        foundationEnergy W eps k lam hlam0 (homogeneousInverseDeformation lam) ≤
          foundationEnergy W eps k lam hlam0 h := by
  classical
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    ⟨by simp⟩
  have h1lam_nonneg : 0 ≤ 1 / lam := by positivity
  have hW_rel : lam * inverseStoredEnergy W (1 / lam) = W lam := by
    rw [inverseStoredEnergy_of_pos W (by positivity), one_div, inv_inv]
    field_simp [hlam0.ne']
  obtain ⟨hval_ae, hgrad_ae, hgrad2_ae⟩ := homogeneousInverseDeformation_spec lam
  let linMap : C(Icc 0 lam, ℝ) := ⟨fun t ↦ t.1 / lam, by fun_prop⟩
  have hrep_eq : TauCeti.W1p.intervalRepresentativeL hlam0
      (TauCeti.Wkp.firstOrder 1 (homogeneousInverseDeformation lam)) = linMap := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_firstOrder]
    filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy, projIcc_of_mem hlam0.le (Ioo_subset_Icc_self hyI)]
    rfl
  have hadm_hom : IsAdmissibleFoundation lam hlam0 (homogeneousInverseDeformation lam) := by
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hgrad_ae] with y hy
      rw [hy]
      exact h1lam_nonneg
    · rw [hrep_eq]
      simp [linMap]
    · rw [hrep_eq]
      simp [linMap, div_self hlam0.ne']
  have henergy_hom : foundationEnergy W eps k lam hlam0 (homogeneousInverseDeformation lam) =
      ((lam * inverseStoredEnergy W (1 / lam) : ℝ) : EReal) := by
    unfold foundationEnergy
    rw [ite_eq_left_of_eq_true _ _ (eq_true hadm_hom)]
    have hae : (fun y : ℝ ↦ ENNReal.ofReal
        ((eps ^ 2 / 2) *
            (TauCeti.Wkp.iteratedGradient 1 (homogeneousInverseDeformation lam) y 1) ^ 2 +
          inverseStoredEnergy W
            (TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (homogeneousInverseDeformation lam)) y) +
          (k * TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (homogeneousInverseDeformation lam)) y / 2) *
            (y - lam * TauCeti.Wkp.value 2 (homogeneousInverseDeformation lam) y) ^ 2)) =ᵐ[
        volume.restrict (Ioo 0 lam)]
        fun _ ↦ ENNReal.ofReal (inverseStoredEnergy W (1 / lam)) := by
      filter_upwards [hval_ae, hgrad_ae, hgrad2_ae] with y hy0 hy1 hy2
      rw [hy0, hy1, hy2]
      have hzero : y - lam * (y / lam) = 0 := by field_simp [hlam0.ne']; ring
      rw [hzero]
      ring_nf
    rw [lintegral_congr_ae hae, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (inverseStoredEnergy_nonneg hW (1 / lam)), mul_comm,
      EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hlam0.le (inverseStoredEnergy_nonneg hW (1 / lam)))]
  refine ⟨hadm_hom, henergy_hom, hW_rel, fun h ↦ ?_⟩
  rw [henergy_hom]
  unfold foundationEnergy
  by_cases hadm : IsAdmissibleFoundation lam hlam0 h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hadm)]
    let h1 : H1Interval lam := TauCeti.Wkp.firstOrder 1 h
    have hint_h1 : IntegrableOn (TauCeti.W1p.gradient h1) (Ioo 0 lam) volume :=
      (Lp.memLp (TauCeti.W1p.gradient h1)).integrable one_le_two
    have hmean_h1 : (∫ y in Ioo 0 lam, TauCeti.W1p.gradient h1 y) = 1 := by
      have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlam0 h1
        ⟨0, ⟨le_rfl, hlam0.le⟩⟩ ⟨lam, ⟨hlam0.le, le_rfl⟩⟩
      rw [hadm.2.1, hadm.2.2, sub_zero, intervalIntegral.integral_of_le hlam0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      exact hftc
    have hj := jensen_inverseStoredEnergy_lower_bound hW hlam0 hlam1 hint_h1 hadm.1 hmean_h1
    rw [← max_eq_left (mul_nonneg hlam0.le (inverseStoredEnergy_nonneg hW (1 / lam))),
      ← EReal.coe_ennreal_ofReal]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hj.trans (lintegral_mono_ae ?_))
    filter_upwards [hadm.1] with y hy_nonneg
    refine ENNReal.ofReal_le_ofReal ?_
    have h1_nonneg : 0 ≤ (eps ^ 2 / 2) * (TauCeti.Wkp.iteratedGradient 1 h y 1) ^ 2 := by
      positivity
    have h2_nonneg : 0 ≤ (k * TauCeti.W1p.gradient h1 y / 2) *
        (y - lam * TauCeti.Wkp.value 2 h y) ^ 2 := by
      have : 0 ≤ k * TauCeti.W1p.gradient h1 y / 2 := by positivity
      exact mul_nonneg this (sq_nonneg _)
    dsimp [h1] at h2_nonneg ⊢
    linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hadm)]
    exact le_top

end Papers.arxiv_2403_00838
