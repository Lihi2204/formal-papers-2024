module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions and Pathwise Characterizations of Similarity Boundedness

This module formalizes the foundational objects of Falkowski and Lidgren (`arXiv:2410.19161v1`)
for studying the boundedness of modified similarity transforms `φ (u * a * u⁻¹)` and their duals
`φ (u⁻¹ * a * u)` as invertible elements `u` in a complex Banach algebra `V` approach a point `z`,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.19161».frakNCap`, `Papers.«arxiv-2410.19161».frakNCup`,
  `Papers.«arxiv-2410.19161».frakNIdCap`, `Papers.«arxiv-2410.19161».frakNIdCup`: local supremum
  and infimum asymptotic seminorm functionals near `z`.
* `Papers.«arxiv-2410.19161».frakSCap`, `Papers.«arxiv-2410.19161».frakSCup`,
  `Papers.«arxiv-2410.19161».frakSIdCap`, `Papers.«arxiv-2410.19161».frakSIdCup`: sets of
  sup-bounded and inf-bounded elements near `z`, with boundedness criteria `frakNCap_lt_top_iff`
  and `frakNCup_lt_top_iff`.
* `Papers.«arxiv-2410.19161».frakSPw`, `Papers.«arxiv-2410.19161».frakSIdPw`,
  `Papers.«arxiv-2410.19161».frakSPwCont`, `Papers.«arxiv-2410.19161».frakSIdPwCont`: discrete and
  continuous pathwise boundedness sets, their intersection/union characterizations
  (`frakSCap_eq_biInter_frakSPw`, `frakSCup_eq_biUnion_frakSPw`), and triviality at invertible
  points (`frakSCap_unit_eq_univ`, `frakSCup_unit_eq_univ`).
* `Papers.«arxiv-2410.19161».AdmissiblePath`, `Papers.«arxiv-2410.19161».GoodPath`,
  `Papers.«arxiv-2410.19161».frakCInv`: analytic admissible paths, Laurent-invertible good paths,
  and principal polar residue sets.
* `Papers.«arxiv-2410.19161».frakSKer`, `Papers.«arxiv-2410.19161».frakSImg`,
  `Papers.«arxiv-2410.19161».frakSC`, `Papers.«arxiv-2410.19161».frakSCMod`,
  `Papers.«arxiv-2410.19161».frakNCupModDual`, `Papers.«arxiv-2410.19161».frakNCupDual`,
  `Papers.«arxiv-2410.19161».frakSCupModDual`, `Papers.«arxiv-2410.19161».frakSCupDual`,
  `Papers.«arxiv-2410.19161».frakSCDual`, `Papers.«arxiv-2410.19161».frakSCModDual`: kernel/image
  invariance sets, annihilator sets, and dual similarity boundedness objects.
* `Papers.«arxiv-2410.19161».frakCPrime`, `Papers.«arxiv-2410.19161».IsGenIndexZero`: exact
  kernel-image complements and generalized index zero operators.

## Source correspondence

* `definition:frakN` (`conjugating-by-singular-operators-v11.tex`, lines 77–86): `frakNCap`,
  `frakNCup`, `frakNIdCap`, `frakNIdCup`.
* `definition:frakS` (lines 92–96): `frakSCap`, `frakSCup`, `frakSIdCap`, `frakSIdCup`.
* `definition:frakS_pw` and Remark (lines 217–226): `frakSPw`, `frakSIdPw`, `frakSPwCont`,
  `frakSIdPwCont`, `frakSCap_subset_frakSPwCont`, `frakSPwCont_subset_frakSCup`.
* `prop:S-and-S_V-as-pathwise-cap-or-cup` (lines 228–231): `frakSCap_eq_biInter_frakSPw`,
  `frakSCup_eq_biUnion_frakSPw`.
* `prop:S(invertible)-is-everything` (lines 250–253): `frakSCap_unit_eq_univ`,
  `frakSCup_unit_eq_univ`.
* `def:kernel-invariant-set` (lines 345–349): `frakSKer`.
* `terminology:good-path` (lines 382–394): `AdmissiblePath`, `AdmissiblePath.IsLinear`,
  `GoodPath`.
* `definition:frakS_c(z)` (lines 402–405): `frakSC`.
* `definition:frakC` (lines 556–559): `frakCInv`.
* Dual definitions (lines 592–610, 1262–1266, 1370–1375): `frakNCupModDual`, `frakNCupDual`,
  `frakSCupModDual`, `frakSCupDual`, `frakSCMod`, `frakSCModDual`, `frakSCDual`, `frakSImg`.
* `definition:frakC'` and generalized index zero (lines 760–773): `frakCPrime`, `IsGenIndexZero`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

private lemma limsup_lt_top_iff {α : Type*} {l : Filter α} {u : α → ℝ≥0∞} :
    Filter.limsup u l < ⊤ ↔ ∃ M : ℝ≥0, ∀ᶠ x in l, u x ≤ M := by
  rw [Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨a, ha, hat⟩
    refine ⟨a.toNNReal, ?_⟩
    rwa [ENNReal.coe_toNNReal hat.ne]
  · rintro ⟨M, hM⟩
    exact ⟨M, hM, ENNReal.coe_lt_top⟩

private lemma tendsto_units_of_norm_sub_lt {V : Type*} [SeminormedRing V] {z : V} {u : ℕ → Vˣ}
    (hu : ∀ k : ℕ, ‖(u k : V) - z‖ < 1 / ((k : ℝ) + 1)) :
    Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
  have hle : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  exact lt_of_lt_of_le (hu k) ((one_div_le_one_div_of_le hpos hle).trans hN.le)

/-! ### Local Supremum and Infimum Functionals and Boundedness Sets -/

section NormedAlgebra

variable {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Asymptotic local supremum of `‖φ (u * a * u⁻¹)‖₊` over units `u` within distance `r → 0⁺`
of `z`. -/
def frakNCap (φ : V →L[ℂ] X) (a z : V) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦ ⨆ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞))
    (nhdsWithin 0 (Set.Ioi 0))

theorem frakNCap_def (φ : V →L[ℂ] X) (a z : V) :
    frakNCap φ a z = Filter.limsup
      (fun r : ℝ ↦ ⨆ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) := rfl

/-- Asymptotic local infimum of `‖φ (u * a * u⁻¹)‖₊` over units `u` within distance `r → 0⁺`
of `z`. -/
def frakNCup (φ : V →L[ℂ] X) (a z : V) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦ ⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞))
    (nhdsWithin 0 (Set.Ioi 0))

theorem frakNCup_def (φ : V →L[ℂ] X) (a z : V) :
    frakNCup φ a z = Filter.limsup
      (fun r : ℝ ↦ ⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) := rfl

/-- Set of elements `a : V` whose `φ`-modified similarity conjugates are uniformly bounded on a
punctured invertible neighborhood of `z`. -/
def frakSCap (φ : V →L[ℂ] X) (z : V) : Set V :=
  {a : V | frakNCap φ a z < ⊤}

theorem frakSCap_def (φ : V →L[ℂ] X) (z : V) :
    frakSCap φ z = {a : V | frakNCap φ a z < ⊤} := rfl

@[simp, grind =]
theorem mem_frakSCap_iff (φ : V →L[ℂ] X) (z a : V) :
    a ∈ frakSCap φ z ↔ frakNCap φ a z < ⊤ := Iff.rfl

/-- Set of elements `a : V` admitting arbitrarily close invertible approximations `u` to `z` with
uniformly bounded `φ (u * a * u⁻¹)`. -/
def frakSCup (φ : V →L[ℂ] X) (z : V) : Set V :=
  {a : V | frakNCup φ a z < ⊤}

theorem frakSCup_def (φ : V →L[ℂ] X) (z : V) :
    frakSCup φ z = {a : V | frakNCup φ a z < ⊤} := rfl

@[simp, grind =]
theorem mem_frakSCup_iff (φ : V →L[ℂ] X) (z a : V) :
    a ∈ frakSCup φ z ↔ frakNCup φ a z < ⊤ := Iff.rfl

private lemma mem_ball_zero_inter_Ioi {s δ : ℝ} (hs_pos : 0 < s) (hs_lt : s < δ) :
    s ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
  ⟨by simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_lt, hs_pos⟩

/-- Characterization of finiteness of `frakNCap φ a z` by a uniform bound on all units in a ball
around `z`. -/
theorem frakNCap_lt_top_iff (φ : V →L[ℂ] X) (a z : V) :
    frakNCap φ a z < ⊤ ↔
      ∃ r > 0, ∃ M : ℝ≥0, ∀ u : Vˣ, ‖(u : V) - z‖ < r → ‖φ (↑u * a * ↑u⁻¹)‖₊ ≤ M := by
  rw [frakNCap_def, limsup_lt_top_iff]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hM
    refine ⟨δ / 2, half_pos hδ, M, fun u hu ↦ ?_⟩
    have hle : (⨆ (v : Vˣ) (_ : ‖(v : V) - z‖ < δ / 2), (‖φ (↑v * a * ↑v⁻¹)‖₊ : ℝ≥0∞)) ≤ M :=
      hsub (mem_ball_zero_inter_Ioi (half_pos hδ) (half_lt_self hδ))
    have hu' : (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞) ≤ M := iSup₂_le_iff.mp hle u hu
    exact ENNReal.coe_le_coe.mp hu'
  · rintro ⟨r, hr, M, hM⟩
    refine ⟨M, ?_⟩
    have hmem : Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, fun _ hx ↦ hx⟩
    filter_upwards [hmem] with s hs
    have hsr : s < r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.2] using hs.1
    refine iSup₂_le fun u hu ↦ ?_
    exact ENNReal.coe_le_coe.mpr (hM u (hu.trans hsr))

/-- Characterization of finiteness of `frakNCup φ a z` by existence of uniformly bounded unit
conjugates in every ball around `z`. -/
theorem frakNCup_lt_top_iff (φ : V →L[ℂ] X) (a z : V) :
    frakNCup φ a z < ⊤ ↔
      ∃ M : ℝ≥0, ∀ r > 0, ∃ u : Vˣ, ‖(u : V) - z‖ < r ∧ ‖φ (↑u * a * ↑u⁻¹)‖₊ ≤ M := by
  rw [frakNCup_def, limsup_lt_top_iff]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hM
    refine ⟨M + 1, fun r hr ↦ ?_⟩
    let s : ℝ := min r (δ / 2)
    have hs_pos : 0 < s := lt_min hr (half_pos hδ)
    have hs_lt : s < δ := (min_le_right r (δ / 2)).trans_lt (half_lt_self hδ)
    have hle : (⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < s), (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞)) ≤ M :=
      hsub (mem_ball_zero_inter_Ioi hs_pos hs_lt)
    have hlt :
        (⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < s), (‖φ (↑u * a * ↑u⁻¹)‖₊ : ℝ≥0∞)) <
          ((M + 1 : ℝ≥0) : ℝ≥0∞) :=
      hle.trans_lt (by exact_mod_cast lt_add_one M)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨u, hu, hnorm⟩ := hlt
    exact ⟨u, hu.trans_le (min_le_left r (δ / 2)), (ENNReal.coe_lt_coe.mp hnorm).le⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨u, hu, hnorm⟩ := hM r hr
    exact iInf₂_le_of_le u hu (ENNReal.coe_le_coe.mpr hnorm)

/-! ### Pathwise Boundedness Sets and Characterizations -/

/-- Set of elements `a : V` whose `φ`-modified similarity conjugates are eventually bounded along a
sequence of units `u : ℕ → Vˣ`. -/
def frakSPw (φ : V →L[ℂ] X) (u : ℕ → Vˣ) : Set V :=
  {a : V |
    Filter.limsup (fun k : ℕ ↦ (‖φ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞)) Filter.atTop < ⊤}

theorem frakSPw_def (φ : V →L[ℂ] X) (u : ℕ → Vˣ) :
    frakSPw φ u =
      {a : V |
        Filter.limsup (fun k : ℕ ↦ (‖φ (↑(u k) * a * ↑(u k)⁻¹)‖₊ : ℝ≥0∞)) Filter.atTop < ⊤} :=
  rfl

/-- Eventual norm-bound characterization of membership in the discrete pathwise set `frakSPw`. -/
@[simp]
theorem mem_frakSPw_iff (φ : V →L[ℂ] X) (u : ℕ → Vˣ) (a : V) :
    a ∈ frakSPw φ u ↔ ∃ M : ℝ≥0, ∀ᶠ k in Filter.atTop, ‖φ (↑(u k) * a * ↑(u k)⁻¹)‖₊ ≤ M := by
  simp only [frakSPw_def, Set.mem_ofPred_eq, limsup_lt_top_iff, ENNReal.coe_le_coe]

/-- Set of elements `a : V` whose `φ`-modified similarity conjugates using `Ring.inverse` are
eventually bounded along a continuous path `u : ℝ → V` as `t → 0⁺`. -/
def frakSPwCont (φ : V →L[ℂ] X) (u : ℝ → V) : Set V :=
  {a : V |
    Filter.limsup (fun t : ℝ ↦ (‖φ (u t * a * Ring.inverse (u t))‖₊ : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) < ⊤}

theorem frakSPwCont_def (φ : V →L[ℂ] X) (u : ℝ → V) :
    frakSPwCont φ u =
      {a : V |
        Filter.limsup (fun t : ℝ ↦ (‖φ (u t * a * Ring.inverse (u t))‖₊ : ℝ≥0∞))
          (nhdsWithin 0 (Set.Ioi 0)) < ⊤} := rfl

/-- Eventual norm-bound characterization of membership in `frakSPwCont`. -/
@[simp]
theorem mem_frakSPwCont_iff (φ : V →L[ℂ] X) (u : ℝ → V) (a : V) :
    a ∈ frakSPwCont φ u ↔
      ∃ M : ℝ≥0, ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ‖φ (u t * a * Ring.inverse (u t))‖₊ ≤ M := by
  simp only [frakSPwCont_def, Set.mem_ofPred_eq, limsup_lt_top_iff, ENNReal.coe_le_coe]

/-- Intersection characterization of `frakSCap φ z` over all sequences of units converging to
`z`. -/
theorem frakSCap_eq_biInter_frakSPw (φ : V →L[ℂ] X) (z : V) :
    frakSCap φ z =
      ⋂ (u : ℕ → Vˣ) (_ : Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z)),
        frakSPw φ u := by
  ext a
  simp only [mem_frakSCap_iff, frakNCap_lt_top_iff, Set.mem_iInter, mem_frakSPw_iff]
  constructor
  · rintro ⟨r, hr, M, hM⟩ u hu
    refine ⟨M, ?_⟩
    have hball : ∀ᶠ k in Filter.atTop, ‖(u k : V) - z‖ < r := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hu r hr
    exact hball.mono fun k hk ↦ hM (u k) hk
  · contrapose!
    intro h
    have hex : ∀ k : ℕ, ∃ v : Vˣ,
        ‖(v : V) - z‖ < 1 / ((k : ℝ) + 1) ∧ (k : ℝ≥0) < ‖φ (↑v * a * ↑v⁻¹)‖₊ :=
      fun k ↦ h (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k)) k
    choose u hu_dist hu_gt using hex
    refine ⟨u, tendsto_units_of_norm_sub_lt hu_dist, fun M ↦ ?_⟩
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    let k := max N ⌈(M : ℝ)⌉₊
    refine ⟨k, le_max_left N _, ?_⟩
    have hMk : M ≤ (k : ℝ≥0) := by
      exact_mod_cast (Nat.le_ceil (M : ℝ)).trans (Nat.cast_le.mpr (le_max_right N _))
    exact hMk.trans_lt (hu_gt k)

/-- Union characterization of `frakSCup φ z` over all sequences of units converging to `z`. -/
theorem frakSCup_eq_biUnion_frakSPw (φ : V →L[ℂ] X) (z : V) :
    frakSCup φ z =
      ⋃ (u : ℕ → Vˣ) (_ : Filter.Tendsto (fun k ↦ (u k : V)) Filter.atTop (𝓝 z)),
        frakSPw φ u := by
  ext a
  simp only [mem_frakSCup_iff, frakNCup_lt_top_iff, Set.mem_iUnion, mem_frakSPw_iff]
  constructor
  · rintro ⟨M, hM⟩
    have hex : ∀ k : ℕ, ∃ v : Vˣ,
        ‖(v : V) - z‖ < 1 / ((k : ℝ) + 1) ∧ ‖φ (↑v * a * ↑v⁻¹)‖₊ ≤ M :=
      fun k ↦ hM (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k))
    choose u hu_dist hu_le using hex
    exact ⟨u, tendsto_units_of_norm_sub_lt hu_dist, M, Filter.Eventually.of_forall hu_le⟩
  · rintro ⟨u, hu, M, hM⟩
    refine ⟨M, fun r hr ↦ ?_⟩
    have hball : ∀ᶠ k in Filter.atTop, ‖(u k : V) - z‖ < r := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hu r hr
    obtain ⟨k, hk_r, hk_M⟩ := (hball.and hM).exists
    exact ⟨u k, hk_r, hk_M⟩

/-- Any element sup-bounded near `z` is pathwise bounded along every continuous path `u(t) → z`
that is eventually invertible as `t → 0⁺`. -/
theorem frakSCap_subset_frakSPwCont (φ : V →L[ℂ] X) {z : V} {u : ℝ → V}
    (hu_lim : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z))
    (hu_unit : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (u t)) :
    frakSCap φ z ⊆ frakSPwCont φ u := by
  intro a ha
  rw [mem_frakSCap_iff, frakNCap_lt_top_iff] at ha
  obtain ⟨r, hr, M, hM⟩ := ha
  rw [mem_frakSPwCont_iff]
  refine ⟨M, ?_⟩
  have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖u t - z‖ < r := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hu_lim r hr
  filter_upwards [hball, hu_unit] with t ht hunit
  let v : Vˣ := hunit.unit
  have hv : (v : V) = u t := IsUnit.unit_spec hunit
  simpa [← hv, Ring.inverse_unit] using hM v (by simpa [hv] using ht)

/-- Any element pathwise bounded along an eventually invertible continuous path `u(t) → z` is
inf-bounded at `z`. -/
theorem frakSPwCont_subset_frakSCup (φ : V →L[ℂ] X) {z : V} {u : ℝ → V}
    (hu_lim : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z))
    (hu_unit : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (u t)) :
    frakSPwCont φ u ⊆ frakSCup φ z := by
  intro a ha
  rw [mem_frakSPwCont_iff] at ha
  obtain ⟨M, hM⟩ := ha
  rw [mem_frakSCup_iff, frakNCup_lt_top_iff]
  refine ⟨M, fun r hr ↦ ?_⟩
  have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖u t - z‖ < r := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hu_lim r hr
  have hcomb := (hball.and (hu_unit.and hM)).exists
  obtain ⟨t, ht_r, hunit, ht_M⟩ := hcomb
  let v : Vˣ := hunit.unit
  have hv : (v : V) = u t := IsUnit.unit_spec hunit
  refine ⟨v, by simpa [hv] using ht_r, ?_⟩
  simpa [← hv, Ring.inverse_unit] using ht_M

/-- At any invertible element `u : Vˣ`, every element of `V` is inf-bounded. -/
theorem frakSCup_unit_eq_univ (φ : V →L[ℂ] X) (u : Vˣ) :
    frakSCup φ (u : V) = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true, mem_frakSCup_iff, frakNCup_lt_top_iff]
  exact ⟨‖φ (↑u * a * ↑u⁻¹)‖₊, fun r hr ↦ ⟨u, by simp [hr], le_rfl⟩⟩

/-- At any invertible element `u : Vˣ` of a complex Banach algebra, every element of `V` is
sup-bounded. -/
theorem frakSCap_unit_eq_univ [CompleteSpace V] (φ : V →L[ℂ] X) (u : Vˣ) :
    frakSCap φ (u : V) = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true, mem_frakSCap_iff, frakNCap_lt_top_iff]
  let f : V → ℝ := fun y ↦ ‖φ (y * a * Ring.inverse y)‖
  have hf_cont : ContinuousAt f (u : V) := by
    have hmul : ContinuousAt (fun y : V ↦ y * a * Ring.inverse y) (u : V) :=
      ((continuousAt_id.mul continuousAt_const).mul (NormedRing.inverse_continuousAt u))
    exact continuous_norm.continuousAt.comp (φ.continuous.continuousAt.comp hmul)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf_cont 1 zero_lt_one
  refine ⟨r, hr, ‖φ (↑u * a * ↑u⁻¹)‖₊ + 1, fun v hv ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  push_cast
  have hdist : dist (f (v : V)) (f (u : V)) < 1 := hball (by simpa [dist_eq_norm] using hv)
  have hfv : f (v : V) = ‖φ (↑v * a * ↑v⁻¹)‖ := by simp [f]
  have hfu : f (u : V) = ‖φ (↑u * a * ↑u⁻¹)‖ := by simp [f]
  have habs : |‖φ (↑v * a * ↑v⁻¹)‖ - ‖φ (↑u * a * ↑u⁻¹)‖| < 1 := by
    simpa [Real.dist_eq, hfv, hfu] using hdist
  linarith [(abs_lt.mp habs).2]

/-! ### Unmodified (`φ = id`) Specializations -/

/-- Unmodified asymptotic local supremum functional `frakNCap (.id ℂ V) a z`. -/
def frakNIdCap (a z : V) : ℝ≥0∞ := frakNCap (.id ℂ V) a z
theorem frakNIdCap_def (a z : V) : frakNIdCap a z = frakNCap (.id ℂ V) a z := rfl
@[simp] theorem frakNCap_id (a z : V) : frakNCap (.id ℂ V) a z = frakNIdCap a z := rfl

/-- Unmodified asymptotic local infimum functional `frakNCup (.id ℂ V) a z`. -/
def frakNIdCup (a z : V) : ℝ≥0∞ := frakNCup (.id ℂ V) a z
theorem frakNIdCup_def (a z : V) : frakNIdCup a z = frakNCup (.id ℂ V) a z := rfl
@[simp] theorem frakNCup_id (a z : V) : frakNCup (.id ℂ V) a z = frakNIdCup a z := rfl

/-- Set of elements sup-bounded at `z` under unmodified conjugation (`φ = id`). -/
def frakSIdCap (z : V) : Set V := frakSCap (.id ℂ V) z
theorem frakSIdCap_def (z : V) : frakSIdCap z = frakSCap (.id ℂ V) z := rfl
@[simp] theorem frakSCap_id (z : V) : frakSCap (.id ℂ V) z = frakSIdCap z := rfl

@[simp, grind =]
theorem mem_frakSIdCap_iff (z a : V) : a ∈ frakSIdCap z ↔ frakNIdCap a z < ⊤ := Iff.rfl

/-- Set of elements inf-bounded at `z` under unmodified conjugation (`φ = id`). -/
def frakSIdCup (z : V) : Set V := frakSCup (.id ℂ V) z
theorem frakSIdCup_def (z : V) : frakSIdCup z = frakSCup (.id ℂ V) z := rfl
@[simp] theorem frakSCup_id (z : V) : frakSCup (.id ℂ V) z = frakSIdCup z := rfl

@[simp, grind =]
theorem mem_frakSIdCup_iff (z a : V) : a ∈ frakSIdCup z ↔ frakNIdCup a z < ⊤ := Iff.rfl

/-- Characterization of finiteness of `frakNIdCap a z`. -/
theorem frakNIdCap_lt_top_iff (a z : V) :
    frakNIdCap a z < ⊤ ↔
      ∃ r > 0, ∃ M : ℝ≥0, ∀ u : Vˣ, ‖(u : V) - z‖ < r → ‖(u : V) * a * ↑u⁻¹‖₊ ≤ M :=
  frakNCap_lt_top_iff (.id ℂ V) a z

/-- Characterization of finiteness of `frakNIdCup a z`. -/
theorem frakNIdCup_lt_top_iff (a z : V) :
    frakNIdCup a z < ⊤ ↔
      ∃ M : ℝ≥0, ∀ r > 0, ∃ u : Vˣ, ‖(u : V) - z‖ < r ∧ ‖(u : V) * a * ↑u⁻¹‖₊ ≤ M :=
  frakNCup_lt_top_iff (.id ℂ V) a z

/-- Unmodified discrete pathwise boundedness set `frakSPw (.id ℂ V) u`. -/
def frakSIdPw (u : ℕ → Vˣ) : Set V := frakSPw (.id ℂ V) u
theorem frakSIdPw_def (u : ℕ → Vˣ) : frakSIdPw u = frakSPw (.id ℂ V) u := rfl
@[simp] theorem frakSPw_id (u : ℕ → Vˣ) : frakSPw (.id ℂ V) u = frakSIdPw u := rfl

@[simp]
theorem mem_frakSIdPw_iff (u : ℕ → Vˣ) (a : V) :
    a ∈ frakSIdPw u ↔ ∃ M : ℝ≥0, ∀ᶠ k in Filter.atTop, ‖(u k : V) * a * ↑(u k)⁻¹‖₊ ≤ M :=
  mem_frakSPw_iff (.id ℂ V) u a

/-- Unmodified continuous pathwise boundedness set `frakSPwCont (.id ℂ V) u`. -/
def frakSIdPwCont (u : ℝ → V) : Set V := frakSPwCont (.id ℂ V) u
theorem frakSIdPwCont_def (u : ℝ → V) : frakSIdPwCont u = frakSPwCont (.id ℂ V) u := rfl
@[simp] theorem frakSPwCont_id (u : ℝ → V) : frakSPwCont (.id ℂ V) u = frakSIdPwCont u := rfl

@[simp]
theorem mem_frakSIdPwCont_iff (u : ℝ → V) (a : V) :
    a ∈ frakSIdPwCont u ↔
      ∃ M : ℝ≥0, ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ‖u t * a * Ring.inverse (u t)‖₊ ≤ M :=
  mem_frakSPwCont_iff (.id ℂ V) u a

/-! ### Admissible Paths, Good Paths, and Residue Sets -/

/-- An admissible path approaching `z : V` as `t → 0⁺`, of the form `t ↦ z + t • e t` where `e`
has a convergent power series at `0` and `z + t • e t` is invertible for small `t > 0`. -/
structure AdmissiblePath (z : V) where
  /-- Analytic perturbation profile `e(t)`. -/
  e : ℝ → V
  /-- Power series of `e` centered at `0`. -/
  series : FormalMultilinearSeries ℝ ℝ V
  /-- Analyticity witness for `e` at `0`. -/
  hasFPowerSeriesAt : HasFPowerSeriesAt e series 0
  /-- Eventual invertibility of `z + t • e t` for small `t > 0`. -/
  eventually_isUnit : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (z + t • e t)

/-- Pointwise evaluation `z + t • p.e t` of an admissible path at `t : ℝ`. -/
def AdmissiblePath.eval {z : V} (p : AdmissiblePath z) (t : ℝ) : V := z + t • p.e t
theorem AdmissiblePath.eval_def {z : V} (p : AdmissiblePath z) :
    p.eval = fun t : ℝ ↦ z + t • p.e t := rfl
@[simp, grind =] theorem AdmissiblePath.eval_apply {z : V} (p : AdmissiblePath z) (t : ℝ) :
    p.eval t = z + t • p.e t := rfl

/-- Full Taylor coefficient sequence of `z + t • p.e t`: `z` at index `0` and `p.series.coeff k`
at index `k + 1`. -/
def AdmissiblePath.fullCoeff {z : V} (p : AdmissiblePath z) : ℕ → V
  | 0 => z
  | k + 1 => p.series.coeff k

@[simp, grind =] theorem AdmissiblePath.fullCoeff_zero {z : V} (p : AdmissiblePath z) :
    p.fullCoeff 0 = z := rfl
@[simp, grind =] theorem AdmissiblePath.fullCoeff_succ {z : V} (p : AdmissiblePath z) (k : ℕ) :
    p.fullCoeff (k + 1) = p.series.coeff k := rfl

/-- An admissible path `z + t • e(t)` is linear when `e` is constant. -/
def AdmissiblePath.IsLinear {z : V} (p : AdmissiblePath z) : Prop := ∀ t : ℝ, p.e t = p.e 0
@[simp, grind =] theorem AdmissiblePath.isLinear_iff {z : V} (p : AdmissiblePath z) :
    p.IsLinear ↔ ∀ t : ℝ, p.e t = p.e 0 := Iff.rfl

/-- Constant-direction linear admissible path `t ↦ z + t • e₀`. -/
def AdmissiblePath.ofConst (z e₀ : V)
    (hu : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (z + t • e₀)) :
    AdmissiblePath z where
  e := fun _ ↦ e₀
  series := constFormalMultilinearSeries ℝ ℝ e₀
  hasFPowerSeriesAt := hasFPowerSeriesAt_const
  eventually_isUnit := hu

@[simp] theorem AdmissiblePath.ofConst_e (z e₀ : V)
    (hu : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (z + t • e₀)) (t : ℝ) :
    (AdmissiblePath.ofConst z e₀ hu).e t = e₀ := rfl
@[simp] theorem AdmissiblePath.ofConst_eval (z e₀ : V)
    (hu : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (z + t • e₀)) (t : ℝ) :
    (AdmissiblePath.ofConst z e₀ hu).eval t = z + t • e₀ := rfl
theorem AdmissiblePath.isLinear_ofConst (z e₀ : V)
    (hu : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (z + t • e₀)) :
    (AdmissiblePath.ofConst z e₀ hu).IsLinear := fun _ ↦ rfl

/-- Every admissible path to `z` converges to `z` as `t → 0⁺`. -/
theorem AdmissiblePath.tendsto_eval {z : V} (p : AdmissiblePath z) :
    Filter.Tendsto p.eval (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z) := by
  have he : Filter.Tendsto p.e (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (p.e 0)) :=
    p.hasFPowerSeriesAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  simpa [AdmissiblePath.eval_def] using tendsto_const_nhds.add (ht.smul he)

/-- Eventual invertibility of `p.eval t` as `t → 0⁺`. -/
theorem AdmissiblePath.eventually_isUnit_eval {z : V} (p : AdmissiblePath z) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (p.eval t) :=
  p.eventually_isUnit

/-- A good path to `z : V`: an admissible path `z + t • e(t)` whose inverse for small `t > 0` has
a simple-pole Laurent expansion `t⁻¹ • cInv + c(t)` with `c` analytic at `0`. -/
structure GoodPath (z : V) extends AdmissiblePath z where
  /-- Principal polar residue `c_{-1}` of the inverse path. -/
  cInv : V
  /-- Analytic regular part `c(t)` of the inverse path. -/
  c : ℝ → V
  /-- Power series of `c` centered at `0`. -/
  cSeries : FormalMultilinearSeries ℝ ℝ V
  /-- Analyticity witness for `c` at `0`. -/
  c_hasFPowerSeriesAt : HasFPowerSeriesAt c cSeries 0
  /-- Right-inverse identity for small `t > 0`. -/
  mul_inv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (z + t • e t) * (t⁻¹ • cInv + c t) = 1
  /-- Left-inverse identity for small `t > 0`. -/
  inv_mul : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (t⁻¹ • cInv + c t) * (z + t • e t) = 1

/-- Smart constructor for `GoodPath` deriving eventual invertibility automatically from `mul_inv`
and `inv_mul`. -/
def GoodPath.mk' {z : V} (e : ℝ → V) (series : FormalMultilinearSeries ℝ ℝ V)
    (he : HasFPowerSeriesAt e series 0) (cInv : V) (c : ℝ → V)
    (cSeries : FormalMultilinearSeries ℝ ℝ V) (hc : HasFPowerSeriesAt c cSeries 0)
    (hmul_inv : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (z + t • e t) * (t⁻¹ • cInv + c t) = 1)
    (hinv_mul : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (t⁻¹ • cInv + c t) * (z + t • e t) = 1) :
    GoodPath z where
  e := e
  series := series
  hasFPowerSeriesAt := he
  eventually_isUnit := by
    filter_upwards [hmul_inv, hinv_mul] with t h1 h2
    exact ⟨⟨z + t • e t, t⁻¹ • cInv + c t, h1, h2⟩, rfl⟩
  cInv := cInv
  c := c
  cSeries := cSeries
  c_hasFPowerSeriesAt := hc
  mul_inv := hmul_inv
  inv_mul := hinv_mul

/-- Along a good path `g`, `Ring.inverse (g.eval t)` eventually agrees with `t⁻¹ • g.cInv + g.c t`
as `t → 0⁺`. -/
theorem GoodPath.inverse_eval {z : V} (g : GoodPath z) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Ring.inverse (g.eval t) = t⁻¹ • g.cInv + g.c t := by
  filter_upwards [g.mul_inv, g.inv_mul] with t h1 h2
  let u : Vˣ := ⟨g.eval t, t⁻¹ • g.cInv + g.c t, h1, h2⟩
  change Ring.inverse (u : V) = ↑u⁻¹
  exact Ring.inverse_unit u

/-- Every good path to `z` converges to `z` as `t → 0⁺`. -/
theorem GoodPath.tendsto_eval {z : V} (g : GoodPath z) :
    Filter.Tendsto g.eval (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z) :=
  g.toAdmissiblePath.tendsto_eval

/-- Set of all principal polar residues `c_{-1}` of good paths converging to `z`. -/
def frakCInv (z : V) : Set V :=
  {c : V | ∃ g : GoodPath z, g.cInv = c}

theorem frakCInv_def (z : V) : frakCInv z = {c : V | ∃ g : GoodPath z, g.cInv = c} := rfl

@[simp, grind =]
theorem mem_frakCInv_iff (z c : V) : c ∈ frakCInv z ↔ ∃ g : GoodPath z, g.cInv = c := Iff.rfl

end NormedAlgebra

section Annihilators

variable {V : Type*} [NormedRing V]

/-- Set of elements `a : V` satisfying the two-sided annihilator relation `z * a * c = 0`. -/
def frakSC (c z : V) : Set V :=
  {a : V | z * a * c = 0}

theorem frakSC_def (c z : V) : frakSC c z = {a : V | z * a * c = 0} := rfl

@[simp, grind =]
theorem mem_frakSC_iff (c z a : V) : a ∈ frakSC c z ↔ z * a * c = 0 := Iff.rfl

/-- Dual annihilator set `{a : V | c * a * z = 0}`. -/
def frakSCDual (c z : V) : Set V :=
  {a : V | c * a * z = 0}

theorem frakSCDual_def (c z : V) : frakSCDual c z = {a : V | c * a * z = 0} := rfl

@[simp, grind =]
theorem mem_frakSCDual_iff (c z a : V) : a ∈ frakSCDual c z ↔ c * a * z = 0 := Iff.rfl

end Annihilators

/-! ### Dual Similarity Functionals and Modified Annihilators -/

section DualFunctionals

variable {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Dual asymptotic local infimum of `‖φ (u⁻¹ * a * u)‖₊` over units `u` within distance `r → 0⁺`
of `z`. -/
def frakNCupModDual (φ : V →L[ℂ] X) (a z : V) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦ ⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖φ (↑u⁻¹ * a * ↑u)‖₊ : ℝ≥0∞))
    (nhdsWithin 0 (Set.Ioi 0))

theorem frakNCupModDual_def (φ : V →L[ℂ] X) (a z : V) :
    frakNCupModDual φ a z = Filter.limsup
      (fun r : ℝ ↦ ⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < r), (‖φ (↑u⁻¹ * a * ↑u)‖₊ : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) := rfl

/-- Characterization of finiteness of `frakNCupModDual φ a z` by existence of uniformly bounded
dual unit conjugates in every ball around `z`. -/
theorem frakNCupModDual_lt_top_iff (φ : V →L[ℂ] X) (a z : V) :
    frakNCupModDual φ a z < ⊤ ↔
      ∃ M : ℝ≥0, ∀ r > 0, ∃ u : Vˣ, ‖(u : V) - z‖ < r ∧ ‖φ (↑u⁻¹ * a * ↑u)‖₊ ≤ M := by
  rw [frakNCupModDual_def, limsup_lt_top_iff]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hM
    refine ⟨M + 1, fun r hr ↦ ?_⟩
    let s : ℝ := min r (δ / 2)
    have hs_pos : 0 < s := lt_min hr (half_pos hδ)
    have hs_lt : s < δ := (min_le_right r (δ / 2)).trans_lt (half_lt_self hδ)
    have hle : (⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < s), (‖φ (↑u⁻¹ * a * ↑u)‖₊ : ℝ≥0∞)) ≤ M :=
      hsub (mem_ball_zero_inter_Ioi hs_pos hs_lt)
    have hlt :
        (⨅ (u : Vˣ) (_ : ‖(u : V) - z‖ < s), (‖φ (↑u⁻¹ * a * ↑u)‖₊ : ℝ≥0∞)) <
          ((M + 1 : ℝ≥0) : ℝ≥0∞) :=
      hle.trans_lt (by exact_mod_cast lt_add_one M)
    simp only [iInf_lt_iff] at hlt
    obtain ⟨u, hu, hnorm⟩ := hlt
    exact ⟨u, hu.trans_le (min_le_left r (δ / 2)), (ENNReal.coe_lt_coe.mp hnorm).le⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨u, hu, hnorm⟩ := hM r hr
    exact iInf₂_le_of_le u hu (ENNReal.coe_le_coe.mpr hnorm)

/-- Unmodified dual asymptotic local infimum functional `frakNCupModDual (.id ℂ V) a z`. -/
def frakNCupDual (a z : V) : ℝ≥0∞ :=
  frakNCupModDual (.id ℂ V) a z

theorem frakNCupDual_def (a z : V) : frakNCupDual a z = frakNCupModDual (.id ℂ V) a z := rfl

@[simp]
theorem frakNCupModDual_id (a z : V) : frakNCupModDual (.id ℂ V) a z = frakNCupDual a z := rfl

/-- Characterization of finiteness of `frakNCupDual a z`. -/
theorem frakNCupDual_lt_top_iff (a z : V) :
    frakNCupDual a z < ⊤ ↔
      ∃ M : ℝ≥0, ∀ r > 0, ∃ u : Vˣ, ‖(u : V) - z‖ < r ∧ ‖(↑u⁻¹ : V) * a * ↑u‖₊ ≤ M :=
  frakNCupModDual_lt_top_iff (.id ℂ V) a z

/-- Set of elements `a : V` with finite modified dual infimum `frakNCupModDual φ a z < ⊤`. -/
def frakSCupModDual (φ : V →L[ℂ] X) (z : V) : Set V :=
  {a : V | frakNCupModDual φ a z < ⊤}

theorem frakSCupModDual_def (φ : V →L[ℂ] X) (z : V) :
    frakSCupModDual φ z = {a : V | frakNCupModDual φ a z < ⊤} := rfl

@[simp, grind =]
theorem mem_frakSCupModDual_iff (φ : V →L[ℂ] X) (z a : V) :
    a ∈ frakSCupModDual φ z ↔ frakNCupModDual φ a z < ⊤ := Iff.rfl

/-- Unmodified dual inf-boundedness set `frakSCupModDual (.id ℂ V) z`. -/
def frakSCupDual (z : V) : Set V :=
  frakSCupModDual (.id ℂ V) z

theorem frakSCupDual_def (z : V) : frakSCupDual z = frakSCupModDual (.id ℂ V) z := rfl

@[simp]
theorem frakSCupModDual_id (z : V) : frakSCupModDual (.id ℂ V) z = frakSCupDual z := rfl

@[simp, grind =]
theorem mem_frakSCupDual_iff (z a : V) : a ∈ frakSCupDual z ↔ frakNCupDual a z < ⊤ := Iff.rfl

/-- Modified annihilator set `{a : V | φ (z * a * c) = 0}`. -/
def frakSCMod (φ : V →L[ℂ] X) (c z : V) : Set V :=
  {a : V | φ (z * a * c) = 0}

theorem frakSCMod_def (φ : V →L[ℂ] X) (c z : V) :
    frakSCMod φ c z = {a : V | φ (z * a * c) = 0} := rfl

@[simp, grind =]
theorem mem_frakSCMod_iff (φ : V →L[ℂ] X) (c z a : V) :
    a ∈ frakSCMod φ c z ↔ φ (z * a * c) = 0 := Iff.rfl

@[simp]
theorem frakSCMod_id (c z : V) : frakSCMod (.id ℂ V) c z = frakSC c z := rfl

/-- Modified dual annihilator set `{a : V | φ (c * a * z) = 0}`. -/
def frakSCModDual (φ : V →L[ℂ] X) (c z : V) : Set V :=
  {a : V | φ (c * a * z) = 0}

theorem frakSCModDual_def (φ : V →L[ℂ] X) (c z : V) :
    frakSCModDual φ c z = {a : V | φ (c * a * z) = 0} := rfl

@[simp, grind =]
theorem mem_frakSCModDual_iff (φ : V →L[ℂ] X) (c z a : V) :
    a ∈ frakSCModDual φ c z ↔ φ (c * a * z) = 0 := Iff.rfl

@[simp]
theorem frakSCModDual_id (c z : V) : frakSCModDual (.id ℂ V) c z = frakSCDual c z := rfl

end DualFunctionals

/-! ### Operator-Level Kernel/Image Invariance and Generalized Index Zero -/

section Operators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Set of bounded operators on `X` leaving `ker Z` invariant. -/
def frakSKer (Z : X →L[ℂ] X) : Set (X →L[ℂ] X) :=
  {A : X →L[ℂ] X |
    Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X))}

theorem frakSKer_def (Z : X →L[ℂ] X) :
    frakSKer Z =
      {A : X →L[ℂ] X |
        Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X))} := rfl

@[simp, grind =]
theorem mem_frakSKer_iff (Z A : X →L[ℂ] X) :
    A ∈ frakSKer Z ↔
      Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X)) := Iff.rfl

/-- Set of bounded operators on `X` leaving `range Z` invariant. -/
def frakSImg (Z : X →L[ℂ] X) : Set (X →L[ℂ] X) :=
  {A : X →L[ℂ] X |
    Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X))}

theorem frakSImg_def (Z : X →L[ℂ] X) :
    frakSImg Z =
      {A : X →L[ℂ] X |
        Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X))} := rfl

@[simp, grind =]
theorem mem_frakSImg_iff (Z A : X →L[ℂ] X) :
    A ∈ frakSImg Z ↔
      Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X)) := Iff.rfl

/-- Set of bounded operators `C` on `X` whose range equals `ker Z` and whose kernel equals
`range Z`. -/
def frakCPrime (Z : X →L[ℂ] X) : Set (X →L[ℂ] X) :=
  {C : X →L[ℂ] X |
    LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) ∧
      LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X)}

theorem frakCPrime_def (Z : X →L[ℂ] X) :
    frakCPrime Z =
      {C : X →L[ℂ] X |
        LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) ∧
          LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X)} := rfl

@[simp, grind =]
theorem mem_frakCPrime_iff (Z C : X →L[ℂ] X) :
    C ∈ frakCPrime Z ↔
      LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) ∧
        LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X) := Iff.rfl

/-- A bounded linear operator `Z : X →L[ℂ] X` has generalized index zero when `ker Z` is
continuously linearly isomorphic to the cokernel `X ⧸ range Z`. -/
def IsGenIndexZero (Z : X →L[ℂ] X) : Prop :=
  Nonempty (LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)))

theorem isGenIndexZero_def (Z : X →L[ℂ] X) :
    IsGenIndexZero Z =
      Nonempty (LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) := rfl

@[simp, grind =]
theorem isGenIndexZero_iff (Z : X →L[ℂ] X) :
    IsGenIndexZero Z ↔
      Nonempty (LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :=
  Iff.rfl

end Operators

end

end Papers.arxiv_2410_19161
