module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.MajorizationPolytope
public import Papers.arxiv_2412_01805.SpinMultiplicities

import PaperLib.Analysis.Convex.ArrangementOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Stability Conditions, Valid Lineups, and Spectral Polytope V-Representation

Formalization of Sections 3.1–3.3 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stability and valid lineups**: `SatisfiesStability` (`w-spin-v5quantum.tex:362`,
   Eqs. (26)–(28)), `IsEnforcedBy`, `IsValidLineup`, poset monotonicity `respects_le`,
   and the stability multiplicity theorem
   `IsValidLineup.unpairedCount_eq_and_spinMultiplicity_eq_one` proving `m_i = 1` for every entry
   of a valid length-`r` lineup under stability.
2. **Vertex representation `spectralPolytopeVRep`**: `lineupVertex` (`Eq. (31)`,
   `w-spin-v5quantum.tex:422`), antitonicity for nonnegative antitone weights, `generatingVertices`,
   and the permutohedral convex hull `spectralPolytopeVRep` (`Eq. (32)`,
   `w-spin-v5quantum.tex:427`).
3. **Chamber supremum and duality**: base-3 tie-breaking perturbation
   `exists_validLineup_dot_eq_top_sum`, exact chamber-supremum formula
   `sup_spectralPolytopeVRep_eq_top_sum`, dual support characterization
   `mem_spectralPolytopeVRep_iff_antitone_support`, and majorization inclusion
   `spectralPolytopeVRep_subset_of_majorizedBy` (with exact iff for `r = 2`).

## Main declarations

* `Papers.arxiv_2412_01805.SatisfiesStability`: stability inequalities for `(N, twoS, d, r)`.
* `Papers.arxiv_2412_01805.IsEnforcedBy`, `Papers.arxiv_2412_01805.IsValidLineup`,
  `Papers.arxiv_2412_01805.IsValidLineup.respects_le`.
* `Papers.arxiv_2412_01805.IsValidLineup.unpairedCount_eq_and_spinMultiplicity_eq_one`: under
  stability, every entry of a valid lineup has `unpairedCount = twoS` and `spinMultiplicity = 1`.
* `Papers.arxiv_2412_01805.lineupVertex`, `Papers.arxiv_2412_01805.generatingVertices`,
  `Papers.arxiv_2412_01805.spectralPolytopeVRep`: generating vertices and V-representation.
* `Papers.arxiv_2412_01805.sup_spectralPolytopeVRep_eq_top_sum`,
  `Papers.arxiv_2412_01805.mem_spectralPolytopeVRep_iff_antitone_support`: chamber supremum and
  antitone support characterization.
* `Papers.arxiv_2412_01805.spectralPolytopeVRep_subset_of_majorizedBy`,
  `Papers.arxiv_2412_01805.spectralPolytopeVRep_subset_iff_majorizedBy_two`: inclusion under
  weight majorization (`w' ≺ w`).

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 3.1
  (`w-spin-v5quantum.tex:362`, Eqs. (26)–(28)), Section 3.2, Section 3.3, and Section 4.2
  (`\Sigma(w') ⊆ \Sigma(w)` under `w' ≺ w`).

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function

section LineupsAndPolytope

/-- The three stability conditions for rank `r ≥ 1` and `(N, twoS, d)`, ensuring
`(N + twoS)/2 + (r - 1) ≤ d`, `r - 1 ≤ (N - twoS)/2`, and `r - 1 ≤ twoS`. -/
def SatisfiesStability (N twoS d r : ℕ) : Prop :=
  1 ≤ r ∧ twoS ≤ N ∧ Even (N - twoS) ∧
    (N + twoS) / 2 + (r - 1) ≤ d ∧ r - 1 ≤ (N - twoS) / 2 ∧ r - 1 ≤ twoS

/-- Definitional expansion of `SatisfiesStability`. -/
theorem satisfiesStability_def (N twoS d r : ℕ) :
    SatisfiesStability N twoS d r ↔
      1 ≤ r ∧ twoS ≤ N ∧ Even (N - twoS) ∧
        (N + twoS) / 2 + (r - 1) ≤ d ∧ r - 1 ≤ (N - twoS) / 2 ∧ r - 1 ≤ twoS := by
  rw [SatisfiesStability]

/-- Under `SatisfiesStability`, `(N + twoS) / 2 ≤ d` holds. -/
theorem SatisfiesStability.highestWeight_le_d {N twoS d r : ℕ}
    (h : SatisfiesStability N twoS d r) : (N + twoS) / 2 ≤ d := by
  rw [satisfiesStability_def] at h
  have := h.2.2.2.1
  omega

/-- For `r ≥ 2`, `SatisfiesStability` is equivalent to the difference form
`r - 1 ≤ d - (N + twoS) / 2`. -/
theorem satisfiesStability_iff_sub {N twoS d r : ℕ} (hr : 2 ≤ r) :
    SatisfiesStability N twoS d r ↔
      twoS ≤ N ∧ Even (N - twoS) ∧
        r - 1 ≤ d - (N + twoS) / 2 ∧ r - 1 ≤ (N - twoS) / 2 ∧ r - 1 ≤ twoS := by
  rw [satisfiesStability_def]
  exact ⟨fun ⟨_, h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, by omega, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨by omega, h1, h2, by omega, h4, h5⟩⟩

/-- A fundamental-chamber functional `η : Fin d → ℝ` enforces a lineup
`l : Fin r → SpinConfigState N twoS d` if `l` is injective, `η` is antitone, `η` strictly orders
distinct configurations appearing in `l`, and every configuration state outside `Set.range l`
with a different underlying configuration scores strictly below every entry of `l`. -/
def IsEnforcedBy {N twoS d r : ℕ} (l : Fin r → SpinConfigState N twoS d) (η : Fin d → ℝ) : Prop :=
  Function.Injective l ∧ Antitone η ∧
    (∀ a b : Fin r, a < b → (l a).1.1 ≠ (l b).1.1 →
      ∑ i : Fin d, η i * (l b).1.1.occVec i < ∑ i : Fin d, η i * (l a).1.1.occVec i) ∧
    (∀ a : Fin r, ∀ s : SpinConfigState N twoS d,
      s ∉ Set.range l → s.1.1 ≠ (l a).1.1 →
        ∑ i : Fin d, η i * s.1.1.occVec i < ∑ i : Fin d, η i * (l a).1.1.occVec i)

/-- Definitional expansion of `IsEnforcedBy`. -/
theorem isEnforcedBy_def {N twoS d r : ℕ} (l : Fin r → SpinConfigState N twoS d)
    (η : Fin d → ℝ) :
    IsEnforcedBy l η ↔
      Function.Injective l ∧ Antitone η ∧
        (∀ a b : Fin r, a < b → (l a).1.1 ≠ (l b).1.1 →
          ∑ i : Fin d, η i * (l b).1.1.occVec i < ∑ i : Fin d, η i * (l a).1.1.occVec i) ∧
        (∀ a : Fin r, ∀ s : SpinConfigState N twoS d,
          s ∉ Set.range l → s.1.1 ≠ (l a).1.1 →
            ∑ i : Fin d, η i * s.1.1.occVec i < ∑ i : Fin d, η i * (l a).1.1.occVec i) := by
  rw [IsEnforcedBy]

/-- A lineup `l : Fin r → SpinConfigState N twoS d` is valid if it is enforced by some
fundamental-chamber functional `η`. -/
def IsValidLineup {N twoS d r : ℕ} (l : Fin r → SpinConfigState N twoS d) : Prop :=
  ∃ η : Fin d → ℝ, IsEnforcedBy l η

/-- Definitional expansion of `IsValidLineup`. -/
theorem isValidLineup_def {N twoS d r : ℕ} (l : Fin r → SpinConfigState N twoS d) :
    IsValidLineup l ↔ ∃ η : Fin d → ℝ, IsEnforcedBy l η := by rw [IsValidLineup]

/-- Every valid lineup is injective. -/
theorem IsValidLineup.injective {N twoS d r : ℕ} {l : Fin r → SpinConfigState N twoS d}
    (hl : IsValidLineup l) : Function.Injective l := by
  rw [isValidLineup_def] at hl
  obtain ⟨_, hinj, _⟩ := hl
  exact hinj

/-- **Poset compatibility of valid lineups**: if `s₁.1.1 < s₂.1.1` in the configuration poset and
`l b = s₂`, then `s₁` must appear strictly before `b` in `l`. -/
theorem IsValidLineup.respects_le {N twoS d r : ℕ} {l : Fin r → SpinConfigState N twoS d}
    (hl : IsValidLineup l) {s₁ s₂ : SpinConfigState N twoS d} (hlt : s₁.1.1 < s₂.1.1)
    {b : Fin r} (hb : l b = s₂) : ∃ a : Fin r, a < b ∧ l a = s₁ := by
  rw [isValidLineup_def] at hl
  obtain ⟨η, _, hη, hord, hcompl⟩ := hl
  have hscore := sum_occVec_mul_le_of_le_of_antitone hlt.le hη
  have hs1 : s₁ ∈ Set.range l := by
    by_contra hnot
    have hstrict := hcompl b s₁ hnot (by rw [hb]; exact hlt.ne)
    rw [hb] at hstrict
    linarith
  obtain ⟨a, ha⟩ := hs1
  refine ⟨a, ?_, ha⟩
  by_contra hba
  rcases eq_or_lt_of_le (not_lt.mp hba) with rfl | hblta
  · exact hlt.ne (by rw [← ha, ← hb])
  · have hstrict := hord b a hblta (by rw [ha, hb]; exact hlt.ne')
    rw [ha, hb] at hstrict
    linarith

/-- **Stability multiplicity theorem (`w-spin-v5quantum.tex:400`)**: under
`SatisfiesStability N twoS d r`, every configuration appearing in a valid length-`r` lineup has
exact unpaired count `twoS` and spin multiplicity `spinMultiplicity twoS = 1`. -/
theorem IsValidLineup.unpairedCount_eq_and_spinMultiplicity_eq_one {N twoS d r : ℕ}
    (hstab : SatisfiesStability N twoS d r) {l : Fin r → SpinConfigState N twoS d}
    (hl : IsValidLineup l) (b : Fin r) :
    (l b).1.1.unpairedCount = twoS ∧ spinMultiplicity twoS (l b).1.1 = 1 := by
  obtain ⟨_, hle, heven, hd, _, htwoS⟩ := (satisfiesStability_def _ _ _ _).mp hstab
  have hc_valid := (l b).1.2
  have hc_ge : twoS ≤ (l b).1.1.unpairedCount :=
    ((OrbitalConfig.isSpinValid_def twoS _).mp hc_valid).1
  have hu : (l b).1.1.unpairedCount = twoS := by
    by_contra hne
    have hgt : twoS < (l b).1.1.unpairedCount := lt_of_le_of_ne hc_ge (Ne.symm hne)
    obtain ⟨f, hf_inj, hf_prop⟩ :=
      exists_spinValid_lt_of_unpairedCount_gt hle heven hd htwoS hc_valid hgt
    let s : Fin r → SpinConfigState N twoS d := fun m ↦
      ⟨f m, ⟨0, by rw [(hf_prop m).2.2]; exact Nat.one_pos⟩⟩
    have hpre : ∀ m : Fin r, ∃ a : Fin r, a < b ∧ l a = s m := fun m ↦
      hl.respects_le (s₁ := s m) (s₂ := l b) (hf_prop m).1 rfl
    choose a ha_lt ha_eq using hpre
    have ha_inj : Function.Injective a := fun m₁ m₂ heq ↦ by
      have hs : s m₁ = s m₂ := (ha_eq m₁).symm.trans (congrArg l heq |>.trans (ha_eq m₂))
      exact hf_inj (congrArg Sigma.fst hs)
    have hsub : Finset.univ.image a ⊆ Finset.Iio b := fun x hx ↦ by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Iio.mpr (ha_lt m)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin, Fin.card_Iio] at hcard
    have hb_lt : b.1 < r := b.2
    omega
  refine ⟨hu, ?_⟩
  rw [spinMultiplicity_eq_choose_sub hc_valid, hu, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Generating vertex `v_l = ∑ J, w_J • occVec (l J)` associated to a lineup `l`. -/
def lineupVertex {N twoS d r : ℕ} (w : Fin r → ℝ) (l : Fin r → SpinConfigState N twoS d) :
    Fin d → ℝ :=
  ∑ J : Fin r, w J • (l J).1.1.occVec

/-- Definitional expansion of `lineupVertex`. -/
theorem lineupVertex_def {N twoS d r : ℕ} (w : Fin r → ℝ)
    (l : Fin r → SpinConfigState N twoS d) :
    lineupVertex w l = ∑ J : Fin r, w J • (l J).1.1.occVec := by rw [lineupVertex]

/-- Coordinate evaluation of `lineupVertex`. -/
@[simp, grind =]
theorem lineupVertex_apply {N twoS d r : ℕ} (w : Fin r → ℝ)
    (l : Fin r → SpinConfigState N twoS d) (i : Fin d) :
    lineupVertex w l i = ∑ J : Fin r, w J * (l J).1.1.occVec i := by
  rw [lineupVertex_def]
  simp

/-- Linear-functional pairing identity for `lineupVertex`. -/
theorem sum_mul_lineupVertex {N twoS d r : ℕ} (η : Fin d → ℝ) (w : Fin r → ℝ)
    (l : Fin r → SpinConfigState N twoS d) :
    ∑ i : Fin d, η i * lineupVertex w l i =
      ∑ J : Fin r, w J * ∑ i : Fin d, η i * (l J).1.1.occVec i := by
  simp only [lineupVertex_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private def swapSpinState {N twoS d : ℕ} (i j : Fin d)
    (s : SpinConfigState N twoS d) : SpinConfigState N twoS d :=
  ⟨⟨s.1.1.swapOcc i j, by
      have hv := s.1.2
      rwa [OrbitalConfig.isSpinValid_def, OrbitalConfig.swapOcc_unpairedCount]⟩,
    Fin.cast (by simp [spinMultiplicity_def, OrbitalConfig.isSpinValid_def,
      OrbitalConfig.swapOcc_unpairedCount]) s.2⟩

private lemma swapSpinState_swapSpinState {N twoS d : ℕ} (i j : Fin d)
    (s : SpinConfigState N twoS d) : swapSpinState i j (swapSpinState i j s) = s := by
  rcases s with ⟨⟨c, hc⟩, m⟩
  have hcfg : (swapSpinState i j (swapSpinState i j ⟨⟨c, hc⟩, m⟩)).1.1 = c :=
    c.swapOcc_swapOcc i j
  have hcard : spinMultiplicity twoS (swapSpinState i j (swapSpinState i j ⟨⟨c, hc⟩, m⟩)).1.1 =
      spinMultiplicity twoS c := congrArg (spinMultiplicity twoS) hcfg
  refine Sigma.ext (Subtype.ext hcfg) ((Fin.heq_ext_iff hcard).mpr ?_)
  rfl

/-- Every valid lineup with nonnegative antitone weights produces an antitone `lineupVertex`. -/
theorem lineupVertex_antitone {N twoS d r : ℕ} {w : Fin r → ℝ} (hw : Antitone w)
    (hw0 : ∀ J : Fin r, 0 ≤ w J) {l : Fin r → SpinConfigState N twoS d}
    (hl : IsValidLineup l) : Antitone (lineupVertex w l) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · exact le_rfl
  let τ : SpinConfigState N twoS d → SpinConfigState N twoS d := swapSpinState i j
  let diff : SpinConfigState N twoS d → ℝ := fun s ↦ s.1.1.occVec i - s.1.1.occVec j
  let coeff : SpinConfigState N twoS d → ℝ := fun s ↦ ∑ a : Fin r, if l a = s then w a else 0
  have hdiff_τ : ∀ s, diff (τ s) = -diff s := fun s ↦ by
    simp only [diff, τ, swapSpinState, OrbitalConfig.occVec_apply, OrbitalConfig.swapOcc_occ,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hcoeff_nonneg : ∀ s, 0 ≤ coeff s := fun s ↦
    Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hw0 a; exact le_rfl]
  have hcoeff_eq : ∀ {a : Fin r}, coeff (l a) = w a := fun {a} ↦ by
    simp only [coeff]
    rw [Finset.sum_eq_single a
      (fun b _ hba ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hl.injective h) hba)
      (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hsum_eq : lineupVertex w l i - lineupVertex w l j = ∑ s, coeff s * diff s := by
    simp only [lineupVertex_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    calc ∑ a : Fin r, w a * diff (l a)
        = ∑ a : Fin r, ∑ s : SpinConfigState N twoS d, (if l a = s then w a else 0) * diff s :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_eq_single (l a)
              (fun s _ hs ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hs), zero_mul])
              (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      _ = ∑ s, coeff s * diff s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ by simp [coeff, Finset.sum_mul]
  have hτ : ∑ s, coeff (τ s) * diff (τ s) = ∑ s, coeff s * diff s :=
    Fintype.sum_bijective τ ⟨fun _ _ h ↦ by
        have h' := congrArg τ h
        simp only [τ, swapSpinState_swapSpinState] at h'
        exact h',
      fun s ↦ ⟨τ s, swapSpinState_swapSpinState i j s⟩⟩ _ _ fun _ ↦ rfl
  have hdouble : 2 * ∑ s, coeff s * diff s = ∑ s, (coeff s - coeff (τ s)) * diff s := by
    calc 2 * ∑ s, coeff s * diff s
        = ∑ s, coeff s * diff s + ∑ s, coeff (τ s) * diff (τ s) := by linarith [hτ]
      _ = ∑ s, (coeff s - coeff (τ s)) * diff s := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by simp only [hdiff_τ]; ring
  have hnonneg : 0 ≤ ∑ s, (coeff s - coeff (τ s)) * diff s := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    rcases lt_trichotomy (s.1.1.occ i) (s.1.1.occ j) with hlt | heq | hgt
    · have hdiff_neg : diff s < 0 := by
        simp only [diff, OrbitalConfig.occVec_apply]
        have : (s.1.1.occ i : ℝ) < s.1.1.occ j := Nat.cast_lt.mpr hlt
        linarith
      have hτlt : (τ s).1.1 < s.1.1 := OrbitalConfig.swapOcc_lt_of_occ_lt hij_lt hlt
      by_cases hs : s ∈ Set.range l
      · obtain ⟨b, hb⟩ := hs
        obtain ⟨a, hab, ha⟩ := hl.respects_le hτlt hb
        have hd : diff (l b) ≤ 0 := hb ▸ hdiff_neg.le
        rw [← ha, ← hb, hcoeff_eq, hcoeff_eq]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw hab.le)) hd
      · have hcs : coeff s = 0 :=
          Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hs
        rw [hcs]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hcoeff_nonneg (τ s)]) hdiff_neg.le
    · simp [diff, heq]
    · have hdiff_pos : 0 < diff s := by
        simp only [diff, OrbitalConfig.occVec_apply]
        have : (s.1.1.occ j : ℝ) < s.1.1.occ i := Nat.cast_lt.mpr hgt
        linarith
      have hτocc : (τ s).1.1.occ i < (τ s).1.1.occ j := by
        simp [τ, swapSpinState, OrbitalConfig.swapOcc_occ, hgt]
      have hs_lt_τ : s.1.1 < (τ s).1.1 := by
        have hlt' := OrbitalConfig.swapOcc_lt_of_occ_lt hij_lt hτocc
        have hswap : (τ s).1.1.swapOcc i j = s.1.1 := s.1.1.swapOcc_swapOcc i j
        rwa [hswap] at hlt'
      by_cases hτs : τ s ∈ Set.range l
      · obtain ⟨b, hb⟩ := hτs
        obtain ⟨a, hab, ha⟩ := hl.respects_le hs_lt_τ hb
        have hd : 0 ≤ diff s := hdiff_pos.le
        have hτl : τ s = l b := hb.symm
        have hττ : τ (τ s) = s := swapSpinState_swapSpinState i j s
        have hlb : τ (l b) = s := by rw [← hτl, hττ]
        have hcoeff_b : coeff (τ s) = w b := by rw [← hb, hcoeff_eq]
        have hcoeff_s : coeff s = w a := by rw [← ha, hcoeff_eq]
        rw [hcoeff_s, hcoeff_b]
        exact mul_nonneg (sub_nonneg.mpr (hw hab.le)) hd
      · have hcτs : coeff (τ s) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hτs
        rw [hcτs, sub_zero]
        exact mul_nonneg (hcoeff_nonneg s) hdiff_pos.le
  linarith

/-- Set of generating vertices `v_l` of `spectralPolytopeVRep` arising from valid lineups. -/
def generatingVertices (N twoS d r : ℕ) (w : Fin r → ℝ) : Set (Fin d → ℝ) :=
  { v | ∃ l : Fin r → SpinConfigState N twoS d, IsValidLineup l ∧ v = lineupVertex w l }

/-- Definitional expansion of `generatingVertices`. -/
theorem generatingVertices_def (N twoS d r : ℕ) (w : Fin r → ℝ) :
    generatingVertices N twoS d r w =
      { v | ∃ l : Fin r → SpinConfigState N twoS d, IsValidLineup l ∧ v = lineupVertex w l } := by
  rw [generatingVertices]

/-- `generatingVertices N twoS d r w` is finite. -/
theorem generatingVertices_finite (N twoS d r : ℕ) (w : Fin r → ℝ) :
    (generatingVertices N twoS d r w).Finite :=
  (Set.finite_univ.image (lineupVertex w)).subset fun _ ⟨l, _, hv⟩ ↦ ⟨l, Set.mem_univ _, hv.symm⟩

/-- Vertex representation of the spin-adapted spectral polytope `Σ_{N,S}(w)`, defined as the
permutohedral convex hull `Convex.permOrbitHull d (generatingVertices N twoS d r w)`. -/
def spectralPolytopeVRep (N twoS d r : ℕ) (w : Fin r → ℝ) : Set (Fin d → ℝ) :=
  Convex.permOrbitHull d (generatingVertices N twoS d r w)

/-- Definitional expansion of `spectralPolytopeVRep`. -/
theorem spectralPolytopeVRep_def (N twoS d r : ℕ) (w : Fin r → ℝ) :
    spectralPolytopeVRep N twoS d r w =
      Convex.permOrbitHull d (generatingVertices N twoS d r w) := by rw [spectralPolytopeVRep]

/-- `spectralPolytopeVRep N twoS d r w` is convex. -/
theorem spectralPolytopeVRep_convex (N twoS d r : ℕ) (w : Fin r → ℝ) :
    Convex ℝ (spectralPolytopeVRep N twoS d r w) :=
  Convex.convex_permOrbitHull d _

/-- `spectralPolytopeVRep N twoS d r w` is compact. -/
theorem spectralPolytopeVRep_isCompact (N twoS d r : ℕ) (w : Fin r → ℝ) :
    IsCompact (spectralPolytopeVRep N twoS d r w) :=
  Convex.isCompact_permOrbitHull (generatingVertices_finite N twoS d r w)

private lemma base3_nat_injective :
    ∀ {d : ℕ} {a b : Fin d → ℕ}, (∀ i, a i < 3) → (∀ i, b i < 3) →
      ∑ i : Fin d, 3 ^ i.1 * a i = ∑ i : Fin d, 3 ^ i.1 * b i → a = b
  | 0, a, b, _, _, _ => Subsingleton.elim a b
  | d + 1, a, b, ha, hb, heq => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hsucc_eq : ∀ f : Fin (d + 1) → ℕ,
        ∑ i : Fin d, 3 ^ i.succ.1 * f i.succ = 3 * ∑ i : Fin d, 3 ^ i.1 * f i.succ := fun f ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, one_mul, hsucc_eq] at heq
    have ha0 := ha 0
    have hb0 := hb 0
    have h0 : a 0 = b 0 := by omega
    have ih := base3_nat_injective (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (by omega)
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ih j

/-- Base-3 occupation sum `c ↦ ∑ i, 3^i * c.occVec i` is injective on `OrbitalConfig N d`. -/
theorem base3_sum_occ_injective {N d : ℕ} :
    Function.Injective (fun c : OrbitalConfig N d ↦ ∑ i : Fin d, (3 : ℝ) ^ i.1 * c.occVec i) := by
  intro c₁ c₂ heq
  apply OrbitalConfig.occ_injective
  have hcast : ((∑ i : Fin d, 3 ^ i.1 * c₁.occ i : ℕ) : ℝ) =
      ((∑ i : Fin d, 3 ^ i.1 * c₂.occ i : ℕ) : ℝ) := by
    simpa [OrbitalConfig.occVec_apply] using heq
  exact base3_nat_injective (fun i ↦ Nat.lt_of_le_of_lt (c₁.occ_le_two i) (by norm_num))
    (fun i ↦ Nat.lt_of_le_of_lt (c₂.occ_le_two i) (by norm_num)) (Nat.cast_injective hcast)

private lemma decSort_comp_injective_le {r D : ℕ} (hr : r ≤ D) (ι : Fin r → Fin D)
    (hι : Function.Injective ι) (x : Fin D → ℝ) (J : Fin r) :
    TauCeti.decSort (x ∘ ι) J ≤ TauCeti.decSort x ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  let S : Finset (Fin r) := Finset.Iic J
  let emb : Fin r ↪ Fin D := ⟨fun a ↦ ι (Tuple.sortDesc (x ∘ ι) a),
    hι.comp (Tuple.sortDesc (x ∘ ι)).injective⟩
  let T : Finset (Fin D) := S.map emb
  have hTcard : T.card = J.1 + 1 := by rw [Finset.card_map, Fin.card_Iic]
  let P : Finset (Fin D) := (Finset.univ.filter fun m : Fin D ↦ m.1 < J.1).map
    (Tuple.sortDesc x).toEmbedding
  have hPcard : P.card < T.card := by
    rw [Finset.card_map, hTcard]
    let embJ : Fin J.1 ↪ Fin D :=
      ⟨fun k ↦ ⟨k.1, by have := k.2; omega⟩,
        fun k₁ k₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv)⟩
    have hsub : (Finset.univ.filter fun m : Fin D ↦ m.1 < J.1) = Finset.univ.map embJ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hm ↦ ⟨⟨m.1, hm⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ by
        have hkv := congrArg Fin.val hk
        change k.1 = m.1 at hkv
        have := k.2
        omega⟩
    rw [hsub, Finset.card_map, Finset.card_fin]
    omega
  obtain ⟨k, hkT, hkP⟩ := Finset.exists_mem_notMem_of_card_lt_card hPcard
  obtain ⟨a, haS, rfl⟩ := Finset.mem_map.mp hkT
  have hle_k : TauCeti.decSort (x ∘ ι) J ≤ x (emb a) := by
    have hanti := TauCeti.decSort_antitone (x ∘ ι) (Finset.mem_Iic.mp haS)
    conv_rhs at hanti => rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hanti
  let m : Fin D := (Tuple.sortDesc x)⁻¹ (emb a)
  have hm_ge : J.1 ≤ m.1 := by
    by_contra hm_lt
    exact hkP (Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hm_lt⟩,
      by simp [m]⟩)
  have hxm : x (emb a) = TauCeti.decSort x m := by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    simp [m]
  exact hle_k.trans (hxm.le.trans (TauCeti.decSort_antitone x (by exact hm_ge)))

/-- **Chamber upper bound**: for any nonnegative antitone `w`, antitone `η`, enumeration
`e : Fin D ≃ SpinConfigState N twoS d` with `r ≤ D`, and injective `l`, the `η`-pairing of
`lineupVertex w l` is at most the `w`-weighted sum of the top `r` values of `η · occVec`. -/
theorem forall_injective_lineup_dot_le_top_sum {N twoS d r D : ℕ}
    (e : Fin D ≃ SpinConfigState N twoS d) (hr : r ≤ D) {w : Fin r → ℝ} (hw : Antitone w)
    (hw0 : ∀ J : Fin r, 0 ≤ w J) {η : Fin d → ℝ}
    {l : Fin r → SpinConfigState N twoS d} (hl : Function.Injective l) :
    ∑ i : Fin d, η i * lineupVertex w l i ≤
      ∑ J : Fin r, w J *
        TauCeti.decSort (fun k : Fin D ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i)
          ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  let x : Fin D → ℝ := fun k ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i
  let ι : Fin r → Fin D := fun J ↦ e.symm (l J)
  rw [sum_mul_lineupVertex]
  have hterm : ∑ J : Fin r, w J * ∑ i : Fin d, η i * (l J).1.1.occVec i =
      ∑ J : Fin r, w J * (x ∘ ι) J := Finset.sum_congr rfl fun J _ ↦ by simp [x, ι]
  rw [hterm]
  have hrearr :
      ∑ J : Fin r, w J * (x ∘ ι) J ≤ ∑ J : Fin r, w J * TauCeti.decSort (x ∘ ι) J := by
    have h := (TauCeti.arrangementLe_decSort_decSort_right w (x ∘ ι)).sum_mul_le
    rwa [TauCeti.decSort_eq_self_of_antitone hw] at h
  exact hrearr.trans (Finset.sum_le_sum fun J _ ↦
    mul_le_mul_of_nonneg_left (decSort_comp_injective_le hr ι (e.symm.injective.comp hl) x J)
      (hw0 J))

/-- **Chamber attainability**: given `e : Fin D ≃ SpinConfigState N twoS d` with `r ≤ D` and any
antitone `η : Fin d → ℝ`, a base-3 strict-antitone perturbation produces a valid lineup `l`
attaining the exact top-`r` sum. -/
theorem exists_validLineup_dot_eq_top_sum {N twoS d r D : ℕ}
    (e : Fin D ≃ SpinConfigState N twoS d) (hr : r ≤ D) (w : Fin r → ℝ)
    {η : Fin d → ℝ} (hη : Antitone η) :
    ∃ l : Fin r → SpinConfigState N twoS d, IsValidLineup l ∧
      ∑ i : Fin d, η i * lineupVertex w l i =
        ∑ J : Fin r, w J *
          TauCeti.decSort (fun k : Fin D ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i)
            ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  let score0 : OrbitalConfig N d → ℝ := fun c ↦ ∑ i : Fin d, η i * c.occVec i
  let tie : Fin d → ℝ := fun i ↦ -(3 : ℝ) ^ i.1
  have htie_strict : StrictAnti tie := fun i j hij ↦ by
    simp only [tie, neg_lt_neg_iff]
    exact pow_lt_pow_right₀ (by norm_num) hij
  let tieScore : OrbitalConfig N d → ℝ := fun c ↦ ∑ i : Fin d, tie i * c.occVec i
  have htie_inj : Function.Injective tieScore := fun c₁ c₂ h ↦ base3_sum_occ_injective (by
    have hneg : -(∑ i : Fin d, (3 : ℝ) ^ i.1 * c₁.occVec i) =
        -(∑ i : Fin d, (3 : ℝ) ^ i.1 * c₂.occVec i) := by
      simpa only [tieScore, tie, neg_mul, Finset.sum_neg_distrib] using h
    linarith)
  let M : ℝ := 2 * ∑ i : Fin d, (3 : ℝ) ^ i.1 * 2
  have htie_bound : ∀ c₁ c₂ : OrbitalConfig N d, |tieScore c₁ - tieScore c₂| ≤ M := by
    intro c₁ c₂
    have hnorm : ∀ c : OrbitalConfig N d, |tieScore c| ≤ ∑ i : Fin d, (3 : ℝ) ^ i.1 * 2 := fun c ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        have hneg : tie i ≤ 0 := by
          simp only [tie]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) i.1]
        rw [abs_mul, abs_of_nonpos hneg, abs_of_nonneg (c.occVec_nonneg i)]
        have hneg_tie : -tie i = (3 : ℝ) ^ i.1 := by simp [tie]
        rw [hneg_tie]
        exact mul_le_mul_of_nonneg_left (c.occVec_le_two i) (by positivity)
    calc |tieScore c₁ - tieScore c₂| ≤ |tieScore c₁| + |tieScore c₂| := abs_sub _ _
      _ ≤ M := by have := hnorm c₁; have := hnorm c₂; simp only [M]; linarith
  let gaps : Finset ℝ :=
    ((Finset.univ : Finset (OrbitalConfig N d × OrbitalConfig N d)).filter
      fun p ↦ score0 p.1 ≠ score0 p.2).image fun p ↦ |score0 p.1 - score0 p.2|
  obtain ⟨δ, hδpos, hδgap⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ c₁ c₂ : OrbitalConfig N d, score0 c₂ < score0 c₁ →
        δ * (M + 1) < score0 c₁ - score0 c₂ := by
    by_cases hne : gaps.Nonempty
    · let g := gaps.min' hne
      have hgpos : 0 < g := by
        obtain ⟨p, hp, hpg⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
        change 0 < gaps.min' hne
        rw [← hpg]
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
      have hM0 : 0 ≤ M := by
        dsimp only [M]
        positivity
      have hMpos : 0 < M + 1 := by linarith
      refine ⟨g / (2 * (M + 1)), by positivity, fun c₁ c₂ hlt ↦ ?_⟩
      have hgle : g ≤ score0 c₁ - score0 c₂ :=
        (Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨(c₁, c₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.ne'⟩, rfl⟩)).trans_eq
          (abs_of_pos (sub_pos.mpr hlt))
      calc (g / (2 * (M + 1))) * (M + 1) = g / 2 := by field_simp
        _ < g := by linarith
        _ ≤ score0 c₁ - score0 c₂ := hgle
    · refine ⟨1, zero_lt_one, fun c₁ c₂ hlt ↦ ?_⟩
      exact absurd ⟨|score0 c₁ - score0 c₂|, Finset.mem_image.mpr
        ⟨(c₁, c₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.ne'⟩, rfl⟩⟩ hne
  let η' : Fin d → ℝ := fun i ↦ η i + δ * tie i
  let score' : OrbitalConfig N d → ℝ := fun c ↦ ∑ i : Fin d, η' i * c.occVec i
  have hscore'_eq : ∀ c, score' c = score0 c + δ * tieScore c := fun c ↦ by
    simp only [score', η', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, score0,
      tieScore]
  have hscore'_lt : ∀ c₁ c₂, score0 c₂ < score0 c₁ → score' c₂ < score' c₁ := fun c₁ c₂ hlt ↦ by
    rw [hscore'_eq, hscore'_eq]
    have hdiff := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htie_bound c₂ c₁)) hδpos.le
    have hgap := hδgap c₁ c₂ hlt
    nlinarith
  have hscore'_inj : Function.Injective score' := fun c₁ c₂ heq ↦ by
    rcases lt_trichotomy (score0 c₁) (score0 c₂) with hlt | h0 | hgt
    · exact absurd heq (hscore'_lt c₂ c₁ hlt).ne
    · rw [hscore'_eq, hscore'_eq, h0] at heq
      exact htie_inj (mul_left_cancel₀ hδpos.ne' (by linarith))
    · exact absurd heq (hscore'_lt c₁ c₂ hgt).ne'
  let f' : Fin D → ℝ := fun k ↦ score' (e k).1.1
  let f0 : Fin D → ℝ := fun k ↦ score0 (e k).1.1
  let σ := Tuple.sortDesc f'
  let l : Fin r → SpinConfigState N twoS d := fun J ↦ e (σ ⟨J.1, lt_of_lt_of_le J.2 hr⟩)
  have hf'_anti : Antitone (f' ∘ σ) := Tuple.antitone_sortDesc f'
  have hvalid : IsValidLineup l := by
    refine ⟨η', fun J₁ J₂ h ↦ Fin.ext (by
        have := congrArg Fin.val (σ.injective (e.injective h)); dsimp at this; omega),
      hη.add (htie_strict.antitone.const_mul hδpos.le),
      fun a b hab hne ↦ lt_of_le_of_ne (hf'_anti (Fin.le_def.mpr hab.le))
        fun h ↦ hne (hscore'_inj h).symm,
      fun a s hs hne ↦ ?_⟩
    let k : Fin D := σ⁻¹ (e.symm s)
    have hk_ge : r ≤ k.1 := by
      by_contra hk_lt
      exact hs ⟨⟨k.1, not_le.mp hk_lt⟩, by simp [l, k]⟩
    have hle : score' s.1.1 ≤ score' (l a).1.1 := by
      simpa [f', l, k] using hf'_anti (show (⟨a.1, lt_of_lt_of_le a.2 hr⟩ : Fin D) ≤ k by
        simp only [Fin.le_def]; omega)
    exact lt_of_le_of_ne hle fun h ↦ hne (hscore'_inj h)
  have hf0_anti : Antitone (f0 ∘ σ) := fun k₁ k₂ hk ↦ by
    by_contra hnot
    exact (hf'_anti hk).not_gt (hscore'_lt _ _ (not_le.mp hnot))
  have hdec : TauCeti.decSort f0 = f0 ∘ σ := by
    rw [← TauCeti.decSort_comp_perm f0 σ, TauCeti.decSort_eq_self_of_antitone hf0_anti]
  refine ⟨l, hvalid, ?_⟩
  rw [sum_mul_lineupVertex, hdec]
  exact Finset.sum_congr rfl fun J _ ↦ by simp [f0, score0, l]

/-- If `r ≤ Fintype.card (SpinConfigState N twoS d)`, `generatingVertices` is nonempty. -/
theorem generatingVertices_nonempty {N twoS d r : ℕ}
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    (generatingVertices N twoS d r w).Nonempty := by
  let e := (Fintype.equivFin (SpinConfigState N twoS d)).symm
  obtain ⟨l, hl, _⟩ := exists_validLineup_dot_eq_top_sum e hr w (η := fun _ ↦ 0) antitone_const
  exact ⟨lineupVertex w l, l, hl, rfl⟩

private lemma generatingVertices_finset_antitone {N twoS d r : ℕ} {w : Fin r → ℝ}
    (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J) :
    ∀ v ∈ (generatingVertices_finite N twoS d r w).toFinset, Antitone v := fun v hv ↦ by
  rw [← Finset.mem_coe, Set.Finite.coe_toFinset] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  exact lineupVertex_antitone hw hw0 hl

/-- **Fundamental-chamber dual characterization of `spectralPolytopeVRep`** (lineup form). -/
theorem mem_spectralPolytopeVRep_iff_forall_validLineup_support {N twoS d r : ℕ}
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J) {x : Fin d → ℝ} :
    x ∈ spectralPolytopeVRep N twoS d r w ↔
      ∀ η : Fin d → ℝ, Antitone η →
        ∃ l : Fin r → SpinConfigState N twoS d, IsValidLineup l ∧
          ∑ i : Fin d, η i * TauCeti.decSort x i ≤ ∑ i : Fin d, η i * lineupVertex w l i := by
  let V := (generatingVertices_finite N twoS d r w).toFinset
  have hVcoe : (V : Set (Fin d → ℝ)) = generatingVertices N twoS d r w := Set.Finite.coe_toFinset _
  rw [spectralPolytopeVRep_def, ← hVcoe,
    Convex.mem_permOrbitHull_iff_antitone_support (generatingVertices_finset_antitone hw hw0)]
  refine forall₂_congr fun η _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hle⟩
    rw [← Finset.mem_coe, hVcoe] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    exact ⟨l, hl, hle⟩
  · rintro ⟨l, hl, hle⟩
    refine ⟨lineupVertex w l, ?_, hle⟩
    rw [← Finset.mem_coe, hVcoe]
    exact ⟨l, hl, rfl⟩

/-- **Chamber-supremum theorem**: for nonnegative antitone `w`, antitone `η`, and
`e : Fin D ≃ SpinConfigState N twoS d` with `r ≤ D`, the maximum of `∑ i, η i * x i` over
`spectralPolytopeVRep N twoS d r w` equals the `w`-weighted sum of the top `r` values of
`η · occVec`. -/
theorem sup_spectralPolytopeVRep_eq_top_sum {N twoS d r D : ℕ}
    (e : Fin D ≃ SpinConfigState N twoS d) (hr : r ≤ D) {w : Fin r → ℝ} (hw : Antitone w)
    (hw0 : ∀ J : Fin r, 0 ≤ w J) {η : Fin d → ℝ} (hη : Antitone η) :
    sSup ((fun x : Fin d → ℝ ↦ ∑ i : Fin d, η i * x i) '' spectralPolytopeVRep N twoS d r w) =
      ∑ J : Fin r, w J *
        TauCeti.decSort (fun k : Fin D ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i)
          ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  obtain ⟨l₀, hl₀, hAtt⟩ := exists_validLineup_dot_eq_top_sum e hr w hη
  have hv₀ : lineupVertex w l₀ ∈ spectralPolytopeVRep N twoS d r w :=
    Convex.subset_permOrbitHull _ ⟨l₀, hl₀, rfl⟩
  have hle_all : ∀ x ∈ spectralPolytopeVRep N twoS d r w,
      ∑ i : Fin d, η i * x i ≤ ∑ J : Fin r, w J *
        TauCeti.decSort (fun k : Fin D ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i)
          ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
    intro x hx
    obtain ⟨l, hl, hvle⟩ :=
      (mem_spectralPolytopeVRep_iff_forall_validLineup_support hw hw0).mp hx η hη
    have hleft : ∑ i : Fin d, η i * x i ≤ ∑ i : Fin d, η i * TauCeti.decSort x i := by
      have h := (TauCeti.arrangementLe_decSort_decSort_right η x).sum_mul_le
      rwa [TauCeti.decSort_eq_self_of_antitone hη] at h
    exact hleft.trans (hvle.trans (forall_injective_lineup_dot_le_top_sum e hr hw hw0 hl.injective))
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨lineupVertex w l₀, hv₀, rfl⟩⟩ fun _ ⟨x, hx, hfx⟩ ↦ by
      rw [← hfx]
      exact hle_all x hx
  · exact le_csSup ⟨_, fun _ ⟨x, hx, hfx⟩ ↦ by
      rw [← hfx]
      exact hle_all x hx⟩ ⟨lineupVertex w l₀, hv₀, hAtt⟩

/-- **Fundamental-chamber dual characterization of `spectralPolytopeVRep`** (top-`r` sum form). -/
theorem mem_spectralPolytopeVRep_iff_antitone_support {N twoS d r D : ℕ}
    (e : Fin D ≃ SpinConfigState N twoS d) (hr : r ≤ D) {w : Fin r → ℝ} (hw : Antitone w)
    (hw0 : ∀ J : Fin r, 0 ≤ w J) {x : Fin d → ℝ} :
    x ∈ spectralPolytopeVRep N twoS d r w ↔
      ∀ η : Fin d → ℝ, Antitone η →
        ∑ i : Fin d, η i * TauCeti.decSort x i ≤
          ∑ J : Fin r, w J *
            TauCeti.decSort (fun k : Fin D ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i)
              ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  rw [mem_spectralPolytopeVRep_iff_forall_validLineup_support hw hw0]
  refine forall₂_congr fun η hη ↦ ⟨fun ⟨l, hl, hle⟩ ↦
      hle.trans (forall_injective_lineup_dot_le_top_sum e hr hw hw0 hl.injective),
    fun h ↦ let ⟨l, hl, heq⟩ := exists_validLineup_dot_eq_top_sum e hr w hη
      ⟨l, hl, h.trans_eq heq.symm⟩⟩

/-- **Weight-majorization inclusion (`w' ≺ w → Σ(w') ⊆ Σ(w)`)**: if `w', w : Fin r → ℝ` are
nonnegative, antitone, and `TauCeti.MajorizedBy w' w`, then
`spectralPolytopeVRep N twoS d r w' ⊆ spectralPolytopeVRep N twoS d r w`. -/
theorem spectralPolytopeVRep_subset_of_majorizedBy {N twoS d r : ℕ}
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    {w' w : Fin r → ℝ} (hw' : Antitone w') (hw'0 : ∀ J : Fin r, 0 ≤ w' J)
    (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J) (hmaj : TauCeti.MajorizedBy w' w) :
    spectralPolytopeVRep N twoS d r w' ⊆ spectralPolytopeVRep N twoS d r w := by
  let e := (Fintype.equivFin (SpinConfigState N twoS d)).symm
  intro x hx
  rw [mem_spectralPolytopeVRep_iff_antitone_support e hr hw' hw'0] at hx
  rw [mem_spectralPolytopeVRep_iff_antitone_support e hr hw hw0]
  intro η hη
  let μ : Fin r → ℝ := fun J ↦
    TauCeti.decSort (fun k ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i) ⟨J.1, lt_of_lt_of_le J.2 hr⟩
  have hμ_anti : Antitone μ := fun J₁ J₂ hle ↦ TauCeti.decSort_antitone _ (Fin.le_def.mpr hle)
  have hmaj_iff :=
    (@Convex.majorizedBy_iff_forall_antitone_sum_mul_le r w' w).mp hmaj μ hμ_anti
  rw [TauCeti.decSort_eq_self_of_antitone hw', TauCeti.decSort_eq_self_of_antitone hw] at hmaj_iff
  have hswap : ∀ u : Fin r → ℝ,
      ∑ J : Fin r, u J * μ J = ∑ J : Fin r, μ J * u J := fun u ↦
    Finset.sum_congr rfl fun J _ ↦ mul_comm _ _
  rw [← hswap w', ← hswap w] at hmaj_iff
  exact (hx η hη).trans hmaj_iff

/-- **Rank-2 majorization iff (`w-spin-v5quantum.tex:522`)**: for `r = 2`, nonnegative antitone
weights `w', w : Fin 2 → ℝ` with equal total sum satisfy
`spectralPolytopeVRep N twoS d 2 w' ⊆ spectralPolytopeVRep N twoS d 2 w` if and only if
`TauCeti.MajorizedBy w' w`, assuming `highestWeightConfig` is defined and at least `2` spin
states exist. -/
theorem spectralPolytopeVRep_subset_iff_majorizedBy_two {N twoS d : ℕ}
    (hle : twoS ≤ N) (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    (hr : 2 ≤ Fintype.card (SpinConfigState N twoS d))
    {w' w : Fin 2 → ℝ} (hw' : Antitone w') (hw'0 : ∀ J : Fin 2, 0 ≤ w' J)
    (hw : Antitone w) (hw0 : ∀ J : Fin 2, 0 ≤ w J)
    (hsum : w' 0 + w' 1 = w 0 + w 1) :
    spectralPolytopeVRep N twoS d 2 w' ⊆ spectralPolytopeVRep N twoS d 2 w ↔
      TauCeti.MajorizedBy w' w := by
  refine ⟨fun hsub ↦ ?_, spectralPolytopeVRep_subset_of_majorizedBy hr hw' hw'0 hw hw0⟩
  let _hNeZero : NeZero (Fintype.card (SpinConfigState N twoS d)) := ⟨by omega⟩
  let e := (Fintype.equivFin (SpinConfigState N twoS d)).symm
  let η : Fin d → ℝ := fun i ↦ -(i.1 : ℝ)
  have hη_strict : StrictAnti η := fun i j hij ↦ by
    simp only [η, neg_lt_neg_iff]
    exact Nat.cast_lt.mpr hij
  have hη : Antitone η := hη_strict.antitone
  let c₀ := highestWeightConfig N twoS d hle heven hd
  let s₀ : SpinConfigState N twoS d :=
    ⟨⟨c₀, highestWeightConfig_isSpinValid N twoS d hle heven hd⟩,
      ⟨0, by rw [spinMultiplicity_highestWeightConfig_eq_one]; exact Nat.one_pos⟩⟩
  let k₀ : Fin (Fintype.card (SpinConfigState N twoS d)) := e.symm s₀
  let x : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ :=
    fun k ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i
  have hx_lt : ∀ k : Fin (Fintype.card (SpinConfigState N twoS d)), k ≠ k₀ → x k < x k₀ := by
    intro k hne
    have hse : e k ≠ s₀ := fun h ↦ hne (e.injective (h.trans (e.apply_symm_apply s₀).symm))
    have hce : (e k).1.1 ≠ c₀ := by
      intro hceq
      apply hse
      rcases hek : e k with ⟨⟨c, hc⟩, m⟩
      have hcc : c = c₀ := by simpa [hek] using hceq
      subst hcc
      have hm := m.2
      have h1 : spinMultiplicity twoS c₀ = 1 :=
        spinMultiplicity_highestWeightConfig_eq_one N twoS d hle heven hd
      have hm0 : m.1 = 0 := by
        have hm' : m.1 < 1 := h1 ▸ hm
        omega
      exact Sigma.ext rfl (Fin.heq_ext_iff rfl |>.mpr hm0)
    have hlt : c₀ < (e k).1.1 :=
      lt_of_le_of_ne (highestWeightConfig_le hle heven hd (e k).1.2) (Ne.symm hce)
    simpa [x, s₀, k₀, e.apply_symm_apply] using sum_occVec_mul_lt_of_lt_of_strictAnti hlt hη_strict
  have hx_le : ∀ k, x k ≤ x k₀ := fun k ↦
    if h : k = k₀ then h ▸ le_rfl else (hx_lt k h).le
  let σ := Tuple.sortDesc x
  have hdec0 : TauCeti.decSort x ⟨0, by omega⟩ = x k₀ := by
    have hge : x k₀ ≤ TauCeti.decSort x ⟨0, by omega⟩ := by
      have h0le : (⟨0, by omega⟩ : Fin (Fintype.card (SpinConfigState N twoS d))) ≤
          (Tuple.sortDesc x)⁻¹ k₀ := Fin.zero_le _
      have hanti := TauCeti.decSort_antitone x h0le
      rw [TauCeti.decSort_eq_comp_sortDesc] at hanti ⊢
      simpa using hanti
    have hle0 : TauCeti.decSort x ⟨0, by omega⟩ ≤ x k₀ := by
      rw [TauCeti.decSort_eq_comp_sortDesc]
      exact hx_le _
    exact le_antisymm hle0 hge
  have hdec1_lt : TauCeti.decSort x ⟨1, by omega⟩ < TauCeti.decSort x ⟨0, by omega⟩ := by
    rw [hdec0, TauCeti.decSort_eq_comp_sortDesc]
    have hne1 : σ ⟨1, by omega⟩ ≠ k₀ := by
      intro heq
      have hσ0 : x (σ ⟨0, by omega⟩) = x k₀ := by
        simpa [TauCeti.decSort_eq_comp_sortDesc] using hdec0
      have hσ0_eq : σ ⟨0, by omega⟩ = k₀ := by
        by_contra hne0
        exact (hx_lt _ hne0).ne hσ0
      have h01 : (⟨0, by omega⟩ : Fin (Fintype.card (SpinConfigState N twoS d))) = ⟨1, by omega⟩ :=
        σ.injective (hσ0_eq.trans heq.symm)
      simp at h01
    exact hx_lt _ hne1
  have hs0 : sSup ((fun y : Fin d → ℝ ↦ ∑ i : Fin d, η i * y i) ''
      spectralPolytopeVRep N twoS d 2 w') ≤
      sSup ((fun y : Fin d → ℝ ↦ ∑ i : Fin d, η i * y i) ''
      spectralPolytopeVRep N twoS d 2 w) := by
    refine csSup_le ?_ fun _ ⟨y, hy, hfy⟩ ↦ ?_
    · obtain ⟨v, hv⟩ := generatingVertices_nonempty (N := N) (twoS := twoS) (d := d) hr w'
      exact ⟨_, ⟨v, Convex.subset_permOrbitHull _ hv, rfl⟩⟩
    · rw [← hfy]
      refine le_csSup ?_ ⟨y, hsub hy, rfl⟩
      exact ((spectralPolytopeVRep_isCompact N twoS d 2 w).image
        (by fun_prop : Continuous fun y : Fin d → ℝ ↦ ∑ i : Fin d, η i * y i)).bddAbove
  rw [sup_spectralPolytopeVRep_eq_top_sum e hr hw' hw'0 hη,
    sup_spectralPolytopeVRep_eq_top_sum e hr hw hw0 hη, Fin.sum_univ_two, Fin.sum_univ_two] at hs0
  have hdec0_def : TauCeti.decSort (fun k ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i) ⟨0, by omega⟩ =
      TauCeti.decSort x ⟨0, by omega⟩ := rfl
  have hdec1_def : TauCeti.decSort (fun k ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i) ⟨1, by omega⟩ =
      TauCeti.decSort x ⟨1, by omega⟩ := rfl
  dsimp only [Fin.val_zero, Fin.val_one] at hs0
  rw [hdec0_def, hdec1_def] at hs0
  have hw0_le : w' 0 ≤ w 0 := by
    have hpos : 0 < TauCeti.decSort x ⟨0, by omega⟩ - TauCeti.decSort x ⟨1, by omega⟩ :=
      sub_pos.mpr hdec1_lt
    have hsub1 : w' 1 - w 1 = -(w' 0 - w 0) := by linarith
    have hid : (w' 0 - w 0) * (TauCeti.decSort x ⟨0, by omega⟩ - TauCeti.decSort x ⟨1, by omega⟩) =
        (w' 0 * TauCeti.decSort x ⟨0, by omega⟩ + w' 1 * TauCeti.decSort x ⟨1, by omega⟩) -
          (w 0 * TauCeti.decSort x ⟨0, by omega⟩ + w 1 * TauCeti.decSort x ⟨1, by omega⟩) := by
      have : w' 1 = w 1 - (w' 0 - w 0) := by linarith
      rw [this]
      ring
    have hdiff : (w' 0 - w 0) * (TauCeti.decSort x ⟨0, by omega⟩ -
        TauCeti.decSort x ⟨1, by omega⟩) ≤ 0 := by linarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hdiff hpos)
  refine (@Convex.majorizedBy_iff_forall_antitone_sum_mul_le 2 w' w).mpr fun μ hμ ↦ ?_
  rw [TauCeti.decSort_eq_self_of_antitone hw', TauCeti.decSort_eq_self_of_antitone hw,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hμ10 : μ 1 ≤ μ 0 := hμ (by decide)
  have hid2 : μ 0 * w 0 + μ 1 * w 1 - (μ 0 * w' 0 + μ 1 * w' 1) =
      (μ 0 - μ 1) * (w 0 - w' 0) := by
    have : w' 1 = w 0 + w 1 - w' 0 := by linarith
    rw [this]
    ring
  have hge0 : 0 ≤ (μ 0 - μ 1) * (w 0 - w' 0) :=
    mul_nonneg (sub_nonneg.mpr hμ10) (sub_nonneg.mpr hw0_le)
  linarith

end LineupsAndPolytope

end Papers.arxiv_2412_01805
