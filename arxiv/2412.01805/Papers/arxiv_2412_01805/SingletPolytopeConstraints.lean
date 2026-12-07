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

public import Papers.arxiv_2412_01805.SingletConfigPoset
public import Papers.arxiv_2412_01805.SingletR2Constraints
public import Papers.arxiv_2412_01805.SpinPauliPolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singlet Spectral Polytope V-Representation and H-Representation (`S = 0`, `r = 3`)

Formalization of the singlet (`S = 0`) spectral polytope for `r = 3`, Figure 8, and the
`S = 0, r = 3` majorization-inclusion counterexample and sharp repair from Section 4.4 and
Appendix A.2 of Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The `r = 2` polytope and shared helpers
live in `SingletR2Constraints.lean`, and `r = 4` lives in `SingletR4Constraints.lean`.

1. **Singlet `r = 3` (`Eqs. (49)–(50)`, Appendix A.2)**: `singletV3_1`, `singletV3_2`,
   `singletV33`, `generatingVertices_singlet_three`, `SatisfiesSingletR3Constraints`,
   `three_mul_prefixSum_add_eq`, `singlet_r3_vrep_iff_hrep` via the 3-cone dual ray
   decomposition, and `satisfiesSingletR3Constraints_zero_last_iff`.
2. **Figure 8 witnesses and `S = 0, r = 3` inclusion repair**: `N = d = 4, S = 0` polytope
   witnesses (`fig8_singlet_polytope_witnesses`), the counterexample
   `sig_r3_polytope_subset_not_majorizedBy` refuting `Σ(w') ⊆ Σ(w) → w' ≺ w` at `S = 0, r = 3`,
   and the sharp characterization `singlet_r3_polytope_subset_iff`.

## Main declarations

* `Papers.arxiv_2412_01805.singletV3_1`, `singletV3_2`, `singletV33`,
  `generatingVertices_singlet_three`, `SatisfiesSingletR3Constraints`,
  `three_mul_prefixSum_add_eq`, `singlet_r3_vrep_iff_hrep`,
  `satisfiesSingletR3Constraints_zero_last_iff`.
* `Papers.arxiv_2412_01805.fig8_singlet_polytope_witnesses`,
  `Papers.arxiv_2412_01805.sig_r3_polytope_subset_not_majorizedBy`,
  `Papers.arxiv_2412_01805.singlet_r3_polytope_subset_iff`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 4.4
  (`w-spin-v5quantum.tex:557`, Eqs. (49)–(50)), Figure 8 (`polytopes_S0_2.pdf`), and Appendix A.2.

## Formalization Notes

* `w-spin-v5quantum.tex:522` (and analogously `w-spin-v5quantum.tex:596`) asserts
  `Σ(w') ⊆ Σ(w) ↔ w' ≺ w`; `sig_r3_polytope_subset_not_majorizedBy` refutes the `⇒` direction
  for `S = 0, r = 3`, and `singlet_r3_polytope_subset_iff` provides the sharp repair
  `w' 0 ≤ w 0 ∧ 2 * w' 0 + w' 1 ≤ 2 * w 0 + w 1`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

/-! ### 1. Singlet `r = 3` V-Representation and H-Representation -/

section SingletR3

/-- First generating vertex `(2,...,2, 1 + w 0, w 1, 1 - w 0 - w 1, 0,...)` of `Σ_{N,0}(w)` for
`r = 3`. -/
def singletV3_1 (N d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 1 then 2
    else if i.1 = N / 2 - 1 then 1 + w 0
    else if i.1 = N / 2 then w 1
    else if i.1 = N / 2 + 1 then 1 - w 0 - w 1
    else 0

/-- Definitional expansion of `singletV3_1`. -/
theorem singletV3_1_def (N d : ℕ) (w : Fin 3 → ℝ) :
    singletV3_1 N d w = fun i ↦ if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0
      else if i.1 = N / 2 then w 1
      else if i.1 = N / 2 + 1 then 1 - w 0 - w 1
      else 0 := by
  delta singletV3_1; rfl

/-- Coordinate evaluation of `singletV3_1`. -/
@[simp, grind =]
theorem singletV3_1_apply (N d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    singletV3_1 N d w i = if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0
      else if i.1 = N / 2 then w 1
      else if i.1 = N / 2 + 1 then 1 - w 0 - w 1
      else 0 := by
  rw [singletV3_1_def]

/-- Second generating vertex `(2,...,2, 2 * w 0 + w 1, 2 - 2 * w 0 - w 1, 0,...)` of `Σ_{N,0}(w)`
for `r = 3`. -/
def singletV3_2 (N d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 1 then 2
    else if i.1 = N / 2 - 1 then 2 * w 0 + w 1
    else if i.1 = N / 2 then 2 - 2 * w 0 - w 1
    else 0

/-- Definitional expansion of `singletV3_2`. -/
theorem singletV3_2_def (N d : ℕ) (w : Fin 3 → ℝ) :
    singletV3_2 N d w = fun i ↦ if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 2 * w 0 + w 1
      else if i.1 = N / 2 then 2 - 2 * w 0 - w 1
      else 0 := by
  delta singletV3_2; rfl

/-- Coordinate evaluation of `singletV3_2`. -/
@[simp, grind =]
theorem singletV3_2_apply (N d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    singletV3_2 N d w i = if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 2 * w 0 + w 1
      else if i.1 = N / 2 then 2 - 2 * w 0 - w 1
      else 0 := by
  rw [singletV3_2_def]

/-- Third generating vertex `(2,...,2, 1 + w 0 + w 1, 2 - w 1, 1 - w 0, 0,...)` of `Σ_{N,0}(w)`
for `r = 3`. -/
def singletV33 (N d : ℕ) (w : Fin 3 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 2 then 2
    else if i.1 = N / 2 - 2 then 1 + w 0 + w 1
    else if i.1 = N / 2 - 1 then 2 - w 1
    else if i.1 = N / 2 then 1 - w 0
    else 0

/-- Definitional expansion of `singletV33`. -/
theorem singletV3_3_def (N d : ℕ) (w : Fin 3 → ℝ) :
    singletV33 N d w = fun i ↦ if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 1 + w 0 + w 1
      else if i.1 = N / 2 - 1 then 2 - w 1
      else if i.1 = N / 2 then 1 - w 0
      else 0 := by
  delta singletV33; rfl

/-- Coordinate evaluation of `singletV33`. -/
@[simp, grind =]
theorem singletV3_3_apply (N d : ℕ) (w : Fin 3 → ℝ) (i : Fin d) :
    singletV33 N d w i = if i.1 < N / 2 - 2 then 2
      else if i.1 = N / 2 - 2 then 1 + w 0 + w 1
      else if i.1 = N / 2 - 1 then 2 - w 1
      else if i.1 = N / 2 then 1 - w 0
      else 0 := by
  rw [singletV3_3_def]

private def singletLineup3 {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (c₂ : SpinConfigState N 0 d) : Fin 3 → SpinConfigState N 0 d :=
  ![singletState (cfgC0 N d hN (by omega)) (cfgC0_spin hN (by omega)).1
      (cfgC0_spin hN (by omega)).2,
    singletState (cfgC1 N d hN (by omega) (by omega)) (cfgC1_spin hN (by omega) (by omega)).1
      (cfgC1_spin hN (by omega) (by omega)).2,
    c₂]

private lemma singletLineup3_valid_of {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) (c₂ : SpinConfigState N 0 d)
    (hm2 : spinMultiplicity 0 c₂.1.1 = 1)
    (hlt12 : cfgC1 N d hN (by omega) (by omega) < c₂.1.1)
    (g : Fin (d - 1) → ℝ) (hg : ∀ j, 0 < g j)
    (hne_a : c₂.1.1 ≠ cfgC2a N d hN (by omega) hd →
      ∑ i, ηOfG g i * (cfgC2a N d hN (by omega) hd).occVec i < ∑ i, ηOfG g i * c₂.1.1.occVec i)
    (hne_b : c₂.1.1 ≠ cfgC2b N d hN (by omega) (by omega) →
      ∑ i, ηOfG g i * (cfgC2b N d hN (by omega) (by omega)).occVec i <
        ∑ i, ηOfG g i * c₂.1.1.occVec i)
    (hne_c : c₂.1.1 ≠ cfgC2c N d hN hN4 (by omega) →
      ∑ i, ηOfG g i * (cfgC2c N d hN hN4 (by omega)).occVec i <
        ∑ i, ηOfG g i * c₂.1.1.occVec i) :
    IsValidLineup (singletLineup3 hN hN4 hd c₂) := by
  let l := singletLineup3 hN hN4 hd c₂
  have hl0 : (l 0).1.1 = cfgC0 N d hN (by omega) := by
    dsimp [l, singletLineup3]; rw [singletState_cfg]
  have hl1 : (l 1).1.1 = cfgC1 N d hN (by omega) (by omega) := by
    dsimp [l, singletLineup3]; rw [singletState_cfg]
  have hl2 : (l 2).1.1 = c₂.1.1 := rfl
  have hlt01 := singlet_strict_order hN (by omega) (show N / 2 + 1 ≤ d by omega)
  have hlt_ab : ∀ a b : Fin 3, a < b → (l a).1.1 < (l b).1.1 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
      (dsimp; first | (rw [hl0, hl1]; exact hlt01) |
        (rw [hl0, hl2]; exact hlt01.trans hlt12) | (rw [hl1, hl2]; exact hlt12))
  rw [isValidLineup_def]; refine ⟨ηOfG g, ?_⟩
  rw [isEnforcedBy_def]; refine ⟨?_, (ηOfG_strictAnti hg).antitone, ?_, ?_⟩
  · intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd (congrArg (fun x ↦ x.1.1) hab) (hlt_ab a b h).ne
    · rfl
    · exact absurd (congrArg (fun x ↦ x.1.1) hab) (hlt_ab b a h).ne'
  · intro a b hab _; exact sum_occVec_mul_lt_of_lt_of_strictAnti (hlt_ab a b hab)
      (ηOfG_strictAnti hg)
  · intro a s hs _
    have hs0 : s.1.1 ≠ cfgC0 N d hN (by omega) := fun h ↦ hs ⟨0, spinState_eq_of_cfg_eq
      (hl0.trans h.symm) (by rw [h]; exact (cfgC0_spin hN (by omega)).2)⟩
    have hs1 : s.1.1 ≠ cfgC1 N d hN (by omega) (by omega) := fun h ↦ hs ⟨1, spinState_eq_of_cfg_eq
      (hl1.trans h.symm) (by rw [h]; exact (cfgC1_spin hN (by omega) (by omega)).2)⟩
    have hs2 : s.1.1 ≠ c₂.1.1 := fun h ↦
      hs ⟨2, spinState_eq_of_cfg_eq (hl2.trans h.symm) (by rw [h]; exact hm2)⟩
    have hgt1 : cfgC1 N d hN (by omega) (by omega) < s.1.1 :=
      lt_of_le_of_ne (cfgC1_le_of_ne_cfgC0 hN (by omega) (by omega) hs0) (Ne.symm hs1)
    have hsc2 : ∑ i, ηOfG g i * s.1.1.occVec i < ∑ i, ηOfG g i * c₂.1.1.occVec i := by
      rcases cfgC2_cover_of_gt_cfgC1 hN hN4 hd hgt1 with ha | hb | hc
      · by_cases heq : c₂.1.1 = cfgC2a N d hN (by omega) hd
        · exact sum_occVec_mul_lt_of_lt_of_strictAnti
            (lt_of_le_of_ne (heq ▸ ha) (heq ▸ hs2.symm)) (ηOfG_strictAnti hg)
        · exact (sum_occVec_mul_le_of_le_of_antitone ha (ηOfG_strictAnti hg).antitone).trans_lt
            (hne_a heq)
      · by_cases heq : c₂.1.1 = cfgC2b N d hN (by omega) (by omega)
        · exact sum_occVec_mul_lt_of_lt_of_strictAnti
            (lt_of_le_of_ne (heq ▸ hb) (heq ▸ hs2.symm)) (ηOfG_strictAnti hg)
        · exact (sum_occVec_mul_le_of_le_of_antitone hb (ηOfG_strictAnti hg).antitone).trans_lt
            (hne_b heq)
      · by_cases heq : c₂.1.1 = cfgC2c N d hN hN4 (by omega)
        · exact sum_occVec_mul_lt_of_lt_of_strictAnti
            (lt_of_le_of_ne (heq ▸ hc) (heq ▸ hs2.symm)) (ηOfG_strictAnti hg)
        · exact (sum_occVec_mul_le_of_le_of_antitone hc (ηOfG_strictAnti hg).antitone).trans_lt
            (hne_c heq)
    fin_cases a
    · exact hsc2.trans (by
        dsimp [singletLineup3]; rw [singletState_cfg]
        exact sum_occVec_mul_lt_of_lt_of_strictAnti (hlt01.trans hlt12) (ηOfG_strictAnti hg))
    · exact hsc2.trans (by
        dsimp [singletLineup3]; rw [singletState_cfg]
        exact sum_occVec_mul_lt_of_lt_of_strictAnti hlt12 (ηOfG_strictAnti hg))
    · exact hsc2

private lemma singlet_c2_three_vals {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (t : Fin 3) :
    (∑ i ∈ Finset.Iic (⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ : Fin d),
      patchOcc d (N / 2 - 1) 3 ![1, 0, 1] i = ![N - 2, N - 1, N - 1] t) ∧
    (∑ i ∈ Finset.Iic (⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ : Fin d),
      patchOcc d (N / 2 - 1) 2 ![0, 2] i = ![N - 2, N - 2, N] t) ∧
    (∑ i ∈ Finset.Iic (⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ : Fin d),
      patchOcc d (N / 2 - 2) 3 ![1, 2, 1] i = ![N - 3, N - 1, N] t) := by
  obtain ⟨k, hk⟩ := id hN
  rw [patchOcc_sum_Iic_three _ _ _ (by omega), patchOcc_sum_Iic_two _ _ (by omega),
    patchOcc_sum_Iic_three _ _ _ (by omega)]
  fin_cases t <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> split_ifs <;> omega

private def r3TestG (d N : ℕ) (w₀ w₁ w₂ : ℝ) : Fin (d - 1) → ℝ :=
  fun j ↦ if j.1 = N / 2 - 2 then w₀ else if j.1 = N / 2 - 1 then w₁ else
    if j.1 = N / 2 then w₂ else 1

private lemma r3_score_diff_eval {N d : ℕ} (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w₀ w₁ w₂ : ℝ) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (m₁ k₁ : ℕ) (a₁ : Fin k₁ → ℕ) (m₂ k₂ : ℕ) (a₂ : Fin k₂ → ℕ)
    (hm₁ : m₁ + k₁ ≤ d) (ha₁ : ∀ j, a₁ j ≤ 2) (hs₁ : 2 * m₁ + ∑ j, a₁ j = N)
    (hm₂ : m₂ + k₂ ≤ d) (ha₂ : ∀ j, a₂ j ≤ 2) (hs₂ : 2 * m₂ + ∑ j, a₂ j = N)
    (h1 : N / 2 - 2 ≤ m₁ ∧ m₁ + k₁ ≤ N / 2 + 2)
    (h2 : N / 2 - 2 ≤ m₂ ∧ m₂ + k₂ ≤ N / 2 + 2) (u₁ u₂ : Fin 3 → ℕ)
    (hu₁ : ∀ t : Fin 3, ∑ i ∈ Finset.Iic (⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ : Fin d),
      patchOcc d m₁ k₁ a₁ i = u₁ t)
    (hu₂ : ∀ t : Fin 3, ∑ i ∈ Finset.Iic (⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ : Fin d),
      patchOcc d m₂ k₂ a₂ i = u₂ t)
    (hpos : 0 < w₀ * ((u₁ 0 : ℝ) - u₂ 0) + w₁ * ((u₁ 1 : ℝ) - u₂ 1) +
      w₂ * ((u₁ 2 : ℝ) - u₂ 2)) :
    (∀ j, 0 < r3TestG d N w₀ w₁ w₂ j) ∧
      ∑ i, ηOfG (r3TestG d N w₀ w₁ w₂) i * (mkSingletCfg m₂ k₂ a₂ hm₂ ha₂ hs₂).occVec i <
        ∑ i, ηOfG (r3TestG d N w₀ w₁ w₂) i * (mkSingletCfg m₁ k₁ a₁ hm₁ ha₁ hs₁).occVec i := by
  refine ⟨fun j ↦ by dsimp [r3TestG]; split_ifs <;>
    first | exact hw₀ | exact hw₁ | exact hw₂ | norm_num, ?_⟩
  rw [← sub_pos, score_diff_window (M := N / 2 - 2) (K₀ := 3) (by omega) _
    hm₁ ha₁ hs₁ hm₂ ha₂ hs₂ ⟨h1.1, by omega⟩ ⟨h2.1, by omega⟩]
  have hg_t : ∀ t : Fin 3,
      r3TestG d N w₀ w₁ w₂ ⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ = ![w₀, w₁, w₂] t :=
    fun t ↦ by fin_cases t <;> dsimp [r3TestG] <;> split_ifs <;> first | rfl | omega
  have hsum_eq : (∑ t : Fin 3, r3TestG d N w₀ w₁ w₂ ⟨N / 2 - 2 + t.1, by have := t.2; omega⟩ *
      (((∑ i ∈ Finset.Iic ⟨N / 2 - 2 + t.1, by have := t.2; omega⟩,
          patchOcc d m₁ k₁ a₁ i : ℕ) : ℝ) -
       (∑ i ∈ Finset.Iic ⟨N / 2 - 2 + t.1, by have := t.2; omega⟩,
          patchOcc d m₂ k₂ a₂ i : ℕ))) =
      w₀ * ((u₁ 0 : ℝ) - u₂ 0) + w₁ * ((u₁ 1 : ℝ) - u₂ 1) + w₂ * ((u₁ 2 : ℝ) - u₂ 2) := by
    calc _ = ∑ t : Fin 3, ![w₀, w₁, w₂] t * ((u₁ t : ℝ) - u₂ t) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [hg_t t, hu₁ t, hu₂ t]
      _ = _ := by simp [Fin.sum_univ_three]
  linarith

private lemma singletLineup3_a_valid {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) :
    IsValidLineup (singletLineup3 hN hN4 hd (singletState (cfgC2a N d hN (by omega) hd)
      (cfgC2a_spin hN (by omega) hd).1 (cfgC2a_spin hN (by omega) hd).2)) := by
  obtain ⟨k, hk⟩ := id hN
  have hord := singlet_r3_strict_order hN hN4 hd
  have hv := fun t ↦ singlet_c2_three_vals hN hN4 hd t
  have hdiffB := r3_score_diff_eval hN4 hd 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    (N / 2 - 1) 3 ![1, 0, 1] (N / 2 - 1) 2 ![0, 2]
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    (by omega) (by decide) (by simp [Fin.sum_univ_two]; omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ![N - 2, N - 1, N - 1] ![N - 2, N - 2, N] (fun t ↦ (hv t).1) (fun t ↦ (hv t).2.1)
    (by dsimp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num)
  have hdiffC := r3_score_diff_eval hN4 hd 2 2 1 (by norm_num) (by norm_num) (by norm_num)
    (N / 2 - 1) 3 ![1, 0, 1] (N / 2 - 2) 3 ![1, 2, 1]
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ![N - 2, N - 1, N - 1] ![N - 3, N - 1, N] (fun t ↦ (hv t).1) (fun t ↦ (hv t).2.2)
    (by dsimp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num)
  exact singletLineup3_valid_of hN hN4 hd _
    (by rw [singletState_cfg]; exact (cfgC2a_spin hN (by omega) hd).2)
    (by rw [singletState_cfg]; exact hord.1) (r3TestG d N 2 2 1) hdiffB.1
    (fun h ↦ absurd (by rw [singletState_cfg]) h)
    (fun _ ↦ by simpa [singletState_cfg, cfgC2a_def, cfgC2b_def] using hdiffB.2)
    (fun _ ↦ by simpa [singletState_cfg, cfgC2a_def, cfgC2c_def] using hdiffC.2)

private lemma singletLineup3_b_valid {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) :
    IsValidLineup (singletLineup3 hN hN4 hd (singletState (cfgC2b N d hN (by omega) (by omega))
      (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2)) := by
  obtain ⟨k, hk⟩ := id hN
  have hord := singlet_r3_strict_order hN hN4 hd
  have hv := fun t ↦ singlet_c2_three_vals hN hN4 hd t
  have hdiffA := r3_score_diff_eval hN4 hd 2 1 2 (by norm_num) (by norm_num) (by norm_num)
    (N / 2 - 1) 2 ![0, 2] (N / 2 - 1) 3 ![1, 0, 1]
    (by omega) (by decide) (by simp [Fin.sum_univ_two]; omega)
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ![N - 2, N - 2, N] ![N - 2, N - 1, N - 1] (fun t ↦ (hv t).2.1) (fun t ↦ (hv t).1)
    (by dsimp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num)
  have hdiffC := r3_score_diff_eval hN4 hd 2 1 2 (by norm_num) (by norm_num) (by norm_num)
    (N / 2 - 1) 2 ![0, 2] (N / 2 - 2) 3 ![1, 2, 1]
    (by omega) (by decide) (by simp [Fin.sum_univ_two]; omega)
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ![N - 2, N - 2, N] ![N - 3, N - 1, N] (fun t ↦ (hv t).2.1) (fun t ↦ (hv t).2.2)
    (by dsimp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num)
  exact singletLineup3_valid_of hN hN4 hd _
    (by rw [singletState_cfg]; exact (cfgC2b_spin hN (by omega) (by omega)).2)
    (by rw [singletState_cfg]; exact hord.2.1) (r3TestG d N 2 1 2) hdiffA.1
    (fun _ ↦ by simpa [singletState_cfg, cfgC2b_def, cfgC2a_def] using hdiffA.2)
    (fun h ↦ absurd (by rw [singletState_cfg]) h)
    (fun _ ↦ by simpa [singletState_cfg, cfgC2b_def, cfgC2c_def] using hdiffC.2)

private lemma singletLineup3_c_valid {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) :
    IsValidLineup (singletLineup3 hN hN4 hd (singletState (cfgC2c N d hN hN4 (by omega))
      (cfgC2c_spin hN hN4 (by omega)).1 (cfgC2c_spin hN hN4 (by omega)).2)) := by
  obtain ⟨k, hk⟩ := id hN
  have hord := singlet_r3_strict_order hN hN4 hd
  have hv := fun t ↦ singlet_c2_three_vals hN hN4 hd t
  have hdiffA := r3_score_diff_eval hN4 hd 1 2 2 (by norm_num) (by norm_num) (by norm_num)
    (N / 2 - 2) 3 ![1, 2, 1] (N / 2 - 1) 3 ![1, 0, 1]
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ![N - 3, N - 1, N] ![N - 2, N - 1, N - 1] (fun t ↦ (hv t).2.2) (fun t ↦ (hv t).1)
    (by dsimp; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num)
  have hdiffB := r3_score_diff_eval hN4 hd 1 2 2 (by norm_num) (by norm_num) (by norm_num)
    (N / 2 - 2) 3 ![1, 2, 1] (N / 2 - 1) 2 ![0, 2]
    (by omega) (by decide) (by simp [Fin.sum_univ_three]; omega)
    (by omega) (by decide) (by simp [Fin.sum_univ_two]; omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ![N - 3, N - 1, N] ![N - 2, N - 2, N] (fun t ↦ (hv t).2.2) (fun t ↦ (hv t).2.1)
    (by dsimp
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num)
  exact singletLineup3_valid_of hN hN4 hd _
    (by rw [singletState_cfg]; exact (cfgC2c_spin hN hN4 (by omega)).2)
    (by rw [singletState_cfg]; exact hord.2.2) (r3TestG d N 1 2 2) hdiffA.1
    (fun _ ↦ by simpa [singletState_cfg, cfgC2c_def, cfgC2a_def] using hdiffA.2)
    (fun _ ↦ by simpa [singletState_cfg, cfgC2c_def, cfgC2b_def] using hdiffB.2)
    (fun h ↦ absurd (by rw [singletState_cfg]) h)

private lemma singletV3_1_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 3 → ℝ) :
    singletV3_1 N d w = patchVec d (N / 2 - 1) 3 ![1 + w 0, w 1, 1 - w 0 - w 1] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV3_1_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV3_1_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV3_1_apply, show ¬ i.1 < N / 2 - 1 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega,
        show i.1 ≠ N / 2 + 1 by omega])

private lemma singletV3_2_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 3 → ℝ) :
    singletV3_2 N d w = patchVec d (N / 2 - 1) 2 ![2 * w 0 + w 1, 2 - 2 * w 0 - w 1] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV3_2_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV3_2_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV3_2_apply, show ¬ i.1 < N / 2 - 1 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega])

private lemma singletV3_3_eq_patchVec {N d : ℕ} (hN4 : 4 ≤ N) (w : Fin 3 → ℝ) :
    singletV33 N d w = patchVec d (N / 2 - 2) 3 ![1 + w 0 + w 1, 2 - w 1, 1 - w 0] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV3_3_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV3_3_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV3_3_apply, show ¬ i.1 < N / 2 - 2 by omega,
        show i.1 ≠ N / 2 - 2 by omega, show i.1 ≠ N / 2 - 1 by omega,
        show i.1 ≠ N / 2 by omega])

private lemma singletV3_1_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {w : Fin 3 → ℝ} (hsum : w 0 + w 1 + w 2 = 1) :
    singletV3_1 N d w =
      lineupVertex w (singletLineup3 hN hN4 hd (singletState (cfgC2a N d hN (by omega) hd)
        (cfgC2a_spin hN (by omega) hd).1 (cfgC2a_spin hN (by omega) hd).2)) := by
  rw [singletV3_1_eq_patchVec hN4]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 1) (k := 3)
    (by simpa [Fin.sum_univ_three] using hsum)
    (a := ![ ![2, 0, 0], ![1, 1, 0], ![1, 0, 1] ]) (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup3]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2a_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 1) (k := 3)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by fin_cases t <;> dsimp <;> rw [patchOcc_eq_dite] <;> dsimp <;>
          split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_three] <;> linarith

private lemma singletV3_2_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {w : Fin 3 → ℝ} (hsum : w 0 + w 1 + w 2 = 1) :
    singletV3_2 N d w =
      lineupVertex w (singletLineup3 hN hN4 hd (singletState (cfgC2b N d hN (by omega) (by omega))
        (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2)) := by
  rw [singletV3_2_eq_patchVec hN4]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 1) (k := 2)
    (by simpa [Fin.sum_univ_three] using hsum)
    (a := ![ ![2, 0], ![1, 1], ![0, 2] ]) (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup3]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2b_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 1) (k := 2)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by fin_cases t <;> dsimp <;> rw [patchOcc_eq_dite] <;> dsimp <;>
          split_ifs <;> first | omega | norm_num
  · fin_cases t <;> simp [Fin.sum_univ_three] <;> linarith

private lemma singletV3_3_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {w : Fin 3 → ℝ} (hsum : w 0 + w 1 + w 2 = 1) :
    singletV33 N d w =
      lineupVertex w (singletLineup3 hN hN4 hd (singletState (cfgC2c N d hN hN4 (by omega))
        (cfgC2c_spin hN hN4 (by omega)).1 (cfgC2c_spin hN hN4 (by omega)).2)) := by
  rw [singletV3_3_eq_patchVec hN4]
  have h11 : ∀ k : Fin 2, (![1, 1] : Fin 2 → ℕ) k = 1 := fun k ↦ by fin_cases k <;> rfl
  refine (lineupVertex_eq_patchVec (M := N / 2 - 2) (k := 3)
    (by simpa [Fin.sum_univ_three] using hsum)
    (a := ![ ![2, 2, 0], ![2, 1, 1], ![1, 2, 1] ]) (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup3]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def] | rw [cfgC2c_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (M := N / 2 - 2) (k := 3)
        (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ by fin_cases t <;> dsimp <;> rw [patchOcc_eq_dite] <;> dsimp <;>
          split_ifs <;> first | omega | (try rw [h11]); norm_num
  · fin_cases t <;> simp [Fin.sum_univ_three] <;> linarith

/-- **Singlet `r = 3` generating vertices**: under `Even N`, `4 ≤ N`, `N / 2 + 2 ≤ d`, and
`w 0 + w 1 + w 2 = 1`, the generating vertices of `Σ_{N,0}(w)` are `singletV3_1`, `singletV3_2`,
and `singletV33`. -/
theorem generatingVertices_singlet_three {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {w : Fin 3 → ℝ} (hsum : w 0 + w 1 + w 2 = 1) :
    generatingVertices N 0 d 3 w = {singletV3_1 N d w, singletV3_2 N d w, singletV33 N d w} := by
  ext v
  simp only [generatingVertices_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨hl0, hl1⟩ := validLineup_singlet_head hN (by omega) (by omega) (by omega) hl
    have h0cfg : (l 0).1.1 = cfgC0 N d hN (by omega) := by
      simpa [singletState_cfg] using congrArg (fun x ↦ x.1.1) hl0
    have h1cfg : (l 1).1.1 = cfgC1 N d hN (by omega) (by omega) := by
      simpa [singletState_cfg] using congrArg (fun x ↦ x.1.1) hl1
    have hne0 : (l 2).1.1 ≠ cfgC0 N d hN (by omega) := fun h ↦ by
      have h20 : l 2 = l 0 := (spinState_eq_of_cfg_eq (h.trans h0cfg.symm)
        (by rw [h0cfg]; exact (cfgC0_spin hN (by omega)).2))
      have hv := congrArg Fin.val (hl.injective h20); dsimp at hv; omega
    have hne1 : (l 2).1.1 ≠ cfgC1 N d hN (by omega) (by omega) := fun h ↦ by
      have h21 : l 2 = l 1 := (spinState_eq_of_cfg_eq (h.trans h1cfg.symm)
        (by rw [h1cfg]; exact (cfgC1_spin hN (by omega) (by omega)).2))
      have hv := congrArg Fin.val (hl.injective h21); dsimp at hv; omega
    have hgt1 : cfgC1 N d hN (by omega) (by omega) < (l 2).1.1 :=
      lt_of_le_of_ne (cfgC1_le_of_ne_cfgC0 hN (by omega) (by omega) hne0) (Ne.symm hne1)
    have hord0 := singlet_strict_order hN (by omega) (show N / 2 + 1 ≤ d by omega)
    have hord := singlet_r3_strict_order hN hN4 hd
    rcases cfgC2_cover_of_gt_cfgC1 hN hN4 hd hgt1 with ha | hb | hc
    · left
      have hl2 := eq_singletState_of_le hl (cfgC2a_spin hN (by omega) hd).1
        (cfgC2a_spin hN (by omega) hd).2 ha fun a ha_lt ↦ by
          have : a = 0 ∨ a = 1 := by have := Fin.lt_def.mp ha_lt; dsimp at this; omega
          rcases this with rfl | rfl <;> [rw [h0cfg]; rw [h1cfg]] <;>
            [exact hord0.trans hord.1; exact hord.1]
      have hleq : l = singletLineup3 hN hN4 hd (singletState (cfgC2a N d hN (by omega) hd)
          (cfgC2a_spin hN (by omega) hd).1 (cfgC2a_spin hN (by omega) hd).2) := by
        funext i; fin_cases i <;> [exact hl0; exact hl1; exact hl2]
      rw [hleq, ← singletV3_1_eq_lineupVertex hN hN4 hd hsum]
    · right; left
      have hl2 := eq_singletState_of_le hl (cfgC2b_spin hN (by omega) (by omega)).1
        (cfgC2b_spin hN (by omega) (by omega)).2 hb fun a ha_lt ↦ by
          have : a = 0 ∨ a = 1 := by have := Fin.lt_def.mp ha_lt; dsimp at this; omega
          rcases this with rfl | rfl <;> [rw [h0cfg]; rw [h1cfg]] <;>
            [exact hord0.trans hord.2.1; exact hord.2.1]
      have hleq : l = singletLineup3 hN hN4 hd (singletState (cfgC2b N d hN (by omega) (by omega))
          (cfgC2b_spin hN (by omega) (by omega)).1 (cfgC2b_spin hN (by omega) (by omega)).2) := by
        funext i; fin_cases i <;> [exact hl0; exact hl1; exact hl2]
      rw [hleq, ← singletV3_2_eq_lineupVertex hN hN4 hd hsum]
    · right; right
      have hl2 := eq_singletState_of_le hl (cfgC2c_spin hN hN4 (by omega)).1
        (cfgC2c_spin hN hN4 (by omega)).2 hc fun a ha_lt ↦ by
          have : a = 0 ∨ a = 1 := by have := Fin.lt_def.mp ha_lt; dsimp at this; omega
          rcases this with rfl | rfl <;> [rw [h0cfg]; rw [h1cfg]] <;>
            [exact hord0.trans hord.2.2; exact hord.2.2]
      have hleq : l = singletLineup3 hN hN4 hd (singletState (cfgC2c N d hN hN4 (by omega))
          (cfgC2c_spin hN hN4 (by omega)).1 (cfgC2c_spin hN hN4 (by omega)).2) := by
        funext i; fin_cases i <;> [exact hl0; exact hl1; exact hl2]
      rw [hleq, ← singletV3_3_eq_lineupVertex hN hN4 hd hsum]
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, singletLineup3_a_valid hN hN4 hd, singletV3_1_eq_lineupVertex hN hN4 hd hsum⟩
    · exact ⟨_, singletLineup3_b_valid hN hN4 hd, singletV3_2_eq_lineupVertex hN hN4 hd hsum⟩
    · exact ⟨_, singletLineup3_c_valid hN hN4 hd, singletV3_3_eq_lineupVertex hN hN4 hd hsum⟩

/-- Singlet `r = 3` H-representation constraints on `TauCeti.decSort lam`: Pauli bounds
`0 ≤ λ↓_i ≤ 2`, particle normalization `∑ λ↓_i = N`, `prefixSum (N / 2) λ↓ ≤ N - 1 + w 0`, and
`prefixSum (N / 2 - 1) λ↓ + prefixSum (N / 2) λ↓ + prefixSum (N / 2 + 1) λ↓ ≤
3 * N - 4 + 2 * w 0 + w 1`. -/
def SatisfiesSingletR3Constraints (N d : ℕ) (w : Fin 3 → ℝ) (lam : Fin d → ℝ) : Prop :=
  let x := TauCeti.decSort lam
  (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 2) ∧
    (∑ i : Fin d, x i = (N : ℝ)) ∧
    TauCeti.prefixSum (N / 2) x ≤ (N : ℝ) - 1 + w 0 ∧
    TauCeti.prefixSum (N / 2 - 1) x + TauCeti.prefixSum (N / 2) x +
        TauCeti.prefixSum (N / 2 + 1) x ≤
      3 * (N : ℝ) - 4 + 2 * w 0 + w 1

/-- Definitional expansion of `SatisfiesSingletR3Constraints`. -/
theorem satisfiesSingletR3Constraints_def (N d : ℕ) (w : Fin 3 → ℝ) (lam : Fin d → ℝ) :
    SatisfiesSingletR3Constraints N d w lam ↔
      (∀ i : Fin d, 0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2) ∧
        (∑ i : Fin d, TauCeti.decSort lam i = (N : ℝ)) ∧
        TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) ≤ (N : ℝ) - 1 + w 0 ∧
        TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤
          3 * (N : ℝ) - 4 + 2 * w 0 + w 1 := by
  delta SatisfiesSingletR3Constraints; rfl

/-- Explicit weighted-coordinate identity for the `r = 3` singlet facet constraint:
`3 ∑_{i < N/2 - 1} x_i + 2 x_{N/2 - 1} + x_{N/2} = prefixSum (N/2 - 1) x + prefixSum (N/2) x +
prefixSum (N/2 + 1) x`. -/
theorem three_mul_prefixSum_add_eq {N d : ℕ} (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d)
    (x : Fin d → ℝ) :
    3 * (∑ i : Fin d with i.1 < N / 2 - 1, x i) + 2 * x ⟨N / 2 - 1, by omega⟩ +
        x ⟨N / 2, by omega⟩ =
      TauCeti.prefixSum (N / 2 - 1) x + TauCeti.prefixSum (N / 2) x +
        TauCeti.prefixSum (N / 2 + 1) x := by
  have h1 := prefixSum_succ_eq x (N / 2 - 1)
  have h2 := prefixSum_succ_eq x (N / 2)
  have hN1 : N / 2 - 1 + 1 = N / 2 := by omega
  have hlt1 : N / 2 - 1 < d := by omega
  have hlt2 : N / 2 < d := by omega
  rw [hN1] at h1
  simp only [hlt1, ↓reduceDIte] at h1
  simp only [hlt2, ↓reduceDIte] at h2
  rw [← TauCeti.prefixSum_def, h2, h1]; ring

private lemma singletV3_1_prefixSum {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w : Fin 3 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV3_1 N d w) =
      if m < N / 2 then 2 * (m : ℝ)
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else if m = N / 2 + 1 then (N : ℝ) - 1 + w 0 + w 1
      else (N : ℝ) := by
  rw [singletV3_1_eq_patchVec hN4, patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show N / 2 - 1 + 1 = N / 2 from by omega, Nat.cast_one]
  split_ifs <;> first | omega | ring

private lemma singletV3_2_prefixSum {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w : Fin 3 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV3_2 N d w) =
      if m < N / 2 then 2 * (m : ℝ)
      else if m = N / 2 then (N : ℝ) - 2 + 2 * w 0 + w 1
      else (N : ℝ) := by
  rw [singletV3_2_eq_patchVec hN4, patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, add_zero,
    show N / 2 - 1 + 1 = N / 2 from by omega, Nat.cast_one]
  split_ifs <;> first | omega | ring

private lemma singletV3_3_prefixSum {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w : Fin 3 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV33 N d w) =
      if m < N / 2 - 1 then 2 * (m : ℝ)
      else if m = N / 2 - 1 then (N : ℝ) - 3 + w 0 + w 1
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else (N : ℝ) := by
  rw [singletV3_3_eq_patchVec hN4, patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show N / 2 - 2 + 1 = N / 2 - 1 from by omega, Nat.cast_two]
  split_ifs <;> first | omega | ring

private lemma singletV3_1_r3Sum {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w : Fin 3 → ℝ) :
    TauCeti.prefixSum (N / 2 - 1) (singletV3_1 N d w) +
        TauCeti.prefixSum (N / 2) (singletV3_1 N d w) +
        TauCeti.prefixSum (N / 2 + 1) (singletV3_1 N d w) =
      3 * (N : ℝ) - 4 + 2 * w 0 + w 1 := by
  obtain ⟨k, hk⟩ := id hN
  have hNcast : ((N / 2 - 1 : ℕ) : ℝ) * 2 = (N : ℝ) - 2 := by
    have : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  rw [singletV3_1_prefixSum hN hN4 hd w (N / 2 - 1),
    singletV3_1_prefixSum hN hN4 hd w (N / 2), singletV3_1_prefixSum hN hN4 hd w (N / 2 + 1)]
  split_ifs <;> first | omega | linarith

private lemma singletV3_2_r3Sum {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w : Fin 3 → ℝ) :
    TauCeti.prefixSum (N / 2 - 1) (singletV3_2 N d w) +
        TauCeti.prefixSum (N / 2) (singletV3_2 N d w) +
        TauCeti.prefixSum (N / 2 + 1) (singletV3_2 N d w) =
      3 * (N : ℝ) - 4 + 2 * w 0 + w 1 := by
  obtain ⟨k, hk⟩ := id hN
  have hNcast : ((N / 2 - 1 : ℕ) : ℝ) * 2 = (N : ℝ) - 2 := by
    have : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  rw [singletV3_2_prefixSum hN hN4 hd w (N / 2 - 1),
    singletV3_2_prefixSum hN hN4 hd w (N / 2), singletV3_2_prefixSum hN hN4 hd w (N / 2 + 1)]
  split_ifs <;> first | omega | linarith

private lemma singletV3_3_r3Sum {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    (w : Fin 3 → ℝ) :
    TauCeti.prefixSum (N / 2 - 1) (singletV33 N d w) +
        TauCeti.prefixSum (N / 2) (singletV33 N d w) +
        TauCeti.prefixSum (N / 2 + 1) (singletV33 N d w) =
      3 * (N : ℝ) - 4 + 2 * w 0 + w 1 := by
  rw [singletV3_3_prefixSum hN hN4 hd w (N / 2 - 1),
    singletV3_3_prefixSum hN hN4 hd w (N / 2), singletV3_3_prefixSum hN hN4 hd w (N / 2 + 1)]
  split_ifs <;> first | omega | linarith

/-- **Singlet `r = 3` V-rep = H-rep**: `lam ∈ spectralPolytopeVRep N 0 d 3 w` if and only if
`SatisfiesSingletR3Constraints N d w lam`. -/
theorem singlet_r3_vrep_iff_hrep {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N) (hd : N / 2 + 2 ≤ d)
    {w : Fin 3 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) (hsum : w 0 + w 1 + w 2 = 1)
    {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N 0 d 3 w ↔ SatisfiesSingletR3Constraints N d w lam := by
  let V : Finset (Fin d → ℝ) := {singletV3_1 N d w, singletV3_2 N d w, singletV33 N d w}
  have hVcoe : (V : Set (Fin d → ℝ)) = generatingVertices N 0 d 3 w := by
    rw [generatingVertices_singlet_three hN hN4 hd hsum]; simp [V]
  have hwsum' : ∑ J : Fin 3, w J = 1 := by simpa [Fin.sum_univ_three] using hsum
  have hv_lineup : ∀ v ∈ V, ∃ l : Fin 3 → SpinConfigState N 0 d,
      IsValidLineup l ∧ v = lineupVertex w l := fun v hv ↦ by
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨_, singletLineup3_a_valid hN hN4 hd, singletV3_1_eq_lineupVertex hN hN4 hd hsum⟩
    · exact ⟨_, singletLineup3_b_valid hN hN4 hd, singletV3_2_eq_lineupVertex hN hN4 hd hsum⟩
    · exact ⟨_, singletLineup3_c_valid hN hN4 hd, singletV3_3_eq_lineupVertex hN hN4 hd hsum⟩
  have hVanti : ∀ v ∈ V, Antitone v := fun v hv ↦ by
    obtain ⟨l, hl, rfl⟩ := hv_lineup v hv; exact lineupVertex_antitone hw hw0 hl
  have hVb : ∀ v ∈ V, ∀ i, 0 ≤ v i ∧ v i ≤ 2 := fun v hv i ↦ by
    obtain ⟨l, _, rfl⟩ := hv_lineup v hv; exact lineupVertex_bounds hw0 hwsum' l i
  have hVs : ∀ v ∈ V, ∑ i, v i = (N : ℝ) := fun v hv ↦ by
    obtain ⟨l, _, rfl⟩ := hv_lineup v hv; exact sum_lineupVertex hwsum' l
  rw [spectralPolytopeVRep_def, ← hVcoe, Convex.mem_permOrbitHull_iff_antitone_support hVanti,
    satisfiesSingletR3Constraints_def]
  have hw20 : 0 ≤ w 2 := hw0 2
  have hw10 : 0 ≤ w 1 := hw0 1
  refine ⟨fun hsupp ↦ ?_, fun ⟨hbounds, hsum_dec, hr2, hr3⟩ η hη ↦ ?_⟩
  · obtain ⟨hbounds, hsum_dec⟩ := decSort_sum_and_bounds_of_support hVb hVs hsupp
    refine ⟨hbounds, hsum_dec, ?_, ?_⟩
    · let η₂ := Convex.fundamentalDualVec d ⟨N / 2 - 1, by omega⟩
      obtain ⟨v, hv, hle⟩ := hsupp η₂ (Convex.fundamentalDualVec_antitone d _)
      have hpair : ∀ y : Fin d → ℝ, ∑ i, η₂ i * y i = TauCeti.prefixSum (N / 2) y := fun y ↦ by
        have h := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 1, by omega⟩ : Fin d) y
        dsimp at h; rwa [show N / 2 - 1 + 1 = N / 2 by omega] at h
      rw [hpair, hpair] at hle; refine hle.trans ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [singletV3_1_prefixSum hN hN4 hd w (N / 2)]; split_ifs <;> first | omega | linarith
      · rw [singletV3_2_prefixSum hN hN4 hd w (N / 2)]; split_ifs <;> first | omega | linarith
      · rw [singletV3_3_prefixSum hN hN4 hd w (N / 2)]; split_ifs <;> first | omega | linarith
    · let η₃ := Convex.fundamentalDualVec d ⟨N / 2 - 2, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2 - 1, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2, by omega⟩
      have hη₃ : Antitone η₃ :=
        ((Convex.fundamentalDualVec_antitone d _).add
          (Convex.fundamentalDualVec_antitone d _)).add
          (Convex.fundamentalDualVec_antitone d _)
      obtain ⟨v, hv, hle⟩ := hsupp η₃ hη₃
      have hpair : ∀ y : Fin d → ℝ, ∑ i, η₃ i * y i =
          TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2) y +
            TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
        simp only [η₃, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have ha := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 2, by omega⟩ : Fin d) y
        have hb := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 1, by omega⟩ : Fin d) y
        have hc := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2, by omega⟩ : Fin d) y
        dsimp at ha hb hc
        rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega] at ha
        rw [show N / 2 - 1 + 1 = N / 2 by omega] at hb
        rw [ha, hb, hc]
      rw [hpair, hpair] at hle; refine hle.trans ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [singletV3_1_r3Sum hN hN4 hd w]
      · rw [singletV3_2_r3Sum hN hN4 hd w]
      · rw [singletV3_3_r3Sum hN hN4 hd w]
  · cases d with
    | zero => omega
    | succ d' =>
      let c : Fin d' → ℝ := fun j ↦ η j.castSucc - η j.succ
      have hc0 : ∀ j, 0 ≤ c j := fun j ↦ sub_nonneg.mpr (hη (Fin.castSucc_le_succ j))
      let j₁ : Fin d' := ⟨N / 2 - 2, by omega⟩
      let j₂ : Fin d' := ⟨N / 2 - 1, by omega⟩
      let j₃ : Fin d' := ⟨N / 2, by omega⟩
      have hne12 : N / 2 - 2 ≠ N / 2 - 1 := by omega
      have hne13 : N / 2 - 2 ≠ N / 2 := by omega
      have hne23 : N / 2 - 1 ≠ N / 2 := by omega
      let r₁ : Fin d' → ℝ := fun j ↦ if j.1 = N / 2 - 1 then 1 else 0
      let r₂ : Fin d' → ℝ := fun j ↦
        (if j.1 = N / 2 - 2 then (1 : ℝ) else 0) + (if j.1 = N / 2 - 1 then 1 else 0) +
          (if j.1 = N / 2 then 1 else 0)
      have hr₁_eval : ∀ y : Fin (d' + 1) → ℝ,
          ∑ j : Fin d', r₁ j * TauCeti.prefixSum (j.1 + 1) y =
            TauCeti.prefixSum (N / 2) y := fun y ↦ by
        rw [sum_eRay (by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
        dsimp; rw [show N / 2 - 1 + 1 = N / 2 by omega]
      have hr₂_eval : ∀ y : Fin (d' + 1) → ℝ,
          ∑ j : Fin d', r₂ j * TauCeti.prefixSum (j.1 + 1) y =
            TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2) y +
              TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
        simp only [r₂, add_mul, Finset.sum_add_distrib,
          sum_eRay (show N / 2 - 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
          sum_eRay (show N / 2 - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
          sum_eRay (show N / 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
        rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega, show N / 2 - 1 + 1 = N / 2 by omega]
      have hP_le_2 : ∀ m : ℕ, TauCeti.prefixSum m (TauCeti.decSort lam) ≤ 2 * (m : ℝ) :=
        prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2)
      have hP_le_N : ∀ m : ℕ, TauCeti.prefixSum m (TauCeti.decSort lam) ≤ (N : ℝ) := fun m ↦
        (prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) m).trans_eq hsum_dec
      have hc_cases : (c j₃ ≤ c j₁ ∧ c j₃ ≤ c j₂) ∨ (c j₂ ≤ c j₁ ∧ c j₂ ≤ c j₃) ∨
          (c j₁ ≤ c j₂ ∧ c j₁ ≤ c j₃) := by
        rcases le_total (c j₁) (c j₂) with h12 | h21 <;>
          rcases le_total (c j₁) (c j₃) with h13 | h31 <;>
          rcases le_total (c j₂) (c j₃) with h23 | h32
        · exact Or.inr (Or.inr ⟨h12, h13⟩)
        · exact Or.inr (Or.inr ⟨h12, h13⟩)
        · exact Or.inl ⟨h31, h31.trans h12⟩
        · exact Or.inl ⟨h31, h32⟩
        · exact Or.inr (Or.inl ⟨h21, h23⟩)
        · exact Or.inl ⟨h32.trans h21, h32⟩
        · exact Or.inr (Or.inl ⟨h21, h23⟩)
        · exact Or.inl ⟨h31, h32⟩
      rcases hc_cases with ⟨h31, h32⟩ | ⟨h21, h23⟩ | ⟨h12, h13⟩
      · refine ⟨singletV3_1 N (d' + 1) w, by simp [V], ?_⟩
        refine abel_sum_le_of_cone (by rw [hsum_dec, hVs _ (by simp [V])]) ?_
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * _ ≤ ∑ j : Fin d', c j * _
        refine ray_decomp_two_le (bad := {j₂, j₃}) (r₁ := r₁) (r₂ := r₂) (α₁ := c j₂ - c j₃)
          (α₂ := c j₃) ?_ (sub_nonneg.mpr h32) (hc0 j₃) (fun j ↦ ?_) (fun j hj ↦ ?_) ?_ ?_
        · intro j hj
          have hne2 : j.1 ≠ N / 2 - 1 := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have hne3 : j.1 ≠ N / 2 := fun h ↦
            hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          rw [singletV3_1_prefixSum hN hN4 hd w (j.1 + 1)]
          split_ifs with hm1 hm2 hm3
          · exact hP_le_2 (j.1 + 1)
          · omega
          · omega
          · exact hP_le_N (j.1 + 1)
        · rcases eq_or_ne j j₁ with rfl | hne1
          · simp [r₁, r₂, j₁, hne12, hne13]; linarith
          · rcases eq_or_ne j j₂ with rfl | hne2
            · simp [r₁, r₂, j₂, hne12.symm, hne23]
            · rcases eq_or_ne j j₃ with rfl | hne3
              · simp [r₁, r₂, j₃, hne13.symm, hne23.symm]
              · have hn1 : j.1 ≠ N / 2 - 2 := fun h ↦ hne1 (Fin.ext h)
                have hn2 : j.1 ≠ N / 2 - 1 := fun h ↦ hne2 (Fin.ext h)
                have hn3 : j.1 ≠ N / 2 := fun h ↦ hne3 (Fin.ext h)
                simp only [hn2, ↓reduceIte, mul_zero, hn1, add_zero, hn3, sub_zero, r₁, r₂]
                exact hc0 j
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp [r₁, r₂, j₂, hne12.symm, hne23]
          · simp [r₁, r₂, j₃, hne13.symm, hne23.symm]
        · rw [hr₁_eval, hr₁_eval, singletV3_1_prefixSum hN hN4 hd w (N / 2),
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact hr2
        · rw [hr₂_eval, hr₂_eval, singletV3_1_r3Sum hN hN4 hd w]; linarith
      · refine ⟨singletV3_2 N (d' + 1) w, by simp [V], ?_⟩
        refine abel_sum_le_of_cone (by rw [hsum_dec, hVs _ (by simp [V])]) ?_
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * _ ≤ ∑ j : Fin d', c j * _
        refine ray_decomp_two_le (bad := {j₂}) (r₁ := fun _ ↦ 0) (r₂ := r₂) (α₁ := 0)
          (α₂ := c j₂) ?_ le_rfl (hc0 j₂) (fun j ↦ ?_) (fun j hj ↦ ?_) (by simp) ?_
        · intro j hj
          have hne2 : j.1 ≠ N / 2 - 1 := fun h ↦ hj (Finset.mem_singleton.mpr (Fin.ext h))
          rw [singletV3_2_prefixSum hN hN4 hd w (j.1 + 1)]
          split_ifs with hm1 hm2
          · exact hP_le_2 (j.1 + 1)
          · omega
          · exact hP_le_N (j.1 + 1)
        · rcases eq_or_ne j j₁ with rfl | hne1
          · simp [r₂, j₁, hne12, hne13]; linarith
          · rcases eq_or_ne j j₂ with rfl | hne2
            · simp [r₂, j₂, hne12.symm, hne23]
            · rcases eq_or_ne j j₃ with rfl | hne3
              · simp [r₂, j₃, hne13.symm, hne23.symm]; linarith
              · have hn1 : j.1 ≠ N / 2 - 2 := fun h ↦ hne1 (Fin.ext h)
                have hn2 : j.1 ≠ N / 2 - 1 := fun h ↦ hne2 (Fin.ext h)
                have hn3 : j.1 ≠ N / 2 := fun h ↦ hne3 (Fin.ext h)
                simp only [hn2, ↓reduceIte, mul_zero, hn1, add_zero, hn3, sub_zero, r₂]
                exact hc0 j
        · simp only [Finset.mem_singleton] at hj; subst hj
          simp [r₂, j₂, hne12.symm, hne23]
        · rw [hr₂_eval, hr₂_eval, singletV3_2_r3Sum hN hN4 hd w]; linarith
      · refine ⟨singletV33 N (d' + 1) w, by simp [V], ?_⟩
        refine abel_sum_le_of_cone (by rw [hsum_dec, hVs _ (by simp [V])]) ?_
        simp_rw [prefixSum_castSucc_eq_sum_Iic]
        change ∑ j : Fin d', c j * _ ≤ ∑ j : Fin d', c j * _
        refine ray_decomp_two_le (bad := {j₁}) (r₁ := fun _ ↦ 0) (r₂ := r₂) (α₁ := 0)
          (α₂ := c j₁) ?_ le_rfl (hc0 j₁) (fun j ↦ ?_) (fun j hj ↦ ?_) (by simp) ?_
        · intro j hj
          have hne1 : j.1 ≠ N / 2 - 2 := fun h ↦ hj (Finset.mem_singleton.mpr (Fin.ext h))
          rw [singletV3_3_prefixSum hN hN4 hd w (j.1 + 1)]
          split_ifs with hm1 hm2 hm3
          · exact hP_le_2 (j.1 + 1)
          · omega
          · rw [hm3]; exact hr2
          · exact hP_le_N (j.1 + 1)
        · rcases eq_or_ne j j₁ with rfl | hne1
          · simp [r₂, j₁, hne12, hne13]
          · rcases eq_or_ne j j₂ with rfl | hne2
            · simp [r₂, j₂, hne12.symm, hne23]; linarith
            · rcases eq_or_ne j j₃ with rfl | hne3
              · simp [r₂, j₃, hne13.symm, hne23.symm]; linarith
              · have hn1 : j.1 ≠ N / 2 - 2 := fun h ↦ hne1 (Fin.ext h)
                have hn2 : j.1 ≠ N / 2 - 1 := fun h ↦ hne2 (Fin.ext h)
                have hn3 : j.1 ≠ N / 2 := fun h ↦ hne3 (Fin.ext h)
                simp only [hn2, ↓reduceIte, mul_zero, hn1, add_zero, hn3, sub_zero, r₂]
                exact hc0 j
        · simp only [Finset.mem_singleton] at hj; subst hj
          simp [r₂, j₁, hne12, hne13]
        · rw [hr₂_eval, hr₂_eval, singletV3_3_r3Sum hN hN4 hd w]; linarith

/-- **Hierarchy reduction (`r = 3` to `r = 2`)**: when `w 2 = 0` and `w 0 + w 1 + w 2 = 1`,
`SatisfiesSingletR3Constraints` is equivalent to `SatisfiesSingletR2Constraints` for
`![w 0, w 1]`. -/
theorem satisfiesSingletR3Constraints_zero_last_iff {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    {w : Fin 3 → ℝ} (hw2 : w 2 = 0) (hsum : w 0 + w 1 + w 2 = 1) {lam : Fin d → ℝ} :
    SatisfiesSingletR3Constraints N d w lam ↔
      SatisfiesSingletR2Constraints N d ![w 0, w 1] lam := by
  rw [satisfiesSingletR3Constraints_def, satisfiesSingletR2Constraints_def]
  simp only [Matrix.cons_val_zero]
  refine ⟨fun ⟨hb, hs, hr2, _⟩ ↦ ⟨hb, hs, hr2⟩, fun ⟨hb, hs, hr2⟩ ↦ ⟨hb, hs, hr2, ?_⟩⟩
  have h1 : TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) ≤ (N : ℝ) - 2 := by
    have hle := prefixSum_le_two_mul_of_le_two (fun i ↦ (hb i).2) (N / 2 - 1)
    obtain ⟨k, hk⟩ := id hN
    have hcast : 2 * ((N / 2 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hNcast : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
      linarith
    linarith
  have h3 : TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤ (N : ℝ) :=
    (prefixSum_le_sum_of_nonneg (fun i ↦ (hb i).1) (N / 2 + 1)).trans_eq hs
  linarith

end SingletR3

/-! ### 2. Figure 8 Witnesses and `S = 0, r = 3` Majorization-Inclusion Repair -/

section Fig8AndCounterexample

private lemma antitone_fin3_of {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

private lemma antitone_fin4_of {a b c e : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hce : e ≤ c) :
    Antitone (![a, b, c, e] : Fin 4 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

/-- **Figure 8 singlet polytope witnesses (`N = d = 4, S = 0`)**: explicit points separating the
Pauli octahedron, the `r = 2` polytope (`w = (0.6, 0.4, 0)`), and the `r = 3` polytopes
(`w = (0.5, 0.3, 0.2)` and `w = (1/3, 1/3, 1/3)`). -/
theorem fig8_singlet_polytope_witnesses :
    (![(2 : ℝ), 8 / 5, 2 / 5, 0] ∈ spectralPolytopeVRep 4 0 4 2 ![3 / 5, 2 / 5]) ∧
    (![(2 : ℝ), 2, 0, 0] ∉ spectralPolytopeVRep 4 0 4 2 ![3 / 5, 2 / 5]) ∧
    (singletV3_1 4 4 ![1 / 2, 3 / 10, 1 / 5] ∈
      spectralPolytopeVRep 4 0 4 3 ![1 / 2, 3 / 10, 1 / 5]) ∧
    (![(2 : ℝ), 3 / 2, 1 / 2, 0] ∈ spectralPolytopeVRep 4 0 4 2 ![1 / 2, 1 / 2]) ∧
    (![(2 : ℝ), 3 / 2, 1 / 2, 0] ∉ spectralPolytopeVRep 4 0 4 3 ![1 / 2, 3 / 10, 1 / 5]) ∧
    (![(2 : ℝ), 1, 1, 0] ∈ spectralPolytopeVRep 4 0 4 3 ![1 / 3, 1 / 3, 1 / 3]) ∧
    (singletV3_1 4 4 ![1 / 2, 3 / 10, 1 / 5] ∉
      spectralPolytopeVRep 4 0 4 3 ![1 / 3, 1 / 3, 1 / 3]) := by
  have hwL : Antitone (![3 / 5, 2 / 5] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hw2 : Antitone (![1 / 2, 1 / 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num
  have hwM : Antitone (![1 / 2, 3 / 10, 1 / 5] : Fin 3 → ℝ) :=
    antitone_fin3_of (by norm_num) (by norm_num)
  have hwR : Antitone (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) :=
    antitone_fin3_of (by norm_num) (by norm_num)
  have hanti1 : Antitone (![(2 : ℝ), 8 / 5, 2 / 5, 0] : Fin 4 → ℝ) :=
    antitone_fin4_of (by norm_num) (by norm_num) (by norm_num)
  have hanti2 : Antitone (![(2 : ℝ), 2, 0, 0] : Fin 4 → ℝ) :=
    antitone_fin4_of (by norm_num) (by norm_num) (by norm_num)
  have hanti3 : Antitone (![(2 : ℝ), 3 / 2, 1 / 2, 0] : Fin 4 → ℝ) :=
    antitone_fin4_of (by norm_num) (by norm_num) (by norm_num)
  have hanti4 : Antitone (![(2 : ℝ), 1, 1, 0] : Fin 4 → ℝ) :=
    antitone_fin4_of (by norm_num) (by norm_num) (by norm_num)
  have hv1_eq : singletV3_1 4 4 ![1 / 2, 3 / 10, 1 / 5] = ![(2 : ℝ), 3 / 2, 3 / 10, 1 / 5] := by
    ext i; fin_cases i <;> norm_num [singletV3_1_apply]
  have hanti_v1 : Antitone (singletV3_1 4 4 ![1 / 2, 3 / 10, 1 / 5]) := by
    rw [hv1_eq]; exact antitone_fin4_of (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [singlet_r2_vrep_iff_hrep ⟨2, rfl⟩ (by decide) (by decide) hwL
        (fun i ↦ by fin_cases i <;> norm_num) (by norm_num),
      satisfiesSingletR2Constraints_def, TauCeti.decSort_eq_self_of_antitone hanti1]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], ?_⟩
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num
  · rw [singlet_r2_vrep_iff_hrep ⟨2, rfl⟩ (by decide) (by decide) hwL
        (fun i ↦ by fin_cases i <;> norm_num) (by norm_num),
      satisfiesSingletR2Constraints_def, TauCeti.decSort_eq_self_of_antitone hanti2]
    rintro ⟨_, _, h2⟩
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four] at h2; norm_num at h2
  · rw [spectralPolytopeVRep_def,
      generatingVertices_singlet_three ⟨2, rfl⟩ (by decide) (by decide) (by norm_num)]
    exact Convex.subset_permOrbitHull _ (by simp)
  · rw [singlet_r2_vrep_iff_hrep ⟨2, rfl⟩ (by decide) (by decide) hw2
        (fun i ↦ by fin_cases i <;> norm_num) (by norm_num),
      satisfiesSingletR2Constraints_def, TauCeti.decSort_eq_self_of_antitone hanti3]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], ?_⟩
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num
  · rw [singlet_r3_vrep_iff_hrep ⟨2, rfl⟩ (by decide) (by decide) hwM
        (fun i ↦ by fin_cases i <;> norm_num) (by norm_num),
      satisfiesSingletR3Constraints_def, TauCeti.decSort_eq_self_of_antitone hanti3]
    rintro ⟨_, _, _, h3⟩
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four] at h3; norm_num at h3
  · rw [singlet_r3_vrep_iff_hrep ⟨2, rfl⟩ (by decide) (by decide) hwR
        (fun i ↦ by fin_cases i <;> norm_num) (by norm_num),
      satisfiesSingletR3Constraints_def, TauCeti.decSort_eq_self_of_antitone hanti4]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], ?_, ?_⟩
    · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num
    · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]; norm_num
  · rw [singlet_r3_vrep_iff_hrep ⟨2, rfl⟩ (by decide) (by decide) hwR
        (fun i ↦ by fin_cases i <;> norm_num) (by norm_num),
      satisfiesSingletR3Constraints_def, TauCeti.decSort_eq_self_of_antitone hanti_v1, hv1_eq]
    rintro ⟨_, _, h2, _⟩
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four] at h2; norm_num at h2

/-- **Sharp `S = 0, r = 3` polytope-inclusion characterization**: for nonnegative antitone
normalized weights `w', w : Fin 3 → ℝ`, `Σ_{N,0}(w') ⊆ Σ_{N,0}(w)` holds if and only if
`w' 0 ≤ w 0` and `2 * w' 0 + w' 1 ≤ 2 * w 0 + w 1`. -/
theorem singlet_r3_polytope_subset_iff {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    (hd : N / 2 + 2 ≤ d) {w' w : Fin 3 → ℝ} (hw' : Antitone w') (hw'0 : ∀ J, 0 ≤ w' J)
    (hw'sum : w' 0 + w' 1 + w' 2 = 1) (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J)
    (hwsum : w 0 + w 1 + w 2 = 1) :
    spectralPolytopeVRep N 0 d 3 w' ⊆ spectralPolytopeVRep N 0 d 3 w ↔
      w' 0 ≤ w 0 ∧ 2 * w' 0 + w' 1 ≤ 2 * w 0 + w 1 := by
  refine ⟨fun hsub ↦ ?_, fun ⟨h0, h1⟩ x hx ↦ ?_⟩
  · have hv'mem : singletV3_1 N d w' ∈ spectralPolytopeVRep N 0 d 3 w' := by
      rw [spectralPolytopeVRep_def, generatingVertices_singlet_three hN hN4 hd hw'sum]
      exact Convex.subset_permOrbitHull _ (by simp)
    have hvm := (singlet_r3_vrep_iff_hrep hN hN4 hd hw hw0 hwsum).mp (hsub hv'mem)
    rw [satisfiesSingletR3Constraints_def] at hvm
    have hv'anti : Antitone (singletV3_1 N d w') := by
      rw [singletV3_1_eq_lineupVertex hN hN4 hd hw'sum]
      exact lineupVertex_antitone hw' hw'0 (singletLineup3_a_valid hN hN4 hd)
    rw [TauCeti.decSort_eq_self_of_antitone hv'anti,
      singletV3_1_prefixSum hN hN4 hd w' (N / 2 - 1),
      singletV3_1_prefixSum hN hN4 hd w' (N / 2),
      singletV3_1_prefixSum hN hN4 hd w' (N / 2 + 1)] at hvm
    obtain ⟨_, _, hr2, hr3⟩ := hvm
    have hr2' : (N : ℝ) - 1 + w' 0 ≤ (N : ℝ) - 1 + w 0 := by
      simpa [lt_irrefl] using hr2
    have hNcast : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by
      obtain ⟨k, hk⟩ := id hN; exact_mod_cast (by omega : N / 2 * 2 = N)
    have hN2sub1 : ((N / 2 - 1 : ℕ) : ℝ) * 2 = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    split_ifs at hr3 <;> first | omega | exact ⟨by linarith, by linarith⟩
  · rw [singlet_r3_vrep_iff_hrep hN hN4 hd hw' hw'0 hw'sum,
      satisfiesSingletR3Constraints_def] at hx
    rw [singlet_r3_vrep_iff_hrep hN hN4 hd hw hw0 hwsum, satisfiesSingletR3Constraints_def]
    exact ⟨hx.1, hx.2.1, hx.2.2.1.trans (by linarith), hx.2.2.2.trans (by linarith)⟩

/-- **Counterexample to `Σ(w') ⊆ Σ(w) → w' ≺ w` (`S = 0, r = 3`, `N = d = 4`)**: with
`w' = (2/5, 2/5, 1/5)` and `w = (9/20, 31/100, 6/25)`, we have `Σ_{4,0}(w') ⊆ Σ_{4,0}(w)` even
though `w'` is not majorized by `w`. -/
theorem sig_r3_polytope_subset_not_majorizedBy :
    let w' : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]
    let w : Fin 3 → ℝ := ![9 / 20, 31 / 100, 6 / 25]
    Antitone w' ∧ (∀ J, 0 ≤ w' J) ∧ (∑ J, w' J = 1) ∧
      Antitone w ∧ (∀ J, 0 ≤ w J) ∧ (∑ J, w J = 1) ∧
      spectralPolytopeVRep 4 0 4 3 w' ⊆ spectralPolytopeVRep 4 0 4 3 w ∧
      ¬ TauCeti.MajorizedBy w' w := by
  intro w' w
  have hw' : Antitone w' := antitone_fin3_of (by norm_num) (by norm_num)
  have hw : Antitone w := antitone_fin3_of (by norm_num) (by norm_num)
  have hw'0 : ∀ J, 0 ≤ w' J := fun J ↦ by fin_cases J <;> norm_num [w']
  have hw0 : ∀ J, 0 ≤ w J := fun J ↦ by fin_cases J <;> norm_num [w]
  have hw'sum : ∑ J, w' J = 1 := by norm_num [Fin.sum_univ_three, w']
  have hwsum : ∑ J, w J = 1 := by norm_num [Fin.sum_univ_three, w]
  refine ⟨hw', hw'0, hw'sum, hw, hw0, hwsum, ?_, ?_⟩
  · rw [singlet_r3_polytope_subset_iff ⟨2, rfl⟩ (by decide) (by decide)
      hw' hw'0 (by norm_num [w']) hw hw0 (by norm_num [w])]
    norm_num [w', w]
  · intro hmaj
    have h2 := TauCeti.weaklySubmajorizedBy_def.mp hmaj.weaklySubmajorizedBy 2
    rw [TauCeti.decSort_eq_self_of_antitone hw', TauCeti.decSort_eq_self_of_antitone hw] at h2
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_three] at h2
    norm_num [w', w] at h2

end Fig8AndCounterexample

end Papers.arxiv_2412_01805
