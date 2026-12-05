module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski, "A
   Unified Stability Theory for Classical and Monotone Markov Chains", arXiv:2410.00472,
   https://arxiv.org/abs/2410.00472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.Coupling.PolishMonotoneCoupling
public import PaperLib.Topology.Order.Nachbin
public import Papers.arxiv_2410_00472.Defs

import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Monotone Test-Function Suprema, Separation Criteria, and Measure Domination

This module formalizes Section 3.1 (`\label{s:otg}`,
`\eqref{eq:cfs2}`, `\eqref{eq:chho}`) and Lemma A.1 of Kamihigashi and Stachurski
(`arXiv:2410.00472`):

1. **Monotone test-function suprema (`\label{l:cfs}`, `\eqref{eq:cfs2}`, `\eqref{eq:chho}`)**:
   equality of `sup_{I ∈ iB} l(I)` and `sup_{h ∈ iH₀} l(h)` for signed measures via uniform level
   discretization, symmetry of `sup_{h ∈ iH} |l(h)|`, the factor-of-two identity
   `sup_{h ∈ iH} l(h) = 2 * sup_{h ∈ iH₀} l(h)` when `l(S) = 0`, and specializations connecting
   `ProbabilityTheory.upperSetDiscrepancy` to `iH₀` and `iH`.
2. **Test-function characterizations of stochastic dominance**: equivalence of `μ ≼_sd ν` with
   `μ(S) = ν(S)` and integral inequalities over `iH₀` or `iH`.
3. **Continuous `[0, 1]` domination and separation**:
   `μ ≤ ν` from `μ(h) ≤ ν(h)` for all continuous `h ∈ H₀`, unconditional closed-upper-set
   determination and antisymmetry of `≼_sd` on partially ordered Polish spaces, and the sharp
   continuous-monotone determination theorem under `[Order.IsNormallyOrderedSpace S]` (see
   `RemarkCounterexample.lean` and `README.md#formalization-notes` for the Polish counterexample
   without ordered
   normality).

## Main declarations

* `Papers.arxiv_2410_00472.sSup_upperSet_eq_sSup_isMonoUnitNonneg`,
  `Papers.arxiv_2410_00472.sSup_abs_isMonoUnitBounded_eq_max`,
  `Papers.arxiv_2410_00472.sSup_isMonoUnitBounded_eq_two_mul_isMonoUnitNonneg`
* `Papers.arxiv_2410_00472.upperSetDiscrepancy_eq_sSup_isMonoUnitNonneg`,
  `Papers.arxiv_2410_00472.two_mul_upperSetDiscrepancy_eq_sSup_isMonoUnitBounded`
* `Papers.arxiv_2410_00472.isStochasticallyDominated_iff_forall_isMonoUnitNonneg`,
  `Papers.arxiv_2410_00472.isStochasticallyDominated_iff_forall_isMonoUnitBounded`
* `Papers.arxiv_2410_00472.measure_le_of_forall_continuous_isUnitNonneg`,
  `Papers.arxiv_2410_00472.eq_of_forall_isClosed_isUpperSet_measureReal_eq`,
  `Papers.arxiv_2410_00472.eq_of_isStochasticallyDominated_comm`,
  `Papers.arxiv_2410_00472.eq_of_forall_continuous_isMonoUnitBounded_integral_eq`

## Source correspondence

`tov4.tex` (`arXiv:2410.00472`):
* `\label{s:otg}` (lines 497–503): `isStochasticallyDominated_iff_forall_isMonoUnitNonneg`,
  `isStochasticallyDominated_iff_forall_isMonoUnitBounded`.
* `\label{r:sfe}` (lines 509–516): `eq_of_forall_isClosed_isUpperSet_measureReal_eq`,
  `eq_of_isStochasticallyDominated_comm`,
  `eq_of_forall_continuous_isMonoUnitBounded_integral_eq`.
* `\label{l:cfs}`, `\label{eq:cfs2}` (lines 519–534, proof lines 1688–1811):
  `sSup_upperSet_eq_sSup_isMonoUnitNonneg`, `sSup_abs_isMonoUnitBounded_eq_max`.
* `\label{eq:chho}` (lines 539–546): `sSup_isMonoUnitBounded_eq_two_mul_isMonoUnitNonneg`,
  `two_mul_upperSetDiscrepancy_eq_sSup_isMonoUnitBounded`.
* `\label{cal}` (lines 1974–2019): `measure_le_of_forall_continuous_isUnitNonneg`.

## Formalization Notes

In Remark 3.1 (`\label{r:sfe}`, `tov4.tex` lines 511–514), the closed-upper-set determination
(`μ(C) = ν(C)` for all `C ∈ iC` implies `μ = ν`) and antisymmetry of `≼_sd` hold unconditionally
on every partially ordered Polish space, whereas the parenthetical equivalence with agreement on
all continuous `h ∈ ibS` requires Nachbin's ordered normality `[Order.IsNormallyOrderedSpace S]`
(proved below as `eq_of_forall_continuous_isMonoUnitBounded_integral_eq`; see
`RemarkCounterexample.lean` and `README.md#formalization-notes` for a Polish Borel counterexample
without ordered
normality).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00472

open MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal BigOperators

/-! ### Monotone Test-Function Suprema (`\label{l:cfs}`, `\eqref{eq:cfs2}`, `\eqref{eq:chho}`) -/

section MonotoneSuprema

variable {S : Type*} [MeasurableSpace S] [Preorder S]

/-- First identity of Lemma 3.2: for any signed measure `l : SignedMeasure S`,
`sup_{I ∈ iB} l(I) = sup_{h ∈ iH₀} l(h)`. -/
theorem sSup_upperSet_eq_sSup_isMonoUnitNonneg (l : SignedMeasure S) :
    sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = l I} =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = signedIntegral l h} := by
  set U : Set ℝ := {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = l I}
  set V : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = signedIntegral l h}
  have hU_ne : U.Nonempty := ⟨0, ∅, MeasurableSet.empty, isUpperSet_empty, by simp⟩
  have hV_ne : V.Nonempty := ⟨0, 0, isMonoUnitNonneg_zero, by simp⟩
  have hV_bdd : BddAbove V := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    exact (le_abs_self _).trans
      (abs_signedIntegral_le_totalVariation l
        (isUnitBounded_iff_abs.1 (isMonoUnitNonneg_iff.1 hh).2.isUnitBounded).2)⟩
  have hU_sub_V : U ⊆ V := by
    rintro _ ⟨I, hI, hUp, rfl⟩
    exact ⟨I.indicator (1 : S → ℝ), isMonoUnitNonneg_indicator hI hUp,
      (signedIntegral_indicator l hI).symm⟩
  have hU_bdd : BddAbove U := hV_bdd.mono hU_sub_V
  apply le_antisymm
  · exact csSup_le_csSup hV_bdd hU_ne hU_sub_V
  · refine csSup_le hV_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
    obtain ⟨hh_meas, hh_bounds⟩ := isUnitNonneg_iff.1 hh_unit
    have hstep : ∀ n : ℕ, 0 < n →
        signedIntegral l h ≤ sSup U + l.totalVariation.real Set.univ / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      let I : Fin n → Set S := fun j ↦ {x : S | (((j : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) ≤ h x}
      have hI_meas : ∀ j : Fin n, MeasurableSet (I j) := fun j ↦
        measurableSet_le measurable_const hh_meas
      have hI_upper : ∀ j : Fin n, IsUpperSet (I j) := fun j _ _ hxy hx ↦
        le_trans hx (hh_mono hxy)
      let hn_fun : S → ℝ := fun x ↦ ((n : ℝ)⁻¹) * ∑ j : Fin n, (I j).indicator (1 : S → ℝ) x
      have h_int_pos : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Integrable ((I j).indicator (1 : S → ℝ)) l.toJordanDecomposition.posPart := fun j _ ↦
        (isUnitNonneg_indicator (hI_meas j)).integrable _
      have h_int_neg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          Integrable ((I j).indicator (1 : S → ℝ)) l.toJordanDecomposition.negPart := fun j _ ↦
        (isUnitNonneg_indicator (hI_meas j)).integrable _
      have h_hn_val : signedIntegral l hn_fun = ((n : ℝ)⁻¹) * ∑ j : Fin n, l (I j) := by
        rw [signedIntegral_smul, signedIntegral_finset_sum l Finset.univ _ h_int_pos h_int_neg]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ signedIntegral_indicator l (hI_meas j)
      have h_hn_le : signedIntegral l hn_fun ≤ sSup U := by
        rw [h_hn_val]
        have hsum_le : ∑ j : Fin n, l (I j) ≤ ∑ _j : Fin n, sSup U :=
          Finset.sum_le_sum fun j _ ↦ le_csSup hU_bdd ⟨I j, hI_meas j, hI_upper j, rfl⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        calc ((n : ℝ)⁻¹) * ∑ j : Fin n, l (I j)
            ≤ ((n : ℝ)⁻¹) * ((n : ℝ) * sSup U) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)
          _ = sSup U := by field_simp [hn_pos.ne']
      have h_diff_bound : ∀ x : S, |h x - hn_fun x| ≤ (n : ℝ)⁻¹ := by
        intro x
        set k : ℕ := Nat.floor ((n : ℝ) * h x)
        have hnx_nn : 0 ≤ (n : ℝ) * h x := mul_nonneg hn_pos.le (hh_bounds x).1
        have hcard : ∑ j : Fin n, (I j).indicator (1 : S → ℝ) x = (k : ℝ) := by
          have hmem : ∀ j : Fin n, x ∈ I j ↔ (j : ℕ) + 1 ≤ k := fun j ↦ by
            simp only [I, Set.mem_ofPred_eq, div_le_iff₀ hn_pos]
            rw [mul_comm (h x) (n : ℝ)]
            exact (Nat.le_floor_iff hnx_nn).symm
          have hsum_ind : ∑ j : Fin n, (I j).indicator (1 : S → ℝ) x =
              ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 ≤ k).card : ℝ) := by
            trans ∑ j : Fin n, if (j : ℕ) + 1 ≤ k then (1 : ℝ) else 0
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : x ∈ I j
              · rw [indicator_of_mem hj, Pi.one_apply, ite_eq_left ((hmem j).1 hj)]
              · rw [indicator_of_notMem hj, ite_eq_right (mt (hmem j).2 hj)]
            · simp [Finset.sum_boole]
          rw [hsum_ind]
          congr 1
          have hk_le_n : k ≤ n := Nat.floor_le_of_le (by nlinarith [(hh_bounds x).2])
          have hbij : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 ≤ k).card =
              (Finset.range k).card := by
            refine Finset.card_bij (fun j _ ↦ (j : ℕ))
              (fun j hj ↦ Finset.mem_range.2 (Nat.lt_of_succ_le (Finset.mem_filter.1 hj).2))
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
            have hmk : m < k := Finset.mem_range.1 hm
            exact ⟨⟨m, lt_of_lt_of_le hmk hk_le_n⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_le_of_lt hmk⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have hhn_eq : hn_fun x = (k : ℝ) / (n : ℝ) := by simp [hn_fun, hcard, inv_mul_eq_div]
        rw [hhn_eq, abs_le]
        have hk_le : (k : ℝ) ≤ (n : ℝ) * h x := Nat.floor_le hnx_nn
        have hk_lt : (n : ℝ) * h x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        constructor
        · have h1 : (k : ℝ) / (n : ℝ) ≤ h x := (div_le_iff₀ hn_pos).2 (by linarith)
          linarith [inv_nonneg.2 hn_pos.le]
        · have h2 : h x ≤ ((k : ℝ) + 1) / (n : ℝ) := (le_div_iff₀ hn_pos).2 (by linarith)
          rw [add_div, one_div] at h2
          linarith
      have h_diff_int : signedIntegral l h - signedIntegral l hn_fun =
          signedIntegral l (h - hn_fun) :=
        (signedIntegral_sub l (hh_unit.integrable _) (hh_unit.integrable _)
          ((integrable_finsetSum Finset.univ h_int_pos).const_mul _)
          ((integrable_finsetSum Finset.univ h_int_neg).const_mul _)).symm
      have h_err : signedIntegral l (h - hn_fun) ≤ l.totalVariation.real Set.univ / (n : ℝ) :=
        (le_abs_self _).trans ((abs_signedIntegral_le_mul_totalVariation l (inv_nonneg.2 hn_pos.le)
          h_diff_bound).trans_eq (inv_mul_eq_div _ _))
      linarith
    by_contra hlt
    push Not at hlt
    set ε : ℝ := signedIntegral l h - sSup U
    have hε : 0 < ε := sub_pos.2 hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (l.totalVariation.real Set.univ / ε)
    have hn_pos : 0 < n :=
      Nat.cast_pos.1 (lt_of_le_of_lt (div_nonneg measureReal_nonneg hε.le) hn)
    have hbound := hstep n hn_pos
    have hlt_eps : l.totalVariation.real Set.univ / (n : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.2 hn_pos)]; linarith [(div_lt_iff₀ hε).1 hn]
    linarith

/-- Second identity of Lemma 3.2: for any signed measure `l : SignedMeasure S`,
`sup_{h ∈ iH} |l(h)| = max (sup_{h ∈ iH} l(h)) (sup_{h ∈ iH} (-l)(h))`. -/
theorem sSup_abs_isMonoUnitBounded_eq_max (l : SignedMeasure S) :
    sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |signedIntegral l h|} =
      max (sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h})
          (sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral (-l) h}) := by
  set A : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = |signedIntegral l h|}
  set B₁ : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h}
  set B₂ : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral (-l) h}
  have hA_ne : A.Nonempty := ⟨0, 0, isMonoUnitBounded_zero, by simp⟩
  have hB₁_ne : B₁.Nonempty := ⟨0, 0, isMonoUnitBounded_zero, by simp⟩
  have hB₂_ne : B₂.Nonempty := ⟨0, 0, isMonoUnitBounded_zero, by simp⟩
  have hA_bdd : BddAbove A := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    exact abs_signedIntegral_le_totalVariation l
      (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2⟩
  have hB₁_bdd : BddAbove B₁ := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    exact (le_abs_self _).trans
      (abs_signedIntegral_le_totalVariation l
        (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2)⟩
  have hB₂_bdd : BddAbove B₂ := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    rw [signedIntegral_neg_left]
    exact (neg_le_abs _).trans
      (abs_signedIntegral_le_totalVariation l
        (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2)⟩
  apply le_antisymm
  · refine csSup_le hA_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [abs_eq_max_neg]
    exact max_le (le_max_of_le_left (le_csSup hB₁_bdd ⟨h, hh, rfl⟩))
      (le_max_of_le_right (le_csSup hB₂_bdd ⟨h, hh, (signedIntegral_neg_left l h).symm⟩))
  · refine max_le (csSup_le hB₁_ne ?_) (csSup_le hB₂_ne ?_)
    · rintro _ ⟨h, hh, rfl⟩
      exact (le_abs_self _).trans (le_csSup hA_bdd ⟨h, hh, rfl⟩)
    · rintro _ ⟨h, hh, rfl⟩
      rw [signedIntegral_neg_left]
      exact (neg_le_abs _).trans (le_csSup hA_bdd ⟨h, hh, rfl⟩)

/-- Identity `\eqref{eq:chho}`: for a signed measure `l : SignedMeasure S` with `l Set.univ = 0`,
`sup_{h ∈ iH} l(h) = 2 * sup_{h ∈ iH₀} l(h)`. -/
theorem sSup_isMonoUnitBounded_eq_two_mul_isMonoUnitNonneg (l : SignedMeasure S)
    (hl : l Set.univ = 0) :
    sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h} =
      2 * sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = signedIntegral l h} := by
  set B : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = signedIntegral l h}
  set C : Set ℝ := {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = signedIntegral l h}
  have hB_ne : B.Nonempty := ⟨0, 0, isMonoUnitBounded_zero, by simp⟩
  have hC_ne : C.Nonempty := ⟨0, 0, isMonoUnitNonneg_zero, by simp⟩
  have hB_bdd : BddAbove B := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    exact (le_abs_self _).trans
      (abs_signedIntegral_le_totalVariation l
        (isUnitBounded_iff_abs.1 (isMonoUnitBounded_iff.1 hh).2).2)⟩
  have hC_bdd : BddAbove C := ⟨l.totalVariation.real Set.univ, by
    rintro _ ⟨h, hh, rfl⟩
    exact (le_abs_self _).trans
      (abs_signedIntegral_le_totalVariation l
        (isUnitBounded_iff_abs.1 (isMonoUnitNonneg_iff.1 hh).2.isUnitBounded).2)⟩
  have h_shift : ∀ g : S → ℝ, IsUnitBounded g →
      signedIntegral l (fun x ↦ g x + 1) = signedIntegral l g := fun g hg ↦ by
    have hadd := signedIntegral_add l (hg.integrable _) (hg.integrable _)
      (integrable_const 1) (integrable_const 1)
    change signedIntegral l (g + fun _ ↦ (1 : ℝ)) = _ at hadd
    rw [signedIntegral_const, hl, mul_zero, add_zero] at hadd
    exact hadd
  apply le_antisymm
  · refine csSup_le hB_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitBounded_iff.1 hh
    obtain ⟨hh_meas, hh_bounds⟩ := isUnitBounded_iff.1 hh_unit
    let g : S → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (h x + 1)
    have hg : IsMonoUnitNonneg g := isMonoUnitNonneg_iff.2
      ⟨fun x y hxy ↦ by have := hh_mono hxy; dsimp [g]; linarith,
        isUnitNonneg_iff.2 ⟨(hh_meas.add measurable_const).const_mul _, fun x ↦ by
          have := hh_bounds x; dsimp [g]; constructor <;> linarith⟩⟩
    have hval : signedIntegral l h = 2 * signedIntegral l g := by
      rw [signedIntegral_smul, h_shift h hh_unit]
      ring
    rw [hval]
    exact mul_le_mul_of_nonneg_left (le_csSup hC_bdd ⟨g, hg, rfl⟩) zero_le_two
  · have hhalf : sSup C ≤ sSup B / 2 := by
      refine csSup_le hC_ne ?_
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨hg_mono, hg_unit⟩ := isMonoUnitNonneg_iff.1 hg
      obtain ⟨hg_meas, hg_bounds⟩ := isUnitNonneg_iff.1 hg_unit
      let h : S → ℝ := fun x ↦ 2 * g x - 1
      have hh : IsMonoUnitBounded h := isMonoUnitBounded_iff.2
        ⟨fun x y hxy ↦ by have := hg_mono hxy; dsimp [h]; linarith,
          isUnitBounded_iff.2 ⟨(hg_meas.const_mul 2).sub measurable_const, fun x ↦ by
            have := hg_bounds x; dsimp [h]; constructor <;> linarith⟩⟩
      have hval : signedIntegral l h = 2 * signedIntegral l g := by
        have hsub := signedIntegral_sub l ((hg_unit.integrable _).const_mul 2)
          ((hg_unit.integrable _).const_mul 2) (integrable_const 1) (integrable_const 1)
        change signedIntegral l (fun x ↦ 2 * g x - 1) =
          signedIntegral l (fun x ↦ 2 * g x) - signedIntegral l (fun _ ↦ (1 : ℝ)) at hsub
        rw [hsub, signedIntegral_smul, signedIntegral_const, hl, mul_zero, sub_zero]
      have hle : 2 * signedIntegral l g ≤ sSup B := by
        rw [← hval]
        exact le_csSup hB_bdd ⟨h, hh, rfl⟩
      linarith
    linarith

/-- For finite measures `μ` and `ν`, `upperSetDiscrepancy μ ν` equals the supremum of
`∫ h ∂μ - ∫ h ∂ν` over `h ∈ iH₀`. -/
theorem upperSetDiscrepancy_eq_sSup_isMonoUnitNonneg (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = ∫ x, h x ∂μ - ∫ x, h x ∂ν} := by
  set l := μ.toSignedMeasure - ν.toSignedMeasure
  have h1 : upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ I : Set S, MeasurableSet I ∧ IsUpperSet I ∧ r = l I} := by
    rw [upperSetDiscrepancy_def]
    congr 1; ext r; constructor
    · rintro ⟨I, hI, hUp, rfl⟩
      exact ⟨I, hI, hUp, (Measure.toSignedMeasure_sub_apply hI).symm⟩
    · rintro ⟨I, hI, hUp, rfl⟩
      exact ⟨I, hI, hUp, Measure.toSignedMeasure_sub_apply hI⟩
  rw [h1, sSup_upperSet_eq_sSup_isMonoUnitNonneg]
  congr 1; ext r; constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
    exact ⟨h, hh, signedIntegral_sub_toSignedMeasure (isUnitNonneg_iff.1 hh_unit).1
      (isUnitBounded_iff_abs.1 hh_unit.isUnitBounded).2⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
    exact ⟨h, hh, (signedIntegral_sub_toSignedMeasure (isUnitNonneg_iff.1 hh_unit).1
      (isUnitBounded_iff_abs.1 hh_unit.isUnitBounded).2).symm⟩

/-- For equal-mass finite measures `μ` and `ν`, `2 * upperSetDiscrepancy μ ν` equals the supremum
of `∫ h ∂μ - ∫ h ∂ν` over `h ∈ iH`. -/
theorem two_mul_upperSetDiscrepancy_eq_sSup_isMonoUnitBounded (μ ν : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    2 * upperSetDiscrepancy μ ν =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitBounded h ∧ r = ∫ x, h x ∂μ - ∫ x, h x ∂ν} := by
  set l := μ.toSignedMeasure - ν.toSignedMeasure
  have hl_zero : l Set.univ = 0 := by
    rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ, measureReal_def, measureReal_def,
      hmass, sub_self]
  have h1 : sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = ∫ x, h x ∂μ - ∫ x, h x ∂ν} =
      sSup {r : ℝ | ∃ h : S → ℝ, IsMonoUnitNonneg h ∧ r = signedIntegral l h} := by
    congr 1; ext r; constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨_, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
      exact ⟨h, hh, (signedIntegral_sub_toSignedMeasure (isUnitNonneg_iff.1 hh_unit).1
        (isUnitBounded_iff_abs.1 hh_unit.isUnitBounded).2).symm⟩
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨_, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
      exact ⟨h, hh, signedIntegral_sub_toSignedMeasure (isUnitNonneg_iff.1 hh_unit).1
        (isUnitBounded_iff_abs.1 hh_unit.isUnitBounded).2⟩
  rw [upperSetDiscrepancy_eq_sSup_isMonoUnitNonneg, h1,
    ← sSup_isMonoUnitBounded_eq_two_mul_isMonoUnitNonneg l hl_zero]
  congr 1; ext r; constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_unit⟩ := isMonoUnitBounded_iff.1 hh
    exact ⟨h, hh, signedIntegral_sub_toSignedMeasure (isUnitBounded_iff.1 hh_unit).1
      (isUnitBounded_iff_abs.1 hh_unit).2⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hh_unit⟩ := isMonoUnitBounded_iff.1 hh
    exact ⟨h, hh, (signedIntegral_sub_toSignedMeasure (isUnitBounded_iff.1 hh_unit).1
      (isUnitBounded_iff_abs.1 hh_unit).2).symm⟩

/-- Characterization of `μ ≼_sd ν` via `iH₀` test functions (`tov4.tex` lines 500–502). -/
theorem isStochasticallyDominated_iff_forall_isMonoUnitNonneg {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ h : S → ℝ, IsMonoUnitNonneg h → ∫ x, h x ∂μ ≤ ∫ x, h x ∂ν := by
  constructor
  · intro hdom
    refine ⟨hdom.measure_univ_eq, fun h hh ↦ ?_⟩
    obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitNonneg_iff.1 hh
    exact hdom.integral_le_of_monotone hh_mono (isUnitNonneg_iff.1 hh_unit).1
      (hh_unit.integrable μ) (hh_unit.integrable ν)
  · rintro ⟨hmass, hle⟩
    rw [isStochasticallyDominated_iff]
    refine ⟨hmass, fun I hI hUp ↦ ?_⟩
    have hreal : μ.real I ≤ ν.real I := by
      simpa only [integral_indicator_one hI] using hle _ (isMonoUnitNonneg_indicator hI hUp)
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ I) (measure_ne_top ν I)).1 hreal

/-- Characterization of `μ ≼_sd ν` via `iH` test functions (`tov4.tex` lines 500–502). -/
theorem isStochasticallyDominated_iff_forall_isMonoUnitBounded {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsStochasticallyDominated μ ν ↔
      μ Set.univ = ν Set.univ ∧ ∀ h : S → ℝ, IsMonoUnitBounded h → ∫ x, h x ∂μ ≤ ∫ x, h x ∂ν := by
  rw [isStochasticallyDominated_iff_forall_isMonoUnitNonneg]
  refine ⟨fun ⟨hmass, h₀⟩ ↦ ⟨hmass, fun h hh ↦ ?_⟩,
    fun ⟨hmass, hb⟩ ↦ ⟨hmass, fun h hh ↦ hb h hh.isMonoUnitBounded⟩⟩
  obtain ⟨hh_mono, hh_unit⟩ := isMonoUnitBounded_iff.1 hh
  obtain ⟨hh_meas, hh_bounds⟩ := isUnitBounded_iff.1 hh_unit
  let g : S → ℝ := fun x ↦ (2 : ℝ)⁻¹ * (h x + 1)
  have hg : IsMonoUnitNonneg g := isMonoUnitNonneg_iff.2
    ⟨fun x y hxy ↦ by have := hh_mono hxy; dsimp [g]; linarith,
      isUnitNonneg_iff.2 ⟨(hh_meas.add measurable_const).const_mul _, fun x ↦ by
        have := hh_bounds x; dsimp [g]; constructor <;> linarith⟩⟩
  have hg_le := h₀ g hg
  have hmass_real : μ.real Set.univ = ν.real Set.univ := congrArg ENNReal.toReal hmass
  have hint_μ : ∫ x, g x ∂μ = (2 : ℝ)⁻¹ * (∫ x, h x ∂μ + μ.real Set.univ) := by
    dsimp [g]
    rw [integral_const_mul, integral_add (hh_unit.integrable μ) (integrable_const 1),
      integral_const, smul_eq_mul, mul_one]
  have hint_ν : ∫ x, g x ∂ν = (2 : ℝ)⁻¹ * (∫ x, h x ∂ν + ν.real Set.univ) := by
    dsimp [g]
    rw [integral_const_mul, integral_add (hh_unit.integrable ν) (integrable_const 1),
      integral_const, smul_eq_mul, mul_one]
  linarith

end MonotoneSuprema

/-! ### Continuous `[0, 1]` Measure Domination and Separation -/

section PolishSeparation

/-- Lemma A.1: for finite Borel measures `μ, ν` on a Polish space `S`, if
`∫ h ∂μ ≤ ∫ h ∂ν` for every continuous `h : S → ℝ` valued in `[0, 1]`, then `μ ≤ ν`. -/
theorem measure_le_of_forall_continuous_isUnitNonneg {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : S → ℝ, Continuous f → IsUnitNonneg f → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    μ ≤ ν :=
  measure_le_of_forall_integral_le_continuous_Icc fun f hf hfIcc ↦
    h f hf (isUnitNonneg_iff.2 ⟨hf.measurable, fun x ↦ ⟨(hfIcc x).1, (hfIcc x).2⟩⟩)

/-- Unconditional first clause of Remark 3.1: on a partially ordered Polish Borel
space `S`, probability measures `μ` and `ν` agreeing on all closed upper sets are equal. -/
theorem eq_of_forall_isClosed_isUpperSet_measureReal_eq {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ C : Set S, IsClosed C → IsUpperSet C → μ.real C = ν.real C) : μ = ν := by
  refine eq_of_forall_measure_isClosed_isUpperSet_eq (by simp) fun C hC hUp ↦ ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ C) (measure_ne_top ν C)).1 (h C hC hUp)

/-- Unconditional antisymmetry clause of Remark 3.1: on a partially ordered
Polish Borel space `S`, `μ ≼_sd ν` and `ν ≼_sd μ` imply `μ = ν`. -/
theorem eq_of_isStochasticallyDominated_comm {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : IsStochasticallyDominated μ ν) (h₂ : IsStochasticallyDominated ν μ) : μ = ν :=
  h₁.antisymm_polish h₂

/-- Repaired continuous-monotone separation clause of Remark 3.1: on a normally
ordered partially ordered Polish Borel space `S` (in particular whenever `S` is compact or `ℝ`),
if `∫ h ∂μ = ∫ h ∂ν` for every continuous `h : S → ℝ` in `iH`, then `μ = ν`. -/
theorem eq_of_forall_continuous_isMonoUnitBounded_integral_eq {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [PartialOrder S] [OrderClosedTopology S] [Order.IsNormallyOrderedSpace S]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : S → ℝ, Continuous f → IsMonoUnitBounded f → ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν := by
  refine eq_of_forall_isClosed_isUpperSet_measureReal_eq fun C hC hUp ↦ ?_
  have hle : ∀ (ρ₁ ρ₂ : Measure S) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      (∀ f : S → ℝ, Continuous f → IsMonoUnitBounded f → ∫ x, f x ∂ρ₁ = ∫ x, f x ∂ρ₂) →
      ρ₁.real C ≤ ρ₂.real C := by
    intro ρ₁ ρ₂ _ _ hρ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hKCc, hK_comp, -, hdiff⟩ :=
      hC.isOpen_compl.measurableSet.exists_isCompact_isClosed_sdiff_lt
        (measure_ne_top ρ₂ Cᶜ) (ENNReal.ofReal_pos.2 hε).ne'
    let F₀ : Set S := lowerClosure K
    have hF₀_cl : IsClosed F₀ := hK_comp.isClosed_lowerClosure
    have hF₀_sub : F₀ ⊆ Cᶜ := lowerClosure_min hKCc hUp.compl
    have hdisj : Disjoint F₀ C := disjoint_compl_left.mono_left hF₀_sub
    obtain ⟨f, hf_cont, hf_mono, hf_Icc, hf_F₀, hf_C⟩ :=
      Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc hF₀_cl (LowerSet.lower _)
        hC hUp hdisj
    have hf_unit : IsUnitNonneg f :=
      isUnitNonneg_iff.2 ⟨hf_cont.measurable, fun x ↦ ⟨(hf_Icc x).1, (hf_Icc x).2⟩⟩
    have hf_monoB : IsMonoUnitBounded f :=
      (isMonoUnitNonneg_iff.2 ⟨hf_mono, hf_unit⟩).isMonoUnitBounded
    have h1 : ρ₁.real C ≤ ∫ x, f x ∂ρ₁ := by
      rw [← integral_indicator_one hC.measurableSet]
      refine integral_mono ((integrable_const 1).indicator hC.measurableSet)
        (hf_unit.integrable ρ₁) fun x ↦ ?_
      by_cases hx : x ∈ C
      · simp [hx, hf_C x hx]
      · simp [hx, (hf_Icc x).1]
    have h2 : ∫ x, f x ∂ρ₂ ≤ ρ₂.real Kᶜ := by
      rw [← integral_indicator_one hK_comp.isClosed.isOpen_compl.measurableSet]
      refine integral_mono (hf_unit.integrable ρ₂)
        ((integrable_const 1).indicator hK_comp.isClosed.isOpen_compl.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ K
      · have hx0 : f x = 0 := hf_F₀ x (subset_lowerClosure hx)
        simp [hx, hx0]
      · simp [hx, (hf_Icc x).2]
    have hK_compl : Kᶜ ⊆ C ∪ (Cᶜ \ K) := fun x hx ↦ by
      by_cases hxC : x ∈ C
      · exact .inl hxC
      · exact .inr ⟨hxC, hx⟩
    have h3 : ρ₂.real Kᶜ ≤ ρ₂.real C + ε := by
      have hdiff_real : ρ₂.real (Cᶜ \ K) ≤ ε := by
        have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff.le
        rwa [ENNReal.toReal_ofReal hε.le, ← measureReal_def] at hm
      linarith [(measureReal_mono (μ := ρ₂) hK_compl).trans (measureReal_union_le _ _)]
    linarith [hρ f hf_cont hf_monoB]
  exact le_antisymm (hle μ ν h) (hle ν μ fun f hf hfm ↦ (h f hf hfm).symm)

end PolishSeparation

/-! ### Non-Vacuity Sanity Checks -/

section SanityChecks

/-- On `Bool`, the affinity between `Measure.dirac false` and `Measure.dirac true` is `0`, while
their total variation distance is `2`. -/
theorem affinity_dirac_bool_false_true :
    affinity (Measure.dirac false) (Measure.dirac true) = 0 ∧
      MeasureTheory.tvDist (Measure.dirac false) (Measure.dirac true) = 2 := by
  have htv : MeasureTheory.tvDist (Measure.dirac false) (Measure.dirac true) = 2 := by
    rw [tvDist_dirac_left]; simp [Measure.real]
  have haff := tvDist_eq_two_mul_one_sub_affinity (Measure.dirac false) (Measure.dirac true)
  exact ⟨by linarith, htv⟩

/-- On `ℝ`, the indicator of `Set.Ici (0 : ℝ)` belongs to `IsMonoUnitNonneg`, and the indicator of
`Set.Ici (1 : ℝ)` integrates to `1` against `δ₁ - δ₀`. -/
theorem isMonoUnitNonneg_real_witness :
    IsMonoUnitNonneg ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) ∧
      signedIntegral ((Measure.dirac (1 : ℝ)).toSignedMeasure -
          (Measure.dirac (0 : ℝ)).toSignedMeasure)
        ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) = 1 := by
  refine ⟨isMonoUnitNonneg_indicator measurableSet_Ici (IsUpperSet.Ici 0), ?_⟩
  rw [signedIntegral_indicator _ measurableSet_Ici,
    Measure.toSignedMeasure_sub_apply measurableSet_Ici,
    measureReal_def, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
    Measure.dirac_apply' _ measurableSet_Ici]
  simp

end SanityChecks

end Papers.arxiv_2410_00472
