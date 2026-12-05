module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07994.MainResults

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Uncensored Specialization of the Repaired Greenwood Variance Asymptotics

Specializes the repaired multivariate-delta asymptotic normality and variance-estimator consistency
theorems of `MainResults.lean` to complete observation (`Δ = true` a.e.,
allowing arbitrary ties):

1. **Telescoping survival and variance identities**: under discrete uncensored telescoping
   (`y 0 = 1`, `y j - π j = y (j + 1)`, `0 < y j - π j`), proves `trueSurvival = y_{k-1} - π_{k-1}`,
   `trueGreenwoodSum = 1 / S - 1`, and the algebraic identity
   `trueGreenwoodAsympVar y π = S * (1 - S) * (1 - 2 * S)^2`.
2. **Uncensored distributional and consistency specialization**: proves that when `Δ =ᵐ true` and
   uncensored events up to `x` lie on the finite grid `Set.range t`,
   `(N * √N) * (greenwoodVar - S * (1 - S) / N)` converges in distribution to
   `gaussianReal 0 (S * (1 - S) * (1 - 2 * S)^2)` and `(N : ℝ)^3 * trueGreenwoodVarEst` converges
   in probability to `S * (1 - S) * (1 - 2 * S)^2`, matching the finite-sample identity
   `trueGreenwoodVarEst_true_eq`.

## Main declarations

- `Papers.arxiv_2406_07994.trueGreenwoodAsympVar_uncensored_eq`: exact algebraic reduction of
  `trueGreenwoodAsympVar y π` to `S * (1 - S) * (1 - 2 * S)^2` under uncensored telescoping.
- `Papers.arxiv_2406_07994.tendstoInDistribution_greenwoodVar_uncensored`: complete-observation
  specialization of the repaired Theorem 2 and plug-in consistency.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - Section 3, `\label{eq:hatR}`: specialization of the repaired asymptotic
    distribution and variance estimator to complete observation (`Δ = true` a.e.), where Greenwood's
    estimator reduces to the binomial variance `S * (1 - S) / N` whose plug-in asymptotic variance
    is `S * (1 - S) * (1 - 2 * S)^2`.

## Formalization Notes

- Under complete observation with `S ∈ (0, 1)`, the source paper's formula `\label{eq:hatR}`
  overestimates the asymptotic variance `S * (1 - S) * (1 - 2 * S)^2` (and remains strictly
  positive at `S = 1/2`, where the true leading `N^{-3}` asymptotic variance vanishes). Explicit
  uncensored counterexamples are formalized in `ErrataCounterexamples.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07994

section UncensoredSpecialization

private lemma trueSurvival_uncensored_eq {k : ℕ} (hk : 0 < k) {y π : Fin k → ℝ}
    (hy0 : y ⟨0, hk⟩ = 1)
    (hstep : ∀ j : Fin k, ∀ h : j.val + 1 < k, y j - π j = y ⟨j.val + 1, h⟩)
    (hy_ne : ∀ j, y j ≠ 0) :
    trueSurvival y π = y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ -
      π ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  have hmain : ∀ m : ℕ, (hm : m ≤ k) → (hm_pos : 0 < m) →
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), (1 - π j / y j)) =
        (y ⟨m - 1, by omega⟩ - π ⟨m - 1, by omega⟩) / y ⟨0, hk⟩ := by
    intro m
    induction m with
    | zero => intro _ hm0; exact absurd hm0 (lt_irrefl 0)
    | succ m ih =>
      intro hm _
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
      · subst hm0
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < 1) = {⟨0, hk⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Nat.lt_one_iff]
        rw [hfilt, Finset.prod_singleton, one_sub_div (hy_ne ⟨0, hk⟩)]
      · have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨m, hm⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by simp
        rw [hfilt, Finset.prod_insert hnot, ih (Nat.le_of_lt hm) hm_pos,
          one_sub_div (hy_ne ⟨m, hm⟩)]
        have hlt : (m - 1) + 1 < k := by omega
        have hst := hstep ⟨m - 1, by omega⟩ hlt
        have hidx : (⟨(m - 1) + 1, hlt⟩ : Fin k) = ⟨m, hm⟩ := by ext; dsimp; omega
        rw [hidx] at hst
        rw [hst]
        simp only [Nat.add_one_sub_one]
        have hym := hy_ne ⟨m, hm⟩
        have hy0' := hy_ne ⟨0, hk⟩
        field_simp [hym, hy0']
  have hall : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by ext j; simp
  rw [trueSurvival_def, ← hall, hmain k le_rfl hk, hy0, div_one]

private lemma trueGreenwoodSum_uncensored_eq {k : ℕ} (hk : 0 < k) {y π : Fin k → ℝ}
    (hy0 : y ⟨0, hk⟩ = 1)
    (hstep : ∀ j : Fin k, ∀ h : j.val + 1 < k, y j - π j = y ⟨j.val + 1, h⟩)
    (hy_ne : ∀ j, y j ≠ 0) (hysub : ∀ j, y j - π j ≠ 0) :
    trueGreenwoodSum y π = 1 / (y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ -
      π ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) - 1 := by
  have hmain : ∀ m : ℕ, (hm : m ≤ k) → (hm_pos : 0 < m) →
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), π j / (y j * (y j - π j))) =
        1 / (y ⟨m - 1, by omega⟩ - π ⟨m - 1, by omega⟩) - 1 / y ⟨0, hk⟩ := by
    intro m
    induction m with
    | zero => intro _ hm0; exact absurd hm0 (lt_irrefl 0)
    | succ m ih =>
      intro hm _
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
      · subst hm0
        have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < 1) = {⟨0, hk⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Nat.lt_one_iff]
        rw [hfilt, Finset.sum_singleton]
        have hy0' := hy_ne ⟨0, hk⟩
        have hys0 := hysub ⟨0, hk⟩
        field_simp [hy0', hys0]
        ring
      · have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨m, hm⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by simp
        rw [hfilt, Finset.sum_insert hnot, ih (Nat.le_of_lt hm) hm_pos]
        have hlt : (m - 1) + 1 < k := by omega
        have hst := hstep ⟨m - 1, by omega⟩ hlt
        have hidx : (⟨(m - 1) + 1, hlt⟩ : Fin k) = ⟨m, hm⟩ := by ext; dsimp; omega
        rw [hidx] at hst
        rw [hst]
        simp only [Nat.add_one_sub_one]
        have hym := hy_ne ⟨m, hm⟩
        have hysm := hysub ⟨m, hm⟩
        field_simp [hym, hysm]
        ring
  have hall : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by ext j; simp
  rw [trueGreenwoodSum_def, ← hall, hmain k le_rfl hk, hy0, div_one]

/-- Algebraic specialization of `trueGreenwoodAsympVar y π` under discrete uncensored telescoping:
whenever `y 0 = 1` (for `k > 0`), `y j - π j = y (j + 1)`, and `0 < y j - π j`,
`trueGreenwoodAsympVar y π = S * (1 - S) * (1 - 2 * S)^2` where `S = trueSurvival y π`. -/
theorem trueGreenwoodAsympVar_uncensored_eq {k : ℕ} (y π : Fin k → ℝ)
    (hy0 : ∀ hk : 0 < k, y ⟨0, hk⟩ = 1)
    (hstep : ∀ j : Fin k, ∀ h : j.val + 1 < k, y j - π j = y ⟨j.val + 1, h⟩)
    (hy_sub : ∀ j, 0 < y j - π j) (hπ_nn : ∀ j, 0 ≤ π j) :
    trueGreenwoodAsympVar y π =
      trueSurvival y π * (1 - trueSurvival y π) * (1 - 2 * trueSurvival y π) ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [trueGreenwoodAsympVar_def, trueSurvival_def]
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hy_pos : ∀ j, 0 < y j := fun j ↦ (hy_sub j).trans_le (sub_le_self _ (hπ_nn j))
  let S : ℝ := trueSurvival y π
  let umax : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hS_eq : S = y umax - π umax := trueSurvival_uncensored_eq hk (hy0 hk) hstep
    (fun j ↦ (hy_pos j).ne')
  have hW_eq : trueGreenwoodSum y π = 1 / S - 1 := by
    rw [hS_eq]
    exact trueGreenwoodSum_uncensored_eq hk (hy0 hk) hstep (fun j ↦ (hy_pos j).ne')
      (fun j ↦ (hy_sub j).ne')
  have hS_pos : 0 < S := hS_eq ▸ hy_sub umax
  have hG_eq : trueGreenwoodScale y π = S * (1 - S) := by
    rw [trueGreenwoodScale_def, hW_eq]
    change S ^ 2 * (1 / S - 1) = S * (1 - S)
    field_simp [hS_pos.ne']
  have hsum_gp : ∀ j : Fin k,
      greenwoodScaleGrad y π (Sum.inl j) + greenwoodScaleGrad y π (Sum.inr j) =
        -2 * (S * (1 - S)) / y j + S ^ 2 / y j ^ 2 := fun j ↦ by
    rw [greenwoodScaleGrad_inl, greenwoodScaleGrad_inr, hG_eq]
    change (2 * (S * (1 - S)) * π j / (y j * (y j - π j)) +
        S ^ 2 * (1 / y j ^ 2 - 1 / (y j - π j) ^ 2)) +
      (-2 * (S * (1 - S)) / (y j - π j) + S ^ 2 / (y j - π j) ^ 2) = _
    have hyj := (hy_pos j).ne'
    have hys := (hy_sub j).ne'
    field_simp [hyj, hys]
    ring
  have hpref : ∀ m : ℕ, ∀ u : Fin k, (Finset.univ.filter (fun v : Fin k ↦ u < v)).card = m →
      (∑ v ∈ Finset.univ.filter (· ≤ u), greenwoodScaleGrad y π (Sum.inl v)) +
          greenwoodScaleGrad y π (Sum.inr u) =
        (∑ v : Fin k, greenwoodScaleGrad y π (Sum.inl v)) +
          greenwoodScaleGrad y π (Sum.inr umax) := by
    intro m
    induction m with
    | zero =>
      intro u hm
      have hgt : Finset.univ.filter (fun v : Fin k ↦ u < v) = ∅ := Finset.card_eq_zero.mp hm
      have humax : u = umax := by
        apply le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt u.isLt))
        by_contra! hlt
        have hmem : umax ∈ Finset.univ.filter (fun v : Fin k ↦ u < v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        simp [hgt] at hmem
      have hfilt : Finset.univ.filter (· ≤ u) = Finset.univ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [humax]; exact Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt z.isLt)
      rw [hfilt, humax]
    | succ m ih =>
      intro u hm
      have hne_lt : u.val + 1 < k := by
        by_contra! hge
        have hgt : Finset.univ.filter (fun v : Fin k ↦ u < v) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          exact Fin.le_iff_val_le_val.mpr (by omega)
        rw [hgt, Finset.card_empty] at hm
        exact Nat.zero_ne_add_one m hm
      let w : Fin k := ⟨u.val + 1, hne_lt⟩
      have hfilt_w : Finset.univ.filter (fun v : Fin k ↦ w < v) =
          (Finset.univ.filter (fun v : Fin k ↦ u < v)).erase w := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, Fin.lt_def]
        dsimp [w]; omega
      have hw_mem : w ∈ Finset.univ.filter (fun v : Fin k ↦ u < v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        dsimp [w]; omega
      have hcard_w : (Finset.univ.filter (fun v : Fin k ↦ w < v)).card = m := by
        rw [hfilt_w, Finset.card_erase_of_mem hw_mem, hm]; rfl
      have hfilt_le : Finset.univ.filter (· ≤ w) = insert w (Finset.univ.filter (· ≤ u)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def]
        dsimp [w]; omega
      have hw_not : w ∉ Finset.univ.filter (· ≤ u) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def]
        dsimp [w]; omega
      have ih_w := ih w hcard_w
      rw [hfilt_le, Finset.sum_insert hw_not] at ih_w
      have hstep_g : greenwoodScaleGrad y π (Sum.inl w) + greenwoodScaleGrad y π (Sum.inr w) =
          greenwoodScaleGrad y π (Sum.inr u) := by
        rw [hsum_gp w, ← hstep u hne_lt, greenwoodScaleGrad_inr, hG_eq]
      linarith
  let w : Option (Fin k) → ℝ := fun o ↦ match o with
    | none => S
    | some r => π r
  let ind : Fin k ⊕ Fin k → Option (Fin k) → ℝ := fun a o ↦ match a, o with
    | Sum.inl u, none => 1
    | Sum.inl u, some r => if u ≤ r then 1 else 0
    | Sum.inr _, none => 0
    | Sum.inr u, some r => if r = u then 1 else 0
  let mean : Fin k ⊕ Fin k → ℝ := fun a ↦ match a with
    | Sum.inl u => y u
    | Sum.inr u => π u
  have hy_sum_tail : ∀ u : Fin k,
      S + ∑ r ∈ Finset.univ.filter (u ≤ ·), π r = y u := by
    intro u
    have hmain : ∀ m : ℕ, (u.val + m ≤ k) →
        (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ u.val ≤ r.val ∧ r.val < u.val + m), π r) =
          y u - (if h : u.val + m < k then y ⟨u.val + m, h⟩ else S) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hemp : Finset.univ.filter (fun r : Fin k ↦ u.val ≤ r.val ∧ r.val < u.val + 0) =
            ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, not_lt]; omega
        have hlt : u.val + 0 < k := by have := u.isLt; omega
        rw [hemp, Finset.sum_empty]
        simp only [hlt, ↓reduceDIte]
        have hu0 : (⟨u.val + 0, hlt⟩ : Fin k) = u := by ext; simp
        rw [hu0, sub_self]
      | succ m ih =>
        intro hm
        have hm0 : u.val + m < k := by omega
        let rm : Fin k := ⟨u.val + m, hm0⟩
        have hfilt : Finset.univ.filter (fun r : Fin k ↦ u.val ≤ r.val ∧ r.val < u.val + (m + 1)) =
            insert rm (Finset.univ.filter (fun r : Fin k ↦ u.val ≤ r.val ∧ r.val < u.val + m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rm]
          omega
        have hnot :
            rm ∉ Finset.univ.filter (fun r : Fin k ↦ u.val ≤ r.val ∧ r.val < u.val + m) := by
          simp [rm]
        have ih' := ih (by omega)
        simp only [hm0, ↓reduceDIte] at ih'
        rw [hfilt, Finset.sum_insert hnot, ih']
        by_cases hnext : u.val + (m + 1) < k
        · simp only [hnext, ↓reduceDIte]
          have hst := hstep rm hnext
          have hridx : (⟨rm.val + 1, hnext⟩ : Fin k) = ⟨u.val + (m + 1), hnext⟩ := by
            ext; dsimp [rm]; omega
          rw [hridx] at hst
          linarith
        · simp only [hnext, ↓reduceDIte]
          have hrm_eq : rm = umax := by ext; dsimp [rm, umax]; omega
          have hy_rm : y ⟨u.val + m, hm0⟩ = y umax := congrArg y hrm_eq
          have hpi_rm : π rm = π umax := congrArg π hrm_eq
          linarith [hS_eq, hy_rm, hpi_rm]
    have hm_le : u.val + (k - u.val) ≤ k := by omega
    have hfilt_eq : Finset.univ.filter (u ≤ ·) =
        Finset.univ.filter (fun r : Fin k ↦ u.val ≤ r.val ∧ r.val < u.val + (k - u.val)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      have := r.isLt; omega
    have hres := hmain (k - u.val) hm_le
    have hnot : ¬ (u.val + (k - u.val) < k) := by omega
    simp only [hnot, ↓reduceDIte] at hres
    rw [← hfilt_eq] at hres
    linarith
  have hw_sum : ∑ o : Option (Fin k), w o = 1 := by
    rw [Fintype.sum_option]
    dsimp [w]
    have h0 := hy_sum_tail ⟨0, hk⟩
    have hfilt0 : Finset.univ.filter ((⟨0, hk⟩ : Fin k) ≤ ·) = Finset.univ := by
      ext r; simp [Fin.le_def]
    rw [hfilt0, hy0 hk] at h0
    exact h0
  have hmean_eq : ∀ a : Fin k ⊕ Fin k, ∑ o : Option (Fin k), w o * ind a o = mean a := by
    rintro (u | u)
    · rw [Fintype.sum_option]
      dsimp [w, ind, mean]
      rw [mul_one]
      conv_rhs => rw [← hy_sum_tail u]
      rw [Finset.sum_filter]
      refine congrArg (S + ·) (Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring)
    · rw [Fintype.sum_option]
      dsimp [w, ind, mean]
      rw [mul_zero, zero_add]
      refine (Finset.sum_eq_single u ?_ ?_).trans (by simp)
      · intro r _ hru; simp [hru]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  have hcov_eq : ∀ a b : Fin k ⊕ Fin k,
      ∑ o : Option (Fin k), w o * (ind a o - mean a) * (ind b o - mean b) =
        survCovMatrix y π a b := by
    intro a b
    have hcenter : ∑ o : Option (Fin k), w o * (ind a o - mean a) * (ind b o - mean b) =
        (∑ o : Option (Fin k), w o * (ind a o * ind b o)) - mean a * mean b := by
      have hexp : ∀ o : Option (Fin k), w o * (ind a o - mean a) * (ind b o - mean b) =
          w o * (ind a o * ind b o) - mean a * (w o * ind b o) - mean b * (w o * ind a o) +
            (mean a * mean b) * w o := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hmean_eq a, hmean_eq b, hw_sum]
      ring
    rw [hcenter]
    rcases a with p | p <;> rcases b with q | q
    · rw [survCovMatrix_inl_inl]
      have hprod : ∀ o : Option (Fin k), ind (Sum.inl p) o * ind (Sum.inl q) o =
          ind (Sum.inl (max p q)) o := by
        rintro (_ | r)
        · simp [ind]
        · simp only [ind]; by_cases h1 : p ≤ r <;> by_cases h2 : q ≤ r <;> simp [h1, h2, max_le_iff]
      simp_rw [hprod, hmean_eq (Sum.inl (max p q))]; rfl
    · rw [survCovMatrix_inl_inr]
      by_cases hpq : p ≤ q
      · simp only [hpq, ↓reduceIte]
        have hprod : ∀ o : Option (Fin k), ind (Sum.inl p) o * ind (Sum.inr q) o =
            ind (Sum.inr q) o := by
          rintro (_ | r)
          · simp [ind]
          · simp only [ind]
            by_cases hrq : r = q
            · subst hrq; simp [hpq]
            · simp [hrq]
        simp_rw [hprod, hmean_eq (Sum.inr q)]; rfl
      · simp only [hpq, ↓reduceIte]
        have hprod : ∀ o : Option (Fin k), ind (Sum.inl p) o * ind (Sum.inr q) o = 0 := by
          rintro (_ | r)
          · simp [ind]
          · simp only [ind]
            by_cases hrq : r = q
            · subst hrq; simp [hpq]
            · simp [hrq]
        simp [hprod, mean]
    · rw [survCovMatrix_inr_inl]
      by_cases hqp : q ≤ p
      · simp only [hqp, ↓reduceIte]
        have hprod : ∀ o : Option (Fin k), ind (Sum.inr p) o * ind (Sum.inl q) o =
            ind (Sum.inr p) o := by
          rintro (_ | r)
          · simp [ind]
          · simp only [ind]
            by_cases hrp : r = p
            · subst hrp; simp [hqp]
            · simp [hrp]
        simp_rw [hprod, hmean_eq (Sum.inr p)]; rfl
      · simp only [hqp, ↓reduceIte]
        have hprod : ∀ o : Option (Fin k), ind (Sum.inr p) o * ind (Sum.inl q) o = 0 := by
          rintro (_ | r)
          · simp [ind]
          · simp only [ind]
            by_cases hrp : r = p
            · subst hrp; simp [hqp]
            · simp [hrp]
        simp [hprod, mean]
    · rw [survCovMatrix_inr_inr]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte]
        have hprod : ∀ o : Option (Fin k), ind (Sum.inr p) o * ind (Sum.inr p) o =
            ind (Sum.inr p) o := by
          rintro (_ | r)
          · simp [ind]
          · simp only [ind]; split_ifs <;> norm_num
        simp_rw [hprod, hmean_eq (Sum.inr p)]; rfl
      · simp only [hpq, ↓reduceIte]
        have hprod : ∀ o : Option (Fin k), ind (Sum.inr p) o * ind (Sum.inr q) o = 0 := by
          rintro (_ | r)
          · simp [ind]
          · simp only [ind]
            by_cases hrp : r = p
            · subst hrp; simp [hpq]
            · simp [hrp]
        simp [hprod, mean]
  let f : Option (Fin k) → ℝ := fun o ↦
    ∑ a : Fin k ⊕ Fin k, greenwoodScaleGrad y π a * (ind a o - mean a)
  have hf_var : trueGreenwoodAsympVar y π = ∑ o : Option (Fin k), w o * f o ^ 2 := by
    rw [trueGreenwoodAsympVar_def]
    calc (greenwoodScaleGrad y π).ofLp ⬝ᵥ (survCovMatrix y π).mulVec (greenwoodScaleGrad y π).ofLp
        = ∑ a : Fin k ⊕ Fin k, ∑ b : Fin k ⊕ Fin k,
            greenwoodScaleGrad y π a * greenwoodScaleGrad y π b * survCovMatrix y π a b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ a, ∑ b, ∑ o : Option (Fin k),
            greenwoodScaleGrad y π a * greenwoodScaleGrad y π b *
              (w o * (ind a o - mean a) * (ind b o - mean b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← hcov_eq a b, Finset.mul_sum]
      _ = ∑ a, ∑ o : Option (Fin k), ∑ b : Fin k ⊕ Fin k,
            greenwoodScaleGrad y π a * greenwoodScaleGrad y π b *
              (w o * (ind a o - mean a) * (ind b o - mean b)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ o : Option (Fin k), ∑ a : Fin k ⊕ Fin k, ∑ b : Fin k ⊕ Fin k,
            greenwoodScaleGrad y π a * greenwoodScaleGrad y π b *
              (w o * (ind a o - mean a) * (ind b o - mean b)) :=
          Finset.sum_comm
      _ = ∑ o : Option (Fin k), w o * f o ^ 2 := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          dsimp [f]
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hf_mean : ∑ o : Option (Fin k), w o * f o = 0 := by
    have hswap : ∑ o : Option (Fin k), w o * f o = ∑ a : Fin k ⊕ Fin k,
        greenwoodScaleGrad y π a * ∑ o : Option (Fin k), w o * (ind a o - mean a) := by
      simp_rw [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun o _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hzero : ∑ o : Option (Fin k), w o * (ind a o - mean a) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hmean_eq a, ← Finset.sum_mul, hw_sum, one_mul,
        sub_self]
    rw [hzero, mul_zero]
  let cmean : ℝ := ∑ a : Fin k ⊕ Fin k, greenwoodScaleGrad y π a * mean a
  let a0 : ℝ := (∑ u : Fin k, greenwoodScaleGrad y π (Sum.inl u)) - cmean
  let b0 : ℝ := (∑ u : Fin k, greenwoodScaleGrad y π (Sum.inl u)) +
    greenwoodScaleGrad y π (Sum.inr umax) - cmean
  have hf_none : f none = a0 := by
    dsimp [f, a0, cmean]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Fintype.sum_sum_type]
    simp [ind]
  have hf_some : ∀ r : Fin k, f (some r) = b0 := fun r ↦ by
    dsimp [f, b0, cmean]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Fintype.sum_sum_type]
    dsimp [ind]
    have hL : (∑ u : Fin k, greenwoodScaleGrad y π (Sum.inl u) * if u ≤ r then (1 : ℝ) else 0) =
        ∑ u ∈ Finset.univ.filter (· ≤ r), greenwoodScaleGrad y π (Sum.inl u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    have hR : (∑ u : Fin k, greenwoodScaleGrad y π (Sum.inr u) * if r = u then (1 : ℝ) else 0) =
        greenwoodScaleGrad y π (Sum.inr r) := by
      refine (Finset.sum_eq_single r ?_ ?_).trans (by simp)
      · intro u _ hur; simp [hur.symm]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hL, hR]
    exact hpref _ r rfl
  have hmean_ab : S * a0 + (1 - S) * b0 = 0 := by
    have h1 := hf_mean
    rw [Fintype.sum_option] at h1
    dsimp [w] at h1
    rw [hf_none] at h1
    simp_rw [hf_some, ← Finset.sum_mul] at h1
    have hsum_pi : ∑ r : Fin k, π r = 1 - S := by
      have h0 := hy_sum_tail ⟨0, hk⟩
      have hfilt0 : Finset.univ.filter ((⟨0, hk⟩ : Fin k) ≤ ·) = Finset.univ := by
        ext r; simp [Fin.le_def]
      rw [hfilt0, hy0 hk] at h0
      linarith
    rw [hsum_pi] at h1
    exact h1
  have hvar_ab : trueGreenwoodAsympVar y π = S * a0 ^ 2 + (1 - S) * b0 ^ 2 := by
    rw [hf_var, Fintype.sum_option]
    dsimp [w]
    rw [hf_none]
    simp_rw [hf_some, ← Finset.sum_mul]
    have hsum_pi : ∑ r : Fin k, π r = 1 - S := by
      have h0 := hy_sum_tail ⟨0, hk⟩
      have hfilt0 : Finset.univ.filter ((⟨0, hk⟩ : Fin k) ≤ ·) = Finset.univ := by
        ext r; simp [Fin.le_def]
      rw [hfilt0, hy0 hk] at h0
      linarith
    rw [hsum_pi]
  have hgrad_umax : -greenwoodScaleGrad y π (Sum.inr umax) = 1 - 2 * S := by
    rw [greenwoodScaleGrad_inr, hG_eq, ← hS_eq]
    field_simp [hS_pos.ne']
    ring
  have ha0_sub_b0 : a0 - b0 = 1 - 2 * S := by
    dsimp [a0, b0]
    linarith [hgrad_umax]
  have ha0_eq : a0 = (1 - S) * (1 - 2 * S) := by nlinarith [hmean_ab, ha0_sub_b0]
  have hb0_eq : b0 = -S * (1 - 2 * S) := by linarith [ha0_eq, ha0_sub_b0]
  rw [hvar_ab, ha0_eq, hb0_eq]
  ring

private lemma uncensored_probs_telescoping {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : Ω → ℝ} {Δ : Ω → Bool} (hZ : Measurable Z) (hΔ : Measurable Δ) {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hΔ_true : ∀ᵐ ω ∂P, Δ ω = true) (hcov : ∀ᵐ ω ∂P, Z ω ≤ x → Z ω ∈ Set.range t) :
    (∀ hk : 0 < k, atRiskProb t Z P ⟨0, hk⟩ = 1) ∧
    (∀ j : Fin k, ∀ h : j.val + 1 < k,
      atRiskProb t Z P j - eventProb t Z Δ P j = atRiskProb t Z P ⟨j.val + 1, h⟩) := by
  constructor
  · intro hk
    rw [atRiskProb_def]
    have hae : ∀ᵐ ω ∂P, t ⟨0, hk⟩ ≤ Z ω := by
      filter_upwards [hcov] with ω hω
      by_contra! hlt
      obtain ⟨j, hj⟩ := hω (hlt.le.trans (hx ⟨0, hk⟩))
      exact hlt.not_ge (hj ▸ hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val)))
    have hmeas_set : MeasurableSet {ω | t ⟨0, hk⟩ ≤ Z ω} := measurableSet_le measurable_const hZ
    have hcompl : P {ω | t ⟨0, hk⟩ ≤ Z ω}ᶜ = 0 := ae_iff.mp hae
    have huniv := measure_add_measure_compl hmeas_set (μ := P)
    rw [measure_univ, hcompl, add_zero] at huniv
    rw [measureReal_def, huniv, ENNReal.toReal_one]
  · intro j h
    let j1 : Fin k := ⟨j.val + 1, h⟩
    have hlt : t j < t j1 := hmono (Nat.lt_succ_self _)
    have hdisj : Disjoint {ω | Z ω = t j ∧ Δ ω = true} {ω | t j1 ≤ Z ω} := by
      rw [Set.disjoint_left]; intro ω ⟨h1, _⟩ h2
      have h1' : Z ω = t j := h1
      have h2' : t j1 ≤ Z ω := h2
      rw [h1'] at h2'; exact hlt.not_ge h2'
    have hsub1 : {ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω} ⊆ {ω | t j ≤ Z ω} := by
      rintro ω (⟨h1, _⟩ | h2)
      · exact h1.ge
      · exact hlt.le.trans h2
    have hdiff_null : P ({ω | t j ≤ Z ω} \ ({ω | Z ω = t j ∧ Δ ω = true} ∪
        {ω | t j1 ≤ Z ω})) = 0 := by
      refine measure_mono_null (t := {ω | ¬ (Δ ω = true ∧ (Z ω ≤ x → Z ω ∈ Set.range t))})
        (fun ω hω ↦ ?_) ?_
      · rcases hω with ⟨htj, hnot⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hnot
        simp only [Set.mem_ofPred_eq, not_and]
        intro hΔω hZcov
        have hlt_j1 : Z ω < t j1 := lt_of_not_ge hnot.2
        obtain ⟨r, hr⟩ := hZcov (hlt_j1.le.trans (hx j1))
        rcases le_or_gt r j with hrj | hjr
        · have hjr_eq : r = j := le_antisymm hrj (hmono.le_iff_le.mp (hr ▸ htj))
          exact (hnot.1 (hr.symm.trans (congrArg t hjr_eq))) hΔω
        · have hj1_le : j1 ≤ r := hjr
          exact hlt_j1.not_ge (hr ▸ hmono.monotone hj1_le)
      · rw [← ae_iff]; exact hΔ_true.and hcov
    have hmeas1 : MeasurableSet {ω | Z ω = t j ∧ Δ ω = true} :=
      (measurableSet_eq.preimage hZ).inter (measurableSet_eq.preimage hΔ)
    have hmeas2 : MeasurableSet {ω | t j1 ≤ Z ω} := measurableSet_le measurable_const hZ
    have hm_eq : P {ω | t j ≤ Z ω} =
        P ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω}) := by
      apply le_antisymm
      · calc P {ω | t j ≤ Z ω}
            ≤ P ({ω | t j ≤ Z ω} \ ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω}) ∪
                ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω})) :=
              measure_mono (Set.subset_sdiff_union {ω | t j ≤ Z ω}
                ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω}))
          _ ≤ P ({ω | t j ≤ Z ω} \ ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω})) +
                P ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω}) :=
              measure_union_le _ _
          _ = P ({ω | Z ω = t j ∧ Δ ω = true} ∪ {ω | t j1 ≤ Z ω}) := by rw [hdiff_null, zero_add]
      · exact measure_mono hsub1
    have hreal_eq : P.real {ω | t j ≤ Z ω} =
        P.real {ω | Z ω = t j ∧ Δ ω = true} + P.real {ω | t j1 ≤ Z ω} := by
      rw [measureReal_def, hm_eq, measure_union hdisj hmeas2,
        ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      rfl
    rw [atRiskProb_def, eventProb_def, atRiskProb_def]
    linarith

/-- Complete-observation specialization of repaired Theorem 2: when
`Δ =ᵐ true` and `Z ≤ x → Z ∈ Set.range t` a.e.,
`(N * √N) * (greenwoodVar - S * (1 - S) / N) → gaussianReal 0 (S * (1 - S) * (1 - 2 * S)^2)`
in distribution and `(N : ℝ)^3 * trueGreenwoodVarEst → S * (1 - S) * (1 - 2 * S)^2` in
probability. -/
theorem tendstoInDistribution_greenwoodVar_uncensored {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hΔ_true : ∀ᵐ ω ∂P, Δ 0 ω = true)
    (hcov : ∀ᵐ ω ∂P, Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let S := trueSurvival y π
    let v : ℝ := S * (1 - S) * (1 - 2 * S) ^ 2
    have hv : 0 ≤ v := by
      have hS0 : 0 ≤ S := by
        dsimp only [S]
        rw [trueSurvival_def]
        exact Finset.prod_nonneg fun j _ ↦ by
          have hyj : 0 < y j :=
            (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
          rw [sub_nonneg, div_le_one hyj]
          exact eventProb_le_atRiskProb t (Z 0) (Δ 0) P j
      have hS1 : S ≤ 1 := by
        dsimp only [S]
        rw [trueSurvival_def]
        refine Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
        · have hyj : 0 < y j :=
            (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
          rw [sub_nonneg, div_le_one hyj]
          exact eventProb_le_atRiskProb t (Z 0) (Δ 0) P j
        · have hyj : 0 < y j :=
            (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
          exact sub_le_self _ (div_nonneg (eventProb_nonneg t (Z 0) (Δ 0) P j) hyj.le)
      exact mul_nonneg (mul_nonneg hS0 (sub_nonneg.mpr hS1)) (sq_nonneg _)
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ((N : ℝ) * √(N : ℝ)) *
        (greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x -
          S * (1 - S) / (N : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv)) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |(N : ℝ) ^ 3 * trueGreenwoodVarEst
        (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - v|}) atTop (𝓝 0) := by
  intro y π S v hv
  obtain ⟨hy0, hstep⟩ := uncensored_probs_telescoping hmono hZ hΔ hx hΔ_true hcov
  have hcov' : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t :=
    hcov.mono fun _ hω _ ↦ hω
  have hvar_eq : trueGreenwoodAsympVar y π = v :=
    trueGreenwoodAsympVar_uncensored_eq y π hy0 hstep hy_sub
      (fun j ↦ eventProb_nonneg t (Z 0) (Δ 0) P j)
  have hscale_eq : trueGreenwoodScale y π = S * (1 - S) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [trueGreenwoodScale_def, trueGreenwoodSum_def, S, trueSurvival_def]
    · have hk := Nat.pos_of_ne_zero hk0
      have hy_pos : ∀ j, 0 < y j := fun j ↦
        (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
      have hS_eq : S = y ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ -
          π ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
        trueSurvival_uncensored_eq hk (hy0 hk) hstep (fun j ↦ (hy_pos j).ne')
      have hS_pos : 0 < S := hS_eq ▸ hy_sub ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      have hW_eq : trueGreenwoodSum y π = 1 / S - 1 := by
        rw [hS_eq]
        exact trueGreenwoodSum_uncensored_eq hk (hy0 hk) hstep (fun j ↦ (hy_pos j).ne')
          (fun j ↦ (hy_sub j).ne')
      rw [trueGreenwoodScale_def, hW_eq]
      change S ^ 2 * (1 / S - 1) = S * (1 - S)
      field_simp [hS_pos.ne']
  have hclt := tendstoInDistribution_greenwoodVar hmono hZ hΔ hindep hident hx hcov' hy_sub
  have hcons := tendsto_prob_mul_cube_trueGreenwoodVarEst hmono hZ hΔ hindep hident hx hcov' hy_sub
  have hnn : NNReal.mk (trueGreenwoodAsympVar y π) (trueGreenwoodAsympVar_nonneg hmono hZ hΔ) =
      NNReal.mk v hv := NNReal.coe_injective hvar_eq
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · dsimp only [y, π, S] at hscale_eq hnn ⊢
    rw [← hscale_eq, ← hnn]
    exact hclt
  · dsimp only [y, π, v] at hvar_eq ⊢
    rw [← hvar_eq]
    exact hcons ε hε

end UncensoredSpecialization

end Papers.arxiv_2406_07994
