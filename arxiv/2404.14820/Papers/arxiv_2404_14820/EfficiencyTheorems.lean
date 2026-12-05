module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.MeasuresAndProperties

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closer-Target Efficiency Formulas, Indication (I), and Corollary 6

Formalizes the closed-form formulas, range bounds, Indication of Efficiency `(I)`, and
comparative characterizations from Sections 3–4 of Hori and Sekitani (`arXiv:2404.14820`):

- `theorem10_indication_of_nonneg` / `theorem10_indication`: `(I)` for `F_S^♮` and `F_B^♮` on
  `nonnegNzDomain`.
- `theorem4_formula_and_indication`: `\eqref{F_S}`, `(0, 1]` range, and `(I)` for `F_S` on
  `posDomain` under repaired `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`.
- `theorem5_formula_and_indication`: `\eqref{FB01}`, `(1 - 1/s, 1] ⊆ (0, 1]` range, and `(I)`
  for `F_B` on `posDomain`.
- `not_theorem5_without_VconNonempty`: counterexample showing `F_B` collapses to `0` if
  `VconNonempty` is omitted.
- `corollary6_nat` and `corollary6` (`\eqref{FS.eq.FB}`–`\eqref{FS.l.FB}`): `F_S ≤ F_B` and exact
  characterizations of `F_S = F_B` and `F_S < F_B`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section IndicationAndFormulas

private lemma zero_div_sub_max_eq_left {a b : ℝ} (ha : a = 0) (hb : b ≤ 1) :
    max (1 - a) b = 1 := by
  rw [ha, sub_zero, max_eq_left hb]

/-- Indication of Efficiency `(I)` for `F_S^♮` and `F_B^♮` on `nonnegNzDomain` under nonnegative
nonzero DMU inputs `X j` and repaired `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`
(`\label{Theorem10}`, `manuscript_0419.tex:634-639`). -/
theorem theorem10_indication_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    HasIndication (pps X Y P Q) (nonnegNzDomain X Y P Q) (F_SNat X Y P Q) ∧
      HasIndication (pps X Y P Q) (nonnegNzDomain X Y P Q) (F_BNat X Y P Q) := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  constructor
  · rintro ⟨x, y⟩ hxy
    have h9 := (lemma9 hX hV hVne hU hxy).1
    have hDM0 := DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy
    have hDP0 := DNatPlus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy
    have hDM := DNatMinus_nonneg hX hV hVne hU hxy
    have hDP := DNatPlus_nonneg hX hV hVne hU hxy
    have hDenPos : 0 < 1 + DNatPlus X Y P Q x y / (s : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hDP hs.le)
    have hA : 1 - DNatMinus X Y P Q x y / (m : ℝ) ≤ 1 := by
      linarith [div_nonneg hDM hm.le]
    have hB : 1 / (1 + DNatPlus X Y P Q x y / (s : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [div_nonneg hDP hs.le]) hDenPos.le
    constructor
    · intro h1
      rw [h9.1] at h1
      rcases max_eq_iff.mp h1 with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · have hM : DNatMinus X Y P Q x y = 0 := by
          have : DNatMinus X Y P Q x y / (m : ℝ) = 0 := by linarith
          exact (div_eq_zero_iff.mp this).resolve_right hm.ne'
        exact hDM0.mp hM
      · have hP : DNatPlus X Y P Q x y = 0 := by
          have hDenEq : 1 + DNatPlus X Y P Q x y / (s : ℝ) = 1 := by
            have := (div_eq_one_iff_eq hDenPos.ne').mp hEq
            exact this.symm
          have : DNatPlus X Y P Q x y / (s : ℝ) = 0 := by linarith
          exact (div_eq_zero_iff.mp this).resolve_right hs.ne'
        exact hDP0.mp hP
    · intro hSF
      rw [h9.1]
      exact zero_div_sub_max_eq_left (by rw [hDM0.mpr hSF, zero_div]) hB
  · rintro ⟨x, y⟩ hxy
    have h9 := (lemma9 hX hV hVne hU hxy).2
    have hDM0 := DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy
    have hDP0 := DNatPlus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy
    have hDM := DNatMinus_nonneg hX hV hVne hU hxy
    have hDP := DNatPlus_nonneg hX hV hVne hU hxy
    have hDenPos : 0 < (s : ℝ) * (1 + DNatPlus X Y P Q x y) := mul_pos hs (by linarith)
    have hC : 1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) ≤ 1 := by
      linarith [div_nonneg hDP hDenPos.le]
    constructor
    · intro h1
      rw [h9.1] at h1
      rcases max_eq_iff.mp h1 with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · have hM : DNatMinus X Y P Q x y = 0 := by
          have : DNatMinus X Y P Q x y / (m : ℝ) = 0 := by linarith
          exact (div_eq_zero_iff.mp this).resolve_right hm.ne'
        exact hDM0.mp hM
      · have hP : DNatPlus X Y P Q x y = 0 := by
          have : DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) = 0 := by
            linarith
          exact (div_eq_zero_iff.mp this).resolve_right hDenPos.ne'
        exact hDP0.mp hP
    · intro hSF
      rw [h9.1]
      exact zero_div_sub_max_eq_left (by rw [hDM0.mpr hSF, zero_div]) hC

/-- Specialization of `theorem10_indication_of_nonneg` to strictly positive DMU inputs `X j > 0`. -/
theorem theorem10_indication {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    HasIndication (pps X Y P Q) (nonnegNzDomain X Y P Q) (F_SNat X Y P Q) ∧
      HasIndication (pps X Y P Q) (nonnegNzDomain X Y P Q) (F_BNat X Y P Q) :=
  theorem10_indication_of_nonneg
    (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hVne hU

/-- **Theorem 4** formula `\eqref{F_S}` and `(0, 1]` bounds (`\label{Theorem4}`,
`manuscript_0419.tex:479-485`) generalized to nonnegative nonzero DMU inputs `X j`. -/
theorem theorem4_formula_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    F_S X Y P Q x y =
      max (1 - DMinus X Y P Q x y / (m : ℝ))
        (1 / (1 + DPlus X Y P Q x y / (s : ℝ))) ∧
      0 < F_S X Y P Q x y ∧ F_S X Y P Q x y ≤ 1 := by
  have hx := hxy.2.1
  have hy := hxy.2.2
  have h9 := (lemma9 hX hV hVne hU (posDomain_subset_nonnegNzDomain X Y P Q hxy)).1
  rw [F_S_eq_F_SNat_of_pos X Y P Q hx hy, DMinus_eq_DNatMinus_of_pos X Y P Q y hx,
    DPlus_eq_DNatPlus_of_pos X Y P Q x hy]
  exact h9

/-- **Theorem 4** Indication of Efficiency `(I)` for `F_S` on `posDomain` (`\label{Theorem4}`,
`manuscript_0419.tex:479-485`) generalized to nonnegative nonzero DMU inputs `X j`. -/
theorem theorem4_indication_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    HasIndication (pps X Y P Q) (posDomain X Y P Q) (F_S X Y P Q) := by
  rintro ⟨x, y⟩ hxy
  rw [F_S_eq_F_SNat_of_pos X Y P Q hxy.2.1 hxy.2.2]
  exact (theorem10_indication_of_nonneg hX hV hVne hU).1 ⟨x, y⟩
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)

/-- **Theorem 4** (`\label{Theorem4}`, `\eqref{F_S}`, `manuscript_0419.tex:479-485`) under standing
positive DMU data `(∀ j, IsPosVec (X j))` and repaired `\eqref{Vcon}` + `VconNonempty` +
`\eqref{Ucon}`: `(I)`, `\eqref{F_S}`, and `(0, 1]` range. (Note: literal `(WM)` is false for
`m ≥ 2` and is refuted by `not_weakMonotone_FS`; repaired `(WM)` cases are proved separately.) -/
theorem theorem4_formula_and_indication {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    HasIndication (pps X Y P Q) (posDomain X Y P Q) (F_S X Y P Q) ∧
      ∀ xy ∈ posDomain X Y P Q,
        F_S X Y P Q xy.1 xy.2 =
          max (1 - DMinus X Y P Q xy.1 xy.2 / (m : ℝ))
            (1 / (1 + DPlus X Y P Q xy.1 xy.2 / (s : ℝ))) ∧
          0 < F_S X Y P Q xy.1 xy.2 ∧ F_S X Y P Q xy.1 xy.2 ≤ 1 := by
  have hX' : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0 := fun j ↦
    ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩
  exact ⟨theorem4_indication_of_nonneg hX' hV hVne hU,
    fun ⟨x, y⟩ hxy ↦ theorem4_formula_of_nonneg hX' hV hVne hU hxy⟩

/-- **Theorem 5** formula `\eqref{FB01}` and `(1 - 1/s, 1]` range bounds (`\label{Theorem5}`,
`manuscript_0419.tex:499-506`) generalized to nonnegative nonzero DMU inputs `X j`. -/
theorem theorem5_formula_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    F_B X Y P Q x y =
      max (1 - DMinus X Y P Q x y / (m : ℝ))
        (1 - DPlus X Y P Q x y / ((s : ℝ) * (1 + DPlus X Y P Q x y))) ∧
      1 - 1 / (s : ℝ) < F_B X Y P Q x y ∧ 0 < F_B X Y P Q x y ∧ F_B X Y P Q x y ≤ 1 := by
  have hx := hxy.2.1
  have hy := hxy.2.2
  have h9 := (lemma9 hX hV hVne hU (posDomain_subset_nonnegNzDomain X Y P Q hxy)).2
  rw [F_B_eq_F_BNat_of_pos X Y P Q hx hy, DMinus_eq_DNatMinus_of_pos X Y P Q y hx,
    DPlus_eq_DNatPlus_of_pos X Y P Q x hy]
  exact h9

/-- **Theorem 5** Indication of Efficiency `(I)` for `F_B` on `posDomain` (`\label{Theorem5}`,
`manuscript_0419.tex:499-506`) generalized to nonnegative nonzero DMU inputs `X j`. -/
theorem theorem5_indication_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    HasIndication (pps X Y P Q) (posDomain X Y P Q) (F_B X Y P Q) := by
  rintro ⟨x, y⟩ hxy
  rw [F_B_eq_F_BNat_of_pos X Y P Q hxy.2.1 hxy.2.2]
  exact (theorem10_indication_of_nonneg hX hV hVne hU).2 ⟨x, y⟩
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)

/-- **Theorem 5** (`\label{Theorem5}`, `\eqref{FB01}`, `manuscript_0419.tex:499-506`) under standing
positive DMU data `(∀ j, IsPosVec (X j))` and repaired `\eqref{Vcon}` + `VconNonempty` +
`\eqref{Ucon}`: `(I)`, `\eqref{FB01}`, and `(1 - 1/s, 1]` range. (Note: `(SM)` and `(WM)` hold
for `m ≤ s`, proved separately; literal `(WM)` for `m > s` is refuted by
`not_weakMonotone_FB_of_gt`.) -/
theorem theorem5_formula_and_indication {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    HasIndication (pps X Y P Q) (posDomain X Y P Q) (F_B X Y P Q) ∧
      ∀ xy ∈ posDomain X Y P Q,
        F_B X Y P Q xy.1 xy.2 =
          max (1 - DMinus X Y P Q xy.1 xy.2 / (m : ℝ))
            (1 - DPlus X Y P Q xy.1 xy.2 / ((s : ℝ) * (1 + DPlus X Y P Q xy.1 xy.2))) ∧
          1 - 1 / (s : ℝ) < F_B X Y P Q xy.1 xy.2 ∧
          0 < F_B X Y P Q xy.1 xy.2 ∧ F_B X Y P Q xy.1 xy.2 ≤ 1 := by
  have hX' : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0 := fun j ↦
    ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩
  exact ⟨theorem5_indication_of_nonneg hX' hV hVne hU,
    fun ⟨x, y⟩ hxy ↦ theorem5_formula_of_nonneg hX' hV hVne hU hxy⟩

private def ce1B_X : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
private def ce1B_Y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
private def ce1B_P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
private def ce1B_Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1]]

/-- Counterexample showing `F_B` collapses to `0` (`sSup ∅ = 0`) under literal `\eqref{Vcon}` and
`\eqref{Ucon}` without `VconNonempty`, refuting Theorem 5 (`0 < F_B`) without nonemptiness. -/
theorem not_theorem5_without_VconNonempty :
    ∃ (n m s p q : ℕ) (_ : NeZero n) (_ : NeZero m) (_ : NeZero s)
      (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
      (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
      (x : Fin m → ℝ) (y : Fin s → ℝ),
      (∀ j, IsPosVec (X j) ∧ IsPosVec (Y j)) ∧
      SatisfiesVcon P ∧ SatisfiesUcon Q ∧ ¬ SatisfiesVconNonempty P ∧
      (x, y) ∈ posDomain X Y P Q ∧
      F_B X Y P Q x y = 0 := by
  have hPps : pps ce1B_X ce1B_Y ce1B_P ce1B_Q = Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_univ, iff_true, mem_pps_iff]
    let lam0 := max 0 (y 0)
    let alp0 := max 0 (lam0 - x 0)
    refine ⟨![lam0], ![alp0], ![0], fun j ↦ by fin_cases j; exact le_max_left _ _,
      fun a ↦ by fin_cases a; exact le_max_left _ _, fun b ↦ by fin_cases b; exact le_rfl,
      fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i
      have hx : lam0 - alp0 ≤ x 0 := by linarith [le_max_right 0 (lam0 - x 0)]
      simpa [ce1B_X, ce1B_P, Matrix.mulVec, dotProduct, lam0, alp0] using hx
    · fin_cases r
      have hy : y 0 ≤ lam0 := le_max_right 0 (y 0)
      simp [ce1B_Y, ce1B_Q, Matrix.mulVec, dotProduct, hy]
  have hV : SatisfiesVcon ce1B_P := by
    intro v hv hvP
    right; ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h1 := hvP 0
    have hp : (ce1B_Pᵀ *ᵥ v) 0 = v 0 := by simp [ce1B_P, Matrix.mulVec, dotProduct]
    rw [Pi.zero_apply]; exact le_antisymm (by linarith) (hv 0)
  have hU : SatisfiesUcon ce1B_Q := by
    refine ⟨⟨![1], fun r ↦ by fin_cases r; norm_num, fun b ↦ by
        fin_cases b; simp [ce1B_Q, Matrix.mulVec, dotProduct], fun h ↦ by
        have := congrFun h 0; norm_num at this⟩,
      fun u hu _ hne r ↦ ?_⟩
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    exact lt_of_le_of_ne (hu 0) fun h0 ↦ hne (funext fun r' ↦ by
      have : r' = 0 := Subsingleton.elim r' 0; subst this; exact h0.symm)
  have hVne : ¬ SatisfiesVconNonempty ce1B_P := by
    rintro ⟨v, hv, hvP, hne⟩
    rcases hV v hv hvP with hPos | rfl
    · have h1 := hvP 0
      have hp : (ce1B_Pᵀ *ᵥ v) 0 = v 0 := by simp [ce1B_P, Matrix.mulVec, dotProduct]
      linarith [hPos 0]
    · exact hne rfl
  refine ⟨1, 1, 1, 1, 1, inferInstance, inferInstance, inferInstance,
    ce1B_X, ce1B_Y, ce1B_P, ce1B_Q, ![1], ![1], ?_, hV, hU, hVne, ?_, ?_⟩
  · intro j; fin_cases j; exact ⟨fun i ↦ by fin_cases i; norm_num [ce1B_X],
      fun r ↦ by fin_cases r; norm_num [ce1B_Y]⟩
  · refine ⟨?_, fun i ↦ by fin_cases i; norm_num, fun r ↦ by fin_cases r; norm_num⟩
    rw [hPps]; trivial
  · rw [F_B_def]
    have hEmpty : {val : ℝ | ∃ dMinus dPlus,
        FrontierSlackFeasible ce1B_X ce1B_Y ce1B_P ce1B_Q ![1] ![1] dMinus dPlus ∧
        val = gMinus ![1] dMinus * hPlus ![1] dPlus} = ∅ := by
      ext val
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨dM, dP, ⟨_, _, _, hAll⟩, _⟩
      refine hAll (![1] - dM - 1, ![1] + dP)
        (fun i ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith) (fun r ↦ le_rfl) ?_ ?_
      · left; intro hEq; have h0 := congrFun hEq 0
        simp only [Pi.sub_apply, Pi.one_apply] at h0; linarith
      · rw [hPps]; trivial
    rw [hEmpty, Real.sSup_empty]

end IndicationAndFormulas

section Corollary6

private lemma cor6_rhs_le_and_iff {s : ℕ} [NeZero s] {dP : ℝ} (hdP : 0 ≤ dP) :
    1 / (1 + dP / (s : ℝ)) ≤ 1 - dP / ((s : ℝ) * (1 + dP)) ∧
      (1 / (1 + dP / (s : ℝ)) = 1 - dP / ((s : ℝ) * (1 + dP)) ↔ s = 1 ∨ dP = 0) := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast NeZero.pos s
  have h1 : 0 < 1 + dP / (s : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hdP hs.le)
  have h2 : 0 < 1 + dP := by linarith
  have h3 : 0 < (s : ℝ) * (1 + dP) := mul_pos hs h2
  have hDiff : (1 - dP / ((s : ℝ) * (1 + dP))) - 1 / (1 + dP / (s : ℝ)) =
      (dP ^ 2 * ((s : ℝ) - 1)) / ((s : ℝ) ^ 2 * (1 + dP / (s : ℝ)) * (1 + dP)) := by
    field_simp [hs.ne', h1.ne', h2.ne']
    ring
  have hDenPos : 0 < (s : ℝ) ^ 2 * (1 + dP / (s : ℝ)) * (1 + dP) :=
    mul_pos (mul_pos (sq_pos_of_pos hs) h1) h2
  have hNumNonneg : 0 ≤ dP ^ 2 * ((s : ℝ) - 1) :=
    mul_nonneg (sq_nonneg dP) (sub_nonneg.mpr hs1)
  have hLe : 1 / (1 + dP / (s : ℝ)) ≤ 1 - dP / ((s : ℝ) * (1 + dP)) := by
    have : 0 ≤ (1 - dP / ((s : ℝ) * (1 + dP))) - 1 / (1 + dP / (s : ℝ)) := by
      rw [hDiff]; exact div_nonneg hNumNonneg hDenPos.le
    linarith
  refine ⟨hLe, ?_⟩
  constructor
  · intro hEq
    have hZero : (dP ^ 2 * ((s : ℝ) - 1)) /
        ((s : ℝ) ^ 2 * (1 + dP / (s : ℝ)) * (1 + dP)) = 0 := by linarith
    have hMul0 : dP ^ 2 * ((s : ℝ) - 1) = 0 :=
      (div_eq_zero_iff.mp hZero).resolve_right hDenPos.ne'
    rcases mul_eq_zero.mp hMul0 with hd2 | hsSub
    · right; exact sq_eq_zero_iff.mp hd2
    · left; have hsEq : (s : ℝ) = 1 := by linarith
      exact Nat.cast_eq_one.mp hsEq
  · rintro (rfl | rfl)
    · simp; field_simp [h2.ne']; ring
    · simp

/-- Natural zero-handling version of **Corollary 6** (`\label{Co6}`,
`\eqref{FS.eq.FB}`–`\eqref{FS.l.FB}`, `manuscript_0419.tex:521-531`) on `nonnegNzDomain`. -/
theorem corollary6_nat {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    F_SNat X Y P Q x y ≤ F_BNat X Y P Q x y ∧
      (F_SNat X Y P Q x y = F_BNat X Y P Q x y ↔
        s = 1 ∨ DNatMinus X Y P Q x y / (m : ℝ) ≤
          DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))) ∧
      (F_SNat X Y P Q x y < F_BNat X Y P Q x y ↔
        2 ≤ s ∧ DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) <
          DNatMinus X Y P Q x y / (m : ℝ)) := by
  have h9 := lemma9 hX hV hVne hU hxy
  have hDP := DNatPlus_nonneg hX hV hVne hU hxy
  have hDM0 := DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy
  have hDP0 := DNatPlus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy
  obtain ⟨hRhsLe, hRhsEqIff⟩ := cor6_rhs_le_and_iff (s := s) hDP
  let lhs : ℝ := 1 - DNatMinus X Y P Q x y / (m : ℝ)
  let rhsS : ℝ := 1 / (1 + DNatPlus X Y P Q x y / (s : ℝ))
  let rhsB : ℝ := 1 - DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y))
  have hLe : F_SNat X Y P Q x y ≤ F_BNat X Y P Q x y := by
    rw [h9.1.1, h9.2.1]
    exact max_le_max le_rfl hRhsLe
  have hEqIff : F_SNat X Y P Q x y = F_BNat X Y P Q x y ↔
      s = 1 ∨ DNatMinus X Y P Q x y / (m : ℝ) ≤
        DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) := by
    rw [h9.1.1, h9.2.1]
    constructor
    · intro hEq
      change max lhs rhsS = max lhs rhsB at hEq
      rcases le_or_gt rhsB lhs with hL | hLt
      · right; dsimp [lhs, rhsB] at hL; linarith
      · have hBgtS : rhsB = rhsS := by
          have hMaxB : max lhs rhsB = rhsB := max_eq_right hLt.le
          rcases max_choice lhs rhsS with hMS | hMS
          · exfalso; linarith [hEq, hMaxB, hMS, hLt]
          · linarith [hEq, hMaxB, hMS]
        rcases hRhsEqIff.mp hBgtS.symm with rfl | hDPZero
        · left; rfl
        · right
          have hDMZero : DNatMinus X Y P Q x y = 0 := hDM0.mpr (hDP0.mp hDPZero)
          rw [hDMZero, hDPZero, zero_div, zero_div]
    · rintro (rfl | hIn)
      · have hEq : rhsS = rhsB := hRhsEqIff.mpr (Or.inl rfl)
        change max lhs rhsS = max lhs rhsB
        rw [hEq]
      · have hL : rhsB ≤ lhs := by dsimp [lhs, rhsB]; linarith
        change max lhs rhsS = max lhs rhsB
        rw [max_eq_left (hRhsLe.trans hL), max_eq_left hL]
  have hLtIff : F_SNat X Y P Q x y < F_BNat X Y P Q x y ↔
      2 ≤ s ∧ DNatPlus X Y P Q x y / ((s : ℝ) * (1 + DNatPlus X Y P Q x y)) <
        DNatMinus X Y P Q x y / (m : ℝ) := by
    have hPosS : 1 ≤ s := NeZero.pos s
    rw [lt_iff_le_and_ne, and_iff_right hLe, ne_eq, hEqIff, not_or, not_le]
    constructor
    · rintro ⟨hne1, hgt⟩
      exact ⟨by omega, hgt⟩
    · rintro ⟨hs2, hgt⟩
      exact ⟨by omega, hgt⟩
  exact ⟨hLe, hEqIff, hLtIff⟩

/-- **Corollary 6** (`\label{Co6}`, `\eqref{FS.eq.FB}`–`\eqref{FS.l.FB}`,
`manuscript_0419.tex:521-531`) on `posDomain` under repaired `\eqref{Vcon}` + `VconNonempty` +
`\eqref{Ucon}` (generalized to nonnegative nonzero DMU inputs `X j`). -/
theorem corollary6_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    F_S X Y P Q x y ≤ F_B X Y P Q x y ∧
      (F_S X Y P Q x y = F_B X Y P Q x y ↔
        s = 1 ∨ DMinus X Y P Q x y / (m : ℝ) ≤
          DPlus X Y P Q x y / ((s : ℝ) * (1 + DPlus X Y P Q x y))) ∧
      (F_S X Y P Q x y < F_B X Y P Q x y ↔
        2 ≤ s ∧ DPlus X Y P Q x y / ((s : ℝ) * (1 + DPlus X Y P Q x y)) <
          DMinus X Y P Q x y / (m : ℝ)) := by
  have hx := hxy.2.1
  have hy := hxy.2.2
  rw [F_S_eq_F_SNat_of_pos X Y P Q hx hy, F_B_eq_F_BNat_of_pos X Y P Q hx hy,
    DMinus_eq_DNatMinus_of_pos X Y P Q y hx, DPlus_eq_DNatPlus_of_pos X Y P Q x hy]
  exact corollary6_nat hX hV hVne hU (posDomain_subset_nonnegNzDomain X Y P Q hxy)

/-- **Corollary 6** (`\label{Co6}`, `manuscript_0419.tex:521-531`) under standing positive DMU
data `(∀ j, IsPosVec (X j))`. -/
theorem corollary6 {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    F_S X Y P Q x y ≤ F_B X Y P Q x y ∧
      (F_S X Y P Q x y = F_B X Y P Q x y ↔
        s = 1 ∨ DMinus X Y P Q x y / (m : ℝ) ≤
          DPlus X Y P Q x y / ((s : ℝ) * (1 + DPlus X Y P Q x y))) ∧
      (F_S X Y P Q x y < F_B X Y P Q x y ↔
        2 ≤ s ∧ DPlus X Y P Q x y / ((s : ℝ) * (1 + DPlus X Y P Q x y)) <
          DMinus X Y P Q x y / (m : ℝ)) :=
  corollary6_of_nonneg (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hVne hU hxy

end Corollary6

end Papers.arxiv_2404_14820
