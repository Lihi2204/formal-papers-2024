module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16590.ExtremalDependence
public import Papers.arxiv_2403_16590.ExtremalIndex
public import Papers.arxiv_2403_16590.Identifiability

/-!
# Model Parameterization, Orthogonal Reparameterization, and Thames (3, 3) Analysis

Identifiability of the maximal moving-average coefficient `β_J = betaMax β`, the restricted
parameter space `Θ_{p,q}` and its orthogonal reparameterization `Θ̃_{p,q}` via `(δ, ε)` (Eqs.
(5.1)–(5.3)), zero-redundancy lemmas for boundary values `δ_i = 0` and `ε_j = 0`, non-uniqueness
counterexamples within `Θ_{p,q}`, subscript-typo counterexample for Eq. (5.3), and
identifiability analysis of the fitted River Thames `Max-ARMA(3, 3)` model.

## Main declarations

* `Papers.«arxiv-2403.16590».isMaCoeffIdentifiable_of_eq_betaMax`: unconditional identifiability
  of any `β_J` attaining `betaMax β` under stationarity.
* `Papers.«arxiv-2403.16590».InMaxArmaParamSpace`,
  `Papers.«arxiv-2403.16590».InMaxArmaParamSpace.isStationaryMaxArmaCoeffs`: parameter space
  `Θ_{p,q}` and stationarity deduction.
* `Papers.«arxiv-2403.16590».deltaOfAlpha`, `Papers.«arxiv-2403.16590».epsilonOfBeta`,
  `Papers.«arxiv-2403.16590».alphaOfDelta`, `Papers.«arxiv-2403.16590».betaOfDeltaEpsilon`,
  `Papers.«arxiv-2403.16590».deltaUpperBound`, `Papers.«arxiv-2403.16590».InTildeParamSpace`,
  `Papers.«arxiv-2403.16590».maxArmaParamEquiv`: orthogonal reparameterization
  `Θ_{p,q} ≃ Θ̃_{p,q}` with the corrected `Δ_p` upper bound on `δ_p`.
* `Papers.«arxiv-2403.16590».not_isArCoeffIdentifiable_of_delta_eq_zero`,
  `Papers.«arxiv-2403.16590».not_isMaCoeffIdentifiable_of_epsilon_eq_zero`: zero-redundancy
  results for `δ_i = 0` (`i < p`) and `ε_j = 0` (`j < q`).
* `Papers.«arxiv-2403.16590».counterexample_paramSpace_nonunique_ma`,
  `Papers.«arxiv-2403.16590».counterexample_paramSpace_nonunique_ar`,
  `Papers.«arxiv-2403.16590».counterexample_tildeParamSpace_subscript_typo`: distinct points in
  `Θ_{p,q}` yielding identical `gammaSeq`/`causalPath`, and Eq. (5.3) `Δ_i → Δ_p` erratum.
* `Papers.«arxiv-2403.16590».thamesAlpha`, `Papers.«arxiv-2403.16590».thamesBeta`,
  `Papers.«arxiv-2403.16590».thames_three_three_identifiability`: identifiability audit of the
  River Thames `Max-ARMA(3, 3)` parameter estimates.

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/extremal_index.tex` (L19–21): `isMaCoeffIdentifiable_of_eq_betaMax`.
* `Sections/inference.tex` (`\label{Max-ARMA:subsec:model_param}`,
  `\label{Max-ARMA:eqn:delta_def}`, `\label{Max-ARMA:eqn:epsilon_def}`,
  `\label{Max-ARMA:eqn:transformed parameterspace}`, Eqs. (5.1)–(5.3)):
  `InMaxArmaParamSpace`, `deltaOfAlpha`, `epsilonOfBeta`, `alphaOfDelta`, `betaOfDeltaEpsilon`,
  `deltaUpperBound`, `InTildeParamSpace`, `maxArmaParamEquiv`, zero-redundancy lemmas, and
  counterexamples.
* `Sections/illustration.tex` (L29): `thamesAlpha`, `thamesBeta`,
  `thames_three_three_identifiability`.

## Formalization notes

* `Sections/inference.tex` (`\label{Max-ARMA:subsec:model_param}`, L5 & L20): `Θ_{p,q}` does not
  prevent multiple distinct parameter vectors from inducing identical sample paths, marginal
  scale, extremal index, and extremal dependence; see `counterexample_paramSpace_nonunique_ma`
  and `counterexample_paramSpace_nonunique_ar`.
* `Sections/inference.tex` (Eq. (5.3), `\label{Max-ARMA:eqn:transformed parameterspace}`):
  the upper bound on `δ_p` is written with subscript typo `Δ_i` rather than `Δ_p`, refuted by
  `counterexample_tildeParamSpace_subscript_typo`.
* `Sections/illustration.tex` (L29): the fitted River Thames `Max-ARMA(3, 3)` coefficients
  `β_2 = 2.16` and `β_3 = 0.99` are not identifiable, and setting both to `0` leaves `gammaSeq`
  and `causalPath` unchanged; see `thames_three_three_identifiability`.
-/

public section

namespace Papers.arxiv_2403_16590

open Real
open scoped BigOperators

/-! ### 1. Identifiability of the Maximal Moving-Average Coefficient -/

section BetaMaxIdentifiability

/-- Any index `J` attaining `betaMax β` satisfies `arCoeff α J.1 < β J` under stationarity. -/
theorem arCoeff_lt_of_eq_betaMax {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {J : Fin (q + 1)} (hJ : β J = betaMax β) :
    arCoeff α J.1 < β J := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have h1 : 1 ≤ β J := hc.one_le_betaMax.trans_eq hJ.symm
  rw [arCoeff_def]
  split_ifs
  · exact (h.alpha_lt_one ⟨J.1 - 1, by omega⟩).trans_le h1
  · exact lt_of_lt_of_le zero_lt_one h1

/-- If `1 ≤ J.1 ≤ p` and `β J = betaMax β`, then `α_J < β_J` under stationarity. -/
theorem alpha_lt_of_eq_betaMax {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {J : Fin (q + 1)} (hJ : β J = betaMax β)
    (hJ1 : 1 ≤ J.1) (hJp : J.1 ≤ p) :
    α ⟨J.1 - 1, by omega⟩ < β J := by
  have hlt := arCoeff_lt_of_eq_betaMax h hJ
  rw [arCoeff_def] at hlt
  simp only [hJ1, hJp, and_self, ↓reduceDIte] at hlt
  exact hlt

/-- Under stationarity, any moving-average coefficient `β J` attaining `betaMax β` is
unconditionally identifiable. -/
theorem isMaCoeffIdentifiable_of_eq_betaMax {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {J : Fin (q + 1)}
    (hJ : β J = betaMax β) :
    IsMaCoeffIdentifiable hp α β J := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hJ_pos : 0 < β J := hc.betaMax_pos.trans_eq hJ.symm
  rw [isMaCoeffIdentifiable_iff_lt_beta hc J, gammaSeq_def, Finset.sup'_lt_iff]
  rintro ⟨j, a⟩ hja
  rw [mem_maxArmaIndexSet] at hja
  dsimp only at hja ⊢
  rcases eq_or_ne j J with rfl | hj_ne
  · simp [Function.update_self, hJ_pos]
  · have hj_lt : j.1 < J.1 := by
      have hne : j.1 ≠ J.1 := fun heq ↦ hj_ne (Fin.ext heq)
      omega
    have hex : ∃ i : Fin p, 1 ≤ (a i).1 := by
      by_contra! hall
      have hsum0 : ∑ i : Fin p, (i.1 + 1) * (a i).1 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show (a i).1 = 0 by have := hall i; omega]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hpow : ∀ k : Fin p, 0 ≤ α k ^ (a k).1 ∧ α k ^ (a k).1 ≤ 1 := fun k ↦
      ⟨pow_nonneg (hc.alpha_nonneg k) _, pow_le_one₀ (hc.alpha_nonneg k) (h.alpha_lt_one k).le⟩
    have hi₀_lt : α i₀ ^ (a i₀).1 < 1 :=
      (pow_le_pow_of_le_one (hc.alpha_nonneg i₀) (h.alpha_lt_one i₀).le hi₀).trans_lt
        (by simpa using h.alpha_lt_one i₀)
    have hsplit : ∏ k : Fin p, α k ^ (a k).1 =
        α i₀ ^ (a i₀).1 * ∏ k ∈ Finset.univ.erase i₀, α k ^ (a k).1 :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (a k).1) (Finset.mem_univ i₀)).symm
    have her_le : ∏ k ∈ Finset.univ.erase i₀, α k ^ (a k).1 ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (hpow k).1) (fun k _ ↦ (hpow k).2)
    have hprod_lt : ∏ k : Fin p, α k ^ (a k).1 < 1 := by
      rw [hsplit]
      exact (mul_le_mul_of_nonneg_left her_le (hpow i₀).1).trans_lt (by simpa using hi₀_lt)
    have hprod_nn : 0 ≤ ∏ k : Fin p, α k ^ (a k).1 := Finset.prod_nonneg fun k _ ↦ (hpow k).1
    rw [Function.update_of_ne hj_ne]
    exact (mul_le_mul_of_nonneg_right ((le_betaMax β j).trans_eq hJ.symm) hprod_nn).trans_lt
      (by simpa using mul_lt_mul_of_pos_left hprod_lt hJ_pos)

/-- There exists an index `J` attaining `betaMax β` that is identifiable under stationarity. -/
theorem exists_eq_betaMax_and_isMaCoeffIdentifiable {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) :
    ∃ J : Fin (q + 1), β J = betaMax β ∧ IsMaCoeffIdentifiable hp α β J :=
  let ⟨J, hJ⟩ := exists_eq_betaMax β
  ⟨J, hJ, isMaCoeffIdentifiable_of_eq_betaMax h hJ⟩

end BetaMaxIdentifiability

/-! ### 2. Model Parameter Space `Θ_{p,q}` -/

section ParamSpace

/-- `pairArMax α k` depends only on coordinates `i` with `i.1 + 1 < k`. -/
theorem pairArMax_congr_lt {p : ℕ} {α α' : Fin p → ℝ} {k : ℕ}
    (h : ∀ i : Fin p, i.1 + 1 < k → α i = α' i) :
    pairArMax α k = pairArMax α' k := by
  by_cases hk : 2 ≤ k
  · rw [pairArMax_def, pairArMax_def]
    simp only [hk, ↓reduceDIte]
    refine Finset.sup'_congr _ rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjk : j < k := lt_of_le_of_lt hj2 (Nat.div_lt_self (by omega) (by norm_num))
    have har : ∀ m : ℕ, 1 ≤ m → m < k → arCoeff α m = arCoeff α' m := fun m hm1 hmk ↦ by
      rw [arCoeff_def, arCoeff_def]
      split_ifs
      · exact h ⟨m - 1, by omega⟩ (by dsimp; omega)
      · rfl
    rw [har j hj1 hjk, har (k - j) (by omega) (by omega)]
  · rw [pairArMax_of_lt α (not_le.mp hk), pairArMax_of_lt α' (not_le.mp hk)]

/-- Nonnegativity of `pairArMax α k` from nonnegativity of coordinates `< k`. -/
theorem pairArMax_nonneg_of_lt {p : ℕ} {α : Fin p → ℝ} {k : ℕ}
    (h : ∀ i : Fin p, i.1 + 1 < k → 0 ≤ α i) :
    0 ≤ pairArMax α k := by
  by_cases hk : 2 ≤ k
  · have ha_nn : ∀ m : ℕ, m < k → 0 ≤ arCoeff α m := fun m hmk ↦ by
      rw [arCoeff_def]
      split_ifs
      · exact h ⟨m - 1, by omega⟩ (by dsimp; omega)
      · exact le_rfl
    exact (mul_nonneg (ha_nn 1 (by omega)) (ha_nn (k - 1) (by omega))).trans
      (le_pairArMax_of_mem α hk (Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hk (by omega)⟩))
  · simp [pairArMax_of_lt α (not_le.mp hk)]

/-- Explicit evaluation of `pairArMax α 2` when `2 ≤ p`. -/
theorem pairArMax_two {p : ℕ} (hp : 2 ≤ p) (α : Fin p → ℝ) :
    pairArMax α 2 = α ⟨0, by omega⟩ * α ⟨0, by omega⟩ := by
  rw [pairArMax_def]
  simp only [show (2 : ℕ) ≤ 2 by omega, ↓reduceDIte]
  have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
  simp_rw [hIcc, Finset.sup'_singleton, show 2 - 1 = 1 by omega]
  rw [arCoeff_succ_lt α (by omega)]

/-- Explicit evaluation of `pairArMax α 3` when `3 ≤ p`. -/
theorem pairArMax_three {p : ℕ} (hp : 3 ≤ p) (α : Fin p → ℝ) :
    pairArMax α 3 = α ⟨0, by omega⟩ * α ⟨1, by omega⟩ := by
  rw [pairArMax_def]
  simp only [show 2 ≤ 3 by omega, ↓reduceDIte]
  have hIcc : Finset.Icc 1 (3 / 2) = {1} := by decide
  simp_rw [hIcc, Finset.sup'_singleton, show 3 - 1 = 2 by omega]
  rw [arCoeff_succ_lt α (i := 0) (by omega), arCoeff_succ_lt α (i := 1) (by omega)]

/-- The restricted `Max-ARMA(p, q)` parameter space `Θ_{p,q}` (`Sections/inference.tex`). -/
def InMaxArmaParamSpace {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) : Prop :=
  (0 ≤ α ⟨0, hp⟩ ∧ α ⟨0, hp⟩ < 1) ∧
    (∀ i : Fin p, 1 ≤ i.1 → i.1 + 1 < p → pairArMax α (i.1 + 1) ≤ α i ∧ α i < 1) ∧
    (pairArMax α p < α ⟨p - 1, by omega⟩ ∧ α ⟨p - 1, by omega⟩ < 1) ∧
    β 0 = 1 ∧
    (∀ j : Fin (q + 1), 1 ≤ j.1 → j.1 < q →
      if j.1 ≤ p then arCoeff α j.1 ≤ β j else 0 ≤ β j) ∧
    (1 ≤ q →
      if q ≤ p then max (arCoeff α q) 0 < β ⟨q, Nat.lt_succ_self q⟩
      else 0 < β ⟨q, Nat.lt_succ_self q⟩)

/-- Unfolding of `InMaxArmaParamSpace`. -/
@[simp] theorem inMaxArmaParamSpace_iff {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) :
    InMaxArmaParamSpace hp α β ↔
      (0 ≤ α ⟨0, hp⟩ ∧ α ⟨0, hp⟩ < 1) ∧
        (∀ i : Fin p, 1 ≤ i.1 → i.1 + 1 < p → pairArMax α (i.1 + 1) ≤ α i ∧ α i < 1) ∧
        (pairArMax α p < α ⟨p - 1, by omega⟩ ∧ α ⟨p - 1, by omega⟩ < 1) ∧
        β 0 = 1 ∧
        (∀ j : Fin (q + 1), 1 ≤ j.1 → j.1 < q →
          if j.1 ≤ p then arCoeff α j.1 ≤ β j else 0 ≤ β j) ∧
        (1 ≤ q →
          if q ≤ p then max (arCoeff α q) 0 < β ⟨q, Nat.lt_succ_self q⟩
          else 0 < β ⟨q, Nat.lt_succ_self q⟩) :=
  Iff.rfl

private lemma alpha_bounds_of_inMaxArmaParamSpace {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) :
    ∀ k : ℕ, ∀ hk : k < p, 0 ≤ α ⟨k, hk⟩ ∧ α ⟨k, hk⟩ < 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact h.1
    · have hpair_nn : 0 ≤ pairArMax α (k + 1) :=
        pairArMax_nonneg_of_lt fun i hi ↦ (ih i.1 (by omega) i.2).1
      rcases Nat.lt_or_ge (k + 1) p with hk_lt | hk_ge
      · obtain ⟨hle, hlt⟩ := h.2.1 ⟨k, hk⟩ hk_pos hk_lt
        exact ⟨hpair_nn.trans hle, hlt⟩
      · have hkp : k = p - 1 := by omega
        subst hkp
        have heq : (⟨p - 1, hk⟩ : Fin p) = ⟨p - 1, by omega⟩ := rfl
        have hp_eq : p - 1 + 1 = p := by omega
        rw [hp_eq] at hpair_nn
        obtain ⟨hlt_lo, hlt_hi⟩ := h.2.2.1
        rw [heq]
        exact ⟨(hpair_nn.trans_lt hlt_lo).le, hlt_hi⟩

/-- Every parameter pair in `Θ_{p,q}` satisfies `IsStationaryMaxArmaCoeffs`. -/
theorem InMaxArmaParamSpace.isStationaryMaxArmaCoeffs {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) :
    IsStationaryMaxArmaCoeffs hp α β := by
  have hα : ∀ i : Fin p, 0 ≤ α i ∧ α i < 1 := fun i ↦
    alpha_bounds_of_inMaxArmaParamSpace h i.1 i.2
  have har_nn : ∀ m : ℕ, 0 ≤ arCoeff α m := fun m ↦ by
    rw [arCoeff_def]; split_ifs <;> [exact (hα _).1; exact le_rfl]
  have hα_last_pos : 0 < α ⟨p - 1, by omega⟩ :=
    (pairArMax_nonneg_of_lt fun i _ ↦ (hα i).1).trans_lt h.2.2.1.1
  have hβ_zero : β 0 = 1 := h.2.2.2.1
  have hβ_q_pos : 0 < β ⟨q, Nat.lt_succ_self q⟩ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp [hβ_zero]
    · have hq := h.2.2.2.2.2 hq_pos
      split_ifs at hq
      · exact (le_max_right _ _).trans_lt hq
      · exact hq
  have hβ_nn : ∀ j : Fin (q + 1), 0 ≤ β j := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [(Fin.ext hj0 : j = 0), hβ_zero]; exact zero_le_one
    · rcases Nat.lt_or_ge j.1 q with hj_lt | hj_ge
      · have hj := h.2.2.2.2.1 j hj_pos hj_lt
        split_ifs at hj
        · exact (har_nn j.1).trans hj
        · exact hj
      · rw [(Fin.ext (by have := j.2; dsimp; omega) : j = ⟨q, Nat.lt_succ_self q⟩)]
        exact hβ_q_pos.le
  rw [isStationaryMaxArmaCoeffs_iff, isMaxArmaCoeffs_iff]
  exact ⟨⟨fun i ↦ (hα i).1, hα_last_pos, hβ_zero, hβ_nn, hβ_q_pos⟩, fun i ↦ (hα i).2⟩

/-- `IsMaxArmaCoeffs` projection from `InMaxArmaParamSpace`. -/
theorem InMaxArmaParamSpace.isMaxArmaCoeffs {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) : IsMaxArmaCoeffs hp α β :=
  ((isStationaryMaxArmaCoeffs_iff hp α β).mp h.isStationaryMaxArmaCoeffs).1

/-- Nonnegativity of `α i` from `InMaxArmaParamSpace`. -/
theorem InMaxArmaParamSpace.alpha_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) (i : Fin p) : 0 ≤ α i :=
  h.isMaxArmaCoeffs.alpha_nonneg i

/-- Strict upper bound `α i < 1` from `InMaxArmaParamSpace`. -/
theorem InMaxArmaParamSpace.alpha_lt_one {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) (i : Fin p) : α i < 1 :=
  h.isStationaryMaxArmaCoeffs.alpha_lt_one i

/-- Normalization `β 0 = 1` from `InMaxArmaParamSpace`. -/
theorem InMaxArmaParamSpace.beta_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) : β 0 = 1 :=
  h.isMaxArmaCoeffs.beta_zero

end ParamSpace

/-! ### 3. Orthogonal Reparameterization `(δ, ε)` and `Θ̃_{p,q}` -/

section Reparameterization

/-- Forward autoregressive reparameterization `δ = deltaOfAlpha α` (Eq. (5.1)). -/
def deltaOfAlpha {p : ℕ} (α : Fin p → ℝ) (i : Fin p) : ℝ :=
  if i.1 = 0 then α i else α i - pairArMax α (i.1 + 1)

/-- Definitional unfolding of `deltaOfAlpha`. -/
theorem deltaOfAlpha_def {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    deltaOfAlpha α i = if i.1 = 0 then α i else α i - pairArMax α (i.1 + 1) := by rfl

/-- Unified pointwise formula `deltaOfAlpha α i = α i - pairArMax α (i.1 + 1)`. -/
theorem deltaOfAlpha_apply {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    deltaOfAlpha α i = α i - pairArMax α (i.1 + 1) := by
  rw [deltaOfAlpha_def]
  split_ifs with h0
  · rw [pairArMax_of_lt α (by omega), sub_zero]
  · rfl

/-- Evaluation of `deltaOfAlpha` at the first index (`i.1 = 0`). -/
theorem deltaOfAlpha_zero {p : ℕ} (α : Fin p → ℝ) {i : Fin p} (hi : i.1 = 0) :
    deltaOfAlpha α i = α i := by
  rw [deltaOfAlpha_def]
  simp only [hi, ↓reduceIte]

/-- Forward moving-average reparameterization `ε = epsilonOfBeta α β` (Eq. (5.2)). -/
def epsilonOfBeta {p q : ℕ} (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (j : Fin q) : ℝ :=
  if j.1 + 1 ≤ p then β j.succ - arCoeff α (j.1 + 1) else β j.succ

/-- Definitional unfolding of `epsilonOfBeta`. -/
theorem epsilonOfBeta_def {p q : ℕ} (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (j : Fin q) :
    epsilonOfBeta α β j =
      if j.1 + 1 ≤ p then β j.succ - arCoeff α (j.1 + 1) else β j.succ := by rfl

/-- Unified pointwise formula `epsilonOfBeta α β j = β j.succ - arCoeff α (j.1 + 1)`. -/
theorem epsilonOfBeta_apply {p q : ℕ} (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (j : Fin q) :
    epsilonOfBeta α β j = β j.succ - arCoeff α (j.1 + 1) := by
  rw [epsilonOfBeta_def]
  split_ifs with hj
  · rfl
  · rw [arCoeff_of_gt α (not_le.mp hj), sub_zero]

/-- Inverse autoregressive map reconstructing `α` recursively from `δ`. -/
noncomputable def alphaOfDelta {p : ℕ} (δ : Fin p → ℝ) (i : Fin p) : ℝ :=
  if hi0 : i.1 = 0 then δ i
  else
    δ i +
      (Finset.Icc 1 ((i.1 + 1) / 2)).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos (by omega) (by omega)⟩⟩
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ i.1 then
          alphaOfDelta δ ⟨j - 1, by omega⟩ * alphaOfDelta δ ⟨i.1 - j, by omega⟩ else 0)
termination_by i.1
decreasing_by all_goals omega

/-- Evaluation of `alphaOfDelta` at the first index (`i.1 = 0`). -/
theorem alphaOfDelta_zero {p : ℕ} (δ : Fin p → ℝ) {i : Fin p} (hi : i.1 = 0) :
    alphaOfDelta δ i = δ i := by
  rw [alphaOfDelta]
  simp only [hi, ↓reduceDIte]

/-- Recursive equation `alphaOfDelta δ i = δ i + pairArMax (alphaOfDelta δ) (i.1 + 1)`. -/
theorem alphaOfDelta_apply {p : ℕ} (δ : Fin p → ℝ) (i : Fin p) :
    alphaOfDelta δ i = δ i + pairArMax (alphaOfDelta δ) (i.1 + 1) := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [alphaOfDelta_zero δ hi0, pairArMax_of_lt _ (by omega), add_zero]
  · rw [alphaOfDelta, pairArMax_def]
    simp only [show i.1 ≠ 0 by omega, show 2 ≤ i.1 + 1 by omega, ↓reduceDIte]
    congr 1
    refine Finset.sup'_congr _ rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hj_le : j ≤ i.1 := hj2.trans (by omega)
    simp only [hj1, hj_le, and_self, ↓reduceDIte]
    rw [arCoeff_def, arCoeff_def]
    simp only [hj1, hj_le.trans i.2.le, and_self, show 1 ≤ i.1 + 1 - j ∧ i.1 + 1 - j ≤ p by omega,
      ↓reduceDIte]
    congr 2
    exact Fin.ext (by dsimp; omega)

/-- Inverse moving-average map reconstructing `β` from `(δ, ε)`. -/
noncomputable def betaOfDeltaEpsilon {p q : ℕ} (δ : Fin p → ℝ) (ε : Fin q → ℝ) :
    Fin (q + 1) → ℝ :=
  Fin.cases 1 fun j ↦ ε j + if j.1 + 1 ≤ p then arCoeff (alphaOfDelta δ) (j.1 + 1) else 0

/-- Definitional unfolding of `betaOfDeltaEpsilon`. -/
theorem betaOfDeltaEpsilon_def {p q : ℕ} (δ : Fin p → ℝ) (ε : Fin q → ℝ) (j : Fin (q + 1)) :
    betaOfDeltaEpsilon δ ε j =
      Fin.cases 1 (fun k ↦
        ε k + if k.1 + 1 ≤ p then arCoeff (alphaOfDelta δ) (k.1 + 1) else 0) j := by rfl

/-- Evaluation of `betaOfDeltaEpsilon` at `0`. -/
@[simp] theorem betaOfDeltaEpsilon_zero {p q : ℕ} (δ : Fin p → ℝ) (ε : Fin q → ℝ) :
    betaOfDeltaEpsilon δ ε 0 = 1 := by
  rw [betaOfDeltaEpsilon_def, Fin.cases_zero]

/-- Evaluation of `betaOfDeltaEpsilon` at `j.succ`. -/
@[simp] theorem betaOfDeltaEpsilon_succ {p q : ℕ} (δ : Fin p → ℝ) (ε : Fin q → ℝ) (j : Fin q) :
    betaOfDeltaEpsilon δ ε j.succ = ε j + arCoeff (alphaOfDelta δ) (j.1 + 1) := by
  rw [betaOfDeltaEpsilon_def, Fin.cases_succ]
  split_ifs with hj
  · rfl
  · rw [arCoeff_of_gt _ (not_le.mp hj), add_zero]

/-- `alphaOfDelta` is a left inverse to `deltaOfAlpha`. -/
@[simp] theorem alphaOfDelta_deltaOfAlpha {p : ℕ} (α : Fin p → ℝ) :
    alphaOfDelta (deltaOfAlpha α) = α := by
  ext i
  suffices h : ∀ k : ℕ, ∀ hk : k < p,
      alphaOfDelta (deltaOfAlpha α) ⟨k, hk⟩ = α ⟨k, hk⟩ from h i.1 i.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hpair : pairArMax (alphaOfDelta (deltaOfAlpha α)) (k + 1) = pairArMax α (k + 1) :=
      pairArMax_congr_lt fun m hm ↦ ih m.1 (by omega) m.2
    rw [alphaOfDelta_apply, deltaOfAlpha_apply, hpair]
    ring

/-- `deltaOfAlpha` is a left inverse to `alphaOfDelta`. -/
@[simp] theorem deltaOfAlpha_alphaOfDelta {p : ℕ} (δ : Fin p → ℝ) :
    deltaOfAlpha (alphaOfDelta δ) = δ := by
  ext i
  rw [deltaOfAlpha_apply, alphaOfDelta_apply]
  ring

/-- `(alphaOfDelta, betaOfDeltaEpsilon)` recovers `(α, β)` whenever `β 0 = 1`. -/
theorem betaOfDeltaEpsilon_epsilonOfBeta {p q : ℕ} (α : Fin p → ℝ) {β : Fin (q + 1) → ℝ}
    (hβ : β 0 = 1) :
    betaOfDeltaEpsilon (deltaOfAlpha α) (epsilonOfBeta α β) = β := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [hβ]
  · intro k
    rw [betaOfDeltaEpsilon_succ, epsilonOfBeta_apply, alphaOfDelta_deltaOfAlpha]
    ring

/-- `epsilonOfBeta` is a left inverse to `betaOfDeltaEpsilon`. -/
@[simp] theorem epsilonOfBeta_betaOfDeltaEpsilon {p q : ℕ} (δ : Fin p → ℝ) (ε : Fin q → ℝ) :
    epsilonOfBeta (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) = ε := by
  ext j
  rw [epsilonOfBeta_apply, betaOfDeltaEpsilon_succ]
  ring

/-- Upper bound `Δ_i = 1 - pairArMax (alphaOfDelta δ) (i.1 + 1)` on `δ_i` in `Θ̃_{p,q}`. -/
noncomputable def deltaUpperBound {p : ℕ} (δ : Fin p → ℝ) (i : Fin p) : ℝ :=
  1 - pairArMax (alphaOfDelta δ) (i.1 + 1)

/-- Definitional unfolding of `deltaUpperBound`. -/
theorem deltaUpperBound_def {p : ℕ} (δ : Fin p → ℝ) (i : Fin p) :
    deltaUpperBound δ i = 1 - pairArMax (alphaOfDelta δ) (i.1 + 1) := by rfl

/-- Evaluation `Δ_1 = 1` (`Sections/inference.tex` L38). -/
@[simp] theorem deltaUpperBound_zero {p : ℕ} (hp : 1 ≤ p) (δ : Fin p → ℝ) :
    deltaUpperBound δ ⟨0, hp⟩ = 1 := by
  rw [deltaUpperBound_def, zero_add, pairArMax_of_lt _ (by omega), sub_zero]

/-- Evaluation `Δ_2 = 1 - δ_1^2` (`Sections/inference.tex` L38). -/
@[simp] theorem deltaUpperBound_one {p : ℕ} (hp : 2 ≤ p) (δ : Fin p → ℝ) :
    deltaUpperBound δ ⟨1, by omega⟩ = 1 - δ ⟨0, by omega⟩ ^ 2 := by
  rw [deltaUpperBound_def, pairArMax_two hp, alphaOfDelta_zero δ rfl, sq]

/-- Stationarity upper bound equivalence `alphaOfDelta δ i < 1 ↔ δ i < deltaUpperBound δ i`. -/
theorem alphaOfDelta_lt_one_iff_lt_deltaUpperBound {p : ℕ} (δ : Fin p → ℝ) (i : Fin p) :
    alphaOfDelta δ i < 1 ↔ δ i < deltaUpperBound δ i := by
  rw [alphaOfDelta_apply, deltaUpperBound_def]
  constructor <;> intro h <;> linarith

/-- Reparameterized parameter space `Θ̃_{p,q}` in `(δ, ε)` coordinates (`Sections/inference.tex`,
Eq. (5.3)). Corrects the Eq. (5.3) subscript typo `Δ_i → Δ_p` in the upper bound
`δ_p < deltaUpperBound δ ⟨p - 1, _⟩`. -/
def InTildeParamSpace {p q : ℕ} (hp : 1 ≤ p) (δ : Fin p → ℝ) (ε : Fin q → ℝ) : Prop :=
  (∀ i : Fin p, i.1 + 1 < p → 0 ≤ δ i ∧ δ i < deltaUpperBound δ i) ∧
    (0 < δ ⟨p - 1, by omega⟩ ∧
      δ ⟨p - 1, by omega⟩ < deltaUpperBound δ ⟨p - 1, by omega⟩) ∧
    (∀ j : Fin q, j.1 + 1 < q → 0 ≤ ε j) ∧
    (∀ hq : 1 ≤ q, 0 < ε ⟨q - 1, by omega⟩)

/-- Unfolding of `InTildeParamSpace`. -/
@[simp] theorem inTildeParamSpace_iff {p q : ℕ} (hp : 1 ≤ p) (δ : Fin p → ℝ) (ε : Fin q → ℝ) :
    InTildeParamSpace hp δ ε ↔
      (∀ i : Fin p, i.1 + 1 < p → 0 ≤ δ i ∧ δ i < deltaUpperBound δ i) ∧
        (0 < δ ⟨p - 1, by omega⟩ ∧
          δ ⟨p - 1, by omega⟩ < deltaUpperBound δ ⟨p - 1, by omega⟩) ∧
        (∀ j : Fin q, j.1 + 1 < q → 0 ≤ ε j) ∧
        (∀ hq : 1 ≤ q, 0 < ε ⟨q - 1, by omega⟩) :=
  Iff.rfl

/-- Nonnegativity of `alphaOfDelta δ` throughout `InTildeParamSpace`. -/
theorem InTildeParamSpace.alphaOfDelta_nonneg {p q : ℕ} {hp : 1 ≤ p} {δ : Fin p → ℝ}
    {ε : Fin q → ℝ} (h : InTildeParamSpace hp δ ε) (i : Fin p) : 0 ≤ alphaOfDelta δ i := by
  suffices hs : ∀ k : ℕ, ∀ hk : k < p, 0 ≤ alphaOfDelta δ ⟨k, hk⟩ from hs i.1 i.2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hδ_nn : 0 ≤ δ ⟨k, hk⟩ := by
      rcases Nat.lt_or_ge (k + 1) p with hk_lt | hk_ge
      · exact (h.1 ⟨k, hk⟩ hk_lt).1
      · have hkp : k = p - 1 := by omega
        subst hkp; exact h.2.1.1.le
    have hpair_nn : 0 ≤ pairArMax (alphaOfDelta δ) (k + 1) :=
      pairArMax_nonneg_of_lt fun m hm ↦ ih m.1 (by omega) m.2
    rw [alphaOfDelta_apply]
    exact add_nonneg hδ_nn hpair_nn

/-- Forward parameter-space preservation `Θ_{p,q} → Θ̃_{p,q}`. -/
theorem InMaxArmaParamSpace.inTildeParamSpace {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) :
    InTildeParamSpace hp (deltaOfAlpha α) (epsilonOfBeta α β) := by
  refine ⟨fun i hi ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun j hj ↦ ?_, fun hq ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · rw [deltaOfAlpha_zero α hi0]
      exact (Fin.ext hi0 : i = ⟨0, hp⟩) ▸ h.1.1
    · rw [deltaOfAlpha_apply]
      exact sub_nonneg.mpr (h.2.1 i hi_pos hi).1
  · rw [← alphaOfDelta_lt_one_iff_lt_deltaUpperBound, alphaOfDelta_deltaOfAlpha]
    exact h.alpha_lt_one i
  · rw [deltaOfAlpha_apply, show (⟨p - 1, by omega⟩ : Fin p).1 + 1 = p by dsimp; omega]
    exact sub_pos.mpr h.2.2.1.1
  · rw [← alphaOfDelta_lt_one_iff_lt_deltaUpperBound, alphaOfDelta_deltaOfAlpha]
    exact h.2.2.1.2
  · have hj' := h.2.2.2.2.1 j.succ (by simp) (by simpa using hj)
    simp only [Fin.val_succ] at hj'
    rw [epsilonOfBeta_apply]
    split_ifs at hj' with hjp
    · exact sub_nonneg.mpr hj'
    · rw [arCoeff_of_gt α (not_le.mp hjp), sub_zero]; exact hj'
  · have hq' := h.2.2.2.2.2 hq
    have hsucc : (⟨q - 1, by omega⟩ : Fin q).succ = ⟨q, Nat.lt_succ_self q⟩ :=
      Fin.ext (by dsimp; omega)
    rw [epsilonOfBeta_apply, hsucc, show (⟨q - 1, by omega⟩ : Fin q).1 + 1 = q by dsimp; omega]
    split_ifs at hq' with hqp
    · exact sub_pos.mpr ((le_max_left _ _).trans_lt hq')
    · rw [arCoeff_of_gt α (not_le.mp hqp), sub_zero]; exact hq'

/-- Backward parameter-space preservation `Θ̃_{p,q} → Θ_{p,q}`. -/
theorem InTildeParamSpace.inMaxArmaParamSpace {p q : ℕ} {hp : 1 ≤ p} {δ : Fin p → ℝ}
    {ε : Fin q → ℝ} (h : InTildeParamSpace hp δ ε) :
    InMaxArmaParamSpace hp (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) := by
  refine ⟨⟨h.alphaOfDelta_nonneg ⟨0, hp⟩, ?_⟩, fun i hi_pos hi_lt ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    betaOfDeltaEpsilon_zero δ ε, fun j hj1 hjq ↦ ?_, fun hq ↦ ?_⟩
  · rw [alphaOfDelta_lt_one_iff_lt_deltaUpperBound]
    rcases Nat.lt_or_ge 1 p with hp1 | hp1
    · exact (h.1 ⟨0, hp⟩ hp1).2
    · have h0 : (⟨0, hp⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact h0 ▸ h.2.1.2
  · rw [alphaOfDelta_apply]; exact le_add_of_nonneg_left (h.1 i hi_lt).1
  · rw [alphaOfDelta_lt_one_iff_lt_deltaUpperBound]; exact (h.1 i hi_lt).2
  · rw [alphaOfDelta_apply, show (⟨p - 1, by omega⟩ : Fin p).1 + 1 = p by dsimp; omega]
    exact lt_add_of_pos_left _ h.2.1.1
  · rw [alphaOfDelta_lt_one_iff_lt_deltaUpperBound]; exact h.2.1.2
  · let k : Fin q := ⟨j.1 - 1, by omega⟩
    have hkj : k.succ = j := Fin.ext (by dsimp [k]; omega)
    have hε := h.2.2.1 k (by dsimp [k]; omega)
    rw [← hkj, betaOfDeltaEpsilon_succ, show k.succ.1 = k.1 + 1 from Fin.val_succ k]
    split_ifs with hjp
    · exact le_add_of_nonneg_left hε
    · rwa [arCoeff_of_gt _ (not_le.mp hjp), add_zero]
  · let k : Fin q := ⟨q - 1, by omega⟩
    have hkq : k.succ = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext (by dsimp [k]; omega)
    have hε : 0 < ε k := h.2.2.2 hq
    rw [← hkq, betaOfDeltaEpsilon_succ, show k.1 + 1 = q by dsimp [k]; omega]
    have har_nn : 0 ≤ arCoeff (alphaOfDelta δ) q := by
      rw [arCoeff_def]; split_ifs <;> [exact h.alphaOfDelta_nonneg _; exact le_rfl]
    split_ifs with hqp
    · rw [max_eq_left har_nn]; exact lt_add_of_pos_left _ hε
    · rwa [arCoeff_of_gt _ (not_le.mp hqp), add_zero]

/-- Explicit bijection `Θ_{p,q} ≃ Θ̃_{p,q}` between original and orthogonal parameterizations. -/
noncomputable def maxArmaParamEquiv {p q : ℕ} (hp : 1 ≤ p) :
    { ab : (Fin p → ℝ) × (Fin (q + 1) → ℝ) // InMaxArmaParamSpace hp ab.1 ab.2 } ≃
      { de : (Fin p → ℝ) × (Fin q → ℝ) // InTildeParamSpace hp de.1 de.2 } where
  toFun x := ⟨(deltaOfAlpha x.1.1, epsilonOfBeta x.1.1 x.1.2), x.2.inTildeParamSpace⟩
  invFun y := ⟨(alphaOfDelta y.1.1, betaOfDeltaEpsilon y.1.1 y.1.2), y.2.inMaxArmaParamSpace⟩
  left_inv x := Subtype.ext (Prod.ext (alphaOfDelta_deltaOfAlpha x.1.1)
    (betaOfDeltaEpsilon_epsilonOfBeta x.1.1 x.2.beta_zero))
  right_inv y := Subtype.ext (Prod.ext (deltaOfAlpha_alphaOfDelta y.1.1)
    (epsilonOfBeta_betaOfDeltaEpsilon y.1.1 y.1.2))

/-- Forward evaluation of `maxArmaParamEquiv`. -/
@[simp] theorem maxArmaParamEquiv_apply {p q : ℕ} (hp : 1 ≤ p)
    (x : { ab : (Fin p → ℝ) × (Fin (q + 1) → ℝ) // InMaxArmaParamSpace hp ab.1 ab.2 }) :
    (maxArmaParamEquiv hp x).1 = (deltaOfAlpha x.1.1, epsilonOfBeta x.1.1 x.1.2) := by rfl

/-- Inverse evaluation of `maxArmaParamEquiv`. -/
@[simp] theorem maxArmaParamEquiv_symm_apply {p q : ℕ} (hp : 1 ≤ p)
    (y : { de : (Fin p → ℝ) × (Fin q → ℝ) // InTildeParamSpace hp de.1 de.2 }) :
    ((maxArmaParamEquiv hp).symm y).1 =
      (alphaOfDelta y.1.1, betaOfDeltaEpsilon y.1.1 y.1.2) := by rfl

end Reparameterization

/-! ### 4. Zero-Redundancy Lemmas -/

section ZeroRedundancy

/-- When `i.1 + 1 < p` and `δ_i = 0`, `α_i` is not identifiable (`Sections/inference.tex` L33). -/
theorem not_isArCoeffIdentifiable_of_delta_eq_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) {i : Fin p}
    (_hi : i.1 + 1 < p) (hδ : deltaOfAlpha α i = 0) :
    ¬ IsArCoeffIdentifiable hp α β i := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [deltaOfAlpha_zero α hi0] at hδ
    exact not_isArCoeffIdentifiable_of_eq_zero hp α β hδ
  · rw [deltaOfAlpha_apply, sub_eq_zero] at hδ
    exact not_isArCoeffIdentifiable_of_le_arLowerBound h.isMaxArmaCoeffs hi_pos
      (hδ.symm ▸ pairArMax_le_arLowerBound hp h.alpha_nonneg (Nat.succ_le_succ hi_pos))

/-- When `i.1 + 1 < p` and `δ_i = 0`, zeroing `α_i` leaves every `γ_τ` unchanged. -/
theorem gammaSeq_update_ar_eq_of_delta_eq_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) {i : Fin p}
    (hi : i.1 + 1 < p) (hδ : deltaOfAlpha α i = 0) (τ : ℕ) :
    gammaSeq hp (Function.update α i 0) β τ = gammaSeq hp α β τ := by
  by_contra hne
  exact not_isArCoeffIdentifiable_of_delta_eq_zero h hi hδ
    ((isArCoeffIdentifiable_iff_exists_gammaSeq_ne h.isMaxArmaCoeffs i).mpr ⟨τ, hne⟩)

/-- When `i.1 + 1 < p` and `δ_i = 0`, zeroing `α_i` leaves every sample path `causalPath`
unchanged. -/
theorem causalPath_update_ar_eq_of_delta_eq_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) {i : Fin p}
    (hi : i.1 + 1 < p) (hδ : deltaOfAlpha α i = 0) (Z : ℤ → ℝ) (t : ℤ) :
    causalPath hp (Function.update α i 0) β Z t = causalPath hp α β Z t := by
  simp only [causalPath_apply, gammaSeq_update_ar_eq_of_delta_eq_zero h hi hδ]

/-- When `j.1 + 1 < q` and `ε_j = 0`, `β_{j+1}` is not identifiable (`Sections/inference.tex`
L34). -/
theorem not_isMaCoeffIdentifiable_of_epsilon_eq_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) {j : Fin q}
    (_hj : j.1 + 1 < q) (hε : epsilonOfBeta α β j = 0) :
    ¬ IsMaCoeffIdentifiable hp α β j.succ := by
  have hc := h.isMaxArmaCoeffs
  rw [epsilonOfBeta_apply, sub_eq_zero] at hε
  rw [isMaCoeffIdentifiable_iff_lt_beta hc j.succ]
  push Not
  by_cases hjp : j.1 + 1 ≤ p
  · let i : Fin p := ⟨j.1, by omega⟩
    let a : Fin p → Fin (j.1 + 1 + 1) := fun r ↦ if r = i then 1 else 0
    have hsum : ∑ r : Fin p, (r.1 + 1) * (a r).1 = j.succ.1 :=
      (Finset.sum_eq_single i (fun r _ hr ↦ by simp [a, hr])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [a, i])
    have hprod : ∏ r : Fin p, α r ^ (a r).1 = α i :=
      (Finset.prod_eq_single i (fun r _ hr ↦ by simp [a, hr])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [a])
    have hne : (0 : Fin (q + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hle := le_gammaSeq_of_mem hp α (Function.update β j.succ 0)
      (mem_maxArmaIndexSet.mpr (by simpa using hsum) : ((0 : Fin (q + 1)), a) ∈ _)
    dsimp only at hle
    rw [Function.update_of_ne hne, hc.beta_zero, one_mul, hprod] at hle
    exact (hε.trans (arCoeff_succ_lt α (by omega))).le.trans hle
  · rw [arCoeff_of_gt α (not_le.mp hjp)] at hε
    rw [hε]
    obtain ⟨ja, hja⟩ := maxArmaIndexSet_nonempty hp q j.succ.1
    have hβ_nn : ∀ r, 0 ≤ Function.update β j.succ 0 r := fun r ↦ by
      by_cases hr : r = j.succ <;> simp [hr, hc.beta_nonneg]
    exact (mul_nonneg (hβ_nn ja.1)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc.alpha_nonneg i) _)).trans
      (le_gammaSeq_of_mem hp α (Function.update β j.succ 0) hja)

/-- When `j.1 + 1 < q` and `ε_j = 0`, zeroing `β_{j+1}` leaves every `γ_τ` unchanged. -/
theorem gammaSeq_update_ma_eq_of_epsilon_eq_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) {j : Fin q}
    (hj : j.1 + 1 < q) (hε : epsilonOfBeta α β j = 0) (τ : ℕ) :
    gammaSeq hp α (Function.update β j.succ 0) τ = gammaSeq hp α β τ := by
  by_contra hne
  exact not_isMaCoeffIdentifiable_of_epsilon_eq_zero h hj hε
    ((isMaCoeffIdentifiable_iff_exists_gammaSeq_ne h.isMaxArmaCoeffs j.succ).mpr ⟨τ, hne⟩)

/-- When `j.1 + 1 < q` and `ε_j = 0`, zeroing `β_{j+1}` leaves every sample path `causalPath`
unchanged. -/
theorem causalPath_update_ma_eq_of_epsilon_eq_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : InMaxArmaParamSpace hp α β) {j : Fin q}
    (hj : j.1 + 1 < q) (hε : epsilonOfBeta α β j = 0) (Z : ℤ → ℝ) (t : ℤ) :
    causalPath hp α (Function.update β j.succ 0) Z t = causalPath hp α β Z t := by
  simp only [causalPath_apply, gammaSeq_update_ma_eq_of_epsilon_eq_zero h hj hε]

end ZeroRedundancy

/-! ### 5. Non-Uniqueness in `Θ_{p,q}` and Thames (3, 3) Identifiability -/

section CounterexamplesAndThames

/-- **Non-uniqueness erratum in `Θ_{p,q}` (MA pair)** (`Sections/inference.tex` L5 & L20):
for `(p, q) = (2, 2)`, the two distinct parameter points `(![0.8, 0.7], ![1, 0.9, 0.71])` and
`(![0.8, 0.7], ![1, 0.9, 0.72])` both belong to `Θ_{2,2}`, yet yield identical impulse-response
weights `γ_τ`, causal paths, innovation scale `γ`, extremal index `θ`, and dependence `χ_κ`. -/
theorem counterexample_paramSpace_nonunique_ma :
    let α : Fin 2 → ℝ := ![0.8, 0.7]
    let β₁ : Fin 3 → ℝ := ![1, 0.9, 0.71]
    let β₂ : Fin 3 → ℝ := ![1, 0.9, 0.72]
    InMaxArmaParamSpace (by omega : 1 ≤ 2) α β₁ ∧
      InMaxArmaParamSpace (by omega : 1 ≤ 2) α β₂ ∧
      β₁ ≠ β₂ ∧
      (∀ τ : ℕ, gammaSeq (by omega : 1 ≤ 2) α β₁ τ =
        gammaSeq (by omega : 1 ≤ 2) α β₂ τ) ∧
      (∀ (Z : ℤ → ℝ) (t : ℤ),
        causalPath (by omega : 1 ≤ 2) α β₁ Z t =
          causalPath (by omega : 1 ≤ 2) α β₂ Z t) ∧
      (∀ σ : ℝ,
        gammaParam (by omega : 1 ≤ 2) α β₁ σ =
          gammaParam (by omega : 1 ≤ 2) α β₂ σ) ∧
      extremalIndexParam (by omega : 1 ≤ 2) α β₁ =
        extremalIndexParam (by omega : 1 ≤ 2) α β₂ ∧
      (∀ κ : ℤ,
        chiParam (by omega : 1 ≤ 2) α β₁ κ =
          chiParam (by omega : 1 ≤ 2) α β₂ κ) := by
  intro α β₁ β₂
  have hmem : ∀ β : Fin 3 → ℝ, β 0 = 1 → β 1 = 0.9 → 0.7 < β 2 →
      InMaxArmaParamSpace (by omega : 1 ≤ 2) α β := by
    intro β hb0 hb1 hb2
    rw [inMaxArmaParamSpace_iff]
    refine ⟨by norm_num [α], fun i hi1 hi2 ↦ by omega, ?_, hb0, fun j hj1 hj2 ↦ ?_,
      fun _ ↦ ?_⟩
    · rw [pairArMax_two (le_refl 2)]; norm_num [α]
    · have hj_eq : j = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
      rw [hj_eq]; norm_num [arCoeff_def, α, hb1]
    · norm_num [arCoeff_def, α]; linarith
  have h1 := hmem β₁ rfl rfl (by norm_num [β₁])
  have h2 := hmem β₂ rfl rfl (by norm_num [β₂])
  have hne : β₁ ≠ β₂ := fun heq ↦ by have h2eq := congrFun heq 2; norm_num [β₁, β₂] at h2eq
  have hupd_eq : Function.update β₁ 2 0 = Function.update β₂ 2 0 := by
    ext j; fin_cases j <;> simp [β₁, β₂]
  have hgam_red : ∀ (β : Fin 3 → ℝ), InMaxArmaParamSpace (by omega : 1 ≤ 2) α β →
      β 1 = 0.9 → β 2 ≤ 0.72 →
      ∀ τ : ℕ, gammaSeq (by omega : 1 ≤ 2) α (Function.update β 2 0) τ =
        gammaSeq (by omega : 1 ≤ 2) α β τ := by
    intro β hβ hb1 hb2 τ
    refine gammaSeq_update_ma_eq_of_le hβ.isMaxArmaCoeffs (j := 2) ?_ τ
    let a : Fin 2 → Fin 3 := ![1, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 2) α (Function.update β 2 0)
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_two, a]) : ((1 : Fin 3), a) ∈ _)
    have hval : Function.update β 2 0 1 * ∏ k : Fin 2, α k ^ (a k).1 = 0.72 := by
      rw [Function.update_of_ne (by decide), Fin.prod_univ_two]; norm_num [hb1, α, a]
    dsimp only at hle; rw [hval] at hle; exact hb2.trans hle
  have hgam : ∀ τ : ℕ, gammaSeq (by omega : 1 ≤ 2) α β₁ τ =
      gammaSeq (by omega : 1 ≤ 2) α β₂ τ := fun τ ↦ by
    rw [← hgam_red β₁ h1 rfl (by norm_num [β₁]) τ,
      ← hgam_red β₂ h2 rfl (by norm_num [β₂]) τ, hupd_eq]
  have hpath : ∀ (Z : ℤ → ℝ) (t : ℤ),
      causalPath (by omega : 1 ≤ 2) α β₁ Z t = causalPath (by omega : 1 ≤ 2) α β₂ Z t :=
    fun Z t ↦ by simp only [causalPath_apply, hgam]
  have hgam_p : ∀ σ : ℝ,
      gammaParam (by omega : 1 ≤ 2) α β₁ σ = gammaParam (by omega : 1 ≤ 2) α β₂ σ :=
    fun σ ↦ by simp only [gammaParam_def, hgam]
  have hbmax1 : betaMax β₁ = 1 := le_antisymm
    (by rw [betaMax_def, Finset.sup'_le_iff]; intro j _; fin_cases j <;> norm_num [β₁])
    h1.isMaxArmaCoeffs.one_le_betaMax
  have hbmax2 : betaMax β₂ = 1 := le_antisymm
    (by rw [betaMax_def, Finset.sup'_le_iff]; intro j _; fin_cases j <;> norm_num [β₂])
    h2.isMaxArmaCoeffs.one_le_betaMax
  have hext : extremalIndexParam (by omega : 1 ≤ 2) α β₁ =
      extremalIndexParam (by omega : 1 ≤ 2) α β₂ := by
    rw [extremalIndexParam_def, extremalIndexParam_def, hgam_p 1, hbmax1, hbmax2]
  have hchi : ∀ κ : ℤ,
      chiParam (by omega : 1 ≤ 2) α β₁ κ = chiParam (by omega : 1 ≤ 2) α β₂ κ :=
    fun κ ↦ by simp only [chiParam_def, hgam_p 1, hgam]
  exact ⟨h1, h2, hne, hgam, hpath, hgam_p, hext, hchi⟩

private lemma nonunique_ar_gammaSeq_eq (c : ℝ) (hc0 : 0 ≤ c) (hc3 : c ≤ 0.3) (τ : ℕ) :
    gammaSeq (by omega : 1 ≤ 3) (![0.5, c, 0.8] : Fin 3 → ℝ) (![1, 0.6, 0.9] : Fin 3 → ℝ) τ =
      gammaSeq (by omega : 1 ≤ 3) (![0.5, 0, 0.8] : Fin 3 → ℝ)
        (![1, 0.6, 0.9] : Fin 3 → ℝ) τ := by
  let α : Fin 3 → ℝ := ![0.5, c, 0.8]
  let α₀ : Fin 3 → ℝ := ![0.5, 0, 0.8]
  let β : Fin 3 → ℝ := ![1, 0.6, 0.9]
  have hupd : Function.update α 1 0 = α₀ := by ext i; fin_cases i <;> simp [α, α₀]
  have hα_nn : ∀ i : Fin 3, 0 ≤ α i := fun i ↦ by fin_cases i <;> norm_num [α, hc0]
  have hmc : IsMaxArmaCoeffs (by omega : 1 ≤ 3) α β :=
    (isMaxArmaCoeffs_iff _ _ _).mpr ⟨hα_nn, by norm_num [α], by norm_num [β],
      fun j ↦ by fin_cases j <;> norm_num [β], by norm_num [β]⟩
  refine le_antisymm ?_ (by simpa [hupd] using gammaSeq_update_ar_le hmc 1 τ)
  rw [gammaSeq_def, Finset.sup'_le_iff]
  suffices hred : ∀ m : ℕ, ∀ ja : Fin 3 × (Fin 3 → Fin (τ + 1)),
      ja ∈ maxArmaIndexSet 3 2 τ → (ja.2 1).1 = m →
      β ja.1 * ∏ k : Fin 3, α k ^ (ja.2 k).1 ≤ gammaSeq (by omega : 1 ≤ 3) α₀ β τ from
    fun ja hja ↦ hred (ja.2 1).1 ja hja rfl
  intro m; induction m with
  | zero =>
    intro ja hja hm0
    have hprod : ∏ k : Fin 3, α k ^ (ja.2 k).1 = ∏ k : Fin 3, α₀ k ^ (ja.2 k).1 :=
      Finset.prod_congr rfl fun k _ ↦ by fin_cases k <;> simp [hm0, α, α₀]
    rw [hprod]; exact le_gammaSeq_of_mem (by omega : 1 ≤ 3) α₀ β hja
  | succ m ih =>
    rintro ⟨j, a⟩ hja hm
    rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja; dsimp only at hja hm ⊢
    have hp_nn : ∀ e : ℕ, 0 ≤ α 0 ^ (a 0).1 * α 1 ^ e * α 2 ^ (a 2).1 := fun e ↦
      mul_nonneg (mul_nonneg (pow_nonneg (hα_nn 0) _) (pow_nonneg (hα_nn 1) _))
        (pow_nonneg (hα_nn 2) _)
    fin_cases j
    · let b : Fin 3 → Fin (τ + 1) := ![a 0, ⟨(a 1).1 - 1, by omega⟩, a 2]
      have hmem : ((2 : Fin 3), b) ∈ maxArmaIndexSet 3 2 τ := by
        rw [mem_maxArmaIndexSet, Fin.sum_univ_three]
        simp only [Fin.val_zero, zero_add] at hja; dsimp [b]; omega
      have hle : β 0 * ∏ k : Fin 3, α k ^ (a k).1 ≤ β 2 * ∏ k : Fin 3, α k ^ (b k).1 := by
        rw [Fin.prod_univ_three, Fin.prod_univ_three,
          show (a 1).1 = (b 1).1 + 1 by dsimp [b]; omega, pow_succ]
        have hb0 : b 0 = a 0 := rfl; have hb2 : b 2 = a 2 := rfl; rw [hb0, hb2]
        have hcoef : β 0 * α 1 ≤ β 2 := by norm_num [α, β]; linarith
        nlinarith [hp_nn (b 1).1]
      exact hle.trans (ih ((2 : Fin 3), b) hmem (by dsimp [b]; omega))
    · let b : Fin 3 → Fin (τ + 1) :=
        ![a 0, ⟨(a 1).1 - 1, by omega⟩, ⟨(a 2).1 + 1, by simp at hja; omega⟩]
      have hmem : ((0 : Fin 3), b) ∈ maxArmaIndexSet 3 2 τ := by
        rw [mem_maxArmaIndexSet, Fin.sum_univ_three]
        simp only [Fin.val_one] at hja; dsimp [b]; omega
      have hle : β 1 * ∏ k : Fin 3, α k ^ (a k).1 ≤ β 0 * ∏ k : Fin 3, α k ^ (b k).1 := by
        rw [Fin.prod_univ_three, Fin.prod_univ_three,
          show (a 1).1 = (b 1).1 + 1 by dsimp [b]; omega, pow_succ]
        have hb0 : b 0 = a 0 := rfl; have hb2 : (b 2).1 = (a 2).1 + 1 := rfl
        rw [hb0, hb2, pow_succ]
        have hcoef : β 1 * α 1 ≤ β 0 * α 2 := by norm_num [α, β]; linarith
        nlinarith [hp_nn (b 1).1]
      exact hle.trans (ih ((0 : Fin 3), b) hmem (by dsimp [b]; omega))
    · let b : Fin 3 → Fin (τ + 1) :=
        ![⟨(a 0).1 + 1, by simp at hja; omega⟩, ⟨(a 1).1 - 1, by omega⟩,
          ⟨(a 2).1 + 1, by simp at hja; omega⟩]
      have hmem : ((0 : Fin 3), b) ∈ maxArmaIndexSet 3 2 τ := by
        rw [mem_maxArmaIndexSet, Fin.sum_univ_three]
        simp only [Fin.val_two] at hja; dsimp [b]; omega
      have hle : β 2 * ∏ k : Fin 3, α k ^ (a k).1 ≤ β 0 * ∏ k : Fin 3, α k ^ (b k).1 := by
        rw [Fin.prod_univ_three, Fin.prod_univ_three,
          show (a 1).1 = (b 1).1 + 1 by dsimp [b]; omega, pow_succ]
        have hb0 : (b 0).1 = (a 0).1 + 1 := rfl; have hb2 : (b 2).1 = (a 2).1 + 1 := rfl
        rw [hb0, hb2, pow_succ, pow_succ]
        have hcoef : β 2 * α 1 ≤ β 0 * α 0 * α 2 := by norm_num [α, β]; linarith
        nlinarith [hp_nn (b 1).1]
      exact hle.trans (ih ((0 : Fin 3), b) hmem (by dsimp [b]; omega))

/-- **Non-uniqueness erratum in `Θ_{p,q}` (AR pair)** (`Sections/inference.tex` L5 & L20):
for `(p, q) = (3, 2)`, the two distinct parameter points `(![0.5, 0.3, 0.8], ![1, 0.6, 0.9])`
and `(![0.5, 0.25, 0.8], ![1, 0.6, 0.9])` both belong to `Θ_{3,2}`, yet yield identical
impulse-response weights `γ_τ` and identical causal sample paths `causalPath`. -/
theorem counterexample_paramSpace_nonunique_ar :
    let α₁ : Fin 3 → ℝ := ![0.5, 0.3, 0.8]
    let α₂ : Fin 3 → ℝ := ![0.5, 0.25, 0.8]
    let β : Fin 3 → ℝ := ![1, 0.6, 0.9]
    InMaxArmaParamSpace (by omega : 1 ≤ 3) α₁ β ∧
      InMaxArmaParamSpace (by omega : 1 ≤ 3) α₂ β ∧
      α₁ ≠ α₂ ∧
      (∀ τ : ℕ, gammaSeq (by omega : 1 ≤ 3) α₁ β τ =
        gammaSeq (by omega : 1 ≤ 3) α₂ β τ) ∧
      (∀ (Z : ℤ → ℝ) (t : ℤ),
        causalPath (by omega : 1 ≤ 3) α₁ β Z t =
          causalPath (by omega : 1 ≤ 3) α₂ β Z t) := by
  intro α₁ α₂ β
  have hmem : ∀ c : ℝ, 0.25 ≤ c → c ≤ 0.3 →
      InMaxArmaParamSpace (by omega : 1 ≤ 3) (![0.5, c, 0.8] : Fin 3 → ℝ) β := by
    intro c hc1 hc2
    rw [inMaxArmaParamSpace_iff]
    refine ⟨by norm_num, fun i hi1 hi2 ↦ ?_, ?_, by norm_num [β], fun j hj1 hj2 ↦ ?_,
      fun _ ↦ ?_⟩
    · have hi_eq : i = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
      rw [hi_eq, Fin.val_one, show (1 : ℕ) + 1 = 2 from rfl, pairArMax_two (by omega : 2 ≤ 3)]
      norm_num; constructor <;> linarith
    · rw [pairArMax_three (le_refl 3)]; norm_num; linarith
    · have hj_eq : j = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
      rw [hj_eq]; norm_num [arCoeff_def, β]
    · norm_num [arCoeff_def, β]; linarith
  have h1 := hmem 0.3 (by norm_num) le_rfl
  have h2 := hmem 0.25 le_rfl (by norm_num)
  have hne : α₁ ≠ α₂ := fun heq ↦ by have h1eq := congrFun heq 1; norm_num [α₁, α₂] at h1eq
  have hgam : ∀ τ : ℕ, gammaSeq (by omega : 1 ≤ 3) α₁ β τ =
      gammaSeq (by omega : 1 ≤ 3) α₂ β τ := fun τ ↦ by
    rw [nonunique_ar_gammaSeq_eq 0.3 (by norm_num) le_rfl τ,
      nonunique_ar_gammaSeq_eq 0.25 (by norm_num) (by norm_num) τ]
  have hpath : ∀ (Z : ℤ → ℝ) (t : ℤ),
      causalPath (by omega : 1 ≤ 3) α₁ β Z t = causalPath (by omega : 1 ≤ 3) α₂ β Z t :=
    fun Z t ↦ by simp only [causalPath_apply, hgam]
  exact ⟨h1, h2, hne, hgam, hpath⟩

/-- **Subscript typo erratum in `Θ̃_{p,q}` (Eq. (5.3))**: `Sections/inference.tex` L35 writes
`0 < δ_p < Δ_i` instead of `0 < δ_p < Δ_p`. For `(p, q) = (2, 0)` with `δ = ![0.8, 0.9]`,
`0 < δ_2 < Δ_1 = 1` holds and `(alphaOfDelta δ, ![1])` satisfies `IsMaxArmaCoeffs`, yet
`δ_2 ≥ Δ_2 = 0.36`, `¬ InTildeParamSpace (by omega : 1 ≤ 2) δ ![]`, and
`alphaOfDelta δ 1 = 1.54 ≥ 1` violates stationarity. -/
theorem counterexample_tildeParamSpace_subscript_typo :
    let δ : Fin 2 → ℝ := ![0.8, 0.9]
    let ε : Fin 0 → ℝ := ![]
    (0 ≤ δ 0 ∧ δ 0 < deltaUpperBound δ 0) ∧
      (0 < δ 1 ∧ δ 1 < deltaUpperBound δ 0) ∧
      IsMaxArmaCoeffs (by omega : 1 ≤ 2) (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) ∧
      ¬ (δ 1 < deltaUpperBound δ 1) ∧
      ¬ InTildeParamSpace (by omega : 1 ≤ 2) δ ε ∧
      ¬ IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2)
        (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) := by
  intro δ ε
  have hΔ0 : deltaUpperBound δ 0 = 1 := deltaUpperBound_zero (by omega : 1 ≤ 2) δ
  have hΔ1 : deltaUpperBound δ 1 = 1 - δ 0 ^ 2 := deltaUpperBound_one (by omega : 2 ≤ 2) δ
  have hα0 : alphaOfDelta δ 0 = 0.8 := by
    rw [alphaOfDelta_zero δ rfl]; norm_num [δ]
  have hα1 : alphaOfDelta δ 1 = 1.54 := by
    rw [alphaOfDelta_apply, Fin.val_one, show (1 : ℕ) + 1 = 2 from rfl,
      pairArMax_two (le_refl 2)]
    change δ 1 + alphaOfDelta δ 0 * alphaOfDelta δ 0 = 1.54
    rw [hα0]; norm_num [δ]
  have hmc : IsMaxArmaCoeffs (by omega : 1 ≤ 2)
      (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) := by
    rw [isMaxArmaCoeffs_iff]
    refine ⟨fun i ↦ by
        fin_cases i
        · change 0 ≤ alphaOfDelta δ 0; rw [hα0]; norm_num
        · change 0 ≤ alphaOfDelta δ 1; rw [hα1]; norm_num,
      by change 0 < alphaOfDelta δ 1; rw [hα1]; norm_num,
      betaOfDeltaEpsilon_zero δ ε,
      fun j ↦ by rw [Fin.eq_zero j, betaOfDeltaEpsilon_zero]; norm_num,
      by change 0 < betaOfDeltaEpsilon δ ε 0; rw [betaOfDeltaEpsilon_zero]; norm_num⟩
  have hnot_stat : ¬ IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2)
      (alphaOfDelta δ) (betaOfDeltaEpsilon δ ε) := fun hstat ↦ by
    have hlt := hstat.alpha_lt_one 1
    rw [hα1] at hlt; norm_num at hlt
  have hnot_lt1 : ¬ (δ 1 < deltaUpperBound δ 1) := by
    rw [hΔ1]; norm_num [δ]
  refine ⟨⟨by norm_num [δ], by rw [hΔ0]; norm_num [δ]⟩,
    ⟨by norm_num [δ], by rw [hΔ0]; norm_num [δ]⟩, hmc, hnot_lt1,
    fun htilde ↦ hnot_lt1 htilde.2.1.2, hnot_stat⟩

/-- Fitted autoregressive parameters `(0.69, 0.78, 0.54)` for the River Thames `Max-ARMA(3, 3)`
model (`Sections/illustration.tex` L29). -/
def thamesAlpha : Fin 3 → ℝ := ![0.69, 0.78, 0.54]

/-- Definitional unfolding of `thamesAlpha`. -/
theorem thamesAlpha_def : thamesAlpha = ![0.69, 0.78, 0.54] := by rfl

/-- Fitted moving-average parameters `(1, 3.15, 2.16, 0.99)` for the River Thames
`Max-ARMA(3, 3)` model (`Sections/illustration.tex` L29). -/
def thamesBeta : Fin 4 → ℝ := ![1, 3.15, 2.16, 0.99]

/-- Definitional unfolding of `thamesBeta`. -/
theorem thamesBeta_def : thamesBeta = ![1, 3.15, 2.16, 0.99] := by rfl

private lemma thames_inMaxArmaParamSpace :
    InMaxArmaParamSpace (by omega : 1 ≤ 3) thamesAlpha thamesBeta := by
  rw [inMaxArmaParamSpace_iff]
  refine ⟨by norm_num [thamesAlpha_def], fun i hi1 hi2 ↦ ?_, ?_, by norm_num [thamesBeta_def],
    fun j hj1 hj2 ↦ ?_, fun _ ↦ ?_⟩
  · have hi_eq : i = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    rw [hi_eq, Fin.val_one, show (1 : ℕ) + 1 = 2 from rfl, pairArMax_two (by omega : 2 ≤ 3)]
    norm_num [thamesAlpha_def]
  · rw [pairArMax_three (le_refl 3)]; norm_num [thamesAlpha_def]
  · fin_cases j <;> dsimp only at hj1 hj2 ⊢ <;>
      first | omega | norm_num [arCoeff_def, thamesAlpha_def, thamesBeta_def]
  · norm_num [arCoeff_def, thamesAlpha_def, thamesBeta_def]

private lemma thames_ar_identifiable :
    ∀ i : Fin 3, IsArCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta i := by
  have hc := thames_inMaxArmaParamSpace.isMaxArmaCoeffs
  have hupd_pow : ∀ (k m : Fin 3) (e : ℕ),
      0 ≤ Function.update thamesAlpha k 0 m ^ e ∧
        Function.update thamesAlpha k 0 m ^ e ≤ 1 := fun k m e ↦ by
    have hm : 0 ≤ Function.update thamesAlpha k 0 m ∧
        Function.update thamesAlpha k 0 m ≤ 1 := by
      rcases eq_or_ne m k with rfl | hmk
      · simp
      · simp [hmk, hc.alpha_nonneg, (thames_inMaxArmaParamSpace.alpha_lt_one _).le]
    exact ⟨pow_nonneg hm.1 e, pow_le_one₀ hm.1 hm.2⟩
  intro i; fin_cases i
  · change IsArCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 0
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 0]; refine ⟨2, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update thamesAlpha 0 0) thamesBeta 2 <
        2.1735 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]; rintro ⟨j, a⟩ hja
      rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja; dsimp only at hja ⊢
      fin_cases j <;> dsimp only
      · by_cases ha0 : (a 0).1 = 0
        · obtain ⟨ha1, ha2⟩ : (a 1).1 = 1 ∧ (a 2).1 = 0 := by simp at hja; omega
          rw [Fin.prod_univ_three, ha0, ha1, ha2, pow_zero, one_mul, pow_one, pow_zero, mul_one,
            Function.update_of_ne (by decide)]
          norm_num [thamesAlpha_def, thamesBeta_def]
        · rw [Fin.prod_univ_three, Function.update_self, zero_pow ha0]; norm_num
      · have ha0 : (a 0).1 = 1 := by simp at hja; omega
        rw [Fin.prod_univ_three, ha0, Function.update_self]; norm_num
      · obtain ⟨ha0, ha1, ha2⟩ : (a 0).1 = 0 ∧ (a 1).1 = 0 ∧ (a 2).1 = 0 := by
          simp at hja; omega
        rw [Fin.prod_univ_three, ha0, ha1, ha2]; norm_num [thamesBeta_def]
      · exfalso; simp at hja; omega
    let a : Fin 3 → Fin 3 := ![1, 0, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) thamesAlpha thamesBeta
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((1 : Fin 4), a) ∈ _)
    have hval : thamesBeta 1 * ∏ k : Fin 3, thamesAlpha k ^ (a k).1 = 2.1735 := by
      rw [Fin.prod_univ_three]; norm_num [thamesAlpha_def, thamesBeta_def, a]
    dsimp only at hle; rw [hval] at hle; linarith
  · change IsArCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 1
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 1]; refine ⟨3, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update thamesAlpha 1 0) thamesBeta 3 <
        2.457 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]; rintro ⟨j, a⟩ hja
      rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja; dsimp only at hja ⊢
      by_cases ha1 : (a 1).1 = 0
      · have h0 := hupd_pow 1 0 (a 0).1; have h2 := hupd_pow 1 2 (a 2).1
        fin_cases j <;> dsimp only
        · rw [Fin.prod_univ_three, ha1, pow_zero, mul_one,
            show thamesBeta ⟨0, by omega⟩ = 1 by norm_num [thamesBeta_def], one_mul]
          nlinarith [h0.1, h0.2, h2.1, h2.2]
        · obtain ⟨ha0, ha2⟩ : (a 0).1 = 2 ∧ (a 2).1 = 0 := by simp at hja; omega
          rw [Fin.prod_univ_three, ha0, ha1, ha2, Function.update_of_ne (by decide)]
          norm_num [thamesAlpha_def, thamesBeta_def]
        · obtain ⟨ha0, ha2⟩ : (a 0).1 = 1 ∧ (a 2).1 = 0 := by simp at hja; omega
          rw [Fin.prod_univ_three, ha0, ha1, ha2, Function.update_of_ne (by decide)]
          norm_num [thamesAlpha_def, thamesBeta_def]
        · rw [Fin.prod_univ_three, ha1, pow_zero, mul_one,
            show thamesBeta ⟨3, by omega⟩ = 0.99 by norm_num [thamesBeta_def]]
          nlinarith [h0.1, h0.2, h2.1, h2.2]
      · rw [Fin.prod_univ_three, Function.update_self, zero_pow ha1]; norm_num
    let a : Fin 3 → Fin 4 := ![0, 1, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) thamesAlpha thamesBeta
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((1 : Fin 4), a) ∈ _)
    have hval : thamesBeta 1 * ∏ k : Fin 3, thamesAlpha k ^ (a k).1 = 2.457 := by
      rw [Fin.prod_univ_three]; norm_num [thamesAlpha_def, thamesBeta_def, a]
    dsimp only at hle; rw [hval] at hle; linarith
  · change IsArCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 2
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 2]; refine ⟨4, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update thamesAlpha 2 0) thamesBeta 4 <
        1.701 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]; rintro ⟨j, a⟩ hja
      rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja; dsimp only at hja ⊢
      by_cases ha2 : (a 2).1 = 0
      · have h0 := hupd_pow 2 0 (a 0).1; have h1 := hupd_pow 2 1 (a 1).1
        fin_cases j <;> dsimp only
        · rw [Fin.prod_univ_three, ha2, pow_zero, mul_one,
            show thamesBeta ⟨0, by omega⟩ = 1 by norm_num [thamesBeta_def], one_mul]
          nlinarith [h0.1, h0.2, h1.1, h1.2]
        · have ha1_le : (a 1).1 ≤ 1 := by simp at hja; omega
          interval_cases ha1_val : (a 1).1
          · have ha0 : (a 0).1 = 3 := by simp at hja; omega
            rw [Fin.prod_univ_three, ha0, ha1_val, ha2, Function.update_of_ne (by decide)]
            norm_num [thamesAlpha_def, thamesBeta_def]
          · have ha0 : (a 0).1 = 1 := by simp at hja; omega
            rw [Fin.prod_univ_three, ha0, ha1_val, ha2, Function.update_of_ne (by decide),
              Function.update_of_ne (by decide)]
            norm_num [thamesAlpha_def, thamesBeta_def]
        · have ha1_le : (a 1).1 ≤ 1 := by simp at hja; omega
          interval_cases ha1_val : (a 1).1
          · have ha0 : (a 0).1 = 2 := by simp at hja; omega
            rw [Fin.prod_univ_three, ha0, ha1_val, ha2, Function.update_of_ne (by decide)]
            norm_num [thamesAlpha_def, thamesBeta_def]
          · have ha0 : (a 0).1 = 0 := by simp at hja; omega
            rw [Fin.prod_univ_three, ha0, ha1_val, ha2, Function.update_of_ne (by decide)]
            norm_num [thamesAlpha_def, thamesBeta_def]
        · obtain ⟨ha0, ha1⟩ : (a 0).1 = 1 ∧ (a 1).1 = 0 := by simp at hja; omega
          rw [Fin.prod_univ_three, ha0, ha1, ha2, Function.update_of_ne (by decide)]
          norm_num [thamesAlpha_def, thamesBeta_def]
      · rw [Fin.prod_univ_three, Function.update_self, zero_pow ha2]; norm_num
    let a : Fin 3 → Fin 5 := ![0, 0, 1]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) thamesAlpha thamesBeta
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((1 : Fin 4), a) ∈ _)
    have hval : thamesBeta 1 * ∏ k : Fin 3, thamesAlpha k ^ (a k).1 = 1.701 := by
      rw [Fin.prod_univ_three]; norm_num [thamesAlpha_def, thamesBeta_def, a]
    dsimp only at hle; rw [hval] at hle; linarith

/-- **Thames `(3, 3)` identifiability erratum** (`Sections/illustration.tex` L29):
the fitted River Thames `Max-ARMA(3, 3)` coefficients `(thamesAlpha, thamesBeta)` belong to
`Θ_{3,3}`, with all three autoregressive parameters `α_1, α_2, α_3` and `β_0, β_1` identifiable,
whereas `β_2 = 2.16` and `β_3 = 0.99` are **not** identifiable (`β_2 ≤ β_1 α_1 = 2.1735` and
`β_3 ≤ β_1 α_2 = 2.457`); replacing both `β_2` and `β_3` by `0` leaves every `γ_τ` and every
causal sample path `causalPath` unchanged. -/
theorem thames_three_three_identifiability :
    InMaxArmaParamSpace (by omega : 1 ≤ 3) thamesAlpha thamesBeta ∧
      (∀ i : Fin 3, IsArCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta i) ∧
      IsMaCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 0 ∧
      IsMaCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 1 ∧
      ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 2 ∧
      ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 3 ∧
      (∀ τ : ℕ,
        gammaSeq (by omega : 1 ≤ 3) thamesAlpha
            (Function.update (Function.update thamesBeta 2 0) 3 0) τ =
          gammaSeq (by omega : 1 ≤ 3) thamesAlpha thamesBeta τ) ∧
      (∀ (Z : ℤ → ℝ) (t : ℤ),
        causalPath (by omega : 1 ≤ 3) thamesAlpha
            (Function.update (Function.update thamesBeta 2 0) 3 0) Z t =
          causalPath (by omega : 1 ≤ 3) thamesAlpha thamesBeta Z t) := by
  have hp := thames_inMaxArmaParamSpace; have hc := hp.isMaxArmaCoeffs
  have hma0 := isMaCoeffIdentifiable_zero hc
  have hma1 := (isMaCoeffIdentifiable_one_iff (by omega : 1 ≤ 3) hc).mpr
    (by norm_num [thamesAlpha_def, thamesBeta_def])
  let β₁ := Function.update thamesBeta 2 0
  have hdom2 : thamesBeta 2 ≤ gammaSeq (by omega : 1 ≤ 3) thamesAlpha β₁ 2 := by
    let a : Fin 3 → Fin 3 := ![1, 0, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) thamesAlpha β₁
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((1 : Fin 4), a) ∈ _)
    have hval : β₁ 1 * ∏ k : Fin 3, thamesAlpha k ^ (a k).1 = 2.1735 := by
      dsimp [β₁]; rw [Function.update_of_ne (by decide), Fin.prod_univ_three]
      norm_num [thamesAlpha_def, thamesBeta_def, a]
    dsimp only at hle; rw [hval] at hle
    exact (by norm_num [thamesBeta_def] : thamesBeta 2 ≤ 2.1735).trans hle
  have hnot2 : ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 2 := by
    rw [isMaCoeffIdentifiable_iff_lt_beta hc 2]; exact not_lt.mpr hdom2
  have hdom3_of : ∀ (β : Fin 4 → ℝ), β 1 = 3.15 → β 3 = 0.99 →
      β 3 ≤ gammaSeq (by omega : 1 ≤ 3) thamesAlpha (Function.update β 3 0) 3 := by
    intro β hb1 hb3
    let a : Fin 3 → Fin 4 := ![0, 1, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) thamesAlpha (Function.update β 3 0)
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((1 : Fin 4), a) ∈ _)
    have hval : Function.update β 3 0 1 * ∏ k : Fin 3, thamesAlpha k ^ (a k).1 = 2.457 := by
      rw [Function.update_of_ne (by decide), Fin.prod_univ_three]
      norm_num [hb1, thamesAlpha_def, a]
    dsimp only at hle; rw [hval] at hle
    exact (by norm_num [hb3] : β 3 ≤ 2.457).trans hle
  have hnot3 : ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 3) thamesAlpha thamesBeta 3 := by
    rw [isMaCoeffIdentifiable_iff_lt_beta hc 3]
    exact not_lt.mpr (hdom3_of thamesBeta (by norm_num [thamesBeta_def])
      (by norm_num [thamesBeta_def]))
  have hc₁ : IsMaxArmaCoeffs (by omega : 1 ≤ 3) thamesAlpha β₁ :=
    (isMaxArmaCoeffs_iff _ _ _).mpr ⟨hc.alpha_nonneg, hc.alpha_last_pos,
      by dsimp [β₁]; rw [Function.update_of_ne (by decide)]; exact hc.beta_zero,
      fun j ↦ by dsimp [β₁]; by_cases hj : j = 2 <;> simp [hj, hc.beta_nonneg],
      by dsimp [β₁]; rw [Function.update_of_ne (by decide)]; norm_num [thamesBeta_def]⟩
  have hdom3_red : β₁ 3 ≤ gammaSeq (by omega : 1 ≤ 3) thamesAlpha (Function.update β₁ 3 0) 3 :=
    hdom3_of β₁ (by dsimp [β₁]; rw [Function.update_of_ne (by decide)]; norm_num [thamesBeta_def])
      (by dsimp [β₁]; rw [Function.update_of_ne (by decide)]; norm_num [thamesBeta_def])
  have hgam_eq : ∀ τ : ℕ,
      gammaSeq (by omega : 1 ≤ 3) thamesAlpha
          (Function.update (Function.update thamesBeta 2 0) 3 0) τ =
        gammaSeq (by omega : 1 ≤ 3) thamesAlpha thamesBeta τ := fun τ ↦
    (gammaSeq_update_ma_eq_of_le hc₁ hdom3_red τ).trans
      (gammaSeq_update_ma_eq_of_le hc hdom2 τ)
  have hpath_eq : ∀ (Z : ℤ → ℝ) (t : ℤ),
      causalPath (by omega : 1 ≤ 3) thamesAlpha
          (Function.update (Function.update thamesBeta 2 0) 3 0) Z t =
        causalPath (by omega : 1 ≤ 3) thamesAlpha thamesBeta Z t := fun Z t ↦ by
    simp only [causalPath_apply, hgam_eq]
  exact ⟨hp, thames_ar_identifiable, hma0, hma1, hnot2, hnot3, hgam_eq, hpath_eq⟩

end CounterexamplesAndThames

end Papers.arxiv_2403_16590
