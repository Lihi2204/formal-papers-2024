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

public import Papers.arxiv_2403_16590.CausalStationarity

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Parameter Identifiability for Max-ARMA(p, q) Processes

Sample-path and probabilistic parameter identifiability for `Max-ARMA(p, q)` models, exact
`γ_τ` characterizations of `α_i` and `β_j` identifiability, Remark 2's necessary condition and
counterexamples to its stated sufficient conditions on `β_j`, Proposition 1 for pure `Max-AR(p)`
(`q = 0`) processes with its `q ≥ 1` counterexample, and Remarks 3 and 4.

## Main declarations

* `Papers.«arxiv-2403.16590».causalPath`,
  `Papers.«arxiv-2403.16590».IsArCoeffIdentifiable`,
  `Papers.«arxiv-2403.16590».IsMaCoeffIdentifiable`: pathwise identifiability predicates.
* `Papers.«arxiv-2403.16590».isArCoeffIdentifiable_iff_exists_gammaSeq_ne`,
  `Papers.«arxiv-2403.16590».not_ae_eq_causalMaxArma_update_of_isArCoeffIdentifiable`,
  `Papers.«arxiv-2403.16590».isArCoeffIdentifiable_iff_exists_not_ae_eq`: AR characterization.
* `Papers.«arxiv-2403.16590».isMaCoeffIdentifiable_iff_exists_gammaSeq_ne`,
  `Papers.«arxiv-2403.16590».isMaCoeffIdentifiable_zero`,
  `Papers.«arxiv-2403.16590».isMaCoeffIdentifiable_iff_lt_beta`,
  `Papers.«arxiv-2403.16590».isMaCoeffIdentifiable_one_iff`: MA characterization.
* `Papers.«arxiv-2403.16590».not_isArCoeffIdentifiable_of_le_arLowerBound`,
  `Papers.«arxiv-2403.16590».arLowerBound_lt_of_isArCoeffIdentifiable`,
  `Papers.«arxiv-2403.16590».counterexample_remark2_beta_gt_alpha`,
  `Papers.«arxiv-2403.16590».counterexample_remark2_beta_pos_of_q_gt_p`: Remark 2.
* `Papers.«arxiv-2403.16590».pairArMax`, `Papers.«arxiv-2403.16590».pairArMax_le_arLowerBound`,
  `Papers.«arxiv-2403.16590».arLowerBound_eq_pairArMax_of_forall_lt`,
  `Papers.«arxiv-2403.16590».isArCoeffIdentifiable_pureAR_step`,
  `Papers.«arxiv-2403.16590».isArCoeffIdentifiable_pureAR_of_pair_bounds`,
  `Papers.«arxiv-2403.16590».counterexample_prop1_ma`,
  `Papers.«arxiv-2403.16590».counterexample_prop1_proof_le`: Proposition 1 (`q = 0`) and
  counterexamples.
* `Papers.«arxiv-2403.16590».not_isArCoeffIdentifiable_of_le_pow`,
  `Papers.«arxiv-2403.16590».arLowerBound_zero_fst_and_pos_snd_thd`,
  `Papers.«arxiv-2403.16590».arLowerBound_eq_pairArMax_of_alpha_fst_zero`: Remarks 3 and 4.

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/marginal.tex` (`\label{Max-ARMA:rmk:identifiable}`,
  `\label{Max-ARMA:prop:identifiability}`, `\label{Max-ARMA:rmk:notidentifiable}`).
* `Sections/proofs.tex` (`\subsection{Proof of Proposition~\ref{Max-ARMA:prop:identifiability}}`).

## Formalization notes

* Remark 2 (`Sections/marginal.tex` L31–32): `β_j > α_j` (`1 ≤ j ≤ min p q`) and `β_j > 0`
  (`p < j ≤ q`) are refuted by `counterexample_remark2_beta_gt_alpha` and
  `counterexample_remark2_beta_pos_of_q_gt_p`.
* Proposition 1 (`Sections/marginal.tex` Eq. (2.5), `Sections/proofs.tex` L7, L52): requires
  `q = 0`, `0 < α_1`, and strict `<`; `q ≥ 1` is refuted by `counterexample_prop1_ma`, and the
  `≤` relaxation in `Sections/proofs.tex` L7, L52 is refuted by `counterexample_prop1_proof_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Pathwise Identifiability and Impulse-Weight Equivalences -/

section PathwiseDefs

/-- Deterministic causal sample-path map `Z ↦ (t ↦ sup_{τ ≥ 0} γ_τ * Z_{t - τ})`. -/
noncomputable def causalPath {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (Z : ℤ → ℝ) (t : ℤ) : ℝ :=
  causalMaxArma hp α β (fun s (_ : Unit) ↦ Z s) t ()

/-- Definitional unfolding of `causalPath`. -/
theorem causalPath_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (Z : ℤ → ℝ) (t : ℤ) :
    causalPath hp α β Z t = causalMaxArma hp α β (fun s (_ : Unit) ↦ Z s) t () := by rfl

/-- Pointwise supremum formula for `causalPath`. -/
theorem causalPath_apply {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (Z : ℤ → ℝ) (t : ℤ) :
    causalPath hp α β Z t = ⨆ τ : ℕ, gammaSeq hp α β τ * Z (t - τ) := by
  rw [causalPath_def, causalMaxArma_apply]

/-- Pathwise identifiability of `α_i`: zeroing `α_i` changes some feasible sample path. -/
def IsArCoeffIdentifiable {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (i : Fin p) : Prop :=
  ∃ Z : ℤ → ℝ, (∀ s, 0 < Z s) ∧
    (∀ t, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (t - τ))) ∧
    ∃ t : ℤ, causalPath hp (Function.update α i 0) β Z t ≠ causalPath hp α β Z t

/-- Definitional unfolding of `IsArCoeffIdentifiable`. -/
theorem isArCoeffIdentifiable_iff {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (i : Fin p) :
    IsArCoeffIdentifiable hp α β i ↔
      ∃ Z : ℤ → ℝ, (∀ s, 0 < Z s) ∧
        (∀ t, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (t - τ))) ∧
        ∃ t : ℤ, causalPath hp (Function.update α i 0) β Z t ≠ causalPath hp α β Z t :=
  Iff.rfl

/-- Pathwise identifiability of `β_j`: zeroing `β_j` changes some feasible sample path. -/
def IsMaCoeffIdentifiable {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (j : Fin (q + 1)) : Prop :=
  ∃ Z : ℤ → ℝ, (∀ s, 0 < Z s) ∧
    (∀ t, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (t - τ))) ∧
    ∃ t : ℤ, causalPath hp α (Function.update β j 0) Z t ≠ causalPath hp α β Z t

/-- Definitional unfolding of `IsMaCoeffIdentifiable`. -/
theorem isMaCoeffIdentifiable_iff {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (j : Fin (q + 1)) :
    IsMaCoeffIdentifiable hp α β j ↔
      ∃ Z : ℤ → ℝ, (∀ s, 0 < Z s) ∧
        (∀ t, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (t - τ))) ∧
        ∃ t : ℤ, causalPath hp α (Function.update β j 0) Z t ≠ causalPath hp α β Z t :=
  Iff.rfl

private lemma gammaSeq_nonneg_of_nonneg {p q : ℕ} (hp : 1 ≤ p) {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (τ : ℕ) :
    0 ≤ gammaSeq hp α β τ := by
  obtain ⟨ja, hja⟩ := maxArmaIndexSet_nonempty hp q τ
  exact (mul_nonneg (hβ ja.1) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα i) _)).trans
    (le_gammaSeq_of_mem hp α β hja)

private lemma gammaSeq_mono_coeffs {p q : ℕ} {hp : 1 ≤ p} {α' α : Fin p → ℝ}
    {β' β : Fin (q + 1) → ℝ} (hα' : ∀ i, 0 ≤ α' i) (hα : ∀ i, α' i ≤ α i)
    (hβ' : ∀ j, 0 ≤ β' j) (hβ : ∀ j, β' j ≤ β j) (τ : ℕ) :
    gammaSeq hp α' β' τ ≤ gammaSeq hp α β τ := by
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ja hja
  have hprod : ∏ i : Fin p, α' i ^ (ja.2 i).1 ≤ ∏ i : Fin p, α i ^ (ja.2 i).1 :=
    Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hα' i) _)
      (fun i _ ↦ pow_le_pow_left₀ (hα' i) (hα i) _)
  exact (mul_le_mul (hβ ja.1) hprod (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα' i) _)
    ((hβ' ja.1).trans (hβ ja.1))).trans (le_gammaSeq_of_mem hp α β hja)

private lemma gammaSeq_le_betaMax_add_mul_pow {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (s : ℕ) :
    gammaSeq hp α β s ≤ (betaMax β + 1) * (max (alphaMax hp α) 1 + 2) ^ s := by
  let R : ℝ := max (alphaMax hp α) 1 + 2
  have hR1 : 1 ≤ R := by have : (1 : ℝ) ≤ max (alphaMax hp α) 1 := le_max_right _ _; linarith
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ja hja; rw [mem_maxArmaIndexSet] at hja
  have hsum_le : ∑ i : Fin p, (ja.2 i).1 ≤ s := by
    have h1 : ∑ i : Fin p, (ja.2 i).1 ≤ ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hprod : ∏ i : Fin p, α i ^ (ja.2 i).1 ≤ R ^ s :=
    calc ∏ i : Fin p, α i ^ (ja.2 i).1
        ≤ ∏ i : Fin p, R ^ (ja.2 i).1 :=
          Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hc.alpha_nonneg i) _)
            (fun i _ ↦ pow_le_pow_left₀ (hc.alpha_nonneg i)
              ((le_alphaMax hp α i).trans (le_trans (le_max_left _ _) (by linarith))) _)
      _ = R ^ (∑ i : Fin p, (ja.2 i).1) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ R ^ s := pow_le_pow_right₀ hR1 hsum_le
  exact mul_le_mul ((le_betaMax β ja.1).trans (by linarith)) hprod
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc.alpha_nonneg i) _) (by linarith [hc.betaMax_pos])

private lemma exists_causalPath_ne_of_gammaSeq_lt {p q : ℕ} {hp : 1 ≤ p}
    {α' α : Fin p → ℝ} {β' β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β)
    (hnn : ∀ s, 0 ≤ gammaSeq hp α' β' s) (hle : ∀ s, gammaSeq hp α' β' s ≤ gammaSeq hp α β s)
    {τ : ℕ} (hlt : gammaSeq hp α' β' τ < gammaSeq hp α β τ) :
    ∃ Z : ℤ → ℝ, (∀ s, 0 < Z s) ∧
      (∀ t, BddAbove (Set.range fun s : ℕ ↦ gammaSeq hp α β s * Z (t - s))) ∧
      ∃ t : ℤ, causalPath hp α' β' Z t ≠ causalPath hp α β Z t := by
  let B : ℝ := betaMax β + 1
  let R : ℝ := max (alphaMax hp α) 1 + 2
  let γτ : ℝ := gammaSeq hp α β τ
  let γ'τ : ℝ := gammaSeq hp α' β' τ
  have hB : 0 < B := by linarith [hc.betaMax_pos]
  have hR1 : 1 ≤ R := by have : (1 : ℝ) ≤ max (alphaMax hp α) 1 := le_max_right _ _; linarith
  have hR : 0 < R := by linarith
  have hγτ : 0 < γτ := lt_of_le_of_lt (hnn τ) hlt
  let Z : ℤ → ℝ := fun u ↦ if u = -(τ : ℤ) then 2 / γτ else (1 / 2) / (B * R ^ u.natAbs)
  have hZ_pos : ∀ u : ℤ, 0 < Z u := fun u ↦ by dsimp [Z]; split_ifs <;> positivity
  have hZ_bdd : ∀ t : ℤ, BddAbove (Set.range fun s : ℕ ↦ gammaSeq hp α β s * Z (t - s)) := by
    intro t
    refine ⟨max (gammaSeq hp α β (t + τ).toNat * (2 / γτ)) ((1 / 2) * R ^ t.natAbs), ?_⟩
    rintro _ ⟨s, rfl⟩; dsimp only
    by_cases hst : t - (s : ℤ) = -(τ : ℤ)
    · have hs_eq : s = (t + τ).toNat := by omega
      have hZ_eq : Z (t - s) = 2 / γτ := by
        dsimp [Z]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hst h)]
      rw [hZ_eq, hs_eq]; exact le_max_left _ _
    · have hZ_eq : Z (t - s) = (1 / 2) / (B * R ^ (t - (s : ℤ)).natAbs) := by
        dsimp [Z]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]
      have hpow : R ^ s ≤ R ^ t.natAbs * R ^ (t - (s : ℤ)).natAbs := by
        rw [← pow_add]; exact pow_le_pow_right₀ hR1 (by omega)
      have hRn : R ^ (t - (s : ℤ)).natAbs ≠ 0 := (pow_pos hR _).ne'
      have hterm : gammaSeq hp α β s * Z (t - s) ≤ (1 / 2) * R ^ t.natAbs := by
        rw [hZ_eq]
        calc gammaSeq hp α β s * ((1 / 2) / (B * R ^ (t - (s : ℤ)).natAbs))
            ≤ (B * R ^ s) * ((1 / 2) / (B * R ^ (t - (s : ℤ)).natAbs)) :=
              mul_le_mul_of_nonneg_right (gammaSeq_le_betaMax_add_mul_pow hc s) (by positivity)
          _ ≤ (B * (R ^ t.natAbs * R ^ (t - (s : ℤ)).natAbs)) *
                ((1 / 2) / (B * R ^ (t - (s : ℤ)).natAbs)) := by gcongr
          _ = (1 / 2) * R ^ t.natAbs := by field_simp [hB.ne', hRn]
      exact hterm.trans (le_max_right _ _)
  refine ⟨Z, hZ_pos, hZ_bdd, 0, ?_⟩
  obtain ⟨M, hM⟩ := hZ_bdd 0
  have hbdd' : BddAbove (Set.range fun s : ℕ ↦ gammaSeq hp α' β' s * Z (0 - s)) :=
    ⟨M, by
      rintro _ ⟨s, rfl⟩
      exact (mul_le_mul_of_nonneg_right (hle s) (hZ_pos _).le).trans (hM ⟨s, rfl⟩)⟩
  have hhi : 2 ≤ causalPath hp α β Z 0 := by
    rw [causalPath_apply]
    have hτ : gammaSeq hp α β τ * Z (0 - (τ : ℤ)) = 2 := by
      have hZ_eq : Z (0 - (τ : ℤ)) = 2 / γτ := by dsimp [Z]; simp
      rw [hZ_eq]; change γτ * (2 / γτ) = 2; field_simp [hγτ.ne']
    exact hτ ▸ le_ciSup (hZ_bdd 0) τ
  have hlo : causalPath hp α' β' Z 0 ≤ max (2 * γ'τ / γτ) (1 / 2) := by
    rw [causalPath_apply, ciSup_le_iff hbdd']
    intro s
    by_cases hs : s = τ
    · subst hs; have hZ_eq : Z (0 - (s : ℤ)) = 2 / γτ := by dsimp [Z]; simp
      rw [hZ_eq]; exact le_of_eq_of_le (by ring) (le_max_left _ _)
    · have hne : (0 : ℤ) - (s : ℤ) ≠ -(τ : ℤ) := by omega
      have hZ_eq : Z (0 - (s : ℤ)) = (1 / 2) / (B * R ^ s) := by
        dsimp [Z]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub, Int.natAbs_neg,
          Int.natAbs_natCast]
      have hden : B * R ^ s ≠ 0 := (mul_pos hB (pow_pos hR s)).ne'
      have hterm : gammaSeq hp α' β' s * Z (0 - s) ≤ 1 / 2 := by
        rw [hZ_eq]
        calc gammaSeq hp α' β' s * ((1 / 2) / (B * R ^ s))
            ≤ gammaSeq hp α β s * ((1 / 2) / (B * R ^ s)) :=
              mul_le_mul_of_nonneg_right (hle s) (by positivity)
          _ ≤ (B * R ^ s) * ((1 / 2) / (B * R ^ s)) :=
              mul_le_mul_of_nonneg_right (gammaSeq_le_betaMax_add_mul_pow hc s) (by positivity)
          _ = 1 / 2 := by field_simp [hden]
      exact hterm.trans (le_max_right _ _)
  have hlt2 : max (2 * γ'τ / γτ) (1 / 2) < 2 :=
    max_lt ((div_lt_iff₀ hγτ).mpr (by linarith [hlt])) (by norm_num)
  exact ne_of_lt ((hlo.trans_lt hlt2).trans_le hhi)

/-- `gammaSeq` decreases when zeroing an autoregressive coefficient `α_i` under `IsMaxArmaCoeffs`.
-/
theorem gammaSeq_update_ar_le {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) (i : Fin p) (τ : ℕ) :
    gammaSeq hp (Function.update α i 0) β τ ≤ gammaSeq hp α β τ :=
  gammaSeq_mono_coeffs
    (fun k ↦ by by_cases hk : k = i <;> [simp [hk]; simp [hk, hc.alpha_nonneg k]])
    (fun k ↦ by by_cases hk : k = i <;> [simp [hk, hc.alpha_nonneg i]; simp [hk]])
    hc.beta_nonneg (fun _ ↦ le_rfl) τ

/-- `gammaSeq` decreases when zeroing a moving-average coefficient `β_j` under `IsMaxArmaCoeffs`.
-/
theorem gammaSeq_update_ma_le {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) (j : Fin (q + 1)) (τ : ℕ) :
    gammaSeq hp α (Function.update β j 0) τ ≤ gammaSeq hp α β τ :=
  gammaSeq_mono_coeffs hc.alpha_nonneg (fun _ ↦ le_rfl)
    (fun r ↦ by by_cases hr : r = j <;> [simp [hr]; simp [hr, hc.beta_nonneg r]])
    (fun r ↦ by by_cases hr : r = j <;> [simp [hr, hc.beta_nonneg j]; simp [hr]]) τ

/-- Pathwise identifiability of `α_i` is equivalent to zeroing `α_i` changing some `γ_τ`. -/
theorem isArCoeffIdentifiable_iff_exists_gammaSeq_ne {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (i : Fin p) :
    IsArCoeffIdentifiable hp α β i ↔
      ∃ τ : ℕ, gammaSeq hp (Function.update α i 0) β τ ≠ gammaSeq hp α β τ := by
  constructor
  · rintro ⟨Z, _, _, t, ht⟩; by_contra! hall; apply ht
    simp only [causalPath_apply]; congr 1; ext τ; rw [hall τ]
  · rintro ⟨τ, hne⟩
    have hα' : ∀ k, 0 ≤ Function.update α i 0 k := fun k ↦ by
      by_cases hk : k = i <;> [simp [hk]; simp [hk, hc.alpha_nonneg k]]
    exact exists_causalPath_ne_of_gammaSeq_lt hc (gammaSeq_nonneg_of_nonneg hp hα' hc.beta_nonneg)
      (gammaSeq_update_ar_le hc i) (lt_of_le_of_ne (gammaSeq_update_ar_le hc i τ) hne)

/-- Pathwise identifiability of `α_i` is equivalent to `γ'_τ < γ_τ` at some lag `τ`. -/
theorem isArCoeffIdentifiable_iff_exists_gammaSeq_lt {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (i : Fin p) :
    IsArCoeffIdentifiable hp α β i ↔
      ∃ τ : ℕ, gammaSeq hp (Function.update α i 0) β τ < gammaSeq hp α β τ := by
  rw [isArCoeffIdentifiable_iff_exists_gammaSeq_ne hc i]
  exact ⟨fun ⟨τ, hne⟩ ↦ ⟨τ, lt_of_le_of_ne (gammaSeq_update_ar_le hc i τ) hne⟩,
    fun ⟨τ, hlt⟩ ↦ ⟨τ, hlt.ne⟩⟩

/-- If `α_i = 0`, then `α_i` is never identifiable. -/
theorem not_isArCoeffIdentifiable_of_eq_zero {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) {i : Fin p} (hi : α i = 0) :
    ¬ IsArCoeffIdentifiable hp α β i := by
  rintro ⟨Z, _, _, t, ht⟩; exact ht (by rw [Function.update_eq_self_iff.mpr hi.symm])

/-- On any probability space with IID Fréchet innovations, pathwise identifiability of `α_i`
forces the causal solutions for `Function.update α i 0` and `α` to differ with positive
probability at every time `t`. -/
theorem not_ae_eq_causalMaxArma_update_of_isArCoeffIdentifiable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hind : iIndepFun Z P) (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P)
    {i : Fin p} (hi : IsArCoeffIdentifiable hp α β i) (t : ℤ) :
    ¬ (causalMaxArma hp (Function.update α i 0) β Z t =ᵐ[P] causalMaxArma hp α β Z t) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  let α' := Function.update α i 0
  obtain ⟨τ, hlt⟩ := (isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc i).mp hi
  have hα' : ∀ k, 0 ≤ α' k := fun k ↦ by
    by_cases hk : k = i <;> [simp [α', hk]; simp [α', hk, hc.alpha_nonneg k]]
  have hnn : ∀ s, 0 ≤ gammaSeq hp α' β s := gammaSeq_nonneg_of_nonneg hp hα' hc.beta_nonneg
  have hle : ∀ s, gammaSeq hp α' β s ≤ gammaSeq hp α β s := gammaSeq_update_ar_le hc i
  let γτ : ℝ := gammaSeq hp α β τ
  let γ'τ : ℝ := gammaSeq hp α' β τ
  have hγτ : 0 < γτ := lt_of_le_of_lt (hnn τ) hlt
  have hsum : 0 < γτ + γ'τ := add_pos_of_pos_of_nonneg hγτ (hnn τ)
  let a : ℝ := 1 / γτ
  let b : ℝ := 2 / (γτ + γ'τ)
  have ha : 0 < a := div_pos one_pos hγτ
  have hab : a < b := by dsimp [a, b]; rw [div_lt_div_iff₀ hγτ hsum]; linarith [hlt]
  let Zmk : ℤ → Ω → ℝ := fun s ↦ (hZ s).aemeasurable.mk (Z s)
  have hZmk_ae : ∀ s : ℤ, Z s =ᵐ[P] Zmk s := fun s ↦ (hZ s).aemeasurable.ae_eq_mk
  have hZmk_meas : ∀ s : ℤ, Measurable (Zmk s) := fun s ↦ (hZ s).aemeasurable.measurable_mk
  have hZmk_ind : iIndepFun Zmk P := (iIndepFun_congr hZmk_ae).mp hind
  have hZmk_law : ∀ s : ℤ, HasLaw (Zmk s) (frechetScaleMeasure 1 γ) P :=
    fun s ↦ (hZ s).congr (hZmk_ae s).symm
  let S₁ : Set ℤ := {t - (τ : ℤ)}
  let S₂ : Set ℤ := {r : ℤ | ∃ s : ℕ, s ≠ τ ∧ r = t - (s : ℤ)}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun r hr1 ⟨s, hs, hr2⟩ ↦ by
    rw [Set.mem_singleton_iff] at hr1; omega
  let A : Set Ω := Zmk (t - τ) ⁻¹' Set.Ioc a b
  let B : Set Ω := ⋂ s : {s : ℕ // s ≠ τ},
    (fun ω ↦ gammaSeq hp α β s.1 * Zmk (t - s.1) ω) ⁻¹' Set.Iic (1 / 2)
  have hA_meas : MeasurableSet[TauCeti.Probability.blockSigma Zmk S₁] A :=
    measurableSet_Ioc.preimage
      (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton (t - (τ : ℤ))))
  have hB_meas : MeasurableSet[TauCeti.Probability.blockSigma Zmk S₂] B :=
    MeasurableSet.iInter fun s ↦ measurableSet_Iic.preimage
      (Measurable.const_mul
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zmk)
          (show t - (s.1 : ℤ) ∈ S₂ from ⟨s.1, s.2, rfl⟩))
        (gammaSeq hp α β s.1))
  have hAB_eq : P (A ∩ B) = P A * P B :=
    (Indep_iff _ _ P).mp
      (TauCeti.Probability.indep_blockSigma_of_disjoint hZmk_ind hZmk_meas hdisj)
      A B hA_meas hB_meas
  have hPA : P A ≠ 0 := by
    let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
      isProbabilityMeasure_frechetScaleMeasure one_pos hγ
    have hcdf : ∀ x > 0, (frechetScaleMeasure 1 γ).real (Set.Iic x) = Real.exp (-γ / x) :=
      fun x hx ↦ by
        rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos hγ hx, Real.rpow_neg_one]
        congr 1; field_simp [hx.ne', hγ.ne']
    have hunion := measureReal_union (μ := frechetScaleMeasure 1 γ)
      (s₁ := Set.Iic a) (s₂ := Set.Ioc a b)
      (Set.Iic_disjoint_Ioc (a := a) (b := a) (c := b) le_rfl) measurableSet_Ioc
    rw [Set.Iic_union_Ioc_eq_Iic hab.le, hcdf b (ha.trans hab), hcdf a ha] at hunion
    have hdiff : 0 < P.real A := by
      change 0 < P.real {ω | Zmk (t - τ) ω ∈ Set.Ioc a b}
      rw [(hZmk_law (t - τ)).measureReal_eq (p := fun y ↦ y ∈ Set.Ioc a b) measurableSet_Ioc]
      change 0 < (frechetScaleMeasure 1 γ).real (Set.Ioc a b)
      have : Real.exp (-γ / a) < Real.exp (-γ / b) := by
        rw [Real.exp_lt_exp, neg_div, neg_div]
        exact neg_lt_neg (div_lt_div_of_pos_left hγ ha hab)
      linarith
    intro h0; simp [measureReal_def, h0] at hdiff
  have hPB : P B ≠ 0 := by
    let C : Set Ω := {ω | causalMaxArma hp α β Zmk t ω ≤ 1 / 2}
    have hCB : C ≤ᵐ[P] B := by
      filter_upwards [ae_bddAbove_causalMaxArma_terms h hγ hZmk_law t] with ω hω hC
      exact Set.mem_iInter.mpr fun ⟨s, _⟩ ↦
        ((causalMaxArma_apply hp α β Zmk t ω ▸ le_ciSup hω s) :
          gammaSeq hp α β s * Zmk (t - s) ω ≤ _).trans hC
    have hPC : 0 < P.real C := by
      let S : ℝ := γ * ∑' τ : ℕ, gammaSeq hp α β τ
      have hS : 0 < S := mul_pos hγ (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq h))
      let _ : IsProbabilityMeasure (frechetScaleMeasure 1 S) :=
        isProbabilityMeasure_frechetScaleMeasure one_pos hS
      rw [(hasLaw_causalMaxArma h hγ hZmk_ind hZmk_law t).measureReal_eq
        (p := fun y ↦ y ≤ 1 / 2) measurableSet_Iic]
      change 0 < (frechetScaleMeasure 1 S).real (Set.Iic (1 / 2))
      rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos hS (by norm_num)]
      exact Real.exp_pos _
    intro hB0
    have hC0 : P C = 0 := le_antisymm ((measure_mono_ae hCB).trans (le_of_eq hB0)) bot_le
    simp [measureReal_def, hC0] at hPC
  have hPAB : P (A ∩ B) ≠ 0 := by rw [hAB_eq]; exact mul_ne_zero hPA hPB
  intro hae
  have hmk_ae : causalMaxArma hp α' β Zmk t =ᵐ[P] causalMaxArma hp α β Zmk t :=
    (causalMaxArma_ae_eq hp α' β hZmk_ae t).symm.trans
      (hae.trans (causalMaxArma_ae_eq hp α β hZmk_ae t))
  have hpos_ae : ∀ᵐ ω ∂P, ∀ s : ℕ, 0 < Zmk (t - s) ω := ae_all_iff.mpr fun s ↦ by
    have hr : P.real {ω | Zmk (t - s) ω ≤ 0} = 0 := by
      rw [(hZmk_law (t - s)).measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
      change (frechetScaleMeasure 1 γ).real (Set.Iic 0) = 0
      rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]
    exact ae_iff.mpr (by
      simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hr)
  have hgood := hmk_ae.and ((ae_bddAbove_causalMaxArma_terms h hγ hZmk_law t).and hpos_ae)
  have hne : ∃ ω ∈ A ∩ B, causalMaxArma hp α' β Zmk t ω = causalMaxArma hp α β Zmk t ω ∧
      BddAbove (Set.range fun s : ℕ ↦ gammaSeq hp α β s * Zmk (t - s) ω) ∧
      ∀ s : ℕ, 0 < Zmk (t - s) ω := by
    by_contra hnone
    have hsub : A ∩ B ⊆ {ω | ¬ (causalMaxArma hp α' β Zmk t ω = causalMaxArma hp α β Zmk t ω ∧
        BddAbove (Set.range fun s : ℕ ↦ gammaSeq hp α β s * Zmk (t - s) ω) ∧
        ∀ s : ℕ, 0 < Zmk (t - s) ω)} :=
      fun ω hω hok ↦ hnone ⟨ω, hω, hok⟩
    exact hPAB (measure_mono_null hsub (ae_iff.mp hgood))
  obtain ⟨ω, ⟨hωA, hωB⟩, hω_eq, hω_bdd, hω_pos⟩ := hne
  have hbdd' : BddAbove (Set.range fun s : ℕ ↦ gammaSeq hp α' β s * Zmk (t - s) ω) := by
    obtain ⟨M, hM⟩ := hω_bdd
    exact ⟨M, by
      rintro _ ⟨s, rfl⟩
      exact (mul_le_mul_of_nonneg_right (hle s) (hω_pos s).le).trans (hM ⟨s, rfl⟩)⟩
  have hX_gt : 1 < causalMaxArma hp α β Zmk t ω :=
    (calc (1 : ℝ) = γτ * (1 / γτ) := by field_simp [hγτ.ne']
      _ < γτ * Zmk (t - τ) ω := mul_lt_mul_of_pos_left hωA.1 hγτ).trans_le
      ((causalMaxArma_apply hp α β Zmk t ω).symm ▸ le_ciSup hω_bdd τ)
  have hX'_le : causalMaxArma hp α' β Zmk t ω ≤ max (2 * γ'τ / (γτ + γ'τ)) (1 / 2) := by
    rw [causalMaxArma_apply, ciSup_le_iff hbdd']
    intro s
    by_cases hs : s = τ
    · subst hs
      exact ((mul_le_mul_of_nonneg_left hωA.2 (hnn s)).trans_eq (by ring)).trans (le_max_left _ _)
    · have hs_mem : gammaSeq hp α β s * Zmk (t - s) ω ≤ 1 / 2 := Set.mem_iInter.mp hωB ⟨s, hs⟩
      exact ((mul_le_mul_of_nonneg_right (hle s) (hω_pos s).le).trans hs_mem).trans
        (le_max_right _ _)
  have hmax : max (2 * γ'τ / (γτ + γ'τ)) (1 / 2) < 1 :=
    max_lt ((div_lt_one hsum).mpr (by linarith [hlt])) (by norm_num)
  linarith

/-- Three-way characterization on a stationary `Max-ARMA(p, q)` probability space. -/
theorem isArCoeffIdentifiable_iff_exists_not_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hind : iIndepFun Z P) (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P)
    (i : Fin p) :
    IsArCoeffIdentifiable hp α β i ↔
      ∃ t : ℤ, ¬ (causalMaxArma hp (Function.update α i 0) β Z t =ᵐ[P]
        causalMaxArma hp α β Z t) := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  refine ⟨fun hi ↦ ⟨0, not_ae_eq_causalMaxArma_update_of_isArCoeffIdentifiable h hγ hind hZ hi 0⟩,
    fun ⟨t, ht⟩ ↦ ?_⟩
  by_contra hi
  have hall : ∀ τ : ℕ, gammaSeq hp (Function.update α i 0) β τ = gammaSeq hp α β τ := by
    by_contra! hne; exact hi ((isArCoeffIdentifiable_iff_exists_gammaSeq_ne hc i).mpr hne)
  apply ht; filter_upwards with ω; simp only [causalMaxArma_apply]; congr 1; ext τ; rw [hall τ]

/-- Pathwise identifiability of `β_j` is equivalent to zeroing `β_j` changing some `γ_τ`. -/
theorem isMaCoeffIdentifiable_iff_exists_gammaSeq_ne {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (j : Fin (q + 1)) :
    IsMaCoeffIdentifiable hp α β j ↔
      ∃ τ : ℕ, gammaSeq hp α (Function.update β j 0) τ ≠ gammaSeq hp α β τ := by
  constructor
  · rintro ⟨Z, _, _, t, ht⟩; by_contra! hall; apply ht
    simp only [causalPath_apply]; congr 1; ext τ; rw [hall τ]
  · rintro ⟨τ, hne⟩
    have hβ' : ∀ r, 0 ≤ Function.update β j 0 r := fun r ↦ by
      by_cases hr : r = j <;> [simp [hr]; simp [hr, hc.beta_nonneg r]]
    exact exists_causalPath_ne_of_gammaSeq_lt hc
      (gammaSeq_nonneg_of_nonneg hp hc.alpha_nonneg hβ')
      (gammaSeq_update_ma_le hc j) (lt_of_le_of_ne (gammaSeq_update_ma_le hc j τ) hne)

/-- If `β_j` is dominated by combinations at lag `j` without `β_j`, then zeroing `β_j` leaves
every impulse-response weight `γ_τ` unchanged. -/
theorem gammaSeq_update_ma_eq_of_le {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) {j : Fin (q + 1)}
    (hj : β j ≤ gammaSeq hp α (Function.update β j 0) j.1) (τ : ℕ) :
    gammaSeq hp α (Function.update β j 0) τ = gammaSeq hp α β τ := by
  let β' := Function.update β j 0
  refine le_antisymm (gammaSeq_update_ma_le hc j τ) ?_
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ra hra; rw [mem_maxArmaIndexSet] at hra
  by_cases hr : ra.1 = j
  · obtain ⟨ja0, hja0, hval0⟩ := exists_mem_eq_gammaSeq hp α β' j.1
    rw [mem_maxArmaIndexSet] at hja0
    have hj_le : β j ≤ β' ja0.1 * ∏ k : Fin p, α k ^ (ja0.2 k).1 := hval0 ▸ hj
    let b : Fin p → Fin (τ + 1) := fun k ↦ ⟨(ra.2 k).1 + (ja0.2 k).1, by
      have h1 := Nat.le_mul_of_pos_left (ra.2 k).1 (by omega : 0 < k.1 + 1)
      have h2 := Nat.le_mul_of_pos_left (ja0.2 k).1 (by omega : 0 < k.1 + 1)
      have hs1 := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ra.2 m).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      have hs2 := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja0.2 m).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega⟩
    have hmem : (ja0.1, b) ∈ maxArmaIndexSet p q τ := by
      rw [mem_maxArmaIndexSet]; dsimp only [b]; simp_rw [mul_add, Finset.sum_add_distrib]; omega
    have hprod : (∏ k : Fin p, α k ^ (b k).1) =
        (∏ k : Fin p, α k ^ (ja0.2 k).1) * ∏ k : Fin p, α k ^ (ra.2 k).1 := by
      simp_rw [show ∀ k : Fin p, α k ^ (b k).1 = α k ^ (ja0.2 k).1 * α k ^ (ra.2 k).1 from
        fun k ↦ by dsimp [b]; rw [add_comm, pow_add], Finset.prod_mul_distrib]
    have hbound := le_gammaSeq_of_mem hp α β' hmem; dsimp only at hbound; rw [hprod] at hbound
    calc β ra.1 * ∏ k : Fin p, α k ^ (ra.2 k).1
        = β j * ∏ k : Fin p, α k ^ (ra.2 k).1 := by rw [hr]
      _ ≤ (β' ja0.1 * ∏ k : Fin p, α k ^ (ja0.2 k).1) * ∏ k : Fin p, α k ^ (ra.2 k).1 :=
          mul_le_mul_of_nonneg_right hj_le
            (Finset.prod_nonneg fun k _ ↦ pow_nonneg (hc.alpha_nonneg k) _)
      _ ≤ gammaSeq hp α β' τ := by rwa [mul_assoc]
  · have hmem : (ra.1, ra.2) ∈ maxArmaIndexSet p q τ := mem_maxArmaIndexSet.mpr hra
    have hβ' : β' ra.1 = β ra.1 := Function.update_of_ne hr 0 β
    simpa [β', hβ'] using le_gammaSeq_of_mem hp α β' hmem

/-- Exact characterization of moving-average identifiability: `β_j` is identifiable iff
`gammaSeq hp α (Function.update β j 0) j.1 < β j`. -/
theorem isMaCoeffIdentifiable_iff_lt_beta {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (j : Fin (q + 1)) :
    IsMaCoeffIdentifiable hp α β j ↔
      gammaSeq hp α (Function.update β j 0) j.1 < β j := by
  constructor
  · intro hj; by_contra! hle
    obtain ⟨τ, hne⟩ := (isMaCoeffIdentifiable_iff_exists_gammaSeq_ne hc j).mp hj
    exact hne (gammaSeq_update_ma_eq_of_le hc hle τ)
  · intro hlt; rw [isMaCoeffIdentifiable_iff_exists_gammaSeq_ne hc j]
    refine ⟨j.1, (hlt.trans_le ?_).ne⟩
    simpa [maCoeff_of_le β (Nat.lt_succ_iff.mp j.2)] using maCoeff_le_gammaSeq hc j.1

/-- `β_0 = 1` is always identifiable under `IsMaxArmaCoeffs`. -/
theorem isMaCoeffIdentifiable_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) : IsMaCoeffIdentifiable hp α β 0 := by
  rw [isMaCoeffIdentifiable_iff_lt_beta hc 0, Fin.val_zero, gammaSeq_zero,
    Function.update_self, hc.beta_zero]
  exact zero_lt_one

/-- For `1 ≤ q`, `β_1` is identifiable iff `α_1 < β_1`. -/
theorem isMaCoeffIdentifiable_one_iff {p q : ℕ} {hp : 1 ≤ p} (hq : 1 ≤ q) {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) :
    IsMaCoeffIdentifiable hp α β ⟨1, by omega⟩ ↔ α ⟨0, hp⟩ < β ⟨1, by omega⟩ := by
  let j1 : Fin (q + 1) := ⟨1, by omega⟩
  rw [isMaCoeffIdentifiable_iff_lt_beta hc j1]
  have hne0 : (0 : Fin (q + 1)) ≠ j1 := fun h0 ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h0; omega
  have heq : gammaSeq hp α (Function.update β j1 0) 1 = α ⟨0, hp⟩ := by
    refine le_antisymm ?_ ?_
    · rw [gammaSeq_def, Finset.sup'_le_iff]; intro ja hja; rw [mem_maxArmaIndexSet] at hja
      by_cases hj : ja.1 = j1
      · simp [hj, Function.update_self, hc.alpha_nonneg ⟨0, hp⟩]
      · have hj0 : ja.1.1 = 0 := by have : ja.1.1 ≠ 1 := fun h1 ↦ hj (Fin.ext h1); omega
        have hsum1 : ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 = 1 := by omega
        have ha_zero : ∀ k : Fin p, k ≠ ⟨0, hp⟩ → (ja.2 k).1 = 0 := fun k hk ↦ by
          have hk2 : 2 ≤ k.1 + 1 := by have : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0); omega
          have hle := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          nlinarith
        have ha0 : (ja.2 ⟨0, hp⟩).1 = 1 := by
          have hsp := Finset.sum_eq_single ⟨0, hp⟩
            (f := fun i : Fin p ↦ (i.1 + 1) * (ja.2 i).1)
            (fun k _ hk ↦ by simp [ha_zero k hk]) (fun h ↦ absurd (Finset.mem_univ _) h)
          simp only [zero_add, one_mul] at hsp; omega
        have hprod : ∏ i : Fin p, α i ^ (ja.2 i).1 = α ⟨0, hp⟩ := by
          rw [Finset.prod_eq_single ⟨0, hp⟩ (fun k _ hk ↦ by simp [ha_zero k hk])
            (fun h ↦ absurd (Finset.mem_univ _) h), ha0, pow_one]
        have hja0 : ja.1 = 0 := Fin.ext hj0
        rw [hja0, Function.update_of_ne hne0, hc.beta_zero, one_mul, hprod]
    · let a0 : Fin p → Fin 2 := fun k ↦ if k.1 = 0 then 1 else 0
      have hsum : ∑ i : Fin p, (i.1 + 1) * (a0 i).1 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hp⟩]
        · simp [a0]
        · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0); simp [a0, hk0]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hprod : ∏ i : Fin p, α i ^ (a0 i).1 = α ⟨0, hp⟩ := by
        rw [Finset.prod_eq_single ⟨0, hp⟩]
        · simp [a0]
        · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h0 ↦ hk (Fin.ext h0); simp [a0, hk0]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hle := le_gammaSeq_of_mem hp α (Function.update β j1 0)
        (mem_maxArmaIndexSet.mpr (by simpa using hsum) : ((0 : Fin (q + 1)), a0) ∈ _)
      dsimp only at hle
      rwa [Function.update_of_ne hne0, hc.beta_zero, one_mul, hprod] at hle
  rw [heq]

end PathwiseDefs

/-! ### 2. Remark 2: Necessary Condition and Moving-Average Counterexamples -/

section Remark2

/-- If `α_i ≤ arLowerBound hp α hi` (`1 ≤ i.1`), zeroing `α_i` leaves every `γ_τ` unchanged. -/
theorem gammaSeq_update_ar_eq_of_le_arLowerBound {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p} (hi : 1 ≤ i.1)
    (hle : α i ≤ arLowerBound hp α (Nat.succ_le_succ hi)) (τ : ℕ) :
    gammaSeq hp (Function.update α i 0) β τ = gammaSeq hp α β τ := by
  let α' := Function.update α i 0
  refine le_antisymm (gammaSeq_update_ar_le hc i τ) ?_
  obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.exists_mem_eq_sup'
    (arPartitionSet_nonempty hp (Nat.succ_le_succ hi)) (fun a ↦ ∏ m : Fin p, α m ^ (a m).1)
  have hle_prod : α i ≤ ∏ m : Fin p, α m ^ (a₀ m).1 := by
    change α i ≤ arLowerBound hp α (Nat.succ_le_succ hi) at hle
    rw [arLowerBound_def] at hle; exact hle.trans_eq ha₀_eq
  rw [mem_arPartitionSet] at ha₀
  have ha₀i : a₀ i = 0 := ha₀.1 i le_rfl
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ja hja; rw [mem_maxArmaIndexSet] at hja
  let b : Fin p → Fin (τ + 1) := fun m ↦
    if hm : m = i then 0 else ⟨(ja.2 m).1 + (ja.2 i).1 * (a₀ m).1, by
      have hm1 := Nat.le_mul_of_pos_left (ja.2 m).1 (by omega : 0 < m.1 + 1)
      have hm2 := Nat.le_mul_of_pos_left (a₀ m).1 (by omega : 0 < m.1 + 1)
      have hs1 := Finset.add_le_sum (f := fun r : Fin p ↦ (r.1 + 1) * (ja.2 r).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m) (Finset.mem_univ i) hm
      have hs2 := Finset.single_le_sum (f := fun r : Fin p ↦ (r.1 + 1) * (a₀ r).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
      have hmul : (ja.2 i).1 * (a₀ m).1 ≤ (i.1 + 1) * (ja.2 i).1 := by
        have : (a₀ m).1 ≤ i.1 + 1 := by have := ha₀.2; omega
        nlinarith
      omega⟩
  have hsum_b : ∑ m : Fin p, (m.1 + 1) * (b m).1 = ∑ m : Fin p, (m.1 + 1) * (ja.2 m).1 := by
    have ha₀_erase : ∑ m ∈ Finset.univ.erase i, (m.1 + 1) * (a₀ m).1 = i.1 + 1 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun m : Fin p ↦ (m.1 + 1) * (a₀ m).1)
        (Finset.mem_univ i)
      simp only [ha₀i, Fin.val_zero, mul_zero, zero_add] at hsp; exact hsp.trans ha₀.2
    have hb_eq : ∑ m : Fin p, (m.1 + 1) * (b m).1 =
        ∑ m ∈ Finset.univ.erase i, (m.1 + 1) * ((ja.2 m).1 + (ja.2 i).1 * (a₀ m).1) := by
      have hsp := Finset.add_sum_erase Finset.univ (fun m : Fin p ↦ (m.1 + 1) * (b m).1)
        (Finset.mem_univ i)
      have hbi : (b i).1 = 0 := by simp [b]
      simp only [hbi, mul_zero, zero_add] at hsp; rw [← hsp]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [b, (Finset.mem_erase.mp hm).1]
    rw [hb_eq]
    have hsplit : ∑ m ∈ Finset.univ.erase i,
          (m.1 + 1) * ((ja.2 m).1 + (ja.2 i).1 * (a₀ m).1) =
        (∑ m ∈ Finset.univ.erase i, (m.1 + 1) * (ja.2 m).1) +
          (ja.2 i).1 * ∑ m ∈ Finset.univ.erase i, (m.1 + 1) * (a₀ m).1 := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, ha₀_erase, mul_comm (ja.2 i).1 (i.1 + 1), add_comm]
    exact Finset.add_sum_erase Finset.univ (fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
      (Finset.mem_univ i)
  have hmem : (ja.1, b) ∈ maxArmaIndexSet p q τ := mem_maxArmaIndexSet.mpr (by dsimp only; omega)
  have hprod_a₀ : (∏ m ∈ Finset.univ.erase i, α m ^ (a₀ m).1) = ∏ m : Fin p, α m ^ (a₀ m).1 := by
    have hsp := Finset.mul_prod_erase Finset.univ (fun m : Fin p ↦ α m ^ (a₀ m).1)
      (Finset.mem_univ i)
    simpa [ha₀i] using hsp
  have hprod_b : ∏ m : Fin p, α' m ^ (b m).1 =
      (∏ m ∈ Finset.univ.erase i, α m ^ (ja.2 m).1) *
        (∏ m : Fin p, α m ^ (a₀ m).1) ^ (ja.2 i).1 := by
    have hsp := Finset.mul_prod_erase Finset.univ (fun m : Fin p ↦ α' m ^ (b m).1)
      (Finset.mem_univ i)
    have hbi : (b i).1 = 0 := by simp [b]
    rw [hbi, pow_zero, one_mul] at hsp; rw [← hsp]
    have herase : ∏ m ∈ Finset.univ.erase i, α' m ^ (b m).1 =
        ∏ m ∈ Finset.univ.erase i, (α m ^ (ja.2 m).1 * (α m ^ (a₀ m).1) ^ (ja.2 i).1) := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hne := (Finset.mem_erase.mp hm).1
      have hbm : (b m).1 = (ja.2 m).1 + (ja.2 i).1 * (a₀ m).1 := by simp [b, hne]
      dsimp [α']
      rw [Function.update_of_ne hne, hbm, pow_add, mul_comm (ja.2 i).1 (a₀ m).1, pow_mul]
    rw [herase, Finset.prod_mul_distrib, Finset.prod_pow, hprod_a₀]
  have hprod_le : ∏ m : Fin p, α m ^ (ja.2 m).1 ≤ ∏ m : Fin p, α' m ^ (b m).1 := by
    have hsp := Finset.mul_prod_erase Finset.univ (fun m : Fin p ↦ α m ^ (ja.2 m).1)
      (Finset.mem_univ i)
    rw [← hsp, hprod_b, mul_comm (α i ^ (ja.2 i).1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc.alpha_nonneg i) hle_prod _)
      (Finset.prod_nonneg fun m _ ↦ pow_nonneg (hc.alpha_nonneg m) _)
  have hbound := le_gammaSeq_of_mem hp α' β hmem; dsimp only at hbound
  exact (mul_le_mul_of_nonneg_left hprod_le (hc.beta_nonneg ja.1)).trans hbound

/-- If `α_i ≤ arLowerBound hp α hi` (`1 ≤ i.1`), then `α_i` is not identifiable. -/
theorem not_isArCoeffIdentifiable_of_le_arLowerBound {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p} (hi : 1 ≤ i.1)
    (hle : α i ≤ arLowerBound hp α (Nat.succ_le_succ hi)) :
    ¬ IsArCoeffIdentifiable hp α β i := by
  rw [isArCoeffIdentifiable_iff_exists_gammaSeq_ne hc i]; push Not
  exact gammaSeq_update_ar_eq_of_le_arLowerBound hc hi hle

/-- Remark 2 necessary condition: if `α_i` (`1 ≤ i.1`) is identifiable, then
`arLowerBound hp α hi < α_i`. -/
theorem arLowerBound_lt_of_isArCoeffIdentifiable {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p} (hi : 1 ≤ i.1)
    (hid : IsArCoeffIdentifiable hp α β i) :
    arLowerBound hp α (Nat.succ_le_succ hi) < α i := by
  by_contra! hle; exact not_isArCoeffIdentifiable_of_le_arLowerBound hc hi hle hid

/-- Remark 2 stationary necessary bounds: `arLowerBound < α_i < 1`. -/
theorem arLowerBound_lt_and_lt_one_of_isArCoeffIdentifiable {p q : ℕ} {hp : 1 ≤ p}
    {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    {i : Fin p} (hi : 1 ≤ i.1) (hid : IsArCoeffIdentifiable hp α β i) :
    arLowerBound hp α (Nat.succ_le_succ hi) < α i ∧ α i < 1 :=
  ⟨arLowerBound_lt_of_isArCoeffIdentifiable
      ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1 hi hid, h.alpha_lt_one i⟩

/-- Counterexample refuting Remark 2's sufficient condition `β_j > α_j` (`1 ≤ j ≤ min p q`). -/
theorem counterexample_remark2_beta_gt_alpha :
    let α : Fin 2 → ℝ := ![0.8, 0.7]
    let β : Fin 3 → ℝ := ![1, 0.9, 0.71]
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β ∧
      α 1 < β 2 ∧ ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 2) α β 2 := by
  intro α β
  have hc : IsMaxArmaCoeffs (by omega : 1 ≤ 2) α β :=
    (isMaxArmaCoeffs_iff _ _ _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num [α],
      by norm_num [α], by norm_num [β], fun j ↦ by fin_cases j <;> norm_num [β], by norm_num [β]⟩
  refine ⟨(isStationaryMaxArmaCoeffs_iff _ _ _).mpr ⟨hc, fun i ↦ by fin_cases i <;> norm_num [α]⟩,
    by norm_num [α, β], ?_⟩
  rw [isMaCoeffIdentifiable_iff_lt_beta hc 2]; push Not
  let a : Fin 2 → Fin 3 := ![1, 0]
  have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 2) α (Function.update β 2 0)
    (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_two, a]) : ((1 : Fin 3), a) ∈ _)
  have hval : (Function.update β 2 0) 1 * ∏ k : Fin 2, α k ^ (a k).1 = (0.72 : ℝ) := by
    rw [Function.update_of_ne (by decide), Fin.prod_univ_two]; norm_num [α, β, a]
  dsimp only at hle; rw [hval] at hle; exact (by norm_num [β] : β 2 ≤ 0.72).trans hle

/-- Counterexample refuting Remark 2's sufficient condition `β_j > 0` for
`j ∈ {p + 1, ..., q}`. -/
theorem counterexample_remark2_beta_pos_of_q_gt_p :
    let α : Fin 1 → ℝ := ![0.5]
    let β : Fin 3 → ℝ := ![1, 0.8, 0.3]
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 1) α β ∧
      (1 : ℕ) < 2 ∧ 0 < β 2 ∧ ¬ IsMaCoeffIdentifiable (by omega : 1 ≤ 1) α β 2 := by
  intro α β
  have hc : IsMaxArmaCoeffs (by omega : 1 ≤ 1) α β :=
    (isMaxArmaCoeffs_iff _ _ _).mpr ⟨fun i ↦ by fin_cases i; norm_num [α],
      by norm_num [α], by norm_num [β], fun j ↦ by fin_cases j <;> norm_num [β], by norm_num [β]⟩
  refine ⟨(isStationaryMaxArmaCoeffs_iff _ _ _).mpr ⟨hc, fun i ↦ by fin_cases i; norm_num [α]⟩,
    by omega, by norm_num [β], ?_⟩
  rw [isMaCoeffIdentifiable_iff_lt_beta hc 2]; push Not
  let a : Fin 1 → Fin 3 := ![1]
  have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 1) α (Function.update β 2 0)
    (mem_maxArmaIndexSet.mpr (by simp [a]) : ((1 : Fin 3), a) ∈ _)
  have hval : (Function.update β 2 0) 1 * ∏ k : Fin 1, α k ^ (a k).1 = (0.4 : ℝ) := by
    rw [Function.update_of_ne (by decide), Fin.prod_univ_one]; norm_num [α, β, a]
  dsimp only at hle; rw [hval] at hle; exact (by norm_num [β] : β 2 ≤ 0.4).trans hle

end Remark2

/-! ### 3. Proposition 1 for Pure Max-AR(p) and the Moving-Average Counterexample -/

section Proposition1

/-- Pairwise autoregressive bound `max_{1 ≤ j ≤ ⌊k/2⌋} α_j * α_{k - j}` for `2 ≤ k` (and `0` for
`k < 2`). -/
def pairArMax {p : ℕ} (α : Fin p → ℝ) (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then
    (Finset.Icc 1 (k / 2)).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hk (by omega)⟩⟩
      (fun j ↦ arCoeff α j * arCoeff α (k - j))
  else 0

/-- Definitional unfolding of `pairArMax`. -/
theorem pairArMax_def {p : ℕ} (α : Fin p → ℝ) (k : ℕ) :
    pairArMax α k =
      if hk : 2 ≤ k then
        (Finset.Icc 1 (k / 2)).sup'
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hk (by omega)⟩⟩
          (fun j ↦ arCoeff α j * arCoeff α (k - j))
      else 0 := by rfl

/-- For `k < 2`, `pairArMax α k = 0`. -/
@[simp] theorem pairArMax_of_lt {p : ℕ} (α : Fin p → ℝ) {k : ℕ} (hk : k < 2) :
    pairArMax α k = 0 := by
  simp only [pairArMax_def, hk.not_ge, ↓reduceDIte]

/-- Upper bound characterization of `pairArMax` for `2 ≤ k`. -/
theorem pairArMax_le_iff {p : ℕ} (α : Fin p → ℝ) {k : ℕ} (hk : 2 ≤ k) {c : ℝ} :
    pairArMax α k ≤ c ↔ ∀ j ∈ Finset.Icc 1 (k / 2), arCoeff α j * arCoeff α (k - j) ≤ c := by
  simp only [pairArMax_def, hk, ↓reduceDIte]
  exact ⟨fun h j hj ↦
      (Finset.le_sup' (f := fun m ↦ arCoeff α m * arCoeff α (k - m)) hj).trans h,
    Finset.sup'_le _ _⟩

/-- Lower bound on `pairArMax α k` from any `j ∈ Finset.Icc 1 (k / 2)`. -/
theorem le_pairArMax_of_mem {p : ℕ} (α : Fin p → ℝ) {k j : ℕ} (hk : 2 ≤ k)
    (hj : j ∈ Finset.Icc 1 (k / 2)) :
    arCoeff α j * arCoeff α (k - j) ≤ pairArMax α k := by
  simp only [pairArMax_def, hk, ↓reduceDIte]
  exact Finset.le_sup' (f := fun m ↦ arCoeff α m * arCoeff α (k - m)) hj

/-- Any pair `(j, k - j)` with `1 ≤ j < k` satisfies `arCoeff α j * arCoeff α (k - j) ≤
pairArMax α k`. -/
theorem mul_arCoeff_le_pairArMax {p : ℕ} (α : Fin p → ℝ) {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j)
    (hjk : j < k) :
    arCoeff α j * arCoeff α (k - j) ≤ pairArMax α k := by
  by_cases hj_half : j ≤ k / 2
  · exact le_pairArMax_of_mem α hk (Finset.mem_Icc.mpr ⟨hj1, hj_half⟩)
  · have hle := le_pairArMax_of_mem α hk (j := k - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rwa [show k - (k - j) = j by omega, mul_comm] at hle

/-- `pairArMax α k` is nonnegative when `α_i ≥ 0`. -/
theorem pairArMax_nonneg {p : ℕ} {α : Fin p → ℝ} (hα : ∀ i : Fin p, 0 ≤ α i) (k : ℕ) :
    0 ≤ pairArMax α k := by
  by_cases hk : 2 ≤ k
  · have ha_nn : ∀ m : ℕ, 0 ≤ arCoeff α m := fun m ↦ by
      rw [arCoeff_def]; split_ifs <;> [exact hα _; exact le_rfl]
    exact (mul_nonneg (ha_nn 1) (ha_nn (k - 1))).trans
      (le_pairArMax_of_mem α hk (Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hk (by omega)⟩))
  · simp [pairArMax_of_lt α (not_le.mp hk)]

private lemma pair_partition_mem {p k : ℕ} {i₁ i₂ : Fin p} (hi₁ : i₁.1 + 1 < k)
    (hi₂ : i₂.1 + 1 < k) (hsum : (i₁.1 + 1) + (i₂.1 + 1) = k) :
    let a : Fin p → Fin (k + 1) := fun r ↦
      ⟨(if r = i₁ then 1 else 0) + (if r = i₂ then 1 else 0), by split_ifs <;> omega⟩
    a ∈ arPartitionSet p k ∧ ∀ α : Fin p → ℝ, ∏ r : Fin p, α r ^ (a r).1 = α i₁ * α i₂ := by
  intro a
  refine ⟨mem_arPartitionSet.mpr ⟨fun r hr ↦ Fin.ext ?_, ?_⟩, fun α ↦ ?_⟩
  · have h1 : r ≠ i₁ := fun heq ↦ by rw [heq] at hr; omega
    have h2 : r ≠ i₂ := fun heq ↦ by rw [heq] at hr; omega
    dsimp [a]; simp [h1, h2]
  · have hsp : (fun r : Fin p ↦ (r.1 + 1) * (a r).1) = fun r : Fin p ↦
        (if r = i₁ then r.1 + 1 else 0) + (if r = i₂ then r.1 + 1 else 0) := by
      ext r; dsimp [a]
      rcases eq_or_ne r i₁ with rfl | h1 <;> rcases eq_or_ne r i₂ with rfl | h2
      · simp; ring
      · simp [h2]
      · simp [h1]
      · simp [h1, h2]
    rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i₁), ite_eq_left (Finset.mem_univ i₂), hsum]
  · have hsp : (fun r : Fin p ↦ α r ^ (a r).1) = fun r : Fin p ↦
        (if r = i₁ then α r else 1) * (if r = i₂ then α r else 1) := by
      ext r; dsimp [a]
      rcases eq_or_ne r i₁ with rfl | h1 <;> rcases eq_or_ne r i₂ with rfl | h2
      · simp [sq]
      · simp [h2]
      · simp [h1]
      · simp [h1, h2]
    rw [Finset.prod_congr rfl (fun r _ ↦ congrFun hsp r), Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_ite_eq',
      ite_eq_left (Finset.mem_univ i₁), ite_eq_left (Finset.mem_univ i₂)]

/-- The pairwise maximum always bounds `arLowerBound` from below. -/
theorem pairArMax_le_arLowerBound {p : ℕ} (hp : 1 ≤ p) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) {k : ℕ} (hk : 2 ≤ k) :
    pairArMax α k ≤ arLowerBound hp α hk := by
  rw [pairArMax_le_iff α hk]
  intro j hj; rw [Finset.mem_Icc] at hj
  by_cases hjp : j ≤ p ∧ k - j ≤ p
  · have hkj_pos : 1 ≤ k - j := by
      have : k / 2 < k := Nat.div_lt_self (by omega) (by norm_num)
      omega
    let i₁ : Fin p := ⟨j - 1, by omega⟩
    let i₂ : Fin p := ⟨k - j - 1, by omega⟩
    have hi₁_val : i₁.1 = j - 1 := rfl
    have hi₂_val : i₂.1 = k - j - 1 := rfl
    obtain ⟨ha, hprod⟩ := pair_partition_mem (k := k) (i₁ := i₁) (i₂ := i₂)
      (by omega) (by omega) (by omega)
    have hcoeff : α i₁ * α i₂ = arCoeff α j * arCoeff α (k - j) := by
      rw [← arCoeff_fin_succ α i₁, ← arCoeff_fin_succ α i₂, hi₁_val, hi₂_val,
        Nat.sub_add_cancel hj.1, Nat.sub_add_cancel hkj_pos]
    exact (hcoeff.symm.trans (hprod α).symm).trans_le (le_arLowerBound_of_mem hp α hk ha)
  · rcases not_and_or.mp hjp with hj_gt | hkj_gt
    · rw [arCoeff_of_gt α (not_le.mp hj_gt), zero_mul]; exact arLowerBound_nonneg hp hα hk
    · rw [arCoeff_of_gt α (not_le.mp hkj_gt), mul_zero]; exact arLowerBound_nonneg hp hα hk

private lemma peel_factor {p : ℕ} (α : Fin p → ℝ) (f : Fin p → ℕ) {i : Fin p} (hi : 1 ≤ f i) :
    let f' := Function.update f i (f i - 1)
    ∑ r : Fin p, f' r + 1 = ∑ r : Fin p, f r ∧
      ∑ r : Fin p, (r.1 + 1) * f' r + (i.1 + 1) = ∑ r : Fin p, (r.1 + 1) * f r ∧
      ∏ r : Fin p, α r ^ f r = α i * ∏ r : Fin p, α r ^ f' r := by
  intro f'
  have h1 : ∑ r : Fin p, f' r + 1 = ∑ r : Fin p, f r := by
    have hs1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have hs2 := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ i)
    have hc : ∑ r ∈ Finset.univ.erase i, f' r = ∑ r ∈ Finset.univ.erase i, f r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [f', (Finset.mem_erase.mp hr).1]
    have hfi : f' i = f i - 1 := by simp [f']
    omega
  have h2 : ∑ r : Fin p, (r.1 + 1) * f' r + (i.1 + 1) = ∑ r : Fin p, (r.1 + 1) * f r := by
    have hs1 := Finset.add_sum_erase Finset.univ (fun r ↦ (r.1 + 1) * f r) (Finset.mem_univ i)
    have hs2 := Finset.add_sum_erase Finset.univ (fun r ↦ (r.1 + 1) * f' r) (Finset.mem_univ i)
    have hc : ∑ r ∈ Finset.univ.erase i, (r.1 + 1) * f' r =
        ∑ r ∈ Finset.univ.erase i, (r.1 + 1) * f r :=
      Finset.sum_congr rfl fun r hr ↦ by simp [f', (Finset.mem_erase.mp hr).1]
    have hfi : f' i = f i - 1 := by simp [f']
    have hmul : (i.1 + 1) * (f i - 1) + (i.1 + 1) = (i.1 + 1) * f i := by
      rw [← mul_add_one, Nat.sub_add_cancel hi]
    rw [hfi] at hs2; omega
  have h3 : ∏ r : Fin p, α r ^ f r = α i * ∏ r : Fin p, α r ^ f' r := by
    have hp1 := Finset.mul_prod_erase Finset.univ (fun r ↦ α r ^ f r) (Finset.mem_univ i)
    have hp2 := Finset.mul_prod_erase Finset.univ (fun r ↦ α r ^ f' r) (Finset.mem_univ i)
    have hc : ∏ r ∈ Finset.univ.erase i, α r ^ f' r = ∏ r ∈ Finset.univ.erase i, α r ^ f r :=
      Finset.prod_congr rfl fun r hr ↦ by simp [f', (Finset.mem_erase.mp hr).1]
    have hfi : f i = (f' i) + 1 := by simp [f', hi]
    rw [← hp1, ← hp2, hc, hfi, pow_succ']; ring
  exact ⟨h1, h2, h3⟩

/-- Key inductive reduction for Proposition 1: if `arLowerBound hp α hm ≤ arCoeff α m` for all
`2 ≤ m < k`, then `arLowerBound hp α hk = pairArMax α k`. -/
theorem arLowerBound_eq_pairArMax_of_forall_lt {p : ℕ} (hp : 1 ≤ p) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) {k : ℕ} (hk : 2 ≤ k)
    (hm : ∀ (m : ℕ) (hm2 : 2 ≤ m), m < k → arLowerBound hp α hm2 ≤ arCoeff α m) :
    arLowerBound hp α hk = pairArMax α k := by
  refine le_antisymm ?_ (pairArMax_le_arLowerBound hp hα hk)
  rw [arLowerBound_def, Finset.sup'_le_iff]
  suffices hred : ∀ n : ℕ, ∀ a : Fin p → Fin (k + 1),
      a ∈ arPartitionSet p k → ∑ r : Fin p, (a r).1 = n →
      ∏ r : Fin p, α r ^ (a r).1 ≤ pairArMax α k from
    fun a ha ↦ hred (∑ r : Fin p, (a r).1) a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hsum_n; rw [mem_arPartitionSet] at ha
    have hn_ge2 : 2 ≤ n := by
      have hle_sum : k ≤ (k - 1) * n := calc
        k = ∑ r : Fin p, (r.1 + 1) * (a r).1 := ha.2.symm
        _ ≤ ∑ r : Fin p, (k - 1) * (a r).1 := Finset.sum_le_sum fun r _ ↦ by
            by_cases hr0 : (a r).1 = 0
            · simp [hr0]
            · have hrk : r.1 + 1 < k := lt_of_not_ge fun hge ↦ by simp [ha.1 r hge] at hr0
              exact Nat.mul_le_mul_right _ (by omega)
        _ = (k - 1) * n := by rw [← Finset.mul_sum, hsum_n]
      by_contra! hn_lt; interval_cases n <;> simp at hle_sum <;> omega
    have exists_pos : ∀ (g : Fin p → ℕ), 1 ≤ ∑ r : Fin p, g r → ∃ r : Fin p, 1 ≤ g r := by
      intro g hg; by_contra! h0
      have : ∑ r : Fin p, g r = 0 := Finset.sum_eq_zero fun r _ ↦ by have := h0 r; omega
      omega
    let f : Fin p → ℕ := fun r ↦ (a r).1
    have hf_sum : ∑ r : Fin p, f r = n := hsum_n
    have hw_sum : ∑ r : Fin p, (r.1 + 1) * f r = k := ha.2
    obtain ⟨i₁, hi₁⟩ := exists_pos f (by linarith)
    let f' := Function.update f i₁ (f i₁ - 1)
    obtain ⟨hs1, hw1, hp1⟩ := peel_factor α f hi₁
    change ∑ r : Fin p, f' r + 1 = ∑ r : Fin p, f r at hs1
    change ∑ r : Fin p, (r.1 + 1) * f' r + (i₁.1 + 1) = ∑ r : Fin p, (r.1 + 1) * f r at hw1
    obtain ⟨i₂, hi₂⟩ := exists_pos f' (by omega)
    let f'' := Function.update f' i₂ (f' i₂ - 1)
    obtain ⟨hs2, hw2, hp2⟩ := peel_factor α f' hi₂
    change ∑ r : Fin p, f'' r + 1 = ∑ r : Fin p, f' r at hs2
    change ∑ r : Fin p, (r.1 + 1) * f'' r + (i₂.1 + 1) = ∑ r : Fin p, (r.1 + 1) * f' r at hw2
    have ha_prod : ∏ r : Fin p, α r ^ (a r).1 = (α i₁ * α i₂) * ∏ r : Fin p, α r ^ f'' r := by
      change ∏ r : Fin p, α r ^ f r = _; rw [hp1, hp2]; ring
    rcases eq_or_lt_of_le hn_ge2 with rfl | hn_ge3
    · have hf''_zero : ∀ r : Fin p, f'' r = 0 := by
        have hsum0 : ∑ r : Fin p, f'' r = 0 := by omega
        exact fun r ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := f'')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)).trans hsum0.le)
      have hw0 : ∑ r : Fin p, (r.1 + 1) * f'' r = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [hf''_zero r]
      have hprod1 : ∏ r : Fin p, α r ^ f'' r = 1 :=
        Finset.prod_eq_one fun r _ ↦ by simp [hf''_zero r]
      have hsum_k : (i₁.1 + 1) + (i₂.1 + 1) = k := by linarith
      rw [ha_prod, hprod1, mul_one, ← arCoeff_fin_succ α i₁, ← arCoeff_fin_succ α i₂,
        show i₂.1 + 1 = k - (i₁.1 + 1) by omega]
      exact mul_arCoeff_le_pairArMax α hk (Nat.succ_pos i₁.1) (by omega)
    · obtain ⟨i₃, hi₃⟩ := exists_pos f'' (by omega)
      have hw_pos : 1 ≤ ∑ r : Fin p, (r.1 + 1) * f'' r := by
        have h1 := Finset.single_le_sum (f := fun r : Fin p ↦ (r.1 + 1) * f'' r)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₃)
        have h2 : 1 ≤ (i₃.1 + 1) * f'' i₃ := Nat.mul_pos (Nat.succ_pos i₃.1) hi₃
        omega
      let m : ℕ := (i₁.1 + 1) + (i₂.1 + 1)
      have hm2 : 2 ≤ m := by dsimp [m]; omega
      have hm_lt : m < k := by dsimp [m]; linarith
      obtain ⟨hc_mem, hc_prod⟩ := pair_partition_mem (i₁ := i₁) (i₂ := i₂)
        (by omega) (by omega) rfl
      have hpair_le : α i₁ * α i₂ ≤ arCoeff α m :=
        (hc_prod α ▸ le_arLowerBound_of_mem hp α hm2 hc_mem).trans (hm m hm2 hm_lt)
      by_cases hmp : m ≤ p
      · let iₘ : Fin p := ⟨m - 1, by omega⟩
        have hf''_le : ∀ r : Fin p, f'' r ≤ (a r).1 := fun r ↦ by
          dsimp [f'', f', f]
          by_cases h2 : r = i₂ <;> by_cases h1 : r = i₁
          · subst h1; subst h2; simp; omega
          · subst h2; simp [h1]
          · subst h1; simp [h2]
          · simp [h2, h1]
        have hsum_w : ∑ r : Fin p, (r.1 + 1) * f'' r + m = k := by dsimp [m]; linarith
        let b : Fin p → Fin (k + 1) := fun r ↦ ⟨f'' r + (if r = iₘ then 1 else 0), by
          have hle1 := Nat.le_mul_of_pos_left (f'' r) (by omega : 0 < r.1 + 1)
          have hle2 := Finset.single_le_sum (f := fun s : Fin p ↦ (s.1 + 1) * f'' s)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
          by_cases hr : r = iₘ
          · subst hr
            have hm_le : m * f'' iₘ ≤ ∑ s : Fin p, (s.1 + 1) * f'' s := by
              simpa [iₘ, show m - 1 + 1 = m by omega] using hle2
            have hf_le : f'' iₘ ≤ m * f'' iₘ := Nat.le_mul_of_pos_left _ (by omega)
            have hfk : f'' iₘ + m ≤ k := by linarith
            simp; omega
          · simp [hr]; omega⟩
        have hb_mem : b ∈ arPartitionSet p k := by
          rw [mem_arPartitionSet]
          refine ⟨fun r hr ↦ Fin.ext ?_, ?_⟩
          · have hri : r ≠ iₘ := fun heq ↦ by rw [heq] at hr; dsimp [iₘ] at hr; omega
            have har : (a r).1 = 0 := by simp [ha.1 r hr]
            have hf''r : f'' r = 0 := by have := hf''_le r; omega
            simp [b, hf''r, hri]
          · have hsp : (fun r : Fin p ↦ (r.1 + 1) * (b r).1) = fun r : Fin p ↦
                (r.1 + 1) * f'' r + if r = iₘ then m else 0 := by
              ext r; dsimp [b]; split_ifs with hr
              · subst hr; dsimp [iₘ]; rw [mul_add, mul_one, show m - 1 + 1 = m by omega]
              · simp
            rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ iₘ)]
            exact hsum_w
        have hsum_b : ∑ r : Fin p, (b r).1 = n - 1 := by
          have hsp : (fun r : Fin p ↦ (b r).1) =
              fun r : Fin p ↦ f'' r + if r = iₘ then 1 else 0 := funext fun _ ↦ rfl
          rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ iₘ)]
          omega
        have hprod_b : ∏ r : Fin p, α r ^ (b r).1 = α iₘ * ∏ r : Fin p, α r ^ f'' r := by
          have hsp : (fun r : Fin p ↦ α r ^ (b r).1) = fun r : Fin p ↦
              (if r = iₘ then α r else 1) * α r ^ f'' r := by
            ext r; dsimp [b]; split_ifs with hr
            · subst hr; rw [add_comm, pow_add, pow_one]
            · rw [add_zero, one_mul]
          rw [Finset.prod_congr rfl (fun r _ ↦ congrFun hsp r), Finset.prod_mul_distrib,
            Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ iₘ)]
        have hαm : arCoeff α m = α iₘ := by
          have hm1 : 1 ≤ m := by omega
          simpa [iₘ, Nat.sub_add_cancel hm1] using arCoeff_succ_lt α (i := m - 1) (by omega)
        have hle_b : ∏ r : Fin p, α r ^ (a r).1 ≤ ∏ r : Fin p, α r ^ (b r).1 := by
          rw [ha_prod, hprod_b]
          exact mul_le_mul_of_nonneg_right (hαm ▸ hpair_le)
            (Finset.prod_nonneg fun r _ ↦ pow_nonneg (hα r) _)
        exact hle_b.trans (ih (n - 1) (by omega) b hb_mem hsum_b)
      · have hprod0 : α i₁ * α i₂ = 0 := le_antisymm
          (hpair_le.trans_eq (arCoeff_of_gt α (not_le.mp hmp))) (mul_nonneg (hα i₁) (hα i₂))
        rw [ha_prod, hprod0, zero_mul]; exact pairArMax_nonneg hα k

private lemma gammaSeq_update_ar_pureAR_le_arLowerBound {p : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin 1 → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p} (hi : 1 ≤ i.1) :
    gammaSeq hp (Function.update α i 0) β (i.1 + 1) ≤
      arLowerBound hp α (Nat.succ_le_succ hi) := by
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ja hja; rw [mem_maxArmaIndexSet] at hja
  have hj0 : ja.1 = 0 := Fin.eq_zero ja.1
  rw [hj0, hc.beta_zero, one_mul]
  have hsum : ∑ r : Fin p, (r.1 + 1) * (ja.2 r).1 = i.1 + 1 := by simpa [hj0] using hja
  by_cases hai : (ja.2 i).1 = 0
  · have hpart : ja.2 ∈ arPartitionSet p (i.1 + 1) := by
      rw [mem_arPartitionSet]
      refine ⟨fun r hr ↦ Fin.ext ?_, hsum⟩
      rcases eq_or_lt_of_le hr with heq | hgt
      · have hri : r = i := Fin.ext (by omega)
        rw [hri, hai, Fin.val_zero]
      · by_contra hne0
        have h1 : 1 ≤ (ja.2 r).1 := Nat.pos_of_ne_zero hne0
        have h2 : i.1 + 2 ≤ (r.1 + 1) * (ja.2 r).1 := by nlinarith
        have h3 := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        omega
    have hprod_eq : ∏ r : Fin p, Function.update α i 0 r ^ (ja.2 r).1 =
        ∏ r : Fin p, α r ^ (ja.2 r).1 := Finset.prod_congr rfl fun r _ ↦ by
      by_cases hr : r = i
      · subst hr; simp [hai]
      · rw [Function.update_of_ne hr]
    rw [hprod_eq]; exact le_arLowerBound_of_mem hp α (Nat.succ_le_succ hi) hpart
  · have h0 : ∏ r : Fin p, Function.update α i 0 r ^ (ja.2 r).1 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_self, zero_pow hai])
    rw [h0]; exact arLowerBound_nonneg hp hc.alpha_nonneg (Nat.succ_le_succ hi)

private lemma arCoeff_fin_le_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) (i : Fin p) :
    α i ≤ gammaSeq hp α β (i.1 + 1) := by
  let a : Fin p → Fin (i.1 + 1 + 1) := fun r ↦ if r = i then 1 else 0
  have hsum : ∑ r : Fin p, (r.1 + 1) * (a r).1 = i.1 + 1 := by
    rw [Finset.sum_eq_single i]
    · simp [a]
    · intro r _ hr; simp [a, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprod : ∏ r : Fin p, α r ^ (a r).1 = α i := by
    rw [Finset.prod_eq_single i]
    · simp [a]
    · intro r _ hr; simp [a, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle := le_gammaSeq_of_mem hp α β
    (mem_maxArmaIndexSet.mpr (by simpa using hsum) : ((0 : Fin (q + 1)), a) ∈ _)
  dsimp only at hle; rwa [hc.beta_zero, one_mul, hprod] at hle

/-- Single-step form of Proposition 1 (`Sections/marginal.tex`) for pure `Max-AR(p)` (`q = 0`):
if `1 ≤ k.1`, `α_i` is identifiable for every `i < k`, and `pairArMax α (k.1 + 1) < α k`, then
`α k` is identifiable. -/
theorem isArCoeffIdentifiable_pureAR_step {p : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin 1 → ℝ}
    (hc : IsMaxArmaCoeffs hp α β) {k : Fin p} (hk : 1 ≤ k.1)
    (hprev : ∀ i : Fin p, i.1 < k.1 → IsArCoeffIdentifiable hp α β i)
    (hpair : pairArMax α (k.1 + 1) < α k) :
    IsArCoeffIdentifiable hp α β k := by
  rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc k]
  refine ⟨k.1 + 1, ?_⟩
  have hlt_prev : ∀ (m : ℕ) (hm2 : 2 ≤ m), m < k.1 + 1 →
      arLowerBound hp α hm2 ≤ arCoeff α m := by
    intro m hm2 hmk
    let i : Fin p := ⟨m - 1, by omega⟩
    have hi1 : 1 ≤ i.1 := by dsimp [i]; omega
    have hlb := arLowerBound_lt_of_isArCoeffIdentifiable hc hi1 (hprev i (by dsimp [i]; omega))
    have heq_lb : arLowerBound hp α hm2 = arLowerBound hp α (Nat.succ_le_succ hi1) := by
      congr 1; dsimp [i]; omega
    have hm1 : 1 ≤ m := by omega
    have hcoeff : arCoeff α m = α i := by
      simpa [i, Nat.sub_add_cancel hm1] using arCoeff_succ_lt α (i := m - 1) (by omega)
    exact (heq_lb ▸ hlb).le.trans_eq hcoeff.symm
  have heq_lb : arLowerBound hp α (Nat.succ_le_succ hk) = pairArMax α (k.1 + 1) :=
    arLowerBound_eq_pairArMax_of_forall_lt hp hc.alpha_nonneg (Nat.succ_le_succ hk) hlt_prev
  exact ((gammaSeq_update_ar_pureAR_le_arLowerBound hc hk).trans_eq heq_lb |>.trans_lt
    hpair).trans_le (arCoeff_fin_le_gammaSeq hc k)

/-- Pure `Max-AR(p)` (`q = 0`) identifiability for `i ≥ 1`: if `pairArMax α k < arCoeff α k`
for all `k ∈ Finset.Icc 2 p`, then every `α_i` with `1 ≤ i.1` is identifiable. -/
theorem isArCoeffIdentifiable_pureAR_of_ge_one_of_pair_bounds {p : ℕ} {hp : 1 ≤ p}
    {α : Fin p → ℝ} {β : Fin 1 → ℝ} (hc : IsMaxArmaCoeffs hp α β)
    (hpair : ∀ k ∈ Finset.Icc 2 p, pairArMax α k < arCoeff α k) :
    ∀ i : Fin p, 1 ≤ i.1 → IsArCoeffIdentifiable hp α β i := by
  have har_eq : ∀ (k : ℕ) (hk : 2 ≤ k), k ≤ p → arLowerBound hp α hk = pairArMax α k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hkp
      refine arLowerBound_eq_pairArMax_of_forall_lt hp hc.alpha_nonneg hk fun m hm2 hmk ↦ ?_
      rw [ih m hmk hm2 (hmk.le.trans hkp)]
      exact (hpair m (Finset.mem_Icc.mpr ⟨hm2, hmk.le.trans hkp⟩)).le
  intro i hi
  rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc i]
  refine ⟨i.1 + 1, ?_⟩
  have hlb_lt : arLowerBound hp α (Nat.succ_le_succ hi) < α i := by
    rw [har_eq (i.1 + 1) (Nat.succ_le_succ hi) i.2]
    simpa [arCoeff_fin_succ] using hpair (i.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_le_succ hi, i.2⟩)
  exact ((gammaSeq_update_ar_pureAR_le_arLowerBound hc hi).trans_lt hlb_lt).trans_le
    (arCoeff_fin_le_gammaSeq hc i)

/-- Proposition 1 (`Sections/marginal.tex`, `Sections/proofs.tex`) for pure stationary
`Max-AR(p)` (`q = 0`) processes with `0 < α_1`. -/
theorem isArCoeffIdentifiable_pureAR_of_pair_bounds {p : ℕ} {hp : 1 ≤ p}
    {α : Fin p → ℝ} {β : Fin 1 → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β)
    (hα0 : 0 < α ⟨0, hp⟩) (hpair : ∀ k ∈ Finset.Icc 2 p, pairArMax α k < arCoeff α k) :
    ∀ i : Fin p, IsArCoeffIdentifiable hp α β i := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  intro i
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · have hi_eq : i = ⟨0, hp⟩ := Fin.ext hi0; subst hi_eq
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc ⟨0, hp⟩]; refine ⟨1, ?_⟩
    let α' := Function.update α ⟨0, hp⟩ 0
    have hgam' : gammaSeq hp α' β 1 = 0 := by
      refine le_antisymm ?_ (gammaSeq_nonneg_of_nonneg hp
        (fun k ↦ by
          by_cases hk : k = ⟨0, hp⟩ <;> [simp [α', hk]; simp [α', hk, hc.alpha_nonneg k]])
        hc.beta_nonneg 1)
      rw [gammaSeq_def, Finset.sup'_le_iff]; intro ja hja; rw [mem_maxArmaIndexSet] at hja
      have hj0 : ja.1 = 0 := Fin.eq_zero ja.1
      have hsum : ∑ r : Fin p, (r.1 + 1) * (ja.2 r).1 = 1 := by simpa [hj0] using hja
      have hother : ∀ r : Fin p, r ≠ ⟨0, hp⟩ → (ja.2 r).1 = 0 := fun r hr ↦ by
        have hr1 : 2 ≤ r.1 + 1 := by have : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0); omega
        have hle := Finset.single_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        nlinarith
      have ha0 : (ja.2 ⟨0, hp⟩).1 = 1 := by
        have hsp := Finset.sum_eq_single ⟨0, hp⟩ (f := fun r : Fin p ↦ (r.1 + 1) * (ja.2 r).1)
          (fun r _ hr ↦ by simp [hother r hr]) (fun h ↦ absurd (Finset.mem_univ _) h)
        simp only [zero_add, one_mul] at hsp; omega
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hp⟩) (by simp [α', ha0]), mul_zero]
    have hgam : α ⟨0, hp⟩ ≤ gammaSeq hp α β 1 := by
      let a : Fin p → Fin 2 := fun r ↦ if r = ⟨0, hp⟩ then 1 else 0
      have hsum : ∑ r : Fin p, (r.1 + 1) * (a r).1 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hp⟩]
        · simp [a]
        · intro r _ hr; simp [a, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hprod : ∏ r : Fin p, α r ^ (a r).1 = α ⟨0, hp⟩ := by
        rw [Finset.prod_eq_single ⟨0, hp⟩]
        · simp [a]
        · intro r _ hr; simp [a, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hle := le_gammaSeq_of_mem hp α β
        (mem_maxArmaIndexSet.mpr (by simpa using hsum) : ((0 : Fin 1), a) ∈ _)
      dsimp only at hle; rwa [hc.beta_zero, one_mul, hprod] at hle
    exact hgam'.symm ▸ hα0.trans_le hgam
  · exact isArCoeffIdentifiable_pureAR_of_ge_one_of_pair_bounds hc hpair i hi_pos

/-- Counterexample refuting Proposition 1 when `q ≥ 1`: for `p = 3, q = 2`,
`α = ![0.5, 0.3, 0.8]`, `β = ![1, 0.1, 0.9]`, stationarity holds, `pairArMax α k < arCoeff α k`
for ALL `k ∈ Finset.Icc 2 3` (and `α_1, α_3` are identifiable), yet `α_2 = 0.3` is not. -/
theorem counterexample_prop1_ma :
    let α : Fin 3 → ℝ := ![0.5, 0.3, 0.8]
    let β : Fin 3 → ℝ := ![1, 0.1, 0.9]
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) α β ∧
      IsArCoeffIdentifiable (by omega : 1 ≤ 3) α β 0 ∧
      IsArCoeffIdentifiable (by omega : 1 ≤ 3) α β 2 ∧
      (∀ k ∈ Finset.Icc 2 3, pairArMax α k < arCoeff α k) ∧
      ¬ IsArCoeffIdentifiable (by omega : 1 ≤ 3) α β 1 := by
  intro α β
  have hc : IsMaxArmaCoeffs (by omega : 1 ≤ 3) α β :=
    (isMaxArmaCoeffs_iff _ _ _).mpr ⟨fun i ↦ by fin_cases i <;> norm_num [α],
      by norm_num [α], by norm_num [β], fun j ↦ by fin_cases j <;> norm_num [β], by norm_num [β]⟩
  have hstat : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 3) α β :=
    (isStationaryMaxArmaCoeffs_iff _ _ _).mpr ⟨hc, fun i ↦ by fin_cases i <;> norm_num [α]⟩
  have hid0 : IsArCoeffIdentifiable (by omega : 1 ≤ 3) α β 0 := by
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 0]; refine ⟨1, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update α 0 0) β 1 < 0.5 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]
      rintro ⟨j, a⟩ hja; rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja
      dsimp only at hja ⊢; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hja
      fin_cases j
      · have ha0 : (a 0).1 = 1 := by simp at hja; omega
        rw [Fin.prod_univ_three, ha0, Function.update_self]; norm_num
      · have ha0 : (a 0).1 = 0 := by simp at hja; omega
        have ha1 : (a 1).1 = 0 := by simp at hja; omega
        have ha2 : (a 2).1 = 0 := by simp at hja; omega
        rw [Fin.prod_univ_three, ha0, ha1, ha2]; norm_num [β]
      · exfalso; simp at hja; omega
    let a : Fin 3 → Fin 2 := ![1, 0, 0]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) α β
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((0 : Fin 3), a) ∈ _)
    have hval : β 0 * ∏ k : Fin 3, α k ^ (a k).1 = 0.5 := by
      rw [Fin.prod_univ_three]; norm_num [α, β, a]
    dsimp only at hle; linarith
  have hid2 : IsArCoeffIdentifiable (by omega : 1 ≤ 3) α β 2 := by
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc 2]; refine ⟨3, ?_⟩
    have hlt : gammaSeq (by omega : 1 ≤ 3) (Function.update α 2 0) β 3 < 0.8 := by
      rw [gammaSeq_def, Finset.sup'_lt_iff]
      rintro ⟨j, a⟩ hja; rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja; dsimp only at hja ⊢
      by_cases ha2 : (a 2).1 = 0
      · have h0_le : Function.update α 2 0 0 ^ (a 0).1 ≤ 1 := by
          rw [Function.update_of_ne (by decide)]
          exact pow_le_one₀ (by norm_num [α]) (by norm_num [α])
        have h1_le : Function.update α 2 0 1 ^ (a 1).1 ≤ 1 := by
          rw [Function.update_of_ne (by decide)]
          exact pow_le_one₀ (by norm_num [α]) (by norm_num [α])
        have h1_nn : 0 ≤ Function.update α 2 0 1 ^ (a 1).1 :=
          pow_nonneg (by rw [Function.update_of_ne (by decide)]; norm_num [α]) _
        fin_cases j <;> dsimp only
        · have ha0_ge1 : 1 ≤ (a 0).1 := by simp at hja; omega
          have h0 : Function.update α 2 0 0 ^ (a 0).1 ≤ 0.5 := by
            rw [Function.update_of_ne (by decide)]
            calc α 0 ^ (a 0).1 ≤ α 0 ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num [α]) (by norm_num [α]) ha0_ge1
              _ = 0.5 := by norm_num [α]
          have hb0 : β ⟨0, by omega⟩ = 1 := by norm_num [β]
          rw [Fin.prod_univ_three, ha2, pow_zero, mul_one, hb0, one_mul]
          nlinarith
        · have hb1 : β ⟨1, by omega⟩ = 0.1 := by norm_num [β]
          rw [Fin.prod_univ_three, ha2, pow_zero, mul_one, hb1]
          nlinarith
        · have ha0 : (a 0).1 = 1 := by simp at hja; omega
          have ha1 : (a 1).1 = 0 := by simp at hja; omega
          rw [Fin.prod_univ_three, ha0, ha1, ha2]; norm_num [Function.update, α, β]
      · rw [Fin.prod_univ_three, Function.update_self, zero_pow ha2]; norm_num
    let a : Fin 3 → Fin 4 := ![0, 0, 1]
    have hle := le_gammaSeq_of_mem (by omega : 1 ≤ 3) α β
      (mem_maxArmaIndexSet.mpr (by simp [Fin.sum_univ_three, a]) : ((0 : Fin 3), a) ∈ _)
    have hval : β 0 * ∏ k : Fin 3, α k ^ (a k).1 = 0.8 := by
      rw [Fin.prod_univ_three]; norm_num [α, β, a]
    dsimp only at hle; linarith
  have hpair : ∀ k ∈ Finset.Icc 2 3, pairArMax α k < arCoeff α k := by
    intro k hk; obtain ⟨hk2, hk3⟩ := Finset.mem_Icc.mp hk; interval_cases k
    · have hp2 : pairArMax α 2 ≤ 0.25 := (pairArMax_le_iff α (by omega)).mpr fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; interval_cases j; norm_num [arCoeff_def, α]
      rw [arCoeff_def]; norm_num [α] at hp2 ⊢; linarith
    · have hp3 : pairArMax α 3 ≤ 0.15 := (pairArMax_le_iff α (by omega)).mpr fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; interval_cases j; norm_num [arCoeff_def, α]
      rw [arCoeff_def]; norm_num [α] at hp3 ⊢; linarith
  have hnot1 : ¬ IsArCoeffIdentifiable (by omega : 1 ≤ 3) α β 1 := by
    rw [isArCoeffIdentifiable_iff_exists_gammaSeq_ne hc 1]; push Not
    intro τ; let α' := Function.update α 1 0
    refine le_antisymm (gammaSeq_update_ar_le hc 1 τ) ?_
    rw [gammaSeq_def, Finset.sup'_le_iff]
    suffices hred : ∀ m : ℕ, ∀ ja : Fin 3 × (Fin 3 → Fin (τ + 1)),
        ja ∈ maxArmaIndexSet 3 2 τ → (ja.2 1).1 = m →
        β ja.1 * ∏ k : Fin 3, α k ^ (ja.2 k).1 ≤ gammaSeq (by omega : 1 ≤ 3) α' β τ from
      fun ja hja ↦ hred (ja.2 1).1 ja hja rfl
    intro m; induction m with
    | zero =>
      intro ja hja hm0
      have hprod : ∏ k : Fin 3, α k ^ (ja.2 k).1 = ∏ k : Fin 3, α' k ^ (ja.2 k).1 :=
        Finset.prod_congr rfl fun k _ ↦ by
          by_cases hk : k = 1
          · subst hk; simp [hm0]
          · exact congrArg (· ^ _) (Function.update_of_ne hk 0 α).symm
      rw [hprod]; exact le_gammaSeq_of_mem (by omega : 1 ≤ 3) α' β hja
    | succ m ih =>
      rintro ⟨j, a⟩ hja hm; rw [mem_maxArmaIndexSet, Fin.sum_univ_three] at hja
      dsimp only at hja hm ⊢
      have hp_nn : ∀ c : ℕ, 0 ≤ α 0 ^ (a 0).1 * α 1 ^ c * α 2 ^ (a 2).1 := fun c ↦
        mul_nonneg
          (mul_nonneg (pow_nonneg (hc.alpha_nonneg 0) _) (pow_nonneg (hc.alpha_nonneg 1) _))
          (pow_nonneg (hc.alpha_nonneg 2) _)
      fin_cases j
      · let b : Fin 3 → Fin (τ + 1) := ![a 0, ⟨(a 1).1 - 1, by omega⟩, a 2]
        have hmem : ((2 : Fin 3), b) ∈ maxArmaIndexSet 3 2 τ := by
          rw [mem_maxArmaIndexSet, Fin.sum_univ_three]; simp only [Fin.val_zero, zero_add] at hja
          dsimp [b]; omega
        have hle : β 0 * ∏ k : Fin 3, α k ^ (a k).1 ≤ β 2 * ∏ k : Fin 3, α k ^ (b k).1 := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three,
            show (a 1).1 = (b 1).1 + 1 by dsimp [b]; omega, pow_succ]
          have hb0 : b 0 = a 0 := rfl; have hb2 : b 2 = a 2 := rfl; rw [hb0, hb2]
          have hcoef : β 0 * α 1 ≤ β 2 := by norm_num [α, β]
          calc β 0 * (α 0 ^ (a 0).1 * (α 1 ^ (b 1).1 * α 1) * α 2 ^ (a 2).1)
              = (β 0 * α 1) * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * α 2 ^ (a 2).1) := by ring
            _ ≤ β 2 * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * α 2 ^ (a 2).1) :=
                mul_le_mul_of_nonneg_right hcoef (hp_nn _)
        exact hle.trans (ih ((2 : Fin 3), b) hmem (by dsimp [b]; omega))
      · let b : Fin 3 → Fin (τ + 1) :=
          ![a 0, ⟨(a 1).1 - 1, by omega⟩, ⟨(a 2).1 + 1, by simp at hja; omega⟩]
        have hmem : ((0 : Fin 3), b) ∈ maxArmaIndexSet 3 2 τ := by
          rw [mem_maxArmaIndexSet, Fin.sum_univ_three]; simp only [Fin.val_one] at hja
          dsimp [b]; omega
        have hle : β 1 * ∏ k : Fin 3, α k ^ (a k).1 ≤ β 0 * ∏ k : Fin 3, α k ^ (b k).1 := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three,
            show (a 1).1 = (b 1).1 + 1 by dsimp [b]; omega, pow_succ]
          have hb0 : b 0 = a 0 := rfl; have hb2 : (b 2).1 = (a 2).1 + 1 := rfl
          rw [hb0, hb2, pow_succ]
          have hcoef : β 1 * α 1 ≤ β 0 * α 2 := by norm_num [α, β]
          calc β 1 * (α 0 ^ (a 0).1 * (α 1 ^ (b 1).1 * α 1) * α 2 ^ (a 2).1)
              = (β 1 * α 1) * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * α 2 ^ (a 2).1) := by ring
            _ ≤ (β 0 * α 2) * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * α 2 ^ (a 2).1) :=
                mul_le_mul_of_nonneg_right hcoef (hp_nn _)
            _ = β 0 * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * (α 2 ^ (a 2).1 * α 2)) := by ring
        exact hle.trans (ih ((0 : Fin 3), b) hmem (by dsimp [b]; omega))
      · let b : Fin 3 → Fin (τ + 1) :=
          ![⟨(a 0).1 + 1, by simp at hja; omega⟩, ⟨(a 1).1 - 1, by omega⟩,
            ⟨(a 2).1 + 1, by simp at hja; omega⟩]
        have hmem : ((0 : Fin 3), b) ∈ maxArmaIndexSet 3 2 τ := by
          rw [mem_maxArmaIndexSet, Fin.sum_univ_three]; simp only [Fin.val_two] at hja
          dsimp [b]; omega
        have hle : β 2 * ∏ k : Fin 3, α k ^ (a k).1 ≤ β 0 * ∏ k : Fin 3, α k ^ (b k).1 := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three,
            show (a 1).1 = (b 1).1 + 1 by dsimp [b]; omega, pow_succ]
          have hb0 : (b 0).1 = (a 0).1 + 1 := rfl; have hb2 : (b 2).1 = (a 2).1 + 1 := rfl
          rw [hb0, hb2, pow_succ, pow_succ]
          have hcoef : β 2 * α 1 ≤ β 0 * α 0 * α 2 := by norm_num [α, β]
          calc β 2 * (α 0 ^ (a 0).1 * (α 1 ^ (b 1).1 * α 1) * α 2 ^ (a 2).1)
              = (β 2 * α 1) * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * α 2 ^ (a 2).1) := by ring
            _ ≤ (β 0 * α 0 * α 2) * (α 0 ^ (a 0).1 * α 1 ^ (b 1).1 * α 2 ^ (a 2).1) :=
                mul_le_mul_of_nonneg_right hcoef (hp_nn _)
            _ = β 0 * ((α 0 ^ (a 0).1 * α 0) * α 1 ^ (b 1).1 * (α 2 ^ (a 2).1 * α 2)) := by ring
        exact hle.trans (ih ((0 : Fin 3), b) hmem (by dsimp [b]; omega))
  exact ⟨hstat, hid0, hid2, hpair, hnot1⟩

end Proposition1

/-! ### 4. Remarks 3 and 4 -/

section Remarks3And4

/-- Remark 3 (`Sections/marginal.tex`): if `α_i ≤ α_1^i` (`1 ≤ i.1`), then `α_i` is not
identifiable. -/
theorem not_isArCoeffIdentifiable_of_le_pow {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p} (hi : 1 ≤ i.1)
    (hle : α i ≤ α ⟨0, hp⟩ ^ (i.1 + 1)) :
    ¬ IsArCoeffIdentifiable hp α β i := by
  let k : ℕ := i.1 + 1
  have hk : 2 ≤ k := Nat.succ_le_succ hi
  let a : Fin p → Fin (k + 1) := fun r ↦ if r.1 = 0 then ⟨k, Nat.lt_succ_self k⟩ else 0
  have ha : a ∈ arPartitionSet p k := by
    rw [mem_arPartitionSet]
    refine ⟨fun r hr ↦ Fin.ext (by dsimp [a]; split_ifs <;> [omega; rfl]), ?_⟩
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · simp [a]
    · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
      dsimp [a]; split_ifs <;> [contradiction; simp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprod : ∏ r : Fin p, α r ^ (a r).1 = α ⟨0, hp⟩ ^ (i.1 + 1) := by
    rw [Finset.prod_eq_single ⟨0, hp⟩]
    · simp [a, k]
    · intro r _ hr; have hr0 : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
      dsimp [a]; split_ifs <;> [contradiction; simp]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact not_isArCoeffIdentifiable_of_le_arLowerBound hc hi
    (hle.trans (hprod ▸ le_arLowerBound_of_mem hp α hk ha))

/-- Counterexample refuting the `≤` relaxation of Proposition 1 (`Sections/proofs.tex` L7, L52):
for pure stationary `Max-AR(2)` (`q = 0`) with `α = ![0.5, 0.25]`, `0 < α_1` and
`pairArMax α 2 = 0.25 ≤ arCoeff α 2`, yet `α_2` is not identifiable. -/
theorem counterexample_prop1_proof_le :
    let α : Fin 2 → ℝ := ![0.5, 0.25]; let β : Fin 1 → ℝ := ![1]
    IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β ∧ 0 < α ⟨0, by omega⟩ ∧
      (∀ k ∈ Finset.Icc 2 2, pairArMax α k ≤ arCoeff α k) ∧
      ¬ IsArCoeffIdentifiable (by omega : 1 ≤ 2) α β 1 := by
  intro α β
  have hc : IsMaxArmaCoeffs (by omega : 1 ≤ 2) α β := (isMaxArmaCoeffs_iff _ _ _).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [α], by norm_num [α], by norm_num [β],
      fun j ↦ by fin_cases j; norm_num [β], by norm_num [β]⟩
  have hstat : IsStationaryMaxArmaCoeffs (by omega : 1 ≤ 2) α β :=
    (isStationaryMaxArmaCoeffs_iff _ _ _).mpr ⟨hc, fun i ↦ by fin_cases i <;> norm_num [α]⟩
  have hpair : ∀ k ∈ Finset.Icc 2 2, pairArMax α k ≤ arCoeff α k := fun k hk ↦ by
    have hk2 : k = 2 := by have := Finset.mem_Icc.mp hk; omega
    subst hk2; rw [pairArMax_le_iff α (le_refl 2)]
    intro j hj; have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
    subst hj1; norm_num [arCoeff_def, α]
  exact ⟨hstat, by norm_num [α], hpair,
    not_isArCoeffIdentifiable_of_le_pow hc (le_refl 1) (by norm_num [α])⟩

/-- Remark 4 (`Sections/marginal.tex`), first part: when `3 ≤ p` and `α_1 = 0`, the lower
bounds at lags `2` and `3` both vanish. -/
theorem arLowerBound_zero_fst_and_pos_snd_thd {p q : ℕ} (hp3 : 3 ≤ p) {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs (by omega : 1 ≤ p) α β)
    (hα0 : α ⟨0, by omega⟩ = 0)
    (hα1 : 0 < α ⟨1, by omega⟩) (hα2 : 0 < α ⟨2, by omega⟩) :
    arLowerBound (by omega : 1 ≤ p) α (le_refl 2) = 0 ∧
      arLowerBound (by omega : 1 ≤ p) α (by omega : 2 ≤ 3) = 0 ∧
      arLowerBound (by omega : 1 ≤ p) α (le_refl 2) < α ⟨1, by omega⟩ ∧
      arLowerBound (by omega : 1 ≤ p) α (by omega : 2 ≤ 3) < α ⟨2, by omega⟩ := by
  have hp : 1 ≤ p := by omega
  let i₀ : Fin p := ⟨0, hp⟩; let i₁ : Fin p := ⟨1, by omega⟩
  have hlb2 : arLowerBound hp α (le_refl 2) = 0 := by
    refine le_antisymm ?_ (arLowerBound_nonneg hp hc.alpha_nonneg (le_refl 2))
    rw [arLowerBound_def, Finset.sup'_le_iff]; intro a ha; rw [mem_arPartitionSet] at ha
    have ha_other : ∀ r : Fin p, r ≠ i₀ → (a r).1 = 0 := fun r hr ↦ by
      have : 2 ≤ r.1 + 1 := by have : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0); omega
      simp [ha.1 r this]
    have ha0 : (a i₀).1 = 2 := by
      have hsp := Finset.sum_eq_single i₀ (f := fun r : Fin p ↦ (r.1 + 1) * (a r).1)
        (fun r _ hr ↦ by simp [ha_other r hr]) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hi₀ : i₀.1 = 0 := rfl; rw [hi₀, zero_add, one_mul] at hsp; omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hα0, ha0]; norm_num)]
  have hlb3 : arLowerBound hp α (by omega : 2 ≤ 3) = 0 := by
    refine le_antisymm ?_ (arLowerBound_nonneg hp hc.alpha_nonneg (by omega : 2 ≤ 3))
    rw [arLowerBound_def, Finset.sup'_le_iff]; intro a ha; rw [mem_arPartitionSet] at ha
    have hne01 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr
      ⟨fun h ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega, Finset.mem_univ i₁⟩
    have hsp1 := Finset.add_sum_erase Finset.univ (fun r : Fin p ↦ (r.1 + 1) * (a r).1)
      (Finset.mem_univ i₀)
    have hsp2 := Finset.add_sum_erase (Finset.univ.erase i₀)
      (fun r : Fin p ↦ (r.1 + 1) * (a r).1) hne01
    have hrem : ∑ r ∈ (Finset.univ.erase i₀).erase i₁, (r.1 + 1) * (a r).1 = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr2 := Finset.mem_erase.mp hr; have hr1 := Finset.mem_erase.mp hr2.2
        have h0 : r.1 ≠ 0 := fun h ↦ hr1.1 (Fin.ext h)
        have h1 : r.1 ≠ 1 := fun h ↦ hr2.1 (Fin.ext h)
        simp [ha.1 r (by omega)]
    have hsum3 : (a i₀).1 + 2 * (a i₁).1 = 3 := by
      have hi₀ : i₀.1 = 0 := rfl; have hi₁ : i₁.1 = 1 := rfl
      rw [hrem, add_zero] at hsp2; rw [← hsp2] at hsp1
      rw [hi₀, hi₁, zero_add, one_mul] at hsp1; omega
    have ha0_ne : (a i₀).1 ≠ 0 := by omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hα0, zero_pow ha0_ne])]
  exact ⟨hlb2, hlb3, hlb2.symm ▸ hα1, hlb3.symm ▸ hα2⟩

/-- When `α_1 = 0` and `4 ≤ k`, `pairArMax α k` drops `j = 1` and restricts to
`j ∈ Finset.Icc 2 (k / 2)`. -/
theorem pairArMax_eq_sup'_Icc_two_of_alpha_fst_zero {p : ℕ} (hp : 1 ≤ p) {α : Fin p → ℝ}
    (hα : ∀ i : Fin p, 0 ≤ α i) (hα0 : α ⟨0, hp⟩ = 0) {k : ℕ} (hk : 4 ≤ k) :
    pairArMax α k =
      (Finset.Icc 2 (k / 2)).sup'
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le (by norm_num)).mpr hk⟩⟩
        (fun j ↦ arCoeff α j * arCoeff α (k - j)) := by
  have hk2 : 2 ≤ k := by omega
  refine le_antisymm ?_ ?_
  · rw [pairArMax_le_iff α hk2]; intro j hj; rw [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hj2
    · rw [arCoeff_succ_lt α hp, hα0, zero_mul]
      have ha_nn : ∀ m : ℕ, 0 ≤ arCoeff α m := fun m ↦ by
        rw [arCoeff_def]; split_ifs <;> [exact hα _; exact le_rfl]
      exact (mul_nonneg (ha_nn 2) (ha_nn (k - 2))).trans
        (Finset.le_sup' (f := fun m ↦ arCoeff α m * arCoeff α (k - m))
          (Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le (by norm_num)).mpr hk⟩))
    · exact Finset.le_sup' (f := fun m ↦ arCoeff α m * arCoeff α (k - m))
        (Finset.mem_Icc.mpr ⟨hj2, hj.2⟩)
  · refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact le_pairArMax_of_mem α hk2 (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)

/-- Remark 4 (`Sections/marginal.tex`), second part: when `3 ≤ p`, `α_1 = 0`, `0 < α_2`,
`0 < α_3`, and `max_{2 ≤ j ≤ ⌊k/2⌋} α_j α_{k-j} < α_k` for `4 ≤ k ≤ p`, `arLowerBound` matches
the restricted pairwise maximum for all `4 ≤ k ≤ p`. -/
theorem arLowerBound_eq_pairArMax_of_alpha_fst_zero {p q : ℕ} (hp3 : 3 ≤ p) {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs (by omega : 1 ≤ p) α β)
    (hα0 : α ⟨0, by omega⟩ = 0)
    (hα1 : 0 < α ⟨1, by omega⟩) (hα2 : 0 < α ⟨2, by omega⟩)
    (hpair4 : ∀ (k : ℕ) (hk4 : 4 ≤ k), k ≤ p →
      (Finset.Icc 2 (k / 2)).sup'
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le (by norm_num)).mpr hk4⟩⟩
        (fun j ↦ arCoeff α j * arCoeff α (k - j)) < arCoeff α k) :
    (∀ k ∈ Finset.Icc 2 p, pairArMax α k < arCoeff α k) ∧
      (∀ (k : ℕ) (hk4 : 4 ≤ k), k ≤ p →
        arLowerBound (by omega : 1 ≤ p) α (by omega : 2 ≤ k) =
          (Finset.Icc 2 (k / 2)).sup'
            ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le (by norm_num)).mpr hk4⟩⟩
            (fun j ↦ arCoeff α j * arCoeff α (k - j))) := by
  have hp : 1 ≤ p := by omega
  have hpair_all : ∀ k ∈ Finset.Icc 2 p, pairArMax α k < arCoeff α k := by
    intro k hk; obtain ⟨hk2, hkp⟩ := Finset.mem_Icc.mp hk
    rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have hp_le0 : pairArMax α k ≤ 0 := (pairArMax_le_iff α hk2).mpr fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        have hjeq : j = 1 := by omega
        rw [hjeq, arCoeff_succ_lt α hp, hα0, zero_mul]
      interval_cases k
      · exact hp_le0.trans_lt (by simpa using (arCoeff_succ_lt α (i := 1) (by omega)).symm ▸ hα1)
      · exact hp_le0.trans_lt (by simpa using (arCoeff_succ_lt α (i := 2) (by omega)).symm ▸ hα2)
    · rw [pairArMax_eq_sup'_Icc_two_of_alpha_fst_zero hp hc.alpha_nonneg hα0 hk4]
      exact hpair4 k hk4 hkp
  have har_all : ∀ (k : ℕ) (hk : 2 ≤ k), k ≤ p → arLowerBound hp α hk = pairArMax α k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hkp
      refine arLowerBound_eq_pairArMax_of_forall_lt hp hc.alpha_nonneg hk fun m hm2 hmk ↦ ?_
      rw [ih m hmk hm2 (hmk.le.trans hkp)]
      exact (hpair_all m (Finset.mem_Icc.mpr ⟨hm2, hmk.le.trans hkp⟩)).le
  refine ⟨hpair_all, fun k hk4 hkp ↦ ?_⟩
  rw [har_all k (by omega) hkp,
    pairArMax_eq_sup'_Icc_two_of_alpha_fst_zero hp hc.alpha_nonneg hα0 hk4]

/-- Pure `Max-AR(p)` (`q = 0`) identifiability under Remark 4's hypothesis (`α_1 = 0`, `3 ≤ p`):
`α_1` is not identifiable, whereas `α_2, ..., α_p` are all identifiable. -/
theorem isArCoeffIdentifiable_pureAR_of_alpha_fst_zero {p : ℕ} (hp3 : 3 ≤ p) {α : Fin p → ℝ}
    {β : Fin 1 → ℝ} (hc : IsMaxArmaCoeffs (by omega : 1 ≤ p) α β)
    (hα0 : α ⟨0, by omega⟩ = 0)
    (hα1 : 0 < α ⟨1, by omega⟩) (hα2 : 0 < α ⟨2, by omega⟩)
    (hpair4 : ∀ (k : ℕ) (hk4 : 4 ≤ k), k ≤ p →
      (Finset.Icc 2 (k / 2)).sup'
        ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le (by norm_num)).mpr hk4⟩⟩
        (fun j ↦ arCoeff α j * arCoeff α (k - j)) < arCoeff α k) :
    ¬ IsArCoeffIdentifiable (by omega : 1 ≤ p) α β ⟨0, by omega⟩ ∧
      ∀ i : Fin p, 1 ≤ i.1 → IsArCoeffIdentifiable (by omega : 1 ≤ p) α β i :=
  ⟨not_isArCoeffIdentifiable_of_eq_zero (by omega) α β hα0,
    isArCoeffIdentifiable_pureAR_of_ge_one_of_pair_bounds hc
      (arLowerBound_eq_pairArMax_of_alpha_fst_zero hp3 hc hα0 hα1 hα2 hpair4).1⟩

end Remarks3And4

end Papers.arxiv_2403_16590
