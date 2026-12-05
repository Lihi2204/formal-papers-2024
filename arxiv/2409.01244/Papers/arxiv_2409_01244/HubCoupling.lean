module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Bakrani, Narcicegi Kiran, Deniz
   Eroglu, Tiago Pereira, "Cycle-Star Motifs: Network Response to Link Modifications",
   arXiv:2409.01244 (v1), https://arxiv.org/abs/2409.01244, DOI:
   https://doi.org/10.1007/s00332-024-10034-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2409_01244.SecularEquation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Hub and Multiple Star-to-Cycle Coupling (Models I and II)
Formalization of Def. 8, Prop. 2 (repaired), Lemma 19 (and Remark 13), Theorems B & A, critical
cycle sizes `n_c`, `n_c^*` with asymptotics, and §§2.2–2.3 / App. A Lorenz/Rössler regimes
(`arXiv:2409.01244v1`, §§1.1.2, 2, 5.3, App. A), under standard Lean axioms. Source notes: Prop. 2
(1227–1229) omits `l = 0` (`α_0 = 0`, mult. `1 ≠ 2` in `L_G`, `proposition2_errata_l_zero`) and
`6 ∣ n` (`α_{n/3} = 1`, mult. `m` in `L_G`, `m - 1` in `L_{G_p}`, `proposition2_errata_alpha_eq_one`
and `proposition2_repaired`). -/

@[expose] public section
namespace Papers.arxiv_2409_01244
open Finset Matrix Polynomial Real
open scoped Topology

private noncomputable abbrev rP (n m : ℕ) (d : Fin m → ℝ) := reducedCharpoly n m (unitCutset n) d
private noncomputable abbrev P2u (n m : ℕ) (d : Fin m → ℝ) (_hm : 4 ≤ m) :=
  secularP2 n m (unitCutset n) (d ⟨0, by omega⟩) (modSum d)
private lemma unitCutset_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cutsetSum (unitCutset n) :=
  (cutsetSum_unitCutset hn).symm ▸ zero_lt_one
private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num
private lemma neg_one_pow_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) = -1 := by
  rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
private lemma alpha_lt_of_lt {n a b : ℕ} (hn : 3 ≤ n) (hab : a < b) (hb : b ≤ n) :
    alpha n a < alpha n b := (alpha_strictMonoOn (by omega : n ≠ 0)) (by dsimp; omega) hb hab
private lemma alpha_le_of_le {n a b : ℕ} (hn : 3 ≤ n) (hab : a ≤ b) (hb : b ≤ n) : alpha n a ≤
    alpha n b := (alpha_strictMonoOn (by omega : n ≠ 0)).monotoneOn (by dsimp; omega) hb hab
private lemma modSum_pos_of_ne {m : ℕ} {v : Fin m → ℝ} (hnn : ∀ j, 0 ≤ v j) (hne : v ≠ 0) :
    0 < modSum v :=
  lt_of_le_of_ne (sum_nonneg fun j _ ↦ hnn j) (Ne.symm (mt (modSum_eq_zero_iff hnn).mp hne))
private lemma modSum_sub_delta0_mul_betaMinus_pos {m : ℕ} (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) : 0 < modSum d - d ⟨0, by omega⟩ * betaMinus m 1 :=
  have hd0 : d ⟨0, by omega⟩ ≤ modSum d := single_le_sum (fun j _ ↦ hnn j) (mem_univ _)
  (eq_or_lt_of_le (hnn ⟨0, by omega⟩)).elim (fun h0 ↦ by rw [← h0]; simpa using hpos)
    (fun h0 ↦ by nlinarith [betaMinus_lt_one hm zero_le_one])
private lemma charpoly_modelII_eq_mul {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) :
    (modelIIModifiedLaplacian n m d).charpoly = (X - 1) ^ (m - 2) * evenCyclePoly n * rP n m d :=
  charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm (unitCutset_pos (by omega)) d
    (by rwa [cutsetSum_unitCutset (by omega)])
private lemma hasRealSpectrum_modelII_of_splits {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) (hs : (rP n m d).Splits) :
    hasRealSpectrum (modelIIModifiedLaplacian n m d) := by
  rw [hasRealSpectrum_iff_splits, charpoly_modelII_eq_mul hn hm d hbeta, ← C_1, evenCyclePoly_def]
  exact (((Splits.X_sub_C (1 : ℝ)).pow (m - 2)).mul (Splits.prod fun _ _ ↦ Splits.X_sub_C _)).mul hs
private lemma starQuad_pos_of_lt_betaMinus {m : ℕ} (hm : 4 ≤ m) {lam : ℝ}
    (hlt : lam < betaMinus m 1) : 0 < starQuad m 1 lam := by
  rw [starQuad_eq_mul_sub hm zero_le_one]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith [betaMinus_lt_betaPlus hm zero_le_one])
private lemma eval_reducedCharpoly_unit_mul {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) {lam : ℝ}
    (hnot : lam ∉ ({betaMinus m 1, betaPlus m 1} : Set ℝ)) : (evenCyclePoly n).eval lam *
      (rP n m d).eval lam = (-1 : ℝ) ^ n * starQuad m 1 lam * P2u n m d hm lam := by
  have hw1 := cutsetSum_unitCutset (by omega : 1 ≤ n)
  have h := eval_reducedCharpoly_mul_evenCyclePoly hn hm (unitCutset_pos (by omega)) d
    (by rwa [hw1]) (by rwa [hw1]); rwa [hw1] at h
private lemma eval_reducedCharpoly_unit_betaMinus {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (d : Fin m → ℝ) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) : (evenCyclePoly n).eval
      (betaMinus m 1) * (rP n m d).eval (betaMinus m 1) = (-1 : ℝ) ^ (n - 1) *
      sin ((n : ℝ) * thetaTrig (betaMinus m 1)) / sin (thetaTrig (betaMinus m 1)) *
      (modSum d - d ⟨0, by omega⟩ * betaMinus m 1) := by
  have hw1 := cutsetSum_unitCutset (by omega : 1 ≤ n)
  have hev := eval_reducedCharpoly_at_beta hn hm (unitCutset_pos (by omega)) d (by rwa [hw1])
    (lam := betaMinus m 1) (by rw [hw1]; exact .inl rfl) (fun l _ _ heq ↦ hbeta l (by omega) heq)
  rwa [psiFn_unitCutset (by omega), mul_one, det_tridiagQ_of_lt_four (n - 1) (betaMinus_pos hm
    zero_lt_one) ((betaMinus_lt_one hm zero_le_one).trans (by norm_num)), show ((n - 1 + 1 : ℕ) : ℝ)
    = n from by exact_mod_cast Nat.sub_add_cancel (by omega)] at hev
/-! ### 1. Definition 8, Proposition 2 (Repaired), and Boundary Exceptions -/
private lemma exists_k_betaMinus_lt_alpha {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (n - 1) / 2 ∧ betaMinus m 1 < alpha n (2 * k) := by
  refine ⟨(n - 1) / 2, by omega, le_rfl, ?_⟩; have hn_pos : (0 : ℝ) < n := (by positivity)
  have h1 : (n : ℝ) ≤ 2 * ((2 * ((n - 1) / 2) : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ _)
  have h2 : ((2 * ((n - 1) / 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
  have hcos := strictAntiOn_cos.antitoneOn
    (show (π / 2 : ℝ) ∈ Set.Icc 0 π from ⟨pi_div_two_pos.le, by linarith [pi_pos]⟩)
    (show (((2 * ((n - 1) / 2) : ℕ) : ℝ) * π / n) ∈ Set.Icc 0 π from
      ⟨by positivity, (div_le_iff₀ hn_pos).mpr (by nlinarith [pi_pos])⟩)
    ((div_le_div_iff₀ (two_pos (α := ℝ)) hn_pos).mpr (by nlinarith [pi_pos]))
  rw [cos_pi_div_two] at hcos; rw [alpha_def]; linarith [betaMinus_lt_one hm zero_le_one]
/-- Even bracketing index `κ` of Definition 8 with `α_{κ-2} < β⁻_{m,1} < α_κ`. -/
noncomputable def kappaIndex (n m : ℕ) : ℕ := by
  classical exact if h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ (n - 1) / 2 ∧ betaMinus m 1 < alpha n (2 * k)
    then 2 * Nat.find h else 2
lemma kappaIndex_def (n m : ℕ) : kappaIndex n m = by
    classical exact if h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ (n - 1) / 2 ∧ betaMinus m 1 < alpha n (2 * k)
      then 2 * Nat.find h else 2 := rfl
private lemma kappaIndex_eq {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    kappaIndex n m = 2 * Nat.find (exists_k_betaMinus_lt_alpha hn hm) := by
  rw [kappaIndex_def]; split_ifs with h; exacts [rfl, absurd (exists_k_betaMinus_lt_alpha hn hm) h]
theorem kappaIndex_spec {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠
    alpha n l) : let κ := kappaIndex n m
    2 ≤ κ ∧ κ ≤ n - 1 ∧ Even κ ∧ alpha n (κ - 2) < betaMinus m 1 ∧ betaMinus m 1 < alpha n κ := by
  classical
  have hex := exists_k_betaMinus_lt_alpha hn hm
  obtain ⟨hk1, hkle, hkα⟩ := Nat.find_spec hex
  rw [kappaIndex_eq hn hm]; refine ⟨by omega, by omega, even_two_mul _, ?_, hkα⟩
  rcases eq_or_lt_of_le hk1 with h1 | hkgt
  · rw [show 2 * Nat.find hex - 2 = 0 by omega]; simp [betaMinus_pos hm zero_lt_one]
  · have hmin := Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex); push Not at hmin
    rw [show 2 * Nat.find hex - 2 = 2 * (Nat.find hex - 1) by omega]
    exact lt_of_le_of_ne (hmin (by omega) (by omega)) (hbeta _ (by omega)).symm
/-- Existence of the Definition 8 index `κ` bracketing `β⁻_{m,1}` between `α_{κ-2}` and `α_κ`. -/
theorem exists_kappaIndex {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠
    alpha n l) : ∃ κ : ℕ, 2 ≤ κ ∧ κ ≤ n - 1 ∧ Even κ ∧ alpha n (κ - 2) < betaMinus m 1 ∧
      betaMinus m 1 < alpha n κ := ⟨kappaIndex n m, kappaIndex_spec hn hm hbeta⟩
theorem kappaIndex_eq_two_iff {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    kappaIndex n m = 2 ↔ betaMinus m 1 < alpha n 2 := by
  classical
  have hex := exists_k_betaMinus_lt_alpha hn hm; rw [kappaIndex_eq hn hm]
  refine ⟨fun h ↦ by simpa [show Nat.find hex = 1 by omega] using (Nat.find_spec hex).2.2,
    fun h ↦ by have := Nat.find_min' hex ⟨le_rfl, by omega, by simpa using h⟩
               have := (Nat.find_spec hex).1; omega⟩
/-- Index labels and localizing intervals `J_{β⁻}`, `J_l`, `J_{β⁺}` of Definition 8. -/
inductive IntervalIndex : Type | betaMinusIdx | evenIdx (l : ℕ) | betaPlusIdx
  deriving DecidableEq
/-- Open eigenvalue-localizing interval `J_γ ⊆ ℝ` associated with `γ : IntervalIndex`. -/
noncomputable def intervalSet (n m : ℕ) : IntervalIndex → Set ℝ
  | .betaMinusIdx => Set.Ioo (alpha n (kappaIndex n m - 2)) (alpha n (kappaIndex n m))
  | .evenIdx l => if l < kappaIndex n m then Set.Ioo (alpha n (l - 1)) (alpha n l)
      else Set.Ioo (alpha n l) (alpha n (l + 1))
  | .betaPlusIdx => Set.Ioi (alpha n (n - 1))
/-- Finite index set `ℐ` of Definition 8 intervals for cycle size `n`. -/
def modelIIIntervalIndexSet (n : ℕ) : Finset IntervalIndex := insert .betaMinusIdx
  (insert .betaPlusIdx ((Icc 1 (n / 2 - 1)).image fun k ↦ IntervalIndex.evenIdx (2 * k)))
theorem card_modelIIIntervalIndexSet {n : ℕ} (hn : 2 ≤ n) :
    (modelIIIntervalIndexSet n).card = n / 2 + 1 := by
  rw [modelIIIntervalIndexSet, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
    card_image_of_injective _ (fun a b h ↦ by injection h with h; omega), Nat.card_Icc]; omega
private lemma unit_alpha_notMem {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) {l : ℕ} (hl : l ≤ n - 1)
    (hbl : betaMinus m 1 ≠ alpha n l) : alpha n l ∉ ({betaMinus m (cutsetSum (unitCutset n)),
      betaPlus m (cutsetSum (unitCutset n))} : Set ℝ) := by
  simp only [cutsetSum_unitCutset (by omega : 1 ≤ n), Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h); exacts [hbl h.symm, by
    linarith [alpha_lt_four (by omega : 0 < n) (by omega : l < n), four_lt_betaPlus hm zero_lt_one]]
private lemma pTheta_unitCutset_hasDerivAt_even {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (d : Fin m → ℝ) (hl1 : 1 ≤ l) (hln : l ≤ n - 1) (he : Even l) (hbl : betaMinus m 1 ≠ alpha n l)
    : HasDerivAt (pTheta n m (unitCutset n) (d ⟨0, by omega⟩) (modSum d))
      ((-(n : ℝ) * alpha n l / sin ((l : ℝ) * π / n)) * (((m : ℝ) - alpha n l) * modSum d +
        modSum d - d ⟨0, by omega⟩) / ((alpha n l) ^ 2 - ((m : ℝ) + 1) * alpha n l + 1))
      ((l : ℝ) * π / n) := by
  have hd := hasDerivAt_pTheta_even hn hm (unitCutset_pos (by omega)).le (d ⟨0, by omega⟩)
    (modSum d) hl1 hln he (unit_alpha_notMem hn hm hln hbl)
  rwa [← hd.deriv, deriv_pTheta_unitCutset_even_rat hn hm _ _ hl1 hln he hbl.symm] at hd
private lemma deriv_pTheta_unitCutset_even_signs {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (d : Fin m → ℝ) (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hl1 : 1 ≤ l) (hln : l ≤ n - 1)
    (he : Even l) (hbeta_l : betaMinus m 1 ≠ alpha n l) :
    let dp := deriv (pTheta n m (unitCutset n) (d ⟨0, by omega⟩) (modSum d)) ((l : ℝ) * π / n)
    dp ≠ 0 ∧ (alpha n l < betaMinus m 1 → dp < 0) ∧ (betaMinus m 1 < alpha n l → 0 < dp) := by
  have hd := (pTheta_unitCutset_hasDerivAt_even hn hm d hl1 hln he hbeta_l).deriv
  have hn_pos : (0 : ℝ) < n := (by positivity); have hm4 : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have ha_pos := alpha_pos (n := n) (l := l) (by omega) (by omega)
  have ha_lt4 := alpha_lt_four (n := n) (l := l) (by omega) (by omega)
  have hsin := sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (Nat.cast_pos.mpr hl1) pi_pos) hn_pos)
    ((div_lt_iff₀ hn_pos).mpr (by nlinarith [pi_pos, Nat.cast_lt (α := ℝ).mpr (by omega : l < n)]))
  have hd0 : d ⟨0, by omega⟩ ≤ modSum d := single_le_sum (fun j _ ↦ hnn j) (mem_univ _)
  have hnum : (-(n : ℝ) * alpha n l / sin ((l : ℝ) * π / n)) *
      (((m : ℝ) - alpha n l) * modSum d + modSum d - d ⟨0, by omega⟩) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by nlinarith) hsin) (by nlinarith)
  have hq : (alpha n l) ^ 2 - ((m : ℝ) + 1) * alpha n l + 1 ≠ 0 := by
    simpa [starQuad_def] using (starQuad_ne_zero_iff hm zero_le_one).mpr
      (by simpa [cutsetSum_unitCutset (by omega : 1 ≤ n)] using unit_alpha_notMem hn hm hln hbeta_l)
  exact ⟨hd ▸ div_ne_zero hnum.ne hq, fun hlt ↦ hd ▸ div_neg_of_neg_of_pos hnum
    (starQuad_pos_of_lt_betaMinus hm hlt), fun hgt ↦ hd ▸ div_pos_of_neg_of_neg hnum
    ((starQuad_lt_zero_iff hm zero_le_one).mpr ⟨hgt, ha_lt4.trans (four_lt_betaPlus hm
      zero_lt_one)⟩)⟩
private lemma rP_eval_even_ne {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ j ≤ n, betaMinus m 1 ≠ alpha n j)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 1) (he : Even l) : (rP n m d).eval (alpha n l) ≠ 0 := by
  set θ₀ := (l : ℝ) * π / n; set E := evenCyclePoly n; set R := rP n m d
  let g : ℝ → ℝ := fun θ ↦ 2 * (1 - cos θ); have hg_val : g θ₀ = alpha n l := (alpha_def n l).symm
  have hnot : alpha n l ∉ ({betaMinus m 1, betaPlus m 1} : Set ℝ) := by
    simpa [cutsetSum_unitCutset (by omega : 1 ≤ n)] using
      unit_alpha_notMem hn hm hln (hbeta l (by omega))
  have hg_d : HasDerivAt g (2 * sin θ₀) θ₀ := by
    simpa [g] using ((hasDerivAt_const θ₀ (1 : ℝ)).sub (hasDerivAt_cos θ₀)).const_mul 2
  have hE0 : E.eval (alpha n l) = 0 := let ⟨k, hk⟩ := he
    (isRoot_evenCyclePoly_iff n _).mpr ⟨k, by omega, by simp [hk, two_mul]⟩
  have hLHS := ((E.hasDerivAt (g θ₀)).comp θ₀ hg_d).mul ((R.hasDerivAt (g θ₀)).comp θ₀ hg_d)
  simp only [Function.comp_def, hg_val, hE0, zero_mul, add_zero] at hLHS
  have hp_d := pTheta_unitCutset_hasDerivAt_even hn hm d hl1 hln he (hbeta l (by omega))
  let q : ℝ → ℝ := fun θ ↦ (-1 : ℝ) ^ n * starQuad m 1 (g θ)
  have hRHS := (by simp only [q, starQuad_def]; fun_prop : DifferentiableAt ℝ q θ₀).hasDerivAt.mul
    hp_d
  rw [pTheta_unitCutset_even hn hm _ _ hln he (hbeta l (by omega)).symm, mul_zero, zero_add] at hRHS
  have hev : (fun θ ↦ E.eval (g θ) * R.eval (g θ)) =ᶠ[𝓝 θ₀]
      (fun θ ↦ q θ * pTheta n m (unitCutset n) (d ⟨0, by omega⟩) (modSum d) θ) := by
    filter_upwards [((((Set.finite_singleton (betaPlus m 1)).insert
      (betaMinus m 1)).isClosed.isOpen_compl.preimage (by fun_prop : Continuous g)).mem_nhds
      (by simpa [hg_val] using hnot))] with θ hθ
    rw [pTheta_def]; simpa [E, R, q, mul_assoc] using eval_reducedCharpoly_unit_mul hn hm d hbeta hθ
  have heq := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  intro hR0; rw [hR0, mul_zero] at heq
  have hdp := (deriv_pTheta_unitCutset_even_signs hn hm d hnn hpos hl1 hln he
    (hbeta l (by omega))).1; rw [hp_d.deriv] at hdp
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
    (hg_val.symm ▸ (starQuad_ne_zero_iff hm zero_le_one).mpr hnot)) hdp heq.symm
/-- Repaired Proposition 2: for even `2 ≤ l ≤ n - 1` with `α_l ≠ 1`, `α_l` has multiplicity `2`
in `L_G` and `1` in `L_{G_p}`. -/
theorem proposition2_repaired {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (deltaVec : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ deltaVec j) (hpos : 0 < modSum deltaVec) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠
    alpha n l) {l : ℕ} (he : Even l) (hl2 : 2 ≤ l) (hln : l ≤ n - 1) (hne1 : alpha n l ≠ 1) :
    rootMultiplicity (alpha n l) (modelIIUnmodifiedLaplacian n m).charpoly = 2 ∧
      rootMultiplicity (alpha n l) (modelIIModifiedLaplacian n m deltaVec).charpoly = 1 := by
  refine ⟨?_, ?_⟩
  · have hstar_not : ¬ ((starBlockL2 m 1).charpoly).IsRoot (alpha n l) := by
      rw [← ofReal_mem_spectrumComplex_iff, spectrumComplex_starBlockL2 hm zero_le_one]
      rintro (h | h | h); exacts [hbeta l (by omega) (Complex.ofReal_injective h.symm),
        hne1 (Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)), by
          linarith [alpha_lt_four (by omega : 0 < n) (by omega : l < n),
            four_lt_betaPlus hm zero_lt_one, Complex.ofReal_injective h]]
    change rootMultiplicity (alpha n l) (unmodifiedLaplacian n m (unitCutset n)).charpoly = 2
    rw [charpoly_unmodifiedLaplacian, cutsetSum_unitCutset (by omega), rootMultiplicity_mul
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
      rootMultiplicity_cycleLaplacian_even hn (by omega) (by omega) he,
      rootMultiplicity_eq_zero hstar_not, add_zero]
  · obtain ⟨k, rfl⟩ := he; have hmon := (Matrix.charpoly_monic (modelIIModifiedLaplacian n m
      deltaVec)).ne_zero; rw [charpoly_modelII_eq_mul hn hm deltaVec hbeta] at hmon ⊢
    have hR := rP_eval_even_ne hn hm deltaVec hnn hpos hbeta (by omega) hln ⟨k, rfl⟩
    have hfac : evenCyclePoly n = (X - C (alpha n (2 * k))) * ∏ j ∈ (range ((n - 1) / 2 + 1)).erase
        k, (X - C (alpha n (2 * j))) := by
      rw [evenCyclePoly_def, ← mul_prod_erase _ _ (mem_range.mpr (by omega : k < (n - 1) / 2 + 1))]
    have hrmE : rootMultiplicity (alpha n (2 * k)) (evenCyclePoly n) = 1 := by
      rw [hfac, rootMultiplicity_mul (by rw [← hfac]; exact (monic_evenCyclePoly n).ne_zero),
        rootMultiplicity_X_sub_C, rootMultiplicity_eq_zero (by
          rw [IsRoot.def, eval_prod, prod_eq_zero_iff]; push Not; intro j hj
          rw [mem_erase, mem_range] at hj
          simp only [eval_sub, eval_X, eval_C, sub_ne_zero]; exact fun heq ↦ hj.1 (by
            have := (alpha_strictMonoOn (by omega : n ≠ 0)).injOn (by dsimp; omega)
              (by dsimp; omega) heq; omega))]; simp
    rw [show k + k = 2 * k by omega] at hR ⊢
    rw [rootMultiplicity_mul hmon, rootMultiplicity_mul (left_ne_zero_of_mul hmon),
      rootMultiplicity_eq_zero (by simp [IsRoot.def, pow_eq_zero_iff (by omega : m - 2 ≠ 0),
        sub_eq_zero, show alpha n (2 * k) ≠ 1 by simpa [two_mul] using hne1]),
      zero_add, hrmE, rootMultiplicity_eq_zero hR, add_zero]
/-- Exact multiplicity `1` of the zero eigenvalue in both `L_G` and `L_{G_p}`. -/
theorem rootMultiplicity_zero_modelII {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (deltaVec : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ deltaVec j) :
    rootMultiplicity 0 (modelIIUnmodifiedLaplacian n m).charpoly = 1 ∧
      rootMultiplicity 0 (modelIIModifiedLaplacian n m deltaVec).charpoly = 1 :=
  ⟨(unmodifiedLaplacian_simple_zero_and_pos_gap hm (unitCutset_nonneg n) (unitCutset_pos hn)).1,
    (modifiedLaplacian_simple_zero_and_pos_gap hm (unitCutset_nonneg n) (unitCutset_pos hn) hnn).1⟩
private lemma alpha_div_three_eq_one {n : ℕ} (h6 : 6 ∣ n) (hn : 3 ≤ n) : alpha n (n / 3) = 1 := by
  obtain ⟨k, rfl⟩ := h6; have hk : 1 ≤ k := by omega
  rw [show 6 * k / 3 = 2 * k by omega, alpha_def, show ((2 * k : ℕ) : ℝ) * π / ((6 * k : ℕ) : ℝ)
    = π / 3 by push_cast; field_simp [(by positivity : (k : ℝ) ≠ 0)]; ring, cos_pi_div_three]
  norm_num
/-- Exact multiplicities `m` in `L_G` and `m - 1` in `L_{G_p}` at `λ = 1` when `6 ∣ n`. -/
theorem rootMultiplicity_one_modelII_of_six_dvd {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (h6 : 6 ∣ n)
    (deltaVec : Fin m → ℝ) (hnn : ∀ j, 0 ≤ deltaVec j) (hpos : 0 < modSum deltaVec) :
    rootMultiplicity 1 (modelIIUnmodifiedLaplacian n m).charpoly = m ∧
      rootMultiplicity 1 (modelIIModifiedLaplacian n m deltaVec).charpoly = m - 1 := by
  have hw0 := (unitCutset_pos (n := n) (by omega)).le; obtain ⟨k, rfl⟩ := h6
  have h1 : alpha (6 * k) (2 * k) = 1 := by
    simpa [show 6 * k / 3 = 2 * k by omega] using alpha_div_three_eq_one ⟨k, rfl⟩ hn
  refine ⟨?_, ?_⟩
  · change rootMultiplicity 1 (unmodifiedLaplacian (6 * k) m (unitCutset (6 * k))).charpoly = m
    rw [charpoly_unmodifiedLaplacian, cutsetSum_unitCutset (by omega), rootMultiplicity_mul
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero), ← h1,
      rootMultiplicity_cycleLaplacian_even hn (by omega) (by omega) (even_two_mul k), h1,
      rootMultiplicity_starBlockL2_one hm zero_le_one]; omega
  · change rootMultiplicity 1 (modifiedLaplacian (6 * k) m (unitCutset (6 * k)) deltaVec).charpoly
      = m - 1
    rw [show m - 1 = (m - 2) + 1 by omega,
      rootMultiplicity_one_modifiedLaplacian_iff_iteratedDeriv_secularP2 hm hw0 deltaVec 1]
    have hβ_ne : betaMinus m 1 ≠ alpha (6 * k) (2 * k) := h1 ▸ (betaMinus_lt_one hm zero_le_one).ne
    have hP2_0 : P2u (6 * k) m deltaVec hm 1 = 0 := by
      have hp := pTheta_unitCutset_even hn hm (deltaVec ⟨0, by omega⟩) (modSum deltaVec)
        (l := 2 * k) (by omega) (even_two_mul k) hβ_ne.symm; rwa [pTheta_def, ← alpha_def, h1] at hp
    have hdp_eq := deriv_pTheta_eq_mul_deriv_secularP2 hm hw0 (deltaVec ⟨0, by omega⟩)
      (modSum deltaVec) (2 * k) (h1 ▸ unit_alpha_notMem hn hm (by omega) hβ_ne)
    have hdp_ne := (deriv_pTheta_unitCutset_even_signs hn hm deltaVec hnn hpos (l := 2 * k)
      (by omega) (by omega) (even_two_mul k) hβ_ne).1
    exact ⟨fun j hj ↦ by obtain rfl : j = 0 := (by omega); simpa [iteratedDeriv_zero] using hP2_0,
      by simpa [iteratedDeriv_one] using show deriv (P2u (6 * k) m deltaVec hm) 1 ≠ 0 from
        fun h0 ↦ hdp_ne (by rw [hdp_eq, h1, h0, zero_mul])⟩
/-- Counterexamples to the unnumbered Proposition 2 at `l = 0` (`α_0 = 0`, mult. `1 ≠ 2`) and
`6 ∣ n` (`α_2 = 1`, mult. `4` and `3`). -/
theorem proposition2_errata_l_zero : Even (0 : ℕ) ∧ (0 : ℕ) ≤ 4 - 1 ∧ alpha 4 0 = 0 ∧
    rootMultiplicity (alpha 4 0) (modelIIUnmodifiedLaplacian 4 4).charpoly = 1 :=
  ⟨Even.zero, by omega, alpha_zero 4, by rw [alpha_zero]; exact
    (rootMultiplicity_zero_modelII (n := 4) (m := 4) (by omega) (by omega) 0 (fun _ ↦ le_rfl)).1⟩
theorem proposition2_errata_alpha_eq_one : Even (2 : ℕ) ∧ (2 : ℕ) ≤ 6 - 1 ∧ alpha 6 2 = 1 ∧
    rootMultiplicity (alpha 6 2) (modelIIUnmodifiedLaplacian 6 4).charpoly = 4 ∧
    rootMultiplicity (alpha 6 2) (modelIIModifiedLaplacian 6 4 (hubMod 4 1)).charpoly = 3 := by
  have h2 : alpha 6 2 = 1 := by simpa using alpha_div_three_eq_one (n := 6) ⟨1, rfl⟩ (by omega)
  have hmult := rootMultiplicity_one_modelII_of_six_dvd (n := 6) (m := 4) (by omega) (by omega)
    ⟨1, rfl⟩ (hubMod 4 1) (hubMod_nonneg zero_le_one) (by simp)
  exact ⟨even_two, by omega, h2, by rw [h2]; exact hmult.1, by rw [h2]; exact hmult.2⟩

/-! ### 2. Lemma 19: Global Eigenvalue Localization and Remark 13 -/
private lemma sign_eval_evenCyclePoly {n k₀ : ℕ} (hk₀ : k₀ ≤ (n - 1) / 2 + 1) (lam : ℝ)
    (hlo : ∀ j < k₀, alpha n (2 * j) < lam)
    (hhi : ∀ j, k₀ ≤ j → j ≤ (n - 1) / 2 → lam < alpha n (2 * j)) :
    0 < (-1 : ℝ) ^ ((n - 1) / 2 + 1 - k₀) * (evenCyclePoly n).eval lam := by
  rw [evenCyclePoly_def, eval_prod, ← prod_range_mul_prod_Ico _ hk₀]
  simp only [eval_sub, eval_X, eval_C]
  have hpr : ∏ j ∈ Ico k₀ ((n - 1) / 2 + 1), (lam - alpha n (2 * j)) = (-1 : ℝ) ^ ((n - 1) / 2 +
      1 - k₀) * ∏ j ∈ Ico k₀ ((n - 1) / 2 + 1), (alpha n (2 * j) - lam) := by
    simp_rw [show ∀ j, lam - alpha n (2 * j) = (-1 : ℝ) * (alpha n (2 * j) - lam) by intro; ring,
      prod_mul_distrib, prod_const, Nat.card_Ico]
  rw [hpr, mul_left_comm (∏ j ∈ range k₀, _) ((-1 : ℝ) ^ _), ← mul_assoc, neg_one_pow_mul_self,
    one_mul]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.mpr (hlo j (mem_range.mp hj)))
    (prod_pos fun j hj ↦ let hj' := mem_Ico.mp hj; sub_pos.mpr (hhi j hj'.1 (by omega)))
private lemma prod_sgn_E {n k₀ : ℕ} (hk₀ : k₀ ≤ (n - 1) / 2 + 1) (a b : ℝ)
    (ha1 : ∀ j < k₀, alpha n (2 * j) < a)
    (ha2 : ∀ j, k₀ ≤ j → j ≤ (n - 1) / 2 → a < alpha n (2 * j))
    (hb1 : ∀ j < k₀, alpha n (2 * j) < b)
    (hb2 : ∀ j, k₀ ≤ j → j ≤ (n - 1) / 2 → b < alpha n (2 * j)) :
    0 < (evenCyclePoly n).eval a * (evenCyclePoly n).eval b := by
  have h := mul_pos (sign_eval_evenCyclePoly hk₀ a ha1 ha2) (sign_eval_evenCyclePoly hk₀ b hb1 hb2)
  rwa [mul_mul_mul_comm, neg_one_pow_mul_self, one_mul] at h
private lemma evenCyc_pos_gt {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : alpha n (n - 1) < x) :
    0 < (evenCyclePoly n).eval x := by
  simpa using sign_eval_evenCyclePoly (n := n) (k₀ := (n - 1) / 2 + 1) le_rfl x
    (fun j hj ↦ (alpha_le_of_le hn (by omega) (by omega)).trans_lt hx) (fun j hj1 _ ↦ by omega)
private lemma cos_Ioo {n a b : ℕ} {θ : ℝ} (hn : 0 < n) (hb : b ≤ n)
    (ha : (a : ℝ) * π / n < θ) (hbt : θ < (b : ℝ) * π / n) :
    2 * (1 - cos θ) ∈ Set.Ioo (alpha n a) (alpha n b) := by
  have hbi : (b : ℝ) * π / n ≤ π := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    (by nlinarith [pi_pos, Nat.cast_le (α := ℝ).mpr hb])
  have ha0 : 0 ≤ (a : ℝ) * π / n := (by positivity); have hθ0 := ha0.trans ha.le
  have hθi := hbt.le.trans hbi
  have h1 := strictAntiOn_cos ⟨ha0, ha.le.trans hθi⟩ ⟨hθ0, hθi⟩ ha
  have h2 := strictAntiOn_cos ⟨hθ0, hθi⟩ ⟨hθ0.trans hbt.le, hbi⟩ hbt
  rw [alpha_def, alpha_def]; exact ⟨by linarith, by linarith⟩
private lemma P2u_odd {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ) (hl1 : 1 ≤ l)
    (hln : l ≤ n - 1) (ho : Odd l) (hbl : betaMinus m 1 ≠ alpha n l) :
    P2u n m d hm (alpha n l) = -4 := by
  change secularP2 n m (unitCutset n) (d ⟨0, by omega⟩) (modSum d) (alpha n l) = -4
  rw [alpha_def, ← pTheta_def]; exact pTheta_unitCutset_odd hn hm _ _ hl1 hln ho hbl.symm
private lemma pTheta_near {n m l : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ j ≤ n, betaMinus m 1 ≠ alpha n j)
    (hl1 : 1 ≤ l) (hln : l ≤ n - 1) (he : Even l) :
    (alpha n l < betaMinus m 1 → ∃ x ∈ Set.Ioo (alpha n (l - 1)) (alpha n l), 0 < P2u n m d hm x) ∧
    (betaMinus m 1 < alpha n l → ∃ x ∈ Set.Ioo (alpha n l) (alpha n (l + 1)), 0 < P2u n m d hm x) :=
  by
  have hp_d := pTheta_unitCutset_hasDerivAt_even hn hm d hl1 hln he (hbeta l (by omega))
  have hp0 := pTheta_unitCutset_even hn hm (d ⟨0, by omega⟩) (modSum d) hln he
    (hbeta l (by omega)).symm
  have hds := deriv_pTheta_unitCutset_even_signs hn hm d hnn hpos hl1 hln he (hbeta l (by omega))
  have hdiv : ∀ {a b : ℕ}, a < b → (a : ℝ) * π / n < (b : ℝ) * π / n := fun h ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) pi_pos) (by positivity)
  rw [hp_d.deriv] at hds; refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨θ, hIoo, hsl⟩ := Filter.Eventually.exists (Filter.inter_mem
      (Ioo_mem_nhdsLT (hdiv (by omega : l - 1 < l)))
      (((hasDerivAt_iff_tendsto_slope.mp hp_d).mono_left (nhdsWithin_mono _ fun _ hx ↦
        ne_of_lt hx)).eventually (Iio_mem_nhds (hds.2.1 hlt))))
    change slope _ _ θ < 0 at hsl
    rw [slope_def_field, hp0, sub_zero, div_lt_iff_of_neg (sub_neg.mpr hIoo.2), zero_mul] at hsl
    exact ⟨2 * (1 - cos θ), cos_Ioo (by omega) (by omega) hIoo.1 hIoo.2, hsl⟩
  · obtain ⟨θ, hIoo, hsl⟩ := Filter.Eventually.exists (Filter.inter_mem
      (Ioo_mem_nhdsGT (hdiv (by omega : l < l + 1)))
      (((hasDerivAt_iff_tendsto_slope.mp hp_d).mono_left (nhdsWithin_mono _ fun _ hx ↦
        ne_of_gt hx)).eventually (Ioi_mem_nhds (hds.2.2 hgt))))
    change (0 : ℝ) < slope _ _ θ at hsl
    rw [slope_def_field, hp0, sub_zero, lt_div_iff₀ (sub_pos.mpr hIoo.1), zero_mul] at hsl
    exact ⟨2 * (1 - cos θ), cos_Ioo (by omega) (by omega) hIoo.1 hIoo.2, hsl⟩
private lemma root_of_P2_neg {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) {a b : ℝ} (hab : a < b)
    (hE : 0 < (evenCyclePoly n).eval a * (evenCyclePoly n).eval b)
    (hq : 0 < starQuad m 1 a * starQuad m 1 b) (hsec : P2u n m d hm a * P2u n m d hm b < 0) :
    ∃ r ∈ Set.Ioo a b, (rP n m d).IsRoot r := by
  have ha := eval_reducedCharpoly_unit_mul hn hm d hbeta
    ((starQuad_ne_zero_iff hm zero_le_one).mp (left_ne_zero_of_mul hq.ne'))
  have hb := eval_reducedCharpoly_unit_mul hn hm d hbeta
    ((starQuad_ne_zero_iff hm zero_le_one).mp (right_ne_zero_of_mul hq.ne'))
  have hprod : ((evenCyclePoly n).eval a * (evenCyclePoly n).eval b) * ((rP n m d).eval a *
      (rP n m d).eval b) = (starQuad m 1 a * starQuad m 1 b) * (P2u n m d hm a * P2u n m d hm b) :=
    by calc _ = ((evenCyclePoly n).eval a * (rP n m d).eval a) *
              ((evenCyclePoly n).eval b * (rP n m d).eval b) := by ring
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          ((starQuad m 1 a * starQuad m 1 b) * (P2u n m d hm a * P2u n m d hm b)) := by
        rw [ha, hb]; ring
      _ = (starQuad m 1 a * starQuad m 1 b) * (P2u n m d hm a * P2u n m d hm b) := by
        rw [neg_one_pow_mul_self, one_mul]
  refine exists_isRoot_Ioo_of_mul_eval_neg hab ?_
  by_contra hge; linarith [mul_nonneg hE.le (not_lt.mp hge), mul_neg_of_pos_of_neg hq hsec]
private lemma root_J_lt_kappa {n m k : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l)
    (hk1 : 1 ≤ k) (hkk : 2 * k < kappaIndex n m) :
    ∃ r ∈ Set.Ioo (alpha n (2 * k - 1)) (alpha n (2 * k)), (rP n m d).IsRoot r := by
  obtain ⟨_, hκ_le, ⟨j, hj⟩, hκlo, _⟩ := kappaIndex_spec hn hm hbeta
  have hltβ := (alpha_le_of_le hn (by omega : 2 * k ≤ kappaIndex n m - 2) (by omega)).trans_lt hκlo
  obtain ⟨b, hb, hp⟩ := (pTheta_near hn hm d hnn hpos hbeta (l := 2 * k) (by omega) (by omega)
    (even_two_mul k)).1 hltβ
  obtain ⟨r, hr, hrt⟩ := root_of_P2_neg hn hm d hbeta hb.1
    (prod_sgn_E (n := n) (k₀ := k) (by omega) (alpha n (2 * k - 1)) b
      (fun j hj ↦ alpha_lt_of_lt hn (by omega) (by omega))
      (fun j hj1 hj2 ↦ alpha_lt_of_lt hn (by omega) (by omega))
      (fun j hj ↦ (alpha_le_of_le hn (by omega) (by omega)).trans_lt hb.1)
      (fun j hj1 hj2 ↦ hb.2.trans_le (alpha_le_of_le hn (by omega) (by omega))))
    (mul_pos (starQuad_pos_of_lt_betaMinus hm ((alpha_le_of_le hn (by omega) (by omega)).trans_lt
      hltβ)) (starQuad_pos_of_lt_betaMinus hm (hb.2.trans hltβ)))
    (by rw [P2u_odd hn hm d (l := 2 * k - 1) (by omega) (by omega) ⟨k - 1, by omega⟩
          (hbeta (2 * k - 1) (by omega))]
        exact mul_neg_of_neg_of_pos (by norm_num) hp)
  exact ⟨r, ⟨hr.1, hr.2.trans hb.2⟩, hrt⟩
private lemma root_J_ge_kappa {n m k : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l)
    (hkκ : kappaIndex n m ≤ 2 * k) (hkhi : 2 * k ≤ n - 2) :
    ∃ r ∈ Set.Ioo (alpha n (2 * k)) (alpha n (2 * k + 1)), (rP n m d).IsRoot r := by
  have hκs := kappaIndex_spec hn hm hbeta
  have hgtβ := hκs.2.2.2.2.trans_le (alpha_le_of_le hn hkκ (by omega))
  have hstar : ∀ {lam : ℝ}, alpha n (2 * k) ≤ lam → lam < 4 → starQuad m 1 lam < 0 := fun hlo h4 ↦
    (starQuad_lt_zero_iff hm zero_le_one).mpr ⟨hgtβ.trans_le hlo, h4.trans
      (four_lt_betaPlus hm zero_lt_one)⟩
  obtain ⟨a, ha, hp⟩ := (pTheta_near hn hm d hnn hpos hbeta (l := 2 * k)
    (by have := hκs.1; omega) (Nat.le_trans hkhi (Nat.sub_le_sub_left (by omega) n))
    (even_two_mul k)).2 hgtβ
  have hb4 := alpha_lt_four (by omega : 0 < n) (by omega : 2 * k + 1 < n)
  obtain ⟨r, hr, hrt⟩ := root_of_P2_neg hn hm d hbeta ha.2
    (prod_sgn_E (n := n) (k₀ := k + 1) (by omega) a (alpha n (2 * k + 1))
      (fun j hj ↦ (alpha_le_of_le hn (by omega) (by omega)).trans_lt ha.1)
      (fun j hj1 hj2 ↦ ha.2.trans (alpha_lt_of_lt hn (by omega) (by omega)))
      (fun j hj ↦ alpha_lt_of_lt hn (by omega) (by omega))
      (fun j hj1 hj2 ↦ alpha_lt_of_lt hn (by omega) (by omega)))
    (mul_pos_of_neg_of_neg (hstar ha.1.le (ha.2.trans hb4))
      (hstar (alpha_le_of_le hn (by omega) (by omega)) hb4))
    (by rw [P2u_odd hn hm d (l := 2 * k + 1) (by omega) (by omega) ⟨k, rfl⟩
          (hbeta (2 * k + 1) (by omega))]
        exact mul_neg_of_pos_of_neg hp (by norm_num))
  exact ⟨r, ⟨ha.1.trans hr.1, hr.2⟩, hrt⟩
private lemma sin_n_theta_betaMinus_sign {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) :
    let κ := kappaIndex n m; let θβ := thetaTrig (betaMinus m 1)
    (betaMinus m 1 < alpha n (κ - 1) → 0 < sin ((n : ℝ) * θβ)) ∧
      (alpha n (κ - 1) < betaMinus m 1 → sin ((n : ℝ) * θβ) < 0) := by
  intro κ θβ; obtain ⟨_, hκ_le, ⟨k₀, hk₀⟩, hκlo, hκhi⟩ := kappaIndex_spec hn hm hbeta
  have hb0 := (betaMinus_pos hm zero_lt_one).le; have hn_pos : (0 : ℝ) < n := (by positivity)
  have hb4 := (betaMinus_lt_one hm zero_le_one).le.trans (by norm_num : (1 : ℝ) ≤ 4)
  have hθ_lt : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 4 → 0 ≤ y → y ≤ 4 → x < y → thetaTrig x < thetaTrig y :=
    fun hx0 hx4 hy0 hy4 hxy ↦ (strictAntiOn_cos.lt_iff_gt ⟨thetaTrig_nonneg _, thetaTrig_le_pi _⟩
      ⟨thetaTrig_nonneg _, thetaTrig_le_pi _⟩).mp (by
        rw [cos_thetaTrig hx0 hx4, cos_thetaTrig hy0 hy4]; linarith)
  have hlo : ((κ - 2 : ℕ) : ℝ) * π < (n : ℝ) * θβ := by
    have := hθ_lt (alpha_nonneg n _) (alpha_le_four n _) hb0 hb4 hκlo
    rw [thetaTrig_alpha (by omega) (by omega), div_lt_iff₀ hn_pos] at this; linarith
  have hhi : (n : ℝ) * θβ < (κ : ℝ) * π := by
    have := hθ_lt hb0 hb4 (alpha_nonneg n _) (alpha_le_four n _) hκhi
    rw [thetaTrig_alpha (by omega) (by omega), lt_div_iff₀ hn_pos] at this; linarith
  have hκ2 : ((κ - 2 : ℕ) : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : κ - 2 = _)
  have hκ1 : ((κ - 1 : ℕ) : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : κ - 1 = _)
  have hκ0 : (κ : ℝ) = 2 * ((k₀ - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : κ = _)
  have hsh : (n : ℝ) * θβ - ((k₀ - 1 : ℕ) : ℝ) * (2 * π) =
      (n : ℝ) * θβ - ((k₀ - 1 : ℕ) : ℤ) * (2 * π) := by push_cast; ring
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hm' := hθ_lt hb0 hb4 (alpha_nonneg n _) (alpha_le_four n _) hlt
    rw [thetaTrig_alpha (by omega) (by omega), lt_div_iff₀ hn_pos, hκ1] at hm'; rw [hκ2] at hlo
    have hs := sin_pos_of_mem_Ioo (⟨by linarith, by linarith⟩ :
      (n : ℝ) * θβ - ((k₀ - 1 : ℕ) : ℝ) * (2 * π) ∈ Set.Ioo 0 π)
    rwa [hsh, sin_sub_int_mul_two_pi] at hs
  · have hm' := hθ_lt (alpha_nonneg n _) (alpha_le_four n _) hb0 hb4 hgt
    rw [thetaTrig_alpha (by omega) (by omega), div_lt_iff₀ hn_pos, hκ1] at hm'; rw [hκ0] at hhi
    have hs := sin_pos_of_mem_Ioo (⟨by linarith, by linarith⟩ :
      ((n : ℝ) * θβ - ((k₀ - 1 : ℕ) : ℝ) * (2 * π)) - π ∈ Set.Ioo 0 π)
    rw [sin_sub_pi, hsh, sin_sub_int_mul_two_pi] at hs; linarith
private lemma root_J_betaMinus_sub {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) :
    let κ := kappaIndex n m; let P := rP n m d
    (alpha n (κ - 1) < betaMinus m 1 → ∃ r ∈ Set.Ioo (alpha n (κ - 1)) (betaMinus m 1), P.IsRoot r)
    ∧ (betaMinus m 1 < alpha n (κ - 1) →
        ∃ r ∈ Set.Ioo (betaMinus m 1) (alpha n (κ - 1)), P.IsRoot r) := by
  intro κ P; obtain ⟨_, hκ_le, ⟨k₀, hk₀⟩, hκlo, hκhi⟩ := kappaIndex_spec hn hm hbeta
  set β := betaMinus m 1; set α := alpha n (κ - 1); set E := evenCyclePoly n
  have hd_pos := modSum_sub_delta0_mul_betaMinus_pos hm d hnn hpos
  have hsin_β := sin_thetaTrig_pos (betaMinus_pos hm zero_lt_one)
    ((betaMinus_lt_one hm zero_le_one).trans (by norm_num))
  have hev_a := eval_reducedCharpoly_unit_mul hn hm d hbeta (by
    simpa [cutsetSum_unitCutset (by omega : 1 ≤ n)] using
      unit_alpha_notMem hn hm (by omega) (hbeta (κ - 1) (by omega)))
  rw [P2u_odd hn hm d (l := κ - 1) (by omega) (by omega) ⟨k₀ - 1, by omega⟩
    (hbeta (κ - 1) (by omega))] at hev_a
  have hE := prod_sgn_E (n := n) (k₀ := k₀) (by omega) β α
    (fun j hj ↦ (alpha_le_of_le hn (by omega) (by omega)).trans_lt hκlo)
    (fun j hj1 hj2 ↦ hκhi.trans_le (alpha_le_of_le hn (by omega) (by omega)))
    (fun j hj ↦ alpha_lt_of_lt hn (by omega) (by omega))
    (fun j hj1 hj2 ↦ alpha_lt_of_lt hn (by omega) (by omega))
  obtain ⟨hs_lt, hs_gt⟩ := sin_n_theta_betaMinus_sign hn hm hbeta
  have hev_prod : (E.eval β * E.eval α) * (P.eval β * P.eval α) = 4 *
      (sin ((n : ℝ) * thetaTrig β) / sin (thetaTrig β)) *
      (modSum d - d ⟨0, by omega⟩ * β) * starQuad m 1 α := by
    calc _ = (E.eval β * P.eval β) * (E.eval α * P.eval α) := by ring
      _ = -((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1)) * (4 * (sin ((n : ℝ) * thetaTrig β) /
          sin (thetaTrig β)) * (modSum d - d ⟨0, by omega⟩ * β) * starQuad m 1 α) := by
        rw [eval_reducedCharpoly_unit_betaMinus hn hm d hbeta, hev_a]; ring
      _ = _ := by rw [neg_one_pow_mul_pred (by omega)]; ring
  have hneg : ∀ hr : 4 * (sin ((n : ℝ) * thetaTrig β) / sin (thetaTrig β)) *
      (modSum d - d ⟨0, by omega⟩ * β) * starQuad m 1 α < 0, P.eval β * P.eval α < 0 := fun hr ↦ by
    by_contra hge; linarith [mul_nonneg hE.le (not_lt.mp hge)]
  exact ⟨fun hgt ↦ exists_isRoot_Ioo_of_mul_eval_neg hgt (by
    rw [mul_comm]; exact hneg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (by norm_num) (div_neg_of_neg_of_pos (hs_gt hgt) hsin_β)) hd_pos)
      (starQuad_pos_of_lt_betaMinus hm hgt))), fun hlt ↦ exists_isRoot_Ioo_of_mul_eval_neg hlt
    (hneg (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (div_pos (hs_lt hlt) hsin_β))
      hd_pos) ((starQuad_lt_zero_iff hm zero_le_one).mpr
      ⟨hlt, (alpha_lt_four (by omega) (by omega)).trans (four_lt_betaPlus hm zero_lt_one)⟩)))⟩
private lemma eval_rP_βp_neg {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hglob : modSum d < d ⟨0, by omega⟩ * betaPlus m 1)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) : (rP n m d).eval (betaPlus m 1) < 0 := by
  have hw1 := cutsetSum_unitCutset (by omega : 1 ≤ n); have h4 := four_lt_betaPlus hm zero_lt_one
  have hev := eval_reducedCharpoly_at_beta hn hm (unitCutset_pos (by omega)) d (by rwa [hw1])
    (lam := betaPlus m 1) (by rw [hw1]; exact .inr rfl)
    (fun l _ hl heq ↦ by linarith [alpha_lt_four (by omega : 0 < n) (by omega : l < n)])
  rw [psiFn_unitCutset (by omega), mul_one, det_tridiagQ_of_four_lt _ h4,
    show ((n - 1 + 1 : ℕ) : ℝ) = n from by exact_mod_cast Nat.sub_add_cancel (by omega)] at hev
  have _ := thetaHyp_pos h4
  have hE := evenCyc_pos_gt hn ((alpha_lt_four (by omega : 0 < n) (by omega : n - 1 < n)).trans h4)
  have hrhs := mul_neg_of_pos_of_neg (div_pos (sinh_pos_iff.mpr
    (mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) (thetaHyp_pos h4)))
    (sinh_thetaHyp_pos h4)) (sub_neg.mpr hglob)
  rw [← hev] at hrhs; by_contra hge; linarith [mul_nonneg hE.le (not_lt.mp hge)]
private lemma root_J_betaPlus_left {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hglob : modSum d < d ⟨0, by omega⟩ * betaPlus m 1)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) :
    ∃ r ∈ Set.Ioo (alpha n (n - 1)) (betaPlus m 1), (rP n m d).IsRoot r := by
  set P := rP n m d; set E := evenCyclePoly n; have hPβ := eval_rP_βp_neg hn hm d hglob hbeta
  have h4lt := four_lt_betaPlus hm zero_lt_one
  have ha4 := alpha_lt_four (by omega : 0 < n) (by omega : n - 1 < n)
  have hfrom : ∀ {x : ℝ}, alpha n (n - 1) < x → x < betaPlus m 1 → 0 ≤ E.eval x * P.eval x →
      ∃ r ∈ Set.Ioo (alpha n (n - 1)) (betaPlus m 1), P.IsRoot r := fun {x} hax hxb hEP ↦ by
    have hPx : 0 ≤ P.eval x := by
      by_contra hlt; linarith [mul_neg_of_pos_of_neg (evenCyc_pos_gt hn hax) (not_le.mp hlt)]
    rcases eq_or_lt_of_le hPx with h0 | hpos_x
    · exact ⟨x, ⟨hax, hxb⟩, h0.symm⟩
    · obtain ⟨r, hr, hrt⟩ := exists_isRoot_Ioo_of_mul_eval_neg hxb (mul_neg_of_pos_of_neg hpos_x
        hPβ); exact ⟨r, ⟨hax.trans hr.1, hr.2⟩, hrt⟩
  rcases Nat.even_or_odd n with he | ⟨k, hk⟩
  · have hq4 : starQuad m 1 4 < 0 := (starQuad_lt_zero_iff hm zero_le_one).mpr
      ⟨(betaMinus_lt_one hm zero_le_one).trans (by norm_num), h4lt⟩
    have hev4 := eval_reducedCharpoly_unit_mul hn hm d hbeta
      ((starQuad_ne_zero_iff hm zero_le_one).mp hq4.ne)
    change E.eval 4 * P.eval 4 = (-1 : ℝ) ^ n * starQuad m 1 4 *
      secularP2 n m (unitCutset n) (d ⟨0, by omega⟩) (modSum d) 4 at hev4
    rw [secularP2_unitCutset_four_of_even hn he m _ _, he.neg_one_pow, one_mul] at hev4
    have hd0 : d ⟨0, by omega⟩ ≤ modSum d := single_le_sum (fun j _ ↦ hnn j) (mem_univ _)
    have hm4 : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    have hdiv4 : 4 * (n : ℝ) * (((m : ℝ) - 3) * modSum d - d ⟨0, by omega⟩) /
        ((13 : ℝ) - 4 * (m : ℝ)) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (by nlinarith)) (by linarith)
    exact hfrom ha4 h4lt (by rw [hev4]; exact mul_nonneg_of_nonpos_of_nonpos hq4.le hdiv4)
  · have hks := kappaIndex_spec hn hm hbeta
    have hβ_lt := hks.2.2.2.2.trans_le (alpha_le_of_le hn hks.2.1 (by omega))
    obtain ⟨x₀, hx₀, hp_pos⟩ := (pTheta_near hn hm d hnn hpos hbeta (l := n - 1) (by omega) le_rfl
      ⟨k, by omega⟩).2 hβ_lt
    rw [Nat.sub_add_cancel (by omega), alpha_self (by omega)] at hx₀
    have hq_neg : starQuad m 1 x₀ < 0 :=
      (starQuad_lt_zero_iff hm zero_le_one).mpr ⟨hβ_lt.trans hx₀.1, hx₀.2.trans h4lt⟩
    have hev_x := eval_reducedCharpoly_unit_mul hn hm d hbeta
      ((starQuad_ne_zero_iff hm zero_le_one).mp hq_neg.ne)
    rw [show (-1 : ℝ) ^ n = -1 by rw [hk, pow_add, pow_mul]; norm_num] at hev_x
    exact hfrom hx₀.1 (hx₀.2.trans h4lt) (by
      rw [hev_x]; exact (mul_pos (mul_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hq_neg)
        hp_pos).le)
private lemma modelII_reducedCharpoly_splits {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hglob : modSum d < d ⟨0, by omega⟩ * betaPlus m 1)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) : let P := rP n m d
    P.Splits ∧ P.roots.card = n / 2 + 2 ∧ (∀ γ ∈ modelIIIntervalIndexSet n \ {.betaPlusIdx},
      ∃! r, r ∈ intervalSet n m γ ∧ P.IsRoot r ∧ rootMultiplicity r P = 1) ∧
    (∃ r₁ ∈ Set.Ioo (alpha n (n - 1)) (betaPlus m 1), ∃ r₂ ∈ Set.Ioi (betaPlus m 1),
      P.IsRoot r₁ ∧ P.IsRoot r₂ ∧ (∀ r ∈ intervalSet n m .betaPlusIdx, P.IsRoot r → r = r₁ ∨
      r = r₂) ∧ rootMultiplicity r₁ P = 1 ∧ rootMultiplicity r₂ P = 1) ∧
    (∀ r : ℝ, P.IsRoot r → rootMultiplicity r P = 1) ∧ (∀ r : ℝ, P.IsRoot r → kappaIndex n m = 2 →
      r ∈ intervalSet n m .betaMinusIdx ∨ alpha n 2 < r) := by
  intro P; have hw0 := unitCutset_pos (n := n) (by omega)
  have hbeta' : ∀ l ≤ n, betaMinus m (cutsetSum (unitCutset n)) ≠ alpha n l := by
    rwa [cutsetSum_unitCutset (by omega)]
  have hmon := monic_reducedCharpoly hn hm hw0 d hbeta'
  have hdeg := natDegree_reducedCharpoly hn hm hw0 d hbeta'
  obtain ⟨hκ2, hκ_le, ⟨k₀, hk₀⟩, hκlo, hκhi⟩ := kappaIndex_spec hn hm hbeta
  obtain ⟨rL, hrL, hrootL⟩ := root_J_betaPlus_left hn hm d hnn hpos hglob hbeta
  have hPt : ∀ᶠ x in Filter.atTop, (1 : ℝ) ≤ P.eval x :=
    Filter.tendsto_atTop.mp (P.tendsto_atTop_of_leadingCoeff_nonneg
      (by rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact Nat.cast_pos.mpr (by omega))
      (by rw [hmon.leadingCoeff]; positivity)) 1
  obtain ⟨R, hR, hPR⟩ := ((Filter.eventually_gt_atTop (betaPlus m 1)).and
    (hPt.mono fun _ hx ↦ zero_lt_one.trans_le hx)).exists
  obtain ⟨rR, hrR, hrootR⟩ := exists_isRoot_Ioo_of_mul_eval_neg hR
    (mul_neg_of_neg_of_pos (eval_rP_βp_neg hn hm d hglob hbeta) hPR)
  let loIdx : ℕ → ℕ := fun i ↦ if i < k₀ - 1 then 2 * i + 1 else 2 * i
  let hiIdx : ℕ → ℕ := fun i ↦ if i ≤ k₀ - 1 then 2 * i + 2 else 2 * i + 1
  have hidx : ∀ i < n / 2, loIdx i < hiIdx i ∧ hiIdx i ≤ n - 1 := fun i _ ↦ by
    dsimp [loIdx, hiIdx]; split_ifs <;> omega
  let a : Fin (n / 2 + 2) → ℝ := fun i ↦ if i.1 < n / 2 then alpha n (loIdx i.1)
    else if i.1 = n / 2 then alpha n (n - 1) else betaPlus m 1
  let b : Fin (n / 2 + 2) → ℝ := fun i ↦ if i.1 < n / 2 then alpha n (hiIdx i.1)
    else if i.1 = n / 2 then betaPlus m 1 else R
  have hchain : ∀ i j : Fin (n / 2 + 2), i.1 < j.1 → b i ≤ a j := fun i j hij ↦ by
    have := i.isLt; have := j.isLt; dsimp only [a, b]; split_ifs with hi hj _ hj2
    · exact alpha_le_of_le hn (by dsimp [loIdx, hiIdx]; split_ifs <;> omega)
        (by have := hidx j.1 hj; omega)
    · exact alpha_le_of_le hn (hidx i.1 hi).2 (by omega)
    · exact ((alpha_lt_four (by omega) (by have := (hidx i.1 hi).2; omega)).trans
        (four_lt_betaPlus hm zero_lt_one)).le
    all_goals first | exact le_rfl | omega
  have hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)) :=
    fun i j hij ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim
      (fun h ↦ Set.disjoint_left.mpr fun x hx hy ↦ by linarith [hx.2, hy.1, hchain i j h])
      (fun h ↦ Set.disjoint_left.mpr fun x hx hy ↦ by linarith [hx.1, hy.2, hchain j i h])
  have hroots : ∀ i : Fin (n / 2 + 2), ∃ r ∈ Set.Ioo (a i) (b i), P.IsRoot r := fun i ↦ by
    dsimp only [a, b]; split_ifs with hi hi_eq
    · rcases lt_trichotomy i.1 (k₀ - 1) with hlt | heq | hgt
      · rw [show loIdx i.1 = 2 * (i.1 + 1) - 1 by simp [loIdx, hlt]; omega, show hiIdx i.1 =
          2 * (i.1 + 1) by simp [hiIdx, (by omega : i.1 ≤ k₀ - 1)]; omega]
        exact root_J_lt_kappa hn hm d hnn hpos hbeta (by omega) (by omega)
      · rw [show loIdx i.1 = kappaIndex n m - 2 by simp [loIdx, heq]; omega, show hiIdx i.1 =
          kappaIndex n m by simp [hiIdx, heq]; omega]
        rcases lt_or_gt_of_ne (hbeta (kappaIndex n m - 1) (by omega)).symm with h1 | h1
        · obtain ⟨r, hr, hrt⟩ := (root_J_betaMinus_sub hn hm d hnn hpos hbeta).1 h1
          exact ⟨r, ⟨(alpha_lt_of_lt hn (by omega) (by omega)).trans hr.1, hr.2.trans hκhi⟩, hrt⟩
        · obtain ⟨r, hr, hrt⟩ := (root_J_betaMinus_sub hn hm d hnn hpos hbeta).2 h1
          exact ⟨r, ⟨hκlo.trans hr.1, hr.2.trans (alpha_lt_of_lt hn (by omega) (by omega))⟩, hrt⟩
      · rw [show loIdx i.1 = 2 * i.1 by simp [loIdx, Nat.not_lt_of_gt hgt],
          show hiIdx i.1 = 2 * i.1 + 1 by simp [hiIdx, Nat.not_le_of_gt hgt]]
        exact root_J_ge_kappa hn hm d hnn hpos hbeta (by omega) (by omega)
    exacts [⟨rL, hrL, hrootL⟩, ⟨rR, hrR, hrootR⟩]
  obtain ⟨hsplits, hcard, hcomplex, hunique, hmult⟩ :=
    splits_and_unique_roots_of_sign_changes hmon hdeg hdisj hroots
  have hmem_loc : ∀ {r : ℝ}, P.IsRoot r → ∃ j : Fin (n / 2 + 2), r ∈ Set.Ioo (a j) (b j) := by
    intro r hr
    obtain ⟨-, j, hj⟩ := hcomplex (r : ℂ) ((mem_rootSet_of_ne hmon.ne_zero).mpr (by
      change aeval (algebraMap ℝ ℂ r) P = 0
      rw [aeval_algebraMap_apply_eq_algebraMap_eval, hr.eq_zero, map_zero]))
    exact ⟨j, by simpa using hj⟩
  refine ⟨hsplits, hcard, ?_, ?_, fun r hr ↦ let ⟨j, hj⟩ := hmem_loc hr; hmult j r hj hr,
    fun r hr hk2 ↦ ?_⟩
  · intro γ hγ; have hfrom : ∀ idx : Fin (n / 2 + 2), intervalSet n m γ = Set.Ioo (a idx) (b idx) →
        ∃! r, r ∈ intervalSet n m γ ∧ P.IsRoot r ∧ rootMultiplicity r P = 1 :=
      fun idx hIoo ↦ let ⟨r, hr, hu⟩ := hunique idx; ⟨r, ⟨hIoo ▸ hr.1, hr.2,
        hmult idx r hr.1 hr.2⟩, fun y hy ↦ hu y ⟨hIoo ▸ hy.1, hy.2.1⟩⟩
    have hn2 : 1 ≤ n / 2 := by omega
    rw [mem_sdiff, mem_singleton, modelIIIntervalIndexSet, mem_insert, mem_insert, mem_image] at hγ
    rcases hγ with ⟨rfl | hbp | ⟨k, hkIcc, rfl⟩, hne⟩
    · refine hfrom ⟨k₀ - 1, by omega⟩ ?_
      dsimp only [intervalSet, a, b, loIdx, hiIdx]
      split_ifs <;> try omega
      rw [show kappaIndex n m - 2 = 2 * (k₀ - 1) by omega,
        show kappaIndex n m = 2 * (k₀ - 1) + 2 by omega]
    · exact (hne hbp).elim
    · rw [mem_Icc] at hkIcc; by_cases hkk : 2 * k < kappaIndex n m
      · refine hfrom ⟨k - 1, by omega⟩ ?_
        dsimp only [intervalSet, a, b, loIdx, hiIdx]
        split_ifs <;> try omega
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
          show 2 * k = 2 * (k - 1) + 2 by omega]
      · refine hfrom ⟨k, by omega⟩ ?_
        dsimp only [intervalSet, a, b, loIdx, hiIdx]
        split_ifs <;> try omega
        rfl
  · let i1 : Fin (n / 2 + 2) := ⟨n / 2, by omega⟩; let i2 : Fin (n / 2 + 2) := ⟨n / 2 + 1, by omega⟩
    have h1 : a i1 = alpha n (n - 1) ∧ b i1 = betaPlus m 1 := by simp [a, b, i1]
    have h2 : a i2 = betaPlus m 1 ∧ b i2 = R := by simp [a, b, i2]
    obtain ⟨r₁, ⟨hr₁m, hr₁r⟩, hr₁u⟩ := hunique i1; obtain ⟨r₂, ⟨hr₂m, hr₂r⟩, hr₂u⟩ := hunique i2
    refine ⟨r₁, by rwa [← h1.1, ← h1.2], r₂, by simpa [h2.1] using hr₂m.1, hr₁r, hr₂r, ?_,
      hmult i1 r₁ hr₁m hr₁r, hmult i2 r₂ hr₂m hr₂r⟩
    intro r hr_bp hr_root; obtain ⟨j, hj⟩ := hmem_loc hr_root; by_cases hj1 : j = i1
    · exact .inl (hr₁u r ⟨hj1 ▸ hj, hr_root⟩)
    · by_cases hj2 : j = i2
      · exact .inr (hr₂u r ⟨hj2 ▸ hj, hr_root⟩)
      · set jv : ℕ := j.1
        have hj_lt : jv < n / 2 + 2 := j.isLt
        have hne1 : jv ≠ n / 2 := fun h ↦ hj1 (Fin.ext h)
        have hne2 : jv ≠ n / 2 + 1 := fun h ↦ hj2 (Fin.ext h)
        have hjlt : j.1 < n / 2 := by omega
        linarith [hj.2.trans_le (by simpa [h1.1] using hchain j i1 hjlt),
          (by simpa [intervalSet] using hr_bp : alpha n (n - 1) < r)]
  · obtain ⟨j, hj⟩ := hmem_loc hr; have hk01 : k₀ = 1 := (by omega)
    have h0 : a 0 = 0 ∧ b 0 = alpha n 2 := by
      simp [a, b, loIdx, hiIdx, hk01, show 0 < n / 2 by omega]
    exact (Nat.eq_zero_or_pos j.1).elim
      (fun hj0 ↦ .inl (by rw [show j = 0 from Fin.ext hj0, h0.1, h0.2] at hj; simpa [intervalSet,
        hk2] using hj)) (fun hp ↦ .inr ((h0.2 ▸ hchain 0 j (by simpa using hp)).trans_lt hj.1))
/-- Lemma 19: under `δ < δ₀ β⁺_{m,1}`, all `n + m` eigenvalues of `L_{G_p}` are real and
localized across the cycle even eigenvalues, `m - 2` copies of `1`, `n / 2` simple roots of
`reducedCharpoly` in `J_γ` (`γ ≠ β⁺`), and two simple roots in `J_{β⁺}`. -/
theorem lemma19_eigenvalue_localization {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (deltaVec : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ deltaVec j) (hpos : 0 < modSum deltaVec)
    (hglob : modSum deltaVec < deltaVec ⟨0, by omega⟩ * betaPlus m 1)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) :
    hasRealSpectrum (modelIIModifiedLaplacian n m deltaVec) ∧
      (modelIIModifiedLaplacian n m deltaVec).charpoly =
        (X - 1) ^ (m - 2) * evenCyclePoly n * reducedCharpoly n m (unitCutset n) deltaVec ∧
      ((evenCyclePoly n).roots.card = (n - 1) / 2 + 1 ∧
        ∀ x : ℝ, (evenCyclePoly n).IsRoot x ↔ ∃ k ≤ (n - 1) / 2, x = alpha n (2 * k)) ∧
      rootMultiplicity 1 ((X - 1 : ℝ[X]) ^ (m - 2)) = m - 2 ∧
      (∀ γ ∈ modelIIIntervalIndexSet n \ {.betaPlusIdx},
        ∃! r, r ∈ intervalSet n m γ ∧ (reducedCharpoly n m (unitCutset n) deltaVec).IsRoot r ∧
          rootMultiplicity r (reducedCharpoly n m (unitCutset n) deltaVec) = 1) ∧
      (∃ r₁ ∈ Set.Ioo (alpha n (n - 1)) (betaPlus m 1), ∃ r₂ ∈ Set.Ioi (betaPlus m 1),
          (reducedCharpoly n m (unitCutset n) deltaVec).IsRoot r₁ ∧
          (reducedCharpoly n m (unitCutset n) deltaVec).IsRoot r₂ ∧
          (∀ r ∈ intervalSet n m .betaPlusIdx,
            (reducedCharpoly n m (unitCutset n) deltaVec).IsRoot r → r = r₁ ∨ r = r₂) ∧
          rootMultiplicity r₁ (reducedCharpoly n m (unitCutset n) deltaVec) = 1 ∧
          rootMultiplicity r₂ (reducedCharpoly n m (unitCutset n) deltaVec) = 1) := by
  obtain ⟨hsplits, _, hJ, hbp, _, _⟩ :=
    modelII_reducedCharpoly_splits hn hm deltaVec hnn hpos hglob hbeta
  exact ⟨hasRealSpectrum_modelII_of_splits hn hm deltaVec hbeta hsplits,
    charpoly_modelII_eq_mul hn hm deltaVec hbeta, ⟨by
      rw [← natDegree_evenCyclePoly n, ← splits_iff_card_roots, evenCyclePoly_def]
      exact Splits.prod fun _ _ ↦ Splits.X_sub_C _, isRoot_evenCyclePoly_iff n⟩,
    by rw [show (X - 1 : ℝ[X]) = X - C (1 : ℝ) by simp, rootMultiplicity_X_sub_C_pow], hJ, hbp⟩
/-- Remark 13 of Lemma 19: multiplicity of `1` in `L_{G_p}` is `m - 1` iff `6 ∣ n` or `1` is a
root of `reducedCharpoly`, and `m - 2` otherwise. -/
theorem lemma19_remark13_rootMultiplicity_one {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (deltaVec : Fin m → ℝ) (hnn : ∀ j, 0 ≤ deltaVec j) (hpos : 0 < modSum deltaVec)
    (hglob : modSum deltaVec < deltaVec ⟨0, by omega⟩ * betaPlus m 1)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) :
    rootMultiplicity 1 (modelIIModifiedLaplacian n m deltaVec).charpoly =
      if 6 ∣ n ∨ (reducedCharpoly n m (unitCutset n) deltaVec).IsRoot 1 then m - 1 else m - 2 := by
  by_cases h6 : 6 ∣ n
  · rw [(rootMultiplicity_one_modelII_of_six_dvd hn hm h6 deltaVec hnn hpos).2,
      ite_eq_left_iff.mpr fun hc ↦ (hc (.inl h6)).elim]
  · have hE_not : ¬ (evenCyclePoly n).IsRoot 1 := by
      rw [isRoot_evenCyclePoly_iff]; rintro ⟨k, hk, heq⟩; have hθ := congrArg thetaTrig heq
      rw [thetaTrig_alpha (by omega) (by omega), show thetaTrig 1 = π / 3 by
        rw [thetaTrig_eq_arccos, show (1 - 1 / 2 : ℝ) = cos (π / 3) by rw [cos_pi_div_three]; ring]
        exact arccos_cos (by positivity) (by linarith [pi_pos])] at hθ
      have hn0 : (n : ℝ) ≠ 0 := (by positivity); field_simp [hn0, pi_ne_zero] at hθ
      exact h6 ⟨k, (by exact_mod_cast (show (6 * k : ℝ) = n by push_cast at hθ ⊢; linarith) :
        6 * k = n).symm⟩
    have hmon := (Matrix.charpoly_monic (modelIIModifiedLaplacian n m deltaVec)).ne_zero
    rw [charpoly_modelII_eq_mul hn hm deltaVec hbeta] at hmon ⊢
    rw [rootMultiplicity_mul hmon, rootMultiplicity_mul (left_ne_zero_of_mul hmon), show
      (X - 1 : ℝ[X]) = X - C (1 : ℝ) by simp, rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero hE_not, add_zero]
    by_cases hR : (reducedCharpoly n m (unitCutset n) deltaVec).IsRoot 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (.inr hR)).elim]; obtain ⟨-, -, -, -, hrm, -⟩ :=
        modelII_reducedCharpoly_splits hn hm deltaVec hnn hpos hglob hbeta; rw [hrm 1 hR]; omega
    · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h6 (Or.resolve_right hc hR)),
        rootMultiplicity_eq_zero hR, add_zero]
/-! ### 3. Theorems B and A (Models II and I) -/
private lemma mII_unmod_gap {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) :
    spectralGapRe (modelIIUnmodifiedLaplacian n m) = min (alpha n 2) (betaMinus m 1) := by
  change spectralGapRe (unmodifiedLaplacian n m (unitCutset n)) = _
  rw [spectralGapRe_unmodifiedLaplacian hn hm (unitCutset_pos (by omega)),
    cutsetSum_unitCutset (by omega)]
private lemma mII_gap_lt {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l)
    (h1 : alpha n 1 < betaMinus m 1) : spectralGapRe (modelIIModifiedLaplacian n m d) <
      spectralGapRe (modelIIUnmodifiedLaplacian n m) := by
  have gap_lt : ∀ {r b : ℝ}, 0 < r → r < b → (rP n m d).IsRoot r →
      spectralGapRe (modelIIModifiedLaplacian n m d) < b := fun {r b} hr0 hrb hroot ↦ by
    obtain ⟨hm0, hre, -⟩ := modifiedLaplacian_simple_zero_and_pos_gap (by omega : 0 < m)
      (unitCutset_nonneg n) (unitCutset_pos (by omega)) hnn
    refine ((spectralGapRe_characterizations (by simp [Fintype.card_sum]; omega) hm0
      hre).2.2.2.2.2.1 b).mpr ⟨(r : ℂ), ?_, Complex.ofReal_ne_zero.mpr hr0.ne', by simpa⟩
    change (r : ℂ) ∈ spectrumComplex (modelIIModifiedLaplacian n m d)
    rw [ofReal_mem_spectrumComplex_iff, charpoly_modelII_eq_mul hn hm d hbeta, IsRoot.def,
      eval_mul, hroot.eq_zero, mul_zero]
  rw [mII_unmod_gap hn hm]; rcases lt_or_gt_of_ne (hbeta 2 (by omega)).symm with h2 | h2
  · obtain ⟨r, hr, hrt⟩ := root_J_lt_kappa hn hm d hnn hpos hbeta (k := 1) le_rfl (by
      have := kappaIndex_spec hn hm hbeta
      have : kappaIndex n m ≠ 2 := mt (kappaIndex_eq_two_iff hn hm).mp (not_lt.mpr h2.le); omega)
    exact gap_lt ((alpha_pos (by omega) (by omega)).trans hr.1) (lt_min hr.2 (hr.2.trans h2)) hrt
  · have hk2 := (kappaIndex_eq_two_iff hn hm).mpr h2
    obtain ⟨r, hr, hrt⟩ := (root_J_betaMinus_sub hn hm d hnn hpos hbeta).1 (by rwa [hk2])
    rw [hk2] at hr
    exact gap_lt ((alpha_pos (by omega) (by omega)).trans hr.1) (lt_min (hr.2.trans h2) hr.2) hrt
private lemma eval_rP_βm_sgn {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ)
    (hnn : ∀ j, 0 ≤ d j) (hpos : 0 < modSum d) (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l)
    (hlt : betaMinus m 1 < alpha n 1) :
    0 < (-1 : ℝ) ^ ((n - 1) + (n - 1) / 2) * (rP n m d).eval (betaMinus m 1) := by
  set β := betaMinus m 1; set P := rP n m d
  have hk2 : kappaIndex n m = 2 := (kappaIndex_eq_two_iff hn hm).mpr
    (hlt.trans (alpha_lt_of_lt hn (by omega) (by omega)))
  have hE := sign_eval_evenCyclePoly (n := n) (k₀ := 1) (by omega) β (fun j hj ↦ by
      rcases Nat.lt_one_iff.mp hj with rfl; simpa using betaMinus_pos hm zero_lt_one)
    (fun j _ _ ↦ hlt.trans (alpha_lt_of_lt hn (by omega) (by omega)))
  rw [show (n - 1) / 2 + 1 - 1 = (n - 1) / 2 by omega] at hE
  have hrhs : 0 < (-1 : ℝ) ^ (n - 1) * ((evenCyclePoly n).eval β * P.eval β) := by
    rw [eval_reducedCharpoly_unit_betaMinus hn hm d hbeta]
    have h1 : 0 < (sin ((n : ℝ) * thetaTrig β) / sin (thetaTrig β)) *
        (modSum d - d ⟨0, by omega⟩ * β) := mul_pos (div_pos ((sin_n_theta_betaMinus_sign hn hm
      hbeta).1 (by rwa [hk2])) (sin_thetaTrig_pos (betaMinus_pos hm zero_lt_one)
      ((betaMinus_lt_one hm zero_le_one).trans (by norm_num))))
      (modSum_sub_delta0_mul_betaMinus_pos hm d hnn hpos)
    calc 0 < (sin ((n : ℝ) * thetaTrig β) / sin (thetaTrig β)) *
          (modSum d - d ⟨0, by omega⟩ * β) := h1
      _ = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
          ((sin ((n : ℝ) * thetaTrig β) / sin (thetaTrig β)) *
          (modSum d - d ⟨0, by omega⟩ * β)) := by rw [neg_one_pow_mul_self, one_mul]
      _ = (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (n - 1) *
          sin ((n : ℝ) * thetaTrig β) / sin (thetaTrig β) *
          (modSum d - d ⟨0, by omega⟩ * β)) := by ring
  have hE2 : 0 < ((evenCyclePoly n).eval β) ^ 2 :=
    sq_pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hE; exact lt_irrefl 0 hE
  have hprod : 0 < ((-1 : ℝ) ^ ((n - 1) + (n - 1) / 2) * P.eval β) *
      ((evenCyclePoly n).eval β) ^ 2 := by convert mul_pos hrhs hE using 1; rw [pow_add]; ring
  by_contra hle; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hE2.le]
private lemma mII_gap_gt {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (d : Fin m → ℝ) (hnn : ∀ j, 0 ≤ d j)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) (hlt : betaMinus m 1 < alpha n 1)
    (hreal : hasRealSpectrum (modelIIModifiedLaplacian n m d))
    (hP_gt : ∀ r : ℝ, (rP n m d).IsRoot r → betaMinus m 1 < r) :
    spectralGapRe (modelIIUnmodifiedLaplacian n m) <
      spectralGapRe (modelIIModifiedLaplacian n m d) := by
  rw [mII_unmod_gap hn hm, min_eq_right (hlt.le.trans (alpha_le_of_le hn (by omega) (by omega)))]
  obtain ⟨hm0, hre, -⟩ := modifiedLaplacian_simple_zero_and_pos_gap (by omega : 0 < m)
    (unitCutset_nonneg n) (unitCutset_pos (by omega)) hnn
  refine ((spectralGapRe_characterizations (by simp [Fintype.card_sum]; omega) hm0
    hre).2.2.2.2.2.2.1 _).mpr fun z hz hzne ↦ ?_
  have hzre : (z.re : ℂ) = z := Complex.ext rfl (hreal z hz).symm
  change z ∈ spectrumComplex (modelIIModifiedLaplacian n m d) at hz
  rw [← hzre, ofReal_mem_spectrumComplex_iff, charpoly_modelII_eq_mul hn hm d hbeta, IsRoot.def,
    eval_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_one, mul_eq_zero, mul_eq_zero,
    pow_eq_zero_iff (by omega : m - 2 ≠ 0), sub_eq_zero] at hz
  rcases hz with (h1 | hE) | hP
  · exact h1 ▸ betaMinus_lt_one hm zero_le_one
  · obtain ⟨k, _, heq⟩ := (isRoot_evenCyclePoly_iff n z.re).mp hE
    exact (Nat.eq_zero_or_pos k).elim (fun h0 ↦ absurd (hzre ▸ by simpa [h0] using heq) hzne)
      (fun hk1 ↦ heq ▸ hlt.trans (alpha_lt_of_lt hn (by omega) (by omega)))
  · exact hP_gt z.re hP
/-- Theorem B (Model II): local and global spectral-gap response for multi-edge modifications. -/
theorem theoremB_modelII {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hbeta : ∀ l < n, betaMinus m 1 ≠ alpha n l) :
    (∃ ε > 0, ∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j) → deltaVec ≠ 0 →
      modSum deltaVec < ε → hasRealSpectrum (modelIIModifiedLaplacian n m deltaVec) ∧
        (alpha n 1 < betaMinus m 1 → spectralGapRe (modelIIModifiedLaplacian n m deltaVec) <
          spectralGapRe (modelIIUnmodifiedLaplacian n m)) ∧ (betaMinus m 1 < alpha n 1 →
          spectralGapRe (modelIIUnmodifiedLaplacian n m) <
            spectralGapRe (modelIIModifiedLaplacian n m deltaVec))) ∧
    (∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j) → deltaVec ≠ 0 → alpha n 2 < betaMinus m 1 →
      spectralGapRe (modelIIModifiedLaplacian n m deltaVec) <
        spectralGapRe (modelIIUnmodifiedLaplacian n m)) ∧
    (∀ deltaVec : Fin m → ℝ, (∀ j, 0 ≤ deltaVec j) → deltaVec ≠ 0 →
      modSum deltaVec < deltaVec ⟨0, by omega⟩ * betaPlus m 1 →
        hasRealSpectrum (modelIIModifiedLaplacian n m deltaVec) ∧ (alpha n 1 < betaMinus m 1 →
          spectralGapRe (modelIIModifiedLaplacian n m deltaVec) <
            spectralGapRe (modelIIUnmodifiedLaplacian n m)) ∧ (betaMinus m 1 < alpha n 1 →
          spectralGapRe (modelIIUnmodifiedLaplacian n m) <
            spectralGapRe (modelIIModifiedLaplacian n m deltaVec))) := by
  have hbetaLe : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l := fun l hl ↦ (lt_or_eq_of_le hl).elim (hbeta l)
    fun h ↦ by subst h; rw [alpha_self (by omega)]; linarith [betaMinus_lt_one hm zero_le_one]
  have hw1 := cutsetSum_unitCutset (by omega : 1 ≤ n); have hw0 := unitCutset_pos (n :=
    n) (by omega)
  have hbeta' : ∀ l ≤ n, betaMinus m (cutsetSum (unitCutset n)) ≠ alpha n l := by rwa [hw1]
  refine ⟨?_, fun d hnn hne h2 ↦ mII_gap_lt hn hm d hnn (modSum_pos_of_ne hnn hne) hbetaLe
    ((alpha_lt_of_lt hn (by omega) (by omega)).trans h2), ?_⟩
  · obtain ⟨η, hη, _, hdisj⟩ := exists_pos_pairwiseDisjoint_unmodRoots n m (unitCutset n)
      (alpha_pos (n := n) (l := 1) (by omega) (by omega))
    obtain ⟨ε, hε, hloc⟩ := exists_pos_forall_local_reducedCharpoly hn hm hw0 hbeta' hη hdisj
    refine ⟨ε, hε, fun d hnn hne hsum ↦ ?_⟩; have hpos := modSum_pos_of_ne hnn hne
    obtain ⟨hreal, hunique, hspec, hsigns⟩ := hloc d hnn hsum
    refine ⟨hreal, mII_gap_lt hn hm d hnn hpos hbetaLe,
      fun hlt ↦ mII_gap_gt hn hm d hnn hbetaLe hlt hreal fun x hxP ↦ ?_⟩
    obtain ⟨-, hz_cases⟩ := hspec (x : ℂ) (by rw [ofReal_mem_spectrumComplex_iff,
      charpoly_modifiedLaplacian_eq_mul_reducedCharpoly hn hm hw0 d hbeta', IsRoot.def, eval_mul,
      hxP.eq_zero, mul_zero]); simp only [Complex.ofReal_re] at hz_cases
    have hβU : betaMinus m 1 ∈ unmodRoots n m (unitCutset n) :=
      (mem_unmodRoots_iff hn hm hw0.le _).mpr (.inl (by rw [hw1]))
    have hr_ge : ∀ s ∈ unmodRoots n m (unitCutset n), betaMinus m 1 ≤ s := fun s hs ↦ by
      rcases (mem_unmodRoots_iff hn hm hw0.le s).mp hs with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨_, rfl⟩
      exacts [hw1 ▸ le_rfl, (betaMinus_lt_betaPlus hm zero_le_one).le.trans (by rw [hw1]),
        by rw [mem_Icc] at hk; exact hlt.le.trans (alpha_le_of_le hn (by omega) (by omega)),
        (betaMinus_lt_one hm zero_le_one).le.trans (by norm_num)]
    have hsep : ∀ s ∈ unmodRoots n m (unitCutset n), betaMinus m 1 < s →
        betaMinus m 1 + η < s - η := fun s hsU hlt_s ↦ by
      by_contra hle; exact Set.disjoint_left.mp (hdisj hβU hsU hlt_s.ne) ⟨by linarith, le_rfl⟩
        ⟨by linarith, by linarith⟩
    rcases hz_cases with rfl | ⟨k, _, rfl⟩ | ⟨r, hrU, hxr⟩
    · exact betaMinus_lt_one hm zero_le_one
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hm0 := (rootMultiplicity_zero_modelII (n := n) (m := m) (by omega) (by omega) d hnn).2
        have hmon := (Matrix.charpoly_monic (modelIIModifiedLaplacian n m d)).ne_zero
        rw [charpoly_modelII_eq_mul hn hm d hbetaLe] at hm0 hmon
        have hE := (rootMultiplicity_pos (right_ne_zero_of_mul (left_ne_zero_of_mul hmon))).mpr
          ((isRoot_evenCyclePoly_iff n 0).mpr ⟨0, Nat.zero_le _, by simp⟩)
        have hP := (rootMultiplicity_pos (right_ne_zero_of_mul hmon)).mpr (by simpa using hxP)
        rw [rootMultiplicity_mul hmon,
          rootMultiplicity_mul (left_ne_zero_of_mul hmon)] at hm0; omega
      · exact hlt.trans (alpha_lt_of_lt hn (by omega) (by omega))
    · rcases eq_or_lt_of_le (hr_ge r hrU) with rfl | hrs
      · set β := betaMinus m 1; set U := unmodRoots n m (unitCutset n); set P₀ := rP n m 0
        have hP₀_sgn : 0 < (-1 : ℝ) ^ (n / 2 + 1) * P₀.eval (β + η) := by
          have hcard := card_unmodRoots hn hm hw0 hbeta'
          rw [show P₀ = ∏ s ∈ U, (X - C s) from hcard.2, eval_prod, ← mul_prod_erase _ _ hβU]
          simp only [eval_sub, eval_X, eval_C, add_sub_cancel_left]
          rw [prod_congr rfl fun s _ ↦ show β + η - s = (-1 : ℝ) * (s - (β + η)) by ring,
            prod_mul_distrib, prod_const, card_erase_of_mem hβU, hcard.1,
            show n / 2 + 2 - 1 = n / 2 + 1 by omega,
            show (-1 : ℝ) ^ (n / 2 + 1) * (η * ((-1 : ℝ) ^ (n / 2 + 1) *
              ∏ x ∈ U.erase β, (x - (β + η)))) =
              ((-1 : ℝ) ^ (n / 2 + 1) * (-1 : ℝ) ^ (n / 2 + 1)) *
              (η * ∏ x ∈ U.erase β, (x - (β + η))) by ring,
            neg_one_pow_mul_self, one_mul]
          exact mul_pos hη (prod_pos fun s hs ↦ let ⟨hsβ, hsU⟩ := mem_erase.mp hs; by
            linarith [hsep s hsU (lt_of_le_of_ne (hr_ge s hsU) hsβ.symm)])
        have hmul := mul_pos (eval_rP_βm_sgn hn hm d hnn hpos hbetaLe hlt) hP₀_sgn
        rw [mul_mul_mul_comm, ← pow_add, show (n - 1) + (n - 1) / 2 + (n / 2 + 1) =
          2 * (n - 1) + 1 by omega, show (-1 : ℝ) ^ (2 * (n - 1) + 1) = -1 by
          rw [pow_add, pow_mul]; norm_num, neg_one_mul, neg_pos] at hmul
        exact (unique_root_lt_or_gt_of_eval_mul hη (hunique β hβU) ⟨hxr, hxP⟩
          (hsigns β hβU).1 (hsigns β hβU).2).2.2 hmul
      · linarith [hsep r hrU hrs, hxr.1]
  · intro d hnn hne hglob; have hpos := modSum_pos_of_ne hnn hne
    obtain ⟨hsplits, -, hJ, -, hrm, hroot_gt⟩ :=
      modelII_reducedCharpoly_splits hn hm d hnn hpos hglob hbetaLe
    have hreal := hasRealSpectrum_modelII_of_splits hn hm d hbetaLe hsplits
    refine ⟨hreal, mII_gap_lt hn hm d hnn hpos hbetaLe,
      fun hlt ↦ mII_gap_gt hn hm d hnn hbetaLe hlt hreal fun x hxP ↦ ?_⟩
    have hk2 := (kappaIndex_eq_two_iff hn hm).mpr
      (hlt.trans (alpha_lt_of_lt hn (by omega) (by omega)))
    rcases hroot_gt x hxP hk2 with hmem | hgt2
    · obtain ⟨r', hr', hrt'⟩ := (root_J_betaMinus_sub hn hm d hnn hpos hbetaLe).2 (by rwa [hk2])
      rw [hk2] at hr'; have hm' := hJ .betaMinusIdx (by simp [modelIIIntervalIndexSet])
      exact (hm'.unique ⟨hmem, hxP, hrm x hxP⟩ ⟨by
        simpa [intervalSet, hk2] using ⟨(betaMinus_pos hm zero_lt_one).trans hr'.1,
          hr'.2.trans (alpha_lt_of_lt hn (by omega) (by omega))⟩, hrt', hrm r' hrt'⟩) ▸ hr'.1
    · exact (hlt.trans (alpha_lt_of_lt hn (by omega) (by omega))).trans hgt2
/-- Theorem A (Model I): single-edge hub modification `δ₀ > 0` preserves real spectrum and shifts
the spectral gap down if `α_1 < β⁻_{m,1}` or up if `β⁻_{m,1} < α_1`. -/
theorem theoremA_modelI {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) {delta0 : ℝ} (hdelta : 0 < delta0) :
    hasRealSpectrum (modelIModifiedLaplacian n m delta0) ∧ (alpha n 1 < betaMinus m 1 →
      spectralGapRe (modelIModifiedLaplacian n m delta0) <
        spectralGapRe (modelIIUnmodifiedLaplacian n m)) ∧ (betaMinus m 1 < alpha n 1 →
      spectralGapRe (modelIIUnmodifiedLaplacian n m) <
        spectralGapRe (modelIModifiedLaplacian n m delta0)) :=
  (theoremB_modelII hn hm (fun l hl ↦ hbeta l hl.le)).2.2 (hubMod m delta0)
    (hubMod_nonneg hdelta.le) (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp at this; linarith)
    (by rw [modSum_hubMod (by omega), hubMod_apply, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
        exact lt_mul_of_one_lt_right hdelta
          ((by norm_num : (1 : ℝ) < 4).trans (four_lt_betaPlus hm zero_lt_one)))

/-! ### 4. Critical Cycle Size `n_c`, `n_c^*`, Asymptotics, and Lorenz/Rössler Regimes -/
/-- Critical cycle size `n_c(m, w) = π / arccos(1 - β⁻_{m,w} / 2)` and `n_c^*(m, w) = 2 n_c`. -/
noncomputable def criticalCycleSize (m : ℕ) (w : ℝ) : ℝ := π / arccos (1 - betaMinus m w / 2)
lemma criticalCycleSize_def (m : ℕ) (w : ℝ) :
    criticalCycleSize m w = π / arccos (1 - betaMinus m w / 2) := rfl
/-- Upper critical cycle size `n_c^*(m, w) = 2 n_c(m, w)`. -/
noncomputable def criticalCycleSizeStar (m : ℕ) (w : ℝ) : ℝ := 2 * criticalCycleSize m w
lemma criticalCycleSizeStar_def (m : ℕ) (w : ℝ) :
    criticalCycleSizeStar m w = 2 * criticalCycleSize m w := rfl
private lemma arccos_βm_bounds {m : ℕ} {w : ℝ} (hm : 4 ≤ m) (hw : 0 < w) :
    let θ := arccos (1 - betaMinus m w / 2); 0 < θ ∧ θ < π ∧ 2 * (1 - cos θ) = betaMinus m w := by
  have hb0 := betaMinus_pos hm hw
  have hb4 : betaMinus m w < 4 := (betaMinus_lt_one hm hw.le).trans (by norm_num)
  rw [← thetaTrig_eq_arccos]
  exact ⟨thetaTrig_pos hb0, thetaTrig_lt_pi hb4, two_mul_one_sub_cos_thetaTrig hb0.le hb4.le⟩
private lemma alpha_lt_βm_iff {n m : ℕ} (k : ℕ) {w : ℝ} (hn : 3 ≤ n) (hk : k ≤ n) (hm : 4 ≤ m)
    (hw : 0 < w) : (alpha n k < betaMinus m w ↔ ((k : ℝ) * π) / arccos (1 - betaMinus m w / 2) <
      (n : ℝ)) ∧ (betaMinus m w < alpha n k ↔
      (n : ℝ) < ((k : ℝ) * π) / arccos (1 - betaMinus m w / 2)) := by
  obtain ⟨hθ0, hθpi, hβ⟩ := arccos_βm_bounds hm hw
  set θ := arccos (1 - betaMinus m w / 2); have hn_pos : (0 : ℝ) < n := (by positivity)
  have hpi_n : (k : ℝ) * π / n ≤ π := (div_le_iff₀ hn_pos).mpr
    (by nlinarith [pi_pos, Nat.cast_le (α := ℝ).mpr hk])
  exact ⟨by rw [show alpha n k < betaMinus m w ↔ cos θ < cos ((k : ℝ) * π / n) by
        rw [alpha_def, ← hβ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      strictAntiOn_cos.lt_iff_gt ⟨hθ0.le, hθpi.le⟩ ⟨by positivity, hpi_n⟩,
      div_lt_iff₀ hn_pos, div_lt_iff₀ hθ0, mul_comm (n : ℝ) θ],
    by rw [show betaMinus m w < alpha n k ↔ cos ((k : ℝ) * π / n) < cos θ by
        rw [alpha_def, ← hβ]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      strictAntiOn_cos.lt_iff_gt ⟨by positivity, hpi_n⟩ ⟨hθ0.le, hθpi.le⟩,
      lt_div_iff₀ hn_pos, lt_div_iff₀ hθ0, mul_comm (n : ℝ) θ]⟩
theorem alpha_one_lt_betaMinus_iff_criticalCycleSize {n m : ℕ} {w : ℝ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hw : 0 < w) : alpha n 1 < betaMinus m w ↔ criticalCycleSize m w < (n : ℝ) := by
  simpa [criticalCycleSize_def] using (alpha_lt_βm_iff 1 hn (by omega) hm hw).1
theorem betaMinus_lt_alpha_one_iff_criticalCycleSize {n m : ℕ} {w : ℝ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hw : 0 < w) : betaMinus m w < alpha n 1 ↔ (n : ℝ) < criticalCycleSize m w := by
  simpa [criticalCycleSize_def] using (alpha_lt_βm_iff 1 hn (by omega) hm hw).2
theorem alpha_two_lt_betaMinus_iff_criticalCycleSizeStar {n m : ℕ} {w : ℝ} (hn : 3 ≤ n)
    (hm : 4 ≤ m) (hw : 0 < w) :
    alpha n 2 < betaMinus m w ↔ criticalCycleSizeStar m w < (n : ℝ) := by
  have h := (alpha_lt_βm_iff 2 hn (by omega) hm hw).1
  push_cast at h; simpa [criticalCycleSizeStar_def, criticalCycleSize_def, mul_div_assoc] using h
theorem theoremA_iff_criticalCycleSize {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m)
    (hbeta : ∀ l ≤ n, betaMinus m 1 ≠ alpha n l) {delta0 : ℝ} (hdelta : 0 < delta0) :
    spectralGapRe (modelIModifiedLaplacian n m delta0) <
        spectralGapRe (modelIIUnmodifiedLaplacian n m) ↔ criticalCycleSize m 1 ≤ (n : ℝ) := by
  have hne : (n : ℝ) ≠ criticalCycleSize m 1 := fun heq ↦ by
    obtain ⟨hθ0, -, hβ⟩ := arccos_βm_bounds hm zero_lt_one
    rw [criticalCycleSize_def, eq_div_iff hθ0.ne'] at heq
    have hθ : arccos (1 - betaMinus m 1 / 2) = π / n :=
      (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr (by linarith)
    apply hbeta 1 (by omega); rw [← hβ, hθ, alpha_def, Nat.cast_one, one_mul]
  have hA := theoremA_modelI hn hm hbeta hdelta
  refine ⟨fun hgap ↦ by by_contra hnot; exact lt_asymm hgap (hA.2.2
    ((betaMinus_lt_alpha_one_iff_criticalCycleSize hn hm zero_lt_one).mpr (lt_of_not_ge hnot))),
    fun hle ↦ hA.2.1 ((alpha_one_lt_betaMinus_iff_criticalCycleSize hn hm zero_lt_one).mpr
      (lt_of_le_of_ne hle hne.symm))⟩
theorem tendsto_criticalCycleSize_div_sqrt : Filter.Tendsto (fun m : ℕ ↦
    criticalCycleSize m 1 / (π * sqrt ((m : ℝ) + 1))) Filter.atTop (nhds 1) := by
  have hb_tend : Filter.Tendsto (fun m : ℕ ↦ betaMinus m 1) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ (betaMinus_pos hm zero_lt_one).le⟩)
      (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ (le_div_iff₀ (by positivity : (0 : ℝ) < m)).mpr
        (by nlinarith [betaMinus_mul_betaPlus hm zero_le_one, natCast_lt_betaPlus hm zero_lt_one,
          betaMinus_pos hm zero_lt_one])⟩)
  have hprod : Filter.Tendsto (fun m : ℕ ↦ betaMinus m 1 * ((m : ℝ) + 1)) Filter.atTop (nhds 1) :=
    Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ by
      have hbp := betaMinus_add_betaPlus m 1
      have hbm := betaMinus_mul_betaPlus hm zero_le_one
      calc betaMinus m 1 ^ 2 + 1 = betaMinus m 1 * (betaMinus m 1 + betaPlus m 1) := by
            linear_combination -hbm
        _ = betaMinus m 1 * ((m : ℝ) + 1) := by rw [hbp]⟩)
      (by simpa using (hb_tend.pow 2).add (tendsto_const_nhds (x := (1 : ℝ))))
  have hθ_tend : Filter.Tendsto (fun m : ℕ ↦ arccos (1 - betaMinus m 1 / 2) / 2) Filter.atTop
      (nhds 0) := by simpa [arccos_one] using (continuous_arccos.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hb_tend.div_const 2))).div_const 2
  have hsl : Filter.Tendsto (fun y ↦ sin y / y) (𝓝[≠] 0) (nhds 1) := by
    simpa [cos_zero] using (hasDerivAt_sin 0).tendsto_slope.congr fun y ↦ by
      rw [slope_def_field, sub_zero, sin_zero, sub_zero, div_eq_inv_mul]
  have hsin := hsl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_tend
    (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ Set.mem_compl_singleton_iff.mpr
      (by have := (arccos_βm_bounds hm zero_lt_one).1; positivity)⟩))
  have hcomb := hsin.div hprod.sqrt (by norm_num : sqrt 1 ≠ 0); rw [sqrt_one, div_one] at hcomb
  refine hcomb.congr' (Filter.eventually_atTop.mpr ⟨4, fun m hm ↦ ?_⟩)
  obtain ⟨hθ0, hθpi, hβ⟩ := arccos_βm_bounds hm zero_lt_one; set θ := arccos (1 - betaMinus m 1 / 2)
  have hsin_pos : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hsq : sqrt (betaMinus m 1 * ((m : ℝ) + 1)) = 2 * sin (θ / 2) * sqrt ((m : ℝ) + 1) := by
    rw [show betaMinus m 1 = (2 * sin (θ / 2)) ^ 2 by
      rw [← hβ, mul_pow, sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring]; ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity)]
  change (sin (θ / 2) / (θ / 2)) / sqrt (betaMinus m 1 * ((m : ℝ) + 1)) =
    (π / θ) / (π * sqrt ((m : ℝ) + 1))
  rw [hsq]; field_simp [pi_ne_zero, hθ0.ne', hsin_pos.ne',
    (sqrt_pos.mpr (by positivity : 0 < (m : ℝ) + 1)).ne']
theorem tendsto_criticalCycleSizeStar_div_sqrt : Filter.Tendsto (fun m : ℕ ↦
    criticalCycleSizeStar m 1 / (2 * π * sqrt ((m : ℝ) + 1))) Filter.atTop (nhds 1) :=
  tendsto_criticalCycleSize_div_sqrt.congr fun m ↦ by rw [criticalCycleSizeStar_def]; ring
private lemma euc3_coord_smooth (k : Fin 3) :
    ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) := contDiff_piLp_apply 2
/-- Lorenz vector field `(σ(y - x), x(γ - z) - y, xy - βz)` with `(σ, γ, β) = (10, 28, 8/3)`. -/
noncomputable def lorenzDynamics : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v ↦
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![10 * (v 1 - v 0), v 0 * (28 - v 2) - v 1,
    v 0 * v 1 - (8 / 3 : ℝ) * v 2]
theorem contDiff_lorenzDynamics : ContDiff ℝ ⊤ lorenzDynamics := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi' fun i ↦ ?_)
  have hc := euc3_coord_smooth; rcases i with ⟨_ | _ | _ | _, hi⟩
  · simpa using contDiff_const.mul ((hc 1).sub (hc 0))
  · simpa using ((hc 0).mul (contDiff_const.sub (hc 2))).sub (hc 1)
  · simpa using ((hc 0).mul (hc 1)).sub (contDiff_const.mul (hc 2))
  · omega
/-- Rössler vector field `(-y - z, x + 0.2 y, 0.2 + z(x - 5.7))`. -/
noncomputable def rosslerDynamics : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v ↦
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-v 1 - v 2, v 0 + (1 / 5 : ℝ) * v 1,
    (1 / 5 : ℝ) + v 2 * (v 0 - (57 / 10 : ℝ))]
theorem contDiff_rosslerDynamics : ContDiff ℝ ⊤ rosslerDynamics := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi' fun i ↦ ?_)
  have hc := euc3_coord_smooth; rcases i with ⟨_ | _ | _ | _, hi⟩
  · simpa using (hc 1).neg.sub (hc 2)
  · simpa using (hc 0).add (contDiff_const.mul (hc 1))
  · simpa using contDiff_const.add ((hc 2).mul ((hc 0).sub contDiff_const))
  · omega
private lemma regime_ones_valid {m : ℕ} (hm : 4 ≤ m) : let d : Fin m → ℝ := fun _ ↦ 1
    (∀ j, 0 ≤ d j) ∧ d ≠ 0 ∧ modSum d < d ⟨0, by omega⟩ * betaPlus m 1 :=
  ⟨fun _ ↦ zero_le_one, fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩), by
    simpa [modSum_def] using natCast_lt_betaPlus hm zero_lt_one⟩
private lemma βm_lt_inv_nat {m : ℕ} (hm : 4 ≤ m) : betaMinus m 1 < 1 / (m : ℝ) := by
  refine ((starQuad_lt_zero_iff hm zero_le_one).mp ?_).1; rw [starQuad_def]
  have hm4 : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  rw [show (1 / (m : ℝ)) ^ 2 - ((m : ℝ) + 1) * (1 / (m : ℝ)) + 1 = (1 - (m : ℝ)) / (m : ℝ) ^ 2 by
    field_simp; ring]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
private lemma enh_bounds_lt {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (c : ℝ) (hc0 : 0 < c)
    (hcube : c < 3.14 / (2 * (n : ℝ)) - (3.15 / (2 * (n : ℝ))) ^ 3 / 6)
    (hinv : 1 / (m : ℝ) < 4 * c ^ 2) :
    betaMinus m 1 < alpha n 1 ∧ ∀ l ≤ n, betaMinus m 1 ≠ alpha n l := by
  set x := π / (2 * (n : ℝ)); have hx0 : 0 < x := (by positivity)
  have ha : 3.14 / (2 * (n : ℝ)) ≤ x := div_le_div_of_nonneg_right pi_gt_d2.le (by positivity)
  have hb : x ≤ 3.15 / (2 * (n : ℝ)) := div_le_div_of_nonneg_right pi_lt_d2.le (by positivity)
  have hc_lt : c < sin x := by linarith [sin_gt_sub_cube hx0, pow_le_pow_left₀ hx0.le hb 3]
  have hal : alpha n 1 = 4 * sin x ^ 2 := by
    rw [alpha_def, sin_sq_eq_half_sub, show 2 * x = (1 : ℝ) * π / n by dsimp [x]; ring,
      Nat.cast_one]; ring
  have hlt : betaMinus m 1 < alpha n 1 := (βm_lt_inv_nat hm).trans
    (by rw [hal]; nlinarith [sq_nonneg (sin x - c)])
  refine ⟨hlt, fun l hl ↦ (Nat.eq_zero_or_pos l).elim
    (fun h0 ↦ h0 ▸ (alpha_zero n).symm ▸ (betaMinus_pos hm zero_lt_one).ne')
    (fun hl1 ↦ by linarith [alpha_le_of_le hn hl1 hl])⟩
private lemma enh_of_bounds {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (c : ℝ) (hc0 : 0 < c)
    (hcube : c < 3.14 / (2 * (n : ℝ)) - (3.15 / (2 * (n : ℝ))) ^ 3 / 6)
    (hinv : 1 / (m : ℝ) < 4 * c ^ 2) : hasRealSpectrum (modelIIModifiedLaplacian n m (fun _ ↦ 1)) ∧
      spectralGapRe (modelIIUnmodifiedLaplacian n m) <
        spectralGapRe (modelIIModifiedLaplacian n m (fun _ ↦ 1)) := by
  obtain ⟨hlt, hbeta⟩ := enh_bounds_lt hn hm c hc0 hcube hinv
  obtain ⟨hnn, hne, hglob⟩ := regime_ones_valid hm
  have hB := (theoremB_modelII hn hm (fun l hl ↦ hbeta l hl.le)).2.2 _ hnn hne hglob
  exact ⟨hB.1, hB.2.2 hlt⟩
private lemma sync_enh_of_gap {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {rho : ℝ} (hrho : 0 < rho)
    (hgap : spectralGapRe (modelIIUnmodifiedLaplacian n m) <
      spectralGapRe (modelIIModifiedLaplacian n m (fun _ ↦ 1))) :
    IsMoreSynchronizable (modifiedWeightMatrix n m (unitCutset n) (fun _ ↦ 1)) rho
      (unmodifiedWeightMatrix n m (unitCutset n)) rho :=
  (isMoreSynchronizable_iff_spectralGapRe_gt hrho (modifiedLaplacian_simple_zero_and_pos_gap hm
    (unitCutset_nonneg n) (unitCutset_pos hn) (fun _ : Fin m ↦ zero_le_one)).2.2
    (unmodifiedLaplacian_simple_zero_and_pos_gap hm (unitCutset_nonneg n)
      (unitCutset_pos hn)).2.2).mpr hgap
private lemma hindrance_15_15_bounds :
    alpha 15 1 < betaMinus 15 1 ∧ ∀ l ≤ 15, betaMinus 15 1 ≠ alpha 15 l := by
  have hb_lo : (1 / 16 : ℝ) < betaMinus 15 1 := by
    have h4 := four_lt_betaPlus (m := 15) (w := 1) (by omega) zero_lt_one
    have hsq : 0 < starQuad 15 1 (1 / 16) := by rw [starQuad_def]; norm_num
    rw [starQuad_eq_mul_sub (by omega) zero_le_one] at hsq
    by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 / 16 -
      betaMinus 15 1) (by linarith : 1 / 16 - betaPlus 15 1 ≤ 0)]
  have ha1_lt : alpha 15 1 < 1 / 16 := by
    have hcos := one_sub_sq_div_two_lt_cos (x := π / 15) (by positivity)
    rw [alpha_def, Nat.cast_one, one_mul]; push_cast
    nlinarith [pi_pos, pi_lt_d2, show (3.15 / 15 : ℝ) ^ 2 < 1 / 16 by norm_num]
  have ha2_gt : (1 / 15 : ℝ) < alpha 15 2 := by
    have hcos := cos_le_one_sub_mul_cos_sq (x := 2 * π / 15)
      (by rw [abs_of_nonneg (by positivity)]; nlinarith [pi_pos])
    have hsub : 2 / π ^ 2 * (2 * π / 15) ^ 2 = 8 / 225 := by field_simp [pi_ne_zero]; ring
    rw [alpha_def]; push_cast; linarith [show (1 / 15 : ℝ) < 16 / 225 by norm_num]
  have hb_hi := βm_lt_inv_nat (m := 15) (by omega)
  exact ⟨ha1_lt.trans hb_lo, fun l hl ↦ (le_or_gt l 1).elim
    (fun hl1 ↦ by linarith [alpha_le_of_le (n := 15) (by omega) hl1 (by omega)])
    (fun hl2 ↦ by linarith [alpha_le_of_le (n := 15) (by omega) (by omega : 2 ≤ l) hl])⟩
/-- Section 2.2 / Appendix A `(15, 15)` hindrance regime: `α_1 < β⁻_{15,1} < α_2`, `δ < β⁺`. -/
theorem spectralGapRe_modelII_15_15_hindrance :
    hasRealSpectrum (modelIIModifiedLaplacian 15 15 (fun _ ↦ 1)) ∧
      spectralGapRe (modelIIModifiedLaplacian 15 15 (fun _ ↦ 1)) <
        spectralGapRe (modelIIUnmodifiedLaplacian 15 15) := by
  obtain ⟨hlt, hbeta⟩ := hindrance_15_15_bounds
  obtain ⟨hnn, hne, hglob⟩ := regime_ones_valid (m := 15) (by omega)
  have hB := (theoremB_modelII (by omega) (by omega) (fun l hl ↦ hbeta l hl.le)).2.2 _ hnn hne hglob
  exact ⟨hB.1, hB.2.1 hlt⟩
theorem isMoreSynchronizable_modelII_15_15_hindrance {rho : ℝ} (hrho : 0 < rho) :
    IsMoreSynchronizable (unmodifiedWeightMatrix 15 15 (unitCutset 15)) rho
      (modifiedWeightMatrix 15 15 (unitCutset 15) (fun _ ↦ 1)) rho :=
  (isMoreSynchronizable_iff_spectralGapRe_gt hrho (unmodifiedLaplacian_simple_zero_and_pos_gap
    (by omega : 0 < 15) (unitCutset_nonneg 15) (unitCutset_pos (by omega))).2.2
    (modifiedLaplacian_simple_zero_and_pos_gap (by omega : 0 < 15) (unitCutset_nonneg 15)
      (unitCutset_pos (by omega)) (fun _ : Fin 15 ↦ zero_le_one)).2.2).mpr
    spectralGapRe_modelII_15_15_hindrance.2
/-- Section 2.3 `(9, 15)` and Appendix A.2 `(10, 20)` enhancement regimes. -/
theorem spectralGapRe_modelII_9_15_enhancement :
    hasRealSpectrum (modelIIModifiedLaplacian 9 15 (fun _ ↦ 1)) ∧
      spectralGapRe (modelIIUnmodifiedLaplacian 9 15) <
        spectralGapRe (modelIIModifiedLaplacian 9 15 (fun _ ↦ 1)) :=
  enh_of_bounds (by omega) (by omega) 0.173 (by norm_num) (by norm_num) (by norm_num)
theorem isMoreSynchronizable_modelII_9_15_enhancement {rho : ℝ} (hrho : 0 < rho) :
    IsMoreSynchronizable (modifiedWeightMatrix 9 15 (unitCutset 9) (fun _ ↦ 1)) rho
      (unmodifiedWeightMatrix 9 15 (unitCutset 9)) rho :=
  sync_enh_of_gap (by omega) (by omega) hrho spectralGapRe_modelII_9_15_enhancement.2
theorem spectralGapRe_modelII_10_20_enhancement :
    hasRealSpectrum (modelIIModifiedLaplacian 10 20 (fun _ ↦ 1)) ∧
      spectralGapRe (modelIIUnmodifiedLaplacian 10 20) <
        spectralGapRe (modelIIModifiedLaplacian 10 20 (fun _ ↦ 1)) :=
  enh_of_bounds (by omega) (by omega) 0.156 (by norm_num) (by norm_num) (by norm_num)
theorem isMoreSynchronizable_modelII_10_20_enhancement {rho : ℝ} (hrho : 0 < rho) :
    IsMoreSynchronizable (modifiedWeightMatrix 10 20 (unitCutset 10) (fun _ ↦ 1)) rho
      (unmodifiedWeightMatrix 10 20 (unitCutset 10)) rho :=
  sync_enh_of_gap (by omega) (by omega) hrho spectralGapRe_modelII_10_20_enhancement.2
/-- Non-vacuity witnesses for Model I (`theoremA_modelI`) hindrance and enhancement branches. -/
theorem witness_modelI_hindrance :
    alpha 15 1 < betaMinus 15 1 ∧ (∀ l ≤ 15, betaMinus 15 1 ≠ alpha 15 l) ∧
      hasRealSpectrum (modelIModifiedLaplacian 15 15 1) ∧
      spectralGapRe (modelIModifiedLaplacian 15 15 1) <
        spectralGapRe (modelIIUnmodifiedLaplacian 15 15) := by
  obtain ⟨hlt, hbeta⟩ := hindrance_15_15_bounds
  have hA := theoremA_modelI (n := 15) (m := 15) (by omega) (by omega) hbeta zero_lt_one
  exact ⟨hlt, hbeta, hA.1, hA.2.1 hlt⟩
theorem witness_modelI_enhancement :
    betaMinus 15 1 < alpha 9 1 ∧ (∀ l ≤ 9, betaMinus 15 1 ≠ alpha 9 l) ∧
      hasRealSpectrum (modelIModifiedLaplacian 9 15 1) ∧
      spectralGapRe (modelIIUnmodifiedLaplacian 9 15) <
        spectralGapRe (modelIModifiedLaplacian 9 15 1) := by
  obtain ⟨hlt, hbeta⟩ := enh_bounds_lt (n := 9) (m := 15) (by omega) (by omega) 0.173
    (by norm_num) (by norm_num) (by norm_num)
  have hA := theoremA_modelI (n := 9) (m := 15) (by omega) (by omega) hbeta zero_lt_one
  exact ⟨hlt, hbeta, hA.1, hA.2.2 hlt⟩
end Papers.arxiv_2409_01244
