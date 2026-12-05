module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.StrategicReproducibility
public import Papers.arxiv_2401_09583.DiagonalVariance
public import Papers.arxiv_2401_09583.RomegaSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2401_09583.RomegaBlockEmbed

/-!
# Orthogonal Reduction to Diagonal Operators and the Factorization Property on `R_ω^{p,0}`

This module formalizes Section 5's two main theorems (`\label{thm1}` and
`\label{large diagonal theorem}`, `R_omega_p.tex:1026-1177`) of `arXiv:2401.09583` under standard
Lean axioms:
- `exists_diag_orthogFactorWithError` (Theorem 5.6 / `\label{thm1}`)
- `isKFactorOfId_of_largeDiagonal` (Theorem 5.7 / `\label{large diagonal theorem}`)
- `hasFactorizationProperty_romegaBasis` (factorization property of `romegaBasis`).

## Source correspondence

Formalizes Theorem 5.6 (`\label{thm1}`, `R_omega_p.tex:1026-1144`) and Theorem 5.7
(`\label{large diagonal theorem}`, `R_omega_p.tex:1147-1177`) of `arXiv:2401.09583`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Parameter sequences and logarithmic bounds -/

private def kSeq (p Γ ε : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.ceil (burkholderPStar p *
      (53 * ((n + 1 : ℕ) : ℝ) + 28 + 2 * Real.logb 2 (Γ / ε))) + kSeq p Γ ε n + 1

private lemma kSeq_strictMono (p Γ ε : ℝ) : StrictMono (kSeq p Γ ε) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [kSeq]; omega

private def NSeq (p Γ ε : ℝ) (n : ℕ) : ℕ := kSeq p Γ ε n + n

private lemma level_add_lt_NSeq {p Γ ε : ℝ} (x : DOmegaIdx) :
    kSeq p Γ ε x.level + x.interval.level < NSeq p Γ ε x.level := by
  have := mem_dyadicUpTo.1 x.interval_mem; have := x.level_pos; rw [NSeq]; omega

private def etaZ (ε : ℝ) (n : ℕ) : ℝ := ε / (32 : ℝ) ^ (5 * n + 2)

private def etaPred (p ε : ℝ) (n : ℕ) (y : DOmegaIdx) : ℝ :=
  ε / (32 : ℝ) ^ ((2 : ℝ) * n + y.level + 3 + (n : ℝ) / (p / (p - 1)) + (y.level : ℝ) / p)

private lemma log_bound_term_sum_le {p ε : ℝ} (hp : 1 < p) (x : DOmegaIdx) :
    (2 : ℝ) ^ (2 * x.level + 3) / (etaZ ε x.level) ^ 2 +
      ∑ y ∈ DOmegaIdx.predecessors x, 1 / (etaPred p ε x.level y) ^ 2 ≤
    (2 : ℝ) ^ (53 * x.level + 28) / ε ^ 2 := by
  set n := x.level; have hn : 1 ≤ n := x.level_pos
  obtain ⟨hp0, hpq, _, _, _⟩ := conjExponent_dr hp
  have hinv : 1 / p + 1 / (p / (p - 1)) = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have h1 : (2 : ℝ) ^ (2 * n + 3) / (etaZ ε n) ^ 2 ≤ (2 : ℝ) ^ (53 * n + 27) / ε ^ 2 := by
    rw [etaZ, div_pow, div_div_eq_mul_div, show (32 : ℝ) ^ (5 * n + 2) =
        (2 : ℝ) ^ (5 * (5 * n + 2)) by rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_mul],
      ← pow_mul, ← pow_add]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (sq_nonneg ε)
  have h2e : ∀ y ∈ DOmegaIdx.predecessors x,
      1 / (etaPred p ε n y) ^ 2 ≤ (2 : ℝ) ^ (40 * n + 30) / ε ^ 2 := fun y hy ↦ by
    have hyle : y.level ≤ n := by
      rcases (DOmegaIdx.lt_iff_lex y x).1 (DOmegaIdx.mem_predecessors.1 hy) with h | ⟨h, _⟩ <;>
        omega
    have hdiv : (y.level : ℝ) / p ≤ (n : ℝ) / p :=
      div_le_div_of_nonneg_right (Nat.cast_le.2 hyle) hp0.le
    have hsum : (n : ℝ) / (p / (p - 1)) + (n : ℝ) / p = n := by
      calc (n : ℝ) / (p / (p - 1)) + (n : ℝ) / p
          = (n : ℝ) * (1 / p + 1 / (p / (p - 1))) := by ring
        _ = n := by rw [hinv, mul_one]
    rw [etaPred, div_pow, one_div_div, show (32 : ℝ) ^ ((2 : ℝ) * n + y.level + 3 + (n : ℝ) /
        (p / (p - 1)) + (y.level : ℝ) / p) = (2 : ℝ) ^ (5 * ((2 : ℝ) * n + y.level + 3 +
          (n : ℝ) / (p / (p - 1)) + (y.level : ℝ) / p)) by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le],
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_natCast (2 : ℝ) (40 * n + 30)]
    refine div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (sq_nonneg ε)
    push_cast; linarith [show (y.level : ℝ) ≤ n from Nat.cast_le.2 hyle]
  have h2 : ∑ y ∈ DOmegaIdx.predecessors x, 1 / (etaPred p ε n y) ^ 2 ≤
      (2 : ℝ) ^ (53 * n + 27) / ε ^ 2 := by
    calc ∑ y ∈ DOmegaIdx.predecessors x, 1 / (etaPred p ε n y) ^ 2
        ≤ ((DOmegaIdx.predecessors x).card : ℝ) * ((2 : ℝ) ^ (40 * n + 30) / ε ^ 2) :=
          (Finset.sum_le_sum h2e).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (40 * n + 30) / ε ^ 2) := by
          gcongr; exact_mod_cast x.card_predecessors_le
      _ ≤ (2 : ℝ) ^ (53 * n + 27) / ε ^ 2 := by
          rw [mul_div_assoc', ← pow_add]
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (sq_nonneg ε)
  exact (add_le_add h1 h2).trans_eq (by rw [pow_succ]; ring)

private lemma log_bound_for_signCube {p Γ ε : ℝ} (hp : 1 < p) (hΓ : 0 < Γ) (hε : 0 < ε)
    (x : DOmegaIdx) :
    ((kSeq p Γ ε x.level + x.interval.level : ℕ) : ℝ) >
      burkholderPStar p * (2 * Real.logb 2 Γ +
        Real.logb 2 ((2 : ℝ) ^ (2 * x.level + 3) / (etaZ ε x.level) ^ 2 +
          ∑ y ∈ DOmegaIdx.predecessors x, 1 / (etaPred p ε x.level y) ^ 2)) := by
  set n := x.level; have hpStar_pos : 0 < burkholderPStar p := by
    linarith [two_le_burkholderPStar hp]
  have hS_pos : 0 < (2 : ℝ) ^ (2 * n + 3) / (etaZ ε n) ^ 2 +
      ∑ y ∈ DOmegaIdx.predecessors x, 1 / (etaPred p ε n y) ^ 2 :=
    add_pos_of_pos_of_nonneg (by rw [etaZ]; positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hlog_le : Real.logb 2 ((2 : ℝ) ^ (2 * n + 3) / (etaZ ε n) ^ 2 +
      ∑ y ∈ DOmegaIdx.predecessors x, 1 / (etaPred p ε n y) ^ 2) ≤
      53 * (n : ℝ) + 28 - 2 * Real.logb 2 ε := by
    refine (Real.logb_le_logb_of_le one_lt_two hS_pos (log_bound_term_sum_le hp x)).trans_eq ?_
    rw [Real.logb_div (by positivity) (pow_ne_zero 2 hε.ne'), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; push_cast; ring
  have hk_gt : burkholderPStar p * (53 * (n : ℝ) + 28 + 2 * Real.logb 2 (Γ / ε)) <
      (kSeq p Γ ε n : ℝ) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by have := x.level_pos; omega : n ≠ 0) with ⟨m, hm⟩
    rw [hm, kSeq]; have hceil := Nat.le_ceil (burkholderPStar p *
      (53 * ((m + 1 : ℕ) : ℝ) + 28 + 2 * Real.logb 2 (Γ / ε)))
    push_cast at hceil ⊢; linarith [show (0 : ℝ) ≤ (kSeq p Γ ε m : ℝ) by positivity]
  calc burkholderPStar p * _ ≤ burkholderPStar p * (53 * (n : ℝ) + 28 + 2 * Real.logb 2 (Γ / ε)) :=
        mul_le_mul_of_nonneg_left (by rw [Real.logb_div hΓ.ne' hε.ne']; linarith) hpStar_pos.le
    _ < (kSeq p Γ ε n : ℝ) := hk_gt
    _ ≤ ((kSeq p Γ ε n + x.interval.level : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _

/-! ### Part 2: Inductive block construction via well-founded recursion on `𝒟_ω` -/

private structure BlockData (p Γ ε : ℝ) (x : DOmegaIdx) where
  B : Finset DyadicIdx
  hB_sub : B ⊆ dyadicLevel (kSeq p Γ ε x.level + x.interval.level)
  hB_meas : ∑ K ∈ B, K.measure = x.interval.measure
  θ : SignCube B

private lemma dyadicIdx_pos_level_of_ne_root {I : DyadicIdx} (hI : I ≠ DyadicIdx.root) :
    0 < I.level := by
  by_contra h; push Not at h; have hl : I.level = 0 := Nat.eq_zero_of_le_zero h
  exact hI (DyadicIdx.ext hl
    (by have := I.pos_lt; rw [hl, pow_zero] at this; rw [DyadicIdx.root_pos]; omega))

private lemma dyadicIdx_eq_left_or_right {I : DyadicIdx} (hI : I ≠ DyadicIdx.root) :
    (I.pos % 2 = 0 ∧ I = (I.parent hI).left) ∨ (I.pos % 2 = 1 ∧ I = (I.parent hI).right) := by
  have := dyadicIdx_pos_level_of_ne_root hI; by_cases hpar : I.pos % 2 = 0
  · exact Or.inl ⟨hpar, DyadicIdx.ext
      (by rw [DyadicIdx.left_level, DyadicIdx.parent_level]; omega)
      (by rw [DyadicIdx.left_pos, DyadicIdx.parent_pos]; omega)⟩
  · exact Or.inr ⟨by omega, DyadicIdx.ext
      (by rw [DyadicIdx.right_level, DyadicIdx.parent_level]; omega)
      (by rw [DyadicIdx.right_pos, DyadicIdx.parent_pos]; omega)⟩

private lemma sum_measure_child_eq {k₀ : ℕ} {B B' : Finset DyadicIdx} {J I : DyadicIdx}
    (hB : B ⊆ dyadicLevel (k₀ + J.level)) (hB' : B' ⊆ dyadicLevel (k₀ + I.level))
    (hcard : B'.card = B.card) (hlev : I.level = J.level + 1)
    (hmeas : ∑ K ∈ B, K.measure = J.measure) : ∑ K ∈ B', K.measure = I.measure := by
  rw [sum_measure_eq_card_mul hB', hcard, DyadicIdx.measure_def, hlev,
    show k₀ + (J.level + 1) = (k₀ + J.level) + 1 by ring]
  rw [sum_measure_eq_card_mul hB] at hmeas
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-1 : ℤ) := fun m ↦ by
    push_cast; rw [neg_add, zpow_add₀ (by positivity)]
  rw [hpow (k₀ + J.level), hpow J.level, ← mul_assoc, hmeas, DyadicIdx.measure_def]

private def stepBChild {k₀ : ℕ} {B : Finset DyadicIdx} {J I : DyadicIdx}
    (hB : B ⊆ dyadicLevel (k₀ + J.level)) (hmeas : ∑ K ∈ B, K.measure = J.measure)
    (θ : SignCube B) (hlev : I.level = J.level + 1) (s : Bool) :
    { B' : Finset DyadicIdx //
      B' ⊆ dyadicLevel (k₀ + I.level) ∧ ∑ K ∈ B', K.measure = I.measure } :=
  let B' := if s then subLevelPos B (k₀ + I.level) θ else subLevelNeg B (k₀ + I.level) θ
  have hlt : k₀ + J.level < k₀ + I.level := by omega
  have hB' : B' ⊆ dyadicLevel (k₀ + I.level) := fun _ hK ↦ by
    cases s
    · simp only [B', Bool.false_eq_true, ↓reduceIte, mem_subLevelNeg] at hK; exact hK.1
    · simp only [B', ↓reduceIte, mem_subLevelPos] at hK; exact hK.1
  have hcard : B'.card = B.card := by
    cases s
    · simp only [B', Bool.false_eq_true, ↓reduceIte, card_subLevelNeg hB hlt θ]
      rw [show k₀ + I.level - (k₀ + J.level) - 1 = 0 by omega, pow_zero, mul_one]
    · simp only [B', ↓reduceIte, card_subLevelPos hB hlt θ]
      rw [show k₀ + I.level - (k₀ + J.level) - 1 = 0 by omega, pow_zero, mul_one]
  ⟨B', hB', sum_measure_child_eq hB hB' hcard hlev hmeas⟩

private def stepB (p Γ ε : ℝ) (x : DOmegaIdx)
    (ih : ∀ y : DOmegaIdx, y.toNat < x.toNat → BlockData p Γ ε y) :
    { B : Finset DyadicIdx // B ⊆ dyadicLevel (kSeq p Γ ε x.level + x.interval.level) ∧
      ∑ K ∈ B, K.measure = x.interval.measure } :=
  if hI : x.interval = DyadicIdx.root then
    ⟨dyadicLevel (kSeq p Γ ε x.level), by rw [hI, DyadicIdx.root_level, add_zero], by
      rw [sum_measure_eq_card_mul Finset.Subset.rfl, card_dyadicLevel, hI, DyadicIdx.measure_def,
        DyadicIdx.root_level, Nat.cast_zero, neg_zero, zpow_zero, Nat.cast_pow, Nat.cast_ofNat,
        zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]⟩
  else
    let J := x.interval.parent hI
    have hJ : J ∈ dyadicUpTo (x.level - 1) := mem_dyadicUpTo.2 (by
      have := mem_dyadicUpTo.1 x.interval_mem
      dsimp only [J]; rw [DyadicIdx.parent_level]; omega)
    have hyx : (⟨x.level, x.level_pos, J, hJ⟩ : DOmegaIdx).toNat < x.toNat :=
      DOmegaIdx.toNatEquiv.strictMono ((DOmegaIdx.lt_iff_lex _ x).2 (Or.inr ⟨rfl,
        (DyadicIdx.lt_iff_lex _ _).2 (Or.inl (by
          have := dyadicIdx_pos_level_of_ne_root hI
          dsimp only [J]; rw [DyadicIdx.parent_level]; omega))⟩))
    let d := ih ⟨x.level, x.level_pos, J, hJ⟩ hyx
    have hlev : x.interval.level = J.level + 1 := by
      have := dyadicIdx_pos_level_of_ne_root hI
      dsimp only [J]; rw [DyadicIdx.parent_level]; omega
    stepBChild d.hB_sub d.hB_meas d.θ hlev (decide (x.interval.pos % 2 = 0))

private lemma stepExists {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx)
    (ih : ∀ y : DOmegaIdx, y.toNat < x.toNat → BlockData p Γ ε y) :
    ∃ θ₀ : SignCube (stepB p Γ ε x ih).1,
      |randVarZ (ENNReal.ofReal (p / (p - 1))) T (level_add_lt_NSeq x)
        (stepB p Γ ε x ih).2.1 θ₀| < etaZ ε x.level ∧
      (∀ y ∈ DOmegaIdx.predecessors x, ∀ (hy : y.toNat < x.toNat),
        |randVarY (p := ENNReal.ofReal p) (stepB p Γ ε x ih).1 (NSeq p Γ ε x.level)
          (romegaAdjoint hp T (romegaRandBlockLp (ENNReal.ofReal (p / (p - 1))) (ih y hy).B
            (NSeq p Γ ε y.level) (ih y hy).θ)) θ₀| < etaZ ε x.level) ∧
      (∀ y ∈ DOmegaIdx.predecessors x, ∀ (hy : y.toNat < x.toNat),
        |randVarW (q := ENNReal.ofReal (p / (p - 1))) (stepB p Γ ε x ih).1 (NSeq p Γ ε x.level)
          (T (romegaRandBlockZero (level_add_lt_NSeq y) (ih y hy).hB_sub (ih y hy).θ)).1 θ₀| <
          etaPred p ε x.level y) := by
  obtain ⟨_, _, hq1, hp_toReal, hq_toReal⟩ := conjExponent_dr hp
  have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq1⟩
  let x_pred : DOmegaIdx → romegaZeroSubspace (ENNReal.ofReal p) := fun y ↦
    if hy : y.toNat < x.toNat then
      romegaRandBlockZero (level_add_lt_NSeq y) (ih y hy).hB_sub (ih y hy).θ else 0
  let f_pred : DOmegaIdx → Lp ℝ (ENNReal.ofReal (p / (p - 1))) (volume : Measure unitInterval) :=
    fun y ↦ if hy : y.toNat < x.toNat then
      romegaRandBlockLp (ENNReal.ofReal (p / (p - 1))) (ih y hy).B (NSeq p Γ ε y.level)
        (ih y hy).θ else 0
  have hx_pred : ∀ y < x, ‖x_pred y‖ ≤ y.interval.measure ^ (1 / p) := fun y hy ↦ by
    have hyn : y.toNat < x.toNat :=
      DOmegaIdx.toNatEquiv.strictMono hy; change ‖((x_pred y : _).1)‖ ≤ _
    dsimp only [x_pred]; rw [dite_eq_left hyn, coe_romegaRandBlockZero,
      norm_romegaRandBlockLp Fact.out ENNReal.ofReal_ne_top (ih y hyn).hB_sub, hp_toReal,
      (ih y hyn).hB_meas]
  have hf_pred : ∀ y < x, ‖f_pred y‖ ≤ y.interval.measure ^ (1 / (p / (p - 1))) := fun y hy ↦ by
    have hyn : y.toNat < x.toNat := DOmegaIdx.toNatEquiv.strictMono hy; dsimp only [f_pred]
    rw [dite_eq_left hyn, norm_romegaRandBlockLp Fact.out ENNReal.ofReal_ne_top
      (ih y hyn).hB_sub, hq_toReal, (ih y hyn).hB_meas]
  obtain ⟨θ₀, hZ, hY, hW⟩ := exists_signCube_small_of_log_lt hp hΓ T hT x
    (level_add_lt_NSeq x) (stepB p Γ ε x ih).2.1 (stepB p Γ ε x ih).2.2 x_pred hx_pred f_pred
    hf_pred (by rw [etaZ]; positivity) (etaPred p ε x.level)
    (fun y _ ↦ by rw [etaPred]; positivity) (log_bound_for_signCube hp hΓ hε x)
  exact ⟨θ₀, hZ, fun y hy hyn ↦ by simpa only [f_pred, dite_eq_left hyn] using hY y hy,
    fun y hy hyn ↦ by simpa only [x_pred, dite_eq_left hyn] using hW y hy⟩

private def blockData {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) : BlockData p Γ ε x :=
  WellFounded.fix (InvImage.wf DOmegaIdx.toNat Nat.lt_wfRel.wf)
    (fun z ih ↦ let s := stepB p Γ ε z ih; ⟨s.1, s.2.1, s.2.2,
      (stepExists hp hΓ T hT hε z ih).choose⟩) x

private lemma blockData_eq {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) :
    blockData hp hΓ T hT hε x =
      let s := stepB p Γ ε x fun y _ ↦ blockData hp hΓ T hT hε y
      ⟨s.1, s.2.1, s.2.2,
        (stepExists hp hΓ T hT hε x fun y _ ↦ blockData hp hΓ T hT hε y).choose⟩ :=
  WellFounded.fix_eq (InvImage.wf DOmegaIdx.toNat Nat.lt_wfRel.wf) _ x

private def blockLevelSpec {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    BlockLevelSpec n (kSeq p Γ ε n) where
  hn := hn; B I hI := (blockData hp hΓ T hT hε ⟨n, hn, I, hI⟩).B
  θ I hI := (blockData hp hΓ T hT hε ⟨n, hn, I, hI⟩).θ
  hB_sub I hI := (blockData hp hΓ T hT hε ⟨n, hn, I, hI⟩).hB_sub
  hB_meas I hI := (blockData hp hΓ T hT hε ⟨n, hn, I, hI⟩).hB_meas
  hB_root := by
    have heq := congrArg BlockData.B (blockData_eq hp hΓ T hT hε
      ⟨n, hn, DyadicIdx.root, mem_dyadicUpTo.2 (Nat.zero_le _)⟩)
    dsimp only [stepB] at heq; rwa [dite_eq_left rfl] at heq
  hB_left J hJ hJL := by
    let x : DOmegaIdx := ⟨n, hn, J.left, hJL⟩
    have heq := congrArg BlockData.B (blockData_eq hp hΓ T hT hε x)
    dsimp only [stepB, stepBChild] at heq; rw [dite_eq_right J.left_ne_root] at heq
    have hpar : decide (x.interval.pos % 2 = 0) = true := by
      simp [x, DyadicIdx.left_pos]
    simp only [hpar, ↓reduceIte] at heq
    dsimp only [x] at heq
    rw [DyadicIdx.left_level, ← Nat.add_assoc] at heq
    exact heq.trans (congrArg (fun y ↦ subLevelPos (blockData hp hΓ T hT hε y).B
      (kSeq p Γ ε n + J.level + 1) (blockData hp hΓ T hT hε y).θ)
      (DOmegaIdx.ext rfl (DyadicIdx.parent_left J) :
        (⟨n, hn, J.left.parent J.left_ne_root, _⟩ : DOmegaIdx) = ⟨n, hn, J, hJ⟩))
  hB_right J hJ hJR := by
    let x : DOmegaIdx := ⟨n, hn, J.right, hJR⟩
    have heq := congrArg BlockData.B (blockData_eq hp hΓ T hT hε x)
    dsimp only [stepB, stepBChild] at heq; rw [dite_eq_right J.right_ne_root] at heq
    have hpar : decide (x.interval.pos % 2 = 0) = false := by
      dsimp only [x]; rw [DyadicIdx.right_pos]; simp
    simp only [hpar, Bool.false_eq_true, ↓reduceIte] at heq
    dsimp only [x] at heq
    rw [DyadicIdx.right_level, ← Nat.add_assoc] at heq
    exact heq.trans (congrArg (fun y ↦ subLevelNeg (blockData hp hΓ T hT hε y).B
      (kSeq p Γ ε n + J.level + 1) (blockData hp hΓ T hT hε y).θ)
      (DOmegaIdx.ext rfl (DyadicIdx.parent_right J) :
        (⟨n, hn, J.right.parent J.right_ne_root, _⟩ : DOmegaIdx) = ⟨n, hn, J, hJ⟩))

private def blockZero {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) :
    romegaZeroSubspace (ENNReal.ofReal p) :=
  romegaRandBlockZero (level_add_lt_NSeq x) (blockData hp hΓ T hT hε x).hB_sub
    (blockData hp hΓ T hT hε x).θ

/-! ### Part 3: Error estimate on the basis and Theorem 5.6 -/

private noncomputable def blockIdxOf {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx)
    (K : { K : DyadicIdx // K ∈ (blockData hp hΓ T hT hε x).B }) : DOmegaIdx :=
  ⟨NSeq p Γ ε x.level, by rw [NSeq]; have := x.level_pos; omega, K.1, mem_dyadicUpTo.2 (by
    rw [mem_dyadicLevel.1 ((blockData hp hΓ T hT hε x).hB_sub K.2)]
    have := level_add_lt_NSeq (p := p) (Γ := Γ) (ε := ε) x; omega)⟩

private def blockDiagEntry {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) : ℝ :=
  x.interval.measure⁻¹ * ∑ K ∈ (blockData hp hΓ T hT hε x).B.attach,
    lpDualPairing (romegaHaarLp (ENNReal.ofReal (p / (p - 1))) (NSeq p Γ ε x.level) K.1)
      (T (romegaHaarZero _ (blockIdxOf hp hΓ T hT hε x K))).1

private lemma blockDiagEntry_mem_avgSet {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) :
    blockDiagEntry hp hΓ T hT hε x ∈ romegaDiagAvgSet (ENNReal.ofReal (p / (p - 1))) T := by
  let q := ENNReal.ofReal (p / (p - 1)); let B := (blockData hp hΓ T hT hε x).B
  have hB_sub := (blockData hp hΓ T hT hε x).hB_sub; have hB_meas :=
    (blockData hp hΓ T hT hε x).hB_meas
  have hB_ne : B.Nonempty := by
    by_contra h; have hs0 : ∑ K ∈ B, K.measure = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
    linarith [x.interval.measure_pos, hB_meas]
  let m0 : ℝ := (2 : ℝ) ^ (-((kSeq p Γ ε x.level + x.interval.level : ℕ) : ℤ))
  have hm0_pos : 0 < m0 := by positivity
  have hmeas_eq : x.interval.measure = (B.card : ℝ) * m0 := by
    rw [← hB_meas, sum_measure_eq_card_mul hB_sub]
  let φ := blockIdxOf hp hΓ T hT hε x
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (congrArg DOmegaIdx.interval h)
  rw [romegaDiagAvgSet_def]
  refine ⟨B.attach.image φ, Finset.Nonempty.image (Finset.attach_nonempty_iff.2 hB_ne) φ, ?_⟩
  rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_attach,
    Finset.sum_image fun _ _ _ _ h ↦ hφ_inj h]
  have hsum_eq : ∑ K ∈ B.attach, romegaDiagEntry q T (φ K) = m0⁻¹ * ∑ K ∈ B.attach,
      lpDualPairing (romegaHaarLp q (NSeq p Γ ε x.level) K.1) (T (romegaHaarZero _ (φ K))).1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [romegaDiagEntry_def, show (φ K).interval.measure = m0 from by
      dsimp only [φ, blockIdxOf]; rw [DyadicIdx.measure_def, mem_dyadicLevel.1 (hB_sub K.2)]]; rfl
  dsimp only [blockDiagEntry, B, q, φ] at hsum_eq hmeas_eq ⊢
  rw [hsum_eq, hmeas_eq, mul_inv]; field_simp [hm0_pos.ne']

private lemma abs_blockDiagEntry_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) :
    |blockDiagEntry hp hΓ T hT hε x| ≤ ‖T‖ := by
  obtain ⟨_, hpq, hq1, _, _⟩ := conjExponent_dr hp
  have _ := hpq.ennrealOfReal; have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq1⟩
  have hmem := blockDiagEntry_mem_avgSet hp hΓ T hT hε x
  rw [romegaDiagAvgSet_def] at hmem; obtain ⟨s, hsne, hs⟩ := hmem
  rw [hs, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  calc (s.card : ℝ)⁻¹ * |∑ y ∈ s, romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) T y|
      ≤ (s.card : ℝ)⁻¹ * ∑ y ∈ s, |romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) T y| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _y ∈ s, ‖T‖ := by
        gcongr with y _
        exact abs_romegaDiagEntry_le_opNorm ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top T y
    _ = ‖T‖ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hsne.card_pos.ne'), one_mul]

private noncomputable def blockDiffTerm {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (x y : DOmegaIdx) : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval) :=
  (y.interval.measure⁻¹ *
    lpDualPairing (romegaCopyLq p j y) (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1) •
    (j (romegaHaarZero (ENNReal.ofReal p) y)).1 -
    if y = x then blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1
    else 0

private lemma hasSum_blockDiffTerm {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (x : DOmegaIdx) :
    HasSum (fun n : ℕ ↦ ∑ y ∈ DOmegaIdx.levelFinset n, blockDiffTerm hp hΓ T hT hε j x y)
      ((hR0.of_distributionalIso j.isoRange).orthogProjLp
          (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1 -
        blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1) := by
  have h1 := DOmegaIdx.hasSum_levelFinset_of_unconditional
    (hasSum_orthogProjLp_distributionalEmbedding
      hp hR0 j (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1)
  have h2 : HasSum (fun n : ℕ ↦ ∑ y ∈ DOmegaIdx.levelFinset n,
        if y = x then blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1
        else 0) (blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1) := by
    have heq : (fun n : ℕ ↦ ∑ y ∈ DOmegaIdx.levelFinset n, if y = x then
          blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1 else 0) =
        fun n : ℕ ↦ if n = x.level then
          blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1 else 0 := by
      funext n; by_cases hn : n = x.level
      · subst hn; rw [ite_eq_left rfl, Finset.sum_ite_eq',
        ite_eq_left (DOmegaIdx.mem_levelFinset.2 rfl)]
      · rw [ite_eq_right hn]; exact Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦
          hn ((DOmegaIdx.mem_levelFinset.1 hy).symm.trans (congrArg DOmegaIdx.level h))
    rw [heq]; exact hasSum_ite_eq x.level _
  simpa only [blockDiffTerm, Finset.sum_sub_distrib] using h1.sub h2

private lemma norm_embed_romegaHaarZero_le_one {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (y : DOmegaIdx) :
    ‖(j (romegaHaarZero (ENNReal.ofReal p) y)).1‖ ≤ 1 := by
  change ‖j (romegaHaarZero (ENNReal.ofReal p) y)‖ ≤ 1
  rw [j.norm_map]; exact norm_romegaHaarZero_le_one hp y

private lemma norm_blockDiffTerm_le_of_lt {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (hj : ∀ x : DOmegaIdx, j (romegaHaarZero (ENNReal.ofReal p) x) = blockZero hp hΓ T hT hε x)
    {x y : DOmegaIdx} (hlt : y < x) :
    ‖blockDiffTerm hp hΓ T hT hε j x y‖ ≤ (2 : ℝ) ^ x.level * etaZ ε x.level := by
  let q := ENNReal.ofReal (p / (p - 1))
  have hjy : (j (romegaHaarZero (ENNReal.ofReal p) y)).1 = romegaRandBlockLp (ENNReal.ofReal p)
      (blockData hp hΓ T hT hε y).B (NSeq p Γ ε y.level) (blockData hp hΓ T hT hε y).θ := by
    rw [hj y, blockZero, coe_romegaRandBlockZero]
  have hfTx : (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1 = (T (romegaRandBlockZero
      (level_add_lt_NSeq x)
        (blockData hp hΓ T hT hε x).hB_sub (blockData hp hΓ T hT hε x).θ)).1 := by
    simp only [hj x, blockZero]
  simp only [blockDiffTerm, ite_eq_right hlt.ne, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_pos (inv_pos.2 y.interval.measure_pos)]
  rw [lpDualPairing_romegaCopyLq_eq hp hR0 j hjy, hfTx,
    ← lpDualPairing_romegaAdjoint hp T, coe_romegaRandBlockZero, ← randVarY_def]
  have hY_lt : |randVarY (p := ENNReal.ofReal p) (blockData hp hΓ T hT hε x).B (NSeq p Γ ε x.level)
      (romegaAdjoint hp T (romegaRandBlockLp q (blockData hp hΓ T hT hε y).B (NSeq p Γ ε y.level)
        (blockData hp hΓ T hT hε y).θ)) (blockData hp hΓ T hT hε x).θ| < etaZ ε x.level := by
    let Q : BlockData p Γ ε x → Prop := fun d ↦
      |randVarY (p := ENNReal.ofReal p) d.B (NSeq p Γ ε x.level) (romegaAdjoint hp T
        (romegaRandBlockLp q (blockData hp hΓ T hT hε y).B (NSeq p Γ ε y.level)
          (blockData hp hΓ T hT hε y).θ)) d.θ| < etaZ ε x.level
    change Q (blockData hp hΓ T hT hε x); rw [blockData_eq]
    exact (stepExists hp hΓ T hT hε x fun z _ ↦ blockData hp hΓ T hT hε z).choose_spec.2.1 y
      (DOmegaIdx.mem_predecessors.2 hlt) (DOmegaIdx.toNatEquiv.strictMono hlt)
  have hyle : y.level ≤ x.level := by
    rcases (DOmegaIdx.lt_iff_lex y x).1 hlt with h | ⟨h, _⟩ <;> omega
  calc y.interval.measure⁻¹ * |randVarY _ _ _ _| * ‖(j (romegaHaarZero _ y)).1‖
      ≤ (2 : ℝ) ^ x.level * etaZ ε x.level * 1 :=
        mul_le_mul (mul_le_mul ((inv_measure_le_two_pow y).trans
          (pow_le_pow_right₀ one_le_two hyle)) hY_lt.le (abs_nonneg _) (by positivity))
          (norm_embed_romegaHaarZero_le_one hp j y) (norm_nonneg _) (by rw [etaZ]; positivity)
    _ = (2 : ℝ) ^ x.level * etaZ ε x.level := mul_one _

private lemma norm_blockDiffTerm_self_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (hj : ∀ x : DOmegaIdx, j (romegaHaarZero (ENNReal.ofReal p) x) = blockZero hp hΓ T hT hε x)
    (y : DOmegaIdx) :
    ‖blockDiffTerm hp hΓ T hT hε j y y‖ ≤ (2 : ℝ) ^ y.level * etaZ ε y.level := by
  let q := ENNReal.ofReal (p / (p - 1))
  have hjy : (j (romegaHaarZero (ENNReal.ofReal p) y)).1 = romegaRandBlockLp (ENNReal.ofReal p)
      (blockData hp hΓ T hT hε y).B (NSeq p Γ ε y.level) (blockData hp hΓ T hT hε y).θ := by
    rw [hj y, blockZero, coe_romegaRandBlockZero]
  have hdiff : blockDiffTerm hp hΓ T hT hε j y y =
      (y.interval.measure⁻¹ * randVarZ q T (level_add_lt_NSeq y)
        (blockData hp hΓ T hT hε y).hB_sub (blockData hp hΓ T hT hε y).θ) •
        (j (romegaHaarZero (ENNReal.ofReal p) y)).1 := by
    simp only [blockDiffTerm, ↓reduceIte, ← sub_smul]; congr 1
    rw [lpDualPairing_romegaCopyLq_eq hp hR0 j hjy, show (T (j (romegaHaarZero _ y))).1 =
        (T (romegaRandBlockZero (level_add_lt_NSeq y) (blockData hp hΓ T hT hε y).hB_sub
          (blockData hp hΓ T hT hε y).θ)).1 by simp only [hj y, blockZero], randVarZ_def]
    have hd_mul : y.interval.measure * blockDiagEntry hp hΓ T hT hε y =
        ∑ K ∈ (blockData hp hΓ T hT hε y).B.attach,
          lpDualPairing (romegaHaarLp q (NSeq p Γ ε y.level) K.1)
          (T (romegaHaarZero _ (blockIdxOf hp hΓ T hT hε y K))).1 := by
      dsimp only [blockDiagEntry]; rw [← mul_assoc, mul_inv_cancel₀ y.interval.measure_pos.ne',
        one_mul]
    dsimp only [blockIdxOf] at hd_mul
    rw [← hd_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ y.interval.measure_pos.ne', one_mul]
  have hZ_lt : |randVarZ q T (level_add_lt_NSeq y)
      (blockData hp hΓ T hT hε y).hB_sub (blockData hp hΓ T hT hε y).θ| < etaZ ε y.level := by
    let Q : BlockData p Γ ε y → Prop := fun d ↦
      |randVarZ q T (level_add_lt_NSeq y) d.hB_sub d.θ| < etaZ ε y.level
    change Q (blockData hp hΓ T hT hε y); rw [blockData_eq]
    exact (stepExists hp hΓ T hT hε y fun z _ ↦ blockData hp hΓ T hT hε z).choose_spec.1
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 y.interval.measure_pos)]
  calc y.interval.measure⁻¹ * |randVarZ q T _ _ _| * ‖(j (romegaHaarZero _ y)).1‖
      ≤ (2 : ℝ) ^ y.level * etaZ ε y.level * 1 := mul_le_mul (mul_le_mul (inv_measure_le_two_pow y)
          hZ_lt.le (abs_nonneg _) (by positivity)) (norm_embed_romegaHaarZero_le_one hp j y)
            (norm_nonneg _) (by rw [etaZ]; positivity)
    _ = (2 : ℝ) ^ y.level * etaZ ε y.level := mul_one _

private lemma etaPred_le_tail {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (x y : DOmegaIdx) :
    etaPred p ε y.level x ≤ (2 : ℝ) ^ (-10 * (y.level : ℝ)) *
      (ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)) := by
  let Ctail := ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)
  rw [etaPred, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have hexp_ge : 10 * (y.level : ℝ) + (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p) ≤
      5 * ((2 : ℝ) * y.level + x.level + 3 + (y.level : ℝ) / (p / (p - 1)) +
        (x.level : ℝ) / p) := by
    linarith [div_nonneg (Nat.cast_nonneg y.level) hq0.le,
      div_nonneg (Nat.cast_nonneg x.level) hp0.le]
  calc ε / (2 : ℝ) ^ (5 * ((2 : ℝ) * y.level + x.level + 3 + (y.level : ℝ) / (p / (p - 1)) +
        (x.level : ℝ) / p))
      ≤ ε / (2 : ℝ) ^ (10 * (y.level : ℝ) + (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)) :=
        div_le_div_of_nonneg_left hε.le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge)
    _ = (2 : ℝ) ^ (-10 * (y.level : ℝ)) * Ctail := by
        dsimp only [Ctail]; rw [Real.rpow_add two_pos,
          show (2 : ℝ) ^ (-10 * (y.level : ℝ)) = ((2 : ℝ) ^ (10 * (y.level : ℝ)))⁻¹ from by
            rw [show -10 * (y.level : ℝ) =
              -(10 * (y.level : ℝ)) by ring, Real.rpow_neg two_pos.le]]; ring

private lemma norm_blockDiffTerm_le_of_gt {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (hj : ∀ x : DOmegaIdx, j (romegaHaarZero (ENNReal.ofReal p) x) = blockZero hp hΓ T hT hε x)
    {x y : DOmegaIdx} (hxy : x < y) :
    ‖blockDiffTerm hp hΓ T hT hε j x y‖ ≤ (2 : ℝ) ^ (-9 * (y.level : ℝ)) *
      (ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)) := by
  let Ctail := ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)
  have hjy : (j (romegaHaarZero (ENNReal.ofReal p) y)).1 = romegaRandBlockLp (ENNReal.ofReal p)
      (blockData hp hΓ T hT hε y).B (NSeq p Γ ε y.level) (blockData hp hΓ T hT hε y).θ := by
    rw [hj y, blockZero, coe_romegaRandBlockZero]
  simp only [blockDiffTerm, ite_eq_right hxy.ne', sub_zero, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_pos (inv_pos.2 y.interval.measure_pos)]
  rw [lpDualPairing_romegaCopyLq_eq hp hR0 j hjy,
    show (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1 =
      (T (romegaRandBlockZero (level_add_lt_NSeq x) (blockData hp hΓ T hT hε x).hB_sub
        (blockData hp hΓ T hT hε x).θ)).1 by simp only [hj x, blockZero], ← randVarW_def]
  have hW_lt : |randVarW (q := ENNReal.ofReal (p / (p - 1))) (blockData hp hΓ T hT hε y).B
      (NSeq p Γ ε y.level) (T (romegaRandBlockZero (level_add_lt_NSeq x)
        (blockData hp hΓ T hT hε x).hB_sub (blockData hp hΓ T hT hε x).θ)).1
      (blockData hp hΓ T hT hε y).θ| < etaPred p ε y.level x := by
    let Q : BlockData p Γ ε y → Prop := fun d ↦
      |randVarW (q := ENNReal.ofReal (p / (p - 1))) d.B (NSeq p Γ ε y.level)
        (T (romegaRandBlockZero (level_add_lt_NSeq x) (blockData hp hΓ T hT hε x).hB_sub
          (blockData hp hΓ T hT hε x).θ)).1 d.θ| < etaPred p ε y.level x
    change Q (blockData hp hΓ T hT hε y); rw [blockData_eq]
    exact (stepExists hp hΓ T hT hε y fun z _ ↦ blockData hp hΓ T hT hε z).choose_spec.2.2 x
      (DOmegaIdx.mem_predecessors.2 hxy) (DOmegaIdx.toNatEquiv.strictMono hxy)
  calc y.interval.measure⁻¹ * |randVarW _ _ _ _| * ‖(j (romegaHaarZero _ y)).1‖
      ≤ (2 : ℝ) ^ y.level * ((2 : ℝ) ^ (-10 * (y.level : ℝ)) * Ctail) * 1 :=
        mul_le_mul (mul_le_mul (inv_measure_le_two_pow y)
          (hW_lt.le.trans (etaPred_le_tail hp hε x y)) (abs_nonneg _) (by positivity))
          (norm_embed_romegaHaarZero_le_one hp j y) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (-9 * (y.level : ℝ)) * Ctail := by
        rw [mul_one, ← mul_assoc, ← Real.rpow_natCast (2 : ℝ) y.level, ← Real.rpow_add two_pos]
        congr 2; ring

private lemma blockError_preSum_le {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) (x : DOmegaIdx) :
    ∑ n ∈ Finset.range (x.level + 1),
        ∑ _y ∈ (DOmegaIdx.levelFinset n).filter (· ≤ x), (2 : ℝ) ^ x.level * etaZ ε x.level ≤
      ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) := by
  have hsub : (Finset.range (x.level + 1)).biUnion
        (fun n ↦ (DOmegaIdx.levelFinset n).filter (· ≤ x)) ⊆ insert x (DOmegaIdx.predecessors x) :=
    fun y hy ↦ by
      obtain ⟨_, _, hy'⟩ := Finset.mem_biUnion.1 hy
      rcases lt_or_eq_of_le (Finset.mem_filter.1 hy').2 with h | rfl
      · exact Finset.mem_insert_of_mem (DOmegaIdx.mem_predecessors.2 h)
      · exact Finset.mem_insert_self _ _
  have hdisj : (Finset.range (x.level + 1) : Set ℕ).PairwiseDisjoint
      (fun n ↦ (DOmegaIdx.levelFinset n).filter (· ≤ x)) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.2 fun _ h₁ h₂ ↦ hne ((DOmegaIdx.mem_levelFinset.1
      (Finset.mem_filter.1 h₁).1).symm.trans
        (DOmegaIdx.mem_levelFinset.1 (Finset.mem_filter.1 h₂).1))
  have hcard_sum : ∑ n ∈ Finset.range (x.level + 1),
        ((DOmegaIdx.levelFinset n).filter (· ≤ x)).card ≤ 2 ^ (x.level + 2) := by
    rw [← Finset.card_biUnion hdisj]
    calc ((Finset.range (x.level + 1)).biUnion _).card
        ≤ (insert x (DOmegaIdx.predecessors x)).card := Finset.card_le_card hsub
      _ ≤ (DOmegaIdx.predecessors x).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 ^ (x.level + 1) + 1 := Nat.add_le_add_right x.card_predecessors_le 1
      _ ≤ 2 ^ (x.level + 1) + 2 ^ (x.level + 1) := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 ^ (x.level + 2) := by rw [pow_succ]; ring
  have h1 : x.level + 2 + x.level ≤ 5 * (5 * x.level + 2) := by omega
  have hexp : 2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p ≤
      (5 * (5 * x.level + 2) - (x.level + 2 + x.level) : ℕ) := by
    have : (x.level : ℝ) / p ≤ (x.level : ℝ) := div_le_self (Nat.cast_nonneg _) hp.le
    rw [Nat.cast_sub h1]; push_cast; linarith
  calc ∑ n ∈ Finset.range (x.level + 1),
        ∑ _y ∈ (DOmegaIdx.levelFinset n).filter (· ≤ x), (2 : ℝ) ^ x.level * etaZ ε x.level
      = ((∑ n ∈ Finset.range (x.level + 1), ((DOmegaIdx.levelFinset n).filter (· ≤
        x)).card : ℕ) : ℝ) *
          ((2 : ℝ) ^ x.level * etaZ ε x.level) := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
    _ ≤ (2 : ℝ) ^ (x.level + 2) * ((2 : ℝ) ^ x.level * etaZ ε x.level) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sum) (by rw [etaZ]; positivity)
    _ = ε / (2 : ℝ) ^ (5 * (5 * x.level + 2) - (x.level + 2 + x.level)) := by
        rw [etaZ, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_mul, ← mul_assoc, ← pow_add,
          mul_div_assoc', show (2 : ℝ) ^ (5 * (5 * x.level + 2)) =
            (2 : ℝ) ^ (x.level + 2 + x.level) *
              (2 : ℝ) ^ (5 * (5 * x.level + 2) - (x.level + 2 + x.level)) from by
            rw [← pow_add, Nat.add_sub_of_le h1]]; field_simp
    _ ≤ ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) := by
        rw [← Real.rpow_natCast (2 : ℝ)]
        exact div_le_div_of_nonneg_left hε.le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)

private lemma norm_levelFinset_blockDiffTerm_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (hj : ∀ x : DOmegaIdx, j (romegaHaarZero (ENNReal.ofReal p) x) = blockZero hp hΓ T hT hε x)
    (x : DOmegaIdx) (n : ℕ) :
    ‖∑ y ∈ DOmegaIdx.levelFinset n, blockDiffTerm hp hΓ T hT hε j x y‖ ≤
      (∑ _y ∈ (DOmegaIdx.levelFinset n).filter (· ≤ x), (2 : ℝ) ^ x.level * etaZ ε x.level) +
      (1 / 256 : ℝ) ^ n * (ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)) := by
  let Ctail := ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (DOmegaIdx.levelFinset n) (· ≤ x)]
  refine add_le_add (Finset.sum_le_sum fun y hy ↦ by
    rcases lt_or_eq_of_le (Finset.mem_filter.1 hy).2 with hlt | rfl
    · exact norm_blockDiffTerm_le_of_lt hp hR0 hΓ T hT hε j hj hlt
    · exact norm_blockDiffTerm_self_le hp hR0 hΓ T hT hε j hj y) ?_
  calc ∑ y ∈ (DOmegaIdx.levelFinset n).filter (fun y ↦ ¬ (y ≤
    x)), ‖blockDiffTerm hp hΓ T hT hε j x y‖
      ≤ ∑ _y ∈ (DOmegaIdx.levelFinset n).filter (fun y ↦ ¬ (y ≤ x)),
          (2 : ℝ) ^ (-9 * (n : ℝ)) * Ctail := Finset.sum_le_sum fun y hy ↦ by
        have hyn : y.level = n := DOmegaIdx.mem_levelFinset.1 (Finset.mem_filter.1 hy).1
        simpa only [hyn] using norm_blockDiffTerm_le_of_gt hp hR0 hΓ T hT hε j hj
          (lt_of_not_ge (Finset.mem_filter.1 hy).2)
    _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (-9 * (n : ℝ)) * Ctail) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _))
            (by exact_mod_cast card_levelFinset_le n)) (by positivity)
    _ = (1 / 256 : ℝ) ^ n * Ctail := by
        rw [← mul_assoc, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos,
          show (n : ℝ) + -9 * (n : ℝ) = -8 * (n : ℝ) by ring,
          show (1 / 256 : ℝ) ^ n = (2 : ℝ) ^ (-8 * (n : ℝ)) by
            rw [show (1 / 256 : ℝ) = (2 : ℝ) ^ (-8 : ℝ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul two_pos.le, mul_comm]]

private lemma blockError_basis_lt {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    {Γ : ℝ} (hΓ : 0 < Γ)
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hT : ‖T‖ ≤ Γ) {ε : ℝ} (hε : 0 < ε)
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (hj : ∀ x : DOmegaIdx, j (romegaHaarZero (ENNReal.ofReal p) x) = blockZero hp hΓ T hT hε x)
    (R : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hR : ∀ x : DOmegaIdx, R (romegaHaarZero (ENNReal.ofReal p) x) =
      blockDiagEntry hp hΓ T hT hε x • romegaHaarZero (ENNReal.ofReal p) x)
    (x : DOmegaIdx) :
    ‖(j.orthogCompress hR0 T - R) (romegaHaarZero (ENNReal.ofReal p) x)‖ <
      ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 1 + (x.level : ℝ) / p) := by
  let hYj := hR0.of_distributionalIso j.isoRange
  rw [show ‖(j.orthogCompress hR0 T - R) (romegaHaarZero (ENNReal.ofReal p) x)‖ =
      ‖hYj.orthogProjLp (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1 -
        blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1‖ from by
    rw [← j.norm_map]; change ‖(j ((j.orthogCompress hR0 T - R) (romegaHaarZero _ x))).1‖ = _
    rw [sub_apply, map_sub, Submodule.coe_sub, j.orthogCompress_apply, j.apply_symmRange, hR x,
      map_smul]; rfl]
  let Ctail := ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p)
  let fPre : ℕ → ℝ :=
    fun n ↦ ∑ _y ∈ (DOmegaIdx.levelFinset n).filter (· ≤ x), (2 : ℝ) ^ x.level * etaZ ε x.level
  let fTail : ℕ → ℝ := fun n ↦ (1 / 256 : ℝ) ^ n * Ctail
  have hsum_pre : HasSum fPre (∑ n ∈ Finset.range (x.level + 1), fPre n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ Finset.sum_eq_zero fun y hy ↦ by
      rw [Finset.mem_range, not_lt] at hn
      have hy_lev : y.level = n := DOmegaIdx.mem_levelFinset.1 (Finset.mem_filter.1 hy).1
      have hyle : y.level ≤ x.level := by
        rcases le_iff_lt_or_eq.1 (Finset.mem_filter.1 hy).2 with h | rfl
        · rcases (DOmegaIdx.lt_iff_lex y x).1 h with h1 | ⟨h1, _⟩ <;> omega
        · exact le_rfl
      omega
  have hsum_tail : HasSum fTail ((256 / 255 : ℝ) * Ctail) := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 256) (by norm_num)
    rw [show (1 - (1 / 256 : ℝ))⁻¹ = 256 / 255 by norm_num] at h; exact h.mul_right Ctail
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_levelFinset_blockDiffTerm_le hp hR0 hΓ T hT hε j hj x)
      (hsum_pre.summable.add hsum_tail.summable)
  have htail_le : (256 / 255 : ℝ) * Ctail ≤
    ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) := by
    have hexp11 : (2 : ℝ) ^ (2 * (x.level : ℝ) + 15 + (x.level : ℝ) / p) =
        (2 : ℝ) ^ (11 : ℝ) * (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc (256 / 255 : ℝ) * Ctail = ((256 / 255 : ℝ) / (2 : ℝ) ^ (11 : ℝ)) *
            (ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p)) := by
              dsimp only [Ctail]; rw [hexp11]; ring
      _ ≤ 1 * (ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) := one_mul _
  calc ‖hYj.orthogProjLp (T (j (romegaHaarZero (ENNReal.ofReal p) x))).1 -
        blockDiagEntry hp hΓ T hT hε x • (j (romegaHaarZero (ENNReal.ofReal p) x)).1‖
      = ‖∑' n : ℕ, ∑ y ∈ DOmegaIdx.levelFinset n, blockDiffTerm hp hΓ T hT hε j x y‖ := by
        rw [(hasSum_blockDiffTerm hp hR0 hΓ T hT hε j x).tsum_eq]
    _ ≤ ∑' n : ℕ, ‖∑ y ∈ DOmegaIdx.levelFinset n, blockDiffTerm hp hΓ T hT hε j x y‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (fPre n + fTail n) := hnorm_sum.tsum_le_tsum
        (norm_levelFinset_blockDiffTerm_le hp hR0 hΓ T hT hε j hj x)
          (hsum_pre.summable.add hsum_tail.summable)
    _ = (∑ n ∈ Finset.range (x.level + 1), fPre n) + (256 / 255 : ℝ) * Ctail := by
        rw [hsum_pre.summable.tsum_add hsum_tail.summable, hsum_pre.tsum_eq, hsum_tail.tsum_eq]
    _ ≤ ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) +
          ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) :=
            add_le_add (blockError_preSum_le hp hε x) htail_le
    _ = ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 3 + (x.level : ℝ) / p) := by
        rw [show (2 : ℝ) ^ (2 * (x.level : ℝ) + 4 + (x.level : ℝ) / p) = (2 : ℝ) ^ (1 : ℝ) *
          (2 : ℝ) ^ (2 * (x.level : ℝ) + 3 +
            (x.level : ℝ) / p) from by rw [← Real.rpow_add two_pos]; congr 1; ring,
          Real.rpow_one]; ring
    _ < ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 1 + (x.level : ℝ) / p) :=
        div_lt_div_of_pos_left hε (by positivity)
          (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))

private lemma level_expansion_norm_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (E : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε : 0 < ε)
    (hE_basis : ∀ x : DOmegaIdx, ‖E (romegaHaarZero (ENNReal.ofReal p) x)‖ <
      ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 1 + (x.level : ℝ) / p))
    (f : romegaZeroSubspace (ENNReal.ofReal p)) (n : ℕ) :
    ‖∑ x ∈ DOmegaIdx.levelFinset n,
        (romegaBasis p hp).coord x f • E (romegaHaarZero (ENNReal.ofReal p) x)‖ ≤
      if n = 0 then 0 else (ε * ‖f‖ / 2) * (1 / 2 : ℝ) ^ n := by
  refine (norm_sum_le _ _).trans ?_; by_cases hn0 : n = 0
  · subst hn0; rw [ite_eq_left rfl]
    have h0 : DOmegaIdx.levelFinset 0 = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦ by
      have := DOmegaIdx.mem_levelFinset.1 hy; have := y.level_pos; omega
    simp [h0]
  · rw [ite_eq_right hn0]
    have hsum_bd : ∑ x ∈ DOmegaIdx.levelFinset n,
          ‖(romegaBasis p hp).coord x f • E (romegaHaarZero (ENNReal.ofReal p) x)‖ ≤
        ∑ _x ∈ DOmegaIdx.levelFinset n,
          ((2 : ℝ) ^ ((n : ℝ) / p) * ‖f‖) * (ε / (2 : ℝ) ^ (2 * (n : ℝ) + 1 + (n : ℝ) / p)) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxn : x.level = n := DOmegaIdx.mem_levelFinset.1 hx; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa only [hxn] using abs_romegaBasis_coord_le hp x f)
        (by simpa only [hxn] using (hE_basis x).le) (norm_nonneg _) (by positivity)
    refine hsum_bd.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((DOmegaIdx.levelFinset n).card : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast card_levelFinset_le n
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    have h2a : (2 : ℝ) ^ (2 * (n : ℝ) + 1 + (n : ℝ) / p) =
        (2 : ℝ) ^ ((n : ℝ) / p) * (2 * (2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (n : ℝ) *
          (2 : ℝ) ^ (n : ℝ) by rw [Real.rpow_one, Real.rpow_natCast],
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    rw [h2a, one_div, inv_pow]; field_simp

private lemma opNorm_lt_of_basis_bound {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (E : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε : 0 < ε)
    (hE_basis : ∀ x : DOmegaIdx,
      ‖E (romegaHaarZero (ENNReal.ofReal p) x)‖ <
        ε / (2 : ℝ) ^ (2 * (x.level : ℝ) + 1 + (x.level : ℝ) / p)) : ‖E‖ < ε := by
  have hE_le : ‖E‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound E (by positivity) fun f ↦ ?_
    have hhasSum : HasSum (fun n : ℕ ↦ ∑ x ∈ DOmegaIdx.levelFinset n,
        (romegaBasis p hp).coord x f • E (romegaHaarZero (ENNReal.ofReal p) x)) (E f) :=
      DOmegaIdx.hasSum_levelFinset_of_unconditional
        ((((romegaBasis p hp).expansion f).map E E.continuous).congr_fun fun x ↦ by
          simp only [Function.comp_apply, map_smul, romegaBasis_apply])
    let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (ε * ‖f‖ / 2) * (1 / 2 : ℝ) ^ n
    have ha_sum : HasSum a (ε / 2 * ‖f‖) := by
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, show a 0 =
        0 from ite_eq_left rfl, sub_zero]
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_left (ε * ‖f‖ / 4)
      refine (h.congr_fun fun m ↦ ?_).trans_eq (by ring_nf)
      rw [show a (m + 1) = (ε * ‖f‖ / 2) * (1 / 2 : ℝ) ^ (m + 1) from
        ite_eq_right (Nat.succ_ne_zero m), pow_succ]; ring
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (level_expansion_norm_le hp E hε hE_basis f) ha_sum.summable
    calc ‖E f‖ = ‖∑' n : ℕ, ∑ x ∈ DOmegaIdx.levelFinset n,
            (romegaBasis p hp).coord x f • E (romegaHaarZero (ENNReal.ofReal p) x)‖ := by
              rw [hhasSum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖∑ x ∈ DOmegaIdx.levelFinset n,
            (romegaBasis p hp).coord x f • E (romegaHaarZero (ENNReal.ofReal p) x)‖ :=
              norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, a n :=
        hnorm_sum.tsum_le_tsum (level_expansion_norm_le hp E hε hE_basis f) ha_sum.summable
      _ = ε / 2 * ‖f‖ := ha_sum.tsum_eq
  linarith

/-- **Theorem 5.6 (`\label{thm1}`, `R_omega_p.tex:1026-1144`)**: every operator
`T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` (`1 < p < ∞`) is an orthogonal factor with error `ε` of a
diagonal operator `R` on `R_ω^{p,0}` whose diagonal entries lie in `𝒜(𝒟(T))`. -/
theorem exists_diag_orthogFactorWithError {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p),
      IsRomegaDiagonal R ∧
      romegaDiagSet (ENNReal.ofReal (p / (p - 1))) R ⊆
        romegaDiagAvgSet (ENNReal.ofReal (p / (p - 1))) T ∧
      IsOrthogFactorWithError hR0 ε T R := by
  let q := ENNReal.ofReal (p / (p - 1)); let Γ : ℝ := max ‖T‖ 1
  have hΓ : 0 < Γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT : ‖T‖ ≤ Γ := le_max_left _ _
  have hN_inj : Function.Injective (NSeq p Γ ε) := fun _ _ h ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : NSeq p Γ ε _ < NSeq p Γ ε _ := Nat.add_lt_add (kSeq_strictMono p Γ ε hlt) hlt; omega
    · have : NSeq p Γ ε _ < NSeq p Γ ε _ := Nat.add_lt_add (kSeq_strictMono p Γ ε hgt) hgt; omega
  have hbuild := linearExtendOfIdentDistrib hp (blockZero hp hΓ T hT hε) fun c ↦ by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      identDistrib_finsupp_sum_of_level (NSeq p Γ ε) hN_inj
        (fun x ↦ (blockData hp hΓ T hT hε x).B) (fun x ↦ (blockData hp hΓ T hT hε x).θ)
        (blockZero hp hΓ T hT hε) (fun x ↦ coe_romegaRandBlockZero _ _ _)
        (fun n hn ↦ identDistrib_level_pi_of_spec (blockLevelSpec hp hΓ T hT hε n hn)) c
  obtain ⟨R, ⟨hR_basis, _⟩, _⟩ :=
    exists_romegaDiag_op hp (M := ‖T‖) (abs_blockDiagEntry_le hp hΓ T hT hε)
  have hR_entry : ∀ x : DOmegaIdx, romegaDiagEntry q R x = blockDiagEntry hp hΓ T hT hε x :=
    fun x ↦ by
    rw [romegaDiagEntry_def, hR_basis x, Submodule.coe_smul, lpDualPairing_smul_right,
      coe_romegaHaarZero, lpDualPairing_romegaHaarLp]
    simp only [true_and, ↓reduceIte]; rw [mul_left_comm, inv_mul_cancel₀ x.interval.measure_pos.ne',
      mul_one]
  refine ⟨R, ?_, ?_, hbuild.1, ?_⟩
  · rw [isRomegaDiagonal_def]; exact fun x ↦ ⟨_, hR_basis x⟩
  · rw [romegaDiagSet_def]; rintro _ ⟨x,
    rfl⟩; rw [hR_entry x]; exact blockDiagEntry_mem_avgSet hp hΓ T hT hε x
  · exact opNorm_lt_of_basis_bound hp (hbuild.1.orthogCompress hR0 T - R) hε
      (blockError_basis_lt hp hR0 hΓ T hT hε hbuild.1 hbuild.2 R hR_basis)

/-! ### Part 5: Theorem 5.7 and factorization property -/

private lemma eq_id_of_diag_avg_one {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (U R : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ] romegaZeroSubspace (ENNReal.ofReal p))
    (hU : ∀ x : DOmegaIdx, romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) U x = 1)
    (hR_diag : IsRomegaDiagonal R)
    (hR_avg : romegaDiagSet (ENNReal.ofReal (p / (p - 1))) R ⊆
      romegaDiagAvgSet (ENNReal.ofReal (p / (p - 1))) U) :
    R = ContinuousLinearMap.id ℝ (romegaZeroSubspace (ENNReal.ofReal p)) := by
  let q := ENNReal.ofReal (p / (p - 1))
  have hbasis : ∀ x : DOmegaIdx, R (romegaHaarZero (ENNReal.ofReal p) x) =
      romegaHaarZero (ENNReal.ofReal p) x := fun x ↦ by
    have hmem : romegaDiagEntry q R x ∈ romegaDiagAvgSet q U := by
      rw [romegaDiagSet_def] at hR_avg; exact hR_avg ⟨x, rfl⟩
    rw [romegaDiagAvgSet_def] at hmem; obtain ⟨s, hsne, hs⟩ := hmem
    have h1 : romegaDiagEntry q R x = 1 := by
      rw [hs]; calc (s.card : ℝ)⁻¹ * ∑ y ∈ s, romegaDiagEntry q U y
          = (s.card : ℝ)⁻¹ * ∑ _y ∈ s, (1 : ℝ) :=
            congrArg ((s.card : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun y _ ↦ hU y)
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 hsne.card_pos.ne')]
    rw [hR_diag.apply_romegaHaarZero q x, h1, one_smul]
  have hcl : IsClosed { u : romegaZeroSubspace (ENNReal.ofReal p) |
      R u = ContinuousLinearMap.id ℝ (romegaZeroSubspace (ENNReal.ofReal p)) u } :=
    isClosed_eq R.continuous continuous_id
  exact ContinuousLinearMap.ext fun u ↦ hcl.closure_subset_iff.2 (by
    intro v hv; obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
    simp only [Set.mem_ofPred_eq, Finsupp.sum, map_sum, ContinuousLinearMap.id_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hbasis x])
    ((dense_romegaHaarZero_span p hp).closure_eq ▸ Set.mem_univ u)

/-- **Theorem 5.7 (`\label{large diagonal theorem}`, `R_omega_p.tex:1147-1177`)**: if
`T : R_ω^{p,0} →L[ℝ] R_ω^{p,0}` (`1 < p < ∞`) has diagonal entries bounded below in absolute
value by `δ > 0`, then for every `0 < ε < 1`, `T` is a `K`-factor of the identity with
`K = (2 * (p^* - 1)^4 / (δ * (1 - ε))) * (p^* / 2)^{3/2}`. -/
theorem isKFactorOfId_of_largeDiagonal {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (T : romegaZeroSubspace (ENNReal.ofReal p) →L[ℝ]
      romegaZeroSubspace (ENNReal.ofReal p))
    {δ : ℝ} (hδ : 0 < δ)
    (hdiag : ∀ x : DOmegaIdx,
      δ ≤ |romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) T x|)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    T.IsKFactorOfId
      ((2 * (burkholderPStar p - 1) ^ 4 / (δ * (1 - ε))) *
        (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) := by
  let q := ENNReal.ofReal (p / (p - 1))
  obtain ⟨S, ⟨hS_basis, hS_norm⟩, _⟩ := exists_romegaDiag_op hp (M := δ⁻¹)
    (d := fun x ↦ (romegaDiagEntry q T x)⁻¹) fun x ↦ by rw [abs_inv]; exact inv_anti₀ hδ (hdiag x)
  have hTS_diag : ∀ x : DOmegaIdx, romegaDiagEntry q (T.comp S) x = 1 := fun x ↦ by
    have hne : romegaDiagEntry q T x ≠ 0 := abs_pos.1 (lt_of_lt_of_le hδ (hdiag x))
    rw [romegaDiagEntry_def, ContinuousLinearMap.comp_apply, hS_basis x, map_smul,
      Submodule.coe_smul, lpDualPairing_smul_right, mul_left_comm, ← romegaDiagEntry_def]
    exact inv_mul_cancel₀ hne
  obtain ⟨R, hR_diag, hR_avg, j, hj⟩ := exists_diag_orthogFactorWithError hp hR0 (T.comp S) hε0
  rw [eq_id_of_diag_avg_one hp (T.comp S) R hTS_diag hR_diag hR_avg] at hj
  let hYj := hR0.of_distributionalIso j.isoRange
  let projLM : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval) →ₗ[ℝ] j.range :=
    { toFun := fun f ↦ ⟨hYj.orthogProjLp f, hYj.orthogProjLp_mem f⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add hYj.orthogProjLp f₁ f₂)
      map_smul' := fun c f ↦ Subtype.ext (map_smul hYj.orthogProjLp c f) }
  have hproj_bd : ∀ f, ‖projLM f‖ ≤ romegaConst p * ‖f‖ := fun f ↦
    (hYj.orthogProjLp.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hYj.norm_orthogProjLp_le (norm_nonneg f))
  let P0 := projLM.mkContinuous (romegaConst p) hproj_bd
  let A := j.symmRange.comp (P0.comp (romegaZeroSubspace (ENNReal.ofReal p)).subtypeL)
  let B := S.comp j.toContinuousLinearMap
  have hP0_sub : ‖P0.comp (romegaZeroSubspace (ENNReal.ofReal p)).subtypeL‖ ≤ romegaConst p :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (projLM.mkContinuous_norm_le (romegaConst_pos hp).le hproj_bd)
        (Submodule.norm_subtypeL_le _) (norm_nonneg _) (romegaConst_pos hp).le).trans_eq (mul_one _)
  have hA_norm : ‖A‖ ≤ romegaConst p := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul j.norm_symmRange_le hP0_sub (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hB_norm : ‖B‖ ≤ (burkholderPStar p - 1) ^ 2 * δ⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul hS_norm j.norm_toContinuousLinearMap_le (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hδ.le))).trans_eq (mul_one _)
  refine (ContinuousLinearMap.isKFactorOfId_of_norm_comp_sub_id_lt hε1
    ((show A.comp (T.comp B) = j.orthogCompress hR0 (T.comp S) from by
      ext x; rw [j.orthogCompress_apply]; rfl).symm ▸ hj)).mono ?_
  calc ‖A‖ * ‖B‖ / (1 - ε) ≤ romegaConst p * ((burkholderPStar p - 1) ^ 2 * δ⁻¹) / (1 - ε) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hA_norm hB_norm (norm_nonneg B) (romegaConst_pos hp).le)
          (sub_pos.2 hε1).le
    _ = (2 * (burkholderPStar p - 1) ^ 4 / (δ * (1 - ε))) *
          (burkholderPStar p / 2) ^ (3 / 2 : ℝ) := by
        rw [romegaConst_def, brsConst_def]; field_simp [hδ.ne', (sub_pos.2 hε1).ne']

/-- **Factorization property of `R_ω^{p,0}`** (`1 < p < ∞`): the standard unconditional Schauder
basis `romegaBasis p hp` of `R_ω^{p,0}` has the factorization property. -/
theorem hasFactorizationProperty_romegaBasis {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p))) :
    (romegaBasis p hp).HasFactorizationProperty := by
  rw [GeneralSchauderBasis.hasFactorizationProperty_iff]
  intro T hT; rw [GeneralSchauderBasis.hasLargeDiagonal_iff] at hT; obtain ⟨δ, hδ, hdiag⟩ := hT
  have hdiag' : ∀ x : DOmegaIdx, δ ≤ |romegaDiagEntry (ENNReal.ofReal (p / (p - 1))) T x| :=
    fun x ↦ by
    simpa only [romegaBasis_coord, romegaBasis_apply, romegaCoordCLM_apply, romegaDiagEntry_def,
      Real.norm_eq_abs] using hdiag x
  exact (isKFactorOfId_of_largeDiagonal hp hR0 T hδ hdiag' (ε := 1 / 2)
    (by norm_num) (by norm_num)).isFactorOfId

end Papers.arxiv_2401_09583.BRS
