module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v1),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.CombinedOnline

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arimoto-Blahut Extension for Combined Batch and Online Learning

Formalization of Section V-A-3 (`main.tex:766-817`) of `arXiv:2405.07252v1`:
* Repaired Corollary 1 (`main.tex:769-788`) with $1/L$ normalization, paired with a standard-axiom
  counterexample to the literal unscaled lower bound in `main.tex:779`;
* Algorithm 2 (`\label{ArimotoBlahutAlgComb}`, `main.tex:794-817`) and stopping bounds.

## Source correspondence

* Section V-A-3 (`main.tex:766-817`): `combAbLowerBound`, `combAbUpperBound`,
  `corCombinedArimotoBlahut_sandwich`, `unscaledCombLowerBound`,
  `unscaledCombLowerBound_counterexample`, `combAbUnnormWeight`, `combAbUpdateStep`, `combAbIter`,
  `combAbStopping_regret_gap`, `combAbStopping_midpoint_error`.

## Formalization Notes

* Corollary 1 (`main.tex:779,785`) omits the $1/L$ factor present in `combRegret` and Theorem 4.
  `combAbLowerBound` and `combAbUpperBound` formalize the repaired $1/L$-scaled bounds, while
  `unscaledCombLowerBound_counterexample` refutes the literal unscaled lower bound for $N = 1$,
  $L = 2$ on binary product distributions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2405_07252

section CombinedArimotoBlahutAndErratum

variable {Y : Type*}

private lemma inv_natCast_pos' {L : ℕ} (hL : 1 ≤ L) : (0 : ℝ) < (L : ℝ)⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr hL)

/-- Repaired Arimoto-Blahut lower bound
$R_L = \frac{1}{L} E_\pi\{D_{c,N,L}(P_\phi \Vert Q_\pi) - D_{c,N,L}(P_\phi \Vert \Theta)\}$
(`main.tex:779`, repaired with $1/L$). -/
@[expose] def combAbLowerBound [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (_hL : 1 ≤ L)
    (Θ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) : EReal :=
  (((L : ℝ)⁻¹ : ℝ) : EReal) *
    ((priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ (combMixturePredictor N L p)) :
        EReal) -
      (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal))

lemma combAbLowerBound_def [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Θ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) :
    combAbLowerBound N hL Θ p = (((L : ℝ)⁻¹ : ℝ) : EReal) *
      ((priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ (combMixturePredictor N L p)) :
          EReal) -
        (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal)) := rfl

/-- Repaired Arimoto-Blahut upper bound $R_U = \sup_{P_\phi \in \Phi} \frac{1}{L}
(D_{c,N,L}(P_\phi \Vert Q_\pi) - D_{c,N,L}(P_\phi \Vert \Theta))$
(`main.tex:785`, repaired with $1/L$). -/
@[expose] def combAbUpperBound [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (_hL : 1 ≤ L)
    (Θ Φ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) : EReal :=
  ⨆ P_φ ∈ Φ, (((L : ℝ)⁻¹ : ℝ) : EReal) *
    ((combCondKLDiv N L P_φ (combMixturePredictor N L p) : EReal) -
      (combCondSetDiv N L P_φ Θ : EReal))

lemma combAbUpperBound_def [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    (Θ Φ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) :
    combAbUpperBound N hL Θ Φ p = ⨆ P_φ ∈ Φ, (((L : ℝ)⁻¹ : ℝ) : EReal) *
      ((combCondKLDiv N L P_φ (combMixturePredictor N L p) : EReal) -
        (combCondSetDiv N L P_φ Θ : EReal)) := rfl

/-- Repaired Corollary 1 lower bound: $R_L \le R^*_{N,L}(\Theta, \Phi)$. -/
theorem combAbLowerBound_le_minimaxCombRegret [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ}
    (hL : 1 ≤ L) {Θ Φ : Set (PMF (Fin (N + L) → Y))} (_hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn Φ p) :
    combAbLowerBound N hL Θ p ≤ minimaxCombRegret N hL Θ Φ := by
  rw [combAbLowerBound_def,
    ← combPriorCondMutualInfo_eq_priorExpectation_combCondKLDiv N L p hp.1]
  exact combRegretObjective_le_minimaxCombRegret N hL hp

/-- Repaired Corollary 1 upper bound: $R^*_{N,L}(\Theta, \Phi) \le R_U$. -/
theorem minimaxCombRegret_le_combAbUpperBound [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ}
    (hL : 1 ≤ L) (Θ Φ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) :
    minimaxCombRegret N hL Θ Φ ≤ combAbUpperBound N hL Θ Φ p := by
  rw [minimaxCombRegret_def, combAbUpperBound_def]
  refine iInf_le_of_le (combMixturePredictor N L p) (iSup₂_le fun P_φ hφ ↦ iSup₂_le fun P_θ hθ ↦
    le_iSup₂_of_le P_φ hφ ?_)
  rw [combRegret_def]
  exact mul_le_mul_of_nonneg_left (EReal.sub_le_sub le_rfl
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (combCondSetDiv_le_of_mem N L P_φ hθ)))
    (EReal.coe_nonneg.mpr (inv_natCast_pos' hL).le)

/-- **Corollary 1 (Repaired $1/L$-scaled sandwich)** (`main.tex:769-788`). -/
theorem corCombinedArimotoBlahut_sandwich [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ}
    (hL : 1 ≤ L) {Θ Φ : Set (PMF (Fin (N + L) → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn Φ p) :
    combAbLowerBound N hL Θ p ≤ minimaxCombRegret N hL Θ Φ ∧
      minimaxCombRegret N hL Θ Φ ≤ combAbUpperBound N hL Θ Φ p :=
  ⟨combAbLowerBound_le_minimaxCombRegret N hL hΘ hp,
    minimaxCombRegret_le_combAbUpperBound N hL Θ Φ p⟩

/-- Literal unscaled lower bound $R_L^{\mathrm{unscaled}}$ from `main.tex:779` (missing $1/L$). -/
@[expose] def unscaledCombLowerBound [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) : EReal :=
  (priorExpectation p (fun P_φ ↦ combCondKLDiv N L P_φ (combMixturePredictor N L p)) : EReal) -
    (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal)

lemma unscaledCombLowerBound_def [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (p : PMF (PMF (Fin (N + L) → Y))) :
    unscaledCombLowerBound N L Θ p = (priorExpectation p
        (fun P_φ ↦ combCondKLDiv N L P_φ (combMixturePredictor N L p)) : EReal) -
      (priorExpectation p (fun P_φ ↦ combCondSetDiv N L P_φ Θ) : EReal) := rfl

private def boolBernPMF (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (q : ℝ≥0∞) else 1 - q) (by
    have hq1 : (q : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hq
    simp [add_tsub_cancel_of_le hq1])

/-- Combined binary model on `Fin (1 + 2) → Bool` with uniform prefix `y_0 ~ Ber(1/2)` and
i.i.d. `Ber(q)` suffix `(y_1, y_2)`. -/
def combBernModel (q : ℝ≥0) (hq : q ≤ 1) : PMF (Fin (1 + 2) → Bool) :=
  PMF.ofFintype (fun y : Fin (1 + 2) → Bool ↦
      (1 / 2 : ℝ≥0∞) * boolBernPMF q hq (y 1) * boolBernPMF q hq (y 2)) (by
    let e : (Fin (1 + 2) → Bool) ≃ Bool × (Bool × Bool) :=
      ⟨fun y ↦ (y 0, (y 1, y 2)), fun p i ↦ if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2,
       fun y ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum : (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (1 / 2 : ℝ≥0∞) * boolBernPMF q hq (e.symm (b₀, (b₁, b₂)) 1) *
          boolBernPMF q hq (e.symm (b₀, (b₁, b₂)) 2)) =
        (∑ _ : Bool, (1 / 2 : ℝ≥0∞)) * (∑ b₁ : Bool, boolBernPMF q hq b₁) *
          (∑ b₂ : Bool, boolBernPMF q hq b₂) := by
      simp [e]; ring
    rw [hsum, (tsum_fintype _).symm.trans (boolBernPMF q hq).tsum_coe, mul_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- **Case 1 Erratum Counterexample**: for `N = 1`, `L = 2`, `Y = Bool`, `Θ = Φ = {P₀, P₁}` with
`P₀` using `Ber(1/100)` and `P₁` using `Ber(99/100)` on the `L = 2` suffix and uniform prior
`p = (1/2, 1/2)`, the literal unscaled lower bound (`main.tex:779`) strictly exceeds
`minimaxCombRegret`. -/
theorem unscaledCombLowerBound_counterexample :
    let P₀ := combBernModel (1 / 100 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num)
    let P₁ := combBernModel (99 / 100 : ℝ≥0) (by rw [← NNReal.coe_le_coe]; norm_num)
    let Φ : Set (PMF (Fin (1 + 2) → Bool)) := {P₀, P₁}
    let p : PMF (PMF (Fin (1 + 2) → Bool)) :=
      (PMF.pure P₀).mix (by ext; norm_num : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1) (PMF.pure P₁)
    P₀ ≠ P₁ ∧ Φ.Nonempty ∧ IsFinPriorOn Φ p ∧
      (∀ P ∈ Φ, ∀ y : Fin (1 + 2) → Bool, P y ≠ 0) ∧
      minimaxCombRegret 1 (by decide : 1 ≤ 2) Φ Φ < unscaledCombLowerBound 1 2 Φ p := by
  have hq0 : (1 / 100 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hq1 : (99 / 100 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hhalf : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by ext; norm_num
  let P₀ := combBernModel (1 / 100 : ℝ≥0) hq0
  let P₁ := combBernModel (99 / 100 : ℝ≥0) hq1
  let Φ : Set (PMF (Fin (1 + 2) → Bool)) := {P₀, P₁}
  let p : PMF (PMF (Fin (1 + 2) → Bool)) := (PMF.pure P₀).mix hhalf (PMF.pure P₁)
  have hbern_real : ∀ {q : ℝ≥0} (hq : q ≤ 1) (b : Bool),
      (boolBernPMF q hq b).toReal = if b then (q : ℝ) else 1 - q := fun {q} hq b ↦ by
    cases b <;> simp only [boolBernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    · rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_toReal, NNReal.coe_sub hq,
        NNReal.coe_one]
    · simp
  have hmod_real : ∀ {q : ℝ≥0} (hq : q ≤ 1) (y : Fin 3 → Bool), (combBernModel q hq y).toReal =
      (1 / 2 : ℝ) * (if y 1 then (q : ℝ) else 1 - q) * (if y 2 then (q : ℝ) else 1 - q) := by
    intro q hq y; simp only [combBernModel, PMF.ofFintype_apply, ENNReal.toReal_mul, hbern_real,
      one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hne : P₀ ≠ P₁ := fun h ↦ by
    have hv := congrArg (fun P : PMF (Fin 3 → Bool) ↦ (P (fun _ ↦ true)).toReal) h
    simp only [P₀, P₁, hmod_real] at hv; norm_num at hv
  have hp : IsFinPriorOn Φ p := isFinPriorOn_mix hhalf (isFinPriorOn_pure (by simp [Φ]))
    (isFinPriorOn_pure (by simp [Φ]))
  have hfull : ∀ {q : ℝ≥0} (hq : q ≤ 1), 0 < q → q < 1 → ∀ y : Fin 3 → Bool,
      combBernModel q hq y ≠ 0 := fun hq h0 h1 y ↦ by
    have hb : ∀ b : Bool, boolBernPMF _ hq b ≠ 0 := fun b ↦ by
      cases b <;> simp only [boolBernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      · exact (tsub_pos_of_lt (ENNReal.coe_lt_one_iff.mpr h1)).ne'
      · exact (ENNReal.coe_pos.mpr h0).ne'
    simp only [combBernModel, PMF.ofFintype_apply]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hb (y 1))) (hb (y 2))
  have hΦ_full : ∀ P ∈ Φ, ∀ y : Fin 3 → Bool, P y ≠ 0 := by
    rintro P (rfl | rfl) y
    · exact hfull hq0 (by norm_num) (by norm_num) y
    · exact hfull hq1 (by norm_num) (by norm_num) y
  have hpre_val : ∀ {q : ℝ≥0} (hq : q ≤ 1) (u : Fin 1 → Bool),
      combPrefixPMF 1 2 (combBernModel q hq) u = (1 / 2 : ℝ≥0∞) := fun {q} hq u ↦ by
    rw [combPrefixPMF_apply_eq_sum]
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      ⟨fun v ↦ (v 0, v 1), fun b i ↦ if i = 0 then b.1 else b.2,
       fun v ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hj : ∀ b₁ b₂ : Bool, combBernModel q hq (combJoin 1 2 u (e2.symm (b₁, b₂))) =
        (1 / 2 : ℝ≥0∞) * boolBernPMF q hq b₁ * boolBernPMF q hq b₂ := fun b₁ b₂ ↦ by
      change (1 / 2 : ℝ≥0∞) * boolBernPMF q hq (combJoin 1 2 u (e2.symm (b₁, b₂)) (Fin.natAdd 1 0))
          * boolBernPMF q hq (combJoin 1 2 u (e2.symm (b₁, b₂)) (Fin.natAdd 1 1)) = _
      rw [combJoin_def]; dsimp only; rw [Fin.addCases_right, Fin.addCases_right]; rfl
    have hsum_in : ∀ b₁ : Bool, ∑ b₂ : Bool,
        (1 / 2 : ℝ≥0∞) * boolBernPMF q hq b₁ * boolBernPMF q hq b₂ =
        (1 / 2 : ℝ≥0∞) * boolBernPMF q hq b₁ := fun b₁ ↦ by
      rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (boolBernPMF q hq).tsum_coe, mul_one]
    simp_rw [hj, hsum_in, ← Finset.mul_sum,
      (tsum_fintype _).symm.trans (boolBernPMF q hq).tsum_coe, mul_one]
  let Q := combMixturePredictor 1 2 p
  have hmix_pure : ∀ P : PMF (Fin 3 → Bool), mixtureJointPMF (PMF.pure P) = P := fun P ↦ by
    have hpure : (PMF.pure P).support.Finite := by
      rw [PMF.support_pure]; exact Set.finite_singleton P
    ext z; rw [mixtureJointPMF_apply_eq_sum _ hpure,
      Finset.sum_eq_single P (fun P' hP' _ ↦ by
        simp only [Set.Finite.mem_toFinset, PMF.mem_support_iff, PMF.pure_apply] at hP'
        split_ifs at hP' <;> simp_all)
        (fun h ↦ False.elim (h (hpure.mem_toFinset.mpr (by simp))))]
    simp
  have hmix_eq : ∀ y : Fin 3 → Bool,
      combMixtureJointPMF 1 2 p y = (1 / 2 : ℝ≥0∞) * P₀ y + (1 / 2 : ℝ≥0∞) * P₁ y := fun y ↦ by
    rw [combMixtureJointPMF_def, mixtureJointPMF_mix, PMF.mix_apply, hmix_pure, hmix_pure]
    simp only [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  have hmix_pre : ∀ u, combPrefixPMF 1 2 (combMixtureJointPMF 1 2 p) u = (1 / 2 : ℝ≥0∞) := by
    intro u; rw [combPrefixPMF_apply_eq_sum]
    simp_rw [hmix_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← combPrefixPMF_apply_eq_sum]
    dsimp only [P₀, P₁]
    rw [hpre_val hq0 u, hpre_val hq1 u, ← two_mul, ← mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hQ_real : ∀ y : Fin 3 → Bool, (Q (combPrefix 1 2 y) (combSuffix 1 2 y)).toReal =
      (P₀ y).toReal + (P₁ y).toReal := fun y ↦ by
    have hne_pre : combPrefixPMF 1 2 (combMixtureJointPMF 1 2 p) (combPrefix 1 2 y) ≠ 0 := by
      rw [hmix_pre]; norm_num
    rw [show Q = combMixturePredictor 1 2 p from rfl, combMixturePredictor_def,
      toReal_combModelCondKernel_of_prefix_ne_zero 1 2 hne_pre, combCondProb_def,
      combJoin_combPrefix_combSuffix, hmix_eq, hmix_pre,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (by norm_num) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  have hQ_supp : ∀ P ∈ Φ, ∀ y : Fin 3 → Bool,
      P y ≠ 0 → Q (combPrefix 1 2 y) (combSuffix 1 2 y) ≠ 0 := fun P _ y _ h0 ↦ by
    have hq := hQ_real y; rw [h0, ENNReal.toReal_zero] at hq
    linarith [ENNReal.toReal_pos (hΦ_full P₀ (by simp [Φ]) y) (PMF.apply_ne_top _ _),
      ENNReal.toReal_pos (hΦ_full P₁ (by simp [Φ]) y) (PMF.apply_ne_top _ _)]
  have hupper : minimaxCombRegret 1 (by decide : 1 ≤ 2) Φ Φ ≤ ((Real.log 2 / 2 : ℝ) : EReal) := by
    rw [minimaxCombRegret_def]
    refine iInf_le_of_le Q (iSup₂_le fun P_φ hφ ↦ iSup₂_le fun _ _ ↦ ?_)
    have hKL_le : combCondKLDiv 1 2 P_φ Q ≤ ENNReal.ofReal (Real.log 2) := by
      rw [combCondKLDiv_eq_ofReal_sum 1 (by decide : 1 ≤ 2) (hQ_supp P_φ hφ)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ y : Fin 3 → Bool, (P_φ y).toReal * Real.log (combCondProb 1 2 P_φ y /
              (Q (combPrefix 1 2 y) (combSuffix 1 2 y)).toReal)
          ≤ ∑ y : Fin 3 → Bool, (P_φ y).toReal * Real.log 2 := Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos
              (combCondProb_pos_of_ne_zero 1 2 (hΦ_full P_φ hφ y))
              (ENNReal.toReal_pos (hQ_supp P_φ hφ y (hΦ_full P_φ hφ y))
                (PMF.apply_ne_top _ _))) (by
              have hpreφ : (combPrefixPMF 1 2 P_φ (combPrefix 1 2 y)).toReal = 1 / 2 := by
                rcases hφ with rfl | rfl
                · rw [hpre_val hq0]; norm_num
                · rw [hpre_val hq1]; norm_num
              rw [combCondProb_def, hpreφ, hQ_real]
              have hle_sum : (P_φ y).toReal ≤ (P₀ y).toReal + (P₁ y).toReal := by
                rcases hφ with rfl | rfl <;> [linarith [ENNReal.toReal_nonneg (a := P₁ y)];
                  linarith [ENNReal.toReal_nonneg (a := P₀ y)]]
              have hpos_sum : 0 < (P₀ y).toReal + (P₁ y).toReal := by
                linarith [ENNReal.toReal_pos (hΦ_full P₀ (by simp [Φ]) y) (PMF.apply_ne_top _ _),
                  ENNReal.toReal_pos (hΦ_full P₁ (by simp [Φ]) y) (PMF.apply_ne_top _ _)]
              rw [div_div, div_le_iff₀ (mul_pos (by norm_num) hpos_sum)]; nlinarith))
              ENNReal.toReal_nonneg
        _ = Real.log 2 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [combRegret_def]
    refine (mul_le_mul_of_nonneg_left
      (by simpa using EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _))
      (EReal.coe_nonneg.mpr (by norm_num))).trans ?_
    refine (mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hKL_le)
      (EReal.coe_nonneg.mpr (by norm_num))).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num)), ← EReal.coe_mul]
    congr 1; ring
  have hKL_val : ∀ {q : ℝ≥0} (hq : q ≤ 1), q = 1 / 100 ∨ q = 99 / 100 →
      combCondKLDiv 1 2 (combBernModel q hq) Q = ENNReal.ofReal
        (9801 / 10000 * Real.log (9801 / 4901) + 1 / 10000 * Real.log (1 / 4901)) := by
    intro q hq hq_case
    have hPφ : combBernModel q hq ∈ Φ := by
      rcases hq_case with rfl | rfl <;> [left; right] <;> rfl
    rw [combCondKLDiv_eq_ofReal_sum 1 (by decide : 1 ≤ 2) (hQ_supp _ hPφ)]; congr 1
    let e3 : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) :=
      ⟨fun y ↦ (y 0, (y 1, y 2)), fun b i ↦ if i = 0 then b.1 else if i = 1 then b.2.1 else b.2.2,
       fun y ↦ by ext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩
    rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, combCondProb_def, hQ_real]
    rcases hq_case with rfl | rfl <;>
      · simp only [e3, P₀, P₁, hpre_val, hmod_real]; norm_num; ring
  have hlog_two_le : Real.log 2 ≤ 19 / 24 := by
    have h43 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have h98 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    rw [show (2 : ℝ) = (4 / 3) * ((4 / 3) * (9 / 8)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog_num : 3 / 7 ≤ Real.log (9801 / 4901) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 4)
    have h2 : (3 / 7 : ℝ) ≤ 1 - (7 / 4)⁻¹ := by norm_num
    exact (h2.trans h1).trans (Real.log_le_log (by norm_num) (by norm_num))
  have hlog_den : -(13 * Real.log 2) ≤ Real.log (1 / 4901) := by
    rw [one_div, Real.log_inv, neg_le_neg_iff]
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4901) (by norm_num : (4901 : ℝ) ≤ 2 ^ 13)
    rwa [Real.log_pow] at h1
  have hlower : ((Real.log 2 / 2 : ℝ) : EReal) < unscaledCombLowerBound 1 2 Φ p := by
    rw [unscaledCombLowerBound_def]
    have hset0 : priorExpectation p (fun P_φ ↦ combCondSetDiv 1 2 P_φ Φ) = 0 := by
      simp only [p, priorExpectation_mix, priorExpectation_pure,
        combCondSetDiv_eq_zero_of_mem 1 2 (by simp [Φ] : P₀ ∈ Φ),
        combCondSetDiv_eq_zero_of_mem 1 2 (by simp [Φ] : P₁ ∈ Φ), mul_zero, add_zero]
    have hexp : priorExpectation p (fun P_φ ↦ combCondKLDiv 1 2 P_φ Q) = ENNReal.ofReal
        (9801 / 10000 * Real.log (9801 / 4901) + 1 / 10000 * Real.log (1 / 4901)) := by
      simp only [p, priorExpectation_mix, priorExpectation_pure]
      rw [hKL_val hq0 (Or.inl rfl), hKL_val hq1 (Or.inr rfl), ← two_mul, ← mul_assoc, one_div,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hset0, EReal.coe_ennreal_zero, sub_zero, hexp, EReal.coe_ennreal_ofReal]
    refine lt_of_lt_of_le ?_ (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    rw [EReal.coe_lt_coe_iff]; linarith
  exact ⟨hne, ⟨P₀, Set.mem_insert P₀ {P₁}⟩, hp, hΦ_full, hupper.trans_lt hlower⟩

end CombinedArimotoBlahutAndErratum

section CombinedArimotoBlahutAlgorithm

variable {Y : Type*}

/-- Unnormalized multiplicative-weights update $\tilde{\pi}(\phi_j)_{i+1} = \pi_i(\phi_j)
\exp(\lambda(D_{c,N,L}(P_{\phi_j} \Vert Q_{\pi_i}) - D_{c,N,L}(P_{\phi_j} \Vert \Theta)))$
(`arXiv:2405.07252v1`, Algorithm 2, `main.tex:807-808`). -/
@[expose] def combAbUnnormWeight [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p : PMF (PMF (Fin (N + L) → Y)))
    (P_φ : PMF (Fin (N + L) → Y)) : ℝ≥0∞ :=
  if p P_φ = 0 ∨ combCondSetDiv N L P_φ Θ = ⊤ then 0
  else p P_φ * ENNReal.ofReal (Real.exp (lam *
    ((combCondKLDiv N L P_φ (combMixturePredictor N L p)).toReal -
      (combCondSetDiv N L P_φ Θ).toReal)))

lemma combAbUnnormWeight_def [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p : PMF (PMF (Fin (N + L) → Y)))
    (P_φ : PMF (Fin (N + L) → Y)) :
    combAbUnnormWeight N L Θ lam p P_φ =
      if p P_φ = 0 ∨ combCondSetDiv N L P_φ Θ = ⊤ then 0
      else p P_φ * ENNReal.ofReal (Real.exp (lam *
        ((combCondKLDiv N L P_φ (combMixturePredictor N L p)).toReal -
          (combCondSetDiv N L P_φ Θ).toReal))) := rfl

/-- Normalized multiplicative-weights Arimoto-Blahut update step for combined batch-online
learning (`main.tex:809`). -/
@[expose] def combAbUpdateStep [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p : PMF (PMF (Fin (N + L) → Y))) :
    PMF (PMF (Fin (N + L) → Y)) :=
  let Z : ℝ≥0∞ := ∑' P_φ, combAbUnnormWeight N L Θ lam p P_φ
  ⟨fun P_φ ↦ if Z ≠ 0 ∧ Z ≠ ⊤ then combAbUnnormWeight N L Θ lam p P_φ / Z else p P_φ, by
    by_cases hZ : Z ≠ 0 ∧ Z ≠ ⊤
    · simp_rw [ite_eq_left hZ]
      refine CompleteLattice.summable.hasSum_iff.mpr ?_
      simp_rw [div_eq_mul_inv]; rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
      exact ENNReal.div_self hZ.1 hZ.2
    · simp_rw [ite_eq_right hZ]; exact p.property⟩

@[simp] lemma combAbUpdateStep_apply [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p : PMF (PMF (Fin (N + L) → Y)))
    (P_φ : PMF (Fin (N + L) → Y)) :
    combAbUpdateStep N L Θ lam p P_φ =
      let Z : ℝ≥0∞ := ∑' P', combAbUnnormWeight N L Θ lam p P'
      if Z ≠ 0 ∧ Z ≠ ⊤ then combAbUnnormWeight N L Θ lam p P_φ / Z else p P_φ := rfl

/-- `combAbUpdateStep` preserves finite support within $\Phi$. -/
theorem isFinPriorOn_combAbUpdateStep [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) {Φ : Set (PMF (Fin (N + L) → Y))}
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn Φ p) :
    IsFinPriorOn Φ (combAbUpdateStep N L Θ lam p) := by
  have hsub : (combAbUpdateStep N L Θ lam p).support ⊆ p.support := fun P_φ hP ↦ by
    rw [PMF.mem_support_iff] at hP ⊢; intro hP0; apply hP
    rw [combAbUpdateStep_apply]; dsimp only; split_ifs
    · rw [combAbUnnormWeight_def, ite_eq_left (Or.inl hP0), ENNReal.zero_div]
    · exact hP0
  exact ⟨hp.1.subset hsub, hsub.trans hp.2⟩

/-- $n$-step Algorithm 2 iteration starting from initial prior $\pi_0$ (`main.tex:794-817`). -/
@[expose] def combAbIter [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin (N + L) → Y))) :
    ℕ → PMF (PMF (Fin (N + L) → Y))
  | 0 => p₀
  | n + 1 => combAbUpdateStep N L Θ lam (combAbIter N L Θ lam p₀ n)

@[simp] lemma combAbIter_zero [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin (N + L) → Y))) :
    combAbIter N L Θ lam p₀ 0 = p₀ := rfl

@[simp] lemma combAbIter_succ [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) (p₀ : PMF (PMF (Fin (N + L) → Y))) (n : ℕ) :
    combAbIter N L Θ lam p₀ (n + 1) =
      combAbUpdateStep N L Θ lam (combAbIter N L Θ lam p₀ n) := rfl

/-- Every iterate `combAbIter` remains a finitely supported prior on $\Phi$. -/
theorem isFinPriorOn_combAbIter [Fintype Y] [Nonempty Y] (N L : ℕ)
    (Θ : Set (PMF (Fin (N + L) → Y))) (lam : ℝ) {Φ : Set (PMF (Fin (N + L) → Y))}
    {p₀ : PMF (PMF (Fin (N + L) → Y))} (hp₀ : IsFinPriorOn Φ p₀) (n : ℕ) :
    IsFinPriorOn Φ (combAbIter N L Θ lam p₀ n) := by
  induction n with
  | zero => exact hp₀
  | succ _ ih => exact isFinPriorOn_combAbUpdateStep N L Θ lam ih

/-- **Algorithm 2 stopping-gap corollary**: once $R_U - R_L \le \varepsilon$ (with $1/L$ scaling),
$R^*_{N,L}(\Theta, \Phi)$ lies within $\varepsilon$ of $R_L$ and $R_U$. -/
theorem combAbStopping_regret_gap [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {Θ Φ : Set (PMF (Fin (N + L) → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn Φ p) {ε : ℝ}
    (hstop : combAbUpperBound N hL Θ Φ p - combAbLowerBound N hL Θ p ≤ (ε : EReal)) :
    minimaxCombRegret N hL Θ Φ - combAbLowerBound N hL Θ p ≤ (ε : EReal) ∧
      combAbUpperBound N hL Θ Φ p - minimaxCombRegret N hL Θ Φ ≤ (ε : EReal) := by
  obtain ⟨h1, h2⟩ := corCombinedArimotoBlahut_sandwich N hL hΘ hp
  exact ⟨(EReal.sub_le_sub h2 le_rfl).trans hstop, (EReal.sub_le_sub le_rfl h1).trans hstop⟩

/-- **Algorithm 2 midpoint estimator bound**: when $R_L$ and $R_U$ are finite and
$R_U - R_L \le \varepsilon$, $(R_L + R_U)/2$ approximates $R^*_{N,L}(\Theta, \Phi)$ within
$\varepsilon / 2$. -/
theorem combAbStopping_midpoint_error [Fintype Y] [Nonempty Y] (N : ℕ) {L : ℕ} (hL : 1 ≤ L)
    {Θ Φ : Set (PMF (Fin (N + L) → Y))} (hΘ : Θ.Nonempty)
    {p : PMF (PMF (Fin (N + L) → Y))} (hp : IsFinPriorOn Φ p) {ε : ℝ}
    (hL_top : combAbLowerBound N hL Θ p ≠ ⊤) (hL_bot : combAbLowerBound N hL Θ p ≠ ⊥)
    (hU_top : combAbUpperBound N hL Θ Φ p ≠ ⊤) (hU_bot : combAbUpperBound N hL Θ Φ p ≠ ⊥)
    (hstop : (combAbUpperBound N hL Θ Φ p).toReal - (combAbLowerBound N hL Θ p).toReal ≤ ε) :
    |(minimaxCombRegret N hL Θ Φ).toReal -
        ((combAbLowerBound N hL Θ p).toReal + (combAbUpperBound N hL Θ Φ p).toReal) / 2| ≤
      ε / 2 := by
  obtain ⟨h1, h2⟩ := corCombinedArimotoBlahut_sandwich N hL hΘ hp
  have hM_bot : minimaxCombRegret N hL Θ Φ ≠ ⊥ :=
    ne_of_gt ((bot_lt_iff_ne_bot.mpr hL_bot).trans_le h1)
  have hM_top : minimaxCombRegret N hL Θ Φ ≠ ⊤ :=
    ne_of_lt (h2.trans_lt (lt_top_iff_ne_top.mpr hU_top))
  have hL_real : (combAbLowerBound N hL Θ p).toReal ≤ (minimaxCombRegret N hL Θ Φ).toReal := by
    rwa [← EReal.coe_toReal hL_top hL_bot, ← EReal.coe_toReal hM_top hM_bot,
      EReal.coe_le_coe_iff] at h1
  have hU_real : (minimaxCombRegret N hL Θ Φ).toReal ≤ (combAbUpperBound N hL Θ Φ p).toReal := by
    rwa [← EReal.coe_toReal hM_top hM_bot, ← EReal.coe_toReal hU_top hU_bot,
      EReal.coe_le_coe_iff] at h2
  rw [abs_le]; constructor <;> linarith

end CombinedArimotoBlahutAlgorithm

end Papers.arxiv_2405_07252
