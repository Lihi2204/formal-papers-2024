module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Papers.arxiv_2407_20128.LyapunovBasic
public import Papers.arxiv_2407_20128.SpectralNorm

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples for Case-1 Source Discrepancies in `arXiv:2407.20128v2`

Formalizes explicit, `sorry`-free counterexample witnesses under standard Lean axioms for
verified Case-1 discrepancies in `PolymatrixArxiv.tex`
(`arXiv:2407.20128v2`):

1. `erratum_tdStepNeg_sign`: literal minus-sign TD update (`\label{AlgPartial}`, lines 821, 843,
   856, 900) vs. repaired plus-sign update (line 2532).
2. `erratum_invLinear_beta_step_one`: unshifted `β_k = β / k` at `k = 1`, `β = 2 ∈ (1, 2]`
   exits the simplex (`ThmFullInfoPoly(b)` line 1033, `CorFullInfoPoly(b)` line 1090,
   `ThmFullInfo(b)` line 3505).
3. `erratum_invPoly_offset_fullInfo`: offset `k₀ ≥ ⌈((1 - η) / β)^(1/η)⌉` breaks the
   induction step in `ThmFullInfoPoly(c)` / `CorFullInfoPoly(c)` (lines 1041, 1099) and violates
   `u_{25} ≤ 2 β_{25}`.
4. `erratum_fullInfo_init_small_and_invLinear_scale` and `erratum_thmFullInfo_tau_missing_log`:
   negative `log(V₁ / ε)` when `V₁ < ε`, missing `V₁`-dependent lower bound in
   `CorFullInfoPoly(b)` under `τ = c₁ ε / (N log Amax)` with `nashGap R π₀ = 2 ε > ε`, missing
   `0 < ‖R‖` and `β < 1` regime in `CorFullInfoPoly(a)` / `ThmFullInfo(a)`, and missing `log Amax`
   in `ThmFullInfo` (line 3494).
5. `erratum_coupledDrift_fails_large_tau`: `\label{EqnTotLyapDrift}` (`\label{LemCoupledDrift}`,
   line 1636) fails at `τ = 20`.
6. `erratum_lemDriftPartial_invPoly_exponent_and_k0`: wrong exponent `(1 + k₀)^η` (lines 2767,
   2861) and wrong induction offset `k₀` (line 2894) in `LemDriftPartial(b)`.
7. `erratum_timescaleSep_gt_r_small_norm`: `c_{α,β}(r, τ) > r` for small `‖R‖`
   (`\label{EqnDefnTimescaleSep}`, lines 1687–1689).
8. `erratum_blockRowNormSum_not_upperBound`: `‖R‖ > blockRowNormSum R` on a non-skew `5`-player
   zero-sum polymatrix game (line 1239).
9. `erratum_appPropLyapKL_extra_tau`: extraneous `τ` factor in `\label{AppPropLyapKL}`
   display `(i)` (line 3770). (The circulant counterexample `erratum_circulant_eig_lb_and_omega_k`
   lives in `SpectralNorm.lean`, and the stochastic-process counterexamples
   `erratum_thmMinInfo_missing_T1_and_eta_to_one` and `erratum_lemUpperBound_e_factor` live in
   `MinimalInfoWitness.lean`.)
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Finset ProbabilityTheory

namespace Papers.arxiv_2407_20128

universe u

/-! ### Computable Helpers for Item 3 -/

private def r20LoN (m : ℕ) : ℕ :=
  if 21 ≤ m then 1164 else if 16 ≤ m then 1148 else if 12 ≤ m then 1132
  else if 8 ≤ m then 1109 else if 5 ≤ m then 1083 else if 3 ≤ m then 1056 else 1035

private def r20HiN (m : ℕ) : ℕ :=
  if m ≤ 2 then 1036 else if m ≤ 4 then 1072 else if m ≤ 7 then 1103
  else if m ≤ 11 then 1128 else if m ≤ 15 then 1145 else if m ≤ 20 then 1162 else 1177

private def uLoNat : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if k = 0 then 0
    else
      let d := 5000 * (k + 1)
      ((d - r20HiN (k + 1)) * uLoNat k) / d + (1000000 * (r20LoN (k + 1)) ^ 2) / (d ^ 2)

noncomputable section

public section

/-! ### Shared Finite-Game Helpers -/

private def a2 {i : Fin 2} (x : Fin 2) : TwoPlayerAction (Fin 2) (Fin 2) i :=
  match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => x

private lemma a2_inj {i : Fin 2} {x y : Fin 2} :
    a2 (i := i) x = a2 (i := i) y ↔ x = y := by
  rcases i with ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]

private lemma isZeroSum_matchingPennies :
    IsZeroSumPolymatrixGame (twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])) :=
  isZeroSumPolymatrixGame_twoPlayerBlockMatrix _ fun a b ↦ by
    fin_cases a <;> fin_cases b <;> norm_num

private lemma smul_twoPlayerBlockMatrix {B₁ B₂ : Type u} (c : ℝ) (Rbar : Matrix B₁ B₂ ℝ) :
    c • twoPlayerBlockMatrix Rbar = twoPlayerBlockMatrix (c • Rbar) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;> try omega
  · simp
  · simp [twoPlayerBlockMatrix_zero_one]; rfl
  · simp [twoPlayerBlockMatrix_one_zero]; rfl
  · simp

private lemma l2_opNorm_matchingPennies_bar :
    ‖(!![(1 : ℝ), -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  refine le_antisymm ?_ ?_
  · have hle := l2_opNorm_le_maxEntry (M := Rbar) zero_le_one fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Rbar]
    have h4 : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) * 1 = 2 := by
      simp
    exact hle.trans_eq h4
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [v]
    have hv : ‖v‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg v), hv_sq]
    have hMv_sq : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ^ 2 = 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Fin.isValue]
      norm_num [Rbar, v]
    have hMv : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ = 2 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hMv_sq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.l2_opNorm_mulVec Rbar v
    change ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ≤ ‖Rbar‖ * ‖v‖ at hbd
    rw [hMv, hv] at hbd
    exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr (by norm_num))

private lemma l2_opNorm_matchingPennies :
    ‖twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])‖ = 2 := by
  rw [l2_opNorm_twoPlayerBlockMatrix, l2_opNorm_matchingPennies_bar]

private def twoPlayerPiEquiv {B₁ B₂ : Type u} :
    (B₁ × B₂) ≃ (∀ i : Fin 2, TwoPlayerAction B₁ B₂ i) where
  toFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  invFun x := (x 0, x 1)
  left_inv p := by rcases p with ⟨_, _⟩; rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private lemma twoPlayerPiEquiv_mp_zero (a b : Fin 2) :
    twoPlayerPiEquiv (a, b) 0 = a2 a := rfl

private lemma twoPlayerPiEquiv_mp_one (a b : Fin 2) :
    twoPlayerPiEquiv (a, b) 1 = a2 b := rfl

private lemma sum_twoPlayer_joint {B₁ B₂ : Type u} [Fintype B₁] [Fintype B₂]
    (f : (∀ i : Fin 2, TwoPlayerAction B₁ B₂ i) → ℝ) :
    ∑ x : ∀ i : Fin 2, TwoPlayerAction B₁ B₂ i, f x =
      ∑ a : B₁, ∑ b : B₂, f (twoPlayerPiEquiv (a, b)) := by
  rw [← Fintype.sum_equiv twoPlayerPiEquiv (fun p ↦ f (twoPlayerPiEquiv p)) f fun _ ↦ rfl]
  exact Fintype.sum_prod_type _

private lemma sum_twoPlayer_joint_fin2
    (f : (∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i) → ℝ) :
    ∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i, f x =
      f (twoPlayerPiEquiv ((0 : Fin 2), (0 : Fin 2))) +
        f (twoPlayerPiEquiv ((0 : Fin 2), (1 : Fin 2))) +
        f (twoPlayerPiEquiv ((1 : Fin 2), (0 : Fin 2))) +
        f (twoPlayerPiEquiv ((1 : Fin 2), (1 : Fin 2))) := by
  rw [sum_twoPlayer_joint, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

private lemma sum_twoPlayerAction_zero_fin2 (f : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ) :
    ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 0, f a = f (a2 0) + f (a2 1) := by
  change ∑ a : Fin 2, f (a2 a) = f (a2 0) + f (a2 1)
  exact Fin.sum_univ_two _

private lemma sum_twoPlayerAction_one_fin2 (f : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ) :
    ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 1, f a = f (a2 0) + f (a2 1) := by
  change ∑ a : Fin 2, f (a2 a) = f (a2 0) + f (a2 1)
  exact Fin.sum_univ_two _

private lemma logSumExp_twoPlayer0 (f : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ) :
    Finset.univ.logSumExp f = Real.log (Real.exp (f (a2 0)) + Real.exp (f (a2 1))) := by
  rw [Finset.logSumExp_def, sum_twoPlayerAction_zero_fin2]

private lemma logSumExp_twoPlayer1 (f : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ) :
    Finset.univ.logSumExp f = Real.log (Real.exp (f (a2 0)) + Real.exp (f (a2 1))) := by
  rw [Finset.logSumExp_def, sum_twoPlayerAction_one_fin2]

private lemma forall_twoPlayerAction_fin2
    (P : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → Prop)
    (h00 : P 0 (a2 0)) (h01 : P 0 (a2 1)) (h10 : P 1 (a2 0)) (h11 : P 1 (a2 1)) :
    ∀ i a, P i a := fun i a ↦ by
  rcases i with ⟨_ | _ | _, hi⟩
  · rcases a with ⟨_ | _ | _, ha⟩ <;> [exact h00; exact h01; omega]
  · rcases a with ⟨_ | _ | _, ha⟩ <;> [exact h10; exact h11; omega]
  · omega

private lemma isProbDist_fin2 {p : Fin 2 → ℝ} (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1)
    (hs : p 0 + p 1 = 1) : IsProbDist p :=
  isProbDist_iff.mpr ⟨fun a ↦ by fin_cases a <;> assumption,
    by rw [Fin.sum_univ_two]; exact hs⟩

private lemma isProbDist_twoPlayerProfile {p q : Fin 2 → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (i : Fin 2) :
    IsProbDist (twoPlayerProfile p q i) := by
  rcases i with ⟨_ | _ | _, hi⟩
  · change IsProbDist (twoPlayerProfile p q 0); rw [twoPlayerProfile_zero]; exact hp
  · change IsProbDist (twoPlayerProfile p q 1); rw [twoPlayerProfile_one]; exact hq
  · omega

private lemma expectedPayoff_mp_zero (p q : Fin 2 → ℝ) :
    let R := twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])
    expectedPayoff R (twoPlayerProfile p q) 0 (a2 0) = q 0 - q 1 ∧
      expectedPayoff R (twoPlayerProfile p q) 0 (a2 1) = q 1 - q 0 ∧
      expectedPayoff R (twoPlayerProfile p q) 1 (a2 0) = p 1 - p 0 ∧
      expectedPayoff R (twoPlayerProfile p q) 1 (a2 1) = p 0 - p 1 := by
  intro R
  dsimp only [R]
  simp only [expectedPayoff_apply, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2,
    sum_twoPlayerAction_one_fin2, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one,
    twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one, twoPlayerProfile_zero,
    twoPlayerProfile_one]
  norm_num [a2]
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma unif_mp (i : Fin 2) (a : TwoPlayerAction (Fin 2) (Fin 2) i) :
    uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2)) i a = 1 / 2 := by
  rw [uniformProfile_apply]
  rcases i with ⟨_ | _ | _, hi⟩
  · change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2; norm_num
  · change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2; norm_num
  · omega

private lemma expectedPayoff_unif_mp :
    let R := twoPlayerBlockMatrix (!![(1 : ℝ), -1; -1, 1])
    ∀ i a, expectedPayoff R (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) i a = 0 := by
  intro R
  have hpi : uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2)) =
      twoPlayerProfile (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    refine funext fun i ↦ funext fun a ↦ ?_
    rw [unif_mp i a]
    rcases i with ⟨_ | _ | _, hi⟩
    · change (1 / 2 : ℝ) = twoPlayerProfile _ _ 0 a; rw [twoPlayerProfile_zero]
    · change (1 / 2 : ℝ) = twoPlayerProfile _ _ 1 a; rw [twoPlayerProfile_one]
    · omega
  obtain ⟨h00, h01, h10, h11⟩ := expectedPayoff_mp_zero (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
  rw [hpi]
  exact forall_twoPlayerAction_fin2 _ (h00.trans (by norm_num)) (h01.trans (by norm_num))
    (h10.trans (by norm_num)) (h11.trans (by norm_num))

private lemma expectedPayoff_smul {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    (c : ℝ) (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (π : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    expectedPayoff (c • R) π i a = c * expectedPayoff R π i a := by
  simp only [expectedPayoff_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-! ### 1. TD Update Sign Error (`AlgPartial`, Lines 821, 843, 856, 900 vs. Line 2532) -/

/-- Counterexample to the literal minus-sign TD update (`\label{EqnTDUpdateSingle}`,
`\label{AlgPartial}` lines 821, 843, 856, 900 vs. repaired plus-sign
update at line 2532): on the `2 × 2` zero-sum matching-pennies polymatrix game with uniform
profile `π₀`, `expectedPayoff R π₀ = 0`, `tdStepNeg` increases `qLyap` from `0` at `(q₀ = 0,
act = (0, 0))`, and expands `qLyap` in expectation at `q₁ = 2` whereas `tdStep` contracts it. -/
theorem erratum_tdStepNeg_sign :
    let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let R := twoPlayerBlockMatrix Rbar
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    let q₀ : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ := fun _ _ ↦ 0
    let q₁ : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ := fun _ _ ↦ 2
    let act : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i :=
      fun | ⟨0, _⟩ => (0 : Fin 2) | ⟨1, _⟩ => (0 : Fin 2)
    IsZeroSumPolymatrixGame R ∧
      (∀ i, IsProbDist (π₀ i)) ∧
      (∀ i a, expectedPayoff R π₀ i a = 0) ∧
      qLyap R π₀ q₀ = 0 ∧
      qLyap R π₀ (tdStepNeg R (1 / 2) π₀ q₀ act) = 2 ∧
      qLyap R π₀ q₀ < qLyap R π₀ (tdStepNeg R (1 / 2) π₀ q₀ act) ∧
      (∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
          (∏ i : Fin 2, π₀ i (x i)) * qLyap R π₀ (tdStep R (1 / 2) π₀ q₁ x)) <
        qLyap R π₀ q₁ ∧
      qLyap R π₀ q₁ <
        ∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
          (∏ i : Fin 2, π₀ i (x i)) * qLyap R π₀ (tdStepNeg R (1 / 2) π₀ q₁ x) ∧
      (∀ (q : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ) (i : Fin 2)
          (a : TwoPlayerAction (Fin 2) (Fin 2) i),
        (∑ x : ∀ j : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) j,
            (∏ j : Fin 2, π₀ j (x j)) * tdStep R (1 / 2) π₀ q x i a) -
            expectedPayoff R π₀ i a =
          (1 - 1 / 2) * (q i a - expectedPayoff R π₀ i a) ∧
        (∑ x : ∀ j : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) j,
            (∏ j : Fin 2, π₀ j (x j)) * tdStepNeg R (1 / 2) π₀ q x i a) -
            expectedPayoff R π₀ i a =
          (1 + 1 / 2) * (q i a - expectedPayoff R π₀ i a)) := by
  intro Rbar R π₀ q₀ q₁ act
  have hexp : ∀ i a, expectedPayoff R π₀ i a = 0 := expectedPayoff_unif_mp
  have hpi : ∀ i a, π₀ i a = 1 / 2 := unif_mp
  have hq₀ : qLyap R π₀ q₀ = 0 := by
    simp only [qLyap_def, hexp, q₀, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
  have hneg0 : qLyap R π₀ (tdStepNeg R (1 / 2) π₀ q₀ act) = 2 := by
    rw [qLyap_def, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2, sum_twoPlayerAction_one_fin2]
    simp only [hexp, sub_zero, tdStepNeg_apply, q₀, hpi, Fin.sum_univ_two,
      show act 0 = a2 0 from rfl, show act 1 = a2 0 from rfl, a2_inj, R,
      twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one,
      twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one, Rbar]
    norm_num [a2]
  have hq₁ : qLyap R π₀ q₁ = 16 := by
    rw [qLyap_def, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2, sum_twoPlayerAction_one_fin2]
    simp only [hexp, sub_zero, q₁]; norm_num
  have hetd : (∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
      (∏ i : Fin 2, π₀ i (x i)) * qLyap R π₀ (tdStep R (1 / 2) π₀ q₁ x)) = 10 := by
    rw [sum_twoPlayer_joint_fin2]
    simp only [Fin.prod_univ_two, hpi, qLyap_def, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2,
      sum_twoPlayerAction_one_fin2, hexp, sub_zero, tdStep_apply, q₁, twoPlayerPiEquiv_mp_zero,
      twoPlayerPiEquiv_mp_one, a2_inj, R, twoPlayerBlockMatrix_zero_zero,
      twoPlayerBlockMatrix_zero_one, twoPlayerBlockMatrix_one_zero,
      twoPlayerBlockMatrix_one_one, Rbar]
    norm_num [a2]
  have hetneg : (∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
      (∏ i : Fin 2, π₀ i (x i)) * qLyap R π₀ (tdStepNeg R (1 / 2) π₀ q₁ x)) = 42 := by
    rw [sum_twoPlayer_joint_fin2]
    simp only [Fin.prod_univ_two, hpi, qLyap_def, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2,
      sum_twoPlayerAction_one_fin2, hexp, sub_zero, tdStepNeg_apply, q₁, twoPlayerPiEquiv_mp_zero,
      twoPlayerPiEquiv_mp_one, a2_inj, R, twoPlayerBlockMatrix_zero_zero,
      twoPlayerBlockMatrix_zero_one, twoPlayerBlockMatrix_one_zero,
      twoPlayerBlockMatrix_one_one, Rbar]
    norm_num [a2]
  refine ⟨isZeroSum_matchingPennies, fun i ↦ isProbDist_uniformProfile i, hexp, hq₀, hneg0,
    by linarith, by linarith, by linarith, fun q ↦ forall_twoPlayerAction_fin2 _ ?_ ?_ ?_ ?_⟩
  all_goals
    rw [sum_twoPlayer_joint_fin2, sum_twoPlayer_joint_fin2]
    simp only [Fin.prod_univ_two, hpi, tdStep_apply, tdStepNeg_apply, Fin.sum_univ_two,
      twoPlayerPiEquiv_mp_zero, twoPlayerPiEquiv_mp_one, a2_inj, hexp, R,
      twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one,
      twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one, Rbar]
    norm_num [a2]; constructor <;> ring

/-! ### 2. Unshifted `1`-Based Inverse-Linear Stepsize (`ThmFullInfoPoly(b)`, `ThmFullInfo(b)`) -/

/-- Counterexample to unshifted 1-based inverse-linear stepsizes `β_k = β / k` with `β ∈ (1, 2]`
(`ThmFullInfoPoly(b)` line 1033, `CorFullInfoPoly(b)` line 1090, `ThmFullInfo(b)` line 3505):
at `k = 1`, `β = 2 ∈ Set.Ioc 1 2` gives `β_1 = 2`, causing `algFullStep R (1 / 2) 2` to exit
the probability simplex both from pure boundary profile `(1, 0)` and from interior profile
`(9 / 10, 1 / 10)` (justifying the shifted schedule `β_k = β / (k + 1)`). -/
theorem erratum_invLinear_beta_step_one :
    let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let R := twoPlayerBlockMatrix Rbar
    let βseq : ℕ → ℝ := fun k ↦ (2 : ℝ) / (k : ℝ)
    let π₁ := twoPlayerProfile (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
      (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
    let π₁_int := twoPlayerProfile (fun a : Fin 2 ↦ if a = 0 then (9 / 10 : ℝ) else 1 / 10)
      (fun a : Fin 2 ↦ if a = 0 then (9 / 10 : ℝ) else 1 / 10)
    IsZeroSumPolymatrixGame R ∧
      ((2 : ℝ) ∈ Set.Ioc 1 2 ∧ βseq 1 = 2) ∧
      (∀ i, IsProbDist (π₁ i)) ∧
      algFullIter R (1 / 2) βseq π₁ 1 = algFullStep R (1 / 2) 2 π₁ ∧
      algFullStep R (1 / 2) 2 π₁ 1 (0 : Fin 2) < 0 ∧
      ¬ IsProbDist (algFullStep R (1 / 2) 2 π₁ 1) ∧
      (∀ i, IsProbDist (π₁_int i)) ∧
      (∀ i a, 0 < π₁_int i a) ∧
      algFullIter R (1 / 2) βseq π₁_int 1 = algFullStep R (1 / 2) 2 π₁_int ∧
      algFullStep R (1 / 2) 2 π₁_int 1 (0 : Fin 2) < 0 ∧
      ¬ IsProbDist (algFullStep R (1 / 2) 2 π₁_int 1) := by
  intro Rbar R βseq π₁ π₁_int
  have hβ1 : βseq 1 = 2 := by norm_num [βseq]
  have hπ₁_prob : ∀ i, IsProbDist (π₁ i) := isProbDist_twoPlayerProfile
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
  have hπ₁_int_prob : ∀ i, IsProbDist (π₁_int i) := isProbDist_twoPlayerProfile
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
  have hπ₁_int_pos : ∀ i a, 0 < π₁_int i a :=
    forall_twoPlayerAction_fin2 _ (by simp [π₁_int, a2]) (by simp [π₁_int, a2])
      (by simp [π₁_int, a2]) (by simp [π₁_int, a2])
  let a10 : TwoPlayerAction (Fin 2) (Fin 2) 1 := a2 0
  let a11 : TwoPlayerAction (Fin 2) (Fin 2) 1 := a2 1
  have hneg1 : algFullStep R (1 / 2) 2 π₁ 1 (0 : Fin 2) < 0 := by
    obtain ⟨_, _, hexp0, hexp1⟩ := expectedPayoff_mp_zero
      (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
      (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
    have hbr_lt : regBestResp (1 / 2) (expectedPayoff R π₁ 1) a10 < 1 / 2 := by
      rw [regBestResp_apply, sum_twoPlayerAction_one_fin2]
      change Real.exp ((1 / 2 : ℝ)⁻¹ * expectedPayoff R π₁ 1 a10) /
        (Real.exp ((1 / 2 : ℝ)⁻¹ * expectedPayoff R π₁ 1 a10) +
          Real.exp ((1 / 2 : ℝ)⁻¹ * expectedPayoff R π₁ 1 a11)) < 1 / 2
      have h0' : expectedPayoff R π₁ 1 a10 = -1 := hexp0.trans (by norm_num)
      have h1' : expectedPayoff R π₁ 1 a11 = 1 := hexp1.trans (by norm_num)
      rw [h0', h1']
      have hexp : Real.exp (-2 : ℝ) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
      rw [div_lt_iff₀ (by positivity)]; norm_num; linarith
    change algFullStep R (1 / 2) 2 π₁ 1 a10 < 0
    rw [algFullStep_apply, show π₁ 1 a10 = 1 by simp [π₁, a10, a2]]; linarith
  have hneg2 : algFullStep R (1 / 2) 2 π₁_int 1 (0 : Fin 2) < 0 := by
    obtain ⟨_, _, hexp0, hexp1⟩ := expectedPayoff_mp_zero
      (fun a : Fin 2 ↦ if a = 0 then (9 / 10 : ℝ) else 1 / 10)
      (fun a : Fin 2 ↦ if a = 0 then (9 / 10 : ℝ) else 1 / 10)
    have hbr_lt : regBestResp (1 / 2) (expectedPayoff R π₁_int 1) a10 < 9 / 20 := by
      rw [regBestResp_apply, sum_twoPlayerAction_one_fin2]
      change Real.exp ((1 / 2 : ℝ)⁻¹ * expectedPayoff R π₁_int 1 a10) /
        (Real.exp ((1 / 2 : ℝ)⁻¹ * expectedPayoff R π₁_int 1 a10) +
          Real.exp ((1 / 2 : ℝ)⁻¹ * expectedPayoff R π₁_int 1 a11)) < 9 / 20
      have h0' : expectedPayoff R π₁_int 1 a10 = -(4 / 5) := hexp0.trans (by norm_num)
      have h1' : expectedPayoff R π₁_int 1 a11 = 4 / 5 := hexp1.trans (by norm_num)
      rw [h0', h1']
      have hpos : 0 < Real.exp ((1 / 2 : ℝ)⁻¹ * (-(4 / 5))) := Real.exp_pos _
      have hexp2 : 2 * Real.exp ((1 / 2 : ℝ)⁻¹ * (-(4 / 5))) <
          Real.exp ((1 / 2 : ℝ)⁻¹ * (4 / 5)) := by
        have h1 : (2 : ℝ) < Real.exp (16 / 5 : ℝ) :=
          Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr (by norm_num))
        rw [show Real.exp ((1 / 2 : ℝ)⁻¹ * (4 / 5)) = Real.exp (16 / 5 : ℝ) *
          Real.exp ((1 / 2 : ℝ)⁻¹ * (-(4 / 5))) by rw [← Real.exp_add]; congr 1; norm_num]
        nlinarith
      rw [div_lt_iff₀ (by positivity)]; linarith
    change algFullStep R (1 / 2) 2 π₁_int 1 a10 < 0
    rw [algFullStep_apply, show π₁_int 1 a10 = 9 / 10 by simp [π₁_int, a10, a2]]; linarith
  refine ⟨isZeroSum_matchingPennies, ⟨⟨by norm_num, by norm_num⟩, hβ1⟩, hπ₁_prob,
    by simp [algFullIter_succ, algFullIter_zero, hβ1], hneg1,
    fun hp ↦ (hp.nonneg a10).not_gt hneg1, hπ₁_int_prob, hπ₁_int_pos,
    by simp [algFullIter_succ, algFullIter_zero, hβ1], hneg2,
    fun hp ↦ (hp.nonneg a10).not_gt hneg2⟩

/-! ### 3. Offset `k₀ ≥ ⌈((1 - η) / β)^(1/η)⌉` (`ThmFullInfoPoly(c)`, `CorFullInfoPoly(c)`) -/

private lemma r20Lo_pow_le {m : ℕ} (hm2 : 2 ≤ m) :
    ((r20LoN m : ℝ) / 1000) ^ (20 : ℕ) ≤ (m : ℝ) := by
  have hc : ∀ n : ℕ, n ≤ m → (n : ℝ) ≤ (m : ℝ) := fun n h ↦ by exact_mod_cast h
  simp only [r20LoN]
  split_ifs with h21 h16 h12 h8 h5 h3 <;> [exact le_trans (by norm_num) (hc 21 h21);
    exact le_trans (by norm_num) (hc 16 h16); exact le_trans (by norm_num) (hc 12 h12);
    exact le_trans (by norm_num) (hc 8 h8); exact le_trans (by norm_num) (hc 5 h5);
    exact le_trans (by norm_num) (hc 3 h3); exact le_trans (by norm_num) (hc 2 hm2)]

private lemma le_r20Hi_pow {m : ℕ} (hm26 : m ≤ 26) :
    (m : ℝ) ≤ ((r20HiN m : ℝ) / 1000) ^ (20 : ℕ) := by
  have hc : ∀ n : ℕ, m ≤ n → (m : ℝ) ≤ (n : ℝ) := fun n h ↦ by exact_mod_cast h
  simp only [r20HiN]
  split_ifs with h2 h4 h7 h11 h15 h20 <;> [exact (hc 2 h2).trans (by norm_num);
    exact (hc 4 h4).trans (by norm_num); exact (hc 7 h7).trans (by norm_num);
    exact (hc 11 h11).trans (by norm_num); exact (hc 15 h15).trans (by norm_num);
    exact (hc 20 h20).trans (by norm_num); exact (hc 26 hm26).trans (by norm_num)]

private lemma rpow_20th_bounds {m : ℕ} (hm2 : 2 ≤ m) (hm26 : m ≤ 26) :
    (r20LoN m : ℝ) / 1000 ≤ (m : ℝ) ^ (1 / 20 : ℝ) ∧
      (m : ℝ) ^ (1 / 20 : ℝ) ≤ (r20HiN m : ℝ) / 1000 := by
  have h1 := Real.rpow_le_rpow (by positivity) (r20Lo_pow_le hm2) (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg m) (le_r20Hi_pow hm26)
    (by norm_num : (0 : ℝ) ≤ 1 / 20)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
  norm_num at h1 h2; exact ⟨h1, h2⟩

private lemma bLo_le_beta_le_bHi {k : ℕ} (hk1 : 1 ≤ k) (hk25 : k ≤ 25) :
    (r20LoN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1)) ≤
        (1 / 5 : ℝ) / ((k : ℝ) + 1) ^ (19 / 20 : ℝ) ∧
      (1 / 5 : ℝ) / ((k : ℝ) + 1) ^ (19 / 20 : ℝ) ≤
        (r20HiN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1)) := by
  obtain ⟨hl, hh⟩ := rpow_20th_bounds (m := k + 1) (by omega) (by omega)
  have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hm0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have heq : ((k + 1 : ℕ) : ℝ) ^ (19 / 20 : ℝ) =
      ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 / 20 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hm0 _).ne', ← Real.rpow_add hm0,
      show (19 / 20 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
  rw [hcast, heq, show (1 / 5 : ℝ) / (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 / 20 : ℝ)) =
      (1 / 5 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (1 / 20 : ℝ) / ((k + 1 : ℕ) : ℝ) by field_simp,
    show (r20LoN (k + 1) : ℝ) / (5000 * ((k + 1 : ℕ) : ℝ)) =
      (1 / 5 : ℝ) * ((r20LoN (k + 1) : ℝ) / 1000) / ((k + 1 : ℕ) : ℝ) by ring,
    show (r20HiN (k + 1) : ℝ) / (5000 * ((k + 1 : ℕ) : ℝ)) =
      (1 / 5 : ℝ) * ((r20HiN (k + 1) : ℝ) / 1000) / ((k + 1 : ℕ) : ℝ) by ring]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) hm0.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hm0.le⟩

/-- Counterexample to the offset threshold `k₀ ≥ ⌈((1 - η) / β) ^ (1/η)⌉` in
`ThmFullInfoPoly(c)` (line 1041) and `CorFullInfoPoly(c)` (line 1099):
1. For `β = 1 / 2`, `η = 1 / 2`, `k₀ = 1` satisfies `k₀ ≥ ⌈((1 - η) / β) ^ (1/η)⌉ = 1`, yet
   the induction step `(1 - β₁) * (2 * β₁) + β₁ ^ 2 ≤ 2 * β₂` fails at `k = 1`.
2. For `β = 1 / 5`, `η = 19 / 20`, `k₀ = 1` satisfies `k₀ ≥ ⌈((1 - η) / β) ^ (1/η)⌉ = 1`,
   the induction step fails at `k = 1`, and the recursion `u_{k+1} = (1 - β_k) u_k + β_k^2`
   (`u_1 = 0`) itself violates `u_k ≤ 2 * β_k` at `k = 25` (`u_{25} > 2 * β_{25}`). -/
theorem erratum_invPoly_offset_fullInfo :
    let β₁seq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)
    let β₂seq : ℕ → ℝ := fun k ↦ (1 / 5 : ℝ) / ((k : ℝ) + 1) ^ (19 / 20 : ℝ)
    let u₂ : ℕ → ℝ := Nat.rec 0 fun k uk ↦
      if k = 0 then 0 else (1 - β₂seq k) * uk + (β₂seq k) ^ 2
    Nat.ceil (((1 - (1 / 2 : ℝ)) / (1 / 2)) ^ (1 / (1 / 2 : ℝ))) = 1 ∧
      β₁seq 1 = 1 / (2 * Real.sqrt 2) ∧
      β₁seq 2 = 1 / (2 * Real.sqrt 3) ∧
      2 * β₁seq 2 < (1 - β₁seq 1) * (2 * β₁seq 1) + (β₁seq 1) ^ 2 ∧
      Nat.ceil (((1 - (19 / 20 : ℝ)) / (1 / 5)) ^ (1 / (19 / 20 : ℝ))) = 1 ∧
      2 * β₂seq 2 < (1 - β₂seq 1) * (2 * β₂seq 1) + (β₂seq 1) ^ 2 ∧
      2 * β₂seq 25 < u₂ 25 := by
  intro β₁seq β₂seq u₂
  have hb11 : β₁seq 1 = 1 / (2 * Real.sqrt 2) := by
    simp only [β₁seq, Nat.cast_one, one_add_one_eq_two, ← Real.sqrt_eq_rpow]; ring
  have hb12 : β₁seq 2 = 1 / (2 * Real.sqrt 3) := by
    simp only [β₁seq, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]; norm_num; ring
  have hind1 : 2 * β₁seq 2 < (1 - β₁seq 1) * (2 * β₁seq 1) + (β₁seq 1) ^ 2 := by
    rw [hb11, hb12]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h157 : 64 * (Real.sqrt 2 * Real.sqrt 3) < 157 := by
      nlinarith [sq_nonneg (64 * (Real.sqrt 2 * Real.sqrt 3) - 157), hsq2, hsq3]
    have h320 : 8 * Real.sqrt 2 < 8 * Real.sqrt 3 - Real.sqrt 2 * Real.sqrt 3 := by
      nlinarith [sq_nonneg (8 * (Real.sqrt 3 - Real.sqrt 2) - Real.sqrt 2 * Real.sqrt 3),
        hsq2, hsq3, h157]
    rw [show (1 - 1 / (2 * Real.sqrt 2)) * (2 * (1 / (2 * Real.sqrt 2))) +
        (1 / (2 * Real.sqrt 2)) ^ 2 = (8 - Real.sqrt 2) / (8 * Real.sqrt 2) by
        field_simp; nlinarith [hsq2],
      show 2 * (1 / (2 * Real.sqrt 3)) = 1 / Real.sqrt 3 by ring,
      div_lt_div_iff₀ hs3 (by positivity)]
    linarith
  have hceil2 : Nat.ceil (((1 - (19 / 20 : ℝ)) / (1 / 5)) ^ (1 / (19 / 20 : ℝ))) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
    exact ⟨by norm_num; exact Real.rpow_pos_of_pos (by norm_num) _,
      by exact_mod_cast (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)).le⟩
  have hind2 : 2 * β₂seq 2 < (1 - β₂seq 1) * (2 * β₂seq 1) + (β₂seq 1) ^ 2 := by
    have h2_le : ((2 : ℝ) ^ (19 / 20 : ℝ)) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (19 / 20 : ℝ) ≤ 1)
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (19 / 20 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hb1_lo : (1 / 10 : ℝ) ≤ β₂seq 1 := by
      simp only [β₂seq, Nat.cast_one, one_add_one_eq_two]
      rw [le_div_iff₀ (by positivity)]; linarith
    have hb1_hi : β₂seq 1 ≤ 1 / 5 := by
      simp only [β₂seq, Nat.cast_one, one_add_one_eq_two]; exact div_le_self (by norm_num) h2_ge
    have h3_gt : (5 / 2 : ℝ) < (3 : ℝ) ^ (19 / 20 : ℝ) := by
      have hr := Real.rpow_lt_rpow (by positivity) (by norm_num : (5 / 2 : ℝ) ^ (20 : ℕ) <
        (3 : ℝ) ^ (19 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr; exact hr
    have hb2_lt : 2 * β₂seq 2 < 4 / 25 := by
      simp only [β₂seq, Nat.cast_ofNat]; norm_num
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith [sq_nonneg (β₂seq 1 - 1 / 10)]
  have hu_ge : ∀ k ≤ 25, (uLoNat k : ℝ) / 1000000 ≤ u₂ k := fun k hk ↦ by
    induction k with
    | zero => simp [uLoNat, u₂]
    | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp [uLoNat, u₂]
        · have hbe := bLo_le_beta_le_bHi (Nat.pos_of_ne_zero hk0) (by omega)
          have hr_le : r20HiN (k + 1) ≤ 5000 * (k + 1) := by
            simp only [r20HiN]; split_ifs <;> omega
          let d := 5000 * (k + 1)
          have hd_cast : (d : ℝ) = 5000 * ((k : ℝ) + 1) := by dsimp [d]; push_cast; ring
          have h1 : (((d - r20HiN (k + 1)) * uLoNat k / d : ℕ) : ℝ) ≤
              ((d - r20HiN (k + 1)) * uLoNat k : ℕ) / (d : ℝ) := Nat.cast_div_le
          have h2 : ((1000000 * r20LoN (k + 1) ^ 2 / d ^ 2 : ℕ) : ℝ) ≤
              (1000000 * r20LoN (k + 1) ^ 2 : ℕ) / ((d ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
          have hdiv1 : (((d - r20HiN (k + 1)) * uLoNat k / d : ℕ) : ℝ) / 1000000 ≤
              (1 - (r20HiN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1))) *
                ((uLoNat k : ℝ) / 1000000) := by
            refine (div_le_div_of_nonneg_right h1 (by norm_num)).trans_eq ?_
            rw [Nat.cast_mul, Nat.cast_sub hr_le, hd_cast]; field_simp
          have hdiv2 : ((1000000 * r20LoN (k + 1) ^ 2 / d ^ 2 : ℕ) : ℝ) / 1000000 ≤
              ((r20LoN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1))) ^ 2 := by
            refine (div_le_div_of_nonneg_right h2 (by norm_num)).trans_eq ?_
            rw [Nat.cast_pow, hd_cast]; push_cast; field_simp
          have hstep : (uLoNat (k + 1) : ℝ) / 1000000 ≤
              (1 - (r20HiN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1))) * ((uLoNat k : ℝ) / 1000000) +
                ((r20LoN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1))) ^ 2 := by
            simp only [uLoNat, hk0, ↓reduceIte, Nat.cast_add, add_div]
            exact add_le_add hdiv1 hdiv2
          have hhi1 : (r20HiN (k + 1) : ℝ) / (5000 * ((k : ℝ) + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hr_le
          rw [show u₂ (k + 1) = (1 - β₂seq k) * u₂ k + (β₂seq k) ^ 2 by
            simp only [u₂, hk0, ↓reduceIte]]
          exact hstep.trans <| add_le_add (mul_le_mul (sub_le_sub_left hbe.2 1) (ih (by omega))
            (by positivity) (sub_nonneg.mpr (hbe.2.trans hhi1)))
            (pow_le_pow_left₀ (by positivity) hbe.1 2)
  have hu25 : 2 * β₂seq 25 < u₂ 25 := by
    have hnat : 18395 ≤ uLoNat 25 := by decide
    have hr : (18395 : ℝ) / 1000000 ≤ u₂ 25 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by norm_num)).trans
        (hu_ge 25 (by norm_num))
    have hb25 := (bLo_le_beta_le_bHi (k := 25) (by norm_num) (by norm_num)).2
    have hhi26 : (r20HiN 26 : ℝ) = 1177 := by norm_num [r20HiN]
    simp only [β₂seq] at hb25 ⊢; rw [hhi26] at hb25; linarith
  exact ⟨by norm_num, hb11, hb12, hind1, hceil2, hind2, hu25⟩

/-! ### 4. Full-Information Scaling, `β > 1`, and `log Amax` (`CorFullInfoPoly`, `ThmFullInfo`) -/

private lemma l2_opNorm_dom_bar :
    ‖(!![(1 : ℝ), 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
  refine le_antisymm ?_ ?_
  · have hle := l2_opNorm_le_maxEntry (M := Rbar) zero_le_one fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Rbar]
    exact hle.trans_eq (by simp)
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hv : ‖v‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [v]
    have hMv_sq : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ^ 2 = 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two, Matrix.row_apply, Fin.isValue]
      norm_num [Rbar, v]
    have hMv : ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ = 2 * Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hMv_sq, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.l2_opNorm_mulVec Rbar v
    change ‖WithLp.toLp 2 (Rbar *ᵥ v.ofLp)‖ ≤ ‖Rbar‖ * ‖v‖ at hbd
    rw [hMv, hv] at hbd
    exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr (by norm_num))

private lemma expectedPayoff_unif_dom :
    let R := twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    expectedPayoff R π₀ 0 (a2 0) = 1 ∧ expectedPayoff R π₀ 0 (a2 1) = -1 ∧
      expectedPayoff R π₀ 1 (a2 0) = 0 ∧ expectedPayoff R π₀ 1 (a2 1) = 0 := by
  intro R π₀
  have hpi : ∀ j (b : TwoPlayerAction (Fin 2) (Fin 2) j), π₀ j b = 1 / 2 := fun j b ↦ by
    dsimp [π₀]; rw [uniformProfile_apply]
    fin_cases j <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp_rw [expectedPayoff_apply, Fin.sum_univ_two, hpi] <;>
    (first
      | change (∑ b : Fin 2, R ⟨0, _⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, R ⟨0, _⟩ ⟨1, a2 b⟩ * (1 / 2) = _
      | change (∑ b : Fin 2, R ⟨1, _⟩ ⟨0, a2 b⟩ * (1 / 2)) +
          ∑ b : Fin 2, R ⟨1, _⟩ ⟨1, a2 b⟩ * (1 / 2) = _) <;>
    simp only [R, Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero, twoPlayerBlockMatrix_zero_one,
      twoPlayerBlockMatrix_one_zero, twoPlayerBlockMatrix_one_one] <;>
    norm_num [a2]

private lemma nashGap_unif_dom {ρ : ℝ} (hρ : 0 ≤ ρ) :
    nashGap (ρ • twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1]))
      (uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))) = ρ := by
  let R := ρ • twoPlayerBlockMatrix (!![(1 : ℝ), 1; -1, -1])
  let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
  obtain ⟨h00, h01, h10, h11⟩ := expectedPayoff_unif_dom
  have he00 : expectedPayoff R π₀ 0 (a2 0) = ρ := by rw [expectedPayoff_smul, h00, mul_one]
  have he01 : expectedPayoff R π₀ 0 (a2 1) = -ρ := by rw [expectedPayoff_smul, h01]; ring
  have he10 : expectedPayoff R π₀ 1 (a2 0) = 0 := by rw [expectedPayoff_smul, h10, mul_zero]
  have he11 : expectedPayoff R π₀ 1 (a2 1) = 0 := by rw [expectedPayoff_smul, h11, mul_zero]
  have hpi : ∀ j (b : TwoPlayerAction (Fin 2) (Fin 2) j), π₀ j b = 1 / 2 := fun j b ↦ by
    dsimp [π₀]; rw [uniformProfile_apply]
    fin_cases j <;> change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2 <;> norm_num
  have hterm0 : ∀ p : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ,
      ∑ a, (p a - π₀ 0 a) * expectedPayoff R π₀ 0 a = (p (a2 0) - p (a2 1)) * ρ := fun p ↦ by
    rw [sum_twoPlayerAction_zero_fin2, hpi, hpi, he00, he01]; ring
  have hterm1 : ∀ p : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ,
      ∑ a, (p a - π₀ 1 a) * expectedPayoff R π₀ 1 a = 0 := fun p ↦ by
    rw [sum_twoPlayerAction_one_fin2, he10, he11]; ring
  have hs0 : sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ ↦
      ∑ a, (p a - π₀ 0 a) * expectedPayoff R π₀ 0 a) '' {p | IsProbDist p}) = ρ := by
    have hne10 : a2 (i := 0) 1 ≠ a2 0 := by decide
    refine IsGreatest.csSup_eq ⟨⟨fun a ↦ if a = a2 0 then 1 else 0, ?_, ?_⟩, ?_⟩
    · refine ⟨fun a ↦ ?_, ?_⟩
      · dsimp only; split_ifs <;> norm_num
      · change ∑ a : Fin 2, (if a2 (i := 0) a = a2 0 then (1 : ℝ) else 0) = 1
        rw [Fin.sum_univ_two]; simp [hne10]
    · dsimp only; rw [hterm0]; simp [hne10]
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only; rw [hterm0]
      have hsum : p (a2 0) + p (a2 1) = 1 := by
        simpa [sum_twoPlayerAction_zero_fin2] using hp.sum_eq_one
      have hnn1 : 0 ≤ p (a2 1) := hp.nonneg (a2 1)
      nlinarith
  have hs1 : sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ ↦
      ∑ a, (p a - π₀ 1 a) * expectedPayoff R π₀ 1 a) '' {p | IsProbDist p}) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨π₀ 1, isProbDist_uniformProfile 1, hterm1 _⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩; dsimp only; rw [hterm1]
  rw [nashGap_def, Fin.sum_univ_two]
  change sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 0 → ℝ ↦
      ∑ a, (p a - π₀ 0 a) * expectedPayoff R π₀ 0 a) '' {p | IsProbDist p}) +
    sSup ((fun p : TwoPlayerAction (Fin 2) (Fin 2) 1 → ℝ ↦
      ∑ a, (p a - π₀ 1 a) * expectedPayoff R π₀ 1 a) '' {p | IsProbDist p}) = ρ
  rw [hs0, hs1, add_zero]

/-- Counterexamples to `CorFullInfoPoly` (lines 1082–1105) and `ThmFullInfo` (lines 3497–3521):
1. At uniform initialization `π₀` with `ε = 1`, `τ = 1 / (6 * Real.log 2)` on Matching Pennies,
   `V₁ := stratLyap R₀ τ π₀ = 1 / 3 < 1`, making `Real.log (V₁ / ε) < 0` in parts `(a, c)`.
2. For `CorFullInfoPoly(b)` (line 1093), for ANY universal constants `c₁ > 0` and `c > 0`, taking
   `R = (2 * ε) • twoPlayerBlockMatrix !![1, 1; -1, -1]` with `π₀ = uniformProfile` and exact
   standing `τ = c₁ * ε / (2 * Real.log 2)` gives `nashGap R π₀ = 2 * ε > ε` (forcing `K(ε) ≥ 1`)
   while the printed `‖R‖^2`-proportional bound is strictly `< 1` for small `ε ∈ (0, 1 / 2]`.
3. For `CorFullInfoPoly(a)` (line 1082) and `ThmFullInfo(a)` (line 3497), omitting `0 < ‖R‖` and
   the `β < 1` small-`ε` regime allows `R = 0` (division by `0`) and, for any `c₁, c₂, ε > 0`,
   small `ρ ∈ (0, 1]` on `R = ρ • twoPlayerBlockMatrix !![1, 1; -1, -1]` where the printed
   constant stepsizes satisfy `1 < β` and `algFullStep` exits the simplex at step `1`. -/
theorem erratum_fullInfo_init_small_and_invLinear_scale :
    let Rbar_mp : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let R₀ := twoPlayerBlockMatrix Rbar_mp
    let Rbar_dom : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
    let R_dom := twoPlayerBlockMatrix Rbar_dom
    let π₀ := uniformProfile (A := TwoPlayerAction (Fin 2) (Fin 2))
    let τ_small : ℝ := 1 / (6 * Real.log 2)
    let V₁_small : ℝ := stratLyap R₀ τ_small π₀
    IsZeroSumPolymatrixGame R₀ ∧
      0 < τ_small ∧
      V₁_small = 1 / 3 ∧
      V₁_small < 1 ∧
      Real.log (V₁_small / 1) < 0 ∧
      (∀ c > 0, c * (2 : ℝ) ^ 2 * ‖R₀‖ ^ 2 * Real.log 2 / (1 : ℝ) ^ 2 *
        Real.log (V₁_small / 1) < 0) ∧
      (∀ c₁ > 0, ∀ c > 0, ∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        let R := (2 * ε) • R_dom
        let τ := c₁ * ε / (2 * Real.log 2)
        let V₁ := stratLyap R τ π₀
        IsZeroSumPolymatrixGame R ∧
          nashGap R π₀ = 2 * ε ∧
          ε < nashGap R π₀ ∧
          c * (2 : ℝ) ^ 2 * ‖R‖ ^ 2 * (2 : ℝ) ^ 2 * Real.log 2 * V₁ /
            ((2 - 1) * ε ^ 2) < 1) ∧
      (IsZeroSumPolymatrixGame
        (0 : Matrix (Σ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i)
          (Σ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i) ℝ) ∧
        ‖(0 : Matrix (Σ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i)
          (Σ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i) ℝ)‖ = 0) ∧
      (∀ c₁ > 0, ∀ c₂ > 0, ∀ ε > 0, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1,
        let R := ρ • R_dom
        let τ := c₁ * ε / (2 * Real.log 2)
        let β_poly := ε ^ 2 / (c₂ * (2 : ℝ) ^ 2 * ‖R‖ ^ 2 * Real.log 2)
        let β_2p := ε ^ 2 / (c₂ * ‖ρ • Rbar_dom‖ ^ 2 * Real.log 2)
        IsZeroSumPolymatrixGame R ∧
          0 < ‖R‖ ∧
          1 < β_poly ∧
          1 < β_2p ∧
          ¬ IsProbDist (algFullStep R τ β_poly π₀ 0) ∧
          ¬ IsProbDist (algFullStep R τ β_2p π₀ 0)) := by
  intro Rbar_mp R₀ Rbar_dom R_dom π₀ τ_small V₁_small
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_unif : ∀ (ρ : ℝ) (i : Fin 2) (a : TwoPlayerAction (Fin 2) (Fin 2) i),
      expectedPayoff (ρ • R₀) π₀ i a = 0 := fun ρ i a ↦ by
    rw [expectedPayoff_smul, expectedPayoff_unif_mp i a, mul_zero]
  have hV_unif : ∀ (ρ τ : ℝ), 0 < τ → stratLyap (ρ • R₀) τ π₀ = 2 * τ * Real.log 2 := by
    intro ρ τ hτ
    rw [stratLyap_eq_sum_logSumExp _ hτ π₀, Fin.sum_univ_two, logSumExp_twoPlayer0,
      logSumExp_twoPlayer1]
    simp only [hexp_unif, mul_zero, Real.exp_zero, one_add_one_eq_two]; ring
  have hV_small : V₁_small = 1 / 3 := by
    have h1 := hV_unif 1 τ_small (by positivity)
    rw [one_smul] at h1
    change V₁_small = _
    rw [show V₁_small = stratLyap R₀ τ_small π₀ from rfl, h1]
    simp only [τ_small]; field_simp; norm_num
  have hlog_neg : Real.log (V₁_small / 1) < 0 := by
    rw [hV_small, div_one]; exact Real.log_neg (by norm_num) (by norm_num)
  have hR₀_norm : ‖R₀‖ = 2 := l2_opNorm_matchingPennies
  have hRdom_norm : ‖R_dom‖ = 2 := by
    dsimp only [R_dom, Rbar_dom]; rw [l2_opNorm_twoPlayerBlockMatrix, l2_opNorm_dom_bar]
  have hRdom_zs : ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 → IsZeroSumPolymatrixGame (ρ • R_dom) := by
    intro ρ hρ0 hρ1
    rw [show ρ • R_dom = twoPlayerBlockMatrix (ρ • Rbar_dom) from
      smul_twoPlayerBlockMatrix ρ Rbar_dom]
    refine isZeroSumPolymatrixGame_twoPlayerBlockMatrix _ fun a b ↦ ?_
    have h1 : |Rbar_dom a b| ≤ 1 := by fin_cases a <;> fin_cases b <;> norm_num [Rbar_dom]
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ0]; nlinarith
  have hzero_zs : IsZeroSumPolymatrixGame
      (0 : Matrix (Σ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i)
        (Σ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i) ℝ) := by
    refine (isZeroSumPolymatrixGame_iff _).mpr ⟨(isPolymatrixPayoff_iff _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro i a b; simp
    · intro i a j b; simp
    · intro π _; simp [expectedPayoff_apply]
  refine ⟨isZeroSum_matchingPennies, by positivity, hV_small, by linarith, hlog_neg,
    fun c hc ↦ mul_neg_of_pos_of_neg (by rw [hR₀_norm]; positivity) hlog_neg,
    ?_, ⟨hzero_zs, norm_zero⟩, ?_⟩
  · intro c₁ hc₁ c hc
    set ε : ℝ := min (1 / 2) (1 / (512 * c * (2 + c₁) * Real.log 2))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_bd : ε ≤ 1 / (512 * c * (2 + c₁) * Real.log 2) := min_le_right _ _
    refine ⟨ε, ⟨hε0, hε_half⟩, ?_⟩
    let R := (2 * ε) • R_dom
    let τ := c₁ * ε / (2 * Real.log 2)
    have hτ0 : 0 < τ := by positivity
    have hR_zs : IsZeroSumPolymatrixGame R := hRdom_zs (by linarith) (by linarith)
    have hng : nashGap R π₀ = 2 * ε := nashGap_unif_dom (by linarith)
    have hV_le : stratLyap R τ π₀ ≤ (2 + c₁) * ε := by
      obtain ⟨h00, h01, h10, h11⟩ := expectedPayoff_unif_dom
      rw [stratLyap_eq_sum_logSumExp R hτ0 π₀, Fin.sum_univ_two, logSumExp_twoPlayer0,
        logSumExp_twoPlayer1, expectedPayoff_smul, expectedPayoff_smul, expectedPayoff_smul,
        expectedPayoff_smul, h00, h01, h10, h11]
      have hexp_le : Real.exp (τ⁻¹ * (2 * ε * 1)) + Real.exp (τ⁻¹ * (2 * ε * (-1))) ≤
          2 * Real.exp (τ⁻¹ * (2 * ε)) := by
        have hle : Real.exp (τ⁻¹ * (2 * ε * (-1))) ≤ Real.exp (τ⁻¹ * (2 * ε)) :=
          Real.exp_le_exp.mpr (by nlinarith [inv_pos.mpr hτ0])
        rw [mul_one]; linarith
      have hlog_le : Real.log (Real.exp (τ⁻¹ * (2 * ε * 1)) + Real.exp (τ⁻¹ * (2 * ε * (-1)))) ≤
          Real.log 2 + τ⁻¹ * (2 * ε) := by
        calc Real.log (Real.exp (τ⁻¹ * (2 * ε * 1)) + Real.exp (τ⁻¹ * (2 * ε * (-1))))
            ≤ Real.log (2 * Real.exp (τ⁻¹ * (2 * ε))) :=
              Real.log_le_log (by positivity) hexp_le
          _ = Real.log 2 + τ⁻¹ * (2 * ε) := by rw [Real.log_mul (by norm_num) (by positivity),
              Real.log_exp]
      have h2t : 2 * τ * Real.log 2 = c₁ * ε := by dsimp [τ]; field_simp
      simp only [mul_zero, Real.exp_zero, one_add_one_eq_two]
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hlog_le (Real.log 2)) hτ0.le
      have hrhs : τ * (Real.log 2 + τ⁻¹ * (2 * ε) + Real.log 2) = 2 * τ * Real.log 2 + 2 * ε := by
        field_simp [hτ0.ne']; ring
      linarith
    have hR_norm : ‖R‖ = 4 * ε := by
      dsimp only [R]; rw [norm_smul, Real.norm_of_nonneg (by linarith), hRdom_norm]; ring
    have hlt1 : c * (2 : ℝ) ^ 2 * ‖R‖ ^ 2 * (2 : ℝ) ^ 2 * Real.log 2 * stratLyap R τ π₀ /
        ((2 - 1) * ε ^ 2) < 1 := by
      rw [hR_norm, show c * (2 : ℝ) ^ 2 * (4 * ε) ^ 2 * (2 : ℝ) ^ 2 * Real.log 2 *
          stratLyap R τ π₀ / ((2 - 1) * ε ^ 2) =
          256 * c * Real.log 2 * stratLyap R τ π₀ by field_simp [hε0.ne']; ring]
      have h1 : 256 * c * Real.log 2 * stratLyap R τ π₀ ≤
          256 * c * Real.log 2 * ((2 + c₁) * ε) :=
        mul_le_mul_of_nonneg_left hV_le (by positivity)
      have h2 : 256 * c * Real.log 2 * ((2 + c₁) * ε) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hε_bd
          (by positivity : 0 ≤ 256 * c * (2 + c₁) * Real.log 2)
        have heq : 256 * c * (2 + c₁) * Real.log 2 * (1 / (512 * c * (2 + c₁) * Real.log 2)) =
            1 / 2 := by field_simp; ring
        linarith
      linarith
    exact ⟨hR_zs, hng, by linarith, hlt1⟩
  · intro c₁ hc₁ c₂ hc₂ ε hε
    set ρ : ℝ := min 1 (min (ε / (8 * Real.sqrt (c₂ * Real.log 2))) (ε / (20 * c₁ * c₂)))
    have hρ0 : 0 < ρ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hρ_a : ρ ≤ ε / (8 * Real.sqrt (c₂ * Real.log 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hρ_b : ρ ≤ ε / (20 * c₁ * c₂) := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ρ, ⟨hρ0, hρ1⟩, ?_⟩
    let R := ρ • R_dom
    let τ := c₁ * ε / (2 * Real.log 2)
    let β_poly := ε ^ 2 / (c₂ * (2 : ℝ) ^ 2 * ‖R‖ ^ 2 * Real.log 2)
    let β_2p := ε ^ 2 / (c₂ * ‖ρ • Rbar_dom‖ ^ 2 * Real.log 2)
    have hτ0 : 0 < τ := by positivity
    have hR_norm : ‖R‖ = 2 * ρ := by
      dsimp only [R]; rw [norm_smul, Real.norm_of_nonneg hρ0.le, hRdom_norm]; ring
    have hRbar_norm : ‖ρ • Rbar_dom‖ = 2 * ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le, l2_opNorm_dom_bar]; ring
    have hβ_ge4 : 4 ≤ β_poly := by
      have hsq : ρ ^ 2 ≤ ε ^ 2 / (64 * c₂ * Real.log 2) := by
        have h1 := pow_le_pow_left₀ hρ0.le hρ_a 2
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
        exact h1.trans_eq (by ring)
      have hden_le : c₂ * (2 : ℝ) ^ 2 * ‖R‖ ^ 2 * Real.log 2 ≤ ε ^ 2 / 4 := by
        rw [hR_norm]
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 * c₂ * Real.log 2)
        have heq : 16 * c₂ * Real.log 2 * (ε ^ 2 / (64 * c₂ * Real.log 2)) = ε ^ 2 / 4 := by
          field_simp; ring
        linarith
      dsimp only [β_poly]
      rw [le_div_iff₀ (by rw [hR_norm]; positivity)]; linarith
    have hβ_2p_eq : β_2p = 4 * β_poly := by
      dsimp only [β_2p, β_poly]; rw [hR_norm, hRbar_norm]; field_simp; ring
    have hβ_ge_tau : 5 * τ / (2 * ρ) ≤ β_poly := by
      have h1 : 40 * c₂ * Real.log 2 * τ * ρ ≤ ε ^ 2 := by
        have h2 : 40 * c₂ * Real.log 2 * τ = 20 * c₁ * c₂ * ε := by dsimp [τ]; field_simp; ring
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_left hρ_b (by positivity : 0 ≤ 20 * c₁ * c₂ * ε)
        have heq : 20 * c₁ * c₂ * ε * (ε / (20 * c₁ * c₂)) = ε ^ 2 := by field_simp
        linarith
      dsimp only [β_poly]
      rw [hR_norm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ρ)
      have hlhs : 5 * τ * (c₂ * (2 : ℝ) ^ 2 * (2 * ρ) ^ 2 * Real.log 2) =
          40 * c₂ * Real.log 2 * τ * ρ * (2 * ρ) := by ring
      linarith
    have hnot_prob : ∀ β : ℝ, 4 ≤ β → 5 * τ / (2 * ρ) ≤ β →
        ¬ IsProbDist (algFullStep R τ β π₀ 0) := by
      intro β hβ4 hβt hprob
      have hnn := hprob.nonneg (a2 1)
      obtain ⟨h00, h01, _, _⟩ := expectedPayoff_unif_dom
      have he0 : expectedPayoff R π₀ 0 (a2 0) = ρ := by rw [expectedPayoff_smul, h00, mul_one]
      have he1 : expectedPayoff R π₀ 0 (a2 1) = -ρ := by rw [expectedPayoff_smul, h01]; ring
      have hpi1 : π₀ 0 (a2 1) = 1 / 2 := by
        dsimp [π₀]; rw [uniformProfile_apply]
        change (Fintype.card (Fin 2) : ℝ)⁻¹ = 1 / 2; norm_num
      let t : ℝ := 2 * ρ / τ
      have ht0 : 0 < t := by positivity
      have hbr_eq : regBestResp τ (expectedPayoff R π₀ 0) (a2 1) = 1 / (Real.exp t + 1) := by
        rw [regBestResp_apply, sum_twoPlayerAction_zero_fin2, he0, he1]
        have hpos : 0 < Real.exp (τ⁻¹ * (-ρ)) := Real.exp_pos _
        have hratio : Real.exp (τ⁻¹ * ρ) = Real.exp t * Real.exp (τ⁻¹ * (-ρ)) := by
          rw [← Real.exp_add]; congr 1; dsimp [t]; field_simp [hτ0.ne']; ring
        rw [hratio]
        field_simp [hpos.ne']
      have hdiff_ge : 1 / 2 - 1 / (Real.exp t + 1) =
          (Real.exp t - 1) / (2 * (Real.exp t + 1)) := by
        have : (0 : ℝ) < Real.exp t + 1 := by positivity
        field_simp; ring
      have hstep : algFullStep R τ β π₀ 0 (a2 1) =
          1 / 2 - β * ((Real.exp t - 1) / (2 * (Real.exp t + 1))) := by
        rw [algFullStep_apply, hpi1, hbr_eq, ← hdiff_ge]; ring
      have hprod_gt : 1 / 2 < β * ((Real.exp t - 1) / (2 * (Real.exp t + 1))) := by
        by_cases ht1 : t ≤ 1
        · have hexp_ge : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
          have hexp_le : Real.exp t ≤ 3 :=
            (Real.exp_le_exp.mpr ht1).trans Real.exp_one_lt_three.le
          have hfrac : t / 8 ≤ (Real.exp t - 1) / (2 * (Real.exp t + 1)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
          have hβt' : 5 / t ≤ β := by
            refine le_trans ?_ hβt; dsimp [t]; field_simp [hτ0.ne', hρ0.ne']; rfl
          have h58 : 5 / 8 ≤ β * (t / 8) := by
            have := mul_le_mul_of_nonneg_right hβt' (by positivity : 0 ≤ t / 8)
            have heq : 5 / t * (t / 8) = 5 / 8 := by field_simp
            linarith
          have := mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ β)
          linarith
        · push Not at ht1
          have hexp_ge : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have hfrac : 1 / 6 ≤ (Real.exp t - 1) / (2 * (Real.exp t + 1)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
          have := mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ β)
          linarith
      linarith
    exact ⟨hRdom_zs hρ0 hρ1, by rw [hR_norm]; positivity,
      by change 1 < β_poly; linarith, by change 1 < β_2p; linarith,
      hnot_prob β_poly hβ_ge4 hβ_ge_tau, hnot_prob β_2p (by linarith) (by linarith)⟩

/-- Counterexample to `ThmFullInfo` (line 3494), where `τ = c * ε / Amax` omits `Real.log Amax`:
for any constants `c > 0`, `c' > 0`, and any `ε > 0`, taking `Amax` sufficiently large on the
`2`-player `Amax × Amax` zero-sum game `twoPlayerBlockMatrix (1 : Matrix (Fin Amax) (Fin Amax) ℝ)`
gives `0 < β < 1` while `2 * ‖R‖ ^ 2 * β / τ > ε`. -/
theorem erratum_thmFullInfo_tau_missing_log :
    ∀ {c c' ε : ℝ}, 0 < c → 0 < c' → 0 < ε →
      ∃ Amax : ℕ, 2 ≤ Amax ∧
        let Rbar : Matrix (Fin Amax) (Fin Amax) ℝ := 1
        let R := twoPlayerBlockMatrix Rbar
        let τ := c * ε / (Amax : ℝ)
        let β := ε ^ 2 / (c' * ‖Rbar‖ ^ 2 * Real.log (Amax : ℝ))
        IsZeroSumPolymatrixGame R ∧
          maxActions (TwoPlayerAction (Fin Amax) (Fin Amax)) = Amax ∧
          ‖R‖ = 1 ∧
          0 < τ ∧
          β ∈ Set.Ioo (0 : ℝ) 1 ∧
          2 * ‖R‖ ^ 2 * β / τ = (2 / (c * c')) * ((Amax : ℝ) / Real.log (Amax : ℝ)) * ε ∧
          ε < 2 * ‖R‖ ^ 2 * β / τ := by
  intro c c' ε hc hc' hε
  set M : ℝ := max (c * c' / 2) (Real.exp (ε ^ 2 / c'))
  set Amax : ℕ := Nat.ceil (4 * M ^ 2) + 2
  have hA2 : 2 ≤ Amax := by omega
  have hA_gt : 4 * M ^ 2 < (Amax : ℝ) := by
    have := Nat.le_ceil (4 * M ^ 2)
    have h2 : (Amax : ℝ) = (Nat.ceil (4 * M ^ 2) : ℝ) + 2 := by simp [Amax]
    linarith
  have hlogA_pos : 0 < Real.log (Amax : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Amax))
  have hlogA_lt : Real.log (Amax : ℝ) < 2 * Real.sqrt (Amax : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < Amax))
    conv_lhs => rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Amax), Real.log_pow]
    norm_num; linarith
  have hlogA_gt_exp : ε ^ 2 / c' < Real.log (Amax : ℝ) := by
    have hA_gt_exp : Real.exp (ε ^ 2 / c') < (Amax : ℝ) := by
      have hM_ge : Real.exp (ε ^ 2 / c') ≤ M := le_max_right _ _
      have h1 : 1 < Real.exp (ε ^ 2 / c') := Real.one_lt_exp_iff.mpr (by positivity)
      nlinarith [hA_gt]
    rw [← Real.log_exp (ε ^ 2 / c')]
    exact Real.log_lt_log (Real.exp_pos _) hA_gt_exp
  refine ⟨Amax, hA2, ?_⟩
  intro Rbar R τ β
  have hRbar_norm : ‖Rbar‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    let i₀ : Fin Amax := ⟨0, by omega⟩
    have h := Matrix.norm_apply_le_l2_opNorm Rbar i₀ i₀
    rwa [show Rbar i₀ i₀ = 1 by simp [Rbar], norm_one] at h
  have hR_norm : ‖R‖ = 1 := by rw [l2_opNorm_twoPlayerBlockMatrix, hRbar_norm]
  have hR_zs : IsZeroSumPolymatrixGame R := isZeroSumPolymatrixGame_twoPlayerBlockMatrix Rbar
    fun a b ↦ by by_cases hab : a = b <;> simp [Rbar, hab]
  have hmax : maxActions (TwoPlayerAction (Fin Amax) (Fin Amax)) = Amax := by
    have hcard : ∀ i : Fin 2, Fintype.card (TwoPlayerAction (Fin Amax) (Fin Amax) i) = Amax :=
      fun i ↦ by rcases i with ⟨_ | _ | _, hi⟩ <;>
        [exact Fintype.card_fin Amax; exact Fintype.card_fin Amax; omega]
    rw [maxActions_def]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hcard i).le)
      ((hcard 0).symm.le.trans (Finset.le_sup' (fun i : Fin 2 ↦
        Fintype.card (TwoPlayerAction (Fin Amax) (Fin Amax) i)) (Finset.mem_univ (0 : Fin 2))))
  have hβ_lt1 : β < 1 := by
    simp only [β, hRbar_norm, one_pow, mul_one]; rw [div_lt_one (by positivity)]
    have h1 := mul_lt_mul_of_pos_left hlogA_gt_exp hc'
    have h2 : c' * (ε ^ 2 / c') = ε ^ 2 := by field_simp
    linarith
  have heq : 2 * ‖R‖ ^ 2 * β / τ = (2 / (c * c')) * ((Amax : ℝ) / Real.log (Amax : ℝ)) * ε := by
    simp only [τ, β, hR_norm, hRbar_norm, one_pow, mul_one]; field_simp
  have hgt : ε < 2 * ‖R‖ ^ 2 * β / τ := by
    rw [heq]
    have hdiv_gt : c * c' / 2 < (Amax : ℝ) / Real.log (Amax : ℝ) := by
      have h1 : M < (Amax : ℝ) / (2 * Real.sqrt (Amax : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hs : Real.sqrt (Amax : ℝ) * Real.sqrt (Amax : ℝ) = (Amax : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        nlinarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (Amax : ℝ)),
          (le_max_of_le_left (by positivity) : 0 ≤ M)]
      exact (le_max_left _ _).trans_lt
        (h1.trans (div_lt_div_of_pos_left (by positivity) hlogA_pos hlogA_lt))
    have hmult := mul_lt_mul_of_pos_left hdiv_gt (by positivity : 0 < (2 / (c * c')) * ε)
    have hsimp : (2 / (c * c')) * ε * (c * c' / 2) = ε := by field_simp
    nlinarith
  exact ⟨hR_zs, hmax, hR_norm, by positivity,
    ⟨by simp only [β, hRbar_norm]; positivity, hβ_lt1⟩, heq, hgt⟩

/-! ### 5. Coupled Drift Inequality Failure at Large `τ` (`LemCoupledDrift`, Line 1636) -/

private lemma log_exp_add_exp_neg_sub_le (a b : ℝ) :
    Real.log (Real.exp b + Real.exp (-b)) - |a - b| ≤
      Real.log (Real.exp a + Real.exp (-a)) := by
  rw [sub_le_iff_le_add, ← Real.log_exp |a - b|, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 : Real.exp b ≤ Real.exp a * Real.exp |a - b| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_le_abs (a - b)])
  have h2 : Real.exp (-b) ≤ Real.exp (-a) * Real.exp |a - b| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - b)])
  rw [add_mul]; linarith

/-- Counterexample to `\label{EqnTotLyapDrift}` (`\label{LemCoupledDrift}`, line 1636) for large
`τ`: on the `2 × 2` zero-sum polymatrix game `R = twoPlayerBlockMatrix !![1, -1; -1, 1]` with
`τ = 20`, `r = 2 / 5`, `α = 1 / 10 ^ 12`, `β = 1 / 10 ^ 4`, `δ = 1 / 100`, `π` `δ`-good, and
`q = splitVec (R *ᵥ jointVec π) + twoPlayerProfile (fun a ↦ if a = 0 then 50 else -50) 0`,
the exact expected `totLyap` after one step is strictly larger than the literal RHS of
`\label{EqnTotLyapDrift}` (numerical gap `≈ +0.01273`). -/
theorem erratum_coupledDrift_fails_large_tau :
    let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let R := twoPlayerBlockMatrix Rbar
    let τ : ℝ := 20
    let r : ℝ := 2 / 5
    let α : ℝ := 1 / 10 ^ 12
    let β : ℝ := 1 / 10 ^ 4
    let δ : ℝ := 1 / 100
    let π := twoPlayerProfile (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun a : Fin 2 ↦ if a = 0 then (99 / 100 : ℝ) else 1 / 100)
    let q : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i → ℝ :=
      fun i a ↦ splitVec (R *ᵥ jointVec π) i a +
        twoPlayerProfile (fun a₀ : Fin 2 ↦ if a₀ = 0 then (50 : ℝ) else -50)
          (fun _ : Fin 2 ↦ (0 : ℝ)) i a
    let π_next := algPartialStrategyStep τ β π q
    let lhs := ∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
      (∏ i : Fin 2, π i (x i)) * totLyap R τ π_next (tdStep R α π q x)
    let rhs := (1 - β * (1 - 2 * r)) * stratLyap R τ π +
      (1 - α + α ^ 2 * (2 * 2 : ℝ) / δ + β * (3 * ‖R‖ ^ 2) / (r * τ ^ 3)) * qLyap R π q +
      2 * (2 : ℝ) * τ * β * Real.log 2 +
      (8 * (2 : ℝ) * ‖R‖ ^ 2 / τ) * β ^ 2 +
      (4 * (2 : ℝ) ^ 2 * 2 * ‖R‖ ^ 2 / δ) * α ^ 2
    IsZeroSumPolymatrixGame R ∧
      (∀ i, IsProbDist (π i)) ∧
      (∀ i a, δ ≤ π i a) ∧
      r ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      rhs < lhs := by
  intro Rbar R τ r α β δ π q π_next lhs rhs
  have hπ_prob : ∀ i, IsProbDist (π i) := isProbDist_twoPlayerProfile
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
  have hπ_good : ∀ i a, δ ≤ π i a :=
    forall_twoPlayerAction_fin2 _ (by norm_num [π, δ, a2]) (by norm_num [π, δ, a2])
      (by norm_num [π, δ, a2]) (by norm_num [π, δ, a2])
  have hq_eq : ∀ i a, q i a = expectedPayoff R π i a +
      twoPlayerProfile (fun a₀ : Fin 2 ↦ if a₀ = 0 then (50 : ℝ) else -50)
        (fun _ : Fin 2 ↦ (0 : ℝ)) i a := fun i a ↦ by
    simp only [q, ← jointVec_expectedPayoff, splitVec_jointVec]
  obtain ⟨h00, h01, h10, h11⟩ := expectedPayoff_mp_zero (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    (fun a : Fin 2 ↦ if a = 0 then (99 / 100 : ℝ) else 1 / 100)
  have hexp00 : expectedPayoff R π 0 (a2 0) = 49 / 50 := h00.trans (by norm_num)
  have hexp01 : expectedPayoff R π 0 (a2 1) = -(49 / 50) := h01.trans (by norm_num)
  have hexp10 : expectedPayoff R π 1 (a2 0) = 0 := h10.trans (by norm_num)
  have hexp11 : expectedPayoff R π 1 (a2 1) = 0 := h11.trans (by norm_num)
  have hq1_zero : ∀ b : TwoPlayerAction (Fin 2) (Fin 2) 1, q 1 b = 0 := fun b ↦ by
    rcases b with ⟨_ | _ | _, hb⟩
    · change q 1 (a2 0) = 0; rw [hq_eq, hexp10, twoPlayerProfile_one]; norm_num
    · change q 1 (a2 1) = 0; rw [hq_eq, hexp11, twoPlayerProfile_one]; norm_num
    · omega
  have hs1 : regBestResp τ (q 1) = fun _ ↦ (1 / 2 : ℝ) := by
    ext b; rw [regBestResp_apply, sum_twoPlayerAction_one_fin2,
      hq1_zero (a2 0), hq1_zero (a2 1), hq1_zero b]; norm_num
  have hπ_next1 : π_next 1 (a2 0) = 989951 / 1000000 ∧
      π_next 1 (a2 1) = 10049 / 1000000 := by
    simp only [π_next, algPartialStrategyStep_apply, hs1, π, twoPlayerProfile_one, β]
    norm_num [a2]
  have hπ_next_prof : expectedPayoff R π_next 0 (a2 0) = 979902 / 1000000 ∧
      expectedPayoff R π_next 0 (a2 1) = -(979902 / 1000000) := by
    simp only [expectedPayoff_apply, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2,
      sum_twoPlayerAction_one_fin2, R, twoPlayerBlockMatrix_zero_zero,
      twoPlayerBlockMatrix_zero_one, hπ_next1.1, hπ_next1.2]
    norm_num [Rbar, a2]
  have hcosh_ge : ∀ x : ℝ, Real.log 2 ≤ Real.log (Real.exp x + Real.exp (-x)) := fun x ↦ by
    refine Real.log_le_log (by norm_num) ?_
    rw [Real.exp_neg, ← sub_nonneg, show Real.exp x + (Real.exp x)⁻¹ - 2 =
      (Real.exp x - 1) ^ 2 / Real.exp x by field_simp; ring]
    exact div_nonneg (sq_nonneg _) (Real.exp_pos x).le
  have hVk_ge : 40 * Real.log 2 ≤ stratLyap R τ π := by
    rw [stratLyap_eq_sum_logSumExp R (by norm_num : 0 < τ) π, Fin.sum_univ_two,
      logSumExp_twoPlayer0, logSumExp_twoPlayer1, hexp00, hexp01, hexp10, hexp11]
    have h0 := hcosh_ge (20⁻¹ * (49 / 50))
    have h1 : Real.log (Real.exp (τ⁻¹ * 0) + Real.exp (τ⁻¹ * 0)) = Real.log 2 := by norm_num
    rw [h1, show τ⁻¹ * (49 / 50) = 20⁻¹ * (49 / 50) by norm_num [τ],
      show τ⁻¹ * -(49 / 50) = -(20⁻¹ * (49 / 50)) by norm_num [τ]]
    norm_num [τ]; linarith
  have hV_diff : stratLyap R τ π - 98 / 1000000 ≤ stratLyap R τ π_next := by
    rw [stratLyap_eq_sum_logSumExp R (by norm_num : 0 < τ) π,
      stratLyap_eq_sum_logSumExp R (by norm_num : 0 < τ) π_next,
      Fin.sum_univ_two, Fin.sum_univ_two, logSumExp_twoPlayer0, logSumExp_twoPlayer1,
      logSumExp_twoPlayer0, logSumExp_twoPlayer1, hexp00, hexp01, hexp10, hexp11,
      hπ_next_prof.1, hπ_next_prof.2]
    have h0_le := log_exp_add_exp_neg_sub_le (20⁻¹ * (979902 / 1000000)) (20⁻¹ * (49 / 50))
    rw [show |20⁻¹ * (979902 / 1000000 : ℝ) - 20⁻¹ * (49 / 50)| = 98 / 20000000 by norm_num]
      at h0_le
    have hexp_next1 : expectedPayoff R π_next 1 (a2 0) =
        -(expectedPayoff R π_next 1 (a2 1)) := by
      simp only [expectedPayoff_apply, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2,
        sum_twoPlayerAction_one_fin2, R, twoPlayerBlockMatrix_one_zero,
        twoPlayerBlockMatrix_one_one]; norm_num [Rbar, a2]; ring
    have h1_ge : Real.log 2 ≤ Real.log (Real.exp (τ⁻¹ * expectedPayoff R π_next 1 (a2 0)) +
        Real.exp (τ⁻¹ * expectedPayoff R π_next 1 (a2 1))) := by
      rw [hexp_next1, mul_neg, add_comm]; exact hcosh_ge _
    have hlog1 : Real.log (Real.exp (τ⁻¹ * 0) + Real.exp (τ⁻¹ * 0)) = Real.log 2 := by norm_num
    dsimp only [τ] at h1_ge ⊢; rw [hlog1]
    have h20 : (20 : ℝ)⁻¹ * (49 / 50) = 49 / 1000 := by norm_num
    have h20' : (20 : ℝ)⁻¹ * (979902 / 1000000) = 489951 / 10000000 := by norm_num
    have h20n : (20 : ℝ)⁻¹ * -(49 / 50) = -(49 / 1000) := by norm_num
    have h20n' : (20 : ℝ)⁻¹ * -(979902 / 1000000) = -(489951 / 10000000) := by norm_num
    rw [h20, h20'] at h0_le; rw [h20, h20n, h20', h20n']; linarith
  have hWk : qLyap R π q = 5000 := by
    rw [qLyap_def, Fin.sum_univ_two, sum_twoPlayerAction_zero_fin2, sum_twoPlayerAction_one_fin2]
    simp only [hq_eq, twoPlayerProfile_zero, twoPlayerProfile_one, add_sub_cancel_left]
    norm_num [a2]
  have hEW_ge : 5000 + 196 / 10000 ≤
      ∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
        (∏ i : Fin 2, π i (x i)) * qLyap R π_next (tdStep R α π q x) := by
    have hq_lb : ∀ x,
        ∑ a : TwoPlayerAction (Fin 2) (Fin 2) 0,
          (tdStep R α π q x 0 a - expectedPayoff R π_next 0 a) ^ 2 ≤
          qLyap R π_next (tdStep R α π q x) := fun x ↦ by
      rw [qLyap_def, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    refine le_trans ?_ (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hq_lb x)
      (Finset.prod_nonneg fun i _ ↦ (hπ_prob i).nonneg (x i)))
    rw [sum_twoPlayer_joint_fin2]
    simp only [Fin.prod_univ_two, sum_twoPlayerAction_zero_fin2, twoPlayerPiEquiv_mp_zero,
      twoPlayerPiEquiv_mp_one, tdStep_apply, a2_inj, hq_eq, hexp00, hexp01, hπ_next_prof.1,
      hπ_next_prof.2, R, Fin.sum_univ_two, twoPlayerBlockMatrix_zero_zero,
      twoPlayerBlockMatrix_zero_one, π, twoPlayerProfile_zero, twoPlayerProfile_one]
    norm_num [Rbar, α, a2]
  have hlhs_decomp : lhs = stratLyap R τ π_next +
      ∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i,
        (∏ i : Fin 2, π i (x i)) * qLyap R π_next (tdStep R α π q x) := by
    simp only [lhs, totLyap_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [show (∑ x : ∀ i : Fin 2, TwoPlayerAction (Fin 2) (Fin 2) i, ∏ i : Fin 2, π i (x i)) =
      1 by rw [sum_twoPlayer_joint_fin2]; simp only [Fin.prod_univ_two, twoPlayerPiEquiv_mp_zero,
        twoPlayerPiEquiv_mp_one, π, twoPlayerProfile_zero, twoPlayerProfile_one]; norm_num [a2],
      one_mul]
  have hR_norm : ‖R‖ = 2 := l2_opNorm_matchingPennies
  have hrhs_lt : rhs < (49999 / 50000 : ℝ) * stratLyap R τ π + 5000 + 75 / 10000 := by
    simp only [rhs, hWk, hR_norm]; norm_num [β, r, α, δ, τ]; linarith [Real.log_two_lt_d9]
  have hVk_bd : 40 * (693 / 1000 : ℝ) < stratLyap R τ π := by linarith [Real.log_two_gt_d9]
  refine ⟨isZeroSum_matchingPennies, hπ_prob, hπ_good, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hlhs_decomp]
  exact (hrhs_lt.trans_le (by linarith [hVk_bd])).trans_le (add_le_add hV_diff hEW_ge)

/-! ### 6. Wrong Exponent & Offset in `LemDriftPartial(b)` (Lines 2767, 2861, 2894) -/

/-- Counterexamples to `LemDriftPartial(b)` (lines 2767, 2861, and 2894):
1. For `K = 1, η = 1 / 3, β = 1 / 10, k₀ = 100, r = 1 / 4`, `(1 + k₀) ^ η < (1 + k₀) ^ (1 - η)`,
   making the literal printed ratio
   `exp(-c * (K + k₀ + 1)^(1 - η)) / exp(-c * (1 + k₀)^η)` strictly smaller than the actual
   contraction factor `1 - (1 - 2 * r) * β / (1 + k₀)^η` (while for `η = 2 / 3, k₀ = 2400` the
   printed ratio exceeds `1`).
2. For `r = 2 / 5, η = 1 / 2, β = 1 / 2, k₀ = 4` (`⌈(2 * η / β)^(1 / (1 - η))⌉ = 4`), the
   induction step `(1 - (1 - 2 * r) * β_1) * ((2 / (1 - 2 * r)) * β_1) + β_1^2 ≤
   (2 / (1 - 2 * r)) * β_2` fails at `k = 1`. -/
theorem erratum_lemDriftPartial_invPoly_exponent_and_k0 :
    let ratio : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ := fun r β η k₀ K ↦
      Real.exp (-((1 - 2 * r) * β / (1 - η)) * ((K : ℝ) + (k₀ : ℝ) + 1) ^ (1 - η)) /
        Real.exp (-((1 - 2 * r) * β / (1 - η)) * (1 + (k₀ : ℝ)) ^ η)
    let β₂ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 4) ^ (1 / 2 : ℝ)
    ((1 + (100 : ℝ)) ^ (1 / 3 : ℝ) < (1 + (100 : ℝ)) ^ (1 - (1 / 3 : ℝ)) ∧
      ratio (1 / 4) (1 / 10) (1 / 3) 100 1 <
        1 - (1 - 2 * (1 / 4 : ℝ)) * (1 / 10) / (1 + (100 : ℝ)) ^ (1 / 3 : ℝ)) ∧
      (Nat.ceil ((2 * (2 / 3 : ℝ) / (1 / 10)) ^ (1 / (1 - (2 / 3 : ℝ)))) ≤ 2400 ∧
        1 < ratio (1 / 4) (1 / 10) (2 / 3) 2400 1) ∧
      (Nat.ceil ((2 * (1 / 2 : ℝ) / (1 / 2)) ^ (1 / (1 - (1 / 2 : ℝ)))) = 4 ∧
        β₂ 1 = 1 / (2 * Real.sqrt 5) ∧
        β₂ 2 = 1 / (2 * Real.sqrt 6) ∧
        (2 / (1 - 2 * (2 / 5 : ℝ))) * β₂ 2 <
          (1 - (1 - 2 * (2 / 5 : ℝ)) * β₂ 1) * ((2 / (1 - 2 * (2 / 5 : ℝ))) * β₂ 1) +
            (β₂ 1) ^ 2) := by
  intro ratio β₂
  have hrat1 : ratio (1 / 4) (1 / 10) (1 / 3) 100 1 <
      1 - (1 - 2 * (1 / 4 : ℝ)) * (1 / 10) / (1 + (100 : ℝ)) ^ (1 / 3 : ℝ) := by
    have h102_gt : (16 : ℝ) < (102 : ℝ) ^ (2 / 3 : ℝ) := by
      have hr := Real.rpow_lt_rpow (by positivity) (by norm_num : (4 : ℝ) ^ (3 : ℕ) < 102)
        (by norm_num : (0 : ℝ) < 2 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
    have h101_up : (101 : ℝ) ^ (1 / 3 : ℝ) < 5 := by
      have hr := Real.rpow_lt_rpow (by positivity) (by norm_num : (101 : ℝ) < (5 : ℝ) ^ (3 : ℕ))
        (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
    have h101_ge : (1 : ℝ) ≤ (101 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hrat_eq : ratio (1 / 4) (1 / 10) (1 / 3) 100 1 =
        (Real.exp ((3 / 40 : ℝ) * ((102 : ℝ) ^ (2 / 3 : ℝ) - (101 : ℝ) ^ (1 / 3 : ℝ))))⁻¹ := by
      simp only [ratio]; rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; norm_num; ring
    have hexp_ge : 1 + (33 / 40 : ℝ) ≤
        Real.exp ((3 / 40 : ℝ) * ((102 : ℝ) ^ (2 / 3 : ℝ) - (101 : ℝ) ^ (1 / 3 : ℝ))) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have hinv_le : ratio (1 / 4) (1 / 10) (1 / 3) 100 1 ≤ 40 / 73 := by
      rw [hrat_eq]; exact (inv_anti₀ (by norm_num) hexp_ge).trans_eq (by norm_num)
    have hdiv : (1 - 2 * (1 / 4 : ℝ)) * (1 / 10) / (1 + (100 : ℝ)) ^ (1 / 3 : ℝ) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hrat2 : 1 < ratio (1 / 4) (1 / 10) (2 / 3) 2400 1 := by
    have hlt : ((1 : ℝ) + 2400 + 1) ^ (1 - (2 / 3 : ℝ)) < (1 + (2400 : ℝ)) ^ (2 / 3 : ℝ) := by
      have hr := Real.rpow_lt_rpow (by positivity)
        (by norm_num : (2402 : ℝ) < (2401 : ℝ) ^ (2 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr ⊢; exact hr
    simp only [ratio]; rw [one_lt_div (Real.exp_pos _), Real.exp_lt_exp]
    have hcoeff : 0 < (1 - 2 * (1 / 4 : ℝ)) * (1 / 10) / (1 - 2 / 3) := by norm_num
    nlinarith
  have hb1 : β₂ 1 = 1 / (2 * Real.sqrt 5) := by
    simp only [β₂, Nat.cast_one, ← Real.sqrt_eq_rpow]; norm_num; ring
  have hb2 : β₂ 2 = 1 / (2 * Real.sqrt 6) := by
    simp only [β₂, Nat.cast_ofNat, ← Real.sqrt_eq_rpow]; norm_num; ring
  have hind : (2 / (1 - 2 * (2 / 5 : ℝ))) * β₂ 2 <
      (1 - (1 - 2 * (2 / 5 : ℝ)) * β₂ 1) * ((2 / (1 - 2 * (2 / 5 : ℝ))) * β₂ 1) + (β₂ 1) ^ 2 := by
    rw [hb1, hb2]
    have hs5_gt : (22 / 10 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs6_gt : (24 / 10 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [show (1 - (1 - 2 * (2 / 5 : ℝ)) * (1 / (2 * Real.sqrt 5))) *
        ((2 / (1 - 2 * (2 / 5 : ℝ))) * (1 / (2 * Real.sqrt 5))) + (1 / (2 * Real.sqrt 5)) ^ 2 =
        Real.sqrt 5 - 1 / 20 by field_simp; nlinarith [hsq5],
      show (2 / (1 - 2 * (2 / 5 : ℝ))) * (1 / (2 * Real.sqrt 6)) = 5 / Real.sqrt 6 by ring]
    have hlt_l : 5 / Real.sqrt 6 < 25 / 12 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    linarith
  exact ⟨⟨Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num), hrat1⟩,
    ⟨Nat.ceil_le.mpr (by norm_num), hrat2⟩, ⟨by norm_num, hb1, hb2, hind⟩⟩

/-! ### 7. Timescale Separation Constant Exceeding `r` -/

/-- Counterexample to the claim `c_{α,β}(r, τ) ≤ r` in `\label{EqnDefnTimescaleSep}`
(lines 1687–1689): when `‖R‖` is small (`R = (1 / 20 : ℝ) • twoPlayerBlockMatrix !![1, -1;
-1, 1]`, so `‖R‖ = 1 / 10`), `timescaleSep R r τ` exceeds `r` at `(r = 1 / 4, τ = 1 / 2)`
and exceeds `1` at `(r = 1 / 4, τ = 1)`. -/
theorem erratum_timescaleSep_gt_r_small_norm :
    let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let R := (1 / 20 : ℝ) • twoPlayerBlockMatrix Rbar
    IsZeroSumPolymatrixGame R ∧
      ‖R‖ = 1 / 10 ∧
      (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧
      timescaleSep R (1 / 4) (1 / 2) = 75 / 128 ∧
      (1 / 4 : ℝ) < timescaleSep R (1 / 4) (1 / 2) ∧
      timescaleSep R (1 / 4) 1 = 75 / 16 ∧
      (1 : ℝ) < timescaleSep R (1 / 4) 1 := by
  intro Rbar R
  have hR_zs : IsZeroSumPolymatrixGame R := by
    rw [show R = twoPlayerBlockMatrix ((1 / 20 : ℝ) • Rbar) from smul_twoPlayerBlockMatrix _ _]
    exact isZeroSumPolymatrixGame_twoPlayerBlockMatrix _ fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Rbar]
  have hR_norm : ‖R‖ = 1 / 10 := by
    rw [show R = (1 / 20 : ℝ) • twoPlayerBlockMatrix Rbar from rfl, norm_smul,
      Real.norm_of_nonneg (by norm_num), l2_opNorm_matchingPennies]; norm_num
  have hts_half : timescaleSep R (1 / 4) (1 / 2) = 75 / 128 := by
    rw [timescaleSep_def, hR_norm]; norm_num
  have hts_one : timescaleSep R (1 / 4) 1 = 75 / 16 := by
    rw [timescaleSep_def, hR_norm]; norm_num
  exact ⟨hR_zs, hR_norm, ⟨by norm_num, by norm_num⟩, hts_half, by linarith, hts_one, by linarith⟩

/-! ### 8. Failure of Block-Row Norm Sum Bound on Non-Skew Zero-Sum Games (Line 1239) -/

/-- Counterexample to `‖R‖ ≤ max_i ∑_j ‖R^{(i,j)}‖` for general zero-sum polymatrix games
(`PolymatrixArxiv.tex` line 1239): a `5`-player `1`-action zero-sum polymatrix game whose
block-row operator-norm sum is `1` while `2 ≤ ‖R‖`. -/
theorem erratum_blockRowNormSum_not_upperBound :
    let R : Matrix (Σ _ : Fin 5, Fin 1) (Σ _ : Fin 5, Fin 1) ℝ :=
      Matrix.of fun ⟨i, _⟩ ⟨j, _⟩ ↦
        if j = 0 ∧ (i = 1 ∨ i = 2) then 1
        else if j = 0 ∧ (i = 3 ∨ i = 4) then -1 else 0
    IsZeroSumPolymatrixGame R ∧
      blockRowNormSum R = 1 ∧
      (2 : ℝ) ≤ ‖R‖ ∧
      blockRowNormSum R < ‖R‖ := by
  intro R
  have hR_zs : IsZeroSumPolymatrixGame R := by
    refine (isZeroSumPolymatrixGame_iff R).mpr ⟨(isPolymatrixPayoff_iff R).mpr ⟨?_, ?_⟩, ?_⟩
    · intro i _ _; fin_cases i <;> norm_num [R]
    · intro i _ j _; fin_cases i <;> fin_cases j <;> norm_num [R]
    · intro π hπ
      have h1 : ∀ i : Fin 5, π i 0 = 1 := fun i ↦ by simpa using (hπ i).sum_eq_one
      simp only [Fintype.sum_unique, Fin.default_eq_zero, expectedPayoff_apply, Fin.sum_univ_five,
        h1]
      norm_num [R]
  have hblk_norm : ∀ i j : Fin 5, ‖edgePayoff R i j‖ = |R ⟨i, 0⟩ ⟨j, 0⟩| := fun i j ↦
    le_antisymm
      (by
        simpa using l2_opNorm_le_maxEntry (M := edgePayoff R i j)
          (abs_nonneg (R ⟨i, 0⟩ ⟨j, 0⟩))
          fun a b ↦ by fin_cases a; fin_cases b; simp [edgePayoff_apply])
      (by simpa [edgePayoff_apply] using Matrix.norm_apply_le_l2_opNorm (edgePayoff R i j) 0 0)
  have hrow_sum : ∀ i : Fin 5, ∑ j : Fin 5, ‖edgePayoff R i j‖ = if i = 0 then 0 else 1 :=
    fun i ↦ by simp only [hblk_norm, Fin.sum_univ_five]; fin_cases i <;> norm_num [R]
  have hbrs : blockRowNormSum R = 1 := by
    simp only [blockRowNormSum_def, Finset.univ_nonempty, ↓reduceDIte]
    refine le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by rw [hrow_sum i]; split_ifs <;> norm_num) ?_
    have h1 := Finset.le_sup' (fun i : Fin 5 ↦ ∑ j : Fin 5, ‖edgePayoff R i j‖)
      (Finset.mem_univ (1 : Fin 5))
    rw [hrow_sum 1] at h1; norm_num at h1; exact h1
  have hR_ge : (2 : ℝ) ≤ ‖R‖ := by
    let e₀ : EuclideanSpace ℝ (Σ _ : Fin 5, Fin 1) :=
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 else 0
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e₀), EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
      simp [e₀]
    have hRe_sq : ‖WithLp.toLp 2 (R *ᵥ e₀.ofLp)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
      simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma, Matrix.row_apply,
        Fintype.sum_unique, Fin.default_eq_zero, Fin.sum_univ_five, e₀]
      norm_num [R]
    have hRe : ‖WithLp.toLp 2 (R *ᵥ e₀.ofLp)‖ = 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hRe_sq, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hbd := Matrix.l2_opNorm_mulVec R e₀
    change ‖WithLp.toLp 2 (R *ᵥ e₀.ofLp)‖ ≤ ‖R‖ * ‖e₀‖ at hbd
    rwa [he₀_norm, mul_one, hRe] at hbd
  exact ⟨hR_zs, hbrs, hR_ge, by linarith⟩

/-! ### 9. Extraneous `τ` Factor in `\label{AppPropLyapKL}` Display `(i)` (Line 3770) -/

/-- Counterexample to intermediate display `(i)` of `\label{AppPropLyapKL}` (line 3770), which
prints an extraneous leading factor `τ` in front of the KL-entropy expansion before canceling it
at line 3774 (while the theorem statement `altLyap_eq_tau_mul_klLyap` itself holds). -/
theorem erratum_appPropLyapKL_extra_tau :
    let Rbar : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let R := twoPlayerBlockMatrix Rbar
    let π := twoPlayerProfile (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
    IsZeroSumPolymatrixGame R ∧
      (∀ i, IsProbDist (π i)) ∧
      0 < klLyap R 2 π ∧
      altLyap R 2 π = 2 * klLyap R 2 π ∧
      klLyap R 2 π ≠
        2 * ∑ i : Fin 2, (-InformationTheory.finiteShannonEntropy (π i) -
          ∑ a : TwoPlayerAction (Fin 2) (Fin 2) i,
            π i a * Real.log (regBestResp 2 (expectedPayoff R π i) a)) := by
  intro Rbar R π
  have hπ_prob : ∀ i, IsProbDist (π i) := isProbDist_twoPlayerProfile
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
    (isProbDist_fin2 (by norm_num) (by norm_num) (by norm_num))
  have hkl_pos : 0 < klLyap R 2 π := by
    refine lt_of_le_of_ne (klLyap_nonneg R 2 hπ_prob) fun h0 ↦ ?_
    have hreg := (klLyap_eq_zero_iff_isTauRegNashEquilibrium R 2 hπ_prob).mp h0.symm
    have h00 := congrFun (((isTauRegNashEquilibrium_iff R 2 π).mp hreg).2 0) (a2 0)
    obtain ⟨hexp0, hexp1, _, _⟩ := expectedPayoff_mp_zero (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
    have hexp0' : expectedPayoff R π 0 (a2 0) = 1 := hexp0.trans (by norm_num)
    have hexp1' : expectedPayoff R π 0 (a2 1) = -1 := hexp1.trans (by norm_num)
    rw [regBestResp_apply, sum_twoPlayerAction_zero_fin2, hexp0', hexp1'] at h00
    rw [show π 0 (a2 0) = 1 / 2 by simp [π], eq_div_iff (by positivity)] at h00
    have hne : Real.exp ((2 : ℝ)⁻¹ * (-1)) < Real.exp ((2 : ℝ)⁻¹ * 1) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hR_zs : IsZeroSumPolymatrixGame R := isZeroSum_matchingPennies
  have halt := altLyap_eq_tau_mul_klLyap hR_zs (by norm_num : (0 : ℝ) < 2) hπ_prob
  have hkl_rhs : klLyap R 2 π =
      ∑ i : Fin 2, (-InformationTheory.finiteShannonEntropy (π i) -
        ∑ a : TwoPlayerAction (Fin 2) (Fin 2) i,
          π i a * Real.log (regBestResp 2 (expectedPayoff R π i) a)) := by
    rw [klLyap_eq_sum_sub_entropy_add_logSumExp hR_zs (by norm_num : (0 : ℝ) < 2) hπ_prob]
    have hterm : ∀ i : Fin 2,
        -InformationTheory.finiteShannonEntropy (π i) +
            Finset.univ.logSumExp (fun a : TwoPlayerAction (Fin 2) (Fin 2) i ↦
              (2 : ℝ)⁻¹ * expectedPayoff R π i a) =
          (-InformationTheory.finiteShannonEntropy (π i) -
            ∑ a : TwoPlayerAction (Fin 2) (Fin 2) i,
              π i a * Real.log (regBestResp 2 (expectedPayoff R π i) a)) +
            (2 : ℝ)⁻¹ * ∑ a : TwoPlayerAction (Fin 2) (Fin 2) i,
              π i a * expectedPayoff R π i a := fun i ↦ by
      simp_rw [fun a ↦ show Real.log (regBestResp 2 (expectedPayoff R π i) a) =
          (2 : ℝ)⁻¹ * expectedPayoff R π i a - Finset.univ.logSumExp
            (fun a' : TwoPlayerAction (Fin 2) (Fin 2) i ↦ (2 : ℝ)⁻¹ * expectedPayoff R π i a')
          by rw [regBestResp_eq_softmax, Finset.log_softmax Finset.univ_nonempty],
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ_prob i).sum_eq_one, one_mul]
      rw [show ∑ a : TwoPlayerAction (Fin 2) (Fin 2) i,
          π i a * ((2 : ℝ)⁻¹ * expectedPayoff R π i a) =
          (2 : ℝ)⁻¹ * ∑ a : TwoPlayerAction (Fin 2) (Fin 2) i,
            π i a * expectedPayoff R π i a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
      hR_zs.sum_payoff_eq_zero hπ_prob, mul_zero, add_zero]
  refine ⟨hR_zs, hπ_prob, hkl_pos, halt, ?_⟩
  rw [← hkl_rhs]; linarith

end

end

end Papers.arxiv_2407_20128
