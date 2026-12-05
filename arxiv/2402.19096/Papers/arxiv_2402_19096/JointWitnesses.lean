module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.StructuralStability
public import Papers.arxiv_2402_19096.TwoQubitFidelity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Joint Witnesses for Main Structural-Stability and Folded-Decay Theorems

Verifies that all standing and local hypotheses of the main structural-stability, resolvent,
and folded-transfer theorems hold jointly on explicit non-degenerate canonical-carrier objects:
1. A non-commuting `3 × 3` transfer-matrix family `T = T₀ + ε Tbar` satisfying
   `NoLeadingEigenvalueCrossing` (Assumption 1), `PertSymbolDecayBound` (Assumption 2),
   `pertSeries_isEigenvector`, `leadingEigenvalue_exp_close_to_one`,
   `structural_stability_sff_ramp`, and `pertSymbol_single_truncation_err`.
2. Explicit dual-unitary and chaotic minimal-model Floquet gates (`n = 2, t = 2, τ = 1, ℓ = 1`)
   jointly witnessing `sffTransferMatrix_dualUnitary_mulVec_unitDoubleMomentumState`,
   `sffTransferMatrix_dualUnitary_adj_mulVec_unitDoubleMomentumState`,
   `perturbation_resolvent_shift_decay`, `minimalGate_chaotic_folded_decay`, and
   `minimalGate_pi_div_four_folded_growth`.
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex MeasureTheory
open scoped Kronecker

private noncomputable def jwT0 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 : ℂ), 0, 0; 0, 35 / 72, 0; 0, 0, 1 / 4]
private noncomputable def jwTbar : Matrix (Fin 3) (Fin 3) ℂ := !![(0 : ℂ), 1, 0; -1, 0, 1; 0, 0, 0]
private def jwe0 : Fin 3 → ℂ := ![1, 0, 0]
private noncomputable def jwT : Matrix (Fin 3) (Fin 3) ℂ := jwT0 + ((1 / 12 : ℝ) : ℂ) • jwTbar
private noncomputable def jwG0 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(0 : ℂ), 0, 0; 0, 72 / 37, 0; 0, 0, 4 / 3]
private noncomputable def jwR0 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 : ℂ), 1, 2; -1 / 6, -6, -18; 0, 0, 53]
private noncomputable def jwR0inv : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(36 / 35 : ℂ), 6 / 35, 36 / 1855; -1 / 35, -6 / 35, -2 / 35; 0, 0, 1 / 53]
private noncomputable def jwd0 : Fin 3 → ℂ := ![71 / 72, 1 / 2, 1 / 4]

private lemma exp_three_quarters_gt : (72 / 37 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (19 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hpow : (72 / 37 : ℝ) ^ 4 < Real.exp (3 / 4 : ℝ) ^ 4 := by
    have h4 : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    have hnum : (72 / 37 : ℝ) ^ 4 < 19 := by norm_num
    linarith
  by_contra hlt
  push Not at hlt
  have hle : Real.exp (3 / 4 : ℝ) ^ 4 ≤ (72 / 37 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hlt.le 4
  linarith

private lemma exp_one_gt_ratio : (72 / 37 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma jwe0_norm : star jwe0 ⬝ᵥ jwe0 = 1 := by
  simp [jwe0, dotProduct, Fin.sum_univ_three]

private lemma jwT0R : jwT0 *ᵥ jwe0 = jwe0 := by
  ext i; fin_cases i <;> simp [jwT0, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma jwT0L : star jwe0 ᵥ* jwT0 = star jwe0 := by
  ext i; fin_cases i <;> simp [jwT0, jwe0, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma jwTbar_eq : pertBarTransfer jwT jwT0 ((1 / 12 : ℝ) : ℂ) = jwTbar := by
  ext i j
  simp [jwT]

private lemma jwQ_eq : compProj jwe0 = !![(0 : ℂ), 0, 0; 0, 1, 0; 0, 0, 1] := by
  rw [compProj_def, eigenProj_def]
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [jwe0, Pi.star_apply]

private lemma jwResolvent_unit_and_eq :
    IsUnit (1 - compProj jwe0 * jwT0 * compProj jwe0) ∧
      projectedResolvent jwT0 jwe0 = jwG0 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 0, 0; 0, 37 / 72, 0; 0, 0, 3 / 4]
  let Ainv : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 0, 0; 0, 72 / 37, 0; 0, 0, 4 / 3]
  have hA_eq : 1 - compProj jwe0 * jwT0 * compProj jwe0 = A := by
    rw [jwQ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jwT0, A] <;> norm_num
  have hAAinv : A * Ainv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hAinvA : Ainv * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hinv_eq : (1 - compProj jwe0 * jwT0 * compProj jwe0)⁻¹ = Ainv := by
    rw [hA_eq]; exact Matrix.inv_eq_right_inv hAAinv
  refine ⟨hA_eq ▸ ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩, ?_⟩
  rw [projectedResolvent_def, hinv_eq, jwQ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ainv, jwG0, Matrix.mul_apply, Fin.sum_univ_three]

private lemma jwG0_pow {k : ℕ} (hk : 1 ≤ k) :
    jwG0 ^ k = !![(0 : ℂ), 0, 0; 0, (72 / 37 : ℂ) ^ k, 0; 0, 0, (4 / 3 : ℂ) ^ k] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d with
  | zero => simp [jwG0]
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, pow_succ, ih (by omega)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jwG0, Matrix.mul_apply, Fin.sum_univ_three, pow_succ]

private lemma jwTbar_G0_pow {k : ℕ} (hk : 1 ≤ k) {v : Fin 3 → ℂ} (hv2 : v 2 = 0) :
    jwTbar *ᵥ (jwG0 ^ k *ᵥ v) = ![(72 / 37 : ℂ) ^ k * v 1, 0, 0] := by
  rw [jwG0_pow hk]
  ext i
  fin_cases i <;> simp [jwTbar, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv2]

private lemma jw_symbolVec_inv (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) :
    (symbolVec jwTbar jwG0 jwe0 ks) 2 = 0 ∧
      (ks ≠ [] → (symbolVec jwTbar jwG0 jwe0 ks) 1 = 0) := by
  induction ks with
  | nil =>
    rw [symbolVec_nil]
    refine ⟨?_, fun h ↦ absurd rfl h⟩
    simp [jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | cons k rest ih =>
    have hk1 : 1 ≤ k := hks k (by simp)
    have hrest := ih fun j hj ↦ hks j (by simp [hj])
    rw [symbolVec_cons, jwTbar_G0_pow hk1 hrest.1]
    exact ⟨by simp, fun _ ↦ by simp⟩

private lemma jw_decay_bound :
    PertSymbolDecayBound jwTbar jwG0 jwe0 1 (1 / 4 : ℝ) 0 0 1 := by
  have hnil : pertSymbol jwTbar jwG0 jwe0 [] = 0 := by
    rw [pertSymbol_nil]
    simp [jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsing : ∀ k : ℕ, 1 ≤ k → pertSymbol jwTbar jwG0 jwe0 [k] = -((72 / 37 : ℂ) ^ k) :=
    fun k hk ↦ by
      rw [pertSymbol_cons, symbolVec_nil]
      have hTe0 : (jwTbar *ᵥ jwe0) 2 = 0 := by
        simp [jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hTe0_1 : (jwTbar *ᵥ jwe0) 1 = -1 := by
        simp [jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [jwTbar_G0_pow hk hTe0, hTe0_1]
      simp [jwe0, dotProduct, Fin.sum_univ_three]
  rw [pertSymbolDecayBound_def]
  refine ⟨?_, fun ks hne hpos ↦ ?_⟩
  · rw [hnil, norm_zero]
    exact (Real.exp_pos _).le
  · cases ks with
    | nil => contradiction
    | cons k₁ rest =>
      cases rest with
      | nil =>
        have hk1 : 1 ≤ k₁ := hpos k₁ (by simp)
        rw [hsing k₁ hk1, norm_neg, norm_pow,
          show ‖(72 / 37 : ℂ)‖ = (72 / 37 : ℝ) by norm_num]
        simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
          add_zero, sub_zero, mul_one, zero_mul, Real.exp_zero]
        have hexp_split : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 * (k₁ : ℝ)) =
            Real.exp (3 / 4 : ℝ) * (Real.exp 1) ^ (k₁ - 1) := by
          rw [one_mul, ← Real.exp_nat_mul, mul_one, ← Real.exp_add, Nat.cast_sub hk1,
            Nat.cast_one]
          rw [← Real.exp_add]
          congr 1; ring
        rw [hexp_split]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [show m + 1 - 1 = m by omega, pow_succ']
        exact mul_le_mul exp_three_quarters_gt
          (pow_le_pow_left₀ (by norm_num) exp_one_gt_ratio m) (by positivity)
          (Real.exp_pos _).le
      | cons k₂ tail =>
        have hinv := jw_symbolVec_inv (k₂ :: tail) fun j hj ↦ hpos j (by simp [hj])
        have hzero : pertSymbol jwTbar jwG0 jwe0 (k₁ :: k₂ :: tail) = 0 := by
          rw [pertSymbol_cons, jwTbar_G0_pow (hpos k₁ (by simp)) hinv.1,
            hinv.2 (List.cons_ne_nil _ _), mul_zero]
          simp [jwe0, dotProduct, Fin.sum_univ_three]
        rw [hzero, norm_zero]
        positivity

private lemma jw_vec_form {n : ℕ} (hn : 1 ≤ n) :
    pertVec jwTbar jwG0 jwe0 n = pertVal jwTbar jwG0 jwe0 (n + 1) • (![0, 1, 0] : Fin 3 → ℂ) := by
  have hG_row0 : ∀ v : Fin 3 → ℂ, (jwG0 *ᵥ v) 0 = 0 := fun v ↦ by
    simp [jwG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hG_row2 : ∀ v : Fin 3 → ℂ, (jwG0 *ᵥ v) 2 = (4 / 3 : ℂ) * v 2 := fun v ↦ by
    simp [jwG0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h02 : ∀ m : ℕ, 1 ≤ m →
      pertVec jwTbar jwG0 jwe0 m 0 = 0 ∧ pertVec jwTbar jwG0 jwe0 m 2 = 0 := by
    intro m hm
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases m with _ | _ | d
      · omega
      · rw [pertVec_one]
        simp [jwG0, jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · have hc1 : pertVal jwTbar jwG0 jwe0 1 = 0 := by
          rw [pertVal_succ, pertVec_zero]
          simp [jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hT2 : ∀ i : Fin 3, jwTbar 2 i = 0 := fun i ↦ by fin_cases i <;> rfl
        have hterm02 : ∀ k ∈ Finset.Icc 1 (d + 1),
            (jwG0 *ᵥ (pertK jwTbar jwG0 jwe0 k *ᵥ pertVec jwTbar jwG0 jwe0 (d + 2 - k))) 0 = 0 ∧
              (jwG0 *ᵥ (pertK jwTbar jwG0 jwe0 k *ᵥ pertVec jwTbar jwG0 jwe0 (d + 2 - k))) 2 =
                0 := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hsub := ih (d + 2 - k) (by omega) (by omega)
          by_cases hk1 : k = 1
          · subst hk1
            have hT0 : (jwTbar *ᵥ pertVec jwTbar jwG0 jwe0 (d + 1)) 2 = 0 := by
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hT2 0, hT2 1, hT2 2]
            rw [show d + 2 - 1 = d + 1 by omega, pertK_one, hc1, zero_smul, sub_zero]
            exact ⟨hG_row0 _, by rw [hG_row2, hT0, mul_zero]⟩
          · rw [pertK_of_ne_one _ _ _ hk1, Matrix.neg_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul]
            exact ⟨by rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hG_row0, mul_zero, neg_zero],
              by rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hG_row2, hsub.2, mul_zero,
                mul_zero, neg_zero]⟩
        rw [pertVec_add_two]
        simp only [Finset.sum_apply]
        exact ⟨Finset.sum_eq_zero fun k hk ↦ (hterm02 k hk).1,
          Finset.sum_eq_zero fun k hk ↦ (hterm02 k hk).2⟩
  have hval : pertVal jwTbar jwG0 jwe0 (n + 1) = pertVec jwTbar jwG0 jwe0 n 1 := by
    rw [pertVal_succ]
    simp [jwTbar, jwe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hval]
  ext i
  fin_cases i
  · simp [(h02 n hn).1]
  · simp
  · simp [(h02 n hn).2]

private lemma jw_R0_mul : jwR0 * jwR0inv = 1 ∧ jwR0inv * jwR0 = 1 := by
  refine ⟨?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [jwR0, jwR0inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)

private lemma jw_sim0 : jwT = jwR0 * Matrix.diagonal jwd0 * jwR0inv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jwT, jwT0, jwTbar, jwR0, jwR0inv, jwd0, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three] <;> norm_num

/-- Joint non-vacuity witness for `structural_stability_sff_ramp`,
`leadingEigenvalue_exp_close_to_one`, `pertSeries_isEigenvector`, and
`pertSymbol_single_truncation_err` on a non-commuting `3 × 3` transfer-matrix family
`T = T₀ + (1 / 12) • Tbar` with distinct eigenvalues `{71 / 72, 1 / 2, 1 / 4}`. -/
theorem joint_witness_structuralStability_ramp :
    let T₀ : Matrix (Fin 3) (Fin 3) ℂ := !![(1 : ℂ), 0, 0; 0, 35 / 72, 0; 0, 0, 1 / 4]
    let Tbar : Matrix (Fin 3) (Fin 3) ℂ := !![(0 : ℂ), 1, 0; -1, 0, 1; 0, 0, 0]
    let ε : ℝ := 1 / 12
    let T : Matrix (Fin 3) (Fin 3) ℂ := T₀ + (ε : ℂ) • Tbar
    let e₀ : Fin 3 → ℂ := ![1, 0, 0]
    let G := projectedResolvent T₀ e₀
    let δ : ℝ := (Real.exp (-1 + (1 / 4 : ℝ) * 0) / 2) * Real.exp (-(1 / 4 : ℝ) * 1)
    let rVec : Fin 2 → (Fin 3 → ℂ) := ![![0, 1, 0], ![0, 0, 1]]
    let μ : Fin 2 → ℂ := ![35 / 72, 1 / 4]
    (T *ᵥ pertEigenvectorSeries Tbar G e₀ ε =
        (71 / 72 : ℂ) • pertEigenvectorSeries Tbar G e₀ ε) ∧
      (star e₀ ⬝ᵥ pertEigenvectorSeries Tbar G e₀ ε = 1) ∧
      (pertEigenvalueSeries Tbar G e₀ ε = 71 / 72) ∧
      (∀ L : ℕ, ‖(T ^ L).trace - 1‖ ≤
        (3 : ℝ) * (1 / 2 : ℝ) ^ L + (L : ℝ) * δ * Real.exp ((L : ℝ) * δ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖pertSymbol Tbar G e₀ [n] -
          (((1 - μ 0)⁻¹ ^ n) * (rVec 0 ⬝ᵥ rVec 0)⁻¹ *
            (star e₀ ⬝ᵥ (Tbar *ᵥ rVec 0)) * (rVec 0 ⬝ᵥ (Tbar *ᵥ e₀)))‖ ≤
          ‖(rVec 1 ⬝ᵥ rVec 1)⁻¹ * (star e₀ ⬝ᵥ (Tbar *ᵥ rVec 1)) *
            (rVec 1 ⬝ᵥ (Tbar *ᵥ e₀))‖ * ((3 / 4 : ℝ)⁻¹) ^ n) := by
  intro T₀ Tbar ε T e₀ G δ rVec μ
  have hT₀_eq : T₀ = jwT0 := rfl
  have hTbar_eq : Tbar = jwTbar := rfl
  have hT_eq : T = jwT := rfl
  have he₀_eq : e₀ = jwe0 := rfl
  have hε_eq : (ε : ℂ) = ((1 / 12 : ℝ) : ℂ) := rfl
  have hunit : IsUnit (1 - compProj e₀ * T₀ * compProj e₀) := by
    rw [hT₀_eq, he₀_eq]; exact jwResolvent_unit_and_eq.1
  have hG_eq : G = jwG0 := by
    dsimp [G]; rw [hT₀_eq, he₀_eq]; exact jwResolvent_unit_and_eq.2
  have hdecay : PertSymbolDecayBound (pertBarTransfer T T₀ ε) G e₀ 1 (1 / 4 : ℝ) 0 0 1 := by
    rw [hT_eq, hT₀_eq, hε_eq, hG_eq, he₀_eq, jwTbar_eq]
    exact jw_decay_bound
  have hε0 : (0 : ℝ) ≤ ε := by dsimp [ε]; norm_num
  have hε_le : ε ≤ Real.exp (-(1 + 0 : ℝ)) / 4 := by
    dsimp [ε]
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    rw [add_zero, Real.exp_neg]
    calc (1 / 12 : ℝ) ≤ (2.72 : ℝ)⁻¹ / 4 := by norm_num
      _ ≤ (Real.exp 1)⁻¹ / 4 := by gcongr
  have ⟨hsum_c, hexp_bd⟩ := pertSeries_exp_decay hε0 le_rfl hε_le (by norm_num) le_rfl
    (by norm_num) hdecay
  change Summable (fun n : ℕ ↦ ‖(ε : ℂ) ^ (n + 1) * pertVal (pertBarTransfer T T₀ ε) G e₀
      (n + 1)‖) at hsum_c
  rw [hT_eq, hT₀_eq, hε_eq, jwTbar_eq, hG_eq, he₀_eq] at hsum_c hexp_bd
  let u₁ : Fin 3 → ℂ := ![0, 1, 0]
  have hsum_w : Summable fun n : ℕ ↦ ‖(ε : ℂ) ^ n • pertVec jwTbar jwG0 jwe0 n‖ := by
    rw [← summable_nat_add_iff 1]
    have hshift : Summable fun n : ℕ ↦ ‖(ε : ℂ) ^ (n + 2) * pertVal jwTbar jwG0 jwe0 (n + 2)‖ :=
      (summable_nat_add_iff 1).mpr hsum_c
    have hε_ne : ε ≠ 0 := by dsimp [ε]; norm_num
    have hle : ∀ n : ℕ,
        ‖(ε : ℂ) ^ (n + 1) • pertVec jwTbar jwG0 jwe0 (n + 1)‖ =
          ε⁻¹ * ‖(ε : ℂ) ^ (n + 2) * pertVal jwTbar jwG0 jwe0 (n + 2)‖ := fun n ↦ by
      rw [jw_vec_form (by omega : 1 ≤ n + 1), smul_smul, norm_smul,
        show ‖u₁‖ = 1 by
          apply le_antisymm
          · rw [pi_norm_le_iff_of_nonneg (by positivity)]
            intro i; fin_cases i <;> simp [u₁]
          · simpa [u₁] using norm_le_pi_norm u₁ 1,
        mul_one, show n + 1 + 1 = n + 2 by omega, pow_succ' (ε : ℂ) (n + 1), norm_mul,
        norm_mul, norm_mul, show ‖(ε : ℂ)‖ = ε by simp [ε]]
      field_simp [hε_ne]
    simp_rw [hle]
    exact hshift.mul_left _
  have hseries := pertSeries_isEigenvector
    (T₀ := T₀) (Tbar := Tbar) (G := G) (e₀ := e₀) (x := (ε : ℂ))
    (by rw [he₀_eq]; exact jwe0_norm)
    (by rw [hT₀_eq, he₀_eq]; exact jwT0R)
    (one_sub_mul_projectedResolvent
      (by rw [he₀_eq]; exact jwe0_norm)
      (by rw [hT₀_eq, he₀_eq]; exact jwT0R)
      (by rw [hT₀_eq, he₀_eq]; exact jwT0L) hunit)
    (star_vecMul_projectedResolvent (by rw [he₀_eq]; exact jwe0_norm))
    (by rw [hTbar_eq, hG_eq, he₀_eq, hε_eq]; exact (summable_nat_add_iff 1).mp hsum_c)
    (by rw [hTbar_eq, hG_eq, he₀_eq]; exact hsum_w)
  change T *ᵥ pertEigenvectorSeries Tbar G e₀ ε =
      pertEigenvalueSeries Tbar G e₀ ε • pertEigenvectorSeries Tbar G e₀ ε ∧
    star e₀ ⬝ᵥ pertEigenvectorSeries Tbar G e₀ ε = 1 at hseries
  have hlam_eq : pertEigenvalueSeries Tbar G e₀ ε = 71 / 72 := by
    let v := pertEigenvectorSeries Tbar G e₀ ε
    let lam := pertEigenvalueSeries Tbar G e₀ ε
    have hv_ne : v ≠ 0 := fun hv ↦ by
      have hdot := hseries.2
      simp [v, hv] at hdot
    let y : Fin 3 → ℂ := jwR0inv *ᵥ v
    have hy_ne : y ≠ 0 := fun hy ↦ hv_ne <| by
      calc v = (jwR0 * jwR0inv) *ᵥ v := by rw [jw_R0_mul.1, Matrix.one_mulVec]
        _ = jwR0 *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy, Matrix.mulVec_zero]
    have hy_eig : Matrix.diagonal jwd0 *ᵥ y = lam • y := by
      have hT_v : T *ᵥ v = lam • v := hseries.1
      have hmul : jwR0inv *ᵥ (T *ᵥ v) = lam • y := by
        rw [hT_v, Matrix.mulVec_smul]
      rw [show T = jwR0 * Matrix.diagonal jwd0 * jwR0inv from hT_eq.trans jw_sim0,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc jwR0inv jwR0, jw_R0_mul.2,
        Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
      exact hmul
    have hk_ex : ∃ k : Fin 3, y k ≠ 0 := by
      by_contra hall; push Not at hall; exact hy_ne (funext hall)
    rcases hk_ex with ⟨k, hk⟩
    have hdk : jwd0 k = lam := by
      have hk_eq := congrFun hy_eig k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk_eq
      exact mul_right_cancel₀ hk (by linear_combination hk_eq)
    have hclose : ‖lam - 1‖ < 1 / 4 := by
      have hbd : ‖lam - 1‖ ≤
          (Real.exp (-1 + (1 / 4 : ℝ) * 0) / 2) * Real.exp (-(1 / 4 : ℝ) * 1) := by
        simpa [lam, hTbar_eq, hG_eq, he₀_eq, hε_eq] using hexp_bd
      have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
        rw [Real.exp_neg]
        have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; exact hgt)
      have he2 : Real.exp (-(1 / 4 : ℝ) * 1) ≤ 1 := by
        rw [Real.exp_le_one_iff]; norm_num
      have hmul1 : Real.exp (-1 + (1 / 4 : ℝ) * 0) / 2 < 1 / 4 := by
        rw [mul_zero, add_zero]; linarith
      nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * 1)]
    fin_cases k
    · exact hdk.symm
    · exfalso
      change jwd0 1 = lam at hdk
      have h12 : ‖jwd0 1 - 1‖ = (1 / 2 : ℝ) := by simp [jwd0]; norm_num
      rw [← hdk, h12] at hclose
      norm_num at hclose
    · exfalso
      change jwd0 2 = lam at hdk
      have h14 : ‖jwd0 2 - 1‖ = (3 / 4 : ℝ) := by simp [jwd0]; norm_num
      rw [← hdk, h14] at hclose
      norm_num at hclose
  let e := Fintype.equivFin (Fin 3)
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ e
  let Runit : (Matrix (Fin (Fintype.card (Fin 3))) (Fin (Fintype.card (Fin 3))) ℂ)ˣ :=
    Units.map Φ.toRingHom.toMonoidHom ⟨jwR0, jwR0inv, jw_R0_mul.1, jw_R0_mul.2⟩
  let d' : Fin (Fintype.card (Fin 3)) → ℂ := jwd0 ∘ e.symm
  let slot : Fin 1 ↪ Fin (Fintype.card (Fin 3)) :=
    ⟨fun _ ↦ e 0, fun a b _ ↦ Subsingleton.elim a b⟩
  let branch0 : PerturbativeLeadingBranch T T₀ e₀ ε :=
    { c := pertVal jwTbar jwG0 jwe0
      w := pertVec jwTbar jwG0 jwe0
      hc0 := pertVal_zero jwTbar jwG0 jwe0
      hw0 := pertVec_zero jwTbar jwG0 jwe0
      horth := fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [← hG_eq, ← he₀_eq]
        exact star_e0_dotProduct_pertVec_succ
          (star_vecMul_projectedResolvent (by rw [he₀_eq]; exact jwe0_norm)) m
      hrec := fun n hn ↦ by
        have hTbar_pert : pertBarTransfer T T₀ (ε : ℂ) = jwTbar := by
          rw [hT_eq, hT₀_eq, hε_eq, jwTbar_eq]
        rw [hTbar_pert]
        have hrec0 := pertOrderRecurrence_resolvent
          (T₀ := T₀) (Tbar := jwTbar) (e₀ := e₀)
          (by rw [he₀_eq]; exact jwe0_norm)
          (by rw [hT₀_eq, he₀_eq]; exact jwT0R)
          (by rw [hT₀_eq, he₀_eq]; exact jwT0L) hunit hn
        rw [show projectedResolvent T₀ e₀ = jwG0 from hG_eq, he₀_eq] at hrec0
        exact hrec0
      hsum_c := by rw [hε_eq]; exact (summable_nat_add_iff 1).mp hsum_c
      hsum_w := hsum_w }
  have hre_diag : Φ (Matrix.diagonal jwd0) = Matrix.diagonal d' := by
    ext i j
    simp [Φ, d', Matrix.coe_reindexAlgEquiv, Matrix.diagonal_apply, e.symm.injective.eq_iff]
  have hasmp1 : NoLeadingEigenvalueCrossing 1 T (fun _ ↦ T) (fun _ ↦ T₀) (fun _ ↦ e₀)
      ε (1 / 2) :=
    { hr0 := by norm_num
      hr1 := by norm_num
      hunit := fun _ ↦ hunit
      branch := fun _ ↦ branch0
      R := Runit
      d := d'
      K := 0
      hK := fun i j hij ↦ by simp
      hsim := by
        change Matrix.reindex e e T = (Runit : Matrix (Fin (Fintype.card (Fin 3)))
            (Fin (Fintype.card (Fin 3))) ℂ) * (Matrix.diagonal d' + 0) * Runit.inv
        have hL : Matrix.reindex e e T = Φ T := rfl
        have hR : (Runit : Matrix (Fin (Fintype.card (Fin 3)))
            (Fin (Fintype.card (Fin 3))) ℂ) = Φ jwR0 := rfl
        have hRinv : Runit.inv = Φ jwR0inv := rfl
        rw [add_zero, hL, hR, hRinv, ← hre_diag, ← map_mul, ← map_mul, ← hT_eq.trans jw_sim0]
      htr := fun L ↦ by
        have hpow : T ^ L = jwR0 * (Matrix.diagonal jwd0) ^ L * jwR0inv := by
          rw [hT_eq]
          induction L with
          | zero => simp [jw_R0_mul.1]
          | succ L ih =>
            calc jwT ^ (L + 1) = jwT ^ L * jwT := pow_succ jwT L
              _ = (jwR0 * Matrix.diagonal jwd0 ^ L * jwR0inv) *
                    (jwR0 * Matrix.diagonal jwd0 * jwR0inv) := by rw [ih, ← jw_sim0]
              _ = jwR0 * (Matrix.diagonal jwd0 ^ L * (jwR0inv * jwR0) *
                    Matrix.diagonal jwd0) * jwR0inv := by
                  simp only [Matrix.mul_assoc]
              _ = jwR0 * Matrix.diagonal jwd0 ^ (L + 1) * jwR0inv := by
                  rw [jw_R0_mul.2, Matrix.mul_one, ← pow_succ]
        rw [hpow, Matrix.trace_mul_cycle, jw_R0_mul.2, Matrix.one_mul, Matrix.diagonal_pow,
          Matrix.trace_diagonal]
        exact (Equiv.sum_comp e.symm (fun i ↦ jwd0 i ^ L)).symm
      slot := slot
      hlead := fun ν ↦ by
        have hslot : slot ν = e 0 := rfl
        dsimp [d']
        rw [hslot, Equiv.symm_apply_apply]
        have hsum_val : Summable fun n : ℕ ↦ (ε : ℂ) ^ n * pertVal jwTbar jwG0 jwe0 n :=
          Summable.of_norm (by rw [hε_eq]; exact (summable_nat_add_iff 1).mp hsum_c)
        rw [← pertEigenvalueSeries_eq_tsum hsum_val, ← hTbar_eq, ← hG_eq, ← he₀_eq]
        exact hlam_eq.symm
      hsub := fun i hi ↦ by
        have hne : e.symm i ≠ 0 := fun h0 ↦ hi (Finset.mem_image.mpr
          ⟨0, Finset.mem_univ _, by simp [slot, ← h0]⟩)
        dsimp [d']
        rcases h_eq : e.symm i with ⟨n, hn⟩
        have h0' : (⟨n, hn⟩ : Fin 3) ≠ 0 := h_eq ▸ hne
        match n with
        | 0 => exact absurd rfl h0'
        | 1 =>
          have hj : jwd0 ⟨1, hn⟩ = (1 / 2 : ℂ) := rfl
          rw [hj]; norm_num
        | 2 =>
          have hj : jwd0 ⟨2, hn⟩ = (1 / 4 : ℂ) := rfl
          rw [hj]; norm_num }
  have hlead := leadingEigenvalue_exp_close_to_one 1 T (fun _ ↦ T) (fun _ ↦ T₀)
    (fun _ ↦ e₀) (fun _ ↦ by rw [he₀_eq]; exact jwe0_norm)
    (fun _ ↦ by rw [hT₀_eq, he₀_eq]; exact jwT0R)
    (fun _ ↦ by rw [hT₀_eq, he₀_eq]; exact jwT0L) hε0 hε_le
    (by norm_num) le_rfl (by norm_num) hasmp1 (fun _ ↦ hdecay) 0
  have hramp := fun L : ℕ ↦ structural_stability_sff_ramp 1 T (fun _ ↦ T) (fun _ ↦ T₀)
    (fun _ ↦ e₀) (fun _ ↦ by rw [he₀_eq]; exact jwe0_norm)
    (fun _ ↦ by rw [hT₀_eq, he₀_eq]; exact jwT0R)
    (fun _ ↦ by rw [hT₀_eq, he₀_eq]; exact jwT0L) hε0 hε_le
    (by norm_num) le_rfl (by norm_num) hasmp1 (fun _ ↦ hdecay) L
  let lVec : Fin 2 → (Fin 3 → ℂ) := rVec
  have hcomp : compProj e₀ = ∑ j : Fin 2, (lVec j ⬝ᵥ rVec j)⁻¹ •
      Matrix.vecMulVec (rVec j) (lVec j) := by
    rw [he₀_eq, jwQ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rVec, lVec, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three]
  have htrunc := fun (n : ℕ) (hn : 1 ≤ n) ↦
    pertSymbol_single_truncation_err T₀ Tbar e₀ rVec lVec μ
      (by rw [he₀_eq]; exact jwe0_norm)
      (by rw [hT₀_eq, he₀_eq]; exact jwT0R)
      (by rw [hT₀_eq, he₀_eq]; exact jwT0L)
      (fun j ↦ by
        dsimp only [T₀, rVec, μ]
        fin_cases j <;>
          (ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (fun j ↦ by
        dsimp only [T₀, lVec, rVec, μ]
        fin_cases j <;>
          (ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]))
      (fun j ↦ by fin_cases j <;> simp [μ]; norm_num)
      (fun j ↦ by fin_cases j <;> simp [lVec, rVec, dotProduct, Fin.sum_univ_three])
      (fun j k hjk ↦ by
        fin_cases j <;> fin_cases k <;>
          first | exact absurd rfl hjk | simp [lVec, rVec, dotProduct, Fin.sum_univ_three])
      hcomp 0 (by norm_num : (0 : ℝ) < 3 / 4)
      (fun j hj ↦ by
        fin_cases j
        · exact absurd rfl hj
        · simp [μ]; norm_num)
      hn
  refine ⟨?_, hseries.2, hlam_eq, fun L ↦ ?_, fun n hn ↦ ?_⟩
  · simpa [T, hlam_eq] using hseries.1
  · simpa [δ] using hramp L
  · have htr := htrunc n hn
    have her : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    simp only [her, Finset.sum_singleton] at htr
    simpa [lVec, mul_assoc] using htr

/-- Joint non-vacuity witness for dual-unitary fixed vectors, space-time folded resolvent
reduction, chaotic minimal-model decay, and `π / 4` localization breakdown (`n = 2, t = 2`) under a
nontrivial `Bool` single-qubit disorder measure. -/
theorem joint_witness_minimalModel_chaotic_and_folded :
    let V₀ := minimalGate 0 0
    let V := minimalGate 0.1 0.2
    let μ : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let u : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦ if b then 1 else pauliMat 0
    let v : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦ if b then pauliMat 2 else 1
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let uV : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun c ↦ if c = 0 then pauliMat 0 else pauliMat 1
    let vV : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ pauliMat 2
    let uW : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let vW : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun c ↦ if c = 0 then pauliMat 1 else pauliMat 2
    let U4 := minimalGate (Real.pi / 4) (Real.pi / 4)
    let Vchain : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun c ↦ if c.1 = 0 ∨ c.1 = 2 then V else V₀
    let Vcfg (cfg : Fin 3 → Bool × Bool × Bool × Bool) (c : Fin 3) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Vchain c * ((u (cfg c).1)ᵀ ⊗ₖ (u (cfg c).2.1)ᴴ)
    let Wcfg (cfg : Fin 3 → Bool × Bool × Bool × Bool) (c : Fin 3) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Vchain c * (conjMat (v (cfg c).2.2.1) ⊗ₖ v (cfg c).2.2.2)
    let Vω (ω : Bool × Bool × Bool × Bool) :
        Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ V * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ)
    let Wω (ω : Bool × Bool × Bool × Bool) :
        Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ V * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)
    let Bsum (n : ℕ) (hn : 0 < n) (Vs Ws : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
        ℂ :=
      (foldedTransferBZero n hn Vs Ws ^ 2).trace +
        ∑ k : Fin 1, (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) Vs Ws ^ 2).trace
    let D_rem : ℝ :=
      (2 : ℝ) ^ (-(2 * 2 : ℤ)) * ∑ k : Fin 1, (2 : ℝ) ^ (2 * Nat.gcd 2 (k.1 + 1))
    (sffTransferMatrix 2 V₀ V₀ μ u v *ᵥ unitDoubleMomentumState 2 1 =
        unitDoubleMomentumState 2 1) ∧
      ((sffTransferMatrix 2 V₀ V₀ μ u v)ᴴ *ᵥ unitDoubleMomentumState 2 1 =
        unitDoubleMomentumState 2 1) ∧
      (star (unitDoubleMomentumState 2 0) ⬝ᵥ unitDoubleMomentumState 2 1 = 0) ∧
      (0 ≤ D_rem ∧ D_rem ≤ (1 : ℝ) * (2 : ℝ) ^ (-(2 : ℤ)) ∧
        star (unitDoubleMomentumState 2 0) ⬝ᵥ
            ((pertBarTransfer (sffTransferMatrix 2 V V μ u v)
                (sffTransferMatrix 2 V₀ V₀ μ u v) (0.1 : ℂ) *
              sffTransferMatrix 2 V₀ V₀ μ u v ^ 1 *
              compProj (unitDoubleMomentumState 2 0) *
              pertBarTransfer (sffTransferMatrix 2 V V μ u v)
                (sffTransferMatrix 2 V₀ V₀ μ u v) (0.1 : ℂ)) *ᵥ
              unitDoubleMomentumState 2 0) =
          (((0.1 : ℂ) ^ 2)⁻¹ *
            (((∫ cfg : Fin 3 → Bool × Bool × Bool × Bool,
                Bsum 3 (by omega) (Vcfg cfg) (Wcfg cfg) ∂(Measure.pi fun _ ↦ μ4)) /
                (1 + (D_rem : ℂ))) -
              ((∫ ω : Bool × Bool × Bool × Bool, Bsum 1 (by omega) (Vω ω) (Wω ω) ∂μ4) /
                (1 + (D_rem : ℂ))) ^ 2))) ∧
      ((∃ (C₀ β₀ : ℝ), 0 ≤ C₀ ∧ 0 < β₀ ∧ ∀ t : ℕ,
          ‖(foldedTransferBZero 2 (by omega)
              (fun c ↦ V * (uV c ⊗ₖ vV c)) (fun c ↦ V * (uW c ⊗ₖ vW c)) ^ t).trace - 1‖ ≤
            C₀ * Real.exp (-β₀ * t)) ∧
        (∃ (Cτ βτ : ℝ), 0 ≤ Cτ ∧ 0 < βτ ∧ ∀ t : ℕ,
          ‖(foldedTransferBTau 2 1 (by omega) (by omega)
              (fun c ↦ V * (uV c ⊗ₖ vV c)) (fun c ↦ V * (uW c ⊗ₖ vW c)) ^ t).trace‖ ≤
            Cτ * Real.exp (-βτ * t))) ∧
      (SatisfiesLeftCondition U4 ∧ SatisfiesRightCondition U4 ∧
        ((foldedTransferBZero 2 (by omega) (fun _ ↦ U4) (fun _ ↦ U4)) ^ 1).trace = 64) := by
  intro V₀ V μ u v μ4 uV vV uW vW U4 Vchain Vcfg Wcfg Vω Wω Bsum D_rem
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hV₀ : IsDualUnitary V₀ := minimalGate_zero_isDualUnitary
  have hu_m : Measurable u := Measurable.of_discrete
  have hv_m : Measurable v := Measurable.of_discrete
  have hu : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦ by
    cases ω <;> simp [u, pauliMat_mem_unitaryGroup 0]
  have hv : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦ by
    cases ω <;> simp [v, pauliMat_mem_unitaryGroup 2]
  have huV : ∀ c, uV c ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun c ↦ by
    dsimp [uV]; split_ifs <;> exact pauliMat_mem_unitaryGroup _
  have hvV : ∀ c, vV c ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ pauliMat_mem_unitaryGroup 2
  have huW : ∀ c, uW c ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ Submonoid.one_mem _
  have hvW : ∀ c, vW c ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun c ↦ by
    dsimp [vW]; split_ifs <;> exact pauliMat_mem_unitaryGroup _
  have h1 : Real.cos (2 * 0.1) ≠ 0 := ne_of_gt <| Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have h2 : Real.cos (2 * 0.2) ≠ 0 := ne_of_gt <| Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hR := sffTransferMatrix_dualUnitary_mulVec_unitDoubleMomentumState 2 hV₀ hV₀
    μ u v hu_m hv_m hu hv 1
  have hL := sffTransferMatrix_dualUnitary_adj_mulVec_unitDoubleMomentumState 2 hV₀ hV₀
    μ u v hu_m hv_m hu hv 1
  have horth : star (unitDoubleMomentumState 2 0) ⬝ᵥ unitDoubleMomentumState 2 1 = 0 :=
    (star_unitDoubleMomentumState_dotProduct 2 0 1).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide))
  have hres := perturbation_resolvent_shift_decay 2 1 V₀ V₀ V V hV₀ hV₀
    μ u v hu_m hv_m hu hv (ε := (0.1 : ℂ)) (by norm_num)
  have hdecay := minimalGate_chaotic_folded_decay 2 1 (by omega) (by omega) h1 h2
    uV vV uW vW huV hvV huW hvW
  have hgrowth := minimalGate_pi_div_four_folded_growth 2 (by omega) 1
  refine ⟨hR, hL, horth, ⟨hres.1, ?_, ?_⟩, hdecay, hgrowth.1, hgrowth.2.1, ?_⟩
  · simpa [D_rem] using hres.2.1
  · simpa [Vchain, Vcfg, Wcfg, Vω, Wω, Bsum, D_rem, μ4] using hres.2.2
  · exact hgrowth.2.2.2.trans (by norm_num)

end Papers.arxiv_2402_19096
