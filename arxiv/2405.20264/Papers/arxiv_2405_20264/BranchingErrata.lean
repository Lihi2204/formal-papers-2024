module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.BranchingThreshold

import Mathlib.Tactic.FinCases

/-!
# MBPA Errata Witnesses (`arXiv:2405.20264v2`, Section 2.5)

This module formalizes concrete counterexample witnesses for the literal source typos in
Section 2.5 (`main.tex:467, 486, 500`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. `literalLambda_ne_trueLambda_witness`: `β_{pqv}` vs `β_{qpv}` index swap in `Λ_{pv}`
   (`main.tex:467`).
2. `not_literal_th3_strict_lt_one_witness`: failure of strict `0 < z < 1` in Theorem 3
   (`main.tex:486`) when a subcritical pathogen coexists with a supercritical pathogen.
3. `not_literal_th3_unique_witness`: multiple fixed points in `[0, 1]^{2PV} \ {1}` in Theorem 3
   (`main.tex:486, 500`) when species decouple.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open scoped Matrix

public section

/-! ### 1. Errata Witnesses (`main.tex:467, 486`) -/

section ErrataWitnesses

/-- Erratum witness for `Λ_{pv}` at `main.tex:467`: when `P = 2`, `V = 1`, and `β_{010} ≠ β_{100}`,
the literal `Λ_{00}` using `β_{0q0}` differs from `trueLambda` using `β_{q00}`, and
`literalBpaPGF p 1 ≠ 1` (so `literalBpaPGF` is not even a normalized p.g.f.). -/
theorem literalLambda_ne_trueLambda_witness :
    ∃ p : ModelParams (Fin 2) (Fin 1),
      p.β 0 1 0 ≠ p.β 1 0 0 ∧
      literalLambda p 0 0 ≠ trueLambda p 0 0 ∧
      literalBpaPGF p 1 (Sum.inr (0, 0)) ≠ 1 := by
  let p : ModelParams (Fin 2) (Fin 1) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1
      β := fun q r _ ↦ if q = 0 ∧ r = 1 then 1 else 0
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one, hε := fun _ _ ↦ zero_lt_one
      hγ := fun _ _ ↦ zero_lt_one, hβ := fun _ _ _ ↦ by split_ifs <;> norm_num }
  refine ⟨p, ?_, ?_, ?_⟩
  · simp [p]
  · simp [literalLambda_def, trueLambda_apply, S0_apply, p]
  · simp only [literalBpaPGF_def, Pi.one_apply, mul_one]
    simp [literalLambda_def, S0_apply, p]; norm_num

/-- Erratum witness 1 for Theorem 3 (`th:exists-q-multi-pv`, `main.tex:486`): with `P = 1`, `V = 2`,
`R_0^0 > 1`, and `R_0^1 ≤ 1`, we have `R_0 > 1`, yet NO fixed point `z` of `bpaPGF p` satisfies
componentwise `0 < z < 1` (since `z = 1` on the subcritical pathogen block `v = 1`). -/
theorem not_literal_th3_strict_lt_one_witness :
    ∃ p : ModelParams (Fin 1) (Fin 2),
      1 < R0v p 0 ∧ R0v p 1 ≤ 1 ∧ 1 < R0 p ∧
      ¬ ∃ z : InfIdx (Fin 1) (Fin 2) → ℝ,
        bpaPGF p z = z ∧ ∀ idx, 0 < z idx ∧ z idx < 1 := by
  let p : ModelParams (Fin 1) (Fin 2) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1
      β := fun _ _ v ↦ if v = 0 then 8 else 0
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one, hε := fun _ _ ↦ zero_lt_one
      hγ := fun _ _ ↦ zero_lt_one, hβ := fun _ _ _ ↦ by split_ifs <;> norm_num }
  have hR0v0 : R0v p 0 = 2 := by
    have hmul : BvMatrix p 0 *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ ↦ 1) := by
      ext q; fin_cases q
      simp [Matrix.mulVec, dotProduct, BvMatrix_apply, S0_apply, p]; norm_num
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (BvMatrix_nonneg p 0) (fun _ ↦ zero_lt_one) hmul
    rw [R0v_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (by norm_num)]
  have hR0v1 : R0v p 1 = 0 := by
    have hmul : BvMatrix p 1 *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = (0 : ℝ) • (fun _ ↦ 1) := by
      ext q; fin_cases q
      simp [Matrix.mulVec, dotProduct, BvMatrix_apply, S0_apply, p]
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (BvMatrix_nonneg p 1) (fun _ ↦ zero_lt_one) hmul
    rw [R0v_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal le_rfl]
  have hR0 : R0 p = 2 := by
    rw [R0_eq_sup_R0v]
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦
      (show ∀ v : Fin 2, R0v p v ≤ 2 from
        Fin.forall_fin_two.mpr ⟨hR0v0.le, by linarith [hR0v1]⟩) v) ?_
    exact (by linarith [hR0v0] : (2 : ℝ) ≤ R0v p 0).trans
      (Finset.le_sup' (f := R0v p) (Finset.mem_univ 0))
  refine ⟨p, by linarith, by linarith, by linarith, ?_⟩
  rintro ⟨z, hz_fix, hz_bounds⟩
  have hz_mem : z ∈ Set.Icc (0 : InfIdx (Fin 1) (Fin 2) → ℝ) 1 :=
    ⟨fun idx ↦ (hz_bounds idx).1.le, fun idx ↦ (hz_bounds idx).2.le⟩
  have hz1 := bpaPGF_fixedPt_eq_one_of_R0v_le_one p 1 (by linarith) hz_mem hz_fix 0
  linarith [(hz_bounds (Sum.inl (0, 1))).2, hz1.1]

/-- Erratum witness 2 for Theorem 3 (`th:exists-q-multi-pv`, `main.tex:486, 500`): with `P = 2`,
`V = 1`, decoupled species, and `R_{00}^0 > 1`, `R_{01}^0 > 1`, we have `R_0 > 1`, yet `bpaPGF p`
has at least three distinct fixed points `z₀, z₁, z₂ ∈ [0, 1]^4 \ {1}` (two of which have `1` on
one species block). -/
theorem not_literal_th3_unique_witness :
    ∃ (p : ModelParams (Fin 2) (Fin 1)) (z₀ z₁ z₂ : InfIdx (Fin 2) (Fin 1) → ℝ),
      1 < R0 p ∧ 1 < R0pv p 0 0 ∧ 1 < R0pv p 1 0 ∧
      z₀ ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 ∧
      z₁ ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 ∧
      z₂ ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 ∧
      z₀ ≠ 1 ∧ z₁ ≠ 1 ∧ z₂ ≠ 1 ∧
      z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ ∧
      bpaPGF p z₀ = z₀ ∧ bpaPGF p z₁ = z₁ ∧ bpaPGF p z₂ = z₂ ∧
      (∀ idx, 0 < z₀ idx ∧ z₀ idx < 1) := by
  let p : ModelParams (Fin 2) (Fin 1) :=
    { b := fun _ ↦ 1, d := fun _ ↦ 1, ε := fun _ _ ↦ 1, γ := fun _ _ ↦ 1
      β := fun q r _ ↦ if q = r then 8 else 0
      hb := fun _ ↦ zero_lt_one, hd := fun _ ↦ zero_lt_one, hε := fun _ _ ↦ zero_lt_one
      hγ := fun _ _ ↦ zero_lt_one, hβ := fun _ _ _ ↦ by split_ifs <;> norm_num }
  have hR0v0 : R0v p 0 = 2 := by
    have hmul : BvMatrix p 0 *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ ↦ 1) := by
      ext q; fin_cases q <;>
        simp [Matrix.mulVec, dotProduct, BvMatrix_apply, S0_apply, p] <;> norm_num
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul
      (BvMatrix_nonneg p 0) (fun _ ↦ zero_lt_one) hmul
    rw [R0v_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal (by norm_num)]
  have hR0 : R0 p = 2 := by
    rw [R0_eq_sup_R0v]
    refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ by fin_cases v; exact hR0v0.le) ?_
    exact hR0v0.symm.le.trans (Finset.le_sup' (f := R0v p) (Finset.mem_univ 0))
  have hR00 : R0pv p 0 0 = 2 := by simp [S0_apply, p]; norm_num
  have hR01 : R0pv p 1 0 = 2 := by simp [S0_apply, p]; norm_num
  let z₀ : InfIdx (Fin 2) (Fin 1) → ℝ
    | Sum.inl _ => 3 / 4
    | Sum.inr _ => 1 / 2
  let z₁ : InfIdx (Fin 2) (Fin 1) → ℝ
    | Sum.inl (0, _) => 3 / 4 | Sum.inl (1, _) => 1
    | Sum.inr (0, _) => 1 / 2 | Sum.inr (1, _) => 1
  let z₂ : InfIdx (Fin 2) (Fin 1) → ℝ
    | Sum.inl (0, _) => 1     | Sum.inl (1, _) => 3 / 4
    | Sum.inr (0, _) => 1     | Sum.inr (1, _) => 1 / 2
  have hz₀_mem : z₀ ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 := by
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;>
      rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;> norm_num [z₀]
  have hz₁_mem : z₁ ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 := by
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;>
      rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;> norm_num [z₁]
  have hz₂_mem : z₂ ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 := by
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;>
      rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;> norm_num [z₂]
  have hz₀_fix : bpaPGF p z₀ = z₀ := by
    funext idx; rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;>
      simp [bpaPGF_apply_inl, bpaPGF_apply_inr, trueLambda_apply, S0_apply, p, z₀] <;> norm_num
  have hz₁_fix : bpaPGF p z₁ = z₁ := by
    funext idx; rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;>
      simp [bpaPGF_apply_inl, bpaPGF_apply_inr, trueLambda_apply, S0_apply, p, z₁] <;> norm_num
  have hz₂_fix : bpaPGF p z₂ = z₂ := by
    funext idx; rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;>
      simp [bpaPGF_apply_inl, bpaPGF_apply_inr, trueLambda_apply, S0_apply, p, z₂] <;> norm_num
  refine ⟨p, z₀, z₁, z₂, by linarith, by linarith, by linarith,
    hz₀_mem, hz₁_mem, hz₂_mem, ?_, ?_, ?_, ?_, ?_, ?_, hz₀_fix, hz₁_fix, hz₂_fix, ?_⟩
  · intro h; have h0 := congrFun h (Sum.inr (0, 0)); norm_num [z₀] at h0
  · intro h; have h0 := congrFun h (Sum.inr (0, 0)); norm_num [z₁] at h0
  · intro h; have h0 := congrFun h (Sum.inr (1, 0)); norm_num [z₂] at h0
  · intro h; have h0 := congrFun h (Sum.inr (1, 0)); norm_num [z₀, z₁] at h0
  · intro h; have h0 := congrFun h (Sum.inr (0, 0)); norm_num [z₀, z₂] at h0
  · intro h; have h0 := congrFun h (Sum.inr (0, 0)); norm_num [z₁, z₂] at h0
  · intro idx; rcases idx with ⟨q, v⟩ | ⟨q, v⟩ <;> fin_cases q <;> fin_cases v <;> norm_num [z₀]

end ErrataWitnesses

end

end Papers.arxiv_2405_20264
