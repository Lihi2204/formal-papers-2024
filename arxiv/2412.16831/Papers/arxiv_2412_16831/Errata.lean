module

public import Papers.arxiv_2412_16831.MainTheorem
public import Papers.arxiv_2412_16831.Witness

/-!
# Reaction-Diffusion Pulse Persistence: Witness Instantiation and Quantifier Counterexample

This module provides concrete dimension-2 and dimension-3 instantiations of the repaired pulse
persistence theorem and formalizes the quantifier-dependence counterexample for Theorem 1.4 of
Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in dimensions two
and three* (`arXiv:2412.16831`).

In Section 1 (`main.tex:244-248`), Theorem 1.4 is phrased with uncoupled thresholds
`0 < ρ < ρ*` and `0 < ε < ε*` for certain `ρ* > 0` and `ε* > 0`. However, as observed in
Section 2 (`main.tex:338-341`), the self-map estimate on `B_ρ` requires
`‖L₀⁻¹‖ ε ‖σ₁‖_{∞} ‖w₀‖_{H²} ≤ ρ`, so the admissible upper threshold for `ε` necessarily depends
on `ρ`. We prove in full generality (`not_exists_uncoupled_mapsTo` and
`not_exists_uncoupled_theorem14`) that whenever Assumptions 1.1, 1.2, and 1.3 hold, no fixed pair
`(ρ*, ε*)` can ensure `auxMap ... ε` maps `B_ρ` into `B_ρ` simultaneously for all `0 < ρ < ρ*`
and `0 < ε < ε*`, because `auxMap ... ε 0 = -ε • L₀⁻¹ (σ₁ w₀) ≠ 0` grows linearly in `ε` and
exits `B_ρ` once `ρ < ε ‖L₀⁻¹ (σ₁ w₀)‖_{H²}`. Instantiating this result on the explicit
`d = 2` and `d = 3` witnesses from `Papers.«arxiv-2412.16831».Witness` yields non-vacuous
counterexamples satisfying every standing hypothesis.

## Main declarations

- **Concrete witness persistence**: `Papers.arxiv_2412_16831.witness_persistence`,
  `witness_persistence_d2`, `witness_persistence_d3`.
- **General quantifier-inversion impossibility**: `not_exists_uncoupled_mapsTo`,
  `Papers.arxiv_2412_16831.not_exists_uncoupled_theorem14`.
- **Concrete `d = 2` and `d = 3` counterexample witnesses**:
  `Papers.arxiv_2412_16831.exists_concrete_counterexample_uncoupled`,
  `Papers.arxiv_2412_16831.concrete_counterexample_uncoupled_d2`,
  `Papers.arxiv_2412_16831.concrete_counterexample_uncoupled_d3`.

## Source correspondence

Corresponds to Theorem 1.4 (`\label{ass}`, `main.tex:244-248`) and the threshold-dependence
remark in Section 2 (`main.tex:338-341`) of `main.tex`
(`arXiv:2412.16831`):
- Concrete instantiation of `Papers.arxiv_2412_16831.persistence_of_pulses` on `(witnessSigma0 d,
  witnessW0 d, witnessSigma1 d)`: `Papers.arxiv_2412_16831.witness_persistence`,
  `witness_persistence_d2`, `witness_persistence_d3`.
- Impossibility of independent `ρ* > 0` and `ε* > 0` thresholds in Theorem 1.4
  (`main.tex:244-248` vs `main.tex:338-341`): `Papers.arxiv_2412_16831.not_exists_uncoupled_mapsTo`,
  `Papers.arxiv_2412_16831.not_exists_uncoupled_theorem14`,
  `Papers.arxiv_2412_16831.exists_concrete_counterexample_uncoupled`,
  `Papers.arxiv_2412_16831.concrete_counterexample_uncoupled_d2`,
  `Papers.arxiv_2412_16831.concrete_counterexample_uncoupled_d3`.
-/

public section

namespace Papers.arxiv_2412_16831

open scoped NNReal

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Concrete Witness Instantiations of Pulse Persistence -/

section WitnessInstantiation

/-- Instantiation of the repaired pulse persistence theorem on the concrete smooth exponentially
decaying witness `(witnessSigma0 d, witnessW0 d, witnessSigma1 d)` with `δ = 1` and `a = 1` in
dimensions `d = 2` or `d = 3`. -/
theorem witness_persistence {d : ℕ} (hd : d = 2 ∨ d = 3) :
    ∃ ρstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
      ∃ εstar > 0, ∀ ε, 0 < ε → ε < εstar →
        Set.MapsTo
            (auxMap hd (isBackgroundPotential_witnessSigma0 d)
              (isUnperturbedPulse_witnessW0 d)
              (ker_linearizedOp_witness_eq_bot hd)
              (isPerturbationPotential_witnessSigma1 d) ε)
            (sobolevBall ρ) (sobolevBall ρ) ∧
        (∃ k : ℝ≥0, k < 1 ∧
          (∀ hmaps : Set.MapsTo
              (auxMap hd (isBackgroundPotential_witnessSigma0 d)
                (isUnperturbedPulse_witnessW0 d)
                (ker_linearizedOp_witness_eq_bot hd)
                (isPerturbationPotential_witnessSigma1 d) ε)
              (sobolevBall ρ) (sobolevBall ρ),
            ContractingWith k
              (Set.MapsTo.restrict
                (auxMap hd (isBackgroundPotential_witnessSigma0 d)
                  (isUnperturbedPulse_witnessW0 d)
                  (ker_linearizedOp_witness_eq_bot hd)
                  (isPerturbationPotential_witnessSigma1 d) ε)
                (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
          ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
            ‖auxMap hd (isBackgroundPotential_witnessSigma0 d)
                (isUnperturbedPulse_witnessW0 d)
                (ker_linearizedOp_witness_eq_bot hd)
                (isPerturbationPotential_witnessSigma1 d) ε v₁ -
              auxMap hd (isBackgroundPotential_witnessSigma0 d)
                (isUnperturbedPulse_witnessW0 d)
                (ker_linearizedOp_witness_eq_bot hd)
                (isPerturbationPotential_witnessSigma1 d) ε v₂‖ ≤
              (k : ℝ) * ‖v₁ - v₂‖) ∧
        (∃! wp, wp ∈ sobolevBall ρ ∧
          SolvesPerturbationEq hd (isBackgroundPotential_witnessSigma0 d)
            (isUnperturbedPulse_witnessW0 d) (witnessSigma1 d) ε wp) ∧
        ∀ wp, wp ∈ sobolevBall ρ →
          SolvesPerturbationEq hd (isBackgroundPotential_witnessSigma0 d)
            (isUnperturbedPulse_witnessW0 d) (witnessSigma1 d) ε wp →
            auxMap hd (isBackgroundPotential_witnessSigma0 d)
              (isUnperturbedPulse_witnessW0 d)
              (ker_linearizedOp_witness_eq_bot hd)
              (isPerturbationPotential_witnessSigma1 d) ε wp = wp ∧
            wp ≠ 0 ∧
            unperturbedPulseH2 hd (isBackgroundPotential_witnessSigma0 d)
              (isUnperturbedPulse_witnessW0 d) + wp ≠ 0 ∧
            SolvesPerturbedStationary hd 1 (witnessSigma0 d) (witnessSigma1 d) ε
              (unperturbedPulseH2 hd (isBackgroundPotential_witnessSigma0 d)
                (isUnperturbedPulse_witnessW0 d) + wp) ∧
            ‖wp - (-ε • linearizedOpInv hd (isBackgroundPotential_witnessSigma0 d)
              (isUnperturbedPulse_witnessW0 d)
              (ker_linearizedOp_witness_eq_bot hd)
              (leadingPertTerm hd (isBackgroundPotential_witnessSigma0 d)
                (isUnperturbedPulse_witnessW0 d)
                (isPerturbationPotential_witnessSigma1 d)))‖ ≤ C * ε ^ 2 :=
  persistence_of_pulses hd (isBackgroundPotential_witnessSigma0 d)
    (isUnperturbedPulse_witnessW0 d) (isPerturbationPotential_witnessSigma1 d)
    (ker_linearizedOp_witness_eq_bot hd)

/-- Specialization of `Papers.arxiv_2412_16831.witness_persistence` to dimension `d = 2`. -/
theorem witness_persistence_d2 :
    ∃ ρstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
      ∃ εstar > 0, ∀ ε, 0 < ε → ε < εstar →
        Set.MapsTo
            (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 2)
              (isUnperturbedPulse_witnessW0 2)
              ker_linearizedOp_witness_d2
              (isPerturbationPotential_witnessSigma1 2) ε)
            (sobolevBall ρ) (sobolevBall ρ) ∧
        (∃ k : ℝ≥0, k < 1 ∧
          (∀ hmaps : Set.MapsTo
              (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 2)
                (isUnperturbedPulse_witnessW0 2)
                ker_linearizedOp_witness_d2
                (isPerturbationPotential_witnessSigma1 2) ε)
              (sobolevBall ρ) (sobolevBall ρ),
            ContractingWith k
              (Set.MapsTo.restrict
                (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                  (isBackgroundPotential_witnessSigma0 2)
                  (isUnperturbedPulse_witnessW0 2)
                  ker_linearizedOp_witness_d2
                  (isPerturbationPotential_witnessSigma1 2) ε)
                (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
          ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
            ‖auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 2)
                (isUnperturbedPulse_witnessW0 2)
                ker_linearizedOp_witness_d2
                (isPerturbationPotential_witnessSigma1 2) ε v₁ -
              auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 2)
                (isUnperturbedPulse_witnessW0 2)
                ker_linearizedOp_witness_d2
                (isPerturbationPotential_witnessSigma1 2) ε v₂‖ ≤
              (k : ℝ) * ‖v₁ - v₂‖) ∧
        (∃! wp, wp ∈ sobolevBall ρ ∧
          SolvesPerturbationEq (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
            (isBackgroundPotential_witnessSigma0 2)
            (isUnperturbedPulse_witnessW0 2) (witnessSigma1 2) ε wp) ∧
        ∀ wp, wp ∈ sobolevBall ρ →
          SolvesPerturbationEq (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
            (isBackgroundPotential_witnessSigma0 2)
            (isUnperturbedPulse_witnessW0 2) (witnessSigma1 2) ε wp →
            auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 2)
              (isUnperturbedPulse_witnessW0 2)
              ker_linearizedOp_witness_d2
              (isPerturbationPotential_witnessSigma1 2) ε wp = wp ∧
            wp ≠ 0 ∧
            unperturbedPulseH2 (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 2)
              (isUnperturbedPulse_witnessW0 2) + wp ≠ 0 ∧
            SolvesPerturbedStationary (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              1 (witnessSigma0 2) (witnessSigma1 2) ε
              (unperturbedPulseH2 (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 2)
                (isUnperturbedPulse_witnessW0 2) + wp) ∧
            ‖wp - (-ε • linearizedOpInv (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 2)
              (isUnperturbedPulse_witnessW0 2)
              ker_linearizedOp_witness_d2
              (leadingPertTerm (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 2)
                (isUnperturbedPulse_witnessW0 2)
                (isPerturbationPotential_witnessSigma1 2)))‖ ≤ C * ε ^ 2 :=
  witness_persistence (Or.inl rfl)

/-- Specialization of `Papers.arxiv_2412_16831.witness_persistence` to dimension `d = 3`. -/
theorem witness_persistence_d3 :
    ∃ ρstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
      ∃ εstar > 0, ∀ ε, 0 < ε → ε < εstar →
        Set.MapsTo
            (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 3)
              (isUnperturbedPulse_witnessW0 3)
              ker_linearizedOp_witness_d3
              (isPerturbationPotential_witnessSigma1 3) ε)
            (sobolevBall ρ) (sobolevBall ρ) ∧
        (∃ k : ℝ≥0, k < 1 ∧
          (∀ hmaps : Set.MapsTo
              (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 3)
                (isUnperturbedPulse_witnessW0 3)
                ker_linearizedOp_witness_d3
                (isPerturbationPotential_witnessSigma1 3) ε)
              (sobolevBall ρ) (sobolevBall ρ),
            ContractingWith k
              (Set.MapsTo.restrict
                (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                  (isBackgroundPotential_witnessSigma0 3)
                  (isUnperturbedPulse_witnessW0 3)
                  ker_linearizedOp_witness_d3
                  (isPerturbationPotential_witnessSigma1 3) ε)
                (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
          ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
            ‖auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 3)
                (isUnperturbedPulse_witnessW0 3)
                ker_linearizedOp_witness_d3
                (isPerturbationPotential_witnessSigma1 3) ε v₁ -
              auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 3)
                (isUnperturbedPulse_witnessW0 3)
                ker_linearizedOp_witness_d3
                (isPerturbationPotential_witnessSigma1 3) ε v₂‖ ≤
              (k : ℝ) * ‖v₁ - v₂‖) ∧
        (∃! wp, wp ∈ sobolevBall ρ ∧
          SolvesPerturbationEq (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
            (isBackgroundPotential_witnessSigma0 3)
            (isUnperturbedPulse_witnessW0 3) (witnessSigma1 3) ε wp) ∧
        ∀ wp, wp ∈ sobolevBall ρ →
          SolvesPerturbationEq (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
            (isBackgroundPotential_witnessSigma0 3)
            (isUnperturbedPulse_witnessW0 3) (witnessSigma1 3) ε wp →
            auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 3)
              (isUnperturbedPulse_witnessW0 3)
              ker_linearizedOp_witness_d3
              (isPerturbationPotential_witnessSigma1 3) ε wp = wp ∧
            wp ≠ 0 ∧
            unperturbedPulseH2 (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 3)
              (isUnperturbedPulse_witnessW0 3) + wp ≠ 0 ∧
            SolvesPerturbedStationary (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              1 (witnessSigma0 3) (witnessSigma1 3) ε
              (unperturbedPulseH2 (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 3)
                (isUnperturbedPulse_witnessW0 3) + wp) ∧
            ‖wp - (-ε • linearizedOpInv (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              (isBackgroundPotential_witnessSigma0 3)
              (isUnperturbedPulse_witnessW0 3)
              ker_linearizedOp_witness_d3
              (leadingPertTerm (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                (isBackgroundPotential_witnessSigma0 3)
                (isUnperturbedPulse_witnessW0 3)
                (isPerturbationPotential_witnessSigma1 3)))‖ ≤ C * ε ^ 2 :=
  witness_persistence (Or.inr rfl)

end WitnessInstantiation

/-! ### General Impossibility of the Uncoupled Quantifier Order -/

section QuantifierObstruction

/-- Under the standing background-potential, unperturbed-pulse, perturbation-potential, and
trivial-kernel hypotheses in dimensions `d = 2` or `d = 3`, there do not exist independent
thresholds `ρstar > 0` and `εstar > 0` such that `auxMap` maps `sobolevBall ρ`
into itself for all `0 < ρ < ρstar` and all `0 < ε < εstar`. -/
theorem not_exists_uncoupled_mapsTo {d : ℕ} {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    ¬ ∃ ρstar > 0, ∃ εstar > 0,
      ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ) := by
  rintro ⟨ρstar, hρstar_pos, εstar, hεstar_pos, hmaps⟩
  let ε : ℝ := εstar / 2
  have hε_pos : 0 < ε := half_pos hεstar_pos
  have hε_lt : ε < εstar := half_lt_self hεstar_pos
  let h₀ := linearizedOpInv hd hbg hw₀ hker (leadingPertTerm hd hbg hw₀ hσ₁)
  have hh₀_ne : h₀ ≠ 0 := linearizedOpInv_leadingPertTerm_ne_zero hd hbg hw₀ hker hσ₁
  have hh₀_pos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀_ne
  let ρ : ℝ := min (ρstar / 2) ((ε * ‖h₀‖) / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hρstar_pos) (by positivity)
  have hρ_lt : ρ < ρstar := (min_le_left _ _).trans_lt (half_lt_self hρstar_pos)
  have hρ_le : ρ ≤ (ε * ‖h₀‖) / 2 := min_le_right _ _
  have h0_mem : (0 : TauCeti.LaplacianH2Space (ℝ^[d])) ∈ sobolevBall ρ :=
    zero_mem_sobolevBall hρ_pos.le
  have haux_mem : auxMap hd hbg hw₀ hker hσ₁ ε 0 ∈ sobolevBall ρ :=
    hmaps ρ hρ_pos hρ_lt ε hε_pos hε_lt h0_mem
  have haux_norm_le : ‖auxMap hd hbg hw₀ hker hσ₁ ε 0‖ ≤ ρ :=
    mem_sobolevBall_iff.mp haux_mem
  have haux_norm_eq : ‖auxMap hd hbg hw₀ hker hσ₁ ε 0‖ = ε * ‖h₀‖ := by
    rw [auxMap_zero hd hbg hw₀ hker hσ₁ ε]
    change ‖-ε • h₀‖ = ε * ‖h₀‖
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
  have hprod_pos : 0 < ε * ‖h₀‖ := mul_pos hε_pos hh₀_pos
  linarith

/-- Under the standing assumptions in dimensions `d = 2` or `d = 3`, the full uncoupled pulse
persistence statement with `εstar > 0` independent of `ρ` fails. -/
theorem not_exists_uncoupled_theorem14 {d : ℕ} {δ a : ℝ} {σ₀ w₀ : ℝ^[d] → ℝ}
    (hd : d = 2 ∨ d = 3) (hbg : IsBackgroundPotential δ σ₀)
    (hw₀ : IsUnperturbedPulse a σ₀ w₀) {σ₁ : ℝ^[d] → ℝ}
    (hσ₁ : IsPerturbationPotential σ₁)
    (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥) :
    ¬ ∃ ρstar > 0, ∃ εstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
      ∀ ε, 0 < ε → ε < εstar →
        Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ) ∧
        (∃ k : ℝ≥0, k < 1 ∧
          (∀ hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε)
              (sobolevBall ρ) (sobolevBall ρ),
            ContractingWith k
              (Set.MapsTo.restrict (auxMap hd hbg hw₀ hker hσ₁ ε)
                (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
          ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
            ‖auxMap hd hbg hw₀ hker hσ₁ ε v₁ - auxMap hd hbg hw₀ hker hσ₁ ε v₂‖ ≤
              (k : ℝ) * ‖v₁ - v₂‖) ∧
        (∃! wp, wp ∈ sobolevBall ρ ∧ SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp) ∧
        ∀ wp, wp ∈ sobolevBall ρ → SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp →
          auxMap hd hbg hw₀ hker hσ₁ ε wp = wp ∧
          wp ≠ 0 ∧
          unperturbedPulseH2 hd hbg hw₀ + wp ≠ 0 ∧
          SolvesPerturbedStationary hd a σ₀ σ₁ ε (unperturbedPulseH2 hd hbg hw₀ + wp) ∧
          ‖wp - (-ε • linearizedOpInv hd hbg hw₀ hker
            (leadingPertTerm hd hbg hw₀ hσ₁))‖ ≤ C * ε ^ 2 := by
  rintro ⟨ρstar, hρstar, εstar, hεstar, _, _, h⟩
  exact not_exists_uncoupled_mapsTo hd hbg hw₀ hσ₁ hker
    ⟨ρstar, hρstar, εstar, hεstar, fun ρ hρ₀ hρ₁ ε hε₀ hε₁ ↦
      (h ρ hρ₀ hρ₁ ε hε₀ hε₁).1⟩

end QuantifierObstruction

/-! ### Concrete Counterexamples in Dimensions 2 and 3 -/

section ConcreteCounterexamples

/-- Concrete non-vacuous counterexample to the uncoupled quantifier order in dimensions `d = 2`
or `d = 3`, existentially packaging `(1, 1, witnessSigma0 d, witnessW0 d, witnessSigma1 d)` and
its standing-assumption proofs together with the refutation of both the uncoupled self-map property
and the full uncoupled persistence conclusion. -/
theorem exists_concrete_counterexample_uncoupled {d : ℕ} (hd : d = 2 ∨ d = 3) :
    ∃ (δ a : ℝ) (σ₀ w₀ σ₁ : ℝ^[d] → ℝ)
      (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
      (hσ₁ : IsPerturbationPotential σ₁)
      (hker : LinearMap.ker (linearizedOp hd hbg hw₀).toLinearMap = ⊥),
      (¬ ∃ ρstar > 0, ∃ εstar > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ)) ∧
      (¬ ∃ ρstar > 0, ∃ εstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε) (sobolevBall ρ) (sobolevBall ρ) ∧
          (∃ k : ℝ≥0, k < 1 ∧
            (∀ hmaps : Set.MapsTo (auxMap hd hbg hw₀ hker hσ₁ ε)
                (sobolevBall ρ) (sobolevBall ρ),
              ContractingWith k
                (Set.MapsTo.restrict (auxMap hd hbg hw₀ hker hσ₁ ε)
                  (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
            ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
              ‖auxMap hd hbg hw₀ hker hσ₁ ε v₁ - auxMap hd hbg hw₀ hker hσ₁ ε v₂‖ ≤
                (k : ℝ) * ‖v₁ - v₂‖) ∧
          (∃! wp, wp ∈ sobolevBall ρ ∧ SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp) ∧
          ∀ wp, wp ∈ sobolevBall ρ → SolvesPerturbationEq hd hbg hw₀ σ₁ ε wp →
            auxMap hd hbg hw₀ hker hσ₁ ε wp = wp ∧
            wp ≠ 0 ∧
            unperturbedPulseH2 hd hbg hw₀ + wp ≠ 0 ∧
            SolvesPerturbedStationary hd a σ₀ σ₁ ε (unperturbedPulseH2 hd hbg hw₀ + wp) ∧
            ‖wp - (-ε • linearizedOpInv hd hbg hw₀ hker
              (leadingPertTerm hd hbg hw₀ hσ₁))‖ ≤ C * ε ^ 2) :=
  ⟨1, 1, witnessSigma0 d, witnessW0 d, witnessSigma1 d,
    isBackgroundPotential_witnessSigma0 d, isUnperturbedPulse_witnessW0 d,
    isPerturbationPotential_witnessSigma1 d, ker_linearizedOp_witness_eq_bot hd,
    not_exists_uncoupled_mapsTo hd (isBackgroundPotential_witnessSigma0 d)
      (isUnperturbedPulse_witnessW0 d) (isPerturbationPotential_witnessSigma1 d)
      (ker_linearizedOp_witness_eq_bot hd),
    not_exists_uncoupled_theorem14 hd (isBackgroundPotential_witnessSigma0 d)
      (isUnperturbedPulse_witnessW0 d) (isPerturbationPotential_witnessSigma1 d)
      (ker_linearizedOp_witness_eq_bot hd)⟩

/-- Concrete dimension-2 counterexample packaging genuine smooth exponentially decaying carriers
satisfying all standing assumptions alongside the failure of the uncoupled quantifier order. -/
theorem concrete_counterexample_uncoupled_d2 :
    ∃ (δ a : ℝ) (σ₀ w₀ σ₁ : ℝ^[2] → ℝ)
      (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
      (hσ₁ : IsPerturbationPotential σ₁)
      (hker : LinearMap.ker
        (linearizedOp (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
          hbg hw₀).toLinearMap = ⊥),
      (¬ ∃ ρstar > 0, ∃ εstar > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo
            (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
            (sobolevBall ρ) (sobolevBall ρ)) ∧
      (¬ ∃ ρstar > 0, ∃ εstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo
            (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
            (sobolevBall ρ) (sobolevBall ρ) ∧
          (∃ k : ℝ≥0, k < 1 ∧
            (∀ hmaps : Set.MapsTo
                (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
                (sobolevBall ρ) (sobolevBall ρ),
              ContractingWith k
                (Set.MapsTo.restrict
                  (auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
                  (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
            ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
              ‖auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε v₁ -
                auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε v₂‖ ≤
                (k : ℝ) * ‖v₁ - v₂‖) ∧
          (∃! wp, wp ∈ sobolevBall ρ ∧
            SolvesPerturbationEq (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              hbg hw₀ σ₁ ε wp) ∧
          ∀ wp, wp ∈ sobolevBall ρ →
            SolvesPerturbationEq (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
              hbg hw₀ σ₁ ε wp →
              auxMap (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ hker hσ₁ ε wp = wp ∧
              wp ≠ 0 ∧
              unperturbedPulseH2 (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ + wp ≠ 0 ∧
              SolvesPerturbedStationary (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                a σ₀ σ₁ ε
                (unperturbedPulseH2 (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3) hbg hw₀ + wp) ∧
              ‖wp - (-ε • linearizedOpInv (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                hbg hw₀ hker
                (leadingPertTerm (Or.inl rfl : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3)
                  hbg hw₀ hσ₁))‖ ≤ C * ε ^ 2) :=
  exists_concrete_counterexample_uncoupled (Or.inl rfl)

/-- Concrete dimension-3 counterexample packaging genuine smooth exponentially decaying carriers
satisfying all standing assumptions alongside the failure of the uncoupled quantifier order. -/
theorem concrete_counterexample_uncoupled_d3 :
    ∃ (δ a : ℝ) (σ₀ w₀ σ₁ : ℝ^[3] → ℝ)
      (hbg : IsBackgroundPotential δ σ₀) (hw₀ : IsUnperturbedPulse a σ₀ w₀)
      (hσ₁ : IsPerturbationPotential σ₁)
      (hker : LinearMap.ker
        (linearizedOp (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
          hbg hw₀).toLinearMap = ⊥),
      (¬ ∃ ρstar > 0, ∃ εstar > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo
            (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
            (sobolevBall ρ) (sobolevBall ρ)) ∧
      (¬ ∃ ρstar > 0, ∃ εstar > 0, ∃ C > 0, ∀ ρ, 0 < ρ → ρ < ρstar →
        ∀ ε, 0 < ε → ε < εstar →
          Set.MapsTo
            (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
            (sobolevBall ρ) (sobolevBall ρ) ∧
          (∃ k : ℝ≥0, k < 1 ∧
            (∀ hmaps : Set.MapsTo
                (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
                (sobolevBall ρ) (sobolevBall ρ),
              ContractingWith k
                (Set.MapsTo.restrict
                  (auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε)
                  (sobolevBall ρ) (sobolevBall ρ) hmaps)) ∧
            ∀ v₁ ∈ sobolevBall ρ, ∀ v₂ ∈ sobolevBall ρ,
              ‖auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε v₁ -
                auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε v₂‖ ≤
                (k : ℝ) * ‖v₁ - v₂‖) ∧
          (∃! wp, wp ∈ sobolevBall ρ ∧
            SolvesPerturbationEq (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              hbg hw₀ σ₁ ε wp) ∧
          ∀ wp, wp ∈ sobolevBall ρ →
            SolvesPerturbationEq (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
              hbg hw₀ σ₁ ε wp →
              auxMap (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ hker hσ₁ ε wp = wp ∧
              wp ≠ 0 ∧
              unperturbedPulseH2 (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ + wp ≠ 0 ∧
              SolvesPerturbedStationary (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                a σ₀ σ₁ ε
                (unperturbedPulseH2 (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3) hbg hw₀ + wp) ∧
              ‖wp - (-ε • linearizedOpInv (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                hbg hw₀ hker
                (leadingPertTerm (Or.inr rfl : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3)
                  hbg hw₀ hσ₁))‖ ≤ C * ε ^ 2) :=
  exists_concrete_counterexample_uncoupled (Or.inr rfl)

end ConcreteCounterexamples

end Papers.arxiv_2412_16831
