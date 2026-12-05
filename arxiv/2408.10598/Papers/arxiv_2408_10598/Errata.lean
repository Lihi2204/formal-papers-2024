module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v1), https://arxiv.org/abs/2408.10598v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2408_10598.Appendix
public import Papers.arxiv_2408_10598.GeneralSolution

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Compiled-Source Discrepancies and Counterexamples for `arXiv:2408.10598v1`

This module formalizes compiling counterexamples on canonical real-analytic carriers and general
incompatibility proofs under standard Lean axioms for five discrepancies in
`main.tex` (`arXiv:2408.10598v1`, Ann. Phys. 478, 170033 (2025)).

## Main declarations

1. `PrintedBetheEquations`, `erratum1_n1_solution_valid`,
   `erratum1_printedBetheEquations_counterexample`: Eqs. (3.10b)–(3.10c) (`\label{BAEgeneqs2}`,
   `main.tex` L354–355) omit `1 / S^2` on `ξ₁` and `ξ₀`.
2. `printedPotentialVExpr`, `erratum2_printedPotentialVExpr_counterexample`: typo `b - a cC` in
   `\mathcal{P}` below Eq. (3.14b) (`main.tex` L398), differing from `v = 45/16` at `c = 1/α = 2`
   and `c = 0`.
3. `no_neg_v_for_first_excited_bethe`, `pos_v_of_ground_state_pos_k`,
   `erratum3_ground_state_pos_v_witness`, `erratum3_ground_state_neg_signs_zero_denom`: sign
   claims `u, v, w < 0` (Eq. 3.1, L269) and `β < 0` (L296) are incompatible with Bethe-ansatz
   solutions for `n = 1` and for `n = 0` with `α S (b - a C) > 0`, while an `n = 0` ODE solution
   with `u, v, w < 0` yields `0 / 0` in Eqs. (3.19a)–(3.19b).
4. `printedCoulombAuxA`, `printedCoulombAuxB`, `printedCoulombEnergy`, `printedCoulombEnergyUnit`,
   `coulomb_indicial_iff_param_relation`, `erratum4_coulomb_aux_and_indicial_counterexample`,
   `erratum4_coulomb_neg_u_energy_counterexample`, `erratum4_coulomb_unit_energy_counterexample`:
   Coulomb specialization Eqs. (3.24)–(3.25) (`\label{ABv01}`,
   `main.tex` L501–516) disagrees with `auxA`, `auxB`, `generalEnergy`, and the Coulomb ODE
   indicial relation off `(b - a C)α = 3 S / (2 u)`.
5. `erratum5_laplace_deriv_s_half`, `erratum5_laplace_deriv_s_two`: infinite upper limit in Eq.
   (A.6) (`main.tex` L601–605) diverges on `f(t) = e^{-t}` at `n = 1, s = 1/2` and sums to
   `2/3` at `s = 2` (`2 F(2) - 2/3 = 0 ≠ -1/3`).

## Source correspondence

* `main.tex` (`arXiv:2408.10598v1`):
  - Eqs. `\label{zr}` (3.1), `\label{WavAns}` (3.4), `\label{BAEgeneqs}` (3.10), `\label{vw,nGen}`
    (3.14), `\label{vw,n0}` (3.19), `\label{vw,n1}` (3.22), `\label{BArootsn1}` (3.23),
    `\label{ABv01}` (3.24), `\label{n0Energsimpv01u}` (3.25), and Eq.
    (A.6).

## Formalization Notes

* All five discrepancies listed above are documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Filter MeasureTheory Real Set
open scoped Topology

private lemma eq_sqrt_of_sq {x : ℝ} (y : ℝ) (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h, Real.sqrt_sq hy]

/-! ### 1. Erratum 1: Missing `1/S^2` Factor in Eqs. (3.10b)–(3.10c) -/

/-- Verbatim printed Bethe equations from Eqs. (3.10a–c)
(`\label{BAEgeneqs1}`–`\label{BAEgeneqs3}`, `main.tex` L352–355), omitting `1 / S^2` on `ξ₁` and
`ξ₀`. -/
def PrintedBetheEquations (ξ₀ ξ₁ ξ₂ δ lam β : ℝ) {n : ℕ} (roots : Fin n → ℝ) : Prop :=
  ξ₂ + 2 * (n : ℝ) * lam = 0 ∧
    ξ₁ + 2 * lam * (∑ i : Fin n, roots i) + (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ = 0 ∧
    ξ₀ + 2 * lam * (∑ i : Fin n, roots i ^ 2) +
      2 * (δ + (n : ℝ) - 1) * (∑ i : Fin n, roots i) - 2 * (n : ℝ) * β = 0

theorem printedBetheEquations_def (ξ₀ ξ₁ ξ₂ δ lam β : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    PrintedBetheEquations ξ₀ ξ₁ ξ₂ δ lam β roots =
      (ξ₂ + 2 * (n : ℝ) * lam = 0 ∧ ξ₁ + 2 * lam * (∑ i : Fin n, roots i) +
        (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ = 0 ∧
        ξ₀ + 2 * lam * (∑ i : Fin n, roots i ^ 2) +
          2 * (δ + (n : ℝ) - 1) * (∑ i : Fin n, roots i) - 2 * (n : ℝ) * β = 0) := rfl

theorem printedBetheEquations_iff {ξ₀ ξ₁ ξ₂ δ lam β : ℝ} {n : ℕ} {roots : Fin n → ℝ} :
    PrintedBetheEquations ξ₀ ξ₁ ξ₂ δ lam β roots ↔
      ξ₂ + 2 * (n : ℝ) * lam = 0 ∧ ξ₁ + 2 * lam * (∑ i : Fin n, roots i) +
        (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ = 0 ∧
        ξ₀ + 2 * lam * (∑ i : Fin n, roots i ^ 2) +
          2 * (δ + (n : ℝ) - 1) * (∑ i : Fin n, roots i) - 2 * (n : ℝ) * β = 0 := Iff.rfl

private lemma reduced_and_radial_of_quantum_four_fifths {α ε a b u v w : ℝ} {n : ℕ}
    (roots : Fin n → ℝ) (hα : α ≠ 0) (hCε : 4 / 5 + ε ≠ 0)
    (hq : IsQuantumDiracEq α (4 / 5) (3 / 5) ε a b u v w
      (generalWavefunction α (4 / 5) (3 / 5) ε a b u v w roots) (Set.Ioi 0)) :
    ∃ η : ℝ, Real.cos (2 * η) = 4 / 5 ∧ Real.sin (2 * η) = 3 / 5 ∧
      IsReducedDiracEq α η ε a b (quantumCorrectedPotential u v w)
        (generalWavefunction α (4 / 5) (3 / 5) ε a b u v w roots) (Set.Ioi 0) ∧
      ∀ κ : ℝ,
        let V := fun r ↦ a * quantumCorrectedPotential u v w r
        let U := fun r ↦ b * quantumCorrectedPotential u v w r
        let ρ₁ := generalWavefunction α (4 / 5) (3 / 5) ε a b u v w roots
        let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
        IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
          (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
          (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) := by
  let η : ℝ := Real.arcsin (3 / 5) / 2
  have h2η : 2 * η = Real.arcsin (3 / 5) := by dsimp only [η]; ring
  have hηC : Real.cos (2 * η) = 4 / 5 := by
    rw [h2η, Real.cos_arcsin]; exact eq_sqrt_of_sq (4 / 5) (by norm_num) (by norm_num)
  have hηS : Real.sin (2 * η) = 3 / 5 := by
    rw [h2η]; exact Real.sin_arcsin (by norm_num) (by norm_num)
  have hred := (isQuantumDiracEq_iff_isReducedDiracEq α η ε a b u v w _ (Set.Ioi 0)
    (by rw [hηS]; norm_num) (fun _ hr ↦ hr.ne')).mp (by simpa [hηC, hηS] using hq)
  refine ⟨η, hηC, hηS, hred, fun κ ↦ ?_⟩
  have hcs := Real.cos_sq_add_sin_sq η
  set z := quantumCorrectedPotential u v w; set V := fun r ↦ a * z r; set U := fun r ↦ b * z r
  set ρ₁ := generalWavefunction α (4 / 5) (3 / 5) ε a b u v w roots
  set ρ₂ := secondComponentFromFirst α η ε V U ρ₁
  set uRad := fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1
  set vRad := fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2
  have hiff := isDiracRadialSystem_iff_isReducedDiracEq α η κ ε a b z uRad vRad isOpen_Ioi hα
    (by rw [hηC]; norm_num) (by rw [hηS]; norm_num) (by rw [hηC]; exact hCε)
    (fun _ hr ↦ (hasDerivAt_quantumCorrectedPotential u v w hr.ne').differentiableAt)
  dsimp only at hiff
  rw [show (fun r ↦ (rotatedSpinorComponents η uRad vRad r).1) = ρ₁ by
    funext r; simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd, uRad, vRad,
      Real.cos_neg, Real.sin_neg]; linear_combination ρ₁ r * hcs] at hiff
  exact hiff.mpr ⟨hred, fun r _ ↦ by
    simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd, uRad, vRad,
      Real.cos_neg, Real.sin_neg]; linear_combination ρ₂ r * hcs⟩

private lemma isQuantumDiracEq_zero_of_xi (α C S ε a b u v w : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w ≠ 0) (hbaC : b - a * C ≠ 0) (hε : ε ^ 2 ≤ 1)
    (hξ₂ : ansatzXi2 α C S ε a b u w = 0) (hξ₁ : ansatzXi1 α C S ε a b u v w = 0)
    (hξ₀ : ansatzXi0 α C S ε a b u v w = 0) :
    IsQuantumDiracEq α C S ε a b u v w
      (generalWavefunction α C S ε a b u v w (Fin.elim0 : Fin 0 → ℝ)) (Set.Ioi 0) := by
  have hz := isZhangPolynomialEq_one_of_bethe_zero S (ansatzXi0 α C S ε a b u v w)
    (ansatzXi1 α C S ε a b u v w) (ansatzXi2 α C S ε a b u w) (ansatzDelta α C S a b u w)
    (ansatzLam α ε) (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w)
    hξ₂ (by rw [hξ₁, zero_div]) (by rw [hξ₀, zero_div]) (Set.Ioi 0)
  rw [show generalWavefunction α C S ε a b u v w (Fin.elim0 : Fin 0 → ℝ) = fun r ↦ Real.exp
      (ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
        (ansatzBeta α C S a b v w) r) * 1 by funext r; simp [generalWavefunction_apply]]
  exact (gaugeReduction_iff_isZhangPolynomialEq α C S ε a b u v w (fun _ ↦ 1)
    isOpen_Ioi Subset.rfl hα hS hw hbaC hε).mpr hz

private lemma n1_witness_params :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5; let ε : ℝ := 3 / 5
    let a : ℝ := 44 / 7; let b : ℝ := 428 / 35; let u : ℝ := -1; let v : ℝ := 45 / 16
    let w : ℝ := -225 / 64
    ansatzSigma α C S a b w = 675 / 32 ∧ ansatzDelta α C S a b u w = 9 ∧
      ansatzLam α ε = -8 / 5 ∧ ansatzGamma α C S a b w = -675 / 64 ∧
      ansatzBeta α C S a b v w = 135 / 8 ∧ ansatzXi2 α C S ε a b u w = 16 / 5 ∧
      ansatzXi1 α C S ε a b u v w = -54 / 25 ∧ ansatzXi0 α C S ε a b u v w = 81 / 20 := by
  intro α C S ε a b u v w
  have hσ : ansatzSigma α C S a b w = 675 / 32 := by
    rw [ansatzSigma_apply]
    exact eq_sqrt_of_sq (675 / 32) (by norm_num) (by dsimp only [α, C, S, a, b, w]; norm_num)
  have hδ : ansatzDelta α C S a b u w = 9 := by
    rw [ansatzDelta_apply, hσ]; dsimp only [α, C, S, a, b, u, w]; norm_num
  have hlam : ansatzLam α ε = -8 / 5 := by
    rw [ansatzLam_apply, eq_sqrt_of_sq (8 / 5) (by norm_num) (by dsimp only [α, ε]; norm_num)]
    norm_num
  have hγ : ansatzGamma α C S a b w = -675 / 64 := by rw [ansatzGamma_apply, hσ]; norm_num
  have hβ : ansatzBeta α C S a b v w = 135 / 8 := by
    rw [ansatzBeta_apply, hσ]; dsimp only [v, w]; norm_num
  refine ⟨hσ, hδ, hlam, hγ, hβ,
    by rw [ansatzXi2_def, zhangXi2_apply, hδ, hlam]; dsimp only [ε, a, b, u]; norm_num,
    by rw [ansatzXi1_def, zhangXi1_apply, hδ, hlam, hβ]
       dsimp only [α, C, S, ε, a, b, u, v]; norm_num,
    by rw [ansatzXi0_def, zhangXi0_apply, hδ, hlam, hγ, hβ]
       dsimp only [α, C, S, ε, a, b, u, v, w]; norm_num⟩

/-- Verification that the explicit `n = 1` bound-state parameter tuple satisfies the corrected
Bethe equations (`IsCorrectedBetheEquations`), Bethe root equations (`IsBetheRootSystem`),
energy formula (`generalEnergy`), second-order Dirac equations (`IsQuantumDiracEq`,
`IsReducedDiracEq`), first-order Dirac radial system (`IsDiracRadialSystem`), and
`L^2((0, ∞))` normalizability (`MemLp 2`). -/
theorem erratum1_n1_solution_valid :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5; let ε₁ : ℝ := 3 / 5
    let a : ℝ := 44 / 7; let b : ℝ := 428 / 35; let u : ℝ := -1; let v : ℝ := 45 / 16
    let w : ℝ := -225 / 64; let roots : Fin 1 → ℝ := ![15 / 4]
    let ρ₁ := generalWavefunction α C S ε₁ a b u v w roots
    IsCorrectedBetheEquations S (ansatzXi0 α C S ε₁ a b u v w) (ansatzXi1 α C S ε₁ a b u v w)
        (ansatzXi2 α C S ε₁ a b u w) (ansatzDelta α C S a b u w) (ansatzLam α ε₁)
        (ansatzBeta α C S a b v w) roots ∧
      IsBetheRootSystem (ansatzDelta α C S a b u w) (ansatzLam α ε₁) (ansatzGamma α C S a b w)
        (ansatzBeta α C S a b v w) roots ∧
      generalEnergy true α C S a b u 1 = ε₁ ∧
      IsQuantumDiracEq α C S ε₁ a b u v w ρ₁ (Set.Ioi 0) ∧
      MeasureTheory.MemLp ρ₁ 2 (MeasureTheory.volume.restrict (Set.Ioi 0)) ∧
      ∃ η : ℝ, Real.cos (2 * η) = C ∧ Real.sin (2 * η) = S ∧
        IsReducedDiracEq α η ε₁ a b (quantumCorrectedPotential u v w) ρ₁ (Set.Ioi 0) ∧
        ∀ κ : ℝ,
          let V := fun r ↦ a * quantumCorrectedPotential u v w r
          let U := fun r ↦ b * quantumCorrectedPotential u v w r
          let ρ₂ := secondComponentFromFirst α η ε₁ V U ρ₁
          IsDiracRadialSystem α κ ε₁ V U (diracVectorPotential α η κ V U)
            (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
            (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) := by
  intro α C S ε₁ a b u v w roots ρ₁
  rcases n1_witness_params with ⟨_, hδ, hlam, hγ, hβ, hξ₂, hξ₁, hξ₀⟩
  have hCBE : IsCorrectedBetheEquations S (ansatzXi0 α C S ε₁ a b u v w)
      (ansatzXi1 α C S ε₁ a b u v w) (ansatzXi2 α C S ε₁ a b u w)
      (ansatzDelta α C S a b u w) (ansatzLam α ε₁) (ansatzBeta α C S a b v w) roots := by
    rw [isCorrectedBetheEquations_iff, hξ₂, hξ₁, hξ₀, hδ, hlam, hβ]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, roots]; norm_num
  have hBR : IsBetheRootSystem (ansatzDelta α C S a b u w) (ansatzLam α ε₁)
      (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) roots := by
    rw [isBetheRootSystem_iff]; intro i
    rw [show Finset.univ.erase i = ∅ by fin_cases i; decide, Finset.sum_empty, zero_add,
      hδ, hlam, hγ, hβ]; fin_cases i; dsimp only [roots]; norm_num
  have hdenom : b - Real.sqrt (1 - ε₁ ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) +
      a * ε₁ ≠ 0 := by
    rw [eq_sqrt_of_sq (4 / 5) (by norm_num) (by dsimp only [ε₁]; norm_num),
      eq_sqrt_of_sq 12 (by norm_num) (by dsimp only [a, b, C, S]; norm_num)]
    dsimp only [a, b, ε₁]; norm_num
  have hvw := (isCorrectedBetheEquations_iff_vwExpr α C S ε₁ a b u v w roots
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdenom).mp hCBE
  have hroots := (betheRootExplicitEq_iff_isBetheRootSystem α C S ε₁ a b u v w roots
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i; dsimp only [roots]; norm_num)).mpr hBR
  have hE : generalEnergy true α C S a b u 1 = ε₁ := by
    rw [generalEnergy_true, generalEnergyRadicand_apply, generalEnergyDenom_apply,
      show auxA α C S a b = 54 / 25 by
        rw [auxA_apply]
        exact eq_sqrt_of_sq (54 / 25) (by norm_num) (by dsimp only [α, C, S, a, b]; norm_num),
      show auxB α C S a b u = -162 / 5 by rw [auxB_apply]; dsimp only [α, C, S, a, b, u]; norm_num]
    dsimp only [α, a, b, u, ε₁]; rw [eq_sqrt_of_sq (6951744 / 4375) (by norm_num) (by norm_num)]
    norm_num
  have hq := isQuantumDiracEq_generalWavefunction_of_explicit α C S ε₁ a b u v w roots
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isCorrectedBetheEquations_iff.mp hCBE).1 hvw.2.1 hvw.2.2 hdenom
    (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
    (fun i ↦ by fin_cases i; dsimp only [roots]; norm_num) hroots
  exact ⟨hCBE, hBR, hE, hq, generalWavefunction_memLp_two α C S ε₁ a b u v w roots
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    reduced_and_radial_of_quantum_four_fifths roots (by norm_num)
      (by dsimp only [ε₁]; norm_num) hq⟩

/-- Counterexample to Eqs. (3.10b)–(3.10c): on the
realizable `n = 1` solution from `erratum1_n1_solution_valid`, the printed equations omit `1/S^2`
on `ξ₁` and `ξ₀`, yielding nonzero mismatches `96/25` and `-36/5`. -/
theorem erratum1_printedBetheEquations_counterexample :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5; let ε₁ : ℝ := 3 / 5
    let a : ℝ := 44 / 7; let b : ℝ := 428 / 35; let u : ℝ := -1; let v : ℝ := 45 / 16
    let w : ℝ := -225 / 64; let roots : Fin 1 → ℝ := ![15 / 4]
    let ξ₀ := ansatzXi0 α C S ε₁ a b u v w; let ξ₁ := ansatzXi1 α C S ε₁ a b u v w
    let ξ₂ := ansatzXi2 α C S ε₁ a b u w; let δ := ansatzDelta α C S a b u w
    let lam := ansatzLam α ε₁; let β := ansatzBeta α C S a b v w
    (ξ₁ + 2 * lam * (∑ i : Fin 1, roots i) + (1 : ℝ) * ((1 : ℝ) - 1) + 2 * (1 : ℝ) * δ =
        96 / 25) ∧
      (ξ₀ + 2 * lam * (∑ i : Fin 1, roots i ^ 2) +
        2 * (δ + (1 : ℝ) - 1) * (∑ i : Fin 1, roots i) - 2 * (1 : ℝ) * β = -36 / 5) ∧
      ¬ PrintedBetheEquations ξ₀ ξ₁ ξ₂ δ lam β roots := by
  intro α C S ε₁ a b u v w roots ξ₀ ξ₁ ξ₂ δ lam β
  rcases n1_witness_params with ⟨_, hδ, hlam, _, hβ, _, hξ₁, hξ₀⟩
  have hm1 : ξ₁ + 2 * lam * (∑ i : Fin 1, roots i) +
      (1 : ℝ) * ((1 : ℝ) - 1) + 2 * (1 : ℝ) * δ = 96 / 25 := by
    dsimp only [ξ₁, lam, δ]; rw [hξ₁, hlam, hδ]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, roots]; norm_num
  refine ⟨hm1, ?_, fun h ↦ ?_⟩
  · dsimp only [ξ₀, lam, δ, β]; rw [hξ₀, hlam, hδ, hβ]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, roots]; norm_num
  · rcases printedBetheEquations_iff.mp h with ⟨_, h1, _⟩; simp only [Nat.cast_one] at h1; linarith

/-! ### 2. Erratum 2: Typo `b - a cC` in `\mathcal{P}` below Eq. (3.14b) -/

/-- Verbatim printed expression for `v` from Eq. (3.14a) (`\label{vw,nGen}`, `main.tex` L390,
L398), with the extra factor `c` in `b - a * c * C` inside `\mathcal{P}`. -/
def printedPotentialVExpr (α C S ε a b u c : ℝ) {n : ℕ} (roots : Fin n → ℝ) : ℝ :=
  (α * (a * C - b) * (2 * α * u * (b - a * C) - S * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 -
      2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) * ∑ i : Fin n, roots i)) +
    ((n : ℝ) + 1) * S * Real.sqrt (α ^ 2 * (b - a * c * C) ^ 2 / S ^ 2) *
      (3 * S - 2 * α * u * (b - a * C))) / (2 * α * S * (b - a * C) *
    (b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε))

theorem printedPotentialVExpr_def (α C S ε a b u c : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    printedPotentialVExpr α C S ε a b u c roots = (α * (a * C - b) * (2 * α * u * (b - a * C) -
      S * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 - 2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) *
        ∑ i : Fin n, roots i)) + ((n : ℝ) + 1) * S *
      Real.sqrt (α ^ 2 * (b - a * c * C) ^ 2 / S ^ 2) * (3 * S - 2 * α * u * (b - a * C))) /
      (2 * α * S * (b - a * C) * (b - Real.sqrt (1 - ε ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε)) := rfl

@[simp] theorem printedPotentialVExpr_apply (α C S ε a b u c : ℝ) {n : ℕ} (roots : Fin n → ℝ) :
    printedPotentialVExpr α C S ε a b u c roots = (α * (a * C - b) * (2 * α * u * (b - a * C) -
      S * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 3 - 2 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) *
        ∑ i : Fin n, roots i)) + ((n : ℝ) + 1) * S *
      Real.sqrt (α ^ 2 * (b - a * c * C) ^ 2 / S ^ 2) * (3 * S - 2 * α * u * (b - a * C))) /
      (2 * α * S * (b - a * C) * (b - Real.sqrt (1 - ε ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε)) := rfl

/-- Counterexample to the printed `\mathcal{P}` formula (`main.tex` L398): on the realizable
`n = 1` solution, corrected `potentialVExpr` yields `45/16`, whereas `printedPotentialVExpr`
differs from `45/16` both for `c = 1/α = 2` (per `main.tex` L218) and for `c = 0`. -/
theorem erratum2_printedPotentialVExpr_counterexample :
    let roots : Fin 1 → ℝ := ![15 / 4]
    potentialVExpr (1 / 2) (4 / 5) (3 / 5) (3 / 5) (44 / 7) (428 / 35) (-1) roots = 45 / 16 ∧
      printedPotentialVExpr (1 / 2) (4 / 5) (3 / 5) (3 / 5) (44 / 7) (428 / 35) (-1) 2 roots ≠
        45 / 16 ∧
      printedPotentialVExpr (1 / 2) (4 / 5) (3 / 5) (3 / 5) (44 / 7) (428 / 35) (-1) 0 roots ≠
        45 / 16 := by
  intro roots
  have h1 := eq_sqrt_of_sq (x := (1 - (3 / 5 : ℝ) ^ 2) / (1 / 2) ^ 2) (8 / 5)
    (by norm_num) (by norm_num)
  have h2 := eq_sqrt_of_sq (x := 1 - (3 / 5 : ℝ) ^ 2) (4 / 5) (by norm_num) (by norm_num)
  have h3 := eq_sqrt_of_sq (x := ((428 / 35 : ℝ) - 44 / 7 * (4 / 5)) ^ 2 / (3 / 5) ^ 2) 12
    (by norm_num) (by norm_num)
  have h4 := eq_sqrt_of_sq
    (x := (1 / 2 : ℝ) ^ 2 * (428 / 35 - 44 / 7 * (4 / 5)) ^ 2 / (3 / 5) ^ 2) 6
    (by norm_num) (by norm_num)
  have hc2 := eq_sqrt_of_sq
    (x := (1 / 2 : ℝ) ^ 2 * (428 / 35 - 44 / 7 * 2 * (4 / 5)) ^ 2 / (3 / 5) ^ 2) (38 / 21)
    (by norm_num) (by norm_num)
  have hc0 := eq_sqrt_of_sq
    (x := (1 / 2 : ℝ) ^ 2 * (428 / 35 - 44 / 7 * 0 * (4 / 5)) ^ 2 / (3 / 5) ^ 2) (214 / 21)
    (by norm_num) (by norm_num)
  have hsum : (∑ i : Fin 1, roots i) = 15 / 4 := by
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, roots]
  refine ⟨by rw [potentialVExpr_apply, hsum, h1, h2, h3, h4]; norm_num,
    by rw [printedPotentialVExpr_apply, hsum, h1, h2, h3, hc2]; norm_num,
    by rw [printedPotentialVExpr_apply, hsum, h1, h2, h3, hc0]; norm_num⟩

/-! ### 3. Erratum 3: Sign Claims `u, v, w < 0` (Eq. 3.1) and `β < 0` (L296) -/

private lemma xi1_div_sq_eq (α C S ε a b u v δ lam β : ℝ) (hS : S ≠ 0) :
    let k := α * (b - a * C) / S
    zhangXi1 α C S ε a b u v δ lam β / S ^ 2 =
      -2 * v * (a * ε + b) - u ^ 2 * k ^ 2 + u * k + (δ - 1) * δ - 2 * β * lam := by
  intro k; rw [zhangXi1_apply]; dsimp only [k]; field_simp [hS]; ring

private lemma xi0_div_sq_eq (α C S ε a b u v w δ lam γ β : ℝ) (hS : S ≠ 0) :
    let k := α * (b - a * C) / S
    zhangXi0 α C S ε a b u v w δ lam γ β / S ^ 2 =
      -2 * w * (a * ε + b) - 2 * u * v * k ^ 2 + 2 * v * k -
        2 * (β * (δ - 1) + 2 * γ * lam) := by
  intro k; rw [zhangXi0_apply]; dsimp only [k]; field_simp [hS]; ring

private lemma ansatz_params_of_k_neg (α C S a b u v w : ℝ) (hS : S ≠ 0) (hw : w < 0)
    (hk : α * (b - a * C) / S < 0) :
    let k := α * (b - a * C) / S
    ansatzSigma α C S a b w = w * k ∧ ansatzDelta α C S a b u w = u * k ∧
      2 * ansatzGamma α C S a b w = -w * k ∧ ansatzBeta α C S a b v w = -v * k := by
  intro k
  have hk0 : k ≠ 0 := hk.ne
  have hk_id : α * (b - a * C) = k * S := by dsimp only [k]; field_simp [hS]
  have hσ : ansatzSigma α C S a b w = w * k := by
    rw [ansatzSigma_eq_abs, show α * w * (b - a * C) / S = (-w) * (-k) by dsimp only [k]; ring,
      abs_mul, abs_of_pos (neg_pos.mpr hw), abs_of_pos (neg_pos.mpr hk)]; ring
  refine ⟨hσ, ?_, by rw [ansatzGamma_apply, hσ]; ring,
    by rw [ansatzBeta_apply, hσ]; field_simp [hw.ne]⟩
  rw [ansatzDelta_apply, hσ, show α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) =
    w * (k * S) * (2 * u * (k * S) - 3 * S) by rw [← hk_id]; ring]
  field_simp [hw.ne, hk0, hS]; ring

private lemma ansatz_params_of_k_pos (α C S a b u v w : ℝ) (hS : S ≠ 0) (hw : w < 0)
    (hk : 0 < α * (b - a * C) / S) :
    let k := α * (b - a * C) / S
    ansatzSigma α C S a b w = -w * k ∧ ansatzDelta α C S a b u w = 3 - u * k ∧
      2 * ansatzGamma α C S a b w = w * k ∧ ansatzBeta α C S a b v w = v * k := by
  intro k
  have hk0 : k ≠ 0 := hk.ne'
  have hk_id : α * (b - a * C) = k * S := by dsimp only [k]; field_simp [hS]
  have hσ : ansatzSigma α C S a b w = -w * k := by
    rw [ansatzSigma_eq_abs, show α * w * (b - a * C) / S = (-w) * (-k) by dsimp only [k]; ring,
      abs_mul, abs_of_pos (neg_pos.mpr hw), abs_neg, abs_of_pos hk]
  refine ⟨hσ, ?_, by rw [ansatzGamma_apply, hσ]; ring,
    by rw [ansatzBeta_apply, hσ]; field_simp [hw.ne]⟩
  rw [ansatzDelta_apply, hσ, show α * w * (b - a * C) * (2 * α * u * (b - a * C) - 3 * S) =
    w * (k * S) * (2 * u * (k * S) - 3 * S) by rw [← hk_id]; ring]
  field_simp [hw.ne, hk0, hS]; ring

/-- General `n = 1` incompatibility theorem against Eqs. (3.1) and (3.4) (`main.tex` L269, L296):
for any nonzero `α, S, b - a C, r₁` with `u < 0`, `w < 0`, and `ε^2 ≤ 1`, any solution of the
`n = 1` Bethe equations (`IsCorrectedBetheEquations` and `IsBetheRootSystem`) forces `v > 0` and
`β > 0`. -/
theorem no_neg_v_for_first_excited_bethe (α C S ε a b u v w r₁ : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hbaC : b - a * C ≠ 0) (hu : u < 0) (hw : w < 0)
    (hε : ε ^ 2 ≤ 1) (hr₁ : r₁ ≠ 0)
    (hbethe : IsCorrectedBetheEquations S (ansatzXi0 α C S ε a b u v w)
        (ansatzXi1 α C S ε a b u v w) (ansatzXi2 α C S ε a b u w) (ansatzDelta α C S a b u w)
        (ansatzLam α ε) (ansatzBeta α C S a b v w) ![r₁] ∧
      IsBetheRootSystem (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
        (ansatzBeta α C S a b v w) ![r₁]) :
    0 < v ∧ 0 < ansatzBeta α C S a b v w ∧ ¬ v ≤ 0 ∧ ¬ ansatzBeta α C S a b v w ≤ 0 := by
  set s : ℝ := -u; set k : ℝ := α * (b - a * C) / S
  set δ := ansatzDelta α C S a b u w; set lam := ansatzLam α ε
  set γ := ansatzGamma α C S a b w; set β := ansatzBeta α C S a b v w
  have hs : 0 < s := neg_pos.mpr hu; have hk_ne : k ≠ 0 := div_ne_zero (mul_ne_zero hα hbaC) hS
  have hu_eq : u = -s := by dsimp only [s]; ring
  rcases hbethe with ⟨hCBE, hBR⟩
  rcases isCorrectedBetheEquations_iff.mp hCBE with ⟨heq1, heq2, heq3⟩
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one] at heq1 heq2 heq3
  have haεb : a * ε + b = -(δ + 1) * lam / s := by
    rw [ansatzXi2_def] at heq1; rw [zhangXi2_apply] at heq1
    have h1 : 2 * (δ + 1) * lam + 2 * s * (a * ε + b) = 0 := by
      dsimp only [s]; change 2 * δ * lam - 2 * u * (a * ε + b) + 2 * 1 * lam = 0 at heq1
      linear_combination heq1
    field_simp [hs.ne']; linarith
  have hroot : lam * r₁ ^ 3 + δ * r₁ ^ 2 - β * r₁ - 2 * γ = 0 := by
    have hr0 := (isBetheRootSystem_iff.mp hBR) 0
    rw [show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty, zero_add,
      Matrix.cons_val_zero] at hr0
    exact (div_eq_zero_iff.mp hr0).resolve_right (pow_ne_zero 3 hr₁)
  have hxi1 : ansatzXi1 α C S ε a b u v w / S ^ 2 =
      -2 * v * (a * ε + b) - u ^ 2 * k ^ 2 + u * k + (δ - 1) * δ - 2 * β * lam :=
    xi1_div_sq_eq α C S ε a b u v δ lam β hS
  have hxi0 : ansatzXi0 α C S ε a b u v w / S ^ 2 =
      -2 * w * (a * ε + b) - 2 * u * v * k ^ 2 + 2 * v * k - 2 * (β * (δ - 1) + 2 * γ * lam) :=
    xi0_div_sq_eq α C S ε a b u v w δ lam γ β hS
  have hlam_sq : lam ^ 2 = (1 - ε ^ 2) / α ^ 2 := ansatzLam_sq hε
  have hv_pos : 0 < v := by
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · rcases ansatz_params_of_k_neg α C S a b u v w hS hw hk_neg with ⟨_, hδ, h2γ, hβ⟩
      change δ = u * k at hδ; change 2 * γ = -w * k at h2γ; change β = -v * k at hβ
      have hlam_rel : lam * (r₁ + v / s) - s * k = 0 := by
        rw [show lam * (r₁ + v / s) - s * k = (ansatzXi1 α C S ε a b u v w / S ^ 2 +
            2 * lam * r₁ + 1 * (1 - 1) + 2 * 1 * δ) / 2 by
          rw [hxi1, haεb, hδ, hβ, hu_eq]; field_simp [hs.ne']; ring, heq2, zero_div]
      have hlam_ne : lam ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul, zero_sub] at hlam_rel; linarith [mul_neg_of_pos_of_neg hs hk_neg]
      have hrel3 : lam * (r₁ ^ 2 + w / s) - s * k * r₁ + v * k = 0 := by
        rw [show lam * (r₁ ^ 2 + w / s) - s * k * r₁ + v * k = (ansatzXi0 α C S ε a b u v w /
            S ^ 2 + 2 * lam * r₁ ^ 2 + 2 * (δ + 1 - 1) * r₁ - 2 * 1 * β) / 2 by
          rw [hxi0, haεb, hδ, h2γ, hβ, hu_eq]; field_simp [hs.ne']; ring, heq3, zero_div]
      have hw0 : lam * (s * w + v ^ 2) / s ^ 2 = 0 := by
        rw [show lam * (s * w + v ^ 2) / s ^ 2 = (lam * (r₁ ^ 2 + w / s) - s * k * r₁ + v * k) +
            (s * k - lam * (r₁ + v / s)) * (r₁ - v / s) by field_simp [hs.ne']; ring,
          hrel3, show s * k - lam * (r₁ + v / s) = 0 by linarith]; ring
      have hw1 : s * w + v ^ 2 = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hw0).resolve_right
        (pow_ne_zero 2 hs.ne'))).resolve_left hlam_ne
      have hw_eq : w = -v ^ 2 / s := by field_simp [hs.ne']; linarith
      rw [hδ, hβ, h2γ, hu_eq, hw_eq] at hroot
      have hv_cube : lam * (v / s) ^ 3 = 0 := by
        rw [show lam * (v / s) ^ 3 =
            -(lam * r₁ ^ 3 + -s * k * r₁ ^ 2 - -v * k * r₁ - -(-v ^ 2 / s) * k) +
              (lam * (r₁ + v / s) - s * k) * (r₁ ^ 2 - v / s * r₁ + (v / s) ^ 2) by
            field_simp [hs.ne']; ring, hroot, hlam_rel]; ring
      have hv0 : v = 0 := (div_eq_zero_iff.mp (eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp hv_cube).resolve_left hlam_ne))).resolve_right hs.ne'
      rw [hv0] at hw_eq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
        at hw_eq
      exact absurd hw_eq hw.ne
    · rcases ansatz_params_of_k_pos α C S a b u v w hS hw hk_pos with ⟨_, hδ, h2γ, hβ⟩
      change δ = 3 - u * k at hδ; change 2 * γ = w * k at h2γ; change β = v * k at hβ
      have hδ_s : δ = 3 + s * k := by rw [hδ, hu_eq]; ring
      have heq2_s : lam * (r₁ + 4 * v / s) + 6 + 3 * (s * k) = 0 := by
        rw [show lam * (r₁ + 4 * v / s) + 6 + 3 * (s * k) = (ansatzXi1 α C S ε a b u v w /
            S ^ 2 + 2 * lam * r₁ + 1 * (1 - 1) + 2 * 1 * δ) / 2 by
          rw [hxi1, haεb, hδ_s, hβ, hu_eq]; field_simp [hs.ne']; ring, heq2, zero_div]
      have hlam_ne : lam ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul, zero_add] at heq2_s; linarith [show 0 < 6 + 3 * (s * k) by positivity]
      have hL_pos : 0 < -lam := by
        dsimp only [lam]; rw [ansatzLam_apply, neg_neg, Real.sqrt_pos, ← hlam_sq]
        exact sq_pos_iff.mpr hlam_ne
      set L : ℝ := -lam; set K : ℝ := s * k; set R : ℝ := L * r₁
      set t : ℝ := -4 * (L / s) * v; set W : ℝ := L ^ 2 / s * w
      have hK_pos : 0 < K := mul_pos hs hk_pos
      have hlam_eq : lam = -L := by dsimp only [L]; ring
      have hr₁_eq : r₁ = R / L := by dsimp only [R]; field_simp [hL_pos.ne']
      have hv_eq : v = -s / (4 * L) * t := by dsimp only [t]; field_simp [hL_pos.ne', hs.ne']
      have hw_eq : w = s / L ^ 2 * W := by dsimp only [W]; field_simp [hL_pos.ne', hs.ne']
      have hk_eq : k = K / s := by dsimp only [K]; field_simp [hs.ne']
      have hR_eq : R = t + 3 * K + 6 := by
        rw [← sub_eq_zero, show R - (t + 3 * K + 6) = -(lam * (r₁ + 4 * v / s) + 6 + 3 * (s * k))
          by rw [hlam_eq, hr₁_eq, hv_eq, hk_eq]; field_simp [hL_pos.ne', hs.ne']; ring,
          heq2_s, neg_zero]
      have hW_eq : 4 * W = -R ^ 2 + (3 + K) * R + K / 2 * t := by
        rw [← sub_eq_zero, show 4 * W - (-R ^ 2 + (3 + K) * R + K / 2 * t) = -(L / 2) *
            (ansatzXi0 α C S ε a b u v w / S ^ 2 + 2 * lam * r₁ ^ 2 +
              2 * (δ + 1 - 1) * r₁ - 2 * 1 * β) by
          rw [hxi0, haεb, hδ_s, h2γ, hβ, hu_eq, hlam_eq, hr₁_eq, hv_eq, hw_eq, hk_eq]
          field_simp [hL_pos.ne', hs.ne']; ring, heq3, mul_zero]
      have hpoly_R : -4 * R ^ 3 + 4 * (3 + K) * R ^ 2 + K * t * R - K * (4 * W) = 0 := by
        rw [show -4 * R ^ 3 + 4 * (3 + K) * R ^ 2 + K * t * R - K * (4 * W) =
            4 * L ^ 2 * (lam * r₁ ^ 3 + δ * r₁ ^ 2 - β * r₁ - 2 * γ) by
          rw [hδ_s, hβ, h2γ, hlam_eq, hr₁_eq, hv_eq, hw_eq, hk_eq]
          field_simp [hL_pos.ne', hs.ne']; ring, hroot, mul_zero]
      have hpoly_t : -(6 + 3 * K) * (24 + 11 * K) * (3 + 2 * K) -
          (288 + 297 * K + 153 / 2 * K ^ 2) * t - (60 + 30 * K) * t ^ 2 - 4 * t ^ 3 = 0 := by
        rw [hW_eq, hR_eq] at hpoly_R; linear_combination hpoly_R
      by_contra hv_le
      have ht_nonneg : 0 ≤ t := by
        dsimp only [t]; exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_pos hL_pos hs).le) (not_lt.mp hv_le)
      linarith [show 0 < (6 + 3 * K) * (24 + 11 * K) * (3 + 2 * K) by positivity,
        show 0 ≤ (288 + 297 * K + 153 / 2 * K ^ 2) * t by positivity,
        show 0 ≤ (60 + 30 * K) * t ^ 2 by positivity, show 0 ≤ 4 * t ^ 3 by positivity]
  have hβ_pos : 0 < β := by
    dsimp only [β]; rw [ansatzBeta_apply]
    exact mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hv_pos hw))
      (ansatzSigma_pos hα hS hw.ne hbaC)
  exact ⟨hv_pos, hβ_pos, not_le_of_gt hv_pos, not_le_of_gt hβ_pos⟩

/-- General `n = 0` incompatibility theorem: whenever `u < 0`, `w < 0`, `ε^2 ≤ 1`, and
`α S (b - a C) > 0`, any solution of the `n = 0` Bethe equations forces `v > 0` and `β > 0`. -/
theorem pos_v_of_ground_state_pos_k (α C S ε a b u v w : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hu : u < 0) (hw : w < 0)
    (hk : 0 < α * S * (b - a * C)) (hε : ε ^ 2 ≤ 1)
    (hbethe : IsCorrectedBetheEquations S (ansatzXi0 α C S ε a b u v w)
        (ansatzXi1 α C S ε a b u v w) (ansatzXi2 α C S ε a b u w) (ansatzDelta α C S a b u w)
        (ansatzLam α ε) (ansatzBeta α C S a b v w) (Fin.elim0 : Fin 0 → ℝ)) :
    0 < v ∧ 0 < ansatzBeta α C S a b v w ∧ ¬ v ≤ 0 ∧ ¬ ansatzBeta α C S a b v w ≤ 0 := by
  set k : ℝ := α * (b - a * C) / S; set s : ℝ := -u
  have hs : 0 < s := neg_pos.mpr hu
  have hk_pos : 0 < k := by
    rw [show k = α * S * (b - a * C) / S ^ 2 by dsimp only [k]; field_simp [hS]]
    exact div_pos hk (sq_pos_iff.mpr hS)
  have hbaC : b - a * C ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; exact lt_irrefl 0 hk
  rcases isCorrectedBetheEquations_iff.mp hbethe with ⟨heq1, heq2, _⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero, zero_sub,
    zero_mul] at heq1 heq2
  rcases ansatz_params_of_k_pos α C S a b u v w hS hw hk_pos with ⟨_, hδ, _, hβ⟩
  change ansatzDelta α C S a b u w = 3 - u * k at hδ
  change ansatzBeta α C S a b v w = v * k at hβ
  have hxi1 : ansatzXi1 α C S ε a b u v w / S ^ 2 =
      -2 * v * (a * ε + b) - u ^ 2 * k ^ 2 + u * k +
        (ansatzDelta α C S a b u w - 1) * ansatzDelta α C S a b u w -
        2 * ansatzBeta α C S a b v w * ansatzLam α ε :=
    xi1_div_sq_eq α C S ε a b u v (ansatzDelta α C S a b u w) (ansatzLam α ε)
      (ansatzBeta α C S a b v w) hS
  have hu_eq : u = -s := by dsimp only [s]; ring
  have haεb : a * ε + b = -(ansatzDelta α C S a b u w) * ansatzLam α ε / s := by
    rw [ansatzXi2_def] at heq1; rw [zhangXi2_apply] at heq1
    have h1 : 2 * ansatzDelta α C S a b u w * ansatzLam α ε + 2 * s * (a * ε + b) = 0 := by
      dsimp only [s]; linear_combination heq1
    field_simp [hs.ne']; linarith
  have hrel : 6 + 4 * (s * k) + 6 * v * ansatzLam α ε / s = 0 := by
    rw [← heq2, hxi1, haεb, hδ, hβ, hu_eq]; field_simp [hs.ne']; ring
  have hlam_ne : ansatzLam α ε ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_div, add_zero] at hrel
    linarith [show 0 < 6 + 4 * (s * k) by positivity]
  have hlam_neg : ansatzLam α ε < 0 := by
    rw [ansatzLam_apply, neg_lt_zero, Real.sqrt_pos, ← ansatzLam_sq hε]
    exact sq_pos_iff.mpr hlam_ne
  have hvlam : v * ansatzLam α ε < 0 := by
    have h2 : v * ansatzLam α ε = -(6 + 4 * (s * k)) * s / 6 := by
      field_simp [hs.ne'] at hrel ⊢; linarith
    rw [h2]; nlinarith [show 0 < 6 + 4 * (s * k) by positivity]
  have hv_pos : 0 < v := by nlinarith
  have hβ_pos : 0 < ansatzBeta α C S a b v w := by
    rw [ansatzBeta_apply]
    exact mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hv_pos hw))
      (ansatzSigma_pos hα hS hw.ne hbaC)
  exact ⟨hv_pos, hβ_pos, not_le_of_gt hv_pos, not_le_of_gt hβ_pos⟩

/-- Concrete `n = 0` bound-state solution illustrating `pos_v_of_ground_state_pos_k` with
`v = 25/24 > 0` and `β = 25/12 > 0`. -/
theorem erratum3_ground_state_pos_v_witness :
    let α : ℝ := 1; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5; let ε₀ : ℝ := 3 / 5
    let a : ℝ := 26 / 7; let b : ℝ := 146 / 35; let u : ℝ := -1 / 2
    let v : ℝ := 25 / 24; let w : ℝ := -125 / 288
    let ρ₁ := generalWavefunction α C S ε₀ a b u v w (Fin.elim0 : Fin 0 → ℝ)
    u < 0 ∧ w < 0 ∧ 0 < α * S * (b - a * C) ∧ 0 < v ∧
      ansatzBeta α C S a b v w = 25 / 12 ∧ 0 < ansatzBeta α C S a b v w ∧
      IsCorrectedBetheEquations S (ansatzXi0 α C S ε₀ a b u v w) (ansatzXi1 α C S ε₀ a b u v w)
        (ansatzXi2 α C S ε₀ a b u w) (ansatzDelta α C S a b u w) (ansatzLam α ε₀)
        (ansatzBeta α C S a b v w) (Fin.elim0 : Fin 0 → ℝ) ∧
      IsQuantumDiracEq α C S ε₀ a b u v w ρ₁ (Set.Ioi 0) ∧
      MeasureTheory.MemLp ρ₁ 2 (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  intro α C S ε₀ a b u v w ρ₁
  have hσ : ansatzSigma α C S a b w = 125 / 144 := by
    rw [ansatzSigma_apply]
    exact eq_sqrt_of_sq (125 / 144) (by norm_num) (by dsimp only [α, C, S, a, b, w]; norm_num)
  have hδ : ansatzDelta α C S a b u w = 4 := by
    rw [ansatzDelta_apply, hσ]; dsimp only [α, C, S, a, b, u, w]; norm_num
  have hlam : ansatzLam α ε₀ = -4 / 5 := by
    rw [ansatzLam_apply, eq_sqrt_of_sq (4 / 5) (by norm_num) (by dsimp only [α, ε₀]; norm_num)]
    norm_num
  have hγ : ansatzGamma α C S a b w = -125 / 288 := by rw [ansatzGamma_apply, hσ]; norm_num
  have hβ : ansatzBeta α C S a b v w = 25 / 12 := by
    rw [ansatzBeta_apply, hσ]; dsimp only [v, w]; norm_num
  have hξ₂ : ansatzXi2 α C S ε₀ a b u w = 0 := by
    rw [ansatzXi2_def, zhangXi2_apply, hδ, hlam]; dsimp only [ε₀, a, b, u]; norm_num
  have hξ₁ : ansatzXi1 α C S ε₀ a b u v w = 0 := by
    rw [ansatzXi1_def, zhangXi1_apply, hδ, hlam, hβ]
    dsimp only [α, C, S, ε₀, a, b, u, v]; norm_num
  have hξ₀ : ansatzXi0 α C S ε₀ a b u v w = 0 := by
    rw [ansatzXi0_def, zhangXi0_apply, hδ, hlam, hγ, hβ]
    dsimp only [α, C, S, ε₀, a, b, u, v, w]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hβ, by rw [hβ]; norm_num,
    by rw [isCorrectedBetheEquations_iff, hξ₂, hξ₁, hξ₀]; simp,
    isQuantumDiracEq_zero_of_xi α C S ε₀ a b u v w (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hξ₂ hξ₁ hξ₀,
    generalWavefunction_memLp_two α C S ε₀ a b u v w (Fin.elim0 : Fin 0 → ℝ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample showing that `n = 0` with `u, v, w < 0` and `β < 0` can solve the
Dirac equations and lie in `L^2((0, ∞))` while making the denominators of Eqs. (3.19a)–(3.19b)
vanish (`0 / 0`). -/
theorem erratum3_ground_state_neg_signs_zero_denom :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5; let ε₀ : ℝ := 3 / 5
    let a : ℝ := 2; let b : ℝ := 2 / 5; let u : ℝ := -1; let v : ℝ := -2; let w : ℝ := -3
    let ρ₁ := generalWavefunction α C S ε₀ a b u v w (Fin.elim0 : Fin 0 → ℝ)
    u < 0 ∧ v < 0 ∧ w < 0 ∧ ansatzBeta α C S a b v w < 0 ∧
      b - Real.sqrt (1 - ε₀ ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε₀ = 0 ∧
      2 * α * S * (b - a * C) *
        (a * ε₀ + b - Real.sqrt (1 - ε₀ ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2)) = 0 ∧
      2 * Real.sqrt (α ^ 2 * (1 - ε₀ ^ 2)) * (b - a * C) ^ 2 -
        2 * (a * ε₀ + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = 0 ∧
      IsCorrectedBetheEquations S (ansatzXi0 α C S ε₀ a b u v w) (ansatzXi1 α C S ε₀ a b u v w)
        (ansatzXi2 α C S ε₀ a b u w) (ansatzDelta α C S a b u w) (ansatzLam α ε₀)
        (ansatzBeta α C S a b v w) (Fin.elim0 : Fin 0 → ℝ) ∧
      IsQuantumDiracEq α C S ε₀ a b u v w ρ₁ (Set.Ioi 0) ∧
      MeasureTheory.MemLp ρ₁ 2 (MeasureTheory.volume.restrict (Set.Ioi 0)) ∧
      ∃ η : ℝ, Real.cos (2 * η) = C ∧ Real.sin (2 * η) = S ∧
        IsReducedDiracEq α η ε₀ a b (quantumCorrectedPotential u v w) ρ₁ (Set.Ioi 0) ∧
        ∀ κ : ℝ,
          let V := fun r ↦ a * quantumCorrectedPotential u v w r
          let U := fun r ↦ b * quantumCorrectedPotential u v w r
          let ρ₂ := secondComponentFromFirst α η ε₀ V U ρ₁
          IsDiracRadialSystem α κ ε₀ V U (diracVectorPotential α η κ V U)
            (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
            (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) := by
  intro α C S ε₀ a b u v w ρ₁
  have hσ : ansatzSigma α C S a b w = 3 := by
    rw [ansatzSigma_apply]
    exact eq_sqrt_of_sq 3 (by norm_num) (by dsimp only [α, C, S, a, b, w]; norm_num)
  have hδ : ansatzDelta α C S a b u w = 1 := by
    rw [ansatzDelta_apply, hσ]; dsimp only [α, C, S, a, b, u, w]; norm_num
  have hlam : ansatzLam α ε₀ = -8 / 5 := by
    rw [ansatzLam_apply, eq_sqrt_of_sq (8 / 5) (by norm_num) (by dsimp only [α, ε₀]; norm_num)]
    norm_num
  have hγ : ansatzGamma α C S a b w = -3 / 2 := by rw [ansatzGamma_apply, hσ]
  have hβ : ansatzBeta α C S a b v w = -2 := by
    rw [ansatzBeta_apply, hσ]; dsimp only [v, w]; norm_num
  have hξ₂ : ansatzXi2 α C S ε₀ a b u w = 0 := by
    rw [ansatzXi2_def, zhangXi2_apply, hδ, hlam]; dsimp only [ε₀, a, b, u]; norm_num
  have hξ₁ : ansatzXi1 α C S ε₀ a b u v w = 0 := by
    rw [ansatzXi1_def, zhangXi1_apply, hδ, hlam, hβ]
    dsimp only [α, C, S, ε₀, a, b, u, v]; norm_num
  have hξ₀ : ansatzXi0 α C S ε₀ a b u v w = 0 := by
    rw [ansatzXi0_def, zhangXi0_apply, hδ, hlam, hγ, hβ]
    dsimp only [α, C, S, ε₀, a, b, u, v, w]; norm_num
  have hD0 : b - Real.sqrt (1 - ε₀ ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε₀ = 0 := by
    rw [eq_sqrt_of_sq (4 / 5) (by norm_num) (by dsimp only [ε₀]; norm_num),
      eq_sqrt_of_sq 2 (by norm_num) (by dsimp only [a, b, C, S]; norm_num)]
    dsimp only [a, b, ε₀]; norm_num
  have hq := isQuantumDiracEq_zero_of_xi α C S ε₀ a b u v w
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hξ₂ hξ₁ hξ₀
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hβ]; norm_num, hD0,
    by rw [show a * ε₀ + b - Real.sqrt (1 - ε₀ ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) = 0
      by linarith, mul_zero], ?_, by rw [isCorrectedBetheEquations_iff, hξ₂, hξ₁, hξ₀]; simp, hq,
    generalWavefunction_memLp_two α C S ε₀ a b u v w (Fin.elim0 : Fin 0 → ℝ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    reduced_and_radial_of_quantum_four_fifths (Fin.elim0 : Fin 0 → ℝ) (by norm_num)
      (by dsimp only [ε₀]; norm_num) hq⟩
  rw [eq_sqrt_of_sq (2 / 5) (by norm_num) (by dsimp only [α, ε₀]; norm_num),
    eq_sqrt_of_sq (9 / 25) (by norm_num) (by dsimp only [α, S, a, b, C]; norm_num)]
  dsimp only [a, b, C, ε₀]; norm_num

/-! ### 4. Erratum 4: Coulomb Specialization Eqs. (3.24)–(3.25) -/

/-- Verbatim printed Coulomb auxiliary parameter `\mathcal{A}` in Eq. (3.24,
`main.tex` L502). -/
def printedCoulombAuxA (S u : ℝ) : ℝ := 3 * S ^ 2 / (2 * Real.sqrt (u ^ 2))

theorem printedCoulombAuxA_def (S u : ℝ) :
    printedCoulombAuxA S u = 3 * S ^ 2 / (2 * Real.sqrt (u ^ 2)) := rfl

@[simp] theorem printedCoulombAuxA_apply (S u : ℝ) :
    printedCoulombAuxA S u = 3 * S ^ 2 / (2 * Real.sqrt (u ^ 2)) := rfl

/-- Verbatim printed Coulomb auxiliary parameter `\mathcal{B}` in Eq. (3.24,
`main.tex` L503). -/
def printedCoulombAuxB (α C S a b u : ℝ) : ℝ := 3 * α * S * (b - a * C) - 9 * S ^ 2 / (2 * u)

theorem printedCoulombAuxB_def (α C S a b u : ℝ) :
    printedCoulombAuxB α C S a b u = 3 * α * S * (b - a * C) - 9 * S ^ 2 / (2 * u) := rfl

@[simp] theorem printedCoulombAuxB_apply (α C S a b u : ℝ) :
    printedCoulombAuxB α C S a b u = 3 * α * S * (b - a * C) - 9 * S ^ 2 / (2 * u) := rfl

/-- Verbatim printed Coulomb ground-state energy `\epsilon_0^C(u; a, b, C, S, \alpha)` in
Eq. (3.25, `main.tex` L508–509). -/
def printedCoulombEnergy (plus : Bool) (u a b C S α : ℝ) : ℝ :=
  let F := 3 * S - 2 * α * u * (b - a * C)
  (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 + (if plus then 1 else -1) * u ^ 2 *
    Real.sqrt (4 * α ^ 2 * S ^ 2 * (a ^ 2 - b ^ 2) * (F * |u| + 3 * S * u) ^ 2 +
      (F + 3 * S * Real.sign u) ^ 4)) /
    (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 + (F * |u| + 3 * S * u) ^ 2)

theorem printedCoulombEnergy_def (plus : Bool) (u a b C S α : ℝ) :
    printedCoulombEnergy plus u a b C S α = let F := 3 * S - 2 * α * u * (b - a * C)
      (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 + (if plus then 1 else -1) * u ^ 2 *
        Real.sqrt (4 * α ^ 2 * S ^ 2 * (a ^ 2 - b ^ 2) * (F * |u| + 3 * S * u) ^ 2 +
          (F + 3 * S * Real.sign u) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 + (F * |u| + 3 * S * u) ^ 2) := rfl

@[simp] theorem printedCoulombEnergy_apply (plus : Bool) (u a b C S α : ℝ) :
    printedCoulombEnergy plus u a b C S α = let F := 3 * S - 2 * α * u * (b - a * C)
      (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 + (if plus then 1 else -1) * u ^ 2 *
        Real.sqrt (4 * α ^ 2 * S ^ 2 * (a ^ 2 - b ^ 2) * (F * |u| + 3 * S * u) ^ 2 +
          (F + 3 * S * Real.sign u) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 + (F * |u| + 3 * S * u) ^ 2) := rfl

/-- Verbatim printed specialized Coulomb energy `\epsilon_0^C(1; Z, b, C, S, \alpha)` at `u = 1`,
`a = Z` (`\label{n0Energsimpv01}`, `main.tex` L514). -/
def printedCoulombEnergyUnit (plus : Bool) (Z b C S α : ℝ) : ℝ :=
  (-α ^ 2 * b * S ^ 2 * Z + (if plus then 1 else -1) *
    Real.sqrt ((-α * b + α * C * Z + 3 * S) ^ 2 *
      (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + (-α * b + α * C * Z + 3 * S) ^ 2))) /
    (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9))

theorem printedCoulombEnergyUnit_def (plus : Bool) (Z b C S α : ℝ) :
    printedCoulombEnergyUnit plus Z b C S α = (-α ^ 2 * b * S ^ 2 * Z + (if plus then 1 else -1) *
      Real.sqrt ((-α * b + α * C * Z + 3 * S) ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) +
        (-α * b + α * C * Z + 3 * S) ^ 2))) /
      (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) := rfl

@[simp] theorem printedCoulombEnergyUnit_apply (plus : Bool) (Z b C S α : ℝ) :
    printedCoulombEnergyUnit plus Z b C S α = (-α ^ 2 * b * S ^ 2 * Z + (if plus then 1 else -1) *
      Real.sqrt ((-α * b + α * C * Z + 3 * S) ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) +
        (-α * b + α * C * Z + 3 * S) ^ 2))) /
      (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) := rfl

/-- Exact algebraic equivalence between `printedCoulombEnergy` at `u = 1, a = Z` and
`printedCoulombEnergyUnit`. -/
theorem printedCoulombEnergy_one_eq_unit (plus : Bool) (Z b C S α : ℝ) :
    printedCoulombEnergy plus 1 Z b C S α = printedCoulombEnergyUnit plus Z b C S α := by
  simp only [printedCoulombEnergy_apply, printedCoulombEnergyUnit_apply, abs_one, Real.sign_one]
  rw [show 4 * α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) * ((3 * S - 2 * α * 1 * (b - Z * C)) * 1 +
      3 * S * 1) ^ 2 + (3 * S - 2 * α * 1 * (b - Z * C) + 3 * S * 1) ^ 4 =
      4 ^ 2 * ((-α * b + α * C * Z + 3 * S) ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) +
        (-α * b + α * C * Z + 3 * S) ^ 2)) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num),
    show 4 * Z ^ 2 * α ^ 2 * S ^ 2 * (1 : ℝ) ^ 4 + ((3 * S - 2 * α * 1 * (b - Z * C)) * 1 +
      3 * S * 1) ^ 2 = 4 * (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 +
        S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) by ring,
    show -4 * Z * α ^ 2 * b * S ^ 2 * (1 : ℝ) ^ 4 + (if plus then 1 else -1) * (1 : ℝ) ^ 2 *
      (4 * Real.sqrt ((-α * b + α * C * Z + 3 * S) ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) +
        (-α * b + α * C * Z + 3 * S) ^ 2))) = 4 * (-α ^ 2 * b * S ^ 2 * Z +
      (if plus then 1 else -1) * Real.sqrt ((-α * b + α * C * Z + 3 * S) ^ 2 *
        (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + (-α * b + α * C * Z + 3 * S) ^ 2))) by ring,
    mul_div_mul_left _ _ (by norm_num)]

/-- For pure Coulomb `z(r) = u / r`, the `k > 0` exponent `δ = 3 - u α (b - a C) / S` satisfies
the Coulomb ODE indicial relation iff `(b - a C)α = 3 S / (2 u)`. -/
theorem coulomb_indicial_iff_param_relation (α C S a b u : ℝ) (hS : S ≠ 0) (hu : u ≠ 0) :
    let δ := 3 - u * α * (b - a * C) / S
    (δ * (δ - 1) - α / S * (a * C - b) * u - α ^ 2 / S ^ 2 * (a * C - b) ^ 2 * u ^ 2 = 0) ↔
      (b - a * C) * α = 3 * S / (2 * u) := by
  intro δ
  rw [show δ * (δ - 1) - α / S * (a * C - b) * u - α ^ 2 / S ^ 2 * (a * C - b) ^ 2 * u ^ 2 =
      -4 * u / S * ((b - a * C) * α - 3 * S / (2 * u)) by
      dsimp only [δ]; field_simp [hS, hu]; ring,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero (by norm_num) hu) hS), sub_eq_zero]

/-- On `u = -1, a = 3, b = 1, C = 4/5, S = 3/5, α = 1/2` (admissible off
`(b - a C)α = 3 S / (2 u)`), `printedCoulombAuxA` and `printedCoulombAuxB` disagree with
`auxA` and `auxB`, and the Coulomb ODE indicial relation fails. -/
theorem erratum4_coulomb_aux_and_indicial_counterexample :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5
    let a : ℝ := 3; let b : ℝ := 1; let u : ℝ := -1; let δ := 3 - u * α * (b - a * C) / S
    0 ≤ generalEnergyRadicand α C S a b u 0 ∧ (b - a * C) * α ≠ 3 * S / (2 * u) ∧
      printedCoulombAuxA S u ≠ auxA α C S a b ∧
      printedCoulombAuxB α C S a b u ≠ auxB α C S a b u ∧
      δ * (δ - 1) - α / S * (a * C - b) * u - α ^ 2 / S ^ 2 * (a * C - b) ^ 2 * u ^ 2 ≠ 0 := by
  intro α C S a b u δ
  have hA : auxA α C S a b = 21 / 50 := by
    rw [auxA_apply]
    exact eq_sqrt_of_sq (21 / 50) (by norm_num) (by dsimp only [α, C, S, a, b]; norm_num)
  have hAp : printedCoulombAuxA S u = 27 / 50 := by
    rw [printedCoulombAuxA_apply, eq_sqrt_of_sq 1 (by norm_num) (by dsimp only [u]; norm_num)]
    dsimp only [S]; norm_num
  refine ⟨by rw [generalEnergyRadicand_apply]; dsimp only [α, C, S, a, b, u]; positivity,
    by dsimp only [b, a, C, α, S, u]; norm_num, by rw [hA, hAp]; norm_num,
    by rw [printedCoulombAuxB_apply, auxB_apply]; dsimp only [α, C, S, a, b, u]; norm_num,
    by dsimp only [δ, u, α, b, a, C, S]; norm_num⟩

/-- On `u = -1, a = -3, b = -1, C = 4/5, S = 3/5, α = 1/2`, `printedCoulombAuxA`,
`printedCoulombAuxB`, `printedCoulombEnergy`, and the Coulomb ODE indicial relation all disagree
with the exact general solution. -/
theorem erratum4_coulomb_neg_u_energy_counterexample :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5
    let a : ℝ := -3; let b : ℝ := -1; let u : ℝ := -1; let δ := 3 - u * α * (b - a * C) / S
    0 ≤ generalEnergyRadicand α C S a b u 0 ∧ (b - a * C) * α ≠ 3 * S / (2 * u) ∧
      printedCoulombAuxA S u ≠ auxA α C S a b ∧
      printedCoulombAuxB α C S a b u ≠ auxB α C S a b u ∧
      printedCoulombEnergy true u a b C S α ≠ generalEnergy true α C S a b u 0 ∧
      δ * (δ - 1) - α / S * (a * C - b) * u - α ^ 2 / S ^ 2 * (a * C - b) ^ 2 * u ^ 2 ≠ 0 := by
  intro α C S a b u δ
  have hA : auxA α C S a b = 21 / 50 := by
    rw [auxA_apply]
    exact eq_sqrt_of_sq (21 / 50) (by norm_num) (by dsimp only [α, C, S, a, b]; norm_num)
  have hB : auxB α C S a b u = -56 / 25 := by
    rw [auxB_apply]; dsimp only [α, C, S, a, b, u]; norm_num
  have hAp : printedCoulombAuxA S u = 27 / 50 := by
    rw [printedCoulombAuxA_apply, eq_sqrt_of_sq 1 (by norm_num) (by dsimp only [u]; norm_num)]
    dsimp only [S]; norm_num
  have hpE : printedCoulombEnergy true u a b C S α = 5 / 13 := by
    rw [printedCoulombEnergy_apply]; dsimp only [u, a, b, C, S, α]
    rw [Real.sign_of_neg (by norm_num), show abs (-1 : ℝ) = 1 by norm_num,
      eq_sqrt_of_sq (77 / 25) (by norm_num) (by norm_num)]; norm_num
  have hE_ne : printedCoulombEnergy true u a b C S α ≠ generalEnergy true α C S a b u 0 := by
    rw [hpE, generalEnergy_true, generalEnergyRadicand_apply, generalEnergyDenom_apply, hA, hB]
    intro heq; dsimp only [α, a, b, u] at heq
    rw [show 4 * (-3 : ℝ) ^ 2 * (1 / 2) ^ 2 * (21 / 50) ^ 2 * (-1) ^ 2 +
        (-56 / 25 - 21 / 50 * (2 * (0 : ℕ) + 3)) ^ 2 = 17297 / 1250 by norm_num,
      eq_comm, div_eq_iff (by norm_num)] at heq
    have hsq : Real.sqrt (4 * (1 / 2 : ℝ) ^ 2 * (21 / 50) ^ 2 * (-1) ^ 2 *
        ((-3) ^ 2 - (-1) ^ 2) * (-56 / 25 - 21 / 50 * (2 * (0 : ℕ) + 3)) ^ 2 +
        (-2 * (21 / 50) * (0 : ℕ) - 3 * (21 / 50) + -56 / 25) ^ 4) = 190169 / 32500 := by
      linarith
    have hsq2 := congr_arg (fun t : ℝ ↦ t ^ 2) hsq
    rw [Real.sq_sqrt (by positivity)] at hsq2; norm_num at hsq2
  refine ⟨by rw [generalEnergyRadicand_apply]; dsimp only [α, C, S, a, b, u]; positivity,
    by dsimp only [b, a, C, α, S, u]; norm_num, by rw [hA, hAp]; norm_num,
    by rw [printedCoulombAuxB_apply, hB]; dsimp only [α, C, S, a, b, u]; norm_num,
    hE_ne, by dsimp only [δ, u, α, b, a, C, S]; norm_num⟩

/-- Counterexample at `u = 1, Z = 2, b = 1, C = 4/5, S = 3/5, α = 1/2` showing that both
`printedCoulombEnergy` and `printedCoulombEnergyUnit`
(`\label{n0Energsimpv01}`, `main.tex` L514) disagree with `generalEnergy` outside
`(b - a C)α = 3 S / (2 u)`. -/
theorem erratum4_coulomb_unit_energy_counterexample :
    let α : ℝ := 1 / 2; let C : ℝ := 4 / 5; let S : ℝ := 3 / 5
    let Z : ℝ := 2; let b : ℝ := 1; let u : ℝ := 1; let δ := 3 - u * α * (b - Z * C) / S
    0 ≤ generalEnergyRadicand α C S Z b u 0 ∧ (b - Z * C) * α ≠ 3 * S / (2 * u) ∧
      printedCoulombAuxA S u ≠ auxA α C S Z b ∧
      printedCoulombAuxB α C S Z b u ≠ auxB α C S Z b u ∧
      printedCoulombEnergy true u Z b C S α ≠ generalEnergy true α C S Z b u 0 ∧
      printedCoulombEnergyUnit true Z b C S α ≠ generalEnergy true α C S Z b u 0 ∧
      δ * (δ - 1) - α / S * (Z * C - b) * u - α ^ 2 / S ^ 2 * (Z * C - b) ^ 2 * u ^ 2 ≠ 0 := by
  intro α C S Z b u δ
  have hA : auxA α C S Z b = 9 / 50 := by
    rw [auxA_apply]
    exact eq_sqrt_of_sq (9 / 50) (by norm_num) (by dsimp only [α, C, S, Z, b]; norm_num)
  have hB : auxB α C S Z b u = 18 / 25 := by
    rw [auxB_apply]; dsimp only [α, C, S, Z, b, u]; norm_num
  have hAp : printedCoulombAuxA S u = 27 / 50 := by
    rw [printedCoulombAuxA_apply, eq_sqrt_of_sq 1 (by norm_num) (by dsimp only [u])]
    dsimp only [S]; norm_num
  have hgE : generalEnergy true α C S Z b u 0 = 0 := by
    rw [generalEnergy_true, generalEnergyRadicand_apply, generalEnergyDenom_apply, hA, hB]
    dsimp only [α, Z, b, u]; rw [eq_sqrt_of_sq (81 / 1250) (by norm_num) (by norm_num)]; norm_num
  have hpE_pos : 0 < printedCoulombEnergy true u Z b C S α := by
    rw [printedCoulombEnergy_apply, show (if (true : Bool) then (1 : ℝ) else -1) = 1 by rfl]
    dsimp only [u, Z, b, C, S, α]
    rw [Real.sign_of_pos (by norm_num), show abs (1 : ℝ) = 1 by norm_num]
    have hlt_sqrt : 18 / 25 < Real.sqrt (4 * (1 / 2 : ℝ) ^ 2 * (3 / 5) ^ 2 * (2 ^ 2 - 1 ^ 2) *
        ((3 * (3 / 5) - 2 * (1 / 2) * 1 * (1 - 2 * (4 / 5))) * 1 + 3 * (3 / 5) * 1) ^ 2 +
        (3 * (3 / 5) - 2 * (1 / 2) * 1 * (1 - 2 * (4 / 5)) + 3 * (3 / 5) * 1) ^ 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18 / 25)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_pos (by linarith) (by norm_num)
  have hpe_ne : printedCoulombEnergy true u Z b C S α ≠ generalEnergy true α C S Z b u 0 := by
    rw [hgE]; exact hpE_pos.ne'
  have hpu_ne : printedCoulombEnergyUnit true Z b C S α ≠ generalEnergy true α C S Z b u 0 := by
    have h1 := hpe_ne; change printedCoulombEnergy true 1 Z b C S α ≠ _ at h1
    rwa [printedCoulombEnergy_one_eq_unit] at h1
  refine ⟨by rw [generalEnergyRadicand_apply]; dsimp only [α, C, S, Z, b, u]; positivity,
    by dsimp only [b, Z, C, α, S, u]; norm_num, by rw [hA, hAp]; norm_num,
    by rw [printedCoulombAuxB_apply, hB]; dsimp only [α, C, S, Z, b, u]; norm_num,
    hpe_ne, hpu_ne, by dsimp only [δ, u, α, b, Z, C, S]; norm_num⟩

/-! ### 5. Erratum 5: Infinite Upper Limit in Eq. (A.6) (`main.tex` L601–605) -/

private lemma iteratedDeriv_exp_neg (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.exp (-x)) t = (-1 : ℝ) ^ k * Real.exp (-t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hd : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-x))
        ((-1 : ℝ) ^ k * -Real.exp (-t)) t :=
      (((hasDerivAt_neg t).exp).const_mul ((-1 : ℝ) ^ k)).congr_deriv (by ring)
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun x : ℝ ↦ Real.exp (-x)) =
      fun x : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-x) from funext ih, hd.deriv, pow_succ]; ring

private lemma laplaceTransform_exp_neg {s : ℝ} (hs : -1 < s) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.exp (-t)) s = 1 / (s + 1) := by
  have hc : 0 < s + 1 := by linarith
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -Real.exp (-(s + 1) * x) / (s + 1))
      (Real.exp (-(s + 1) * t)) t := fun t _ ↦
    ((hasDerivAt_id' t).const_mul (-(s + 1))).exp.neg.div_const (s + 1) |>.congr_deriv
      (by field_simp [hc.ne'])
  have htend : Filter.Tendsto (fun x : ℝ ↦ -Real.exp (-(s + 1) * x) / (s + 1))
      Filter.atTop (𝓝 0) := by
    simpa [zero_div, neg_zero] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).neg.div_const (s + 1)
  rw [LaplaceTransform.realLaplaceTransform_def,
    show (fun t : ℝ ↦ Real.exp (-s * t) * Real.exp (-t)) =
      fun t : ℝ ↦ Real.exp (-(s + 1) * t) by funext t; rw [← Real.exp_add]; congr 1; ring,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (exp_neg_integrableOn_Ioi 0 hc) htend]
  simp [div_eq_mul_inv]

private lemma laplaceTransform_exp_neg_deriv {s : ℝ} (hs : -1 < s) :
    LaplaceTransform.realLaplaceTransform
      (iteratedDeriv 1 (fun t : ℝ ↦ Real.exp (-t))) s = -1 / (s + 1) := by
  have hL := laplaceTransform_iteratedDeriv (fun t : ℝ ↦ Real.exp (-t)) 1 s
    (fun k hk ↦ by
      rcases Nat.lt_one_iff.mp hk with rfl
      exact (by fun_prop : Continuous _).continuousWithinAt)
    (fun k hk t _ ↦ by
      rcases Nat.lt_one_iff.mp hk with rfl
      exact (by fun_prop : Differentiable ℝ (fun x : ℝ ↦ Real.exp (-x))) t)
    (fun k _ ↦ by
      have hmeas : AEStronglyMeasurable (iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t)))
          (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
        rw [show iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t)) =
          fun t : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-t) from funext (iteratedDeriv_exp_neg k)]
        exact (by fun_prop : Continuous fun t : ℝ ↦
          (-1 : ℝ) ^ k * Real.exp (-t)).aestronglyMeasurable
      refine integrableOn_pow_mul_exp_neg_mul hmeas (a := -1) (C := 1) (fun t _ ↦ ?_) 0 hs
        |>.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
      rw [iteratedDeriv_exp_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _), one_mul]
      exact Real.exp_le_exp.mpr (by ring_nf; rfl))
  simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero, one_mul, pow_one,
    iteratedDeriv_zero, neg_zero, Real.exp_zero] at hL
  rw [hL, laplaceTransform_exp_neg hs]
  have hc : s + 1 ≠ 0 := by linarith
  field_simp [hc]; ring

/-- Divergence counterexample to Eq. (A.6) (`main.tex` L602) on `f(t) = e^{-t}` at `n = 1`,
`s = 1/2`: the exact identity `\mathcal{L}(f')(1/2) = 1/2 F(1/2) - f(0) = -2/3` holds, while
the printed infinite series `\sum_{k=1}^∞ (1/2)^{1-k} f^{(k-1)}(0) = \sum_{k=0}^∞ (-2)^k` is
not summable. -/
theorem erratum5_laplace_deriv_s_half :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let tail : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ ((1 : ℤ) - ((k + 1 : ℕ) : ℤ)) * iteratedDeriv k f 0
    LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 f) (1 / 2) = -2 / 3 ∧
      (1 / 2 : ℝ) * LaplaceTransform.realLaplaceTransform f (1 / 2) - f 0 = -2 / 3 ∧
      tail = (fun k : ℕ ↦ (-2 : ℝ) ^ k) ∧ ¬ Summable tail := by
  intro f tail
  have htail : tail = fun k : ℕ ↦ (-2 : ℝ) ^ k := by
    funext k; dsimp only [tail, f]
    rw [iteratedDeriv_exp_neg, neg_zero, Real.exp_zero, mul_one,
      show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, ← mul_pow]; ring_nf
  exact ⟨by rw [laplaceTransform_exp_neg_deriv (by norm_num : (-1 : ℝ) < 1 / 2)]; norm_num,
    by rw [laplaceTransform_exp_neg (by norm_num : (-1 : ℝ) < 1 / 2)]; dsimp only [f]; norm_num,
    htail, by rw [htail, summable_geometric_iff_norm_lt_one]; norm_num⟩

/-- Quantitative failure of Eq. (A.6) (`main.tex` L602) on `f(t) = e^{-t}` at `n = 1`, `s = 2`:
the printed infinite series converges to `2/3`, giving `2 F(2) - 2/3 = 0 ≠ -1/3 =
\mathcal{L}(f')(2)`. -/
theorem erratum5_laplace_deriv_s_two :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let tail : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ ((1 : ℤ) - ((k + 1 : ℕ) : ℤ)) * iteratedDeriv k f 0
    LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 f) 2 = -1 / 3 ∧
      Summable tail ∧ (∑' k : ℕ, tail k) = 2 / 3 ∧
      (2 : ℝ) * LaplaceTransform.realLaplaceTransform f 2 - ∑' k : ℕ, tail k = 0 ∧
      (2 : ℝ) * LaplaceTransform.realLaplaceTransform f 2 - ∑' k : ℕ, tail k ≠
        LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 f) 2 := by
  intro f tail
  have h1 : LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 f) 2 = -1 / 3 := by
    rw [laplaceTransform_exp_neg_deriv (by norm_num : (-1 : ℝ) < 2)]; norm_num
  have htail : tail = fun k : ℕ ↦ (-1 / 2 : ℝ) ^ k := by
    funext k; dsimp only [tail, f]
    rw [iteratedDeriv_exp_neg, neg_zero, Real.exp_zero, mul_one,
      show (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]; ring_nf
  have htsum : (∑' k : ℕ, tail k) = 2 / 3 := by
    rw [htail, tsum_geometric_of_abs_lt_one (by norm_num)]; norm_num
  have hdiff : (2 : ℝ) * LaplaceTransform.realLaplaceTransform f 2 - ∑' k : ℕ, tail k = 0 := by
    rw [laplaceTransform_exp_neg (by norm_num : (-1 : ℝ) < 2), htsum]; norm_num
  exact ⟨h1, by rw [htail]; exact summable_geometric_of_abs_lt_one (by norm_num),
    htsum, hdiff, by rw [hdiff, h1]; norm_num⟩

end Papers.arxiv_2408_10598
