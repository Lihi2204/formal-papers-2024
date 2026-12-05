module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.HypergraphDefs
public import Papers.arxiv_2404_09409.Defs
public import Papers.arxiv_2404_09409.HermiteSemigroup
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Geometric Conditions for Vanishing Fourier–Hermite Coefficients

Deterministic spin-flip identities, geometric vanishing criteria for Fourier–Hermite coefficients
of two-spin Gibbs correlations, explicit graph and hypergraph counterexamples, and
conditional-expectation vanishing for disconnected bond subsets in `arXiv:2404.09409` under
standard Lean axioms.

## Main declarations
- `spinFlipIndexCoeff`, `twoSpinCorr_flip`, `hermiteCoeff_twoSpinCorr_eq_spinFlipIndexCoeff_mul`,
  `hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one`.
- `pathFourEdges`, `pathFourMultiIndex`, `twoSpinCorr_pathFourEdges_eq_tanh`,
  `hermiteCoeff_pathFourEdges_eq_zero`, `spinFlipIndexCoeff_pathFourEdges_eq_one`.
- `lowfrequency_vanish_of_even`, `hermiteCoeff_twoSpinCorr_eq_zero_of_card_lt_edist_of_even`,
  `hypertree_vanish_of_lt_min`, `hermiteCoeff_twoSpinCorr_eq_zero_of_card_lt_min_of_isHypertree`.
- `sevenCounterexampleEdges`, `hermiteCoeff_sevenCounterexample_eq_and_pos`,
  `not_vertReachable_sevenCounterexample`, `not_isAcyclic_ball_sevenCounterexample`,
  `sevenDeleted_edist_top_and_hermiteCoeff_pos`, `bridgeCounterexample_props`,
  `condExp_twoSpinCorr_eq_zero_of_even`, `condExp_twoSpinCorr_eq_zero`.

## Source correspondence
In `output.tex` (`arXiv:2404.09409`, 2025-04-08), Section 2.3
(`\label{sec: deterministic lemma}`, lines 533–753): `\label{lem: coefficient zero}`,
`\label{prop: lowfrequencydies}`, `\label{prop: hypertree lemma}`, `\label{fig:counterexample}`,
`\label{add:eq0}`, and `\label{prop: conditional expectation}`.
-/

@[expose] public section
namespace Papers.arxiv_2404_09409
open Finset Filter Hypergraph MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Hypergraph NNReal Topology

section SpinFlipAlgebra
/-- Sign-flip index factor `I_n(a) = a_i a_j ∏_{e ∈ E} a_e^{n_e}` for `a : Fin N → Bool`. -/
def spinFlipIndexCoeff {N : ℕ} (E : Finset (Finset (Fin N))) (a : Fin N → Bool)
    (i j : Fin N) (n : E → ℕ) : ℝ :=
  isingSpin (a i) * isingSpin (a j) * ∏ e : E, isingSpinProd e.1 a ^ n e
lemma spinFlipIndexCoeff_def {N : ℕ} (E : Finset (Finset (Fin N))) (a : Fin N → Bool)
    (i j : Fin N) (n : E → ℕ) : spinFlipIndexCoeff E a i j n =
      isingSpin (a i) * isingSpin (a j) * ∏ e : E, isingSpinProd e.1 a ^ n e := rfl
private lemma isingSpinProd_eq_one_or_neg_one {N : ℕ} (A : Finset (Fin N)) (a : Fin N → Bool) :
    isingSpinProd A a = 1 ∨ isingSpinProd A a = -1 := by
  rw [isingSpinProd_def]; induction A using Finset.induction with
  | empty => simp
  | insert v s hv ih => rw [Finset.prod_insert hv]; cases a v <;> rcases ih with h | h <;> simp [h]
private lemma isingSpinProd_sq {N : ℕ} (A : Finset (Fin N)) (a : Fin N → Bool) :
    isingSpinProd A a ^ 2 = 1 := by
  rcases isingSpinProd_eq_one_or_neg_one A a with h | h <;> simp [h]
/-- `spinFlipIndexCoeff E a i j n` restricts to the active hyperedge support `edgeSupport n`. -/
theorem spinFlipIndexCoeff_eq_prod_edgeSupport {N : ℕ} (E : Finset (Finset (Fin N)))
    (a : Fin N → Bool) (i j : Fin N) (n : E → ℕ) : spinFlipIndexCoeff E a i j n =
      isingSpin (a i) * isingSpin (a j) * ∏ e ∈ edgeSupport n, isingSpinProd e.1 a ^ n e := by
  rw [spinFlipIndexCoeff_def]; congr 1; symm
  exact Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ by
    simp [Nat.le_zero.mp (not_lt.mp (mt mem_edgeSupport_iff.mpr he))]
/-- `spinFlipIndexCoeff E a i j n` depends only on hyperedges in `oddEdgeSupport n`. -/
theorem spinFlipIndexCoeff_eq_prod_oddEdgeSupport {N : ℕ} (E : Finset (Finset (Fin N)))
    (a : Fin N → Bool) (i j : Fin N) (n : E → ℕ) : spinFlipIndexCoeff E a i j n =
      isingSpin (a i) * isingSpin (a j) * ∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a := by
  rw [spinFlipIndexCoeff_def]; congr 1
  calc ∏ e : E, isingSpinProd e.1 a ^ n e
      = ∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a ^ n e := by
        symm; refine Finset.prod_subset (Finset.subset_univ _) fun e _ he ↦ ?_
        obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp (mt mem_oddEdgeSupport_iff.mpr he)
        rw [hm, ← two_mul, pow_mul, isingSpinProd_sq, one_pow]
    _ = ∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a := Finset.prod_congr rfl fun e he ↦ by
        obtain ⟨m, hm⟩ := mem_oddEdgeSupport_iff.mp he
        rw [hm, pow_succ, pow_mul, isingSpinProd_sq, one_pow, one_mul]
/-- `spinFlipIndexCoeff E a i j n` always takes values in `{1, -1}`. -/
theorem spinFlipIndexCoeff_eq_one_or_neg_one {N : ℕ} (E : Finset (Finset (Fin N)))
    (a : Fin N → Bool) (i j : Fin N) (n : E → ℕ) :
    spinFlipIndexCoeff E a i j n = 1 ∨ spinFlipIndexCoeff E a i j n = -1 := by
  rw [spinFlipIndexCoeff_eq_prod_oddEdgeSupport]
  have hprod : (∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a) = 1 ∨
      (∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a) = -1 := by
    induction oddEdgeSupport n using Finset.induction with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.prod_insert he]; rcases isingSpinProd_eq_one_or_neg_one e.1 a with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]
  cases a i <;> cases a j <;> rcases hprod with h | h <;> simp [h]
private lemma groundStates_flip_mem_iff {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Function.Odd (ρ p)) (J : E → ℝ) (a σ : Fin N → Bool) :
    hadamardSpin a σ ∈ groundStates (mixedSpinHamiltonian E ρ J) ↔
      σ ∈ groundStates (mixedSpinHamiltonian E ρ (fun e ↦ isingSpinProd e.1 a * J e)) := by
  simp only [mem_groundStates_iff, mixedSpinHamiltonian_flip E hρ J a]
  refine ⟨fun h σ' ↦ by simpa [mixedSpinHamiltonian_flip E hρ J a σ'] using h (hadamardSpin a σ'),
    fun h τ ↦ ?_⟩
  have hrew := mixedSpinHamiltonian_flip E hρ J a (hadamardSpin a τ)
  rw [hadamardSpin_hadamardSpin] at hrew; exact hrew.symm ▸ h (hadamardSpin a τ)
private lemma card_groundStates_flip {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Function.Odd (ρ p)) (J : E → ℝ) (a : Fin N → Bool) :
    (groundStates (mixedSpinHamiltonian E ρ J)).card =
      (groundStates (mixedSpinHamiltonian E ρ (fun e ↦ isingSpinProd e.1 a * J e))).card :=
  Finset.card_bij (fun σ _ ↦ hadamardSpin a σ)
    (fun σ hσ ↦ (groundStates_flip_mem_iff E hρ J a (hadamardSpin a σ)).mp
      (by simpa [hadamardSpin_hadamardSpin] using hσ))
    (fun _ _ _ _ h ↦ (hadamardSpin_bijective a).1 h)
    (fun τ hτ ↦ ⟨hadamardSpin a τ, (groundStates_flip_mem_iff E hρ J a τ).mpr hτ,
      hadamardSpin_hadamardSpin a τ⟩)
/-- Gauge-flip covariance of `twoSpinCorr` for all extended inverse temperatures `β ∈ [0, ∞]`. -/
theorem twoSpinCorr_flip {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Function.Odd (ρ p)) (β : ℝ≥0∞) (J : E → ℝ) (a : Fin N → Bool) (i j : Fin N) :
    twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j = isingSpin (a i) * isingSpin (a j) *
      twoSpinCorr β (mixedSpinHamiltonian E ρ (fun e ↦ isingSpinProd e.1 a * J e)) i j := by
  rw [twoSpinCorr_def, twoSpinCorr_def, integral_mixedGibbsMeasure, integral_mixedGibbsMeasure,
    Finset.mul_sum]
  refine (Fintype.sum_bijective (hadamardSpin a) (hadamardSpin_bijective a) _ _ fun σ ↦ ?_).symm
  have hspin : isingSpin (hadamardSpin a σ i) * isingSpin (hadamardSpin a σ j) =
      isingSpin (a i) * isingSpin (a j) * (isingSpin (σ i) * isingSpin (σ j)) := by
    rw [isingSpin_hadamardSpin, isingSpin_hadamardSpin]; ring
  have hw : (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {hadamardSpin a σ} =
      (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ
        (fun e ↦ isingSpinProd e.1 a * J e))).real {σ} := by
    by_cases hβ : β = ⊤
    · subst hβ; rw [mixedGibbsMeasure_real_singleton_top, mixedGibbsMeasure_real_singleton_top,
        card_groundStates_flip E hρ J a]
      by_cases hσ : σ ∈ groundStates (mixedSpinHamiltonian E ρ (fun e ↦ isingSpinProd e.1 a * J e))
      · simp [hσ, (groundStates_flip_mem_iff E hρ J a σ).mpr hσ]
      · simp [hσ, mt (groundStates_flip_mem_iff E hρ J a σ).mp hσ]
    · have hZ : mixedPartition β.toReal (mixedSpinHamiltonian E ρ J) = mixedPartition β.toReal
          (mixedSpinHamiltonian E ρ (fun e ↦ isingSpinProd e.1 a * J e)) := by
        rw [mixedPartition_def, mixedPartition_def]
        exact (Fintype.sum_bijective (hadamardSpin a) (hadamardSpin_bijective a) _ _ fun τ ↦ by
          simp only [mixedBoltzmannWeight_def, mixedSpinHamiltonian_flip E hρ J a τ]).symm
      rw [mixedGibbsMeasure_real_singleton_of_ne_top hβ,
        mixedGibbsMeasure_real_singleton_of_ne_top hβ, mixedBoltzmannWeight_def,
        mixedBoltzmannWeight_def, mixedSpinHamiltonian_flip E hρ J a σ, hZ]
  rw [hw, hspin]; ring
/-- Algebraic sign-flip identity for Fourier–Hermite coefficients of `twoSpinCorr` on `[0, ∞]`. -/
theorem hermiteCoeff_twoSpinCorr_eq_spinFlipIndexCoeff_mul {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (a : Fin N → Bool) (i j : Fin N) (n : E → ℕ) :
    hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n =
      spinFlipIndexCoeff E a i j n *
        hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n := by
  let s : E → ℝ := fun e ↦ isingSpinProd e.1 a
  have hs : ∀ e : E, s e = 1 ∨ s e = -1 := fun e ↦ isingSpinProd_eq_one_or_neg_one e.1 a
  let T : (E → ℝ) → (E → ℝ) := fun J e ↦ s e * J e
  have hT_mp : MeasurePreserving T (Measure.pi fun _ : E ↦ gaussianReal 0 1)
      (Measure.pi fun _ : E ↦ gaussianReal 0 1) := measurePreserving_sign_mul hs
  let f : (E → ℝ) → ℝ := fun J ↦
    hermitePiFun n (T J) * twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hmeas_f : Measurable f := by
    have hH_meas : Measurable (hermitePiFun n) := by
      simp_rw [hermitePiFun_def]; refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
      have hev : Measurable (fun x : E → ℝ ↦ x e) := measurable_pi_apply e
      exact ((Polynomial.continuous_aeval (hermite (n e))).measurable.comp hev).div_const _
    exact (hH_meas.comp hT_mp.measurable).mul (measurable_twoSpinCorr E hρ_meas β i j)
  calc hermiteCoeff (fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n
      = isingSpin (a i) * isingSpin (a j) *
          ∫ J, f (T J) ∂(Measure.pi fun _ : E ↦ gaussianReal 0 1) := by
        rw [hermiteCoeff_def, ← integral_const_mul]; congr 1; ext J
        have hT_inv : T (T J) = J := by
          ext e; simp only [T, ← mul_assoc, ← sq, s, isingSpinProd_sq, one_mul]
        dsimp only [f]; rw [hT_inv, twoSpinCorr_flip E hρ_odd β J a i j]; ring
    _ = isingSpin (a i) * isingSpin (a j) *
          ∫ J, f J ∂(Measure.pi fun _ : E ↦ gaussianReal 0 1) := by
        congr 1; rw [← integral_map hT_mp.measurable.aemeasurable
          (by rw [hT_mp.map_eq]; exact hmeas_f.aestronglyMeasurable), hT_mp.map_eq]
    _ = spinFlipIndexCoeff E a i j n *
          hermiteCoeff (fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n := by
        rw [hermiteCoeff_def, spinFlipIndexCoeff_def, mul_assoc, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine congrArg (fun g : (E → ℝ) → ℝ ↦ ∫ J, g J ∂(Measure.pi fun _ : E ↦ gaussianReal 0 1))
          (funext fun J ↦ ?_)
        dsimp only [f]; rw [show hermitePiFun n (T J) = (∏ e : E, s e ^ n e) * hermitePiFun n J from
          hermitePiFun_sign_mul hs n J]; ring
/-- Vanishing of `hermiteCoeff` whenever `spinFlipIndexCoeff E a i j n = -1` for some `a`. -/
theorem hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (i j : Fin N) (n : E → ℕ)
    (ha : ∃ a : Fin N → Bool, spinFlipIndexCoeff E a i j n = -1) :
    hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n = 0 := by
  obtain ⟨a, ha⟩ := ha
  have h := hermiteCoeff_twoSpinCorr_eq_spinFlipIndexCoeff_mul E hρ_odd hρ_meas β a i j n
  rw [ha] at h; linarith
end SpinFlipAlgebra

section FiniteSpinDecoupling
private lemma sum_bool_update {N : ℕ} (v : Fin N) (f : (Fin N → Bool) → ℝ) :
    ∑ σ : Fin N → Bool, f σ = ∑ τ : {w : Fin N // w ≠ v} → Bool, ∑ b : Bool,
      f (fun w ↦ if h : w = v then b else τ ⟨w, h⟩) := by
  let e : (({w : Fin N // w ≠ v} → Bool) × Bool) ≃ (Fin N → Bool) :=
    { toFun := fun p w ↦ if h : w = v then p.2 else p.1 ⟨w, h⟩
      invFun := fun σ ↦ (fun w ↦ σ w.1, σ v)
      left_inv := fun ⟨τ, b⟩ ↦ Prod.ext (funext fun w ↦ by simp [w.2]) (by simp)
      right_inv := fun σ ↦ funext fun w ↦ by by_cases h : w = v <;> simp [h] }
  rw [← Fintype.sum_prod_type']; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
private lemma sum_elim_spin {N : ℕ} (v : Fin N) (u : ℝ) (w p : (Fin N → Bool) → ℝ)
    (hp_pm : ∀ σ, p σ = 1 ∨ p σ = -1)
    (hw_ind : ∀ (τ : {z : Fin N // z ≠ v} → Bool) (b₁ b₂ : Bool),
      w (fun z ↦ if h : z = v then b₁ else τ ⟨z, h⟩) =
        w (fun z ↦ if h : z = v then b₂ else τ ⟨z, h⟩))
    (hp_ind : ∀ (τ : {z : Fin N // z ≠ v} → Bool) (b₁ b₂ : Bool),
      p (fun z ↦ if h : z = v then b₁ else τ ⟨z, h⟩) =
        p (fun z ↦ if h : z = v then b₂ else τ ⟨z, h⟩)) :
    (∑ σ : Fin N → Bool, Real.exp (u * (isingSpin (σ v) * p σ)) * w σ) =
      Real.cosh u * ∑ σ : Fin N → Bool, w σ ∧
    (∑ σ : Fin N → Bool, Real.exp (u * (isingSpin (σ v) * p σ)) * w σ * isingSpin (σ v)) =
      Real.sinh u * ∑ σ : Fin N → Bool, w σ * p σ := by
  constructor <;> (
    rw [sum_bool_update v, sum_bool_update v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let σ₀ : Fin N → Bool := fun z ↦ if h : z = v then true else τ ⟨z, h⟩
    simp only [↓reduceDIte, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, isingSpin_true, isingSpin_false,
      hw_ind τ false true, hp_ind τ false true]
    rcases hp_pm σ₀ with h | h <;> simp [σ₀, h, Real.cosh_eq, Real.sinh_eq] <;> ring)
private lemma isingSpinProd_mul_isingSpinProd {N : ℕ} (A B : Finset (Fin N)) (σ : Fin N → Bool) :
    isingSpinProd A σ * isingSpinProd B σ = isingSpinProd (symmDiff A B) σ := by
  have hp : ∀ S : Finset (Fin N),
      isingSpinProd S σ = ∏ x : Fin N, if x ∈ S then isingSpin (σ x) else 1 := fun S ↦ by
    rw [isingSpinProd_def, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hp A, hp B, hp (symmDiff A B), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> cases σ x <;>
    simp [Finset.mem_symmDiff, hxA, hxB]
private def hamSum {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (J : Finset (Fin N) → ℝ) (σ : Fin N → Bool) : ℝ := ∑ e ∈ E, ρ e.card (J e) * isingSpinProd e σ
private lemma mixedSpinHamiltonian_eq_hamSum {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (J : E → ℝ) :
    mixedSpinHamiltonian E ρ J = hamSum E ρ (fun e ↦ if h : e ∈ E then J ⟨e, h⟩ else 0) := by
  ext σ; rw [mixedSpinHamiltonian_def, hamSum, ← Finset.sum_attach E]
  exact Finset.sum_congr rfl fun e _ ↦ by simp [e.2]
private noncomputable def spinProdCorr {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ)
    (A : Finset (Fin N)) : ℝ := ∫ σ, isingSpinProd A σ ∂(mixedGibbsMeasure β H)
private lemma twoSpinCorr_eq_spinProdCorr {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ)
    {i j : Fin N} (hij : i ≠ j) : twoSpinCorr β H i j = spinProdCorr β H {i, j} :=
  by rw [twoSpinCorr_def, spinProdCorr]; exact congrArg _ (funext fun σ ↦
    by rw [isingSpinProd_def, Finset.prod_pair hij])
private lemma spinProdCorr_empty {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) :
    spinProdCorr β H ∅ = 1 := by simp [spinProdCorr, isingSpinProd_def]
private lemma spinProdCorr_erase_of_unique {N : ℕ} {E : Finset (Finset (Fin N))}
    (ρ : ℕ → ℝ → ℝ) (J : Finset (Fin N) → ℝ) {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    {A e₀ : Finset (Fin N)} {v₀ : Fin N} (he₀ : e₀ ∈ E) (hv₀ : v₀ ∈ e₀)
    (huniq : ∀ e ∈ E, v₀ ∈ e → e = e₀) :
    (v₀ ∉ A → spinProdCorr β (hamSum E ρ J) A = spinProdCorr β (hamSum (E.erase e₀) ρ J) A) ∧
    (v₀ ∈ A → spinProdCorr β (hamSum E ρ J) A = Real.tanh (β.toReal * ρ e₀.card (J e₀)) *
      spinProdCorr β (hamSum (E.erase e₀) ρ J) (symmDiff A e₀)) := by
  let E' := E.erase e₀; let b := β.toReal; let c := b * ρ e₀.card (J e₀)
  have hsplit : ∀ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum E ρ J) σ =
      Real.exp (c * (isingSpin (σ v₀) * isingSpinProd (e₀.erase v₀) σ)) *
        mixedBoltzmannWeight b (hamSum E' ρ J) σ := fun σ ↦ by
    rw [mixedBoltzmannWeight_def, mixedBoltzmannWeight_def, ← Real.exp_add]; congr 1
    rw [hamSum, hamSum, ← Finset.add_sum_erase E _ he₀, isingSpinProd_def,
      ← Finset.mul_prod_erase e₀ _ hv₀, ← isingSpinProd_def]; dsimp only [c]; ring
  have hH'_ind : ∀ (τ : {w : Fin N // w ≠ v₀} → Bool) (b₁ b₂ : Bool),
      mixedBoltzmannWeight b (hamSum E' ρ J) (fun w ↦ if h : w = v₀ then b₁ else τ ⟨w, h⟩) =
        mixedBoltzmannWeight b (hamSum E' ρ J) (fun w ↦ if h : w = v₀ then b₂ else τ ⟨w, h⟩) := by
    intro τ b₁ b₂; rw [mixedBoltzmannWeight_def, mixedBoltzmannWeight_def]; congr 2
    refine Finset.sum_congr rfl fun e he ↦ congrArg _ (Finset.prod_congr rfl fun w hw ↦ ?_)
    simp [show w ≠ v₀ from fun h ↦
      (Finset.mem_erase.mp he).1 (huniq e (Finset.mem_of_mem_erase he) (h ▸ hw))]
  have hP_ind : ∀ (B : Finset (Fin N)), v₀ ∉ B →
      ∀ (τ : {w : Fin N // w ≠ v₀} → Bool) (b₁ b₂ : Bool),
        isingSpinProd B (fun w ↦ if h : w = v₀ then b₁ else τ ⟨w, h⟩) =
          isingSpinProd B (fun w ↦ if h : w = v₀ then b₂ else τ ⟨w, h⟩) :=
    fun B hB _ _ _ ↦ Finset.prod_congr rfl fun w hw ↦ by simp [show w ≠ v₀ from fun h ↦ hB (h ▸ hw)]
  have hp_pm : ∀ σ, isingSpinProd (e₀.erase v₀) σ = 1 ∨ isingSpinProd (e₀.erase v₀) σ = -1 :=
    fun σ ↦ isingSpinProd_eq_one_or_neg_one _ σ
  have hp_e₀ := hP_ind _ (Finset.notMem_erase v₀ e₀)
  have hden : (∑ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum E ρ J) σ) =
      Real.cosh c * ∑ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum E' ρ J) σ := by
    simpa only [hsplit] using (sum_elim_spin v₀ c _ _ hp_pm hH'_ind hp_e₀).1
  have hratio : ∀ (F : Finset (Finset (Fin N))) (B : Finset (Fin N)),
      spinProdCorr β (hamSum F ρ J) B =
        (∑ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum F ρ J) σ * isingSpinProd B σ) /
          ∑ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum F ρ J) σ := fun F B ↦ by
    rw [spinProdCorr, integral_mixedGibbsMeasure]
    simp_rw [mixedGibbsMeasure_real_singleton_of_ne_top hβ, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [mixedPartition_def]
  refine ⟨fun hnot ↦ ?_, fun hmem ↦ ?_⟩
  · rw [hratio E A, hratio E' A]
    have hnum : (∑ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum E ρ J) σ * isingSpinProd A σ) =
        Real.cosh c * ∑ σ : Fin N → Bool,
          mixedBoltzmannWeight b (hamSum E' ρ J) σ * isingSpinProd A σ := by
      simpa only [hsplit, mul_assoc] using (sum_elim_spin v₀ c
        (fun σ ↦ mixedBoltzmannWeight b (hamSum E' ρ J) σ * isingSpinProd A σ) _ hp_pm
        (fun τ b₁ b₂ ↦ by rw [hH'_ind τ b₁ b₂, hP_ind A hnot τ b₁ b₂]) hp_e₀).1
    rw [hnum, hden, mul_div_mul_left _ _ (Real.cosh_pos c).ne']
  · rw [hratio E A, hratio E' (symmDiff A e₀)]
    have hnum : (∑ σ : Fin N → Bool, mixedBoltzmannWeight b (hamSum E ρ J) σ * isingSpinProd A σ) =
        Real.sinh c * ∑ σ : Fin N → Bool,
          mixedBoltzmannWeight b (hamSum E' ρ J) σ * isingSpinProd (symmDiff A e₀) σ := by
      have hr : (fun σ : Fin N → Bool ↦
            mixedBoltzmannWeight b (hamSum E ρ J) σ * isingSpinProd A σ) =
          fun σ ↦ Real.exp (c * (isingSpin (σ v₀) * isingSpinProd (e₀.erase v₀) σ)) *
            (mixedBoltzmannWeight b (hamSum E' ρ J) σ * isingSpinProd (A.erase v₀) σ) *
              isingSpin (σ v₀) := funext fun σ ↦ by
        rw [hsplit σ, show isingSpinProd A σ = isingSpin (σ v₀) * isingSpinProd (A.erase v₀) σ by
          rw [isingSpinProd_def, ← Finset.mul_prod_erase A _ hmem, ← isingSpinProd_def]]; ring
      rw [hr, (sum_elim_spin v₀ c
        (fun σ ↦ mixedBoltzmannWeight b (hamSum E' ρ J) σ * isingSpinProd (A.erase v₀) σ) _ hp_pm
        (fun τ b₁ b₂ ↦ by rw [hH'_ind τ b₁ b₂, hP_ind _ (Finset.notMem_erase v₀ A) τ b₁ b₂])
        hp_e₀).2]; congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_assoc, isingSpinProd_mul_isingSpinProd,
        show symmDiff (A.erase v₀) (e₀.erase v₀) = symmDiff A e₀ by
          ext y; by_cases hy : y = v₀ <;> simp [Finset.mem_symmDiff, hy, hmem, hv₀]]
    rw [hnum, hden, Real.tanh_eq_sinh_div_cosh, mul_div_mul_comm]
private lemma spinProdCorr_elim_triangle {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {A : Finset (Fin N)} (haA : a ∈ A) (hbA : b ∉ A) (hcA : c ∉ A)
    {E' : Finset (Finset (Fin N))} (hdisj : ∀ e ∈ E', a ∉ e ∧ b ∉ e ∧ c ∉ e)
    (J : Finset (Fin N) → ℝ) {β : ℝ≥0∞} (hβ : β ≠ ⊤) :
    spinProdCorr β (hamSum (insert {a, b, c} (insert {b, c} E')) (fun _ x ↦ x) J) A =
      Real.tanh (β.toReal * J {a, b, c}) * Real.tanh (β.toReal * J {b, c}) *
        spinProdCorr β (hamSum E' (fun _ x ↦ x) J) (A.erase a) := by
  have he1_not : ({a, b, c} : Finset (Fin N)) ∉ insert ({b, c} : Finset (Fin N)) E' := by
    simp only [Finset.mem_insert, not_or]; refine ⟨fun h ↦ ?_, fun h ↦ (hdisj _ h).1 (by simp)⟩
    have hm : a ∈ ({b, c} : Finset (Fin N)) := h ▸ Finset.mem_insert_self a _; simp [hab, hac] at hm
  have he2_not : ({b, c} : Finset (Fin N)) ∉ E' := fun h ↦ (hdisj _ h).2.1 (by simp)
  have h1 := (spinProdCorr_erase_of_unique (E := insert {a, b, c} (insert {b, c} E'))
    (fun _ x ↦ x) J hβ (A := A) (e₀ := {a, b, c}) (v₀ := a) (by simp) (by simp) fun e he hae ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · rfl
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · exfalso; simp [hab, hac] at hae
        · exact absurd hae (hdisj e he'').1).2 haA
  have h2 := (spinProdCorr_erase_of_unique (E := insert {b, c} E') (fun _ x ↦ x) J hβ
    (A := insert b (insert c (A.erase a))) (e₀ := {b, c}) (v₀ := b) (by simp) (by simp)
    fun e he hbe ↦ (Finset.mem_insert.mp he).elim id fun he' ↦ absurd hbe (hdisj e he').2.1).2
    (by simp)
  rw [Finset.erase_insert he1_not] at h1; rw [Finset.erase_insert he2_not] at h2
  rw [h1, show symmDiff A {a, b, c} = insert b (insert c (A.erase a)) by
    ext x; by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;>
      simp_all [Finset.mem_symmDiff], h2,
    show symmDiff (insert b (insert c (A.erase a))) {b, c} = A.erase a by
      ext x; by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all [Finset.mem_symmDiff],
    mul_assoc]
private lemma spinProdCorr_two_triangles {N : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin N}
    (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (hbc₁ : b₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hac₂ : a₂ ≠ c₂) (hbc₂ : b₂ ≠ c₂)
    (h12 : Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    (J : Finset (Fin N) → ℝ) {β : ℝ≥0∞} (hβ : β ≠ ⊤) :
    spinProdCorr β (hamSum {{a₁, b₁, c₁}, {b₁, c₁}, {a₂, b₂, c₂}, {b₂, c₂}} (fun _ x ↦ x) J)
      {a₁, a₂} = Real.tanh (β.toReal * J {a₁, b₁, c₁}) * Real.tanh (β.toReal * J {b₁, c₁}) *
        Real.tanh (β.toReal * J {a₂, b₂, c₂}) * Real.tanh (β.toReal * J {b₂, c₂}) := by
  have hdj : ∀ x ∈ ({a₁, b₁, c₁} : Finset (Fin N)),
      ∀ y ∈ ({a₂, b₂, c₂} : Finset (Fin N)), x ≠ y :=
    fun x hx y hy h ↦ Finset.disjoint_left.mp h12 hx (h ▸ hy)
  have hdisj1 : ∀ e ∈ ({{a₂, b₂, c₂}, {b₂, c₂}} : Finset (Finset (Fin N))),
      a₁ ∉ e ∧ b₁ ∉ e ∧ c₁ ∉ e := fun e he ↦ by
    have hsub : e ⊆ {a₂, b₂, c₂} := (Finset.mem_insert.mp he).elim (fun h ↦ h ▸ Subset.rfl)
      fun he' ↦ by rw [Finset.mem_singleton.mp he']; intro z hz; simp_all
    exact ⟨fun h ↦ hdj a₁ (by simp) a₁ (hsub h) rfl, fun h ↦ hdj b₁ (by simp) b₁ (hsub h) rfl,
      fun h ↦ hdj c₁ (by simp) c₁ (hsub h) rfl⟩
  have h1 := spinProdCorr_elim_triangle hab₁ hac₁ hbc₁ (A := {a₁, a₂}) (by simp)
    (by simp [hab₁.symm, hdj b₁ (by simp) a₂ (by simp)])
    (by simp [hac₁.symm, hdj c₁ (by simp) a₂ (by simp)]) hdisj1 J hβ
  have h2 := spinProdCorr_elim_triangle hab₂ hac₂ hbc₂ (A := {a₂}) (by simp)
    (by simp [hab₂.symm]) (by simp [hac₂.symm]) (E' := ∅) (fun _ h ↦ by simp at h) J hβ
  rw [show insert ({a₂, b₂, c₂} : Finset (Fin N))
      (insert {b₂, c₂} (∅ : Finset (Finset (Fin N)))) = {{a₂, b₂, c₂}, {b₂, c₂}} by ext e; simp,
    show ({a₂} : Finset (Fin N)).erase a₂ = ∅ by simp, spinProdCorr_empty, mul_one] at h2
  rw [h1, Finset.erase_insert (by simp [hdj a₁ (by simp) a₂ (by simp)]), h2]; ring
private lemma integral_hermite_zero_or_one_eq {k : ℕ} (hk : k ≠ 0) :
    ∫ x : ℝ, aeval x (hermite k) / Real.sqrt (k.factorial : ℝ) ∂(gaussianReal 0 1) = 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 k
  simp only [hermite_zero, map_one, one_mul] at h
  rw [integral_div, h, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hk, zero_div]
private lemma integral_mul_tanh_gaussianReal_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ x : ℝ, x * Real.tanh (b * x) ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hsinh_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ Real.sinh t := fun {t} ht ↦ by
    rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
  have hcont : Continuous (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x * Real.tanh (b * x))) := by
    have htanh : Continuous (fun x : ℝ ↦ Real.tanh (b * x)) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
        fun x ↦ (Real.cosh_pos (b * x)).ne'
    exact (by rw [gaussianPDFReal_def]; fun_prop : Continuous (gaussianPDFReal 0 1)).smul
      (continuous_id.mul htanh)
  have hnn : ∀ x : ℝ, 0 ≤ gaussianPDFReal 0 1 x • (x * Real.tanh (b * x)) := fun x ↦ by
    rw [smul_eq_mul]; refine mul_nonneg (gaussianPDFReal_nonneg 0 1 x) ?_
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (Real.tanh_eq_sinh_div_cosh _ ▸
        div_nonneg (hsinh_nn (mul_nonneg hb.le hx)) (Real.cosh_pos _).le)
    · have hpos : 0 ≤ Real.tanh (b * (-x)) := Real.tanh_eq_sinh_div_cosh _ ▸
        div_nonneg (hsinh_nn (mul_nonneg hb.le (neg_nonneg.mpr hx))) (Real.cosh_pos _).le
      rw [show b * (-x) = -(b * x) by ring, Real.tanh_neg] at hpos
      exact mul_nonneg_of_nonpos_of_nonpos hx (by linarith)
  have hint : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x * Real.tanh (b * x))) volume := by
    have hdom : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) volume :=
      (TauCeti.integrable_aeval_mul_gaussian (1 + Polynomial.X ^ 2)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp)
    refine (hdom.const_mul (√(2 * Real.pi))⁻¹).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show Real.exp (-x ^ 2 / 2) = Real.exp (-(x ^ 2 / 2)) by congr 1; ring,
      show (√(2 * Real.pi))⁻¹ * ((1 + x ^ 2) * Real.exp (-(x ^ 2 / 2))) =
        (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * (1 + x ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [Real.abs_tanh_lt_one (b * x), abs_nonneg x, sq_abs x]) (by positivity)
  have hsb : 0 < Real.sinh b := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -b < b by linarith)]
  refine integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn (x := 1) ?_
  rw [smul_eq_mul, one_mul, mul_one]
  exact (mul_pos (gaussianPDFReal_pos 0 1 1 one_ne_zero)
    (Real.tanh_eq_sinh_div_cosh _ ▸ div_pos hsb (Real.cosh_pos b))).ne'
end FiniteSpinDecoupling

section ConverseCounterexample
/-- Four-vertex path graph `{{0, 1}, {0, 2}, {1, 3}}` on `Fin 4`. -/
def pathFourEdges : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 3}}
lemma pathFourEdges_def :
    pathFourEdges = ({{0, 1}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4))) := rfl
/-- Multi-index on `pathFourEdges`: `1` on `{0, 1}`, `2` on `{0, 2}`, and `0` on `{1, 3}`. -/
def pathFourMultiIndex (e : pathFourEdges) : ℕ :=
  if e.1 = {0, 1} then 1 else if e.1 = {0, 2} then 2 else 0
lemma pathFourMultiIndex_def (e : pathFourEdges) :
    pathFourMultiIndex e = if e.1 = {0, 1} then 1 else if e.1 = {0, 2} then 2 else 0 := rfl
/-- For `β ≠ ⊤`, `twoSpinCorr` between `0` and `1` on `pathFourEdges` equals `tanh(β J_{0,1})`. -/
theorem twoSpinCorr_pathFourEdges_eq_tanh_of_ne_top {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (J : pathFourEdges → ℝ) :
    twoSpinCorr β (mixedSpinHamiltonian pathFourEdges (fun _ x ↦ x) J) 0 1 =
      Real.tanh (β.toReal * J ⟨{0, 1}, by simp [pathFourEdges]⟩) := by
  let J' : Finset (Fin 4) → ℝ := fun e ↦ if h : e ∈ pathFourEdges then J ⟨e, h⟩ else 0
  rw [mixedSpinHamiltonian_eq_hamSum, twoSpinCorr_eq_spinProdCorr _ _ (by decide : (0 : Fin 4) ≠ 1)]
  have h1 := (spinProdCorr_erase_of_unique (E := pathFourEdges) (fun _ x ↦ x) J' hβ
    (A := {0, 1}) (e₀ := {1, 3}) (v₀ := 3) (by decide) (by decide) (by decide)).1 (by decide)
  have h2 := (spinProdCorr_erase_of_unique (E := pathFourEdges.erase {1, 3}) (fun _ x ↦ x) J' hβ
    (A := {0, 1}) (e₀ := {0, 2}) (v₀ := 2) (by decide) (by decide) (by decide)).1 (by decide)
  have h3 := (spinProdCorr_erase_of_unique (E := (pathFourEdges.erase {1, 3}).erase {0, 2})
    (fun _ x ↦ x) J' hβ (A := {0, 1}) (e₀ := {0, 1}) (v₀ := 0) (by decide) (by decide)
    (by decide)).2 (by decide)
  rw [h1, h2, h3, symmDiff_self, Finset.bot_eq_empty, spinProdCorr_empty, mul_one]
  simp [J', pathFourEdges]
/-- At inverse temperature `ENNReal.ofReal b` (`0 ≤ b`), `twoSpinCorr` on `pathFourEdges` equals
`Real.tanh (b * J ⟨{0, 1}, _⟩)`. -/
theorem twoSpinCorr_pathFourEdges_eq_tanh {b : ℝ} (hb : 0 ≤ b) (J : pathFourEdges → ℝ) :
    twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian pathFourEdges (fun _ x ↦ x) J) 0 1 =
      Real.tanh (b * J ⟨{0, 1}, by simp [pathFourEdges]⟩) := by
  rw [twoSpinCorr_pathFourEdges_eq_tanh_of_ne_top ENNReal.ofReal_ne_top J, ENNReal.toReal_ofReal hb]
/-- The Fourier–Hermite coefficient at `pathFourMultiIndex` vanishes for every `β ∈ [0, ∞]`. -/
theorem hermiteCoeff_pathFourEdges_eq_zero (β : ℝ≥0∞) :
    hermiteCoeff (fun J : pathFourEdges → ℝ ↦
      twoSpinCorr β (mixedSpinHamiltonian pathFourEdges (fun _ x ↦ x) J) 0 1)
      pathFourMultiIndex = 0 := by
  let e01 : pathFourEdges := ⟨{0, 1}, by simp [pathFourEdges]⟩
  let e02 : pathFourEdges := ⟨{0, 2}, by simp [pathFourEdges]⟩
  let g : ℝ → ℝ := fun x ↦ twoSpinCorr β
    (mixedSpinHamiltonian pathFourEdges (fun _ y ↦ y) (fun e ↦ if e = e01 then x else 0)) 0 1
  have hg : ∀ J : pathFourEdges → ℝ,
      twoSpinCorr β (mixedSpinHamiltonian pathFourEdges (fun _ x ↦ x) J) 0 1 = g (J e01) := by
    intro J; by_cases hβ : β = ⊤
    · subst hβ; refine tendsto_nhds_unique
        (tendsto_twoSpinCorr_atTop (mixedSpinHamiltonian pathFourEdges (fun _ x ↦ x) J) 0 1)
        ((tendsto_twoSpinCorr_atTop (mixedSpinHamiltonian pathFourEdges (fun _ y ↦ y)
          (fun e ↦ if e = e01 then J e01 else 0)) 0 1).congr'
          (eventually_atTop.mpr ⟨0, fun b hb ↦ by
            dsimp only; rw [twoSpinCorr_pathFourEdges_eq_tanh hb,
              twoSpinCorr_pathFourEdges_eq_tanh hb]; simp [e01]⟩))
    · dsimp only [g]; rw [twoSpinCorr_pathFourEdges_eq_tanh_of_ne_top hβ,
        twoSpinCorr_pathFourEdges_eq_tanh_of_ne_top hβ]; simp [e01]
  rw [hermiteCoeff_def, show (fun J : pathFourEdges → ℝ ↦ hermitePiFun pathFourMultiIndex J *
        twoSpinCorr β (mixedSpinHamiltonian pathFourEdges (fun _ x ↦ x) J) 0 1) =
      fun J ↦ ∏ e : pathFourEdges, (aeval (J e) (hermite (pathFourMultiIndex e)) /
        Real.sqrt ((pathFourMultiIndex e).factorial : ℝ)) * (if e = e01 then g (J e) else 1) by
    ext J; rw [hg J, hermitePiFun_apply, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp,
    integral_fintype_prod_eq_prod (f := fun (e : pathFourEdges) (x : ℝ) ↦
      (aeval x (hermite (pathFourMultiIndex e)) /
        Real.sqrt ((pathFourMultiIndex e).factorial : ℝ)) * (if e = e01 then g x else 1))]
  refine Finset.prod_eq_zero (Finset.mem_univ e02) ?_
  simp only [show e02 ≠ e01 by decide, ↓reduceIte, mul_one]
  exact integral_hermite_zero_or_one_eq (by decide : pathFourMultiIndex e02 ≠ 0)
/-- On `pathFourEdges`, `spinFlipIndexCoeff pathFourEdges a 0 1 pathFourMultiIndex = 1`. -/
theorem spinFlipIndexCoeff_pathFourEdges_eq_one (a : Fin 4 → Bool) :
    spinFlipIndexCoeff pathFourEdges a 0 1 pathFourMultiIndex = 1 := by
  rw [spinFlipIndexCoeff_eq_prod_oddEdgeSupport,
    show oddEdgeSupport pathFourMultiIndex = {⟨{0, 1}, by simp [pathFourEdges]⟩} by
      ext ⟨e, he⟩; simp only [mem_oddEdgeSupport_iff, Finset.mem_singleton, Subtype.ext_iff]
      have he' := he; simp only [pathFourEdges, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl <;> decide +revert,
    Finset.prod_singleton, isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
  cases a 0 <;> cases a 1 <;> norm_num
end ConverseCounterexample
section LowFrequencyEven
private lemma isPath_length_le_card_toHypergraph {N : ℕ} {E' : Finset (Finset (Fin N))}
    {u v : Fin N} {p : (toHypergraph E').Walk u v} (hp : p.IsPath) : p.length ≤ E'.card := by
  have hsub : p.edges.toFinset ⊆ E'.image (fun e : Finset (Fin N) ↦ (e : Set (Fin N))) := by
    intro s hs; obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp
      (p.mem_edgeSet_of_mem_edges (List.mem_toFinset.mp hs)); exact Finset.mem_image_of_mem _ he
  exact (p.length_edges.symm.trans (List.toFinset_card_of_nodup hp.2).symm).trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_image_of_injective _ Finset.coe_injective))
private lemma toHypergraph_isSubhypergraph_of_subset {N : ℕ} {E₁ E₂ : Finset (Finset (Fin N))}
    (hsub : E₁ ⊆ E₂) : (toHypergraph E₁).IsSubhypergraph (toHypergraph E₂) := by
  rw [isSubhypergraph_iff]; refine ⟨by simp, fun s hs ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp hs
  exact coe_mem_toHypergraph_edgeSet_iff.mpr (hsub he)
private lemma mem_oddVertexSupport_of_hermiteCoeff_ne_zero {N : ℕ}
    {E : Finset (Finset (Fin N))} {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) {β : ℝ≥0∞} {i j : Fin N} (hij : i ≠ j) {n : E → ℕ}
    (hne : hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0) :
    i ∈ vertexSupport (oddEdgeFinsetSupport n) ∧ j ∈ vertexSupport (oddEdgeFinsetSupport n) := by
  have hsite : ∀ u v : Fin N, u ≠ v →
      hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) u v) n ≠ 0 →
      u ∈ vertexSupport (oddEdgeFinsetSupport n) := fun u v huv hne' ↦ by
    by_contra hu; apply hne'
    refine hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one E hρ_odd hρ_meas
      β u v n ⟨fun l ↦ !decide (l = u), ?_⟩
    rw [spinFlipIndexCoeff_eq_prod_oddEdgeSupport]
    have hprod : (∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 (fun l ↦ !decide (l = u))) = 1 :=
      Finset.prod_eq_one fun e he ↦ Finset.prod_eq_one fun l hl ↦ by
        simp [show l ≠ u from fun h ↦ hu (mem_vertexSupport_iff.mpr
          ⟨e.1, mem_oddEdgeFinsetSupport_iff.mpr ⟨e.2, mem_oddEdgeSupport_iff.mp he⟩, h ▸ hl⟩)]
    simp [huv.symm, hprod]
  refine ⟨hsite i j hij hne, hsite j i hij.symm ?_⟩
  rwa [show (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) j i) =
    fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j from
      funext fun _ ↦ twoSpinCorr_comm _ _ j i]
private lemma isingSpinProd_componentFlip_eq_one {N : ℕ} {F : Finset (Finset (Fin N))}
    {i : Fin N} {a : Fin N → Bool} (ha : ∀ l, a l = false ↔ l ∈ (toHypergraph F).componentOf i)
    {e : Finset (Fin N)} (heF : e ∈ F) (heEven : Even e.card) : isingSpinProd e a = 1 := by
  let G := toHypergraph F
  by_cases hex : ∃ v ∈ e, v ∈ G.componentOf i
  · obtain ⟨v, hve, hvC⟩ := hex
    have hsub : (e : Set (Fin N)) ⊆ G.componentOf i := by
      rw [← G.componentOf_eq_of_mem_components (G.componentOf_mem_components (Set.mem_univ i)) hvC]
      exact G.subset_componentOf_of_mem_edgeSet (coe_mem_toHypergraph_edgeSet_iff.mpr heF) hve
    rw [isingSpinProd_def, Finset.prod_congr rfl fun l hl ↦ by
      rw [(ha l).mpr (hsub hl), isingSpin_false], Finset.prod_const]
    exact Even.neg_one_pow heEven
  · push Not at hex; rw [isingSpinProd_def]; exact Finset.prod_eq_one fun l hl ↦ by
      cases hal : a l
      · exact absurd ((ha l).mp hal) (hex l hl)
      · exact isingSpin_true
/-- Low-frequency vanishing for mixed even $p$-spin models: when all hyperedges have even size and
`hermiteCoeff (twoSpinCorr β · i j) n ≠ 0` (`i ≠ j`), `i` and `j` are connected in `E(n)`. -/
theorem lowfrequency_vanish_of_even {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hEven : ∀ e ∈ E, Even e.card) {β : ℝ≥0∞} {i j : Fin N} (hij : i ≠ j) {n : E → ℕ}
    (hne : hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0) :
    i ∈ vertexSupport (edgeFinsetSupport n) ∧ j ∈ vertexSupport (edgeFinsetSupport n) ∧
      (toHypergraph (edgeFinsetSupport n)).VertReachable i j ∧
      (toHypergraph E).VertReachable i j ∧
      (toHypergraph E).edist i j ≤ ((edgeSupport n).card : ℕ∞) ∧
      (toHypergraph E).dist i j ≤ (edgeSupport n).card := by
  classical
  have ⟨hi_odd, hj_odd⟩ := mem_oddVertexSupport_of_hermiteCoeff_ne_zero hρ_odd hρ_meas hij hne
  have hmono := vertexSupport_mono (oddEdgeFinsetSupport_subset_edgeFinsetSupport n)
  let Gn := toHypergraph (edgeFinsetSupport n)
  have hreach_n : Gn.VertReachable i j := by
    by_contra hno; apply hne
    let a : Fin N → Bool := fun l ↦ decide (l ∉ Gn.componentOf i)
    have ha : ∀ l, a l = false ↔ l ∈ Gn.componentOf i := fun l ↦ by simp [a]
    refine hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one E hρ_odd hρ_meas
      β i j n ⟨a, ?_⟩
    rw [spinFlipIndexCoeff_eq_prod_edgeSupport,
      (ha i).mpr (Gn.mem_componentOf_self (Set.mem_univ i)), isingSpin_false,
      show isingSpin (a j) = 1 by
        dsimp only [a]; rw [decide_eq_true (mt mem_componentOf_iff.mp hno), isingSpin_true],
      Finset.prod_eq_one fun e he ↦ by
        rw [isingSpinProd_componentFlip_eq_one ha (mem_edgeFinsetSupport_iff.mpr
          ⟨e.2, mem_edgeSupport_iff.mp he⟩) (hEven e.1 e.2), one_pow]]; ring
  have hsubG : Gn.IsSubhypergraph (toHypergraph E) :=
    toHypergraph_isSubhypergraph_of_subset (edgeFinsetSupport_subset n)
  have hreach_E : (toHypergraph E).VertReachable i j := hreach_n.of_isSubhypergraph hsubG
  obtain ⟨p, hp⟩ := vertReachable_iff_exists_isPath.mp hreach_n
  have hplen : p.length ≤ (edgeSupport n).card := by
    simpa [card_edgeFinsetSupport] using isPath_length_le_card_toHypergraph hp
  have hed : (toHypergraph E).edist i j ≤ ((edgeSupport n).card : ℕ∞) :=
    ((toHypergraph E).edist_le_walk_length (p.ofSubhypergraph hsubG)).trans
      (by rw [Walk.length_ofSubhypergraph]; exact Nat.cast_le.mpr hplen)
  exact ⟨hmono hi_odd, hmono hj_odd, hreach_n, hreach_E, hed,
    Nat.cast_le.mp (((toHypergraph E).edist_eq_coe_dist hreach_E).symm ▸ hed)⟩
/-- Contrapositive form of `lowfrequency_vanish_of_even`. -/
theorem hermiteCoeff_twoSpinCorr_eq_zero_of_card_lt_edist_of_even {N : ℕ}
    {E : Finset (Finset (Fin N))} {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hEven : ∀ e ∈ E, Even e.card) {β : ℝ≥0∞}
    {i j : Fin N} (hij : i ≠ j) {n : E → ℕ}
    (hlt : ((edgeSupport n).card : ℕ∞) < (toHypergraph E).edist i j) :
    hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n = 0 := by
  by_contra hne
  exact not_lt_of_ge (lowfrequency_vanish_of_even hρ_odd hρ_meas hEven hij hne).2.2.2.2.1 hlt
end LowFrequencyEven
section HypertreeLemma
private lemma vertReachable_deleteEdge_of_notMem_edges {V : Type*} {H : Hypergraph V} {e₀ : Set V} :
    ∀ {a b z : V} (r : H.Walk a b), e₀ ∉ r.edges → z ∈ r.vertices →
      (H.deleteEdge e₀).VertReachable a z
  | a, _, z, .nil ha, _, hz => by
    rw [Walk.vertices_nil, List.mem_singleton] at hz; subst hz; exact vertReachable_self_iff.mpr ha
  | a, _, z, .cons (v := x) g hg ha hx _ r', he₀, hz => by
    have hg' : g ∈ E(H.deleteEdge e₀) :=
      mem_deleteEdge_edgeSet_iff.mpr ⟨hg, fun h ↦ he₀ (by simp [h])⟩
    simp only [Walk.vertices_cons, List.mem_cons] at hz; rcases hz with rfl | hzr
    · exact vertReachable_self_iff.mpr (H.mem_vertexSet_of_mem_edgeSet hg ha)
    · exact (VertReachable.of_mem_edgeSet hg' ha hx).trans
        (vertReachable_deleteEdge_of_notMem_edges r' (fun h ↦ he₀ (by simp [h])) hzr)
private lemma exists_hyperleaf_ne_of_isAcyclic {N : ℕ} {C : Hypergraph (Fin N)}
    (hA : C.IsAcyclic) {i : Fin N} (hiE : ∃ e ∈ E(C), i ∈ e)
    (hcard2 : ∀ e ∈ E(C), ∃ x ∈ e, ∃ y ∈ e, x ≠ y) :
    ∃ v ∈ V(C), v ≠ i ∧ ∃! e : Set (Fin N), e ∈ E(C) ∧ v ∈ e := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (v : Fin N) (p : C.Walk v i), p.IsPath ∧ p.length = k
  have hP1 : P 1 := by
    obtain ⟨e, he, hie⟩ := hiE; obtain ⟨x, hxe, y, hye, hxy⟩ := hcard2 e he
    exact if hxi : x = i then
      ⟨y, Walk.single e he hye (hxi ▸ hxe) (hxi ▸ hxy.symm),
        Walk.isPath_single e he hye (hxi ▸ hxe) (hxi ▸ hxy.symm), rfl⟩
    else ⟨x, Walk.single e he hxe hie hxi, Walk.isPath_single e he hxe hie hxi, rfl⟩
  have hPbound : ∀ k, P k → k ≤ N := by
    rintro k ⟨_, p, hp, rfl⟩; have hle := hp.length_add_one_le_order (Set.toFinite V(C))
    have hord : C.order ≤ N :=
      order_def C ▸ (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
    omega
  let S : Finset ℕ := (Finset.range (N + 1)).filter P
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hPbound 1 hP1; omega), hP1⟩⟩
  set kMax := S.max' hS_ne
  have hkMax_ge : ∀ k, P k → k ≤ kMax := fun k hk ↦ Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hPbound k hk)), hk⟩)
  have hk1 : 1 ≤ kMax := hkMax_ge 1 hP1
  obtain ⟨v, p, hp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  cases hp_eq : p with
  | nil _ => rw [hp_eq, Walk.length_nil] at hplen; omega
  | @cons _ w _ e₀ he₀ hv₀ hw₀ hvw p_tail =>
    have hp' : (Walk.cons e₀ he₀ hv₀ hw₀ hvw p_tail).IsPath := hp_eq ▸ hp
    rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons, List.nodup_cons,
      List.nodup_cons] at hp'
    refine ⟨v, C.mem_vertexSet_of_mem_edgeSet he₀ hv₀,
      fun h ↦ hp'.1.1 (h ▸ p_tail.end_mem_vertices), e₀, ⟨he₀, hv₀⟩, ?_⟩
    rintro f ⟨hfE, hvf⟩; by_contra hfe
    have hf' : f ∈ E(C.deleteEdge e₀) := mem_deleteEdge_edgeSet_iff.mpr ⟨hfE, hfe⟩
    have hno_wv := hA.not_vertReachable_deleteEdge_of_mem he₀ hw₀ hv₀ hvw.symm
    have hz_not : ∀ z ∈ f, z ∉ p_tail.vertices := fun z hzf hzv ↦
      hno_wv ((vertReachable_deleteEdge_of_notMem_edges p_tail hp'.2.1 hzv).trans
        (VertReachable.of_mem_edgeSet hf' hzf hvf))
    have hf_not : f ∉ p_tail.edges := fun hfp ↦ by
      obtain ⟨z, hzv, _, -, -, hzf, -⟩ := p_tail.exists_mem_vertices_of_mem_edges hfp
      exact hz_not z hzf hzv
    obtain ⟨x, hxf, y, hyf, hxy⟩ := hcard2 f hfE
    have ⟨u, huf, huv⟩ : ∃ u ∈ f, u ≠ v :=
      if hxv : x = v then ⟨y, hyf, fun h ↦ hxy (hxv.trans h.symm)⟩ else ⟨x, hxf, hxv⟩
    let pExt : C.Walk u i := Walk.cons f hfE huf hvf huv (Walk.cons e₀ he₀ hv₀ hw₀ hvw p_tail)
    have hpExt : pExt.IsPath := by
      rw [Walk.isPath_iff]
      simp only [pExt, Walk.vertices_cons, Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨⟨huv, hz_not u huf⟩, hp'.1.1, hp'.1.2⟩, ⟨hfe, hf_not⟩, hp'.2.1, hp'.2.2⟩
    rw [hp_eq] at hplen
    have := hkMax_ge (kMax + 1) ⟨u, pExt, hpExt, by simp [pExt, hplen, kMax]⟩; omega
/-- Local hypertree vanishing lemma: when `ballSubhypergraph (toHypergraph E) i r` is a hypertree
and `hermiteCoeff (twoSpinCorr β · i j) n ≠ 0` (`i ≠ j`), `min r (d(i, j)) ≤ |(edgeSupport n)|`. -/
theorem hypertree_vanish_of_lt_min {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hE : ∀ e ∈ E, 2 ≤ e.card) {β : ℝ≥0∞} {i j : Fin N} (hij : i ≠ j) {r : ℕ}
    (hTree : (ballSubhypergraph (toHypergraph E) i r).IsHypertree) {n : E → ℕ}
    (hne : hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n ≠ 0) :
    i ∈ vertexSupport (oddEdgeFinsetSupport n) ∧ j ∈ vertexSupport (oddEdgeFinsetSupport n) ∧
      i ∈ vertexSupport (edgeFinsetSupport n) ∧ j ∈ vertexSupport (edgeFinsetSupport n) ∧
      min (r : ℕ∞) ((toHypergraph E).edist i j) ≤ ((edgeSupport n).card : ℕ∞) := by
  have ⟨hi_odd, hj_odd⟩ := mem_oddVertexSupport_of_hermiteCoeff_ne_zero hρ_odd hρ_meas hij hne
  have hmono := vertexSupport_mono (oddEdgeFinsetSupport_subset_edgeFinsetSupport n)
  refine ⟨hi_odd, hj_odd, hmono hi_odd, hmono hj_odd, ?_⟩
  by_contra hlt_min; push Not at hlt_min; obtain ⟨hlt_r, hlt_d⟩ := lt_min_iff.mp hlt_min
  let G := toHypergraph E; let Eodd := oddEdgeFinsetSupport n
  let Godd := toHypergraph Eodd; let Ci := Godd.induce (Godd.componentOf i)
  have hodd_sub_E : Eodd ⊆ E := oddEdgeFinsetSupport_subset n
  have hGodd_sub : Godd.IsSubhypergraph G := toHypergraph_isSubhypergraph_of_subset hodd_sub_E
  have hcard_odd_le : Eodd.card ≤ (edgeSupport n).card := by
    rw [card_oddEdgeFinsetSupport]; exact Finset.card_le_card (oddEdgeSupport_subset_edgeSupport n)
  have hed_le : ∀ u ∈ Godd.componentOf i, G.edist i u ≤ ((edgeSupport n).card : ℕ∞) := fun u hu ↦ by
    obtain ⟨p, hp⟩ := vertReachable_iff_exists_isPath.mp (mem_componentOf_iff.mp hu)
    refine (G.edist_le_walk_length (p.ofSubhypergraph hGodd_sub)).trans ?_
    rw [Walk.length_ofSubhypergraph]
    exact Nat.cast_le.mpr ((isPath_length_le_card_toHypergraph hp).trans hcard_odd_le)
  have hCi_ball : Godd.componentOf i ⊆ ballSet G i r :=
    fun u hu ↦ ⟨Set.mem_univ u, (hed_le u hu).trans hlt_r.le⟩
  have hCi_sub_ball : Ci.IsSubhypergraph (ballSubhypergraph G i r) := isSubhypergraph_iff.mpr
    ⟨by rw [induce_vertexSet, toHypergraph_vertexSet, Set.univ_inter, ballSubhypergraph_vertexSet]
        exact hCi_ball, fun e he ↦ mem_ballSubhypergraph_edgeSet_iff.mpr
        ⟨hGodd_sub.2 (mem_induce_edgeSet_iff.mp he).1,
          (mem_induce_edgeSet_iff.mp he).2.trans hCi_ball⟩⟩
  have hj_not_Ci : j ∉ Godd.componentOf i := fun hjC ↦ not_lt_of_ge (hed_le j hjC) hlt_d
  have hiE_Ci : ∃ e ∈ E(Ci), i ∈ e := by
    obtain ⟨e, heOdd, hie⟩ := mem_vertexSupport_iff.mp hi_odd
    have heGodd : (e : Set (Fin N)) ∈ E(Godd) := coe_mem_toHypergraph_edgeSet_iff.mpr heOdd
    exact ⟨(e : Set (Fin N)),
      mem_induce_edgeSet_iff.mpr ⟨heGodd, Godd.subset_componentOf_of_mem_edgeSet heGodd hie⟩, hie⟩
  have hcard2_Ci : ∀ e ∈ E(Ci), ∃ x ∈ e, ∃ y ∈ e, x ≠ y := fun s hs ↦ by
    obtain ⟨e, heOdd, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp (mem_induce_edgeSet_iff.mp hs).1
    have h1lt : 1 < e.card := by have := hE e (hodd_sub_E heOdd); omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt; exact ⟨x, hx, y, hy, hxy⟩
  obtain ⟨v, hv_Ci, hv_ne_i, e₀, ⟨he₀_Ci, hv_e₀⟩, huniq_Ci⟩ := exists_hyperleaf_ne_of_isAcyclic
    (isAcyclic_of_isSubhypergraph hTree.isAcyclic hCi_sub_ball) hiE_Ci hcard2_Ci
  have hv_comp : v ∈ Godd.componentOf i := (Set.mem_inter_iff _ _ _).mp hv_Ci |>.2
  have hv_ne_j : v ≠ j := fun h ↦ hj_not_Ci (h ▸ hv_comp)
  obtain ⟨e₀F, he₀F_odd, he₀F_eq⟩ :=
    mem_toHypergraph_edgeSet_iff.mp (mem_induce_edgeSet_iff.mp he₀_Ci).1
  have he₀F_E : e₀F ∈ E := hodd_sub_E he₀F_odd
  have hv_e₀F : v ∈ e₀F := by rw [← Finset.mem_coe, he₀F_eq]; exact hv_e₀
  have huniq_odd : ∀ e ∈ oddEdgeSupport n, v ∈ e.1 → e = ⟨e₀F, he₀F_E⟩ := fun e he hve ↦ by
    have he_Godd : (e.1 : Set (Fin N)) ∈ E(Godd) := coe_mem_toHypergraph_edgeSet_iff.mpr
      (mem_oddEdgeFinsetSupport_iff.mpr ⟨e.2, mem_oddEdgeSupport_iff.mp he⟩)
    have he_sub : (e.1 : Set (Fin N)) ⊆ Godd.componentOf i := by
      rw [← Godd.componentOf_eq_of_mem_components
        (Godd.componentOf_mem_components (Set.mem_univ i)) hv_comp]
      exact Godd.subset_componentOf_of_mem_edgeSet he_Godd hve
    exact Subtype.ext (Finset.coe_injective ((huniq_Ci (e.1 : Set (Fin N))
      ⟨mem_induce_edgeSet_iff.mpr ⟨he_Godd, he_sub⟩, hve⟩).trans he₀F_eq.symm))
  apply hne; let a : Fin N → Bool := fun l ↦ !decide (l = v)
  refine hermiteCoeff_twoSpinCorr_eq_zero_of_spinFlipIndexCoeff_eq_neg_one E hρ_odd hρ_meas
    β i j n ⟨a, ?_⟩
  rw [spinFlipIndexCoeff_eq_prod_oddEdgeSupport]
  have he₀_mem : (⟨e₀F, he₀F_E⟩ : E) ∈ oddEdgeSupport n :=
    mem_oddEdgeSupport_iff.mpr (mem_oddEdgeFinsetSupport_iff.mp he₀F_odd).2
  have hprod : (∏ e ∈ oddEdgeSupport n, isingSpinProd e.1 a) = -1 := by
    rw [Finset.prod_eq_single ⟨e₀F, he₀F_E⟩]
    · rw [isingSpinProd_def, ← Finset.mul_prod_erase e₀F _ hv_e₀F,
        show isingSpin (a v) = -1 by simp [a], Finset.prod_eq_one fun l hl ↦ by
          simp [a, Finset.ne_of_mem_erase hl], mul_one]
    · exact fun e he hne_e ↦ Finset.prod_eq_one fun l hl ↦ by
        simp [a, show l ≠ v from fun h ↦ hne_e (huniq_odd e he (h ▸ hl))]
    · exact fun hnot ↦ absurd he₀_mem hnot
  simp [a, hv_ne_i.symm, hv_ne_j.symm, hprod]
/-- Contrapositive form of `hypertree_vanish_of_lt_min`. -/
theorem hermiteCoeff_twoSpinCorr_eq_zero_of_card_lt_min_of_isHypertree {N : ℕ}
    {E : Finset (Finset (Fin N))} {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p))
    (hρ_meas : ∀ p, Measurable (ρ p)) (hE : ∀ e ∈ E, 2 ≤ e.card) {β : ℝ≥0∞}
    {i j : Fin N} (hij : i ≠ j) {r : ℕ}
    (hTree : (ballSubhypergraph (toHypergraph E) i r).IsHypertree) {n : E → ℕ}
    (hlt : ((edgeSupport n).card : ℕ∞) < min (r : ℕ∞) ((toHypergraph E).edist i j)) :
    hermiteCoeff (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) n = 0 := by
  by_contra hne
  exact not_lt_of_ge (hypertree_vanish_of_lt_min hρ_odd hρ_meas hE hij hTree hne).2.2.2.2 hlt
end HypertreeLemma
section OddHyperedgeCounterexamples
private lemma hermiteCoeff_four_tanh_eq_and_pos {N : ℕ} {E : Finset (Finset (Fin N))}
    (e₁ e₂ e₃ e₄ : E) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄) (h23 : e₂ ≠ e₃)
    (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) {i j : Fin N} {b : ℝ} (hb : 0 < b) (n : E → ℕ)
    (hn : ∀ e : E, n e = if e ∈ ({e₁, e₂, e₃, e₄} : Finset E) then 1 else 0)
    (hcorr : ∀ J : E → ℝ, twoSpinCorr (ENNReal.ofReal b)
      (mixedSpinHamiltonian E (fun _ x ↦ x) J) i j = Real.tanh (b * J e₁) * Real.tanh (b * J e₂) *
        Real.tanh (b * J e₃) * Real.tanh (b * J e₄)) :
    hermiteCoeff (fun J : E → ℝ ↦
      twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E (fun _ x ↦ x) J) i j) n =
      (∫ x : ℝ, x * Real.tanh (b * x) ∂(gaussianReal 0 1)) ^ 4 ∧
    0 < hermiteCoeff (fun J : E → ℝ ↦
      twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E (fun _ x ↦ x) J) i j) n := by
  classical
  let A : Finset E := {e₁, e₂, e₃, e₄}
  have heq : hermiteCoeff (fun J : E → ℝ ↦
        twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E (fun _ x ↦ x) J) i j) n =
      (∫ x : ℝ, x * Real.tanh (b * x) ∂(gaussianReal 0 1)) ^ 4 := by
    rw [hermiteCoeff_def, show (fun J : E → ℝ ↦ hermitePiFun n J *
        twoSpinCorr (ENNReal.ofReal b) (mixedSpinHamiltonian E (fun _ x ↦ x) J) i j) =
        fun J ↦ ∏ e : E, if e ∈ A then J e * Real.tanh (b * J e) else 1 by
      ext J; rw [hcorr J, hermitePiFun_apply, show (∏ e : E, aeval (J e) (hermite (n e)) /
          Real.sqrt ((n e).factorial : ℝ)) = ∏ e ∈ A, J e by
        rw [← Finset.prod_subset (Finset.subset_univ A)]
        · exact Finset.prod_congr rfl fun e he ↦ by simp [hn e, he, A]
        · intro e _ he; simp [hn e, he, A],
        Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      simp only [A, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
        Finset.mem_singleton, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]; ring,
      integral_fintype_prod_eq_prod
        (f := fun (e : E) (x : ℝ) ↦ if e ∈ A then x * Real.tanh (b * x) else 1),
      ← Finset.prod_subset (Finset.subset_univ A)]
    · simp only [A, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
        Finset.mem_singleton, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true,
        true_or, or_true, ↓reduceIte]; ring
    · intro e _ he; simp [he]
  exact ⟨heq, heq ▸ pow_pos (integral_mul_tanh_gaussianReal_pos hb) 4⟩
/-- The 7-vertex hypergraph `{{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}, {0, 3, 6}}` on `Fin 7`. -/
def sevenCounterexampleEdges : Finset (Finset (Fin 7)) :=
  {{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}, {0, 3, 6}}
lemma sevenCounterexampleEdges_def : sevenCounterexampleEdges =
    ({{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}, {0, 3, 6}} : Finset (Finset (Fin 7))) := rfl
/-- Multi-index on `sevenCounterexampleEdges` equal to `0` on `{0, 3, 6}` and `1` elsewhere. -/
def sevenCounterexampleMultiIndex (e : sevenCounterexampleEdges) : ℕ :=
  if e.1 = {0, 3, 6} then 0 else 1
lemma sevenCounterexampleMultiIndex_def (e : sevenCounterexampleEdges) :
    sevenCounterexampleMultiIndex e = if e.1 = {0, 3, 6} then 0 else 1 := rfl
/-- Decoupling of `⟨σ_1 σ_4⟩` on `sevenCounterexampleEdges` into four `tanh` factors (`0 ≤ b`). -/
theorem twoSpinCorr_sevenCounterexample_eq {b : ℝ} (hb : 0 ≤ b)
    (J : sevenCounterexampleEdges → ℝ) : twoSpinCorr (ENNReal.ofReal b)
      (mixedSpinHamiltonian sevenCounterexampleEdges (fun _ x ↦ x) J) 1 4 =
      Real.tanh (b * J ⟨{1, 2, 3}, by simp [sevenCounterexampleEdges]⟩) *
        Real.tanh (b * J ⟨{2, 3}, by simp [sevenCounterexampleEdges]⟩) *
        Real.tanh (b * J ⟨{4, 5, 6}, by simp [sevenCounterexampleEdges]⟩) *
        Real.tanh (b * J ⟨{5, 6}, by simp [sevenCounterexampleEdges]⟩) := by
  let J' : Finset (Fin 7) → ℝ := fun e ↦ if h : e ∈ sevenCounterexampleEdges then J ⟨e, h⟩ else 0
  rw [mixedSpinHamiltonian_eq_hamSum, twoSpinCorr_eq_spinProdCorr _ _ (by decide : (1 : Fin 7) ≠ 4)]
  have herase := (spinProdCorr_erase_of_unique (E := sevenCounterexampleEdges) (fun _ x ↦ x) J'
    (β := ENNReal.ofReal b) ENNReal.ofReal_ne_top (A := {1, 4}) (e₀ := {0, 3, 6}) (v₀ := 0)
    (by decide) (by decide) fun e he hv ↦ by
      simp only [sevenCounterexampleEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp at hv)).1
    (by decide)
  rw [herase, show sevenCounterexampleEdges.erase {0, 3, 6} =
      ({({1, 2, 3} : Finset (Fin 7)), {2, 3}, {4, 5, 6}, {5, 6}}) by decide,
    spinProdCorr_two_triangles (N := 7) (a₁ := 1) (b₁ := 2) (c₁ := 3) (a₂ := 4) (b₂ := 5)
      (c₂ := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) J' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb]
  simp [J', sevenCounterexampleEdges]
/-- Positivity and formula `(∫ x, x * tanh(b * x) ∂γ)^4` for `hermiteCoeff` on `Fin 7` (`b > 0`). -/
theorem hermiteCoeff_sevenCounterexample_eq_and_pos {b : ℝ} (hb : 0 < b) :
    hermiteCoeff (fun J : sevenCounterexampleEdges → ℝ ↦ twoSpinCorr (ENNReal.ofReal b)
      (mixedSpinHamiltonian sevenCounterexampleEdges (fun _ x ↦ x) J) 1 4)
      sevenCounterexampleMultiIndex = (∫ x : ℝ, x * Real.tanh (b * x) ∂(gaussianReal 0 1)) ^ 4 ∧
    0 < hermiteCoeff (fun J : sevenCounterexampleEdges → ℝ ↦ twoSpinCorr (ENNReal.ofReal b)
      (mixedSpinHamiltonian sevenCounterexampleEdges (fun _ x ↦ x) J) 1 4)
      sevenCounterexampleMultiIndex :=
  hermiteCoeff_four_tanh_eq_and_pos
    ⟨{1, 2, 3}, by simp [sevenCounterexampleEdges]⟩ ⟨{2, 3}, by simp [sevenCounterexampleEdges]⟩
    ⟨{4, 5, 6}, by simp [sevenCounterexampleEdges]⟩ ⟨{5, 6}, by simp [sevenCounterexampleEdges]⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb
    sevenCounterexampleMultiIndex (fun ⟨e, he⟩ ↦ by
      simp only [sevenCounterexampleEdges, Finset.mem_insert, Finset.mem_singleton] at he
      simp only [sevenCounterexampleMultiIndex_def, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff]; rcases he with rfl | rfl | rfl | rfl | rfl <;> decide +revert)
    (fun J ↦ twoSpinCorr_sevenCounterexample_eq hb.le J)
/-- Disconnectedness of `1` and `4` in `edgeFinsetSupport sevenCounterexampleMultiIndex`. -/
theorem not_vertReachable_sevenCounterexample :
    ¬ (toHypergraph (edgeFinsetSupport sevenCounterexampleMultiIndex)).VertReachable 1 4 := by
  intro hreach
  have hpres : ∀ u v : Fin 7,
      (toHypergraph (edgeFinsetSupport sevenCounterexampleMultiIndex)).Adj u v →
        (u ∈ ({1, 2, 3} : Finset (Fin 7)) ↔ v ∈ ({1, 2, 3} : Finset (Fin 7))) := by
    intro u v ⟨s, hs, hu, hv⟩; obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp hs
    obtain ⟨heE, hpos⟩ := mem_edgeFinsetSupport_iff.mp he
    simp only [sevenCounterexampleEdges, Finset.mem_insert, Finset.mem_singleton] at heE
    rcases heE with rfl | rfl | rfl | rfl | rfl <;>
      first | (simp [sevenCounterexampleMultiIndex] at hpos; done) |
        (fin_cases u <;> fin_cases v <;> simp_all)
  have hrt : ∀ {u v : Fin 7}, Relation.ReflTransGen
      (toHypergraph (edgeFinsetSupport sevenCounterexampleMultiIndex)).Adj u v →
      (u ∈ ({1, 2, 3} : Finset (Fin 7)) ↔ v ∈ ({1, 2, 3} : Finset (Fin 7))) := fun h ↦ by
    induction h with
    | refl => exact Iff.rfl
    | tail _ hab ih => exact ih.trans (hpres _ _ hab)
  exact absurd ((hrt hreach.2.2).mp (by decide : (1 : Fin 7) ∈ ({1, 2, 3} : Finset (Fin 7))))
    (by decide)
/-- Non-acyclicity of `ballSubhypergraph (toHypergraph sevenCounterexampleEdges) 1 1`. -/
theorem not_isAcyclic_ball_sevenCounterexample :
    ¬ (ballSubhypergraph (toHypergraph sevenCounterexampleEdges) 1 1).IsAcyclic := by
  intro hA; let G := toHypergraph sevenCounterexampleEdges; let B := ballSubhypergraph G 1 1
  have he123 : (({1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ∈ E(G) :=
    coe_mem_toHypergraph_edgeSet_iff.mpr (by simp [sevenCounterexampleEdges])
  have he23 : (({2, 3} : Finset (Fin 7)) : Set (Fin 7)) ∈ E(G) :=
    coe_mem_toHypergraph_edgeSet_iff.mpr (by simp [sevenCounterexampleEdges])
  have hsub123 : (({1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ⊆ ballSet G 1 1 := fun x hx ↦ by
    refine ⟨Set.mem_univ x, ?_⟩; by_cases hx1 : x = 1
    · subst hx1; rw [G.edist_self_of_mem (Set.mem_univ 1)]; exact zero_le
    · exact (G.edist_le_walk_length (Walk.single _ he123 (by simp) hx (Ne.symm hx1))).trans
        (by simp)
  have hsub23 : (({2, 3} : Finset (Fin 7)) : Set (Fin 7)) ⊆ ballSet G 1 1 :=
    (Finset.coe_subset.mpr (by decide : ({2, 3} : Finset (Fin 7)) ⊆ {1, 2, 3})).trans hsub123
  let cyc : B.Walk 2 2 := Walk.cons (({1, 2, 3} : Finset (Fin 7)) : Set (Fin 7))
    (mem_ballSubhypergraph_edgeSet_iff.mpr ⟨he123, hsub123⟩) (by simp) (by simp)
    (by decide : (2 : Fin 7) ≠ 3) (Walk.single (({2, 3} : Finset (Fin 7)) : Set (Fin 7))
      (mem_ballSubhypergraph_edgeSet_iff.mpr ⟨he23, hsub23⟩) (by simp) (by simp)
      (by decide : (3 : Fin 7) ≠ 2))
  refine hA cyc (Walk.isCycle_iff.mpr ⟨by simp [cyc], by simp [cyc], ?_⟩)
  simp only [cyc, Walk.edges_cons, Walk.edges_single, List.nodup_cons, List.mem_singleton,
    List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_self, and_true]
  exact fun h ↦ absurd (Finset.coe_injective h : ({1, 2, 3} : Finset (Fin 7)) = {2, 3}) (by decide)
/-- Deleted-bridge hypergraph `{{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}}` on `Fin 7`. -/
def sevenDeletedEdges : Finset (Finset (Fin 7)) := {{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}}
lemma sevenDeletedEdges_def :
    sevenDeletedEdges = ({{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}} : Finset (Finset (Fin 7))) := rfl
/-- Constant-`1` multi-index on `sevenDeletedEdges`. -/
def sevenDeletedMultiIndex (_ : sevenDeletedEdges) : ℕ := 1
lemma sevenDeletedMultiIndex_def (e : sevenDeletedEdges) : sevenDeletedMultiIndex e = 1 := rfl
/-- Infinite distance `edist 1 4 = ⊤` alongside positive `hermiteCoeff` on `sevenDeletedEdges`. -/
theorem sevenDeleted_edist_top_and_hermiteCoeff_pos {b : ℝ} (hb : 0 < b) :
    (toHypergraph sevenDeletedEdges).edist 1 4 = ⊤ ∧
    0 < hermiteCoeff (fun J : sevenDeletedEdges → ℝ ↦ twoSpinCorr (ENNReal.ofReal b)
      (mixedSpinHamiltonian sevenDeletedEdges (fun _ x ↦ x) J) 1 4) sevenDeletedMultiIndex := by
  have hsupp : edgeFinsetSupport sevenCounterexampleMultiIndex = sevenDeletedEdges := by
    decide +revert
  refine ⟨edist_eq_top_iff_not_vertReachable.mpr (hsupp ▸ not_vertReachable_sevenCounterexample),
    (hermiteCoeff_four_tanh_eq_and_pos
      ⟨{1, 2, 3}, by simp [sevenDeletedEdges]⟩ ⟨{2, 3}, by simp [sevenDeletedEdges]⟩
      ⟨{4, 5, 6}, by simp [sevenDeletedEdges]⟩ ⟨{5, 6}, by simp [sevenDeletedEdges]⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb
      sevenDeletedMultiIndex (fun ⟨e, he⟩ ↦ by
        simp only [sevenDeletedEdges, Finset.mem_insert, Finset.mem_singleton] at he
        simp only [sevenDeletedMultiIndex_def, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff]; rcases he with rfl | rfl | rfl | rfl <;> decide +revert) fun J ↦ ?_).2⟩
  let J' : Finset (Fin 7) → ℝ := fun e ↦ if h : e ∈ sevenDeletedEdges then J ⟨e, h⟩ else 0
  rw [mixedSpinHamiltonian_eq_hamSum, twoSpinCorr_eq_spinProdCorr _ _ (by decide : (1 : Fin 7) ≠ 4)]
  change spinProdCorr (ENNReal.ofReal b)
    (hamSum {{1, 2, 3}, {2, 3}, {4, 5, 6}, {5, 6}} (fun _ x ↦ x) J') {1, 4} = _
  rw [spinProdCorr_two_triangles (N := 7) (a₁ := 1) (b₁ := 2) (c₁ := 3) (a₂ := 4) (b₂ := 5)
    (c₂ := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    J' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le]
  simp [J', sevenDeletedEdges]
/-- Endpoint hyperedges `{{0, 1, 2}, {1, 2}, {3, 4, 5}, {4, 5}}` in `Fin (6 + 2 * k)`. -/
def bridgeEndpointEdges (k : ℕ) : Finset (Finset (Fin (6 + 2 * k))) :=
  {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, {⟨1, by omega⟩, ⟨2, by omega⟩},
   {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}, {⟨4, by omega⟩, ⟨5, by omega⟩}}
lemma bridgeEndpointEdges_def (k : ℕ) : bridgeEndpointEdges k =
    {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, {⟨1, by omega⟩, ⟨2, by omega⟩},
     {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}, {⟨4, by omega⟩, ⟨5, by omega⟩}} := rfl
/-- The `m`-th bridge 3-hyperedge in the length-`k` bridge counterexample on `Fin (6 + 2 * k)`. -/
def bridgeEdge (k : ℕ) (m : Fin k) : Finset (Fin (6 + 2 * k)) :=
  {if m.1 = 0 then ⟨2, by omega⟩ else ⟨5 + 2 * m.1, by omega⟩, ⟨6 + 2 * m.1, by omega⟩,
   if _ : m.1 + 1 = k then ⟨5, by omega⟩ else ⟨7 + 2 * m.1, by omega⟩}
lemma bridgeEdge_def (k : ℕ) (m : Fin k) : bridgeEdge k m =
    {if m.1 = 0 then ⟨2, by omega⟩ else ⟨5 + 2 * m.1, by omega⟩, ⟨6 + 2 * m.1, by omega⟩,
     if _ : m.1 + 1 = k then ⟨5, by omega⟩ else ⟨7 + 2 * m.1, by omega⟩} := rfl
/-- Full edge family of the length-`k` 3-uniform bridge counterexample on `Fin (6 + 2 * k)`. -/
def bridgeCounterexampleEdges (k : ℕ) : Finset (Finset (Fin (6 + 2 * k))) :=
  bridgeEndpointEdges k ∪ Finset.univ.image (bridgeEdge k)
lemma bridgeCounterexampleEdges_def (k : ℕ) :
    bridgeCounterexampleEdges k = bridgeEndpointEdges k ∪ Finset.univ.image (bridgeEdge k) := rfl
/-- Multi-index equal to `1` on `bridgeEndpointEdges k` and `0` on all `k` bridge edges. -/
def bridgeCounterexampleMultiIndex (k : ℕ) (e : bridgeCounterexampleEdges k) : ℕ :=
  if e.1 ∈ bridgeEndpointEdges k then 1 else 0
lemma bridgeCounterexampleMultiIndex_def (k : ℕ) (e : bridgeCounterexampleEdges k) :
    bridgeCounterexampleMultiIndex k e = if e.1 ∈ bridgeEndpointEdges k then 1 else 0 := rfl
private lemma bridge_edist_ge (k : ℕ) : ((k + 2 : ℕ) : ℕ∞) ≤
    (toHypergraph (bridgeCounterexampleEdges k)).edist ⟨0, by omega⟩ ⟨3, by omega⟩ := by
  let pot : Fin (6 + 2 * k) → ℕ := fun w ↦
    if w.1 ≤ 1 then 0 else if w.1 = 2 then 1 else if w.1 ≤ 4 then k + 2
    else if w.1 = 5 then k + 1 else (w.1 - 3) / 2
  have hlip : ∀ u v : Fin (6 + 2 * k),
      (toHypergraph (bridgeCounterexampleEdges k)).Adj u v → pot v ≤ pot u + 1 := by
    rintro u v ⟨s, hs, hu, hv⟩; obtain ⟨e, he, rfl⟩ := mem_toHypergraph_edgeSet_iff.mp hs
    simp only [bridgeCounterexampleEdges_def, bridgeEndpointEdges_def, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at he
    have hu' : u ∈ e := hu; have hv' : v ∈ e := hv
    rcases he with (rfl | rfl | rfl | rfl) | ⟨m, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> dsimp [pot] <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> dsimp [pot] <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> dsimp [pot] <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> dsimp [pot] <;> omega
    · have hbp : ∀ w ∈ bridgeEdge k m, m.1 + 1 ≤ pot w ∧ pot w ≤ m.1 + 2 := fun w hw ↦ by
        simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · by_cases h0 : m.1 = 0 <;> simp only [h0, ↓reduceIte, pot] <;> split_ifs <;> omega
        · simp only [pot]; split_ifs <;> omega
        · by_cases h1 : m.1 + 1 = k <;> simp only [h1, ↓reduceDIte, pot] <;> split_ifs <;> omega
      have := hbp u hu'; have := hbp v hv'; omega
  have hwalk : ∀ {u v : Fin (6 + 2 * k)}
      (w : (toHypergraph (bridgeCounterexampleEdges k)).Walk u v), pot v ≤ pot u + w.length := by
    intro u v w; induction w with
    | nil _ => simp
    | cons e he hu hx _ _ ih =>
      have := hlip _ _ ⟨e, he, hu, hx⟩; simp only [Walk.length_cons]; omega
  rw [edist_def]; refine le_iInf fun w ↦ Nat.cast_le.mpr ?_; have hw := hwalk w
  rw [show pot ⟨0, by omega⟩ = 0 by simp [pot], show pot ⟨3, by omega⟩ = k + 2 by simp [pot]] at hw
  omega
private lemma bridge_vertReachable (k : ℕ) (hk : 1 ≤ k) :
    (toHypergraph (bridgeCounterexampleEdges k)).VertReachable ⟨0, by omega⟩ ⟨3, by omega⟩ := by
  let v2 : Fin (6 + 2 * k) := ⟨2, by omega⟩; let v5 : Fin (6 + 2 * k) := ⟨5, by omega⟩
  let bV : ∀ t : ℕ, t ≤ k → Fin (6 + 2 * k) := fun t _ ↦
    if _ : t = 0 then v2 else if _ : t = k then v5 else ⟨5 + 2 * t, by omega⟩
  have hbridge : ∀ t : ℕ, (ht : t ≤ k) →
      (toHypergraph (bridgeCounterexampleEdges k)).VertReachable v2 (bV t ht) := by
    intro t; induction t with
    | zero => intro _; simp [bV, vertReachable_self_iff]
    | succ t ih =>
      intro htk; have ht_le : t ≤ k := by omega
      let m : Fin k := ⟨t, by omega⟩
      have hmE : (bridgeEdge k m : Set (Fin (6 + 2 * k))) ∈
          E(toHypergraph (bridgeCounterexampleEdges k)) := coe_mem_toHypergraph_edgeSet_iff.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
      have hleft : bV t ht_le ∈ bridgeEdge k m := by
        by_cases h0 : t = 0
        · simp [bV, bridgeEdge, h0, m, v2]
        · simp [bV, bridgeEdge, h0, show t ≠ k by omega, m]
      have hright : bV (t + 1) htk ∈ bridgeEdge k m := by
        by_cases h1 : t + 1 = k
        · simp [bV, bridgeEdge, h1, show k ≠ 0 by omega, m, v5]
        · simp [bV, bridgeEdge, h1, m, show (⟨5 + 2 * (t + 1), by omega⟩ : Fin (6 + 2 * k)) =
            ⟨7 + 2 * m.1, by omega⟩ from Fin.ext (by dsimp [m]; omega)]
      exact (ih ht_le).trans (VertReachable.of_mem_edgeSet hmE hleft hright)
  have h25 : (toHypergraph (bridgeCounterexampleEdges k)).VertReachable v2 v5 := by
    have hr := hbridge k le_rfl
    rwa [show bV k le_rfl = v5 by dsimp [bV]; simp [show k ≠ 0 by omega]] at hr
  exact ((VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet_iff.mpr
      (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) (by simp) (by simp [v2])).trans
    h25).trans (VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet_iff.mpr
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))))) (by simp [v5]) (by simp))
/-- In the length-`k` bridge counterexample (`k ≥ 1`), `|(edgeSupport n)| = 4`, `k + 2 ≤ edist < ⊤`,
and `hermiteCoeff > 0` for every `b > 0`. -/
theorem bridgeCounterexample_props (k : ℕ) (hk : 1 ≤ k) {b : ℝ} (hb : 0 < b) :
    (edgeSupport (bridgeCounterexampleMultiIndex k)).card = 4 ∧
    ((k + 2 : ℕ) : ℕ∞) ≤
      (toHypergraph (bridgeCounterexampleEdges k)).edist ⟨0, by omega⟩ ⟨3, by omega⟩ ∧
    (toHypergraph (bridgeCounterexampleEdges k)).edist ⟨0, by omega⟩ ⟨3, by omega⟩ ≠ ⊤ ∧
    0 < hermiteCoeff (fun J : bridgeCounterexampleEdges k → ℝ ↦ twoSpinCorr (ENNReal.ofReal b)
      (mixedSpinHamiltonian (bridgeCounterexampleEdges k) (fun _ x ↦ x) J)
      ⟨0, by omega⟩ ⟨3, by omega⟩) (bridgeCounterexampleMultiIndex k) := by
  let v0 : Fin (6 + 2 * k) := ⟨0, by omega⟩; let v1 : Fin (6 + 2 * k) := ⟨1, by omega⟩
  let v2 : Fin (6 + 2 * k) := ⟨2, by omega⟩; let v3 : Fin (6 + 2 * k) := ⟨3, by omega⟩
  let v4 : Fin (6 + 2 * k) := ⟨4, by omega⟩; let v5 : Fin (6 + 2 * k) := ⟨5, by omega⟩
  let baseE := bridgeEndpointEdges k
  let e1 : bridgeCounterexampleEdges k :=
    ⟨{v0, v1, v2}, Finset.mem_union_left _ (by simp [bridgeEndpointEdges, v0, v1, v2])⟩
  let e2 : bridgeCounterexampleEdges k :=
    ⟨{v1, v2}, Finset.mem_union_left _ (by simp [bridgeEndpointEdges, v1, v2])⟩
  let e3 : bridgeCounterexampleEdges k :=
    ⟨{v3, v4, v5}, Finset.mem_union_left _ (by simp [bridgeEndpointEdges, v3, v4, v5])⟩
  let e4 : bridgeCounterexampleEdges k :=
    ⟨{v4, v5}, Finset.mem_union_left _ (by simp [bridgeEndpointEdges, v4, v5])⟩
  have hne_mem : ∀ (a c : bridgeCounterexampleEdges k) (x : Fin (6 + 2 * k)),
      x ∈ a.1 → x ∉ c.1 → a ≠ c := fun a c x hxa hxc h ↦ hxc (congrArg Subtype.val h ▸ hxa)
  have h12 : e1 ≠ e2 := hne_mem e1 e2 v0 (by simp [e1]) (by simp [e2, Fin.ext_iff, v0, v1, v2])
  have h13 : e1 ≠ e3 := hne_mem e1 e3 v0 (by simp [e1]) (by simp [e3, Fin.ext_iff, v0, v3, v4, v5])
  have h14 : e1 ≠ e4 := hne_mem e1 e4 v0 (by simp [e1]) (by simp [e4, Fin.ext_iff, v0, v4, v5])
  have h23 : e2 ≠ e3 := hne_mem e2 e3 v1 (by simp [e2]) (by simp [e3, Fin.ext_iff, v1, v3, v4, v5])
  have h24 : e2 ≠ e4 := hne_mem e2 e4 v1 (by simp [e2]) (by simp [e4, Fin.ext_iff, v1, v4, v5])
  have h34 : e3 ≠ e4 := hne_mem e3 e4 v3 (by simp [e3]) (by simp [e4, Fin.ext_iff, v3, v4, v5])
  have hmi : ∀ e : bridgeCounterexampleEdges k, bridgeCounterexampleMultiIndex k e =
      if e ∈ ({e1, e2, e3, e4} : Finset _) then 1 else 0 := fun e ↦ by
    rw [bridgeCounterexampleMultiIndex_def, bridgeEndpointEdges_def]
    exact if_congr (by simp [Subtype.ext_iff, e1, e2, e3, e4, v0, v1, v2, v3, v4, v5]) rfl rfl
  have hsupp_card : (edgeSupport (bridgeCounterexampleMultiIndex k)).card = 4 := by
    rw [show edgeSupport (bridgeCounterexampleMultiIndex k) = {e1, e2, e3, e4} by
      ext e; simp only [mem_edgeSupport_iff, hmi]; split_ifs <;> simp_all]
    simp [h12, h13, h14, h23, h24, h34]
  refine ⟨hsupp_card, bridge_edist_ge k,
    edist_ne_top_iff_vertReachable.mpr (bridge_vertReachable k hk),
    (hermiteCoeff_four_tanh_eq_and_pos e1 e2 e3 e4 h12 h13 h14 h23 h24 h34 hb
      (bridgeCounterexampleMultiIndex k) hmi fun J ↦ ?_).2⟩
  let J' : Finset (Fin (6 + 2 * k)) → ℝ :=
    fun e ↦ if h : e ∈ bridgeCounterexampleEdges k then J ⟨e, h⟩ else 0
  have hbase_lt : ∀ e ∈ baseE, ∀ w ∈ e, w.1 < 6 := by
    rintro e he w hw; simp only [baseE, bridgeEndpointEdges_def, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    · rcases hw with rfl | rfl | rfl <;> dsimp <;> omega
    · rcases hw with rfl | rfl <;> dsimp <;> omega
    · rcases hw with rfl | rfl | rfl <;> dsimp <;> omega
    · rcases hw with rfl | rfl <;> dsimp <;> omega
  have hmid_not_base : ∀ (m : Fin k) e, e ∈ baseE →
      (⟨6 + 2 * m.1, by omega⟩ : Fin (6 + 2 * k)) ∉ e :=
    fun m e he hw ↦ by have := hbase_lt e he _ hw; dsimp at this; omega
  have hmid_uniq : ∀ (m m' : Fin k),
      (⟨6 + 2 * m.1, by omega⟩ : Fin (6 + 2 * k)) ∈ bridgeEdge k m' → m' = m := fun m m' hmem ↦ by
    simp only [bridgeEdge, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · split_ifs at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
    · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · split_ifs at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
  have hdecouple : ∀ S : Finset (Fin k),
      spinProdCorr (ENNReal.ofReal b) (hamSum (baseE ∪ S.image (bridgeEdge k)) (fun _ x ↦ x) J')
        {v0, v3} = spinProdCorr (ENNReal.ofReal b) (hamSum baseE (fun _ x ↦ x) J') {v0, v3} := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | @insert m S hm ih =>
      have huniq : ∀ e ∈ baseE ∪ (insert m S).image (bridgeEdge k),
          (⟨6 + 2 * m.1, by omega⟩ : Fin (6 + 2 * k)) ∈ e → e = bridgeEdge k m := fun e he hmem ↦ by
        rcases Finset.mem_union.mp he with heb | heimg
        · exact absurd hmem (hmid_not_base m e heb)
        · obtain ⟨m', _, rfl⟩ := Finset.mem_image.mp heimg; rw [hmid_uniq m m' hmem]
      have hstep := (spinProdCorr_erase_of_unique (E := baseE ∪ (insert m S).image (bridgeEdge k))
        (fun _ x ↦ x) J' (β := ENNReal.ofReal b) ENNReal.ofReal_ne_top (A := {v0, v3})
        (e₀ := bridgeEdge k m) (v₀ := ⟨6 + 2 * m.1, by omega⟩)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self m S)))
        (by simp [bridgeEdge]) huniq).1 (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v0] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp [v3] at this; omega⟩)
      have her : (baseE ∪ (insert m S).image (bridgeEdge k)).erase (bridgeEdge k m) =
          baseE ∪ S.image (bridgeEdge k) := by
        ext e; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨hne, heb | ⟨m', rfl | hm'S, rfl⟩⟩
          · exact Or.inl heb
          · exact absurd rfl hne
          · exact Or.inr ⟨m', hm'S, rfl⟩
        · rintro (heb | ⟨m', hm'S, rfl⟩)
          · exact ⟨fun h ↦ hmid_not_base m e heb (h ▸ by simp [bridgeEdge]), Or.inl heb⟩
          · exact ⟨fun h ↦ hm (hmid_uniq m m' (h ▸ by simp [bridgeEdge]) ▸ hm'S),
              Or.inr ⟨m', Or.inr hm'S, rfl⟩⟩
      rw [hstep, her, ih]
  have hv_ne : v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      (have := congrArg Fin.val h; dsimp [v0, v1, v2, v3, v4, v5] at this; omega)
  have hdisj : Disjoint ({v0, v1, v2} : Finset (Fin (6 + 2 * k))) {v3, v4, v5} := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with h | h | h <;>
      (have := congrArg Fin.val h; dsimp [v0, v1, v2, v3, v4, v5] at this; omega)
  rw [mixedSpinHamiltonian_eq_hamSum, twoSpinCorr_eq_spinProdCorr _ _
    (show v0 ≠ v3 from fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v3] at this; omega)]
  change spinProdCorr (ENNReal.ofReal b)
    (hamSum (baseE ∪ Finset.univ.image (bridgeEdge k)) (fun _ x ↦ x) J') {v0, v3} = _
  rw [hdecouple Finset.univ]
  change spinProdCorr (ENNReal.ofReal b)
    (hamSum {{v0, v1, v2}, {v1, v2}, {v3, v4, v5}, {v4, v5}} (fun _ x ↦ x) J') {v0, v3} = _
  rw [spinProdCorr_two_triangles hv_ne.1 hv_ne.2.1 hv_ne.2.2.1
    hv_ne.2.2.2.1 hv_ne.2.2.2.2.1 hv_ne.2.2.2.2.2 hdisj J' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hb.le]
  simp [J', bridgeCounterexampleEdges, bridgeEndpointEdges, e1, e2, e3, e4, v0, v1, v2, v3, v4, v5]
end OddHyperedgeCounterexamples

section ConditionalExpectation
/-- Conditional expectation vanishing for mixed even $p$-spin models given `(J_e)_{e ∈ S}` when
`S ⊆ E` does not connect `i` and `j`. -/
theorem condExp_twoSpinCorr_eq_zero_of_even {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hEven : ∀ e ∈ E, Even e.card) {β : ℝ≥0∞} {i j : Fin N}
    (S : Finset (Finset (Fin N))) (hSE : S ⊆ E) (hno : ¬ (toHypergraph S).VertReachable i j) :
    condExp (MeasurableSpace.comap (fun (J : E → ℝ) (e : S) ↦ J ⟨e.1, hSE e.2⟩)
        MeasurableSpace.pi) (gaussianPi E)
      (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) =ᵐ[gaussianPi E] 0 := by
  classical
  let π : (E → ℝ) → (S → ℝ) := fun J e ↦ J ⟨e.1, hSE e.2⟩
  have hπ_meas : Measurable π :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (⟨e.1, hSE e.2⟩ : E)
  let φ : (E → ℝ) → ℝ := fun J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
  have hφ_int : Integrable φ (gaussianPi E) :=
    (memLp_two_twoSpinCorr E hρ_meas β i j).integrable one_le_two
  let GS := toHypergraph S; let a : Fin N → Bool := fun v ↦ decide (v ∉ GS.componentOf i)
  have ha : ∀ l, a l = false ↔ l ∈ GS.componentOf i := fun l ↦ by simp [a]
  let T : (E → ℝ) → (E → ℝ) := fun J e ↦ isingSpinProd e.1 a * J e
  have hT_mp : MeasurePreserving T (gaussianPi E) (gaussianPi E) :=
    measurePreserving_sign_mul fun e ↦ isingSpinProd_eq_one_or_neg_one e.1 a
  have hπT : ∀ J : E → ℝ, π (T J) = π J := fun J ↦ funext fun e ↦ by
    change isingSpinProd e.1 a * J ⟨e.1, hSE e.2⟩ = J ⟨e.1, hSE e.2⟩
    rw [isingSpinProd_componentFlip_eq_one ha e.2 (hEven e.1 (hSE e.2)), one_mul]
  have hφT : ∀ J : E → ℝ, φ (T J) = -φ J := fun J ↦ by
    change twoSpinCorr β (mixedSpinHamiltonian E ρ (T J)) i j =
      -twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j
    rw [twoSpinCorr_flip E hρ_odd β J a i j,
      (ha i).mpr (GS.mem_componentOf_self (Set.mem_univ i)), isingSpin_false,
      show isingSpin (a j) = 1 by
        dsimp only [a]; rw [decide_eq_true (mt mem_componentOf_iff.mp hno), isingSpin_true]]; ring
  have hmS_le : MeasurableSpace.comap π MeasurableSpace.pi ≤ MeasurableSpace.pi := hπ_meas.comap_le
  have _ : IsFiniteMeasure ((gaussianPi E).trim hmS_le) := isFiniteMeasure_trim hmS_le
  symm; refine ae_eq_condExp_of_forall_setIntegral_eq hmS_le hφ_int
    (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
  rw [show (∫ J in A, (0 : (E → ℝ) → ℝ) J ∂(gaussianPi E)) = 0 from integral_zero _ _]
  obtain ⟨B, hB, rfl⟩ := hA; have hA_meas : MeasurableSet (π ⁻¹' B) := hπ_meas hB
  have hind_meas : Measurable ((π ⁻¹' B).indicator φ) :=
    (measurable_twoSpinCorr E hρ_meas β i j).indicator hA_meas
  have hneg_int : ∫ J in π ⁻¹' B, φ J ∂(gaussianPi E) = -∫ J in π ⁻¹' B, φ J ∂(gaussianPi E) := by
    calc ∫ J in π ⁻¹' B, φ J ∂(gaussianPi E)
        = ∫ J, (π ⁻¹' B).indicator φ J ∂(gaussianPi E) := (integral_indicator hA_meas).symm
      _ = ∫ J, (π ⁻¹' B).indicator φ (T J) ∂(gaussianPi E) := by
          rw [← integral_map hT_mp.measurable.aemeasurable
            (by rw [hT_mp.map_eq]; exact hind_meas.aestronglyMeasurable), hT_mp.map_eq]
      _ = ∫ J, -((π ⁻¹' B).indicator φ J) ∂(gaussianPi E) := congrArg _ (funext fun J ↦ by
          have hmem : T J ∈ π ⁻¹' B ↔ J ∈ π ⁻¹' B := by simp [Set.mem_preimage, hπT J]
          by_cases hJ : J ∈ π ⁻¹' B
          · simp [Set.indicator_of_mem hJ, Set.indicator_of_mem (hmem.mpr hJ), hφT J]
          · simp [Set.indicator_of_notMem hJ, Set.indicator_of_notMem (mt hmem.mp hJ)])
      _ = -∫ J in π ⁻¹' B, φ J ∂(gaussianPi E) := by rw [integral_neg, integral_indicator hA_meas]
  linarith
/-- Conditional expectation vanishing for the Edwards–Anderson model (`∀ e ∈ E, e.card = 2`). -/
theorem condExp_twoSpinCorr_eq_zero {N : ℕ} {E : Finset (Finset (Fin N))}
    {ρ : ℕ → ℝ → ℝ} (hρ_odd : ∀ p, Function.Odd (ρ p)) (hρ_meas : ∀ p, Measurable (ρ p))
    (hEA : ∀ e ∈ E, e.card = 2) {β : ℝ≥0∞} {i j : Fin N}
    (S : Finset (Finset (Fin N))) (hSE : S ⊆ E) (hno : ¬ (toHypergraph S).VertReachable i j) :
    condExp (MeasurableSpace.comap (fun (J : E → ℝ) (e : S) ↦ J ⟨e.1, hSE e.2⟩)
        MeasurableSpace.pi) (gaussianPi E)
      (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) =ᵐ[gaussianPi E] 0 :=
  condExp_twoSpinCorr_eq_zero_of_even hρ_odd hρ_meas
    (fun e he ↦ by rw [hEA e he]; exact ⟨1, rfl⟩) S hSE hno
end ConditionalExpectation
end Papers.arxiv_2404_09409
