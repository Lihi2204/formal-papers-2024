module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution
   equations of parabolic type", arXiv:2401.04196, https://arxiv.org/abs/2401.04196v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo González,
and Mechthild Thalhammer, "Symmetric-conjugate splitting methods for evolution equations of
parabolic type", arXiv:2401.04196 (v1), https://arxiv.org/abs/2401.04196v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2401_04196/README.md.
-/

public import Papers.arxiv_2401_04196.DegenerateSpectrum
public import Papers.arxiv_2401_04196.FourierDiscretization
public import Papers.arxiv_2401_04196.FourthOrderSchemes
public import Papers.arxiv_2401_04196.GroundStateAsymptotics

import PaperLib.Analysis.Matrix.IsolatedSpectrum
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Intended-Domain Ground-State and Spectral Superconvergence Benchmarks

Concrete matrix and discretized-PDE intended-domain non-vacuity benchmarks for symmetric-conjugate
splitting methods (`arXiv:2401.04196v1`), instantiating:

- `fourthOrderSymmConjScheme_allTime_groundState_benchmark`: fourth-order symmetric-conjugate
  splitting on the $2 \times 2$ non-commuting negative-definite pair
  `(counterexampleMatA, counterexampleMatB)`, simultaneously witnessing infinite-time
  $\mathcal{O}(h^5)$ relative imaginary-part superconvergence and long-time
  $\mathcal{O}(h^4 + e^{-\gamma k h})$ absolute and relative discrete Rayleigh-quotient
  ground-state energy bounds.
- `bandraukShenScheme_allTime_relImPart_benchmark`: third-order `bandraukShenScheme` infinite-time
  $\mathcal{O}(h^3)$ relative imaginary-part boundedness across all $k \in \mathbb{N}$.
- `fourthOrderSymmConjScheme_degenerateExcited_groundState_benchmark`: $3 \times 3$ non-commuting
  strictly negative-definite real symmetric pair `(degenerateSpectrumMatA, degenerateSpectrumMatB)`
  with degenerate excited spectrum $\mathrm{Spec}(A + B) = \{-10, -10, -2\}$
  (`¬ Function.Injective hAB.eigenvalues`), witnessing that infinite-time $\mathcal{O}(h^5)$
  relative imaginary-part superconvergence and long-time $\mathcal{O}(h^4 + e^{-\gamma k h})$
  discrete ground-state Rayleigh-quotient bounds hold on the same degenerate-spectrum pair where
  smooth unitary diagonalization fails.
- `fourthOrderSymmConjScheme_testProblem1_superconvergence`: the $M = 256$ discretized quartic
  double-well PDE benchmark `(testProblemMatrixA 10 256, testProblemMatrixB 10 256)` over $[0, T]$,
  witnessing step-operator positive definiteness, $\mathcal{O}(h^4)$ multi-step spectral
  approximation, and $\mathcal{O}(h^5)$ imaginary-part superconvergence.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `arXiv:2401.04196v1` (`CCParabolic.tex`): Section 3 Conclusion (iii) (lines 739–748) and
  Section 4 ground-state energy numerical benchmarks and `\label{eq:TestProblem1}` (lines 781–912).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology BigOperators

namespace Papers.arxiv_2401_04196

section NonVacuityBenchmarks

private abbrev symmHerm {n : Type*} {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (A + B).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (hA.add hB)

private lemma eigenvalues_neg_of_neg_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hpos : (-(A + B)).PosDef) (j : n) :
    (symmHerm hA hB).eigenvalues j < 0 := by
  let hAB := symmHerm hA hB
  set v := hAB.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hAB.eigenvectorBasis.orthonormal.1 j
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := by ext i; exact congr_fun h0 i
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hpd : 0 < star v.ofLp ⬝ᵥ (-(A + B) *ᵥ v.ofLp) := hpos.dotProduct_mulVec_pos hv_ne
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
    (rayleighQuotient_eigenvectorBasis hA hB j).1] at hpd
  linarith

private lemma counterexampleMatA_eq :
    counterexampleMatA = Matrix.of ![![(-1 : ℝ), 0], ![0, -7]] := by rfl

private lemma counterexampleMatB_eq :
    counterexampleMatB = Matrix.of ![![(-5 : ℝ), 4], ![4, -5]] := by rfl

/-- The negative-definite real symmetric matrices `counterexampleMatA` and `counterexampleMatB`
do not commute. -/
theorem counterexampleMatA_mul_counterexampleMatB_ne :
    counterexampleMatA * counterexampleMatB ≠ counterexampleMatB * counterexampleMatA := by
  intro hcomm; have h01 := congr_fun₂ hcomm 0 1
  rw [counterexampleMatA_eq, counterexampleMatB_eq] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01; norm_num at h01

/-- The negated sum `-(counterexampleMatA + counterexampleMatB)` is strictly positive definite on
$\mathbb{R}^2$. -/
theorem neg_counterexampleMatA_add_B_posDef :
    (-(counterexampleMatA + counterexampleMatB)).PosDef := by
  rw [neg_add]
  exact Matrix.PosDef.posSemidef_add neg_counterexampleMatA_posDef.posSemidef
    neg_counterexampleMatB_posDef

/-- `counterexampleMatA + counterexampleMatB` has simple spectrum (`Function.Injective`
eigenvalues). -/
theorem injective_eigenvalues_counterexampleMatA_add_B :
    Function.Injective
      (Matrix.isHermitian_iff_isSymm.mpr
        (counterexampleMatA_isSymm.add counterexampleMatB_isSymm)).eigenvalues := by
  let hAB := symmHerm counterexampleMatA_isSymm counterexampleMatB_isSymm
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := ↑hAB.eigenvectorUnitary
  intro i j hij_eq; by_contra hij_ne
  have hall : ∀ k : Fin 2, hAB.eigenvalues k = hAB.eigenvalues 0 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hdiag : Matrix.diagonal hAB.eigenvalues =
      hAB.eigenvalues 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [hall a]
    · simp [hab]
  have hspec : counterexampleMatA + counterexampleMatB =
      U₀ * Matrix.diagonal hAB.eigenvalues * U₀ᴴ := by
    simpa [U₀, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hAB.spectral_theorem
  have hUU : U₀ * U₀ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem hAB.eigenvectorUnitary.2
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU] at hspec
  have h01 := congr_fun₂ hspec 0 1; generalize hAB.eigenvalues 0 = E₀ at h01
  rw [counterexampleMatA_eq, counterexampleMatB_eq] at h01; simp at h01

/-- On `counterexampleMatA + counterexampleMatB` with initial state $u_0 = (1, 0)^{\mathsf{T}}$,
there exists a strictly dominant simple eigenvalue $E_{j_0}$ whose normalized eigenvector has
nonzero inner product with $u_0$. -/
theorem exists_dominant_eigenvalue_counterexampleMatA_add_B :
    let hAB := Matrix.isHermitian_iff_isSymm.mpr
      (counterexampleMatA_isSymm.add counterexampleMatB_isSymm)
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ∃ j₀ : Fin 2, (∀ m : Fin 2, m ≠ j₀ → hAB.eigenvalues m < hAB.eigenvalues j₀) ∧
      @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ ≠ 0 := by
  dsimp only; let hAB := symmHerm counterexampleMatA_isSymm counterexampleMatB_isSymm
  set u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h01_ne : hAB.eigenvalues 0 ≠ hAB.eigenvalues 1 := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (injective_eigenvalues_counterexampleMatA_add_B h)
  have horth_imp_false : ∀ j₀ : Fin 2,
      @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ ≠ 0 := fun j₀ hc0 ↦ by
    let j₁ : Fin 2 := if j₀ = 0 then 1 else 0
    have hsum := (hAB.eigenvectorBasis.sum_repr' u₀).symm; rw [Fin.sum_univ_two] at hsum
    have hj₀ : j₀ = 0 ∨ j₀ = 1 := by fin_cases j₀ <;> simp
    have hu₀_col : u₀ = (@inner ℝ _ _ (hAB.eigenvectorBasis j₁) u₀) • hAB.eigenvectorBasis j₁ := by
      rcases hj₀ with rfl | rfl
      · dsimp [j₁]; rw [hc0, zero_smul, zero_add] at hsum; exact hsum
      · dsimp [j₁]; rw [hc0, zero_smul, add_zero] at hsum; exact hsum
    have hmul : (counterexampleMatA + counterexampleMatB) *ᵥ u₀.ofLp =
        hAB.eigenvalues j₁ • u₀.ofLp := by
      rw [hu₀_col, WithLp.ofLp_smul, Matrix.mulVec_smul, hAB.mulVec_eigenvectorBasis j₁, smul_comm]
    have hcoord1 := congr_fun hmul 1; generalize hAB.eigenvalues j₁ = E₁ at hcoord1
    rw [counterexampleMatA_eq, counterexampleMatB_eq] at hcoord1
    simp [u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcoord1
  rcases lt_or_gt_of_ne h01_ne with hlt | hgt
  · refine ⟨1, fun m hm ↦ ?_, horth_imp_false 1⟩
    fin_cases m
    · exact hlt
    · exact absurd rfl hm
  · refine ⟨0, fun m hm ↦ ?_, horth_imp_false 0⟩
    fin_cases m
    · exact absurd rfl hm
    · exact hgt

/-- Joint non-vacuity benchmark instantiating `fourthOrderSymmConjScheme` on the non-commuting
negative-definite pair `(counterexampleMatA, counterexampleMatB)` and $u_0 = (1, 0)^{\mathsf{T}}$,
simultaneously witnessing all-time $\mathcal{O}(h^5)$ relative imaginary-part superconvergence
across all $k \in \mathbb{N}$ and long-time $\mathcal{O}(h^4 + e^{-\gamma k h})$ discrete absolute
and relative ground-state Rayleigh quotient convergence. -/
theorem fourthOrderSymmConjScheme_allTime_groundState_benchmark :
    let A := counterexampleMatA; let B := counterexampleMatB
    let hAB := Matrix.isHermitian_iff_isSymm.mpr
      (counterexampleMatA_isSymm.add counterexampleMatB_isSymm)
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A * B ≠ B * A ∧ (-(A + B)).PosDef ∧
      ∃ j₀ : Fin 2, hAB.eigenvalues j₀ < 0 ∧
        (∀ m : Fin 2, m ≠ j₀ → hAB.eigenvalues m < hAB.eigenvalues j₀) ∧
        @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ ≠ 0 ∧
        ∃ C > 0, ∃ γ > 0, ∃ h₀ > 0, ∃ T₀ > 0,
          (∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
            ‖vecImPart (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
                fun i ↦ (u₀.ofLp i : ℂ))‖ /
              ‖WithLp.toLp 2 (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
                fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ C * h ^ 5) ∧
          (∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ, T₀ ≤ (k : ℝ) * h →
            let u_re := (vecRePart (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
              fun i ↦ (u₀.ofLp i : ℂ))).ofLp
            u_re ≠ 0 ∧
              |Matrix.rayleighQuotient (A + B) u_re - hAB.eigenvalues j₀| ≤
                C * (h ^ 4 + Real.exp (-γ * ((k : ℝ) * h))) ∧
              |Matrix.rayleighQuotient (A + B) u_re - hAB.eigenvalues j₀| /
                  |hAB.eigenvalues j₀| ≤
                C * (h ^ 4 + Real.exp (-γ * ((k : ℝ) * h)))) := by
  dsimp only
  refine ⟨counterexampleMatA_mul_counterexampleMatB_ne, neg_counterexampleMatA_add_B_posDef, ?_⟩
  obtain ⟨j₀, hdom, hc₀⟩ := exists_dominant_eigenvalue_counterexampleMatA_add_B
  have hE₀_neg : (symmHerm counterexampleMatA_isSymm counterexampleMatB_isSymm).eigenvalues j₀ <
      0 :=
    eigenvalues_neg_of_neg_posDef counterexampleMatA_isSymm counterexampleMatB_isSymm
      neg_counterexampleMatA_add_B_posDef j₀
  have hord := fourthOrderSymmConjScheme_hasClassicalOrderOn
    (counterexampleMatA.map Complex.ofReal) (counterexampleMatB.map Complex.ofReal)
  obtain ⟨C₁, hC₁, h₀₁, hh₀₁, him⟩ :=
    fourthOrderSymmConjScheme.exists_allTime_relImPart_superconvergence_of_even
      fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
      counterexampleMatA_isSymm counterexampleMatB_isSymm hdom hc₀ (by decide : Even 4) hord
  obtain ⟨C₂, hC₂, γ₁, hγ₁, h₀₂, hh₀₂, T₀₁, hT₀₁, hrq⟩ :=
    fourthOrderSymmConjScheme.exists_longTime_rayleighQuotient_groundState_bound
      fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
      counterexampleMatA_isSymm counterexampleMatB_isSymm hdom hc₀ hord
  obtain ⟨C₃, hC₃, γ₂, hγ₂, h₀₃, hh₀₃, T₀₂, hT₀₂, hrel⟩ :=
    fourthOrderSymmConjScheme.exists_longTime_relRayleighQuotient_groundState_bound
      fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
      counterexampleMatA_isSymm counterexampleMatB_isSymm hdom hE₀_neg.ne hc₀ hord
  set C := max (max C₁ C₂) C₃
  set γ := min γ₁ γ₂
  set h₀ := min (min h₀₁ h₀₂) h₀₃
  set T₀ := max T₀₁ T₀₂
  refine ⟨j₀, hE₀_neg, hdom, hc₀, C, lt_max_of_lt_left (lt_max_of_lt_left hC₁),
    γ, lt_min hγ₁ hγ₂, h₀, lt_min (lt_min hh₀₁ hh₀₂) hh₀₃, T₀, lt_max_of_lt_left hT₀₁,
    ⟨fun h hh_pos hh_le k ↦ ?_, fun h hh_pos hh_le k hT ↦ ?_⟩⟩
  · have hh₁ : h ≤ h₀₁ := (hh_le.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_left _ C₃)
    exact (him hh_pos hh₁ k).trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity))
  · have hh₂ : h ≤ h₀₂ := (hh_le.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hh₃ : h ≤ h₀₃ := hh_le.trans (min_le_right _ _)
    obtain ⟨hne, hb₂⟩ := hrq hh_pos hh₂ k ((le_max_left T₀₁ T₀₂).trans hT)
    obtain ⟨_, hb₃⟩ := hrel hh_pos hh₃ k ((le_max_right T₀₁ T₀₂).trans hT)
    have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have hexp₁ : Real.exp (-γ₁ * ((k : ℝ) * h)) ≤ Real.exp (-γ * ((k : ℝ) * h)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left γ₁ γ₂])
    have hexp₂ : Real.exp (-γ₂ * ((k : ℝ) * h)) ≤ Real.exp (-γ * ((k : ℝ) * h)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right γ₁ γ₂])
    have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_left _ C₃)
    have hC₃_le : C₃ ≤ C := le_max_right _ C₃
    refine ⟨hne, ?_, ?_⟩
    · exact hb₂.trans ((mul_le_mul hC₂_le (add_le_add le_rfl hexp₁) (by positivity)
        (hC₂.le.trans hC₂_le)))
    · exact hb₃.trans ((mul_le_mul hC₃_le (add_le_add le_rfl hexp₂) (by positivity)
        (hC₃.le.trans hC₃_le)))

/-- Joint non-vacuity benchmark instantiating the third-order `bandraukShenScheme` on the
non-commuting negative-definite pair `(counterexampleMatA, counterexampleMatB)` and
$u_0 = (1, 0)^{\mathsf{T}}$, proving all-time $\mathcal{O}(h^3)$ relative imaginary-part
boundedness across all $k \in \mathbb{N}$. -/
theorem bandraukShenScheme_allTime_relImPart_benchmark :
    let A := counterexampleMatA; let B := counterexampleMatB
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A * B ≠ B * A ∧ ∃ C > 0, ∃ h₀ > 0, ∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
      WithLp.toLp 2 (((bandraukShenScheme.matStepOp A B h) ^ k) *ᵥ
        fun i ↦ (u₀.ofLp i : ℂ)) ≠ 0 ∧
      ‖vecImPart (((bandraukShenScheme.matStepOp A B h) ^ k) *ᵥ fun i ↦ (u₀.ofLp i : ℂ))‖ /
        ‖WithLp.toLp 2 (((bandraukShenScheme.matStepOp A B h) ^ k) *ᵥ
          fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ C * h ^ 3 := by
  dsimp only; refine ⟨counterexampleMatA_mul_counterexampleMatB_ne, ?_⟩
  obtain ⟨j₀, hdom, hc₀⟩ := exists_dominant_eigenvalue_counterexampleMatA_add_B
  obtain ⟨C, hC, h₀, hh₀, him⟩ := bandraukShenScheme.exists_allTime_relImPart_bound
    bandraukShenScheme_isSymmetricConjugate bandraukShenScheme_isConsistent
    counterexampleMatA_isSymm counterexampleMatB_isSymm hdom hc₀
    (bandraukShenScheme_hasClassicalOrderOn _ _)
  refine ⟨C, hC, h₀, hh₀, fun h hh_pos hh_le k ↦ ⟨?_, him hh_pos hh_le k⟩⟩
  exact (bandraukShenScheme.matStepOp_pow_mulVec_ne_zero_and_relImPart_le_one
    bandraukShenScheme_isSymmetricConjugate counterexampleMatA_isSymm counterexampleMatB_isSymm
    h k (fun h0 : WithLp.toLp 2 ![1, 0] = 0 ↦ hc₀ (by rw [h0, inner_zero_right]))).1

/-- Joint non-vacuity benchmark on the $3 \times 3$ non-commuting strictly negative-definite pair
`(degenerateSpectrumMatA, degenerateSpectrumMatB)` with degenerate excited spectrum
$A + B = \mathrm{diag}(-10, -10, -2)$ (`¬ Function.Injective hAB.eigenvalues`), simple dominant
ground-state eigenvalue $-2$, and $u_0 = (1, 0, 1)^{\mathsf{T}}$, simultaneously witnessing
all-time $\mathcal{O}(h^5)$ relative imaginary-part superconvergence and long-time
$\mathcal{O}(h^4 + e^{-\gamma k h})$ discrete ground-state Rayleigh quotient convergence. -/
theorem fourthOrderSymmConjScheme_degenerateExcited_groundState_benchmark :
    let A := degenerateSpectrumMatA; let B := degenerateSpectrumMatB
    let hAB := Matrix.isHermitian_iff_isSymm.mpr
      (degenerateSpectrumMatA_isSymm.add degenerateSpectrumMatB_isSymm)
    let u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    A * B ≠ B * A ∧ (-A).PosDef ∧ (-B).PosDef ∧
      A + B = Matrix.diagonal ![-10, -10, -2] ∧ ¬ Function.Injective hAB.eigenvalues ∧
      ∃ j₀ : Fin 3, hAB.eigenvalues j₀ = -2 ∧
        (∀ m : Fin 3, m ≠ j₀ → hAB.eigenvalues m < hAB.eigenvalues j₀) ∧
        @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ ≠ 0 ∧
        ∃ C > 0, ∃ γ > 0, ∃ h₀ > 0, ∃ T₀ > 0,
          (∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ,
            ‖vecImPart (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
                fun i ↦ (u₀.ofLp i : ℂ))‖ /
              ‖WithLp.toLp 2 (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
                fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ C * h ^ 5) ∧
          (∀ ⦃h : ℝ⦄, 0 < h → h ≤ h₀ → ∀ k : ℕ, T₀ ≤ (k : ℝ) * h →
            let u_re := (vecRePart (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
              fun i ↦ (u₀.ofLp i : ℂ))).ofLp
            u_re ≠ 0 ∧ |Matrix.rayleighQuotient (A + B) u_re - hAB.eigenvalues j₀| ≤
              C * (h ^ 4 + Real.exp (-γ * ((k : ℝ) * h)))) := by
  dsimp only
  let hAB := symmHerm degenerateSpectrumMatA_isSymm degenerateSpectrumMatB_isSymm
  set u₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  have hcomm_ne : degenerateSpectrumMatA * degenerateSpectrumMatB ≠
      degenerateSpectrumMatB * degenerateSpectrumMatA := by
    intro hcomm; have h02 := congr_fun₂ hcomm 0 2
    rw [degenerateSpectrumMatA_def, degenerateSpectrumMatB_def] at h02
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h02
    norm_num at h02
  have hsum_eq := degenerateSpectrumMatA_add_B_eq
  set d : Fin 3 → ℝ := ![-10, -10, -2]
  have hd_mono : Monotone d := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [d] <;> norm_num
  have hD_herm : (Matrix.diagonal fun i : Fin 3 ↦ (d i : ℝ)).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have heigInc : ∀ i : Fin (Fintype.card (Fin 3)),
      hAB.eigenvaluesInc i = d (Fin.cast (Fintype.card_fin 3) i) := fun i ↦ by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hsum_eq hAB hD_herm]
    exact Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hD_herm i
  have heig0 : ∀ r : Fin (Fintype.card (Fin 3)),
      hAB.eigenvalues₀ r = d (Fin.cast (Fintype.card_fin 3) r.rev) := fun r ↦ by
    rw [← hAB.eigenvaluesInc_rev_eq_eigenvalues₀ r, heigInc]
  have hc3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
  let r₀ : Fin (Fintype.card (Fin 3)) := Fin.cast hc3.symm 0
  let r₁ : Fin (Fintype.card (Fin 3)) := Fin.cast hc3.symm 1
  let r₂ : Fin (Fintype.card (Fin 3)) := Fin.cast hc3.symm 2
  have hr₀_val : hAB.eigenvalues₀ r₀ = -2 := by
    rw [heig0]; have hidx : Fin.cast (Fintype.card_fin 3) r₀.rev = 2 := by ext; simp [r₀, Fin.rev]
    rw [hidx]; rfl
  have hr₁_val : hAB.eigenvalues₀ r₁ = -10 := by
    rw [heig0]; have hidx : Fin.cast (Fintype.card_fin 3) r₁.rev = 1 := by ext; simp [r₁, Fin.rev]
    rw [hidx]; rfl
  have hr₂_val : hAB.eigenvalues₀ r₂ = -10 := by
    rw [heig0]; have hidx : Fin.cast (Fintype.card_fin 3) r₂.rev = 0 := by ext; simp [r₂, Fin.rev]
    rw [hidx]; rfl
  set j₀ : Fin 3 := eqv r₀
  have hj₀_eig : hAB.eigenvalues j₀ = -2 :=
    (hAB.eigenvalues_apply_equivOfCardEq r₀).trans hr₀_val
  have hm_eig : ∀ m : Fin 3, m ≠ j₀ → hAB.eigenvalues m = -10 := fun m hm ↦ by
    set r := eqv.symm m
    have hmr : m = eqv r := (eqv.apply_symm_apply m).symm
    have hrr₀ : r ≠ r₀ := fun h ↦ hm (hmr.trans (congr_arg eqv h))
    rw [hmr, hAB.eigenvalues_apply_equivOfCardEq]
    obtain ⟨k, hkr⟩ : ∃ k : Fin 3, r = Fin.cast hc3.symm k :=
      ⟨Fin.cast hc3 r, by ext; simp⟩
    fin_cases k
    · exact absurd hkr hrr₀
    · rw [hkr]; exact hr₁_val
    · rw [hkr]; exact hr₂_val
  have hdom : ∀ m : Fin 3, m ≠ j₀ → hAB.eigenvalues m < hAB.eigenvalues j₀ := fun m hm ↦ by
    rw [hm_eig m hm, hj₀_eig]; norm_num
  have hc₀ : @inner ℝ _ _ (hAB.eigenvectorBasis j₀) u₀ ≠ 0 := fun hc0 ↦ by
    have hv_zero : ∀ m : Fin 3, m ≠ j₀ → (hAB.eigenvectorBasis m).ofLp 2 = 0 := fun m hm ↦ by
      have hmul : (Matrix.diagonal d *ᵥ (hAB.eigenvectorBasis m).ofLp) 2 =
          (hAB.eigenvalues m • (hAB.eigenvectorBasis m).ofLp) 2 :=
        (congr_fun (congr_arg (fun X ↦ X *ᵥ (hAB.eigenvectorBasis m).ofLp) hsum_eq.symm) 2).trans
          (congr_fun (hAB.mulVec_eigenvectorBasis m) 2)
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hm_eig m hm] at hmul
      have hd2 : d 2 = -2 := rfl
      rw [hd2] at hmul
      linarith
    have hrepr := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 2)
      (hAB.eigenvectorBasis.sum_repr' u₀)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hrepr
    have hsum0 : ∑ m : Fin 3,
        @inner ℝ _ _ (hAB.eigenvectorBasis m) u₀ * (hAB.eigenvectorBasis m).ofLp 2 = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        by_cases hmj : m = j₀
        · subst hmj; rw [hc0, zero_mul]
        · rw [hv_zero m hmj, mul_zero]
    have hu2 : u₀.ofLp 2 = 1 := rfl
    linarith
  have hord := fourthOrderSymmConjScheme_hasClassicalOrderOn
    (degenerateSpectrumMatA.map Complex.ofReal) (degenerateSpectrumMatB.map Complex.ofReal)
  obtain ⟨C₁, hC₁, h₀₁, hh₀₁, him⟩ :=
    fourthOrderSymmConjScheme.exists_allTime_relImPart_superconvergence_of_even
      fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
      degenerateSpectrumMatA_isSymm degenerateSpectrumMatB_isSymm hdom hc₀ (by decide : Even 4) hord
  obtain ⟨C₂, hC₂, γ, hγ, h₀₂, hh₀₂, T₀, hT₀, hrq⟩ :=
    fourthOrderSymmConjScheme.exists_longTime_rayleighQuotient_groundState_bound
      fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
      degenerateSpectrumMatA_isSymm degenerateSpectrumMatB_isSymm hdom hc₀ hord
  refine ⟨hcomm_ne, neg_degenerateSpectrumMatA_posDef, neg_degenerateSpectrumMatB_posDef,
    hsum_eq, not_injective_eigenvalues_degenerateSpectrumMatA_add_B, j₀, hj₀_eig, hdom, hc₀,
    max C₁ C₂, lt_max_of_lt_left hC₁, γ, hγ, min h₀₁ h₀₂, lt_min hh₀₁ hh₀₂, T₀, hT₀,
    ⟨fun h hh_pos hh_le k ↦ ?_, fun h hh_pos hh_le k hT ↦ ?_⟩⟩
  · exact (him hh_pos (hh_le.trans (min_le_left _ _)) k).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · obtain ⟨hne, hb⟩ := hrq hh_pos (hh_le.trans (min_le_right _ _)) k hT
    exact ⟨hne, hb.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))⟩

/-- Joint non-vacuity instantiation on the $M = 256$ discretized quartic double-well PDE benchmark
`(testProblemMatrixA 10 256, testProblemMatrixB 10 256)` over $[0, T]$ ($T > 0$), simultaneously
establishing positive definiteness of `fourthOrderSymmConjScheme.matStepOp` for all $h \in
\mathbb{R}$, uniform $\mathcal{O}(h^4)$ multi-step spectral approximation, and uniform
$\mathcal{O}(h^5)$ imaginary-part superconvergence across $0 \le k \le N$. -/
theorem fourthOrderSymmConjScheme_testProblem1_superconvergence {T : ℝ} (hT : 0 < T) :
    let A := testProblemMatrixA 10 256; let B := testProblemMatrixB 10 256
    let hAB := Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_testProblemMatrixA 10 256).add (isSymm_testProblemMatrixB 10 256))
    let U₀ : Matrix (Fin 256) (Fin 256) ℝ := ↑hAB.eigenvectorUnitary
    A * B ≠ B * A ∧ (-(A + B)).PosDef ∧
      (∀ h : ℝ, (fourthOrderSymmConjScheme.matStepOp A B h).PosDef) ∧
      ∃ C > 0, ∃ h₀ > 0, ∀ (N : ℕ), 0 < N → uniformTimeStep 0 T N ≤ h₀ → ∀ (k : ℕ), k ≤ N →
        let h := uniformTimeStep 0 T N
        let hH := fourthOrderSymmConjScheme.effectiveGenerator_isHermitian
          fourthOrderSymmConjScheme_isSymmetricConjugate
          (isSymm_testProblemMatrixA 10 256) (isSymm_testProblemMatrixB 10 256) h
        ‖(fourthOrderSymmConjScheme.matStepOp A B h) ^ k -
            (U₀.map Complex.ofReal) *
              (NormedSpace.exp (((k : ℝ) * h) • Matrix.diagonal hH.eigenvalues)).map
                Complex.ofReal * (U₀ᵀ.map Complex.ofReal)‖ ≤ C * h ^ 4 ∧
        ∀ u₀ : EuclideanSpace ℝ (Fin 256),
          ‖vecImPart (((fourthOrderSymmConjScheme.matStepOp A B h) ^ k) *ᵥ
              fun i ↦ (u₀.ofLp i : ℂ))‖ ≤ C * h ^ 5 * ‖u₀‖ := by
  dsimp only
  have hA := isSymm_testProblemMatrixA 10 256; have hB := isSymm_testProblemMatrixB 10 256
  have hneg_posDef : (-(testProblemMatrixA 10 256 + testProblemMatrixB 10 256)).PosDef := by
    simpa using posDef_neg_testProblemMatrixA_add_testProblemMatrixB
      (q := 10) (by norm_num : (0 : ℝ) < ((10 : ℚ) : ℝ)) 256
  have hord := fourthOrderSymmConjScheme_hasClassicalOrderOn
    ((testProblemMatrixA 10 256).map Complex.ofReal)
    ((testProblemMatrixB 10 256).map Complex.ofReal)
  obtain ⟨C₁, hC₁, h₀₁, hh₀₁, hspec⟩ :=
    fourthOrderSymmConjScheme.exists_uniform_matStepOp_pow_sub_spectral_bound
      fourthOrderSymmConjScheme_isSymmetricConjugate hA hB hT hord
  obtain ⟨C₂, hC₂, h₀₂, hh₀₂, him⟩ :=
    fourthOrderSymmConjScheme.exists_imPart_superconvergence_of_even
      fourthOrderSymmConjScheme_isSymmetricConjugate fourthOrderSymmConjScheme_isConsistent
      hA hB hT (by decide : Even 4) hord
  refine ⟨testProblemMatrixA_mul_testProblemMatrixB_ne, hneg_posDef,
    fun h ↦ fourthOrderSymmConjScheme.matStepOp_posDef
      fourthOrderSymmConjScheme_isSymmetricConjugate hA hB h,
    max C₁ C₂, lt_max_of_lt_left hC₁, min h₀₁ h₀₂, lt_min hh₀₁ hh₀₂,
    fun N hN hh_le k hk ↦ ⟨?_, fun u₀ ↦ ?_⟩⟩
  · have hh_pos : 0 < uniformTimeStep 0 T N := uniformTimeStep_pos hT hN
    exact (hspec N hN (hh_le.trans (min_le_left _ _)) k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · have hh_pos : 0 < uniformTimeStep 0 T N := uniformTimeStep_pos hT hN
    exact (him N hN (hh_le.trans (min_le_right _ _)) k hk u₀).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)) (norm_nonneg u₀))

end NonVacuityBenchmarks

end Papers.arxiv_2401_04196

end
