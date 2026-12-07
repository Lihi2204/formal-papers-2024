module

public import PaperLib.Probability.RandomMatrix.RealGaussianSeries
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2412_12413.Defs
public import Papers.arxiv_2412_12413.ParsevalCycles

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Papers.arxiv_2412_12413.Concentration
import Papers.arxiv_2412_12413.Interpolation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Explicit Counterexamples for Source Discrepancies

Formalization under standard Lean axioms of explicit, self-contained counterexamples on
standard mathematical carriers witnessing all five source statement discrepancies in Albert
Senen-Cerda, *"The suboptimality ratio of projective measurements restricted to low-rank
subspaces"*, `arXiv:2412.12413v1`.

## Main declarations

- `Papers.arxiv_2412_12413.erratum_cor_approximation_inequality_r_one`: counterexample on
  $\mathcal{H} = \mathbb{C}^1$, $\mathcal{S} = \top$ ($r = 1$), $\rho = \tau = \mathrm{id}$
  showing that the Procrustes approximation inequality fails for every $c \in \mathbb{R}$ and
  every rank-one projective measurement $\mathcal{Q} \in P(\mathcal{S})$ when $r \ge 2$ is
  omitted ($0 < 2$).
- `Papers.arxiv_2412_12413.erratum_lem_concentration_matrix_gaussian_missing_two`: explicit
  witness ($r = 2, T = 1, B_0 = I_2, l = 3$) showing that omitting the factor $2$ in the
  denominator $-l^2 / (2 \nu(B))$ of the matrix Gaussian tail bound yields a false inequality
  ($4 e^{-9} < \mathbb{P}(\|\hat{L}\|_{\mathrm{op}} > 3)$).
- `Papers.arxiv_2412_12413.erratum_hadamard_three_lines_transposed_exponents`: explicit
  holomorphic function $\Psi(z) = e^{-z}$ on $\{0 \le \mathrm{Re}(z) \le 1\}$ with boundary bounds
  $M_0 = 1$ and $M_1 = e^{-1}$ showing that the transposed-exponent formula
  $M_0^{\mathrm{Re}(z)} M_1^{1 - \mathrm{Re}(z)}$ evaluates to $e^{-2/3} < e^{-1/3} = |\Psi(1/3)|$
  at $z = 1/3$.
- `Papers.arxiv_2412_12413.erratum_lem_stirling_binomial`: counterexample at $d = 3, n = 2$
  showing that $2! \genfrac{\{}{\}}{0pt}{}{3}{2} = 6 \ne 5 =
  \sum_{j=0}^{1} (-1)^j (2 - j)^3 \binom{3}{j}$ when $\binom{d}{j}$ is written in place of
  $\binom{n}{j}$.
- `Papers.arxiv_2412_12413.lemma_bound_prob_cycle_counterexample`: explicit cycle factor
  $V = (0, 1)(1, 0)(3, 4)(4, 3)$ for $T = 2, r = 3, k = 4$ ($m = 6$) and $\ell = (0, 0, 1, 1)$
  with $n(\Gamma) = 2 < 4 = n(V)$ and $d(V) = 2$ maximal connected subcycles, where the
  un-repaired cycle occurrence probability bound evaluates to $\frac{3}{20} < \frac{1}{5} =
  \mathbb{P}_\pi[V \in B(\Gamma, \pi)]$ because $144 > 108$ permutations in $S_6$ realize $V$.

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Section 3, Corollary 1 (line 913, Eq. (22) at line 915):
    `erratum_cor_approximation_inequality_r_one`.
  - Section 4.4, Lemma 7 (line 1372, Eq. (70) at line 1380):
    `erratum_lem_concentration_matrix_gaussian_missing_two`.
  - Section 4.5, Lemma 10 (line 1519, conclusion at line 1525):
    `erratum_hadamard_three_lines_transposed_exponents`.
  - Appendix A.2, Lemma 13 (line 2252, Eq. (117) at line 2255 and proof display at line 2383):
    `erratum_lem_stirling_binomial`.
  - Appendix A.2, Lemma 14, Part (i) (line 2287, Eq. (128) at line 2294 and line 2398):
    `lemma_bound_prob_cycle_counterexample`.

## Formalization Notes

All five items above are formalized with explicit Lean 4 counterexamples on canonical carriers in
this module. Note on Item 5: at $k = 3$ with $T = 2, r = 3, \ell = (0, 0, 1)$, and
$V = (0, 1)(1, 0)(3, 3)$, only $72$ permutations in $S_6$ realize $V$ (giving probability
$1/10 \le 3/20$); the minimal counterexample to the printed Part (i) bound occurs at $k = 4$
with $\ell = (0, 0, 1, 1)$ and $V = (0, 1)(1, 0)(3, 4)(4, 3)$, which has $n(\Gamma) = 2$,
$n(V) = 4$, $d(V) = 2$, printed bound $3/20$, and exact occurrence probability $144 / 720 = 1/5$.
-/

public section

noncomputable section

open Module ProbabilityTheory QuantumInformation
open scoped BigOperators ComplexOrder InnerProductSpace Nat

namespace Papers.arxiv_2412_12413

/-! ### 1. Procrustes Approximation Inequality at Subspace Dimension One -/

section ProcrustesApproximationErratum

private lemma isPositive_one_end {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (1 : H →ₗ[ℂ] H).IsPositive := by
  refine ⟨fun _ _ ↦ rfl, fun x ↦ ?_⟩
  rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  exact_mod_cast sq_nonneg ‖x‖

private lemma restrictSubmodule_top_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    restrictSubmodule (⊤ : Submodule ℂ H) (1 : H →ₗ[ℂ] H) = 1 := by
  ext x
  change ((⊤ : Submodule ℂ H).orthogonalProjectionOnto (x : H) : H) = (x : H)
  exact (⊤ : Submodule ℂ H).starProjection_eq_self_iff.mpr x.2

private lemma eq_one_of_isRankOnePMFamily_fin_one {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {Q : Fin 1 → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q) (i : Fin 1) :
    Q i = 1 := by
  have hi0 : i = 0 := Fin.ext (by omega)
  have hsum := hQ.sum_eq_one
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
  exact hi0 ▸ hsum

/-- Counterexample to the subspace Procrustes approximation inequality when the subspace dimension
satisfies $r = 1$: on $\mathcal{H} = \mathbb{C}^1$, $\mathcal{S} = \top$, and
$\rho = \tau = \mathrm{id}$, both states are density operators supported on $\mathcal{S}$, yet for
every $c \in \mathbb{R}$ and every rank-one projective measurement $\mathcal{Q}$ on $\mathcal{S}$
(including the unique minimizer $\mathcal{Q}_0 = \mathrm{id}_{\mathcal{S}}$), the ambient
Procrustes minimum equals $0$ while the penalized subspace expression evaluates to $2$. -/
theorem erratum_cor_approximation_inequality_r_one :
    Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) = 1 ∧
      IsDensityOperator (1 : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) ∧
      IsSupportedOnSubspace (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1)))
        (1 : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1)) ∧
      ∀ (c : ℝ)
        (Q : Fin 1 → ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) →ₗ[ℂ]
          (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))))),
        IsRankOnePMFamily Q →
        procrustesMinOpt (EuclideanSpace ℂ (Fin 1)) 1 1 <
          procrustesExpectedDistSq Q
              (restrictSubmodule (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) 1)
              (restrictSubmodule (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) 1) -
            2 * (c * (Real.log 1) ^ 4 - 1) *
              (LinearMap.trace ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1)))
                (restrictSubmodule (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) 1 *
                  pmChannel Q
                    (restrictSubmodule (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 1))) 1))).re := by
  let H := EuclideanSpace ℂ (Fin 1)
  let S : Submodule ℂ H := ⊤
  let ρ : H →ₗ[ℂ] H := 1
  let τ : H →ₗ[ℂ] H := 1
  have hdimH : Module.finrank ℂ H = 1 := finrank_euclideanSpace_fin
  have hdimS : Module.finrank ℂ S = 1 := by rw [finrank_top, hdimH]
  have htrH : LinearMap.trace ℂ H (1 : H →ₗ[ℂ] H) = 1 := by
    rw [LinearMap.trace_one, hdimH, Nat.cast_one]
  have hρ : IsDensityOperator ρ := ⟨isPositive_one_end, htrH⟩
  have hτ : IsDensityOperator τ := ⟨isPositive_one_end, htrH⟩
  have hmin : procrustesMinOpt H ρ τ = 0 := by
    let A : Set ℝ := { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = procrustesExpectedDistSq P ρ τ }
    have hA_eq : A = {0} := by
      rw [Set.eq_singleton_iff_unique_mem]
      refine ⟨⟨ofOrthonormalBasis (stdOrthonormalBasis ℂ H),
        isRankOnePMFamily_ofOrthonormalBasis _, ?_⟩, ?_⟩
      · have hP0 : ∀ i : Fin (Module.finrank ℂ H),
            ofOrthonormalBasis (stdOrthonormalBasis ℂ H) i = 1 := by
          intro i
          have hsum := (isRankOnePMFamily_ofOrthonormalBasis (stdOrthonormalBasis ℂ H)).sum_eq_one
          have hsingle : (∑ j : Fin (Module.finrank ℂ H),
              ofOrthonormalBasis (stdOrthonormalBasis ℂ H) j) =
              ofOrthonormalBasis (stdOrthonormalBasis ℂ H) i :=
            Finset.sum_eq_single i (fun j _ hij ↦ absurd (Fin.ext (by omega)) hij)
              (fun hi ↦ absurd (Finset.mem_univ i) hi)
          exact hsingle.symm.trans hsum
        simp only [procrustesExpectedDistSq_def, hP0, τ, sub_self, frobeniusNormSq_zero, mul_zero,
          Finset.sum_const_zero]
      · rintro r ⟨P, hP, rfl⟩
        have hPi : ∀ i : Fin (Module.finrank ℂ H), P i = 1 := by
          intro i
          have hsingle : (∑ j : Fin (Module.finrank ℂ H), P j) = P i :=
            Finset.sum_eq_single i (fun j _ hij ↦ absurd (Fin.ext (by omega)) hij)
              (fun hi ↦ absurd (Finset.mem_univ i) hi)
          exact hsingle.symm.trans hP.sum_eq_one
        simp only [procrustesExpectedDistSq_def, hPi, τ, sub_self, frobeniusNormSq_zero, mul_zero,
          Finset.sum_const_zero]
    rw [procrustesMinOpt_def]
    change sInf A = 0
    rw [hA_eq, csInf_singleton]
  refine ⟨hdimS, hρ, isSupportedOnSubspace_top ρ, fun c Q hQ ↦ ?_⟩
  have hQ0 : Q 0 = 1 := eq_one_of_isRankOnePMFamily_fin_one hQ 0
  have hres : restrictSubmodule S (1 : H →ₗ[ℂ] H) = 1 := restrictSubmodule_top_one
  have hdist : procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) = 0 := by
    rw [procrustesExpectedDistSq_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hQ0, hres]
    simp
  have hpm : pmChannel Q (restrictSubmodule S ρ) = 1 := by
    rw [pmChannel_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hQ0, hres,
      mul_one, mul_one]
  have htrS : (LinearMap.trace ℂ S
      (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re = 1 := by
    rw [hpm, hres, mul_one, LinearMap.trace_one, hdimS, Nat.cast_one, Complex.one_re]
  rw [hmin, hdist, htrS, Real.log_one]
  norm_num

end ProcrustesApproximationErratum

/-! ### 2. Missing Factor of Two in Matrix Gaussian Concentration -/

section MatrixGaussianConcentrationErratum

open scoped Matrix.Norms.L2Operator

/-- Explicit matrix Gaussian tail counterexample at $r = 2$, $T = 1$, $B_0 = I_2$, and $l = 3$:
the variance statistic is $\nu(B) = 1$, whereas omitting the factor of $2$ in the denominator
$-l^2 / (2 \nu(B))$ gives $4 e^{-9} < \mathbb{P}(\|\sum_{t=1}^T g_t B_t\|_{\mathrm{op}} > 3)$. -/
theorem erratum_lem_concentration_matrix_gaussian_missing_two :
    let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    complexMatrixVarianceStat B = 1 ∧
      2 * (2 : ℝ) * Real.exp (-3 ^ 2 / complexMatrixVarianceStat B) <
        (realGaussianSeriesMeasure (Fin 1)).real {g | 3 < ‖realGaussianMatrixSeries B g‖} :=
  matrixGaussianSeries_missing_two_erratum_witness

end MatrixGaussianConcentrationErratum

/-! ### 3. Transposed Exponents in Hadamard's Three-Lines Theorem -/

section HadamardThreeLinesErratum

/-- Counterexample to the transposed-exponent Hadamard three-lines inequality: for
$\Psi(z) = \exp(-z)$, which is bounded and continuous on $\{0 \le \mathrm{Re}(z) \le 1\}$ and
holomorphic on its interior with boundary bounds $M_0 = 1$ ($\mathrm{Re}(z) = 0$) and
$M_1 = e^{-1}$ ($\mathrm{Re}(z) = 1$), evaluating the transposed-exponent formula
$M_0^{\mathrm{Re}(z)} M_1^{1 - \mathrm{Re}(z)}$ at $z = 1/3$ gives
$e^{-2/3} < e^{-1/3} = \|\Psi(1/3)\|$. -/
theorem erratum_hadamard_three_lines_transposed_exponents :
    let Ψ : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    let M₀ : ℝ := 1
    let M₁ : ℝ := Real.exp (-1)
    let z : ℂ := 1 / 3
    ContinuousOn Ψ (Complex.HadamardThreeLines.verticalClosedStrip 0 1) ∧
      DifferentiableOn ℂ Ψ (Complex.HadamardThreeLines.verticalStrip 0 1) ∧
      BddAbove ((norm ∘ Ψ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) ∧
      (∀ t : ℝ, ‖Ψ (Complex.I * t)‖ ≤ M₀) ∧
      (∀ t : ℝ, ‖Ψ (1 + Complex.I * t)‖ ≤ M₁) ∧
      z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 ∧
      M₀ ^ z.re * M₁ ^ (1 - z.re) = Real.exp (-2 / 3) ∧
      Real.exp (-2 / 3) < ‖Complex.exp (-(1 / 3 : ℂ))‖ := by
  intro Ψ M₀ M₁ z
  have hdiff : Differentiable ℂ Ψ := Complex.differentiable_exp.comp differentiable_neg
  refine ⟨hdiff.continuous.continuousOn, hdiff.differentiableOn, ⟨1, ?_⟩, fun t ↦ ?_,
    fun t ↦ ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw0 : 0 ≤ w.re := hw.1
    change ‖Complex.exp (-w)‖ ≤ 1
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
    linarith
  · change ‖Complex.exp (-(Complex.I * t))‖ ≤ 1
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  · change ‖Complex.exp (-(1 + Complex.I * t))‖ ≤ Real.exp (-1)
    rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  · have hzre : z.re = 1 / 3 := by
      change ((1 : ℂ) / 3).re = 1 / 3
      norm_num
    rw [hzre]
    dsimp only [M₀, M₁]
    rw [Real.one_rpow, one_mul, ← Real.exp_mul]
    congr 1
    norm_num
  · rw [Complex.norm_exp, show (-(1 / 3 : ℂ)).re = -1 / 3 by norm_num]
    exact Real.exp_lt_exp.mpr (by norm_num)

end HadamardThreeLinesErratum

/-! ### 4. Binomial Coefficient in Stirling Inclusion–Exclusion Identity -/

section StirlingInclusionExclusionErratum

/-- Counterexample at $d = 3, n = 2$ to writing $\binom{d}{j}$ in place of $\binom{n}{j}$ in
the Stirling inclusion–exclusion identity: $2! \genfrac{\{}{\}}{0pt}{}{3}{2} = 6$, whereas
$\sum_{j=0}^{1} (-1)^j (2 - j)^3 \binom{3}{j} = 5$. -/
theorem erratum_lem_stirling_binomial :
    ((2 ! * Nat.stirlingSecond 3 2 : ℕ) : ℤ) = 6 ∧
      (∑ j ∈ Finset.range 2,
        (-1 : ℤ) ^ j * ((2 - j : ℕ) : ℤ) ^ 3 * (Nat.choose 3 j : ℤ)) = 5 := by
  decide

end StirlingInclusionExclusionErratum

/-! ### 5. Cycle Occurrence Probability Bound Without Transition-Matching Factor -/

section CycleOccurrenceProbabilityErratum

private lemma fin_two_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  rcases t with ⟨t, ht⟩
  interval_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin2_eq_of_ne {x y z : Fin 2} (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  rcases fin_two_cases x with rfl | rfl <;>
    rcases fin_two_cases y with rfl | rfl <;>
    rcases fin_two_cases z with rfl | rfl <;>
    simp_all

private lemma fin3_compl_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (⟨3 - a.1 - b.1, by
      have ha : a.1 < 3 := a.2
      have hb : b.1 < 3 := b.2
      have nab : a.1 ≠ b.1 := fun e ↦ hab (Fin.ext e)
      omega⟩ : Fin 3) = c := by
  ext
  change 3 - a.1 - b.1 = c.1
  have ha : a.1 < 3 := a.2
  have hb : b.1 < 3 := b.2
  have hc : c.1 < 3 := c.2
  have nab : a.1 ≠ b.1 := fun e ↦ hab (Fin.ext e)
  have nac : a.1 ≠ c.1 := fun e ↦ hac (Fin.ext e)
  have nbc : b.1 ≠ c.1 := fun e ↦ hbc (Fin.ext e)
  omega

private def counterexampleCycleFactor : CycleFactor (2 * 3) 4 where
  edges := {(0, 1), (1, 0), (3, 4), (4, 3)}
  card_eq := by decide
  balanced := by decide

private def counterexampleExpFactorData : ExpFactorData 2 3 4 :=
  ⟨![0, 0, 1, 1]⟩

private lemma counterexample_appearsIn :
    AppearsIn counterexampleCycleFactor counterexampleExpFactorData := by
  rw [appearsIn_iff_exists_perm]
  refine ⟨1, ?_⟩
  change counterexampleCycleFactor ∈ appearingFactors 2 3 4 counterexampleExpFactorData.index 1
  rw [mem_appearingFactors_iff]
  refine ⟨![0, 1, 0, 1], ?_⟩
  decide

private lemma counterexample_numDistinct :
    counterexampleExpFactorData.numDistinct < counterexampleCycleFactor.numDistinct := by
  decide

private lemma mem_counterexampleEdges_inFirst (a b : Fin 6)
    (h : (a, b) ∈ counterexampleCycleFactor.edges) :
    decide (a < 2) = decide (b < 2) := by
  revert a b h
  decide

private lemma counterexample_numSubcycles :
    counterexampleCycleFactor.numSubcycles = 2 := by
  classical
  let V := counterexampleCycleFactor
  have hv0_mem : (0 : Fin 6) ∈ V.support := by decide
  have hv3_mem : (3 : Fin 6) ∈ V.support := by decide
  let v0 : V.support := ⟨0, hv0_mem⟩
  let v3 : V.support := ⟨3, hv3_mem⟩
  let inFirst : V.support → Bool := fun x ↦ decide (x.1 < 2)
  have hadj_inFirst : ∀ {x y : V.support}, (cycleFactorGraph V).Adj x y →
      inFirst x = inFirst y := by
    rintro x y ⟨_, hxy | hyx⟩
    · exact mem_counterexampleEdges_inFirst x.1 y.1 hxy
    · exact (mem_counterexampleEdges_inFirst y.1 x.1 hyx).symm
  have hreach_inFirst : ∀ {x y : V.support}, (cycleFactorGraph V).Reachable x y →
      inFirst x = inFirst y := by
    intro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_inFirst hadj).trans ih
  have h0_true : inFirst v0 = true := rfl
  have h3_false : inFirst v3 = false := rfl
  have e10 : ((1 : Fin 6), (0 : Fin 6)) ∈ V.edges := by decide
  have e43 : ((4 : Fin 6), (3 : Fin 6)) ∈ V.edges := by decide
  have hcover : ∀ x : V.support,
      (cycleFactorGraph V).Reachable x v0 ∨ (cycleFactorGraph V).Reachable x v3 := by
    intro x
    have hmem : x.1 ∈ ({0, 1, 3, 4} : Finset (Fin 6)) := by
      have hx2 := x.2
      generalize x.1 = y at hx2 ⊢
      revert y hx2
      decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · have hv : x = v0 := Subtype.ext h
      rw [hv]
      exact Or.inl (SimpleGraph.Reachable.refl _)
    · have hne : x ≠ v0 := fun he ↦ by
        have hv : x.1 = 0 := congrArg Subtype.val he
        rw [h] at hv
        exact absurd hv (by decide)
      exact Or.inl (SimpleGraph.Adj.reachable ⟨hne, Or.inl (by rw [h]; exact e10)⟩)
    · have hv : x = v3 := Subtype.ext h
      rw [hv]
      exact Or.inr (SimpleGraph.Reachable.refl _)
    · have hne : x ≠ v3 := fun he ↦ by
        have hv : x.1 = 3 := congrArg Subtype.val he
        rw [h] at hv
        exact absurd hv (by decide)
      exact Or.inr (SimpleGraph.Adj.reachable ⟨hne, Or.inl (by rw [h]; exact e43)⟩)
  let e : Bool ≃ (cycleFactorGraph V).ConnectedComponent :=
    { toFun := fun b ↦ if b then (cycleFactorGraph V).connectedComponentMk v0
        else (cycleFactorGraph V).connectedComponentMk v3
      invFun := fun c ↦ c.lift inFirst fun _ _ p _ ↦ hreach_inFirst ⟨p⟩
      left_inv := fun b ↦ by
        cases b
        · exact h3_false
        · exact h0_true
      right_inv := fun c ↦ c.induction_on fun x ↦ by
        rcases hcover x with h0 | h3
        · have hx : inFirst x = true := (hreach_inFirst h0).trans h0_true
          change (if inFirst x = true then (cycleFactorGraph V).connectedComponentMk v0
            else (cycleFactorGraph V).connectedComponentMk v3) =
            (cycleFactorGraph V).connectedComponentMk x
          rw [hx, ite_eq_left rfl]
          exact (SimpleGraph.ConnectedComponent.eq.mpr h0).symm
        · have hx : inFirst x = false := (hreach_inFirst h3).trans h3_false
          change (if inFirst x = true then (cycleFactorGraph V).connectedComponentMk v0
            else (cycleFactorGraph V).connectedComponentMk v3) =
            (cycleFactorGraph V).connectedComponentMk x
          rw [hx, ite_eq_right Bool.false_ne_true]
          exact (SimpleGraph.ConnectedComponent.eq.mpr h3).symm }
  change Nat.card (cycleFactorGraph V).ConnectedComponent = 2
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private def counterexamplePermPred (π : Equiv.Perm (Fin (2 * 3))) : Bool :=
  decide (permBlock π 0 = permBlock π 1) &&
    decide (permBlock π 3 = permBlock π 4) &&
    decide (permBlock π 0 ≠ permBlock π 3)

private lemma permPos_ne_of_permBlock_eq {T r : ℕ} (π : Equiv.Perm (Fin (T * r)))
    {u v : Fin (T * r)} (huv : u ≠ v) (hb : permBlock π u = permBlock π v) :
    permPos π u ≠ permPos π v := by
  intro hp
  apply huv
  rw [← permVertex_permBlock_permPos π u, ← permVertex_permBlock_permPos π v, hb, hp]

private lemma multiset_pair_swap {α : Type*} (a a' b b' : α) :
    ({(b, b'), (b', b), (a, a'), (a', a)} : Multiset (α × α)) =
      {(a, a'), (a', a), (b, b'), (b', b)} := by
  classical
  refine Multiset.ext.mpr fun x ↦ ?_
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

private lemma multiset_swap_last2 {α : Type*} (a b c d : α) :
    ({a, b, d, c} : Multiset α) = {a, b, c, d} := by
  classical
  refine Multiset.ext.mpr fun x ↦ ?_
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

private lemma appearsInForPerm_of_counterexamplePermPred (π : Equiv.Perm (Fin (2 * 3)))
    (h : counterexamplePermPred π = true) :
    AppearsInForPerm counterexampleCycleFactor counterexampleExpFactorData π := by
  simp only [counterexamplePermPred, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb01, hb34⟩, hb03⟩ := h
  have hp01 : permPos π 0 ≠ permPos π 1 :=
    permPos_ne_of_permBlock_eq π (by decide) hb01
  have hp34 : permPos π 3 ≠ permPos π 4 :=
    permPos_ne_of_permBlock_eq π (by decide) hb34
  have hp_match :
      permPos π 0 = permPos π 3 ∨ permPos π 0 = permPos π 4 ∨
      permPos π 1 = permPos π 3 ∨ permPos π 1 = permPos π 4 := by
    have h0 : (permPos π 0).1 < 3 := (permPos π 0).2
    have h1 : (permPos π 1).1 < 3 := (permPos π 1).2
    have h3 : (permPos π 3).1 < 3 := (permPos π 3).2
    have h4 : (permPos π 4).1 < 3 := (permPos π 4).2
    have hn01 : (permPos π 0).1 ≠ (permPos π 1).1 := fun e ↦ hp01 (Fin.ext e)
    have hn34 : (permPos π 3).1 ≠ (permPos π 4).1 := fun e ↦ hp34 (Fin.ext e)
    by_cases e03 : permPos π 0 = permPos π 3
    · exact Or.inl e03
    · by_cases e04 : permPos π 0 = permPos π 4
      · exact Or.inr (Or.inl e04)
      · by_cases e13 : permPos π 1 = permPos π 3
        · exact Or.inr (Or.inr (Or.inl e13))
        · have e14 : permPos π 1 = permPos π 4 := by
            ext
            have hn03 : (permPos π 0).1 ≠ (permPos π 3).1 := fun e ↦ e03 (Fin.ext e)
            have hn04 : (permPos π 0).1 ≠ (permPos π 4).1 := fun e ↦ e04 (Fin.ext e)
            have hn13 : (permPos π 1).1 ≠ (permPos π 3).1 := fun e ↦ e13 (Fin.ext e)
            omega
          exact Or.inr (Or.inr (Or.inr e14))
  have hmk : ∀ a a' b b' : Fin 6,
      permBlock π a = permBlock π a' →
      permBlock π b = permBlock π b' →
      permBlock π a ≠ permBlock π b →
      permPos π a = permPos π b →
      ({(a, a'), (a', a), (b, b'), (b', b)} : Multiset (Fin 6 × Fin 6)) =
        counterexampleCycleFactor.edges →
      AppearsInForPerm counterexampleCycleFactor counterexampleExpFactorData π := by
    intro a a' b b' haa' hbb' hab hpab hedges
    change counterexampleCycleFactor ∈ appearingFactors 2 3 4 counterexampleExpFactorData.index π
    rw [mem_appearingFactors_iff]
    let t0 : Fin 2 := permBlock π a
    let t1 : Fin 2 := permBlock π b
    have ht : (t0 = 0 ∧ t1 = 1) ∨ (t0 = 1 ∧ t1 = 0) := by
      rcases fin_two_cases t0 with ht0 | ht0 <;>
        rcases fin_two_cases t1 with ht1 | ht1
      · exact absurd (ht0.trans ht1.symm) hab
      · exact Or.inl ⟨ht0, ht1⟩
      · exact Or.inr ⟨ht0, ht1⟩
      · exact absurd (ht0.trans ht1.symm) hab
    have h_a : permVertex π t0 (permPos π a) = a := permVertex_permBlock_permPos π a
    have h_a' : permVertex π t0 (permPos π a') = a' := by
      change permVertex π (permBlock π a) (permPos π a') = a'
      rw [haa', permVertex_permBlock_permPos]
    have h_b : permVertex π t1 (permPos π b) = b := permVertex_permBlock_permPos π b
    have h_b' : permVertex π t1 (permPos π b') = b' := by
      change permVertex π (permBlock π b) (permPos π b') = b'
      rw [hbb', permVertex_permBlock_permPos]
    have fn0 : finNext (0 : Fin 4) = 1 := by decide
    have fn1 : finNext (1 : Fin 4) = 2 := by decide
    have fn2 : finNext (2 : Fin 4) = 3 := by decide
    have fn3 : finNext (3 : Fin 4) = 0 := by decide
    have huniv : (Finset.univ : Finset (Fin 4)).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0) := by
      decide
    rcases ht with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
    · refine ⟨![permPos π a, permPos π a', permPos π b, permPos π b'], ?_⟩
      have h0 : permVertex π 0 (permPos π a) = a := ht0 ▸ h_a
      have h1 : permVertex π 0 (permPos π a') = a' := ht0 ▸ h_a'
      have h2 : permVertex π 1 (permPos π b) = b := ht1 ▸ h_b
      have h3 : permVertex π 1 (permPos π b') = b' := ht1 ▸ h_b'
      have h2a : permVertex π 1 (permPos π a) = b := hpab ▸ h2
      have h0b : permVertex π 0 (permPos π b) = a := hpab ▸ h0
      have hmap : (Finset.univ.val.map fun j : Fin 4 ↦
          (permVertex π (counterexampleExpFactorData.index j)
              (![permPos π a, permPos π a', permPos π b, permPos π b'] j),
            permVertex π (counterexampleExpFactorData.index j)
              (![permPos π a, permPos π a', permPos π b, permPos π b'] (finNext j)))) =
          {(a, a'), (a', a), (b, b'), (b', b)} := by
        rw [huniv]
        simp only [Multiset.map_cons, Multiset.map_zero, counterexampleExpFactorData,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [fn0, fn1, fn2, fn3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h0, h1, h0b, h2, h3, h2a]
        rfl
      exact hmap.trans hedges
    · refine ⟨![permPos π b, permPos π b', permPos π a, permPos π a'], ?_⟩
      have h0 : permVertex π 1 (permPos π a) = a := ht0 ▸ h_a
      have h1 : permVertex π 1 (permPos π a') = a' := ht0 ▸ h_a'
      have h2 : permVertex π 0 (permPos π b) = b := ht1 ▸ h_b
      have h3 : permVertex π 0 (permPos π b') = b' := ht1 ▸ h_b'
      have h2a : permVertex π 0 (permPos π a) = b := hpab ▸ h2
      have h0b : permVertex π 1 (permPos π b) = a := hpab ▸ h0
      have hmap : (Finset.univ.val.map fun j : Fin 4 ↦
          (permVertex π (counterexampleExpFactorData.index j)
              (![permPos π b, permPos π b', permPos π a, permPos π a'] j),
            permVertex π (counterexampleExpFactorData.index j)
              (![permPos π b, permPos π b', permPos π a, permPos π a'] (finNext j)))) =
          {(b, b'), (b', b), (a, a'), (a', a)} := by
        rw [huniv]
        simp only [Multiset.map_cons, Multiset.map_zero, counterexampleExpFactorData,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [fn0, fn1, fn2, fn3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [h2, h3, h2a, h0, h1, h0b]
        rfl
      exact (hmap.trans (multiset_pair_swap a a' b b')).trans hedges
  rcases hp_match with hp | hp | hp | hp
  · exact hmk 0 1 3 4 hb01 hb34 hb03 hp rfl
  · exact hmk 0 1 4 3 hb01 hb34.symm (fun e ↦ hb03 (e.trans hb34.symm)) hp
      (multiset_swap_last2 _ _ _ _)
  · exact hmk 1 0 3 4 hb01.symm hb34 (fun e ↦ hb03 (hb01.trans e)) hp (by decide)
  · exact hmk 1 0 4 3 hb01.symm hb34.symm (fun e ↦ hb03 (hb01.trans (e.trans hb34.symm))) hp
      (by decide)

private lemma counterexamplePermPred_of_appearsInForPerm (π : Equiv.Perm (Fin (2 * 3)))
    (h : AppearsInForPerm counterexampleCycleFactor counterexampleExpFactorData π) :
    counterexamplePermPred π = true := by
  change counterexampleCycleFactor ∈ appearingFactors 2 3 4 counterexampleExpFactorData.index π at h
  rw [mem_appearingFactors_iff] at h
  obtain ⟨pos, hpos⟩ := h
  have hcon : ∀ j : Fin 4,
      permBlock π (permVertex π (counterexampleExpFactorData.index j) (pos j)) =
        permBlock π (permVertex π (counterexampleExpFactorData.index j) (pos (finNext j))) :=
    fun j ↦ by simp
  have hmem01 : ((0 : Fin 6), (1 : Fin 6)) ∈ counterexampleCycleFactor.edges := by decide
  have hmem34 : ((3 : Fin 6), (4 : Fin 6)) ∈ counterexampleCycleFactor.edges := by decide
  rw [← hpos, Multiset.mem_map] at hmem01 hmem34
  obtain ⟨j01, _, hj01⟩ := hmem01
  obtain ⟨j34, _, hj34⟩ := hmem34
  have hb01 : permBlock π 0 = permBlock π 1 := by
    have h := hcon j01
    rw [(Prod.mk.inj hj01).1, (Prod.mk.inj hj01).2] at h
    exact h
  have hb34 : permBlock π 3 = permBlock π 4 := by
    have h := hcon j34
    rw [(Prod.mk.inj hj34).1, (Prod.mk.inj hj34).2] at h
    exact h
  have hb03 : permBlock π 0 ≠ permBlock π 3 := by
    intro hb
    have hn01 : (permPos π 0).1 ≠ (permPos π 1).1 :=
      fun e ↦ permPos_ne_of_permBlock_eq π (by decide) hb01 (Fin.ext e)
    have hn03 : (permPos π 0).1 ≠ (permPos π 3).1 :=
      fun e ↦ permPos_ne_of_permBlock_eq π (by decide) hb (Fin.ext e)
    have hn04 : (permPos π 0).1 ≠ (permPos π 4).1 :=
      fun e ↦ permPos_ne_of_permBlock_eq π (by decide) (hb.trans hb34) (Fin.ext e)
    have hn13 : (permPos π 1).1 ≠ (permPos π 3).1 :=
      fun e ↦ permPos_ne_of_permBlock_eq π (by decide) (hb01.symm.trans hb) (Fin.ext e)
    have hn14 : (permPos π 1).1 ≠ (permPos π 4).1 :=
      fun e ↦ permPos_ne_of_permBlock_eq π (by decide)
        (hb01.symm.trans (hb.trans hb34)) (Fin.ext e)
    have hn34 : (permPos π 3).1 ≠ (permPos π 4).1 :=
      fun e ↦ permPos_ne_of_permBlock_eq π (by decide) hb34 (Fin.ext e)
    have h0 : (permPos π 0).1 < 3 := (permPos π 0).2
    have h1 : (permPos π 1).1 < 3 := (permPos π 1).2
    have h3 : (permPos π 3).1 < 3 := (permPos π 3).2
    have h4 : (permPos π 4).1 < 3 := (permPos π 4).2
    omega
  dsimp only [counterexamplePermPred]
  rw [hb01, hb34]
  simp only [decide_true, Bool.true_and, decide_eq_true_eq]
  exact fun e ↦ hb03 (hb01.trans (e.trans hb34.symm))

private def threePermOfEmbed (f : Fin 2 ↪ Fin 3) : Equiv.Perm (Fin 3) :=
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  have h01 : (f 0).1 ≠ (f 1).1 := fun h ↦ hne (Fin.ext h)
  have ha : (f 0).1 < 3 := (f 0).2
  have hb : (f 1).1 < 3 := (f 1).2
  let q : Fin 3 := ⟨3 - (f 0).1 - (f 1).1, by omega⟩
  let fn : Fin 3 → Fin 3 := fun i ↦ if i = 0 then f 0 else if i = 1 then f 1 else q
  have hinj : Function.Injective fn := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd (congrArg Fin.val hij) (by dsimp [fn, q]; omega)
    · exact absurd hij.symm hne
    · rfl
    · exact absurd (congrArg Fin.val hij) (by dsimp [fn, q]; omega)
    · exact absurd (congrArg Fin.val hij) (by dsimp [fn, q]; omega)
    · exact absurd (congrArg Fin.val hij) (by dsimp [fn, q]; omega)
    · rfl
  Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, rfl⟩)

@[simp]
private lemma threePermOfEmbed_zero (f : Fin 2 ↪ Fin 3) :
    threePermOfEmbed f 0 = f 0 := rfl

@[simp]
private lemma threePermOfEmbed_one (f : Fin 2 ↪ Fin 3) :
    threePermOfEmbed f 1 = f 1 := rfl

private lemma threePermOfEmbed_two (f : Fin 2 ↪ Fin 3) :
    (threePermOfEmbed f 2).1 = 3 - (f 0).1 - (f 1).1 := rfl

private def blockSigmaPerm (σb : Equiv.Perm (Fin 2)) (f g : Fin 2 ↪ Fin 3) :
    Equiv.Perm (Fin 2 × Fin 3) where
  toFun p := (σb p.1, (if p.1 = 0 then threePermOfEmbed f else threePermOfEmbed g) p.2)
  invFun p :=
    (σb.symm p.1,
      (if σb.symm p.1 = 0 then (threePermOfEmbed f).symm else (threePermOfEmbed g).symm) p.2)
  left_inv := fun ⟨t, q⟩ ↦ by
    dsimp only
    rw [σb.symm_apply_apply]
    split_ifs <;> simp
  right_inv := fun ⟨t, q⟩ ↦ by
    dsimp only
    rw [σb.apply_symm_apply]
    split_ifs <;> simp

private def invPermOfData (b : Bool) (k : Fin 2) (f g : Fin 2 ↪ Fin 3) :
    Equiv.Perm (Fin (2 * 3)) :=
  let σk : Equiv.Perm (Fin 2 × Fin 3) :=
    if k = 0 then Equiv.refl _ else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)
  let σb : Equiv.Perm (Fin 2) := if b then Equiv.refl _ else Equiv.swap 0 1
  (((cycleBlockEquiv 2 3).symm.trans σk).trans
    ((blockSigmaPerm σb f g).trans (cycleBlockEquiv 2 3))).symm

private lemma card_filter_counterexamplePermPred :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * 3)) ↦
      counterexamplePermPred π = true).card = 144 := by
  let ValidPerm := { π : Equiv.Perm (Fin (2 * 3)) // counterexamplePermPred π = true }
  have hinj01 : ∀ π : ValidPerm, Function.Injective ![permPos π.1 0, permPos π.1 1] := by
    rintro ⟨π, hπ⟩ i j hij
    simp only [counterexamplePermPred, Bool.and_eq_true, decide_eq_true_eq] at hπ
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · rfl
    · exact absurd hij (permPos_ne_of_permBlock_eq π (by decide) hπ.1.1)
    · exact absurd hij.symm (permPos_ne_of_permBlock_eq π (by decide) hπ.1.1)
    · rfl
  have hinj34 : ∀ π : ValidPerm, Function.Injective ![permPos π.1 3, permPos π.1 4] := by
    rintro ⟨π, hπ⟩ i j hij
    simp only [counterexamplePermPred, Bool.and_eq_true, decide_eq_true_eq] at hπ
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · rfl
    · exact absurd hij (permPos_ne_of_permBlock_eq π (by decide) hπ.1.2)
    · exact absurd hij.symm (permPos_ne_of_permBlock_eq π (by decide) hπ.1.2)
    · rfl
  have hvalid : ∀ (b : Bool) (k : Fin 2) (f g : Fin 2 ↪ Fin 3),
      counterexamplePermPred (invPermOfData b k f g) = true := by
    intro b k f g
    let π := invPermOfData b k f g
    have hbp : ∀ u : Fin 6,
        (permBlock π u, permPos π u) =
          (blockSigmaPerm (if b then Equiv.refl _ else Equiv.swap 0 1) f g)
            ((if k = 0 then Equiv.refl _ else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2))
              ((cycleBlockEquiv 2 3).symm u)) := fun u ↦ by
      change (cycleBlockEquiv 2 3).symm (π.symm u) =
        (blockSigmaPerm (if b then Equiv.refl _ else Equiv.swap 0 1) f g)
          ((if k = 0 then Equiv.refl _ else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2))
            ((cycleBlockEquiv 2 3).symm u))
      simp [π, invPermOfData, Equiv.trans_apply]
    have h0 := hbp 0
    have h1 := hbp 1
    have h3 := hbp 3
    have h4 := hbp 4
    have c0 : (cycleBlockEquiv 2 3).symm 0 = (0, 0) := by decide
    have c1 : (cycleBlockEquiv 2 3).symm 1 = (0, 1) := by decide
    have c3 : (cycleBlockEquiv 2 3).symm 3 = (1, 0) := by decide
    have c4 : (cycleBlockEquiv 2 3).symm 4 = (1, 1) := by decide
    rw [c0] at h0; rw [c1] at h1; rw [c3] at h3; rw [c4] at h4
    have s0 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
        else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 0) = (0, 0) := by
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
    have s1 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
        else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 1) = (0, 1) := by
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
    have s3 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
        else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (1, 0) = (1, 0) := by
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
    have s4 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
        else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (1, 1) = (1, 1) := by
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [s0] at h0; rw [s1] at h1; rw [s3] at h3; rw [s4] at h4
    simp only [blockSigmaPerm, Equiv.coe_fn_mk, Prod.mk.injEq] at h0 h1 h3 h4
    simp only [counterexamplePermPred, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h0.1.trans h1.1.symm, h3.1.trans h4.1.symm⟩, ?_⟩
    rw [h0.1, h3.1]
    intro heq
    exact absurd ((if b then Equiv.refl (Fin 2) else Equiv.swap 0 1).injective heq) (by decide)
  let Φ : ValidPerm ≃ Bool × Fin 2 × (Fin 2 ↪ Fin 3) × (Fin 2 ↪ Fin 3) :=
    { toFun := fun π ↦
        (decide (permBlock π.1 0 = 0),
          if permBlock π.1 2 = permBlock π.1 0 then 0 else 1,
          ⟨![permPos π.1 0, permPos π.1 1], hinj01 π⟩,
          ⟨![permPos π.1 3, permPos π.1 4], hinj34 π⟩)
      invFun := fun ⟨b, k, f, g⟩ ↦ ⟨invPermOfData b k f g, hvalid b k f g⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        have hπ' := hπ
        simp only [counterexamplePermPred, Bool.and_eq_true, decide_eq_true_eq] at hπ'
        obtain ⟨⟨hb01, hb34⟩, hb03⟩ := hπ'
        let b : Bool := decide (permBlock π 0 = 0)
        let k : Fin 2 := if permBlock π 2 = permBlock π 0 then 0 else 1
        let f : Fin 2 ↪ Fin 3 := ⟨![permPos π 0, permPos π 1], hinj01 ⟨π, hπ⟩⟩
        let g : Fin 2 ↪ Fin 3 := ⟨![permPos π 3, permPos π 4], hinj34 ⟨π, hπ⟩⟩
        refine Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun u ↦ ?_))
        apply (cycleBlockEquiv 2 3).symm.injective
        dsimp only [invPermOfData, Equiv.symm_symm, Equiv.trans_apply]
        rw [(cycleBlockEquiv 2 3).symm_apply_apply]
        change (blockSigmaPerm (if b then Equiv.refl _ else Equiv.swap 0 1) f g)
          ((if k = 0 then Equiv.refl _ else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2))
            ((cycleBlockEquiv 2 3).symm u)) = (permBlock π u, permPos π u)
        have hσb0 : (if b then Equiv.refl (Fin 2) else Equiv.swap 0 1) 0 = permBlock π 0 := by
          dsimp [b]
          rcases fin_two_cases (permBlock π 0) with h | h <;> simp [h]
        have hσb1 : (if b then Equiv.refl (Fin 2) else Equiv.swap 0 1) 1 = permBlock π 3 := by
          dsimp [b]
          rcases fin_two_cases (permBlock π 0) with h | h <;>
            rcases fin_two_cases (permBlock π 3) with h3 | h3 <;>
            simp [h, h3] at hb03 ⊢
        have hq0 : (threePermOfEmbed f 2).1 = 3 - (permPos π 0).1 - (permPos π 1).1 :=
          threePermOfEmbed_two f
        have hq1 : (threePermOfEmbed g 2).1 = 3 - (permPos π 3).1 - (permPos π 4).1 :=
          threePermOfEmbed_two g
        have hne_pair : ∀ x y : Fin 6, x ≠ y →
            (permBlock π x, permPos π x) ≠ (permBlock π y, permPos π y) := fun x y hxy h ↦
          hxy (by rw [← permVertex_permBlock_permPos π x, ← permVertex_permBlock_permPos π y,
            (Prod.mk.inj h).1, (Prod.mk.inj h).2])
        have hp01 : permPos π 0 ≠ permPos π 1 :=
          permPos_ne_of_permBlock_eq π (by decide) hb01
        have hp34 : permPos π 3 ≠ permPos π 4 :=
          permPos_ne_of_permBlock_eq π (by decide) hb34
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases u with ⟨u, hu⟩
        interval_cases u
        · have hu0 : (⟨0, hu⟩ : Fin 6) = 0 := rfl
          rw [hu0]
          have c0 : (cycleBlockEquiv 2 3).symm 0 = (0, 0) := by decide
          have s0 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
              else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 0) = (0, 0) := by
            split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
          rw [c0, s0]
          simp [blockSigmaPerm, hσb0, f]
        · have hu1 : (⟨1, hu⟩ : Fin 6) = 1 := rfl
          rw [hu1]
          have c1 : (cycleBlockEquiv 2 3).symm 1 = (0, 1) := by decide
          have s1 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
              else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 1) = (0, 1) := by
            split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
          rw [c1, s1]
          simp [blockSigmaPerm, hσb0, hb01, f]
        · have hu2 : (⟨2, hu⟩ : Fin 6) = 2 := rfl
          rw [hu2]
          have c2 : (cycleBlockEquiv 2 3).symm 2 = (0, 2) := by decide
          rw [c2]
          by_cases hk2 : permBlock π 2 = permBlock π 0
          · have hk0 : k = 0 := ite_eq_left hk2
            rw [ite_eq_left hk0, Equiv.refl_apply]
            simp only [blockSigmaPerm, Equiv.coe_fn_mk, ↓reduceIte, hσb0]
            have h20 : permPos π 0 ≠ permPos π 2 := fun e ↦
              hne_pair 0 2 (by decide) (Prod.ext hk2.symm e)
            have h21 : permPos π 1 ≠ permPos π 2 := fun e ↦
              hne_pair 1 2 (by decide) (Prod.ext (hb01.symm.trans hk2.symm) e)
            exact Prod.ext hk2.symm (Fin.ext (hq0.trans (congrArg Fin.val
              (fin3_compl_eq hp01 h20 h21))))
          · have hk1 : k = 1 := ite_eq_right hk2
            have hk_ne : k ≠ 0 := by rw [hk1]; exact h10
            have hk23 : permBlock π 3 = permBlock π 2 :=
              fin2_eq_of_ne (x := permBlock π 0) hb03 (Ne.symm hk2)
            rw [ite_eq_right hk_ne, Equiv.swap_apply_left]
            simp only [blockSigmaPerm, Equiv.coe_fn_mk, hσb1]
            rw [ite_eq_right h10]
            have h23 : permPos π 3 ≠ permPos π 2 := fun e ↦
              hne_pair 3 2 (by decide) (Prod.ext hk23 e)
            have h24 : permPos π 4 ≠ permPos π 2 := fun e ↦
              hne_pair 4 2 (by decide) (Prod.ext (hb34.symm.trans hk23) e)
            exact Prod.ext hk23 (Fin.ext (hq1.trans (congrArg Fin.val
              (fin3_compl_eq hp34 h23 h24))))
        · have hu3 : (⟨3, hu⟩ : Fin 6) = 3 := rfl
          rw [hu3]
          have c3 : (cycleBlockEquiv 2 3).symm 3 = (1, 0) := by decide
          have s3 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
              else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (1, 0) = (1, 0) := by
            split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
          rw [c3, s3]
          simp [blockSigmaPerm, hσb1, g]
        · have hu4 : (⟨4, hu⟩ : Fin 6) = 4 := rfl
          rw [hu4]
          have c4 : (cycleBlockEquiv 2 3).symm 4 = (1, 1) := by decide
          have s4 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
              else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (1, 1) = (1, 1) := by
            split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
          rw [c4, s4]
          simp [blockSigmaPerm, hσb1, hb34, g]
        · have hu5 : (⟨5, hu⟩ : Fin 6) = 5 := rfl
          rw [hu5]
          have c5 : (cycleBlockEquiv 2 3).symm 5 = (1, 2) := by decide
          rw [c5]
          by_cases hk2 : permBlock π 2 = permBlock π 0
          · have hk0 : k = 0 := ite_eq_left hk2
            have h50 : permBlock π 0 ≠ permBlock π 5 := by
              intro h05
              have h20 : permPos π 0 ≠ permPos π 2 := fun e ↦
                hne_pair 0 2 (by decide) (Prod.ext hk2.symm e)
              have h21 : permPos π 1 ≠ permPos π 2 := fun e ↦
                hne_pair 1 2 (by decide) (Prod.ext (hb01.symm.trans hk2.symm) e)
              have h50' : permPos π 0 ≠ permPos π 5 := fun e ↦
                hne_pair 0 5 (by decide) (Prod.ext h05 e)
              have h51' : permPos π 1 ≠ permPos π 5 := fun e ↦
                hne_pair 1 5 (by decide) (Prod.ext (hb01.symm.trans h05) e)
              have e25 : permPos π 2 = permPos π 5 :=
                (fin3_compl_eq hp01 h20 h21).symm.trans (fin3_compl_eq hp01 h50' h51')
              exact hne_pair 2 5 (by decide) (Prod.ext (hk2.trans h05) e25)
            have hk53 : permBlock π 3 = permBlock π 5 :=
              fin2_eq_of_ne (x := permBlock π 0) hb03 h50
            rw [ite_eq_left hk0, Equiv.refl_apply]
            simp only [blockSigmaPerm, Equiv.coe_fn_mk, hσb1]
            rw [ite_eq_right h10]
            have h53 : permPos π 3 ≠ permPos π 5 := fun e ↦
              hne_pair 3 5 (by decide) (Prod.ext hk53 e)
            have h54 : permPos π 4 ≠ permPos π 5 := fun e ↦
              hne_pair 4 5 (by decide) (Prod.ext (hb34.symm.trans hk53) e)
            exact Prod.ext hk53 (Fin.ext (hq1.trans (congrArg Fin.val
              (fin3_compl_eq hp34 h53 h54))))
          · have hk1 : k = 1 := ite_eq_right hk2
            have hk_ne : k ≠ 0 := by rw [hk1]; exact h10
            have hk23 : permBlock π 3 = permBlock π 2 :=
              fin2_eq_of_ne (x := permBlock π 0) hb03 (Ne.symm hk2)
            have h53 : permBlock π 3 ≠ permBlock π 5 := by
              intro h35
              have h23 : permPos π 3 ≠ permPos π 2 := fun e ↦
                hne_pair 3 2 (by decide) (Prod.ext hk23 e)
              have h24 : permPos π 4 ≠ permPos π 2 := fun e ↦
                hne_pair 4 2 (by decide) (Prod.ext (hb34.symm.trans hk23) e)
              have h53' : permPos π 3 ≠ permPos π 5 := fun e ↦
                hne_pair 3 5 (by decide) (Prod.ext h35 e)
              have h54' : permPos π 4 ≠ permPos π 5 := fun e ↦
                hne_pair 4 5 (by decide) (Prod.ext (hb34.symm.trans h35) e)
              have e25 : permPos π 2 = permPos π 5 :=
                (fin3_compl_eq hp34 h23 h24).symm.trans (fin3_compl_eq hp34 h53' h54')
              exact hne_pair 2 5 (by decide) (Prod.ext (hk23.symm.trans h35) e25)
            have hk50 : permBlock π 0 = permBlock π 5 :=
              fin2_eq_of_ne (x := permBlock π 3) hb03.symm h53
            rw [ite_eq_right hk_ne, Equiv.swap_apply_right]
            simp only [blockSigmaPerm, Equiv.coe_fn_mk, ↓reduceIte, hσb0]
            have h50 : permPos π 0 ≠ permPos π 5 := fun e ↦
              hne_pair 0 5 (by decide) (Prod.ext hk50 e)
            have h51 : permPos π 1 ≠ permPos π 5 := fun e ↦
              hne_pair 1 5 (by decide) (Prod.ext (hb01.symm.trans hk50) e)
            exact Prod.ext hk50 (Fin.ext (hq0.trans (congrArg Fin.val
              (fin3_compl_eq hp01 h50 h51))))
      right_inv := fun ⟨b, k, f, g⟩ ↦ by
        let π := invPermOfData b k f g
        have hbp : ∀ u : Fin 6,
            (permBlock π u, permPos π u) =
              (blockSigmaPerm (if b then Equiv.refl _ else Equiv.swap 0 1) f g)
                ((if k = 0 then Equiv.refl _ else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2))
                  ((cycleBlockEquiv 2 3).symm u)) := fun u ↦ by
          change (cycleBlockEquiv 2 3).symm (π.symm u) =
            (blockSigmaPerm (if b then Equiv.refl _ else Equiv.swap 0 1) f g)
              ((if k = 0 then Equiv.refl _ else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2))
                ((cycleBlockEquiv 2 3).symm u))
          simp [π, invPermOfData, Equiv.trans_apply]
        have h0 := hbp 0
        have h1 := hbp 1
        have h2 := hbp 2
        have h3 := hbp 3
        have h4 := hbp 4
        have c0 : (cycleBlockEquiv 2 3).symm 0 = (0, 0) := by decide
        have c1 : (cycleBlockEquiv 2 3).symm 1 = (0, 1) := by decide
        have c2 : (cycleBlockEquiv 2 3).symm 2 = (0, 2) := by decide
        have c3 : (cycleBlockEquiv 2 3).symm 3 = (1, 0) := by decide
        have c4 : (cycleBlockEquiv 2 3).symm 4 = (1, 1) := by decide
        rw [c0] at h0; rw [c1] at h1; rw [c2] at h2; rw [c3] at h3; rw [c4] at h4
        have s0 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
            else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 0) = (0, 0) := by
          split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
        have s1 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
            else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 1) = (0, 1) := by
          split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
        have s3 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
            else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (1, 0) = (1, 0) := by
          split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
        have s4 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
            else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (1, 1) = (1, 1) := by
          split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
        rw [s0] at h0; rw [s1] at h1; rw [s3] at h3; rw [s4] at h4
        simp only [blockSigmaPerm, Equiv.coe_fn_mk, ↓reduceIte, threePermOfEmbed_zero,
          threePermOfEmbed_one, Prod.mk.injEq] at h0 h1 h3 h4
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [ite_eq_right h10] at h3 h4
        have hb_eq : decide (permBlock π 0 = 0) = b := by
          rw [h0.1]
          cases b <;> decide
        have hk_eq : (if permBlock π 2 = permBlock π 0 then (0 : Fin 2) else 1) = k := by
          rw [h0.1]
          rcases fin_two_cases k with hk0 | hk1
          · have s2 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
                else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 2) = (0, 2) := by
              rw [ite_eq_left hk0, Equiv.refl_apply]
            rw [s2] at h2
            simp only [blockSigmaPerm, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
            rw [h2.1, hk0]
            simp
          · have s2 : (if k = 0 then Equiv.refl (Fin 2 × Fin 3)
                else Equiv.swap ((0 : Fin 2), (2 : Fin 3)) (1, 2)) (0, 2) = (1, 2) := by
              rw [ite_eq_right (by rw [hk1]; exact h10), Equiv.swap_apply_left]
            rw [s2] at h2
            simp only [blockSigmaPerm, Equiv.coe_fn_mk, Prod.mk.injEq] at h2
            rw [h2.1]
            have hne01 : (if b then Equiv.refl (Fin 2) else Equiv.swap 0 1) 1 ≠
                (if b then Equiv.refl (Fin 2) else Equiv.swap 0 1) 0 := by
              cases b <;> decide
            rw [ite_eq_right hne01, hk1]
        have hf_eq : (⟨![permPos π 0, permPos π 1], hinj01 ⟨π, hvalid b k f g⟩⟩ :
            Fin 2 ↪ Fin 3) = f := by
          ext i
          rcases fin_two_cases i with rfl | rfl
          · exact congrArg Fin.val h0.2
          · exact congrArg Fin.val h1.2
        have hg_eq : (⟨![permPos π 3, permPos π 4], hinj34 ⟨π, hvalid b k f g⟩⟩ :
            Fin 2 ↪ Fin 3) = g := by
          ext i
          rcases fin_two_cases i with rfl | rfl
          · exact congrArg Fin.val h3.2
          · exact congrArg Fin.val h4.2
        ext1
        · exact hb_eq
        · ext1
          · exact hk_eq
          · ext1
            · exact hf_eq
            · exact hg_eq }
  rw [← Fintype.card_subtype, Fintype.card_congr Φ]
  simp [Fintype.card_embedding_eq, Nat.descFactorial]

private lemma counterexample_appearsIn_eq :
    (Finset.univ.val.map fun j : Fin 4 ↦
      (permVertex (1 : Equiv.Perm (Fin (2 * 3))) ((![0, 0, 1, 1] : ExpIndex 2 4) j)
          ((![0, 1, 0, 1] : Fin 4 → Fin 3) j),
        permVertex (1 : Equiv.Perm (Fin (2 * 3))) ((![0, 0, 1, 1] : ExpIndex 2 4) j)
          ((![0, 1, 0, 1] : Fin 4 → Fin 3) (finNext j)))) =
      {(0, 1), (1, 0), (3, 4), (4, 3)} := by
  decide

private lemma counterexample_numSubcycles_of_edges {T r k : ℕ}
    (hT : T = 2) (hr : r = 3) (hk : k = 4) (V : CycleFactor (T * r) k)
    (hV : V.edges.map (fun e ↦ (e.1.1, e.2.1)) = {(0, 1), (1, 0), (3, 4), (4, 3)}) :
    V.numSubcycles = 2 := by
  subst hT hr hk
  have hinj : Function.Injective (fun e : Fin (2 * 3) × Fin (2 * 3) ↦ (e.1.1, e.2.1)) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    exact Prod.ext (Fin.ext (Prod.mk.inj hab).1) (Fin.ext (Prod.mk.inj hab).2)
  have hV' : V = counterexampleCycleFactor :=
    CycleFactor.ext (Multiset.map_injective hinj hV)
  rw [hV']
  exact counterexample_numSubcycles

private lemma counterexample_permCard_eq {T r k : ℕ}
    (V : CycleFactor (T * r) k) (Γ : ExpFactorData T r k)
    (hT : T = 2) (hr : r = 3) (hk : k = 4)
    (hV : V.edges.map (fun e ↦ (e.1.1, e.2.1)) = {(0, 1), (1, 0), (3, 4), (4, 3)})
    (hΓ : ∀ i : Fin k, (Γ.index i).1 = if i.1 < 2 then 0 else 1) :
    (Finset.univ.filter (AppearsInForPerm V Γ)).card = 144 := by
  subst hT hr hk
  have hinj : Function.Injective (fun e : Fin (2 * 3) × Fin (2 * 3) ↦ (e.1.1, e.2.1)) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    exact Prod.ext (Fin.ext (Prod.mk.inj hab).1) (Fin.ext (Prod.mk.inj hab).2)
  have hV' : V = counterexampleCycleFactor :=
    CycleFactor.ext (Multiset.map_injective hinj hV)
  have hΓ' : Γ = counterexampleExpFactorData := by
    ext i
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp [hΓ, counterexampleExpFactorData]
  subst hV' hΓ'
  rw [← card_filter_counterexamplePermPred]
  refine Finset.card_bij (fun π _ ↦ π)
    (fun π hπ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact counterexamplePermPred_of_appearsInForPerm π hπ)
    (fun _ _ _ _ h ↦ h)
    (fun π hπ ↦ ⟨π, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact appearsInForPerm_of_counterexamplePermPred π hπ, rfl⟩)

/-- Explicit counterexample to the un-repaired cycle occurrence probability bound:
for $T = 2, r = 3, k = 4$ ($m = T r = 6$), $\ell = (0, 0, 1, 1)$, and
$V = (0, 1)(1, 0)(3, 4)(4, 3)$, we have $V \in B(\Gamma)$, $n(\Gamma) = 2 < 4 = n(V)$,
$d(V) = 2$ maximal connected subcycles, printed bound $\frac{3}{20}$, and exact occurrence
probability
$\mathbb{P}_\pi[V \in B(\Gamma, \pi)] = \frac{144}{720} = \frac{1}{5} > \frac{3}{20}$. -/
theorem lemma_bound_prob_cycle_counterexample :
    let T : ℕ := 2
    let r : ℕ := 3
    let k : ℕ := 4
    let ℓ : ExpIndex T k := ![0, 0, 1, 1]
    let Γ : ExpFactorData T r k := ⟨ℓ⟩
    let V : CycleFactor (T * r) k :=
      { edges := {(0, 1), (1, 0), (3, 4), (4, 3)}
        card_eq := by simp; rfl
        balanced := fun x ↦ by
          dsimp only [T, r] at x ⊢
          simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
            Fin.ext_iff]
          rcases x with ⟨x, hx⟩
          interval_cases x <;> simp }
    AppearsIn V Γ ∧
      Γ.numDistinct < V.numDistinct ∧
      V.numSubcycles = 2 ∧
      ((Γ.numDistinct ! * Nat.stirlingSecond V.numSubcycles Γ.numDistinct : ℕ) : ℝ) *
        (r : ℝ) ^ (V.numDistinct - Γ.numDistinct + 1) /
        ((Nat.choose (T * r) V.numDistinct : ℝ) * ((V.numDistinct !) : ℝ)) = 3 / 20 ∧
      permProb (AppearsInForPerm V Γ) = 1 / 5 ∧
      ((Γ.numDistinct ! * Nat.stirlingSecond V.numSubcycles Γ.numDistinct : ℕ) : ℝ) *
        (r : ℝ) ^ (V.numDistinct - Γ.numDistinct + 1) /
        ((Nat.choose (T * r) V.numDistinct : ℝ) * ((V.numDistinct !) : ℝ)) <
        permProb (AppearsInForPerm V Γ) := by
  intro T r k ℓ Γ V
  have hsub : V.numSubcycles = 2 :=
    counterexample_numSubcycles_of_edges rfl rfl rfl V rfl
  have hGn : Γ.numDistinct = 2 := by
    dsimp only [T, r, k, ℓ, Γ]
    exact (by decide : (⟨![0, 0, 1, 1]⟩ : ExpFactorData 2 3 4).numDistinct = 2)
  have hVn : V.numDistinct = 4 := by
    dsimp only [T, r, k, V]
    exact (by decide : counterexampleCycleFactor.numDistinct = 4)
  have hlt : Γ.numDistinct < V.numDistinct := by omega
  have hrhs : ((Γ.numDistinct ! * Nat.stirlingSecond V.numSubcycles Γ.numDistinct : ℕ) : ℝ) *
      (r : ℝ) ^ (V.numDistinct - Γ.numDistinct + 1) /
      ((Nat.choose (T * r) V.numDistinct : ℝ) * ((V.numDistinct !) : ℝ)) = 3 / 20 := by
    rw [hsub, hGn, hVn]
    norm_num [Nat.stirlingSecond, Nat.choose]
  have hprob : permProb (AppearsInForPerm V Γ) = 1 / 5 := by
    rw [permProb_def, counterexample_permCard_eq V Γ rfl rfl rfl rfl
      (fun i ↦ by rcases i with ⟨i, hi⟩; interval_cases i <;> rfl)]
    dsimp only [T, r]
    norm_num [Fintype.card_perm, Nat.factorial]
  refine ⟨?_, hlt, hsub, hrhs, hprob, ?_⟩
  · rw [appearsIn_iff_exists_perm]
    refine ⟨1, ?_⟩
    change V ∈ appearingFactors T r k Γ.index 1
    rw [mem_appearingFactors_iff]
    refine ⟨![0, 1, 0, 1], ?_⟩
    exact counterexample_appearsIn_eq
  · rw [hrhs, hprob]
    norm_num

end CycleOccurrenceProbabilityErratum

end Papers.arxiv_2412_12413
