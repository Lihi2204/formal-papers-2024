module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Veličković, Christos
   Perivolaropoulos, Federico Barbero, Razvan Pascanu, "Softmax is not Enough (for Sharp Size
   Generalisation)", arXiv:2410.01104 (v1), https://arxiv.org/abs/2410.01104v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.GibbsMeasuresAs.Thermodynamics
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Attention Logit-Spread Weight Bounds and Boltzmann Entropy Monotonicity

This module formalizes the singular-value logit-spread bound and the thermodynamic entropy
analysis from Section 3 and Appendices D–E of Veličković, Perivolaropoulos, Barbero, and Pascanu,
*"Softmax is not Enough (for Sharp Size Generalisation)"* (`arXiv:2410.01104v1`), in Lean with
standard axioms:

1. **Singular-value bound on dot-product attention logit spread**: bounding Euclidean matrix-vector
   products by the largest singular value `Matrix.matrixSingularValue M 0`, bounding inner products
   $\langle \mathbf{Q}\mathbf{y}, \mathbf{K}\mathbf{x}_k \rangle$, deriving the logit spread bound
   $\delta \le 2 \sigma_{\max}^{(Q)} \sigma_{\max}^{(K)} \|\mathbf{y}\| \max_i \|\mathbf{x}_i\|$,
   and constructing an explicit tight $2 \times 2$ witness attaining equality with $\delta = 12$.
2. **Thermodynamic derivatives and monotonicity of Boltzmann entropy**: defining the Boltzmann
   partition function $Z(\beta)$, probability weights $p_i(\beta)$, and Shannon entropy $H(\beta)$,
   establishing the first and second derivatives of $\log Z(\beta)$ (minus expected energy and
   nonnegative energy variance), proving $dH/d\beta = -\beta\,\mathrm{Var}(e)$, bridging $H(\beta)$
   to Kullback–Leibler divergence against the normalized counting measure, proving monotonicity on
   $[0, \infty)$, $(-\infty, 0]$, same-sign pairs $\beta_1 \beta_2 \ge 0$, and spectrum-inversion
   symmetric spectra (automatic for $n \le 2$), and proving the zero-temperature ground-state
   degeneracy limit $\lim_{\beta \to \infty} H(\beta) = \log |\{i : e_i = \min_j e_j\}|$.
3. **Asymmetric-spectrum counterexample**: proving that for $n = 3$ and $\mathbf{e} = (0, 0, 1)$,
   $H(-10) < H(10)$ despite $|-10| \le |10|$.

## Main declarations

- `Papers.arxiv_2410_01104.norm_toLp_mulVec_le_matrixSingularValue_zero`,
  `Papers.arxiv_2410_01104.abs_inner_mulVec_le`,
  `Papers.arxiv_2410_01104.logitSpread_dotProduct_le`,
  `Papers.arxiv_2410_01104.exists_logitSpread_dotProduct_eq`: Euclidean operator-norm singular
  value bound, dot-product attention logit spread inequality, and tight equality witness.
- `Papers.arxiv_2410_01104.boltzmannPartition`,
  `Papers.arxiv_2410_01104.boltzmannPartition_def`,
  `Papers.arxiv_2410_01104.boltzmannPartition_pos`,
  `Papers.arxiv_2410_01104.boltzmannProb`,
  `Papers.arxiv_2410_01104.boltzmannProb_def`,
  `Papers.arxiv_2410_01104.boltzmannProb_apply`,
  `Papers.arxiv_2410_01104.boltzmannProb_nonneg`,
  `Papers.arxiv_2410_01104.boltzmannProb_pos`,
  `Papers.arxiv_2410_01104.sum_boltzmannProb`,
  `Papers.arxiv_2410_01104.boltzmannEntropy`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_def`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_nonneg`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_le_log`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_zero`: Boltzmann partition function, softmax weights,
  and Shannon entropy bounds.
- `Papers.arxiv_2410_01104.hasDerivAt_log_boltzmannPartition`,
  `Papers.arxiv_2410_01104.boltzmannVariance_nonneg`,
  `Papers.arxiv_2410_01104.hasDerivAt_neg_expected_energy`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_eq_log_partition_add`,
  `Papers.arxiv_2410_01104.hasDerivAt_boltzmannEntropy`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_eq_klDiv_count`: thermodynamic derivative identities
  and relative-entropy bridge to `MeasureTheory.toReal_klDiv_gibbsMeasure_self`.
- `Papers.arxiv_2410_01104.boltzmannEntropy_antitoneOn_nonneg`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_monotoneOn_nonpos`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_le_of_mul_nonneg`,
  `Papers.arxiv_2410_01104.exists_perm_sub_of_le_two`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_le_of_neg_equiv`,
  `Papers.arxiv_2410_01104.boltzmannEntropy_neg_eq`,
  `Papers.arxiv_2410_01104.tendsto_boltzmannEntropy_atTop`,
  `Papers.arxiv_2410_01104.tendsto_boltzmannEntropy_atTop_zero_of_unique_min`,
  `Papers.arxiv_2410_01104.tendsto_boltzmannEntropy_atBot`,
  `Papers.arxiv_2410_01104.tendsto_boltzmannEntropy_atBot_zero_of_unique_max`: monotonicity
  regimes, spectrum-inversion symmetry, and zero-temperature extremal entropy limits as
  `β → ±∞`.
- `Papers.arxiv_2410_01104.exists_boltzmannEntropy_lt_of_abs_le`: counterexample showing that
  monotonicity in $|\beta|$ fails across opposite signs for asymmetric $n = 3$ spectra.

## Source correspondence

- Section 3 and Appendix D:
  `norm_toLp_mulVec_le_matrixSingularValue_zero`, `abs_inner_mulVec_le`,
  `logitSpread_dotProduct_le`, `exists_logitSpread_dotProduct_eq`.
- Section 3 and Appendix E:
  `boltzmannPartition`, `boltzmannProb`, `boltzmannEntropy`,
  `hasDerivAt_log_boltzmannPartition`, `boltzmannVariance_nonneg`,
  `hasDerivAt_neg_expected_energy`, `boltzmannEntropy_eq_log_partition_add`,
  `hasDerivAt_boltzmannEntropy`, `boltzmannEntropy_eq_klDiv_count`,
  `boltzmannEntropy_antitoneOn_nonneg`, `boltzmannEntropy_monotoneOn_nonpos`,
  `boltzmannEntropy_le_of_mul_nonneg`, `boltzmannEntropy_le_of_neg_equiv`,
  `boltzmannEntropy_neg_eq`, `tendsto_boltzmannEntropy_atTop`,
  `tendsto_boltzmannEntropy_atTop_zero_of_unique_min`,
  `tendsto_boltzmannEntropy_atBot`,
  `tendsto_boltzmannEntropy_atBot_zero_of_unique_max`,
  `exists_boltzmannEntropy_lt_of_abs_le`.

## Formalization Notes

- In `arXiv:2410.01104v1` (Section 3, and Appendix E), the derivative formula $dH/d\beta =
  -\beta\,\mathrm{Var}(e)$ establishes
  that $H(\beta)$ is antitone on $[0, \infty)$ (`boltzmannEntropy_antitoneOn_nonneg`) and
  monotone on $(-\infty, 0]$ (`boltzmannEntropy_monotoneOn_nonpos`), hence antitone in $|\beta|$
  within each sign class ($\beta_1 \beta_2 \ge 0$, `boltzmannEntropy_le_of_mul_nonneg`) and
  globally whenever the energy spectrum admits an affine involution $e_{\sigma(i)} = c - e_i$
  (`boltzmannEntropy_le_of_neg_equiv`, automatic for $n \le 2$). However, the unqualified claim
  that $H(\beta)$ decreases monotonically as $|\beta|$ increases across arbitrary $\beta \in
  \mathbb{R}$ does not hold when comparing opposite signs on asymmetric spectra: for $n = 3$ and
  $\mathbf{e} = (0, 0, 1)$, $H(\beta) \to \log 2$ as $\beta \to +\infty$ whereas
  $H(\beta) \to 0$ as $\beta \to -\infty$, giving $H(-10) < H(10)$ despite $|-10| \le |10|$
  (`exists_boltzmannEntropy_lt_of_abs_le`).
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2410_01104

/-! ### 1. Singular-Value Logit-Spread Bound -/

section LogitSpread

/-- The Euclidean norm of `Q *ᵥ x` is bounded above by the largest singular value
`Q.matrixSingularValue 0` times `‖x‖`. -/
theorem norm_toLp_mulVec_le_matrixSingularValue_zero {m' m : ℕ}
    (Q : Matrix (Fin m') (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (Q.mulVec x.ofLp)‖ ≤ Q.matrixSingularValue 0 * ‖x‖ := by
  rw [Matrix.matrixSingularValue_zero_eq_l2_opNorm]
  exact (Matrix.toEuclideanLin Q).toContinuousLinearMap.le_opNorm x

/-- The absolute inner product `|⟪Q *ᵥ y, K *ᵥ x⟫_ℝ|` is at most
`Q.matrixSingularValue 0 * K.matrixSingularValue 0 * ‖y‖ * ‖x‖`. -/
theorem abs_inner_mulVec_le {m' m : ℕ}
    (Q K : Matrix (Fin m') (Fin m) ℝ) (y x : EuclideanSpace ℝ (Fin m)) :
    |@inner ℝ _ _ (WithLp.toLp 2 (Q.mulVec y.ofLp)) (WithLp.toLp 2 (K.mulVec x.ofLp))| ≤
      Q.matrixSingularValue 0 * K.matrixSingularValue 0 * ‖y‖ * ‖x‖ := by
  have hcs :
      |@inner ℝ _ _ (WithLp.toLp 2 (Q.mulVec y.ofLp)) (WithLp.toLp 2 (K.mulVec x.ofLp))| ≤
        ‖WithLp.toLp 2 (Q.mulVec y.ofLp)‖ * ‖WithLp.toLp 2 (K.mulVec x.ofLp)‖ :=
    abs_real_inner_le_norm _ _
  have hmul :
      ‖WithLp.toLp 2 (Q.mulVec y.ofLp)‖ * ‖WithLp.toLp 2 (K.mulVec x.ofLp)‖ ≤
        (Q.matrixSingularValue 0 * ‖y‖) * (K.matrixSingularValue 0 * ‖x‖) :=
    mul_le_mul (norm_toLp_mulVec_le_matrixSingularValue_zero Q y)
      (norm_toLp_mulVec_le_matrixSingularValue_zero K x) (norm_nonneg _)
      (mul_nonneg (Matrix.matrixSingularValue_nonneg Q 0) (norm_nonneg y))
  exact hcs.trans (hmul.trans_eq (by ring))

/-- **Dot-product attention logit-spread bound**: for `n > 0` keys `x : Fin n → EuclideanSpace ℝ
(Fin m)`, query `y : EuclideanSpace ℝ (Fin m)`, and parameter matrices `Q, K`, the logit spread
`max_i e_i - min_j e_j` of `e_k = ⟪Q y, K x_k⟫` is bounded above by
`2 * Q.matrixSingularValue 0 * K.matrixSingularValue 0 * ‖y‖ * max_i ‖x_i‖`. -/
theorem logitSpread_dotProduct_le {n m' m : ℕ} (hn : 0 < n)
    (Q K : Matrix (Fin m') (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : Fin n → EuclideanSpace ℝ (Fin m)) :
    let e : Fin n → ℝ := fun k ↦
      @inner ℝ _ _ (WithLp.toLp 2 (Q.mulVec y.ofLp)) (WithLp.toLp 2 (K.mulVec (x k).ofLp))
    let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hnne e - Finset.univ.inf' hnne e ≤
      2 * Q.matrixSingularValue 0 * K.matrixSingularValue 0 * ‖y‖ *
        Finset.univ.sup' hnne (fun i ↦ ‖x i‖) := by
  intro e hnne
  set M : ℝ :=
    Q.matrixSingularValue 0 * K.matrixSingularValue 0 * ‖y‖ *
      Finset.univ.sup' hnne (fun i ↦ ‖x i‖)
  have hk_bound : ∀ k : Fin n, -M ≤ e k ∧ e k ≤ M := fun k ↦ by
    refine abs_le.mp ((abs_inner_mulVec_le Q K y (x k)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun i ↦ ‖x i‖) (Finset.mem_univ k))
      (mul_nonneg
        (mul_nonneg (Matrix.matrixSingularValue_nonneg Q 0)
          (Matrix.matrixSingularValue_nonneg K 0))
        (norm_nonneg y))
  have hsup : Finset.univ.sup' hnne e ≤ M :=
    Finset.sup'_le hnne e fun k _ ↦ (hk_bound k).2
  have hinf : -M ≤ Finset.univ.inf' hnne e :=
    Finset.le_inf' hnne e fun k _ ↦ (hk_bound k).1
  linarith

private lemma matrixSingularValue_zero_diagonal_two (a b : ℝ) (ha : 0 ≤ a) (hba : |b| ≤ a) :
    (Matrix.diagonal ![a, b]).matrixSingularValue 0 = a := by
  rw [Matrix.matrixSingularValue_zero_eq_l2_opNorm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ ha fun v ↦ ?_
    have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal ![a, b])).toContinuousLinearMap v‖ ^ 2 ≤
        (a * ‖v‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs, mul_pow]
      have hb_sq : b ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs b, ← sq_abs a, abs_of_nonneg ha]
        exact pow_le_pow_left₀ (abs_nonneg b) hba 2
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg v))).mp hsq
  · have hv1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp
    have hle :=
      (Matrix.toEuclideanLin (Matrix.diagonal ![a, b])).toContinuousLinearMap.le_opNorm
        (EuclideanSpace.single 0 (1 : ℝ))
    rw [hv1, mul_one] at hle
    have hnorm :
        ‖(Matrix.toEuclideanLin (Matrix.diagonal ![a, b])).toContinuousLinearMap
          (EuclideanSpace.single 0 (1 : ℝ))‖ = a := by
      have hsq :
          ‖(Matrix.toEuclideanLin (Matrix.diagonal ![a, b])).toContinuousLinearMap
            (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 = a ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      exact (sq_eq_sq₀ (norm_nonneg _) ha).mp hsq
    rwa [hnorm] at hle

/-- **Sharpness witness for the logit-spread bound**: for `m = 2`, `m' = 2`, and `n = 2`, explicit
diagonal weight matrices with nonzero singular values `2` and `3`, a unit query vector, and unit key
vectors attain equality in `logitSpread_dotProduct_le` with logit spread `δ = 12`. -/
theorem exists_logitSpread_dotProduct_eq :
    ∃ (Q K : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let e : Fin 2 → ℝ := fun k ↦
        @inner ℝ _ _ (WithLp.toLp 2 (Q.mulVec y.ofLp))
          (WithLp.toLp 2 (K.mulVec (x k).ofLp))
      let hnne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
      Q.matrixSingularValue 0 = 2 ∧ K.matrixSingularValue 0 = 3 ∧
        Finset.univ.sup' hnne e - Finset.univ.inf' hnne e = 12 ∧
        Finset.univ.sup' hnne e - Finset.univ.inf' hnne e =
          2 * Q.matrixSingularValue 0 * K.matrixSingularValue 0 * ‖y‖ *
            Finset.univ.sup' hnne (fun i ↦ ‖x i‖) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (-1 : ℝ)]
  refine ⟨Q, K, y, x, ?_⟩
  intro e hnne
  have hQ : Q.matrixSingularValue 0 = 2 :=
    matrixSingularValue_zero_diagonal_two 2 1 (by norm_num) (by norm_num)
  have hK : K.matrixSingularValue 0 = 3 :=
    matrixSingularValue_zero_diagonal_two 3 1 (by norm_num) (by norm_num)
  have he0 : e 0 = 6 := by
    simp [e, Q, K, y, x, PiLp.inner_apply, Matrix.mulVec_diagonal]
    norm_num
  have he1 : e 1 = -6 := by
    simp [e, Q, K, y, x, PiLp.inner_apply, Matrix.mulVec_diagonal]
    norm_num
  have hsup_e : Finset.univ.sup' hnne e = 6 := by
    refine le_antisymm (Finset.sup'_le hnne e fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [he0, he1]
    · simp [he0]
  have hinf_e : Finset.univ.inf' hnne e = -6 := by
    refine le_antisymm ?_ (Finset.le_inf' hnne e fun i _ ↦ ?_)
    · simp [he1]
    · fin_cases i <;> simp [he0, he1]
  have hy : ‖y‖ = 1 := by simp [y]
  have hx0 : ‖x 0‖ = 1 := by simp [x]
  have hx1 : ‖x 1‖ = 1 := by simp [x]
  have hsup_x : Finset.univ.sup' hnne (fun i ↦ ‖x i‖) = 1 := by
    refine le_antisymm (Finset.sup'_le hnne _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [hx0, hx1]
    · simp [hx0]
  refine ⟨hQ, hK, by linarith, ?_⟩
  rw [hsup_e, hinf_e, hQ, hK, hy, hsup_x]
  norm_num

end LogitSpread

/-! ### 2. Boltzmann Entropy and Thermodynamic Derivatives -/

section BoltzmannThermodynamics

/-- Partition function $Z(\beta) = \sum_{i} \exp(-\beta e_i)$ for logits `e : Fin n → ℝ` at
inverse temperature `β : ℝ`. -/
noncomputable def boltzmannPartition {n : ℕ} (β : ℝ) (e : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-(β * e i))

/-- Definitional expansion of `boltzmannPartition`. -/
lemma boltzmannPartition_def {n : ℕ} (β : ℝ) (e : Fin n → ℝ) :
    boltzmannPartition β e = ∑ i : Fin n, Real.exp (-(β * e i)) :=
  rfl

/-- For `n > 0`, the Boltzmann partition function `boltzmannPartition β e` is strictly positive. -/
theorem boltzmannPartition_pos {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    0 < boltzmannPartition β e :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (-(β * e i))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Boltzmann probability weights $p_i(\beta) = \exp(-\beta e_i) / Z(\beta)$ defined via
`Finset.softmax`. -/
noncomputable def boltzmannProb {n : ℕ} (β : ℝ) (e : Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.softmax (fun k ↦ -(β * e k)) i

/-- Function-level definitional expansion of `boltzmannProb`. -/
lemma boltzmannProb_def {n : ℕ} (β : ℝ) (e : Fin n → ℝ) :
    boltzmannProb β e = Finset.univ.softmax (fun k ↦ -(β * e k)) :=
  rfl

/-- Pointwise formula `boltzmannProb β e i = Real.exp (-(β * e i)) / boltzmannPartition β e`. -/
@[simp, grind =]
theorem boltzmannProb_apply {n : ℕ} (β : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    boltzmannProb β e i = Real.exp (-(β * e i)) / boltzmannPartition β e :=
  rfl

/-- Every Boltzmann weight `boltzmannProb β e i` is nonnegative. -/
theorem boltzmannProb_nonneg {n : ℕ} (β : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    0 ≤ boltzmannProb β e i :=
  Finset.univ.softmax_nonneg (fun k ↦ -(β * e k)) i

/-- For `n > 0`, every Boltzmann weight `boltzmannProb β e i` is strictly positive. -/
theorem boltzmannProb_pos {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    0 < boltzmannProb β e i :=
  Finset.univ.softmax_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ -(β * e k)) i

/-- For `n > 0`, the Boltzmann probability weights sum to `1`. -/
theorem sum_boltzmannProb {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    ∑ i : Fin n, boltzmannProb β e i = 1 :=
  Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun k ↦ -(β * e k))

private lemma isProbDist_boltzmannProb {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    ProbabilityTheory.IsProbDist (boltzmannProb β e) :=
  ⟨boltzmannProb_nonneg β e, sum_boltzmannProb hn β e⟩

/-- Shannon entropy $H(\beta) = -\sum_{i} p_i(\beta) \log p_i(\beta)$ of the Boltzmann
distribution at inverse temperature `β : ℝ`. -/
noncomputable def boltzmannEntropy {n : ℕ} (β : ℝ) (e : Fin n → ℝ) : ℝ :=
  InformationTheory.finiteShannonEntropy (boltzmannProb β e)

/-- Definitional expansion of `boltzmannEntropy`. -/
lemma boltzmannEntropy_def {n : ℕ} (β : ℝ) (e : Fin n → ℝ) :
    boltzmannEntropy β e = InformationTheory.finiteShannonEntropy (boltzmannProb β e) :=
  rfl

/-- Boltzmann Shannon entropy is always nonnegative. -/
theorem boltzmannEntropy_nonneg {n : ℕ} (β : ℝ) (e : Fin n → ℝ) :
    0 ≤ boltzmannEntropy β e := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [boltzmannEntropy_def, InformationTheory.finiteShannonEntropy_def]
  · exact InformationTheory.finiteShannonEntropy_nonneg (isProbDist_boltzmannProb hn β e)

/-- For `n > 0`, Boltzmann Shannon entropy is bounded above by `Real.log n`. -/
theorem boltzmannEntropy_le_log {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    boltzmannEntropy β e ≤ Real.log n := by
  rw [boltzmannEntropy_def]
  simpa only [Fintype.card_fin] using
    InformationTheory.finiteShannonEntropy_le_log_card (isProbDist_boltzmannProb hn β e)

/-- For `n > 0`, at inverse temperature `β = 0` (infinite temperature), Boltzmann Shannon entropy
equals `Real.log n`. -/
theorem boltzmannEntropy_zero {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    boltzmannEntropy 0 e = Real.log n := by
  rw [boltzmannEntropy_def,
    (InformationTheory.finiteShannonEntropy_eq_log_card_iff
      (isProbDist_boltzmannProb hn 0 e)).mpr,
    Fintype.card_fin]
  intro i
  rw [boltzmannProb_def]
  simpa [zero_mul, neg_zero] using
    Finset.softmax_const (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
      (0 : ℝ) i

private lemma hasDerivAt_exp_neg_mul (β a : ℝ) :
    HasDerivAt (fun b ↦ Real.exp (-(b * a))) (Real.exp (-(β * a)) * (-a)) β := by
  have hlin : HasDerivAt (fun b : ℝ ↦ (-a) * b) (-a) β := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id β).const_mul (-a)
  have hfn : (fun b : ℝ ↦ Real.exp (-(b * a))) = fun b ↦ Real.exp ((-a) * b) := by
    ext b
    ring_nf
  rw [hfn, show -(β * a) = (-a) * β by ring]
  exact hlin.exp

private lemma hasDerivAt_boltzmannPartition (β : ℝ) {n : ℕ} (e : Fin n → ℝ) :
    HasDerivAt (fun b ↦ boltzmannPartition b e)
      (∑ i : Fin n, Real.exp (-(β * e i)) * (-e i)) β := by
  simpa only [boltzmannPartition_def] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_exp_neg_mul β (e i)

/-- **First thermodynamic derivative**: for `n > 0`, the derivative of `β ↦ Real.log
(boltzmannPartition β e)` is minus the Boltzmann expected energy
`-∑ i : Fin n, e i * boltzmannProb β e i`. -/
theorem hasDerivAt_log_boltzmannPartition {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    HasDerivAt (fun b ↦ Real.log (boltzmannPartition b e))
      (-∑ i : Fin n, e i * boltzmannProb β e i) β := by
  have hZ : boltzmannPartition β e ≠ 0 := (boltzmannPartition_pos hn β e).ne'
  have hlog := (hasDerivAt_boltzmannPartition β e).log hZ
  have hval :
      (∑ i : Fin n, Real.exp (-(β * e i)) * (-e i)) / boltzmannPartition β e =
        -∑ i : Fin n, e i * boltzmannProb β e i := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [boltzmannProb_apply]
    ring
  rwa [hval] at hlog

/-- The Boltzmann variance `∑ i : Fin n, (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 *
boltzmannProb β e i` is nonnegative. -/
theorem boltzmannVariance_nonneg {n : ℕ} (β : ℝ) (e : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n,
      (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 * boltzmannProb β e i :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (boltzmannProb_nonneg β e i)

/-- **Second thermodynamic derivative (fluctuation–dissipation identity)**: for `n > 0`, the
derivative of `β ↦ -∑ i : Fin n, e i * boltzmannProb β e i` equals the Boltzmann variance
`∑ i : Fin n, (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 * boltzmannProb β e i`. -/
theorem hasDerivAt_neg_expected_energy {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    HasDerivAt (fun b ↦ -∑ i : Fin n, e i * boltzmannProb b e i)
      (∑ i : Fin n,
        (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 * boltzmannProb β e i) β := by
  have hZ_pos : 0 < boltzmannPartition β e := boltzmannPartition_pos hn β e
  have hZ_ne : boltzmannPartition β e ≠ 0 := hZ_pos.ne'
  have hp_deriv : ∀ i : Fin n,
      HasDerivAt (fun b ↦ boltzmannProb b e i)
        (boltzmannProb β e i * (-e i + ∑ j : Fin n, e j * boltzmannProb β e j)) β := by
    intro i
    have hdiv := (hasDerivAt_exp_neg_mul β (e i)).div (hasDerivAt_boltzmannPartition β e) hZ_ne
    have hval :
        (Real.exp (-(β * e i)) * (-e i) * boltzmannPartition β e -
            Real.exp (-(β * e i)) * ∑ j : Fin n, Real.exp (-(β * e j)) * (-e j)) /
          boltzmannPartition β e ^ 2 =
          boltzmannProb β e i * (-e i + ∑ j : Fin n, e j * boltzmannProb β e j) := by
      rw [boltzmannProb_apply, Finset.mul_sum, sub_div, Finset.sum_div]
      simp_rw [boltzmannProb_apply]
      have hterm : ∀ j : Fin n,
          Real.exp (-(β * e i)) * (Real.exp (-(β * e j)) * (-e j)) /
            boltzmannPartition β e ^ 2 =
            -(Real.exp (-(β * e i)) / boltzmannPartition β e *
              (e j * (Real.exp (-(β * e j)) / boltzmannPartition β e))) := fun j ↦ by
        field_simp
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
      field_simp
      ring
    have hfn :
        (fun b ↦ boltzmannProb b e i) =
          (fun b ↦ Real.exp (-(b * e i))) / fun b ↦ boltzmannPartition b e :=
      rfl
    rw [hfn, ← hval]
    exact hdiv
  have hsum_deriv :
      HasDerivAt (fun b ↦ -∑ i : Fin n, e i * boltzmannProb b e i)
        (-∑ i : Fin n,
          e i * (boltzmannProb β e i * (-e i + ∑ j : Fin n, e j * boltzmannProb β e j))) β :=
    (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hp_deriv i).const_mul (e i)).neg
  set μ : ℝ := ∑ j : Fin n, e j * boltzmannProb β e j
  have hvar_eq :
      -∑ i : Fin n, e i * (boltzmannProb β e i * (-e i + μ)) =
        ∑ i : Fin n, (e i - μ) ^ 2 * boltzmannProb β e i := by
    have hsum1 : ∑ i : Fin n, boltzmannProb β e i = 1 := sum_boltzmannProb hn β e
    have h1 :
        -∑ i : Fin n, e i * (boltzmannProb β e i * (-e i + μ)) =
          (∑ i : Fin n, e i ^ 2 * boltzmannProb β e i) - μ ^ 2 := by
      have hpt : ∀ i : Fin n,
          -(e i * (boltzmannProb β e i * (-e i + μ))) =
            e i ^ 2 * boltzmannProb β e i - μ * (e i * boltzmannProb β e i) :=
        fun i ↦ by ring
      rw [← Finset.sum_neg_distrib]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ i : Fin n, e i * boltzmannProb β e i = μ from rfl, sq]
    have h2 :
        ∑ i : Fin n, (e i - μ) ^ 2 * boltzmannProb β e i =
          (∑ i : Fin n, e i ^ 2 * boltzmannProb β e i) - μ ^ 2 := by
      have hpt : ∀ i : Fin n,
          (e i - μ) ^ 2 * boltzmannProb β e i =
            e i ^ 2 * boltzmannProb β e i - 2 * μ * (e i * boltzmannProb β e i) +
              μ ^ 2 * boltzmannProb β e i :=
        fun i ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
      rw [show ∑ i : Fin n, e i * boltzmannProb β e i = μ from rfl]
      ring
    exact h1.trans h2.symm
  rwa [hvar_eq] at hsum_deriv

/-- **Helmholtz thermodynamic relation**: for `n > 0`, the Boltzmann entropy equals
`Real.log (boltzmannPartition β e) + β * ∑ i : Fin n, e i * boltzmannProb β e i`. -/
theorem boltzmannEntropy_eq_log_partition_add {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    boltzmannEntropy β e =
      Real.log (boltzmannPartition β e) + β * ∑ i : Fin n, e i * boltzmannProb β e i := by
  have hZ : 0 < boltzmannPartition β e := boltzmannPartition_pos hn β e
  have hlog : ∀ i : Fin n,
      Real.log (boltzmannProb β e i) = -(β * e i) - Real.log (boltzmannPartition β e) := by
    intro i
    rw [boltzmannProb_apply, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
  rw [boltzmannEntropy_def, InformationTheory.finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  have hpt : ∀ i : Fin n,
      -(boltzmannProb β e i * Real.log (boltzmannProb β e i)) =
        β * (e i * boltzmannProb β e i) +
          Real.log (boltzmannPartition β e) * boltzmannProb β e i := by
    intro i
    rw [hlog i]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_boltzmannProb hn β e, mul_one]
  ring

/-- **Derivative of Boltzmann Shannon entropy**: for `n > 0`,
`d/dβ (boltzmannEntropy β e) = -(β * Var_{p(β)}(e))`. -/
theorem hasDerivAt_boltzmannEntropy {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    HasDerivAt (fun b ↦ boltzmannEntropy b e)
      (-(β * ∑ i : Fin n,
        (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 * boltzmannProb β e i)) β := by
  have h1 := hasDerivAt_log_boltzmannPartition hn β e
  have h2 := hasDerivAt_neg_expected_energy hn β e
  have hfun :
      (fun b ↦ boltzmannEntropy b e) =
        (fun b ↦ Real.log (boltzmannPartition b e)) -
          id * fun b ↦ -∑ i : Fin n, e i * boltzmannProb b e i := by
    ext b
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq, boltzmannEntropy_eq_log_partition_add hn b e]
    ring
  have hderiv_eq :
      -(β * ∑ i : Fin n,
          (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 * boltzmannProb β e i) =
        -∑ i : Fin n, e i * boltzmannProb β e i -
          (1 * -∑ i : Fin n, e i * boltzmannProb β e i +
            id β * ∑ i : Fin n,
              (e i - ∑ j : Fin n, e j * boltzmannProb β e j) ^ 2 * boltzmannProb β e i) := by
    simp only [id_eq]
    ring
  rw [hfun, hderiv_eq]
  exact h1.sub ((hasDerivAt_id β).mul h2)

/-- **Relative-entropy bridge**: for `n > 0`, the Boltzmann Shannon entropy equals
`Real.log n - (InformationTheory.klDiv (gibbsMeasure ν β e) ν).toReal`, where
`ν = (n : ℝ≥0∞)⁻¹ • Measure.count` is the uniform probability measure on `Fin n`. -/
theorem boltzmannEntropy_eq_klDiv_count {n : ℕ} (hn : 0 < n) (β : ℝ) (e : Fin n → ℝ) :
    boltzmannEntropy β e =
      Real.log n -
        (InformationTheory.klDiv
          (MeasureTheory.gibbsMeasure
            ((n : ℝ≥0∞)⁻¹ • (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin n)))
            β e)
          ((n : ℝ≥0∞)⁻¹ •
            (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin n)))).toReal := by
  set ν : MeasureTheory.Measure (Fin n) :=
    (n : ℝ≥0∞)⁻¹ • (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin n))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hprob : MeasureTheory.IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)
  have hint_ν : ∀ f : Fin n → ℝ, ∫ x, f x ∂ν = (n : ℝ)⁻¹ * ∑ x : Fin n, f x := by
    intro f
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [ν, smul_eq_mul]
  have hZ_eq : MeasureTheory.gibbsPartition ν β e = (n : ℝ)⁻¹ * boltzmannPartition β e := by
    rw [MeasureTheory.gibbsPartition_def, hint_ν, boltzmannPartition_def]
  have hlogZ_eq :
      MeasureTheory.logPartition ν β e =
        Real.log (boltzmannPartition β e) - Real.log n := by
    rw [MeasureTheory.logPartition_def, hZ_eq,
      Real.log_mul (inv_ne_zero hn_ne) (boltzmannPartition_pos hn β e).ne',
      Real.log_inv, add_comm, sub_eq_add_neg]
  have hE_eq :
      ∫ x, e x ∂(MeasureTheory.gibbsMeasure ν β e) =
        ∑ x : Fin n, e x * boltzmannProb β e x := by
    rw [MeasureTheory.integral_gibbsMeasure, hint_ν, hZ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, boltzmannProb_apply]
    field_simp
  have hkl :=
    MeasureTheory.toReal_klDiv_gibbsMeasure_self
      (ν := ν) (H := e) (β := β)
      MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
  rw [hkl, hE_eq, hlogZ_eq, boltzmannEntropy_eq_log_partition_add hn β e]
  ring

/-- For nonnegative inverse temperatures `0 ≤ β`, `β ↦ boltzmannEntropy β e` is antitone
(increasing `β` decreases entropy). -/
theorem boltzmannEntropy_antitoneOn_nonneg {n : ℕ} (e : Fin n → ℝ) :
    AntitoneOn (fun β ↦ boltzmannEntropy β e) (Set.Ici 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro β₁ _ β₂ _ _
    simp [boltzmannEntropy_def, InformationTheory.finiteShannonEntropy_def]
  · refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      (fun β _ ↦ (hasDerivAt_boltzmannEntropy hn β e).continuousAt.continuousWithinAt)
      (fun β _ ↦ (hasDerivAt_boltzmannEntropy hn β e).differentiableAt.differentiableWithinAt)
      fun β hβ ↦ ?_
    rw [(hasDerivAt_boltzmannEntropy hn β e).deriv]
    exact neg_nonpos.mpr
      (mul_nonneg (le_of_lt (by simpa using hβ)) (boltzmannVariance_nonneg β e))

/-- For nonpositive inverse temperatures `β ≤ 0`, `β ↦ boltzmannEntropy β e` is monotone
(moving `β` away from `0` toward `-∞` decreases entropy). -/
theorem boltzmannEntropy_monotoneOn_nonpos {n : ℕ} (e : Fin n → ℝ) :
    MonotoneOn (fun β ↦ boltzmannEntropy β e) (Set.Iic 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro β₁ _ β₂ _ _
    simp [boltzmannEntropy_def, InformationTheory.finiteShannonEntropy_def]
  · refine monotoneOn_of_deriv_nonneg (convex_Iic (0 : ℝ))
      (fun β _ ↦ (hasDerivAt_boltzmannEntropy hn β e).continuousAt.continuousWithinAt)
      (fun β _ ↦ (hasDerivAt_boltzmannEntropy hn β e).differentiableAt.differentiableWithinAt)
      fun β hβ ↦ ?_
    rw [(hasDerivAt_boltzmannEntropy hn β e).deriv]
    have hβ_nonpos : β ≤ 0 := le_of_lt (by simpa using hβ)
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hβ_nonpos (boltzmannVariance_nonneg β e))

/-- **Same-sign inverse-temperature monotonicity**: whenever `β₁` and `β₂` do not have strictly
opposite signs (`0 ≤ β₁ * β₂`), `|β₁| ≤ |β₂|` implies
`boltzmannEntropy β₂ e ≤ boltzmannEntropy β₁ e`. -/
theorem boltzmannEntropy_le_of_mul_nonneg {n : ℕ} (e : Fin n → ℝ) {β₁ β₂ : ℝ}
    (hmul : 0 ≤ β₁ * β₂) (habs : |β₁| ≤ |β₂|) :
    boltzmannEntropy β₂ e ≤ boltzmannEntropy β₁ e := by
  rcases le_total 0 β₁ with h1 | h1
  · rcases le_total 0 β₂ with h2 | h2
    · exact boltzmannEntropy_antitoneOn_nonneg e h1 h2
        (by simpa only [abs_of_nonneg h1, abs_of_nonneg h2] using habs)
    · rcases eq_or_lt_of_le h1 with rfl | h1_pos
      · exact boltzmannEntropy_monotoneOn_nonpos e h2 (le_rfl : (0 : ℝ) ∈ Set.Iic 0) h2
      · have h2_zero : β₂ = 0 := by nlinarith
        rw [h2_zero, abs_zero] at habs
        have h1_zero : β₁ = 0 := abs_nonpos_iff.mp habs
        rw [h1_zero, h2_zero]
  · rcases le_total β₂ 0 with h2 | h2
    · have hle : β₂ ≤ β₁ := by
        have habs' := habs
        rw [abs_of_nonpos h1, abs_of_nonpos h2] at habs'
        linarith
      exact boltzmannEntropy_monotoneOn_nonpos e h2 h1 hle
    · rcases eq_or_lt_of_le h1 with rfl | h1_neg
      · exact boltzmannEntropy_antitoneOn_nonneg e (le_rfl : (0 : ℝ) ∈ Set.Ici 0) h2 h2
      · have h2_zero : β₂ = 0 := by nlinarith
        rw [h2_zero, abs_zero] at habs
        have h1_zero : β₁ = 0 := abs_nonpos_iff.mp habs
        rw [h1_zero, h2_zero]

/-- Every spectrum `e : Fin n → ℝ` with `n ≤ 2` admits an affine inversion symmetry
`e (σ i) = c - e i`. -/
theorem exists_perm_sub_of_le_two {n : ℕ} (hn : n ≤ 2) (e : Fin n → ℝ) :
    ∃ (σ : Equiv.Perm (Fin n)) (c : ℝ), ∀ i : Fin n, e (σ i) = c - e i := by
  rcases lt_or_eq_of_le hn with hn2 | rfl
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn2) with hn1 | rfl
    · obtain rfl : n = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp hn1)
      exact ⟨1, 0, fun i ↦ Fin.elim0 i⟩
    · refine ⟨1, 2 * e 0, fun i ↦ ?_⟩
      fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Equiv.Perm.coe_one, id_eq]
      ring
  · refine ⟨Equiv.swap 0 1, e 0 + e 1, fun i ↦ ?_⟩
    fin_cases i <;> simp

/-- **Spectrum-inversion symmetry and global `|β|` monotonicity**: if `e : Fin n → ℝ` admits an
affine permutation symmetry `e (σ i) = c - e i` (automatic for `n ≤ 2`), then
`boltzmannEntropy (-β) e = boltzmannEntropy β e` for all `β : ℝ`, and `|β₁| ≤ |β₂|` implies
`boltzmannEntropy β₂ e ≤ boltzmannEntropy β₁ e` for all `β₁, β₂ : ℝ`. -/
theorem boltzmannEntropy_le_of_neg_equiv {n : ℕ} (e : Fin n → ℝ)
    (hsym : ∃ (σ : Equiv.Perm (Fin n)) (c : ℝ), ∀ i : Fin n, e (σ i) = c - e i) :
    (∀ β : ℝ, boltzmannEntropy (-β) e = boltzmannEntropy β e) ∧
      (∀ β₁ β₂ : ℝ, |β₁| ≤ |β₂| → boltzmannEntropy β₂ e ≤ boltzmannEntropy β₁ e) := by
  obtain ⟨σ, c, hσ⟩ := hsym
  have heven : ∀ β : ℝ, boltzmannEntropy (-β) e = boltzmannEntropy β e := by
    intro β
    have hcomp : boltzmannProb (-β) e ∘ σ = boltzmannProb β e := by
      ext i
      have hden :
          boltzmannPartition (-β) e =
            ∑ j : Fin n, Real.exp (-(β * e j) + β * c) := by
        rw [boltzmannPartition_def, ← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hσ j]
        congr 1
        ring
      have hnum :
          Real.exp (-((-β) * e (σ i))) = Real.exp (-(β * e i) + β * c) := by
        rw [hσ i]
        congr 1
        ring
      have hsoft :
          Finset.univ.softmax (fun k ↦ -(β * e k) + β * c) i = boltzmannProb β e i := by
        rw [boltzmannProb_def]
        exact congrFun (Finset.softmax_add_const Finset.univ (fun k ↦ -(β * e k)) (β * c)) i
      change boltzmannProb (-β) e (σ i) = boltzmannProb β e i
      rw [boltzmannProb_apply, hden, hnum, ← hsoft, Finset.softmax_apply]
    rw [boltzmannEntropy_def, ← InformationTheory.finiteShannonEntropy_comp_equiv σ, hcomp,
      boltzmannEntropy_def]
  refine ⟨heven, fun β₁ β₂ habs ↦ ?_⟩
  have hnonneg : boltzmannEntropy |β₂| e ≤ boltzmannEntropy |β₁| e :=
    boltzmannEntropy_antitoneOn_nonneg e (abs_nonneg β₁) (abs_nonneg β₂) habs
  have habs_eq : ∀ β : ℝ, boltzmannEntropy |β| e = boltzmannEntropy β e := fun β ↦ by
    rcases le_total 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
    · rw [abs_of_nonpos hβ, heven β]
  rwa [habs_eq β₂, habs_eq β₁] at hnonneg

/-- **Zero-temperature ground-state entropy limit**: for `n > 0`, as `β → +∞`,
`boltzmannEntropy β e` converges to
`Real.log (Finset.univ.filter (fun i ↦ e i = Finset.univ.inf' hnne e)).card`. -/
theorem tendsto_boltzmannEntropy_atTop {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    Filter.Tendsto (fun β ↦ boltzmannEntropy β e) Filter.atTop
      (nhds (Real.log
        (@Finset.filter (Fin n) (fun i ↦ e i = Finset.univ.inf' hnne e)
          (Classical.decPred _) Finset.univ).card)) := by
  classical
  intro hnne
  let E₀ : ℝ := Finset.univ.inf' hnne e
  set s₀ : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun i ↦ e i = E₀) (Classical.decPred _) Finset.univ
  have hs₀_eq : Finset.univ.filter (fun i ↦ e i = E₀) = s₀ := by
    ext i
    simp [s₀]
  have hncard :
      Set.ncard {j ∈ ((Finset.univ : Finset (Fin n)) : Set (Fin n)) | e j = E₀} = s₀.card := by
    rw [← Set.ncard_coe_finset s₀]
    congr 1
    ext j
    simp [s₀]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hnne e
  have hs₀_pos : (0 : ℝ) < s₀.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨i₀, hs₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩)
  have hterm : ∀ i : Fin n,
      Filter.Tendsto (fun β ↦ Real.negMulLog (boltzmannProb β e i)) Filter.atTop
        (nhds (if e i = E₀ then (s₀.card : ℝ)⁻¹ * Real.log s₀.card else 0)) := by
    intro i
    by_cases hi : e i = E₀
    · simp only [hi, ↓reduceIte]
      have hp : Filter.Tendsto (fun β ↦ boltzmannProb β e i) Filter.atTop
          (nhds (s₀.card : ℝ)⁻¹) := by
        have hp_raw := Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hnne e hi
        change Filter.Tendsto (fun β ↦ boltzmannProb β e i) Filter.atTop
          (nhds (Set.ncard {j ∈ ((Finset.univ : Finset (Fin n)) : Set (Fin n)) |
            e j = E₀} : ℝ)⁻¹) at hp_raw
        rwa [hncard] at hp_raw
      have hneg := Real.continuous_negMulLog.continuousAt.tendsto.comp hp
      have hval : Real.negMulLog (s₀.card : ℝ)⁻¹ = (s₀.card : ℝ)⁻¹ * Real.log s₀.card := by
        rw [Real.negMulLog, Real.log_inv]
        ring
      rw [hval] at hneg
      exact hneg
    · simp only [hi, ↓reduceIte]
      have hgt : E₀ < e i :=
        lt_of_le_of_ne (Finset.inf'_le e (Finset.mem_univ i)) (Ne.symm hi)
      have hp : Filter.Tendsto (fun β ↦ boltzmannProb β e i) Filter.atTop (nhds 0) :=
        Finset.tendsto_softmax_neg_mul_atTop_of_gt hnne e hgt
      have hneg := Real.continuous_negMulLog.continuousAt.tendsto.comp hp
      rw [Real.negMulLog_zero] at hneg
      exact hneg
  have hsum_gen : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun β ↦ ∑ i ∈ s, Real.negMulLog (boltzmannProb β e i)) Filter.atTop
        (nhds (∑ i ∈ s, if e i = E₀ then (s₀.card : ℝ)⁻¹ * Real.log s₀.card else 0)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  have hsum := hsum_gen Finset.univ
  have hlim :
      (∑ i : Fin n, if e i = E₀ then (s₀.card : ℝ)⁻¹ * Real.log s₀.card else 0) =
        Real.log s₀.card := by
    rw [← Finset.sum_filter, hs₀_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs₀_pos.ne', one_mul]
  have hfun :
      (fun β ↦ boltzmannEntropy β e) =
        fun β ↦ ∑ i : Fin n, Real.negMulLog (boltzmannProb β e i) := by
    ext β
    rw [boltzmannEntropy_def, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  rw [hfun, ← hlim]
  exact hsum

/-- When `e : Fin n → ℝ` has a unique global minimizer, `boltzmannEntropy β e → 0` as
`β → +∞`. -/
theorem tendsto_boltzmannEntropy_atTop_zero_of_unique_min {n : ℕ} (e : Fin n → ℝ)
    (huniq : ∃! i : Fin n, ∀ j : Fin n, e i ≤ e j) :
    Filter.Tendsto (fun β ↦ boltzmannEntropy β e) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨i₀, hi₀, huniq'⟩ := huniq
  have hn : 0 < n := i₀.pos
  let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hinf : Finset.univ.inf' hnne e = e i₀ :=
    le_antisymm (Finset.inf'_le e (Finset.mem_univ i₀))
      (Finset.le_inf' hnne e fun j _ ↦ hi₀ j)
  have hfilter :
      @Finset.filter (Fin n) (fun i ↦ e i = Finset.univ.inf' hnne e)
        (Classical.decPred _) Finset.univ = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hinf]
    exact ⟨fun heq ↦ huniq' i fun j ↦ heq ▸ hi₀ j, fun heq ↦ heq ▸ rfl⟩
  have hlim := tendsto_boltzmannEntropy_atTop hn e
  dsimp only at hlim
  rw [hfilter, Finset.card_singleton, Nat.cast_one, Real.log_one] at hlim
  exact hlim

/-- Negating the inverse temperature `β` is equivalent to negating the energy spectrum `e`. -/
@[simp, grind =]
theorem boltzmannEntropy_neg_eq {n : ℕ} (β : ℝ) (e : Fin n → ℝ) :
    boltzmannEntropy (-β) e = boltzmannEntropy β (-e) := by
  have hprob : boltzmannProb (-β) e = boltzmannProb β (-e) := by
    ext i
    rw [boltzmannProb_apply, boltzmannProb_apply, boltzmannPartition_def, boltzmannPartition_def]
    congr 1
    · congr 1
      simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
  rw [boltzmannEntropy_def, boltzmannEntropy_def, hprob]

/-- **Negative infinite inverse-temperature entropy limit**: for `n > 0`, as `β → -∞`,
`boltzmannEntropy β e` converges to
`Real.log (Finset.univ.filter (fun i ↦ e i = Finset.univ.sup' hnne e)).card`. -/
theorem tendsto_boltzmannEntropy_atBot {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    Filter.Tendsto (fun β ↦ boltzmannEntropy β e) Filter.atBot
      (nhds (Real.log
        (@Finset.filter (Fin n) (fun i ↦ e i = Finset.univ.sup' hnne e)
          (Classical.decPred _) Finset.univ).card)) := by
  classical
  intro hnne
  have hinf_neg : Finset.univ.inf' hnne (-e) = -Finset.univ.sup' hnne e := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hnne e
      have hle : Finset.univ.inf' hnne (-e) ≤ (-e) i₀ := Finset.inf'_le (-e) (Finset.mem_univ i₀)
      rw [Pi.neg_apply, ← hi₀] at hle
      exact hle
    · refine Finset.le_inf' hnne (-e) fun j _ ↦ ?_
      exact neg_le_neg (Finset.le_sup' e (Finset.mem_univ j))
  have htop := (tendsto_boltzmannEntropy_atTop hn (-e)).comp Filter.tendsto_neg_atBot_atTop
  dsimp only [Function.comp_def] at htop
  have hfilter_eq :
      @Finset.filter (Fin n)
        (fun i ↦ (-e) i = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (-e))
        (Classical.decPred _) Finset.univ =
      @Finset.filter (Fin n) (fun i ↦ e i = Finset.univ.sup' hnne e)
        (Classical.decPred _) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (-e) i = Finset.univ.inf' hnne (-e) ↔ e i = Finset.univ.sup' hnne e
    rw [Pi.neg_apply, hinf_neg, neg_inj]
  have hfun : (fun x : ℝ ↦ boltzmannEntropy (-x) (-e)) = fun x ↦ boltzmannEntropy x e := by
    ext x
    rw [boltzmannEntropy_neg_eq, neg_neg]
  rwa [hfun, hfilter_eq] at htop

/-- When `e : Fin n → ℝ` has a unique global maximizer, `boltzmannEntropy β e → 0` as
`β → -∞`. -/
theorem tendsto_boltzmannEntropy_atBot_zero_of_unique_max {n : ℕ} (e : Fin n → ℝ)
    (huniq : ∃! i : Fin n, ∀ j : Fin n, e j ≤ e i) :
    Filter.Tendsto (fun β ↦ boltzmannEntropy β e) Filter.atBot (nhds 0) := by
  classical
  obtain ⟨i₀, hi₀, huniq'⟩ := huniq
  have hn : 0 < n := i₀.pos
  let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup' hnne e = e i₀ :=
    le_antisymm (Finset.sup'_le hnne e fun j _ ↦ hi₀ j)
      (Finset.le_sup' e (Finset.mem_univ i₀))
  have hfilter :
      @Finset.filter (Fin n) (fun i ↦ e i = Finset.univ.sup' hnne e)
        (Classical.decPred _) Finset.univ = {i₀} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsup]
    exact ⟨fun heq ↦ huniq' i fun j ↦ heq ▸ hi₀ j, fun heq ↦ heq ▸ rfl⟩
  have hlim := tendsto_boltzmannEntropy_atBot hn e
  dsimp only at hlim
  rw [hfilter, Finset.card_singleton, Nat.cast_one, Real.log_one] at hlim
  exact hlim

/-- **Opposite-sign non-monotonicity counterexample**: monotonicity of `boltzmannEntropy β e` in
`|β|` fails across opposite-sign inverse temperatures on asymmetric energy spectra. For `n = 3`
and `e = ![0, 0, 1]`, `|-10| ≤ |10|` yet `boltzmannEntropy (-10) e < boltzmannEntropy 10 e`. -/
theorem exists_boltzmannEntropy_lt_of_abs_le :
    ∃ (n : ℕ) (e : Fin n → ℝ) (β₁ β₂ : ℝ),
      |β₁| ≤ |β₂| ∧ boltzmannEntropy β₁ e < boltzmannEntropy β₂ e := by
  let e : Fin 3 → ℝ := ![0, 0, 1]
  have hpart : ∀ β : ℝ, boltzmannPartition β e = 2 + Real.exp (-β) := by
    intro β
    rw [boltzmannPartition_def, Fin.sum_univ_three]
    simp [e]
    ring
  have hexp_energy : ∀ β : ℝ,
      ∑ i : Fin 3, e i * boltzmannProb β e i = Real.exp (-β) / (2 + Real.exp (-β)) := by
    intro β
    rw [Fin.sum_univ_three]
    simp [e, boltzmannProb_apply, hpart β]
  have hent : ∀ β : ℝ,
      boltzmannEntropy β e =
        Real.log (2 + Real.exp (-β)) + β * Real.exp (-β) / (2 + Real.exp (-β)) := by
    intro β
    rw [boltzmannEntropy_eq_log_partition_add (by omega : 0 < 3) β e, hpart β, hexp_energy β]
    ring
  have hexp10 : (1024 : ℝ) < Real.exp 10 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
        Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
    have hexp_pow : (Real.exp 1) ^ 10 = Real.exp 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp_pow] at hpow
    norm_num at hpow ⊢
    exact hpow
  have hneg10 : boltzmannEntropy (-10) e < 1 / 5 := by
    have hprod : 2 + Real.exp 10 = Real.exp 10 * (1 + 2 * Real.exp (-10)) := by
      have hexp_mul : Real.exp 10 * Real.exp (-10) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        2 + Real.exp 10 = Real.exp 10 * 1 + 2 * (Real.exp 10 * Real.exp (-10)) := by
          rw [hexp_mul, mul_one, mul_one, add_comm]
        _ = Real.exp 10 * (1 + 2 * Real.exp (-10)) := by ring
    have hlog_split :
        Real.log (2 + Real.exp 10) = 10 + Real.log (1 + 2 * Real.exp (-10)) := by
      rw [hprod, Real.log_mul (Real.exp_ne_zero 10) (by positivity), Real.log_exp]
    have hlog_le : Real.log (1 + 2 * Real.exp (-10)) ≤ 2 * Real.exp (-10) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hexp_neg10 : Real.exp (-10) < (1024 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp10
    have hterm1 : 2 * Real.exp (-10) < 1 / 10 := by linarith
    have hterm2 : 20 / (2 + Real.exp 10) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have halg :
        10 + Real.log (1 + 2 * Real.exp (-10)) + (-10 : ℝ) * Real.exp 10 / (2 + Real.exp 10) =
          Real.log (1 + 2 * Real.exp (-10)) + 20 / (2 + Real.exp 10) := by
      have hne : 2 + Real.exp 10 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hent (-10)]
    norm_num only
    rw [hlog_split, halg]
    linarith
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      convert Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0) using 1
      norm_num
    have h2 : Real.exp (1 / 2) < 2 := by
      simpa only [one_div, inv_inv] using inv_strictAnti₀ (by norm_num) h1
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (1 / 2)) h2
  have hpos10 : (1 / 2 : ℝ) < boltzmannEntropy 10 e := by
    rw [hent 10]
    have hlog2_lt : Real.log 2 < Real.log (2 + Real.exp (-10)) :=
      Real.log_lt_log (by norm_num) (by linarith [Real.exp_pos (-10)])
    have hfrac_pos : 0 < 10 * Real.exp (-10) / (2 + Real.exp (-10)) := by positivity
    linarith
  exact ⟨3, e, -10, 10, by norm_num, by linarith⟩

end BoltzmannThermodynamics

end Papers.arxiv_2410_01104
