module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mounir Bensalem, Admela Jukan, "Outage
   Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces",
   arXiv:2404.15074 (v1), https://arxiv.org/abs/2404.15074. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Binomial

/-!
# System Model, CSI, SNR, Element Failure, and Path Selection (`arXiv:2404.15074v1`, Section III)

This module formalizes Section III of Mounir Bensalem and Admela Jukan,
*"Outage Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces"*
(`arXiv:2404.15074v1`):

1. **System architecture and received signal** (Section III preamble):
   partitioning an $M$-element RIS into $J$ blocks of $M' = M / J$ reflecting elements each,
   element-correlation matrix $\mathbf{C}_{(k,j)} = \{a_{l,s(k,j)}\}_{l,s \in \{1,\dots,M'\}^2}$
   with $a_{l,l(k,j)} = 1$ and $a_{l,s(k,j)} \in [0, 1]$, phase shift matrix $\Psi_{(k,j)}$,
   received signal $y_{U(R_{k,j})}$, and the equivalence between its triple-sum expansion and the
   entrywise-square-root matrix bilinear form.
2. **Channel State Information (CSI) model** (Section III.A):
   line-of-sight channel coefficients $h_{UR_{k,j}}^e$ and $h_{R_{k,j}B}^e$ with distance-dependent
   path-loss exponent $\delta_{k,j}(f)$, and the end-to-end effective channel coefficient
   $h_{U(R_{k,j})}$ obtained by substituting Eq. (2) into the received-signal sum.
3. **Signal-to-Noise Ratio (SNR) model** (Section III.B):
   single-link instantaneous SNR $\iota_{UR_{k,j}}$, end-to-end instantaneous SNR
   $\overline{\iota}_{U(R_{k,j})}$, scaled power-to-noise ratio $\Omega = P \nu / N_0$,
   phase-weighted correlation terms $\zeta_{l,s,m,U}^{k,j}$, cross-correlation cosine terms
   $\eta_{l,s,m,l',s',m',U}^{k,j}$, the repaired quadratic expansion of
   $\left|\sum_{l,s,m} \zeta_{l,s,m,U}^{k,j}\right|^2$ over off-diagonal and strict lexicographic
   index pairs, and a concrete counterexample for $M' = 2$ showing that the index set $\Xi$ as
   printed in Eq. (9) disagrees with Eq. (5).
4. **Element failure model** (Section III.C, Proposition 1):
   independent Bernoulli($p$) element failures on the product probability space
   `setBer(Set.Iio M', p)`, per-element operational indicator $1_{k,j}^e \in \{0, 1\}$, failure
   count random variable $Q = \mathrm{Set.ncard}$, and Proposition 1 establishing the binomial
   probability mass function $P(Q = q) = \binom{M'}{q} p^q (1 - p)^{M' - q}$ (Eq. (10)).
5. **Path selection** (Section III.D):
   selection of the optimal RIS block $(k^*, j^*) \in \arg\max_{(k,j)} \overline{\iota}_{UR_{k,j}}$
   over the $N \times J$ RIS-block grid (Eq. (11)) and its reduction to the maximum outdated
   channel power gain $\max_{(k,j)} |\tilde{g}_{UR_{k,j}}|^2$ under homogeneous link geometry.

## Main declarations

- `Papers.arxiv_2404_15074.IsCorrelationMatrix`,
  `Papers.arxiv_2404_15074.corrSqrtMatrix`,
  `Papers.arxiv_2404_15074.phaseDiagMatrix`,
  `Papers.arxiv_2404_15074.receivedSignal`,
  `Papers.arxiv_2404_15074.receivedSignal_eq_matrixBilinear`,
  `Papers.arxiv_2404_15074.printedMatrixBilinear_eq`,
  `Papers.arxiv_2404_15074.counterexample_eq_one_matrixBilinear`:
  correlation matrix axioms, entrywise square-root and phase matrices, received signal, adjusted
  matrix bilinear equivalence, and $M' = 2$ counterexample for the literal matrix order in line 1
  of Eq. (1).
- `Papers.arxiv_2404_15074.channelUR`,
  `Papers.arxiv_2404_15074.channelRB`,
  `Papers.arxiv_2404_15074.effectiveChannel`,
  `Papers.arxiv_2404_15074.effectiveChannel_eq_sum_channelURIS`:
  per-element LoS channel coefficients (Eq. (2)) and end-to-end effective channel
  coefficient (Eq. (3)).
- `Papers.arxiv_2404_15074.linkSNR`,
  `Papers.arxiv_2404_15074.snrScale`,
  `Papers.arxiv_2404_15074.zetaTerm`,
  `Papers.arxiv_2404_15074.etaTerm`,
  `Papers.arxiv_2404_15074.pathSNR`,
  `Papers.arxiv_2404_15074.pathSNR_eq_finalsnr`,
  `Papers.arxiv_2404_15074.pathSNR_eq_finalsnr2_offDiag`,
  `Papers.arxiv_2404_15074.pathSNR_eq_finalsnr2_lex`:
  instantaneous link and path SNR models (Eq. (4), Eq. (5), repaired Eq. (7)).
- `Papers.arxiv_2404_15074.printedXiUnion`,
  `Papers.arxiv_2404_15074.printedXiInter`,
  `Papers.arxiv_2404_15074.counterexample_finalsnr2_printedXi`:
  compiling counterexample on $M' = 2$ for the printed index set $\Xi$ in Eq. (9).
- `Papers.arxiv_2404_15074.elementIndicator`,
  `Papers.arxiv_2404_15074.failedElementCount`,
  `Papers.arxiv_2404_15074.elementFailurePMF`,
  `Papers.arxiv_2404_15074.prop_one_element_failure_pmf`,
  `Papers.arxiv_2404_15074.prop_one_binomial_pmf`:
  Bernoulli element-failure model and Proposition 1 (Eq. (10)).
- `Papers.arxiv_2404_15074.exists_argMax_risBlock`,
  `Papers.arxiv_2404_15074.argMax_linkSNR_iff_argMax_gainSq`:
  existence and gain-maximization reduction for optimal RIS block selection (Eq. (11)).

## Source correspondence

- `outage24.tex` (`arXiv:2404.15074v1`):
  - Lines 257–267 (Section III preamble, Eq. (1) received signal): `IsCorrelationMatrix`,
    `corrSqrtMatrix`, `phaseDiagMatrix`, `receivedSignal`, `receivedSignal_eq_matrixBilinear`,
    `printedMatrixBilinear_eq`, `counterexample_eq_one_matrixBilinear`.
  - Lines 275–292 (Section III.A, Eqs. (2)–(3)):
    `channelUR`, `channelRB`, `effectiveChannel`, `effectiveChannel_eq_sum_channelURIS`.
  - Lines 306–345 (Section III.B, Eqs. (4)–(9)):
    `linkSNR`, `linkSNR_channelUR`, `snrScale`, `zetaTerm`, `normSq_zetaTerm`, `etaTerm`,
    `re_zetaTerm_mul_conj_eq_etaTerm`, `pathSNR`, `pathSNR_eq_finalsnr`,
    `pathSNR_eq_finalsnr2_offDiag`, `pathSNR_eq_finalsnr2_lex`,
    `counterexample_finalsnr2_printedXi`.
  - Lines 346–355 (Section III.C, Proposition 1, Eq. (10)): `elementIndicator`,
    `failedElementCount`, `elementFailurePMF`, `prop_one_element_failure_pmf`,
    `prop_one_binomial_pmf`, `sum_elementFailurePMF_eq_one`.
  - Lines 356–364 (Section III.D, Eq. (11) path selection): `exists_argMax_risBlock`,
    `argMax_linkSNR_iff_argMax_gainSq`.

## Formalization Notes

- In Eq. (1) (`outage24.tex`, lines 262–265), line 1 writes the matrix bilinear form
  $\mathbf{h}_{UR}^T \mathbf{C}^{1/2} \Psi \mathbf{C}^{1/2} \mathbf{h}_{RB} x + N_U$, whereas
  line 2 expands the triple sum with phase $e^{i\Psi_m}$ on the $m$-th element (matching Eqs. (3),
  (5), (6), and (8)). Under the entrywise square-root matrix `corrSqrtMatrix a`, the literal matrix
  order $\mathbf{h}_{UR}^T \mathbf{C}^{\circ 1/2} \Psi \mathbf{C}^{\circ 1/2} \mathbf{h}_{RB} x
  + N_U$ places $e^{i\Psi_l}$ on the summation index $l$ (`printedMatrixBilinear_eq`) and
  disagrees with line 2 on a two-element RIS (`counterexample_eq_one_matrixBilinear`). Placing
  $\Psi$ on the right as $\mathbf{h}_{UR}^T (\mathbf{C}^{\circ 1/2})^T \mathbf{C}^{\circ 1/2}
  \Psi \mathbf{h}_{RB} x + N_U$ matches line 2 identically (`receivedSignal_eq_matrixBilinear`).
- In Section III.B, expanding $\left|\sum_{l=1}^{M'}\sum_{s=1}^{M'}\sum_{m=1}^{M'}
  \zeta_{l,s,m,U}^{k,j}\right|^2$ from Eq. (5) into the diagonal sum plus
  $2 \sum_{(l,s,m,l',s',m') \in \Xi} \eta_{l,s,m,l',s',m',U}^{k,j}$ in Eq. (7) requires $\Xi$ to
  be a half-off-diagonal index set of pairs of distinct
  triples $(l,s,m) \neq (l',s',m')$, such as the strict lexicographic ordering
  $(l,s,m) <_{\mathrm{lex}} (l',s',m')$. In Eq. (9) (lines 339–344), the printed conditions for
  $\Xi$ compare indices across mismatched positions ($m < l'$, $l < s$, $m' \le s'$). Theorem
  `counterexample_finalsnr2_printedXi` exhibits a concrete $M' = 2$ RIS block with unit correlation
  ($a_{l,s} = 1$), unit distances, and zero phases on which Eq. (5) evaluates to $64$ while Eq. (7)
  with the printed conditions of Eq. (9) does not; Theorems `pathSNR_eq_finalsnr2_lex` and
  `pathSNR_eq_finalsnr2_offDiag` establish the repaired quadratic expansion.
-/

public section

noncomputable section

open Complex MeasureTheory Matrix ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2404_15074

/-! ### Section III preamble: RIS block partitioning, correlation matrix, and received signal -/

/-- The number of elements per RIS block $M' = M / J$ when an $M$-element RIS is partitioned into
$J$ equal sub-surface blocks (`outage24.tex`, line 257). -/
@[nolint defsWithUnderscore]
def elementsPerBlock (M J : ℕ) : ℕ := M / J

theorem elementsPerBlock_def (M J : ℕ) : elementsPerBlock M J = M / J := by rfl

/-- When $J = 1$, a RIS operates as a single block with $M' = M$ elements
(`outage24.tex`, line 257). -/
@[simp]
theorem elementsPerBlock_one (M : ℕ) : elementsPerBlock M 1 = M := Nat.div_one M

/-- An $M' \times M'$ RIS element correlation matrix $\mathbf{C}_{(k,j)} = \{a_{l,s(k,j)}\}$
satisfies $a_{l,l} = 1$, $a_{l,s} \in [0, 1]$, and $a_{l,s} = a_{s,l}$ for all
$l, s \in \{1, \dots, M'\}$ (`outage24.tex`, line 266). -/
structure IsCorrelationMatrix {M' : ℕ} (a : Fin M' → Fin M' → ℝ) : Prop where
  /-- Every element has unit self-correlation $a_{l,l} = 1$. -/
  diag_eq_one : ∀ l : Fin M', a l l = 1
  /-- Every correlation coefficient is nonnegative: $0 \le a_{l,s}$. -/
  nonneg : ∀ l s : Fin M', 0 ≤ a l s
  /-- Every correlation coefficient is at most one: $a_{l,s} \le 1$. -/
  le_one : ∀ l s : Fin M', a l s ≤ 1
  /-- The correlation matrix is symmetric: $a_{l,s} = a_{s,l}$. -/
  symm : ∀ l s : Fin M', a l s = a s l

/-- The constant all-ones matrix $a_{l,s} = 1$ (strongly correlated elements) is a valid RIS
correlation matrix. -/
theorem isCorrelationMatrix_const_one (M' : ℕ) :
    IsCorrelationMatrix (fun (_ _ : Fin M') ↦ (1 : ℝ)) where
  diag_eq_one _ := rfl
  nonneg _ _ := zero_le_one
  le_one _ _ := le_rfl
  symm _ _ := rfl

/-- The identity matrix $a_{l,s} = \delta_{l,s}$ (uncorrelated elements) is a valid RIS
correlation matrix. -/
theorem isCorrelationMatrix_kronecker (M' : ℕ) :
    IsCorrelationMatrix (fun l s : Fin M' ↦ if l = s then (1 : ℝ) else 0) where
  diag_eq_one l := ite_eq_left rfl
  nonneg l s := by split_ifs <;> positivity
  le_one l s := by split_ifs <;> norm_num
  symm l s := by by_cases h : l = s <;> simp [h, eq_comm]

/-- Entrywise square-root correlation matrix $\mathbf{C}_{(k,j)}^{\circ 1/2}$ over $\mathbb{C}$
with $(l, s)$-entry $\sqrt{a_{l,s(k,j)}}$ (`outage24.tex`, lines 263–264). -/
@[nolint defsWithUnderscore]
def corrSqrtMatrix {M' : ℕ} (a : Fin M' → Fin M' → ℝ) : Matrix (Fin M') (Fin M') ℂ :=
  Matrix.of fun l s ↦ (Real.sqrt (a l s) : ℂ)

theorem corrSqrtMatrix_apply {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (l s : Fin M') :
    corrSqrtMatrix a l s = (Real.sqrt (a l s) : ℂ) := by rfl

/-- Diagonal phase shift matrix $\Psi_{(k,j)} = \mathrm{diag}(e^{i \Psi_{1(k,j)}}, \dots,
e^{i \Psi_{M'(k,j)}})$ induced by RIS block $R_{k,j}$ (`outage24.tex`, lines 263–266). -/
@[nolint defsWithUnderscore]
def phaseDiagMatrix {M' : ℕ} (Ψ : Fin M' → ℝ) : Matrix (Fin M') (Fin M') ℂ :=
  Matrix.diagonal fun m ↦ Complex.exp (Complex.I * (Ψ m : ℂ))

theorem phaseDiagMatrix_apply {M' : ℕ} (Ψ : Fin M' → ℝ) (l m : Fin M') :
    phaseDiagMatrix Ψ l m = if l = m then Complex.exp (Complex.I * (Ψ m : ℂ)) else 0 := by
  simp only [phaseDiagMatrix, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- The triple-sum channel transfer factor
$\sum_{l=1}^{M'}\sum_{s=1}^{M'}\sum_{m=1}^{M'} \sqrt{a_{l,s(k,j)} a_{l,m(k,j)}}
h_{UR_{k,j}}^s h_{R_{k,j}B}^m e^{i \Psi_{m(k,j)}}$
appearing in the received signal equation (`outage24.tex`, line 264). -/
@[nolint defsWithUnderscore]
def channelTransferSum {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (hUR hRB : Fin M' → ℂ)
    (Ψ : Fin M' → ℝ) : ℂ :=
  ∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
    (Real.sqrt (a l s * a l m) : ℂ) * hUR s * hRB m * Complex.exp (Complex.I * (Ψ m : ℂ))

theorem channelTransferSum_def {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (hUR hRB : Fin M' → ℂ)
    (Ψ : Fin M' → ℝ) :
    channelTransferSum a hUR hRB Ψ =
      ∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
        (Real.sqrt (a l s * a l m) : ℂ) * hUR s * hRB m *
          Complex.exp (Complex.I * (Ψ m : ℂ)) := by rfl

/-- Received signal $y_{U(R_{k,j})}$ at user $U$ from base station $B$ through RIS block $R_{k,j}$
with transmitted symbol $x$ and additive noise $N_{U(R_{k,j})}$ (`outage24.tex`, lines 262–265). -/
@[nolint defsWithUnderscore]
def receivedSignal {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (hUR hRB : Fin M' → ℂ)
    (Ψ : Fin M' → ℝ) (x nU : ℂ) : ℂ :=
  channelTransferSum a hUR hRB Ψ * x + nU

theorem receivedSignal_def {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (hUR hRB : Fin M' → ℂ)
    (Ψ : Fin M' → ℝ) (x nU : ℂ) :
    receivedSignal a hUR hRB Ψ x nU = channelTransferSum a hUR hRB Ψ * x + nU := by rfl

/-- Equivalence between the received-signal triple sum and the matrix bilinear form
$\mathbf{h}_{UR}^T (\mathbf{C}^{\circ 1/2})^T \mathbf{C}^{\circ 1/2} \Psi \mathbf{h}_{RB} x + N_U$
when $a_{l,s} \ge 0$ (`outage24.tex`, lines 263–265). -/
theorem receivedSignal_eq_matrixBilinear {M' : ℕ} {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) (hUR hRB : Fin M' → ℂ) (Ψ : Fin M' → ℝ) (x nU : ℂ) :
    receivedSignal a hUR hRB Ψ x nU =
      dotProduct hUR (((corrSqrtMatrix a)ᵀ * corrSqrtMatrix a * phaseDiagMatrix Ψ).mulVec hRB) *
        x + nU := by
  unfold receivedSignal channelTransferSum
  congr 2
  have hmat :
      ((corrSqrtMatrix a)ᵀ * corrSqrtMatrix a * phaseDiagMatrix Ψ).mulVec hRB =
        fun s ↦ ∑ m : Fin M', ∑ l : Fin M',
          (Real.sqrt (a l s) : ℂ) * (Real.sqrt (a l m) : ℂ) *
            Complex.exp (Complex.I * (Ψ m : ℂ)) * hRB m := by
    ext s
    simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, corrSqrtMatrix_apply,
      phaseDiagMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul]
  rw [hmat]
  simp only [dotProduct]
  calc
    (∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
        (Real.sqrt (a l s * a l m) : ℂ) * hUR s * hRB m *
          Complex.exp (Complex.I * (Ψ m : ℂ))) =
      ∑ s : Fin M', ∑ l : Fin M', ∑ m : Fin M',
        hUR s * ((Real.sqrt (a l s) : ℂ) * (Real.sqrt (a l m) : ℂ) *
          Complex.exp (Complex.I * (Ψ m : ℂ)) * hRB m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Real.sqrt_mul (ha l s), Complex.ofReal_mul]
      ring
    _ = ∑ s : Fin M', hUR s * ∑ m : Fin M', ∑ l : Fin M',
          (Real.sqrt (a l s) : ℂ) * (Real.sqrt (a l m) : ℂ) *
            Complex.exp (Complex.I * (Ψ m : ℂ)) * hRB m := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]

/-- The literal matrix product from line 1 of Eq. (1) (`outage24.tex`, line 263),
$\mathbf{h}_{UR}^T \mathbf{C}^{\circ 1/2} \Psi \mathbf{C}^{\circ 1/2} \mathbf{h}_{RB} x + N_U$,
places the phase factor $e^{i \Psi_l}$ on the outer index $l$ rather than $e^{i \Psi_m}$ when
$a_{l,s} \ge 0$ and $a$ is symmetric. -/
theorem printedMatrixBilinear_eq {M' : ℕ} {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) (hsym : ∀ l s : Fin M', a l s = a s l)
    (hUR hRB : Fin M' → ℂ) (Ψ : Fin M' → ℝ) (x nU : ℂ) :
    dotProduct hUR ((corrSqrtMatrix a * phaseDiagMatrix Ψ * corrSqrtMatrix a).mulVec hRB) *
        x + nU =
      (∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
        (Real.sqrt (a l s * a l m) : ℂ) * hUR s * hRB m *
          Complex.exp (Complex.I * (Ψ l : ℂ))) * x + nU := by
  congr 2
  have hmat :
      (corrSqrtMatrix a * phaseDiagMatrix Ψ * corrSqrtMatrix a).mulVec hRB =
        fun s ↦ ∑ l : Fin M', ∑ m : Fin M',
          (Real.sqrt (a l s * a l m) : ℂ) * hRB m *
            Complex.exp (Complex.I * (Ψ l : ℂ)) := by
    ext s
    simp only [mulVec, dotProduct, Matrix.mul_apply, corrSqrtMatrix_apply, phaseDiagMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hsym s l, Real.sqrt_mul (ha l s), Complex.ofReal_mul]
    ring
  rw [hmat]
  simp only [dotProduct]
  calc
    (∑ s : Fin M', hUR s * ∑ l : Fin M', ∑ m : Fin M',
        (Real.sqrt (a l s * a l m) : ℂ) * hRB m * Complex.exp (Complex.I * (Ψ l : ℂ))) =
      ∑ s : Fin M', ∑ l : Fin M', ∑ m : Fin M',
        (Real.sqrt (a l s * a l m) : ℂ) * hUR s * hRB m *
          Complex.exp (Complex.I * (Ψ l : ℂ)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    _ = ∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
          (Real.sqrt (a l s * a l m) : ℂ) * hUR s * hRB m *
            Complex.exp (Complex.I * (Ψ l : ℂ)) := Finset.sum_comm

/-- **Counterexample showing that the matrix factor order in line 1 of Eq. (1) disagrees with
line 2 (`outage24.tex`, lines 262–265)**: for $M' = 2$, unit correlation $a_{l,s} = 1$,
$\mathbf{h}_{UR} = (1, 1)$, $\mathbf{h}_{RB} = (1, 0)$, phases $\Psi = (0, \pi)$, $x = 1$, and
$N_U = 0$, the triple sum of line 2 (`receivedSignal`) evaluates to $4$, whereas the literal
matrix product $\mathbf{h}_{UR}^T \mathbf{C}^{\circ 1/2} \Psi \mathbf{C}^{\circ 1/2}
\mathbf{h}_{RB} x + N_U$ of line 1 evaluates to $0 \neq 4$. -/
theorem counterexample_eq_one_matrixBilinear :
    let a : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let hUR : Fin 2 → ℂ := fun _ ↦ 1
    let hRB : Fin 2 → ℂ := fun m ↦ if m = 0 then 1 else 0
    let Ψ : Fin 2 → ℝ := fun l ↦ if l = 0 then 0 else Real.pi
    IsCorrelationMatrix a ∧
      receivedSignal a hUR hRB Ψ 1 0 = 4 ∧
      dotProduct hUR ((corrSqrtMatrix a * phaseDiagMatrix Ψ * corrSqrtMatrix a).mulVec hRB) *
          1 + 0 = 0 ∧
      dotProduct hUR ((corrSqrtMatrix a * phaseDiagMatrix Ψ * corrSqrtMatrix a).mulVec hRB) *
          1 + 0 ≠ receivedSignal a hUR hRB Ψ 1 0 := by
  intro a hUR hRB Ψ
  have hcorr : IsCorrelationMatrix a := isCorrelationMatrix_const_one 2
  have hrec : receivedSignal a hUR hRB Ψ 1 0 = 4 := by
    unfold receivedSignal channelTransferSum a hUR hRB Ψ
    simp
    norm_num
  have hprinted :
      dotProduct hUR ((corrSqrtMatrix a * phaseDiagMatrix Ψ * corrSqrtMatrix a).mulVec hRB) *
          1 + 0 = 0 := by
    rw [printedMatrixBilinear_eq hcorr.nonneg hcorr.symm]
    unfold a hUR hRB Ψ
    simp [Fin.sum_univ_two, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  refine ⟨hcorr, hrec, hprinted, ?_⟩
  rw [hrec, hprinted]
  norm_num

/-! ### Section III.A: CSI Model -/

/-- Line-of-sight channel coefficient $h_{UR_{k,j}}^e = g_{UR_{k,j}} e^{-i \theta_{k,j}^e}
\sqrt{d_{UR_{k,j}}^{-\delta_{k,j}}}$ for the $U$-to-$R_{k,j}$ link through reflecting element $e$
(`outage24.tex`, Eq. (2), line 280). -/
@[nolint defsWithUnderscore]
def channelUR {M' : ℕ} (gUR : ℂ) (dUR δ : ℝ) (θ : Fin M' → ℝ) (e : Fin M') : ℂ :=
  gUR * Complex.exp (-Complex.I * (θ e : ℂ)) * (Real.sqrt (dUR ^ (-δ)) : ℂ)

theorem channelUR_def {M' : ℕ} (gUR : ℂ) (dUR δ : ℝ) (θ : Fin M' → ℝ) (e : Fin M') :
    channelUR gUR dUR δ θ e =
      gUR * Complex.exp (-Complex.I * (θ e : ℂ)) * (Real.sqrt (dUR ^ (-δ)) : ℂ) := by rfl

/-- Line-of-sight channel coefficient $h_{R_{k,j}B}^e = g_{R_{k,j}B} e^{-i \Phi_{k,j}^e}
\sqrt{d_{R_{k,j}B}^{-\delta_{k,j}}}$ for the $R_{k,j}$-to-$B$ link through reflecting element $e$
(`outage24.tex`, Eq. (2), line 281). -/
@[nolint defsWithUnderscore]
def channelRB {M' : ℕ} (gRB : ℂ) (dRB δ : ℝ) (Φ : Fin M' → ℝ) (e : Fin M') : ℂ :=
  gRB * Complex.exp (-Complex.I * (Φ e : ℂ)) * (Real.sqrt (dRB ^ (-δ)) : ℂ)

theorem channelRB_def {M' : ℕ} (gRB : ℂ) (dRB δ : ℝ) (Φ : Fin M' → ℝ) (e : Fin M') :
    channelRB gRB dRB δ Φ e =
      gRB * Complex.exp (-Complex.I * (Φ e : ℂ)) * (Real.sqrt (dRB ^ (-δ)) : ℂ) := by rfl

/-- Phase-weighted correlation term
$\zeta_{l,s,m,U}^{k,j} =
\sqrt{a_{l,s(k,j)} a_{l,m(k,j)} (d_{UR_{k,j}} d_{R_{k,j}B})^{-\delta_{k,j}}}
e^{i(\Psi_{m(k,j)} - \theta_{k,j}^s - \Phi_{k,j}^m)}$
(`outage24.tex`, lines 291 and 324–325). -/
@[nolint defsWithUnderscore]
def zetaTerm {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ)
    (l s m : Fin M') : ℂ :=
  (Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) *
    Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ))

theorem zetaTerm_def {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ)
    (l s m : Fin M') :
    zetaTerm a dUR dRB δ Ψ θ Φ l s m =
      (Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) *
        Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ)) := by rfl

/-- End-to-end effective channel coefficient $h_{U(R_{k,j})}$ at user $U$ through RIS block
$R_{k,j}$ (`outage24.tex`, Eq. (3), lines 290–292). -/
@[nolint defsWithUnderscore]
def effectiveChannel {M' : ℕ} (gUR gRB : ℂ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) : ℂ :=
  gUR * gRB * ∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M', zetaTerm a dUR dRB δ Ψ θ Φ l s m

theorem effectiveChannel_def {M' : ℕ} (gUR gRB : ℂ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) :
    effectiveChannel gUR gRB a dUR dRB δ Ψ θ Φ =
      gUR * gRB *
        ∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M', zetaTerm a dUR dRB δ Ψ θ Φ l s m := by rfl

/-- **Derivation of Eq. (3) from Eqs. (1) and (2)**:
substituting the LoS channel vectors $h_{UR_{k,j}}^s$ and $h_{R_{k,j}B}^m$ from Eq. (2) into the
received-signal channel transfer sum of Eq. (1) yields the effective channel coefficient
$h_{U(R_{k,j})}$ of Eq. (3) whenever $a_{l,s} \ge 0$, $d_{UR_{k,j}} > 0$, and
$d_{R_{k,j}B} > 0$. -/
theorem effectiveChannel_eq_sum_channelURIS {M' : ℕ} (gUR gRB : ℂ) {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR) (hdRB : 0 < dRB) (δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) :
    channelTransferSum a (channelUR gUR dUR δ θ) (channelRB gRB dRB δ Φ) Ψ =
      effectiveChannel gUR gRB a dUR dRB δ Ψ θ Φ := by
  unfold channelTransferSum effectiveChannel channelUR channelRB zetaTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have ha_mul : 0 ≤ a l s * a l m := mul_nonneg (ha l s) (ha l m)
  have hdUR_pow : 0 ≤ dUR ^ (-δ) := Real.rpow_nonneg hdUR.le (-δ)
  have hdRB_pow : 0 ≤ dRB ^ (-δ) := Real.rpow_nonneg hdRB.le (-δ)
  have hsqrt :
      (Real.sqrt (a l s * a l m) : ℂ) * (Real.sqrt (dUR ^ (-δ)) : ℂ) *
          (Real.sqrt (dRB ^ (-δ)) : ℂ) =
        (Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_mul ha_mul,
      ← Real.sqrt_mul (mul_nonneg ha_mul hdUR_pow), mul_assoc (a l s * a l m),
      ← Real.mul_rpow hdUR.le hdRB.le]
  have hexp :
      Complex.exp (-Complex.I * (θ s : ℂ)) * Complex.exp (-Complex.I * (Φ m : ℂ)) *
          Complex.exp (Complex.I * (Ψ m : ℂ)) =
        Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (Real.sqrt (a l s * a l m) : ℂ) *
        (gUR * Complex.exp (-Complex.I * (θ s : ℂ)) * (Real.sqrt (dUR ^ (-δ)) : ℂ)) *
        (gRB * Complex.exp (-Complex.I * (Φ m : ℂ)) * (Real.sqrt (dRB ^ (-δ)) : ℂ)) *
        Complex.exp (Complex.I * (Ψ m : ℂ)) =
      gUR * gRB *
        ((Real.sqrt (a l s * a l m) : ℂ) * (Real.sqrt (dUR ^ (-δ)) : ℂ) *
          (Real.sqrt (dRB ^ (-δ)) : ℂ)) *
        (Complex.exp (-Complex.I * (θ s : ℂ)) * Complex.exp (-Complex.I * (Φ m : ℂ)) *
          Complex.exp (Complex.I * (Ψ m : ℂ))) := by ring
    _ = gUR * gRB * ((Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) *
          Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ))) := by
      rw [hsqrt, hexp, mul_assoc]

/-! ### Section III.B: SNR Model -/

/-- Instantaneous single-link SNR $\iota_{UR_{k,j}} = \frac{P \nu |h_{UR_{k,j}}^e|^2}{N_0}$ between
user $U$ and element $e$ of RIS block $R_{k,j}$ (`outage24.tex`, Eq. (4), line 309). -/
@[nolint defsWithUnderscore]
def linkSNR (P ν N0 : ℝ) (hURe : ℂ) : ℝ :=
  P * ν * ‖hURe‖ ^ 2 / N0

theorem linkSNR_def (P ν N0 : ℝ) (hURe : ℂ) :
    linkSNR P ν N0 hURe = P * ν * ‖hURe‖ ^ 2 / N0 := by rfl

/-- Evaluating `linkSNR` on the LoS channel coefficient $h_{UR_{k,j}}^e$ of Eq. (2) yields
$\frac{P \nu |g_{UR_{k,j}}|^2 d_{UR_{k,j}}^{-\delta_{k,j}}}{N_0}$,
independent of the element phase $\theta_{k,j}^e$ (`outage24.tex`, lines 308–311). -/
theorem linkSNR_channelUR {M' : ℕ} (P ν N0 : ℝ) (gUR : ℂ) {dUR : ℝ} (hdUR : 0 < dUR) (δ : ℝ)
    (θ : Fin M' → ℝ) (e : Fin M') :
    linkSNR P ν N0 (channelUR gUR dUR δ θ e) = P * ν * ‖gUR‖ ^ 2 * dUR ^ (-δ) / N0 := by
  unfold linkSNR channelUR
  have hnorm_exp : ‖Complex.exp (-Complex.I * (θ e : ℂ))‖ = 1 := by
    rw [show -Complex.I * (θ e : ℂ) = ((-θ e : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ e)
  have hd : 0 ≤ dUR ^ (-δ) := Real.rpow_nonneg hdUR.le (-δ)
  have hnorm_sqrt : ‖(Real.sqrt (dUR ^ (-δ)) : ℂ)‖ ^ 2 = dUR ^ (-δ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd]
  rw [norm_mul, norm_mul, hnorm_exp, mul_one, mul_pow, hnorm_sqrt]
  ring

/-- Scaled power-to-noise ratio $\Omega = \frac{P \nu}{N_0}$ (`outage24.tex`, Eq. (6), line 324). -/
@[nolint defsWithUnderscore]
def snrScale (P ν N0 : ℝ) : ℝ := P * ν / N0

theorem snrScale_def (P ν N0 : ℝ) : snrScale P ν N0 = P * ν / N0 := by rfl

/-- End-to-end instantaneous SNR
$\overline{\iota}_{U(R_{k,j})} = \frac{P \nu |h_{U(R_{k,j})}|^2}{N_0}$
corresponding to block $j$ of RIS $k$ (`outage24.tex`, Eq. (5),
lines 319–321). -/
@[nolint defsWithUnderscore]
def pathSNR {M' : ℕ} (P ν N0 : ℝ) (gUR gRB : ℂ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) : ℝ :=
  P * ν * ‖effectiveChannel gUR gRB a dUR dRB δ Ψ θ Φ‖ ^ 2 / N0

theorem pathSNR_def {M' : ℕ} (P ν N0 : ℝ) (gUR gRB : ℂ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) :
    pathSNR P ν N0 gUR gRB a dUR dRB δ Ψ θ Φ =
      P * ν * ‖effectiveChannel gUR gRB a dUR dRB δ Ψ θ Φ‖ ^ 2 / N0 := by rfl

/-- **Eq. (5)**: the end-to-end instantaneous SNR factors as
$\overline{\iota}_{U(R_{k,j})} = \Omega \cdot |g_{UR_{k,j}}|^2 |g_{R_{k,j}B}|^2
\left|\sum_{l=1}^{M'}\sum_{s=1}^{M'}\sum_{m=1}^{M'} \zeta_{l,s,m,U}^{k,j}\right|^2$
(`outage24.tex`, lines 319–321). -/
theorem pathSNR_eq_finalsnr {M' : ℕ} (P ν N0 : ℝ) (gUR gRB : ℂ) (a : Fin M' → Fin M' → ℝ)
    (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    pathSNR P ν N0 gUR gRB a dUR dRB δ Ψ θ Φ =
      snrScale P ν N0 * ‖gUR‖ ^ 2 * ‖gRB‖ ^ 2 *
        ‖∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M', zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2 := by
  unfold pathSNR snrScale effectiveChannel
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  ring

/-- Squared modulus of each triple-sum summand:
$|\zeta_{l,s,m,U}^{k,j}|^2 = a_{l,s(k,j)} a_{l,m(k,j)} (d_{UR_{k,j}} d_{R_{k,j}B})^{-\delta_{k,j}}$
whenever $a_{l,s} \ge 0$, $d_{UR_{k,j}} > 0$, and $d_{R_{k,j}B} > 0$
(`outage24.tex`, line 332). -/
theorem normSq_zetaTerm {M' : ℕ} {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s)
    {dUR dRB : ℝ} (hdUR : 0 < dUR) (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ)
    (l s m : Fin M') :
    ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2 = a l s * a l m * (dUR * dRB) ^ (-δ) := by
  unfold zetaTerm
  have hnorm_exp : ‖Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (Ψ m - θ s - Φ m)
  have hnonneg : 0 ≤ a l s * a l m * (dUR * dRB) ^ (-δ) :=
    mul_nonneg (mul_nonneg (ha l s) (ha l m)) (Real.rpow_nonneg (mul_pos hdUR hdRB).le (-δ))
  rw [norm_mul, hnorm_exp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]

/-- Cross-correlation cosine term
$\eta_{l,s,m,l',s',m',U}^{k,j} = \sqrt{a_{l,s(k,j)} a_{l,m(k,j)} a_{l',s'(k,j)} a_{l',m'(k,j)}}
(d_{UR_{k,j}} d_{R_{k,j}B})^{-\delta_{k,j}}
\cos\big((\Psi_{m(k,j)} - \theta_{k,j}^s - \Phi_{k,j}^m) -
(\Psi_{m'(k,j)} - \theta_{k,j}^{s'} - \Phi_{k,j}^{m'})\big)$
(`outage24.tex`, Eq. (8), lines 334–336). -/
@[nolint defsWithUnderscore]
def etaTerm {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ)
    (l s m l' s' m' : Fin M') : ℝ :=
  Real.sqrt (a l s * a l m * a l' s' * a l' m') * (dUR * dRB) ^ (-δ) *
    Real.cos ((Ψ m - θ s - Φ m) - (Ψ m' - θ s' - Φ m'))

theorem etaTerm_def {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ)
    (l s m l' s' m' : Fin M') :
    etaTerm a dUR dRB δ Ψ θ Φ l s m l' s' m' =
      Real.sqrt (a l s * a l m * a l' s' * a l' m') * (dUR * dRB) ^ (-δ) *
        Real.cos ((Ψ m - θ s - Φ m) - (Ψ m' - θ s' - Φ m')) := by rfl

/-- Symmetry of `etaTerm` under swapping $(l, s, m)$ and $(l', s', m')$. -/
theorem etaTerm_symm {M' : ℕ} (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ)
    (l s m l' s' m' : Fin M') :
    etaTerm a dUR dRB δ Ψ θ Φ l' s' m' l s m = etaTerm a dUR dRB δ Ψ θ Φ l s m l' s' m' := by
  unfold etaTerm
  rw [show a l' s' * a l' m' * a l s * a l m = a l s * a l m * a l' s' * a l' m' by ring,
    ← Real.cos_neg,
    show -((Ψ m' - θ s' - Φ m') - (Ψ m - θ s - Φ m)) =
      (Ψ m - θ s - Φ m) - (Ψ m' - θ s' - Φ m') by ring]

/-- Diagonal specialization of `etaTerm`: when $(l, s, m) = (l', s', m')$,
$\eta_{l,s,m,l,s,m,U}^{k,j} = |\zeta_{l,s,m,U}^{k,j}|^2$
(`outage24.tex`, lines 332–336). -/
theorem etaTerm_self_eq_normSq_zetaTerm {M' : ℕ} {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR) (hdRB : 0 < dRB) (δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) (l s m : Fin M') :
    etaTerm a dUR dRB δ Ψ θ Φ l s m l s m = ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2 := by
  rw [etaTerm_def, normSq_zetaTerm ha hdUR hdRB, sub_self, Real.cos_zero, mul_one,
    show a l s * a l m * a l s * a l m = (a l s * a l m) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (ha l s) (ha l m))]

/-- **Eq. (8) (`outage24.tex`, lines 334–336)**: $\eta_{l,s,m,l',s',m',U}^{k,j}$ equals the real
part of the Hermitian inner product $\zeta_{l,s,m,U}^{k,j} \overline{\zeta_{l',s',m',U}^{k,j}}$. -/
theorem re_zetaTerm_mul_conj_eq_etaTerm {M' : ℕ} {a : Fin M' → Fin M' → ℝ}
    (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR) (hdRB : 0 < dRB) (δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) (l s m l' s' m' : Fin M') :
    (zetaTerm a dUR dRB δ Ψ θ Φ l s m * starRingEnd ℂ (zetaTerm a dUR dRB δ Ψ θ Φ l' s' m')).re =
      etaTerm a dUR dRB δ Ψ θ Φ l s m l' s' m' := by
  unfold zetaTerm etaTerm
  have hd : 0 ≤ (dUR * dRB) ^ (-δ) := Real.rpow_nonneg (mul_pos hdUR hdRB).le (-δ)
  have ha1 : 0 ≤ a l s * a l m := mul_nonneg (ha l s) (ha l m)
  have ha2 : 0 ≤ a l' s' * a l' m' := mul_nonneg (ha l' s') (ha l' m')
  have hsqrt :
      Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) *
          Real.sqrt (a l' s' * a l' m' * (dUR * dRB) ^ (-δ)) =
        Real.sqrt (a l s * a l m * a l' s' * a l' m') * (dUR * dRB) ^ (-δ) := by
    rw [Real.sqrt_mul ha1, Real.sqrt_mul ha2,
      show Real.sqrt (a l s * a l m) * Real.sqrt ((dUR * dRB) ^ (-δ)) *
          (Real.sqrt (a l' s' * a l' m') * Real.sqrt ((dUR * dRB) ^ (-δ))) =
        (Real.sqrt (a l s * a l m) * Real.sqrt (a l' s' * a l' m')) *
          (Real.sqrt ((dUR * dRB) ^ (-δ)) * Real.sqrt ((dUR * dRB) ^ (-δ))) by ring,
      ← Real.sqrt_mul ha1, Real.mul_self_sqrt hd, ← mul_assoc]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  have hprod :
      ((Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) *
          Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ))) *
        ((Real.sqrt (a l' s' * a l' m' * (dUR * dRB) ^ (-δ)) : ℂ) *
          Complex.exp (-Complex.I * ((Ψ m' - θ s' - Φ m' : ℝ) : ℂ))) =
      ((Real.sqrt (a l s * a l m * a l' s' * a l' m') * (dUR * dRB) ^ (-δ) : ℝ) : ℂ) *
        Complex.exp (((((Ψ m - θ s - Φ m) - (Ψ m' - θ s' - Φ m') : ℝ) : ℂ) * Complex.I)) := by
    rw [show ((Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) *
            Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ))) *
          ((Real.sqrt (a l' s' * a l' m' * (dUR * dRB) ^ (-δ)) : ℂ) *
            Complex.exp (-Complex.I * ((Ψ m' - θ s' - Φ m' : ℝ) : ℂ))) =
        ((Real.sqrt (a l s * a l m * (dUR * dRB) ^ (-δ)) : ℂ) *
          (Real.sqrt (a l' s' * a l' m' * (dUR * dRB) ^ (-δ)) : ℂ)) *
        (Complex.exp (Complex.I * ((Ψ m - θ s - Φ m : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((Ψ m' - θ s' - Φ m' : ℝ) : ℂ))) by ring,
      ← Complex.ofReal_mul, hsqrt, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Strict lexicographic ordering on index triples $(l, s, m) <_{\mathrm{lex}} (l', s', m')$ in
$(\mathrm{Fin}\ M')^3$, providing the canonical half-off-diagonal index set $\Xi_{\mathrm{lex}}$
for the repaired Eq. (7). -/
@[nolint defsWithUnderscore]
def xiLexFinset (M' : ℕ) : Finset ((Fin M' × Fin M' × Fin M') × (Fin M' × Fin M' × Fin M')) :=
  Finset.univ.filter fun p ↦
    p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2.1 < p.2.2.1) ∨
      (p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.1 ∧ p.1.2.2 < p.2.2.2)

/-- Full off-diagonal index set $\{(u, v) \in ((\mathrm{Fin}\ M')^3)^2 \mid u \neq v\}$. -/
@[nolint defsWithUnderscore]
def xiOffDiagFinset (M' : ℕ) :
    Finset ((Fin M' × Fin M' × Fin M') × (Fin M' × Fin M' × Fin M')) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

private lemma lex_trichotomy {M' : ℕ} (u v : Fin M' × Fin M' × Fin M') :
    u = v ∨ u ∈ {x | (x, v) ∈ xiLexFinset M'} ∨ v ∈ {x | (x, u) ∈ xiLexFinset M'} := by
  rcases lt_trichotomy u.1 v.1 with h1 | h1 | h1
  · exact Or.inr (Or.inl (by simp [xiLexFinset, h1]))
  · rcases lt_trichotomy u.2.1 v.2.1 with h2 | h2 | h2
    · exact Or.inr (Or.inl (by simp [xiLexFinset, h1, h2]))
    · rcases lt_trichotomy u.2.2 v.2.2 with h3 | h3 | h3
      · exact Or.inr (Or.inl (by simp [xiLexFinset, h1, h2, h3]))
      · left
        ext <;> simp [h1, h2, h3]
      · exact Or.inr (Or.inr (by simp [xiLexFinset, h1.symm, h2.symm, h3]))
    · exact Or.inr (Or.inr (by simp [xiLexFinset, h1.symm, h2]))
  · exact Or.inr (Or.inr (by simp [xiLexFinset, h1]))

private lemma not_lex_symm {M' : ℕ} {u v : Fin M' × Fin M' × Fin M'}
    (h : (u, v) ∈ xiLexFinset M') : (v, u) ∉ xiLexFinset M' := by
  simp only [xiLexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  omega

private lemma ne_of_mem_xiLexFinset {M' : ℕ} {u v : Fin M' × Fin M' × Fin M'}
    (h : (u, v) ∈ xiLexFinset M') : u ≠ v := by
  intro heq
  subst heq
  exact not_lex_symm h h

private lemma sum_offDiag_eq_two_mul_sum_xiLexFinset {M' : ℕ}
    (f : (Fin M' × Fin M' × Fin M') → (Fin M' × Fin M' × Fin M') → ℝ)
    (hsym : ∀ u v, f u v = f v u) :
    ∑ p ∈ xiOffDiagFinset M', f p.1 p.2 =
      2 * ∑ p ∈ xiLexFinset M', f p.1 p.2 := by
  let S₁ := xiLexFinset M'
  let S₂ := (xiLexFinset M').map ⟨Prod.swap, Prod.swap_injective⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₂, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.swap] at hp2
    rcases hp2 with ⟨⟨u, v⟩, huv, rfl⟩
    exact not_lex_symm huv hp1
  have hunion : S₁ ∪ S₂ = xiOffDiagFinset M' := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_map, Function.Embedding.coeFn_mk,
      Prod.swap, xiOffDiagFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨⟨a, b⟩, hab, hpair⟩)
      · exact ne_of_mem_xiLexFinset h
      · cases hpair
        exact (ne_of_mem_xiLexFinset hab).symm
    · intro hne
      rcases lex_trichotomy u v with rfl | h | h
      · exact (hne rfl).elim
      · exact Or.inl h
      · exact Or.inr ⟨(v, u), h, rfl⟩
  rw [← hunion, Finset.sum_union hdisj]
  have hmap : ∑ p ∈ S₂, f p.1 p.2 = ∑ p ∈ S₁, f p.1 p.2 := by
    simp only [S₂, Finset.sum_map, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun p _ ↦ hsym p.2 p.1
  rw [hmap, two_mul]

private lemma norm_sq_sum_eq_diag_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) :
    ‖∑ i : ι, z i‖ ^ 2 =
      (∑ i : ι, ‖z i‖ ^ 2) +
        ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2),
          (z p.1 * starRingEnd ℂ (z p.2)).re := by
  have hnorm : ‖∑ i : ι, z i‖ ^ 2 = ((∑ i : ι, z i) * starRingEnd ℂ (∑ j : ι, z j)).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  rw [hnorm, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ι × ι)))
    (p := fun p : ι × ι ↦ p.1 = p.2)
    (f := fun p : ι × ι ↦ (z p.1 * starRingEnd ℂ (z p.2)).re)).symm
  rw [hsplit]
  congr 1
  have hdiag :
      ∑ x ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2),
          (z x.1 * starRingEnd ℂ (z x.2)).re =
        ∑ i : ι, ‖z i‖ ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb (h : a1 = b1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext <;> simp [h, ← ha, ← hb]
    · intro i _
      exact ⟨(i, i), by simp, rfl⟩
    · rintro ⟨a1, a2⟩ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [← ha, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact hdiag

/-- **Repaired Eq. (7) (off-diagonal form)**:
expanding the squared modulus of the triple sum in Eq. (5) over all
off-diagonal pairs $(l, s, m) \neq (l', s', m')$ yields the diagonal sum plus the off-diagonal sum
of $\eta_{l,s,m,l',s',m',U}^{k,j}$. -/
theorem pathSNR_eq_finalsnr2_offDiag {M' : ℕ} (P ν N0 : ℝ) (gUR gRB : ℂ)
    {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR)
    (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    pathSNR P ν N0 gUR gRB a dUR dRB δ Ψ θ Φ =
      snrScale P ν N0 * ‖gUR‖ ^ 2 * ‖gRB‖ ^ 2 *
        ((∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
            ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2) +
          ∑ p ∈ xiOffDiagFinset M',
            etaTerm a dUR dRB δ Ψ θ Φ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [pathSNR_eq_finalsnr]
  congr 1
  let z : (Fin M' × Fin M' × Fin M') → ℂ := fun u ↦ zetaTerm a dUR dRB δ Ψ θ Φ u.1 u.2.1 u.2.2
  have hsum_z :
      (∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M', zetaTerm a dUR dRB δ Ψ θ Φ l s m) =
        ∑ u : Fin M' × Fin M' × Fin M', z u := by
    simp only [z, Fintype.sum_prod_type]
  have hsum_norm :
      (∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M', ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2) =
        ∑ u : Fin M' × Fin M' × Fin M', ‖z u‖ ^ 2 := by
    simp only [z, Fintype.sum_prod_type]
  rw [hsum_z, hsum_norm, norm_sq_sum_eq_diag_add_offDiag]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact re_zetaTerm_mul_conj_eq_etaTerm ha hdUR hdRB δ Ψ θ Φ
    p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2

/-- **Repaired Eq. (7) (strict lexicographic half-off-diagonal form)**:
expanding the squared modulus of the triple sum in Eq. (5) over strict
lexicographic pairs $(l, s, m) <_{\mathrm{lex}} (l', s', m')$ yields the diagonal sum plus
$2 \sum_{(l,s,m) <_{\mathrm{lex}} (l',s',m')} \eta_{l,s,m,l',s',m',U}^{k,j}$
(`outage24.tex`, lines 327–336). -/
theorem pathSNR_eq_finalsnr2_lex {M' : ℕ} (P ν N0 : ℝ) (gUR gRB : ℂ)
    {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR)
    (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    pathSNR P ν N0 gUR gRB a dUR dRB δ Ψ θ Φ =
      snrScale P ν N0 * ‖gUR‖ ^ 2 * ‖gRB‖ ^ 2 *
        ((∑ l : Fin M', ∑ s : Fin M', ∑ m : Fin M',
            ‖zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2) +
          2 * ∑ p ∈ xiLexFinset M',
            etaTerm a dUR dRB δ Ψ θ Φ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [pathSNR_eq_finalsnr2_offDiag P ν N0 gUR gRB ha hdUR hdRB δ Ψ θ Φ]
  congr 2
  exact sum_offDiag_eq_two_mul_sum_xiLexFinset
    (fun u v ↦ etaTerm a dUR dRB δ Ψ θ Φ u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)
    (fun u v ↦ (etaTerm_symm a dUR dRB δ Ψ θ Φ u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).symm)

/-! #### Errata counterexample for the printed index set $\Xi$ in Eq. (9) -/

/-- Union interpretation of the four conditions printed for $\Xi$ in Eq. (9)
(`outage24.tex`, lines 339–344):
1. $(l \neq l') \land (s \neq s') \land (m \neq m')$,
2. $m < l'$,
3. $(m = l') \land (l < s) \land (m' \le s')$,
4. $(m \le l') \land (l \le s) \land (m' > s')$. -/
@[nolint defsWithUnderscore]
def printedXiUnion (M' : ℕ) :
    Finset ((Fin M' × Fin M' × Fin M') × (Fin M' × Fin M' × Fin M')) :=
  Finset.univ.filter fun p ↦
    (p.1.1 ≠ p.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧ p.1.2.2 ≠ p.2.2.2) ∨
      p.1.2.2 < p.2.1 ∨
      (p.1.2.2 = p.2.1 ∧ p.1.1 < p.1.2.1 ∧ p.2.2.2 ≤ p.2.2.1) ∨
      (p.1.2.2 ≤ p.2.1 ∧ p.1.1 ≤ p.1.2.1 ∧ p.2.2.1 < p.2.2.2)

/-- Intersection-with-first-clause interpretation of the four conditions printed for $\Xi$ in
Eq. (9) (`outage24.tex`, lines 339–344), requiring $(l \neq l') \land (s \neq s') \land (m \neq m')$
together with one of the three ordering branches. -/
@[nolint defsWithUnderscore]
def printedXiInter (M' : ℕ) :
    Finset ((Fin M' × Fin M' × Fin M') × (Fin M' × Fin M' × Fin M')) :=
  Finset.univ.filter fun p ↦
    (p.1.1 ≠ p.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧ p.1.2.2 ≠ p.2.2.2) ∧
      (p.1.2.2 < p.2.1 ∨
        (p.1.2.2 = p.2.1 ∧ p.1.1 < p.1.2.1 ∧ p.2.2.2 ≤ p.2.2.1) ∨
        (p.1.2.2 ≤ p.2.1 ∧ p.1.1 ≤ p.1.2.1 ∧ p.2.2.1 < p.2.2.2))

/-- **Counterexample to Eq. (7) under the printed index set $\Xi$ of
Eq. (9)**: for $M' = 2$ with unit correlation $a_{l,s} = 1$, unit distances $d_{UR} = d_{RB} = 1$,
zero phases $\Psi = \theta = \Phi = 0$, unit gains $g_{UR} = g_{RB} = 1$, and $P = \nu = N_0 = 1$,
the true path SNR of Eq. (5) equals $64$, whereas the right-hand side of
Eq. (7) evaluated over `printedXiUnion 2` or `printedXiInter 2` does not equal $64$. -/
theorem counterexample_finalsnr2_printedXi :
    let a : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let zeroPhase : Fin 2 → ℝ := fun _ ↦ 0
    IsCorrelationMatrix a ∧
      pathSNR 1 1 1 1 1 a 1 1 2 zeroPhase zeroPhase zeroPhase = 64 ∧
      snrScale 1 1 1 * ‖(1 : ℂ)‖ ^ 2 * ‖(1 : ℂ)‖ ^ 2 *
        ((∑ l : Fin 2, ∑ s : Fin 2, ∑ m : Fin 2,
            ‖zetaTerm a 1 1 2 zeroPhase zeroPhase zeroPhase l s m‖ ^ 2) +
          2 * ∑ p ∈ printedXiUnion 2,
            etaTerm a 1 1 2 zeroPhase zeroPhase zeroPhase
              p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) ≠ 64 ∧
      snrScale 1 1 1 * ‖(1 : ℂ)‖ ^ 2 * ‖(1 : ℂ)‖ ^ 2 *
        ((∑ l : Fin 2, ∑ s : Fin 2, ∑ m : Fin 2,
            ‖zetaTerm a 1 1 2 zeroPhase zeroPhase zeroPhase l s m‖ ^ 2) +
          2 * ∑ p ∈ printedXiInter 2,
            etaTerm a 1 1 2 zeroPhase zeroPhase zeroPhase
              p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) ≠ 64 := by
  intro a zeroPhase
  have hcorr : IsCorrelationMatrix a := isCorrelationMatrix_const_one 2
  have hzeta : ∀ l s m : Fin 2,
      zetaTerm a 1 1 2 zeroPhase zeroPhase zeroPhase l s m = 1 := by
    intro l s m
    unfold zetaTerm a zeroPhase
    simp
  have heta : ∀ l s m l' s' m' : Fin 2,
      etaTerm a 1 1 2 zeroPhase zeroPhase zeroPhase l s m l' s' m' = 1 := by
    intro l s m l' s' m'
    unfold etaTerm a zeroPhase
    simp
  have hsnr : pathSNR 1 1 1 1 1 a 1 1 2 zeroPhase zeroPhase zeroPhase = 64 := by
    rw [pathSNR_eq_finalsnr]
    simp only [snrScale, hzeta, norm_one, one_pow, mul_one, div_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  have hcard_union : (printedXiUnion 2).card = 32 := by decide
  have hcard_inter : (printedXiInter 2).card = 4 := by decide
  refine ⟨hcorr, hsnr, ?_, ?_⟩
  · simp only [snrScale, hzeta, heta, norm_one, one_pow, mul_one, div_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hcard_union, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  · simp only [snrScale, hzeta, heta, norm_one, one_pow, mul_one, div_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hcard_inter, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num

/-! ### Section III.C: Element Failure Model (Proposition 1) -/

/-- Per-element operational indicator $1_{k,j}^e \in \{0, 1\}$ on the random failed-element set
$S \subseteq \{0, \dots, M'-1\}$: equals $1$ if element $e$ does not fail ($e \notin S$) and $0$ if
element $e$ fails ($e \in S$) (`outage24.tex`, line 347). -/
@[nolint defsWithUnderscore]
def elementIndicator (e : ℕ) (S : Set ℕ) [Decidable (e ∈ S)] : ℕ :=
  if e ∈ S then 0 else 1

@[simp]
theorem elementIndicator_eq_zero_iff (e : ℕ) (S : Set ℕ) [Decidable (e ∈ S)] :
    elementIndicator e S = 0 ↔ e ∈ S := by
  unfold elementIndicator
  split_ifs with h <;> simp [h]

@[simp]
theorem elementIndicator_eq_one_iff (e : ℕ) (S : Set ℕ) [Decidable (e ∈ S)] :
    elementIndicator e S = 1 ↔ e ∉ S := by
  unfold elementIndicator
  split_ifs with h <;> simp [h]

/-- Random variable $Q(S) = |S|$ counting the number of failed elements in a RIS block of size $M'$
under the product Bernoulli measure `setBer(Set.Iio M', p)` (`outage24.tex`, line 347). -/
@[nolint defsWithUnderscore]
def failedElementCount (S : Set ℕ) : ℕ := S.ncard

theorem failedElementCount_def (S : Set ℕ) : failedElementCount S = S.ncard := by rfl

/-- Closed-form binomial probability mass function
$P_{Q;M'}(q) = \binom{M'}{q} p^q (1 - p)^{M' - q}$
giving the probability that $q$ out of $M'$ RIS elements fail (`outage24.tex`, Eq. (10),
line 350). -/
@[nolint defsWithUnderscore]
def elementFailurePMF (M' : ℕ) (p : ℝ) (q : ℕ) : ℝ :=
  (M'.choose q : ℝ) * p ^ q * (1 - p) ^ (M' - q)

theorem elementFailurePMF_def (M' : ℕ) (p : ℝ) (q : ℕ) :
    elementFailurePMF M' p q = (M'.choose q : ℝ) * p ^ q * (1 - p) ^ (M' - q) := by rfl

/-- Nonnegativity of `elementFailurePMF M' p q` for $p \in [0, 1]$. -/
theorem elementFailurePMF_nonneg (M' : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℕ) :
    0 ≤ elementFailurePMF M' p q := by
  unfold elementFailurePMF
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Vanishing of `elementFailurePMF M' p q` when $q > M'$. -/
@[simp]
theorem elementFailurePMF_of_gt {M' q : ℕ} (hq : M' < q) (p : ℝ) :
    elementFailurePMF M' p q = 0 := by
  unfold elementFailurePMF
  rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, zero_mul, zero_mul]

/-- At $p = 0$ (no element failure), `elementFailurePMF M' 0 q` is $1$ at $q = 0$ and $0$ for
$q \ge 1$. -/
@[simp]
theorem elementFailurePMF_zero_prob (M' q : ℕ) :
    elementFailurePMF M' 0 q = if q = 0 then 1 else 0 := by
  unfold elementFailurePMF
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · simp [zero_pow hq, hq]

/-- At $p = 1$ (certain element failure), `elementFailurePMF M' 1 q` is $1$ at $q = M'$ and $0$ for
$q < M'$. -/
theorem elementFailurePMF_one_prob {M' q : ℕ} (hq : q ≤ M') :
    elementFailurePMF M' 1 q = if q = M' then 1 else 0 := by
  unfold elementFailurePMF
  rcases eq_or_ne q M' with rfl | hne
  · simp
  · have hsub : M' - q ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hq hne)
    simp [zero_pow hsub, hne]

/-- **Proposition 1 (`outage24.tex`, lines 348–355, product Bernoulli measure form)**:
under the product probability measure `setBer(Set.Iio M', p)` of $M'$ independent Bernoulli($p$)
element failure trials on `Set.Iio M'`, the pushforward probability that the failed-element count
$Q = \mathrm{failedElementCount}$ equals $q$ is
$P_{Q;M'}(q) = \binom{M'}{q} p^q (1 - p)^{M' - q}$. -/
theorem prop_one_element_failure_pmf (M' : ℕ) (p : unitInterval) (q : ℕ) :
    ((setBer(Set.Iio M', p)).map failedElementCount).real {q} =
      elementFailurePMF M' (p : ℝ) q := by
  change (Bin(M', p)).real {q} = elementFailurePMF M' (p : ℝ) q
  rw [ProbabilityTheory.binomial_real_singleton, elementFailurePMF_def]

/-- **Proposition 1 (`outage24.tex`, lines 348–355, binomial distribution form)**:
the binomial distribution $\mathrm{Bin}(M', p)$ on $\mathbb{N}$ assigns probability mass
$\binom{M'}{q} p^q (1 - p)^{M' - q}$ to $\{q\}$. -/
theorem prop_one_binomial_pmf (M' : ℕ) (p : unitInterval) (q : ℕ) :
    (Bin(M', p)).real {q} = elementFailurePMF M' (p : ℝ) q := by
  rw [ProbabilityTheory.binomial_real_singleton, elementFailurePMF_def]

/-- The element failure probability mass function sums to $1$ over $q \in \{0, \dots, M'\}$. -/
theorem sum_elementFailurePMF_eq_one (M' : ℕ) (p : ℝ) :
    ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q = 1 := by
  have h := (add_pow p (1 - p) M').symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [elementFailurePMF_def]
  ring

/-! ### Section III.D: Path Selection -/

/-- **Existence of optimal RIS block (`outage24.tex`, Eq. (11), line 362)**:
for any nonempty RIS grid ($N \ge 1$, $J \ge 1$) and any user-to-RIS SNR profile
$\overline{\iota}_{UR} : \mathrm{Fin}\ N \times \mathrm{Fin}\ J \to \mathbb{R}$, there exists a
maximizing RIS block $(k^*, j^*) \in \mathrm{Fin}\ N \times \mathrm{Fin}\ J$ such that
$\overline{\iota}_{UR}(k, j) \le \overline{\iota}_{UR}(k^*, j^*)$ for all $(k, j)$. -/
theorem exists_argMax_risBlock {N J : ℕ} [NeZero N] [NeZero J]
    (snrUR : Fin N × Fin J → ℝ) :
    ∃ kj_star : Fin N × Fin J, ∀ kj : Fin N × Fin J, snrUR kj ≤ snrUR kj_star := by
  obtain ⟨kj_star, _, hmax⟩ := Finset.exists_max_image Finset.univ snrUR Finset.univ_nonempty
  exact ⟨kj_star, fun kj ↦ hmax kj (Finset.mem_univ kj)⟩

/-- Under positive link scaling $\frac{P \nu d_{UR}^{-\delta}}{N_0} > 0$, a RIS block $(k^*, j^*)$
maximizes the user-to-RIS link SNR $\iota_{UR_{k,j}} = \frac{P \nu |\tilde{g}_{UR_{k,j}}|^2
d_{UR}^{-\delta}}{N_0}$ if and only if it maximizes the channel power gain
$|\tilde{g}_{UR_{k,j}}|^2$, connecting Eq. (11) (line 362) to the maximum order-statistic CDF in
Eq. (22) (`outage24.tex`, lines 438–443). -/
theorem argMax_linkSNR_iff_argMax_gainSq {N J M' : ℕ} {P ν N0 dUR : ℝ} (hP : 0 < P)
    (hν : 0 < ν) (hN0 : 0 < N0) (hdUR : 0 < dUR) (δ : ℝ)
    (gUR : Fin N × Fin J → ℂ) (θ : Fin N × Fin J → Fin M' → ℝ) (e : Fin M')
    (kj_star : Fin N × Fin J) :
    (∀ kj : Fin N × Fin J,
      linkSNR P ν N0 (channelUR (gUR kj) dUR δ (θ kj) e) ≤
        linkSNR P ν N0 (channelUR (gUR kj_star) dUR δ (θ kj_star) e)) ↔
      (∀ kj : Fin N × Fin J, ‖gUR kj‖ ^ 2 ≤ ‖gUR kj_star‖ ^ 2) := by
  have hc : 0 < P * ν * dUR ^ (-δ) / N0 :=
    div_pos (mul_pos (mul_pos hP hν) (Real.rpow_pos_of_pos hdUR (-δ))) hN0
  constructor <;> intro h kj
  · have hkj := h kj
    rw [linkSNR_channelUR P ν N0 (gUR kj) hdUR δ (θ kj) e,
      linkSNR_channelUR P ν N0 (gUR kj_star) hdUR δ (θ kj_star) e,
      show P * ν * ‖gUR kj‖ ^ 2 * dUR ^ (-δ) / N0 =
        (P * ν * dUR ^ (-δ) / N0) * ‖gUR kj‖ ^ 2 by ring,
      show P * ν * ‖gUR kj_star‖ ^ 2 * dUR ^ (-δ) / N0 =
        (P * ν * dUR ^ (-δ) / N0) * ‖gUR kj_star‖ ^ 2 by ring] at hkj
    exact le_of_mul_le_mul_left hkj hc
  · rw [linkSNR_channelUR P ν N0 (gUR kj) hdUR δ (θ kj) e,
      linkSNR_channelUR P ν N0 (gUR kj_star) hdUR δ (θ kj_star) e,
      show P * ν * ‖gUR kj‖ ^ 2 * dUR ^ (-δ) / N0 =
        (P * ν * dUR ^ (-δ) / N0) * ‖gUR kj‖ ^ 2 by ring,
      show P * ν * ‖gUR kj_star‖ ^ 2 * dUR ^ (-δ) / N0 =
        (P * ν * dUR ^ (-δ) / N0) * ‖gUR kj_star‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (h kj) hc.le

end Papers.arxiv_2404_15074
