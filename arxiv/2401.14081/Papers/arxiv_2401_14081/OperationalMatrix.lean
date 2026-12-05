module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayebeh Taheri, Alireza Afzal Aghaei,
   Kourosh Parand, "Accelerating Fractional PINNs using Operational Matrices of Derivative",
   arXiv:2401.14081 (v1), https://arxiv.org/abs/2401.14081. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2401_14081.CaputoDiscretization

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Operational Matrices of Caputo and Legendre Derivatives

Formalizes the two operational matrices of derivative in `arXiv:2401.14081v1`:
1. **Caputo fractional derivative operational matrix $\mathcal{A}$** (Section 2, Theorem 2,
lines 222–250): lower-triangular structure, zero first row,
   diagonal positivity, matrix-vector product formula, constant annihilation, exactness on affine
   profiles, uniform $C^2$ truncation error bound across all grid nodes, and sign counterexample
   for the literal matrix weights.
2. **Legendre operational matrix of first derivative $A$** (Section 3, eqs. (14)–(16),
   lines 324–354): Bonnet three-term recurrence for Legendre polynomials bridged to
   `Polynomial.legendre`, the strict lower-triangular matrix $A$ with entries $2j + 1$ for odd
   index differences $i - j \ge 1$, the differentiation identity $\frac{\mathrm{d}}{\mathrm{d}x}
   \mathcal{V}(x) = A \mathcal{V}(x)$, higher-order derivatives $\frac{\mathrm{d}^r}{\mathrm{d}x^r}
   \mathcal{V}(x) = A^r \mathcal{V}(x)$, and nilpotency $A^{m+1} = 0$.

## Main declarations

- `Papers.arxiv_2401_14081.prefixNodes`, `Papers.arxiv_2401_14081.caputoOpMatrix`,
  `Papers.arxiv_2401_14081.literalCaputoOpMatrix`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_eq_zero_of_lt`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_zero_row`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_diag_pos`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_offDiag_neg`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_mulVec_apply`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_mulVec_eval_eq_l1Approx`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_mulVec_const`,
  `Papers.arxiv_2401_14081.caputoOpMatrix_mulVec_affine_eq_caputoDeriv`,
  `Papers.arxiv_2401_14081.abs_caputoDeriv_sub_caputoOpMatrix_mulVec_le`,
  `Papers.arxiv_2401_14081.exists_counterexample_literalCaputoOpMatrix_sign`.
- `Papers.arxiv_2401_14081.legendreEval`, `Papers.arxiv_2401_14081.legendreEval_zero`,
  `Papers.arxiv_2401_14081.legendreEval_one`,
  `Papers.arxiv_2401_14081.legendreEval_recurrence`,
  `Papers.arxiv_2401_14081.legendreDerivMatrix`,
  `Papers.arxiv_2401_14081.legendreDerivMatrix_iff_exists_odd_step`,
  `Papers.arxiv_2401_14081.legendreDerivMatrix_eq_zero_of_le`,
  `Papers.arxiv_2401_14081.legendreDerivMatrix_pow_succ_eq_zero`,
  `Papers.arxiv_2401_14081.legendreVec`,
  `Papers.arxiv_2401_14081.hasDerivAt_legendreVec`,
  `Papers.arxiv_2401_14081.deriv_legendreVec_eq_mulVec`,
  `Papers.arxiv_2401_14081.iteratedDeriv_legendreVec_eq_pow_mulVec`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.14081v1`):
- Section 2, Theorem 2 (`\label{equ: matrix derivation}`, lines 222–250, eq. (6)):
  `prefixNodes`, `caputoOpMatrix`, `literalCaputoOpMatrix`, `caputoOpMatrix_eq_zero_of_lt`,
  `caputoOpMatrix_zero_row`, `caputoOpMatrix_diag_pos`, `caputoOpMatrix_offDiag_neg`,
  `caputoOpMatrix_mulVec_apply`, `caputoOpMatrix_mulVec_eval_eq_l1Approx`,
  `caputoOpMatrix_mulVec_const`, `caputoOpMatrix_mulVec_affine_eq_caputoDeriv`,
  `abs_caputoDeriv_sub_caputoOpMatrix_mulVec_le`,
  `exists_counterexample_literalCaputoOpMatrix_sign`.
- Section 3, Legendre polynomials & operational matrix (lines 324–354, eqs. (14)–(16)):
  `legendreEval`, `legendreEval_zero`, `legendreEval_one`, `legendreEval_recurrence`,
  `legendreDerivMatrix`, `legendreDerivMatrix_iff_exists_odd_step`,
  `legendreDerivMatrix_eq_zero_of_le`, `legendreDerivMatrix_pow_succ_eq_zero`, `legendreVec`,
  `hasDerivAt_legendreVec`, `deriv_legendreVec_eq_mulVec`,
  `iteratedDeriv_legendreVec_eq_pow_mulVec`.

## Formalization Notes

1. In the proof of Theorem 2 (`arXiv:2401.14081v1`, lines 244 and 248), the sum prints
   $\sum_{k=0}^i \omega_k^{(i)} \mathbf{f}_i$ (typo $\mathbf{f}_i$ for $\mathbf{f}_k$) and
   defines $\mu_k^{(i)}$ on $0 \le k < n$ instead of $0 \le k < i$, and inherits the L1 weight
   sign flip from Theorem 1 (`exists_counterexample_literalCaputoOpMatrix_sign`).
-/

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Polynomial Topology

namespace Papers.arxiv_2401_14081

/-! ### Section 2, Theorem 2: Operational Matrix of Caputo Fractional Derivative -/

section CaputoOperationalMatrix

/-- Prefix grid $t_0, \dots, t_i$ extracted from $t : \mathrm{Fin}\,n \to \mathbb{R}$
at index $i : \mathrm{Fin}\,n$. -/
def prefixNodes {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : Fin (i.1 + 1) → ℝ :=
  fun k ↦ t ⟨k.1, by omega⟩

/-- Prefix grid inherits strict monotonicity from $t$. -/
theorem strictMono_prefixNodes {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (i : Fin n) :
    StrictMono (prefixNodes t i) := by
  intro a b hab
  exact ht (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))

/-- Prefix grid preserves the initial node $t_0$. -/
@[simp]
theorem prefixNodes_zero {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    prefixNodes t i 0 = t ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ := rfl

/-- Operational matrix $\mathcal{A}$ of the Caputo fractional derivative of order $\alpha$ on grid
nodes $t_0 < t_1 < \dots < t_{n-1}$ (Theorem 2). -/
noncomputable def caputoOpMatrix (α : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    if hk : k.1 ≤ i.1 then l1Weight α (prefixNodes t i) ⟨k.1, by omega⟩ else 0

/-- Literal Caputo operational matrix built from the un-negated proof weights `literalL1Weight`. -/
noncomputable def literalCaputoOpMatrix (α : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦
    if hk : k.1 ≤ i.1 then literalL1Weight α (prefixNodes t i) ⟨k.1, by omega⟩ else 0

/-- Entry formula for `caputoOpMatrix` in the lower triangle $k \le i$. -/
theorem caputoOpMatrix_apply_of_le (α : ℝ) {n : ℕ} (t : Fin n → ℝ) {i k : Fin n}
    (hk : k.1 ≤ i.1) :
    caputoOpMatrix α t i k = l1Weight α (prefixNodes t i) ⟨k.1, by omega⟩ := by
  rw [caputoOpMatrix, Matrix.of_apply, dite_eq_left hk]

/-- Lower triangularity of `caputoOpMatrix`: all superdiagonal entries ($i < k$) vanish. -/
theorem caputoOpMatrix_eq_zero_of_lt (α : ℝ) {n : ℕ} (t : Fin n → ℝ) {i k : Fin n}
    (hik : i.1 < k.1) :
    caputoOpMatrix α t i k = 0 := by
  rw [caputoOpMatrix, Matrix.of_apply, dite_eq_right (not_le.mpr hik)]

/-- The first row of `caputoOpMatrix` is identically zero. -/
theorem caputoOpMatrix_zero_row (α : ℝ) {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) (k : Fin n) :
    caputoOpMatrix α t ⟨0, hn⟩ k = 0 := by
  rcases eq_or_ne k.1 0 with hk0 | hk0
  · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk0
    subst hkeq
    rw [caputoOpMatrix_apply_of_le α t le_rfl, l1Weight_def]
    simp [l1Mu_of_ge α (prefixNodes t ⟨0, hn⟩) le_rfl]
  · exact caputoOpMatrix_eq_zero_of_lt α t (Nat.pos_of_ne_zero hk0)

/-- Positive diagonal entries $\mathcal{A}_{i, i} > 0$ for $1 \le i < n$ when $0 < \alpha < 1$. -/
theorem caputoOpMatrix_diag_pos {α : ℝ} (hα1 : α < 1) {n : ℕ} {t : Fin n → ℝ}
    (ht : StrictMono t) {i : Fin n} (hi : 1 ≤ i.1) :
    0 < caputoOpMatrix α t i i := by
  rw [caputoOpMatrix_apply_of_le α t le_rfl]
  exact l1Weight_last_pos hα1 hi (strictMono_prefixNodes ht i)

/-- Negative strict-lower-triangle entries $\mathcal{A}_{i, k} < 0$ for $k < i$ when
$0 < \alpha < 1$. -/
theorem caputoOpMatrix_offDiag_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} {t : Fin n → ℝ}
    (ht : StrictMono t) {i k : Fin n} (hki : k.1 < i.1) :
    caputoOpMatrix α t i k < 0 := by
  rw [caputoOpMatrix_apply_of_le α t hki.le]
  exact l1Weight_neg_of_lt hα0 hα1 (strictMono_prefixNodes ht i) hki

/-- Matrix-vector product evaluation for `caputoOpMatrix`:
$(\mathcal{A} \mathbf{v})_i = \sum_{k=0}^i \omega_k^{(i)} \mathbf{v}_k$. -/
theorem caputoOpMatrix_mulVec_apply (α : ℝ) {n : ℕ} (t : Fin n → ℝ) (v : Fin n → ℝ)
    (i : Fin n) :
    (caputoOpMatrix α t *ᵥ v) i =
      ∑ k : Fin (i.1 + 1), l1Weight α (prefixNodes t i) k * v ⟨k.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ k : Fin n, caputoOpMatrix α t i k * v k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ i.1),
        caputoOpMatrix α t i k * v k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ k.1 ≤ i.1)]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬k.1 ≤ i.1),
        caputoOpMatrix α t i k * v k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [caputoOpMatrix_eq_zero_of_lt α t (not_le.mp (Finset.mem_filter.mp hk).2), zero_mul]
    rw [hzero, add_zero]
  rw [hsum]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.2⟩,
      rfl⟩)
    (fun k hk ↦ ?_)
  rw [caputoOpMatrix_apply_of_le α t (Finset.mem_filter.mp hk).2]

/-- Applying `caputoOpMatrix` to a sampled function vector $j \mapsto f(t_j)$ yields `l1Approx` on
each prefix grid. -/
theorem caputoOpMatrix_mulVec_eval_eq_l1Approx (α : ℝ) {n : ℕ} (t : Fin n → ℝ) (f : ℝ → ℝ)
    (i : Fin n) :
    (caputoOpMatrix α t *ᵥ (fun j ↦ f (t j))) i = l1Approx α (prefixNodes t i) f := by
  rw [caputoOpMatrix_mulVec_apply]
  rfl

/-- `caputoOpMatrix` annihilates every constant vector. -/
theorem caputoOpMatrix_mulVec_const (α : ℝ) {n : ℕ} (t : Fin n → ℝ) (c : ℝ) :
    caputoOpMatrix α t *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [caputoOpMatrix_mulVec_eval_eq_l1Approx α t (fun _ ↦ c) i, l1Approx_const]
  rfl

/-- **Affine exactness of the Caputo operational matrix (Theorem 2)**: for $0 < \alpha < 1$,
$t_0 < t_1 < \dots < t_{n-1}$ with $t_0 = 0$, and $f(x) = c_0 + c_1 x$,
$(\mathcal{A} \mathbf{f})_i = ({}_0^C D_{0^+}^\alpha f)(t_i)$ at every grid point $i$. -/
theorem caputoOpMatrix_mulVec_affine_eq_caputoDeriv {α : ℝ} (hα1 : α < 1) {n : ℕ}
    {t : Fin n → ℝ} (ht : StrictMono t) (i : Fin n)
    (ht0 : t ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ = 0) (c₀ c₁ : ℝ) :
    (caputoOpMatrix α t *ᵥ (fun j ↦ c₀ + c₁ * t j)) i =
      caputoDeriv α 0 (fun x ↦ c₀ + c₁ * x) (t i) := by
  rw [caputoOpMatrix_mulVec_eval_eq_l1Approx α t (fun x ↦ c₀ + c₁ * x) i]
  have hlast : (prefixNodes t i) (Fin.last i.1) = t i := by
    simp [prefixNodes, Fin.last]
  rw [l1Approx_affine_eq_caputoDeriv hα1 (strictMono_prefixNodes ht i) ht0 c₀ c₁, hlast]

/-- **Uniform $C^2$ truncation error bound for the Caputo operational matrix (Theorem 2)**: for
$0 < \alpha < 1$, $t_0 < \dots < t_{n-1}$ with $t_0 = 0$, and $f \in C^2([0, t_i])$ with
$|f''| \le M_2$ on $(0, t_i)$, at every interior node $i \ge 1$,
$|({}_0^C D_{0^+}^\alpha f)(t_i) - (\mathcal{A}\mathbf{f})_i| \le
(M_2 t_i^{1-\alpha} / \Gamma(2 - \alpha)) \max_{k < i} (t_{k+1} - t_k)$. -/
theorem abs_caputoDeriv_sub_caputoOpMatrix_mulVec_le {α M₂ : ℝ} (hα1 : α < 1) (hM₂_nn : 0 ≤ M₂)
    {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) {i : Fin n}
    (ht0 : t ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ = 0) (hi : 1 ≤ i.1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 (t i)))
    (hM₂ : ∀ x ∈ Ioo 0 (t i), |iteratedDeriv 2 f x| ≤ M₂) :
    |caputoDeriv α 0 f (t i) - (caputoOpMatrix α t *ᵥ (fun j ↦ f (t j))) i| ≤
      M₂ * (t i) ^ (1 - α) / Real.Gamma (2 - α) *
        Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin i.1 ↦ (prefixNodes t i) k.succ - (prefixNodes t i) k.castSucc) := by
  have hlast : (prefixNodes t i) (Fin.last i.1) = t i := by
    simp [prefixNodes, Fin.last]
  rw [caputoOpMatrix_mulVec_eval_eq_l1Approx]
  have hbound := abs_caputoDeriv_sub_l1Approx_le hα1 hM₂_nn hi (strictMono_prefixNodes ht i)
    ht0 (hlast.symm ▸ hf) (hlast.symm ▸ hM₂)
  simpa only [hlast] using hbound

/-- **Sign counterexample for the literal Caputo operational matrix**: on $t = ![0, 1]$, applying
`literalCaputoOpMatrix` to $f(x) = x$ produces $-\frac{1}{\Gamma(2 - \alpha)} < 0$ at node $1$,
opposite in sign to $({}_0^C D_{0^+}^\alpha f)(1) > 0$. -/
theorem exists_counterexample_literalCaputoOpMatrix_sign {α : ℝ} (hα1 : α < 1) :
    let t : Fin 2 → ℝ := ![0, 1]
    (literalCaputoOpMatrix α t *ᵥ (fun j ↦ t j)) 1 < 0 ∧
      0 < caputoDeriv α 0 id (t 1) ∧
      (literalCaputoOpMatrix α t *ᵥ (fun j ↦ t j)) 1 = -caputoDeriv α 0 id (t 1) := by
  intro t
  have h1 : (literalCaputoOpMatrix α t *ᵥ (fun j ↦ t j)) 1 = literalL1Approx α t id := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, literalL1Approx_def, Fin.sum_univ_two]
    simp only [literalCaputoOpMatrix, Matrix.of_apply, Fin.val_one, Fin.val_zero,
      Nat.zero_le, le_rfl, ↓reduceDIte, id_eq]
    rfl
  rw [h1]
  exact exists_counterexample_literalL1Weight_sign hα1

end CaputoOperationalMatrix

/-! ### Section 3, Eqs. (14)–(16): Legendre Operational Matrix of First Derivative -/

section LegendreOperationalMatrix

/-- Real evaluation $v_n(x) = P_n(x)$ of the $n$-th classical Legendre polynomial. -/
noncomputable def legendreEval (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (PaperLib.Polynomial.legendre n)

/-- Base case $v_0(x) = 1$. -/
@[simp]
theorem legendreEval_zero (x : ℝ) : legendreEval 0 x = 1 := by
  simp [legendreEval, PaperLib.Polynomial.legendre_zero]

/-- Base case $v_1(x) = x$. -/
@[simp]
theorem legendreEval_one (x : ℝ) : legendreEval 1 x = x := by
  simp [legendreEval, PaperLib.Polynomial.legendre_one]

/-- Bonnet three-term recurrence (`arXiv:2401.14081v1`, line 328):
$(n + 1) v_{n+1}(x) = (2n + 1) x v_n(x) - n v_{n-1}(x)$ for $n \ge 1$. -/
theorem legendreEval_recurrence {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((n : ℝ) + 1) * legendreEval (n + 1) x =
      (2 * (n : ℝ) + 1) * x * legendreEval n x - (n : ℝ) * legendreEval (n - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := PaperLib.Polynomial.aeval_legendre_mul_add_two (R := ℝ) m x
  simp only [legendreEval, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  linarith

/-- Operational matrix $A \in \mathbb{R}^{(m+1) \times (m+1)}$ of the first derivative of Legendre
polynomials (Section 3, eqs. (15)–(16)):
$a_{i, j} = 2j + 1$ if $j < i$ and $i - j$ is odd, and $0$ otherwise. -/
noncomputable def legendreDerivMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.1 < i.1 ∧ Odd (i.1 - j.1) then 2 * (j.1 : ℝ) + 1 else 0

/-- Equivalence between the strict-lower-triangle odd-difference condition and odd steps. -/
theorem legendreDerivMatrix_iff_exists_odd_step (m : ℕ) (i j : Fin (m + 1)) :
    (j.1 < i.1 ∧ Odd (i.1 - j.1)) ↔ ∃ k : ℕ, Odd k ∧ k ≤ m ∧ j.1 + k = i.1 := by
  constructor
  · rintro ⟨hji, hodd⟩
    exact ⟨i.1 - j.1, hodd, by omega, Nat.add_sub_of_le hji.le⟩
  · rintro ⟨k, hodd, _, hik⟩
    obtain ⟨r, rfl⟩ := hodd
    refine ⟨by omega, ?_⟩
    rw [← hik, Nat.add_sub_cancel_left]
    exact ⟨r, rfl⟩

/-- Strict lower triangularity of `legendreDerivMatrix`: $a_{i, j} = 0$ whenever $i \le j$. -/
theorem legendreDerivMatrix_eq_zero_of_le {m : ℕ} {i j : Fin (m + 1)} (hij : i ≤ j) :
    legendreDerivMatrix m i j = 0 := by
  simp [legendreDerivMatrix, not_lt.mpr hij]

private lemma legendreDerivMatrix_pow_entry_eq_zero (m r : ℕ) (i j : Fin (m + 1))
    (h : i.1 < j.1 + r) :
    (legendreDerivMatrix m ^ r) i j = 0 := by
  induction r generalizing i j with
  | zero =>
    have hne : i ≠ j := fun heq ↦ by subst heq; omega
    simp [hne]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k.1 < j.1 + 1
    · have hle : k ≤ j := Fin.mk_le_mk.mpr (by omega)
      rw [legendreDerivMatrix_eq_zero_of_le hle, mul_zero]
    · rw [ih i k (by omega), zero_mul]

/-- Nilpotency of the Legendre derivative operational matrix: $A^{m+1} = 0$. -/
theorem legendreDerivMatrix_pow_succ_eq_zero (m : ℕ) :
    legendreDerivMatrix m ^ (m + 1) = 0 := by
  ext i j
  exact legendreDerivMatrix_pow_entry_eq_zero m (m + 1) i j (by omega)

private theorem derivative_legendre_eq_sum_odd (n : ℕ) :
    Polynomial.derivative (PaperLib.Polynomial.legendre n) =
      ∑ j ∈ Finset.filter (fun j ↦ Odd (n - j)) (Finset.range n),
        Polynomial.C (2 * (j : ℚ) + 1) * PaperLib.Polynomial.legendre j := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [PaperLib.Polynomial.legendre_zero]
  | one =>
    rw [PaperLib.Polynomial.legendre_one, Polynomial.derivative_X, Finset.range_one,
      Finset.filter_singleton]
    simp [PaperLib.Polynomial.legendre_zero]
  | more n ih0 _ =>
    have hstep := PaperLib.Polynomial.derivative_legendre_add_two_sub_derivative_legendre n
    have hderiv : Polynomial.derivative (PaperLib.Polynomial.legendre (n + 2)) =
        Polynomial.C (2 * (n : ℚ) + 3) * PaperLib.Polynomial.legendre (n + 1) +
          Polynomial.derivative (PaperLib.Polynomial.legendre n) :=
      sub_eq_iff_eq_add.mp hstep
    have hfilter :
        Finset.filter (fun j ↦ Odd (n + 2 - j)) (Finset.range (n + 2)) =
          insert (n + 1) (Finset.filter (fun j ↦ Odd (n - j)) (Finset.range n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hodd⟩
        rcases eq_or_ne j (n + 1) with rfl | hj1
        · exact Or.inl rfl
        · rcases eq_or_ne j n with rfl | hjn
          · rw [Nat.add_sub_cancel_left] at hodd
            obtain ⟨r, hr⟩ := hodd
            omega
          · right
            refine ⟨by omega, ?_⟩
            have hsub : n + 2 - j = (n - j) + 2 := by omega
            rw [hsub] at hodd
            exact (Nat.odd_add.mp hodd).mpr (by decide)
      · rintro (rfl | ⟨hj, hodd⟩)
        · refine ⟨by omega, ?_⟩
          rw [show n + 2 - (n + 1) = 1 by omega]
          decide
        · refine ⟨by omega, ?_⟩
          have hsub : n + 2 - j = (n - j) + 2 := by omega
          rw [hsub]
          exact Nat.odd_add.mpr (iff_of_true hodd (by decide))
    have hnotmem : n + 1 ∉ Finset.filter (fun j ↦ Odd (n - j)) (Finset.range n) := by
      simp
    rw [hderiv, hfilter, Finset.sum_insert hnotmem, ih0]
    congr 1
    push_cast
    ring_nf

/-- Derivative of `legendreEval n` in terms of lower-degree Legendre polynomials. -/
theorem hasDerivAt_legendreEval (n : ℕ) (x : ℝ) :
    HasDerivAt (legendreEval n)
      (∑ j ∈ Finset.filter (fun j ↦ Odd (n - j)) (Finset.range n),
        (2 * (j : ℝ) + 1) * legendreEval j x) x := by
  let pℝ : ℝ[X] := (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ)
  have hfun : legendreEval n = fun y : ℝ ↦ pℝ.eval y := by
    ext y
    simp [legendreEval, pℝ, Polynomial.eval_map_algebraMap]
  rw [hfun]
  refine (pℝ.hasDerivAt x).congr_deriv ?_
  have hpderiv : pℝ.derivative =
      (Polynomial.derivative (PaperLib.Polynomial.legendre n)).map (algebraMap ℚ ℝ) :=
    Polynomial.derivative_map (PaperLib.Polynomial.legendre n) (algebraMap ℚ ℝ)
  rw [hpderiv, derivative_legendre_eq_sum_odd n, Polynomial.map_sum,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [legendreEval, Polynomial.eval_map_algebraMap]

/-- Vector $\mathcal{V}(x) = (v_0(x), v_1(x), \dots, v_m(x))^T$ of Legendre polynomials up to
degree $m$. -/
noncomputable def legendreVec (m : ℕ) (x : ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ legendreEval i.1 x

/-- Definitional unfolding of `legendreVec`. -/
theorem legendreVec_def (m : ℕ) (x : ℝ) (i : Fin (m + 1)) :
    legendreVec m x i = legendreEval i.1 x := rfl

/-- **Legendre operational matrix differentiation theorem (Section 3, eq. (14))**:
$\frac{\mathrm{d}}{\mathrm{d}x} \mathcal{V}(x) = A \mathcal{V}(x)$. -/
theorem hasDerivAt_legendreVec (m : ℕ) (x : ℝ) :
    HasDerivAt (legendreVec m) (legendreDerivMatrix m *ᵥ legendreVec m x) x := by
  rw [hasDerivAt_pi]
  intro i
  refine (hasDerivAt_legendreEval i.1 x).congr_deriv ?_
  rw [Matrix.mulVec, dotProduct]
  have hfilter :
      (∑ j : Fin (m + 1), legendreDerivMatrix m i j * legendreVec m x j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < i.1 ∧ Odd (i.1 - j.1)),
          (2 * (j.1 : ℝ) + 1) * legendreEval j.1 x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (m + 1) ↦ j.1 < i.1 ∧ Odd (i.1 - j.1))]
    have hzero :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬(j.1 < i.1 ∧ Odd (i.1 - j.1))),
          legendreDerivMatrix m i j * legendreVec m x j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hcond := (Finset.mem_filter.mp hj).2
      rw [legendreDerivMatrix, Matrix.of_apply, ite_eq_right hcond, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcond := (Finset.mem_filter.mp hj).2
    rw [legendreDerivMatrix, Matrix.of_apply, ite_eq_left hcond]
    rfl
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun (j : Fin (m + 1)) _ ↦ j.1)
    (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

/-- Pointwise derivative $\frac{\mathrm{d}}{\mathrm{d}x}\mathcal{V}(x) = A\mathcal{V}(x)$. -/
theorem deriv_legendreVec_eq_mulVec (m : ℕ) (x : ℝ) :
    deriv (legendreVec m) x = legendreDerivMatrix m *ᵥ legendreVec m x :=
  (hasDerivAt_legendreVec m x).deriv

/-- Higher-order operational matrix differentiation identity:
$\frac{\mathrm{d}^r}{\mathrm{d}x^r} \mathcal{V}(x) = A^r \mathcal{V}(x)$. -/
theorem iteratedDeriv_legendreVec_eq_pow_mulVec (m r : ℕ) (x : ℝ) :
    iteratedDeriv r (legendreVec m) x = (legendreDerivMatrix m ^ r) *ᵥ legendreVec m x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (legendreVec m) =
        fun y ↦ (legendreDerivMatrix m ^ r) *ᵥ legendreVec m y :=
      funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ ↦ (legendreDerivMatrix m ^ r) *ᵥ legendreVec m y)
        ((legendreDerivMatrix m ^ r) *ᵥ (legendreDerivMatrix m *ᵥ legendreVec m x)) x := by
      have hpi := hasDerivAt_legendreVec m x
      rw [hasDerivAt_pi] at hpi
      rw [hasDerivAt_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      exact HasDerivAt.const_mul ((legendreDerivMatrix m ^ r) i j) (hpi j)
    rw [hd.deriv, Matrix.mulVec_mulVec, ← pow_succ]

end LegendreOperationalMatrix

end Papers.arxiv_2401_14081
