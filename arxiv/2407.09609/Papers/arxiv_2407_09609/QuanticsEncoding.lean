module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Quantized Tensor-Train Grid Encodings and Canonical Low-Rank States

This module formalizes Section II and Section II.A of `arXiv:2407.09609v3`:

1. **MPS bond-dimension complexity**: maximal virtual bond dimension `mpsMaxBond` and polynomial
   parameter bound $\sum_p r_p d_p r_{p+1} \le n s \chi_{\max}^2$.
2. **$k$-ary QTT grid discretization and index orderings**: $k$-ary quantized grid coordinate
   `qttGridPoint` ($x_{s_1\ldots s_n} = \sum_{i=1}^n s_i k^{-i} \in [0, 1)$), integer grid index
   `qttNatIndex`, univariate encoding `qttUnivariate`, and multivariate encodings
   `qttMultivariateSerial` and `qttMultivariateInterleaved`.
3. **Canonical low-rank QTT representations**: exact bond-rank-$1$ QTT for $e^{\alpha x}$,
   bond-rank-$2$ QTT for $\cos(\omega x + \theta_0)$, $\sin(\omega x)$, and first-kind Chebyshev
   polynomials $T_m$ discretized on $2^n$ Chebyshev--Gauss zeros, and bond-rank-$\ell$ QTT for
   $\ell$-periodic vectors.

## Main declarations

* `Papers.arxiv_2407_09609.mpsMaxBond`,
  `Papers.arxiv_2407_09609.storageCount_le_mul_mpsMaxBond_sq`: maximal bond dimension
  $\chi_{\max}$ and MPS storage bound $n s \chi_{\max}^2$.
* `Papers.arxiv_2407_09609.qttGridPoint`, `Papers.arxiv_2407_09609.qttNatIndex`,
  `Papers.arxiv_2407_09609.qttGridPoint_eq_qttNatIndex_div`,
  `Papers.arxiv_2407_09609.qttUnivariate`, `Papers.arxiv_2407_09609.qttMultivariateSerial`,
  `Papers.arxiv_2407_09609.qttMultivariateInterleaved`: $k$-ary QTT grid coordinates and
  univariate/multivariate function encodings.
* `Papers.arxiv_2407_09609.qttExpTT`,
  `Papers.arxiv_2407_09609.admitsTTWithRanks_qttUnivariate_exp`,
  `Papers.arxiv_2407_09609.qttCosPhaseTT`,
  `Papers.arxiv_2407_09609.admitsTTWithRanks_qttUnivariate_cos`,
  `Papers.arxiv_2407_09609.admitsTTWithRanks_qttUnivariate_sin`,
  `Papers.arxiv_2407_09609.admitsTTWithRanks_qttChebyshevGauss_T`,
  `Papers.arxiv_2407_09609.qttPeriodicTT`,
  `Papers.arxiv_2407_09609.admitsTTWithRanks_qttPeriodic`: canonical low-rank QTT states.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.09609v3`):
* Section `\label{sec:2_qtt_framework}`, lines 85--93: `mpsMaxBond`,
  `storageCount_le_mul_mpsMaxBond_sq`.
* Section `\label{sec:2_qtt_framework_functions}`, lines 94--119:
  `qttGridPoint`, `qttNatIndex`, `qttUnivariate`, `qttSerialCoord`,
  `qttInterleavedCoord`, `qttMultivariateSerial`, `qttMultivariateInterleaved`, `qttExpTT`,
  `admitsTTWithRanks_qttUnivariate_exp`, `rotSlice`, `qttCosPhaseTT`,
  `admitsTTWithRanks_qttUnivariate_cos`, `admitsTTWithRanks_qttUnivariate_sin`,
  `admitsTTWithRanks_qttChebyshevGauss_T`, `qttPeriodicTT`, `admitsTTWithRanks_qttPeriodic`.
-/

public section

namespace Papers.arxiv_2407_09609

open TensorTrain Polynomial

/-! ### 1. MPS maximal bond dimension and polynomial storage bound -/

section BondComplexity

/-- Maximal virtual bond dimension $\chi_{\max} = \max_{0 \le k \le n} \chi_k$ of an $n$-site
matrix product state with bond-rank profile `r : Fin (n + 1) → ℕ`. -/
def mpsMaxBond {n : ℕ} (r : Fin (n + 1) → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty r

/-- Definitional expansion of `mpsMaxBond`. -/
theorem mpsMaxBond_def {n : ℕ} (r : Fin (n + 1) → ℕ) :
    mpsMaxBond r = Finset.univ.sup' Finset.univ_nonempty r := by rfl

/-- Every virtual bond rank `r k` is bounded above by `mpsMaxBond r`. -/
theorem le_mpsMaxBond {n : ℕ} (r : Fin (n + 1) → ℕ) (k : Fin (n + 1)) :
    r k ≤ mpsMaxBond r :=
  Finset.le_sup' r (Finset.mem_univ k)

/-- `mpsMaxBond r ≤ χ` holds if and only if every virtual bond rank satisfies `r k ≤ χ`. -/
@[simp, grind =]
theorem mpsMaxBond_le_iff {n : ℕ} {r : Fin (n + 1) → ℕ} {χ : ℕ} :
    mpsMaxBond r ≤ χ ↔ ∀ k : Fin (n + 1), r k ≤ χ := by
  rw [mpsMaxBond_def, Finset.sup'_le_iff]
  simp

/-- The total number of core entries of an $n$-site MPS with physical dimensions bounded by `s`
is at most $n s \chi_{\max}^2$. -/
theorem storageCount_le_mul_mpsMaxBond_sq {n s : ℕ} {d : Fin n → ℕ} {r : Fin (n + 1) → ℕ}
    (hd : ∀ p : Fin n, d p ≤ s) :
    storageCount n d r ≤ n * s * mpsMaxBond r ^ 2 :=
  storageCount_le_mul_sq hd (le_mpsMaxBond r)

end BondComplexity

/-! ### 2. $k$-ary QTT grid discretization and univariate/multivariate encodings -/

section GridQuantization

/-- The $k$-ary quantized grid coordinate
$x_{s_0 \ldots s_{n-1}} = \sum_{i=0}^{n-1} s_i k^{-(i+1)} \in [0, 1)$ associated to an $n$-digit
tuple `s : Fin n → Fin k`. -/
noncomputable def qttGridPoint (k n : ℕ) (s : Fin n → Fin k) : ℝ :=
  ∑ i : Fin n, (s i : ℝ) / (k : ℝ) ^ (i.1 + 1)

/-- Definitional expansion of `qttGridPoint`. -/
theorem qttGridPoint_def (k n : ℕ) (s : Fin n → Fin k) :
    qttGridPoint k n s = ∑ i : Fin n, (s i : ℝ) / (k : ℝ) ^ (i.1 + 1) := by rfl

@[simp, grind =]
theorem qttGridPoint_zero (k : ℕ) (s : Fin 0 → Fin k) :
    qttGridPoint k 0 s = 0 := by
  simp [qttGridPoint]

/-- Every $k$-ary quantized grid coordinate is non-negative. -/
theorem qttGridPoint_nonneg (k n : ℕ) (s : Fin n → Fin k) :
    0 ≤ qttGridPoint k n s :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Appending a least-significant digit `a : Fin k` adds $a / k^{n+1}$ to `qttGridPoint`. -/
theorem qttGridPoint_snoc (k n : ℕ) (s : Fin n → Fin k) (a : Fin k) :
    qttGridPoint k (n + 1) (Fin.snoc s a) =
      qttGridPoint k n s + (a : ℝ) / (k : ℝ) ^ (n + 1) := by
  rw [qttGridPoint_def, Fin.sum_univ_castSucc]
  simp [qttGridPoint_def]

/-- Sharp upper bound $x_{s_0 \ldots s_{n-1}} \le 1 - k^{-n}$ for $k \ge 2$. -/
theorem qttGridPoint_le_one_sub_inv_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (s : Fin n → Fin k) :
    qttGridPoint k n s ≤ 1 - 1 / (k : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ (n + 1) := pow_pos hk_pos (n + 1)
    have hsnoc : s = Fin.snoc (Fin.init s) (s (Fin.last n)) := (Fin.snoc_init_self s).symm
    rw [hsnoc, qttGridPoint_snoc]
    have hlast_real : ((s (Fin.last n) : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
      have h1 : ((s (Fin.last n) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast (s (Fin.last n)).2
      linarith
    have hdiv : ((s (Fin.last n) : ℕ) : ℝ) / (k : ℝ) ^ (n + 1) ≤
        ((k : ℝ) - 1) / (k : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right hlast_real hpow_pos.le
    have hih := ih (Fin.init s)
    have halg : 1 - 1 / (k : ℝ) ^ n + ((k : ℝ) - 1) / (k : ℝ) ^ (n + 1) =
        1 - 1 / (k : ℝ) ^ (n + 1) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      rw [pow_succ]
      field_simp
      ring
    linarith

/-- Every $k$-ary quantized grid coordinate is strictly less than $1$ for $k \ge 2$. -/
theorem qttGridPoint_lt_one {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (s : Fin n → Fin k) :
    qttGridPoint k n s < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) ^ n := div_pos one_pos (pow_pos hk_pos n)
  linarith [qttGridPoint_le_one_sub_inv_pow hk n s]

/-- Every $k$-ary quantized grid coordinate lies in $[0, 1)$ for $k \ge 2$. -/
theorem qttGridPoint_mem_Ico {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (s : Fin n → Fin k) :
    qttGridPoint k n s ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨qttGridPoint_nonneg k n s, qttGridPoint_lt_one hk n s⟩

/-- Big-endian integer grid index $\sum_{i=0}^{n-1} s_i k^{n - 1 - i} \in \{0, \ldots, k^n - 1\}$
corresponding to an $n$-digit $k$-ary tuple `s`. -/
def qttNatIndex (k n : ℕ) (s : Fin n → Fin k) : ℕ :=
  ∑ i : Fin n, (s i).1 * k ^ (n - 1 - i.1)

/-- Definitional expansion of `qttNatIndex`. -/
theorem qttNatIndex_def (k n : ℕ) (s : Fin n → Fin k) :
    qttNatIndex k n s = ∑ i : Fin n, (s i).1 * k ^ (n - 1 - i.1) := by rfl

@[simp, grind =]
theorem qttNatIndex_zero (k : ℕ) (s : Fin 0 → Fin k) :
    qttNatIndex k 0 s = 0 := by
  simp [qttNatIndex]

/-- Appending a least-significant digit `a : Fin k` updates the integer grid index via
`qttNatIndex k n s * k + a`. -/
theorem qttNatIndex_snoc (k n : ℕ) (s : Fin n → Fin k) (a : Fin k) :
    qttNatIndex k (n + 1) (Fin.snoc s a) = qttNatIndex k n s * k + a.1 := by
  rw [qttNatIndex_def, Fin.sum_univ_castSucc, qttNatIndex_def, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    have hexp : n + 1 - 1 - i.1 = (n - 1 - i.1) + 1 := by omega
    rw [hexp, pow_succ, mul_assoc]
  · simp

/-- `qttNatIndex k n s` lies strictly below $k^n$. -/
theorem qttNatIndex_lt_pow (k n : ℕ) (s : Fin n → Fin k) :
    qttNatIndex k n s < k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsnoc : s = Fin.snoc (Fin.init s) (s (Fin.last n)) := (Fin.snoc_init_self s).symm
    rw [hsnoc, qttNatIndex_snoc, pow_succ]
    have hih : qttNatIndex k n (Fin.init s) + 1 ≤ k ^ n := ih (Fin.init s)
    have hlast : (s (Fin.last n)).1 < k := (s (Fin.last n)).2
    nlinarith

/-- For $k > 0$, the quantized grid coordinate `qttGridPoint k n s` equals
`qttNatIndex k n s / k^n`. -/
theorem qttGridPoint_eq_qttNatIndex_div {k : ℕ} (hk : 0 < k) (n : ℕ) (s : Fin n → Fin k) :
    qttGridPoint k n s = (qttNatIndex k n s : ℝ) / (k : ℝ) ^ n := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    have hsnoc : s = Fin.snoc (Fin.init s) (s (Fin.last n)) := (Fin.snoc_init_self s).symm
    rw [hsnoc, qttGridPoint_snoc, qttNatIndex_snoc, ih (Fin.init s), pow_succ]
    push_cast
    field_simp [hk_ne]

/-- Univariate QTT tensor encoding $f_{s_0 \ldots s_{n-1}} = f(x_{s_0 \ldots s_{n-1}})$. -/
noncomputable def qttUnivariate {R : Type*} (k n : ℕ) (f : ℝ → R) (s : Fin n → Fin k) : R :=
  f (qttGridPoint k n s)

/-- Definitional expansion of `qttUnivariate`. -/
theorem qttUnivariate_def {R : Type*} (k n : ℕ) (f : ℝ → R) :
    qttUnivariate k n f = fun s ↦ f (qttGridPoint k n s) := by rfl

@[simp, grind =]
theorem qttUnivariate_apply {R : Type*} (k n : ℕ) (f : ℝ → R) (s : Fin n → Fin k) :
    qttUnivariate k n f s = f (qttGridPoint k n s) := by rfl

/-- Extracting the $n$-digit tuple of variable $m \in \{0, \ldots, d-1\}$ at scale index
$i \in \{0, \ldots, n-1\}$ from a serial $d \cdot n$-digit tuple. -/
def qttSerialCoord {d n : ℕ} {α : Type*} (s : Fin (d * n) → α) (m : Fin d) (i : Fin n) : α :=
  s ⟨m.1 * n + i.1, by nlinarith [m.2, i.2]⟩

/-- Definitional expansion of `qttSerialCoord`. -/
theorem qttSerialCoord_def {d n : ℕ} {α : Type*} (s : Fin (d * n) → α) (m : Fin d) (i : Fin n) :
    qttSerialCoord s m i = s ⟨m.1 * n + i.1, by nlinarith [m.2, i.2]⟩ := by rfl

@[simp, grind =]
theorem qttSerialCoord_apply {d n : ℕ} {α : Type*} (s : Fin (d * n) → α)
    (m : Fin d) (i : Fin n) :
    qttSerialCoord s m i = s ⟨m.1 * n + i.1, by nlinarith [m.2, i.2]⟩ := by rfl

/-- Extracting the $n$-digit tuple of variable $m \in \{0, \ldots, d-1\}$ at scale index
$i \in \{0, \ldots, n-1\}$ from an interleaved $n \cdot d$-digit tuple. -/
def qttInterleavedCoord {d n : ℕ} {α : Type*} (s : Fin (n * d) → α) (m : Fin d) (i : Fin n) : α :=
  s ⟨i.1 * d + m.1, by nlinarith [m.2, i.2]⟩

/-- Definitional expansion of `qttInterleavedCoord`. -/
theorem qttInterleavedCoord_def {d n : ℕ} {α : Type*} (s : Fin (n * d) → α)
    (m : Fin d) (i : Fin n) :
    qttInterleavedCoord s m i = s ⟨i.1 * d + m.1, by nlinarith [m.2, i.2]⟩ := by rfl

@[simp, grind =]
theorem qttInterleavedCoord_apply {d n : ℕ} {α : Type*} (s : Fin (n * d) → α)
    (m : Fin d) (i : Fin n) :
    qttInterleavedCoord s m i = s ⟨i.1 * d + m.1, by nlinarith [m.2, i.2]⟩ := by rfl

/-- Transposition duality between interleaved and serial index extraction. -/
theorem qttInterleavedCoord_eq_qttSerialCoord {d n : ℕ} {α : Type*} (s : Fin (n * d) → α)
    (m : Fin d) (i : Fin n) : qttInterleavedCoord s m i = qttSerialCoord s i m := by rfl

/-- Multivariate QTT function encoding in serial (sequential) digit order. -/
noncomputable def qttMultivariateSerial {R : Type*} (k d n : ℕ) (g : (Fin d → ℝ) → R)
    (s : Fin (d * n) → Fin k) : R :=
  g (fun m ↦ qttGridPoint k n (qttSerialCoord s m))

/-- Definitional expansion of `qttMultivariateSerial`. -/
theorem qttMultivariateSerial_def {R : Type*} (k d n : ℕ) (g : (Fin d → ℝ) → R) :
    qttMultivariateSerial k d n g =
      fun s ↦ g (fun m ↦ qttGridPoint k n (qttSerialCoord s m)) := by rfl

@[simp, grind =]
theorem qttMultivariateSerial_apply {R : Type*} (k d n : ℕ) (g : (Fin d → ℝ) → R)
    (s : Fin (d * n) → Fin k) :
    qttMultivariateSerial k d n g s = g (fun m ↦ qttGridPoint k n (qttSerialCoord s m)) := by rfl

/-- Multivariate QTT function encoding in interleaved digit order. -/
noncomputable def qttMultivariateInterleaved {R : Type*} (k d n : ℕ) (g : (Fin d → ℝ) → R)
    (s : Fin (n * d) → Fin k) : R :=
  g (fun m ↦ qttGridPoint k n (qttInterleavedCoord s m))

/-- Definitional expansion of `qttMultivariateInterleaved`. -/
theorem qttMultivariateInterleaved_def {R : Type*} (k d n : ℕ) (g : (Fin d → ℝ) → R) :
    qttMultivariateInterleaved k d n g =
      fun s ↦ g (fun m ↦ qttGridPoint k n (qttInterleavedCoord s m)) := by rfl

@[simp, grind =]
theorem qttMultivariateInterleaved_apply {R : Type*} (k d n : ℕ) (g : (Fin d → ℝ) → R)
    (s : Fin (n * d) → Fin k) :
    qttMultivariateInterleaved k d n g s =
      g (fun m ↦ qttGridPoint k n (qttInterleavedCoord s m)) := by rfl

end GridQuantization

/-! ### 3. Canonical low-rank QTT representations ($\exp$, $\cos$, $\sin$, $T_m$, periodic) -/

section CanonicalLowRank

/-- Explicit bond-rank-$1$ QTT decomposition of $x \mapsto e^{\alpha x}$ on the $n$-digit $k$-ary
grid. -/
noncomputable def qttExpTT (k n : ℕ) (α : ℝ) :
    TTDecomposition n (fun _ ↦ k) (fun _ ↦ 1) ℝ :=
  TTDecomposition.ofOuterProd fun i s ↦ Real.exp (α * ((s : ℝ) / (k : ℝ) ^ (i.1 + 1)))

/-- Definitional expansion of `qttExpTT`. -/
theorem qttExpTT_def (k n : ℕ) (α : ℝ) :
    qttExpTT k n α = TTDecomposition.ofOuterProd
      (fun i s ↦ Real.exp (α * ((s : ℝ) / (k : ℝ) ^ (i.1 + 1)))) := by rfl

/-- Evaluating `qttExpTT k n α` at digit tuple `s` produces $\exp(\alpha x_s)$. -/
theorem eval_qttExpTT (k n : ℕ) (α : ℝ) (s : Fin n → Fin k) :
    (qttExpTT k n α).eval s = Real.exp (α * qttGridPoint k n s) := by
  rw [qttExpTT_def]
  have heval := congr_fun (TTDecomposition.eval_ofOuterProd
    (fun (i : Fin n) (s_i : Fin k) ↦ Real.exp (α * ((s_i : ℝ) / (k : ℝ) ^ (i.1 + 1))))) s
  rw [heval, Matrix.outerProd_apply, ← Real.exp_sum, ← Finset.mul_sum, qttGridPoint_def]

/-- The $k$-ary QTT discretization of $x \mapsto e^{\alpha x}$ admits an exact TT representation
with uniform bond rank $\chi_{\max} = 1$. -/
theorem admitsTTWithRanks_qttUnivariate_exp (k n : ℕ) (α : ℝ) :
    AdmitsTTWithRanks (fun _ ↦ 1) (qttUnivariate k n (fun x ↦ Real.exp (α * x))) := by
  rw [admitsTTWithRanks_def]
  exact ⟨rfl, rfl, qttExpTT k n α, fun s ↦ by
    rw [← TTDecomposition.eval_def, eval_qttExpTT, qttUnivariate_apply]⟩

/-- The $2 \times 2$ rotation slice
$\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$. -/
noncomputable def rotSlice (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- Definitional expansion of `rotSlice`. -/
theorem rotSlice_def (θ : ℝ) :
    rotSlice θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := by rfl

@[simp, grind =] theorem rotSlice_zero_zero (θ : ℝ) : rotSlice θ 0 0 = Real.cos θ := by rfl
@[simp, grind =] theorem rotSlice_zero_one (θ : ℝ) : rotSlice θ 0 1 = -Real.sin θ := by rfl
@[simp, grind =] theorem rotSlice_one_zero (θ : ℝ) : rotSlice θ 1 0 = Real.sin θ := by rfl
@[simp, grind =] theorem rotSlice_one_one (θ : ℝ) : rotSlice θ 1 1 = Real.cos θ := by rfl

@[simp, grind =]
theorem rotSlice_zero : rotSlice 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotSlice]

/-- Addition law for $2 \times 2$ rotation slices: `rotSlice α * rotSlice β = rotSlice (α + β)`. -/
theorem rotSlice_mul (α β : ℝ) : rotSlice α * rotSlice β = rotSlice (α + β) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Bond-rank profile with boundary ranks $1$ and interior bond ranks $2$ ($\chi_{\max} \le 2$). -/
def trigBondRank (n : ℕ) (m : Fin (n + 1)) : ℕ :=
  if m.1 = 0 ∨ m.1 = n then 1 else 2

/-- Definitional expansion of `trigBondRank`. -/
theorem trigBondRank_def (n : ℕ) (m : Fin (n + 1)) :
    trigBondRank n m = if m.1 = 0 ∨ m.1 = n then 1 else 2 := by rfl

@[simp, grind =]
theorem trigBondRank_zero (n : ℕ) : trigBondRank n 0 = 1 := by
  simp [trigBondRank]

@[simp, grind =]
theorem trigBondRank_last (n : ℕ) : trigBondRank n (Fin.last n) = 1 := by
  simp [trigBondRank]

/-- Every bond rank in `trigBondRank n` is at most $2$. -/
theorem mpsMaxBond_trigBondRank_le (n : ℕ) : mpsMaxBond (trigBondRank n) ≤ 2 := by
  rw [mpsMaxBond_le_iff]
  intro m
  dsimp only [trigBondRank]
  split_ifs <;> omega

instance instNeZeroTrigBondRank (n : ℕ) (m : Fin (n + 1)) : NeZero (trigBondRank n m) :=
  ⟨by dsimp [trigBondRank]; split_ifs <;> decide⟩

/-- Any index in `Fin (trigBondRank n m)` has value strictly less than $2$. -/
theorem fin_trigBondRank_lt_two {n : ℕ} {m : Fin (n + 1)} (x : Fin (trigBondRank n m)) :
    x.1 < 2 :=
  lt_of_lt_of_le x.2 ((mpsMaxBond_le_iff.mp (mpsMaxBond_trigBondRank_le n)) m)

/-- Site-wise rotation angle $\omega s_i k^{-(i+1)} + \delta_{i,0} \theta_0$ for `qttCosPhaseTT`. -/
noncomputable def trigSiteAngle (k n : ℕ) (ω θ₀ : ℝ) (i : Fin n) (s : Fin k) : ℝ :=
  ω * ((s : ℝ) / (k : ℝ) ^ (i.1 + 1)) + if i.1 = 0 then θ₀ else 0

/-- Definitional expansion of `trigSiteAngle`. -/
theorem trigSiteAngle_def (k n : ℕ) (ω θ₀ : ℝ) (i : Fin n) (s : Fin k) :
    trigSiteAngle k n ω θ₀ i s =
      ω * ((s : ℝ) / (k : ℝ) ^ (i.1 + 1)) + if i.1 = 0 then θ₀ else 0 := by rfl

/-- Exact boundary-rank-$1$, interior-rank-$2$ QTT decomposition of
$s \mapsto \cos(\omega x_s + \theta_0)$ for $n \ge 1$. -/
noncomputable def qttCosPhaseTT (k n : ℕ) (ω θ₀ : ℝ) :
    TTDecomposition n (fun _ ↦ k) (trigBondRank n) ℝ where
  cores i α s β :=
    rotSlice (trigSiteAngle k n ω θ₀ i s) ⟨α.1, fin_trigBondRank_lt_two α⟩
      ⟨β.1, fin_trigBondRank_lt_two β⟩

/-- Definitional expansion of `qttCosPhaseTT`. -/
theorem qttCosPhaseTT_def (k n : ℕ) (ω θ₀ : ℝ) :
    qttCosPhaseTT k n ω θ₀ = ⟨fun i α s β ↦
      rotSlice (trigSiteAngle k n ω θ₀ i s) ⟨α.1, fin_trigBondRank_lt_two α⟩
        ⟨β.1, fin_trigBondRank_lt_two β⟩⟩ := by rfl

private lemma prefixMat_qttCosPhaseTT_interior (k n : ℕ) (ω θ₀ : ℝ) (m : ℕ) (hm0 : 0 < m)
    (hmn : m < n) (s : Fin n → Fin k) (β : Fin (trigBondRank n ⟨m, Nat.lt_succ_of_le hmn.le⟩)) :
    (qttCosPhaseTT k n ω θ₀).prefixMat m hmn.le s
        ⟨0, NeZero.pos (trigBondRank n ⟨0, Nat.zero_lt_succ n⟩)⟩ β =
      rotSlice (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m),
        trigSiteAngle k n ω θ₀ i (s i)) 0 ⟨β.1, fin_trigBondRank_lt_two β⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hm_lt_n : m < n := Nat.lt_of_succ_lt hmn
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1) =
        insert ⟨m, hm_lt_n⟩ (Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm_lt_n⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < m) := by simp
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hsum1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 1),
          trigSiteAngle k n ω θ₀ i (s i)) =
          trigSiteAngle k n ω θ₀ ⟨0, hm_lt_n⟩ (s ⟨0, hm_lt_n⟩) := by
        rw [show Finset.univ.filter (fun i : Fin n ↦ i.1 < 1) = {⟨0, hm_lt_n⟩} by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega, Finset.sum_singleton]
      rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
        TTDecomposition.slice_apply, hsum1]
      rfl
    · have hsum_step : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m + 1),
          trigSiteAngle k n ω θ₀ i (s i)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m),
            trigSiteAngle k n ω θ₀ i (s i)) +
          trigSiteAngle k n ω θ₀ ⟨m, hm_lt_n⟩ (s ⟨m, hm_lt_n⟩) := by
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, hsum_step, ← rotSlice_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
      have hrank : trigBondRank n ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hmn.le)⟩ = 2 := by
        dsimp [trigBondRank]; rw [ite_eq_right_iff]; rintro (h1 | h2) <;> omega
      let e : Fin 2 ≃ Fin (trigBondRank n ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hmn.le)⟩) :=
        finCongr hrank.symm
      rw [← e.sum_comp, Fin.sum_univ_two]
      have h0 := ih hm_pos hm_lt_n (e 0)
      have h1 := ih hm_pos hm_lt_n (e 1)
      have he0 : (e 0).1 = 0 := rfl
      have he1 : (e 1).1 = 1 := rfl
      simp only [he0, he1, TTDecomposition.slice_apply] at h0 h1 ⊢
      rw [h0, h1]
      rfl

/-- Evaluating `qttCosPhaseTT k n ω θ₀` for $n \ge 1$ yields $\cos(\omega x_s + \theta_0)$. -/
theorem eval_qttCosPhaseTT (k : ℕ) {n : ℕ} (hn : 0 < n) (ω θ₀ : ℝ) (s : Fin n → Fin k) :
    (qttCosPhaseTT k n ω θ₀).eval s = Real.cos (ω * qttGridPoint k n s + θ₀) := by
  have hsum_angle : (∑ i : Fin n, trigSiteAngle k n ω θ₀ i (s i)) =
      ω * qttGridPoint k n s + θ₀ := by
    simp only [trigSiteAngle, Finset.sum_add_distrib, ← Finset.mul_sum, ← qttGridPoint_def]
    congr 1
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hn⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
      (fun h ↦ absurd hmem h)]
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero,
      Matrix.one_mul, TTDecomposition.slice_apply]
    have h0 : trigSiteAngle k 1 ω θ₀ 0 (s 0) = ω * qttGridPoint k 1 s + θ₀ := by
      rw [← hsum_angle, Fin.sum_univ_one]
    change rotSlice (trigSiteAngle k 1 ω θ₀ 0 (s 0)) 0 0 = _
    rw [h0, rotSlice_zero_zero]
  · rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    have hm_le : m ≤ m + 1 := Nat.le_of_succ_le (le_rfl : m + 1 ≤ m + 1)
    have hrank : trigBondRank (m + 1) ⟨m, Nat.lt_succ_of_le hm_le⟩ = 2 := by
      dsimp [trigBondRank]; rw [ite_eq_right_iff]; rintro (h1 | h2) <;> omega
    let e : Fin 2 ≃ Fin (trigBondRank (m + 1) ⟨m, Nat.lt_succ_of_le hm_le⟩) :=
      finCongr hrank.symm
    rw [← e.sum_comp, Fin.sum_univ_two]
    have h0 := prefixMat_qttCosPhaseTT_interior k (m + 1) ω θ₀ m hm_pos (Nat.lt_succ_self m) s (e 0)
    have h1 := prefixMat_qttCosPhaseTT_interior k (m + 1) ω θ₀ m hm_pos (Nat.lt_succ_self m) s (e 1)
    have he0 : (e 0).1 = 0 := rfl
    have he1 : (e 1).1 = 1 := rfl
    simp only [he0, he1, TTDecomposition.slice_apply] at h0 h1 ⊢
    rw [h0, h1]
    change rotSlice _ 0 0 * rotSlice _ 0 0 + rotSlice _ 0 1 * rotSlice _ 1 0 = _
    have hmul := congr_fun (congr_fun (rotSlice_mul
      (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < m),
        trigSiteAngle k (m + 1) ω θ₀ i (s i))
      (trigSiteAngle k (m + 1) ω θ₀ ⟨m, Nat.lt_succ_self m⟩ (s ⟨m, Nat.lt_succ_self m⟩))) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul
    rw [hmul, rotSlice_zero_zero]
    congr 1
    rw [← hsum_angle, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (m + 1) ↦ i.1 < m)]
    congr 1
    have hlast : Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ i.1 < m) = {Fin.last m} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_last]; omega
    rw [hlast, Finset.sum_singleton]; rfl

/-- The $k$-ary QTT discretization of $\cos(\omega x)$ admits an exact TT representation with
interior bond rank $2$ ($\chi_{\max} \le 2$) for $n \ge 1$. -/
theorem admitsTTWithRanks_qttUnivariate_cos (k : ℕ) {n : ℕ} (hn : 0 < n) (ω : ℝ) :
    AdmitsTTWithRanks (trigBondRank n) (qttUnivariate k n (fun x ↦ Real.cos (ω * x))) := by
  rw [admitsTTWithRanks_iff_eval]
  refine ⟨trigBondRank_zero n, trigBondRank_last n, qttCosPhaseTT k n ω 0, ?_⟩
  ext s
  rw [eval_qttCosPhaseTT k hn ω 0 s, add_zero, qttUnivariate_apply]

/-- The $k$-ary QTT discretization of $\sin(\omega x)$ admits an exact TT representation with
interior bond rank $2$ ($\chi_{\max} \le 2$) for $n \ge 1$. -/
theorem admitsTTWithRanks_qttUnivariate_sin (k : ℕ) {n : ℕ} (hn : 0 < n) (ω : ℝ) :
    AdmitsTTWithRanks (trigBondRank n) (qttUnivariate k n (fun x ↦ Real.sin (ω * x))) := by
  rw [admitsTTWithRanks_iff_eval]
  refine ⟨trigBondRank_zero n, trigBondRank_last n, qttCosPhaseTT k n ω (-(Real.pi / 2)), ?_⟩
  ext s
  rw [eval_qttCosPhaseTT k hn ω (-(Real.pi / 2)) s, ← sub_eq_add_neg, Real.cos_sub_pi_div_two,
    qttUnivariate_apply]

/-- The $2^n$-point binary QTT Chebyshev--Gauss node
$r_{j(s)} = \cos\left(\frac{\pi (2 j(s) + 1)}{2 \cdot 2^n}\right)$ indexed by qubit tuple
`s : Fin n → Fin 2`. -/
noncomputable def qttChebyshevGaussGrid (n : ℕ) (s : Fin n → Fin 2) : ℝ :=
  Real.cos (Real.pi * (qttGridPoint 2 n s + 1 / (2 : ℝ) ^ (n + 1)))

/-- Definitional expansion of `qttChebyshevGaussGrid`. -/
theorem qttChebyshevGaussGrid_def (n : ℕ) (s : Fin n → Fin 2) :
    qttChebyshevGaussGrid n s =
      Real.cos (Real.pi * (qttGridPoint 2 n s + 1 / (2 : ℝ) ^ (n + 1))) := by rfl

/-- `qttChebyshevGaussGrid n s` equals the classical Chebyshev--Gauss zero
$\cos\left(\frac{\pi (2 j + 1)}{2 \cdot 2^n}\right)$ at integer index
$j = \mathrm{qttNatIndex}\,2\,n\,s$. -/
theorem qttChebyshevGaussGrid_eq_cos_natIndex (n : ℕ) (s : Fin n → Fin 2) :
    qttChebyshevGaussGrid n s =
      Real.cos (Real.pi * (2 * (qttNatIndex 2 n s : ℝ) + 1) / (2 * (2 : ℝ) ^ n)) := by
  rw [qttChebyshevGaussGrid_def, qttGridPoint_eq_qttNatIndex_div two_pos, pow_succ]
  congr 1
  field_simp
  ring

/-- Any first-kind Chebyshev polynomial $T_m$ discretized over the $2^n$ binary QTT
Chebyshev--Gauss nodes admits an exact MPS representation with constant bond dimension
$\chi_{\max} \le 2$ (independent of degree $m$ and qubit count $n \ge 1$). -/
theorem admitsTTWithRanks_qttChebyshevGauss_T {n : ℕ} (hn : 0 < n) (m : ℕ) :
    AdmitsTTWithRanks (trigBondRank n)
      (fun s : Fin n → Fin 2 ↦ (Polynomial.Chebyshev.T ℝ m).eval (qttChebyshevGaussGrid n s)) := by
  rw [admitsTTWithRanks_iff_eval]
  refine ⟨trigBondRank_zero n, trigBondRank_last n,
    qttCosPhaseTT 2 n ((m : ℝ) * Real.pi) ((m : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)), ?_⟩
  ext s
  rw [eval_qttCosPhaseTT 2 hn, qttChebyshevGaussGrid_def, Polynomial.Chebyshev.T_real_cos]
  congr 1
  push_cast
  ring

/-- Bond-rank profile with boundary ranks $1$ and interior bond ranks $\ell$
($\chi_{\max} \le \ell$). -/
def periodicBondRank (n ℓ : ℕ) (m : Fin (n + 1)) : ℕ :=
  if m.1 = 0 ∨ m.1 = n then 1 else ℓ

/-- Definitional expansion of `periodicBondRank`. -/
theorem periodicBondRank_def (n ℓ : ℕ) (m : Fin (n + 1)) :
    periodicBondRank n ℓ m = if m.1 = 0 ∨ m.1 = n then 1 else ℓ := by rfl

@[simp, grind =]
theorem periodicBondRank_zero (n ℓ : ℕ) : periodicBondRank n ℓ 0 = 1 := by
  simp [periodicBondRank]

@[simp, grind =]
theorem periodicBondRank_last (n ℓ : ℕ) : periodicBondRank n ℓ (Fin.last n) = 1 := by
  simp [periodicBondRank]

/-- Every bond rank in `periodicBondRank n ℓ` is at most $\ell$ for $\ell \ge 1$. -/
theorem mpsMaxBond_periodicBondRank_le (n : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    mpsMaxBond (periodicBondRank n ℓ) ≤ ℓ := by
  rw [mpsMaxBond_le_iff]
  intro m
  dsimp only [periodicBondRank]
  split_ifs <;> omega

instance instNeZeroPeriodicBondRankZero (n ℓ : ℕ) : NeZero (periodicBondRank n ℓ 0) :=
  ⟨by rw [periodicBondRank_zero]; exact one_ne_zero⟩

instance instNeZeroPeriodicBondRankLast (n ℓ : ℕ) :
    NeZero (periodicBondRank n ℓ (Fin.last n)) :=
  ⟨by rw [periodicBondRank_last]; exact one_ne_zero⟩

/-- Exact bond-rank-$\ell$ QTT automaton decomposition of an $\ell$-periodic sequence
$v : \mathbb{N} \to R$ on the $k^n$-point grid. -/
def qttPeriodicTT {R : Type*} [Zero R] [One R] (k n ℓ : ℕ) (v : ℕ → R) :
    TTDecomposition n (fun _ ↦ k) (periodicBondRank n ℓ) R where
  cores i α s β :=
    if i.1 + 1 = n then
      v ((if i.1 = 0 then 0 else α.1) * k + s.1)
    else
      if β.1 = ((if i.1 = 0 then 0 else α.1) * k + s.1) % ℓ then 1 else 0

/-- Definitional expansion of `qttPeriodicTT`. -/
theorem qttPeriodicTT_def {R : Type*} [Zero R] [One R] (k n ℓ : ℕ) (v : ℕ → R) :
    qttPeriodicTT k n ℓ v = ⟨fun i α s β ↦
      if i.1 + 1 = n then
        v ((if i.1 = 0 then 0 else α.1) * k + s.1)
      else
        if β.1 = ((if i.1 = 0 then 0 else α.1) * k + s.1) % ℓ then 1 else 0⟩ := by rfl

private lemma prefixMat_qttPeriodicTT {R : Type*} [Semiring R] (k n ℓ : ℕ) (hℓ : 0 < ℓ)
    (v : ℕ → R) (m : ℕ) (hm0 : 0 < m) (hmn : m < n) (s : Fin n → Fin k)
    (β : Fin (periodicBondRank n ℓ ⟨m, Nat.lt_succ_of_le hmn.le⟩)) :
    (qttPeriodicTT k n ℓ v).prefixMat m hmn.le s
        ⟨0, NeZero.pos (periodicBondRank n ℓ (0 : Fin (n + 1)))⟩ β =
      if β.1 = (qttNatIndex k m (fun i : Fin m ↦ s ⟨i.1, Nat.lt_trans i.2 hmn⟩)) % ℓ
      then 1 else 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hm_lt_n : m < n := Nat.lt_of_succ_lt hmn
    have hne : m + 1 ≠ n := hmn.ne
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
        TTDecomposition.slice_apply]
      have hidx : qttNatIndex k 1 (fun i : Fin 1 ↦ s ⟨i.1, Nat.lt_trans i.2 hmn⟩) =
          (s ⟨0, hm_lt_n⟩).1 := by
        rw [qttNatIndex_def, Fin.sum_univ_one]; simp
      dsimp only [qttPeriodicTT]
      rw [hidx]
      simp [hne]
    · have hrank : periodicBondRank n ℓ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hmn.le)⟩ = ℓ := by
        dsimp [periodicBondRank]; rw [ite_eq_right_iff]; rintro (h1 | h2) <;> omega
      let r_prev := (qttNatIndex k m (fun i : Fin m ↦ s ⟨i.1, Nat.lt_trans i.2 hm_lt_n⟩)) % ℓ
      let γ₀ : Fin (periodicBondRank n ℓ ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hmn.le)⟩) :=
        ⟨r_prev, by rw [hrank]; exact Nat.mod_lt _ hℓ⟩
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        Finset.sum_eq_single γ₀ (fun γ _ hγ ↦ by
          rw [ih hm_pos hm_lt_n γ,
            ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hγ, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ γ₀) h),
        ih hm_pos hm_lt_n γ₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
        TTDecomposition.slice_apply]
      dsimp only [qttPeriodicTT]
      have hm0' : m ≠ 0 := hm_pos.ne'
      have hsnoc : (fun i : Fin (m + 1) ↦ s ⟨i.1, Nat.lt_trans i.2 hmn⟩) =
          Fin.snoc (fun i : Fin m ↦ s ⟨i.1, Nat.lt_trans i.2 hm_lt_n⟩) (s ⟨m, hm_lt_n⟩) := by
        ext i
        exact Fin.lastCases (by simp) (fun j ↦ by simp) i
      have hmod : (γ₀.1 * k + (s ⟨m, hm_lt_n⟩).1) % ℓ =
          (qttNatIndex k (m + 1) (fun i : Fin (m + 1) ↦ s ⟨i.1, Nat.lt_trans i.2 hmn⟩)) % ℓ := by
        rw [hsnoc, qttNatIndex_snoc]
        change ((qttNatIndex k m _ % ℓ) * k + (s ⟨m, hm_lt_n⟩).1) % ℓ = _
        rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
      simp only [hne, ↓reduceIte, hm0', hmod]

/-- Evaluating `qttPeriodicTT` on an $\ell$-periodic sequence $v : \mathbb{N} \to R$ produces
`v (qttNatIndex k n s)` at every $n$-digit grid index ($n \ge 1, \ell \ge 1$). -/
theorem eval_qttPeriodicTT {R : Type*} [Semiring R] (k : ℕ) {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    {v : ℕ → R} (hv : Function.Periodic v ℓ) (s : Fin n → Fin k) :
    (qttPeriodicTT k n ℓ v).eval s = v (qttNatIndex k n s) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero,
      Matrix.one_mul, TTDecomposition.slice_apply]
    have hidx : qttNatIndex k 1 s = (s 0).1 := by
      rw [qttNatIndex_def, Fin.sum_univ_one]; simp
    dsimp only [qttPeriodicTT]
    simp [hidx]
  · rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    have hm_le : m ≤ m + 1 := Nat.le_of_succ_le (le_rfl : m + 1 ≤ m + 1)
    have hrank : periodicBondRank (m + 1) ℓ ⟨m, Nat.lt_succ_of_le hm_le⟩ = ℓ := by
      dsimp [periodicBondRank]; rw [ite_eq_right_iff]; rintro (h1 | h2) <;> omega
    let r_prev := (qttNatIndex k m (Fin.init s)) % ℓ
    let γ₀ : Fin (periodicBondRank (m + 1) ℓ ⟨m, Nat.lt_succ_of_le hm_le⟩) :=
      ⟨r_prev, by rw [hrank]; exact Nat.mod_lt _ hℓ⟩
    have hinit : (fun i : Fin m ↦ s ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩) = Fin.init s :=
      rfl
    rw [Finset.sum_eq_single γ₀ (fun γ _ hγ ↦ by
        rw [prefixMat_qttPeriodicTT k (m + 1) ℓ hℓ v m hm_pos (Nat.lt_succ_self m) s γ, hinit,
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hγ, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ γ₀) h),
      prefixMat_qttPeriodicTT k (m + 1) ℓ hℓ v m hm_pos (Nat.lt_succ_self m) s γ₀, hinit,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, TTDecomposition.slice_apply]
    dsimp only [qttPeriodicTT]
    have hm0' : m ≠ 0 := hm_pos.ne'
    simp only [↓reduceIte, hm0']
    have hsnoc : s = Fin.snoc (Fin.init s) (s (Fin.last m)) := (Fin.snoc_init_self s).symm
    have hper : ∀ a b : ℕ, a % ℓ = b % ℓ → v a = v b := fun a b hab ↦ by
      rw [← hv.map_mod_nat a, hab, hv.map_mod_nat b]
    apply hper
    conv_rhs => rw [hsnoc, qttNatIndex_snoc]
    change (qttNatIndex k m (Fin.init s) % ℓ * k + (s (Fin.last m)).1) % ℓ = _
    rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

/-- Every $\ell$-periodic vector ($\ell \ge 1$) on the $k^n$-point QTT grid ($n \ge 1$) admits an
exact MPS representation with bond dimension $\chi_{\max} \le \ell$. -/
theorem admitsTTWithRanks_qttPeriodic {R : Type*} [Semiring R] (k : ℕ) {n ℓ : ℕ} (hn : 0 < n)
    (hℓ : 0 < ℓ) {v : ℕ → R} (hv : Function.Periodic v ℓ) :
    AdmitsTTWithRanks (periodicBondRank n ℓ) (fun s : Fin n → Fin k ↦ v (qttNatIndex k n s)) := by
  rw [admitsTTWithRanks_iff_eval]
  refine ⟨periodicBondRank_zero n ℓ, periodicBondRank_last n ℓ, qttPeriodicTT k n ℓ v, ?_⟩
  ext s
  exact eval_qttPeriodicTT k hn hℓ hv s

end CanonicalLowRank

end Papers.arxiv_2407_09609

end
