module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Revisiting Fekete's
   Lemma, Subadditive and Periodic Sequences", arXiv:2410.21437,
   https://arxiv.org/abs/2410.21437. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_21437/README.md.
-/

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Ostrowski-Type and Hermite--Hadamard Type Inequalities for Finite Subadditive Sequences

This module formalizes the finite-sequence inequalities from Section 3 of Angshuman R. Goswami,
*Revisiting Fekete's Lemma, Subadditive and Periodic Sequences* (`arXiv:2410.21437`), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Arithmetic mean, sequence height, and discrete Ostrowski inequality**: `seqMean`, `seqHeight`,
   their basic API (`seqMean_def`, `seqMean_zero`, `seqMean_one`, `seqHeight_def`,
   `seqHeight_nonneg`, `seqHeight_zero`, `seqHeight_one`, `abs_sub_le_seqHeight`), and the
   deviation estimate `abs_seqMean_sub_le_seqHeight` bounding $|\mathcal{M}_{u_n} - u_i|$ by
   $\mathcal{H}$ for every $1 \le i \le n$.
2. **Hermite--Hadamard type bounds for finite subadditive sequences**: both under the sharper
   finite-horizon subadditivity hypothesis up to $n$ (`hermiteHadamard_seq_upper_of_fin`,
   `hermiteHadamard_seq_lower_of_fin`, `hermiteHadamard_seq_even_of_fin`,
   `hermiteHadamard_seq_odd_of_fin`, `hermiteHadamard_seq_of_fin`) and deduced directly for
   globally positive-index subadditive sequences `Subadditive.PosSubadditive u`
   (`hermiteHadamard_seq_upper`, `hermiteHadamard_seq_even`, `hermiteHadamard_seq_odd`,
   `hermiteHadamard_seq`). Note that the universal finite-horizon lower bound
   $\frac{1}{2}(1 + \frac{1}{n}) u_n \le \mathcal{M}_{u_n}$ holds for every $n \ge 1$ regardless
   of parity, and implies the even-case bound since $u_n \le 2 u_{n/2}$ for even $n \ge 2$.
3. **Witnesses and sharpness checks**: equality on linear sequences (`linear_seqMean`), strict
   two-sided bounds and nonzero height on the affine subadditive sequence $u_k = k + 1$
   (`affine_posSubadditive_witness`), separation between finite-horizon and global positive-index
   subadditivity (`finSubadditive_not_posSubadditive_witness`), and failure of the upper bound on
   $u_k = k^2$ (`not_hermiteHadamard_upper_sq`).

## Main declarations

* `Papers.arxiv_2410_21437.seqMean`, `seqMean_def`, `seqMean_zero`: arithmetic mean of a finite
  real sequence $\langle u_i \rangle_{i=1}^n$.
* `Papers.arxiv_2410_21437.seqHeight`, `seqHeight_def`, `seqHeight_nonneg`,
  `abs_sub_le_seqHeight`: height $\sup_{i \ne j,\, 1 \le i, j \le n} |u_i - u_j|$ of a finite real
  sequence.
* `Papers.arxiv_2410_21437.abs_seqMean_sub_le_seqHeight`: discrete Ostrowski-type bound
  $|\mathcal{M}_{u_n} - u_i| \le \mathcal{H}$.
* `Papers.arxiv_2410_21437.hermiteHadamard_seq_upper_of_fin`,
  `Papers.arxiv_2410_21437.hermiteHadamard_seq_upper`: upper Hermite--Hadamard bound
  $\mathcal{M}_{u_n} \le \frac{n + 1}{2} u_1$.
* `Papers.arxiv_2410_21437.hermiteHadamard_seq_even`,
  `Papers.arxiv_2410_21437.hermiteHadamard_seq_odd`,
  `Papers.arxiv_2410_21437.hermiteHadamard_seq`: two-sided Hermite--Hadamard bounds for even,
  odd, and general $n \ge 1$.

## Source correspondence

Reference: `main.tex` (`\section{On Hermite--Hadamard type
inequalities}`, lines 303--389).

* Lines 311--321 --- `seqMean`, `seqHeight`, `abs_seqMean_sub_le_seqHeight`.
* `\label{T100}` / `\label{E100}` (lines 335--389) --- `hermiteHadamard_seq_upper_of_fin`,
  `hermiteHadamard_seq_upper`, `hermiteHadamard_seq_even`, `hermiteHadamard_seq_odd`,
  `hermiteHadamard_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21437

/-! ### 1. Arithmetic mean, sequence height, and Ostrowski-type deviation bound -/

section Ostrowski

/-- Arithmetic mean $\mathcal{M}_{u_n} = \frac{1}{n} \sum_{i=1}^n u_i$ of the finite sequence
$\langle u_i \rangle_{i=1}^n$. For $n = 0$ this evaluates to $0$. -/
noncomputable def seqMean (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 n, u i) / (n : ℝ)

/-- Definitional expansion of `seqMean`. -/
theorem seqMean_def (u : ℕ → ℝ) (n : ℕ) :
    seqMean u n = (∑ i ∈ Finset.Icc 1 n, u i) / (n : ℝ) := by rfl

/-- The arithmetic mean of the empty sequence ($n = 0$) is $0$. -/
@[simp] theorem seqMean_zero (u : ℕ → ℝ) : seqMean u 0 = 0 := by
  simp [seqMean_def]

/-- The arithmetic mean of a length-$1$ sequence equals its first term $u_1$. -/
@[simp] theorem seqMean_one (u : ℕ → ℝ) : seqMean u 1 = u 1 := by
  simp [seqMean_def]

/-- Height $\mathcal{H} = \sup_{i \ne j,\, 1 \le i, j \le n} |u_i - u_j|$ of the finite sequence
$\langle u_i \rangle_{i=1}^n$. For $n \le 1$ the supremum is over the empty set and equals $0$. -/
noncomputable def seqHeight (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n, i ≠ j ∧ d = |u i - u j| }

/-- Definitional expansion of `seqHeight`. -/
theorem seqHeight_def (u : ℕ → ℝ) (n : ℕ) :
    seqHeight u n =
      sSup { d : ℝ | ∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n, i ≠ j ∧ d = |u i - u j| } := by
  rfl

private theorem seqHeight_set_bddAbove (u : ℕ → ℝ) (n : ℕ) :
    BddAbove
      { d : ℝ | ∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n, i ≠ j ∧ d = |u i - u j| } := by
  refine ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image
    (fun p : ℕ × ℕ ↦ |u p.1 - u p.2|)).bddAbove.mono ?_
  rintro d ⟨i, hi, j, hj, -, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)

/-- The sequence height `seqHeight u n` is nonnegative for all $u$ and $n$. -/
theorem seqHeight_nonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ seqHeight u n := by
  rw [seqHeight_def]
  set S : Set ℝ :=
    { d : ℝ | ∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n, i ≠ j ∧ d = |u i - u j| }
  rcases S.eq_empty_or_nonempty with hS | ⟨d, hd⟩
  · simp [hS]
  · obtain ⟨i, hi, j, hj, hij, rfl⟩ := hd
    exact (abs_nonneg _).trans (le_csSup (seqHeight_set_bddAbove u n) ⟨i, hi, j, hj, hij, rfl⟩)

/-- The height of the empty sequence ($n = 0$) is $0$. -/
@[simp] theorem seqHeight_zero (u : ℕ → ℝ) : seqHeight u 0 = 0 := by
  simp [seqHeight_def]

/-- The height of a length-$1$ sequence is $0$. -/
@[simp] theorem seqHeight_one (u : ℕ → ℝ) : seqHeight u 1 = 0 := by
  have hS :
      { d : ℝ | ∃ i ∈ Finset.Icc 1 1, ∃ j ∈ Finset.Icc 1 1, i ≠ j ∧ d = |u i - u j| } = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro i hi j hj hij
    omega
  rw [seqHeight_def, hS, Real.sSup_empty]

/-- Any pairwise absolute difference $|u_i - u_j|$ with $1 \le i, j \le n$ is bounded above by
`seqHeight u n`. -/
theorem abs_sub_le_seqHeight (u : ℕ → ℝ) {n i j : ℕ} (hi : i ∈ Finset.Icc 1 n)
    (hj : j ∈ Finset.Icc 1 n) : |u i - u j| ≤ seqHeight u n := by
  by_cases hij : i = j
  · subst hij
    simpa using seqHeight_nonneg u n
  · rw [seqHeight_def]
    exact le_csSup (seqHeight_set_bddAbove u n) ⟨i, hi, j, hj, hij, rfl⟩

/-- Discrete Ostrowski-type inequality: for $1 \le n$ and $1 \le i \le n$, the deviation of
$u_i$ from the arithmetic mean `seqMean u n` is at most the sequence height `seqHeight u n`. -/
theorem abs_seqMean_sub_le_seqHeight (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : |seqMean u n - u i| ≤ seqHeight u n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard : (Finset.Icc 1 n).card = n := by simp
  have hmean_sub : seqMean u n - u i = (∑ j ∈ Finset.Icc 1 n, (u j - u i)) / (n : ℝ) := by
    rw [seqMean_def, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hn_pos.ne']
  rw [hmean_sub, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  calc
    |∑ j ∈ Finset.Icc 1 n, (u j - u i)|
        ≤ ∑ j ∈ Finset.Icc 1 n, |u j - u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 n, seqHeight u n :=
        Finset.sum_le_sum fun j hj ↦ abs_sub_le_seqHeight u hj hi
    _ = seqHeight u n * (n : ℝ) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]

end Ostrowski

/-! ### 2. Hermite--Hadamard type inequalities for finite subadditive sequences -/

section HermiteHadamard

private theorem sum_Icc_one_natCast (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    push_cast
    linarith

private theorem apply_le_natCast_mul_one_of_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → u (a + b) ≤ u a + u b) {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ n) : u k ≤ (k : ℝ) * u 1 := by
  induction k, hk_pos using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hk_le
    calc
      u (m + 1) ≤ u m + u 1 := hu m 1 hm le_rfl hk_le
      _ ≤ (m : ℝ) * u 1 + u 1 := by linarith [ih hm_le]
      _ = ((m + 1 : ℕ) : ℝ) * u 1 := by push_cast; ring

/-- Finite-horizon upper Hermite--Hadamard bound: if $u$ is subadditive on positive indices
$a + b \le n$ with $1 \le n$, then $\mathcal{M}_{u_n} \le \frac{n + 1}{2} u_1$. -/
theorem hermiteHadamard_seq_upper_of_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → u (a + b) ≤ u a + u b) (hn : 1 ≤ n) :
    seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ k ∈ Finset.Icc 1 n, u k ≤ (n : ℝ) * (((n : ℝ) + 1) / 2 * u 1) := by
    calc
      ∑ k ∈ Finset.Icc 1 n, u k ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * u 1 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        exact apply_le_natCast_mul_one_of_fin hu hk.1 hk.2
      _ = (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) * u 1 := (Finset.sum_mul _ _ _).symm
      _ = (n : ℝ) * (((n : ℝ) + 1) / 2 * u 1) := by
        have htri : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
          linarith [sum_Icc_one_natCast n]
        rw [htri]
        ring
  rw [seqMean_def, div_le_iff₀ hn_pos]
  linarith

/-- Finite-horizon universal lower Hermite--Hadamard bound: if $u$ is subadditive on positive
indices $a + b \le n$ with $1 \le n$, then
$\frac{1}{2}\left(1 + \frac{1}{n}\right) u_n \le \mathcal{M}_{u_n}$. -/
theorem hermiteHadamard_seq_lower_of_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → u (a + b) ≤ u a + u b) (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n ≤ seqMean u n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hreflect : ∑ j ∈ Finset.Icc 1 (n - 1), u (n - j) = ∑ j ∈ Finset.Icc 1 (n - 1), u j :=
    Finset.sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦
        ⟨n - k, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
          simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hsub_sum :
      ((n : ℝ) - 1) * u n ≤ 2 * ∑ j ∈ Finset.Icc 1 (n - 1), u j := by
    have hcard : ((Finset.Icc 1 (n - 1)).card : ℝ) = (n : ℝ) - 1 := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hle :
        ∑ _j ∈ Finset.Icc 1 (n - 1), u n ≤ ∑ j ∈ Finset.Icc 1 (n - 1), (u j + u (n - j)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hjn : j + (n - j) = n := by omega
      calc
        u n = u (j + (n - j)) := by rw [hjn]
        _ ≤ u j + u (n - j) := hu j (n - j) hj.1 (by omega) (by omega)
    calc
      ((n : ℝ) - 1) * u n = ∑ _j ∈ Finset.Icc 1 (n - 1), u n := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), (u j + u (n - j)) := hle
      _ = (∑ j ∈ Finset.Icc 1 (n - 1), u j) + ∑ j ∈ Finset.Icc 1 (n - 1), u (n - j) :=
        Finset.sum_add_distrib
      _ = 2 * ∑ j ∈ Finset.Icc 1 (n - 1), u j := by rw [hreflect, two_mul]
  have hsum_split : ∑ j ∈ Finset.Icc 1 n, u j = (∑ j ∈ Finset.Icc 1 (n - 1), u j) + u n := by
    have hne : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hne, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n - 1))]
    rw [← hne]
  have hbound : ((n : ℝ) + 1) * u n ≤ 2 * ∑ j ∈ Finset.Icc 1 n, u j := by
    linarith
  rw [seqMean_def, le_div_iff₀ hn_pos]
  have hcoef :
      (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n * (n : ℝ) = ((n : ℝ) + 1) / 2 * u n := by
    field_simp [hn_pos.ne']
  rw [hcoef]
  linarith

/-- Finite-horizon even Hermite--Hadamard bounds: if $u$ is subadditive on positive indices
$a + b \le n$ with $1 \le n$ and $n$ is even, then
$\frac{1}{2}\left(1 + \frac{2}{n}\right) u_n - \frac{1}{n} u_{n/2} \le \mathcal{M}_{u_n} \le
\frac{n + 1}{2} u_1$. -/
theorem hermiteHadamard_seq_even_of_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → u (a + b) ≤ u a + u b) (hn : 1 ≤ n)
    (he : Even n) :
    (1 / 2 : ℝ) * (1 + 2 / (n : ℝ)) * u n - (1 / (n : ℝ)) * u (n / 2) ≤ seqMean u n ∧
      seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk⟩ := he
  have hk_pos : 1 ≤ k := by omega
  have hk_half : n / 2 = k := by omega
  have hmid : u n ≤ 2 * u (n / 2) := by
    rw [hk_half]
    calc
      u n = u (k + k) := by rw [hk]
      _ ≤ u k + u k := hu k k hk_pos hk_pos (by omega)
      _ = 2 * u k := (two_mul (u k)).symm
  have hdiff :
      (1 / 2 : ℝ) * (1 + 2 / (n : ℝ)) * u n - (1 / (n : ℝ)) * u (n / 2) ≤
        (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n := by
    have hid :
        (1 / 2 : ℝ) * (1 + 2 / (n : ℝ)) * u n - (1 / (n : ℝ)) * u (n / 2) =
          (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n + (u n - 2 * u (n / 2)) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    rw [hid]
    have hrem : (u n - 2 * u (n / 2)) / (2 * (n : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmid) (by positivity)
    linarith
  exact ⟨hdiff.trans (hermiteHadamard_seq_lower_of_fin hu hn),
    hermiteHadamard_seq_upper_of_fin hu hn⟩

/-- Finite-horizon odd Hermite--Hadamard bounds: if $u$ is subadditive on positive indices
$a + b \le n$ with $1 \le n$ and $n$ is odd, then
$\frac{1}{2}\left(1 + \frac{1}{n}\right) u_n \le \mathcal{M}_{u_n} \le \frac{n + 1}{2} u_1$. -/
theorem hermiteHadamard_seq_odd_of_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → u (a + b) ≤ u a + u b) (hn : 1 ≤ n)
    (ho : Odd n) :
    (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n ≤ seqMean u n ∧
      seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨m, rfl⟩ := ho
  have hm_card : ((Finset.Icc 1 m).card : ℝ) = (m : ℝ) := by simp
  have hpair_sum :
      (m : ℝ) * u (2 * m + 1) ≤
        ∑ j ∈ Finset.Icc 1 m, (u j + u (2 * m + 1 - j)) := by
    calc
      (m : ℝ) * u (2 * m + 1) = ∑ _j ∈ Finset.Icc 1 m, u (2 * m + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hm_card]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (u j + u (2 * m + 1 - j)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hsum_idx : j + (2 * m + 1 - j) = 2 * m + 1 := by omega
        calc
          u (2 * m + 1) = u (j + (2 * m + 1 - j)) := by rw [hsum_idx]
          _ ≤ u j + u (2 * m + 1 - j) := hu j (2 * m + 1 - j) hj.1 (by omega) (by omega)
  have hshift_sum :
      ∑ j ∈ Finset.Icc 1 m, u (2 * m + 1 - j) = ∑ k ∈ Finset.Icc (m + 1) (2 * m), u k := by
    refine Finset.sum_bij (fun j _ ↦ 2 * m + 1 - j)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨2 * m + 1 - k, by simp only [Finset.mem_Icc] at hk ⊢; omega, by
        simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hsplit1 :
      ∑ j ∈ Finset.Icc 1 (2 * m), u j =
        (∑ j ∈ Finset.Icc 1 m, u j) + ∑ k ∈ Finset.Icc (m + 1) (2 * m), u k := by
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_Icc] at ha hb
      omega
    have hunion : Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) = Finset.Icc 1 (2 * m) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hsplit2 :
      ∑ j ∈ Finset.Icc 1 (2 * m + 1), u j =
        (∑ j ∈ Finset.Icc 1 (2 * m), u j) + u (2 * m + 1) :=
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 (2 * m)) u
  have hlow_sum :
      ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 * (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * u (2 * m + 1)) ≤
        ∑ j ∈ Finset.Icc 1 (2 * m + 1), u j := by
    have h1 :
        (m : ℝ) * u (2 * m + 1) ≤ ∑ j ∈ Finset.Icc 1 (2 * m), u j := by
      calc
        (m : ℝ) * u (2 * m + 1) ≤ ∑ j ∈ Finset.Icc 1 m, (u j + u (2 * m + 1 - j)) := hpair_sum
        _ = (∑ j ∈ Finset.Icc 1 m, u j) + ∑ j ∈ Finset.Icc 1 m, u (2 * m + 1 - j) :=
            Finset.sum_add_distrib
        _ = ∑ j ∈ Finset.Icc 1 (2 * m), u j := by rw [hshift_sum, ← hsplit1]
    have hlhs :
        ((2 * m + 1 : ℕ) : ℝ) *
            (1 / 2 * (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * u (2 * m + 1)) =
          ((m : ℝ) + 1) * u (2 * m + 1) := by
      push_cast
      field_simp [show (2 : ℝ) * (m : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [hlhs, hsplit2]
    linarith
  have hlow :
      (1 / 2 : ℝ) * (1 + 1 / ((2 * m + 1 : ℕ) : ℝ)) * u (2 * m + 1) ≤
        seqMean u (2 * m + 1) := by
    rw [seqMean_def, le_div_iff₀ hn_pos, mul_comm]
    exact hlow_sum
  exact ⟨hlow, hermiteHadamard_seq_upper_of_fin hu hn⟩

/-- Combined finite-horizon Hermite--Hadamard bounds covering both even and odd $n \ge 1$. -/
theorem hermiteHadamard_seq_of_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → u (a + b) ≤ u a + u b) (hn : 1 ≤ n) :
    (Even n →
      (1 / 2 : ℝ) * (1 + 2 / (n : ℝ)) * u n - (1 / (n : ℝ)) * u (n / 2) ≤ seqMean u n ∧
        seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1) ∧
    (Odd n →
      (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n ≤ seqMean u n ∧
        seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1) :=
  ⟨fun he ↦ hermiteHadamard_seq_even_of_fin hu hn he,
    fun ho ↦ hermiteHadamard_seq_odd_of_fin hu hn ho⟩

/-- Upper Hermite--Hadamard bound for positive-index subadditive sequences: for $1 \le n$,
$\mathcal{M}_{u_n} \le \frac{n + 1}{2} u_1$. -/
theorem hermiteHadamard_seq_upper {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u) {n : ℕ}
    (hn : 1 ≤ n) : seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1 :=
  hermiteHadamard_seq_upper_of_fin (fun a b ha hb _ ↦ hu a b ha hb) hn

/-- Even-case Hermite--Hadamard type bounds for positive-index subadditive sequences: for
$1 \le n$ with $n$ even,
$\frac{1}{2}\left(1 + \frac{2}{n}\right) u_n - \frac{1}{n} u_{n/2} \le \mathcal{M}_{u_n} \le
\frac{n + 1}{2} u_1$. -/
theorem hermiteHadamard_seq_even {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u) {n : ℕ}
    (hn : 1 ≤ n) (he : Even n) :
    (1 / 2 : ℝ) * (1 + 2 / (n : ℝ)) * u n - (1 / (n : ℝ)) * u (n / 2) ≤ seqMean u n ∧
      seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1 :=
  hermiteHadamard_seq_even_of_fin (fun a b ha hb _ ↦ hu a b ha hb) hn he

/-- Odd-case Hermite--Hadamard type bounds for positive-index subadditive sequences: for
$1 \le n$ with $n$ odd,
$\frac{1}{2}\left(1 + \frac{1}{n}\right) u_n \le \mathcal{M}_{u_n} \le \frac{n + 1}{2} u_1$. -/
theorem hermiteHadamard_seq_odd {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u) {n : ℕ}
    (hn : 1 ≤ n) (ho : Odd n) :
    (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n ≤ seqMean u n ∧
      seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1 :=
  hermiteHadamard_seq_odd_of_fin (fun a b ha hb _ ↦ hu a b ha hb) hn ho

/-- Combined Hermite--Hadamard type bounds for positive-index subadditive sequences, covering both
even and odd lengths $n \ge 1$. -/
theorem hermiteHadamard_seq {u : ℕ → ℝ} (hu : Subadditive.PosSubadditive u) {n : ℕ}
    (hn : 1 ≤ n) :
    (Even n →
      (1 / 2 : ℝ) * (1 + 2 / (n : ℝ)) * u n - (1 / (n : ℝ)) * u (n / 2) ≤ seqMean u n ∧
        seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1) ∧
    (Odd n →
      (1 / 2 : ℝ) * (1 + 1 / (n : ℝ)) * u n ≤ seqMean u n ∧
        seqMean u n ≤ ((n : ℝ) + 1) / 2 * u 1) :=
  ⟨fun he ↦ hermiteHadamard_seq_even hu hn he, fun ho ↦ hermiteHadamard_seq_odd hu hn ho⟩

end HermiteHadamard

/-! ### 3. Concrete witnesses and hypothesis sharpness checks -/

section Witnesses

/-- Equality witness: for the linear sequence $u_k = k$, the arithmetic mean equals
$\frac{n + 1}{2} u_1 = \frac{n + 1}{2}$ for every $n \ge 1$, attaining equality in
`hermiteHadamard_seq_upper`. -/
theorem linear_seqMean {n : ℕ} (hn : 1 ≤ n) :
    seqMean (fun k : ℕ ↦ (k : ℝ)) n = ((n : ℝ) + 1) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    linarith [sum_Icc_one_natCast n]
  rw [seqMean_def, hsum]
  field_simp [hn_pos.ne']

/-- Active non-vacuity witness: the affine sequence $u_k = k + 1$ is strictly positive-index
subadditive and satisfies strict two-sided Hermite--Hadamard bounds at $n = 2$ and $n = 3$, with
positive height $\mathcal{H} = 2$ at $n = 3$ and $|\mathcal{M}_{u_3} - u_1| = 1 < 2$. -/
theorem affine_posSubadditive_witness :
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    Subadditive.PosSubadditive u ∧
    seqMean u 2 = 5 / 2 ∧
    (1 / 2 : ℝ) * (1 + 2 / (2 : ℝ)) * u 2 - (1 / (2 : ℝ)) * u (2 / 2) < seqMean u 2 ∧
    seqMean u 2 < ((2 : ℝ) + 1) / 2 * u 1 ∧
    seqMean u 3 = 3 ∧
    (1 / 2 : ℝ) * (1 + 1 / (3 : ℝ)) * u 3 < seqMean u 3 ∧
    seqMean u 3 < ((3 : ℝ) + 1) / 2 * u 1 ∧
    seqHeight u 3 = 2 ∧
    |seqMean u 3 - u 1| < seqHeight u 3 := by
  intro u
  have hsub : Subadditive.PosSubadditive u := fun m n _ _ ↦ by
    dsimp only [u]; push_cast; linarith
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hmean2 : seqMean u 2 = 5 / 2 := by
    rw [seqMean_def, hIcc2]
    norm_num [u]
  have hmean3 : seqMean u 3 = 3 := by
    rw [seqMean_def, hIcc3]
    norm_num [u]
  have hheight3 : seqHeight u 3 = 2 := by
    rw [seqHeight_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|u 1 - u 3|, ⟨1, by decide, 3, by decide, by decide, rfl⟩⟩ ?_
      rintro d ⟨i, hi, j, hj, -, rfl⟩
      rw [Finset.mem_Icc] at hi hj
      have hi1 : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi.1
      have hi3 : (i : ℝ) ≤ 3 := Nat.cast_le.mpr hi.2
      have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj.1
      have hj3 : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj.2
      dsimp only [u]
      rw [abs_le]
      constructor <;> linarith
    · have h13 : |u 1 - u 3| = 2 := by dsimp only [u]; norm_num
      rw [← h13]
      exact le_csSup (seqHeight_set_bddAbove u 3) ⟨1, by decide, 3, by decide, by decide, rfl⟩
  refine ⟨hsub, hmean2, ?_, ?_, hmean3, ?_, ?_, hheight3, ?_⟩
  · rw [hmean2]; dsimp only [u]; norm_num
  · rw [hmean2]; dsimp only [u]; norm_num
  · rw [hmean3]; dsimp only [u]; norm_num
  · rw [hmean3]; dsimp only [u]; norm_num
  · rw [hmean3, hheight3]; dsimp only [u]; norm_num

/-- Separation witness: the truncated sequence $u_k = k$ for $k \le 3$ and $u_k = 100$ for
$k > 3$ satisfies the finite-horizon subadditivity hypothesis up to $n = 3$ (so
`hermiteHadamard_seq_odd_of_fin` applies), yet is not globally positive-index subadditive. -/
theorem finSubadditive_not_posSubadditive_witness :
    let u : ℕ → ℝ := fun k ↦ if k ≤ 3 then (k : ℝ) else 100
    (∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 3 → u (a + b) ≤ u a + u b) ∧
    ¬ Subadditive.PosSubadditive u := by
  intro u
  refine ⟨fun a b ha hb hab ↦ ?_, fun h ↦ ?_⟩
  · have ha3 : a ≤ 3 := by omega
    have hb3 : b ≤ 3 := by omega
    simp only [u, hab, ha3, hb3, ↓reduceIte]
    push_cast
    exact le_rfl
  · have h22 := h 2 2 (by omega) (by omega)
    norm_num [u] at h22

/-- Sharpness witness: the quadratic sequence $u_k = k^2$ fails subadditivity and violates the
upper Hermite--Hadamard bound at $n = 2$, since $\mathcal{M}_{u_2} = 5/2 > 3/2$. -/
theorem not_hermiteHadamard_upper_sq :
    let u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    ¬ (seqMean u 2 ≤ ((2 : ℝ) + 1) / 2 * u 1) := by
  intro u
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [seqMean_def, hIcc2]
  norm_num [u]

end Witnesses

end Papers.arxiv_2410_21437
