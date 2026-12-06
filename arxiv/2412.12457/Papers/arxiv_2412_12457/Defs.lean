module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457v1 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Core Definitions for Quasiperiodic Benjamin-Ono Sobolev Spaces

This module defines the quasiperiodic frequency lattice weights, inverse Japanese bracket lattice
summability, the real-valued quasiperiodic Sobolev Hilbert space `QPSobolev N s` ($H^s_{qp}$),
its isometric embedding `QPSobolev.toLp` into $\ell^2(\mathbb{Z}^N, \mathbb{C})$, and the
general bounded real-linear Fourier multiplier constructor `QPSobolev.ofMultiplier`.

## Main declarations

* `Papers.arxiv_2412_12457.freqDot`, `Papers.arxiv_2412_12457.IsNonresonant`,
  `Papers.arxiv_2412_12457.latticeNormSq`, `Papers.arxiv_2412_12457.latticeNorm`,
  `Papers.arxiv_2412_12457.jpBracket`, `Papers.arxiv_2412_12457.freqNorm`:
  frequency dot product $\alpha \cdot k$, non-resonance condition, Euclidean lattice norm $|k|$,
  Japanese bracket $\langle k \rangle = \sqrt{1 + |k|^2}$, and Euclidean frequency norm $|\alpha|$.
* `Papers.arxiv_2412_12457.sqrtTwoFreq`,
  `Papers.arxiv_2412_12457.isNonresonant_sqrtTwoFreq`,
  `Papers.arxiv_2412_12457.IsNonresonant.entry_ne_zero`:
  concrete non-resonant frequency vector $(1, \sqrt{2})$ and nonzero-entry lemma.
* `Papers.arxiv_2412_12457.summable_jpBracket_rpow_neg`:
  lattice summability of $\langle k \rangle^{-r}$ for $r > N$.
* `Papers.arxiv_2412_12457.QPSobolev`: the real-valued quasiperiodic Sobolev Hilbert space
  $H^s_{qp}$, equipped with `InnerProductSpace ℝ` and `CompleteSpace` via `QPSobolev.toLp`.
* `Papers.arxiv_2412_12457.QPSobolev.ofMultiplier`: general bounded real-linear Fourier
  multiplier constructor between `QPSobolev N s₁` and `QPSobolev N s₂`.

## Source correspondence

Formalizes the quasiperiodic frequency lattice notation and Sobolev space definition from the
Introduction (lines 109–128) of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Frequency Vectors and Lattice Weights -/

section LatticeWeights

/-- The frequency dot product $\alpha \cdot k = \sum_{i=1}^N \alpha_i k_i$. -/
def freqDot {N : ℕ} (α : Fin N → ℝ) (k : Fin N → ℤ) : ℝ := ∑ i : Fin N, α i * (k i : ℝ)

lemma freqDot_def {N : ℕ} (α : Fin N → ℝ) (k : Fin N → ℤ) :
    freqDot α k = ∑ i : Fin N, α i * (k i : ℝ) := by rfl

/-- A frequency vector $\alpha \in \mathbb{R}^N$ is non-resonant if $\alpha \cdot k \neq 0$
for every nonzero lattice vector $k \in \mathbb{Z}^N \setminus \{0\}$. -/
def IsNonresonant {N : ℕ} (α : Fin N → ℝ) : Prop := ∀ k : Fin N → ℤ, k ≠ 0 → freqDot α k ≠ 0

lemma isNonresonant_iff {N : ℕ} (α : Fin N → ℝ) :
    IsNonresonant α ↔ ∀ k : Fin N → ℤ, k ≠ 0 → freqDot α k ≠ 0 := Iff.rfl

/-- The squared Euclidean norm $|k|^2 = \sum_{i=1}^N k_i^2$ of $k \in \mathbb{Z}^N$. -/
def latticeNormSq {N : ℕ} (k : Fin N → ℤ) : ℝ := ∑ i : Fin N, (k i : ℝ) ^ 2

lemma latticeNormSq_def {N : ℕ} (k : Fin N → ℤ) :
    latticeNormSq k = ∑ i : Fin N, (k i : ℝ) ^ 2 := by rfl

/-- The Euclidean norm $|k| = \sqrt{\sum_{i=1}^N k_i^2}$ of $k \in \mathbb{Z}^N$. -/
def latticeNorm {N : ℕ} (k : Fin N → ℤ) : ℝ := Real.sqrt (latticeNormSq k)

lemma latticeNorm_def {N : ℕ} (k : Fin N → ℤ) :
    latticeNorm k = Real.sqrt (latticeNormSq k) := by rfl

/-- The Japanese bracket $\langle k \rangle = \sqrt{1 + |k|^2}$ of $k \in \mathbb{Z}^N$. -/
def jpBracket {N : ℕ} (k : Fin N → ℤ) : ℝ := Real.sqrt (1 + latticeNormSq k)

lemma jpBracket_def {N : ℕ} (k : Fin N → ℤ) :
    jpBracket k = Real.sqrt (1 + latticeNormSq k) := by rfl

/-- The Euclidean norm $|\alpha| = \sqrt{\sum_{i=1}^N \alpha_i^2}$ of $\alpha \in \mathbb{R}^N$. -/
def freqNorm {N : ℕ} (α : Fin N → ℝ) : ℝ := Real.sqrt (∑ i : Fin N, (α i) ^ 2)

lemma freqNorm_def {N : ℕ} (α : Fin N → ℝ) :
    freqNorm α = Real.sqrt (∑ i : Fin N, (α i) ^ 2) := by rfl

variable {N : ℕ}

@[simp] lemma freqDot_zero (α : Fin N → ℝ) : freqDot α 0 = 0 := by simp [freqDot]
@[simp] lemma freqDot_neg (α : Fin N → ℝ) (k : Fin N → ℤ) : freqDot α (-k) = -freqDot α k := by
  simp [freqDot, Finset.sum_neg_distrib]
@[simp] lemma freqDot_add (α : Fin N → ℝ) (j k : Fin N → ℤ) :
    freqDot α (j + k) = freqDot α j + freqDot α k := by
  simp [freqDot, mul_add, Finset.sum_add_distrib]
@[simp] lemma freqDot_sub (α : Fin N → ℝ) (j k : Fin N → ℤ) :
    freqDot α (j - k) = freqDot α j - freqDot α k := by
  simp [freqDot, mul_sub, Finset.sum_sub_distrib]

lemma freqNorm_nonneg (α : Fin N → ℝ) : 0 ≤ freqNorm α := Real.sqrt_nonneg _
lemma latticeNormSq_nonneg (k : Fin N → ℤ) : 0 ≤ latticeNormSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] lemma latticeNormSq_zero : latticeNormSq (0 : Fin N → ℤ) = 0 := by simp [latticeNormSq]
@[simp] lemma latticeNormSq_neg (k : Fin N → ℤ) : latticeNormSq (-k) = latticeNormSq k := by
  simp [latticeNormSq]
lemma latticeNorm_nonneg (k : Fin N → ℤ) : 0 ≤ latticeNorm k := Real.sqrt_nonneg _
@[simp] lemma latticeNorm_zero : latticeNorm (0 : Fin N → ℤ) = 0 := by simp [latticeNorm]
@[simp] lemma latticeNorm_neg (k : Fin N → ℤ) : latticeNorm (-k) = latticeNorm k := by
  simp [latticeNorm]
@[simp] lemma latticeNorm_sq (k : Fin N → ℤ) : latticeNorm k ^ 2 = latticeNormSq k :=
  Real.sq_sqrt (latticeNormSq_nonneg k)

lemma abs_freqDot_le (α : Fin N → ℝ) (k : Fin N → ℤ) :
    |freqDot α k| ≤ freqNorm α * latticeNorm k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ α i) (fun i ↦ (k i : ℝ))
  have h1 : (freqDot α k) ^ 2 ≤ (∑ i : Fin N, α i ^ 2) * latticeNormSq k := by
    simpa [freqDot, latticeNormSq] using hcs
  have h2 : (freqNorm α * latticeNorm k) ^ 2 = (∑ i : Fin N, α i ^ 2) * latticeNormSq k := by
    rw [mul_pow, freqNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), latticeNorm_sq]
  rw [← h2] at h1
  exact abs_le_of_sq_le_sq h1 (mul_nonneg (freqNorm_nonneg α) (latticeNorm_nonneg k))

lemma latticeNorm_add_le (j k : Fin N → ℤ) :
    latticeNorm (j + k) ≤ latticeNorm j + latticeNorm k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ (j i : ℝ)) (fun i ↦ (k i : ℝ))
  have hdot : ∑ i : Fin N, (j i : ℝ) * (k i : ℝ) ≤ latticeNorm j * latticeNorm k := by
    have hsq : (∑ i : Fin N, (j i : ℝ) * (k i : ℝ)) ^ 2 ≤ (latticeNorm j * latticeNorm k) ^ 2 := by
      rw [mul_pow, latticeNorm_sq, latticeNorm_sq]; simpa [latticeNormSq] using hcs
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (latticeNorm_nonneg j) (latticeNorm_nonneg k))).2
  have hsq : latticeNorm (j + k) ^ 2 ≤ (latticeNorm j + latticeNorm k) ^ 2 := by
    rw [latticeNorm_sq]
    have hexp : latticeNormSq (j + k) =
        latticeNormSq j + 2 * (∑ i : Fin N, (j i : ℝ) * (k i : ℝ)) + latticeNormSq k := by
      simp only [latticeNormSq, Pi.add_apply, Int.cast_add, add_sq, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [hexp, add_sq, latticeNorm_sq, latticeNorm_sq]; linarith
  exact nonneg_le_nonneg_of_sq_le_sq (add_nonneg (latticeNorm_nonneg j) (latticeNorm_nonneg k))
    (by simpa [sq] using hsq)

lemma one_le_latticeNorm_of_ne_zero {k : Fin N → ℤ} (hk : k ≠ 0) : 1 ≤ latticeNorm k := by
  obtain ⟨i, hi⟩ : ∃ i : Fin N, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  have hi_sq : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    have h2 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    nlinarith [sq_abs (k i : ℝ)]
  have hsum : (1 : ℝ) ≤ latticeNormSq k :=
    hi_sq.trans (Finset.single_le_sum (fun m _ ↦ sq_nonneg (k m : ℝ)) (Finset.mem_univ i))
  simpa [latticeNorm] using Real.sqrt_le_sqrt hsum

lemma jpBracket_pos (k : Fin N → ℤ) : 0 < jpBracket k :=
  Real.sqrt_pos.mpr (by linarith [latticeNormSq_nonneg k])

lemma one_le_jpBracket (k : Fin N → ℤ) : 1 ≤ jpBracket k := by
  simpa [jpBracket] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + latticeNormSq k by
    linarith [latticeNormSq_nonneg k])

@[simp] lemma jpBracket_zero : jpBracket (0 : Fin N → ℤ) = 1 := by simp [jpBracket]
@[simp] lemma jpBracket_neg (k : Fin N → ℤ) : jpBracket (-k) = jpBracket k := by simp [jpBracket]
@[simp] lemma jpBracket_sq (k : Fin N → ℤ) : jpBracket k ^ 2 = 1 + latticeNormSq k :=
  Real.sq_sqrt (by linarith [latticeNormSq_nonneg k])
lemma latticeNorm_le_jpBracket (k : Fin N → ℤ) : latticeNorm k ≤ jpBracket k :=
  Real.sqrt_le_sqrt (by linarith)
lemma jpBracket_rpow_pos (k : Fin N → ℤ) (s : ℝ) : 0 < jpBracket k ^ s :=
  Real.rpow_pos_of_pos (jpBracket_pos k) s
lemma jpBracket_rpow_two_mul (k : Fin N → ℤ) (s : ℝ) :
    jpBracket k ^ (2 * s) = (jpBracket k ^ s) ^ 2 := by
  rw [mul_comm, Real.rpow_mul (jpBracket_pos k).le, Real.rpow_two]
lemma jpBracket_mono_rpow (k : Fin N → ℤ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    jpBracket k ^ s₁ ≤ jpBracket k ^ s₂ := Real.rpow_le_rpow_of_exponent_le (one_le_jpBracket k) h

lemma jpBracket_add_le (j k : Fin N → ℤ) :
    jpBracket (j + k) ≤ Real.sqrt 2 * (jpBracket j + jpBracket k) := by
  have h1 : jpBracket (j + k) ^ 2 ≤ (Real.sqrt 2 * (jpBracket j + jpBracket k)) ^ 2 := by
    rw [jpBracket_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlat : latticeNormSq (j + k) ≤ (latticeNorm j + latticeNorm k) ^ 2 := by
      rw [← latticeNorm_sq]
      exact pow_le_pow_left₀ (latticeNorm_nonneg _) (latticeNorm_add_le j k) 2
    have hlat2 : (latticeNorm j + latticeNorm k) ^ 2 ≤ 2 * (latticeNormSq j + latticeNormSq k) := by
      nlinarith [sq_nonneg (latticeNorm j - latticeNorm k), latticeNorm_sq j, latticeNorm_sq k]
    have hjp : 1 + latticeNormSq j + (1 + latticeNormSq k) ≤ (jpBracket j + jpBracket k) ^ 2 := by
      rw [add_sq, jpBracket_sq, jpBracket_sq]; nlinarith [jpBracket_pos j, jpBracket_pos k]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (jpBracket_pos j).le (jpBracket_pos k).le))
    (by simpa [sq] using h1)

lemma jpBracket_add_le_two_mul (j k : Fin N → ℤ) :
    jpBracket (j + k) ≤ 2 * jpBracket j * jpBracket k := by
  have h1 : jpBracket (j + k) ^ 2 ≤ (2 * jpBracket j * jpBracket k) ^ 2 := by
    rw [jpBracket_sq]
    have hlat : latticeNormSq (j + k) ≤ 2 * (latticeNormSq j + latticeNormSq k) := by
      have hsq : latticeNormSq (j + k) ≤ (latticeNorm j + latticeNorm k) ^ 2 := by
        rw [← latticeNorm_sq]
        exact pow_le_pow_left₀ (latticeNorm_nonneg _) (latticeNorm_add_le j k) 2
      nlinarith [sq_nonneg (latticeNorm j - latticeNorm k), latticeNorm_sq j, latticeNorm_sq k]
    have hprod : (2 * jpBracket j * jpBracket k) ^ 2 =
        4 * (1 + latticeNormSq j) * (1 + latticeNormSq k) := by
      have : (2 * jpBracket j * jpBracket k) ^ 2 = 4 * jpBracket j ^ 2 * jpBracket k ^ 2 := by ring
      rw [this, jpBracket_sq, jpBracket_sq]
    rw [hprod]; nlinarith [latticeNormSq_nonneg j, latticeNormSq_nonneg k]
  exact nonneg_le_nonneg_of_sq_le_sq
    (by positivity [jpBracket_pos j, jpBracket_pos k]) (by simpa [sq] using h1)

/-- Concrete non-resonant frequency vector $\alpha = (1, \sqrt{2})$ in $\mathbb{R}^2$. -/
def sqrtTwoFreq : Fin 2 → ℝ := ![1, Real.sqrt 2]
lemma sqrtTwoFreq_def : sqrtTwoFreq = ![1, Real.sqrt 2] := by rfl

/-- The frequency vector $(1, \sqrt{2})$ is non-resonant. -/
theorem isNonresonant_sqrtTwoFreq : IsNonresonant sqrtTwoFreq := by
  intro k hk hdot
  have hsum : (k 0 : ℝ) + Real.sqrt 2 * (k 1 : ℝ) = 0 := by
    simpa [freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two] using hdot
  by_cases h1 : k 1 = 0
  · have h0 : k 0 = 0 := by
      have : (k 0 : ℝ) = 0 := by simpa [h1] using hsum
      exact_mod_cast this
    apply hk; ext i; fin_cases i <;> assumption
  · have h1r : (k 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
    have hrat : Real.sqrt 2 = ((-(k 0) : ℚ) / (k 1 : ℚ) : ℚ) := by
      push_cast; field_simp [h1r]; linarith
    exact irrational_sqrt_two ⟨(-(k 0) : ℚ) / (k 1 : ℚ), hrat.symm⟩

/-- Every entry of a non-resonant frequency vector $\alpha \in \mathbb{R}^N$ is nonzero. -/
lemma IsNonresonant.entry_ne_zero {N : ℕ} {α : Fin N → ℝ} (hα : IsNonresonant α) (i : Fin N) :
    α i ≠ 0 := by
  classical
  let e : Fin N → ℤ := fun j ↦ if j = i then 1 else 0
  have he_ne : e ≠ 0 := by
    intro h
    have hi : e i = 0 := congrFun h i
    simp [e] at hi
  have hdot : freqDot α e = α i := by
    rw [freqDot_def]
    simp [e]
  exact hdot ▸ hα e he_ne

/-- Nonzero scalar rescaling preserves non-resonance of a frequency vector. -/
lemma IsNonresonant.smul_ne_zero {N : ℕ} {α : Fin N → ℝ} (hα : IsNonresonant α) {c : ℝ}
    (hc : c ≠ 0) : IsNonresonant (c • α) := by
  intro k hk hdot
  apply hα k hk
  have heq : freqDot (c • α) k = c * freqDot α k := by
    simp only [freqDot_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [heq] at hdot
  exact (mul_eq_zero.mp hdot).resolve_left hc

private lemma summable_int_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2) ^ (-p / 2)) := by
  have hnat : Summable (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-p / 2)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show -p < -1 by linarith)))
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbase : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
    have hexp : -p / 2 ≤ 0 := by linarith
    calc (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-p / 2)
        ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-p / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn1) hbase hexp
      _ = ((n + 1 : ℕ) : ℝ) ^ (-p) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hn1.le]
          ring_nf
  refine Summable.of_nat_of_neg hnat ?_
  refine hnat.congr fun n ↦ ?_
  simp

private lemma summable_pi_prod_int {d : ℕ} {q : ℝ} (hq : 1 < q) :
    Summable (fun k : Fin d → ℤ ↦ ∏ i : Fin d, (1 + (k i : ℝ) ^ 2) ^ (-q / 2)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)).summable_iff]
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) ↦
        (1 + (p.1 : ℝ) ^ 2) ^ (-q / 2) * ∏ i : Fin d, (1 + (p.2 i : ℝ) ^ 2) ^ (-q / 2)) :=
      (summable_int_rpow_neg hq).mul_of_nonneg ih
        (fun _ ↦ Real.rpow_nonneg (by positivity) _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
    refine hprod.congr fun p ↦ ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

/-- For any lattice dimension $N$ and real exponent $r > N$, the inverse Japanese bracket weights
$\langle k \rangle^{-r}$ are summable over $\mathbb{Z}^N$. -/
theorem summable_jpBracket_rpow_neg {N : ℕ} {r : ℝ} (hr : (N : ℝ) < r) :
    Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (-r)) := by
  cases N with
  | zero => exact Summable.of_finite
  | succ d =>
    have hd_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
    have hq : 1 < r / ((d + 1 : ℕ) : ℝ) := (one_lt_div hd_pos).mpr hr
    refine Summable.of_nonneg_of_le (fun k ↦ (jpBracket_rpow_pos k (-r)).le) (fun k ↦ ?_)
      (summable_pi_prod_int (d := d + 1) hq)
    have hjp_eq : jpBracket k ^ (-r) = (1 + latticeNormSq k) ^ (-r / 2) := by
      rw [jpBracket_def, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith [latticeNormSq_nonneg k])]
      ring_nf
    rw [hjp_eq]
    have hcard : ∑ _i : Fin (d + 1), (-r / (2 * ((d + 1 : ℕ) : ℝ))) = -r / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']
    have hbase_pos : 0 < 1 + latticeNormSq k := by linarith [latticeNormSq_nonneg k]
    calc (1 + latticeNormSq k) ^ (-r / 2)
        = (1 + latticeNormSq k) ^ (∑ _i : Fin (d + 1), (-r / (2 * ((d + 1 : ℕ) : ℝ)))) := by
            rw [hcard]
      _ = ∏ _i : Fin (d + 1), (1 + latticeNormSq k) ^ (-r / (2 * ((d + 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_sum_of_pos hbase_pos]
      _ ≤ ∏ i : Fin (d + 1), (1 + (k i : ℝ) ^ 2) ^ (-(r / ((d + 1 : ℕ) : ℝ)) / 2) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hbase_pos.le _) fun i _ ↦ ?_
            have hexp_eq : -r / (2 * ((d + 1 : ℕ) : ℝ)) = -(r / ((d + 1 : ℕ) : ℝ)) / 2 := by
              field_simp [hd_pos.ne']
            rw [hexp_eq]
            have hle : 1 + (k i : ℝ) ^ 2 ≤ 1 + latticeNormSq k := by
              rw [latticeNormSq_def]
              linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i)]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

end LatticeWeights

/-! ### Real-Valued Quasiperiodic Sobolev Hilbert Space `QPSobolev N s` -/

/-- The real-valued quasiperiodic Sobolev space $H^s_{qp}$ on $\mathbb{Z}^N$, consisting of
Hermitian-symmetric Fourier coefficient sequences $\hat{u} : \mathbb{Z}^N \to \mathbb{C}$
with finite weighted $\ell^2$ norm
$\sum_{k \in \mathbb{Z}^N} \langle k \rangle^{2s} |\hat{u}(k)|^2$. -/
structure QPSobolev (N : ℕ) (s : ℝ) where
  /-- The Fourier coefficients $\hat{u}(k)$ for $k \in \mathbb{Z}^N$. -/
  coeff : (Fin N → ℤ) → ℂ
  /-- Hermitian symmetry $\hat{u}(-k) = \overline{\hat{u}(k)}$, expressing real-valuedness. -/
  hermitian : ∀ k : Fin N → ℤ, coeff (-k) = star (coeff k)
  /-- Square-summability of the weighted Fourier coefficients. -/
  summable_sq : Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (2 * s) * ‖coeff k‖ ^ 2)

namespace QPSobolev

variable {N : ℕ} {s : ℝ}

@[ext] theorem ext {u v : QPSobolev N s} (h : ∀ k, u.coeff k = v.coeff k) : u = v := by
  cases u; cases v; congr; exact funext h

/-- Zero element of `QPSobolev N s`. -/
instance : Zero (QPSobolev N s) where
  zero := { coeff := 0, hermitian := fun _ ↦ by simp, summable_sq := by simp [summable_zero] }

/-- Addition on `QPSobolev N s`. -/
instance : Add (QPSobolev N s) where
  add u v :=
    { coeff := fun k ↦ u.coeff k + v.coeff k
      hermitian := fun k ↦ by simp [u.hermitian, v.hermitian]
      summable_sq := by
        refine Summable.of_nonneg_of_le (fun k ↦ by positivity [jpBracket_rpow_pos k (2 * s)])
          (fun k ↦ ?_) ((u.summable_sq.add v.summable_sq).mul_left 2)
        have h1 : ‖u.coeff k + v.coeff k‖ ^ 2 ≤ 2 * (‖u.coeff k‖ ^ 2 + ‖v.coeff k‖ ^ 2) := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u.coeff k) (v.coeff k)) 2
          nlinarith [sq_nonneg (‖u.coeff k‖ - ‖v.coeff k‖)]
        calc jpBracket k ^ (2 * s) * ‖u.coeff k + v.coeff k‖ ^ 2
            ≤ jpBracket k ^ (2 * s) * (2 * (‖u.coeff k‖ ^ 2 + ‖v.coeff k‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (jpBracket_rpow_pos k (2 * s)).le
          _ = 2 * (jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 +
                jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2) := by ring }

/-- Negation on `QPSobolev N s`. -/
instance : Neg (QPSobolev N s) where
  neg u :=
    { coeff := fun k ↦ -u.coeff k
      hermitian := fun k ↦ by simp [u.hermitian]
      summable_sq := by simpa using u.summable_sq }

/-- Subtraction on `QPSobolev N s`. -/
instance : Sub (QPSobolev N s) where
  sub u v :=
    { coeff := fun k ↦ u.coeff k - v.coeff k
      hermitian := fun k ↦ by simp [u.hermitian, v.hermitian]
      summable_sq := by
        refine (u + -v).summable_sq.congr fun k ↦ ?_
        change jpBracket k ^ (2 * s) * ‖u.coeff k + -v.coeff k‖ ^ 2 =
          jpBracket k ^ (2 * s) * ‖u.coeff k - v.coeff k‖ ^ 2
        rw [sub_eq_add_neg] }

/-- Real scalar multiplication on `QPSobolev N s`. -/
instance : SMul ℝ (QPSobolev N s) where
  smul c u :=
    { coeff := fun k ↦ (c : ℂ) * u.coeff k
      hermitian := fun k ↦ by simp [u.hermitian]
      summable_sq := by
        have : (fun k : Fin N → ℤ ↦ jpBracket k ^ (2 * s) * ‖(c : ℂ) * u.coeff k‖ ^ 2) =
            fun k ↦ |c| ^ 2 * (jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2) := by
          ext k; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; ring
        rw [this]; exact u.summable_sq.mul_left (|c| ^ 2) }

@[simp] lemma zero_coeff (k : Fin N → ℤ) : (0 : QPSobolev N s).coeff k = 0 := rfl
@[simp] lemma add_coeff (u v : QPSobolev N s) (k : Fin N → ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := rfl
@[simp] lemma neg_coeff (u : QPSobolev N s) (k : Fin N → ℤ) : (-u).coeff k = -u.coeff k := rfl
@[simp] lemma sub_coeff (u v : QPSobolev N s) (k : Fin N → ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := rfl
@[simp] lemma smul_coeff (c : ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (c • u).coeff k = (c : ℂ) * u.coeff k := rfl

/-- Additive commutative group structure on `QPSobolev N s`. -/
instance : AddCommGroup (QPSobolev N s) where
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext k; exact sub_eq_add_neg _ _

/-- Real vector space structure on `QPSobolev N s`. -/
instance : Module ℝ (QPSobolev N s) where
  one_smul _ := by ext k; simp
  mul_smul _ _ _ := by ext k; simp [mul_assoc]
  smul_zero _ := by ext k; simp
  smul_add _ _ _ := by ext k; simp [mul_add]
  add_smul _ _ _ := by ext k; simp [add_mul]
  zero_smul _ := by ext k; simp

private lemma summable_inner_complex (u v : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦
      ((jpBracket k ^ (2 * s) : ℝ) : ℂ) * (u.coeff k * star (v.coeff k))) := by
  refine Summable.of_norm_bounded ((u.summable_sq.add v.summable_sq).mul_left (1 / 2 : ℝ)) ?_
  intro k
  have hpos := (jpBracket_rpow_pos k (2 * s)).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_mul, norm_star]
  have hab : ‖u.coeff k‖ * ‖v.coeff k‖ ≤ (1 / 2 : ℝ) * (‖u.coeff k‖ ^ 2 + ‖v.coeff k‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u.coeff k‖ - ‖v.coeff k‖)]
  calc jpBracket k ^ (2 * s) * (‖u.coeff k‖ * ‖v.coeff k‖)
      ≤ jpBracket k ^ (2 * s) * ((1 / 2 : ℝ) * (‖u.coeff k‖ ^ 2 + ‖v.coeff k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hab hpos
    _ = (1 / 2 : ℝ) * (jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 +
          jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2) := by ring

lemma summable_inner_term (u v : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (2 * s) * (u.coeff k * star (v.coeff k)).re) := by
  simpa [Complex.reCLM_apply, Complex.re_ofReal_mul] using
    Complex.reCLM.summable (summable_inner_complex u v)

private lemma inner_re_eq_self (u : QPSobolev N s) (k : Fin N → ℤ) :
    (u.coeff k * star (u.coeff k)).re = ‖u.coeff k‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Weighted real inner product core on `QPSobolev N s`. -/
@[instance_reducible]
def innerCore (N : ℕ) (s : ℝ) : InnerProductSpace.Core ℝ (QPSobolev N s) where
  inner u v := ∑' k : Fin N → ℤ, jpBracket k ^ (2 * s) * (u.coeff k * star (v.coeff k)).re
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    congr 1; ext k
    have hconj : star (u.coeff k * star (v.coeff k)) = v.coeff k * star (u.coeff k) := by
      simp [mul_comm]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine tsum_nonneg fun k ↦ ?_
    rw [inner_re_eq_self]
    exact mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _)
  definite u hu := by
    have hsum : ∑' k : Fin N → ℤ, jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 = 0 := by
      simpa only [RCLike.re_to_real, inner_re_eq_self] using hu
    ext k
    have h0 : jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 = 0 := by
      have hle : jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 ≤
          ∑' j : Fin N → ℤ, jpBracket j ^ (2 * s) * ‖u.coeff j‖ ^ 2 :=
        u.summable_sq.le_tsum k fun j _ ↦
          mul_nonneg (jpBracket_rpow_pos j (2 * s)).le (sq_nonneg _)
      have hge : 0 ≤ jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 :=
        mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _)
      linarith
    have hnorm : ‖u.coeff k‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (jpBracket_rpow_pos k (2 * s)).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  add_left u v w := by
    rw [← (summable_inner_term u w).tsum_add (summable_inner_term v w)]
    congr 1; ext k; simp [add_mul, mul_add]
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial, ← tsum_mul_left]
    congr 1; ext k; simp only [smul_coeff, mul_assoc, Complex.re_ofReal_mul]; ring

/-- Normed additive commutative group instance on `QPSobolev N s` induced by the weighted
Sobolev inner product. -/
instance : NormedAddCommGroup (QPSobolev N s) := (innerCore N s).toNormedAddCommGroup

/-- Real inner product space instance on `QPSobolev N s`. -/
instance : InnerProductSpace ℝ (QPSobolev N s) := InnerProductSpace.ofCore (innerCore N s).toCore

lemma inner_def (u v : QPSobolev N s) :
    ⟪u, v⟫_ℝ = ∑' k : Fin N → ℤ, jpBracket k ^ (2 * s) * (u.coeff k * star (v.coeff k)).re := by
  rfl
lemma norm_sq_eq (u : QPSobolev N s) :
    ‖u‖ ^ 2 = ∑' k : Fin N → ℤ, jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def u u]
  congr 1; ext k; rw [inner_re_eq_self]
lemma norm_def (u : QPSobolev N s) :
    ‖u‖ = Real.sqrt (∑' k : Fin N → ℤ, jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2) := by
  rw [← norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]

lemma memℓp_toLp (u : QPSobolev N s) :
    Memℓp (fun k : Fin N → ℤ ↦ (jpBracket k ^ s : ℝ) • u.coeff k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine u.summable_sq.congr fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (jpBracket_rpow_pos k s).le, mul_pow, ← jpBracket_rpow_two_mul]

/-- Canonical real-linear isometric embedding `QPSobolev N s →ₗᵢ[ℝ] ℓ²(ℤ^N, ℂ)` sending
$u$ to $k \mapsto \langle k \rangle^s \hat{u}(k)$. -/
def toLp (N : ℕ) (s : ℝ) : QPSobolev N s →ₗᵢ[ℝ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun k ↦ (jpBracket k ^ s : ℝ) • u.coeff k, memℓp_toLp u⟩
  map_add' u v := by ext k; exact smul_add (jpBracket k ^ s : ℝ) (u.coeff k) (v.coeff k)
  map_smul' c u := by
    ext k
    change (jpBracket k ^ s : ℝ) • ((c : ℂ) * u.coeff k) =
      c • ((jpBracket k ^ s : ℝ) • u.coeff k)
    simp only [Complex.real_smul]; ring
  norm_map' u := by
    let x : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
      ⟨fun k ↦ (jpBracket k ^ s : ℝ) • u.coeff k, memℓp_toLp u⟩
    have hsq : ‖x‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq]
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      rw [h2]; congr 1; ext k
      change ‖(jpBracket k ^ s : ℝ) • u.coeff k‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (jpBracket_rpow_pos k s).le, mul_pow,
        ← jpBracket_rpow_two_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] lemma toLp_apply (u : QPSobolev N s) (k : Fin N → ℤ) :
    (toLp N s u : (Fin N → ℤ) → ℂ) k = (jpBracket k ^ s : ℝ) • u.coeff k := by rfl

private lemma range_toLp_eq :
    Set.range (toLp N s) =
      ⋂ k : Fin N → ℤ, {x : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 | x (-k) = star (x k)} := by
  ext x
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩ k
    simp only [toLp_apply, jpBracket_neg, u.hermitian, Complex.real_smul, map_mul,
      Complex.star_def, Complex.conj_ofReal]
  · intro hx
    have hsum : Summable (fun k : Fin N → ℤ ↦
        jpBracket k ^ (2 * s) * ‖((jpBracket k ^ (-s) : ℝ) : ℂ) * x k‖ ^ 2) := by
      have hlp : Summable (fun k : Fin N → ℤ ↦ ‖x k‖ ^ 2) := by
        have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.prop
        simpa [Real.rpow_two] using h
      refine hlp.congr fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (jpBracket_rpow_pos k (-s)).le,
        mul_pow, ← mul_assoc, jpBracket_rpow_two_mul, ← mul_pow,
        ← Real.rpow_add (jpBracket_pos k), add_neg_cancel, Real.rpow_zero, one_pow, one_mul]
    refine ⟨⟨fun k ↦ ((jpBracket k ^ (-s) : ℝ) : ℂ) * x k, fun k ↦ ?_, hsum⟩, ?_⟩
    · rw [jpBracket_neg]
      have hxk : (x : (Fin N → ℤ) → ℂ) (-k) = star ((x : (Fin N → ℤ) → ℂ) k) := hx k
      rw [hxk, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    · ext k
      simp only [toLp_apply, Complex.real_smul, ← mul_assoc]
      rw [← Complex.ofReal_mul, ← Real.rpow_add (jpBracket_pos k), add_neg_cancel,
        Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Completeness of the quasiperiodic Sobolev Hilbert space `QPSobolev N s`. -/
instance : CompleteSpace (QPSobolev N s) := by
  have hclosed : IsClosed (Set.range (toLp N s)) := by
    rw [range_toLp_eq]
    refine isClosed_iInter fun k ↦ ?_
    exact isClosed_eq (lp.evalCLM ℝ (fun _ : Fin N → ℤ ↦ ℂ) 2 (-k)).continuous
      (continuous_star.comp (lp.evalCLM ℝ (fun _ : Fin N → ℤ ↦ ℂ) 2 k).continuous)
  exact (toLp N s).isometry.isUniformInducing.completeSpace hclosed.isComplete

/-- Hermitian Fourier inner product identity:
$\sum_{k \in \mathbb{Z}^N} \langle k \rangle^{2s} \hat{u}(k) \hat{v}(-k) = \langle u, v \rangle$. -/
theorem tsum_coeff_mul_neg (u v : QPSobolev N s) :
    ∑' k : Fin N → ℤ, ((jpBracket k ^ (2 * s) : ℝ) : ℂ) * u.coeff k * v.coeff (-k) =
      (⟪u, v⟫_ℝ : ℂ) := by
  have hsum := summable_inner_complex u v
  have heq : (fun k : Fin N → ℤ ↦
      ((jpBracket k ^ (2 * s) : ℝ) : ℂ) * u.coeff k * v.coeff (-k)) =
      fun k ↦ ((jpBracket k ^ (2 * s) : ℝ) : ℂ) * (u.coeff k * star (v.coeff k)) := by
    ext k; rw [v.hermitian, mul_assoc]
  rw [heq]
  have hre : (∑' k : Fin N → ℤ,
      ((jpBracket k ^ (2 * s) : ℝ) : ℂ) * (u.coeff k * star (v.coeff k))).re = ⟪u, v⟫_ℝ := by
    rw [inner_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
    congr 1; ext k; simp [Complex.reCLM_apply]
  have him : (∑' k : Fin N → ℤ,
      ((jpBracket k ^ (2 * s) : ℝ) : ℂ) * (u.coeff k * star (v.coeff k))).im = 0 := by
    rw [← Complex.imCLM_apply, Complex.imCLM.map_tsum hsum]
    have hneg : ∑' k : Fin N → ℤ,
        Complex.imCLM (((jpBracket k ^ (2 * s) : ℝ) : ℂ) * (u.coeff k * star (v.coeff k))) =
        ∑' k : Fin N → ℤ,
          -Complex.imCLM (((jpBracket k ^ (2 * s) : ℝ) : ℂ) * (u.coeff k * star (v.coeff k))) := by
      rw [← (Equiv.neg (Fin N → ℤ)).tsum_eq]; congr 1; ext k
      simp only [Equiv.neg_apply, Complex.imCLM_apply, Complex.im_ofReal_mul, jpBracket_neg,
        u.hermitian, v.hermitian, star_star]
      have hstar : star (u.coeff k) * v.coeff k = star (u.coeff k * star (v.coeff k)) := by
        simp [mul_comm]
      rw [hstar, Complex.star_def, Complex.conj_im, mul_neg]
    rw [tsum_neg] at hneg; linarith
  exact Complex.ext hre him

/-- Specialization of `tsum_coeff_mul_neg` at $s = 0$:
$\sum_{k \in \mathbb{Z}^N} \hat{u}(k) \hat{v}(-k) = \langle u, v \rangle_{L^2_{qp}}$. -/
theorem tsum_coeff_mul_neg_zero (u v : QPSobolev N 0) :
    ∑' k : Fin N → ℤ, u.coeff k * v.coeff (-k) = (⟪u, v⟫_ℝ : ℂ) := by
  simpa using tsum_coeff_mul_neg u v

/-- Pointwise bound on weighted Fourier coefficients:
$\langle k \rangle^s |\hat{u}(k)| \le \|u\|_{H^s_{qp}}$. -/
lemma norm_coeff_le (u : QPSobolev N s) (k : Fin N → ℤ) :
    jpBracket k ^ s * ‖u.coeff k‖ ≤ ‖u‖ := by
  have hsq : (jpBracket k ^ s * ‖u.coeff k‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, ← jpBracket_rpow_two_mul, norm_sq_eq]
    exact u.summable_sq.le_tsum k fun j _ ↦
      mul_nonneg (jpBracket_rpow_pos j (2 * s)).le (sq_nonneg _)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u) (by simpa [sq] using hsq)

/-- Continuous real-linear functional extracting the $k$-th Fourier coefficient of
$u \in H^s_{qp}$. -/
def coeffCLM (k : Fin N → ℤ) : QPSobolev N s →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.coeff k
      map_add' := fun u v ↦ add_coeff u v k
      map_smul' := fun c u ↦ by simp [Complex.real_smul] }
    (jpBracket k ^ (-s))
    fun u ↦ by
      have hmul := mul_le_mul_of_nonneg_left (norm_coeff_le u k) (jpBracket_rpow_pos k (-s)).le
      have hcancel : jpBracket k ^ (-s) * (jpBracket k ^ s * ‖u.coeff k‖) = ‖u.coeff k‖ := by
        rw [← mul_assoc, ← Real.rpow_add (jpBracket_pos k), neg_add_cancel, Real.rpow_zero, one_mul]
      simpa [hcancel] using hmul

@[simp] lemma coeffCLM_apply (k : Fin N → ℤ) (u : QPSobolev N s) :
    coeffCLM k u = u.coeff k := by rfl

/-! ### General Fourier Multiplier Constructor -/

section Multipliers

private lemma sq_weighted_multiplier_le {s₁ s₂ : ℝ} (m : (Fin N → ℤ) → ℂ) (C : ℝ)
    (hm_bdd : ∀ k, jpBracket k ^ s₂ * ‖m k‖ ≤ C * jpBracket k ^ s₁) (u : QPSobolev N s₁)
    (k : Fin N → ℤ) :
    jpBracket k ^ (2 * s₂) * ‖m k * u.coeff k‖ ^ 2 ≤
      C ^ 2 * (jpBracket k ^ (2 * s₁) * ‖u.coeff k‖ ^ 2) := by
  have h1 : (jpBracket k ^ s₂ * ‖m k‖) ^ 2 ≤ (C * jpBracket k ^ s₁) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (jpBracket_rpow_pos k s₂).le (norm_nonneg _)) (hm_bdd k) 2
  rw [mul_pow, mul_pow, ← jpBracket_rpow_two_mul, ← jpBracket_rpow_two_mul] at h1
  calc jpBracket k ^ (2 * s₂) * ‖m k * u.coeff k‖ ^ 2
      = (jpBracket k ^ (2 * s₂) * ‖m k‖ ^ 2) * ‖u.coeff k‖ ^ 2 := by rw [norm_mul, mul_pow]; ring
    _ ≤ (C ^ 2 * jpBracket k ^ (2 * s₁)) * ‖u.coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = C ^ 2 * (jpBracket k ^ (2 * s₁) * ‖u.coeff k‖ ^ 2) := by ring

lemma summable_sq_multiplier {s₁ s₂ : ℝ} (m : (Fin N → ℤ) → ℂ) (C : ℝ)
    (hm_bdd : ∀ k, jpBracket k ^ s₂ * ‖m k‖ ≤ C * jpBracket k ^ s₁) (u : QPSobolev N s₁) :
    Summable (fun k : Fin N → ℤ ↦ jpBracket k ^ (2 * s₂) * ‖m k * u.coeff k‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (jpBracket_rpow_pos k (2 * s₂)).le (sq_nonneg _))
    (sq_weighted_multiplier_le m C hm_bdd u) (u.summable_sq.mul_left (C ^ 2))

/-- Construct a bounded real-linear Fourier multiplier operator
`QPSobolev N s₁ →L[ℝ] QPSobolev N s₂` from a Hermitian-symmetric symbol `m : (Fin N → ℤ) → ℂ`
satisfying $\langle k \rangle^{s_2} |m(k)| \le C \langle k \rangle^{s_1}$. -/
def ofMultiplier {s₁ s₂ : ℝ} (m : (Fin N → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_sym : ∀ k, m (-k) = star (m k))
    (hm_bdd : ∀ k, jpBracket k ^ s₂ * ‖m k‖ ≤ C * jpBracket k ^ s₁) :
    QPSobolev N s₁ →L[ℝ] QPSobolev N s₂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { coeff := fun k ↦ m k * u.coeff k
          hermitian := fun k ↦ by simp [hm_sym, u.hermitian]
          summable_sq := summable_sq_multiplier m C hm_bdd u }
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
    C
    fun u ↦ by
      let v : QPSobolev N s₂ :=
        ⟨fun k ↦ m k * u.coeff k, fun k ↦ by simp [hm_sym, u.hermitian],
          summable_sq_multiplier m C hm_bdd u⟩
      have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [norm_sq_eq, mul_pow, norm_sq_eq, ← tsum_mul_left]
        exact Summable.tsum_le_tsum (sq_weighted_multiplier_le m C hm_bdd u)
          v.summable_sq (u.summable_sq.mul_left (C ^ 2))
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC (norm_nonneg u)) (by simpa [sq] using hsq)

@[simp] lemma ofMultiplier_coeff {s₁ s₂ : ℝ} (m : (Fin N → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_sym : ∀ k, m (-k) = star (m k))
    (hm_bdd : ∀ k, jpBracket k ^ s₂ * ‖m k‖ ≤ C * jpBracket k ^ s₁)
    (u : QPSobolev N s₁) (k : Fin N → ℤ) :
    (ofMultiplier m C hC hm_sym hm_bdd u).coeff k = m k * u.coeff k := by rfl

lemma opNorm_ofMultiplier_le {s₁ s₂ : ℝ} (m : (Fin N → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_sym : ∀ k, m (-k) = star (m k))
    (hm_bdd : ∀ k, jpBracket k ^ s₂ * ‖m k‖ ≤ C * jpBracket k ^ s₁) :
    ‖ofMultiplier m C hC hm_sym hm_bdd‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

lemma norm_ofMultiplier_le {s₁ s₂ : ℝ} (m : (Fin N → ℤ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hm_sym : ∀ k, m (-k) = star (m k))
    (hm_bdd : ∀ k, jpBracket k ^ s₂ * ‖m k‖ ≤ C * jpBracket k ^ s₁)
    (u : QPSobolev N s₁) : ‖ofMultiplier m C hC hm_sym hm_bdd u‖ ≤ C * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (opNorm_ofMultiplier_le m C hC hm_sym hm_bdd) (norm_nonneg u))


end Multipliers

end QPSobolev

end Papers.arxiv_2412_12457
