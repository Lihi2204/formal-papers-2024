module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.Oscillatory

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

/-!
# Complete Quadratic Gauss Sums and Rational Quadratic Weyl Asymptotics

This module formalizes the quadratic Weyl sum $f(\alpha_1, \alpha_2; X)$, the complete quadratic
Gauss sum $S(q, a_1, a_2)$, its rational-point limit identity, common-divisor reduction, prime-power
vanishing when $\gcd(a_1, a_2, q) = 1 < \gcd(a_2, q)$, and square-root cancellation bounds from
Section 2 of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"*
(`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».quadWeylSum`, `Papers.«arxiv-2409.16795».norm_quadWeylSum_le`:
  general quadratic Weyl sum $f(\alpha_1, \alpha_2; X)$ and trivial bound $|f| \le X$.
- `Papers.«arxiv-2409.16795».quadGaussSum`, `Papers.«arxiv-2409.16795».quadGaussSum_add_left`,
  `Papers.«arxiv-2409.16795».quadGaussSum_add_right`,
  `Papers.«arxiv-2409.16795».quadGaussSum_add_mul_left`,
  `Papers.«arxiv-2409.16795».quadGaussSum_eq_sum_range`: complete quadratic Gauss sum
  $S(q, a_1, a_2)$ and modular periodicity identities.
- `Papers.«arxiv-2409.16795».tendsto_inv_mul_quadWeylSum_div`: rational-point asymptotic
  $\lim_{X \to \infty} X^{-1} f(a_1/q, a_2/q; X) = q^{-1} S(q, a_1, a_2)$.
- `Papers.«arxiv-2409.16795».inv_mul_quadGaussSum_eq_gcd`: common-divisor cancellation identity
  $q^{-1} S(q, a_1, a_2) = (q/d)^{-1} S(q/d, a_1/d, a_2/d)$ for $d = \gcd(a_1, a_2, q)$.
- `Papers.«arxiv-2409.16795».quadGaussSum_eq_zero_of_gcd_gt_one`,
  `Papers.«arxiv-2409.16795».norm_quadGaussSum_le_of_gcd_eq_one`,
  `Papers.«arxiv-2409.16795».norm_quadGaussSum_le_of_coprime`,
  `Papers.«arxiv-2409.16795».norm_quadGaussSum_le`: vanishing and square-root bounds for
  $S(q, a_1, a_2)$.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{21}`, `\eqref{22}`,
  lines 349–352): `quadWeylSum`, `quadGaussSum`, `stdExp_quad_dvd`, `geom_sum_stdExp_div`.
- `expander-accepted-arxiv.tex` (`\label{L22}`, `\eqref{24}`,
  lines 363–372): `tendsto_inv_mul_quadWeylSum_div`, `inv_mul_quadGaussSum_eq_gcd`.
- `expander-accepted-arxiv.tex` (`\label{L23}`, `\label{L24}`,
  `\cite[Lemma 2.1]{gen}`, lines 374–391): `quadGaussSum_eq_zero_of_gcd_gt_one`,
  `norm_quadGaussSum_le_of_gcd_eq_one`, `norm_quadGaussSum_le_of_coprime`,
  `norm_quadGaussSum_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset Filter

/-! ### Quadratic Weyl sums and complete quadratic Gauss sums -/

/-- General quadratic Weyl sum
$f(\alpha_1, \alpha_2; X) = \sum_{1 \le x \le X} e(\alpha_1 x + \alpha_2 x^2)$. -/
noncomputable def quadWeylSum (α₁ α₂ X : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 ⌊X⌋₊, stdExp (α₁ * (x : ℝ) + α₂ * (x : ℝ) ^ 2)

/-- Definitional equality for `quadWeylSum`. -/
theorem quadWeylSum_def (α₁ α₂ X : ℝ) :
    quadWeylSum α₁ α₂ X =
      ∑ x ∈ Finset.Icc 1 ⌊X⌋₊, stdExp (α₁ * (x : ℝ) + α₂ * (x : ℝ) ^ 2) := rfl

/-- Vanishing of `quadWeylSum` when $X < 1$. -/
@[simp, grind =]
theorem quadWeylSum_of_lt_one {α₁ α₂ X : ℝ} (hX : X < 1) : quadWeylSum α₁ α₂ X = 0 := by
  rw [quadWeylSum_def, Finset.Icc_eq_empty (by have := Nat.floor_eq_zero.mpr hX; omega),
    Finset.sum_empty]

/-- Evaluation of `quadWeylSum` at $X = 0$. -/
theorem quadWeylSum_zero (α₁ α₂ : ℝ) : quadWeylSum α₁ α₂ 0 = 0 :=
  quadWeylSum_of_lt_one zero_lt_one

/-- Trivial bound $|f(\alpha_1, \alpha_2; X)| \le X$ for $X \ge 0$. -/
theorem norm_quadWeylSum_le {α₁ α₂ X : ℝ} (hX : 0 ≤ X) : ‖quadWeylSum α₁ α₂ X‖ ≤ X := by
  rw [quadWeylSum_def]
  exact ((norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])).trans (Nat.floor_le hX)

/-- Complete quadratic Gauss sum
$S(q, a_1, a_2) = \sum_{x=1}^q e\bigl((a_1 x + a_2 x^2)/q\bigr)$. -/
noncomputable def quadGaussSum (q : ℕ) (a₁ a₂ : ℤ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 q, stdExp (((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ))

/-- Definitional equality for `quadGaussSum`. -/
theorem quadGaussSum_def (q : ℕ) (a₁ a₂ : ℤ) :
    quadGaussSum q a₁ a₂ =
      ∑ x ∈ Finset.Icc 1 q, stdExp (((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) := rfl

/-- Congruence invariance of $e((a_1 y + a_2 y^2)/q)$ modulo $q \ge 1$. -/
theorem stdExp_quad_dvd {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ y₁ y₂ : ℤ)
    (hdvd : (q : ℤ) ∣ y₁ - y₂) :
    stdExp (((a₁ * y₁ + a₂ * y₁ ^ 2 : ℤ) : ℝ) / (q : ℝ)) =
      stdExp (((a₁ * y₂ + a₂ * y₂ ^ 2 : ℤ) : ℝ) / (q : ℝ)) := by
  rcases hdvd with ⟨k, hk⟩
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpoly : a₁ * y₁ + a₂ * y₁ ^ 2 =
      a₁ * y₂ + a₂ * y₂ ^ 2 + (k * (a₁ + a₂ * (y₁ + y₂))) * (q : ℤ) := by
    have : y₁ = y₂ + (q : ℤ) * k := by linarith
    rw [this]; ring
  rw [hpoly, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div,
    mul_div_cancel_right₀ _ hq0, stdExp_add_intCast]

/-- Periodicity of `quadGaussSum` in the linear coefficient $a_1 \mapsto a_1 + q$. -/
theorem quadGaussSum_add_left (q : ℕ) (a₁ a₂ : ℤ) :
    quadGaussSum q (a₁ + (q : ℤ)) a₂ = quadGaussSum q a₁ a₂ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [quadGaussSum_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [quadGaussSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpoly : (((a₁ + (q : ℤ)) * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) =
      ((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) + ((x : ℤ) : ℝ) := by
    push_cast; field_simp [hq0]; ring
  rw [hpoly, stdExp_add_intCast]

/-- Periodicity of `quadGaussSum` in the quadratic coefficient $a_2 \mapsto a_2 + q$. -/
theorem quadGaussSum_add_right (q : ℕ) (a₁ a₂ : ℤ) :
    quadGaussSum q a₁ (a₂ + (q : ℤ)) = quadGaussSum q a₁ a₂ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [quadGaussSum_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [quadGaussSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpoly : ((a₁ * (x : ℤ) + (a₂ + (q : ℤ)) * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) =
      ((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) + (((x : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast; field_simp [hq0]; ring
  rw [hpoly, stdExp_add_intCast]

/-- Periodicity of `quadGaussSum` under integer multiples $a_1 \mapsto a_1 + m q$. -/
theorem quadGaussSum_add_mul_left (q : ℕ) (a₁ a₂ m : ℤ) :
    quadGaussSum q (a₁ + m * (q : ℤ)) a₂ = quadGaussSum q a₁ a₂ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show a₁ + ((k : ℤ) + 1) * (q : ℤ) = (a₁ + (k : ℤ) * (q : ℤ)) + (q : ℤ) by ring,
      quadGaussSum_add_left, ih]
  | pred k ih =>
    have h1 := quadGaussSum_add_left q (a₁ + (-(k : ℤ) - 1) * (q : ℤ)) a₂
    rw [show a₁ + (-(k : ℤ) - 1) * (q : ℤ) + (q : ℤ) =
      a₁ + -(k : ℤ) * (q : ℤ) by ring, ih] at h1
    exact h1.symm

/-- Rewriting `quadGaussSum` over `Finset.range q` for $q \ge 1$. -/
theorem quadGaussSum_eq_sum_range {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ : ℤ) :
    quadGaussSum q a₁ a₂ =
      ∑ x ∈ Finset.range q, stdExp (((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) := by
  rw [quadGaussSum_def,
    show Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    show Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  congr 1; simp only [Nat.cast_zero]
  exact stdExp_quad_dvd hq a₁ a₂ (q : ℤ) 0 ⟨1, by ring⟩

private lemma quadGaussSum_eq_sum_range_shift {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ h : ℤ) :
    (∑ x ∈ Finset.range q,
        stdExp (((a₁ * ((x : ℤ) + h) + a₂ * ((x : ℤ) + h) ^ 2 : ℤ) : ℝ) / (q : ℝ))) =
      quadGaussSum q a₁ a₂ := by
  rw [quadGaussSum_eq_sum_range hq]
  have hq0 : (0 : ℤ) < (q : ℤ) := by omega
  refine Finset.sum_nbij (fun x ↦ (((x : ℤ) + h) % (q : ℤ)).toNat)
    (fun x _ ↦ Finset.mem_range.mpr
      ((Int.toNat_lt (Int.emod_nonneg _ hq0.ne')).mpr (Int.emod_lt_of_pos _ hq0)))
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun y hy ↦ ?_)
    (fun x _ ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_range] at hx₁ hx₂
    dsimp only at heq
    have h1 : (((((x₁ : ℤ) + h) % (q : ℤ)).toNat : ℤ)) = ((x₁ : ℤ) + h) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
    have h2 : (((((x₂ : ℤ) + h) % (q : ℤ)).toNat : ℤ)) = ((x₂ : ℤ) + h) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
    have hmod_eq : ((x₁ : ℤ) + h) % (q : ℤ) = ((x₂ : ℤ) + h) % (q : ℤ) := by
      rw [← h1, ← h2, heq]
    rcases Int.ModEq.dvd (Int.ModEq.symm hmod_eq) with ⟨k, hk⟩
    have hdiff : (x₁ : ℤ) - (x₂ : ℤ) = (q : ℤ) * k := by linarith
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
        have : -(q : ℤ) < (x₁ : ℤ) - (x₂ : ℤ) := by omega
        linarith
      · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
        have : (x₁ : ℤ) - (x₂ : ℤ) < (q : ℤ) := by omega
        linarith
    rw [hk0, mul_zero, sub_eq_zero] at hdiff
    exact Int.ofNat.inj hdiff
  · rw [Finset.mem_coe, Finset.mem_range] at hy
    refine ⟨(((y : ℤ) - h) % (q : ℤ)).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr
      ((Int.toNat_lt (Int.emod_nonneg _ hq0.ne')).mpr (Int.emod_lt_of_pos _ hq0))), ?_⟩
    dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne'), Int.add_emod, Int.emod_emod,
      ← Int.add_emod, sub_add_cancel, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · refine stdExp_quad_dvd hq a₁ a₂ ((x : ℤ) + h) _ ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')]
    exact ⟨((x : ℤ) + h) / (q : ℤ), by linarith [Int.mul_ediv_add_emod ((x : ℤ) + h) (q : ℤ)]⟩

private lemma norm_quadGaussSum_le_self (q : ℕ) (a₁ a₂ : ℤ) :
    ‖quadGaussSum q a₁ a₂‖ ≤ (q : ℝ) :=
  quadGaussSum_def q a₁ a₂ ▸ (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])

/-- Orthogonality of additive characters modulo $q \ge 1$:
$\sum_{k=0}^{q-1} e(m/q)^k = q$ if $q \mid m$, and $0$ otherwise. -/
theorem geom_sum_stdExp_div {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    (∑ k ∈ Finset.range q, (stdExp ((m : ℝ) / (q : ℝ))) ^ k) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℂ := stdExp ((m : ℝ) / (q : ℝ))
  have hrq : r ^ q = 1 := by
    dsimp only [r]; rw [← stdExp_nat_mul, mul_div_cancel₀ _ hq_ne, stdExp_intCast]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hq_ne, stdExp_intCast]
    simp
  · have hr_ne : r ≠ 1 := fun hr1 ↦ by
      have h1 := four_mul_distInt_le_norm_stdExp_sub_one ((m : ℝ) / (q : ℝ))
      change 4 * Real.distInt _ ≤ ‖r - 1‖ at h1
      rw [hr1, sub_self, norm_zero] at h1
      obtain ⟨k, hk⟩ := Real.distInt_eq_zero_iff.mp
        (le_antisymm (by linarith [Real.distInt_nonneg ((m : ℝ) / (q : ℝ))])
          (Real.distInt_nonneg _))
      have hmk : (m : ℝ) = (q : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hq_ne).mp hk; linarith
      exact hdvd ⟨k, by exact_mod_cast hmk⟩
    change ∑ k ∈ Finset.range q, r ^ k = 0
    rw [geom_sum_eq hr_ne, hrq, sub_self, zero_div]

/-! ### Rational-point asymptotic limit and common-divisor reduction -/

private lemma quadWeylSum_rat_eq_mul_add_rem {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ : ℤ) (X : ℝ) :
    ‖quadWeylSum ((a₁ : ℝ) / q) ((a₂ : ℝ) / q) X -
        ((⌊X⌋₊ / q : ℕ) : ℂ) * quadGaussSum q a₁ a₂‖ ≤ (q : ℝ) := by
  let N : ℕ := ⌊X⌋₊; let m : ℕ := N / q; let r : ℕ := N % q
  have hN_eq : N = m * q + r := by dsimp [m, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod N q).symm
  have hr_lt : r < q := Nat.mod_lt N (by omega)
  have hsplit : Finset.Icc 1 N =
      ((Finset.range m).biUnion fun k ↦ Finset.Icc (k * q + 1) (k * q + q)) ∪
        Finset.Icc (m * q + 1) (m * q + r) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_cases hlt : x ≤ m * q
      · refine Or.inl ⟨(x - 1) / q, ?_, ?_, ?_⟩
        · have hdiv_le : (x - 1) / q * q ≤ x - 1 := Nat.div_mul_le_self (x - 1) q
          have : (x - 1) / q * q < m * q := by omega
          nlinarith
        · have := Nat.div_mul_le_self (x - 1) q; omega
        · have := @Nat.lt_div_mul_add (x - 1) q (by omega); omega
      · exact Or.inr ⟨by omega, by omega⟩
    · rcases hx with ⟨k, hk, hx1, hx2⟩ | ⟨hx1, hx2⟩
      · have : (k + 1) * q ≤ m * q := Nat.mul_le_mul_right q hk
        have : k * q + q = (k + 1) * q := by ring
        omega
      · omega
  have hdisj : Disjoint
      ((Finset.range m).biUnion fun k ↦ Finset.Icc (k * q + 1) (k * q + q))
      (Finset.Icc (m * q + 1) (m * q + r)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_biUnion.mp hx1 with ⟨k, hk, hxk⟩
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hxk hx2
      have : (k + 1) * q ≤ m * q := Nat.mul_le_mul_right q hk
      have : k * q + q = (k + 1) * q := by ring
      omega
  have hblocks : (∑ x ∈ (Finset.range m).biUnion (fun k ↦ Finset.Icc (k * q + 1) (k * q + q)),
      stdExp (((a₁ : ℝ) / q) * (x : ℝ) + ((a₂ : ℝ) / q) * (x : ℝ) ^ 2)) =
      (m : ℂ) * quadGaussSum q a₁ a₂ := by
    rw [Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_Icc] at hx1 hx2
      have hne' : k₁ < k₂ ∨ k₂ < k₁ := Nat.lt_or_gt_of_ne hne
      rcases hne' with h12 | h21
      · have : (k₁ + 1) * q ≤ k₂ * q := Nat.mul_le_mul_right q h12
        have : k₁ * q + q = (k₁ + 1) * q := by ring
        omega
      · have : (k₂ + 1) * q ≤ k₁ * q := Nat.mul_le_mul_right q h21
        have : k₂ * q + q = (k₂ + 1) * q := by ring
        omega]
    have hblock : ∀ k ∈ Finset.range m,
        (∑ x ∈ Finset.Icc (k * q + 1) (k * q + q),
          stdExp (((a₁ : ℝ) / q) * (x : ℝ) + ((a₂ : ℝ) / q) * (x : ℝ) ^ 2)) =
          quadGaussSum q a₁ a₂ := fun k _ ↦ by
      rw [quadGaussSum_def]
      refine Finset.sum_nbij (fun x ↦ x - k * q)
        (fun x hx ↦ by rw [Finset.mem_Icc] at hx ⊢; omega)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂; dsimp only at h; omega)
        (fun y hy ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hy
          exact ⟨k * q + y, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            Nat.add_sub_cancel_left _ _⟩)
        (fun x hx ↦ ?_)
      rw [Finset.mem_Icc] at hx
      rw [show ((a₁ : ℝ) / q) * (x : ℝ) + ((a₂ : ℝ) / q) * (x : ℝ) ^ 2 =
          ((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ) by push_cast; ring]
      exact stdExp_quad_dvd hq a₁ a₂ (x : ℤ) (((x - k * q : ℕ) : ℤ))
        ⟨(k : ℤ), by rw [Nat.cast_sub (by omega : k * q ≤ x)]; push_cast; ring⟩
    rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [quadWeylSum_def]
  change ‖(∑ x ∈ Finset.Icc 1 N, stdExp _) - (m : ℂ) * quadGaussSum q a₁ a₂‖ ≤ (q : ℝ)
  rw [hsplit, Finset.sum_union hdisj, hblocks, add_sub_cancel_left]
  refine ((norm_sum_le _ _).trans_eq ?_).trans (by exact_mod_cast hr_lt.le : (r : ℝ) ≤ (q : ℝ))
  simp only [norm_stdExp, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : m * q + r + 1 - (m * q + 1) = r)

/-- Rational-point asymptotic for the quadratic Weyl sum: for $a_1, a_2 \in \mathbb{Z}$ and
$q \ge 1$, $\lim_{X \to \infty} X^{-1} f(a_1/q, a_2/q; X) = q^{-1} S(q, a_1, a_2)$. -/
theorem tendsto_inv_mul_quadWeylSum_div (q : ℕ) (hq : 1 ≤ q) (a₁ a₂ : ℤ) :
    Filter.Tendsto
      (fun X : ℝ ↦ (X : ℂ)⁻¹ * quadWeylSum ((a₁ : ℝ) / q) ((a₂ : ℝ) / q) X)
      Filter.atTop (nhds ((q : ℂ)⁻¹ * quadGaussSum q a₁ a₂)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun X : ℝ ↦ (3 * (q : ℝ)) / X)
    (tendsto_const_nhds.div_atTop tendsto_id)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
  have hX_pos : (0 : ℝ) < X := zero_lt_one.trans_le hX
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : (X : ℂ)⁻¹ * quadWeylSum ((a₁ : ℝ) / q) ((a₂ : ℝ) / q) X -
      (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ =
      (X : ℂ)⁻¹ * ((quadWeylSum ((a₁ : ℝ) / q) ((a₂ : ℝ) / q) X -
        ((⌊X⌋₊ / q : ℕ) : ℂ) * quadGaussSum q a₁ a₂) +
        ((((⌊X⌋₊ / q : ℕ) : ℝ) - X / (q : ℝ) : ℝ) : ℂ) * quadGaussSum q a₁ a₂) := by
    push_cast; field_simp [hX_ne, hq_ne]; ring
  rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) hX_pos.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs_diff : |((⌊X⌋₊ / q : ℕ) : ℝ) - X / (q : ℝ)| ≤ 2 := by
    have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hfl_gt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have hdiv_le : ((⌊X⌋₊ / q : ℕ) : ℝ) * (q : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ q
    have hdiv_gt : (⌊X⌋₊ : ℝ) < ((⌊X⌋₊ / q : ℕ) : ℝ) * (q : ℝ) + (q : ℝ) := by
      exact_mod_cast @Nat.lt_div_mul_add ⌊X⌋₊ q (by omega)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [show ((⌊X⌋₊ / q : ℕ) : ℝ) - X / (q : ℝ) =
        (((⌊X⌋₊ / q : ℕ) : ℝ) * (q : ℝ) - X) / (q : ℝ) by field_simp [hq_pos.ne'],
      abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  linarith [quadWeylSum_rat_eq_mul_add_rem hq a₁ a₂ X,
    mul_le_mul habs_diff (norm_quadGaussSum_le_self q a₁ a₂) (norm_nonneg _) zero_le_two]

private lemma sum_range_mul (A B : ℕ) (hA : 1 ≤ A) (g : ℕ → ℂ) :
    ∑ x ∈ Finset.range (B * A), g x =
      ∑ y ∈ Finset.range B, ∑ z ∈ Finset.range A, g (y * A + z) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * A + p.2)
    (fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]
      have : (p.1 + 1) * A ≤ B * A := Nat.mul_le_mul_right A hp.1
      have : p.1 * A + A = (p.1 + 1) * A := by ring
      omega)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      dsimp only at heq
      have h1 : p₁.1 = p₂.1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (p₁.1 + 1) * A ≤ p₂.1 * A := Nat.mul_le_mul_right A hlt
          have : p₁.1 * A + A = (p₁.1 + 1) * A := by ring
          omega
        · have : (p₂.1 + 1) * A ≤ p₁.1 * A := Nat.mul_le_mul_right A hgt
          have : p₂.1 * A + A = (p₂.1 + 1) * A := by ring
          omega
      exact Prod.ext h1 (by linarith [show p₁.1 * A = p₂.1 * A by rw [h1]]))
    (fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hx
      refine ⟨(x / A, x % A), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt x (by omega))⟩),
        by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod x A⟩
      have : x / A * A ≤ x := Nat.div_mul_le_self x A
      have : x / A * A < B * A := by omega
      nlinarith)
    (fun _ _ ↦ rfl)).symm

/-- Common-divisor reduction for complete quadratic Gauss sums: for $q \ge 1$ and
$d = \gcd(a_1, a_2, q)$, $q^{-1} S(q, a_1, a_2) = (q/d)^{-1} S(q/d, a_1/d, a_2/d)$. -/
theorem inv_mul_quadGaussSum_eq_gcd {q : ℕ} (hq : 1 ≤ q) (a₁ a₂ : ℤ) :
    (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ =
      ((q / Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) : ℕ) : ℂ)⁻¹ *
        quadGaussSum (q / Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q))
          (a₁ / (Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) : ℤ))
          (a₂ / (Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) : ℤ)) := by
  let d : ℕ := Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q)
  have hd_dvd_q : d ∣ q := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q (by omega)
  let q' : ℕ := q / d; let a₁' : ℤ := a₁ / (d : ℤ); let a₂' : ℤ := a₂ / (d : ℤ)
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' hd_dvd_q).symm
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_q) hd_pos
  have ha₁_eq : a₁ = (d : ℤ) * a₁' :=
    (Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))).symm
  have ha₂_eq : a₂ = (d : ℤ) * a₂' :=
    (Int.mul_ediv_cancel'
      (Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))).symm
  have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : quadGaussSum q a₁ a₂ = (d : ℂ) * quadGaussSum q' a₁' a₂' := by
    rw [quadGaussSum_eq_sum_range hq, quadGaussSum_eq_sum_range hq'_pos, hq_eq,
      sum_range_mul q' d hq'_pos]
    rw [Finset.sum_congr rfl fun k _ ↦ ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hphase : ((a₁ * ((k * q' + j : ℕ) : ℤ) + a₂ * ((k * q' + j : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) /
        ((d * q' : ℕ) : ℝ) =
        ((a₁' * ((k * q' + j : ℕ) : ℤ) + a₂' * ((k * q' + j : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) /
          (q' : ℝ) := by
      rw [ha₁_eq, ha₂_eq]; push_cast; field_simp [hd_neR]
    rw [hphase]
    exact stdExp_quad_dvd hq'_pos a₁' a₂' ((k * q' + j : ℕ) : ℤ) (j : ℤ)
      ⟨(k : ℤ), by push_cast; ring⟩
  change (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ = (q' : ℂ)⁻¹ * quadGaussSum q' a₁' a₂'
  have hd_neC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq'_neC : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum_eq, hq_eq]; push_cast; field_simp [hd_neC, hq'_neC]

/-! ### Vanishing and square-root bounds for complete quadratic Gauss sums -/

/-- Vanishing of the complete quadratic Gauss sum when $q \ge 1$, $\gcd(a_1, a_2, q) = 1$, and
$\gcd(a_2, q) > 1$. -/
theorem quadGaussSum_eq_zero_of_gcd_gt_one {q : ℕ} (hq : 1 ≤ q) {a₁ a₂ : ℤ}
    (hcop : Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) = 1)
    (hgt : 1 < Nat.gcd a₂.natAbs q) : quadGaussSum q a₁ a₂ = 0 := by
  let g : ℕ := Nat.gcd a₂.natAbs q
  obtain ⟨p, hp, hp_g⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
  have hp_not_a₁ : ¬ p ∣ a₁.natAbs := fun hpa₁ ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa₁ hp_g)
  have hp_q : p ∣ q := hp_g.trans (Nat.gcd_dvd_right _ _)
  let B : ℕ := q / p
  have hB_pos : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd (by omega) hp_q) hp.pos
  have hq_eq : q = p * B := (Nat.mul_div_cancel' hp_q).symm
  obtain ⟨b₂, hb₂⟩ : (p : ℤ) ∣ a₂ :=
    Int.natCast_dvd.mpr (hp_g.trans (Nat.gcd_dvd_left _ _))
  have hp_neR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hB_neR : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_neR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [quadGaussSum_eq_sum_range hq, hq_eq, sum_range_mul B p hB_pos]
  have hfact : ∀ y ∈ Finset.range p, ∀ z ∈ Finset.range B,
      stdExp (((a₁ * ((y * B + z : ℕ) : ℤ) + a₂ * ((y * B + z : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) /
        ((p * B : ℕ) : ℝ)) =
      (stdExp ((a₁ : ℝ) / (p : ℝ))) ^ y *
        stdExp (((a₁ * (z : ℤ) + a₂ * (z : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) := fun y _ z _ ↦ by
    let k : ℤ := b₂ * ((y : ℤ) ^ 2 * (B : ℤ) + 2 * (y : ℤ) * (z : ℤ))
    have hpoly : a₁ * ((y * B + z : ℕ) : ℤ) + a₂ * ((y * B + z : ℕ) : ℤ) ^ 2 =
        a₁ * (y : ℤ) * (B : ℤ) + (a₁ * (z : ℤ) + a₂ * (z : ℤ) ^ 2) + k * (q : ℤ) := by
      dsimp only [k]; conv_lhs => rw [hb₂]
      conv_rhs => rw [hb₂, hq_eq]
      push_cast; ring
    have hsplit : ((a₁ * ((y * B + z : ℕ) : ℤ) + a₂ * ((y * B + z : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) /
        ((p * B : ℕ) : ℝ) =
        ((y : ℝ) * ((a₁ : ℝ) / (p : ℝ)) +
          ((a₁ * (z : ℤ) + a₂ * (z : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) + (k : ℝ) := by
      rw [← hq_eq, hpoly]
      have hq_prod : (q : ℝ) = (p : ℝ) * (B : ℝ) := by rw [hq_eq]; push_cast; rfl
      push_cast; field_simp [hq_neR, hp_neR, hB_neR]; rw [hq_prod]; ring
    rw [hsplit, stdExp_add_intCast, stdExp_add, stdExp_nat_mul]
  have houter : ∀ y ∈ Finset.range p,
      (∑ z ∈ Finset.range B,
        stdExp (((a₁ * ((y * B + z : ℕ) : ℤ) + a₂ * ((y * B + z : ℕ) : ℤ) ^ 2 : ℤ) : ℝ) /
          ((p * B : ℕ) : ℝ))) =
      (stdExp ((a₁ : ℝ) / (p : ℝ))) ^ y *
        ∑ z ∈ Finset.range B,
          stdExp (((a₁ * (z : ℤ) + a₂ * (z : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) := fun y hy ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z hz ↦ hfact y hy z hz
  rw [Finset.sum_congr rfl houter, ← Finset.sum_mul, geom_sum_stdExp_div hp.one_lt.le a₁,
    ite_eq_right_iff.mpr (fun hdvd ↦ absurd (Int.natCast_dvd.mp hdvd) hp_not_a₁), zero_mul]

/-- Square-root bound $|S(q, a_1, a_2)| \le \sqrt{2 q}$ when $q \ge 1$ and $\gcd(a_2, q) = 1$. -/
theorem norm_quadGaussSum_le_of_gcd_eq_one {q : ℕ} (hq : 1 ≤ q) (a₁ : ℤ) {a₂ : ℤ}
    (hcop : Nat.gcd a₂.natAbs q = 1) : ‖quadGaussSum q a₁ a₂‖ ≤ Real.sqrt (2 * (q : ℝ)) := by
  have hq_neR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : ‖quadGaussSum q a₁ a₂‖ ^ 2 ≤ 2 * (q : ℝ) := by
    have hprod : quadGaussSum q a₁ a₂ * star (quadGaussSum q a₁ a₂) =
        ∑ h ∈ Finset.range q,
          stdExp (((a₁ * (h : ℤ) + a₂ * (h : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) *
            ∑ x ∈ Finset.range q, (stdExp (((2 * a₂ * (h : ℤ) : ℤ) : ℝ) / (q : ℝ))) ^ x := by
      have h1 : quadGaussSum q a₁ a₂ * star (quadGaussSum q a₁ a₂) =
          ∑ x ∈ Finset.range q,
            (∑ h ∈ Finset.range q,
              stdExp (((a₁ * ((x : ℤ) + (h : ℤ)) + a₂ * ((x : ℤ) + (h : ℤ)) ^ 2 : ℤ) : ℝ) /
                (q : ℝ))) *
            star (stdExp (((a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ))) := by
        conv_lhs => rhs; rw [quadGaussSum_eq_sum_range hq, star_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        congr 1
        rw [← quadGaussSum_eq_sum_range_shift hq a₁ a₂ (x₀ : ℤ)]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        congr 3; ring
      rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [star_stdExp, ← stdExp_nat_mul, ← stdExp_add, ← stdExp_add]
      congr 1; push_cast; field_simp [hq_neR]; ring
    rw [show ‖quadGaussSum q a₁ a₂‖ ^ 2 =
          ‖quadGaussSum q a₁ a₂ * star (quadGaussSum q a₁ a₂)‖ by
        rw [norm_mul, norm_star, sq], hprod]
    calc ‖∑ h ∈ Finset.range q,
            stdExp (((a₁ * (h : ℤ) + a₂ * (h : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) *
              ∑ x ∈ Finset.range q, (stdExp (((2 * a₂ * (h : ℤ) : ℤ) : ℝ) / (q : ℝ))) ^ x‖
        ≤ ∑ h ∈ Finset.range q,
            ‖stdExp (((a₁ * (h : ℤ) + a₂ * (h : ℤ) ^ 2 : ℤ) : ℝ) / (q : ℝ)) *
              ∑ x ∈ Finset.range q, (stdExp (((2 * a₂ * (h : ℤ) : ℤ) : ℝ) / (q : ℝ))) ^ x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h ∈ Finset.range q, if (q : ℤ) ∣ 2 * a₂ * (h : ℤ) then (q : ℝ) else 0 := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          rw [norm_mul, norm_stdExp, one_mul, geom_sum_stdExp_div hq]; split_ifs <;> simp
      _ ≤ 2 * (q : ℝ) := by
          have hsub : (Finset.range q).filter (fun h : ℕ ↦ (q : ℤ) ∣ 2 * a₂ * (h : ℤ)) ⊆
              ({0, q / 2} : Finset ℕ) := by
            intro h hh; rw [Finset.mem_filter, Finset.mem_range] at hh
            have hdvd_nat : q ∣ a₂.natAbs * (2 * h) := by
              have hdivZ : (q : ℤ) ∣ a₂ * ((2 * h : ℕ) : ℤ) := by
                convert hh.2 using 1; push_cast; ring
              have hdivAbs := Int.natAbs_dvd_natAbs.mpr hdivZ
              simpa [Int.natAbs_natCast, Int.natAbs_mul] using hdivAbs
            have hnat : q ∣ 2 * h := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd_nat
            rcases hnat with ⟨k, hk⟩
            have hk_lt : k < 2 := by nlinarith
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
          have hcard :
              #((Finset.range q).filter (fun h : ℕ ↦ (q : ℤ) ∣ 2 * a₂ * (h : ℤ))) ≤ 2 :=
            (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg q)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Square-root bound $|S(q, a_1, a_2)| \le 2 q^{1/2}$ when $q \ge 1$ and
$\gcd(a_1, a_2, q) = 1$. -/
theorem norm_quadGaussSum_le_of_coprime {q : ℕ} (hq : 1 ≤ q) {a₁ a₂ : ℤ}
    (hcop : Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) = 1) :
    ‖quadGaussSum q a₁ a₂‖ ≤ 2 * (q : ℝ) ^ (1 / 2 : ℝ) := by
  by_cases hg1 : Nat.gcd a₂.natAbs q = 1
  · refine (norm_quadGaussSum_le_of_gcd_eq_one hq a₁ hg1).trans ?_
    rw [← Real.sqrt_eq_rpow,
      show 2 * Real.sqrt (q : ℝ) = Real.sqrt (4 * (q : ℝ)) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) q])
  · have hgt : 1 < Nat.gcd a₂.natAbs q := by
      have : Nat.gcd a₂.natAbs q ≠ 0 := Nat.gcd_ne_zero_right (by omega); omega
    rw [quadGaussSum_eq_zero_of_gcd_gt_one hq hcop hgt, norm_zero]; positivity

/-- General complete quadratic Gauss sum bound: for all $a_1, a_2 \in \mathbb{Z}$ and $q \ge 1$,
$|S(q, a_1, a_2)| \le 2 q^{1/2} \gcd(a_1, a_2, q)^{1/2}$. -/
theorem norm_quadGaussSum_le (q : ℕ) (hq : 1 ≤ q) (a₁ a₂ : ℤ) :
    ‖quadGaussSum q a₁ a₂‖ ≤
      2 * (q : ℝ) ^ (1 / 2 : ℝ) *
        (Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q) : ℝ) ^ (1 / 2 : ℝ) := by
  let d : ℕ := Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs q)
  have hd_dvd_q : d ∣ q := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q (by omega)
  let q' : ℕ := q / d; let a₁' : ℤ := a₁ / (d : ℤ); let a₂' : ℤ := a₂ / (d : ℤ)
  have hq_eq : q = d * q' := (Nat.mul_div_cancel' hd_dvd_q).symm
  have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_q) hd_pos
  have ha₁_eq : a₁.natAbs = d * a₁'.natAbs := by
    have h1 : a₁ = (d : ℤ) * a₁' := (Int.mul_ediv_cancel'
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))).symm
    conv_lhs => rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
  have ha₂_eq : a₂.natAbs = d * a₂'.natAbs := by
    have h2 : a₂ = (d : ℤ) * a₂' := (Int.mul_ediv_cancel'
      (Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))).symm
    conv_lhs => rw [h2, Int.natAbs_mul, Int.natAbs_natCast]
  have hcop' : Nat.gcd a₁'.natAbs (Nat.gcd a₂'.natAbs q') = 1 := by
    have hg : d = d * Nat.gcd a₁'.natAbs (Nat.gcd a₂'.natAbs q') := by
      conv_lhs => dsimp only [d]
      rw [ha₁_eq, ha₂_eq, hq_eq, Nat.gcd_mul_left, Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hg.symm.trans (mul_one d).symm)
  have hid := inv_mul_quadGaussSum_eq_gcd hq a₁ a₂
  change (q : ℂ)⁻¹ * quadGaussSum q a₁ a₂ = (q' : ℂ)⁻¹ * quadGaussSum q' a₁' a₂' at hid
  have hq_neC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq'_neC : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : quadGaussSum q a₁ a₂ = (d : ℂ) * quadGaussSum q' a₁' a₂' := by
    have h2 := congrArg ((q : ℂ) * ·) hid
    simp only [← mul_assoc, mul_inv_cancel₀ hq_neC, one_mul] at h2
    rw [h2, hq_eq]; push_cast; field_simp [hq'_neC]
  rw [hmul, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_quadGaussSum_le_of_coprime hq'_pos hcop')
    (Nat.cast_nonneg d)).trans_eq ?_
  have hq_rpow : (q : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (q' : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hq_eq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg q')]
  have hd_rpow : (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hd_pos)]; norm_num
  rw [hq_rpow]; conv_lhs => lhs; rw [hd_rpow]
  ring

end Papers.arxiv_2409_16795
