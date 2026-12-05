module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "Decomposition of
   Approximately Monotone and Convex Sequences", arXiv:2404.15362 (v1),
   https://arxiv.org/abs/2404.15362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2404_15362.Basic
public import «Papers».arxiv_2404_15362.TwistingOperator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Explicit Lean 4 counterexamples on genuine real sequences and real functions demonstrating the
three mathematical discrepancies in compiled `main.tex`
(`arXiv:2404.15362v1`), together with non-degenerate intended-domain satisfiability checks.

## Main declarations

- `Papers.«arxiv-2404.15362».erratum1_counterexample_prop2`: counterexample to the forward
  direction of Proposition 2 (`P2`, `main.tex:168`), showing `u n = (1 / 2) ^ n` is strictly
  positive, strictly decreasing, and convex (`IsConvexSeq`), yet `v n = 1 / u n = 2 ^ n` is not
  concave (`¬ IsConcaveSeq`).
- `Papers.«arxiv-2404.15362».erratum2_counterexample_unnumbered_prop`: counterexample to the
  unnumbered Proposition after Proposition 8 (`main.tex:541`), showing `f x = x - 1 / 2` on `[0, 1]`
  satisfies `f x + twistOp 0 1 f x = 0`, yet `g θ = f (1 / 2 + θ)` is not even on `[-1 / 2, 1 / 2]`.
- `Papers.«arxiv-2404.15362».erratum3_counterexample_thm11`: counterexample to condition `(iii)` of
  Theorem 11 (`T11`, `main.tex:547`) over the closed interval `[0, 1]`, showing `f x = -√x` is
  convex on `[0, 1]`, yet no finite slope function `φ : ℝ → ℝ` satisfies
  `twistOp 0 1 f u + (x - u) * φ u ≤ twistOp 0 1 f x` for all `x, u ∈ [0, 1]` (specifically at
  `u = 1`).
- `Papers.«arxiv-2404.15362».witness_epsConvexSeq_nondegenerate`: intended-domain witness for
  `IsEpsConvexSeq` on a non-convex perturbed quadratic sequence.
- `Papers.«arxiv-2404.15362».witness_twistOp_convex_nondegenerate`: intended-domain witness for
  `thm11_convexOn_twistOp_tfae` on `f x = x ^ 2` over `[1, 3]`.

## Source correspondence

- `P2` (`main.tex:168`): `erratum1_counterexample_prop2`.
- Unnumbered Proposition (`main.tex:541`): `erratum2_counterexample_unnumbered_prop`.
- `T11` (`main.tex:547`): `erratum3_counterexample_thm11`.
-/

@[expose] public section

namespace Papers.arxiv_2404_15362

open Set

/-- **Erratum 1 Counterexample (`P2`, `main.tex:168`)**: The geometric sequence `u n = (1 / 2) ^ n`
is strictly positive, strictly decreasing (`StrictAnti`), and sequentially convex (`IsConvexSeq`),
but its reciprocal sequence `v n = 1 / u n` fails sequential concavity (`¬ IsConcaveSeq`). -/
theorem erratum1_counterexample_prop2 :
    ∃ u : ℕ → ℝ,
      (∀ n : ℕ, 0 < u n) ∧
      StrictAnti u ∧
      IsConvexSeq u ∧
      ¬ IsConcaveSeq (fun n ↦ 1 / u n) := by
  refine ⟨fun n ↦ ((1 : ℝ) / 2) ^ n, fun n ↦ by positivity, ?_, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    rw [pow_succ]
    have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ n := by positivity
    linarith
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : 1 + k - 1 = k := by omega
    have h2 : 1 + k + 1 = k + 2 := by omega
    rw [h1, h2]
    have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ k := by positivity
    have hp1 : ((1 : ℝ) / 2) ^ (1 + k) = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ k := by
      rw [Nat.add_comm 1 k, pow_succ']
    have hp2 : ((1 : ℝ) / 2) ^ (k + 2) = ((1 : ℝ) / 4) * ((1 : ℝ) / 2) ^ k := by
      rw [pow_add]
      norm_num
      ring
    linarith
  · intro hconc
    have h1 := hconc 1 (le_refl 1)
    norm_num at h1

/-- **Erratum 2 Counterexample (Unnumbered Proposition, `main.tex:541`)**: On `[0, 1]`, the affine
function `f x = x - 1 / 2` satisfies `f x + twistOp 0 1 f x = 0` for all `x ∈ [0, 1]`, yet
`g θ = f (1 / 2 + θ)` is not even on `[-1 / 2, 1 / 2]`. -/
theorem erratum2_counterexample_unnumbered_prop :
    ∃ f : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, f x + twistOp 0 1 f x = 0) ∧
      ¬ (∀ θ ∈ Icc (-(1 - (0 : ℝ)) / 2) ((1 - (0 : ℝ)) / 2),
        f ((0 + 1) / 2 + (-θ)) = f ((0 + 1) / 2 + θ)) := by
  refine ⟨fun x ↦ x - 1 / 2, fun x _ ↦ ?_, fun heven ↦ ?_⟩
  · simp only [twistOp_apply]
    ring
  · have h := heven (1 / 2) (by norm_num)
    norm_num at h

/-- **Erratum 3 Counterexample (`T11` condition `(iii)`, `main.tex:547`)**: On `[0, 1]`, the
function `f x = -√x` is convex (`ConvexOn ℝ (Icc 0 1) f`), yet there is no global slope function
`φ : ℝ → ℝ` satisfying `twistOp 0 1 f u + (x - u) * φ u ≤ twistOp 0 1 f x` for all
`x, u ∈ [0, 1]` (the inequality fails at `u = 1`). -/
theorem erratum3_counterexample_thm11 :
    ∃ f : ℝ → ℝ,
      ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧
      ¬ (∃ φ : ℝ → ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        twistOp 0 1 f u + (x - u) * φ u ≤ twistOp 0 1 f x) := by
  refine ⟨fun x ↦ -Real.sqrt x, ?_, ?_⟩
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    have hnonneg : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
    have hle_sqrt : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq_xy : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0] at hsq_xy
      have h2 : 2 * Real.sqrt x * Real.sqrt y ≤ x + y := by linarith
      have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
      calc (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = a ^ 2 * x + b ^ 2 * y + (a * b) * (2 * Real.sqrt x * Real.sqrt y) := by
              rw [add_sq]
              have hsx : (a * Real.sqrt x) ^ 2 = a ^ 2 * x := by
                rw [mul_pow, Real.sq_sqrt hx0]
              have hsy : (b * Real.sqrt y) ^ 2 = b ^ 2 * y := by
                rw [mul_pow, Real.sq_sqrt hy0]
              rw [hsx, hsy]
              ring
        _ ≤ a ^ 2 * x + b ^ 2 * y + (a * b) * (x + y) := by
              nlinarith
        _ = (a + b) * (a * x + b * y) := by ring
        _ = a * x + b * y := by rw [hab, one_mul]
    linarith
  · rintro ⟨φ, hφ⟩
    set M := max (φ 1) 0 + 1
    have hM : 0 < M := by positivity
    set δ := 1 / (M ^ 2)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hM1 : 1 ≤ M := by linarith [le_max_right (φ 1) 0]
      nlinarith
    have hx : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hineq := hφ 1 hu (1 - δ) hx
    simp only [twistOp_apply, zero_add, sub_self, Real.sqrt_zero, neg_zero] at hineq
    have hsub : 1 - (1 - δ) = δ := by ring
    rw [hsub] at hineq
    have hsqrt : Real.sqrt δ = 1 / M := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hM.le]
    rw [hsqrt] at hineq
    have hneg : (1 - δ - 1) * φ 1 = -(δ * φ 1) := by ring
    rw [hneg] at hineq
    have hmul : 1 / M ≤ δ * φ 1 := by linarith
    have h1 : 1 / M ≤ (1 / (M ^ 2)) * φ 1 := hmul
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hM (by positivity)] at h1
    have hM2 : M ^ 2 = M * M := sq M
    have hlt : φ 1 < M := by linarith [le_max_left (φ 1) 0]
    nlinarith

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate intended-domain witness: `u n = (n : ℝ) ^ 2 + (-1 : ℝ) ^ n` is `8`-convex
but not convex. -/
theorem witness_epsConvexSeq_nondegenerate :
    IsEpsConvexSeq 8 (fun n : ℕ ↦ (n : ℝ) ^ 2 + (-1 : ℝ) ^ n) ∧
      ¬ IsConvexSeq (fun n : ℕ ↦ (n : ℝ) ^ 2 + (-1 : ℝ) ^ n) := by
  constructor
  · intro i j hi hij
    have hcast_i : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - (1 : ℕ) := Nat.cast_sub hi
    have hcast_j : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - (1 : ℕ) := Nat.cast_sub (by omega)
    push_cast at hcast_i hcast_j
    have hpow_i : |(-1 : ℝ) ^ i| = 1 := by simp
    have hpow_im : |(-1 : ℝ) ^ (i - 1)| = 1 := by simp
    have hpow_j : |(-1 : ℝ) ^ j| = 1 := by simp
    have hpow_jm : |(-1 : ℝ) ^ (j - 1)| = 1 := by simp
    have h1 : (-1 : ℝ) ^ i ≤ 1 := (abs_le.mp hpow_i.le).2
    have h2 : -1 ≤ (-1 : ℝ) ^ (i - 1) := (abs_le.mp hpow_im.le).1
    have h3 : -1 ≤ (-1 : ℝ) ^ j := (abs_le.mp hpow_j.le).1
    have h4 : (-1 : ℝ) ^ (j - 1) ≤ 1 := (abs_le.mp hpow_jm.le).2
    have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    dsimp only
    rw [hcast_i, hcast_j]
    nlinarith
  · intro hconv
    have h1 := hconv 2 (by omega)
    norm_num at h1

/-- Non-degenerate intended-domain witness: `f x = x ^ 2` on `[1, 3]` satisfies all five
equivalent conditions of `thm11_convexOn_twistOp_tfae`. -/
theorem witness_twistOp_convex_nondegenerate :
    ConvexOn ℝ (Icc (1 : ℝ) 3) (fun x : ℝ ↦ x ^ 2) ∧
      ConvexOn ℝ (Icc (1 : ℝ) 3) (twistOp 1 3 (fun x : ℝ ↦ x ^ 2)) := by
  have hf : ConvexOn ℝ (Icc (1 : ℝ) 3) (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_Icc 1 3, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : 0 ≤ t₁ * t₂ * (x - y) ^ 2 := by positivity
    have hid : t₁ * x ^ 2 + t₂ * y ^ 2 - (t₁ * x + t₂ * y) ^ 2 =
        t₁ * t₂ * (x - y) ^ 2 + (1 - (t₁ + t₂)) * (t₁ * x ^ 2 + t₂ * y ^ 2) := by ring
    rw [hsum, sub_self, zero_mul, add_zero] at hid
    linarith
  exact ⟨hf, ((thm11_convexOn_twistOp_tfae (by norm_num : (1 : ℝ) < 3)
    (fun x : ℝ ↦ x ^ 2)).out 1 5).mp hf⟩

end Papers.arxiv_2404_15362
