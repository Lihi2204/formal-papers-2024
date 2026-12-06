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

- `Papers.arxiv_2404_15362.erratum1_counterexample_prop2`: counterexample to the forward
  direction of Proposition 2 (`P2`, `main.tex:168`), showing `u n = (1 / 2) ^ n` is strictly
  positive, strictly decreasing, and convex (`IsConvexSeq`), yet `v n = 1 / u n = 2 ^ n` is not
  concave (`¬ IsConcaveSeq`).
- `Papers.arxiv_2404_15362.erratum2_counterexample_unnumbered_prop`: counterexample to the
  unnumbered Proposition after Proposition 8 (`main.tex:541`), showing `f x = x - 1 / 2` on `[0, 1]`
  satisfies `f x + twistOp 0 1 f x = 0`, yet `g θ = f (1 / 2 + θ)` is not even on `[-1 / 2, 1 / 2]`.
- `Papers.arxiv_2404_15362.erratum3_counterexample_thm11`: counterexample to condition `(iii)` of
  Theorem 11 (`T11`, `main.tex:547`) over the closed interval `[0, 1]`, showing `f x = -√x` is
  convex on `[0, 1]`, yet no finite slope function `φ : ℝ → ℝ` satisfies
  `twistOp 0 1 f u + (x - u) * φ u ≤ twistOp 0 1 f x` for all `x, u ∈ [0, 1]` (specifically at
  `u = 1`).
- `Papers.arxiv_2404_15362.erratum4_unsat_shiftPeriodicOnIcc`: unsatisfiability of the shift
  periodicity predicate `IsShiftPeriodicOnIcc a b L f` (`main.tex:519-524`) whenever
  `(b - a) / 2 < L`.
- `Papers.arxiv_2404_15362.witness_prop2_finite_concaveSeq_nondegenerate`: non-degenerate strictly
  decreasing, strictly concave finite-prefix witness for `prop2_inv_convexSeq_of_concaveSeq`.
- `Papers.arxiv_2404_15362.witness_periodicOnIcc_nondegenerate`: non-constant witness for
  `IsPeriodicOnIcc` (for all `0 < L < b - a`) and `IsShiftPeriodicOnIcc`
  (for `0 < L ≤ (b - a) / 2`).
- `Papers.arxiv_2404_15362.witness_epsConvexSeq_nondegenerate`: intended-domain witness for
  `IsEpsConvexSeq` on a non-convex perturbed quadratic sequence.
- `Papers.arxiv_2404_15362.witness_twistOp_convex_nondegenerate`: intended-domain witness for
  `thm11_convexOn_twistOp_tfae` on `f x = x ^ 2` over `[1, 3]`.

## Source correspondence

- `P2` (`main.tex:168`): `erratum1_counterexample_prop2`,
  `witness_prop2_finite_concaveSeq_nondegenerate`.
- `P55` (`main.tex:519-524`): `erratum4_unsat_shiftPeriodicOnIcc`,
  `witness_periodicOnIcc_nondegenerate`.
- Unnumbered Proposition (`main.tex:541`): `erratum2_counterexample_unnumbered_prop`.
- `T11` (`main.tex:547`): `erratum3_counterexample_thm11`.
-/

public section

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

/-- **Erratum 4 (`P55` shift-periodicity domain restriction, `main.tex:519-524`)**: When
`(b - a) / 2 < L`, no function `f : ℝ → ℝ` satisfies `IsShiftPeriodicOnIcc a b L f`, because
the midpoint `(a + b) / 2 ∈ [a, b]` admits no non-zero integer shift remaining in `[a, b]`. -/
theorem erratum4_unsat_shiftPeriodicOnIcc {a b L : ℝ} (hab : a ≤ b) (hL : (b - a) / 2 < L)
    (f : ℝ → ℝ) : ¬ IsShiftPeriodicOnIcc a b L f := by
  intro hf
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨n, hn0, hnIcc, _⟩ := hf ((a + b) / 2) hmid
  have hL0 : 0 < L := by linarith
  rcases Int.lt_or_gt_of_ne hn0 with hneg | hpos
  · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hmul : (n : ℝ) * L ≤ -1 * L := mul_le_mul_of_nonneg_right hn_le hL0.le
    linarith [hnIcc.1]
  · have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hpos
    have hmul : 1 * L ≤ (n : ℝ) * L := mul_le_mul_of_nonneg_right hn_ge hL0.le
    linarith [hnIcc.2]

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate finite-prefix witness for `prop2_inv_convexSeq_of_concaveSeq`: for any `N : ℕ`,
`u n = ((N + 1 : ℝ) ^ 2 - (n : ℝ) ^ 2)` is strictly positive, strictly decreasing, and strictly
concave on `{0, ..., N}`, and its reciprocal satisfies `prop2_inv_convexSeq_of_concaveSeq`. -/
theorem witness_prop2_finite_concaveSeq_nondegenerate (N : ℕ) :
    let u : ℕ → ℝ := fun n ↦ ((N + 1 : ℝ) ^ 2 - (n : ℝ) ^ 2)
    (∀ n : ℕ, n ≤ N → 0 < u n) ∧
    (∀ m n : ℕ, m < n → n ≤ N → u n < u m) ∧
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ N → u (n - 1) + u (n + 1) < 2 * u n) ∧
    (∀ n : ℕ, n ≤ N → 0 < 1 / u n) ∧
    (∀ m n : ℕ, m ≤ n → n ≤ N → 1 / u m ≤ 1 / u n) ∧
    (∀ n : ℕ, 1 ≤ n → n + 1 ≤ N →
      2 * (1 / u n) ≤ 1 / u (n - 1) + 1 / u (n + 1)) := by
  intro u
  have hpos : ∀ n : ℕ, n ≤ N → 0 < u n := by
    intro n hn
    have hle : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [u]
    nlinarith
  have hstrict_ant : ∀ m n : ℕ, m < n → n ≤ N → u n < u m := by
    intro m n hmn _
    have hlt : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    dsimp [u]
    nlinarith
  have hstrict_conc : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ N → u (n - 1) + u (n + 1) < 2 * u n := by
    intro n hn1 _
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℕ) := Nat.cast_sub hn1
    dsimp [u]
    rw [hcast]
    push_cast
    linarith
  have hrec := prop2_inv_convexSeq_of_concaveSeq (N := N) hpos
    (fun m n hmn hn ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (hstrict_ant m n hlt hn).le)
    (fun n hn1 hnN ↦ (hstrict_conc n hn1 hnN).le)
  exact ⟨hpos, hstrict_ant, hstrict_conc, hrec⟩

/-- Non-degenerate intended-domain witness for `P55`: for every `0 < L < b - a`, there exists a
non-constant function `f : ℝ → ℝ` on `[a, b]` satisfying `IsPeriodicOnIcc a b L f` and
`IsPeriodicOnIcc a b L (twistOp a b f)` (and also `IsShiftPeriodicOnIcc` whenever
`L ≤ (b - a) / 2`). -/
theorem witness_periodicOnIcc_nondegenerate {a b L : ℝ} (hL0 : 0 < L) (hL : L < b - a) :
    ∃ f : ℝ → ℝ,
      a ∈ Icc a b ∧ a + L / 2 ∈ Icc a b ∧ f a ≠ f (a + L / 2) ∧
      IsPeriodicOnIcc a b L f ∧
      IsPeriodicOnIcc a b L (twistOp a b f) ∧
      (L ≤ (b - a) / 2 →
        IsShiftPeriodicOnIcc a b L f ∧ IsShiftPeriodicOnIcc a b L (twistOp a b f)) := by
  classical
  let f : ℝ → ℝ := fun x ↦ if ∃ k : ℤ, x = a + (k : ℝ) * L then 1 else 0
  have hfa : f a = 1 := by
    have hex : ∃ k : ℤ, a = a + (k : ℝ) * L := ⟨0, by simp⟩
    dsimp only [f]
    split_ifs
    rfl
  have hfmid : f (a + L / 2) = 0 := by
    have hnex : ¬ ∃ k : ℤ, a + L / 2 = a + (k : ℝ) * L := by
      rintro ⟨k, hk⟩
      have hk' : (k : ℝ) * L = L / 2 := by linarith
      have hk2 : ((2 * k - 1 : ℤ) : ℝ) * L = 0 := by
        push_cast
        linarith
      have hz : ((2 * k - 1 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp hk2).resolve_right hL0.ne'
      have hz' : 2 * k - 1 = 0 := Int.cast_eq_zero.mp hz
      omega
    dsimp only [f]
    split_ifs
    rfl
  have hper : IsPeriodicOnIcc a b L f := by
    intro x _ _
    dsimp [f]
    have hiff : (∃ k : ℤ, x + L = a + (k : ℝ) * L) ↔ ∃ k : ℤ, x = a + (k : ℝ) * L := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        push_cast
        linarith
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        push_cast
        linarith
    simp [hiff]
  refine ⟨f, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, hper,
    prop55_periodicOnIcc_twistOp hper, fun hL2 ↦ ?_⟩
  · rw [hfa, hfmid]
    norm_num
  · have hshift := isShiftPeriodicOnIcc_of_isPeriodicOnIcc hL0 hL2 hper
    exact ⟨hshift, prop55_shiftPeriodicOnIcc_twistOp hL0 hL2 hshift⟩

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
