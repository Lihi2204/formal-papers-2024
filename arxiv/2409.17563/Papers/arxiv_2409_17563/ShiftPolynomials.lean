module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2409_17563.Defs

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Shift-Elimination Polynomials and Compact-Interval Super-Exponential Decay

This module develops the two technical lemmas underlying the translation-completeness
characterization for linear combinations of shifts of a super-exponentially decaying function on an
arithmetic progression (`arXiv:2409.17563v1`, Section 3):

1. **Shift-elimination multivariate polynomials**: the recursively constructed family `shiftPoly`
   of polynomials in `n` complex variables of total degree at most `ℓ`, with coefficient norms
   bounded by `2 ^ (ℓ - 1)`, satisfying the span-elimination identity
   `translate_add_sum_eval_shiftPoly_mem_span` and the geometric evaluation bound
   `exists_pow_bound_eval_shiftPoly`.
2. **Compact-interval supremum decay**: for any compact set `I ⊆ ℝ`, `a ≠ 0`, and function `f`
   with super-exponential decay, the supremum function `x ↦ sSup ((fun t ↦ ‖translate (a * x + b)
   f t‖) '' I)` is eventually bounded above along `Filter.cocompact ℝ`, has super-exponential
   decay (`hasSuperExpDecay_sSup_norm_translate`), and satisfies the natural-number geometric
   decay corollary `tendsto_pow_mul_sSup_norm_translate_nat`.

## Main declarations

- `TranslateCompleteness.shiftPoly`: recursive family of shift-elimination multivariate
  polynomials in `MvPolynomial (Fin n) ℂ`.
- `TranslateCompleteness.totalDegree_shiftPoly_le`, `TranslateCompleteness.norm_coeff_shiftPoly_le`,
  `TranslateCompleteness.translate_add_sum_eval_shiftPoly_mem_span`,
  `TranslateCompleteness.exists_shift_mvPolynomials`: degree, coefficient, and span-membership
  properties of `shiftPoly`.
- `TranslateCompleteness.exists_pow_bound_eval_shiftPoly`: geometric upper bound `C ^ ℓ` on
  `‖MvPolynomial.eval c (shiftPoly n ℓ j)‖`.
- `TranslateCompleteness.eventually_bddAbove_norm_translate_image`,
  `TranslateCompleteness.hasSuperExpDecay_sSup_norm_translate`,
  `TranslateCompleteness.tendsto_pow_mul_sSup_norm_translate_nat`: super-exponential decay of
  compact-interval suprema of translates.

## Source correspondence

- `main.tex`:
  - Section 3, `\label{lemma:polynomials}`: `shiftPoly`, `totalDegree_shiftPoly_le`,
    `norm_coeff_shiftPoly_le`, `translate_add_sum_eval_shiftPoly_mem_span`,
    `exists_shift_mvPolynomials`.
  - Section 3, `\label{bndd}`: `exists_pow_bound_eval_shiftPoly`.
  - Section 3, `\label{lemma:decay}` and `\label{eq:Q_ell_uni}`:
    `eventually_bddAbove_norm_translate_image`, `hasSuperExpDecay_sSup_norm_translate`,
    `tendsto_pow_mul_sSup_norm_translate_nat`.

## Formalization notes

- In `\label{lemma:polynomials}`, the source text assumes `a ≠ 0` and `n ≥ 1`, neither of which is
  used in the construction or proof (`n = 0` holds vacuously); `exists_shift_mvPolynomials` omits
  these hypotheses and strictly generalizes the statement.
- In `\label{lemma:decay}`, the source text assumes `f` is measurable, which is never used in the
  proof (boundedness of `t ↦ ‖translate (a * x + b) f t‖` on compact `I` for large `|x|` follows
  directly from super-exponential decay); `hasSuperExpDecay_sSup_norm_translate` omits
  measurability.
- In the proof of `\label{lemma:decay}`, the source text omits absolute values around `t` in the
  exponent on the first display (`e^{(\gamma/|a|) t}`) and writes `N` in place of `n` in two
  indexing displays in `\label{lemma:polynomials}` and `\label{bndd}`.

## Formalization Notes

None.
-/

public section

namespace TranslateCompleteness

/-! ### 1. Shift-elimination multivariate polynomials -/

/-- Recursive family of multivariate polynomials `p_{ℓ, j}` in `n` complex variables eliminating
intermediate translates of `f` in `Submodule.span ℂ (translateSet F (arithProg a 0))`. At `ℓ = 0`
it is `0`, at `ℓ = 1` it is `MvPolynomial.X j`, and for `ℓ ≥ 1` it satisfies the shift recurrence
`p_{ℓ+1, j}(x) = p_{ℓ, j+1}(x) - p_{ℓ, 0}(x) x_j` (or `-p_{ℓ, 0}(x) x_j` at the last index). -/
noncomputable def shiftPoly (n : ℕ) : ℕ → Fin n → MvPolynomial (Fin n) ℂ
  | 0, _ => 0
  | 1, j => MvPolynomial.X j
  | ℓ + 2, j =>
    if h : j.1 + 1 < n then
      shiftPoly n (ℓ + 1) ⟨j.1 + 1, h⟩ - shiftPoly n (ℓ + 1) ⟨0, j.pos⟩ * MvPolynomial.X j
    else
      -shiftPoly n (ℓ + 1) ⟨0, j.pos⟩ * MvPolynomial.X j

/-- Definitional characterization of `shiftPoly`. -/
theorem shiftPoly_def (n ℓ : ℕ) (j : Fin n) :
    shiftPoly n ℓ j =
      match ℓ with
      | 0 => 0
      | 1 => MvPolynomial.X j
      | k + 2 =>
        if h : j.1 + 1 < n then
          shiftPoly n (k + 1) ⟨j.1 + 1, h⟩ - shiftPoly n (k + 1) ⟨0, j.pos⟩ * MvPolynomial.X j
        else
          -shiftPoly n (k + 1) ⟨0, j.pos⟩ * MvPolynomial.X j := by
  cases ℓ with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m => rfl

/-- Value of `shiftPoly` at `ℓ = 0`. -/
@[simp]
theorem shiftPoly_zero {n : ℕ} (j : Fin n) : shiftPoly n 0 j = 0 := by
  rfl

/-- Base value of `shiftPoly` at `ℓ = 1`. -/
@[simp]
theorem shiftPoly_one {n : ℕ} (j : Fin n) : shiftPoly n 1 j = MvPolynomial.X j := by
  rfl

/-- Recurrence relation for `shiftPoly n (ℓ + 1) j` when `1 ≤ ℓ`. -/
theorem shiftPoly_succ {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : Fin n) :
    shiftPoly n (ℓ + 1) j =
      if h : j.1 + 1 < n then
        shiftPoly n ℓ ⟨j.1 + 1, h⟩ - shiftPoly n ℓ ⟨0, j.pos⟩ * MvPolynomial.X j
      else
        -shiftPoly n ℓ ⟨0, j.pos⟩ * MvPolynomial.X j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rfl

/-- Total degree bound: for `1 ≤ ℓ` and every `j : Fin n`, `(shiftPoly n ℓ j).totalDegree ≤ ℓ`. -/
theorem totalDegree_shiftPoly_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : Fin n) :
    (shiftPoly n ℓ j).totalDegree ≤ ℓ := by
  induction ℓ, hℓ using Nat.le_induction generalizing j with
  | base =>
    rw [shiftPoly_one, MvPolynomial.totalDegree_X]
  | succ k hk ih =>
    rw [shiftPoly_succ hk j]
    split_ifs with h
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((ih _).trans (Nat.le_succ k)) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X]
      exact Nat.add_le_add_right (ih _) 1
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]
      exact Nat.add_le_add_right (ih _) 1

private lemma norm_coeff_mul_X_le {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ m : Fin n →₀ ℕ, ‖p.coeff m‖ ≤ B) (j : Fin n) (m : Fin n →₀ ℕ) :
    ‖(p * MvPolynomial.X j).coeff m‖ ≤ B := by
  classical
  rw [MvPolynomial.coeff_mul_X']
  split_ifs
  · exact hp _
  · simpa only [norm_zero] using hB

/-- Coefficient bound: for `1 ≤ ℓ`, every `j : Fin n`, and every exponent `m : Fin n →₀ ℕ`, the
coefficient norm `‖(shiftPoly n ℓ j).coeff m‖` is at most `(2 : ℝ) ^ (ℓ - 1)`. -/
theorem norm_coeff_shiftPoly_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : Fin n) (m : Fin n →₀ ℕ) :
    ‖(shiftPoly n ℓ j).coeff m‖ ≤ (2 : ℝ) ^ (ℓ - 1) := by
  classical
  induction ℓ, hℓ using Nat.le_induction generalizing j m with
  | base =>
    rw [shiftPoly_one, MvPolynomial.coeff_X]
    split_ifs <;> norm_num
  | succ k hk ih =>
    have hpow : (2 : ℝ) ^ (k + 1 - 1) = (2 : ℝ) ^ (k - 1) + (2 : ℝ) ^ (k - 1) := by
      have hk_eq : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk_eq, pow_succ, mul_two]
    have hB : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by positivity
    rw [shiftPoly_succ hk j]
    split_ifs with h
    · rw [MvPolynomial.coeff_sub, hpow]
      refine (norm_sub_le _ _).trans (add_le_add (ih _ _) ?_)
      exact norm_coeff_mul_X_le hB (fun m' ↦ ih _ m') j m
    · rw [neg_mul, MvPolynomial.coeff_neg, norm_neg, hpow]
      exact (norm_coeff_mul_X_le hB (fun m' ↦ ih _ m') j m).trans (le_add_of_nonneg_right hB)

private lemma translate_sum_shift_step (f : ℝ → ℂ) (a b : ℝ) (m k : ℕ) (c : Fin (m + 1) → ℂ) :
    let F : ℝ → ℂ := translate b f + ∑ j : Fin (m + 1), c j • translate (a * ((j.1 : ℝ) + 1) + b) f
    translate (a * (k : ℝ)) F =
      translate (a * (k : ℝ) + b) f +
        ∑ j : Fin (m + 1),
          c j • translate (a * (((k + 1 : ℕ) : ℝ) + (j.1 : ℝ)) + b) f := by
  intro F
  dsimp only [F]
  rw [translate_add_fun, translate_add, translate_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [translate_smul, translate_add]
  congr 2
  push_cast
  ring

private lemma shiftPoly_step_identity (f : ℝ → ℂ) (a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    let F : ℝ → ℂ := translate b f + ∑ j : Fin (m + 1), c j • translate (a * ((j.1 : ℝ) + 1) + b) f
    let q : Fin (m + 1) → ℂ := fun j ↦ MvPolynomial.eval c (shiftPoly (m + 1) k j)
    translate b f +
        ∑ j : Fin (m + 1),
          MvPolynomial.eval c (shiftPoly (m + 1) (k + 1) j) •
            translate (a * (((k + 1 : ℕ) : ℝ) + (j.1 : ℝ)) + b) f =
      (translate b f +
          ∑ j : Fin (m + 1), q j • translate (a * ((k : ℝ) + (j.1 : ℝ)) + b) f) -
        q 0 • translate (a * (k : ℝ)) F := by
  intro F q
  rw [translate_sum_shift_step f a b m k c, smul_add, Finset.smul_sum]
  have hL :
      ∑ j : Fin (m + 1),
          MvPolynomial.eval c (shiftPoly (m + 1) (k + 1) j) •
            translate (a * (((k + 1 : ℕ) : ℝ) + (j.1 : ℝ)) + b) f =
        (∑ i : Fin m,
            (q i.succ - q 0 * c i.castSucc) •
              translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f) -
          (q 0 * c (Fin.last m)) •
            translate (a * (((k + 1 : ℕ) : ℝ) + (m : ℝ)) + b) f := by
    rw [Fin.sum_univ_castSucc]
    have hcast :
        ∑ i : Fin m,
            MvPolynomial.eval c (shiftPoly (m + 1) (k + 1) i.castSucc) •
              translate (a * (((k + 1 : ℕ) : ℝ) + (i.castSucc.1 : ℝ)) + b) f =
          ∑ i : Fin m,
            (q i.succ - q 0 * c i.castSucc) •
              translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : i.castSucc.1 + 1 < m + 1 := by
        rw [Fin.val_castSucc]
        exact Nat.add_lt_add_right i.isLt 1
      have hidx : (⟨i.castSucc.1 + 1, hi_lt⟩ : Fin (m + 1)) = i.succ :=
        Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
      have hzero : (⟨0, i.castSucc.pos⟩ : Fin (m + 1)) = 0 := rfl
      rw [shiftPoly_succ hk i.castSucc]
      split_ifs
      rw [hidx, hzero, MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Fin.val_castSucc]
    have hlast :
        MvPolynomial.eval c (shiftPoly (m + 1) (k + 1) (Fin.last m)) •
            translate (a * (((k + 1 : ℕ) : ℝ) + ((Fin.last m).1 : ℝ)) + b) f =
          -((q 0 * c (Fin.last m)) •
            translate (a * (((k + 1 : ℕ) : ℝ) + (m : ℝ)) + b) f) := by
      have hnot : ¬(Fin.last m).1 + 1 < m + 1 := by
        rw [Fin.val_last]
        exact Nat.lt_irrefl _
      have hzero : (⟨0, (Fin.last m).pos⟩ : Fin (m + 1)) = 0 := rfl
      rw [shiftPoly_succ hk (Fin.last m)]
      split_ifs
      rw [hzero, neg_mul, MvPolynomial.eval_neg, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Fin.val_last, neg_smul]
    rw [hcast, hlast, sub_eq_add_neg]
  have hAk :
      ∑ j : Fin (m + 1), q j • translate (a * ((k : ℝ) + (j.1 : ℝ)) + b) f =
        q 0 • translate (a * (k : ℝ) + b) f +
          ∑ i : Fin m,
            q i.succ • translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f := by
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [Fin.val_succ]
      push_cast
      ring
  have hBsum :
      ∑ j : Fin (m + 1),
          q 0 • (c j • translate (a * (((k + 1 : ℕ) : ℝ) + (j.1 : ℝ)) + b) f) =
        (∑ i : Fin m,
            (q 0 * c i.castSucc) •
              translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f) +
          (q 0 * c (Fin.last m)) •
            translate (a * (((k + 1 : ℕ) : ℝ) + (m : ℝ)) + b) f := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, Fin.val_castSucc]
    · rw [smul_smul, Fin.val_last]
  have hsub :
      ∑ i : Fin m,
          (q i.succ - q 0 * c i.castSucc) •
            translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f =
        (∑ i : Fin m, q i.succ • translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f) -
          ∑ i : Fin m,
            (q 0 * c i.castSucc) • translate (a * (((k + 1 : ℕ) : ℝ) + (i.1 : ℝ)) + b) f := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
  rw [hL, hsub, hAk, hBsum]
  abel

/-- For every `f : ℝ → ℂ`, `a b : ℝ`, `n : ℕ`, `c : Fin n → ℂ`, and `1 ≤ ℓ`, the shift-eliminated
linear combination `translate b f + ∑ j, eval c (shiftPoly n ℓ j) • translate (a * (ℓ + j) + b) f`
lies in `Submodule.span ℂ (translateSet F (arithProg a 0))`, where
`F = translate b f + ∑ j, c j • translate (a * (j + 1) + b) f`. -/
theorem translate_add_sum_eval_shiftPoly_mem_span (f : ℝ → ℂ) (a b : ℝ) (n : ℕ) (c : Fin n → ℂ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    let F : ℝ → ℂ := translate b f + ∑ j : Fin n, c j • translate (a * ((j.1 : ℝ) + 1) + b) f
    translate b f +
        ∑ j : Fin n,
          MvPolynomial.eval c (shiftPoly n ℓ j) • translate (a * ((ℓ : ℝ) + (j.1 : ℝ)) + b) f ∈
      Submodule.span ℂ (translateSet F (arithProg a 0)) := by
  intro F
  have hF_mem : F ∈ Submodule.span ℂ (translateSet F (arithProg a 0)) := by
    simpa only [translate_zero, SetLike.mem_coe] using
      Submodule.subset_span (translate_mem_translateSet (mem_arithProg_self a 0))
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    simpa only [shiftPoly_one, MvPolynomial.eval_X, Nat.cast_one, add_comm (1 : ℝ)] using hF_mem
  | succ k hk ih =>
    cases n with
    | zero =>
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using ih
    | succ m =>
      have hB_mem :
          MvPolynomial.eval c (shiftPoly (m + 1) k 0) • translate (a * (k : ℝ)) F ∈
            Submodule.span ℂ (translateSet F (arithProg a 0)) := by
        refine Submodule.smul_mem _ _ ?_
        simpa only [Int.cast_natCast] using translate_mem_span_arithProg_zero hF_mem (k : ℤ)
      rw [shiftPoly_step_identity f a b m c hk]
      exact sub_mem ih hB_mem

/-- Existence of shift-elimination multivariate polynomials in `MvPolynomial (Fin n) ℂ` of total
degree at most `ℓ`, with coefficient norms bounded by `2 ^ (ℓ - 1)`, whose evaluation at any
`c : Fin n → ℂ` places the shifted combination `translate b f + ∑ j, p j c • translate (a * (ℓ + j)
+ b) f` into `Submodule.span ℂ (translateSet F (arithProg a 0))`. -/
theorem exists_shift_mvPolynomials (f : ℝ → ℂ) (a b : ℝ) (n : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ p : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ j : Fin n, (p j).totalDegree ≤ ℓ) ∧
      (∀ j : Fin n, ∀ m : Fin n →₀ ℕ, ‖(p j).coeff m‖ ≤ (2 : ℝ) ^ (ℓ - 1)) ∧
      ∀ c : Fin n → ℂ,
        let F : ℝ → ℂ := translate b f + ∑ j : Fin n, c j • translate (a * ((j.1 : ℝ) + 1) + b) f
        translate b f +
            ∑ j : Fin n, MvPolynomial.eval c (p j) • translate (a * ((ℓ : ℝ) + (j.1 : ℝ)) + b) f ∈
          Submodule.span ℂ (translateSet F (arithProg a 0)) :=
  ⟨shiftPoly n ℓ, fun j ↦ totalDegree_shiftPoly_le hℓ j,
    fun j m ↦ norm_coeff_shiftPoly_le hℓ j m,
    fun c ↦ translate_add_sum_eval_shiftPoly_mem_span f a b n c hℓ⟩

/-- Geometric evaluation bound: for every `n : ℕ` and `c : Fin n → ℂ`, there exists `C > 0` such
that `‖MvPolynomial.eval c (shiftPoly n ℓ j)‖ ≤ C ^ ℓ` for all `ℓ ≥ 1` and `j : Fin n`. -/
theorem exists_pow_bound_eval_shiftPoly (n : ℕ) (c : Fin n → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ j : Fin n,
      ‖MvPolynomial.eval c (shiftPoly n ℓ j)‖ ≤ C ^ ℓ := by
  let C : ℝ := 1 + ∑ k : Fin n, ‖c k‖
  have hsum_nonneg : 0 ≤ ∑ k : Fin n, ‖c k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k)
  have hC_pos : 0 < C := by linarith
  have hc_le : ∀ j : Fin n, ‖c j‖ ≤ ∑ k : Fin n, ‖c k‖ :=
    fun j ↦ Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ j)
  refine ⟨C, hC_pos, fun ℓ hℓ ↦ ?_⟩
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    intro j
    rw [shiftPoly_one, MvPolynomial.eval_X, pow_one]
    exact (hc_le j).trans (by linarith)
  | succ k hk ih =>
    intro j
    rw [shiftPoly_succ hk j]
    split_ifs with h
    · rw [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X, pow_succ]
      calc
        ‖MvPolynomial.eval c (shiftPoly n k ⟨j.1 + 1, h⟩) -
            MvPolynomial.eval c (shiftPoly n k ⟨0, j.pos⟩) * c j‖
          ≤ ‖MvPolynomial.eval c (shiftPoly n k ⟨j.1 + 1, h⟩)‖ +
              ‖MvPolynomial.eval c (shiftPoly n k ⟨0, j.pos⟩) * c j‖ := norm_sub_le _ _
        _ = ‖MvPolynomial.eval c (shiftPoly n k ⟨j.1 + 1, h⟩)‖ +
              ‖MvPolynomial.eval c (shiftPoly n k ⟨0, j.pos⟩)‖ * ‖c j‖ := by rw [norm_mul]
        _ ≤ C ^ k + C ^ k * ‖c j‖ :=
            add_le_add (ih _) (mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _))
        _ = C ^ k * (1 + ‖c j‖) := by ring
        _ ≤ C ^ k * C := mul_le_mul_of_nonneg_left (by linarith [hc_le j]) (pow_nonneg hC_pos.le k)
    · rw [neg_mul, MvPolynomial.eval_neg, MvPolynomial.eval_mul, MvPolynomial.eval_X, norm_neg,
        norm_mul, pow_succ]
      calc
        ‖MvPolynomial.eval c (shiftPoly n k ⟨0, j.pos⟩)‖ * ‖c j‖
          ≤ C ^ k * ‖c j‖ := mul_le_mul_of_nonneg_right (ih _) (norm_nonneg _)
        _ ≤ C ^ k * C := mul_le_mul_of_nonneg_left (by linarith [hc_le j]) (pow_nonneg hC_pos.le k)

/-! ### 2. Super-exponential decay of compact-interval suprema -/

private lemma eventually_forall_mem_sub_mul_add_of_cocompact {I : Set ℝ} (hI : IsCompact I)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ u : ℝ in Filter.cocompact ℝ, P u) :
    ∀ᶠ x : ℝ in Filter.cocompact ℝ, ∀ t ∈ I, P (t - (a * x + b)) := by
  obtain ⟨d, hd⟩ := hI.isBounded.subset_closedBall b
  rw [Filter.Eventually, Filter.mem_cocompact] at hP
  rcases hP with ⟨K, hK_compact, hK_sub⟩
  obtain ⟨R, hR⟩ := hK_compact.isBounded.subset_closedBall 0
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hx_ev : ∀ᶠ x : ℝ in Filter.cocompact ℝ, (max R 0 + 1 + d) / |a| ≤ |x| := by
    have hnorm : Filter.Tendsto (fun x : ℝ ↦ ‖x‖) (Filter.cocompact ℝ) Filter.atTop :=
      tendsto_norm_cocompact_atTop
    simpa only [Real.norm_eq_abs] using hnorm.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hx_ev] with x hx t ht
  refine hK_sub fun hmem ↦ ?_
  have ht_dist : |t - b| ≤ d := by
    simpa only [Metric.mem_closedBall, Real.dist_eq] using hd ht
  have hu_dist : |t - (a * x + b)| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hR hmem
  have hax : max R 0 + 1 + d ≤ |a * x| := by
    rw [abs_mul]
    exact (div_le_iff₀ ha_pos).mp hx |>.trans_eq (mul_comm _ _)
  have htri : |a * x| ≤ |t - (a * x + b)| + |t - b| := by
    calc
      |a * x| = |(t - b) - (t - (a * x + b))| := by ring_nf
      _ ≤ |t - b| + |t - (a * x + b)| := abs_sub _ _
      _ = |t - (a * x + b)| + |t - b| := add_comm _ _
  linarith [le_max_left R 0]

/-- Along `Filter.cocompact ℝ`, the image `(fun t ↦ ‖translate (a * x + b) f t‖) '' I` is
eventually bounded above whenever `I` is compact, `a ≠ 0`, and `f` has super-exponential decay. -/
theorem eventually_bddAbove_norm_translate_image {I : Set ℝ} (hI : IsCompact I)
    {f : ℝ → ℂ} (hf : HasSuperExpDecay f) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∀ᶠ x : ℝ in Filter.cocompact ℝ,
      BddAbove ((fun t ↦ ‖translate (a * x + b) f t‖) '' I) := by
  have h0 : Filter.Tendsto (fun u : ℝ ↦ ‖f u‖) (Filter.cocompact ℝ) (nhds 0) := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using (hasSuperExpDecay_iff_norm.mp hf) 0
  have hu_le : ∀ᶠ u : ℝ in Filter.cocompact ℝ, ‖f u‖ ≤ 1 := by
    filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with u hu
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hu
    exact hu.le
  filter_upwards [eventually_forall_mem_sub_mul_add_of_cocompact hI ha b hu_le] with x hx
  refine ⟨1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [translate_apply]
  exact hx t ht

/-- For any compact `I : Set ℝ`, `a ≠ 0`, `b : ℝ`, and `f : ℝ → ℂ` with super-exponential decay,
the function `x ↦ sSup ((fun t ↦ ‖translate (a * x + b) f t‖) '' I)` has super-exponential
decay. -/
theorem hasSuperExpDecay_sSup_norm_translate {I : Set ℝ} (hI : IsCompact I)
    {f : ℝ → ℂ} (hf : HasSuperExpDecay f) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasSuperExpDecay
      (fun x : ℝ ↦ ((sSup ((fun t ↦ ‖translate (a * x + b) f t‖) '' I) : ℝ) : ℂ)) := by
  rw [hasSuperExpDecay_iff_norm]
  intro γ
  obtain ⟨d, hd⟩ := hI.isBounded.subset_closedBall b
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  let γ' : ℝ := |γ| / |a|
  have hγ'_nonneg : 0 ≤ γ' := div_nonneg (abs_nonneg γ) ha_pos.le
  let C : ℝ := Real.exp (γ' * d)
  have hC_pos : 0 < C := Real.exp_pos _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := (ε / 2) / C
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hC_pos
  have hu_le : ∀ᶠ u : ℝ in Filter.cocompact ℝ, ‖f u‖ * Real.exp (γ' * |u|) ≤ δ := by
    have hf_lim := (hasSuperExpDecay_iff_norm.mp hf) γ'
    filter_upwards [hf_lim.eventually (Metric.ball_mem_nhds 0 hδ_pos)] with u hu
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hu
    exact hu.le
  filter_upwards [eventually_forall_mem_sub_mul_add_of_cocompact hI ha b hu_le] with x hx
  have hs_nonneg : 0 ≤ sSup ((fun t ↦ ‖translate (a * x + b) f t‖) '' I) :=
    Real.sSup_nonneg fun _ ⟨t, _, hty⟩ ↦ hty ▸ norm_nonneg _
  have hexp_pos : 0 < Real.exp (γ * |x|) := Real.exp_pos _
  have hs_le : sSup ((fun t ↦ ‖translate (a * x + b) f t‖) '' I) ≤
      (ε / 2) / Real.exp (γ * |x|) := by
    refine Real.sSup_le ?_ (div_nonneg (half_pos hε).le hexp_pos.le)
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [le_div_iff₀ hexp_pos, translate_apply]
    have ht_dist : |t - b| ≤ d := by
      simpa only [Metric.mem_closedBall, Real.dist_eq] using hd ht
    have hax_tri : |a| * |x| ≤ |t - (a * x + b)| + |t - b| := by
      calc
        |a| * |x| = |a * x| := (abs_mul a x).symm
        _ = |(t - b) - (t - (a * x + b))| := by ring_nf
        _ ≤ |t - b| + |t - (a * x + b)| := abs_sub _ _
        _ = |t - (a * x + b)| + |t - b| := add_comm _ _
    have hx_le : |x| ≤ (|t - (a * x + b)| + |t - b|) / |a| := (le_div_iff₀' ha_pos).mpr hax_tri
    have hexp_le : Real.exp (γ * |x|) ≤ Real.exp (γ' * |t - (a * x + b)|) * C := by
      rw [← Real.exp_add, Real.exp_le_exp]
      calc
        γ * |x| ≤ |γ| * |x| := mul_le_mul_of_nonneg_right (le_abs_self γ) (abs_nonneg x)
        _ ≤ |γ| * ((|t - (a * x + b)| + |t - b|) / |a|) :=
            mul_le_mul_of_nonneg_left hx_le (abs_nonneg γ)
        _ = γ' * |t - (a * x + b)| + γ' * |t - b| := by
            simp only [γ']
            ring
        _ ≤ γ' * |t - (a * x + b)| + γ' * d :=
            add_le_add_right (mul_le_mul_of_nonneg_left ht_dist hγ'_nonneg) _
    calc
      ‖f (t - (a * x + b))‖ * Real.exp (γ * |x|)
        ≤ ‖f (t - (a * x + b))‖ * (Real.exp (γ' * |t - (a * x + b)|) * C) :=
          mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = (‖f (t - (a * x + b))‖ * Real.exp (γ' * |t - (a * x + b)|)) * C := by ring
      _ ≤ δ * C := mul_le_mul_of_nonneg_right (hx t ht) hC_pos.le
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hC_pos.ne'
  have hprod_le :
      sSup ((fun t ↦ ‖translate (a * x + b) f t‖) '' I) * Real.exp (γ * |x|) ≤ ε / 2 :=
    (le_div_iff₀ hexp_pos).mp hs_le
  rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hs_nonneg,
    Real.norm_of_nonneg (mul_nonneg hs_nonneg hexp_pos.le)]
  linarith

/-- Sequence-decay corollary: for any compact `I : Set ℝ`, `a ≠ 0`, `b C : ℝ`, and `f : ℝ → ℂ`
with super-exponential decay, `C ^ ℓ * sSup ((fun t ↦ ‖translate (a * ℓ + b) f t‖) '' I) → 0`
as `ℓ → ∞`. -/
theorem tendsto_pow_mul_sSup_norm_translate_nat {I : Set ℝ} (hI : IsCompact I)
    {f : ℝ → ℂ} (hf : HasSuperExpDecay f) {a : ℝ} (ha : a ≠ 0) (b : ℝ) (C : ℝ) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ C ^ ℓ * sSup ((fun t ↦ ‖translate (a * (ℓ : ℝ) + b) f t‖) '' I))
      Filter.atTop (nhds 0) := by
  let g : ℝ → ℝ := fun x ↦ sSup ((fun t ↦ ‖translate (a * x + b) f t‖) '' I)
  have hg_decay : Filter.Tendsto (fun x : ℝ ↦ ‖(g x : ℂ)‖ * Real.exp (|C| * |x|))
      (Filter.cocompact ℝ) (nhds 0) :=
    (hasSuperExpDecay_iff_norm.mp (hasSuperExpDecay_sSup_norm_translate hI hf ha b)) |C|
  have hnat_cocompact : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop (Filter.cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact
  have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ g (ℓ : ℝ) * Real.exp (|C| * (ℓ : ℝ)))
      Filter.atTop (nhds 0) := by
    have hcomp := hg_decay.comp hnat_cocompact
    refine hcomp.congr fun ℓ ↦ ?_
    have hg_nonneg : 0 ≤ g (ℓ : ℝ) := Real.sSup_nonneg fun _ ⟨_, _, hty⟩ ↦ hty ▸ norm_nonneg _
    rw [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg hg_nonneg,
      Nat.abs_cast]
  refine squeeze_zero_norm (fun ℓ ↦ ?_) hlim
  have hg_nonneg : 0 ≤ g (ℓ : ℝ) := Real.sSup_nonneg fun _ ⟨_, _, hty⟩ ↦ hty ▸ norm_nonneg _
  have hC_exp : |C| ≤ Real.exp |C| := by linarith [Real.add_one_le_exp |C|]
  calc
    ‖C ^ ℓ * g (ℓ : ℝ)‖ = |C| ^ ℓ * g (ℓ : ℝ) := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hg_nonneg]
    _ ≤ (Real.exp |C|) ^ ℓ * g (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg C) hC_exp ℓ) hg_nonneg
    _ = g (ℓ : ℝ) * Real.exp (|C| * (ℓ : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm (ℓ : ℝ) |C|, mul_comm]

end TranslateCompleteness
