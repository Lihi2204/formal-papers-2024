module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.AngelescoNormality
public import Papers.arxiv_2410_12094.ATSystems
public import Papers.arxiv_2410_12094.CaratheodoryKernel
public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.LaurentAsymptotics
public import Papers.arxiv_2410_12094.Normality
public import Papers.arxiv_2410_12094.OneMeasure

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Two-Point Hermite–Padé Problem for Type I Multiple Orthogonal Functions

Under standard Lean axioms, this module formalizes Section 7 of
`arXiv:2410.12094` for Type I Laurent multiple orthogonal vectors `ξ_n` and reversals `ξ_n^\sharp`
at even multi-indices `n = 2 • ℓ`: `maxHalfIndex`, `IsLaurentTypeIHermitePadeEven`,
`IsTypeIHermitePadeEven`, `typeISecondKindPoly`, `evalLaurent_typeISecondKindPoly`,
`laurentTypeIHermitePadeEven_iff`, `isTypeIHermitePadeEven_even_iff`,
`existsUnique_normalized_laurentTypeIHermitePadeEven_iff_isPhiNormal` (with Angelesco/AT
corollaries and `cor_HPvsMLOPUCtypeI_zero_counterexample`), `IsLaurentReversedTypeIHermitePadeEven`,
`reversedTypeISecondKindPoly`, and `laurentReversedTypeIHermitePadeEven_iff`.
-/

@[expose] public section
noncomputable section

open Asymptotics Bornology Complex Filter Finset LaurentPolynomial MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Maximum Half-Index and Type I Hermite–Padé Problem -/

/-- Maximum component `L = max_j ℓ_j` of a half-index `ℓ : Fin r → ℕ` (`0` when `r = 0`). -/
def maxHalfIndex {r : ℕ} (ℓ : Fin r → ℕ) : ℕ := Finset.univ.sup ℓ
theorem maxHalfIndex_def {r : ℕ} (ℓ : Fin r → ℕ) : maxHalfIndex ℓ = Finset.univ.sup ℓ := rfl
/-- Every component `ℓ j` is bounded above by `maxHalfIndex ℓ`. -/
theorem le_maxHalfIndex {r : ℕ} (ℓ : Fin r → ℕ) (j : Fin r) : ℓ j ≤ maxHalfIndex ℓ :=
  Finset.le_sup (f := ℓ) (Finset.mem_univ j)
/-- `maxHalfIndex ℓ` is bounded above by `multiIndexNorm ℓ`. -/
theorem maxHalfIndex_le_multiIndexNorm {r : ℕ} (ℓ : Fin r → ℕ) :
    maxHalfIndex ℓ ≤ multiIndexNorm ℓ := Finset.sup_le fun j _ ↦ le_multiIndexNorm ℓ j
@[simp, grind =] theorem maxHalfIndex_zero {r : ℕ} : maxHalfIndex (0 : Fin r → ℕ) = 0 := by
  simp [maxHalfIndex]
/-- Two-point Type I Hermite–Padé problem on `LaurentPolynomial ℂ` for `n = 2 • ℓ`. -/
def IsLaurentTypeIHermitePadeEven {r : ℕ} (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ)
    (ξ : Fin r → LaurentPolynomial ℂ) (υ : LaurentPolynomial ℂ) : Prop :=
  (∀ j, MemLaurentSpan (-(ℓ j : ℤ)) ((ℓ j : ℤ) - 1) (ξ j)) ∧
    MemLaurentSpan (-(maxHalfIndex ℓ : ℤ)) ((maxHalfIndex ℓ : ℤ) - 1) υ ∧
    ((fun z ↦ (∑ j, evalLaurent (ξ j) z * (μ j).herglotzTransform z) + evalLaurent υ z)
      =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (multiIndexNorm ℓ : ℤ)) ∧
    ((fun z ↦ (∑ j, evalLaurent (ξ j) z * (μ j).herglotzTransform z) + evalLaurent υ z)
      =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ)))
theorem isLaurentTypeIHermitePadeEven_def {r : ℕ} (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ)
    (ξ : Fin r → LaurentPolynomial ℂ) (υ : LaurentPolynomial ℂ) :
    IsLaurentTypeIHermitePadeEven μ ℓ ξ υ ↔
      (∀ j, MemLaurentSpan (-(ℓ j : ℤ)) ((ℓ j : ℤ) - 1) (ξ j)) ∧
        MemLaurentSpan (-(maxHalfIndex ℓ : ℤ)) ((maxHalfIndex ℓ : ℤ) - 1) υ ∧
        ((fun z ↦ (∑ j, evalLaurent (ξ j) z * (μ j).herglotzTransform z) + evalLaurent υ z)
          =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (multiIndexNorm ℓ : ℤ)) ∧
        ((fun z ↦ (∑ j, evalLaurent (ξ j) z * (μ j).herglotzTransform z) + evalLaurent υ z)
          =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ))) := Iff.rfl
@[simp, grind =] theorem isLaurentTypeIHermitePadeEven_zero_iff {r : ℕ}
    (μ : Fin r → Measure Circle) (ξ : Fin r → LaurentPolynomial ℂ) (υ : LaurentPolynomial ℂ) :
    IsLaurentTypeIHermitePadeEven μ 0 ξ υ ↔ ξ = 0 ∧ υ = 0 := by
  refine ⟨fun ⟨hξ, hυ, _, _⟩ ↦ ⟨funext fun j ↦ eq_zero_of_memLaurentSpan_of_lt (by simp) (hξ j),
    eq_zero_of_memLaurentSpan_of_lt (by simp) hυ⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  subst h1 h2; exact ⟨fun _ ↦ memLaurentSpan_zero _ _, memLaurentSpan_zero _ _,
    isBigO_iff.2 ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩,
    isBigO_iff.2 ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩⟩
/-- Closure of `IsLaurentTypeIHermitePadeEven μ ℓ` under addition. -/
theorem IsLaurentTypeIHermitePadeEven.add {r : ℕ} {μ : Fin r → Measure Circle} {ℓ : Fin r → ℕ}
    {ξ₁ ξ₂ : Fin r → LaurentPolynomial ℂ} {υ₁ υ₂ : LaurentPolynomial ℂ}
    (h₁ : IsLaurentTypeIHermitePadeEven μ ℓ ξ₁ υ₁) (h₂ : IsLaurentTypeIHermitePadeEven μ ℓ ξ₂ υ₂) :
    IsLaurentTypeIHermitePadeEven μ ℓ (ξ₁ + ξ₂) (υ₁ + υ₂) :=
  ⟨fun j ↦ memLaurentSpan_add (h₁.1 j) (h₂.1 j), memLaurentSpan_add h₁.2.1 h₂.2.1,
    (h₁.2.2.1.add h₂.2.2.1).congr_left fun _ ↦ by
      simp only [Pi.add_apply, evalLaurent_add, add_mul, Finset.sum_add_distrib]; ring,
    (h₁.2.2.2.add h₂.2.2.2).congr_left fun _ ↦ by
      simp only [Pi.add_apply, evalLaurent_add, add_mul, Finset.sum_add_distrib]; ring⟩
/-- Closure of `IsLaurentTypeIHermitePadeEven μ ℓ` under scalar multiplication. -/
theorem IsLaurentTypeIHermitePadeEven.smul {r : ℕ} {μ : Fin r → Measure Circle} {ℓ : Fin r → ℕ}
    {ξ : Fin r → LaurentPolynomial ℂ} {υ : LaurentPolynomial ℂ}
    (h : IsLaurentTypeIHermitePadeEven μ ℓ ξ υ) (c : ℂ) :
    IsLaurentTypeIHermitePadeEven μ ℓ (c • ξ) (c • υ) :=
  ⟨fun j ↦ memLaurentSpan_smul c (h.1 j), memLaurentSpan_smul c h.2.1,
    (h.2.2.1.const_mul_left c).congr_left fun _ ↦ by
      simp only [Pi.smul_apply, evalLaurent_smul, mul_assoc, ← Finset.mul_sum]; ring,
    (h.2.2.2.const_mul_left c).congr_left fun _ ↦ by
      simp only [Pi.smul_apply, evalLaurent_smul, mul_assoc, ← Finset.mul_sum]; ring⟩
/-- Function-level two-point Type I Hermite–Padé predicate for an even multi-index `n`. -/
def IsTypeIHermitePadeEven (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξ : Fin r → ℂ → ℂ) (υ : ℂ → ℂ) : Prop :=
  (∀ j, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c) ∧
    (∃ d : Fin (2 * maxHalfIndex (fun j ↦ n j / 2)) → ℂ,
      υ = halfSpanEval t₀ (-2 * (maxHalfIndex (fun j ↦ n j / 2) : ℤ)) d) ∧
    ((fun z ↦ (∑ j, ξ j z * (μ j).herglotzTransform z) + υ z)
      =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z (multiIndexNorm n : ℤ)) ∧
    ((fun z ↦ (∑ j, ξ j z * (μ j).herglotzTransform z) + υ z)
      =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z (-(multiIndexNorm n : ℤ)))
theorem isTypeIHermitePadeEven_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (ξ : Fin r → ℂ → ℂ) (υ : ℂ → ℂ) :
    IsTypeIHermitePadeEven t₀ μ n ξ υ ↔
      (∀ j, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c) ∧
        (∃ d : Fin (2 * maxHalfIndex (fun j ↦ n j / 2)) → ℂ,
          υ = halfSpanEval t₀ (-2 * (maxHalfIndex (fun j ↦ n j / 2) : ℤ)) d) ∧
        ((fun z ↦ (∑ j, ξ j z * (μ j).herglotzTransform z) + υ z)
          =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow t₀ z (multiIndexNorm n : ℤ)) ∧
        ((fun z ↦ (∑ j, ξ j z * (μ j).herglotzTransform z) + υ z)
          =O[Bornology.cobounded ℂ] fun z ↦ halfPow t₀ z (-(multiIndexNorm n : ℤ))) := Iff.rfl
private lemma exists_halfSpanEval_two_mul_iff (t₀ : ℝ) (k : ℕ) (shift : ℤ) (f : ℂ → ℂ) :
    (∃ c : Fin (2 * k) → ℂ, f = halfSpanEval t₀ (-2 * (k : ℤ) + 2 * shift) c) ↔
      ∃ p : LaurentPolynomial ℂ,
        MemLaurentSpan (-(k : ℤ) + shift) ((k : ℤ) - 1 + shift) p ∧ evalLaurent p = f := by
  rw [show -2 * (k : ℤ) + 2 * shift = 2 * (-(k : ℤ) + shift) by ring,
    ← exists_evalLaurent_memLaurentSpan_iff,
    show (-(k : ℤ) + shift) + ((2 * k : ℕ) : ℤ) - 1 = (k : ℤ) - 1 + shift by omega]
private lemma evalLaurent_mem_two_mul_iff (t₀ : ℝ) (k : ℕ) (shift : ℤ) (p : LaurentPolynomial ℂ) :
    (∃ c : Fin (2 * k) → ℂ, evalLaurent p = halfSpanEval t₀ (-2 * (k : ℤ) + 2 * shift) c) ↔
      MemLaurentSpan (-(k : ℤ) + shift) ((k : ℤ) - 1 + shift) p := by
  rw [exists_halfSpanEval_two_mul_iff]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ evalLaurent_injective heq ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
/-- `IsTypeIHermitePadeEven t₀ μ (2 * ℓ)` on evaluations is `IsLaurentTypeIHermitePadeEven μ ℓ`. -/
@[simp] theorem isLaurentTypeIHermitePadeEven_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (ℓ : Fin r → ℕ) (ξ : Fin r → LaurentPolynomial ℂ) (υ : LaurentPolynomial ℂ) :
    IsTypeIHermitePadeEven t₀ μ (2 * ℓ) (fun j ↦ evalLaurent (ξ j)) (evalLaurent υ) ↔
      IsLaurentTypeIHermitePadeEven μ ℓ ξ υ := by
  rw [show (2 * ℓ : Fin r → ℕ) = 2 • ℓ by simp]
  have hdiv : (fun j : Fin r ↦ ((2 • ℓ) j) / 2) = ℓ := funext fun j ↦ by simp [Pi.smul_apply]
  have hp : (fun z ↦ halfPow t₀ z (multiIndexNorm (2 • ℓ) : ℤ)) =
      fun z ↦ z ^ (multiIndexNorm ℓ : ℤ) :=
    funext fun _ ↦ by rw [multiIndexNorm_smul, Nat.cast_mul, Nat.cast_ofNat, halfPow_two_mul]
  have hn : (fun z ↦ halfPow t₀ z (-(multiIndexNorm (2 • ℓ) : ℤ))) =
      fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ)) := funext fun _ ↦ by
    rw [show -(multiIndexNorm (2 • ℓ) : ℤ) = 2 * -(multiIndexNorm ℓ : ℤ) by
      rw [multiIndexNorm_smul]; push_cast; ring, halfPow_two_mul]
  rw [IsTypeIHermitePadeEven, IsLaurentTypeIHermitePadeEven, hdiv, hp, hn]
  refine and_congr (forall_congr' fun j ↦ ?_) (and_congr ?_ Iff.rfl)
  · rw [show (2 • ℓ) j = 2 * ℓ j by simp [Pi.smul_apply],
      show -(((2 * ℓ j : ℕ) : ℤ)) = -2 * (ℓ j : ℤ) + 2 * 0 by push_cast; ring,
      evalLaurent_mem_two_mul_iff]; simp
  · rw [show (-2 * (maxHalfIndex ℓ : ℤ) : ℤ) = -2 * (maxHalfIndex ℓ : ℤ) + 2 * 0 by ring,
      evalLaurent_mem_two_mul_iff]; simp

/-! ### Section 2: Second-Kind Polynomial `υ_n` and Equivalence with Type I Orthogonality -/

private lemma coeff_eq_zero_of_evalLaurent_isBigO_nhdsNE_zero {p : LaurentPolynomial ℂ} {K : ℤ}
    (hO : evalLaurent p =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ K) {k : ℤ} (hk : k < K) : p.coeff k = 0 := by
  set N : ℕ := max k.natAbs (p.coeff.support.sup Int.natAbs)
  have hkN : k.natAbs ≤ N := le_max_left _ _
  have hmem : MemLaurentSpan (-(N : ℤ)) (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1) p := fun m hm ↦ by
    have : m.natAbs ≤ N := (Finset.le_sup hm).trans (le_max_right _ _); omega
  have heval := evalLaurent_ofHalfSpanCoeff 0 (-(N : ℤ))
    (fun s : Fin (2 * N + 1) ↦ p.coeff (-(N : ℤ) + (s : ℤ)))
  rw [ofHalfSpanCoeff_coeff_eq hmem] at heval
  have hO' : halfSpanEval 0 (2 * -(N : ℤ)) (fun s : Fin (2 * N + 1) ↦ p.coeff (-(N : ℤ) + (s : ℤ)))
      =O[𝓝[≠] (0 : ℂ)] fun z ↦ halfPow 0 z (2 * K) := by
    simpa only [← heval, halfPow_two_mul] using hO
  let s : Fin (2 * N + 1) := ⟨(k + (N : ℤ)).toNat, by omega⟩
  have hs : -(N : ℤ) + (s : ℤ) = k := by change -(N : ℤ) + ((k + (N : ℤ)).toNat : ℤ) = k; omega
  simpa only [hs] using coeff_eq_zero_of_halfSpanEval_isBigO_zero hO' s (by omega)
private lemma coeff_eq_zero_of_evalLaurent_isBigO_cobounded {p : LaurentPolynomial ℂ} {K : ℤ}
    (hO : evalLaurent p =O[Bornology.cobounded ℂ] fun z ↦ z ^ K) {k : ℤ} (hk : K < k) :
    p.coeff k = 0 := by
  have hO0 : evalLaurent (laurentSharp p) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (-K) := by
    rw [← sharp_evalLaurent]; simpa only [halfPow_two_mul 0] using
      (isBigO_sharp_nhdsNE_zero_iff 0 (evalLaurent p) (2 * -K)).2
        (by simpa only [mul_neg, neg_neg, halfPow_two_mul 0] using hO)
  have h0 := coeff_eq_zero_of_evalLaurent_isBigO_nhdsNE_zero hO0 (k := -k) (by omega)
  rwa [coeff_laurentSharp, neg_neg, map_eq_zero] at h0
private lemma eq_of_evalLaurent_eq_of_one_lt_norm {p q : LaurentPolynomial ℂ}
    (h : ∀ z : ℂ, 1 < ‖z‖ → evalLaurent p z = evalLaurent q z) : p = q := by
  apply sub_eq_zero.1; ext k; refine coeff_eq_zero_of_evalLaurent_isBigO_cobounded (K := k - 1)
    (isBigO_iff.2 ⟨0, ?_⟩) (by omega)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 2] with z hz
  rw [evalLaurent_sub, h z (by linarith), sub_self, norm_zero, zero_mul]
private lemma eventually_off_circle :
    (∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 ∧ ‖z‖ ≠ 1) ∧ ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 ∧ ‖z‖ ≠ 1 :=
  ⟨by filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one), self_mem_nhdsWithin]
      with z hzb hz0 using ⟨hz0, (by simpa using hzb : ‖z‖ < 1).ne⟩,
   (eventually_cobounded_le_norm (E := ℂ) 2).mono fun _ hz ↦
    ⟨norm_pos_iff.1 (by linarith), by linarith⟩⟩
/-- Algebraic Type I second-kind Laurent polynomial associated with `μ` and `ξ`. -/
def typeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle)
    (ξ : Fin r → LaurentPolynomial ℂ) : LaurentPolynomial ℂ :=
  ∑ j, caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) (ξ j)
theorem typeISecondKindPoly_def {r : ℕ} (μ : Fin r → Measure Circle)
    (ξ : Fin r → LaurentPolynomial ℂ) :
    typeISecondKindPoly μ ξ = ∑ j, caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) (ξ j) := rfl
@[simp, grind =] theorem typeISecondKindPoly_zero {r : ℕ} (μ : Fin r → Measure Circle) :
    typeISecondKindPoly μ (0 : Fin r → LaurentPolynomial ℂ) = 0 := by simp [typeISecondKindPoly]
/-- Support bound `typeISecondKindPoly μ ξ ∈ [-L, L - 1]` for `L = maxHalfIndex ℓ`. -/
theorem memLaurentSpan_typeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle) {ℓ : Fin r → ℕ}
    {ξ : Fin r → LaurentPolynomial ℂ}
    (hξ : ∀ j, MemLaurentSpan (-(ℓ j : ℤ)) ((ℓ j : ℤ) - 1) (ξ j)) :
    MemLaurentSpan (-(maxHalfIndex ℓ : ℤ)) ((maxHalfIndex ℓ : ℤ) - 1) (typeISecondKindPoly μ ξ) :=
  memLaurentSpan_finsetSum Finset.univ fun j _ ↦
    memLaurentSpan_caratheodoryDivDiffPoly_typeI (μ j) (fun _ ↦ 1) (le_maxHalfIndex ℓ j) (hξ j)
/-- Off-circle Carathéodory divided-difference integral formula for `typeISecondKindPoly`. -/
theorem evalLaurent_typeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ξ : Fin r → LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0)
    (hzw : ‖z‖ ≠ 1) : evalLaurent (typeISecondKindPoly μ ξ) z = ∑ j, ∫ w : Circle,
      ((w : ℂ) + z) / ((w : ℂ) - z) * (evalLaurent (ξ j) (w : ℂ) - evalLaurent (ξ j) z) ∂(μ j) := by
  rw [typeISecondKindPoly_def, evalLaurent_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [mul_one] using
      evalLaurent_caratheodoryDivDiffPoly (integrable_const (1 : ℂ)) (ξ j) hz0 hzw
/-- Scalar homogeneity of `typeISecondKindPoly` for finite Borel measures on `Circle`. -/
theorem typeISecondKindPoly_smul {r : ℕ} (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)]
    (c : ℂ) (ξ : Fin r → LaurentPolynomial ℂ) :
    typeISecondKindPoly μ (c • ξ) = c • typeISecondKindPoly μ ξ := by
  refine eq_of_evalLaurent_eq_of_one_lt_norm fun z hz ↦ ?_
  have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
  rw [evalLaurent_smul, evalLaurent_typeISecondKindPoly μ _ hz0 hz.ne',
    evalLaurent_typeISecondKindPoly μ _ hz0 hz.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only [Pi.smul_apply]; rw [evalLaurent_smul, evalLaurent_smul]; ring)
private lemma remainder_eq_weightedHerglotz_add_sub {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ξ : Fin r → LaurentPolynomial ℂ) (υ : LaurentPolynomial ℂ)
    {z : ℂ} (hz : z ≠ 0 ∧ ‖z‖ ≠ 1) :
    (∑ j, evalLaurent (ξ j) z * (μ j).herglotzTransform z) + evalLaurent υ z =
      (∑ j, weightedHerglotz (μ j) (fun w ↦ evalLaurent (ξ j) (w : ℂ)) z) +
        evalLaurent (υ - typeISecondKindPoly μ ξ) z := by
  rw [evalLaurent_sub, typeISecondKindPoly_def, evalLaurent_finsetSum]
  have hterm (j : Fin r) : evalLaurent (caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) (ξ j)) z =
      weightedHerglotz (μ j) (fun w ↦ evalLaurent (ξ j) (w : ℂ)) z -
        evalLaurent (ξ j) z * (μ j).herglotzTransform z := by
    simpa only [mul_one, weightedHerglotz_one] using
      evalLaurent_caratheodoryDivDiffPoly_eq_sub (integrable_const (1 : ℂ)) (ξ j) hz.1 hz.2
  simp_rw [hterm, Finset.sum_sub_distrib]; ring
private def momSum {r : ℕ} (μ : Fin r → Measure Circle) (ξ : Fin r → LaurentPolynomial ℂ)
    (k : ℤ) : ℂ := ∑ j, ∫ w : Circle, evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (-k) ∂(μ j)
private def truncZero {r : ℕ} (μ : Fin r → Measure Circle) (ξ : Fin r → LaurentPolynomial ℂ)
    (N : ℕ) : LaurentPolynomial ℂ :=
  C (momSum μ ξ 0) + ∑ m ∈ range N, C (2 * momSum μ ξ ((m : ℤ) + 1)) * T ((m : ℤ) + 1)
private def truncInf {r : ℕ} (μ : Fin r → Measure Circle) (ξ : Fin r → LaurentPolynomial ℂ)
    (N : ℕ) : LaurentPolynomial ℂ :=
  -C (momSum μ ξ 0) - ∑ m ∈ range N, C (2 * momSum μ ξ (-((m : ℤ) + 1))) * T (-((m : ℤ) + 1))
private lemma sum_weightedHerglotz_sub_truncZero_isBigO {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ξ : Fin r → LaurentPolynomial ℂ) (N : ℕ) :
    (fun z ↦ (∑ j, weightedHerglotz (μ j) (fun w ↦ evalLaurent (ξ j) (w : ℂ)) z) -
      evalLaurent (truncZero μ ξ N) z) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ ((N : ℤ) + 1) := by
  refine (IsBigO.sum (s := Finset.univ) fun j _ ↦ weightedHerglotz_sub_sum_isBigO_nhdsNE_zero
    (integrable_evalLaurent_circle (ξ j) (μ j)) N).congr' (Filter.Eventually.of_forall fun z ↦ ?_)
    (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [← Nat.cast_add_one, zpow_natCast])
  rw [Finset.sum_apply]; dsimp only [truncZero, momSum]
  simp only [neg_zero, zpow_zero, mul_one, evalLaurent_add, evalLaurent_C, evalLaurent_finsetSum,
    evalLaurent_C_mul_T, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := range N), Finset.mul_sum]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_mul, ← Nat.cast_add_one, zpow_natCast, mul_assoc]
private lemma sum_weightedHerglotz_sub_truncInf_isBigO {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ξ : Fin r → LaurentPolynomial ℂ) (N : ℕ) :
    (fun z ↦ (∑ j, weightedHerglotz (μ j) (fun w ↦ evalLaurent (ξ j) (w : ℂ)) z) -
      evalLaurent (truncInf μ ξ N) z) =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-((N : ℤ) + 1)) := by
  refine (IsBigO.sum (s := Finset.univ) fun j _ ↦ weightedHerglotz_sub_sum_isBigO_cobounded
    (integrable_evalLaurent_circle (ξ j) (μ j)) N).congr'
    (Filter.Eventually.of_forall fun z ↦ ?_) EventuallyEq.rfl
  rw [Finset.sum_apply]; dsimp only [truncInf, momSum]
  simp only [neg_zero, zpow_zero, mul_one, neg_neg, evalLaurent_sub, evalLaurent_neg,
    evalLaurent_C, evalLaurent_finsetSum, evalLaurent_C_mul_T, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := range N), Finset.mul_sum]
  congr 1; rw [sub_eq_add_neg, sub_eq_add_neg]; congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, mul_assoc]
private lemma coeff_sum_pos (N : ℕ) (g : ℤ → ℂ) (k : ℤ) :
    (∑ m ∈ range N, C (g ((m : ℤ) + 1)) * T ((m : ℤ) + 1)).coeff k =
      if 1 ≤ k ∧ k ≤ (N : ℤ) then g k else 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; split_ifs with hk
  · rw [Finset.sum_eq_single (k - 1).toNat]
    · rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        show (((k - 1).toNat : ℤ) + 1) = k by omega, Finsupp.single_eq_same]
    · intro m _ _; rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne' (by omega : ((m : ℤ) + 1) ≠ k)]
    · exact fun hnot ↦ (hnot (Finset.mem_range.2 (by omega))).elim
  · refine Finset.sum_eq_zero fun m hm ↦ ?_; have := Finset.mem_range.1 hm
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne' (by omega : ((m : ℤ) + 1) ≠ k)]
private lemma coeff_sum_neg (N : ℕ) (g : ℤ → ℂ) (k : ℤ) :
    (∑ m ∈ range N, C (g (-((m : ℤ) + 1))) * T (-((m : ℤ) + 1))).coeff k =
      if -(N : ℤ) ≤ k ∧ k ≤ -1 then g k else 0 := by
  have h := congrArg (starRingEnd ℂ) (coeff_sum_pos N (fun t ↦ starRingEnd ℂ (g (-t))) (-k))
  rw [← coeff_laurentSharp, map_sum] at h
  simp only [map_mul, laurentSharp_C, laurentSharp_T, Complex.conj_conj] at h
  rw [h]; split_ifs <;> first | omega | simp
/-- Forward direction of the even-index Type I Hermite–Padé theorem. -/
theorem isLaurentTypeIHermitePadeEven_forward {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ} {ξ : Fin r → LaurentPolynomial ℂ}
    {υ : LaurentPolynomial ℂ} (h : IsLaurentTypeIHermitePadeEven μ ℓ ξ υ) :
    (∀ k : ℤ, -(multiIndexNorm ℓ : ℤ) + 1 ≤ k → k ≤ (multiIndexNorm ℓ : ℤ) - 1 →
      ∑ j, ∫ w : Circle, evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (-k) ∂(μ j) = 0) ∧
      υ = typeISecondKindPoly μ ξ := by
  rcases h with ⟨hξ, hυ, hO0, hOinf⟩; set M : ℕ := multiIndexNorm ℓ
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · obtain rfl := multiIndexNorm_eq_zero_iff.1 hM0
    refine ⟨fun k hk1 hk2 ↦ by simp at hk1 hk2; omega, ?_⟩
    rw [show ξ = 0 from funext fun j ↦ eq_zero_of_memLaurentSpan_of_lt (by simp) (hξ j),
      eq_zero_of_memLaurentSpan_of_lt (by simp) hυ, typeISecondKindPoly_zero]
  · set q := υ - typeISecondKindPoly μ ξ
    have hM_exp : (((M - 1 : ℕ) : ℤ) + 1) = (M : ℤ) := by omega
    have hP₀_O : evalLaurent (q + truncZero μ ξ (M - 1)) =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (M : ℤ) := by
      have ht := sum_weightedHerglotz_sub_truncZero_isBigO μ ξ (M - 1); rw [hM_exp] at ht
      exact ((hO0.congr' (eventually_off_circle.1.mono fun _ ↦
        remainder_eq_weightedHerglotz_add_sub μ ξ υ) EventuallyEq.rfl).sub ht).congr_left
          fun _ ↦ by rw [evalLaurent_add]; ring
    have hPinf_O : evalLaurent (q + truncInf μ ξ (M - 1))
        =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(M : ℤ)) := by
      have ht := sum_weightedHerglotz_sub_truncInf_isBigO μ ξ (M - 1); rw [hM_exp] at ht
      exact ((hOinf.congr' (eventually_off_circle.2.mono fun _ ↦
        remainder_eq_weightedHerglotz_add_sub μ ξ υ) EventuallyEq.rfl).sub ht).congr_left
          fun _ ↦ by rw [evalLaurent_add]; ring
    have hc₀ (k : ℤ) : (q + truncZero μ ξ (M - 1)).coeff k = q.coeff k +
        ((if k = 0 then momSum μ ξ 0 else 0) +
          if 1 ≤ k ∧ k ≤ ((M - 1 : ℕ) : ℤ) then 2 * momSum μ ξ k else 0) := by
      simp only [truncZero, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, C_apply,
        coeff_sum_pos (M - 1) fun t ↦ 2 * momSum μ ξ t]
    have hc_inf (k : ℤ) : (q + truncInf μ ξ (M - 1)).coeff k = q.coeff k +
        (-(if k = 0 then momSum μ ξ 0 else 0) -
          if -(((M - 1 : ℕ) : ℤ)) ≤ k ∧ k ≤ -1 then 2 * momSum μ ξ k else 0) := by
      simp only [truncInf, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_neg, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_neg,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, C_apply,
        coeff_sum_neg (M - 1) fun t ↦ 2 * momSum μ ξ t]
    have hP₀_c (k) := coeff_eq_zero_of_evalLaurent_isBigO_nhdsNE_zero hP₀_O (k := k)
    have hPinf_c (k) := coeff_eq_zero_of_evalLaurent_isBigO_cobounded hPinf_O (k := k)
    have hboth (k : ℤ) : q.coeff k = 0 ∧ (-(M : ℤ) < k → k < (M : ℤ) → momSum μ ξ k = 0) := by
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · have h0 := hP₀_c k (by omega); rw [hc₀] at h0
        have hq : q.coeff k = 0 := by split_ifs at h0 <;> first | omega | simpa using h0
        refine ⟨hq, fun hk1 _ ↦ ?_⟩; have hinf := hPinf_c k hk1; rw [hc_inf, hq] at hinf
        split_ifs at hinf <;> try omega
        exact (mul_eq_zero.1
          (by linear_combination -hinf : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
      · have h0 := hP₀_c 0 (by omega); have hinf := hPinf_c 0 (by omega)
        rw [hc₀] at h0; rw [hc_inf] at hinf; split_ifs at h0 hinf <;> try omega
        have hq : q.coeff 0 = 0 := (mul_eq_zero.1
          (by linear_combination h0 + hinf : (2 : ℂ) * q.coeff 0 = 0)).resolve_left two_ne_zero
        exact ⟨hq, fun _ _ ↦ by simpa [hq] using h0⟩
      · have hinf := hPinf_c k (by omega); rw [hc_inf] at hinf
        have hq : q.coeff k = 0 := by split_ifs at hinf <;> first | omega | simpa using hinf
        refine ⟨hq, fun _ hk2 ↦ ?_⟩; have h0 := hP₀_c k hk2; rw [hc₀, hq] at h0
        split_ifs at h0 <;> try omega
        exact (mul_eq_zero.1 (by linear_combination h0 : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
    exact ⟨fun k hk1 hk2 ↦ (hboth k).2 (by omega) (by omega),
      sub_eq_zero.1 (by ext k; exact (hboth k).1)⟩
/-- Converse direction of the even-index Type I Hermite–Padé theorem. -/
theorem isLaurentTypeIHermitePadeEven_of_orthog {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ} {ξ : Fin r → LaurentPolynomial ℂ}
    (hξ : ∀ j, MemLaurentSpan (-(ℓ j : ℤ)) ((ℓ j : ℤ) - 1) (ξ j))
    (horth : ∀ k : ℤ, -(multiIndexNorm ℓ : ℤ) + 1 ≤ k → k ≤ (multiIndexNorm ℓ : ℤ) - 1 →
      ∑ j, ∫ w : Circle, evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (-k) ∂(μ j) = 0) :
    IsLaurentTypeIHermitePadeEven μ ℓ ξ (typeISecondKindPoly μ ξ) := by
  set M : ℕ := multiIndexNorm ℓ; rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · obtain rfl := multiIndexNorm_eq_zero_iff.1 hM0
    rw [show ξ = 0 from funext fun j ↦ eq_zero_of_memLaurentSpan_of_lt (by simp) (hξ j),
      typeISecondKindPoly_zero]
    exact (isLaurentTypeIHermitePadeEven_zero_iff μ 0 0).2 ⟨rfl, rfl⟩
  · have hm : ∀ k, -(M : ℤ) + 1 ≤ k → k ≤ (M : ℤ) - 1 → momSum μ ξ k = 0 := horth
    have ht0 : truncZero μ ξ (M - 1) = 0 := by
      rw [truncZero, hm 0 (by omega) (by omega), map_zero, zero_add]
      exact Finset.sum_eq_zero fun m hm' ↦ by
        have := mem_range.1 hm'; rw [hm _ (by omega) (by omega), mul_zero, map_zero, zero_mul]
    have hti : truncInf μ ξ (M - 1) = 0 := by
      rw [truncInf, hm 0 (by omega) (by omega), map_zero, neg_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun m hm' ↦ by
        have := mem_range.1 hm'; rw [hm _ (by omega) (by omega), mul_zero, map_zero, zero_mul]
    refine ⟨hξ, memLaurentSpan_typeISecondKindPoly μ hξ, ?_, ?_⟩
    · have ht := sum_weightedHerglotz_sub_truncZero_isBigO μ ξ (M - 1)
      rw [ht0, show (((M - 1 : ℕ) : ℤ) + 1) = (M : ℤ) by omega] at ht
      exact ht.congr' (eventually_off_circle.1.mono fun _ hz ↦ by
        dsimp only; rw [remainder_eq_weightedHerglotz_add_sub μ ξ _ hz]; simp) EventuallyEq.rfl
    · have ht := sum_weightedHerglotz_sub_truncInf_isBigO μ ξ (M - 1)
      rw [hti, show -((((M - 1 : ℕ) : ℤ) + 1)) = -(M : ℤ) by omega] at ht
      exact ht.congr' (eventually_off_circle.2.mono fun _ hz ↦ by
        dsimp only; rw [remainder_eq_weightedHerglotz_add_sub μ ξ _ hz]; simp) EventuallyEq.rfl
/-- Complete equivalence for the even-index Type I Hermite–Padé problem on `LaurentPolynomial`. -/
theorem laurentTypeIHermitePadeEven_iff {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) (ξ : Fin r → LaurentPolynomial ℂ)
    (υ : LaurentPolynomial ℂ) :
    IsLaurentTypeIHermitePadeEven μ ℓ ξ υ ↔
      (∀ j, MemLaurentSpan (-(ℓ j : ℤ)) ((ℓ j : ℤ) - 1) (ξ j)) ∧
        (∀ k : ℤ, -(multiIndexNorm ℓ : ℤ) + 1 ≤ k → k ≤ (multiIndexNorm ℓ : ℤ) - 1 →
          ∑ j, ∫ w : Circle, evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (-k) ∂(μ j) = 0) ∧
        υ = typeISecondKindPoly μ ξ :=
  ⟨fun h ↦ ⟨h.1, isLaurentTypeIHermitePadeEven_forward μ h⟩,
    fun ⟨hξ, horth, hυ⟩ ↦ hυ ▸ isLaurentTypeIHermitePadeEven_of_orthog μ hξ horth⟩
private lemma halfSpanEval_cast (t₀ : ℝ) {s₁ s₂ : ℤ} (hs : s₁ = s₂) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (c : Fin d₂ → ℂ) : halfSpanEval t₀ s₂ c = halfSpanEval t₀ s₁ (fun s ↦ c (Fin.cast hd s)) := by
  subst hs; subst hd; rfl
private lemma exists_evalLaurent_of_even_span (t₀ : ℝ) {r : ℕ} {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) {ξ : Fin r → ℂ → ℂ}
    (h : ∀ j, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c) :
    ∃ ξP : Fin r → LaurentPolynomial ℂ,
      (∀ j, MemLaurentSpan (-((n j / 2 : ℕ) : ℤ)) (((n j / 2 : ℕ) : ℤ) - 1) (ξP j)) ∧
        ∀ j, ξ j = evalLaurent (ξP j) := by
  have hp (j : Fin r) : ∃ p : LaurentPolynomial ℂ,
      MemLaurentSpan (-((n j / 2 : ℕ) : ℤ)) (((n j / 2 : ℕ) : ℤ) - 1) p ∧ evalLaurent p = ξ j := by
    have hj : 2 * (n j / 2) = n j := by obtain ⟨m, hm⟩ := hn j; omega
    have hjZ : 2 * ((n j / 2 : ℕ) : ℤ) = (n j : ℤ) := by exact_mod_cast hj
    obtain ⟨c, hc⟩ := h j
    simpa using (exists_halfSpanEval_two_mul_iff t₀ (n j / 2) 0 (ξ j)).1
      ⟨fun s ↦ c (Fin.cast hj s), hc.trans (halfSpanEval_cast t₀ (by linarith) hj c)⟩
  choose ξP hmem heval using hp; exact ⟨ξP, hmem, fun j ↦ (heval j).symm⟩
/-- Function-level even-index Type I Hermite–Padé characterization for `∀ j, Even (n j)`. -/
theorem isTypeIHermitePadeEven_even_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn : ∀ j, Even (n j))
    (ξ : Fin r → ℂ → ℂ) (υ : ℂ → ℂ) :
    IsTypeIHermitePadeEven t₀ μ n ξ υ ↔
      ∃ ξP : Fin r → LaurentPolynomial ℂ,
        (∀ j, MemLaurentSpan (-((n j / 2 : ℕ) : ℤ)) (((n j / 2 : ℕ) : ℤ) - 1) (ξP j)) ∧
        (∀ j, ξ j = evalLaurent (ξP j)) ∧
        (∀ l : ℕ, 1 ≤ l → l + 1 ≤ multiIndexNorm n → ∑ j, ∫ w : Circle,
          ξ j (w : ℂ) * halfPow t₀ (w : ℂ) ((multiIndexNorm n : ℤ) - 2 * (l : ℤ)) ∂(μ j) = 0) ∧
        υ = evalLaurent (typeISecondKindPoly μ ξP) := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Fin r → ℕ, n = 2 • ℓ :=
    ⟨fun j ↦ n j / 2, funext fun j ↦ by obtain ⟨m, hm⟩ := hn j; simp [Pi.smul_apply, hm]; omega⟩
  have hdiv : (fun j : Fin r ↦ (2 • ℓ) j / 2) = ℓ := funext fun j ↦ by simp [Pi.smul_apply]
  have hmom (ξP : Fin r → LaurentPolynomial ℂ) (l : ℕ) :
      (∑ j, ∫ w : Circle, evalLaurent (ξP j) (w : ℂ) *
        halfPow t₀ (w : ℂ) ((multiIndexNorm (2 • ℓ) : ℤ) - 2 * (l : ℤ)) ∂(μ j)) =
      momSum μ ξP (-(multiIndexNorm ℓ : ℤ) + (l : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [show ((multiIndexNorm (2 • ℓ) : ℤ) - 2 * (l : ℤ)) =
        2 * -(-(multiIndexNorm ℓ : ℤ) + (l : ℤ)) by rw [multiIndexNorm_smul]; push_cast; ring,
        halfPow_two_mul])
  have h2 : (2 • ℓ : Fin r → ℕ) = 2 * ℓ := by simp
  constructor
  · intro h; obtain ⟨ξP, hξP_mem, hξP_eval⟩ := exists_evalLaurent_of_even_span t₀ hn h.1
    have hυ0 := h.2.1; rw [hdiv] at hυ0
    obtain ⟨υP, _, hυP_eval⟩ :=
      (exists_halfSpanEval_two_mul_iff t₀ (maxHalfIndex ℓ) 0 υ).1 (by simpa using hυ0)
    rw [funext hξP_eval, ← hυP_eval, h2, isLaurentTypeIHermitePadeEven_iff,
      laurentTypeIHermitePadeEven_iff] at h
    refine ⟨ξP, hξP_mem, hξP_eval, fun l hl1 hl2 ↦ ?_, by rw [← hυP_eval, h.2.2]⟩
    rw [multiIndexNorm_smul] at hl2; simp_rw [hξP_eval]
    exact (hmom ξP l).trans (h.2.1 _ (by omega) (by omega))
  · rintro ⟨ξP, hξP_mem, hξP_eval, horth, rfl⟩
    rw [funext hξP_eval, h2, isLaurentTypeIHermitePadeEven_iff, laurentTypeIHermitePadeEven_iff]
    refine ⟨fun j ↦ by simpa [hdiv] using hξP_mem j, fun k hk1 hk2 ↦ ?_, rfl⟩
    let l : ℕ := (k + (multiIndexNorm ℓ : ℤ)).toNat
    have h0 := horth l (by omega) (by rw [multiIndexNorm_smul]; omega)
    simp_rw [hξP_eval] at h0
    rwa [hmom ξP l, show -(multiIndexNorm ℓ : ℤ) + (l : ℤ) = k by omega] at h0

/-! ### Section 3: Normality Characterization, Special Systems, and `n = 0` Counterexample -/

private lemma normalized_isTypeIHermitePadeEven_iff_isTypeIVector (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn : ∀ j, Even (n j)) (ξ : Fin r → ℂ → ℂ) :
    ((∃ υ, IsTypeIHermitePadeEven t₀ μ n ξ υ) ∧
        ∑ j, ∫ w : Circle, ξ j (w : ℂ) * halfPow t₀ (w : ℂ) (multiIndexNorm n : ℤ) ∂(μ j) = 1) ↔
      IsTypeIVector t₀ μ n ξ := by
  refine ⟨fun ⟨⟨υ, hHP⟩, hnorm⟩ ↦ ⟨hHP.1,
    ((isTypeIHermitePadeEven_even_iff t₀ μ hn ξ υ).1 hHP).choose_spec.2.2.1, hnorm⟩,
    fun ⟨hspan, horth, hnorm⟩ ↦ ?_⟩
  obtain ⟨ξP, hξP_mem, hξP_eval⟩ := exists_evalLaurent_of_even_span t₀ hn hspan
  exact ⟨⟨evalLaurent (typeISecondKindPoly μ ξP),
    (isTypeIHermitePadeEven_even_iff t₀ μ hn ξ _).2 ⟨ξP, hξP_mem, hξP_eval, horth, rfl⟩⟩, hnorm⟩
/-- `IsTypeIVector t₀ μ (2 • ℓ)` on evaluations vs. normalized `IsLaurentTypeIHermitePadeEven`. -/
theorem isTypeIVector_evalLaurent_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) (ξ : Fin r → LaurentPolynomial ℂ) :
    IsTypeIVector t₀ μ (2 • ℓ) (fun j ↦ evalLaurent (ξ j)) ↔
      (∃ υ, IsLaurentTypeIHermitePadeEven μ ℓ ξ υ) ∧
        ∑ j, ∫ w : Circle,
          evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (multiIndexNorm ℓ : ℤ) ∂(μ j) = 1 := by
  have hn : ∀ j, Even ((2 • ℓ) j) := fun j ↦ ⟨ℓ j, by simp [Pi.smul_apply, two_mul]⟩
  have h2 : (2 • ℓ : Fin r → ℕ) = 2 * ℓ := by simp
  rw [← normalized_isTypeIHermitePadeEven_iff_isTypeIVector t₀ μ hn]
  refine and_congr ⟨fun ⟨υ, hHP⟩ ↦ ?_, fun ⟨υ, hHP⟩ ↦
    ⟨evalLaurent υ, h2 ▸ (isLaurentTypeIHermitePadeEven_iff t₀ μ ℓ ξ υ).2 hHP⟩⟩
    (Eq.congr_left (Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Filter.Eventually.of_forall
      fun _ ↦ by dsimp only; rw [multiIndexNorm_smul, Nat.cast_mul, Nat.cast_ofNat,
        halfPow_two_mul])))
  obtain ⟨ξP, _, _, _, rfl⟩ := (isTypeIHermitePadeEven_even_iff t₀ μ hn _ υ).1 hHP
  exact ⟨typeISecondKindPoly μ ξP, (isLaurentTypeIHermitePadeEven_iff t₀ μ ℓ ξ _).1 (h2 ▸ hHP)⟩
/-- Normalized `IsLaurentTypeIHermitePadeEven` uniqueness vs. `IsPhiNormal` (`ℓ ≠ 0`). -/
theorem existsUnique_normalized_laurentTypeIHermitePadeEven_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ} (hℓ0 : ℓ ≠ 0) :
    (∃! ξ : Fin r → LaurentPolynomial ℂ, (∃ υ, IsLaurentTypeIHermitePadeEven μ ℓ ξ υ) ∧
      ∑ j, ∫ w : Circle, evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (multiIndexNorm ℓ : ℤ) ∂(μ j) = 1) ↔
        IsPhiNormal t₀ μ (2 • ℓ) := by
  have hn0 : (2 • ℓ : Fin r → ℕ) ≠ 0 := fun h ↦
    hℓ0 (funext fun j ↦ by simpa [Pi.smul_apply] using congrFun h j)
  have hn_even : ∀ j, Even ((2 • ℓ) j) := fun j ↦ ⟨ℓ j, by simp [Pi.smul_apply, two_mul]⟩
  simp_rw [← isTypeIVector_evalLaurent_iff t₀ μ ℓ,
    isPhiNormal_iff_existsUnique_isTypeIVector t₀ μ hn0]
  refine ⟨fun ⟨ξ, hξ, huniq⟩ ↦ ⟨fun j ↦ evalLaurent (ξ j), hξ, fun ξF hξF ↦ ?_⟩,
    fun ⟨ξF, hξF, huniq⟩ ↦ ?_⟩
  · obtain ⟨ξP, _, hξP_eval⟩ := exists_evalLaurent_of_even_span t₀ hn_even hξF.1
    rw [funext hξP_eval, huniq ξP (by dsimp only; rwa [← funext hξP_eval])]
  · obtain ⟨ξP, _, hξP_eval⟩ := exists_evalLaurent_of_even_span t₀ hn_even hξF.1
    have hξP_vec : IsTypeIVector t₀ μ (2 • ℓ) fun j ↦ evalLaurent (ξP j) := by
      rwa [← funext hξP_eval]
    exact ⟨ξP, hξP_vec, fun ξ' hξ' ↦ funext fun j ↦ evalLaurent_injective
      (congrFun ((huniq _ hξ').trans (huniq _ hξP_vec).symm) j)⟩
/-- Under `IsPhiNormal`, every Type I Hermite–Padé solution is a scalar multiple of a unit one. -/
theorem laurentTypeIHermitePadeEven_eq_smul_of_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {ℓ : Fin r → ℕ}
    (hnorm : IsPhiNormal t₀ μ (2 • ℓ)) {ξ ξ' : Fin r → LaurentPolynomial ℂ}
    {υ υ' : LaurentPolynomial ℂ} (hHP : IsLaurentTypeIHermitePadeEven μ ℓ ξ υ)
    (hunit : ∑ j, ∫ w : Circle,
      evalLaurent (ξ j) (w : ℂ) * (w : ℂ) ^ (multiIndexNorm ℓ : ℤ) ∂(μ j) = 1)
    (hHP' : IsLaurentTypeIHermitePadeEven μ ℓ ξ' υ') :
    let c := ∑ j, ∫ w : Circle, evalLaurent (ξ' j) (w : ℂ) * (w : ℂ) ^ (multiIndexNorm ℓ : ℤ) ∂(μ j)
    ξ' = c • ξ ∧ υ' = c • υ := by
  intro c; let M : ℤ := (multiIndexNorm ℓ : ℤ)
  have hℓ0 : ℓ ≠ 0 := fun h ↦ by
    subst h; obtain ⟨rfl, _⟩ := (isLaurentTypeIHermitePadeEven_zero_iff _ _ _).1 hHP; simp at hunit
  let g (p : LaurentPolynomial ℂ) (w : Circle) : ℂ := evalLaurent p (w : ℂ) * (w : ℂ) ^ M
  have hint (p : LaurentPolynomial ℂ) (j : Fin r) : Integrable (g p) (μ j) :=
    (integrable_evalLaurent_circle (p * T M) (μ j)).congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [g]; rw [evalLaurent_mul _ _ (Circle.coe_ne_zero w), evalLaurent_T])
  have hlin (j : Fin r) : (∫ w, g (((1 - c) • ξ + ξ') j) w ∂(μ j)) =
      (1 - c) * (∫ w, g (ξ j) w ∂(μ j)) + ∫ w, g (ξ' j) w ∂(μ j) := by
    rw [← integral_const_mul, ← integral_add ((hint (ξ j) j).const_mul _) (hint (ξ' j) j)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [g, Pi.add_apply, Pi.smul_apply]; rw [evalLaurent_add, evalLaurent_smul]; ring)
  have hunit'' : ∑ j, ∫ w, g (((1 - c) • ξ + ξ') j) w ∂(μ j) = 1 := by
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [g, M]; rw [hunit]; ring
  obtain ⟨_, _, huniq⟩ :=
    (existsUnique_normalized_laurentTypeIHermitePadeEven_iff_isPhiNormal t₀ μ hℓ0).2 hnorm
  have heq := (huniq _ ⟨⟨_, (hHP.smul (1 - c)).add hHP'⟩, hunit''⟩).trans
    (huniq ξ ⟨⟨υ, hHP⟩, hunit⟩).symm
  have hξ' : ξ' = c • ξ := by
    rw [← add_sub_cancel_left ((1 - c) • ξ) ξ', heq, sub_smul, one_smul, sub_sub_cancel]
  exact ⟨hξ', by rw [(isLaurentTypeIHermitePadeEven_forward μ hHP').2,
    (isLaurentTypeIHermitePadeEven_forward μ hHP).2, hξ', typeISecondKindPoly_smul]⟩
/-- Function-level normalized `IsTypeIHermitePadeEven` uniqueness vs. `IsPhiNormal` (`n ≠ 0`). -/
theorem existsUnique_normalized_isTypeIHermitePadeEven_iff_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn_even : ∀ j, Even (n j)) (hn0 : n ≠ 0) :
    (∃! ξ : Fin r → ℂ → ℂ, (∃ υ, IsTypeIHermitePadeEven t₀ μ n ξ υ) ∧
      ∑ j, ∫ w : Circle, ξ j (w : ℂ) * halfPow t₀ (w : ℂ) (multiIndexNorm n : ℤ) ∂(μ j) = 1) ↔
      IsPhiNormal t₀ μ n := by
  simp_rw [normalized_isTypeIHermitePadeEven_iff_isTypeIVector t₀ μ hn_even,
    isPhiNormal_iff_existsUnique_isTypeIVector t₀ μ hn0]
/-- Unique normalized even-index Type I Hermite–Padé solution for an ordered Angelesco system. -/
theorem existsUnique_normalized_isTypeIHermitePadeEven_of_isOrderedAngelescoSystem {t₀ : ℝ}
    {r : ℕ} {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0)
    {n : Fin r → ℕ} (hn_even : ∀ j, Even (n j)) (hn0 : n ≠ 0) :
    ∃! ξ : Fin r → ℂ → ℂ, (∃ υ, IsTypeIHermitePadeEven t₀ μ n ξ υ) ∧
      ∑ j, ∫ w : Circle, ξ j (w : ℂ) * halfPow t₀ (w : ℂ) (multiIndexNorm n : ℤ) ∂(μ j) = 1 := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  exact (existsUnique_normalized_isTypeIHermitePadeEven_iff_isPhiNormal t₀ μ hn_even hn0).2
    (isPhiNormal_of_isOrderedAngelescoSystem hμ hno_atom n)
/-- Universal branch `t₀` for unique normalized Type I Hermite–Padé solutions (Angelesco). -/
theorem exists_branch_unique_normalized_isTypeIHermitePadeEven_of_isAngelescoSystem {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ) (hno_shared_atom :
      ∀ j k : Fin r, j ≠ k → ∀ z ∈ (μ j).support ∩ (μ k).support, μ k {z} = 0) :
    ∃ t₀ : ℝ, ∀ n : Fin r → ℕ, (∀ j, Even (n j)) → n ≠ 0 →
      ∃! ξ : Fin r → ℂ → ℂ, (∃ υ, IsTypeIHermitePadeEven t₀ μ n ξ υ) ∧
        ∑ j, ∫ w : Circle, ξ j (w : ℂ) * halfPow t₀ (w : ℂ) (multiIndexNorm n : ℤ) ∂(μ j) = 1 := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  obtain ⟨t₀, hnorm⟩ := exists_branch_isPhiNormal_of_isAngelescoSystem hμ hno_shared_atom
  exact ⟨t₀, fun n hn_even hn0 ↦
    (existsUnique_normalized_isTypeIHermitePadeEven_iff_isPhiNormal t₀ μ hn_even hn0).2 (hnorm n)⟩
/-- Unique normalized even-index Type I Hermite–Padé solution for a repaired AT system (`n ≠ 0`). -/
theorem existsUnique_normalized_isTypeIHermitePadeEven_of_isRepairedATSystem {α β : ℝ} {r : ℕ}
    {μ : Measure Circle} {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsRepairedATSystem α β μ n w μs) (hn_even : ∀ j, Even (n j)) (hn0 : n ≠ 0) :
    ∃! ξ : Fin r → ℂ → ℂ, (∃ υ, IsTypeIHermitePadeEven α μs n ξ υ) ∧
      ∑ j, ∫ x : Circle, ξ j (x : ℂ) * halfPow α (x : ℂ) (multiIndexNorm n : ℤ) ∂(μs j) = 1 := by
  let μs' : Fin r → Measure Circle := fun j ↦ if 0 < n j then μs j else 0
  let _ : ∀ j, IsFiniteMeasure (μs' j) := fun j ↦ by
    dsimp only [μs']; split_ifs with hj; exacts [h.isFiniteMeasure_of_pos hj, inferInstance]
  have hnorm' : IsPhiNormal α μs' n := by
    have h0 := isPhiNormal_of_isRepairedATSystem h
    have hm (φ : ℂ → ℂ) : IsMonicPhi α μs n φ ↔ IsMonicPhi α μs' n φ :=
      and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun s ↦ by
        dsimp only [μs']; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot s.pos).elim]
    rw [isPhiNormal_def] at h0 ⊢; simpa only [hm] using h0
  suffices heq : ∀ ξ : Fin r → ℂ → ℂ,
      ((∃ υ, IsTypeIHermitePadeEven α μs n ξ υ) ∧
        ∑ j, ∫ x : Circle, ξ j (x : ℂ) * halfPow α (x : ℂ) (multiIndexNorm n : ℤ) ∂(μs j) = 1) ↔
      ((∃ υ, IsTypeIHermitePadeEven α μs' n ξ υ) ∧
        ∑ j, ∫ x : Circle, ξ j (x : ℂ) * halfPow α (x : ℂ) (multiIndexNorm n : ℤ) ∂(μs' j) = 1) by
    simpa only [heq] using
      (existsUnique_normalized_isTypeIHermitePadeEven_iff_isPhiNormal α μs' hn_even hn0).2 hnorm'
  intro ξ; have h0 (hsp : ∀ j, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval α (-(n j : ℤ)) c) {j}
      (hj : ¬ 0 < n j) : ξ j = 0 := by
    obtain ⟨c, hc⟩ := hsp j; rw [hc]; funext z; rw [halfSpanEval_def]
    exact Finset.sum_eq_zero fun s _ ↦ (hj s.pos).elim
  have hHP_eq (υ : ℂ → ℂ) :
      IsTypeIHermitePadeEven α μs n ξ υ ↔ IsTypeIHermitePadeEven α μs' n ξ υ :=
    and_congr_right fun hsp ↦ and_congr_right fun _ ↦ by
      have hs (z : ℂ) : (∑ j, ξ j z * (μs j).herglotzTransform z) =
          ∑ j, ξ j z * (μs' j).herglotzTransform z := Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [μs']; split_ifs with hj <;> [rfl; simp [h0 hsp hj]]
      simp_rw [hs]
  simp_rw [hHP_eq]; refine and_congr_right fun ⟨_, hHP⟩ ↦ Eq.congr_left (Finset.sum_congr rfl
    fun j _ ↦ by dsimp only [μs']; split_ifs with hj <;> [rfl; simp [h0 hHP.1 hj]])
/-- Unique normalized even-index Type I Hermite–Padé solution for a literal AT system (`n ≠ 0`). -/
theorem existsUnique_normalized_isTypeIHermitePadeEven_of_isLiteralATSystem {α β : ℝ} {r : ℕ}
    {μ : Measure Circle} {n : Fin r → ℕ} {w : Fin r → ℝ → ℝ} {μs : Fin r → Measure Circle}
    (h : IsLiteralATSystem α β μ n w μs) (hn_even : ∀ j, Even (n j)) (hn0 : n ≠ 0) :
    ∃! ξ : Fin r → ℂ → ℂ, (∃ υ, IsTypeIHermitePadeEven α μs n ξ υ) ∧
      ∑ j, ∫ x : Circle, ξ j (x : ℂ) * halfPow α (x : ℂ) (multiIndexNorm n : ℤ) ∂(μs j) = 1 :=
  existsUnique_normalized_isTypeIHermitePadeEven_of_isRepairedATSystem
    (h.to_isRepairedATSystem fun j hnot _ _ ↦ (hnot (hn_even j)).elim) hn_even hn0
/-- Counterexample at `n = 0`: `IsPhiNormal 0 μ 0` holds, yet no unit-normalized solution exists. -/
theorem cor_HPvsMLOPUCtypeI_zero_counterexample :
    let μ := singleMeasure (TauCeti.circleDensityMeasure (fun _ ↦ 1))
    (∀ j, IsProbabilityMeasure (μ j)) ∧ (∀ j, (μ j).support.Infinite) ∧
      (∀ j : Fin 1, Even ((0 : Fin 1 → ℕ) j)) ∧ IsPhiNormal 0 μ 0 ∧
      IsLaurentTypeIHermitePadeEven μ 0 0 0 ∧
      ¬ ∃ (ξ : Fin 1 → LaurentPolynomial ℂ) (υ : LaurentPolynomial ℂ),
          IsLaurentTypeIHermitePadeEven μ 0 ξ υ ∧ ∑ j : Fin 1, ∫ w : Circle,
            evalLaurent (ξ j) (w : ℂ) *
              (w : ℂ) ^ (multiIndexNorm (0 : Fin 1 → ℕ) : ℤ) ∂(μ j) = 1 := by
  obtain ⟨hprob, _, hinf, hnorm, _, _⟩ := prop_typeI_zero_counterexample 0
  refine ⟨hprob, hinf, fun _ ↦ Even.zero, hnorm,
    (isLaurentTypeIHermitePadeEven_zero_iff _ 0 0).2 ⟨rfl, rfl⟩, fun ⟨ξ, υ, hHP, h1⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (isLaurentTypeIHermitePadeEven_zero_iff _ ξ υ).1 hHP; simp at h1

/-! ### Section 4: Reversed Type I Hermite–Padé Problem -/

/-- Reversed two-point Type I Hermite–Padé problem on `LaurentPolynomial ℂ` for `n = 2 • ℓ`. -/
def IsLaurentReversedTypeIHermitePadeEven {r : ℕ} (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ)
    (ξs : Fin r → LaurentPolynomial ℂ) (υs : LaurentPolynomial ℂ) : Prop :=
  (∀ j, MemLaurentSpan (-(ℓ j : ℤ) + 1) (ℓ j : ℤ) (ξs j)) ∧
    MemLaurentSpan (-(maxHalfIndex ℓ : ℤ) + 1) (maxHalfIndex ℓ : ℤ) υs ∧
    ((fun z ↦ (∑ j, evalLaurent (ξs j) z * (μ j).herglotzTransform z) - evalLaurent υs z)
      =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (multiIndexNorm ℓ : ℤ)) ∧
    ((fun z ↦ (∑ j, evalLaurent (ξs j) z * (μ j).herglotzTransform z) - evalLaurent υs z)
      =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ)))
theorem isLaurentReversedTypeIHermitePadeEven_def {r : ℕ} (μ : Fin r → Measure Circle)
    (ℓ : Fin r → ℕ) (ξs : Fin r → LaurentPolynomial ℂ) (υs : LaurentPolynomial ℂ) :
    IsLaurentReversedTypeIHermitePadeEven μ ℓ ξs υs ↔
      (∀ j, MemLaurentSpan (-(ℓ j : ℤ) + 1) (ℓ j : ℤ) (ξs j)) ∧
        MemLaurentSpan (-(maxHalfIndex ℓ : ℤ) + 1) (maxHalfIndex ℓ : ℤ) υs ∧
        ((fun z ↦ (∑ j, evalLaurent (ξs j) z * (μ j).herglotzTransform z) - evalLaurent υs z)
          =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (multiIndexNorm ℓ : ℤ)) ∧
        ((fun z ↦ (∑ j, evalLaurent (ξs j) z * (μ j).herglotzTransform z) - evalLaurent υs z)
          =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ))) := Iff.rfl
private lemma memLaurentSpan_rev_laurentSharp_iff (m : ℕ) (p : LaurentPolynomial ℂ) :
    MemLaurentSpan (-(m : ℤ) + 1) (m : ℤ) (laurentSharp p) ↔
      MemLaurentSpan (-(m : ℤ)) ((m : ℤ) - 1) p :=
  ⟨fun h ↦ laurentSharp_laurentSharp p ▸
      memLaurentSpan_mono (by omega) (by omega) (memLaurentSpan_laurentSharp h),
    fun h ↦ memLaurentSpan_mono (by omega) (by omega) (memLaurentSpan_laurentSharp h)⟩
private lemma conj_coe_circle (w : Circle) : starRingEnd ℂ (w : ℂ) = (w : ℂ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [mul_comm, Complex.mul_conj', Circle.norm_coe]; norm_num)
/-- Reversal duality via `laurentSharp` between reversed and standard Type I Hermite–Padé. -/
theorem isLaurentReversedTypeIHermitePadeEven_laurentSharp_iff {r : ℕ}
    (μ : Fin r → Measure Circle) (ℓ : Fin r → ℕ) (ξ : Fin r → LaurentPolynomial ℂ)
    (υ : LaurentPolynomial ℂ) :
    IsLaurentReversedTypeIHermitePadeEven μ ℓ (fun j ↦ laurentSharp (ξ j)) (laurentSharp υ) ↔
      IsLaurentTypeIHermitePadeEven μ ℓ ξ υ := by
  let R : ℂ → ℂ := fun z ↦ (∑ j, evalLaurent (ξ j) z * (μ j).herglotzTransform z) + evalLaurent υ z
  let Rs : ℂ → ℂ := fun z ↦ (∑ j, evalLaurent (laurentSharp (ξ j)) z * (μ j).herglotzTransform z) -
    evalLaurent (laurentSharp υ) z
  have hRs {z : ℂ} (hz0 : z ≠ 0) : Rs z = -sharp R z := by
    have h1 : sharp R z =
        (∑ j, sharp (evalLaurent (ξ j) * (μ j).herglotzTransform) z) + sharp (evalLaurent υ) z := by
      change sharp ((fun w ↦ ∑ j, evalLaurent (ξ j) w * (μ j).herglotzTransform w) +
        evalLaurent υ) z = _; rw [sharp_add, Pi.add_apply, sharp_sum]; rfl
    rw [h1, sharp_evalLaurent]; simp_rw [sharp_mul, Pi.mul_apply, sharp_evalLaurent,
      sharp_herglotzTransform _ hz0, mul_neg, Finset.sum_neg_distrib]; dsimp only [Rs]; ring
  have hO0 : (Rs =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (multiIndexNorm ℓ : ℤ)) ↔
      (R =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ))) := by
    rw [isBigO_congr (eventually_off_circle.1.mono fun _ hz ↦ hRs hz.1) EventuallyEq.rfl,
      isBigO_neg_left]
    simpa only [← mul_neg, halfPow_two_mul 0] using
      isBigO_sharp_nhdsNE_zero_iff 0 R (2 * (multiIndexNorm ℓ : ℤ))
  have hOinf : (Rs =O[Bornology.cobounded ℂ] fun z ↦ z ^ (-(multiIndexNorm ℓ : ℤ))) ↔
      (R =O[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (multiIndexNorm ℓ : ℤ)) := by
    rw [isBigO_congr (eventually_off_circle.2.mono fun _ hz ↦ hRs hz.1) EventuallyEq.rfl,
      isBigO_neg_left]
    have hm := isBigO_sharp_cobounded_iff 0 R (2 * -(multiIndexNorm ℓ : ℤ))
    rwa [show -(2 * -(multiIndexNorm ℓ : ℤ)) = 2 * (multiIndexNorm ℓ : ℤ) by ring,
      funext fun z ↦ halfPow_two_mul 0 z _, funext fun z ↦ halfPow_two_mul 0 z _] at hm
  rw [IsLaurentReversedTypeIHermitePadeEven, IsLaurentTypeIHermitePadeEven]
  simp_rw [memLaurentSpan_rev_laurentSharp_iff]
  change (_ ∧ _ ∧ (Rs =O[𝓝[≠] (0 : ℂ)] _) ∧ (Rs =O[Bornology.cobounded ℂ] _)) ↔
    (_ ∧ _ ∧ (R =O[𝓝[≠] (0 : ℂ)] _) ∧ (R =O[Bornology.cobounded ℂ] _))
  rw [hO0, hOinf]; tauto
/-- Anti-intertwining of `caratheodoryDivDiffPoly μ 1` under `laurentSharp`. -/
theorem laurentSharp_caratheodoryDivDiffPoly_one (μ : Measure Circle) [IsFiniteMeasure μ]
    (p : LaurentPolynomial ℂ) : laurentSharp (caratheodoryDivDiffPoly μ (fun _ ↦ 1) p) =
      -caratheodoryDivDiffPoly μ (fun _ ↦ 1) (laurentSharp p) := by
  refine eq_of_evalLaurent_eq_of_one_lt_norm fun z hz ↦ ?_
  have hz0 : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hz)
  let z' : ℂ := (starRingEnd ℂ z)⁻¹
  have hz'0 : z' ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hz0)
  have hz'lt : ‖z'‖ < 1 := by rw [norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ hz
  rw [← sharp_evalLaurent, sharp_apply, evalLaurent_neg,
    evalLaurent_caratheodoryDivDiffPoly (integrable_const (1 : ℂ)) p hz'0 hz'lt.ne,
    evalLaurent_caratheodoryDivDiffPoly (integrable_const (1 : ℂ)) (laurentSharp p) hz0 hz.ne',
    ← integral_conj, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only
  have hw0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  have hk : starRingEnd ℂ (((w : ℂ) + z') / ((w : ℂ) - z')) = -(((w : ℂ) + z) / ((w : ℂ) - z)) := by
    dsimp only [z']; rw [map_div₀, map_add, map_sub, map_inv₀, Complex.conj_conj, conj_coe_circle,
      ← mul_div_mul_right ((w : ℂ)⁻¹ + z⁻¹) ((w : ℂ)⁻¹ - z⁻¹) (mul_ne_zero hw0 hz0),
      add_mul, sub_mul, inv_mul_cancel_left₀ hw0, mul_comm (w : ℂ) z, inv_mul_cancel_left₀ hz0,
      add_comm, ← neg_sub (w : ℂ) z, div_neg]
  have hp : starRingEnd ℂ (evalLaurent p (w : ℂ) - evalLaurent p z') =
      evalLaurent (laurentSharp p) (w : ℂ) - evalLaurent (laurentSharp p) z := by
    rw [map_sub, ← sharp_circle (evalLaurent p) w, ← sharp_apply (evalLaurent p) z,
      sharp_evalLaurent]
  rw [mul_one, mul_one, map_mul, hk, hp]; ring
/-- Algebraic reversed Type I second-kind Laurent polynomial `-typeISecondKindPoly μ ξs`. -/
def reversedTypeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle)
    (ξs : Fin r → LaurentPolynomial ℂ) : LaurentPolynomial ℂ := -typeISecondKindPoly μ ξs
theorem reversedTypeISecondKindPoly_def {r : ℕ} (μ : Fin r → Measure Circle)
    (ξs : Fin r → LaurentPolynomial ℂ) :
    reversedTypeISecondKindPoly μ ξs = -typeISecondKindPoly μ ξs := rfl
@[simp, grind =] theorem reversedTypeISecondKindPoly_zero {r : ℕ} (μ : Fin r → Measure Circle) :
    reversedTypeISecondKindPoly μ (0 : Fin r → LaurentPolynomial ℂ) = 0 := by
  simp [reversedTypeISecondKindPoly]
/-- `laurentSharp` maps `typeISecondKindPoly μ ξ` to `reversedTypeISecondKindPoly μ (ξ^\sharp)`. -/
theorem laurentSharp_typeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ξ : Fin r → LaurentPolynomial ℂ) :
    laurentSharp (typeISecondKindPoly μ ξ) =
      reversedTypeISecondKindPoly μ (fun j ↦ laurentSharp (ξ j)) := by
  rw [typeISecondKindPoly_def, map_sum, reversedTypeISecondKindPoly_def, typeISecondKindPoly_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ laurentSharp_caratheodoryDivDiffPoly_one (μ j) (ξ j)
/-- Support bound `reversedTypeISecondKindPoly μ ξs ∈ [-L + 1, L]` for `L = maxHalfIndex ℓ`. -/
theorem memLaurentSpan_reversedTypeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle)
    {ℓ : Fin r → ℕ} {ξs : Fin r → LaurentPolynomial ℂ}
    (hξs : ∀ j, MemLaurentSpan (-(ℓ j : ℤ) + 1) (ℓ j : ℤ) (ξs j)) :
    MemLaurentSpan (-(maxHalfIndex ℓ : ℤ) + 1) (maxHalfIndex ℓ : ℤ)
      (reversedTypeISecondKindPoly μ ξs) := by
  refine memLaurentSpan_neg (memLaurentSpan_finsetSum Finset.univ fun j _ ↦ ?_)
  have hle := le_maxHalfIndex ℓ j; rcases Nat.eq_zero_or_pos (ℓ j) with h0 | hpos
  · rw [eq_zero_of_memLaurentSpan_of_lt (by omega) (hξs j), caratheodoryDivDiffPoly_zero]
    exact memLaurentSpan_zero _ _
  · exact memLaurentSpan_mono (by omega) (by omega)
      (memLaurentSpan_caratheodoryDivDiffPoly (μ j) (fun _ ↦ 1) (by omega) (by omega) (hξs j))
/-- Off-circle integral representation for `reversedTypeISecondKindPoly`. -/
theorem evalLaurent_reversedTypeISecondKindPoly {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ξs : Fin r → LaurentPolynomial ℂ) {z : ℂ} (hz0 : z ≠ 0)
    (hzw : ‖z‖ ≠ 1) : evalLaurent (reversedTypeISecondKindPoly μ ξs) z = ∑ j, ∫ w : Circle,
      ((w : ℂ) + z) / ((w : ℂ) - z) *
        (evalLaurent (ξs j) z - evalLaurent (ξs j) (w : ℂ)) ∂(μ j) := by
  rw [reversedTypeISecondKindPoly_def, evalLaurent_neg,
    evalLaurent_typeISecondKindPoly μ ξs hz0 hzw, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
private lemma integral_evalLaurent_laurentSharp_mul_zpow (μ : Measure Circle)
    (p : LaurentPolynomial ℂ) (k : ℤ) :
    (∫ w : Circle, evalLaurent (laurentSharp p) (w : ℂ) * (w : ℂ) ^ k ∂μ) =
      starRingEnd ℂ (∫ w : Circle, evalLaurent p (w : ℂ) * (w : ℂ) ^ (-k) ∂μ) := by
  rw [← integral_conj]; refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [map_mul, ← sharp_circle (evalLaurent p) w, sharp_evalLaurent, map_zpow₀,
    conj_coe_circle, inv_zpow, zpow_neg, inv_inv]
/-- Complete equivalence for the reversed even-index Type I Hermite–Padé problem. -/
theorem laurentReversedTypeIHermitePadeEven_iff {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) (ξs : Fin r → LaurentPolynomial ℂ)
    (υs : LaurentPolynomial ℂ) :
    IsLaurentReversedTypeIHermitePadeEven μ ℓ ξs υs ↔
      (∀ j, MemLaurentSpan (-(ℓ j : ℤ) + 1) (ℓ j : ℤ) (ξs j)) ∧
        (∀ k : ℤ, -(multiIndexNorm ℓ : ℤ) + 1 ≤ k → k ≤ (multiIndexNorm ℓ : ℤ) - 1 →
          ∑ j, ∫ w : Circle, evalLaurent (ξs j) (w : ℂ) * (w : ℂ) ^ (-k) ∂(μ j) = 0) ∧
        υs = reversedTypeISecondKindPoly μ ξs := by
  have hrev : IsLaurentReversedTypeIHermitePadeEven μ ℓ ξs υs ↔
      IsLaurentTypeIHermitePadeEven μ ℓ (fun j ↦ laurentSharp (ξs j)) (laurentSharp υs) := by
    simpa only [laurentSharp_laurentSharp] using
      isLaurentReversedTypeIHermitePadeEven_laurentSharp_iff μ ℓ
        (fun j ↦ laurentSharp (ξs j)) (laurentSharp υs)
  rw [hrev, laurentTypeIHermitePadeEven_iff]
  refine and_congr (forall_congr' fun j ↦ by simpa only [laurentSharp_laurentSharp] using
    (memLaurentSpan_rev_laurentSharp_iff (ℓ j) (laurentSharp (ξs j))).symm) (and_congr ?_ ?_)
  · constructor <;> intro horth k hk1 hk2
    · have h0 := horth (-k) (by omega) (by omega); rwa [neg_neg, Finset.sum_congr rfl fun j _ ↦
        integral_evalLaurent_laurentSharp_mul_zpow (μ j) (ξs j) k, ← map_sum, map_eq_zero] at h0
    · simp_rw [integral_evalLaurent_laurentSharp_mul_zpow, ← map_sum, map_eq_zero]
      simpa only [neg_neg] using horth (-k) (by omega) (by omega)
  · constructor <;> intro hυ
    · simpa only [laurentSharp_laurentSharp, laurentSharp_typeISecondKindPoly] using
        congrArg laurentSharp hυ
    · subst hυ; symm; simpa only [laurentSharp_laurentSharp] using
        congrArg laurentSharp (laurentSharp_typeISecondKindPoly μ fun j ↦ laurentSharp (ξs j))
/-- `IsTypeISharpVector` on evaluations vs. normalized `IsLaurentReversedTypeIHermitePadeEven`. -/
theorem isTypeISharpVector_evalLaurent_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (ℓ : Fin r → ℕ) (ξs : Fin r → LaurentPolynomial ℂ) :
    IsTypeISharpVector t₀ μ (2 • ℓ) (fun j ↦ evalLaurent (ξs j)) ↔
      (∃ υs, IsLaurentReversedTypeIHermitePadeEven μ ℓ ξs υs) ∧
        ∑ j, ∫ w : Circle,
          evalLaurent (ξs j) (w : ℂ) * (w : ℂ) ^ (-(multiIndexNorm ℓ : ℤ)) ∂(μ j) = 1 := by
  have hfn : (fun j ↦ evalLaurent (ξs j)) = fun j ↦ sharp (evalLaurent (laurentSharp (ξs j))) :=
    funext fun j ↦ by rw [sharp_evalLaurent, laurentSharp_laurentSharp]
  rw [hfn, isTypeISharpVector_sharp_iff, isTypeIVector_evalLaurent_iff]
  refine and_congr ⟨fun ⟨υ, hHP⟩ ↦ ⟨laurentSharp υ, by simpa only [laurentSharp_laurentSharp] using
      (isLaurentReversedTypeIHermitePadeEven_laurentSharp_iff μ ℓ _ υ).2 hHP⟩,
    fun ⟨υs, hHP⟩ ↦ ⟨laurentSharp υs, (isLaurentReversedTypeIHermitePadeEven_laurentSharp_iff μ ℓ
      _ _).1 (by simpa only [laurentSharp_laurentSharp] using hHP)⟩⟩ ?_
  simp_rw [integral_evalLaurent_laurentSharp_mul_zpow, ← map_sum]
  exact ⟨fun h ↦ by simpa using congrArg (starRingEnd ℂ) h, fun h ↦ by rw [h, map_one]⟩
/-- Uniqueness of normalized `IsLaurentReversedTypeIHermitePadeEven` vs. `IsPhiNormal` (`ℓ ≠ 0`). -/
theorem existsUnique_normalized_laurentReversedTypeIHermitePadeEven_iff_isPhiNormal
    (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)]
    {ℓ : Fin r → ℕ} (hℓ0 : ℓ ≠ 0) :
    (∃! ξs : Fin r → LaurentPolynomial ℂ,
      (∃ υs, IsLaurentReversedTypeIHermitePadeEven μ ℓ ξs υs) ∧ ∑ j, ∫ w : Circle,
        evalLaurent (ξs j) (w : ℂ) * (w : ℂ) ^ (-(multiIndexNorm ℓ : ℤ)) ∂(μ j) = 1) ↔
      IsPhiNormal t₀ μ (2 • ℓ) := by
  let e : (Fin r → LaurentPolynomial ℂ) ≃ (Fin r → LaurentPolynomial ℂ) :=
    ⟨fun ξs j ↦ laurentSharp (ξs j), fun ξ j ↦ laurentSharp (ξ j),
      fun _ ↦ funext fun _ ↦ laurentSharp_laurentSharp _,
      fun _ ↦ funext fun _ ↦ laurentSharp_laurentSharp _⟩
  rw [← existsUnique_normalized_laurentTypeIHermitePadeEven_iff_isPhiNormal t₀ μ hℓ0]
  simp_rw [← isTypeISharpVector_evalLaurent_iff t₀ μ ℓ, ← isTypeIVector_evalLaurent_iff t₀ μ ℓ]
  refine e.existsUnique_congr fun ξs ↦ ?_
  have hfn : (fun j ↦ evalLaurent (ξs j)) = fun j ↦ sharp (evalLaurent (e ξs j)) :=
    funext fun j ↦ by dsimp [e]; rw [sharp_evalLaurent, laurentSharp_laurentSharp]
  rw [hfn, isTypeISharpVector_sharp_iff]

end Papers.arxiv_2410_12094
