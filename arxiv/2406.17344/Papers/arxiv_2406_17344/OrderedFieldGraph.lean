module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Graphs over Ordered Fields: Asymptotics, Paths, and Vertex Weights

This module formalizes ordered-field asymptotic relations and the foundational combinatorics and
subset-restriction operators of locally finite symmetric weighted graphs taking values in an
ordered field `K`:

1. **Infinitesimals, infinitely large elements, and asymptotic comparison**:
   `IsInfinitesimal`, `IsInfinitelyLarge`, `IsAtMostFinite`, non-Archimedean characterizations,
   closure under finite sums and products with `IsAtMostFinite`, and the relations `AsympLt` (`≪`),
   `AsympLe` (`≲`), and `AsympEq` (`≃`).
2. **Subset restriction, zero-extension, and path concatenation**:
   `appendPath`, `projSub`, `extZero`, and `restrictOp`.
3. **Weighted graphs, paths, connectivity, local finiteness, and vertex weights**:
   `IsWeightedGraph`, `GraphAdj`, `IsGraphPath`, `IsConnectedGraph`, `IsConnectedSubset`,
   `IsLocallyFiniteGraph`, `IsOrderedFieldGraph`, `vertexWeight`, and `setWeight`.

## Main declarations

- `IsInfinitesimal`, `IsInfinitelyLarge`, `IsAtMostFinite`, `isInfinitesimal_sum`,
  `IsInfinitesimal.mul_isAtMostFinite`, `IsAtMostFinite.mul_isInfinitesimal`,
  `not_archimedean_iff_exists_isInfinitesimal`, `not_archimedean_iff_exists_isInfinitelyLarge`,
  `isAtMostFinite_iff_not_isInfinitelyLarge`, `mem_maximalIdeal_archimedean_iff_isInfinitesimal`
- `AsympLt`, `AsympLe`, `AsympEq`, `asympLt_iff_div`, `asympLe_iff_div`, `asympEq_iff_div`,
  `asympLe_one_iff`, `asympLt_one_iff`, `asympLt_iff_not_asympLe`, `asympEq_equivalence`
- `appendPath`, `projSub`, `extZero`, `restrictOp`, `vertexWeight`, `setWeight`
- `IsWeightedGraph`, `GraphAdj`, `IsGraphPath`, `IsConnectedGraph`, `IsConnectedSubset`,
  `IsLocallyFiniteGraph`, `IsOrderedFieldGraph`, `vertexWeight_pos`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.1, lines 120–185 and
  246–248):
  - Lines 122–155 (`≪`, `≲`, `≃`, `K_f`): `IsInfinitesimal`, `IsInfinitelyLarge`, `IsAtMostFinite`,
    `AsympLt`, `AsympLe`, `AsympEq`, `not_archimedean_iff_exists_isInfinitesimal`,
    `not_archimedean_iff_exists_isInfinitelyLarge`, `asympLt_iff_div`, `asympLe_iff_div`,
    `asympEq_iff_div`, `asympLt_iff_not_asympLe`, `asympEq_equivalence`.
  - Lines 157–180 (weighted graphs, paths, connectivity, local finiteness, `b(U)`, `b(x)`):
    `IsWeightedGraph`, `GraphAdj`, `IsGraphPath`, `IsConnectedGraph`, `IsConnectedSubset`,
    `IsLocallyFiniteGraph`, `IsOrderedFieldGraph`, `vertexWeight`, `setWeight`, `vertexWeight_pos`.
  - Lines 246–248 (`π_U`, `ι_U`, `A_U`): `projSub`, `extZero`, `restrictOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Ordered-field infinitesimals, infinitely large elements, and asymptotic relations -/

section OrderedFieldDefs

variable {K : Type*} [Field K] [LinearOrder K]

/-- An element `k` of an ordered field `K` is *infinitesimal* if `|k| < n⁻¹` for every nonzero
natural number `n`. -/
def IsInfinitesimal (k : K) : Prop := ∀ n : ℕ, n ≠ 0 → |k| < (n : K)⁻¹
theorem isInfinitesimal_def (k : K) : IsInfinitesimal k = ∀ n : ℕ, n ≠ 0 → |k| < (n : K)⁻¹ := by
  rfl

@[simp, grind =]
theorem isInfinitesimal_iff {k : K} : IsInfinitesimal k ↔ ∀ n : ℕ, n ≠ 0 → |k| < (n : K)⁻¹ := .rfl

/-- Negation preserves infinitesimality. -/
theorem IsInfinitesimal.neg {k : K} (hk : IsInfinitesimal k) : IsInfinitesimal (-k) :=
  fun n hn ↦ by simpa using hk n hn

/-- An element `k` of an ordered field `K` is *infinitely large* if `(n : K) < |k|` for every
natural number `n`. -/
def IsInfinitelyLarge (k : K) : Prop := ∀ n : ℕ, (n : K) < |k|
theorem isInfinitelyLarge_def (k : K) : IsInfinitelyLarge k = ∀ n : ℕ, (n : K) < |k| := by rfl

@[simp, grind =]
theorem isInfinitelyLarge_iff {k : K} : IsInfinitelyLarge k ↔ ∀ n : ℕ, (n : K) < |k| := .rfl

/-- Asymptotic strict dominance `k₁ ≪ k₂`: `|k₁| < q * |k₂|` for every positive rational `q`. -/
def AsympLt (k₁ k₂ : K) : Prop := ∀ q : ℚ, 0 < q → |k₁| < (q : K) * |k₂|
theorem asympLt_def (k₁ k₂ : K) : AsympLt k₁ k₂ = ∀ q : ℚ, 0 < q → |k₁| < (q : K) * |k₂| := by rfl

@[grind =]
theorem asympLt_iff {k₁ k₂ : K} : AsympLt k₁ k₂ ↔ ∀ q : ℚ, 0 < q → |k₁| < (q : K) * |k₂| := .rfl

/-- Asymptotic weak dominance `k₁ ≲ k₂`: `|k₁| ≤ q * |k₂|` for some positive rational `q`. -/
def AsympLe (k₁ k₂ : K) : Prop := ∃ q : ℚ, 0 < q ∧ |k₁| ≤ (q : K) * |k₂|
theorem asympLe_def (k₁ k₂ : K) : AsympLe k₁ k₂ = ∃ q : ℚ, 0 < q ∧ |k₁| ≤ (q : K) * |k₂| := by rfl

@[grind =]
theorem asympLe_iff {k₁ k₂ : K} : AsympLe k₁ k₂ ↔ ∃ q : ℚ, 0 < q ∧ |k₁| ≤ (q : K) * |k₂| := .rfl

/-- Asymptotic equivalence `k₁ ≃ k₂`: both `k₁ ≲ k₂` and `k₂ ≲ k₁`. -/
def AsympEq (k₁ k₂ : K) : Prop := AsympLe k₁ k₂ ∧ AsympLe k₂ k₁
theorem asympEq_def (k₁ k₂ : K) : AsympEq k₁ k₂ = (AsympLe k₁ k₂ ∧ AsympLe k₂ k₁) := by rfl

@[grind =]
theorem asympEq_iff {k₁ k₂ : K} : AsympEq k₁ k₂ ↔ AsympLe k₁ k₂ ∧ AsympLe k₂ k₁ := .rfl

/-- Strict asymptotic dominance implies weak asymptotic dominance. -/
theorem AsympLt.asympLe {k₁ k₂ : K} (h : AsympLt k₁ k₂) : AsympLe k₁ k₂ :=
  ⟨1, one_pos, (h 1 one_pos).le⟩

/-- Reflexivity of `AsympLe`. -/
@[simp] theorem AsympLe.refl (k : K) : AsympLe k k := ⟨1, one_pos, by simp⟩

/-- Reflexivity of `AsympEq`. -/
@[simp] theorem AsympEq.refl (k : K) : AsympEq k k := ⟨.refl k, .refl k⟩

/-- Symmetry of `AsympEq`. -/
theorem AsympEq.symm {k₁ k₂ : K} (h : AsympEq k₁ k₂) : AsympEq k₂ k₁ := ⟨h.2, h.1⟩

end OrderedFieldDefs

section OrderedFieldAsymptotics

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Zero is infinitesimal in every ordered field. -/
theorem isInfinitesimal_zero : IsInfinitesimal (0 : K) := fun n hn ↦ by
  have hnK : (0 : K) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simpa using inv_pos.mpr hnK

/-- An element is infinitesimal if and only if its absolute value is bounded by every positive
rational. -/
theorem isInfinitesimal_iff_forall_rat_pos {k : K} :
    IsInfinitesimal k ↔ ∀ q : ℚ, 0 < q → |k| < (q : K) := by
  refine ⟨fun hk q hq ↦ ?_, fun hq n hn ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt q⁻¹
    have hn_pos : 0 < n := Nat.cast_pos.mp ((inv_pos.mpr hq).trans hn)
    have hqn : (q⁻¹ : K) < (n : K) := by exact_mod_cast hn
    have hqK : (0 : K) < (q : K) := by exact_mod_cast hq
    exact (hk n hn_pos.ne').trans
      ((inv_lt_comm₀ hqK (Nat.cast_pos.mpr hn_pos)).mp (by simpa using hqn))
  · simpa using hq (n : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))

/-- Infinitesimals are closed under addition. -/
theorem IsInfinitesimal.add {a b : K} (ha : IsInfinitesimal a) (hb : IsInfinitesimal b) :
    IsInfinitesimal (a + b) := by
  rw [isInfinitesimal_iff_forall_rat_pos] at ha hb ⊢
  intro q hq
  have h1 := ha (q / 2) (half_pos hq); have h2 := hb (q / 2) (half_pos hq)
  push_cast at h1 h2; exact (abs_add_le a b).trans_lt (by linarith)

/-- Infinitesimals are closed under subtraction. -/
theorem IsInfinitesimal.sub {a b : K} (ha : IsInfinitesimal a) (hb : IsInfinitesimal b) :
    IsInfinitesimal (a - b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

/-- Any finite sum of infinitesimals in an ordered field is infinitesimal. -/
theorem isInfinitesimal_sum {ι : Type*} {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, IsInfinitesimal (f i)) :
    IsInfinitesimal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isInfinitesimal_zero (K := K))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every infinitely large element is nonzero. -/
theorem IsInfinitelyLarge.ne_zero {k : K} (hk : IsInfinitelyLarge k) : k ≠ 0 :=
  abs_pos.mp (by simpa using hk 0)

/-- A nonzero element is infinitesimal if and only if its reciprocal is infinitely large. -/
theorem isInfinitesimal_iff_isInfinitelyLarge_inv {k : K} (hk : k ≠ 0) :
    IsInfinitesimal k ↔ IsInfinitelyLarge k⁻¹ := by
  have habs : 0 < |k| := abs_pos.mpr hk
  refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using habs
    · rw [abs_inv]
      exact (lt_inv_comm₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) habs).mpr (h n hn)
  · have h' := h n; rw [abs_inv] at h'
    exact (lt_inv_comm₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) habs).mp h'

/-- An element `k` of an ordered field `K` is *at most finite* (`k ∈ K_f`) if it belongs to the
Archimedean valuation subring `ValuationSubring.archimedean K`. -/
def IsAtMostFinite (k : K) : Prop := k ∈ ValuationSubring.archimedean K
theorem isAtMostFinite_def (k : K) : IsAtMostFinite k = (k ∈ ValuationSubring.archimedean K) := by
  rfl

theorem isAtMostFinite_iff_mem_archimedean {k : K} :
    IsAtMostFinite k ↔ k ∈ ValuationSubring.archimedean K := .rfl

@[simp, grind =]
theorem isAtMostFinite_iff {k : K} : IsAtMostFinite k ↔ ∃ n : ℕ, |k| ≤ n := .rfl

/-- Every infinitesimal element is at most finite. -/
theorem IsInfinitesimal.isAtMostFinite {k : K} (hk : IsInfinitesimal k) : IsAtMostFinite k :=
  ⟨1, (hk 1 one_ne_zero).le.trans (by simp)⟩

/-- Multiplying an infinitesimal element on the right by an at-most-finite element yields an
infinitesimal element. -/
theorem IsInfinitesimal.mul_isAtMostFinite {a b : K} (ha : IsInfinitesimal a)
    (hb : IsAtMostFinite b) : IsInfinitesimal (a * b) := by
  rcases isAtMostFinite_iff.mp hb with ⟨m, hm⟩
  rw [isInfinitesimal_iff_forall_rat_pos] at ha ⊢
  intro q hq
  have hM_pos : (0 : ℚ) < m + 1 := by positivity
  have hMK_pos : (0 : K) < ((m + 1 : ℚ) : K) := by exact_mod_cast hM_pos
  have ha' := ha (q / (m + 1)) (div_pos hq hM_pos)
  have hb' : |b| ≤ ((m + 1 : ℚ) : K) := hm.trans (by push_cast; linarith)
  rw [abs_mul]
  calc |a| * |b| ≤ |a| * ((m + 1 : ℚ) : K) := mul_le_mul_of_nonneg_left hb' (abs_nonneg a)
    _ < ((q / (m + 1) : ℚ) : K) * ((m + 1 : ℚ) : K) := mul_lt_mul_of_pos_right ha' hMK_pos
    _ = (q : K) := by push_cast; field_simp [hMK_pos.ne']

/-- Multiplying an at-most-finite element on the right by an infinitesimal element yields an
infinitesimal element. -/
theorem IsAtMostFinite.mul_isInfinitesimal {a b : K} (ha : IsAtMostFinite a)
    (hb : IsInfinitesimal b) : IsInfinitesimal (a * b) :=
  mul_comm a b ▸ hb.mul_isAtMostFinite ha

/-- An element is at most finite if and only if it is not infinitely large. -/
theorem isAtMostFinite_iff_not_isInfinitelyLarge {k : K} :
    IsAtMostFinite k ↔ ¬ IsInfinitelyLarge k := by
  simp only [isAtMostFinite_iff, isInfinitelyLarge_iff, not_forall, not_lt]

/-- An element of `ValuationSubring.archimedean K` belongs to its maximal ideal if and only if it is
infinitesimal in `K`. -/
theorem mem_maximalIdeal_archimedean_iff_isInfinitesimal {x : ValuationSubring.archimedean K} :
    x ∈ IsLocalRing.maximalIdeal (ValuationSubring.archimedean K) ↔ IsInfinitesimal (x : K) :=
  ValuationSubring.mem_maximalIdeal_archimedean_iff

/-- An ordered field `K` is non-Archimedean if and only if it contains a positive infinitely large
element. -/
theorem not_archimedean_iff_exists_isInfinitelyLarge :
    ¬ Archimedean K ↔ ∃ N : K, 0 < N ∧ IsInfinitelyLarge N := by
  rw [archimedean_iff_nat_lt, not_forall]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨N, hN_pos, hN⟩ ↦ ⟨N, fun ⟨n, hn⟩ ↦ ?_⟩⟩
  · push Not at hx
    refine ⟨x + 1, by linarith [hx 0], fun n ↦ ?_⟩
    rw [abs_of_pos (by linarith [hx 0])]; linarith [hx n]
  · have hn' := hN n; rw [abs_of_pos hN_pos] at hn'; exact hn'.not_gt hn

/-- An ordered field `K` is non-Archimedean if and only if it contains a positive infinitesimal. -/
theorem not_archimedean_iff_exists_isInfinitesimal :
    ¬ Archimedean K ↔ ∃ τ : K, 0 < τ ∧ IsInfinitesimal τ := by
  rw [not_archimedean_iff_exists_isInfinitelyLarge]
  refine ⟨fun ⟨N, hN_pos, hN⟩ ↦ ⟨N⁻¹, inv_pos.mpr hN_pos, ?_⟩,
    fun ⟨τ, hτ_pos, hτ⟩ ↦ ⟨τ⁻¹, inv_pos.mpr hτ_pos, ?_⟩⟩
  · rwa [isInfinitesimal_iff_isInfinitelyLarge_inv (inv_ne_zero hN_pos.ne'), inv_inv]
  · rwa [← isInfinitesimal_iff_isInfinitelyLarge_inv hτ_pos.ne']

/-- For positive `k₁, k₂ : K`, `k₁ ≪ k₂` holds if and only if `k₁ / k₂ < c` for every positive
rational `c`. -/
theorem asympLt_iff_div {k₁ k₂ : K} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    AsympLt k₁ k₂ ↔ ∀ c : ℚ, 0 < c → k₁ / k₂ < (c : K) :=
  forall₂_congr fun _ _ ↦ by rw [abs_of_pos hk₁, abs_of_pos hk₂, div_lt_iff₀ hk₂]

/-- For positive `k₁, k₂ : K`, `k₁ ≲ k₂` holds if and only if `k₁ / k₂ < c₀` for some positive
rational `c₀`. -/
theorem asympLe_iff_div {k₁ k₂ : K} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    AsympLe k₁ k₂ ↔ ∃ c₀ : ℚ, 0 < c₀ ∧ k₁ / k₂ < (c₀ : K) := by
  refine ⟨fun ⟨q, hq, hle⟩ ↦ ⟨q + 1, by positivity, ?_⟩, fun ⟨c₀, hc₀, hlt⟩ ↦ ⟨c₀, hc₀, ?_⟩⟩
  · rw [abs_of_pos hk₁, abs_of_pos hk₂, ← div_le_iff₀ hk₂] at hle
    exact hle.trans_lt (by push_cast; linarith)
  · rw [abs_of_pos hk₁, abs_of_pos hk₂]; exact ((div_lt_iff₀ hk₂).mp hlt).le

/-- For positive `k₁, k₂ : K`, `k₁ ≃ k₂` holds if and only if `c₁ < k₁ / k₂ < c₂` for some positive
rationals `c₁, c₂`. -/
theorem asympEq_iff_div {k₁ k₂ : K} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    AsympEq k₁ k₂ ↔ ∃ c₁ c₂ : ℚ, 0 < c₁ ∧ 0 < c₂ ∧ (c₁ : K) < k₁ / k₂ ∧ k₁ / k₂ < (c₂ : K) := by
  rw [asympEq_iff, asympLe_iff_div hk₁ hk₂, asympLe_iff_div hk₂ hk₁]
  refine ⟨fun ⟨⟨c₂, hc₂, h₂⟩, ⟨q₁, hq₁, h₁⟩⟩ ↦ ⟨q₁⁻¹, c₂, inv_pos.mpr hq₁, hc₂, ?_, h₂⟩,
    fun ⟨c₁, c₂, hc₁, hc₂, h₁, h₂⟩ ↦ ⟨⟨c₂, hc₂, h₂⟩, ⟨c₁⁻¹, inv_pos.mpr hc₁, ?_⟩⟩⟩
  · have hq₁K : (0 : K) < (q₁ : K) := by exact_mod_cast hq₁
    simpa [inv_div] using (inv_lt_inv₀ hq₁K (div_pos hk₂ hk₁)).mpr h₁
  · have hc₁K : (0 : K) < (c₁ : K) := by exact_mod_cast hc₁
    simpa [inv_div] using (inv_lt_inv₀ (div_pos hk₁ hk₂) hc₁K).mpr h₁

/-- `k ≲ 1` if and only if `k` is at most finite (`k ∈ K_f`). -/
@[simp] theorem asympLe_one_iff {k : K} : AsympLe k 1 ↔ IsAtMostFinite k := by
  rw [asympLe_iff, isAtMostFinite_iff]
  refine ⟨fun ⟨q, _, hq⟩ ↦ ⟨⌈q⌉₊, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n + 1, by positivity, ?_⟩⟩
  · have hceil : (q : K) ≤ (⌈q⌉₊ : K) := by exact_mod_cast Nat.le_ceil q
    rw [abs_one, mul_one] at hq; exact hq.trans hceil
  · simpa using hn.trans (by linarith : (n : K) ≤ (n : K) + 1)

/-- `k ≪ 1` if and only if `k` is infinitesimal. -/
@[simp] theorem asympLt_one_iff {k : K} : AsympLt k 1 ↔ IsInfinitesimal k := by
  rw [asympLt_iff, isInfinitesimal_iff_forall_rat_pos]; simp

/-- If `k₁ ≪ k₂`, then `k₂` is nonzero. -/
theorem AsympLt.ne_zero_right {k₁ k₂ : K} (h : AsympLt k₁ k₂) : k₂ ≠ 0 := by
  intro h0; have h1 := h 1 one_pos; rw [h0, abs_zero, mul_zero] at h1
  exact (abs_nonneg k₁).not_gt h1

/-- Strict dominance `k₁ ≪ k₂` excludes reverse weak dominance `k₂ ≲ k₁`. -/
theorem not_asympLe_of_asympLt {k₁ k₂ : K} (h : AsympLt k₁ k₂) : ¬ AsympLe k₂ k₁ := by
  rintro ⟨q, hq, hle⟩
  have hqK : (0 : K) < (q : K) := by exact_mod_cast hq
  have hlt := h q⁻¹ (inv_pos.mpr hq); push_cast at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hqK
  rw [mul_inv_cancel_left₀ hqK.ne'] at hmul; exact hmul.not_ge hle

/-- In any ordered field, `k₁ ≪ k₂` holds if and only if `¬ (k₂ ≲ k₁)`. -/
theorem asympLt_iff_not_asympLe {k₁ k₂ : K} : AsympLt k₁ k₂ ↔ ¬ AsympLe k₂ k₁ := by
  refine ⟨not_asympLe_of_asympLt, fun hnot c hc ↦ ?_⟩
  have hcK : (0 : K) < (c : K) := by exact_mod_cast hc
  have hlt : ((c⁻¹ : ℚ) : K) * |k₁| < |k₂| := by
    by_contra hge
    exact hnot ⟨c⁻¹, inv_pos.mpr hc, not_lt.mp hge⟩
  have hmul := mul_lt_mul_of_pos_left hlt hcK
  push_cast at hmul
  rwa [mul_inv_cancel_left₀ hcK.ne'] at hmul

/-- Transitivity of `AsympLe`. -/
theorem AsympLe.trans {k₁ k₂ k₃ : K} (h₁₂ : AsympLe k₁ k₂) (h₂₃ : AsympLe k₂ k₃) :
    AsympLe k₁ k₃ := by
  rcases h₁₂ with ⟨q₁, hq₁, h₁⟩; rcases h₂₃ with ⟨q₂, hq₂, h₂⟩
  refine ⟨q₁ * q₂, mul_pos hq₁ hq₂, ?_⟩
  have hq₁K : (0 : K) ≤ (q₁ : K) := by exact_mod_cast hq₁.le
  calc |k₁| ≤ (q₁ : K) * |k₂| := h₁
    _ ≤ (q₁ : K) * ((q₂ : K) * |k₃|) := mul_le_mul_of_nonneg_left h₂ hq₁K
    _ = ((q₁ * q₂ : ℚ) : K) * |k₃| := by push_cast; ring

/-- Mixed transitivity `k₁ ≪ k₂ → k₂ ≲ k₃ → k₁ ≪ k₃`. -/
theorem AsympLt.trans_asympLe {k₁ k₂ k₃ : K} (h₁₂ : AsympLt k₁ k₂) (h₂₃ : AsympLe k₂ k₃) :
    AsympLt k₁ k₃ := by
  rcases h₂₃ with ⟨q₀, hq₀, h₂⟩; intro q hq
  have hq₀K : (0 : K) < (q₀ : K) := by exact_mod_cast hq₀
  have hdiv_pos : (0 : K) < ((q / q₀ : ℚ) : K) := by exact_mod_cast div_pos hq hq₀
  calc |k₁| < ((q / q₀ : ℚ) : K) * |k₂| := h₁₂ (q / q₀) (div_pos hq hq₀)
    _ ≤ ((q / q₀ : ℚ) : K) * ((q₀ : K) * |k₃|) := mul_le_mul_of_nonneg_left h₂ hdiv_pos.le
    _ = (q : K) * |k₃| := by push_cast; field_simp [hq₀K.ne']

/-- Mixed transitivity `k₁ ≲ k₂ → k₂ ≪ k₃ → k₁ ≪ k₃`. -/
theorem AsympLe.trans_asympLt {k₁ k₂ k₃ : K} (h₁₂ : AsympLe k₁ k₂) (h₂₃ : AsympLt k₂ k₃) :
    AsympLt k₁ k₃ := by
  rcases h₁₂ with ⟨q₀, hq₀, h₁⟩; intro q hq
  have hq₀K : (0 : K) < (q₀ : K) := by exact_mod_cast hq₀
  calc |k₁| ≤ (q₀ : K) * |k₂| := h₁
    _ < (q₀ : K) * (((q / q₀ : ℚ) : K) * |k₃|) :=
      mul_lt_mul_of_pos_left (h₂₃ (q / q₀) (div_pos hq hq₀)) hq₀K
    _ = (q : K) * |k₃| := by push_cast; field_simp [hq₀K.ne']

/-- Transitivity of `AsympLt`. -/
theorem AsympLt.trans {k₁ k₂ k₃ : K} (h₁₂ : AsympLt k₁ k₂) (h₂₃ : AsympLt k₂ k₃) :
    AsympLt k₁ k₃ := h₁₂.trans_asympLe h₂₃.asympLe

/-- Transitivity of `AsympEq`. -/
theorem AsympEq.trans {k₁ k₂ k₃ : K} (h₁₂ : AsympEq k₁ k₂) (h₂₃ : AsympEq k₂ k₃) :
    AsympEq k₁ k₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- `AsympEq` is an equivalence relation on `K`. -/
theorem asympEq_equivalence : Equivalence (AsympEq (K := K)) :=
  ⟨AsympEq.refl, AsympEq.symm, AsympEq.trans⟩

/-- Multiplicative compatibility of `AsympLe`. -/
theorem AsympLe.mul {a₁ b₁ a₂ b₂ : K} (h₁ : AsympLe a₁ b₁) (h₂ : AsympLe a₂ b₂) :
    AsympLe (a₁ * a₂) (b₁ * b₂) := by
  rcases h₁ with ⟨q₁, hq₁, h₁⟩; rcases h₂ with ⟨q₂, hq₂, h₂⟩
  refine ⟨q₁ * q₂, mul_pos hq₁ hq₂, ?_⟩
  have hq₁K : (0 : K) ≤ (q₁ : K) := by exact_mod_cast hq₁.le
  rw [abs_mul, abs_mul]
  calc |a₁| * |a₂| ≤ ((q₁ : K) * |b₁|) * ((q₂ : K) * |b₂|) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg hq₁K (abs_nonneg _))
    _ = ((q₁ * q₂ : ℚ) : K) * (|b₁| * |b₂|) := by push_cast; ring

/-- Multiplicative compatibility of `AsympEq`. -/
theorem AsympEq.mul {a₁ b₁ a₂ b₂ : K} (h₁ : AsympEq a₁ b₁) (h₂ : AsympEq a₂ b₂) :
    AsympEq (a₁ * a₂) (b₁ * b₂) := ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩

/-- If `a ≃ b`, then `a = 0 ↔ b = 0`. -/
theorem AsympEq.eq_zero_iff {a b : K} (h : AsympEq a b) : a = 0 ↔ b = 0 := by
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩
  · rcases h.2 with ⟨q, _, hle⟩
    exact abs_eq_zero.mp (le_antisymm (by simpa [ha] using hle) (abs_nonneg b))
  · rcases h.1 with ⟨q, _, hle⟩
    exact abs_eq_zero.mp (le_antisymm (by simpa [hb] using hle) (abs_nonneg a))

/-- Inversion compatibility of `AsympEq`. -/
theorem AsympEq.inv {a b : K} (h : AsympEq a b) : AsympEq a⁻¹ b⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [h.eq_zero_iff.mp rfl, inv_zero]; exact .refl 0
  · have hb0 : b ≠ 0 := fun hb ↦ ha0 (h.eq_zero_iff.mpr hb)
    have aux : ∀ {x y : K}, 0 < |x| → 0 < |y| → AsympLe y x → AsympLe x⁻¹ y⁻¹ := by
      rintro x y hx hy ⟨q, hq, hle⟩
      refine ⟨q, hq, ?_⟩
      rw [abs_inv, abs_inv, inv_le_iff_one_le_mul₀ hx]
      calc (1 : K) = |y| * |y|⁻¹ := (mul_inv_cancel₀ hy.ne').symm
        _ ≤ ((q : K) * |x|) * |y|⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hy.le)
        _ = (q : K) * |y|⁻¹ * |x| := by ring
    exact ⟨aux (abs_pos.mpr ha0) (abs_pos.mpr hb0) h.2,
      aux (abs_pos.mpr hb0) (abs_pos.mpr ha0) h.1⟩

/-- Division compatibility of `AsympEq`. -/
theorem AsympEq.div {a₁ b₁ a₂ b₂ : K} (h₁ : AsympEq a₁ b₁) (h₂ : AsympEq a₂ b₂) :
    AsympEq (a₁ / a₂) (b₁ / b₂) := by simpa only [div_eq_mul_inv] using h₁.mul h₂.inv

/-- For `b ≠ 0`, `a / b ≃ 1` if and only if `a ≃ b`. -/
theorem asympEq_div_one_iff {a b : K} (hb : b ≠ 0) : AsympEq (a / b) 1 ↔ AsympEq a b :=
  ⟨fun h ↦ by simpa [div_mul_cancel₀ a hb] using h.mul (.refl b),
   fun h ↦ by simpa [div_self hb] using h.div (.refl b)⟩

end OrderedFieldAsymptotics

/-! ### Path concatenation and subset restriction operators -/

section CombinatorialRestriction

variable {V K : Type*}

/-- Concatenation of two paths sharing an endpoint. -/
def appendPath {m n : ℕ} (γ₁ : Fin (m + 1) → V) (γ₂ : Fin (n + 1) → V) :
    Fin (m + n + 1) → V := fun k ↦
  if hk : k.1 ≤ m then γ₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ else γ₂ ⟨k.1 - m, by omega⟩

theorem appendPath_apply_le {m n : ℕ} (γ₁ : Fin (m + 1) → V) (γ₂ : Fin (n + 1) → V)
    {k : Fin (m + n + 1)} (hk : k.1 ≤ m) :
    appendPath γ₁ γ₂ k = γ₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ := by simp [appendPath, hk]

theorem appendPath_apply_gt {m n : ℕ} (γ₁ : Fin (m + 1) → V) (γ₂ : Fin (n + 1) → V)
    {k : Fin (m + n + 1)} (hk : m < k.1) :
    appendPath γ₁ γ₂ k = γ₂ ⟨k.1 - m, by omega⟩ := by simp [appendPath, not_le.mpr hk]

@[simp] theorem appendPath_zero {m n : ℕ} (γ₁ : Fin (m + 1) → V) (γ₂ : Fin (n + 1) → V) :
    appendPath γ₁ γ₂ 0 = γ₁ 0 := by simp [appendPath]

@[simp] theorem appendPath_last {m n : ℕ} (γ₁ : Fin (m + 1) → V) (γ₂ : Fin (n + 1) → V)
    (hjoin : γ₁ (Fin.last m) = γ₂ 0) :
    appendPath γ₁ γ₂ (Fin.last (m + n)) = γ₂ (Fin.last n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [appendPath, Fin.last] using hjoin
  · have hnot : ¬ (m + n ≤ m) := by omega
    simp [appendPath, Fin.last, hnot]

/-- Canonical restriction `π_U : (V → K) → (U → K)` to a subset `U : Set V`. -/
def projSub (U : Set V) (f : V → K) (x : U) : K := f x
theorem projSub_def (U : Set V) (f : V → K) (x : U) : projSub U f x = f x := by rfl

@[simp, grind =] theorem projSub_apply (U : Set V) (f : V → K) (x : U) : projSub U f x = f x := by
  rfl

end CombinatorialRestriction

section SubsetOperators

variable {V K : Type*} [Field K]

/-- Extension by zero `ι_U : (U → K) → (V → K)` outside `U : Set V`. -/
noncomputable def extZero (U : Set V) (g : U → K) (x : V) : K := by
  classical exact if hx : x ∈ U then g ⟨x, hx⟩ else 0

theorem extZero_def (U : Set V) (g : U → K) (x : V) :
    extZero U g x = (by classical exact if hx : x ∈ U then g ⟨x, hx⟩ else 0) := by rfl

@[simp, grind =] theorem extZero_coe (U : Set V) (g : U → K) (x : U) : extZero U g x = g x := by
  classical simp [extZero_def, x.2]

theorem extZero_of_mem (U : Set V) (g : U → K) {x : V} (hx : x ∈ U) :
    extZero U g x = g ⟨x, hx⟩ := by classical simp [extZero_def, hx]

theorem extZero_of_notMem (U : Set V) (g : U → K) {x : V} (hx : x ∉ U) :
    extZero U g x = 0 := by classical simp [extZero_def, hx]

@[simp] theorem projSub_extZero (U : Set V) (g : U → K) : projSub U (extZero U g) = g := by
  ext x; simp

/-- Restricted operator `A_U = π_U ∘ A ∘ ι_U` on `U → K`. -/
noncomputable def restrictOp (U : Set V) (A : (V → K) → (V → K)) : (U → K) → (U → K) :=
  projSub U ∘ A ∘ extZero U

theorem restrictOp_def (U : Set V) (A : (V → K) → (V → K)) :
    restrictOp U A = projSub U ∘ A ∘ extZero U := by rfl

@[simp, grind =] theorem restrictOp_apply (U : Set V) (A : (V → K) → (V → K)) (g : U → K) (x : U) :
    restrictOp U A g x = A (extZero U g) x := by rfl

/-- The vertex weight `b(x) = ∑ᶠ y, b x y`. -/
noncomputable def vertexWeight (b : V → V → K) (x : V) : K := ∑ᶠ y, b x y
theorem vertexWeight_def (b : V → V → K) (x : V) : vertexWeight b x = ∑ᶠ y, b x y := by rfl

/-- The subset weight `b(U) = ∑ᶠ z ∈ U, b(z)`. -/
noncomputable def setWeight (b : V → V → K) (U : Set V) : K := ∑ᶠ z ∈ U, vertexWeight b z
theorem setWeight_def (b : V → V → K) (U : Set V) : setWeight b U = ∑ᶠ z ∈ U, vertexWeight b z := by
  rfl

@[simp] theorem setWeight_singleton (b : V → V → K) (x : V) :
    setWeight b {x} = vertexWeight b x := finsum_mem_singleton

end SubsetOperators

/-! ### Weighted graphs, paths, connectivity, local finiteness, and vertex weights -/

section WeightedGraphDefs

variable {V K : Type*} [Field K] [LinearOrder K]

/-- A symmetric nonnegative edge-weight function `b : V → V → K` with vanishing diagonal. -/
def IsWeightedGraph (b : V → V → K) : Prop :=
  (∀ x y, 0 ≤ b x y) ∧ (∀ x y, b x y = b y x) ∧ (∀ x, b x x = 0)

theorem isWeightedGraph_def (b : V → V → K) :
    IsWeightedGraph b = ((∀ x y, 0 ≤ b x y) ∧ (∀ x y, b x y = b y x) ∧ ∀ x, b x x = 0) := by rfl

theorem isWeightedGraph_iff {b : V → V → K} :
    IsWeightedGraph b ↔ (∀ x y, 0 ≤ b x y) ∧ (∀ x y, b x y = b y x) ∧ ∀ x, b x x = 0 := .rfl

/-- Edge weights of a weighted graph are nonnegative. -/
theorem IsWeightedGraph.nonneg {b : V → V → K} (hb : IsWeightedGraph b) (x y : V) :
    0 ≤ b x y := hb.1 x y

/-- Edge weights of a weighted graph are symmetric. -/
theorem IsWeightedGraph.symm {b : V → V → K} (hb : IsWeightedGraph b) (x y : V) :
    b x y = b y x := hb.2.1 x y

/-- Diagonal weights of a weighted graph vanish (no self-loops). -/
theorem IsWeightedGraph.diag_eq_zero {b : V → V → K} (hb : IsWeightedGraph b) (x : V) :
    b x x = 0 := hb.2.2 x

/-- Adjacency `x ~ y` in a weighted graph: `0 < b x y`. -/
def GraphAdj (b : V → V → K) (x y : V) : Prop := 0 < b x y
theorem graphAdj_def (b : V → V → K) (x y : V) : GraphAdj b x y = (0 < b x y) := by rfl

@[simp, grind =] theorem graphAdj_iff {b : V → V → K} {x y : V} : GraphAdj b x y ↔ 0 < b x y :=
  .rfl

/-- Symmetry of adjacency in a weighted graph. -/
theorem GraphAdj.symm {b : V → V → K} (hb : IsWeightedGraph b) {x y : V} (h : GraphAdj b x y) :
    GraphAdj b y x := by rwa [graphAdj_iff, hb.symm y x]

/-- Adjacent vertices in a weighted graph are distinct. -/
theorem GraphAdj.ne {b : V → V → K} (hb : IsWeightedGraph b) {x y : V} (h : GraphAdj b x y) :
    x ≠ y := by rintro rfl; rw [graphAdj_iff, hb.diag_eq_zero] at h; exact lt_irrefl 0 h

/-- An undirected path `γ : Fin (n + 1) → V` inside `U : Set V` with respect to `b`. -/
def IsGraphPath (b : V → V → K) (U : Set V) {n : ℕ} (γ : Fin (n + 1) → V) : Prop :=
  (∀ i, γ i ∈ U) ∧ ∀ i : Fin n, GraphAdj b (γ i.castSucc) (γ i.succ)

theorem isGraphPath_def (b : V → V → K) (U : Set V) {n : ℕ} (γ : Fin (n + 1) → V) :
    IsGraphPath b U γ = ((∀ i, γ i ∈ U) ∧ ∀ i : Fin n, GraphAdj b (γ i.castSucc) (γ i.succ)) := by
  rfl

@[grind =]
theorem isGraphPath_iff {b : V → V → K} {U : Set V} {n : ℕ} {γ : Fin (n + 1) → V} :
    IsGraphPath b U γ ↔ (∀ i, γ i ∈ U) ∧ ∀ i : Fin n, GraphAdj b (γ i.castSucc) (γ i.succ) :=
  .rfl

@[simp]
theorem isGraphPath_zero {b : V → V → K} {U : Set V} {γ : Fin 1 → V} :
    IsGraphPath b U γ ↔ γ 0 ∈ U := by
  simp [isGraphPath_iff, Fin.forall_fin_one]

theorem IsGraphPath.mem {b : V → V → K} {U : Set V} {n : ℕ} {γ : Fin (n + 1) → V}
    (hγ : IsGraphPath b U γ) (i : Fin (n + 1)) : γ i ∈ U := hγ.1 i

theorem IsGraphPath.adj {b : V → V → K} {U : Set V} {n : ℕ} {γ : Fin (n + 1) → V}
    (hγ : IsGraphPath b U γ) (i : Fin n) : GraphAdj b (γ i.castSucc) (γ i.succ) := hγ.2 i

/-- Subset monotonicity of `IsGraphPath`. -/
theorem IsGraphPath.mono {b : V → V → K} {U W : Set V} (hUW : U ⊆ W) {n : ℕ}
    {γ : Fin (n + 1) → V} (hγ : IsGraphPath b U γ) : IsGraphPath b W γ :=
  ⟨fun i ↦ hUW (hγ.1 i), hγ.2⟩

/-- Reversal of a path in a weighted graph. -/
theorem IsGraphPath.reverse {b : V → V → K} (hb : IsWeightedGraph b) {U : Set V} {n : ℕ}
    {γ : Fin (n + 1) → V} (hγ : IsGraphPath b U γ) :
    IsGraphPath b U (fun i ↦ γ i.rev) := by
  refine ⟨fun i ↦ hγ.1 i.rev, fun i ↦ ?_⟩
  let j : Fin n := i.rev
  have hc : i.castSucc.rev = j.succ := by ext; simp [j, Fin.rev]; omega
  have hs : i.succ.rev = j.castSucc := by ext; simp [j, Fin.rev]
  dsimp; rw [hc, hs]; exact (hγ.2 j).symm hb

/-- Concatenating two `U`-paths `γ₁, γ₂` with `γ₁ (Fin.last m) = γ₂ 0` produces a `U`-path. -/
theorem IsGraphPath.append {b : V → V → K} {U : Set V} {m n : ℕ} {γ₁ : Fin (m + 1) → V}
    {γ₂ : Fin (n + 1) → V} (h₁ : IsGraphPath b U γ₁) (h₂ : IsGraphPath b U γ₂)
    (hjoin : γ₁ (Fin.last m) = γ₂ 0) :
    IsGraphPath b U (appendPath γ₁ γ₂) := by
  refine ⟨fun k ↦ by dsimp [appendPath]; split_ifs <;> [exact h₁.1 _; exact h₂.1 _], fun k ↦ ?_⟩
  by_cases hk : k.1 < m
  · have hk1 : k.1 + 1 ≤ m := hk; have hk0 : k.1 ≤ m := hk.le
    simpa [appendPath, hk0, hk1, Fin.succ] using h₁.2 ⟨k.1, hk⟩
  · push Not at hk
    have hk_lt : k.1 - m < n := by omega
    have hsucc : ¬ (k.1 + 1 ≤ m) := by omega
    by_cases hkeq : k.1 = m
    · have hk0 : k.1 ≤ m := hkeq.le
      have h0n : 0 < n := by omega
      have hlast : γ₁ ⟨k.1, Nat.lt_succ_of_le hk0⟩ = γ₂ 0 :=
        (congrArg γ₁ (@Fin.ext (m + 1) ⟨k.1, Nat.lt_succ_of_le hk0⟩ (Fin.last m) hkeq)).trans hjoin
      have hsub0 : k.1 + 1 - m = 1 := by omega
      simpa [appendPath, hk0, hsucc, Fin.succ, hlast, hsub0] using h₂.2 ⟨0, h0n⟩
    · have hknot : ¬ (k.1 ≤ m) := by omega
      have hsub : k.1 + 1 - m = (k.1 - m) + 1 := by omega
      simpa [appendPath, hknot, hsucc, Fin.succ, hsub] using h₂.2 ⟨k.1 - m, hk_lt⟩

/-- A weighted graph is *connected* if every pair of vertices is joined by a path in `Set.univ`. -/
def IsConnectedGraph (b : V → V → K) : Prop :=
  ∀ x y : V, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
    γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b Set.univ γ

theorem isConnectedGraph_def (b : V → V → K) :
    IsConnectedGraph b = ∀ x y : V, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b Set.univ γ := by rfl

theorem isConnectedGraph_iff {b : V → V → K} :
    IsConnectedGraph b ↔ ∀ x y : V, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b Set.univ γ := .rfl

theorem IsConnectedGraph.exists_path {b : V → V → K} (hc : IsConnectedGraph b) (x y : V) :
    ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b Set.univ γ := hc x y

/-- A subset `U : Set V` is *connected* if every pair of vertices in `U` is joined by a path in
`U`. -/
def IsConnectedSubset (b : V → V → K) (U : Set V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
    γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ

theorem isConnectedSubset_def (b : V → V → K) (U : Set V) :
    IsConnectedSubset b U = ∀ x ∈ U, ∀ y ∈ U, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ := by rfl

theorem isConnectedSubset_iff {b : V → V → K} {U : Set V} :
    IsConnectedSubset b U ↔ ∀ x ∈ U, ∀ y ∈ U, ∃ (n : ℕ) (γ : Fin (n + 1) → V),
      γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ := .rfl

theorem IsConnectedSubset.exists_path {b : V → V → K} {U : Set V} (hc : IsConnectedSubset b U)
    {x : V} (hx : x ∈ U) {y : V} (hy : y ∈ U) :
    ∃ (n : ℕ) (γ : Fin (n + 1) → V), γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ :=
  hc x hx y hy

/-- `Set.univ` is a connected subset if and only if `b` is a connected graph. -/
@[simp] theorem isConnectedSubset_univ_iff {b : V → V → K} :
    IsConnectedSubset b Set.univ ↔ IsConnectedGraph b := by
  simp [IsConnectedSubset, IsConnectedGraph]

/-- Every singleton `{x₀}` is a connected subset (via the length-`0` path). -/
theorem isConnectedSubset_singleton (b : V → V → K) (x₀ : V) : IsConnectedSubset b {x₀} := by
  rintro u hu v hv; rw [Set.mem_singleton_iff] at hu hv
  exact ⟨0, fun _ ↦ x₀, hu.symm, hv.symm, fun _ ↦ Set.mem_singleton x₀, fun i ↦ i.elim0⟩

/-- A graph `b` is *locally finite* if each vertex has only finitely many adjacent vertices. -/
def IsLocallyFiniteGraph (b : V → V → K) : Prop := ∀ x : V, {y : V | GraphAdj b x y}.Finite
theorem isLocallyFiniteGraph_def (b : V → V → K) :
    IsLocallyFiniteGraph b = ∀ x : V, {y : V | GraphAdj b x y}.Finite := by rfl

theorem isLocallyFiniteGraph_iff {b : V → V → K} :
    IsLocallyFiniteGraph b ↔ ∀ x : V, {y : V | GraphAdj b x y}.Finite := .rfl

/-- Every vertex in a locally finite graph has a finite set of adjacent neighbors. -/
theorem IsLocallyFiniteGraph.finite_adj {b : V → V → K} (hlf : IsLocallyFiniteGraph b) (x : V) :
    {y : V | GraphAdj b x y}.Finite := hlf x

/-- Standing graph assumption: `b` is a connected, locally finite weighted graph over `K`. -/
def IsOrderedFieldGraph (b : V → V → K) : Prop :=
  IsWeightedGraph b ∧ IsConnectedGraph b ∧ IsLocallyFiniteGraph b

theorem isOrderedFieldGraph_def (b : V → V → K) :
    IsOrderedFieldGraph b = (IsWeightedGraph b ∧ IsConnectedGraph b ∧ IsLocallyFiniteGraph b) := by
  rfl

theorem isOrderedFieldGraph_iff {b : V → V → K} :
    IsOrderedFieldGraph b ↔ IsWeightedGraph b ∧ IsConnectedGraph b ∧ IsLocallyFiniteGraph b := .rfl

theorem IsOrderedFieldGraph.isWeighted {b : V → V → K} (hg : IsOrderedFieldGraph b) :
    IsWeightedGraph b := hg.1

theorem IsOrderedFieldGraph.isConnected {b : V → V → K} (hg : IsOrderedFieldGraph b) :
    IsConnectedGraph b := hg.2.1

theorem IsOrderedFieldGraph.isLocallyFinite {b : V → V → K} (hg : IsOrderedFieldGraph b) :
    IsLocallyFiniteGraph b := hg.2.2

/-- For a weighted graph, the support of `b x` is `{y | GraphAdj b x y}`. -/
theorem support_weight_eq_adj {b : V → V → K} (hb : IsWeightedGraph b) (x : V) :
    Function.support (b x) = {y : V | GraphAdj b x y} := by
  ext y; exact ⟨fun hy ↦ (hb.nonneg x y).lt_of_ne' hy, fun hy ↦ hy.ne'⟩

/-- In a locally finite weighted graph, `b x` has finite support. -/
theorem hasFiniteSupport_weight {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x : V) : Function.HasFiniteSupport (b x) := by
  rw [Function.HasFiniteSupport, support_weight_eq_adj hb]; exact hlf x

/-- Finite-sum representation of `vertexWeight b x` over `(hlf.finite_adj x).toFinset`. -/
theorem vertexWeight_eq_sum {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x : V) :
    vertexWeight b x = ∑ y ∈ (hlf.finite_adj x).toFinset, b x y :=
  finsum_eq_sum_of_support_subset _ (by rw [support_weight_eq_adj hb, Set.Finite.coe_toFinset])

end WeightedGraphDefs

section VertexWeightOrder

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Vertex weights of a weighted graph are nonnegative. -/
theorem vertexWeight_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (x : V) :
    0 ≤ vertexWeight b x := finsum_nonneg (hb.nonneg x)

/-- Every individual edge weight `b x y` is bounded above by `vertexWeight b x`. -/
theorem le_vertexWeight {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    (x y : V) : b x y ≤ vertexWeight b x :=
  single_le_finsum y (hasFiniteSupport_weight hb hlf x) (hb.nonneg x)

/-- `vertexWeight b x = 0` if and only if all incident weights `b x y` vanish. -/
theorem vertexWeight_eq_zero_iff {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x : V) :
    vertexWeight b x = 0 ↔ ∀ y, b x y = 0 :=
  ⟨fun h0 y ↦ le_antisymm (h0 ▸ le_vertexWeight hb hlf x y) (hb.nonneg x y),
   fun h ↦ finsum_eq_zero_of_forall_eq_zero h⟩

/-- On a nontrivial connected locally finite weighted graph, every vertex has positive weight. -/
theorem vertexWeight_pos [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b) (x : V) :
    0 < vertexWeight b x := by
  obtain ⟨z, hzx⟩ := exists_ne x
  obtain ⟨n, γ, hγ0, hγn, hpath⟩ := hg.isConnected.exists_path x z
  rcases eq_or_ne n 0 with rfl | hn
  · exact False.elim (hzx (hγn.symm.trans hγ0))
  · have h0 := hpath.adj ⟨0, Nat.pos_of_ne_zero hn⟩
    change GraphAdj b (γ 0) _ at h0; rw [hγ0] at h0
    exact h0.trans_le (le_vertexWeight hg.isWeighted hg.isLocallyFinite x _)

end VertexWeightOrder

end Papers.arxiv_2406_17344

end
