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

public import Papers.arxiv_2406_17344.OrderedFieldGraph
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Graph Weights, Transition Operators, and Path-Sum Expansions

This module formalizes normalized edge weights, full and subset-restricted transition operators,
iterated transition matrix elements, reversibility, Chapman–Kolmogorov identities, Archimedean
valuation bounds, and path-sum formulas for locally finite weighted graphs over ordered fields:

1. **Normalized weights and transition operators**:
   `normWeight`, `transOp`, `normWeightPow`, `restrictTransOp`, and `restrictNormWeightPow`.
2. **Bounds, Archimedean valuation membership, Chapman–Kolmogorov, and reversibility**:
   `normWeight_le_one`, `normWeight_mem_archimedean`, `restrictNormWeightPow_le_one`,
   `restrictNormWeightPow_mem_archimedean`, `restrictNormWeightPow_add`, `normWeightPow_add`,
   `vertexWeight_mul_restrictNormWeightPow_comm`, and `vertexWeight_mul_normWeightPow_comm`.
3. **Path-sum representations and subset row-sum bounds**:
   `restrictNormWeightPow_eq_finsum_isGraphPath`, `normWeightPow_eq_finsum_isGraphPath`,
   `normWeightPow_eq_finsum_tuple`, `normWeightPow_succ_succ_eq_finsum`,
   `finsum_normWeight_sub_le_one`, and `finsum_normWeight_sub_lt_one_iff`.

## Main declarations

- `normWeight`, `transOp`, `normWeightPow`, `restrictTransOp`, `restrictNormWeightPow`
- `normWeight_le_one`, `normWeight_mem_archimedean`, `finsum_normWeight_eq_one`,
  `restrictNormWeightPow_nonneg`, `restrictNormWeightPow_le_one`,
  `restrictNormWeightPow_mem_archimedean`, `normWeightPow_le_one`,
  `normWeightPow_mem_archimedean`
- `restrictNormWeightPow_add`, `normWeightPow_add`,
  `vertexWeight_mul_restrictNormWeightPow_comm`, `vertexWeight_mul_normWeightPow_comm`
- `restrictNormWeightPow_eq_finsum_isGraphPath`, `normWeightPow_eq_finsum_isGraphPath`,
  `normWeightPow_eq_finsum_tuple`, `normWeightPow_succ_succ_eq_finsum`,
  `finsum_normWeight_sub_le_one`, `finsum_normWeight_sub_lt_one_iff`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.1, lines 181–203 and
  246–251):
  - Lines 181–203 (`p(x, y)`, `P`, `p^{(n)}(x, y)`): `normWeight`, `transOp`, `normWeightPow`,
    `normWeightPow_eq_finsum_tuple`, `normWeightPow_succ_succ_eq_finsum`,
    `vertexWeight_mul_normWeightPow_comm`.
  - Lines 246–251 (`P_U`, `p_U^{(n)}(x, y)`, subset row sums): `restrictTransOp`,
    `restrictNormWeightPow`, `restrictNormWeightPow_eq_finsum_isGraphPath`,
    `finsum_normWeight_sub_le_one`, `finsum_normWeight_sub_lt_one_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17344

/-! ### Normalized weights, transition operators, and restricted transition powers -/

section TransitionDefs

variable {V K : Type*} [Field K]

/-- Normalized transition weight `p(x, y) = b(x, y) / b(x)`. -/
noncomputable def normWeight (b : V → V → K) (x y : V) : K := b x y / vertexWeight b x
theorem normWeight_def (b : V → V → K) (x y : V) : normWeight b x y = b x y / vertexWeight b x := by
  rfl

/-- Transition operator `P f (x) = ∑ᶠ y, f y * p(x, y)`. -/
noncomputable def transOp (b : V → V → K) (f : V → K) (x : V) : K := ∑ᶠ y, f y * normWeight b x y
theorem transOp_def (b : V → V → K) (f : V → K) (x : V) :
    transOp b f x = ∑ᶠ y, f y * normWeight b x y := by rfl

/-- Matrix elements `p^{(n)}(x, y) = (P^n 1_y)(x)` of iterated transition operators. -/
noncomputable def normWeightPow (b : V → V → K) (n : ℕ) (x y : V) : K := by
  classical exact ((transOp b)^[n] (Pi.single y 1)) x

theorem normWeightPow_def (b : V → V → K) (n : ℕ) (x y : V) :
    normWeightPow b n x y = (by classical exact ((transOp b)^[n] (Pi.single y 1)) x) := by rfl

@[simp] theorem normWeightPow_zero_self (b : V → V → K) (x : V) : normWeightPow b 0 x x = 1 := by
  classical simp [normWeightPow_def]

theorem normWeightPow_zero_of_ne (b : V → V → K) {x y : V} (h : x ≠ y) :
    normWeightPow b 0 x y = 0 := by classical simp [normWeightPow_def, h]

/-- Step recurrence `p^{(n + 1)}(x, y) = ∑ᶠ z, p(x, z) * p^{(n)}(z, y)`. -/
theorem normWeightPow_succ (b : V → V → K) (n : ℕ) (x y : V) :
    normWeightPow b (n + 1) x y = ∑ᶠ z, normWeight b x z * normWeightPow b n z y := by
  classical simp only [normWeightPow_def, Function.iterate_succ_apply', transOp_def, mul_comm]

@[simp] theorem normWeightPow_one (b : V → V → K) (x y : V) :
    normWeightPow b 1 x y = normWeight b x y := by
  classical
  rw [normWeightPow_succ]
  have h : ∀ z, normWeight b x z * normWeightPow b 0 z y =
      if z = y then normWeight b x y else 0 := fun z ↦ by
    rcases eq_or_ne z y with rfl | hne <;> simp [normWeightPow_zero_of_ne, *]
  simp_rw [h, ← finsum_eq_if, finsum_cond_eq_left]

/-- Restricted transition operator `P_U = π_U ∘ P ∘ ι_U`. -/
noncomputable def restrictTransOp (b : V → V → K) (U : Set V) : (U → K) → (U → K) :=
  restrictOp U (transOp b)

theorem restrictTransOp_def (b : V → V → K) (U : Set V) :
    restrictTransOp b U = restrictOp U (transOp b) := by rfl

/-- Evaluation of `restrictTransOp b U` as a sum over `U`. -/
theorem restrictTransOp_apply (b : V → V → K) (U : Set V) (g : U → K) (x : U) :
    restrictTransOp b U g x = ∑ᶠ y : U, g y * normWeight b x y := by
  symm
  calc (∑ᶠ y : U, g y * normWeight b x y)
      = ∑ᶠ y : U, extZero U g y * normWeight b x y := finsum_congr fun y ↦ by simp
    _ = ∑ᶠ z ∈ U, extZero U g z * normWeight b x z := by
        rw [finsum_set_coe_eq_finsum_mem U (f := fun z ↦ extZero U g z * normWeight b x z)]
    _ = ∑ᶠ z, extZero U g z * normWeight b x z := by
        rw [finsum_mem_def]
        refine finsum_congr fun y ↦ ?_
        by_cases hy : y ∈ U
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, extZero_of_notMem U g hy]
    _ = restrictTransOp b U g x := by simp [restrictTransOp_def, transOp_def]

/-- Matrix elements `p_U^{(n)}(x, y) = (P_U^n 1_y)(x)` of restricted transition powers. -/
noncomputable def restrictNormWeightPow (b : V → V → K) (U : Set V) (n : ℕ) (x y : U) : K := by
  classical exact ((restrictTransOp b U)^[n] (Pi.single y 1)) x

theorem restrictNormWeightPow_def (b : V → V → K) (U : Set V) (n : ℕ) (x y : U) :
    restrictNormWeightPow b U n x y =
      (by classical exact ((restrictTransOp b U)^[n] (Pi.single y 1)) x) := by rfl

@[simp] theorem restrictNormWeightPow_zero_self (b : V → V → K) (U : Set V) (x : U) :
    restrictNormWeightPow b U 0 x x = 1 := by classical simp [restrictNormWeightPow_def]

theorem restrictNormWeightPow_zero_of_ne (b : V → V → K) (U : Set V) {x y : U} (h : x ≠ y) :
    restrictNormWeightPow b U 0 x y = 0 := by classical simp [restrictNormWeightPow_def, h]

/-- Step recurrence `p_U^{(n + 1)}(x, y) = ∑ᶠ z : U, p(x, z) * p_U^{(n)}(z, y)`. -/
theorem restrictNormWeightPow_succ (b : V → V → K) (U : Set V) (n : ℕ) (x y : U) :
    restrictNormWeightPow b U (n + 1) x y =
      ∑ᶠ z : U, normWeight b x z * restrictNormWeightPow b U n z y := by
  classical
  simp only [restrictNormWeightPow_def, Function.iterate_succ_apply', restrictTransOp_apply,
    mul_comm]

/-- One-step restricted transition element `p_U^{(1)}(x, y) = p(x, y)`. -/
@[simp] theorem restrictNormWeightPow_one (b : V → V → K) (U : Set V) (x y : U) :
    restrictNormWeightPow b U 1 x y = normWeight b x y := by
  classical
  rw [restrictNormWeightPow_succ]
  have h : ∀ z : U, normWeight b x z * restrictNormWeightPow b U 0 z y =
      if z = y then normWeight b x y else 0 := fun z ↦ by
    rcases eq_or_ne z y with rfl | hne <;> simp [restrictNormWeightPow_zero_of_ne, *]
  simp_rw [h, ← finsum_eq_if, finsum_cond_eq_left]

/-- `normWeightPow` agrees with `restrictNormWeightPow` on `Set.univ`. -/
theorem normWeightPow_eq_restrictNormWeightPow_univ (b : V → V → K) (n : ℕ) (x y : V) :
    normWeightPow b n x y =
      restrictNormWeightPow b Set.univ n ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩ := by
  induction n generalizing x with
  | zero =>
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hne' : (⟨x, Set.mem_univ x⟩ : (Set.univ : Set V)) ≠ ⟨y, Set.mem_univ y⟩ :=
        fun h ↦ hne (congrArg Subtype.val h)
      simp [normWeightPow_zero_of_ne b hne, restrictNormWeightPow_zero_of_ne b Set.univ hne']
  | succ n ih =>
    rw [normWeightPow_succ, restrictNormWeightPow_succ,
      ← finsum_comp_equiv (Equiv.Set.univ V).symm]
    exact finsum_congr fun z ↦ by rw [ih z]; rfl

end TransitionDefs

/-! ### Finite support and Chapman–Kolmogorov identities -/

section TransitionSupport

variable {V K : Type*} [Field K] [LinearOrder K]

/-- Normalized weights vanish on the diagonal. -/
theorem normWeight_diag_eq_zero {b : V → V → K} (hb : IsWeightedGraph b) (x : V) :
    normWeight b x x = 0 := by simp [normWeight_def, hb.diag_eq_zero]

/-- In a locally finite weighted graph, `normWeight b x` has finite support. -/
theorem hasFiniteSupport_normWeight {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x : V) : Function.HasFiniteSupport (normWeight b x) :=
  (hasFiniteSupport_weight hb hlf x).subset fun y hy ↦ by
    rw [Function.mem_support] at hy ⊢; intro h0; exact hy (by simp [normWeight_def, h0])

/-- In a locally finite weighted graph, `y ↦ restrictNormWeightPow b U n x y` has finite support. -/
theorem hasFiniteSupport_restrictNormWeightPow {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x : U) :
    Function.HasFiniteSupport (restrictNormWeightPow b U n x) := by
  classical
  induction n generalizing x with
  | zero =>
    refine (Set.finite_singleton x).subset fun y hy ↦ ?_
    by_contra hxy; exact hy (restrictNormWeightPow_zero_of_ne b U (Ne.symm hxy))
  | succ n ih =>
    have hN : {z : U | normWeight b x z ≠ 0}.Finite :=
      (hasFiniteSupport_normWeight hb hlf x).preimage Subtype.coe_injective.injOn
    let S := hN.toFinset.biUnion fun z ↦ (ih z).toFinset
    refine S.finite_toSet.subset fun y hy ↦ ?_
    rw [Finset.coe_biUnion, Set.mem_iUnion₂]
    by_contra hall; push Not at hall; apply hy
    rw [restrictNormWeightPow_succ]
    refine finsum_eq_zero_of_forall_eq_zero fun z ↦ ?_
    by_cases hz : z ∈ hN.toFinset
    · have hnot := hall z hz
      rw [Finset.mem_coe, (ih z).mem_toFinset, Function.mem_support, not_not] at hnot
      simp [hnot]
    · have hp0 : normWeight b x z = 0 := by by_contra hp; exact hz (hN.mem_toFinset.mpr hp)
      simp [hp0]

/-- In a locally finite weighted graph, `y ↦ normWeightPow b n x y` has finite support. -/
theorem hasFiniteSupport_normWeightPow {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x : V) :
    Function.HasFiniteSupport (normWeightPow b n x) := by
  refine ((hasFiniteSupport_restrictNormWeightPow hb hlf Set.univ n
    ⟨x, Set.mem_univ x⟩).image Subtype.val).subset fun y hy ↦ ?_
  exact ⟨⟨y, Set.mem_univ y⟩, by simpa [normWeightPow_eq_restrictNormWeightPow_univ] using hy, rfl⟩

/-- Chapman–Kolmogorov identity for `restrictNormWeightPow`. -/
theorem restrictNormWeightPow_add {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (m n : ℕ) (x y : U) :
    restrictNormWeightPow b U (m + n) x y =
      ∑ᶠ z : U, restrictNormWeightPow b U m x z * restrictNormWeightPow b U n z y := by
  classical
  induction m generalizing x with
  | zero =>
    rw [zero_add]
    have h : ∀ z : U, restrictNormWeightPow b U 0 x z * restrictNormWeightPow b U n z y =
        if z = x then restrictNormWeightPow b U n x y else 0 := fun z ↦ by
      rcases eq_or_ne z x with rfl | hne
      · simp
      · simp [restrictNormWeightPow_zero_of_ne b U hne.symm, hne]
    simp_rw [h, ← finsum_eq_if, finsum_cond_eq_left]
  | succ m ih =>
    rw [Nat.succ_add, restrictNormWeightPow_succ]
    have hN : {w : U | normWeight b x w ≠ 0}.Finite :=
      (hasFiniteSupport_normWeight hb hlf x).preimage Subtype.coe_injective.injOn
    let A := hN.toFinset
    let B := A.biUnion fun w ↦ (hasFiniteSupport_restrictNormWeightPow hb hlf U m w).toFinset
    have h1 : (∑ᶠ w : U, normWeight b x w * restrictNormWeightPow b U (m + n) w y) =
        ∑ w ∈ A, normWeight b x w *
          ∑ z ∈ B, restrictNormWeightPow b U m w z * restrictNormWeightPow b U n z y := by
      rw [finsum_eq_sum_of_support_subset _ (s := A)]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [ih w, finsum_eq_sum_of_support_subset _ (s := B)]
        exact fun z hz ↦ Finset.mem_biUnion.mpr ⟨w, hw,
          (hasFiniteSupport_restrictNormWeightPow hb hlf U m w).mem_toFinset.mpr
            (left_ne_zero_of_mul hz)⟩
      · exact fun w hw ↦ hN.mem_toFinset.mpr (left_ne_zero_of_mul hw)
    have h2 : (∑ᶠ z : U, restrictNormWeightPow b U (m + 1) x z * restrictNormWeightPow b U n z y) =
        ∑ z ∈ B, (∑ w ∈ A, normWeight b x w * restrictNormWeightPow b U m w z) *
          restrictNormWeightPow b U n z y := by
      rw [finsum_eq_sum_of_support_subset _ (s := B)]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        congr 1; rw [restrictNormWeightPow_succ]
        exact finsum_eq_sum_of_support_subset _ fun w hw ↦
          hN.mem_toFinset.mpr (left_ne_zero_of_mul hw)
      · intro z hz
        have hmz := left_ne_zero_of_mul hz
        rw [restrictNormWeightPow_succ] at hmz
        obtain ⟨w, hw⟩ : ∃ w : U, normWeight b x w * restrictNormWeightPow b U m w z ≠ 0 := by
          by_contra hall; push Not at hall; exact hmz (finsum_eq_zero_of_forall_eq_zero hall)
        exact Finset.mem_biUnion.mpr ⟨w, hN.mem_toFinset.mpr (left_ne_zero_of_mul hw),
          (hasFiniteSupport_restrictNormWeightPow hb hlf U m w).mem_toFinset.mpr
            (right_ne_zero_of_mul hw)⟩
    rw [h1, h2]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- Chapman–Kolmogorov identity `p^{(m + n)}(x, y) = ∑ᶠ z, p^{(m)}(x, z) * p^{(n)}(z, y)`. -/
theorem normWeightPow_add {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    (m n : ℕ) (x y : V) :
    normWeightPow b (m + n) x y = ∑ᶠ z, normWeightPow b m x z * normWeightPow b n z y := by
  simp_rw [normWeightPow_eq_restrictNormWeightPow_univ,
    restrictNormWeightPow_add hb hlf Set.univ m n]
  exact (finsum_comp_equiv (Equiv.Set.univ V).symm).symm

end TransitionSupport

/-! ### Positivity, valuation bounds, reversibility, and path-sum formulas -/

section TransitionOrder

variable {V K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Normalized weights are nonnegative. -/
theorem normWeight_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (x y : V) :
    0 ≤ normWeight b x y := div_nonneg (hb.nonneg x y) (vertexWeight_nonneg hb x)

/-- Normalized weights are at most `1`. -/
theorem normWeight_le_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x y : V) : normWeight b x y ≤ 1 := by
  rcases eq_or_ne (vertexWeight b x) 0 with h0 | hne
  · simp [normWeight_def, h0]
  · exact (div_le_one ((vertexWeight_nonneg hb x).lt_of_ne' hne)).mpr (le_vertexWeight hb hlf x y)

/-- Normalized weights take values in the Archimedean valuation subring `K_f`. -/
theorem normWeight_mem_archimedean {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x y : V) :
    normWeight b x y ∈ ValuationSubring.archimedean K :=
  ⟨1, by
    rw [abs_of_nonneg (normWeight_nonneg hb x y), Nat.cast_one]
    exact normWeight_le_one hb hlf x y⟩

/-- In a locally finite weighted graph, `0 < normWeight b x y` iff `GraphAdj b x y`. -/
theorem normWeight_pos_iff {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) {x y : V} :
    0 < normWeight b x y ↔ GraphAdj b x y := by
  rw [graphAdj_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ div_pos h (h.trans_le (le_vertexWeight hb hlf x y))⟩
  by_contra hnot; simp [normWeight_def, le_antisymm (not_lt.mp hnot) (hb.nonneg x y)] at h

/-- Multiplying `normWeight b x y` by `vertexWeight b x` recovers `b x y` unconditionally. -/
theorem vertexWeight_mul_normWeight {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x y : V) :
    vertexWeight b x * normWeight b x y = b x y := by
  rcases eq_or_ne (vertexWeight b x) 0 with h0 | hne
  · rw [h0, zero_mul, ((vertexWeight_eq_zero_iff hb hlf x).mp h0 y)]
  · exact mul_div_cancel₀ (b x y) hne

/-- Reversibility `b(x) p(x, y) = b(y) p(y, x)` of normalized weights. -/
theorem vertexWeight_mul_normWeight_comm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (x y : V) :
    vertexWeight b x * normWeight b x y = vertexWeight b y * normWeight b y x := by
  rw [vertexWeight_mul_normWeight hb hlf, vertexWeight_mul_normWeight hb hlf, hb.symm]

/-- Row sum `∑ᶠ y, p(x, y) = 1` on a nontrivial connected locally finite weighted graph. -/
theorem finsum_normWeight_eq_one [Nontrivial V] {b : V → V → K} (hg : IsOrderedFieldGraph b)
    (x : V) : (∑ᶠ y, normWeight b x y) = 1 := by
  have hpos := vertexWeight_pos hg x
  calc (∑ᶠ y, normWeight b x y) = (∑ᶠ y, b x y * (vertexWeight b x)⁻¹) := by
        simp only [normWeight_def, div_eq_mul_inv]
    _ = vertexWeight b x * (vertexWeight b x)⁻¹ := by rw [← finsum_mul, vertexWeight_def]
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- Finite-sum representation of `transOp b f x`. -/
theorem transOp_eq_sum {b : V → V → K} (hb : IsWeightedGraph b) (hlf : IsLocallyFiniteGraph b)
    (f : V → K) (x : V) :
    transOp b f x = ∑ y ∈ (hlf.finite_adj x).toFinset, f y * normWeight b x y := by
  refine finsum_eq_sum_of_support_subset _ fun y hy ↦ ?_
  rw [Set.Finite.coe_toFinset]
  exact (normWeight_pos_iff hb hlf).mp
    ((normWeight_nonneg hb x y).lt_of_ne' (right_ne_zero_of_mul hy))

/-- Nonnegativity of `restrictNormWeightPow`. -/
theorem restrictNormWeightPow_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (U : Set V)
    (n : ℕ) (x y : U) : 0 ≤ restrictNormWeightPow b U n x y := by
  induction n generalizing x with
  | zero => rcases eq_or_ne x y with rfl | hne <;> simp [restrictNormWeightPow_zero_of_ne, *]
  | succ n ih =>
    rw [restrictNormWeightPow_succ]
    exact finsum_nonneg fun z ↦ mul_nonneg (normWeight_nonneg hb x z) (ih z)

/-- Nonnegativity of `n`-step transition weights `p^{(n)}(x, y)`. -/
theorem normWeightPow_nonneg {b : V → V → K} (hb : IsWeightedGraph b) (n : ℕ) (x y : V) :
    0 ≤ normWeightPow b n x y := by
  rw [normWeightPow_eq_restrictNormWeightPow_univ]
  exact restrictNormWeightPow_nonneg hb Set.univ n _ _

/-- Subset row sum bound `∑ᶠ y : U, p(x, y) ≤ 1`. -/
theorem finsum_normWeight_sub_le_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (x : V) :
    (∑ᶠ y : U, normWeight b x y) ≤ 1 := by
  rw [finsum_set_coe_eq_finsum_mem U, finsum_mem_def]
  rcases eq_or_ne (vertexWeight b x) 0 with h0 | hne
  · have hp0 : normWeight b x = 0 := funext fun y ↦ by simp [normWeight_def, h0]
    simp [hp0]
  · have hsum1 : (∑ᶠ y, normWeight b x y) = 1 := by
      calc (∑ᶠ y, normWeight b x y) = (∑ᶠ y, b x y * (vertexWeight b x)⁻¹) := by
            simp only [normWeight_def, div_eq_mul_inv]
        _ = vertexWeight b x * (vertexWeight b x)⁻¹ := by rw [← finsum_mul, vertexWeight_def]
        _ = 1 := mul_inv_cancel₀ hne
    rw [← hsum1]
    refine finsum_le_finsum ((hasFiniteSupport_normWeight hb hlf x).subset
        fun y hy ↦ by rw [Function.mem_support] at hy ⊢; intro h0; exact hy (by simp [h0]))
      (hasFiniteSupport_normWeight hb hlf x) fun y ↦ ?_
    by_cases hy : y ∈ U
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, normWeight_nonneg hb x y]

/-- Restricted `n`-step transition weights satisfy `p_U^{(n)}(x, y) ≤ 1`. -/
theorem restrictNormWeightPow_le_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x y : U) :
    restrictNormWeightPow b U n x y ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rcases eq_or_ne x y with rfl | hne
    · simp
    · simp [restrictNormWeightPow_zero_of_ne b U hne]
  | succ n ih =>
    rw [restrictNormWeightPow_succ]
    have hfinU : Function.HasFiniteSupport (fun z : U ↦ normWeight b x z) :=
      (hasFiniteSupport_normWeight hb hlf x).preimage Subtype.coe_injective.injOn
    refine (finsum_le_finsum (hfinU.subset fun z hz ↦ left_ne_zero_of_mul hz) hfinU
      fun z ↦ ?_).trans (finsum_normWeight_sub_le_one hb hlf U x)
    exact mul_le_of_le_one_right (normWeight_nonneg hb x z) (ih z)

/-- Restricted `n`-step transition weights belong to `ValuationSubring.archimedean K`. -/
theorem restrictNormWeightPow_mem_archimedean {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x y : U) :
    restrictNormWeightPow b U n x y ∈ ValuationSubring.archimedean K :=
  ⟨1, by
    rw [abs_of_nonneg (restrictNormWeightPow_nonneg hb U n x y), Nat.cast_one]
    exact restrictNormWeightPow_le_one hb hlf U n x y⟩

/-- Full `n`-step transition weights satisfy `p^{(n)}(x, y) ≤ 1`. -/
theorem normWeightPow_le_one {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x y : V) :
    normWeightPow b n x y ≤ 1 := by
  rw [normWeightPow_eq_restrictNormWeightPow_univ]
  exact restrictNormWeightPow_le_one hb hlf Set.univ n _ _

/-- Full `n`-step transition weights belong to `ValuationSubring.archimedean K`. -/
theorem normWeightPow_mem_archimedean {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x y : V) :
    normWeightPow b n x y ∈ ValuationSubring.archimedean K :=
  ⟨1, by
    rw [abs_of_nonneg (normWeightPow_nonneg hb n x y), Nat.cast_one]
    exact normWeightPow_le_one hb hlf n x y⟩

/-- On a nontrivial connected locally finite weighted graph, `∑ᶠ y : U, p(x, y) < 1` if and only if
some vertex outside `U` is adjacent to `x`. -/
theorem finsum_normWeight_sub_lt_one_iff [Nontrivial V] {b : V → V → K}
    (hg : IsOrderedFieldGraph b) (U : Set V) (x : V) :
    (∑ᶠ y : U, normWeight b x y) < 1 ↔ ∃ y ∉ U, GraphAdj b x y := by
  have hfin := hasFiniteSupport_normWeight hg.isWeighted hg.isLocallyFinite x
  have hsplit : (∑ᶠ y, normWeight b x y) =
      (∑ᶠ y ∈ U, normWeight b x y) + ∑ᶠ y ∈ Uᶜ, normWeight b x y := by
    rw [← finsum_mem_union' disjoint_compl_right (hfin.subset Set.inter_subset_right)
      (hfin.subset Set.inter_subset_right), Set.union_compl_self, finsum_mem_univ]
  rw [finsum_normWeight_eq_one hg x, ← finsum_set_coe_eq_finsum_mem U] at hsplit
  have hcompl_nn : 0 ≤ ∑ᶠ y ∈ Uᶜ, normWeight b x y := by
    rw [finsum_mem_def]
    refine finsum_nonneg fun y ↦ ?_
    by_cases hy : y ∈ Uᶜ
    · simp [Set.indicator_of_mem hy, normWeight_nonneg hg.isWeighted x y]
    · simp [Set.indicator_of_notMem hy]
  refine ⟨fun hlt ↦ ?_, fun ⟨y, hyU, hadj⟩ ↦ ?_⟩
  · obtain ⟨y, hyU, hpy⟩ := exists_ne_zero_of_finsum_mem_ne_zero (by linarith : (0 : K) < _).ne'
    exact ⟨y, hyU, (normWeight_pos_iff hg.isWeighted hg.isLocallyFinite).mp
      ((normWeight_nonneg hg.isWeighted x y).lt_of_ne' hpy)⟩
  · have hpos : 0 < ∑ᶠ z ∈ Uᶜ, normWeight b x z :=
      finsum_cond_pos (fun z _ ↦ normWeight_nonneg hg.isWeighted x z)
        ⟨y, hyU, (normWeight_pos_iff hg.isWeighted hg.isLocallyFinite).mpr hadj⟩
        (hfin.subset Set.inter_subset_left)
    linarith

/-- Reversibility `b(x) p_U^{(n)}(x, y) = b(y) p_U^{(n)}(y, x)` on any subset `U : Set V`. -/
theorem vertexWeight_mul_restrictNormWeightPow_comm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x y : U) :
    vertexWeight b x * restrictNormWeightPow b U n x y =
      vertexWeight b y * restrictNormWeightPow b U n y x := by
  induction n generalizing x y with
  | zero =>
    rcases eq_or_ne x y with rfl | hne
    · simp
    · simp [restrictNormWeightPow_zero_of_ne b U hne,
        restrictNormWeightPow_zero_of_ne b U hne.symm]
  | succ n ih =>
    rw [restrictNormWeightPow_succ, mul_finsum]
    conv_rhs => rw [restrictNormWeightPow_add hb hlf U n 1 y x, mul_finsum]
    refine finsum_congr fun z ↦ ?_
    rw [restrictNormWeightPow_one]
    calc vertexWeight b x * (normWeight b x z * restrictNormWeightPow b U n z y)
        = normWeight b z x * (vertexWeight b z * restrictNormWeightPow b U n z y) := by
          linear_combination (restrictNormWeightPow b U n z y) *
            vertexWeight_mul_normWeight_comm hb hlf x z
      _ = vertexWeight b y * (restrictNormWeightPow b U n y z * normWeight b z x) := by
          rw [ih z y]; ring

/-- Reversibility `b(x) p^{(n)}(x, y) = b(y) p^{(n)}(y, x)` for all `n : ℕ`. -/
theorem vertexWeight_mul_normWeightPow_comm {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x y : V) :
    vertexWeight b x * normWeightPow b n x y = vertexWeight b y * normWeightPow b n y x := by
  simp_rw [normWeightPow_eq_restrictNormWeightPow_univ]
  exact vertexWeight_mul_restrictNormWeightPow_comm hb hlf Set.univ n
    ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩

private lemma finitesupport_path_prod {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) :
    ∀ (n : ℕ) (x : V),
      {γ : Fin (n + 1) → V |
        γ 0 = x ∧ (∀ i, γ i ∈ U) ∧ ∏ i : Fin n, normWeight b (γ i.castSucc) (γ i.succ) ≠ 0}.Finite
  | 0, x =>
    (Set.finite_singleton (fun _ : Fin 1 ↦ x)).subset fun γ hγ ↦
      funext fun i ↦ (Fin.eq_zero i) ▸ hγ.1
  | n + 1, x => by
    have ih := finitesupport_path_prod hb hlf U n
    let f : (Σ z : {z : V // GraphAdj b x z},
        {γ' : Fin (n + 1) → V // γ' 0 = z.1 ∧ (∀ i, γ' i ∈ U) ∧
          ∏ i : Fin n, normWeight b (γ' i.castSucc) (γ' i.succ) ≠ 0}) → (Fin (n + 2) → V) :=
      fun p ↦ Fin.cons x p.2.1
    have _ : Finite {z : V // GraphAdj b x z} := (hlf.finite_adj x).to_subtype
    have _ : ∀ z : {z : V // GraphAdj b x z},
        Finite {γ' : Fin (n + 1) → V // γ' 0 = z.1 ∧ (∀ i, γ' i ∈ U) ∧
          ∏ i : Fin n, normWeight b (γ' i.castSucc) (γ' i.succ) ≠ 0} :=
      fun z ↦ (ih z.1).to_subtype
    refine (Set.finite_range f).subset fun γ ⟨hγ0, hγU, hprod⟩ ↦ ?_
    rw [Fin.prod_univ_succ] at hprod
    have h0_ne : normWeight b x (γ 1) ≠ 0 := hγ0 ▸ left_ne_zero_of_mul hprod
    have hadj : GraphAdj b x (γ 1) :=
      (normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb x (γ 1)).lt_of_ne' h0_ne)
    refine ⟨⟨⟨γ 1, hadj⟩, ⟨Fin.tail γ, rfl, fun i ↦ hγU i.succ,
      right_ne_zero_of_mul hprod⟩⟩, ?_⟩
    simpa [f, hγ0] using Fin.cons_self_tail γ

private lemma finsum_path_eq_sum {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (k : ℕ) (u v : U) :
    (∑ᶠ (γ : Fin (k + 1) → V) (_ : γ 0 = u ∧ γ (Fin.last k) = v ∧ ∀ i, γ i ∈ U),
        ∏ i : Fin k, normWeight b (γ i.castSucc) (γ i.succ)) =
      ∑ γ ∈ (finitesupport_path_prod hb hlf U k u).toFinset,
        ∑ᶠ (_ : γ (Fin.last k) = v), ∏ i : Fin k, normWeight b (γ i.castSucc) (γ i.succ) := by
  classical
  simp_rw [finsum_eq_if]
  rw [finsum_eq_sum_of_support_subset _ (s := (finitesupport_path_prod hb hlf U k u).toFinset)]
  · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rcases (finitesupport_path_prod hb hlf U k u).mem_toFinset.mp hγ with ⟨h0, hU, _⟩
    by_cases hlast : γ (Fin.last k) = v <;> simp [h0, hU, hlast]
  · intro γ hγ
    rw [Set.Finite.coe_toFinset]; rw [Function.mem_support] at hγ
    split_ifs at hγ with hc
    · exact ⟨hc.1, hc.2.2, hγ⟩
    · exact False.elim (hγ rfl)

/-- Path-sum formula in `U`: `p_U^{(n)}(x, y)` equals the sum over all `U`-paths of length `n`
from `x` to `y` of the product of step transition weights. -/
theorem restrictNormWeightPow_eq_finsum_isGraphPath {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (U : Set V) (n : ℕ) (x y : U) :
    restrictNormWeightPow b U n x y =
      ∑ᶠ (γ : Fin (n + 1) → V) (_ : γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b U γ),
        ∏ i : Fin n, normWeight b (γ i.castSucc) (γ i.succ) := by
  classical
  have htuple : ∀ (m : ℕ) (u v : U),
      restrictNormWeightPow b U m u v =
        ∑ᶠ (γ : Fin (m + 1) → V) (_ : γ 0 = u ∧ γ (Fin.last m) = v ∧ ∀ i, γ i ∈ U),
          ∏ i : Fin m, normWeight b (γ i.castSucc) (γ i.succ) := by
    intro m; induction m with
    | zero =>
      intro u v
      simp_rw [finsum_eq_if]
      rcases eq_or_ne u v with rfl | hne
      · have hcond : ∀ γ : Fin 1 → V,
            (if γ 0 = (u : V) ∧ γ (Fin.last 0) = (u : V) ∧ ∀ i, γ i ∈ U then
              ∏ i : Fin 0, normWeight b (γ i.castSucc) (γ i.succ) else 0) =
            if γ = fun _ ↦ (u : V) then 1 else 0 := fun γ ↦ by
          have hiff : (γ 0 = (u : V) ∧ γ (Fin.last 0) = (u : V) ∧ ∀ i, γ i ∈ U) ↔
              γ = fun _ ↦ (u : V) :=
            ⟨fun ⟨h0, _, _⟩ ↦ funext fun i ↦ (Fin.eq_zero i) ▸ h0,
             fun h ↦ by subst h; exact ⟨rfl, rfl, fun _ ↦ u.2⟩⟩
          exact if_congr hiff (by simp) rfl
        simp_rw [hcond, ← finsum_eq_if, finsum_cond_eq_left]
        exact restrictNormWeightPow_zero_self b U u
      · rw [restrictNormWeightPow_zero_of_ne b U hne]; symm
        refine finsum_eq_zero_of_forall_eq_zero fun γ ↦ ?_
        simp only [Fin.last_zero, ite_eq_right_iff, and_imp]
        intro h0 hv _
        exact False.elim (hne (Subtype.ext (h0.symm.trans hv)))
    | succ m ih =>
      intro u v
      rw [restrictNormWeightPow_succ, finsum_path_eq_sum hb hlf U (m + 1) u v]
      have hN : {z : U | normWeight b u z ≠ 0}.Finite :=
        (hasFiniteSupport_normWeight hb hlf u).preimage Subtype.coe_injective.injOn
      have hlhs : (∑ᶠ z : U, normWeight b u z * restrictNormWeightPow b U m z v) =
          ∑ z ∈ hN.toFinset, normWeight b u z *
            ∑ γ' ∈ (finitesupport_path_prod hb hlf U m z).toFinset,
              ∑ᶠ (_ : γ' (Fin.last m) = v),
                ∏ i : Fin m, normWeight b (γ' i.castSucc) (γ' i.succ) := by
        rw [finsum_eq_sum_of_support_subset _ (s := hN.toFinset)]
        · exact Finset.sum_congr rfl fun z _ ↦ by rw [ih z v, finsum_path_eq_sum hb hlf U m z v]
        · exact fun z hz ↦ hN.mem_toFinset.mpr (left_ne_zero_of_mul hz)
      rw [hlhs]
      simp_rw [finsum_eq_if, Finset.mul_sum]
      rw [← Finset.sum_sigma (f := fun p : Σ _ : U, Fin (m + 1) → V ↦
        normWeight b u p.1 *
          if p.2 (Fin.last m) = v then ∏ i : Fin m, normWeight b (p.2 i.castSucc) (p.2 i.succ)
          else 0)]
      refine Finset.sum_nbij'
        (fun p ↦ @Fin.cons (m + 1) (fun _ ↦ V) (u : V) p.2)
        (fun γ ↦ ⟨if h : γ 1 ∈ U then ⟨γ 1, h⟩ else u, Fin.tail γ⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨z, γ'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hz, hγ'⟩
        dsimp at hz hγ'
        rcases (finitesupport_path_prod hb hlf U m z).mem_toFinset.mp hγ' with ⟨h0, hU, hprod⟩
        refine (finitesupport_path_prod hb hlf U (m + 1) u).mem_toFinset.mpr
          ⟨rfl, Fin.cases u.2 hU, ?_⟩
        rw [Fin.prod_univ_succ]; simpa [h0] using mul_ne_zero (hN.mem_toFinset.mp hz) hprod
      · intro γ hγ
        rcases (finitesupport_path_prod hb hlf U (m + 1) u).mem_toFinset.mp hγ with ⟨h0, hU, hprod⟩
        rw [Fin.prod_univ_succ] at hprod
        have hp0 : normWeight b u (γ 1) ≠ 0 := by simpa [h0] using left_ne_zero_of_mul hprod
        simp only [hU 1, ↓reduceDIte]
        exact Finset.mem_sigma.mpr ⟨hN.mem_toFinset.mpr hp0,
          (finitesupport_path_prod hb hlf U m (γ 1)).mem_toFinset.mpr
            ⟨rfl, fun i ↦ hU i.succ, right_ne_zero_of_mul hprod⟩⟩
      · rintro ⟨z, γ'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨_, hγ'⟩
        dsimp at hγ'
        rcases (finitesupport_path_prod hb hlf U m z).mem_toFinset.mp hγ' with ⟨h0, _, _⟩
        ext <;> simp [h0]
      · intro γ hγ
        rcases (finitesupport_path_prod hb hlf U (m + 1) u).mem_toFinset.mp hγ with ⟨h0, _, _⟩
        simpa [h0] using Fin.cons_self_tail γ
      · rintro ⟨z, γ'⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨_, hγ'⟩
        dsimp at hγ'
        rcases (finitesupport_path_prod hb hlf U m z).mem_toFinset.mp hγ' with ⟨h0, _, _⟩
        have hlast_eq :
            (@Fin.cons (m + 1) (fun _ ↦ V) (u : V) γ') (Fin.last (m + 1)) = γ' (Fin.last m) := by
          rw [← Fin.succ_last m, Fin.cons_succ]
        rw [hlast_eq, Fin.prod_univ_succ]; split_ifs <;> simp [h0]
  rw [htuple n x y]
  simp_rw [finsum_eq_if]
  refine finsum_congr fun γ ↦ ?_
  by_cases hprod : (∏ i : Fin n, normWeight b (γ i.castSucc) (γ i.succ)) = 0
  · simp [hprod]
  · have hadj : ∀ i : Fin n, GraphAdj b (γ i.castSucc) (γ i.succ) := fun i ↦
      (normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb _ _).lt_of_ne'
        fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0))
    exact if_congr
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, isGraphPath_iff.mpr ⟨h3, hadj⟩⟩,
       fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (isGraphPath_iff.mp h3).1⟩⟩ rfl rfl

/-- Full-graph path-sum formula for `normWeightPow b n x y`. -/
theorem normWeightPow_eq_finsum_isGraphPath {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x y : V) :
    normWeightPow b n x y =
      ∑ᶠ (γ : Fin (n + 1) → V) (_ : γ 0 = x ∧ γ (Fin.last n) = y ∧ IsGraphPath b Set.univ γ),
        ∏ i : Fin n, normWeight b (γ i.castSucc) (γ i.succ) := by
  rw [normWeightPow_eq_restrictNormWeightPow_univ,
    restrictNormWeightPow_eq_finsum_isGraphPath hb hlf Set.univ n]

/-- Tuple path-sum formula for `normWeightPow b n x y` over all `γ : Fin (n + 1) → V` with
`γ 0 = x` and `γ (Fin.last n) = y`. -/
theorem normWeightPow_eq_finsum_tuple {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x y : V) :
    normWeightPow b n x y =
      ∑ᶠ (γ : Fin (n + 1) → V) (_ : γ 0 = x ∧ γ (Fin.last n) = y),
        ∏ i : Fin n, normWeight b (γ i.castSucc) (γ i.succ) := by
  classical
  rw [normWeightPow_eq_finsum_isGraphPath hb hlf n x y]
  simp_rw [finsum_eq_if]
  refine finsum_congr fun γ ↦ ?_
  by_cases hprod : (∏ i : Fin n, normWeight b (γ i.castSucc) (γ i.succ)) = 0
  · simp [hprod]
  · have hadj : IsGraphPath b Set.univ γ := isGraphPath_iff.mpr ⟨fun _ ↦ Set.mem_univ _, fun i ↦
      (normWeight_pos_iff hb hlf).mp ((normWeight_nonneg hb _ _).lt_of_ne'
        fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0))⟩
    exact if_congr ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hadj⟩⟩ rfl rfl

/-- Internal-vertex path-sum expansion of `normWeightPow b (n + 2) x y` for `n + 2 ≥ 2`. -/
theorem normWeightPow_succ_succ_eq_finsum {b : V → V → K} (hb : IsWeightedGraph b)
    (hlf : IsLocallyFiniteGraph b) (n : ℕ) (x y : V) :
    normWeightPow b (n + 2) x y =
      ∑ᶠ ω : Fin (n + 1) → V,
        normWeight b x (ω 0) * (∏ i : Fin n, normWeight b (ω i.castSucc) (ω i.succ)) *
          normWeight b (ω (Fin.last n)) y := by
  classical
  rw [normWeightPow_eq_finsum_tuple hb hlf (n + 2) x y]
  simp_rw [finsum_eq_if]
  let s : (Fin (n + 1) → V) → (Fin (n + 2) → V) := fun ω ↦ @Fin.snoc (n + 1) (fun _ ↦ V) ω y
  let extend : (Fin (n + 1) → V) → (Fin (n + 3) → V) := fun ω ↦ Fin.cons x (s ω)
  let F : (Fin (n + 3) → V) → K := fun γ ↦ ∏ i : Fin (n + 2), normWeight b (γ i.castSucc) (γ i.succ)
  have hinj : Function.Injective extend := fun ω₁ ω₂ h ↦ by
    ext i; simpa [extend, s, Fin.snoc_castSucc] using congrFun h i.castSucc.succ
  have hrange : ∀ γ : Fin (n + 3) → V,
      γ ∈ Set.range extend ↔ γ 0 = x ∧ γ (Fin.last (n + 2)) = y := fun γ ↦ by
    refine ⟨fun ⟨ω, hω⟩ ↦ ?_, fun ⟨h0, hlast⟩ ↦ ⟨fun i ↦ γ i.castSucc.succ, ?_⟩⟩
    · subst hω; exact ⟨rfl, @Fin.snoc_last (n + 1) (fun _ ↦ V) y ω⟩
    · ext k
      refine Fin.cases h0.symm (fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j) k
      · simpa [extend, s] using hlast.symm
      · simp [extend, s, Fin.snoc_castSucc]
  have hind : (∑ᶠ γ : Fin (n + 3) → V,
        if γ 0 = x ∧ γ (Fin.last (n + 2)) = y then F γ else 0) =
      ∑ᶠ γ ∈ Set.range extend, F γ := by
    rw [finsum_mem_def]
    refine finsum_congr fun γ ↦ ?_
    by_cases hγ : γ 0 = x ∧ γ (Fin.last (n + 2)) = y
    · simp [hγ, Set.indicator_of_mem ((hrange γ).mpr hγ)]
    · simp [hγ, Set.indicator_of_notMem (mt (hrange γ).mp hγ)]
  rw [hind, finsum_mem_range hinj]
  refine finsum_congr fun ω ↦ ?_
  have hext0 : extend ω 0 = x := rfl
  have hext_succ : ∀ k : Fin (n + 2), extend ω k.succ = s ω k :=
    fun k ↦ @Fin.cons_succ (n + 2) (fun _ ↦ V) x (s ω) k
  dsimp [F]
  rw [Fin.prod_univ_succ]
  have hstep : (∏ m : Fin (n + 1),
      normWeight b (extend ω m.succ.castSucc) (extend ω m.succ.succ)) =
      ∏ m : Fin (n + 1), normWeight b (ω m) (s ω m.succ) :=
    Finset.prod_congr rfl fun m _ ↦ by
      have hm : (m.succ : Fin (n + 2)).castSucc = m.castSucc.succ := rfl
      rw [hm, hext_succ, hext_succ]
      simp [s, Fin.snoc_castSucc]
  rw [hstep, Fin.prod_univ_castSucc]
  have hmid : (∏ i : Fin n, normWeight b (ω i.castSucc) (s ω i.castSucc.succ)) =
      ∏ i : Fin n, normWeight b (ω i.castSucc) (ω i.succ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hi : (i.castSucc : Fin (n + 1)).succ = i.succ.castSucc := rfl
      dsimp only [s]
      rw [hi, @Fin.snoc_castSucc (n + 1) (fun _ ↦ V) y ω i.succ]
  have h0_cast : ((0 : Fin (n + 2)).castSucc : Fin (n + 3)) = 0 := rfl
  have h0 : extend ω (0 : Fin (n + 2)).succ = ω 0 := by
    rw [hext_succ]
    exact @Fin.snoc_castSucc (n + 1) (fun _ ↦ V) y ω 0
  have hlast : s ω (Fin.last n).succ = y := @Fin.snoc_last (n + 1) (fun _ ↦ V) y ω
  rw [hmid, h0_cast, hext0, h0, hlast]
  simp [mul_assoc]

end TransitionOrder

end Papers.arxiv_2406_17344

end
