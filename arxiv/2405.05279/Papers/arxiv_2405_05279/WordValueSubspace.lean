module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
public import PaperLib.NumberTheory.Height.LaurentGap
public import Papers.arxiv_2405_05279.Echoing

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace

/-!
# Base-`β` Word Values, Number-Theoretic Preliminaries, and Single-Form Subspace Theorem

Formalization of base-`β` infinite-word series `wordValue u β = ∑' m, u m / β ^ m`, the
single-linear-form `$S$`-integer Subspace Theorem (Archimedean and non-Archimedean distinguished
places), Lenstra's Laurent polynomial gap criterion, and Waldschmidt's Liouville polynomial
evaluation lower bound together with the fixed-height counterexample showing that the Mahler
measure `H(β) ^ deg(β)` is required in general.

## Main declarations

* `wordValue`, `wordValue_def`, `summable_wordValue_term`, `wordValue_const`,
  `wordValue_const_mem_adjoin`, `wordValue_const_zero`, `wordValue_tail_identity`,
  `norm_wordValue_tail_le`: base-`β` infinite series `\sum_{m=0}^\infty u_m / \beta^m`,
  convergence, constant-word rationality witnesses, shift-difference tail identity, and geometric
  tail bound.
* `subspace_theorem_one_form`, `subspace_theorem_one_form_finitePlace`: single-form `$S$`-integer
  Subspace Theorem over a number field `K` with a distinguished Archimedean or non-Archimedean
  place, deduced under standard Lean axioms from `NumberField.schmidt_subspace_theorem`.
* `lenstra_laurent_gap`, `waldschmidt_liouville_lower`, `waldschmidt_liouville_strict`,
  `not_exists_height_only_liouville_bound`: paper-level Laurent gap and Liouville evaluation bounds
  plus the fixed-height `absMulHeight₁ = 4` counterexample.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* Abstract & Section 1 (lines 143, 191): `wordValue`, `summable_wordValue_term`,
  `wordValue_const_mem_adjoin`.
* `\label{thm:SUBSPACE}` (lines 368–385): `subspace_theorem_one_form`,
  `subspace_theorem_one_form_finitePlace`.
* `\label{prop:gap}` (lines 389–398): `lenstra_laurent_gap`.
* `\label{prop:lower}` (lines 401–408): `waldschmidt_liouville_lower`,
  `waldschmidt_liouville_strict`, `not_exists_height_only_liouville_bound`.

## Formalization Notes

* Statement discrepancy (`\label{prop:lower}`, `CobhamPisotarXiv.tex:401-408`): the stated bound
  asserts that the base constant `c` depends only on the absolute Weil height `H(β)` (and writes
  strict `>` without excluding constant polynomials `d = 0, L = 1`). In fact `c` depends on the
  Mahler measure `M(β) = H(β) ^ deg(β)` (depending only on `β`, which suffices everywhere in the
  paper since `β` is fixed): `not_exists_height_only_liouville_bound` exhibits algebraic numbers
  `β_n` of constant absolute Weil height `4` with `‖β_n‖ < (1 / 2) ^ (n - 1)`, refuting any
  function of `H(β)` alone. Both the general non-strict Mahler-measure bound
  (`waldschmidt_liouville_lower`) and the strict bound for `1 < ‖β‖`, `1 ≤ d`
  (`waldschmidt_liouville_strict`) are proved here.
-/

@[expose] public section

open AbsoluteValue Finset Height IntermediateField Module NumberField Polynomial
open scoped LaurentPolynomial

namespace Papers.arxiv_2405_05279

/-! ### 1. Base-`β` Word Values -/

section WordValue

/-- The base-`β` value `∑' m : ℕ, ((u m : ℕ) : ℂ) / β ^ m` of an infinite word `u : ℕ → Fin b`. -/
noncomputable def wordValue {b : ℕ} (u : ℕ → Fin b) (β : ℂ) : ℂ :=
  ∑' m : ℕ, ((u m : ℕ) : ℂ) / β ^ m

/-- Definitional unfolding of `wordValue`. -/
theorem wordValue_def {b : ℕ} (u : ℕ → Fin b) (β : ℂ) :
    wordValue u β = ∑' m : ℕ, ((u m : ℕ) : ℂ) / β ^ m :=
  rfl

/-- For `1 < ‖β‖`, the terms of `wordValue u β` are summable. -/
theorem summable_wordValue_term {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖) :
    Summable fun m : ℕ ↦ ((u m : ℕ) : ℂ) / β ^ m := by
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hgeom : Summable fun m : ℕ ↦ (b : ℝ) * (‖β‖⁻¹) ^ m :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hβ_pos.le)
      (inv_lt_one_of_one_lt₀ hβ)).mul_left _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [norm_div, Complex.norm_natCast, norm_pow, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (u m).isLt.le) (by positivity)

/-- Closed form for `wordValue` on a constant word when `1 < ‖β‖`. -/
theorem wordValue_const {b : ℕ} (a : Fin b) {β : ℂ} (hβ : 1 < ‖β‖) :
    wordValue (fun _ ↦ a) β = ((a : ℕ) : ℂ) * (1 - β⁻¹)⁻¹ := by
  have hnorm : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hβ
  rw [wordValue_def]
  have hterm : (fun m : ℕ ↦ ((a : ℕ) : ℂ) / β ^ m) =
      fun m : ℕ ↦ ((a : ℕ) : ℂ) * (β⁻¹) ^ m := by
    ext m; rw [div_eq_mul_inv, inv_pow]
  rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]

/-- For a constant word and `1 < ‖β‖`, `wordValue` lies in `IntermediateField.adjoin ℚ {β}`. -/
theorem wordValue_const_mem_adjoin {b : ℕ} (a : Fin b) {β : ℂ} (hβ : 1 < ‖β‖) :
    wordValue (fun _ ↦ a) β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) := by
  rw [wordValue_const a hβ]
  have hβ_mem : β ∈ IntermediateField.adjoin ℚ ({β} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)
  exact mul_mem (IntermediateField.natCast_mem _ (a : ℕ))
    (inv_mem (sub_mem (one_mem _) (inv_mem hβ_mem)))

/-- The all-zero binary word has `wordValue` equal to `0` at every base `β : ℂ`. -/
@[simp]
theorem wordValue_const_zero (β : ℂ) : wordValue (fun _ ↦ (0 : Fin 2)) β = 0 := by
  simp [wordValue_def]

/-- Summability of the shifted tail series of `u` in base `β` when `1 < ‖β‖`. -/
theorem summable_wordValue_shift {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖) (m : ℕ) :
    Summable fun i : ℕ ↦ ((u (i + 1 + m) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹ := by
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hgeom : Summable fun i : ℕ ↦ (b : ℝ) * (‖β‖⁻¹) ^ (i + 1) := by
    simpa [pow_succ, mul_assoc] using
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hβ_pos.le)
        (inv_lt_one_of_one_lt₀ hβ)).mul_right (‖β‖⁻¹)).mul_left (b : ℝ)
  refine Summable.of_norm_bounded hgeom fun i ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_inv, norm_pow, ← inv_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (u (i + 1 + m)).isLt.le) (by positivity)

/-- Remainder formula after multiplying `wordValue u β` by `β ^ m` and subtracting the initial
partial sum of length `m + 1`. -/
theorem wordValue_mul_pow_sub_sum {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖) (m : ℕ) :
    wordValue u β * β ^ m - ∑ i ∈ Finset.range (m + 1), ((u i : ℕ) : ℂ) * β ^ (m - i) =
      ∑' i : ℕ, ((u (i + 1 + m) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹ := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ; linarith
  have hsplit := (summable_wordValue_term u hβ).sum_add_tsum_nat_add (m + 1)
  have hmul : wordValue u β * β ^ m =
      (∑ i ∈ Finset.range (m + 1), ((u i : ℕ) : ℂ) * β ^ (m - i)) +
        ∑' i : ℕ, ((u (i + 1 + m) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹ := by
    rw [wordValue_def, ← hsplit, add_mul, Finset.sum_mul, ← tsum_mul_right]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_mul_eq_mul_div, ← pow_sub_mul_pow β him, ← mul_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero i hβ0)]
    · refine tsum_congr fun i ↦ ?_
      have hidx : i + (m + 1) = i + 1 + m := by omega
      rw [hidx, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero m hβ0),
        div_eq_mul_inv]
  rw [hmul, add_sub_cancel_left]

/-- Exact shift-difference tail identity for `wordValue u β` when `1 < ‖β‖`. -/
theorem wordValue_tail_identity {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖) (r s : ℕ) :
    wordValue u β * β ^ s - wordValue u β * β ^ r -
      (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i) -
        ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i)) =
      ∑' i : ℕ, (((u (i + 1 + s) : ℕ) : ℂ) - ((u (i + 1 + r) : ℕ) : ℂ)) * (β ^ (i + 1))⁻¹ := by
  have hs := wordValue_mul_pow_sub_sum u hβ s
  have hr := wordValue_mul_pow_sub_sum u hβ r
  have hsum_sub := (summable_wordValue_shift u hβ s).tsum_sub (summable_wordValue_shift u hβ r)
  calc wordValue u β * β ^ s - wordValue u β * β ^ r -
        (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i) -
          ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i))
      = (wordValue u β * β ^ s - ∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i)) -
          (wordValue u β * β ^ r - ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i)) := by
        ring
    _ = (∑' i : ℕ, ((u (i + 1 + s) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹) -
          ∑' i : ℕ, ((u (i + 1 + r) : ℕ) : ℂ) * (β ^ (i + 1))⁻¹ := by rw [hs, hr]
    _ = ∑' i : ℕ,
          (((u (i + 1 + s) : ℕ) : ℂ) - ((u (i + 1 + r) : ℕ) : ℂ)) * (β ^ (i + 1))⁻¹ := by
        rw [← hsum_sub]; refine tsum_congr fun i ↦ by ring

private lemma summable_wordValue_diff_tail {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖)
    (r s : ℕ) :
    Summable fun i : ℕ ↦
      (((u (i + 1 + s) : ℕ) : ℂ) - ((u (i + 1 + r) : ℕ) : ℂ)) * (β ^ (i + 1))⁻¹ := by
  have hsub := (summable_wordValue_shift u hβ s).sub (summable_wordValue_shift u hβ r)
  exact hsub.congr fun i ↦ by ring

/-- Difference of two digits in `Fin b` has complex norm at most `b`. -/
theorem norm_fin_natCast_sub_le {b : ℕ} (x y : Fin b) :
    ‖((x : ℕ) : ℂ) - ((y : ℕ) : ℂ)‖ ≤ (b : ℝ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hx : ((x : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast x.isLt.le
  have hy : ((y : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast y.isLt.le
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x : ℕ), Nat.cast_nonneg (α := ℝ) (y : ℕ)]

/-- Geometric upper bound on the tail of the shift-difference series starting after index `t`. -/
theorem norm_wordValue_tail_le {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖) (r s t : ℕ) :
    ‖∑' i : ℕ, (((u (i + t + 1 + s) : ℕ) : ℂ) - ((u (i + t + 1 + r) : ℕ) : ℂ)) *
        (β ^ (i + t + 1))⁻¹‖ ≤
      (b : ℝ) / (‖β‖ - 1) * ‖β‖ ^ (-(t : ℤ)) := by
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ
  have hβ_sub_pos : 0 < ‖β‖ - 1 := sub_pos.mpr hβ
  have hinv_lt : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hsumm : Summable fun i : ℕ ↦
      (((u (i + t + 1 + s) : ℕ) : ℂ) - ((u (i + t + 1 + r) : ℕ) : ℂ)) * (β ^ (i + t + 1))⁻¹ :=
    (summable_wordValue_diff_tail u hβ r s).comp_injective (add_left_injective t)
  have hgeom : Summable fun i : ℕ ↦ (b : ℝ) * (‖β‖⁻¹) ^ (t + 1) * (‖β‖⁻¹) ^ i :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hβ_pos.le) hinv_lt).mul_left _
  have hle : ∀ i : ℕ,
      ‖(((u (i + t + 1 + s) : ℕ) : ℂ) - ((u (i + t + 1 + r) : ℕ) : ℂ)) *
          (β ^ (i + t + 1))⁻¹‖ ≤
        (b : ℝ) * (‖β‖⁻¹) ^ (t + 1) * (‖β‖⁻¹) ^ i := fun i ↦ by
    rw [norm_mul, norm_inv, norm_pow, ← inv_pow,
      show i + t + 1 = (t + 1) + i by omega, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_fin_natCast_sub_le _ _) (by positivity)
  have htsum_le : ‖∑' i : ℕ, (((u (i + t + 1 + s) : ℕ) : ℂ) - ((u (i + t + 1 + r) : ℕ) : ℂ)) *
        (β ^ (i + t + 1))⁻¹‖ ≤
      ∑' i : ℕ, (b : ℝ) * (‖β‖⁻¹) ^ (t + 1) * (‖β‖⁻¹) ^ i :=
    (norm_tsum_le_tsum_norm hsumm.norm).trans (hsumm.norm.tsum_le_tsum hle hgeom)
  refine htsum_le.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hβ_pos.le) hinv_lt,
    zpow_neg, zpow_natCast, pow_succ, inv_pow]
  have h1 : 1 - ‖β‖⁻¹ ≠ 0 := by linarith
  field_simp [hβ_pos.ne', hβ_sub_pos.ne', h1]

/-- Decomposition of the shift-difference tail at cutoff index `t`. -/
theorem wordValue_tail_split {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ : 1 < ‖β‖) (r s t : ℕ) :
    wordValue u β * β ^ s - wordValue u β * β ^ r -
      (∑ i ∈ Finset.range (s + 1), ((u i : ℕ) : ℂ) * β ^ (s - i) -
        ∑ i ∈ Finset.range (r + 1), ((u i : ℕ) : ℂ) * β ^ (r - i)) -
      ∑ k ∈ Finset.Icc 1 t, (((u (k + s) : ℕ) : ℂ) - ((u (k + r) : ℕ) : ℂ)) * (β ^ k)⁻¹ =
      ∑' i : ℕ, (((u (i + t + 1 + s) : ℕ) : ℂ) - ((u (i + t + 1 + r) : ℕ) : ℂ)) *
        (β ^ (i + t + 1))⁻¹ := by
  rw [wordValue_tail_identity u hβ r s]
  have hsplit := (summable_wordValue_diff_tail u hβ r s).sum_add_tsum_nat_add t
  rw [← hsplit]
  have hsum_eq : ∑ i ∈ Finset.range t,
      (((u (i + 1 + s) : ℕ) : ℂ) - ((u (i + 1 + r) : ℕ) : ℂ)) * (β ^ (i + 1))⁻¹ =
      ∑ k ∈ Finset.Icc 1 t, (((u (k + s) : ℕ) : ℂ) - ((u (k + r) : ℕ) : ℂ)) * (β ^ k)⁻¹ := by
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hk; omega),
        by have := Finset.mem_Icc.1 hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq, add_sub_cancel_left]

end WordValue

/-! ### 2. Single-Form `S`-Integer Subspace Theorem -/

section OneFormSubspace

private lemma linearIndependent_proj_all {F ι : Type*} [Field F] [Finite ι] :
    LinearIndependent F (fun i : ι ↦ LinearMap.proj (R := F) (φ := fun _ : ι ↦ F) i) := by
  cases nonempty_fintype ι
  classical
  exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i (1 : F))

private lemma linearIndependent_update_proj {F ι : Type*} [Field F] [Finite ι] [DecidableEq ι]
    (L : Module.Dual F (ι → F)) (i₀ : ι) (hL : L (Pi.single i₀ 1) ≠ 0) :
    LinearIndependent F
      (Function.update (fun i : ι ↦ LinearMap.proj (R := F) (φ := fun _ : ι ↦ F) i) i₀ L) := by
  cases nonempty_fintype ι
  let f := Function.update (fun i : ι ↦ LinearMap.proj (R := F) (φ := fun _ : ι ↦ F) i) i₀ L
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hc0 : c i₀ = 0 := by
    have h0 := LinearMap.congr_fun hc (Pi.single i₀ (1 : F))
    change (∑ j : ι, c j • f j) (Pi.single i₀ 1) = 0 at h0
    rw [LinearMap.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h0
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (c j • f j) (Pi.single i₀ (1 : F)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        simp [f, Function.update_of_ne hne, Pi.single_eq_of_ne hne]
    rw [hrest, add_zero, LinearMap.smul_apply, smul_eq_mul] at h0
    simp only [f, Function.update_self] at h0
    exact (mul_eq_zero.mp h0).resolve_right hL
  by_cases hi : i = i₀
  · exact hi ▸ hc0
  · have hi' := LinearMap.congr_fun hc (Pi.single i (1 : F))
    change (∑ j : ι, c j • f j) (Pi.single i 1) = 0 at hi'
    rw [LinearMap.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hi'
    rw [hc0, zero_smul, LinearMap.zero_apply, zero_add] at hi'
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (c j • f j) (Pi.single i (1 : F)) = c i := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [LinearMap.smul_apply, smul_eq_mul,
          show f j = LinearMap.proj j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _,
          LinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero],
        Finset.sum_ite_eq']
      simp [hi]
    rwa [hrest] at hi'

/-- Upper bound on `Height.mulHeight a` for an `Sfin`-integer tuple `a : ι → K`. -/
theorem mulHeight_le_prod_of_sInteger {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (Sfin : Finset (FinitePlace K)) {a : ι → K} (ha : a ≠ 0)
    (hS : ∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (a i) ≤ 1) :
    Height.mulHeight a ≤
      (∏ v : InfinitePlace K, (⨆ j : ι, v (a j)) ^ v.mult) *
        ∏ w ∈ Sfin, ⨆ j : ι, w (a j) := by
  cases nonempty_fintype ι
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  have : Nonempty ι := ⟨j₀⟩
  rw [NumberField.mulHeight_eq ha]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun j ↦ apply_nonneg v (a j)) _)
  have hfin : (fun w : FinitePlace K ↦ ⨆ j : ι, w (a j)).HasFiniteMulSupport := by
    have hU : (⋃ j ∈ Finset.univ.filter (fun j : ι ↦ a j ≠ 0),
        Function.mulSupport fun w : FinitePlace K ↦ w (a j)).Finite :=
      (Finset.finite_toSet _).biUnion fun j hj ↦
        FinitePlace.hasFiniteMulSupport (Finset.mem_filter.mp hj).2
    refine hU.subset fun w hw ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.mem_mulSupport, not_exists, not_not] at hnot
    apply hw
    refine le_antisymm (ciSup_le fun j ↦ ?_) ?_
    · by_cases hj : a j = 0
      · simp [hj]
      · exact (hnot j hj).le
    · rw [← hnot j₀ hj₀]
      exact le_ciSup (f := fun j : ι ↦ w (a j)) (Finite.bddAbove_range _) j₀
  rw [finprod_eq_prod_of_mulSupport_subset _
    (fun w hw ↦ Finset.mem_union_right _ (hfin.mem_toFinset.mpr hw)),
    ← Finset.prod_sdiff (Finset.subset_union_left (s₁ := Sfin) (s₂ := hfin.toFinset)), mul_comm]
  refine mul_le_of_le_one_right
    (Finset.prod_nonneg fun w _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg w (a j))
    (Finset.prod_le_one₀ (fun w _ ↦ Real.iSup_nonneg fun j ↦ apply_nonneg w (a j)) fun w hw ↦ ?_)
  exact ciSup_le fun j ↦ hS w (Finset.mem_sdiff.mp hw).2 j

private lemma exists_one_form_subspace_data {K F ι : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Finite ι] [DecidableEq ι]
    (Sfin : Finset (FinitePlace K)) (vdist : AbsoluteValue K ℝ)
    (w₀ : AbsoluteValue F ℝ) [w₀.LiesOver vdist]
    (L : Module.Dual F (ι → F)) (i₀ : ι) (hL : L (Pi.single i₀ 1) ≠ 0) :
    ∃ (M : IntermediateField K F),
      Algebra.IsAlgebraic K M ∧
      ∃ (wM : AbsoluteValue K ℝ → AbsoluteValue M ℝ)
        (LM : AbsoluteValue K ℝ → ι → Module.Dual M (ι → M)),
        (∀ v : InfinitePlace K, (wM v.1).LiesOver v.1) ∧
        (∀ v ∈ Sfin, (wM v.1).LiesOver v.1) ∧
        (∀ v : InfinitePlace K, LinearIndependent M (LM v.1)) ∧
        (∀ v ∈ Sfin, LinearIndependent M (LM v.1)) ∧
        (∀ a : ι → K,
          wM vdist (LM vdist i₀ fun j ↦ algebraMap K M (a j)) =
            w₀ (L fun j ↦ algebraMap K F (a j))) ∧
        (∀ i : ι, i ≠ i₀ → LM vdist i = LinearMap.proj i) ∧
        (∀ v : AbsoluteValue K ℝ, v ≠ vdist → ∀ i : ι, LM v i = LinearMap.proj i) := by
  cases nonempty_fintype ι
  classical
  let coeffs : Set F := Set.range fun j : ι ↦ L (Pi.single j 1)
  let M : IntermediateField K F := IntermediateField.adjoin K coeffs
  have : Algebra.IsIntegral K F := Algebra.IsAlgebraic.isIntegral
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := {}
  have halgM : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_finite K M
  let w₀M : AbsoluteValue M ℝ := w₀.comp M.val.injective
  have hw₀M_lo : w₀M.LiesOver vdist := ⟨AbsoluteValue.ext fun x ↦ by
    change w₀ (M.val (algebraMap K M x)) = vdist x
    rw [M.val.commutes, LiesOver.apply_algebraMap vdist]⟩
  have hexInf : ∀ v : InfinitePlace K, ∃ u : AbsoluteValue M ℝ, u.LiesOver v.1 := fun v ↦ by
    obtain ⟨u, hu⟩ := InfinitePlace.comap_surjective (K := M) v
    refine ⟨u.1, ⟨AbsoluteValue.ext fun x ↦ ?_⟩⟩
    change u (algebraMap K M x) = v x
    rw [← hu, InfinitePlace.comap_apply]
  have hexFin : ∀ v : FinitePlace K, ∃ u : AbsoluteValue M ℝ, u.LiesOver v.1 := fun v ↦ by
    obtain ⟨u, hu⟩ := NumberField.nonempty_setOf_liesOver_finitePlace_mk M v.maximalIdeal
    exact ⟨u, (congrArg Subtype.val v.mk_maximalIdeal) ▸ hu⟩
  choose wInf hwInf_all using hexInf
  choose wFin hwFin_all using hexFin
  let wM : AbsoluteValue K ℝ → AbsoluteValue M ℝ := fun v ↦
    if v = vdist then w₀M
    else if h : ∃ u : InfinitePlace K, u.1 = v then wInf h.choose
    else if h' : ∃ u : FinitePlace K, u.1 = v then wFin h'.choose
    else w₀M
  have hwM_inf (v : InfinitePlace K) : (wM v.1).LiesOver v.1 := by
    by_cases hv : v.1 = vdist
    · simp only [wM, hv, ↓reduceIte]; exact hv ▸ hw₀M_lo
    · have hex : ∃ u : InfinitePlace K, u.1 = v.1 := ⟨v, rfl⟩
      simp only [wM, hv, ↓reduceIte, hex, ↓reduceDIte]
      have : hex.choose = v := Subtype.ext hex.choose_spec
      rw [this]; exact hwInf_all v
  have hwM_fin (v : FinitePlace K) : (wM v.1).LiesOver v.1 := by
    by_cases hv : v.1 = vdist
    · simp only [wM, hv, ↓reduceIte]; exact hv ▸ hw₀M_lo
    · have hnot : ¬ ∃ u : InfinitePlace K, u.1 = v.1 := by
        rintro ⟨u, hu⟩; exact InfinitePlace.not_isNonarchimedean u (hu ▸ v.add_le)
      have hex : ∃ u : FinitePlace K, u.1 = v.1 := ⟨v, rfl⟩
      simp only [wM, hv, ↓reduceIte, hnot, ↓reduceDIte, hex]
      have : hex.choose = v := Subtype.ext hex.choose_spec
      rw [this]; exact hwFin_all v
  let cM : ι → M := fun j ↦
    ⟨L (Pi.single j 1), IntermediateField.subset_adjoin K coeffs ⟨j, rfl⟩⟩
  let L₀M : Module.Dual M (ι → M) := ∑ j : ι, cM j • LinearMap.proj (R := M) j
  have hL₀M_apply (a : ι → K) :
      M.val (L₀M fun j ↦ algebraMap K M (a j)) = L fun j ↦ algebraMap K F (a j) := by
    have hdecomp : (fun j : ι ↦ algebraMap K F (a j)) =
        ∑ j : ι, algebraMap K F (a j) • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
    conv_rhs => rw [hdecomp, map_sum]
    simp only [L₀M, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      map_sum, map_mul, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change L (Pi.single j 1) * M.val (algebraMap K M (a j)) = _
    rw [M.val.commutes, mul_comm]
  have hL₀M_single : L₀M (Pi.single i₀ 1) = cM i₀ := by
    simp [L₀M, Pi.single_apply]
  have hL₀M_ne : L₀M (Pi.single i₀ 1) ≠ 0 := by
    rw [hL₀M_single]
    exact fun h0 ↦ hL (congrArg Subtype.val h0)
  let LM : AbsoluteValue K ℝ → ι → Module.Dual M (ι → M) := fun v ↦
    if v = vdist then
      Function.update (fun i : ι ↦ LinearMap.proj (R := M) (φ := fun _ : ι ↦ M) i) i₀ L₀M
    else fun i ↦ LinearMap.proj i
  have hLM_li (v : AbsoluteValue K ℝ) : LinearIndependent M (LM v) := by
    by_cases hv : v = vdist
    · simp only [LM, hv, ↓reduceIte]; exact linearIndependent_update_proj L₀M i₀ hL₀M_ne
    · simp only [LM, hv, ↓reduceIte]; exact linearIndependent_proj_all
  refine ⟨M, halgM, wM, LM, hwM_inf, fun v _ ↦ hwM_fin v, fun v ↦ hLM_li v.1,
    fun v _ ↦ hLM_li v.1, ?_, ?_, ?_⟩
  · intro a
    simp only [wM, LM, ↓reduceIte, Function.update_self]
    exact congrArg w₀ (hL₀M_apply a)
  · intro i hi
    simp only [LM, ↓reduceIte, Function.update_of_ne hi]
  · intro v hv i
    simp only [LM, hv, ↓reduceIte]

private lemma approxProd_le_of_num_le {K M ι : Type*} [Field K] [NumberField K]
    [Field M] [Algebra K M] [Fintype ι] (Sfin : Finset (FinitePlace K))
    (wM : AbsoluteValue K ℝ → AbsoluteValue M ℝ)
    (LM : AbsoluteValue K ℝ → ι → Module.Dual M (ι → M))
    {a : ι → K} (ha : a ≠ 0) (hS : ∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (a i) ≤ 1)
    {ε : ℝ}
    (hnum : (∏ v : InfinitePlace K, ∏ i : ι,
          wM v.1 (LM v.1 i fun j ↦ algebraMap K M (a j)) ^ v.mult) *
        (∏ w ∈ Sfin, ∏ i : ι, wM w.1 (LM w.1 i fun j ↦ algebraMap K M (a j))) ≤
      Height.mulHeight a ^ (-ε)) :
    approxProd Finset.univ Sfin wM LM a ≤ Height.mulHeight a ^ (-(Fintype.card ι : ℝ) - ε) := by
  set DEN : ℝ := (∏ v : InfinitePlace K, (⨆ j : ι, v (a j)) ^ v.mult) *
    ∏ w ∈ Sfin, ⨆ j : ι, w (a j)
  have hH_le : Height.mulHeight a ≤ DEN := mulHeight_le_prod_of_sInteger Sfin ha hS
  have hH_pos : 0 < Height.mulHeight a := Height.mulHeight_pos a
  have hinf_prod :
      (∏ v : InfinitePlace K,
          (∏ i : ι, wM v.1 (LM v.1 i fun j ↦ algebraMap K M (a j)) / ⨆ j, v (a j)) ^ v.mult) =
        (∏ v : InfinitePlace K, ∏ i : ι,
            wM v.1 (LM v.1 i fun j ↦ algebraMap K M (a j)) ^ v.mult) /
          (∏ v : InfinitePlace K, (⨆ j : ι, v (a j)) ^ v.mult) ^ Fintype.card ι := by
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_pow,
      Finset.prod_pow, pow_right_comm]
  have hfin_prod :
      (∏ w ∈ Sfin, ∏ i : ι, wM w.1 (LM w.1 i fun j ↦ algebraMap K M (a j)) / ⨆ j, w (a j)) =
        (∏ w ∈ Sfin, ∏ i : ι, wM w.1 (LM w.1 i fun j ↦ algebraMap K M (a j))) /
          (∏ w ∈ Sfin, ⨆ j : ι, w (a j)) ^ Fintype.card ι := by
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  rw [approxProd_def, hinf_prod, hfin_prod, div_mul_div_comm, ← mul_pow]
  have hstep1 := div_le_div₀ (Real.rpow_nonneg hH_pos.le _) hnum (pow_pos hH_pos (Fintype.card ι))
    (pow_le_pow_left₀ hH_pos.le hH_le (Fintype.card ι))
  refine hstep1.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_sub hH_pos]
  congr 1; ring

/-- **Single-form `$S$`-integer Subspace Theorem (Archimedean distinguished place).**
Let `K` be a number field, `F / K` an algebraic extension, `ι` a finite index type with
`2 ≤ Fintype.card ι`, `Sfin` a finite set of finite places of `K`, `v₀` a distinguished infinite
place of `K` with an extension `w₀` to `F`, `L` an `F`-linear form on `F ^ ι`, and `i₀ : ι` with
`L (Pi.single i₀ 1) ≠ 0`. For every `ε > 0`, there is a finite set `T` of proper `K`-linear
subspaces of `K ^ ι` containing every nonzero `Sfin`-integer tuple `a : ι → K` satisfying the
single-form `$S$`-adic inequality. -/
theorem subspace_theorem_one_form {K F ι : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Fintype ι] [DecidableEq ι]
    [DecidableEq (InfinitePlace K)]
    (hι : 2 ≤ Fintype.card ι) (Sfin : Finset (FinitePlace K))
    (v₀ : InfinitePlace K) (w₀ : AbsoluteValue F ℝ) [w₀.LiesOver v₀.1]
    (L : Module.Dual F (ι → F)) (i₀ : ι) (hL : L (Pi.single i₀ 1) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ a : ι → K, a ≠ 0 → (∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (a i) ≤ 1) →
        (w₀ (L fun j ↦ algebraMap K F (a j)) ^ v₀.mult *
            ∏ i ∈ Finset.univ.erase i₀, v₀ (a i) ^ v₀.mult) *
          (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀,
            ∏ i : ι, v (a i) ^ v.mult) *
          (∏ w ∈ Sfin, ∏ i : ι, w (a i)) ≤ Height.mulHeight a ^ (-ε) →
        ∃ W ∈ T, a ∈ W := by
  obtain ⟨M, halgM, wM, LM, hwInf, hwFin, hLInf, hLFin, hdist_i0, hdist_ne, hother⟩ :=
    exists_one_form_subspace_data Sfin v₀.1 w₀ L i₀ hL
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem hι Finset.univ Sfin wM
    (fun v _ ↦ hwInf v) hwFin LM (fun v _ ↦ hLInf v) hLFin hε
  refine ⟨T, hT_prop, fun a ha hS hineq ↦
    hT_cov a ha (approxProd_le_of_num_le Sfin wM LM ha hS ?_)⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hdist_i0 a]
  convert hineq using 2
  · congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have := hwInf v₀
      rw [hdist_ne i (Finset.ne_of_mem_erase hi), LinearMap.proj_apply,
        LiesOver.apply_algebraMap v₀.1]; rfl
    · refine Finset.prod_congr rfl fun v hv ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      have := hwInf v
      have hvne : v.1 ≠ v₀.1 := fun h ↦ Finset.ne_of_mem_erase hv (Subtype.ext h)
      rw [hother v.1 hvne i, LinearMap.proj_apply, LiesOver.apply_algebraMap v.1]; rfl
  · refine Finset.prod_congr rfl fun w hw ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have := hwFin w hw
    have hwne : w.1 ≠ v₀.1 := fun h ↦ InfinitePlace.not_isNonarchimedean v₀ (h ▸ w.add_le)
    rw [hother w.1 hwne i, LinearMap.proj_apply, LiesOver.apply_algebraMap w.1]; rfl

/-- **Single-form `$S$`-integer Subspace Theorem (non-Archimedean distinguished place).**
Variant of `subspace_theorem_one_form` where the distinguished place `v₀` is a finite place in
`Sfin`. -/
theorem subspace_theorem_one_form_finitePlace {K F ι : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Fintype ι] [DecidableEq ι]
    [DecidableEq (FinitePlace K)]
    (hι : 2 ≤ Fintype.card ι) (Sfin : Finset (FinitePlace K))
    (v₀ : FinitePlace K) (hv₀ : v₀ ∈ Sfin) (w₀ : AbsoluteValue F ℝ) [w₀.LiesOver v₀.1]
    (L : Module.Dual F (ι → F)) (i₀ : ι) (hL : L (Pi.single i₀ 1) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ a : ι → K, a ≠ 0 → (∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (a i) ≤ 1) →
        (∏ v : InfinitePlace K, ∏ i : ι, v (a i) ^ v.mult) *
          ((w₀ (L fun j ↦ algebraMap K F (a j)) * ∏ i ∈ Finset.univ.erase i₀, v₀ (a i)) *
            ∏ w ∈ Sfin.erase v₀, ∏ i : ι, w (a i)) ≤ Height.mulHeight a ^ (-ε) →
        ∃ W ∈ T, a ∈ W := by
  obtain ⟨M, halgM, wM, LM, hwInf, hwFin, hLInf, hLFin, hdist_i0, hdist_ne, hother⟩ :=
    exists_one_form_subspace_data Sfin v₀.1 w₀ L i₀ hL
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem hι Finset.univ Sfin wM
    (fun v _ ↦ hwInf v) hwFin LM (fun v _ ↦ hLInf v) hLFin hε
  refine ⟨T, hT_prop, fun a ha hS hineq ↦
    hT_cov a ha (approxProd_le_of_num_le Sfin wM LM ha hS ?_)⟩
  rw [← Finset.mul_prod_erase Sfin _ hv₀,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hdist_i0 a]
  convert hineq using 2
  · refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have := hwInf v
    have hvne : v.1 ≠ v₀.1 := fun h ↦ InfinitePlace.not_isNonarchimedean v (h ▸ v₀.add_le)
    rw [hother v.1 hvne i, LinearMap.proj_apply, LiesOver.apply_algebraMap v.1]; rfl
  · congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have := hwFin v₀ hv₀
      rw [hdist_ne i (Finset.ne_of_mem_erase hi), LinearMap.proj_apply,
        LiesOver.apply_algebraMap v₀.1]; rfl
    · refine Finset.prod_congr rfl fun w hw ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      have := hwFin w (Finset.mem_of_mem_erase hw)
      have hwne : w.1 ≠ v₀.1 := fun h ↦ Finset.ne_of_mem_erase hw (Subtype.ext h)
      rw [hother w.1 hwne i, LinearMap.proj_apply, LiesOver.apply_algebraMap w.1]; rfl

end OneFormSubspace

/-! ### 3. Paper-Level Laurent Gap and Waldschmidt Liouville Bounds -/

section GapAndLiouville

/-- **Lenstra's Laurent polynomial gap proposition** over a number field `K` (exporting
`LaurentPolynomial.evalField_eq_zero_of_gap` in `Papers.arxiv_2405_05279`). -/
theorem lenstra_laurent_gap {F : Type*} [Field F] [CharZero F] {β : F}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_ne : β ≠ 0) (hβ_fin : ¬IsOfFinOrder β)
    {f g h : F[T;T⁻¹]} (hf_eq : f = g + h)
    (hf_alg : ∀ n ∈ f.coeff.support, IsAlgebraic ℚ (f.coeff n)) {d₀ d₁ : ℤ} (hd : d₀ < d₁)
    (hg_supp : ∀ n ∈ g.coeff.support, n ≤ d₀) (hh_supp : ∀ n ∈ h.coeff.support, d₁ ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (hcard : f.coeff.support.card ≤ k + 1)
    (hgap : (Real.log k + Real.log f.absProjectiveHeight) /
      Real.log (NumberField.absMulHeight₁ β) < (d₁ - d₀ : ℤ))
    (hf_eval : f.evalField β = 0) :
    g.evalField β = 0 ∧ h.evalField β = 0 :=
  LaurentPolynomial.evalField_eq_zero_of_gap hβ_alg hβ_ne hβ_fin hf_eq hf_alg hd hg_supp hh_supp
    hk hcard hgap hf_eval

/-- **Waldschmidt's polynomial evaluation lower bound (repaired Mahler-measure form).**
For any algebraic `β : ℂ` of degree `D = (minpoly ℚ β).natDegree` and any integer polynomial
`f : ℤ[X]` with `f.natDegree ≤ d` and `Polynomial.aeval β f ≠ 0`, setting the Mahler-measure
constant `c = NumberField.absMulHeight₁ β ^ D` (depending only on `β`) gives
`1 / (c ^ d * (f.l1Length : ℝ) ^ (D - 1)) ≤ ‖Polynomial.aeval β f‖`. -/
theorem waldschmidt_liouville_lower {β : ℂ} (hβ : IsAlgebraic ℚ β) {d : ℕ} {f : ℤ[X]}
    (hd : f.natDegree ≤ d) (hne : Polynomial.aeval β f ≠ 0) :
    1 / ((NumberField.absMulHeight₁ β ^ (minpoly ℚ β).natDegree) ^ d *
        (f.l1Length : ℝ) ^ ((minpoly ℚ β).natDegree - 1)) ≤
      ‖Polynomial.aeval β f‖ := by
  have h1 : (1 : ℝ) ≤ max ‖β‖ 1 ^ d := one_le_pow₀ (le_max_right ‖β‖ 1)
  have hden : 0 < (NumberField.absMulHeight₁ β ^ (minpoly ℚ β).natDegree) ^ d *
      (f.l1Length : ℝ) ^ ((minpoly ℚ β).natDegree - 1) := by
    have hf0 : f ≠ 0 := by rintro rfl; exact hne (map_zero _)
    have hL : (0 : ℝ) < f.l1Length := by exact_mod_cast Polynomial.l1Length_pos_of_ne_zero hf0
    have hH : 0 < NumberField.absMulHeight₁ β :=
      zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ β)
    positivity
  exact (div_le_div_of_nonneg_right h1 hden.le).trans
    (Polynomial.norm_aeval_ge_of_ne_zero hβ hd hne)

/-- **Strict Waldschmidt Liouville lower bound for `1 < ‖β‖` and `1 ≤ d`.** -/
theorem waldschmidt_liouville_strict {β : ℂ} (hβ : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖)
    {d : ℕ} (hd1 : 1 ≤ d) {f : ℤ[X]} (hd : f.natDegree ≤ d) (hne : Polynomial.aeval β f ≠ 0) :
    1 / ((NumberField.absMulHeight₁ β ^ (minpoly ℚ β).natDegree) ^ d *
        (f.l1Length : ℝ) ^ (minpoly ℚ β).natDegree) <
      ‖Polynomial.aeval β f‖ :=
  Polynomial.norm_aeval_gt_inv_mahler_pow_of_one_lt_norm hβ hβ_norm hd1 hd hne

/-- **Counterexample to a height-only constant in Waldschmidt's bound
(`README.md#formalization-notes` Item 1).**
No positive function `c` of the absolute Weil height `NumberField.absMulHeight₁ β` alone can bound
`‖Polynomial.aeval β f‖` from below across all algebraic `β : ℂ` and integer polynomials `f : ℤ[X]`
not vanishing at `β`. -/
theorem not_exists_height_only_liouville_bound :
    ¬∃ c : ℝ → ℝ, (∀ H, 0 < c H) ∧
      ∀ (β : ℂ), IsAlgebraic ℚ β → ∀ (d : ℕ) (f : ℤ[X]),
        f.natDegree ≤ d → Polynomial.aeval β f ≠ 0 →
          1 / (c (NumberField.absMulHeight₁ β) ^ d *
            (f.l1Length : ℝ) ^ (minpoly ℚ β).natDegree) ≤
            ‖Polynomial.aeval β f‖ :=
  Polynomial.not_exists_height_only_liouville_lower_bound

end GapAndLiouville

end Papers.arxiv_2405_05279
