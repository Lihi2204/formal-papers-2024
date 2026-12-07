module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v2),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Fourier Analysis of Large Sum-Free Subsets in Finite Vector Spaces

This module formalizes Section 5 (`Fourier analysis`) of Reiher and Zotova,
*Large sum-free sets in finite vector spaces I* (`arXiv:2408.11232v2`).

Given a finite additive abelian group $G$ and its Pontryagin dual $\widehat{G} =
\mathrm{AddChar}(G, \mathbb{C})$, the discrete Fourier transform `AddChar.dft` sends each function
$f \colon G \to \mathbb{C}$ to $\widehat{f}(\gamma) = \sum_{x \in G} f(x)\,\overline{\gamma(x)}$.
Identifying a subset $A \subseteq G$ with its indicator function $\mathbf{1}_A \colon G \to
\mathbb{C}$, we establish:

1. **Subset Fourier transform bridge and strict denominator guard**:
   pointwise conjugate-sum evaluation `AddChar.dft_apply_complex`, `finsum` equivalence
   `AddChar.dft_indicator_one_eq_finsum`, trivial-character, negation-conjugation, and Parseval
   identities (`AddChar.dft_indicator_one_zero`, `AddChar.dft_indicator_one_neg`,
   `AddChar.sum_norm_dft_indicator_one_sq`), and the strict cardinality bound
   `Set.IsSumFree.ncard_lt_natCard` (`|A| < |G|`) guarding $|G| - |A| > 0$.
2. **Large negative real Fourier coefficient for sum-free sets**:
   for any sum-free subset $A$ of a nontrivial finite abelian group $G$, the cubic Fourier identity
   $\sum_{\gamma \in \widehat{G}} \widehat{A}(\gamma)^2 \widehat{A}(-\gamma) = 0$ and Parseval's
   identity yield a nontrivial character $\gamma \neq 0$ satisfying
   $\mathrm{Re}\,\widehat{A}(\gamma) \le -|A|^2 / (|G| - |A|)$, in both `[Fintype G]` form
   (`AddChar.exists_ne_zero_re_dft_indicator_le`) and `[Finite G]` form
   (`AddChar.exists_ne_zero_re_finsum_star_le`).
3. **Linear-automorphism normalization on $\mathbb{F}_p^n$ and Fourier slice estimates**:
   for any prime $p$, $n \ge 1$, and nonzero character $\gamma \in \widehat{\mathbb{F}_p^n}$, an
   explicit $\mathbb{F}_p$-linear automorphism $\varphi$ normalizes $\overline{\gamma}$ (or
   $\gamma$) to $x \mapsto e^{2\pi i x_0 / p}$ (`ZMod.exists_linearEquiv_star_char_eq_stdAddChar`,
   `ZMod.exists_linearEquiv_char_eq_stdAddChar`), transforming any sum-free set $A \subseteq
   \mathbb{F}_p^n$ to an isomorphic sum-free set $A' = \varphi '' A$ whose coordinate fibers satisfy
   $\mathrm{Re} \sum_{k \in \mathbb{F}_p} |A'_k| e^{2\pi i k / p} \le -|A|^2 / (p^n - |A|)$ in both
   complex-exponential and real-cosine forms (`ZMod.exists_linearEquiv_re_sum_fiber_stdAddChar_le`,
   `ZMod.exists_linearEquiv_sum_fiber_cos_le`).
4. **Closing Fourier deductions for $p = 11$ and $p = 6m - 1 \ge 17$**:
   the $p = 11$ cosine lower bound $\frac{11}{8}|A| \le \sum_{k=1}^{10} (1 - \cos(2\pi k / 11))
   |A_k|$ when $|A| \ge 3 \cdot 11^{n-1}$ (`ZMod.eleven_mul_div_eight_le_sum_one_sub_cos`), and the
   $p = 6m - 1 \ge 17$ contradiction when $|A| \ge (2m - 1) p^{n-1}$ and $\sum_{k \in \mathbb{F}_p}
   ||A_k| - U| \le 2 p^{n-1}$ (`ZMod.false_of_re_sum_stdAddChar_le_of_sum_abs_sub_le`,
   `ZMod.false_of_sum_cos_le_of_sum_abs_sub_le`).

## Main declarations

* `Set.IsSumFree.ncard_lt_natCard`, `Set.IsSumFree.ncard_lt_fintypeCard`: strict upper bound
  $|A| < |G|$ for sum-free subsets of finite additive monoids/groups.
* `AddChar.dft_apply_complex`, `AddChar.dft_indicator_one_eq_finsum`,
  `AddChar.dft_indicator_one_zero`, `AddChar.dft_indicator_one_neg`,
  `AddChar.sum_norm_dft_indicator_one_sq`: complex conjugate formula and subset-indicator API for
  `AddChar.dft`.
* `AddChar.sum_dft_indicator_one_sq_mul_neg_eq_zero`,
  `AddChar.sum_norm_dft_indicator_one_sq_mul_re_eq_zero`,
  `AddChar.exists_ne_zero_re_dft_indicator_le`, `AddChar.exists_ne_zero_re_finsum_star_le`:
  cubic character-orthogonality vanishing and existence of a nontrivial character with
  $\mathrm{Re}\,\widehat{A}(\gamma) \le -|A|^2 / (|G| - |A|)$.
* `ZMod.re_stdAddChar`, `ZMod.re_sum_ofReal_mul_stdAddChar`,
  `ZMod.exists_linearEquiv_star_char_eq_stdAddChar`, `ZMod.exists_linearEquiv_char_eq_stdAddChar`,
  `ZMod.ncard_cons_preimage_eq_ncard_fiber`, `ZMod.sum_ncard_fiber_eq_ncard`,
  `ZMod.exists_linearEquiv_re_sum_fiber_stdAddChar_le`,
  `ZMod.exists_linearEquiv_sum_fiber_cos_le`: linear symmetry normalization on `Fin n → ZMod p` and
  the fiberwise Fourier slice inequality.
* `ZMod.eleven_mul_div_eight_le_sum_one_sub_cos`,
  `ZMod.false_of_re_sum_stdAddChar_le_of_sum_abs_sub_le`,
  `ZMod.false_of_sum_cos_le_of_sum_abs_sub_le`: Fourier analytic deductions for $p = 11$ and
  $p = 6m - 1 \ge 17$.

## Source correspondence

* Section 5, Fourier transform definition (lines 1387–1394):
  `AddChar.dft_apply_complex`, `AddChar.dft_indicator_one_eq_finsum`,
  `AddChar.dft_indicator_one_zero`, `AddChar.dft_indicator_one_neg`,
  `AddChar.sum_norm_dft_indicator_one_sq`, `Set.IsSumFree.ncard_lt_natCard`,
  `Set.IsSumFree.ncard_lt_fintypeCard`.
* Lemma 5.1 (`\label{lem:four}`, lines 1398–1430):
  `AddChar.sum_dft_indicator_one_sq_mul_neg_eq_zero`,
  `AddChar.sum_norm_dft_indicator_one_sq_mul_re_eq_zero`,
  `AddChar.exists_ne_zero_re_dft_indicator_le`, `AddChar.exists_ne_zero_re_finsum_star_le`.
* Proof of Theorem 1.5, symmetry reduction and Equation (5.1) (`\label{eq:2114}`, lines 1442–1461):
  `ZMod.re_stdAddChar`, `ZMod.re_sum_ofReal_mul_stdAddChar`,
  `ZMod.exists_linearEquiv_star_char_eq_stdAddChar`, `ZMod.exists_linearEquiv_char_eq_stdAddChar`,
  `ZMod.ncard_cons_preimage_eq_ncard_fiber`, `ZMod.sum_ncard_fiber_eq_ncard`,
  `ZMod.exists_linearEquiv_re_sum_fiber_stdAddChar_le`,
  `ZMod.exists_linearEquiv_sum_fiber_cos_le`.
* Proof of Theorem 1.5, First Case $p = 11$ (lines 1467–1483):
  `ZMod.eleven_mul_div_eight_le_sum_one_sub_cos`.
* Proof of Theorem 1.5, Second Case $p \ge 17$ (lines 1487–1509):
  `ZMod.false_of_re_sum_stdAddChar_le_of_sum_abs_sub_le`,
  `ZMod.false_of_sum_cos_le_of_sum_abs_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_11232

open scoped BigOperators
open AddChar

/-! ### 1. Strict Cardinality Guard for Sum-Free Subsets -/

namespace Set

/-- Every sum-free subset `A` of a finite additive magma with zero avoids `0` when nonempty and is
empty otherwise, hence satisfies the strict cardinality bound `A.ncard < Nat.card G`. -/
theorem IsSumFree.ncard_lt_natCard {G : Type*} [AddZeroClass G] [Finite G]
    {A : Set G} (hA : A.IsSumFree) :
    A.ncard < Nat.card G := by
  refine Set.ncard_lt_card fun huniv ↦ ?_
  have h0 : (0 : G) ∈ A := huniv ▸ Set.mem_univ 0
  exact hA.zero_notMem ⟨0, h0⟩ h0

/-- `Fintype.card` form of `Set.IsSumFree.ncard_lt_natCard`: every sum-free subset `A` of a finite
additive magma with zero satisfies `A.ncard < Fintype.card G`. -/
theorem IsSumFree.ncard_lt_fintypeCard {G : Type*} [AddZeroClass G] [Fintype G]
    {A : Set G} (hA : A.IsSumFree) :
    A.ncard < Fintype.card G := by
  simpa [Nat.card_eq_fintype_card] using Set.IsSumFree.ncard_lt_natCard hA

end Set

/-! ### 2. Subset Fourier Transform Bridge and Nontrivial Negative Fourier Coefficient -/

namespace AddChar

private lemma sum_indicator_one_mul_eq_toFinset {G M : Type*} [Fintype G] [Semiring M]
    (A : Set G) [Fintype A] (g : G → M) :
    ∑ x : G, A.indicator (1 : G → M) x * g x = ∑ x ∈ A.toFinset, g x := by
  rw [← Finset.sum_subset (Finset.subset_univ A.toFinset)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxA : x ∈ A := Set.mem_toFinset.mp hx
    simp [hxA]
  · intro x _ hx
    have hxA : x ∉ A := fun h ↦ hx (Set.mem_toFinset.mpr h)
    simp [hxA]

section FiniteAbelianDFT

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- For a complex-valued function `f : G → ℂ` on a finite additive abelian group `G`, the discrete
Fourier transform `AddChar.dft f γ` equals `∑ x : G, f x * star (γ x)`. -/
theorem dft_apply_complex (f : G → ℂ) (γ : AddChar G ℂ) :
    AddChar.dft f γ = ∑ x : G, f x * star (γ x) := by
  rw [AddChar.dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, γ.map_neg_eq_conj, RCLike.star_def, mul_comm]

/-- The discrete Fourier transform of the subset indicator `A.indicator (1 : G → ℂ)` at `γ` agrees
with the finite subset sum `∑ᶠ x ∈ A, star (γ x)`. -/
theorem dft_indicator_one_eq_finsum (A : Set G) (γ : AddChar G ℂ) :
    AddChar.dft (A.indicator (1 : G → ℂ)) γ = ∑ᶠ x ∈ A, star (γ x) := by
  classical
  rw [dft_apply_complex, sum_indicator_one_mul_eq_toFinset,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite A)]
  congr 1
  ext x
  simp

/-- At the trivial character `0`, the discrete Fourier transform of `A.indicator (1 : G → ℂ)`
evaluates to `(A.ncard : ℂ)`. -/
theorem dft_indicator_one_zero (A : Set G) :
    AddChar.dft (A.indicator (1 : G → ℂ)) 0 = (A.ncard : ℂ) := by
  classical
  rw [dft_apply_complex, sum_indicator_one_mul_eq_toFinset]
  simp [Set.ncard_eq_toFinset_card']

/-- Since `A.indicator (1 : G → ℂ)` is real-valued, evaluating its discrete Fourier transform at
`-γ` yields the complex conjugate of its value at `γ`. -/
theorem dft_indicator_one_neg (A : Set G) (γ : AddChar G ℂ) :
    AddChar.dft (A.indicator (1 : G → ℂ)) (-γ) =
      star (AddChar.dft (A.indicator (1 : G → ℂ)) γ) := by
  rw [dft_apply_complex, dft_apply_complex, star_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hind : star (A.indicator (1 : G → ℂ) x) = A.indicator (1 : G → ℂ) x := by
    by_cases hx : x ∈ A <;> simp [hx]
  rw [star_mul', hind, star_star, AddChar.neg_apply, γ.map_neg_eq_conj, ← RCLike.star_def,
    star_star]

/-- Parseval's identity specialized to a subset indicator `A.indicator (1 : G → ℂ)`:
`∑ γ : AddChar G ℂ, ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 = |G| * |A|`. -/
theorem sum_norm_dft_indicator_one_sq (A : Set G) :
    ∑ γ : AddChar G ℂ, ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 =
      (Fintype.card G : ℝ) * (A.ncard : ℝ) := by
  classical
  rw [AddChar.sum_norm_dft_sq_eq]
  congr 1
  have hpt (x : G) : ‖A.indicator (1 : G → ℂ) x‖ ^ 2 = A.indicator (1 : G → ℝ) x * 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [hpt]
  rw [sum_indicator_one_mul_eq_toFinset, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card']

/-- For any sum-free subset `A ⊆ G` of a finite additive abelian group `G`, character orthogonality
and absence of solutions to `x + y = z` in `A` imply
`∑ γ : AddChar G ℂ, (AddChar.dft (A.indicator 1) γ) ^ 2 * AddChar.dft (A.indicator 1) (-γ) = 0`. -/
theorem sum_dft_indicator_one_sq_mul_neg_eq_zero {A : Set G} (hA : A.IsSumFree) :
    ∑ γ : AddChar G ℂ,
      (AddChar.dft (A.indicator (1 : G → ℂ)) γ) ^ 2 *
        AddChar.dft (A.indicator (1 : G → ℂ)) (-γ) = 0 := by
  classical
  let B : Finset G := A.toFinset
  have hdft (γ : AddChar G ℂ) : AddChar.dft (A.indicator (1 : G → ℂ)) γ = ∑ x ∈ B, γ (-x) := by
    rw [dft_apply_complex, sum_indicator_one_mul_eq_toFinset A (fun x ↦ star (γ x))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [γ.map_neg_eq_conj, RCLike.star_def]
  have hterm (γ : AddChar G ℂ) :
      (AddChar.dft (A.indicator (1 : G → ℂ)) γ) ^ 2 *
          AddChar.dft (A.indicator (1 : G → ℂ)) (-γ) =
        ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, γ (z - (x + y)) := by
    calc
      (AddChar.dft (A.indicator (1 : G → ℂ)) γ) ^ 2 *
          AddChar.dft (A.indicator (1 : G → ℂ)) (-γ)
        = (∑ x ∈ B, ∑ y ∈ B, γ (-x) * γ (-y)) * ∑ z ∈ B, (-γ) (-z) := by
          rw [hdft γ, hdft (-γ), sq, Finset.sum_mul_sum]
      _ = ∑ x ∈ B, ∑ z ∈ B, (∑ y ∈ B, γ (-x) * γ (-y)) * (-γ) (-z) := Finset.sum_mul_sum _ _ _ _
      _ = ∑ x ∈ B, ∑ y ∈ B, ∑ z ∈ B, γ (z - (x + y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hdist (z : G) :
              (∑ y ∈ B, γ (-x) * γ (-y)) * (-γ) (-z) =
                ∑ y ∈ B, γ (-x) * γ (-y) * (-γ) (-z) := Finset.sum_mul _ _ _
          simp_rw [hdist]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
          rw [AddChar.neg_apply, neg_neg, ← γ.map_add_eq_mul, ← γ.map_add_eq_mul]
          congr 1
          abel
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hxA : x ∈ A := Set.mem_toFinset.mp hx
  have hyA : y ∈ A := Set.mem_toFinset.mp hy
  have hzA : z ∈ A := Set.mem_toFinset.mp hz
  have hne : z - (x + y) ≠ 0 := by
    intro hsub
    have heq : x + y = z := (sub_eq_zero.mp hsub).symm
    exact hA hxA hyA (heq ▸ hzA)
  rw [AddChar.sum_apply_eq_ite]
  simp [hne]

/-- For any sum-free subset `A ⊆ G` of a finite additive abelian group `G`, the real-part cubic
Fourier sum vanishes:
`∑ γ : AddChar G ℂ, ‖AddChar.dft (A.indicator 1) γ‖ ^ 2 * (AddChar.dft (A.indicator 1) γ).re = 0`.
-/
theorem sum_norm_dft_indicator_one_sq_mul_re_eq_zero {A : Set G} (hA : A.IsSumFree) :
    ∑ γ : AddChar G ℂ,
      ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 *
        (AddChar.dft (A.indicator (1 : G → ℂ)) γ).re = 0 := by
  have hzero := congrArg Complex.re (sum_dft_indicator_one_sq_mul_neg_eq_zero hA)
  rw [Complex.zero_re, Complex.re_sum] at hzero
  rw [← hzero]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [dft_indicator_one_neg]
  set w : ℂ := AddChar.dft (A.indicator (1 : G → ℂ)) γ
  have hw : w ^ 2 * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) * w := by
    rw [sq, mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
  rw [hw, Complex.re_ofReal_mul]

/-- In any nontrivial finite additive abelian group `G`, every sum-free subset `A ⊆ G` admits a
nontrivial character `γ : AddChar G ℂ` (`γ ≠ 0`) satisfying
`(AddChar.dft (A.indicator (1 : G → ℂ)) γ).re ≤ -(|A| ^ 2) / (|G| - |A|)`. -/
theorem exists_ne_zero_re_dft_indicator_le [Nontrivial G] {A : Set G} (hA : A.IsSumFree) :
    ∃ γ : AddChar G ℂ, γ ≠ 0 ∧
      (AddChar.dft (A.indicator (1 : G → ℂ)) γ).re ≤
        -((A.ncard : ℝ) ^ 2) / ((Fintype.card G : ℝ) - (A.ncard : ℝ)) := by
  classical
  have hcard_dual : 1 < Fintype.card (AddChar G ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  have hnt_dual : Nontrivial (AddChar G ℂ) := Fintype.one_lt_card_iff_nontrivial.mp hcard_dual
  have herase_ne : ((Finset.univ : Finset (AddChar G ℂ)).erase 0).Nonempty := by
    obtain ⟨γ₁, hγ₁⟩ := exists_ne (0 : AddChar G ℂ)
    exact ⟨γ₁, Finset.mem_erase.mpr ⟨hγ₁, Finset.mem_univ γ₁⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · obtain ⟨γ₀, hγ₀⟩ := herase_ne
    refine ⟨γ₀, (Finset.mem_erase.mp hγ₀).1, ?_⟩
    simp
  · obtain ⟨γ₀, hγ₀_mem, hγ₀_min⟩ :=
      Finset.exists_min_image ((Finset.univ : Finset (AddChar G ℂ)).erase 0)
        (fun γ ↦ (AddChar.dft (A.indicator (1 : G → ℂ)) γ).re) herase_ne
    refine ⟨γ₀, (Finset.mem_erase.mp hγ₀_mem).1, ?_⟩
    set K : ℝ := (AddChar.dft (A.indicator (1 : G → ℂ)) γ₀).re
    have hA_pos : (0 : ℝ) < (A.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite A)).mpr hAne)
    have hlt_card : (A.ncard : ℝ) < (Fintype.card G : ℝ) :=
      Nat.cast_lt.mpr (Set.IsSumFree.ncard_lt_fintypeCard hA)
    have hsub_pos : 0 < (Fintype.card G : ℝ) - (A.ncard : ℝ) := sub_pos.mpr hlt_card
    have hcub := sum_norm_dft_indicator_one_sq_mul_re_eq_zero hA
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at hcub
    have hzero_cub :
        ‖AddChar.dft (A.indicator (1 : G → ℂ)) 0‖ ^ 2 *
          (AddChar.dft (A.indicator (1 : G → ℂ)) 0).re = (A.ncard : ℝ) ^ 3 := by
      rw [dft_indicator_one_zero, Complex.norm_natCast, Complex.natCast_re]
      ring
    rw [hzero_cub] at hcub
    have hparseval := sum_norm_dft_indicator_one_sq A
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at hparseval
    have hzero_sq : ‖AddChar.dft (A.indicator (1 : G → ℂ)) 0‖ ^ 2 = (A.ncard : ℝ) ^ 2 := by
      rw [dft_indicator_one_zero, Complex.norm_natCast]
    have hsum_sq :
        ∑ γ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
          ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 =
        (A.ncard : ℝ) * ((Fintype.card G : ℝ) - (A.ncard : ℝ)) := by
      linarith [hparseval, hzero_sq]
    have hmin_le :
        K * ∑ γ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
          ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 ≤ -((A.ncard : ℝ) ^ 3) := by
      rw [Finset.mul_sum]
      have hle_sum :
          ∑ γ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
              K * ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 ≤
            ∑ γ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0,
              ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖ ^ 2 *
                (AddChar.dft (A.indicator (1 : G → ℂ)) γ).re := by
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        have hle := hγ₀_min γ hγ
        nlinarith [sq_nonneg ‖AddChar.dft (A.indicator (1 : G → ℂ)) γ‖]
      linarith [hle_sum, hcub]
    rw [hsum_sq] at hmin_le
    rw [le_div_iff₀ hsub_pos]
    have hcancel : (K * ((Fintype.card G : ℝ) - (A.ncard : ℝ)) + (A.ncard : ℝ) ^ 2) *
        (A.ncard : ℝ) ≤ 0 := by
      nlinarith [hmin_le]
    have hneg : K * ((Fintype.card G : ℝ) - (A.ncard : ℝ)) + (A.ncard : ℝ) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left hcancel hA_pos
    linarith

end FiniteAbelianDFT

/-- `[Finite G]` form of `AddChar.exists_ne_zero_re_dft_indicator_le`: in any nontrivial finite
additive abelian group `G`, every sum-free subset `A ⊆ G` admits a nontrivial character
`γ : AddChar G ℂ` (`γ ≠ 0`) with
`(∑ᶠ x ∈ A, star (γ x)).re ≤ -(|A| ^ 2) / (Nat.card G - |A|)`. -/
theorem exists_ne_zero_re_finsum_star_le {G : Type*} [AddCommGroup G] [Finite G] [Nontrivial G]
    {A : Set G} (hA : A.IsSumFree) :
    ∃ γ : AddChar G ℂ, γ ≠ 0 ∧
      (∑ᶠ x ∈ A, star (γ x)).re ≤
        -((A.ncard : ℝ) ^ 2) / ((Nat.card G : ℝ) - (A.ncard : ℝ)) := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨γ, hγ_ne, hγ_le⟩ := exists_ne_zero_re_dft_indicator_le hA
  have hcard : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  refine ⟨γ, hγ_ne, ?_⟩
  rwa [← dft_indicator_one_eq_finsum, hcard]

end AddChar

/-! ### 3. Linear Symmetry Normalization on `Fin n → ZMod p` and Fourier Slice Inequality -/

namespace ZMod

/-- The real part of the canonical additive character `ZMod.stdAddChar k` equals
`Real.cos (2 * k.val * Real.pi / p)`. -/
theorem re_stdAddChar {p : ℕ} [NeZero p] (k : ZMod p) :
    (ZMod.stdAddChar k : ℂ).re = Real.cos (2 * (k.val : ℝ) * Real.pi / (p : ℝ)) := by
  have hk : (k : ZMod p) = ((k.val : ℤ) : ZMod p) := by simp
  conv_lhs => rw [hk]
  rw [ZMod.stdAddChar_coe]
  have hexp : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(k.val : ℤ) / ↑p =
      ((2 * (k.val : ℝ) * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- For any real-valued weight `f : ZMod p → ℝ`, the real part of
`∑ k : ZMod p, (f k : ℂ) * ZMod.stdAddChar k` equals
`∑ k : ZMod p, f k * Real.cos (2 * k.val * Real.pi / p)`. -/
theorem re_sum_ofReal_mul_stdAddChar {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    (∑ k : ZMod p, (f k : ℂ) * (ZMod.stdAddChar k : ℂ)).re =
      ∑ k : ZMod p, f k * Real.cos (2 * (k.val : ℝ) * Real.pi / (p : ℝ)) := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_ofReal_mul, re_stdAddChar]

private lemma addChar_map_sum {G : Type*} [AddCommMonoid G] {ι : Type*}
    (γ : AddChar G ℂ) (s : Finset ι) (g : ι → G) :
    γ (∑ i ∈ s, g i) = ∏ i ∈ s, γ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, γ.map_add_eq_mul, ih, Finset.prod_insert ha]

private lemma exists_coeff_char_pi_zmod {p n : ℕ} [NeZero p]
    (γ : AddChar (Fin n → ZMod p) ℂ) :
    ∃ c : Fin n → ZMod p, ∀ x : Fin n → ZMod p,
      γ x = ZMod.stdAddChar (∑ i : Fin n, c i * x i) := by
  have hbij : Function.Bijective (ZMod.stdAddChar (N := p)).mulShift := by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar p), rfl⟩
  let χ (i : Fin n) : AddChar (ZMod p) ℂ :=
    { toFun := fun t ↦ γ (Pi.single i t)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by rw [Pi.single_add, γ.map_add_eq_mul] }
  choose c hc using fun i : Fin n ↦ hbij.surjective (χ i)
  refine ⟨c, fun x ↦ ?_⟩
  have hx : x = ∑ i : Fin n, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [addChar_map_sum, addChar_map_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hci := DFunLike.congr_fun (hc i) (x i)
  simpa [χ, AddChar.mulShift_apply] using hci.symm

private def coordNormalizerLinearEquiv {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (d : Fin n → ZMod p) {i₀ : Fin n} (hi₀ : d i₀ ≠ 0) :
    (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
  let o : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap o i₀
  { toFun := fun x j ↦ if j = o then ∑ i : Fin n, d i * x i else x (σ j)
    map_add' := fun x y ↦ by
      ext j
      by_cases hj : j = o
      · simp [hj, mul_add, Finset.sum_add_distrib]
      · simp [hj]
    map_smul' := fun r x ↦ by
      ext j
      by_cases hj : j = o
      · simp only [Pi.smul_apply, hj, ↓reduceIte, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · simp [hj]
    invFun := fun y k ↦
      if k = i₀ then (d i₀)⁻¹ * (y o - ∑ m ∈ Finset.univ.erase i₀, d m * y (σ m))
      else y (σ k)
    left_inv := fun x ↦ by
      ext k
      by_cases hk : k = i₀
      · subst hk
        simp only [↓reduceIte]
        have herase :
            ∑ m ∈ Finset.univ.erase k,
              d m * (if σ m = o then ∑ i : Fin n, d i * x i else x (σ (σ m))) =
            ∑ m ∈ Finset.univ.erase k, d m * x m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
          have hσm : σ m ≠ o := by
            intro hso
            apply hmk
            have h1 : σ (σ m) = σ o := congrArg σ hso
            simpa [σ] using h1
          simp [hσm, σ]
        rw [herase]
        have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun i ↦ d i * x i) (Finset.mem_univ k)).symm
        have hsub : (∑ i : Fin n, d i * x i) - ∑ m ∈ Finset.univ.erase k, d m * x m = d k * x k :=
          by rw [hsplit, add_sub_cancel_right]
        rw [hsub, ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
      · have hσk : σ k ≠ o := by
          intro hso
          apply hk
          have h1 : σ (σ k) = σ o := congrArg σ hso
          simpa [σ] using h1
        simp [hk, hσk, σ]
    right_inv := fun y ↦ by
      ext j
      by_cases hj : j = o
      · subst hj
        simp only [o, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hhead :
            d i₀ * (if i₀ = i₀ then
                (d i₀)⁻¹ * (y ⟨0, hn⟩ - ∑ m ∈ Finset.univ.erase i₀, d m * y (σ m))
              else y (σ i₀)) =
              y ⟨0, hn⟩ - ∑ m ∈ Finset.univ.erase i₀, d m * y (σ m) := by
          simp only [↓reduceIte, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
        have htail :
            ∑ m ∈ Finset.univ.erase i₀,
              d m * (if m = i₀ then
                  (d i₀)⁻¹ * (y ⟨0, hn⟩ - ∑ m' ∈ Finset.univ.erase i₀, d m' * y (σ m'))
                else y (σ m)) =
              ∑ m ∈ Finset.univ.erase i₀, d m * y (σ m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp [(Finset.mem_erase.mp hm).1]
        rw [hhead, htail, sub_add_cancel]
      · have hσj : σ j ≠ i₀ := by
          intro hsi
          apply hj
          have h1 : σ (σ j) = σ i₀ := congrArg σ hsi
          simpa [σ] using h1
        simp [hj, hσj, σ] }

/-- For any prime `p`, `1 ≤ n`, and nontrivial character `γ : AddChar (Fin n → ZMod p) ℂ`
(`γ ≠ 0`), there exists a `ZMod p`-linear automorphism `φ` of `Fin n → ZMod p` normalizing the
conjugate character `star (γ x)` to `ZMod.stdAddChar (φ x ⟨0, hn⟩)`. -/
theorem exists_linearEquiv_star_char_eq_stdAddChar {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {γ : AddChar (Fin n → ZMod p) ℂ} (hγ : γ ≠ 0) :
    ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p),
      ∀ x : Fin n → ZMod p, star (γ x) = ZMod.stdAddChar (φ x ⟨0, hn⟩) := by
  obtain ⟨c, hc⟩ := exists_coeff_char_pi_zmod (-γ)
  have hne : ∃ i₀ : Fin n, c i₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply neg_ne_zero.mpr hγ
    ext x
    rw [hc x]
    simp [hzero]
  obtain ⟨i₀, hi₀⟩ := hne
  refine ⟨coordNormalizerLinearEquiv hn c hi₀, fun x ↦ ?_⟩
  have hx := hc x
  rw [AddChar.neg_apply, γ.map_neg_eq_conj, ← RCLike.star_def] at hx
  simpa [coordNormalizerLinearEquiv] using hx

/-- For any prime `p`, `1 ≤ n`, and nontrivial character `γ : AddChar (Fin n → ZMod p) ℂ`
(`γ ≠ 0`), there exists a `ZMod p`-linear automorphism `φ` of `Fin n → ZMod p` normalizing `γ x`
to `ZMod.stdAddChar (φ x ⟨0, hn⟩)`. -/
theorem exists_linearEquiv_char_eq_stdAddChar {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {γ : AddChar (Fin n → ZMod p) ℂ} (hγ : γ ≠ 0) :
    ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p),
      ∀ x : Fin n → ZMod p, γ x = ZMod.stdAddChar (φ x ⟨0, hn⟩) := by
  have hneg : -γ ≠ 0 := neg_ne_zero.mpr hγ
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_star_char_eq_stdAddChar hn hneg
  refine ⟨φ, fun x ↦ ?_⟩
  have hx := hφ x
  rwa [AddChar.neg_apply, γ.map_neg_eq_conj, ← RCLike.star_def, star_star] at hx

/-- For any subset `A ⊆ Fin (d + 1) → ZMod p` and `k : ZMod p`, the `d`-dimensional slice
`{y : Fin d → ZMod p | Fin.cons k y ∈ A}` has the same `Set.ncard` as the coordinate fiber
`{x ∈ A | x 0 = k}`. -/
theorem ncard_cons_preimage_eq_ncard_fiber {p d : ℕ}
    (A : Set (Fin (d + 1) → ZMod p)) (k : ZMod p) :
    {y : Fin d → ZMod p | Fin.cons k y ∈ A}.ncard = {x ∈ A | x 0 = k}.ncard := by
  let f : (Fin d → ZMod p) → Fin (d + 1) → ZMod p := fun y ↦ Fin.cons k y
  have hinj : Function.Injective f := fun y₁ y₂ h ↦
    funext fun j ↦ by simpa [f] using congrFun h j.succ
  have himg : f '' {y : Fin d → ZMod p | Fin.cons k y ∈ A} = {x ∈ A | x 0 = k} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, by simp [f]⟩
    · rintro ⟨hxA, hx0⟩
      refine ⟨Fin.tail x, ?_, ?_⟩
      · change Fin.cons k (Fin.tail x) ∈ A
        rwa [← hx0, Fin.cons_self_tail]
      · simp [f, ← hx0]
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Fiberwise decomposition of subset cardinality along the first coordinate on `Fin n → ZMod p`
(`1 ≤ n`): `∑ k : ZMod p, {x ∈ A | x ⟨0, hn⟩ = k}.ncard = A.ncard`. -/
theorem sum_ncard_fiber_eq_ncard {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    ∑ k : ZMod p, {x ∈ A | x ⟨0, hn⟩ = k}.ncard = A.ncard := by
  classical
  have hterm (k : ZMod p) :
      {x ∈ A | x ⟨0, hn⟩ = k}.ncard = (A.toFinset.filter fun x ↦ x ⟨0, hn⟩ = k).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  simp_rw [hterm]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _), Set.ncard_eq_toFinset_card']

/-- **Symmetry-normalized Fourier slice inequality (complex exponential form)**: for any prime `p`,
dimension `1 ≤ n`, and sum-free subset `A ⊆ Fin n → ZMod p`, there exists a `ZMod p`-linear
automorphism `φ` of `Fin n → ZMod p` such that the coordinate fibers of the isomorphic sum-free set
`φ '' A` satisfy
`(∑ k : ZMod p, (({x ∈ φ '' A | x ⟨0, hn⟩ = k}.ncard : ℝ) : ℂ) * ZMod.stdAddChar k).re ≤
  -(|A| ^ 2) / (p ^ n - |A|)`. -/
theorem exists_linearEquiv_re_sum_fiber_stdAddChar_le {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree) :
    ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p),
      (∑ k : ZMod p, (({x ∈ φ '' A | x ⟨0, hn⟩ = k}.ncard : ℝ) : ℂ) *
        (ZMod.stdAddChar k : ℂ)).re ≤
        -((A.ncard : ℝ) ^ 2) / ((p : ℝ) ^ n - (A.ncard : ℝ)) := by
  classical
  have hnt : Nontrivial (Fin n → ZMod p) := by
    refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩
    have h01 : (0 : ZMod p) = 1 := congrFun h ⟨0, hn⟩
    exact zero_ne_one h01
  obtain ⟨γ, hγ_ne, hγ_le⟩ := AddChar.exists_ne_zero_re_dft_indicator_le hA
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_star_char_eq_stdAddChar hn hγ_ne
  refine ⟨φ, ?_⟩
  have hcardG : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [hcardG] at hγ_le
  suffices hdft_eq :
      AddChar.dft (A.indicator (1 : (Fin n → ZMod p) → ℂ)) γ =
        ∑ k : ZMod p, (({x ∈ φ '' A | x ⟨0, hn⟩ = k}.ncard : ℝ) : ℂ) *
          (ZMod.stdAddChar k : ℂ) by
    rwa [← hdft_eq]
  rw [AddChar.dft_apply_complex]
  have h1 :
      ∑ x : Fin n → ZMod p, A.indicator (1 : (Fin n → ZMod p) → ℂ) x * star (γ x) =
        ∑ y : Fin n → ZMod p, (φ '' A).indicator (1 : (Fin n → ZMod p) → ℂ) y *
          (ZMod.stdAddChar (y ⟨0, hn⟩) : ℂ) := by
    refine Fintype.sum_equiv φ.toEquiv _ _ fun x ↦ ?_
    have hmem : φ x ∈ φ '' A ↔ x ∈ A := φ.injective.mem_set_image
    rw [hφ x]
    by_cases hx : x ∈ A
    · have hφx : φ x ∈ φ '' A := hmem.mpr hx
      simp [hx, hφx]
    · have hφx : φ x ∉ φ '' A := fun h ↦ hx (hmem.mp h)
      simp [hx, hφx]
  rw [h1]
  let B : Finset (Fin n → ZMod p) := (φ '' A).toFinset
  have h2 :
      ∑ y : Fin n → ZMod p, (φ '' A).indicator (1 : (Fin n → ZMod p) → ℂ) y *
          (ZMod.stdAddChar (y ⟨0, hn⟩) : ℂ) =
        ∑ y ∈ B, (ZMod.stdAddChar (y ⟨0, hn⟩) : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyA : y ∈ φ '' A := Set.mem_toFinset.mp hy
      simp [hyA]
    · intro y _ hy
      have hyA : y ∉ φ '' A := fun h ↦ hy (Set.mem_toFinset.mpr h)
      simp [hyA]
  rw [h2, ← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin n → ZMod p ↦ y ⟨0, hn⟩)
    (t := (Finset.univ : Finset (ZMod p))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ y ∈ B.filter (fun y ↦ y ⟨0, hn⟩ = k), (ZMod.stdAddChar (y ⟨0, hn⟩) : ℂ) =
        (((B.filter (fun y ↦ y ⟨0, hn⟩ = k)).card : ℕ) : ℂ) * (ZMod.stdAddChar k : ℂ) := by
    calc
      ∑ y ∈ B.filter (fun y ↦ y ⟨0, hn⟩ = k), (ZMod.stdAddChar (y ⟨0, hn⟩) : ℂ)
        = ∑ _y ∈ B.filter (fun y ↦ y ⟨0, hn⟩ = k), (ZMod.stdAddChar k : ℂ) :=
          Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
      _ = (((B.filter (fun y ↦ y ⟨0, hn⟩ = k)).card : ℕ) : ℂ) * (ZMod.stdAddChar k : ℂ) := by
          simp
  rw [hconst]
  have hcard_fib :
      (B.filter (fun y ↦ y ⟨0, hn⟩ = k)).card = {x ∈ φ '' A | x ⟨0, hn⟩ = k}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [B]
  rw [hcard_fib, Complex.ofReal_natCast]

/-- **Symmetry-normalized Fourier slice inequality (real cosine form)**: for any prime `p`,
dimension `1 ≤ n`, and sum-free subset `A ⊆ Fin n → ZMod p`, there exists a `ZMod p`-linear
automorphism `φ` of `Fin n → ZMod p` such that
`∑ k : ZMod p, {x ∈ φ '' A | x ⟨0, hn⟩ = k}.ncard * Real.cos (2 * k.val * Real.pi / p) ≤
  -(|A| ^ 2) / (p ^ n - |A|)`. -/
theorem exists_linearEquiv_sum_fiber_cos_le {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree) :
    ∃ φ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p),
      ∑ k : ZMod p, ({x ∈ φ '' A | x ⟨0, hn⟩ = k}.ncard : ℝ) *
        Real.cos (2 * (k.val : ℝ) * Real.pi / (p : ℝ)) ≤
        -((A.ncard : ℝ) ^ 2) / ((p : ℝ) ^ n - (A.ncard : ℝ)) := by
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_re_sum_fiber_stdAddChar_le hn hA
  refine ⟨φ, ?_⟩
  rwa [re_sum_ofReal_mul_stdAddChar] at hφ

/-! ### 4. Closing Fourier Deductions for `p = 11` and `p = 6 * m - 1 ≥ 17` -/

/-- **Fourier lower bound for `p = 11`**: if `a : ZMod 11 → ℕ` has sum `S = ∑ k : ZMod 11, a k`
with `3 * 11 ^ (n - 1) ≤ S < 11 ^ n` (`1 ≤ n`) and satisfies the cosine Fourier bound
`∑ k : ZMod 11, a k * Real.cos (2 * k.val * Real.pi / 11) ≤ -(S ^ 2) / (11 ^ n - S)`, then
`11 * S / 8 ≤ ∑ k ∈ Finset.Icc 1 10, (1 - Real.cos (2 * k * Real.pi / 11)) * a k`. -/
theorem eleven_mul_div_eight_le_sum_one_sub_cos {n S : ℕ} {a : ZMod 11 → ℕ}
    (hn : 1 ≤ n) (hS : S = ∑ k : ZMod 11, a k)
    (hS_ge : 3 * 11 ^ (n - 1) ≤ S) (hS_lt : S < 11 ^ n)
    (hfour : ∑ k : ZMod 11, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / 11) ≤
      -((S : ℝ) ^ 2) / ((11 : ℝ) ^ n - (S : ℝ))) :
    11 * (S : ℝ) / 8 ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 10,
        (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * (a (k : ZMod 11) : ℝ) := by
  have hpow : (11 : ℝ) ^ n = 11 * (11 : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ d => simp [pow_succ']
  have hpow_pos : (0 : ℝ) < (11 : ℝ) ^ (n - 1) := by positivity
  have hS_ge_real : 3 * (11 : ℝ) ^ (n - 1) ≤ (S : ℝ) := by exact_mod_cast hS_ge
  have hS_lt_real : (S : ℝ) < (11 : ℝ) ^ n := by exact_mod_cast hS_lt
  have hden_pos : 0 < (11 : ℝ) ^ n - (S : ℝ) := sub_pos.mpr hS_lt_real
  have hden_le : (11 : ℝ) ^ n - (S : ℝ) ≤ 8 * (11 : ℝ) ^ (n - 1) := by
    linarith [hpow, hS_ge_real]
  have hS_cast : (S : ℝ) = ∑ k : ZMod 11, (a k : ℝ) := by
    rw [hS, Nat.cast_sum]
  have hsum_eq :
      ∑ k ∈ Finset.Icc (1 : ℕ) 10,
          (1 - Real.cos (2 * (k : ℝ) * Real.pi / 11)) * (a (k : ZMod 11) : ℝ) =
        (S : ℝ) - ∑ k : ZMod 11, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / 11) := by
    have hdiff :
        (S : ℝ) - ∑ k : ZMod 11, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / 11) =
          ∑ k : ZMod 11, (1 - Real.cos (2 * (k.val : ℝ) * Real.pi / 11)) * (a k : ℝ) := by
      rw [hS_cast, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 11))]
    have hzero : (1 - Real.cos (2 * ((0 : ZMod 11).val : ℝ) * Real.pi / 11)) * (a 0 : ℝ) = 0 := by
      simp
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun (k : ℕ) (_ : k ∈ Finset.Icc 1 10) ↦ (k : ZMod 11)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hk0
      have hval := congrArg ZMod.val hk0
      rw [ZMod.val_natCast_of_lt (by omega : k < 11), ZMod.val_zero] at hval
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (by omega : k₁ < 11),
        ZMod.val_natCast_of_lt (by omega : k₂ < 11)] at hval
    · intro x hx
      rw [Finset.mem_erase] at hx
      refine ⟨x.val, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ZMod.natCast_zmod_val x⟩
      · have hne : x.val ≠ 0 := fun hv ↦ hx.1 ((ZMod.val_eq_zero x).mp hv)
        omega
      · have hlt : x.val < 11 := ZMod.val_lt x
        omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [ZMod.val_natCast_of_lt (by omega : k < 11)]
  rw [hsum_eq]
  rw [neg_div] at hfour
  have hstep1 :
      (11 : ℝ) ^ n * (S : ℝ) / ((11 : ℝ) ^ n - (S : ℝ)) ≤
        (S : ℝ) - ∑ k : ZMod 11, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / 11) := by
    have hcomb :
        (S : ℝ) + ((S : ℝ) ^ 2) / ((11 : ℝ) ^ n - (S : ℝ)) =
          (11 : ℝ) ^ n * (S : ℝ) / ((11 : ℝ) ^ n - (S : ℝ)) := by
      field_simp [hden_pos.ne']
      ring
    linarith [hfour, hcomb]
  have hstep2 :
      11 * (S : ℝ) / 8 ≤ (11 : ℝ) ^ n * (S : ℝ) / ((11 : ℝ) ^ n - (S : ℝ)) := by
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    calc
      11 * (S : ℝ) / 8
        = (11 : ℝ) ^ n * (S : ℝ) / (8 * (11 : ℝ) ^ (n - 1)) := by
          rw [hpow]
          field_simp [hpow_pos.ne']
      _ ≤ (11 : ℝ) ^ n * (S : ℝ) / ((11 : ℝ) ^ n - (S : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  exact hstep2.trans hstep1

/-- **Fourier uniform-deviation contradiction for `p = 6 * m - 1 ≥ 17` (complex exponential
form)**: for `3 ≤ m`, `p = 6 * m - 1`, and `1 ≤ n`, there cannot simultaneously exist
`a : ZMod p → ℕ`, `S : ℕ` with `(2 * m - 1) * p ^ (n - 1) ≤ S < p ^ n` and
`(∑ k : ZMod p, ((a k : ℝ) : ℂ) * ZMod.stdAddChar k).re ≤ -(S ^ 2) / (p ^ n - S)`, and `U : ℝ` with
`∑ k : ZMod p, |a k - U| ≤ 2 * p ^ (n - 1)`. -/
theorem false_of_re_sum_stdAddChar_le_of_sum_abs_sub_le {m p n S : ℕ} [NeZero p]
    {a : ZMod p → ℕ} {U : ℝ}
    (hm : 3 ≤ m) (hp : p = 6 * m - 1) (hn : 1 ≤ n)
    (hS_ge : (2 * m - 1) * p ^ (n - 1) ≤ S) (hS_lt : S < p ^ n)
    (hfour : (∑ k : ZMod p, ((a k : ℝ) : ℂ) * (ZMod.stdAddChar k : ℂ)).re ≤
      -((S : ℝ) ^ 2) / ((p : ℝ) ^ n - (S : ℝ)))
    (hU : ∑ k : ZMod p, |(a k : ℝ) - U| ≤ 2 * (p : ℝ) ^ (n - 1)) :
    False := by
  have hp_ge : 17 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact Nat.cast_pos.mpr this
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp_pos _
  have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ d => simp [pow_succ']
  have hp_real : (p : ℝ) = 6 * (m : ℝ) - 1 := by
    have h1 : 1 ≤ 6 * m := by omega
    rw [hp, Nat.cast_sub h1]
    push_cast
    rfl
  have h2m_sub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  have hS_ge_real : (2 * (m : ℝ) - 1) * (p : ℝ) ^ (n - 1) ≤ (S : ℝ) := by
    have hcast : (((2 * m - 1) * p ^ (n - 1) : ℕ) : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hS_ge
    rwa [Nat.cast_mul, h2m_sub, Nat.cast_pow] at hcast
  have hS_lt_real : (S : ℝ) < (p : ℝ) ^ n := by exact_mod_cast hS_lt
  have hden_pos : 0 < (p : ℝ) ^ n - (S : ℝ) := sub_pos.mpr hS_lt_real
  have hden_le : (p : ℝ) ^ n - (S : ℝ) ≤ 4 * (m : ℝ) * (p : ℝ) ^ (n - 1) := by
    nlinarith [hpow, hp_real, hS_ge_real]
  have hchar_ne_zero : (ZMod.stdAddChar (N := p) : AddChar (ZMod p) ℂ) ≠ 0 := by
    intro h0
    have h1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) = ZMod.stdAddChar (0 : ZMod p) := by
      rw [h0]
      simp
    have heq : (1 : ZMod p) = 0 := ZMod.injective_stdAddChar h1
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_one'' (by omega : p ≠ 1), ZMod.val_zero] at hval
    omega
  have hsum_char_zero : ∑ k : ZMod p, (ZMod.stdAddChar k : ℂ) = 0 := by
    classical
    rw [AddChar.sum_eq_ite]
    simp [hchar_ne_zero]
  set W : ℂ := ∑ k : ZMod p, (((a k : ℝ) - U : ℝ) : ℂ) * (ZMod.stdAddChar k : ℂ)
  have hW_eq : W = ∑ k : ZMod p, ((a k : ℝ) : ℂ) * (ZMod.stdAddChar k : ℂ) := by
    have hconst : ∑ k : ZMod p, (U : ℂ) * (ZMod.stdAddChar k : ℂ) = 0 := by
      rw [← Finset.mul_sum, hsum_char_zero, mul_zero]
    dsimp [W]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hconst, sub_zero]
  have hnorm_W : ‖W‖ ≤ 2 * (p : ℝ) ^ (n - 1) := by
    calc
      ‖W‖ ≤ ∑ k : ZMod p, ‖(((a k : ℝ) - U : ℝ) : ℂ) * (ZMod.stdAddChar k : ℂ)‖ :=
        norm_sum_le _ _
      _ = ∑ k : ZMod p, |(a k : ℝ) - U| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_mul, (ZMod.stdAddChar (N := p)).norm_apply k, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      _ ≤ 2 * (p : ℝ) ^ (n - 1) := hU
  have hdiv_le : ((S : ℝ) ^ 2) / ((p : ℝ) ^ n - (S : ℝ)) ≤ 2 * (p : ℝ) ^ (n - 1) := by
    have hre_le : W.re ≤ -(((S : ℝ) ^ 2) / ((p : ℝ) ^ n - (S : ℝ))) := by
      rw [hW_eq, ← neg_div]
      exact hfour
    have hneg_re : -W.re ≤ ‖W‖ := (neg_le_abs W.re).trans (Complex.abs_re_le_norm W)
    linarith
  have hsq_le : (S : ℝ) ^ 2 ≤ 8 * (m : ℝ) * ((p : ℝ) ^ (n - 1)) ^ 2 := by
    have hmul := (div_le_iff₀ hden_pos).mp hdiv_le
    nlinarith [hmul, hden_le, hpow_pos]
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq_ge : (2 * (m : ℝ) - 1) ^ 2 * ((p : ℝ) ^ (n - 1)) ^ 2 ≤ (S : ℝ) ^ 2 := by
    have hpos_lhs : 0 ≤ (2 * (m : ℝ) - 1) * (p : ℝ) ^ (n - 1) := by
      refine mul_nonneg ?_ hpow_pos.le
      linarith
    have hsq := pow_le_pow_left₀ hpos_lhs hS_ge_real 2
    linarith [show ((2 * (m : ℝ) - 1) * (p : ℝ) ^ (n - 1)) ^ 2 =
      (2 * (m : ℝ) - 1) ^ 2 * ((p : ℝ) ^ (n - 1)) ^ 2 by ring]
  have hquad : (2 * (m : ℝ) - 1) ^ 2 ≤ 8 * (m : ℝ) := by
    have hp2_pos : 0 < ((p : ℝ) ^ (n - 1)) ^ 2 := sq_pos_of_pos hpow_pos
    exact le_of_mul_le_mul_right (hsq_ge.trans hsq_le) hp2_pos
  nlinarith

/-- **Fourier uniform-deviation contradiction for `p = 6 * m - 1 ≥ 17` (real cosine form)**:
for `3 ≤ m`, `p = 6 * m - 1`, and `1 ≤ n`, there cannot simultaneously exist `a : ZMod p → ℕ`,
`S : ℕ` with `(2 * m - 1) * p ^ (n - 1) ≤ S < p ^ n` and
`∑ k : ZMod p, a k * Real.cos (2 * k.val * Real.pi / p) ≤ -(S ^ 2) / (p ^ n - S)`, and `U : ℝ`
with `∑ k : ZMod p, |a k - U| ≤ 2 * p ^ (n - 1)`. -/
theorem false_of_sum_cos_le_of_sum_abs_sub_le {m p n S : ℕ} [NeZero p]
    {a : ZMod p → ℕ} {U : ℝ}
    (hm : 3 ≤ m) (hp : p = 6 * m - 1) (hn : 1 ≤ n)
    (hS_ge : (2 * m - 1) * p ^ (n - 1) ≤ S) (hS_lt : S < p ^ n)
    (hfour : ∑ k : ZMod p, (a k : ℝ) * Real.cos (2 * (k.val : ℝ) * Real.pi / (p : ℝ)) ≤
      -((S : ℝ) ^ 2) / ((p : ℝ) ^ n - (S : ℝ)))
    (hU : ∑ k : ZMod p, |(a k : ℝ) - U| ≤ 2 * (p : ℝ) ^ (n - 1)) :
    False := by
  rw [← re_sum_ofReal_mul_stdAddChar] at hfour
  exact false_of_re_sum_stdAddChar_le_of_sum_abs_sub_le hm hp hn hS_ge hS_lt hfour hU

end ZMod

end Papers.arxiv_2408_11232

end
