module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, "Intersecting the Twin dragon with rational lines", arXiv:2402.18371 (v1),
https://arxiv.org/abs/2402.18371v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Norm.Basic

/-!
# Foundational Theory of the Knuth Twin Dragon, Base-$(-4)$ Digits, and Boundary Dimension

This module develops the foundational complex-radix, geometric, topological, and algebraic
number-theoretic objects for Shigeki Akiyama, Paul Großkopf, Benoît Loridant, and Wolfgang
Steiner, *Intersecting the Twin dragon with rational lines* (`arXiv:2402.18371v1`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2402_18371`:

* **Base $\alpha = -1 + i$, Gaussian integers, and canonical number system**:
  `twinDragonBase`, `IsGaussianInt`, `adjoin_twinDragonBase_eq_gaussianInt`, `fieldNormAbs`,
  `fieldNormAbs_twinDragonBase`, `IsCanonicalNumberSystem`,
  `isCanonicalNumberSystem_iff_range_repr`, `isCanonicalNumberSystem_twinDragonBase`.
* **Knuth Twin Dragon $\mathcal{K}$ and base-$(-4)$ digit set $\mathcal{D}$**:
  `alphaSeries`, `twinDragon`, `blockDigit`, `twinDragonDigits`, `card_twinDragonDigits`,
  `blockDigitEquiv`, `levelNegFourSum`, `injective_levelNegFourSum`, `negFourSeries`,
  `negFourCoding`, `mem_twinDragon_iff_baseNegFour`, `isCompact_twinDragon`,
  `twinDragonBase_smul_twinDragon`, `isLeast_re_twinDragon`, `isGreatest_re_twinDragon`.
* **Planar lines $\Delta_{p,q,r}$ and base-$(-4)$ intersection characterization**:
  `planarLine`, `isClosed_planarLine`, `mem_twinDragon_inter_planarLine_iff`,
  `mem_twinDragon_inter_planarLine_iff_tsum`.
* **Boundary dimension constants $\lambda$ and $\mathfrak{s}$**:
  `existsUnique_twinDragonLambda`, `twinDragonLambda`, `twinDragonBoundaryDim`,
  `twinDragonBoundaryDim_sub_one_lt_log_three_div_log_four`,
  `minpoly_rat_twinDragonLambda_pow_four_div_four`,
  `not_isIntegral_int_twinDragonLambda_pow_four_div_four`.

## Source correspondence

* `arXiv:2402.18371v1`, Section 1 (definitions of $\alpha$, $\mathcal{K}$, $\lambda$,
  $\mathfrak{s}$, and $\Delta_{p,q,r}$ in `\label{e:Delta}`).
* `arXiv:2402.18371v1`, Section 2 (`\label{e:gamma}`, base-$(-4)$ digit grouping $\mathcal{D}$,
  and the algebraic non-integrality of $\lambda^4 / 4$ in the proof of
  `\label{t:Hd}`).
* `arXiv:2402.18371v1`, Section 3 (self-similarity $\alpha \mathcal{K} = \mathcal{K} \cup
  (\mathcal{K} + 1)$ and exact horizontal coordinate extrema $[-13/15, 7/15]$).

## Formalization notes

None for theorem statements (see `Papers/arxiv_2402_18371/README.md` and
`twinDragonBase_sub_quad_ne_zero` for a minor prose polynomial sign note at `twindragon.tex:79`).
-/

@[expose] public section

namespace Papers.arxiv_2402_18371

open scoped Pointwise Polynomial

/-! ### Section 1: Base $\alpha = -1 + i$, Gaussian Integers, and Canonical Number System -/

/-- The complex radix $\alpha = -1 + i$ of the Knuth Twin Dragon. -/
noncomputable def twinDragonBase : ℂ := -1 + Complex.I

theorem twinDragonBase_def : twinDragonBase = -1 + Complex.I := rfl

@[simp] theorem twinDragonBase_re : twinDragonBase.re = -1 := by simp [twinDragonBase]
@[simp] theorem twinDragonBase_im : twinDragonBase.im = 1 := by simp [twinDragonBase]

@[simp] theorem normSq_twinDragonBase : Complex.normSq twinDragonBase = 2 := by
  rw [Complex.normSq_apply]; norm_num

@[simp] theorem norm_twinDragonBase : ‖twinDragonBase‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, normSq_twinDragonBase]

/-- The radix $\alpha = -1 + i$ is nonzero. -/
theorem twinDragonBase_ne_zero : twinDragonBase ≠ 0 := by
  intro h; have him := congr_arg Complex.im h; simp at him

/-- Squaring $\alpha = -1 + i$ gives $\alpha^2 = -2i$. -/
theorem twinDragonBase_sq : twinDragonBase ^ 2 = -2 * Complex.I := by
  apply Complex.ext
  · simp [sq]
  · simp [sq]; norm_num

/-- Cubing $\alpha = -1 + i$ gives $\alpha^3 = 2 + 2i$. -/
theorem twinDragonBase_pow_three : twinDragonBase ^ 3 = 2 + 2 * Complex.I := by
  rw [pow_succ, twinDragonBase_sq, twinDragonBase_def]; apply Complex.ext <;> simp

/-- Raising $\alpha = -1 + i$ to the fourth power gives $\alpha^4 = -4$. -/
theorem twinDragonBase_pow_four : twinDragonBase ^ 4 = -4 := by
  have h : twinDragonBase ^ 4 = (twinDragonBase ^ 2) ^ 2 := by ring
  rw [h, twinDragonBase_sq]
  apply Complex.ext
  · simp [sq]; norm_num
  · simp [sq]

/-- The radix $\alpha = -1 + i$ satisfies the monic quadratic equation $\alpha^2 + 2\alpha + 2 = 0$.
-/
theorem twinDragonBase_quad_eq : twinDragonBase ^ 2 + 2 * twinDragonBase + 2 = 0 := by
  rw [twinDragonBase_sq, twinDragonBase_def]; apply Complex.ext <;> simp

/-- Evaluating $\alpha^2 - 2\alpha - 2$ at $\alpha = -1 + i$ gives $-4i \neq 0$. -/
theorem twinDragonBase_sub_quad_ne_zero :
    twinDragonBase ^ 2 - 2 * twinDragonBase - 2 ≠ 0 := by
  rw [twinDragonBase_sq, twinDragonBase_def]
  intro h; have him := congr_arg Complex.im h; simp at him; norm_num at him

/-- Explicit formula for $\alpha^{-1} = \frac{-1 - i}{2}$. -/
theorem inv_twinDragonBase : twinDragonBase⁻¹ = (-1 - Complex.I) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [twinDragonBase_def]
  apply Complex.ext
  · simp; norm_num
  · simp

/-- Predicate characterizing Gaussian integers $a + bi \in \mathbb{Z}[i] \subset \mathbb{C}$. -/
def IsGaussianInt (z : ℂ) : Prop := ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I

theorem isGaussianInt_def (z : ℂ) :
    IsGaussianInt z = (∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I) := rfl

@[simp, grind =] theorem isGaussianInt_iff {z : ℂ} :
    IsGaussianInt z ↔ ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * Complex.I := Iff.rfl

/-- Zero is a Gaussian integer. -/
theorem IsGaussianInt.zero : IsGaussianInt 0 := ⟨0, 0, by simp⟩

/-- One is a Gaussian integer. -/
theorem IsGaussianInt.one : IsGaussianInt 1 := ⟨1, 0, by simp⟩

/-- Every integer coerced to $\mathbb{C}$ is a Gaussian integer. -/
theorem IsGaussianInt.intCast (n : ℤ) : IsGaussianInt (n : ℂ) := ⟨n, 0, by simp⟩

/-- Every natural number coerced to $\mathbb{C}$ is a Gaussian integer. -/
theorem IsGaussianInt.natCast (n : ℕ) : IsGaussianInt (n : ℂ) := ⟨n, 0, by simp⟩

/-- The radix $\alpha = -1 + i$ is a Gaussian integer. -/
theorem IsGaussianInt.twinDragonBase :
    IsGaussianInt Papers.arxiv_2402_18371.twinDragonBase :=
  ⟨-1, 1, by simp [twinDragonBase_def]⟩

/-- Gaussian integers are closed under addition. -/
theorem IsGaussianInt.add {z w : ℂ} (hz : IsGaussianInt z) (hw : IsGaussianInt w) :
    IsGaussianInt (z + w) := by
  rcases hz with ⟨a₁, b₁, rfl⟩; rcases hw with ⟨a₂, b₂, rfl⟩
  exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩

/-- Gaussian integers are closed under negation. -/
theorem IsGaussianInt.neg {z : ℂ} (hz : IsGaussianInt z) : IsGaussianInt (-z) := by
  rcases hz with ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

/-- Gaussian integers are closed under subtraction. -/
theorem IsGaussianInt.sub {z w : ℂ} (hz : IsGaussianInt z) (hw : IsGaussianInt w) :
    IsGaussianInt (z - w) := by rw [sub_eq_add_neg]; exact hz.add hw.neg

/-- Gaussian integers are closed under multiplication. -/
theorem IsGaussianInt.mul {z w : ℂ} (hz : IsGaussianInt z) (hw : IsGaussianInt w) :
    IsGaussianInt (z * w) := by
  rcases hz with ⟨a₁, b₁, rfl⟩; rcases hw with ⟨a₂, b₂, rfl⟩
  exact ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, by apply Complex.ext <;> simp⟩

/-- Gaussian integers are closed under natural-number powers. -/
theorem IsGaussianInt.pow {z : ℂ} (hz : IsGaussianInt z) (n : ℕ) : IsGaussianInt (z ^ n) := by
  induction n with
  | zero => simpa using IsGaussianInt.one
  | succ n ih => rw [pow_succ]; exact ih.mul hz

/-- Gaussian integers are closed under finite sums. -/
theorem IsGaussianInt.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsGaussianInt (f i)) : IsGaussianInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGaussianInt.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def gaussianIntSubalgebra : Subalgebra ℤ ℂ where
  carrier := {z | IsGaussianInt z}
  mul_mem' hz hw := hz.mul hw
  one_mem' := IsGaussianInt.one
  add_mem' hz hw := hz.add hw
  zero_mem' := IsGaussianInt.zero
  algebraMap_mem' n := by simpa using IsGaussianInt.intCast n

/-- The $\mathbb{Z}$-subalgebra $\mathbb{Z}[\alpha] \subset \mathbb{C}$ generated by
$\alpha = -1 + i$ coincides with the ring of Gaussian integers $\mathbb{Z}[i]$. -/
theorem adjoin_twinDragonBase_eq_gaussianInt :
    (Algebra.adjoin ℤ ({twinDragonBase} : Set ℂ) : Set ℂ) = {z | IsGaussianInt z} := by
  apply Set.Subset.antisymm
  · change (Algebra.adjoin ℤ ({twinDragonBase} : Set ℂ) : Set ℂ) ≤ gaussianIntSubalgebra.carrier
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr IsGaussianInt.twinDragonBase)
  · rintro z ⟨a, b, rfl⟩
    have hα : twinDragonBase ∈ Algebra.adjoin ℤ ({twinDragonBase} : Set ℂ) :=
      Algebra.self_mem_adjoin_singleton ℤ twinDragonBase
    have hI : Complex.I ∈ Algebra.adjoin ℤ ({twinDragonBase} : Set ℂ) := by
      rw [show Complex.I = twinDragonBase + 1 by simp [twinDragonBase_def]]
      exact Subalgebra.add_mem _ hα (Subalgebra.one_mem _)
    exact Subalgebra.add_mem _ (by simp) (Subalgebra.mul_mem _ (by simp) hI)

/-- Absolute value of the numerator of the field norm $N_{\mathbb{Q}(\beta)/\mathbb{Q}}(\beta)$ for
$\beta \in \mathbb{C}$, giving $|N(\beta)| \in \mathbb{N}$ when $\beta$ is an algebraic integer. -/
noncomputable def fieldNormAbs (β : ℂ) : ℕ :=
  (Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ β)).num.natAbs

theorem fieldNormAbs_def (β : ℂ) :
    fieldNormAbs β = (Algebra.norm ℚ (IntermediateField.AdjoinSimple.gen ℚ β)).num.natAbs := rfl

private lemma deg_lt_quad_rem {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).degree < (2 : WithBot ℕ) :=
  lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a) (by decide))
      (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))

private lemma isIntegral_int_twinDragonBase : IsIntegral ℤ twinDragonBase := by
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C 2 * Polynomial.X + Polynomial.C 2),
    Polynomial.monic_X_pow_add (deg_lt_quad_rem 2 2), ?_⟩
  simpa [← add_assoc, map_add, map_mul, map_pow] using twinDragonBase_quad_eq

private lemma natDegree_quad_two :
    (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : ℚ[X]).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow 2
  · rw [Polynomial.degree_X_pow]; exact deg_lt_quad_rem 2 2

private lemma minpoly_rat_twinDragonBase :
    minpoly ℚ twinDragonBase =
      Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
  let p : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  have hp_monic : p.Monic := by
    rw [show p = Polynomial.X ^ 2 + (Polynomial.C 2 * Polynomial.X + Polynomial.C 2) from
      add_assoc _ _ _]
    exact Polynomial.monic_X_pow_add (deg_lt_quad_rem 2 2)
  have hp_irr : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [show p.natDegree = 2 from natDegree_quad_two]; decide
    · intro q hq
      have hq' : q ^ 2 + 2 * q + 2 = 0 := by simpa [Polynomial.IsRoot.def, p] using hq
      nlinarith [sq_nonneg (q + 1)]
  have hp_aeval : Polynomial.aeval twinDragonBase p = 0 := by
    simpa [p, map_add, map_mul, map_pow] using twinDragonBase_quad_eq
  exact (minpoly.eq_of_irreducible_of_monic hp_irr hp_aeval hp_monic).symm

/-- The absolute field norm $|N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(\alpha)|$ of $\alpha = -1 + i$ is
$2$. -/
@[simp] theorem fieldNormAbs_twinDragonBase : fieldNormAbs twinDragonBase = 2 := by
  have h_int : IsIntegral ℚ twinDragonBase := isIntegral_int_twinDragonBase.tower_top
  let pb := IntermediateField.adjoin.powerBasis h_int
  have hpb_gen : pb.gen = IntermediateField.AdjoinSimple.gen ℚ twinDragonBase :=
    IntermediateField.adjoin.powerBasis_gen h_int
  have hmin : minpoly ℚ pb.gen =
      Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
    rw [hpb_gen, IntermediateField.minpoly_gen, minpoly_rat_twinDragonBase]
  have hnorm : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, ← pb.natDegree_minpoly, hmin,
      natDegree_quad_two]
    simp
  rw [fieldNormAbs_def, ← hpb_gen, hnorm]; rfl

/-- A pair $(\beta, N)$ with $\beta \in \mathbb{C}$ and $N \subseteq \mathbb{N}$ is a *canonical
number system* (CNS) if $\beta$ is an algebraic integer, $N = \{0, 1, \dots, |N(\beta)| - 1\}$,
and every element $\gamma \in \mathbb{Z}[\beta]$ admits a unique finitely supported expansion
$\gamma = \sum_k c_k \beta^k$ with digits $c_k \in N$. -/
def IsCanonicalNumberSystem (β : ℂ) (N : Set ℕ) : Prop :=
  IsIntegral ℤ β ∧ N = {d : ℕ | d < fieldNormAbs β} ∧
    (∀ γ ∈ Algebra.adjoin ℤ ({β} : Set ℂ),
      ∃ c : ℕ →₀ ℕ, (∀ k, c k ∈ N) ∧ c.sum (fun k d ↦ (d : ℂ) * β ^ k) = γ) ∧
    (∀ c₁ c₂ : ℕ →₀ ℕ, (∀ k, c₁ k ∈ N) → (∀ k, c₂ k ∈ N) →
      c₁.sum (fun k d ↦ (d : ℂ) * β ^ k) = c₂.sum (fun k d ↦ (d : ℂ) * β ^ k) → c₁ = c₂)

theorem isCanonicalNumberSystem_def (β : ℂ) (N : Set ℕ) :
    IsCanonicalNumberSystem β N =
      (IsIntegral ℤ β ∧ N = {d : ℕ | d < fieldNormAbs β} ∧
        (∀ γ ∈ Algebra.adjoin ℤ ({β} : Set ℂ),
          ∃ c : ℕ →₀ ℕ, (∀ k, c k ∈ N) ∧ c.sum (fun k d ↦ (d : ℂ) * β ^ k) = γ) ∧
        (∀ c₁ c₂ : ℕ →₀ ℕ, (∀ k, c₁ k ∈ N) → (∀ k, c₂ k ∈ N) →
          c₁.sum (fun k d ↦ (d : ℂ) * β ^ k) = c₂.sum (fun k d ↦ (d : ℂ) * β ^ k) → c₁ = c₂)) :=
  rfl

@[simp, grind =] theorem isCanonicalNumberSystem_iff {β : ℂ} {N : Set ℕ} :
    IsCanonicalNumberSystem β N ↔
      IsIntegral ℤ β ∧ N = {d : ℕ | d < fieldNormAbs β} ∧
        (∀ γ ∈ Algebra.adjoin ℤ ({β} : Set ℂ),
          ∃ c : ℕ →₀ ℕ, (∀ k, c k ∈ N) ∧ c.sum (fun k d ↦ (d : ℂ) * β ^ k) = γ) ∧
        (∀ c₁ c₂ : ℕ →₀ ℕ, (∀ k, c₁ k ∈ N) → (∀ k, c₂ k ∈ N) →
          c₁.sum (fun k d ↦ (d : ℂ) * β ^ k) = c₂.sum (fun k d ↦ (d : ℂ) * β ^ k) → c₁ = c₂) :=
  Iff.rfl

private lemma finsupp_sum_eq_range_sum (c : ℕ →₀ ℕ) (β : ℂ) (n : ℕ) (hn : ∀ k > n, c k = 0) :
    c.sum (fun k d ↦ (d : ℂ) * β ^ k) = ∑ k ∈ Finset.range (n + 1), (c k : ℂ) * β ^ k := by
  refine Finsupp.sum_of_support_subset c ?_ (fun k d ↦ (d : ℂ) * β ^ k) (by simp)
  intro k hk; rw [Finset.mem_range]; by_contra hle
  exact Finsupp.mem_support_iff.mp hk (hn k (by omega))

/-- Equivalence between `IsCanonicalNumberSystem` via finitely supported digit functions and finite
range sums $\gamma = \sum_{k=0}^n d_k \beta^k$ whose zero-padded digit sequences are unique. -/
theorem isCanonicalNumberSystem_iff_range_repr {β : ℂ} {N : Set ℕ} :
    IsCanonicalNumberSystem β N ↔
      IsIntegral ℤ β ∧ N = {d : ℕ | d < fieldNormAbs β} ∧
        (∀ γ ∈ Algebra.adjoin ℤ ({β} : Set ℂ),
          ∃ (n : ℕ) (d : ℕ → ℕ), (∀ k, d k ∈ N) ∧ (∀ k > n, d k = 0) ∧
            γ = ∑ k ∈ Finset.range (n + 1), (d k : ℂ) * β ^ k) ∧
        (∀ (n₁ n₂ : ℕ) (d₁ d₂ : ℕ → ℕ),
          (∀ k, d₁ k ∈ N) → (∀ k > n₁, d₁ k = 0) → (∀ k, d₂ k ∈ N) → (∀ k > n₂, d₂ k = 0) →
          (∑ k ∈ Finset.range (n₁ + 1), (d₁ k : ℂ) * β ^ k) =
            (∑ k ∈ Finset.range (n₂ + 1), (d₂ k : ℂ) * β ^ k) →
          ∀ k, d₁ k = d₂ k) := by
  rw [isCanonicalNumberSystem_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hex, huniq⟩; refine ⟨?_, ?_⟩
    · intro γ hγ; rcases hex γ hγ with ⟨c, hcN, hcsum⟩
      let n := c.support.sup id
      have hn : ∀ k > n, c k = 0 := fun k hk ↦ by
        by_contra hne
        have hle : k ≤ n := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        omega
      exact ⟨n, c, hcN, hn, ((finsupp_sum_eq_range_sum c β n hn).symm.trans hcsum).symm⟩
    · intro n₁ n₂ d₁ d₂ hd₁N hd₁0 hd₂N hd₂0 hsum k
      let c₁ : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range (n₁ + 1)) d₁ fun m hm ↦ by
        rw [Finset.mem_range]; by_contra h; exact hm (hd₁0 m (by omega))
      let c₂ : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range (n₂ + 1)) d₂ fun m hm ↦ by
        rw [Finset.mem_range]; by_contra h; exact hm (hd₂0 m (by omega))
      have hc₁_eq := finsupp_sum_eq_range_sum c₁ β n₁ hd₁0
      have hc₂_eq := finsupp_sum_eq_range_sum c₂ β n₂ hd₂0
      exact DFunLike.congr_fun (huniq c₁ c₂ hd₁N hd₂N (hc₁_eq.trans (hsum.trans hc₂_eq.symm))) k
  · rintro ⟨hex, huniq⟩; refine ⟨?_, ?_⟩
    · intro γ hγ; rcases hex γ hγ with ⟨n, d, hdN, hd0, hsum⟩
      let c : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range (n + 1)) d fun m hm ↦ by
        rw [Finset.mem_range]; by_contra h; exact hm (hd0 m (by omega))
      exact ⟨c, hdN, (finsupp_sum_eq_range_sum c β n hd0).trans hsum.symm⟩
    · intro c₁ c₂ hc₁N hc₂N hsum
      let n₁ := c₁.support.sup id; let n₂ := c₂.support.sup id
      have hc₁0 : ∀ k > n₁, c₁ k = 0 := fun k hk ↦ by
        by_contra hne
        have hle : k ≤ n₁ := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        omega
      have hc₂0 : ∀ k > n₂, c₂ k = 0 := fun k hk ↦ by
        by_contra hne
        have hle : k ≤ n₂ := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        omega
      ext k; refine huniq n₁ n₂ c₁ c₂ hc₁N hc₁0 hc₂N hc₂0 ?_ k
      rw [← finsupp_sum_eq_range_sum c₁ β n₁ hc₁0, ← finsupp_sum_eq_range_sum c₂ β n₂ hc₂0, hsum]

private def cnsDigit (p : ℤ × ℤ) : ℕ := ((p.1 + p.2) % 2).toNat

private def cnsNext (p : ℤ × ℤ) : ℤ × ℤ :=
  ((-(p.1 - (cnsDigit p : ℤ)) + p.2) / 2, (-(p.1 - (cnsDigit p : ℤ)) - p.2) / 2)

private lemma cnsDigit_mem (p : ℤ × ℤ) : cnsDigit p ∈ ({0, 1} : Set ℕ) := by
  dsimp [cnsDigit]; simp; omega

private lemma cnsNext_mul_two (p : ℤ × ℤ) :
    2 * (cnsNext p).1 = -(p.1 - (cnsDigit p : ℤ)) + p.2 ∧
      2 * (cnsNext p).2 = -(p.1 - (cnsDigit p : ℤ)) - p.2 := by
  dsimp [cnsNext, cnsDigit]; omega

private lemma cns_step_eq (p : ℤ × ℤ) :
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I =
      (cnsDigit p : ℂ) +
        (((cnsNext p).1 : ℂ) + ((cnsNext p).2 : ℂ) * Complex.I) * twinDragonBase := by
  obtain ⟨h1, h2⟩ := cnsNext_mul_two p
  have hre : -((cnsNext p).1 : ℝ) - ((cnsNext p).2 : ℝ) = (p.1 : ℝ) - (cnsDigit p : ℝ) := by
    exact_mod_cast (show -(cnsNext p).1 - (cnsNext p).2 = p.1 - (cnsDigit p : ℤ) by omega)
  have him : ((cnsNext p).1 : ℝ) - ((cnsNext p).2 : ℝ) = (p.2 : ℝ) := by
    exact_mod_cast (show (cnsNext p).1 - (cnsNext p).2 = p.2 by omega)
  rw [twinDragonBase_def]; apply Complex.ext <;> simp <;> linarith

private lemma cns_iter_eq (m : ℕ) (p : ℤ × ℤ) :
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I =
      (∑ k ∈ Finset.range m, (cnsDigit (cnsNext^[k] p) : ℂ) * twinDragonBase ^ k) +
        (((cnsNext^[m] p).1 : ℂ) + ((cnsNext^[m] p).2 : ℂ) * Complex.I) *
          twinDragonBase ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ']
      nth_rw 1 [cns_step_eq (cnsNext^[m] p)] at ih
      linear_combination ih

private lemma cnsNext_sq_sum_lt {p : ℤ × ℤ} (hp : 6 ≤ p.1 ^ 2 + p.2 ^ 2) :
    (cnsNext p).1 ^ 2 + (cnsNext p).2 ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
  obtain ⟨h1, h2⟩ := cnsNext_mul_two p
  have hsq : 4 * ((cnsNext p).1 ^ 2 + (cnsNext p).2 ^ 2) =
      2 * ((p.1 - (cnsDigit p : ℤ)) ^ 2 + p.2 ^ 2) := by
    linear_combination (2 * (cnsNext p).1 - p.1 + (cnsDigit p : ℤ) + p.2) * h1 +
      (2 * (cnsNext p).2 - p.1 + (cnsDigit p : ℤ) - p.2) * h2
  have hd_or : cnsDigit p = 0 ∨ cnsDigit p = 1 := by simpa using cnsDigit_mem p
  rcases hd_or with hd | hd
  · simp only [hd, Nat.cast_zero, sub_zero] at hsq; nlinarith
  · simp only [hd, Nat.cast_one] at hsq
    by_contra hge
    have hsmall : (p.1 + 1) ^ 2 + p.2 ^ 2 ≤ 2 := by nlinarith
    have ha : -2 ≤ p.1 ∧ p.1 ≤ 0 := by nlinarith [sq_nonneg p.2]
    have hb : -1 ≤ p.2 ∧ p.2 ≤ 1 := by nlinarith [sq_nonneg (p.1 + 1)]
    nlinarith

private lemma cnsNext_small {p : ℤ × ℤ} (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 5) :
    cnsNext^[8] p = (0, 0) := by
  have ha : p.1 ∈ Finset.Icc (-2 : ℤ) 2 :=
    Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩
  have hb : p.2 ∈ Finset.Icc (-2 : ℤ) 2 :=
    Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩
  have hdec : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
      cnsNext^[8] (a, b) = (0, 0) := by decide
  exact hdec p.1 ha p.2 hb

private lemma exists_cnsNext_iter_zero (p : ℤ × ℤ) : ∃ m : ℕ, cnsNext^[m] p = (0, 0) := by
  have hmain : ∀ N : ℕ, ∀ q : ℤ × ℤ, (q.1 ^ 2 + q.2 ^ 2).toNat ≤ N →
      ∃ m : ℕ, cnsNext^[m] q = (0, 0) := by
    intro N; induction N with
    | zero =>
        intro q hq; have hnn : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
        exact ⟨8, cnsNext_small (by omega)⟩
    | succ N ih =>
        intro q hq; by_cases hle5 : q.1 ^ 2 + q.2 ^ 2 ≤ 5
        · exact ⟨8, cnsNext_small hle5⟩
        · have hlt := cnsNext_sq_sum_lt (p := q) (by omega)
          have hnn1 : 0 ≤ (cnsNext q).1 ^ 2 + (cnsNext q).2 ^ 2 := by positivity
          have hnn2 : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
          rcases ih (cnsNext q) (by omega) with ⟨m, hm⟩
          exact ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm⟩
  exact hmain (p.1 ^ 2 + p.2 ^ 2).toNat p le_rfl

private lemma cns_range_sum_unique :
    ∀ (n : ℕ) (d₁ d₂ : ℕ → ℕ),
      (∀ k, d₁ k ∈ ({0, 1} : Set ℕ)) → (∀ k, d₂ k ∈ ({0, 1} : Set ℕ)) →
      (∑ k ∈ Finset.range n, (d₁ k : ℂ) * twinDragonBase ^ k) =
        (∑ k ∈ Finset.range n, (d₂ k : ℂ) * twinDragonBase ^ k) →
      ∀ k < n, d₁ k = d₂ k := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hk; omega
  | succ n ih =>
      intro d₁ d₂ hd₁ hd₂ hsum
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_one] at hsum
      let s₁ : ℂ := ∑ k ∈ Finset.range n, (d₁ (k + 1) : ℂ) * twinDragonBase ^ k
      let s₂ : ℂ := ∑ k ∈ Finset.range n, (d₂ (k + 1) : ℂ) * twinDragonBase ^ k
      have hs₁_eq : ∑ k ∈ Finset.range n, (d₁ (k + 1) : ℂ) * twinDragonBase ^ (k + 1) =
          twinDragonBase * s₁ := by
        dsimp [s₁]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      have hs₂_eq : ∑ k ∈ Finset.range n, (d₂ (k + 1) : ℂ) * twinDragonBase ^ (k + 1) =
          twinDragonBase * s₂ := by
        dsimp [s₂]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      rw [hs₁_eq, hs₂_eq] at hsum
      have hw_gauss : IsGaussianInt (s₂ - s₁) :=
        (IsGaussianInt.sum _ fun k _ ↦
          (IsGaussianInt.natCast _).mul (IsGaussianInt.twinDragonBase.pow _)).sub
          (IsGaussianInt.sum _ fun k _ ↦
            (IsGaussianInt.natCast _).mul (IsGaussianInt.twinDragonBase.pow _))
      rcases hw_gauss with ⟨a, b, hw⟩
      have hdiff : ((d₁ 0 : ℂ) - (d₂ 0 : ℂ)) =
          twinDragonBase * ((a : ℂ) + (b : ℂ) * Complex.I) := by
        rw [← hw]; linear_combination hsum
      have him : (0 : ℝ) = (a : ℝ) - (b : ℝ) := by
        have h := congr_arg Complex.im hdiff; rw [twinDragonBase_def] at h; simp at h; linarith
      have hre : (d₁ 0 : ℝ) - (d₂ 0 : ℝ) = -(a : ℝ) - (b : ℝ) := by
        have h := congr_arg Complex.re hdiff; rw [twinDragonBase_def] at h; simp at h; linarith
      have hab : a = b := by exact_mod_cast (sub_eq_zero.mp him.symm)
      have hd0_int : (d₁ 0 : ℤ) - (d₂ 0 : ℤ) = -2 * a := by
        have hre_z : (d₁ 0 : ℤ) - (d₂ 0 : ℤ) = -a - b := by exact_mod_cast hre
        omega
      have hd0 : d₁ 0 = d₂ 0 := by
        have h1 : d₁ 0 = 0 ∨ d₁ 0 = 1 := by simpa using hd₁ 0
        have h2 : d₂ 0 = 0 ∨ d₂ 0 = 1 := by simpa using hd₂ 0
        omega
      have hs_eq : s₁ = s₂ := by
        apply mul_left_cancel₀ twinDragonBase_ne_zero
        rw [hd0] at hsum; linear_combination hsum
      intro k hk; cases k with
      | zero => exact hd0
      | succ k =>
          exact ih (fun m ↦ d₁ (m + 1)) (fun m ↦ d₂ (m + 1))
            (fun m ↦ hd₁ (m + 1)) (fun m ↦ hd₂ (m + 1)) hs_eq k (by omega)

/-- The radix $\alpha = -1 + i$ with digit set $\{0, 1\}$ forms a canonical number system in
$\mathbb{Z}[\alpha] = \mathbb{Z}[i]$. -/
theorem isCanonicalNumberSystem_twinDragonBase :
    IsCanonicalNumberSystem twinDragonBase {0, 1} := by
  rw [isCanonicalNumberSystem_iff_range_repr]
  refine ⟨isIntegral_int_twinDragonBase, ?_, ?_, ?_⟩
  · ext d; simp [fieldNormAbs_twinDragonBase]; omega
  · intro γ hγ
    have hγ' : IsGaussianInt γ := by
      change γ ∈ {z | IsGaussianInt z}
      rw [← adjoin_twinDragonBase_eq_gaussianInt]; exact hγ
    rcases hγ' with ⟨a, b, rfl⟩
    rcases exists_cnsNext_iter_zero (a, b) with ⟨m, hm⟩
    let d : ℕ → ℕ := fun k ↦ if k < m + 1 then cnsDigit (cnsNext^[k] (a, b)) else 0
    refine ⟨m, d, ?_, ?_, ?_⟩
    · intro k; dsimp [d]; split_ifs
      · exact cnsDigit_mem _
      · simp
    · intro k hk
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)
    · have hiter := cns_iter_eq (m + 1) (a, b)
      have hm_succ : cnsNext^[m + 1] (a, b) = (0, 0) := by
        rw [Function.iterate_succ_apply', hm]; rfl
      rw [hm_succ] at hiter
      simp only [Int.cast_zero, zero_mul, add_zero] at hiter
      rw [hiter]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hdk : d k = cnsDigit (cnsNext^[k] (a, b)) :=
        ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
      rw [hdk]
  · intro n₁ n₂ d₁ d₂ hd₁N hd₁0 hd₂N hd₂0 hsum k
    let N := max n₁ n₂ + 1
    have hpad₁ : (∑ m ∈ Finset.range (n₁ + 1), (d₁ m : ℂ) * twinDragonBase ^ m) =
        ∑ m ∈ Finset.range N, (d₁ m : ℂ) * twinDragonBase ^ m := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
      rw [Finset.mem_range] at hm; simp [hd₁0 m (by omega)]
    have hpad₂ : (∑ m ∈ Finset.range (n₂ + 1), (d₂ m : ℂ) * twinDragonBase ^ m) =
        ∑ m ∈ Finset.range N, (d₂ m : ℂ) * twinDragonBase ^ m := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
      rw [Finset.mem_range] at hm; simp [hd₂0 m (by omega)]
    by_cases hk : k < N
    · exact cns_range_sum_unique N d₁ d₂ hd₁N hd₂N (hpad₁.symm.trans (hsum.trans hpad₂)) k hk
    · rw [hd₁0 k (by omega), hd₂0 k (by omega)]

/-! ### Section 2: The Knuth Twin Dragon $\mathcal{K}$ and Base-$(-4)$ Digit Set $\mathcal{D}$ -/

/-- Infinite radix-$\alpha$ series $\sum_{k=0}^\infty d_k / \alpha^{k+1}$ associated to a natural
digit sequence $d : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def alphaSeries (d : ℕ → ℕ) : ℂ :=
  ∑' k : ℕ, (d k : ℂ) / twinDragonBase ^ (k + 1)

theorem alphaSeries_def (d : ℕ → ℕ) :
    alphaSeries d = ∑' k : ℕ, (d k : ℂ) / twinDragonBase ^ (k + 1) := rfl

/-- Bounded natural digit sequences produce norm-summable radix-$\alpha$ series. -/
theorem summable_alphaSeries_of_le {d : ℕ → ℕ} {M : ℕ} (hd : ∀ k, d k ≤ M) :
    Summable (fun k : ℕ ↦ (d k : ℂ) / twinDragonBase ^ (k + 1)) := by
  have hsqrt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_nonneg : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hgeom : Summable (fun k : ℕ ↦ (M : ℝ) * ((Real.sqrt 2)⁻¹) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_right (Real.sqrt 2)⁻¹).mul_left (M : ℝ)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_div, Complex.norm_natCast, norm_pow, norm_twinDragonBase, div_eq_mul_inv, ← inv_pow]
  gcongr; exact Nat.cast_le.mpr (hd k)

/-- Binary digit sequences $d_k \in \{0, 1\}$ produce summable radix-$\alpha$ series. -/
theorem summable_alphaSeries {d : ℕ → ℕ} (hd : ∀ k, d k ∈ ({0, 1} : Set ℕ)) :
    Summable (fun k : ℕ ↦ (d k : ℂ) / twinDragonBase ^ (k + 1)) := by
  refine summable_alphaSeries_of_le (M := 1) fun k ↦ ?_
  rcases hd k with h | h <;> simp_all

/-- Binary digit sequences valued in `Fin 2` produce summable radix-$\alpha$ series. -/
theorem summable_alphaSeries_fin2 (d : ℕ → Fin 2) :
    Summable (fun k : ℕ ↦ ((d k : ℕ) : ℂ) / twinDragonBase ^ (k + 1)) :=
  summable_alphaSeries_of_le (M := 1) fun k ↦ by omega

/-- The Knuth Twin Dragon $\mathcal{K} = \left\{\sum_{k=1}^\infty d_k / \alpha^k :
d_k \in \{0, 1\}\right\} \subset \mathbb{C}$. -/
def twinDragon : Set ℂ :=
  {z : ℂ | ∃ d : ℕ → ℕ, (∀ k, d k ∈ ({0, 1} : Set ℕ)) ∧
    HasSum (fun k : ℕ ↦ (d k : ℂ) / twinDragonBase ^ (k + 1)) z}

theorem twinDragon_def :
    twinDragon = {z : ℂ | ∃ d : ℕ → ℕ, (∀ k, d k ∈ ({0, 1} : Set ℕ)) ∧
      HasSum (fun k : ℕ ↦ (d k : ℂ) / twinDragonBase ^ (k + 1)) z} := rfl

@[simp, grind =] theorem mem_twinDragon_iff {z : ℂ} :
    z ∈ twinDragon ↔ ∃ d : ℕ → ℕ, (∀ k, d k ∈ ({0, 1} : Set ℕ)) ∧
      HasSum (fun k : ℕ ↦ (d k : ℂ) / twinDragonBase ^ (k + 1)) z := Iff.rfl

/-- Membership in `twinDragon` characterized via `alphaSeries` (`tsum`). -/
theorem mem_twinDragon_iff_tsum {z : ℂ} :
    z ∈ twinDragon ↔ ∃ d : ℕ → ℕ, (∀ k, d k ∈ ({0, 1} : Set ℕ)) ∧ alphaSeries d = z := by
  rw [mem_twinDragon_iff]
  refine exists_congr fun d ↦ and_congr_right fun hd ↦ ?_
  rw [alphaSeries_def, (summable_alphaSeries hd).hasSum_iff]

/-- Membership in `twinDragon` characterized via `Fin 2`-valued digit sequences. -/
theorem mem_twinDragon_iff_fin2 {z : ℂ} :
    z ∈ twinDragon ↔ ∃ d : ℕ → Fin 2, alphaSeries (fun k ↦ (d k : ℕ)) = z := by
  rw [mem_twinDragon_iff_tsum]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨fun k ↦ ⟨d k, ?_⟩, rfl⟩
    rcases hd k with h | h <;> simp_all
  · rintro ⟨d, rfl⟩
    refine ⟨fun k ↦ (d k : ℕ), fun k ↦ ?_, rfl⟩
    have hk := (d k).isLt; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- The $4$-bit radix-$\alpha$ block evaluation
$[w_0 w_1 w_2 w_3]_\alpha = w_0 \alpha^3 + w_1 \alpha^2 + w_2 \alpha + w_3 \in \mathbb{C}$. -/
noncomputable def blockDigit (w : Fin 4 → Fin 2) : ℂ :=
  ((w 0 : ℕ) : ℂ) * twinDragonBase ^ 3 + ((w 1 : ℕ) : ℂ) * twinDragonBase ^ 2 +
    ((w 2 : ℕ) : ℂ) * twinDragonBase + ((w 3 : ℕ) : ℂ)

theorem blockDigit_def (w : Fin 4 → Fin 2) :
    blockDigit w = ((w 0 : ℕ) : ℂ) * twinDragonBase ^ 3 + ((w 1 : ℕ) : ℂ) * twinDragonBase ^ 2 +
      ((w 2 : ℕ) : ℂ) * twinDragonBase + ((w 3 : ℕ) : ℂ) := rfl

/-- Real part of a $4$-bit radix-$\alpha$ block digit: $2 w_0 - w_2 + w_3$. -/
theorem blockDigit_re (w : Fin 4 → Fin 2) :
    (blockDigit w).re = 2 * ((w 0 : ℕ) : ℝ) - ((w 2 : ℕ) : ℝ) + ((w 3 : ℕ) : ℝ) := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]; simp; ring

/-- Imaginary part of a $4$-bit radix-$\alpha$ block digit: $2 w_0 - 2 w_1 + w_2$. -/
theorem blockDigit_im (w : Fin 4 → Fin 2) :
    (blockDigit w).im = 2 * ((w 0 : ℕ) : ℝ) - 2 * ((w 1 : ℕ) : ℝ) + ((w 2 : ℕ) : ℝ) := by
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def]; simp; ring

/-- The $16$-element base-$(-4)$ digit alphabet $\mathcal{D} \subset \mathbb{Z}[i]$ of the Knuth
Twin Dragon obtained by grouping four consecutive radix-$\alpha$ binary digits. -/
noncomputable def twinDragonDigits : Finset ℂ :=
  {-1 - Complex.I, -1 + Complex.I, -2 * Complex.I, -Complex.I, 0, Complex.I, 1 - 2 * Complex.I,
    1, 1 + Complex.I, 1 + 3 * Complex.I, 2, 2 + Complex.I, 2 + 2 * Complex.I, 2 + 3 * Complex.I,
    3, 3 + 2 * Complex.I}

theorem twinDragonDigits_def :
    twinDragonDigits =
      {-1 - Complex.I, -1 + Complex.I, -2 * Complex.I, -Complex.I, 0, Complex.I,
        1 - 2 * Complex.I, 1, 1 + Complex.I, 1 + 3 * Complex.I, 2, 2 + Complex.I,
        2 + 2 * Complex.I, 2 + 3 * Complex.I, 3, 3 + 2 * Complex.I} := rfl

/-- The $4$-bit radix-$\alpha$ block evaluation `blockDigit` is injective. -/
theorem injective_blockDigit : Function.Injective blockDigit := by
  intro w₁ w₂ h
  have hre : 2 * ((w₁ 0 : ℕ) : ℤ) - ((w₁ 2 : ℕ) : ℤ) + ((w₁ 3 : ℕ) : ℤ) =
      2 * ((w₂ 0 : ℕ) : ℤ) - ((w₂ 2 : ℕ) : ℤ) + ((w₂ 3 : ℕ) : ℤ) := by
    have h' := congr_arg Complex.re h; rw [blockDigit_re, blockDigit_re] at h'; exact_mod_cast h'
  have him : 2 * ((w₁ 0 : ℕ) : ℤ) - 2 * ((w₁ 1 : ℕ) : ℤ) + ((w₁ 2 : ℕ) : ℤ) =
      2 * ((w₂ 0 : ℕ) : ℤ) - 2 * ((w₂ 1 : ℕ) : ℤ) + ((w₂ 2 : ℕ) : ℤ) := by
    have h' := congr_arg Complex.im h; rw [blockDigit_im, blockDigit_im] at h'; exact_mod_cast h'
  have hw₁0 := (w₁ 0).isLt; have hw₁1 := (w₁ 1).isLt
  have hw₁2 := (w₁ 2).isLt; have hw₁3 := (w₁ 3).isLt
  have hw₂0 := (w₂ 0).isLt; have hw₂1 := (w₂ 1).isLt
  have hw₂2 := (w₂ 2).isLt; have hw₂3 := (w₂ 3).isLt
  ext i; fin_cases i <;> simp <;> omega

/-- Every $4$-bit block evaluation lies in `twinDragonDigits`. -/
theorem blockDigit_mem_twinDragonDigits (w : Fin 4 → Fin 2) :
    blockDigit w ∈ twinDragonDigits := by
  have h0 : (w 0 : ℕ) = 0 ∨ (w 0 : ℕ) = 1 := by have := (w 0).isLt; omega
  have h1 : (w 1 : ℕ) = 0 ∨ (w 1 : ℕ) = 1 := by have := (w 1).isLt; omega
  have h2 : (w 2 : ℕ) = 0 ∨ (w 2 : ℕ) = 1 := by have := (w 2).isLt; omega
  have h3 : (w 3 : ℕ) = 0 ∨ (w 3 : ℕ) = 1 := by have := (w 3).isLt; omega
  rw [blockDigit_def, twinDragonBase_pow_three, twinDragonBase_sq, twinDragonBase_def,
    twinDragonDigits_def]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> simp <;> ring_nf <;> simp

private lemma image_blockDigit_univ : Finset.univ.image blockDigit = twinDragonDigits := by
  have hsub : Finset.univ.image blockDigit ⊆ twinDragonDigits := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    exact blockDigit_mem_twinDragonDigits w
  have hcard_img : (Finset.univ.image blockDigit).card = 16 := by
    rw [Finset.card_image_of_injective _ injective_blockDigit, Finset.card_univ]; decide
  have hcard_le : twinDragonDigits.card ≤ 16 := by
    rw [twinDragonDigits_def]
    iterate 15 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  exact Finset.eq_of_subset_of_card_le hsub (hcard_le.trans_eq hcard_img.symm)

/-- The base-$(-4)$ digit set $\mathcal{D}$ has cardinality $16$. -/
@[simp] theorem card_twinDragonDigits : twinDragonDigits.card = 16 := by
  rw [← image_blockDigit_univ, Finset.card_image_of_injective _ injective_blockDigit,
    Finset.card_univ]; decide

/-- The range of `blockDigit` equals the digit set $\mathcal{D}$. -/
theorem range_blockDigit : Set.range blockDigit = (twinDragonDigits : Set ℂ) := by
  rw [← image_blockDigit_univ]; simp

/-- Bijection between $4$-bit binary words `Fin 4 → Fin 2` and the base-$(-4)$ digit alphabet
`twinDragonDigits`. -/
noncomputable def blockDigitEquiv : (Fin 4 → Fin 2) ≃ twinDragonDigits :=
  Equiv.ofBijective (fun w ↦ ⟨blockDigit w, blockDigit_mem_twinDragonDigits w⟩)
    ⟨fun w₁ w₂ h ↦ injective_blockDigit (congr_arg Subtype.val h), fun ⟨z, hz⟩ ↦ by
      have hz' : z ∈ Set.range blockDigit := by rwa [range_blockDigit]
      rcases hz' with ⟨w, rfl⟩; exact ⟨w, rfl⟩⟩

@[simp] theorem coe_blockDigitEquiv (w : Fin 4 → Fin 2) :
    (blockDigitEquiv w : ℂ) = blockDigit w := rfl

@[simp] theorem blockDigit_blockDigitEquiv_symm (b : twinDragonDigits) :
    blockDigit (blockDigitEquiv.symm b) = (b : ℂ) :=
  congr_arg Subtype.val (blockDigitEquiv.apply_symm_apply b)

/-- Every digit in `twinDragonDigits` is a Gaussian integer. -/
theorem isGaussianInt_of_mem_twinDragonDigits {b : ℂ} (hb : b ∈ twinDragonDigits) :
    IsGaussianInt b := by
  have hb' : b ∈ Set.range blockDigit := by rw [range_blockDigit]; exact hb
  rcases hb' with ⟨w, rfl⟩; rw [blockDigit_def]
  exact (((IsGaussianInt.natCast _).mul (IsGaussianInt.twinDragonBase.pow 3)).add
    ((IsGaussianInt.natCast _).mul (IsGaussianInt.twinDragonBase.pow 2))).add
      ((IsGaussianInt.natCast _).mul IsGaussianInt.twinDragonBase) |>.add
        (IsGaussianInt.natCast _)

/-- Every digit $b \in \mathcal{D}$ has real part in $\{-1, 0, 1, 2, 3\}$. -/
theorem re_mem_of_mem_twinDragonDigits {b : ℂ} (hb : b ∈ twinDragonDigits) :
    b.re ∈ ({-1, 0, 1, 2, 3} : Set ℝ) := by
  have hb' : b ∈ Set.range blockDigit := by rw [range_blockDigit]; exact hb
  rcases hb' with ⟨w, rfl⟩; rw [blockDigit_re]
  have h0 := (w 0).isLt; have h2 := (w 2).isLt; have h3 := (w 3).isLt
  have hval : 2 * (w 0 : ℤ) - (w 2 : ℤ) + (w 3 : ℤ) = -1 ∨
      2 * (w 0 : ℤ) - (w 2 : ℤ) + (w 3 : ℤ) = 0 ∨
      2 * (w 0 : ℤ) - (w 2 : ℤ) + (w 3 : ℤ) = 1 ∨
      2 * (w 0 : ℤ) - (w 2 : ℤ) + (w 3 : ℤ) = 2 ∨
      2 * (w 0 : ℤ) - (w 2 : ℤ) + (w 3 : ℤ) = 3 := by omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hval with h | h | h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; left; exact_mod_cast h
  · right; right; right; left; exact_mod_cast h
  · right; right; right; right; exact_mod_cast h

/-- Every digit $b \in \mathcal{D}$ has imaginary part in $\{-2, -1, 0, 1, 2, 3\}$. -/
theorem im_mem_of_mem_twinDragonDigits {b : ℂ} (hb : b ∈ twinDragonDigits) :
    b.im ∈ ({-2, -1, 0, 1, 2, 3} : Set ℝ) := by
  have hb' : b ∈ Set.range blockDigit := by rw [range_blockDigit]; exact hb
  rcases hb' with ⟨w, rfl⟩; rw [blockDigit_im]
  have h0 := (w 0).isLt; have h1 := (w 1).isLt; have h2 := (w 2).isLt
  have hval : 2 * (w 0 : ℤ) - 2 * (w 1 : ℤ) + (w 2 : ℤ) = -2 ∨
      2 * (w 0 : ℤ) - 2 * (w 1 : ℤ) + (w 2 : ℤ) = -1 ∨
      2 * (w 0 : ℤ) - 2 * (w 1 : ℤ) + (w 2 : ℤ) = 0 ∨
      2 * (w 0 : ℤ) - 2 * (w 1 : ℤ) + (w 2 : ℤ) = 1 ∨
      2 * (w 0 : ℤ) - 2 * (w 1 : ℤ) + (w 2 : ℤ) = 2 ∨
      2 * (w 0 : ℤ) - 2 * (w 1 : ℤ) + (w 2 : ℤ) = 3 := by omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hval with h | h | h | h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; left; exact_mod_cast h
  · right; right; right; left; exact_mod_cast h
  · right; right; right; right; left; exact_mod_cast h
  · right; right; right; right; right; exact_mod_cast h

/-- Finite $m$-step base-$(-4)$ integer evaluation
$\sum_{k=0}^{m-1} u_k (-4)^{m - 1 - k}$ for a word $u : \mathrm{Fin}\, m \to \mathcal{D}$. -/
noncomputable def levelNegFourSum (m : ℕ) (u : Fin m → twinDragonDigits) : ℂ :=
  ∑ k : Fin m, (u k : ℂ) * (-4 : ℂ) ^ (m - 1 - (k : ℕ))

theorem levelNegFourSum_def (m : ℕ) (u : Fin m → twinDragonDigits) :
    levelNegFourSum m u = ∑ k : Fin m, (u k : ℂ) * (-4 : ℂ) ^ (m - 1 - (k : ℕ)) := rfl

@[simp] theorem levelNegFourSum_zero (u : Fin 0 → twinDragonDigits) :
    levelNegFourSum 0 u = 0 := by simp [levelNegFourSum]

/-- Recurrence splitting the last digit of `levelNegFourSum (m + 1) u`. -/
theorem levelNegFourSum_succ (m : ℕ) (u : Fin (m + 1) → twinDragonDigits) :
    levelNegFourSum (m + 1) u =
      (-4 : ℂ) * levelNegFourSum m (u ∘ Fin.castSucc) + (u (Fin.last m) : ℂ) := by
  rw [levelNegFourSum_def, Fin.sum_univ_castSucc, levelNegFourSum_def, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < m := i.isLt
    have hexp : m + 1 - 1 - (Fin.castSucc i : ℕ) = (m - 1 - (i : ℕ)) + 1 := by
      simp [Fin.val_castSucc]; omega
    rw [hexp, pow_succ, Function.comp_apply]; ring
  · simp

/-- Every finite base-$(-4)$ level sum with digits in $\mathcal{D}$ is a Gaussian integer. -/
theorem isGaussianInt_levelNegFourSum (m : ℕ) (u : Fin m → twinDragonDigits) :
    IsGaussianInt (levelNegFourSum m u) := by
  rw [levelNegFourSum_def]
  refine IsGaussianInt.sum _ fun k _ ↦ (isGaussianInt_of_mem_twinDragonDigits (u k).prop).mul ?_
  simpa using (IsGaussianInt.intCast (-4)).pow (m - 1 - (k : ℕ))

/-- Finite base-$(-4)$ level sums over $\mathcal{D}$ are injective at every length $m$. -/
theorem injective_levelNegFourSum (m : ℕ) : Function.Injective (levelNegFourSum m) := by
  induction m with
  | zero => intro u₁ u₂ _; exact Subsingleton.elim u₁ u₂
  | succ m ih =>
      intro u₁ u₂ h
      rw [levelNegFourSum_succ, levelNegFourSum_succ] at h
      let w₁ := blockDigitEquiv.symm (u₁ (Fin.last m))
      let w₂ := blockDigitEquiv.symm (u₂ (Fin.last m))
      have hw₁_eq : (u₁ (Fin.last m) : ℂ) = blockDigit w₁ :=
        (blockDigit_blockDigitEquiv_symm _).symm
      have hw₂_eq : (u₂ (Fin.last m) : ℂ) = blockDigit w₂ :=
        (blockDigit_blockDigitEquiv_symm _).symm
      have hgauss : IsGaussianInt
          (levelNegFourSum m (u₂ ∘ Fin.castSucc) - levelNegFourSum m (u₁ ∘ Fin.castSucc)) :=
        (isGaussianInt_levelNegFourSum m _).sub (isGaussianInt_levelNegFourSum m _)
      rcases hgauss with ⟨a, c, hac⟩
      have hdiff : blockDigit w₁ - blockDigit w₂ =
          (-4 : ℂ) * ((a : ℂ) + (c : ℂ) * Complex.I) := by
        rw [← hw₁_eq, ← hw₂_eq, ← hac]; linear_combination h
      have hre : (2 * (w₁ 0 : ℤ) - (w₁ 2 : ℤ) + (w₁ 3 : ℤ)) -
          (2 * (w₂ 0 : ℤ) - (w₂ 2 : ℤ) + (w₂ 3 : ℤ)) = -4 * a := by
        have h' := congr_arg Complex.re hdiff; simp only [Complex.sub_re, blockDigit_re] at h'
        have h'' : (2 * ((w₁ 0 : ℕ) : ℝ) - ((w₁ 2 : ℕ) : ℝ) + ((w₁ 3 : ℕ) : ℝ)) -
            (2 * ((w₂ 0 : ℕ) : ℝ) - ((w₂ 2 : ℕ) : ℝ) + ((w₂ 3 : ℕ) : ℝ)) = -4 * (a : ℝ) := by
          simpa using h'
        exact_mod_cast h''
      have him : (2 * (w₁ 0 : ℤ) - 2 * (w₁ 1 : ℤ) + (w₁ 2 : ℤ)) -
          (2 * (w₂ 0 : ℤ) - 2 * (w₂ 1 : ℤ) + (w₂ 2 : ℤ)) = -4 * c := by
        have h' := congr_arg Complex.im hdiff; simp only [Complex.sub_im, blockDigit_im] at h'
        have h'' : (2 * ((w₁ 0 : ℕ) : ℝ) - 2 * ((w₁ 1 : ℕ) : ℝ) + ((w₁ 2 : ℕ) : ℝ)) -
            (2 * ((w₂ 0 : ℕ) : ℝ) - 2 * ((w₂ 1 : ℕ) : ℝ) + ((w₂ 2 : ℕ) : ℝ)) = -4 * (c : ℝ) := by
          simpa using h'
        exact_mod_cast h''
      have hw_eq : w₁ = w₂ := by
        have h10 := (w₁ 0).isLt; have h11 := (w₁ 1).isLt
        have h12 := (w₁ 2).isLt; have h13 := (w₁ 3).isLt
        have h20 := (w₂ 0).isLt; have h21 := (w₂ 1).isLt
        have h22 := (w₂ 2).isLt; have h23 := (w₂ 3).isLt
        ext j; fin_cases j <;> simp <;> omega
      have hlast : u₁ (Fin.last m) = u₂ (Fin.last m) := blockDigitEquiv.symm.injective hw_eq
      have hinit : u₁ ∘ Fin.castSucc = u₂ ∘ Fin.castSucc := by
        apply ih; apply mul_left_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0)
        rw [hlast] at h; linear_combination h
      ext i
      exact Fin.lastCases (congr_arg Subtype.val hlast)
        (fun j ↦ congr_arg Subtype.val (congr_fun hinit j)) i

/-- Infinite base-$(-4)$ series $\sum_{k=0}^\infty b_k / (-4)^{k+1}$ for $b : \mathbb{N} \to
\mathbb{C}$. -/
noncomputable def negFourSeries (b : ℕ → ℂ) : ℂ := ∑' k : ℕ, b k / (-4 : ℂ) ^ (k + 1)

theorem negFourSeries_def (b : ℕ → ℂ) :
    negFourSeries b = ∑' k : ℕ, b k / (-4 : ℂ) ^ (k + 1) := rfl

private lemma norm_of_mem_twinDragonDigits_le_six {b : ℂ} (hb : b ∈ twinDragonDigits) :
    ‖b‖ ≤ 6 := by
  have hre := re_mem_of_mem_twinDragonDigits hb; have him := im_mem_of_mem_twinDragonDigits hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre him
  have habs_re : |b.re| ≤ 3 := by rcases hre with h | h | h | h | h <;> rw [h] <;> norm_num
  have habs_im : |b.im| ≤ 3 := by rcases him with h | h | h | h | h | h <;> rw [h] <;> norm_num
  linarith [Complex.norm_le_abs_re_add_abs_im b]

/-- Norm-bounded sequences $b : \mathbb{N} \to \mathbb{C}$ produce summable base-$(-4)$ series. -/
theorem summable_negFourSeries_of_norm_bounded {b : ℕ → ℂ} {M : ℝ} (hb : ∀ k, ‖b k‖ ≤ M) :
    Summable (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ ↦ M * (1 / 4 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left M
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_div, norm_pow, show ‖(-4 : ℂ)‖ = 4 by norm_num, div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_right (hb k) (by positivity)

/-- Digit sequences in $\mathcal{D}$ produce summable base-$(-4)$ series. -/
theorem summable_negFourSeries {b : ℕ → ℂ} (hb : ∀ k, b k ∈ twinDragonDigits) :
    Summable (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) :=
  summable_negFourSeries_of_norm_bounded (M := 6) fun k ↦
    norm_of_mem_twinDragonDigits_le_six (hb k)

/-- The canonical base-$(-4)$ coding map $\mathcal{D}^{\mathbb{N}} \to \mathbb{C}$ sending an
infinite digit stream $b$ to $\sum_{k=0}^\infty b_k / (-4)^{k+1}$. -/
noncomputable def negFourCoding (b : ℕ → twinDragonDigits) : ℂ :=
  negFourSeries (fun k ↦ (b k : ℂ))

theorem negFourCoding_def (b : ℕ → twinDragonDigits) :
    negFourCoding b = negFourSeries (fun k ↦ (b k : ℂ)) := rfl

/-- The base-$(-4)$ coding map $\mathcal{D}^{\mathbb{N}} \to \mathbb{C}$ is continuous with respect
to the product topology on $\mathcal{D}^{\mathbb{N}}$. -/
theorem continuous_negFourCoding : Continuous negFourCoding := by
  have hgeom : Summable (fun k : ℕ ↦ (6 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left 6
  refine continuous_tsum
    (fun k ↦ (continuous_subtype_val.comp (continuous_apply k)).div_const _) hgeom fun k b ↦ ?_
  rw [norm_div, norm_pow, show ‖(-4 : ℂ)‖ = 4 by norm_num, div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_right (norm_of_mem_twinDragonDigits_le_six (b k).prop) (by positivity)

private lemma four_block_sum_eq (d : ℕ → Fin 2) (k : ℕ) :
    (((d (4 * k) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 1) +
        ((d (4 * k + 1) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 2) +
        ((d (4 * k + 2) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 3) +
        ((d (4 * k + 3) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 4)) =
      blockDigit (fun j : Fin 4 ↦ d (4 * k + (j : ℕ))) / (-4 : ℂ) ^ (k + 1) := by
  have hα : twinDragonBase ≠ 0 := twinDragonBase_ne_zero
  have hpow4 : twinDragonBase ^ (4 * k + 4) = (-4 : ℂ) ^ (k + 1) := by
    rw [show 4 * k + 4 = 4 * (k + 1) by omega, pow_mul, twinDragonBase_pow_four]
  have h1 : twinDragonBase ^ (4 * k + 4) = twinDragonBase ^ (4 * k + 1) * twinDragonBase ^ 3 := by
    rw [← pow_add]
  have h2 : twinDragonBase ^ (4 * k + 4) = twinDragonBase ^ (4 * k + 2) * twinDragonBase ^ 2 := by
    rw [← pow_add]
  have h3 : twinDragonBase ^ (4 * k + 4) = twinDragonBase ^ (4 * k + 3) * twinDragonBase := by
    rw [← pow_succ]
  rw [← hpow4, blockDigit_def]
  simp only [Fin.val_zero, add_zero, Fin.val_one, Fin.isValue]
  rw [show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have hne1 : twinDragonBase ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ hα
  have hne2 : twinDragonBase ^ (4 * k + 2) ≠ 0 := pow_ne_zero _ hα
  have hne3 : twinDragonBase ^ (4 * k + 3) ≠ 0 := pow_ne_zero _ hα
  have hne4 : twinDragonBase ^ (4 * k + 4) ≠ 0 := pow_ne_zero _ hα
  rw [eq_div_iff hne4]
  calc (((d (4 * k) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 1) +
        ((d (4 * k + 1) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 2) +
        ((d (4 * k + 2) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 3) +
        ((d (4 * k + 3) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 4)) *
          twinDragonBase ^ (4 * k + 4)
    _ = ((d (4 * k) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 1) *
          (twinDragonBase ^ (4 * k + 1) * twinDragonBase ^ 3) +
        ((d (4 * k + 1) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 2) *
          (twinDragonBase ^ (4 * k + 2) * twinDragonBase ^ 2) +
        ((d (4 * k + 2) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 3) *
          (twinDragonBase ^ (4 * k + 3) * twinDragonBase) +
        ((d (4 * k + 3) : ℕ) : ℂ) / twinDragonBase ^ (4 * k + 4) *
          twinDragonBase ^ (4 * k + 4) := by rw [← h1, ← h2, ← h3]; ring
    _ = ((d (4 * k) : ℕ) : ℂ) * twinDragonBase ^ 3 +
        ((d (4 * k + 1) : ℕ) : ℂ) * twinDragonBase ^ 2 +
        ((d (4 * k + 2) : ℕ) : ℂ) * twinDragonBase +
        ((d (4 * k + 3) : ℕ) : ℂ) := by field_simp [hne1, hne2, hne3, hne4]

private lemma alphaSeries_eq_negFourSeries_blockDigit (d : ℕ → Fin 2) :
    alphaSeries (fun n ↦ (d n : ℕ)) =
      negFourSeries (fun k ↦ blockDigit (fun j : Fin 4 ↦ d (4 * k + (j : ℕ)))) := by
  let f : ℕ → ℂ := fun n ↦ ((d n : ℕ) : ℂ) / twinDragonBase ^ (n + 1)
  let g : ℕ → ℂ := fun k ↦ blockDigit (fun j : Fin 4 ↦ d (4 * k + (j : ℕ))) / (-4 : ℂ) ^ (k + 1)
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range (4 * N), f n = ∑ k ∈ Finset.range N, g k := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
        rw [show 4 * (N + 1) = 4 * N + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ]
        have hterm := four_block_sum_eq d N; dsimp [f, g]; linear_combination hterm
  have hf : Summable f := summable_alphaSeries_fin2 d
  have hg : Summable g := summable_negFourSeries fun k ↦ blockDigit_mem_twinDragonDigits _
  have h4N : Filter.Tendsto (fun N : ℕ ↦ 4 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) Filter.tendsto_id
  have htf : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k) Filter.atTop (nhds (∑' n, f n)) :=
    (hf.hasSum.tendsto_sum_nat.comp h4N).congr hpartial
  exact tendsto_nhds_unique htf hg.hasSum.tendsto_sum_nat

/-- Base-$(-4)$ characterization of the Knuth Twin Dragon $\mathcal{K}$: $z \in \mathcal{K}$ if and
only if $z = \sum_{k=1}^\infty b_k / (-4)^k$ for some digit sequence $b_k \in \mathcal{D}$. -/
theorem mem_twinDragon_iff_baseNegFour {z : ℂ} :
    z ∈ twinDragon ↔
      ∃ b : ℕ → ℂ, (∀ k, b k ∈ twinDragonDigits) ∧
        HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) z := by
  rw [mem_twinDragon_iff_fin2]
  constructor
  · rintro ⟨d, rfl⟩
    let b : ℕ → ℂ := fun k ↦ blockDigit (fun j : Fin 4 ↦ d (4 * k + (j : ℕ)))
    have hb : ∀ k, b k ∈ twinDragonDigits := fun k ↦ blockDigit_mem_twinDragonDigits _
    refine ⟨b, hb, ?_⟩
    rw [alphaSeries_eq_negFourSeries_blockDigit d]
    exact (summable_negFourSeries hb).hasSum
  · rintro ⟨b, hb, hsum⟩
    let w : ℕ → Fin 4 → Fin 2 := fun k ↦ blockDigitEquiv.symm ⟨b k, hb k⟩
    let d : ℕ → Fin 2 := fun n ↦ w (n / 4) ⟨n % 4, Nat.mod_lt _ (by omega)⟩
    refine ⟨d, ?_⟩
    rw [alphaSeries_eq_negFourSeries_blockDigit d]
    have hblock : ∀ k, blockDigit (fun j : Fin 4 ↦ d (4 * k + (j : ℕ))) = b k := by
      intro k
      have hw : (fun j : Fin 4 ↦ d (4 * k + (j : ℕ))) = w k := by
        ext j; dsimp [d]; have hj := j.isLt
        have hdiv : (4 * k + (j : ℕ)) / 4 = k := by omega
        have hmod : (4 * k + (j : ℕ)) % 4 = (j : ℕ) := by omega
        simp only [hdiv]
        exact congr_arg (fun r : Fin 4 ↦ ((w k r : Fin 2) : ℕ)) (Fin.ext hmod)
      rw [hw]; exact blockDigit_blockDigitEquiv_symm ⟨b k, hb k⟩
    rw [negFourSeries_def]; simp_rw [hblock]; exact hsum.tsum_eq

/-- Base-$(-4)$ `tsum` characterization of `twinDragon`. -/
theorem mem_twinDragon_iff_baseNegFour_tsum {z : ℂ} :
    z ∈ twinDragon ↔ ∃ b : ℕ → ℂ, (∀ k, b k ∈ twinDragonDigits) ∧ negFourSeries b = z := by
  rw [mem_twinDragon_iff_baseNegFour]
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  rw [negFourSeries_def, (summable_negFourSeries hb).hasSum_iff]

/-- The range of `negFourCoding` equals `twinDragon`. -/
@[simp] theorem range_negFourCoding : Set.range negFourCoding = twinDragon := by
  ext z; rw [mem_twinDragon_iff_baseNegFour_tsum, Set.mem_range]
  exact ⟨fun ⟨b, h⟩ ↦ ⟨fun k ↦ (b k : ℂ), fun k ↦ (b k).prop, h⟩,
    fun ⟨b, hb, h⟩ ↦ ⟨fun k ↦ ⟨b k, hb k⟩, h⟩⟩

/-- The Knuth Twin Dragon $\mathcal{K}$ is a compact subset of $\mathbb{C}$. -/
theorem isCompact_twinDragon : IsCompact twinDragon := by
  have : Fintype twinDragonDigits := Finset.fintypeCoeSort twinDragonDigits
  rw [← range_negFourCoding]; exact isCompact_range continuous_negFourCoding

/-- The Knuth Twin Dragon $\mathcal{K}$ is a closed subset of $\mathbb{C}$. -/
theorem isClosed_twinDragon : IsClosed twinDragon := isCompact_twinDragon.isClosed

/-- The origin $0 \in \mathbb{C}$ belongs to the Knuth Twin Dragon $\mathcal{K}$. -/
theorem zero_mem_twinDragon : (0 : ℂ) ∈ twinDragon := by
  rw [mem_twinDragon_iff]; exact ⟨fun _ ↦ 0, fun _ ↦ by simp, by simp⟩

/-- The Knuth Twin Dragon $\mathcal{K}$ is nonempty. -/
theorem twinDragon_nonempty : twinDragon.Nonempty := ⟨0, zero_mem_twinDragon⟩

private lemma alphaSeries_shift (d : ℕ → Fin 2) :
    twinDragonBase * alphaSeries (fun k ↦ (d k : ℕ)) =
      ((d 0 : ℕ) : ℂ) + alphaSeries (fun k ↦ (d (k + 1) : ℕ)) := by
  have hα : twinDragonBase ≠ 0 := twinDragonBase_ne_zero
  rw [alphaSeries_def, alphaSeries_def,
    (summable_alphaSeries_fin2 d).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · rw [pow_one, mul_div_cancel₀ _ hα]
  · refine tsum_congr fun k ↦ ?_
    rw [pow_succ']; field_simp [hα, pow_ne_zero (k + 1) hα]

/-- Self-similarity equation of the Knuth Twin Dragon:
$\alpha \mathcal{K} = \mathcal{K} \cup (\mathcal{K} + 1)$. -/
theorem twinDragonBase_smul_twinDragon :
    twinDragonBase • twinDragon = twinDragon ∪ (twinDragon + ({1} : Set ℂ)) := by
  ext w; rw [Set.mem_smul_set, Set.mem_union, Set.add_singleton, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_twinDragon_iff_fin2] at hz; rcases hz with ⟨d, rfl⟩
    have hsmul : twinDragonBase • alphaSeries (fun k ↦ (d k : ℕ)) =
        twinDragonBase * alphaSeries (fun k ↦ (d k : ℕ)) := rfl
    rw [hsmul, alphaSeries_shift d]
    have hz' : alphaSeries (fun k ↦ (d (k + 1) : ℕ)) ∈ twinDragon :=
      mem_twinDragon_iff_fin2.mpr ⟨fun k ↦ d (k + 1), rfl⟩
    have hd0 : (d 0 : ℕ) = 0 ∨ (d 0 : ℕ) = 1 := by have := (d 0).isLt; omega
    rcases hd0 with h0 | h1
    · left; simpa [h0] using hz'
    · right; exact ⟨alphaSeries (fun k ↦ (d (k + 1) : ℕ)), hz', by simp [h1, add_comm]⟩
  · rintro (hw | ⟨z, hz, rfl⟩)
    · rw [mem_twinDragon_iff_fin2] at hw; rcases hw with ⟨d', rfl⟩
      let d : ℕ → Fin 2 := fun | 0 => 0 | k + 1 => d' k
      refine ⟨alphaSeries (fun k ↦ (d k : ℕ)), mem_twinDragon_iff_fin2.mpr ⟨d, rfl⟩, ?_⟩
      change twinDragonBase * alphaSeries (fun k ↦ (d k : ℕ)) = _
      rw [alphaSeries_shift d]; simp [d]
    · rw [mem_twinDragon_iff_fin2] at hz; rcases hz with ⟨d', rfl⟩
      let d : ℕ → Fin 2 := fun | 0 => 1 | k + 1 => d' k
      refine ⟨alphaSeries (fun k ↦ (d k : ℕ)), mem_twinDragon_iff_fin2.mpr ⟨d, rfl⟩, ?_⟩
      change twinDragonBase * alphaSeries (fun k ↦ (d k : ℕ)) = _
      rw [alphaSeries_shift d]; simp [d, add_comm]

private lemma tsum_inv_sixteen : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) = 1 / 15 := by
  have h := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 1)
  have hshift : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1)) =
      (1 / 16 : ℝ) * ∑' m : ℕ, (1 / 16 : ℝ) ^ m := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  rw [hshift, h]; norm_num

private lemma summable_real_div_neg_four {x : ℕ → ℝ} {M : ℝ} (hx : ∀ k, |x k| ≤ M) :
    Summable (fun k : ℕ ↦ x k / (-4 : ℝ) ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ ↦ M * (1 / 4 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ] using
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
        (1 / 4 : ℝ)).mul_left M
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
    div_eq_mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_right (hx k) (by positivity)

private lemma tsum_pair_grouping {x : ℕ → ℝ} (hx : Summable (fun k ↦ x k / (-4 : ℝ) ^ (k + 1))) :
    (∑' k : ℕ, x k / (-4 : ℝ) ^ (k + 1)) =
      ∑' m : ℕ, ((-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)) := by
  let f : ℕ → ℝ := fun k ↦ x k / (-4 : ℝ) ^ (k + 1)
  let g : ℕ → ℝ := fun m ↦ (-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)
  have hpair : ∀ m : ℕ, f (2 * m) + f (2 * m + 1) = g m := by
    intro m; dsimp [f, g]
    have h1 : (-4 : ℝ) ^ (2 * m + 1) = -(4 * (16 : ℝ) ^ m) := by
      rw [pow_succ', pow_mul]; norm_num
    have h2 : (-4 : ℝ) ^ (2 * m + 2) = 16 * (16 : ℝ) ^ m := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_succ']; norm_num
    have h3 : (1 / 16 : ℝ) ^ (m + 1) = 1 / (16 * (16 : ℝ) ^ m) := by
      rw [one_div, inv_pow, pow_succ', one_div]
    rw [h1, h2, h3]
    have hpos : (16 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hpos]; ring
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), f k = ∑ m ∈ Finset.range N, g m := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, ← hpair N]; ring
  have hf : Summable f := hx
  have hg : Summable g :=
    ((hf.comp_injective fun a b hab ↦ by omega).add
      (hf.comp_injective fun a b hab ↦ by omega)).congr hpair
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N ↦ by dsimp; omega) Filter.tendsto_id
  have htf : Filter.Tendsto (fun N ↦ ∑ m ∈ Finset.range N, g m) Filter.atTop (nhds (∑' k, f k)) :=
    (hf.hasSum.tendsto_sum_nat.comp h2N).congr hpartial
  exact tendsto_nhds_unique htf hg.hasSum.tendsto_sum_nat

private lemma tsum_div_neg_four_mem_Icc {x : ℕ → ℝ} {L U : ℝ}
    (hx : ∀ k, x k ∈ Set.Icc L U) :
    (∑' k : ℕ, x k / (-4 : ℝ) ^ (k + 1)) ∈ Set.Icc ((-4 * U + L) / 15) ((-4 * L + U) / 15) := by
  have hsum_x : Summable (fun k ↦ x k / (-4 : ℝ) ^ (k + 1)) := by
    refine summable_real_div_neg_four (M := max |L| |U|) fun k ↦ ?_
    rcases hx k with ⟨hL, hU⟩
    exact abs_le.mpr ⟨by linarith [le_abs_self (-L), abs_neg L, le_max_left |L| |U|],
      by linarith [le_abs_self U, le_max_right |L| |U|]⟩
  have hgeom : Summable (fun m : ℕ ↦ (1 / 16 : ℝ) ^ (m + 1)) := by
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 16 : ℝ) < 1)).mul_right
        (1 / 16 : ℝ)
  rw [tsum_pair_grouping hsum_x]
  let g : ℕ → ℝ := fun m ↦ (-4 * x (2 * m) + x (2 * m + 1)) * (1 / 16 : ℝ) ^ (m + 1)
  have hg : Summable g := by
    refine Summable.of_norm_bounded
      (hgeom.mul_left (max |-4 * U + L| |-4 * L + U|)) fun m ↦ ?_
    dsimp [g]
    have h16 : |(1 / 16 : ℝ) ^ (m + 1)| = (1 / 16 : ℝ) ^ (m + 1) := abs_of_pos (by positivity)
    rw [abs_mul, h16]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases hx (2 * m) with ⟨hL0, hU0⟩; rcases hx (2 * m + 1) with ⟨hL1, hU1⟩
    exact abs_le.mpr
      ⟨by linarith [neg_le_abs (-4 * U + L), le_max_left |-4 * U + L| |-4 * L + U|],
       by linarith [le_abs_self (-4 * L + U), le_max_right |-4 * U + L| |-4 * L + U|]⟩
  constructor
  · calc (-4 * U + L) / 15
      _ = (-4 * U + L) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := by rw [tsum_inv_sixteen]; ring
      _ = ∑' m : ℕ, (-4 * U + L) * (1 / 16 : ℝ) ^ (m + 1) := tsum_mul_left.symm
      _ ≤ ∑' m : ℕ, g m :=
          Summable.tsum_le_tsum
            (fun m ↦ mul_le_mul_of_nonneg_right
              (by linarith [(hx (2 * m)).2, (hx (2 * m + 1)).1]) (by positivity))
            (hgeom.mul_left _) hg
  · calc ∑' m : ℕ, g m
      _ ≤ ∑' m : ℕ, (-4 * L + U) * (1 / 16 : ℝ) ^ (m + 1) :=
          Summable.tsum_le_tsum
            (fun m ↦ mul_le_mul_of_nonneg_right
              (by linarith [(hx (2 * m)).1, (hx (2 * m + 1)).2]) (by positivity))
            hg (hgeom.mul_left _)
      _ = (-4 * L + U) * ∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 1) := tsum_mul_left
      _ = (-4 * L + U) / 15 := by rw [tsum_inv_sixteen]; ring

private lemma hasSum_re_im_negFour {b : ℕ → ℂ} {z : ℂ}
    (hz : HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) z) :
    HasSum (fun k : ℕ ↦ (b k).re / (-4 : ℝ) ^ (k + 1)) z.re ∧
      HasSum (fun k : ℕ ↦ (b k).im / (-4 : ℝ) ^ (k + 1)) z.im := by
  have hcast : ∀ k : ℕ, (-4 : ℂ) ^ (k + 1) = (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    intro k; push_cast; rfl
  constructor
  · convert Complex.hasSum_re hz using 1; ext k; rw [hcast k, Complex.div_ofReal_re]
  · convert Complex.hasSum_im hz using 1; ext k; rw [hcast k, Complex.div_ofReal_im]

/-- Every point $z \in \mathcal{K}$ has real part in $[-13/15, 7/15]$. -/
theorem re_mem_Icc_of_mem_twinDragon {z : ℂ} (hz : z ∈ twinDragon) :
    z.re ∈ Set.Icc (-13 / 15) (7 / 15) := by
  rw [mem_twinDragon_iff_baseNegFour] at hz; rcases hz with ⟨b, hb, hsum⟩
  rw [← (hasSum_re_im_negFour hsum).1.tsum_eq]
  have hmem := tsum_div_neg_four_mem_Icc (x := fun k ↦ (b k).re) (L := -1) (U := 3) fun k ↦ by
    have hre := re_mem_of_mem_twinDragonDigits (hb k)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
    rcases hre with h | h | h | h | h <;> rw [h] <;> constructor <;> norm_num
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- The minimum real part of points in the Knuth Twin Dragon $\mathcal{K}$ is $-13/15$. -/
theorem isLeast_re_twinDragon : IsLeast (Complex.re '' twinDragon) (-13 / 15) := by
  refine ⟨?_, ?_⟩
  · let b : ℕ → ℂ := fun k ↦ if k % 2 = 0 then 3 else -1 + Complex.I
    have hb : ∀ k, b k ∈ twinDragonDigits := by
      intro k; dsimp [b]; split_ifs <;> simp [twinDragonDigits_def]
    refine ⟨negFourSeries b, mem_twinDragon_iff_baseNegFour_tsum.mpr ⟨b, hb, rfl⟩, ?_⟩
    have hre_sum := (hasSum_re_im_negFour (summable_negFourSeries hb).hasSum).1
    rw [negFourSeries_def, ← hre_sum.tsum_eq, tsum_pair_grouping hre_sum.summable]
    have hterm : ∀ m : ℕ, (-4 * (b (2 * m)).re + (b (2 * m + 1)).re) = -13 := by
      intro m
      simp [b, show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega]; norm_num
    simp_rw [hterm, tsum_mul_left, tsum_inv_sixteen]; norm_num
  · rintro _ ⟨z, hz, rfl⟩; exact (re_mem_Icc_of_mem_twinDragon hz).1

/-- The maximum real part of points in the Knuth Twin Dragon $\mathcal{K}$ is $7/15$. -/
theorem isGreatest_re_twinDragon : IsGreatest (Complex.re '' twinDragon) (7 / 15) := by
  refine ⟨?_, ?_⟩
  · let b : ℕ → ℂ := fun k ↦ if k % 2 = 0 then -1 + Complex.I else 3
    have hb : ∀ k, b k ∈ twinDragonDigits := by
      intro k; dsimp [b]; split_ifs <;> simp [twinDragonDigits_def]
    refine ⟨negFourSeries b, mem_twinDragon_iff_baseNegFour_tsum.mpr ⟨b, hb, rfl⟩, ?_⟩
    have hre_sum := (hasSum_re_im_negFour (summable_negFourSeries hb).hasSum).1
    rw [negFourSeries_def, ← hre_sum.tsum_eq, tsum_pair_grouping hre_sum.summable]
    have hterm : ∀ m : ℕ, (-4 * (b (2 * m)).re + (b (2 * m + 1)).re) = 7 := by
      intro m
      simp [b, show (2 * m) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega]; norm_num
    simp_rw [hterm, tsum_mul_left, tsum_inv_sixteen]; norm_num
  · rintro _ ⟨z, hz, rfl⟩; exact (re_mem_Icc_of_mem_twinDragon hz).2

/-- Every point $z \in \mathcal{K}$ has imaginary part in $[-14/15, 11/15]$. -/
theorem im_mem_Icc_of_mem_twinDragon {z : ℂ} (hz : z ∈ twinDragon) :
    z.im ∈ Set.Icc (-14 / 15) (11 / 15) := by
  rw [mem_twinDragon_iff_baseNegFour] at hz; rcases hz with ⟨b, hb, hsum⟩
  rw [← (hasSum_re_im_negFour hsum).2.tsum_eq]
  have hmem := tsum_div_neg_four_mem_Icc (x := fun k ↦ (b k).im) (L := -2) (U := 3) fun k ↦ by
    have him := im_mem_of_mem_twinDragonDigits (hb k)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at him
    rcases him with h | h | h | h | h | h <;> rw [h] <;> constructor <;> norm_num
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Every point $z \in \mathcal{K}$ satisfies $\|z\| \le 2$. -/
theorem norm_le_two_of_mem_twinDragon {z : ℂ} (hz : z ∈ twinDragon) : ‖z‖ ≤ 2 := by
  rcases re_mem_Icc_of_mem_twinDragon hz with ⟨hre₁, hre₂⟩
  rcases im_mem_Icc_of_mem_twinDragon hz with ⟨him₁, him₂⟩
  have habs_re : |z.re| ≤ 13 / 15 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_im : |z.im| ≤ 14 / 15 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-! ### Section 3: Planar Lines $\Delta_{p,q,r}$ and Base-$(-4)$ Intersection Characterization -/

/-- The locus $\Delta_{p,q,r} = \{x + iy \in \mathbb{C} : px + qy = r\}$ in the complex plane. -/
def planarLine (p q r : ℝ) : Set ℂ := {z : ℂ | p * z.re + q * z.im = r}

theorem planarLine_def (p q r : ℝ) :
    planarLine p q r = {z : ℂ | p * z.re + q * z.im = r} := rfl

@[simp, grind =] theorem mem_planarLine_iff {p q r : ℝ} {z : ℂ} :
    z ∈ planarLine p q r ↔ p * z.re + q * z.im = r := Iff.rfl

/-- Every planar locus $\Delta_{p,q,r}$ is closed in $\mathbb{C}$. -/
theorem isClosed_planarLine (p q r : ℝ) : IsClosed (planarLine p q r) :=
  isClosed_eq
    ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))
    continuous_const

/-- Base-$(-4)$ digit characterization of $\mathcal{K} \cap \Delta_{p,q,r}$: a complex number $z$
lies in $\mathcal{K} \cap \Delta_{p,q,r}$ if and only if there exists a digit sequence
$b : \mathbb{N} \to \mathcal{D}$ whose base-$(-4)$ series sums to $z$ and whose projected scalar
series $\sum_{k=1}^\infty (p\,\mathrm{Re}(b_k) + q\,\mathrm{Im}(b_k)) / (-4)^k$ sums to $r$. -/
theorem mem_twinDragon_inter_planarLine_iff (p q r : ℝ) (z : ℂ) :
    z ∈ twinDragon ∩ planarLine p q r ↔
      ∃ b : ℕ → ℂ, (∀ k, b k ∈ twinDragonDigits) ∧
        HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) z ∧
        HasSum (fun k : ℕ ↦ (p * (b k).re + q * (b k).im) / (-4 : ℝ) ^ (k + 1)) r := by
  have hproj : ∀ (b : ℕ → ℂ), HasSum (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) z →
      HasSum (fun k : ℕ ↦ (p * (b k).re + q * (b k).im) / (-4 : ℝ) ^ (k + 1))
        (p * z.re + q * z.im) := by
    intro b hz; obtain ⟨hre, him⟩ := hasSum_re_im_negFour hz
    convert (hre.mul_left p).add (him.mul_left q) using 1; ext k; ring
  rw [Set.mem_inter_iff, mem_twinDragon_iff_baseNegFour, mem_planarLine_iff]
  exact ⟨fun ⟨⟨b, hb, hz⟩, hr⟩ ↦ ⟨b, hb, hz, hr ▸ hproj b hz⟩,
    fun ⟨b, hb, hz, hr⟩ ↦ ⟨⟨b, hb, hz⟩, (hproj b hz).unique hr⟩⟩

/-- `tsum` formulation of `mem_twinDragon_inter_planarLine_iff`. -/
theorem mem_twinDragon_inter_planarLine_iff_tsum (p q r : ℝ) (z : ℂ) :
    z ∈ twinDragon ∩ planarLine p q r ↔
      ∃ b : ℕ → ℂ, (∀ k, b k ∈ twinDragonDigits) ∧ negFourSeries b = z ∧
        (∑' k : ℕ, (p * (b k).re + q * (b k).im) / (-4 : ℝ) ^ (k + 1)) = r := by
  rw [mem_twinDragon_inter_planarLine_iff]
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  have hsum_c : Summable (fun k : ℕ ↦ b k / (-4 : ℂ) ^ (k + 1)) := summable_negFourSeries hb
  have hsum_r : Summable (fun k : ℕ ↦ (p * (b k).re + q * (b k).im) / (-4 : ℝ) ^ (k + 1)) := by
    obtain ⟨hre, him⟩ := hasSum_re_im_negFour hsum_c.hasSum
    exact ((hre.mul_left p).add (him.mul_left q)).summable.congr fun k ↦ by ring
  rw [negFourSeries_def, hsum_c.hasSum_iff, hsum_r.hasSum_iff]

/-! ### Section 4: Boundary Dimension Constants $\lambda$ and $\mathfrak{s}$ -/

private lemma strictMono_cube_sub_sq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ^ 3 - a ^ 2 < b ^ 3 - b ^ 2) : a < b := by
  have hfac : (b ^ 3 - b ^ 2) - (a ^ 3 - a ^ 2) =
      (b - a) * (a * (a - 1) + b * (b - 1) + a * b) := by ring
  have hpos : 0 < a * (a - 1) + b * (b - 1) + a * b := by nlinarith
  nlinarith

/-- There exists a unique real root $\lambda \in \mathbb{R}$ satisfying $\lambda^3 = \lambda^2 + 2$.
-/
theorem existsUnique_twinDragonLambda : ∃! x : ℝ, x ^ 3 = x ^ 2 + 2 := by
  have hex : ∃ x ∈ Set.Icc (1 : ℝ) 2, x ^ 3 - x ^ 2 = 2 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3 - x ^ 2) (Set.Icc 1 2) :=
      ((continuous_pow 3).sub (continuous_pow 2)).continuousOn
    exact intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont (by norm_num)
  rcases hex with ⟨x, _, hx⟩
  refine ⟨x, by linarith, fun y hy ↦ ?_⟩
  have hx1 : 1 < x := by nlinarith [sq_nonneg x]
  have hy1 : 1 < y := by nlinarith [sq_nonneg y]
  have hzero : (y - x) * (x * (x - 1) + y * (y - 1) + x * y) = 0 := by
    calc (y - x) * (x * (x - 1) + y * (y - 1) + x * y)
      _ = (y ^ 3 - y ^ 2) - (x ^ 3 - x ^ 2) := by ring
      _ = 0 := by linarith
  have hpos : 0 < x * (x - 1) + y * (y - 1) + x * y := by nlinarith
  nlinarith

/-- The unique real growth constant $\lambda > 1$ satisfying $\lambda^3 = \lambda^2 + 2$ that
governs the Hausdorff dimension of the boundary of the Knuth Twin Dragon. -/
noncomputable def twinDragonLambda : ℝ := existsUnique_twinDragonLambda.choose

/-- Defining cubic equation $\lambda^3 = \lambda^2 + 2$ of `twinDragonLambda`. -/
theorem twinDragonLambda_pow_three : twinDragonLambda ^ 3 = twinDragonLambda ^ 2 + 2 :=
  existsUnique_twinDragonLambda.choose_spec.1

/-- Any real root of $x^3 = x^2 + 2$ coincides with `twinDragonLambda`. -/
theorem eq_twinDragonLambda_of_pow_three {x : ℝ} (hx : x ^ 3 = x ^ 2 + 2) :
    x = twinDragonLambda :=
  existsUnique_twinDragonLambda.choose_spec.2 x hx

/-- The constant $\lambda$ satisfies $1 < \lambda$. -/
theorem one_lt_twinDragonLambda : 1 < twinDragonLambda := by
  nlinarith [twinDragonLambda_pow_three, sq_nonneg twinDragonLambda]

/-- The constant $\lambda$ is strictly positive. -/
theorem twinDragonLambda_pos : 0 < twinDragonLambda := by linarith [one_lt_twinDragonLambda]

/-- Lower bound $\sqrt{2} < \lambda$. -/
theorem sqrt_two_lt_twinDragonLambda : Real.sqrt 2 < twinDragonLambda := by
  have hs1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ', hsq, mul_comm]
  apply strictMono_cube_sub_sq hs1 one_lt_twinDragonLambda.le
  linarith [twinDragonLambda_pow_three]

/-- Upper bound $\lambda < 7/4$. -/
theorem twinDragonLambda_lt_seven_fourths : twinDragonLambda < 7 / 4 := by
  apply strictMono_cube_sub_sq one_lt_twinDragonLambda.le (by norm_num)
  linarith [twinDragonLambda_pow_three]

/-- The boundary Hausdorff dimension constant
$\mathfrak{s} = \frac{\log \lambda}{\log \sqrt{2}}$ of the Knuth Twin Dragon. -/
noncomputable def twinDragonBoundaryDim : ℝ :=
  Real.log twinDragonLambda / Real.log (Real.sqrt 2)

theorem twinDragonBoundaryDim_def :
    twinDragonBoundaryDim = Real.log twinDragonLambda / Real.log (Real.sqrt 2) := rfl

private lemma log_sqrt_two_pos : 0 < Real.log (Real.sqrt 2) := by
  apply Real.log_pos; rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- The boundary dimension constant satisfies $1 < \mathfrak{s}$. -/
theorem one_lt_twinDragonBoundaryDim : 1 < twinDragonBoundaryDim := by
  rw [twinDragonBoundaryDim_def, one_lt_div log_sqrt_two_pos]
  exact Real.log_lt_log (by positivity) sqrt_two_lt_twinDragonLambda

/-- The boundary dimension constant satisfies $\mathfrak{s} < 2$. -/
theorem twinDragonBoundaryDim_lt_two : twinDragonBoundaryDim < 2 := by
  rw [twinDragonBoundaryDim_def, div_lt_iff₀ log_sqrt_two_pos]
  have hlog2 : 2 * Real.log (Real.sqrt 2) = Real.log 2 := by
    rw [Real.log_sqrt (by norm_num)]; ring
  rw [hlog2]
  exact Real.log_lt_log twinDragonLambda_pos (by linarith [twinDragonLambda_lt_seven_fourths])

/-- Base-$4$ expression $\mathfrak{s} = \frac{\log(\lambda^4)}{\log 4}$. -/
theorem twinDragonBoundaryDim_eq_log_pow_four_div_log_four :
    twinDragonBoundaryDim = Real.log (twinDragonLambda ^ 4) / Real.log 4 := by
  have hlog4 : Real.log 4 = 4 * Real.log (Real.sqrt 2) := by
    have h4 : (4 : ℝ) = (Real.sqrt 2) ^ 4 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ = (Real.sqrt 2 ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = (Real.sqrt 2) ^ 4 := by ring
    calc Real.log 4 = Real.log ((Real.sqrt 2) ^ 4) := congr_arg Real.log h4
      _ = 4 * Real.log (Real.sqrt 2) := by rw [Real.log_pow]; push_cast; rfl
  rw [twinDragonBoundaryDim_def, Real.log_pow, hlog4]; push_cast
  have hne : Real.log (Real.sqrt 2) ≠ 0 := log_sqrt_two_pos.ne'
  field_simp [hne]

/-- Shifted base-$4$ expression $\mathfrak{s} - 1 = \frac{\log(\lambda^4 / 4)}{\log 4}$. -/
theorem twinDragonBoundaryDim_sub_one_eq :
    twinDragonBoundaryDim - 1 = Real.log (twinDragonLambda ^ 4 / 4) / Real.log 4 := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlam4_ne : twinDragonLambda ^ 4 ≠ 0 := pow_ne_zero 4 twinDragonLambda_pos.ne'
  rw [twinDragonBoundaryDim_eq_log_pow_four_div_log_four, Real.log_div hlam4_ne (by norm_num)]
  field_simp [hlog4_pos.ne']

/-- Positivity $0 < \mathfrak{s} - 1$. -/
theorem twinDragonBoundaryDim_sub_one_pos : 0 < twinDragonBoundaryDim - 1 := by
  linarith [one_lt_twinDragonBoundaryDim]

/-- Strict inequality $\mathfrak{s} - 1 < \frac{\log 3}{\log 4}$. -/
theorem twinDragonBoundaryDim_sub_one_lt_log_three_div_log_four :
    twinDragonBoundaryDim - 1 < Real.log 3 / Real.log 4 := by
  rw [twinDragonBoundaryDim_sub_one_eq]
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  have hpos : 0 < twinDragonLambda ^ 4 / 4 := div_pos (pow_pos twinDragonLambda_pos 4) (by norm_num)
  have hlt3 : twinDragonLambda ^ 4 / 4 < 3 := by
    have hpow : twinDragonLambda ^ 4 < (7 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ twinDragonLambda_lt_seven_fourths twinDragonLambda_pos.le (by omega)
    linarith [show (7 / 4 : ℝ) ^ 4 < 12 by norm_num]
  exact Real.log_lt_log hpos hlt3

/-- The number $\beta_0 = \lambda^4 / 4$ satisfies the cubic equation
$4 \beta_0^3 - 9 \beta_0^2 + 2 \beta_0 - 1 = 0$. -/
theorem twinDragonLambda_pow_four_div_four_cubic :
    4 * (twinDragonLambda ^ 4 / 4) ^ 3 - 9 * (twinDragonLambda ^ 4 / 4) ^ 2 +
      2 * (twinDragonLambda ^ 4 / 4) - 1 = 0 := by
  have h : twinDragonLambda ^ 3 - twinDragonLambda ^ 2 - 2 = 0 := by
    linarith [twinDragonLambda_pow_three]
  calc 4 * (twinDragonLambda ^ 4 / 4) ^ 3 - 9 * (twinDragonLambda ^ 4 / 4) ^ 2 +
        2 * (twinDragonLambda ^ 4 / 4) - 1
    _ = (twinDragonLambda ^ 3 - twinDragonLambda ^ 2 - 2) *
          ((twinDragonLambda ^ 3 + twinDragonLambda ^ 2 + 2) *
            (twinDragonLambda ^ 6 + twinDragonLambda ^ 4 - 4 * twinDragonLambda ^ 2 + 4)) /
          16 := by ring
    _ = 0 := by rw [h]; ring

private lemma deg_lt_cubic_rem {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).degree <
      (3 : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 a) (by decide))
        (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide)))
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)

/-- Minimal polynomial of $\lambda^4 / 4$ over $\mathbb{Q}$:
$X^3 - \frac{9}{4} X^2 + \frac{1}{2} X - \frac{1}{4}$. -/
theorem minpoly_rat_twinDragonLambda_pow_four_div_four :
    minpoly ℚ (twinDragonLambda ^ 4 / 4) =
      Polynomial.X ^ 3 - Polynomial.C (9 / 4 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 4 : ℚ) := by
  let p : ℚ[X] :=
    Polynomial.X ^ 3 - Polynomial.C (9 / 4 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 4 : ℚ)
  have hp_eq : p = Polynomial.X ^ 3 +
      (Polynomial.C (-(9 / 4 : ℚ)) * Polynomial.X ^ 2 +
        Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.C (-(1 / 4 : ℚ))) := by
    dsimp [p]; rw [map_neg, map_neg]; ring
  have hp_rem := deg_lt_cubic_rem (-(9 / 4 : ℚ)) (1 / 2 : ℚ) (-(1 / 4 : ℚ))
  have hp_monic : p.Monic := by rw [hp_eq]; exact Polynomial.monic_X_pow_add hp_rem
  have hp_deg : p.natDegree = 3 := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [hp_eq, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow 3
    · rw [Polynomial.degree_X_pow]; exact hp_rem
  have hp_irr : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hp_deg]; decide
    · intro q hq
      have hq' : q ^ 3 - (9 / 4 : ℚ) * q ^ 2 + (1 / 2 : ℚ) * q - (1 / 4 : ℚ) = 0 := by
        simpa [Polynomial.IsRoot.def, p] using hq
      let a : ℤ := q.num; let b : ℕ := q.den
      have hb_pos : 0 < b := q.pos
      have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hq_div : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
      have hint_q : (4 * a ^ 3 - 9 * a ^ 2 * (b : ℤ) + 2 * a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 : ℚ) =
          0 := by
        have hmul : (4 : ℚ) * (b : ℚ) ^ 3 *
            (q ^ 3 - (9 / 4 : ℚ) * q ^ 2 + (1 / 2 : ℚ) * q - (1 / 4 : ℚ)) = 0 := by
          rw [hq', mul_zero]
        rw [hq_div] at hmul; field_simp [hb_ne] at hmul; push_cast; linarith
      have hint : 4 * a ^ 3 - 9 * a ^ 2 * (b : ℤ) + 2 * a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 = 0 := by
        exact_mod_cast hint_q
      have hcop : Nat.Coprime a.natAbs b := q.reduced
      have ha_dvd_b3 : a ∣ (b : ℤ) ^ 3 :=
        ⟨4 * a ^ 2 - 9 * a * (b : ℤ) + 2 * (b : ℤ) ^ 2, by linarith⟩
      have ha_nat_dvd : a.natAbs ∣ b ^ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr ha_dvd_b3
      have ha_one : a.natAbs = 1 :=
        Nat.eq_one_of_dvd_one ((hcop.pow_right 3).dvd_of_dvd_mul_left (by simpa using ha_nat_dvd))
      have ha_cases : a = 1 ∨ a = -1 := Int.natAbs_eq_natAbs_iff.mp ha_one
      have hb_dvd_4a3 : (b : ℤ) ∣ 4 * a ^ 3 :=
        ⟨9 * a ^ 2 - 2 * a * (b : ℤ) + (b : ℤ) ^ 2, by linarith⟩
      have hb_nat_dvd : b ∣ 4 * a.natAbs ^ 3 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hb_dvd_4a3
      have hb_dvd_4 : b ∣ 4 := by simpa [ha_one] using hb_nat_dvd
      have hb_le : b ≤ 4 := Nat.le_of_dvd (by omega) hb_dvd_4
      rcases ha_cases with ha | ha <;> rw [ha] at hint <;> interval_cases b <;> omega
  have hp_aeval : Polynomial.aeval (twinDragonLambda ^ 4 / 4) p = 0 := by
    have hcub := twinDragonLambda_pow_four_div_four_cubic
    have haeval : Polynomial.aeval (twinDragonLambda ^ 4 / 4) p =
        (twinDragonLambda ^ 4 / 4) ^ 3 - (9 / 4 : ℝ) * (twinDragonLambda ^ 4 / 4) ^ 2 +
          (1 / 2 : ℝ) * (twinDragonLambda ^ 4 / 4) - (1 / 4 : ℝ) := by
      simp [p, map_sub, map_add, map_mul, map_pow]
    rw [haeval]; linarith
  exact (minpoly.eq_of_irreducible_of_monic hp_irr hp_aeval hp_monic).symm

/-- The quantity $\lambda^4 / 4$ is not an algebraic integer over $\mathbb{Z}$. -/
theorem not_isIntegral_int_twinDragonLambda_pow_four_div_four :
    ¬ IsIntegral ℤ (twinDragonLambda ^ 4 / 4) := by
  intro hint
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hcoeff := congr_arg (fun f : ℚ[X] ↦ f.coeff 0) hmap
  rw [minpoly_rat_twinDragonLambda_pow_four_div_four, Polynomial.coeff_map] at hcoeff
  have h0 : (Polynomial.X ^ 3 - Polynomial.C (9 / 4 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.C (1 / 4 : ℚ)).coeff 0 =
      (-1 / 4 : ℚ) := by simp; norm_num
  rw [h0] at hcoeff
  have hcast : (algebraMap ℤ ℚ) ((minpoly ℤ (twinDragonLambda ^ 4 / 4)).coeff 0) =
      (((minpoly ℤ (twinDragonLambda ^ 4 / 4)).coeff 0 : ℤ) : ℚ) := rfl
  rw [hcast] at hcoeff
  have hmul : (-1 : ℚ) = 4 * (((minpoly ℤ (twinDragonLambda ^ 4 / 4)).coeff 0 : ℤ) : ℚ) := by
    linarith
  have hz : (-1 : ℤ) = 4 * (minpoly ℤ (twinDragonLambda ^ 4 / 4)).coeff 0 := by
    exact_mod_cast hmul
  omega

end Papers.arxiv_2402_18371
