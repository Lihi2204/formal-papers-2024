module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatroid.Wave
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin

/-!
# Matroid Variant of the Matiyasevich Formula and Uniform Matroids

Formalizes Section 1.2 (elementary $\zeta$-function, dual rank, contraction onto a subset $M.A$,
minor duality, characteristic polynomial subset expansion and loop vanishing, the matroid variant of
the Matiyasevich formula, and its contraction-expansion corollary) and the uniform matroid part of
Section 2.2 of E. Yu. Lerner, *Matroid variant of Matiyasevich formula and its application*
(`arXiv:2404.09347`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09347.zetaC`, `Papers.arxiv_2404_09347.zetaZ`: the elementary complex and
  field-polymorphic integer-exponent $\zeta$-functions $\zeta_q(z) = 1 / (1 - q^{-z})$, with
  functional equations `zetaC_eq_neg_cpow_mul_neg`, `zetaC_sub_one_eq_neg`,
  `zetaZ_eq_neg_zpow_mul_neg`, and `zetaZ_sub_one_eq_neg`.
- `Papers.arxiv_2404_09347.dual_rk_eq_int`, `Papers.arxiv_2404_09347.dual_rk_eq_nat`: Whitney's
  dual rank formula $r^*(A) = r(E \setminus A) + |A| - r(E)$.
- `Papers.arxiv_2404_09347.contractTo_rk_eq`,
  `Papers.arxiv_2404_09347.restrict_restrict_of_subset`,
  `Papers.arxiv_2404_09347.not_forall_restrict_restrict_superset`,
  `Papers.arxiv_2404_09347.charPoly_eq_finsum_powerset_ground`,
  `Papers.arxiv_2404_09347.charPoly_eq_zero_of_exists_isLoop`: rank formula for contraction onto
  $A$ (`Matroid.contractTo`), iterated restriction law and counterexample to reversed restriction,
  characteristic polynomial subset expansion, and loop vanishing.
- `Papers.arxiv_2404_09347.charPoly_dual_mul_zetaZ_neg_one`,
  `Papers.arxiv_2404_09347.charPoly_dual_div_pow_mul_zetaZ_one`,
  `Papers.arxiv_2404_09347.charPoly_div_pow_mul_zetaZ_one`,
  `Papers.arxiv_2404_09347.charPoly_dual_mul_zetaC_neg_one`,
  `Papers.arxiv_2404_09347.charPoly_dual_div_pow_mul_zetaC_one`: the matroid variant of the
  Matiyasevich formula and its Möbius-inverted dual forms over arbitrary fields and $\mathbb{C}$.
- `Papers.arxiv_2404_09347.charPoly_dual_mul_X_pow`,
  `Papers.arxiv_2404_09347.charPoly_dual_eval_eq_finsum_contract`: polynomial and field-evaluation
  contraction expansion of $\chi_{M^*}$.
- `Papers.arxiv_2404_09347.unif_dual_eq_of_le`, `Papers.arxiv_2404_09347.unif_restrict_isIso`,
  `Papers.arxiv_2404_09347.unif_contractTo_isIso`,
  `Papers.arxiv_2404_09347.unif_zero_zero_charPoly`,
  `Papers.arxiv_2404_09347.unif_charPoly_eq_sum`: duality, minor isomorphisms, and closed-form
  characteristic polynomial of uniform matroids $U_{m, n}$.

## Source correspondence

In `main.tex`:

- Section 1.2, lines 67–70: `zetaC`, `zetaC_def`,
  `zetaC_eq_neg_cpow_mul_neg`, `zetaC_sub_one_eq_neg`, `zetaZ`, `zetaZ_def`, `zetaC_intCast`,
  `zetaZ_eq_neg_zpow_mul_neg`, `zetaZ_sub_one_eq_neg`, `zetaZ_neg_one_eq`, `zetaZ_one_eq`,
  `zetaZ_one_eq_neg_mul_neg_one`, `zetaZ_one_sub_one`.
- Section 1.2, lines 82–86: `dual_rk_eq_int`, `dual_rk_eq_nat`.
- Section 1.2, lines 88–98: `contractTo_rk_eq`, `restrict_restrict_of_subset`,
  `not_forall_restrict_restrict_superset` (reusing `Matroid.contractTo`,
  `Matroid.contractTo_contractTo_of_subset`, `Matroid.contractTo_dual_of_subset`, and
  `Matroid.dual_restrict_eq_contractTo_dual`).
- Section 1.2, lines 100–112:
  `charPoly_eq_finsum_powerset_ground`, `charPoly_eq_zero_of_exists_isLoop`.
- Section 1.2, Theorem 1:
  `charPoly_dual_mul_zetaZ_neg_one`, `charPoly_dual_div_pow_mul_zetaZ_one`,
  `charPoly_div_pow_mul_zetaZ_one`, `charPoly_dual_mul_zetaC_neg_one`,
  `charPoly_dual_div_pow_mul_zetaC_one`, `charPoly_div_pow_mul_zetaC_one`.
- Section 1.2, Corollary 1: `charPoly_dual_mul_X_pow`,
  `charPoly_dual_eval_eq_finsum_contract`.
- Section 2.2, lines 282–296: `unif_dual_eq_of_le`, `unif_restrict_isIso`,
  `unif_contractTo_isIso`, `unif_zero_zero_charPoly`, `unif_charPoly_eq_sum`.

## Formalization Notes

- Section 1.2, line 94 writes $(M|B)|A = M|A$ for $B \subseteq A \subseteq E$. Restricting first to
  the smaller subset $B$ produces a matroid on ground set $B$, so subsequent restriction cannot
  recover $M|A$ when $B \subsetneq A$ (`not_forall_restrict_restrict_superset`, witnessed on
  $U_{2, 2}$ with $B = \{0\} \subsetneq \{0, 1\} = A$); the intended iterated restriction identity
  is $(M|A)|B = M|B$ (`restrict_restrict_of_subset`).
-/

public section

open Set Function Matroid

namespace Papers.arxiv_2404_09347

/-! ### 1. Elementary $\zeta$-Function and Functional Equations -/

section ZetaFunction

private lemma one_div_one_sub_inv_eq_neg_mul {K : Type*} [Field K] {w : K}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    1 / (1 - w⁻¹) = -w * (1 / (1 - w)) := by
  have h1 : 1 - w⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hw1 (inv_eq_one.mp h.symm)
  have h2 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  rw [div_eq_iff h1]
  calc (1 : K) = (1 - w) / (1 - w) := (div_self h2).symm
    _ = (-w + w * w⁻¹) / (1 - w) := by rw [mul_inv_cancel₀ hw0]; ring_nf
    _ = -w * (1 / (1 - w)) * (1 - w⁻¹) := by ring

private lemma one_div_one_sub_inv_sub_one {K : Type*} [Field K] {w : K}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    1 / (1 - w⁻¹) - 1 = -(1 / (1 - w)) := by
  rw [one_div_one_sub_inv_eq_neg_mul hw0 hw1]
  have h2 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  calc -w * (1 / (1 - w)) - 1
      = -w / (1 - w) - (1 - w) / (1 - w) := by rw [div_self h2]; ring
    _ = -(1 / (1 - w)) := by ring

/-- The elementary complex $\zeta$-function $\zeta_q(z) = \frac{1}{1 - q^{-z}}$ for
$q, z \in \mathbb{C}$. -/
noncomputable def zetaC (q z : ℂ) : ℂ := 1 / (1 - q ^ (-z))

/-- Unfolded definition of `zetaC`. -/
lemma zetaC_def (q z : ℂ) : zetaC q z = 1 / (1 - q ^ (-z)) := by rfl

/-- First functional equation for `zetaC`: for $q \neq 0$ and $q^z \neq 1$,
$\zeta_q(z) = -q^z \zeta_q(-z)$. -/
theorem zetaC_eq_neg_cpow_mul_neg {q z : ℂ} (hq : q ≠ 0) (hqz : q ^ z ≠ 1) :
    zetaC q z = -q ^ z * zetaC q (-z) := by
  rw [zetaC_def, zetaC_def, neg_neg, Complex.cpow_neg]
  exact one_div_one_sub_inv_eq_neg_mul (Complex.cpow_ne_zero_iff.mpr (.inl hq)) hqz

/-- Second functional equation for `zetaC`: for $q \neq 0$ and $q^z \neq 1$,
$\zeta_q(z) - 1 = -\zeta_q(-z)$. -/
theorem zetaC_sub_one_eq_neg {q z : ℂ} (hq : q ≠ 0) (hqz : q ^ z ≠ 1) :
    zetaC q z - 1 = -zetaC q (-z) := by
  rw [zetaC_def, zetaC_def, neg_neg, Complex.cpow_neg]
  exact one_div_one_sub_inv_sub_one (Complex.cpow_ne_zero_iff.mpr (.inl hq)) hqz

/-- Field-polymorphic elementary $\zeta$-function at integer exponents:
$\zeta_q(n) = \frac{1}{1 - q^{-n}}$ for $q \in K$ and $n \in \mathbb{Z}$. -/
def zetaZ {K : Type*} [Field K] (q : K) (n : ℤ) : K := 1 / (1 - q ^ (-n))

/-- Unfolded definition of `zetaZ`. -/
lemma zetaZ_def {K : Type*} [Field K] (q : K) (n : ℤ) : zetaZ q n = 1 / (1 - q ^ (-n)) := by rfl

/-- Compatibility between `zetaC` and `zetaZ` at integer arguments `(n : ℂ)`. -/
@[simp] theorem zetaC_intCast (q : ℂ) (n : ℤ) : zetaC q (n : ℂ) = zetaZ q n := by
  rw [zetaC_def, zetaZ_def, ← Int.cast_neg, Complex.cpow_intCast]

/-- First functional equation for `zetaZ`: for $q \neq 0$ and $q^n \neq 1$,
$\zeta_q(n) = -q^n \zeta_q(-n)$. -/
theorem zetaZ_eq_neg_zpow_mul_neg {K : Type*} [Field K] {q : K} {n : ℤ}
    (hq : q ≠ 0) (hqn : q ^ n ≠ 1) :
    zetaZ q n = -q ^ n * zetaZ q (-n) := by
  rw [zetaZ_def, zetaZ_def, neg_neg, zpow_neg]
  exact one_div_one_sub_inv_eq_neg_mul (zpow_ne_zero n hq) hqn

/-- Second functional equation for `zetaZ`: for $q \neq 0$ and $q^n \neq 1$,
$\zeta_q(n) - 1 = -\zeta_q(-n)$. -/
theorem zetaZ_sub_one_eq_neg {K : Type*} [Field K] {q : K} {n : ℤ}
    (hq : q ≠ 0) (hqn : q ^ n ≠ 1) :
    zetaZ q n - 1 = -zetaZ q (-n) := by
  rw [zetaZ_def, zetaZ_def, neg_neg, zpow_neg]
  exact one_div_one_sub_inv_sub_one (zpow_ne_zero n hq) hqn

/-- Evaluation of `zetaZ` at `-1`: $\zeta_q(-1) = \frac{1}{1 - q}$. -/
@[simp] theorem zetaZ_neg_one_eq {K : Type*} [Field K] (q : K) :
    zetaZ q (-1) = 1 / (1 - q) := by
  rw [zetaZ_def, neg_neg, zpow_one]

/-- Evaluation of `zetaZ` at `1` for $q \neq 0$: $\zeta_q(1) = \frac{q}{q - 1}$. -/
theorem zetaZ_one_eq {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) :
    zetaZ q 1 = q / (q - 1) := by
  rw [zetaZ_def, zpow_neg_one, ← mul_div_mul_left 1 (1 - q⁻¹) hq0, mul_one, mul_sub, mul_one,
    mul_inv_cancel₀ hq0]

/-- Specialization of the first functional equation at $n = 1$: for $q \notin \{0, 1\}$,
$\zeta_q(1) = -q \zeta_q(-1)$. -/
theorem zetaZ_one_eq_neg_mul_neg_one {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    zetaZ q 1 = -q * zetaZ q (-1) := by
  simpa only [zpow_one] using zetaZ_eq_neg_zpow_mul_neg hq0 (n := 1) (by rwa [zpow_one])

/-- Specialization of the second functional equation at $n = 1$: for $q \notin \{0, 1\}$,
$\zeta_q(1) - 1 = -\zeta_q(-1)$. -/
theorem zetaZ_one_sub_one {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    zetaZ q 1 - 1 = -zetaZ q (-1) :=
  zetaZ_sub_one_eq_neg hq0 (n := 1) (by rwa [zpow_one])

end ZetaFunction

/-! ### 2. Dual Rank, Contraction onto $A$ ($M.A$), Minor Duality, and Loop Vanishing -/

section MatroidPreliminaries

variable {α : Type*} {M : Matroid α}

/-- Whitney's dual rank formula in integer subtraction form: for any finite matroid `M` and
`A ⊆ M.E`, $(r^*(A) : \mathbb{Z}) = r(E \setminus A) + |A| - r(E)$. -/
theorem dual_rk_eq_int [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    (M✶.rk A : ℤ) = (M.rk (M.E \ A) : ℤ) + (A.ncard : ℤ) - (M.rank : ℤ) := by
  have h := M.dual_rk_add_rank hA
  omega

/-- Whitney's dual rank formula in natural-number form: for any finite matroid `M` and `A ⊆ M.E`,
`M✶.rk A = M.rk (M.E \ A) + A.ncard - M.rank`. -/
theorem dual_rk_eq_nat [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M✶.rk A = M.rk (M.E \ A) + A.ncard - M.rank := by
  have h := M.dual_rk_add_rank hA
  omega

/-- Rank formula for contraction onto `A` in a finite-rank matroid:
`r_{M.A}(B) = r_M((M.E \ A) ∪ B) - r_M(M.E \ A)`. -/
theorem contractTo_rk_eq (M : Matroid α) [M.RankFinite] (A B : Set α) :
    (M.contractTo A).rk B = M.rk ((M.E \ A) ∪ B) - M.rk (M.E \ A) := by
  have h := M.contract_rk_add_rk_eq (M.E \ A) B
  rw [Matroid.contractTo_def, union_comm]
  omega

/-- Iterated restriction to a smaller subset: if `B ⊆ A`, then `(M ↾ A) ↾ B = M ↾ B`. -/
theorem restrict_restrict_of_subset {A B : Set α} (hBA : B ⊆ A) :
    (M ↾ A) ↾ B = M ↾ B :=
  M.restrict_restrict_eq hBA

/-- Counterexample to the reversed iterated restriction identity `(M ↾ B) ↾ A = M ↾ A` for
`B ⊆ A ⊆ M.E`: on $U_{2, 2}$ with $B = \{0\}$ and $A = \{0, 1\}$, element $1$ is independent in
$M \upharpoonright A$ but not in $(M \upharpoonright B) \upharpoonright A$. -/
theorem not_forall_restrict_restrict_superset :
    ¬ ∀ (M : Matroid (Fin 2)) (A B : Set (Fin 2)),
      B ⊆ A → A ⊆ M.E → (M ↾ B) ↾ A = M ↾ A := by
  intro h
  have hEq := h (unif 2 2) {0, 1} {0} (by simp) (subset_univ _)
  have hindR : ((unif 2 2) ↾ ({0, 1} : Set (Fin 2))).Indep {1} := by
    rw [restrict_indep_iff, unif_indep_iff, encard_singleton]
    exact ⟨by norm_num, by simp⟩
  have hindL : (((unif 2 2) ↾ ({0} : Set (Fin 2))) ↾ ({0, 1} : Set (Fin 2))).Indep {1} :=
    hEq.symm ▸ hindR
  rw [restrict_indep_iff, restrict_indep_iff, singleton_subset_iff, mem_singleton_iff] at hindL
  exact (by decide : (1 : Fin 2) ≠ 0) hindL.1.2

/-- Subset-sum expansion of the characteristic polynomial over `𝒫 M.E`:
$\chi_M(X) = \sum_{A \subseteq E} (-1)^{|A|} X^{r(E) - r(A)}$. -/
theorem charPoly_eq_finsum_powerset_ground (M : Matroid α) :
    M.charPoly =
      ∑ᶠ A ∈ 𝒫 M.E, (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (M.rank - M.rk A) := by
  rw [M.charPoly_def]
  simp_rw [M.corank_def]
  exact finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ (M.rank - M.rk A)) (· ⊆ M.E)

/-- If a finite matroid `M` contains at least one loop, its characteristic polynomial is `0`. -/
theorem charPoly_eq_zero_of_exists_isLoop [M.Finite] (h : ∃ e, M.IsLoop e) :
    M.charPoly = 0 := by
  obtain ⟨e, he⟩ := h
  exact he.charPoly_eq_zero

end MatroidPreliminaries

/-! ### 3. Matroid Variant of the Matiyasevich Formula and Contraction Expansion -/

section MainTheorem

variable {α : Type*} {M : Matroid α}

private lemma finsum_powerset_eq_sum_finset_powerset {R : Type*} [AddCommMonoid R]
    {s : Set α} (hs : s.Finite) (f : Set α → R) :
    (∑ᶠ A ∈ 𝒫 s, f A) = ∑ t ∈ hs.toFinset.powerset, f (t : Set α) := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs.powerset]
  refine Finset.sum_bij'
    (fun A hA ↦ (hs.subset (hs.powerset.mem_toFinset.mp hA)).toFinset)
    (fun t _ ↦ (t : Set α))
    (fun A hA ↦ Finset.mem_powerset.mpr
      ((Set.Finite.toFinset_subset_toFinset).mpr (hs.powerset.mem_toFinset.mp hA)))
    (fun t ht ↦ hs.powerset.mem_toFinset.mpr
      ((Finset.coe_subset.mpr (Finset.mem_powerset.mp ht)).trans_eq hs.coe_toFinset))
    (fun A hA ↦ (hs.subset (hs.powerset.mem_toFinset.mp hA)).coe_toFinset)
    (fun t _ ↦ Finset.finite_toSet_toFinset t)
    (fun A hA ↦ by rw [(hs.subset (hs.powerset.mem_toFinset.mp hA)).coe_toFinset])

private lemma map_finsum_powerset {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (g : F) {s : Set α} (hs : s.Finite) (f : Set α → R) :
    g (∑ᶠ A ∈ 𝒫 s, f A) = ∑ᶠ A ∈ 𝒫 s, g (f A) := by
  rw [finsum_powerset_eq_sum_finset_powerset hs, map_sum,
    finsum_powerset_eq_sum_finset_powerset hs]

private lemma eval₂_charPoly_eq_sum {K : Type*} [CommRing K] (N : Matroid α) [N.Finite] (q : K) :
    N.charPoly.eval₂ (algebraMap ℤ K) q =
      ∑ A ∈ N.ground_finite.toFinset.powerset,
        (-1 : K) ^ A.card * q ^ (N.rank - N.rk (A : Set α)) := by
  rw [charPoly_eq_finsum_powerset_ground,
    finsum_powerset_eq_sum_finset_powerset N.ground_finite]
  change Polynomial.eval₂RingHom (algebraMap ℤ K) q _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [Set.ncard_coe_finset, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_X]

private lemma sum_powerset_sum_powerset {R : Type*} [AddCommMonoid R] [DecidableEq α]
    (E₀ : Finset α) (F : Finset α → Finset α → R) :
    (∑ B ∈ E₀.powerset, ∑ A ∈ B.powerset, F A B) =
      ∑ A ∈ E₀.powerset, ∑ C ∈ (E₀ \ A).powerset, F A (A ∪ C) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun q _ ↦ ⟨q.1 ∪ q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hBE, hAB⟩ := Finset.mem_sigma.mp hp
    rw [Finset.mem_powerset] at hBE hAB
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hAB.trans hBE),
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hBE Subset.rfl)⟩
  · obtain ⟨hAE, hCE⟩ := Finset.mem_sigma.mp hq
    rw [Finset.mem_powerset] at hAE hCE
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hAE (hCE.trans Finset.sdiff_subset)),
       Finset.mem_powerset.mpr Finset.subset_union_left⟩
  · obtain ⟨_, hAB⟩ := Finset.mem_sigma.mp hp
    exact Sigma.mk.inj_iff.mpr
      ⟨Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hAB), heq_of_eq rfl⟩
  · obtain ⟨_, hCE⟩ := Finset.mem_sigma.mp hq
    have hdisj : Disjoint q.1 q.2 :=
      Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hCE)
    exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Finset.union_sdiff_cancel_left hdisj)⟩
  · obtain ⟨_, hAB⟩ := Finset.mem_sigma.mp hp
    rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hAB)]

private lemma boolean_mobius_inversion {R : Type*} [CommRing R]
    (E₀ : Finset α) (f : Finset α → R) :
    (∑ A ∈ E₀.powerset, ∑ B ∈ A.powerset, (-1 : R) ^ (A.card - B.card) * f B) = f E₀ := by
  classical
  rw [sum_powerset_sum_powerset]
  have hinner : ∀ B ∈ E₀.powerset,
      (∑ C ∈ (E₀ \ B).powerset, (-1 : R) ^ ((B ∪ C).card - B.card) * f B) =
        if B = E₀ then f E₀ else 0 := fun B hBE ↦ by
    have hcard : ∀ C ∈ (E₀ \ B).powerset,
        (-1 : R) ^ ((B ∪ C).card - B.card) * f B =
          f B * ((-1 : R) ^ C.card * (1 : R) ^ ((E₀ \ B).card - C.card)) := fun C hC ↦ by
      have hdisj : Disjoint B C :=
        Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hC)
      rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left, one_pow, mul_one, mul_comm]
    rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum,
      Finset.sum_pow_mul_eq_add_pow (-1 : R) 1 (E₀ \ B), neg_add_cancel]
    by_cases hEq : B = E₀
    · subst hEq
      simp
    · rw [ite_eq_right hEq]
      have hne : (E₀ \ B).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
        hEq (Finset.Subset.antisymm (Finset.mem_powerset.mp hBE) hsub)
      rw [zero_pow (Finset.card_ne_zero.mpr hne), mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_powerset_self E₀)]

/-- First identity of the matroid variant of the Matiyasevich formula over any field `K`: for a
finite matroid `M` and `q ∉ {0, 1}`,
$$\chi_{M^*}(q)\,\zeta_q(-1)^{|E|} =
  \sum_{A \subseteq E} (-1)^{|E|-|A|} \frac{\chi_{M|A}(q)}{q^{r(A)}} \zeta_q(1)^{|A|}.$$ -/
theorem charPoly_dual_mul_zetaZ_neg_one [M.Finite] {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M✶.charPoly.eval₂ (algebraMap ℤ K) q * zetaZ q (-1) ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, (-1 : K) ^ (M.E.ncard - A.ncard) *
        ((M ↾ A).charPoly.eval₂ (algebraMap ℤ K) q / q ^ M.rk A) * zetaZ q 1 ^ A.ncard := by
  classical
  let E₀ := M.ground_finite.toFinset
  have hE₀_coe : (E₀ : Set α) = M.E := M.ground_finite.coe_toFinset
  have hE₀_card : E₀.card = M.E.ncard :=
    (ncard_eq_toFinset_card M.E M.ground_finite).symm
  -- Rewrite LHS via the complement bijection B ↦ E₀ \ A on E₀.powerset
  have hlhs : M✶.charPoly.eval₂ (algebraMap ℤ K) q * zetaZ q (-1) ^ M.E.ncard =
      ∑ A ∈ E₀.powerset, (-1 : K) ^ (E₀.card - A.card) *
        (q ^ A.card / q ^ M.rk (A : Set α)) * zetaZ q (-1) ^ E₀.card := by
    have hdual_toFin : M✶.ground_finite.toFinset = E₀ := by
      ext x; simp [E₀]
    rw [eval₂_charPoly_eq_sum M✶ q, hdual_toFin, ← hE₀_card, Finset.sum_mul]
    refine Finset.sum_bij' (fun B _ ↦ E₀ \ B) (fun A _ ↦ E₀ \ A)
      (fun B _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun A _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun B hB ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB))
      (fun A hA ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA))
      (fun B hB ↦ ?_)
    have hBE : B ⊆ E₀ := Finset.mem_powerset.mp hB
    have hBE_set : (B : Set α) ⊆ M.E := hE₀_coe ▸ Finset.coe_subset.mpr hBE
    have hsdiff_coe : ((E₀ \ B : Finset α) : Set α) = M.E \ (B : Set α) := by
      rw [Finset.coe_sdiff, hE₀_coe]
    have hcorank : M✶.rank - M✶.rk (B : Set α) =
        (E₀ \ B).card - M.rk ((E₀ \ B : Finset α) : Set α) := by
      rw [← M✶.corank_def, M.dual_corank_eq_nullity_compl hBE_set, M.nullity_def,
        inter_eq_self_of_subset_left sdiff_subset, ← hsdiff_coe, Set.ncard_coe_finset]
    have hrk_le : M.rk ((E₀ \ B : Finset α) : Set α) ≤ (E₀ \ B).card := by
      simpa only [Set.ncard_coe_finset] using rk_le_ncard (Finset.finite_toSet (E₀ \ B))
    rw [hcorank, pow_sub₀ q hq0 hrk_le, Finset.card_sdiff_of_subset hBE,
      Nat.sub_sub_self (Finset.card_le_card hBE), ← div_eq_mul_inv]
  -- Rewrite RHS via nested powerset summation and binomial collapse
  rw [hlhs, finsum_powerset_eq_sum_finset_powerset M.ground_finite, ← hE₀_card]
  have hrhs_each : ∀ B ∈ E₀.powerset,
      (-1 : K) ^ (E₀.card - (B : Set α).ncard) *
          ((M ↾ (B : Set α)).charPoly.eval₂ (algebraMap ℤ K) q / q ^ M.rk (B : Set α)) *
          zetaZ q 1 ^ (B : Set α).ncard =
        ∑ A ∈ B.powerset, (-1 : K) ^ (E₀.card - B.card) * (-1 : K) ^ A.card *
          (q ^ M.rk (A : Set α))⁻¹ * zetaZ q 1 ^ B.card := fun B hB ↦ by
    have : (M ↾ (B : Set α)).Finite := ⟨Finset.finite_toSet B⟩
    have hB_toFin : (M ↾ (B : Set α)).ground_finite.toFinset = B := by
      ext x; simp
    have hB_rank : (M ↾ (B : Set α)).rank = M.rk (B : Set α) := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl]
    rw [Set.ncard_coe_finset, eval₂_charPoly_eq_sum (M ↾ (B : Set α)) q, hB_toFin, hB_rank,
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hAB ↦ ?_
    have hAB_set : (A : Set α) ⊆ (B : Set α) := Finset.coe_subset.mpr (Finset.mem_powerset.mp hAB)
    have hrk_le : M.rk (A : Set α) ≤ M.rk (B : Set α) := M.rk_mono hAB_set
    rw [restrict_rk_eq M hAB_set, pow_sub₀ q hq0 hrk_le]
    have hpowB : q ^ M.rk (B : Set α) * (q ^ M.rk (B : Set α))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero (M.rk (B : Set α)) hq0)
    calc (-1 : K) ^ (E₀.card - B.card) *
          ((-1 : K) ^ A.card * (q ^ M.rk (B : Set α) * (q ^ M.rk (A : Set α))⁻¹) *
            (q ^ M.rk (B : Set α))⁻¹) * zetaZ q 1 ^ B.card
        = (-1 : K) ^ (E₀.card - B.card) * (-1 : K) ^ A.card *
            (q ^ M.rk (A : Set α))⁻¹ * (q ^ M.rk (B : Set α) * (q ^ M.rk (B : Set α))⁻¹) *
            zetaZ q 1 ^ B.card := by ring
      _ = (-1 : K) ^ (E₀.card - B.card) * (-1 : K) ^ A.card *
            (q ^ M.rk (A : Set α))⁻¹ * zetaZ q 1 ^ B.card := by rw [hpowB, mul_one]
  rw [show M.ground_finite.toFinset = E₀ from rfl, Finset.sum_congr rfl hrhs_each,
    sum_powerset_sum_powerset]
  refine Finset.sum_congr rfl fun A hAE ↦ ?_
  have hAE_sub : A ⊆ E₀ := Finset.mem_powerset.mp hAE
  have hinner : (∑ C ∈ (E₀ \ A).powerset,
      (-1 : K) ^ (E₀.card - (A ∪ C).card) * (-1 : K) ^ A.card *
        (q ^ M.rk (A : Set α))⁻¹ * zetaZ q 1 ^ (A ∪ C).card) =
      (q ^ M.rk (A : Set α))⁻¹ * (-zetaZ q 1) ^ A.card *
        (zetaZ q 1 - 1) ^ (E₀.card - A.card) := by
    have hterm : ∀ C ∈ (E₀ \ A).powerset,
        (-1 : K) ^ (E₀.card - (A ∪ C).card) * (-1 : K) ^ A.card *
            (q ^ M.rk (A : Set α))⁻¹ * zetaZ q 1 ^ (A ∪ C).card =
          ((q ^ M.rk (A : Set α))⁻¹ * (-zetaZ q 1) ^ A.card) *
            (zetaZ q 1 ^ C.card * (-1 : K) ^ ((E₀ \ A).card - C.card)) := fun C hC ↦ by
      have hCE : C ⊆ E₀ \ A := Finset.mem_powerset.mp hC
      have hdisj : Disjoint A C := Finset.disjoint_sdiff.mono_right hCE
      have hcard_u : (A ∪ C).card = A.card + C.card := Finset.card_union_of_disjoint hdisj
      have hcard_sub : E₀.card - (A ∪ C).card = (E₀ \ A).card - C.card := by
        have h1 := Finset.card_sdiff_of_subset hAE_sub
        have h2 := Finset.card_le_card hCE
        omega
      rw [hcard_sub, hcard_u, pow_add, show (-zetaZ q 1 : K) = (-1) * zetaZ q 1 by ring, mul_pow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Finset.sum_pow_mul_eq_add_pow (zetaZ q 1) (-1 : K) (E₀ \ A),
      Finset.card_sdiff_of_subset hAE_sub, ← sub_eq_add_neg, mul_assoc]
  rw [hinner, zetaZ_one_sub_one hq0 hq1, zetaZ_one_eq_neg_mul_neg_one hq0 hq1,
    show (-(-q * zetaZ q (-1)) : K) = q * zetaZ q (-1) by ring,
    mul_pow, show (-zetaZ q (-1) : K) = (-1) * zetaZ q (-1) by ring, mul_pow,
    div_eq_mul_inv]
  have hcard_le : A.card ≤ E₀.card := Finset.card_le_card hAE_sub
  have hpow_z : zetaZ q (-1) ^ A.card * zetaZ q (-1) ^ (E₀.card - A.card) =
      zetaZ q (-1) ^ E₀.card := by
    rw [← pow_add, Nat.add_sub_of_le hcard_le]
  calc (-1 : K) ^ (E₀.card - A.card) * (q ^ A.card * (q ^ M.rk (A : Set α))⁻¹) *
        zetaZ q (-1) ^ E₀.card
      = (-1 : K) ^ (E₀.card - A.card) * (q ^ A.card * (q ^ M.rk (A : Set α))⁻¹) *
          (zetaZ q (-1) ^ A.card * zetaZ q (-1) ^ (E₀.card - A.card)) := by rw [hpow_z]
    _ = (q ^ M.rk (A : Set α))⁻¹ * (q ^ A.card * zetaZ q (-1) ^ A.card) *
          ((-1 : K) ^ (E₀.card - A.card) * zetaZ q (-1) ^ (E₀.card - A.card)) := by ring

/-- Möbius-inverted form of the matroid Matiyasevich formula over any field `K`: for a finite
matroid `M` and `q ∉ {0, 1}`,
$$\frac{\chi_M(q)}{q^{r(E)}} \zeta_q(1)^{|E|} =
  \sum_{A \subseteq E} \zeta_q(-1)^{|A|} \chi_{M^*.A}(q).$$ -/
theorem charPoly_div_pow_mul_zetaZ_one [M.Finite] {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M.charPoly.eval₂ (algebraMap ℤ K) q / q ^ M.rank * zetaZ q 1 ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, zetaZ q (-1) ^ A.ncard *
        (M✶.contractTo A).charPoly.eval₂ (algebraMap ℤ K) q := by
  classical
  let E₀ := M.ground_finite.toFinset
  have hE₀_coe : (E₀ : Set α) = M.E := M.ground_finite.coe_toFinset
  have hE₀_card : E₀.card = M.E.ncard :=
    (ncard_eq_toFinset_card M.E M.ground_finite).symm
  let f : Finset α → K := fun B ↦
    ((M ↾ (B : Set α)).charPoly.eval₂ (algebraMap ℤ K) q / q ^ M.rk (B : Set α)) *
      zetaZ q 1 ^ B.card
  rw [finsum_powerset_eq_sum_finset_powerset M.ground_finite,
    show M.ground_finite.toFinset = E₀ from rfl]
  have hterm : ∀ A ∈ E₀.powerset,
      zetaZ q (-1) ^ (A : Set α).ncard *
          (M✶.contractTo (A : Set α)).charPoly.eval₂ (algebraMap ℤ K) q =
        ∑ B ∈ A.powerset, (-1 : K) ^ (A.card - B.card) * f B := fun A hAE ↦ by
    have hAE_set : (A : Set α) ⊆ M.E := hE₀_coe ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hAE)
    have : (M ↾ (A : Set α)).Finite := ⟨Finset.finite_toSet A⟩
    have h1 := charPoly_dual_mul_zetaZ_neg_one (M := M ↾ (A : Set α)) hq0 hq1
    rw [Matroid.dual_restrict_eq_contractTo_dual hAE_set, restrict_ground_eq, mul_comm,
      finsum_powerset_eq_sum_finset_powerset (Finset.finite_toSet A),
      Finset.finite_toSet_toFinset] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun B hBA ↦ ?_
    have hBA_set : (B : Set α) ⊆ (A : Set α) := Finset.coe_subset.mpr (Finset.mem_powerset.mp hBA)
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, restrict_restrict_of_subset hBA_set,
      restrict_rk_eq M hBA_set, mul_assoc]
  rw [Finset.sum_congr rfl hterm, boolean_mobius_inversion E₀ f]
  simp only [f, hE₀_coe, restrict_ground_eq_self, rk_ground, hE₀_card]

/-- Second identity of the matroid variant of the Matiyasevich formula over any field `K`: for a
finite matroid `M` and `q ∉ {0, 1}`,
$$\frac{\chi_{M^*}(q)}{q^{r^*(E)}} \zeta_q(1)^{|E|} =
  \sum_{A \subseteq E} \zeta_q(-1)^{|E|-|A|} \chi_{M/A}(q).$$ -/
theorem charPoly_dual_div_pow_mul_zetaZ_one [M.Finite] {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M✶.charPoly.eval₂ (algebraMap ℤ K) q / q ^ M✶.rank * zetaZ q 1 ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, zetaZ q (-1) ^ (M.E.ncard - A.ncard) *
        (M ／ A).charPoly.eval₂ (algebraMap ℤ K) q := by
  have h := charPoly_div_pow_mul_zetaZ_one (M := M✶) hq0 hq1
  rw [dual_ground, dual_dual] at h
  rw [h]
  refine (finsum_mem_eq_of_bijOn (fun A ↦ M.E \ A)
    ⟨fun _ _ ↦ sdiff_subset,
     fun A hA B hB hEq ↦ ?_,
     fun B hB ↦ ⟨M.E \ B, sdiff_subset, sdiff_sdiff_cancel_left hB⟩⟩
    fun A hA ↦ ?_).symm
  · dsimp only at hEq
    rw [← sdiff_sdiff_cancel_left hA, hEq, sdiff_sdiff_cancel_left hB]
  · have hcard : (M.E \ A).ncard = M.E.ncard - A.ncard := by
      have hsum : A.ncard + (M.E \ A).ncard = M.E.ncard := by
        rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite A hA) M.ground_finite.sdiff,
          union_sdiff_cancel hA]
      omega
    rw [hcard, Matroid.contractTo_def, sdiff_sdiff_cancel_left hA]

/-- Complex `zetaC` form of the first identity of the matroid Matiyasevich formula
(`q ∉ {0, 1}`). -/
theorem charPoly_dual_mul_zetaC_neg_one [M.Finite] {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M✶.charPoly.eval₂ (algebraMap ℤ ℂ) q * zetaC q (-1) ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, (-1 : ℂ) ^ (M.E.ncard - A.ncard) *
        ((M ↾ A).charPoly.eval₂ (algebraMap ℤ ℂ) q / q ^ M.rk A) * zetaC q 1 ^ A.ncard := by
  have hneg : zetaC q (-1) = zetaZ q (-1) := by simpa using zetaC_intCast q (-1)
  have hone : zetaC q 1 = zetaZ q 1 := by simpa using zetaC_intCast q 1
  rw [hneg, charPoly_dual_mul_zetaZ_neg_one hq0 hq1]
  exact finsum_mem_congr rfl fun _ _ ↦ by rw [hone]

/-- Complex `zetaC` form of the Möbius-inverted matroid Matiyasevich formula (`q ∉ {0, 1}`). -/
theorem charPoly_div_pow_mul_zetaC_one [M.Finite] {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M.charPoly.eval₂ (algebraMap ℤ ℂ) q / q ^ M.rank * zetaC q 1 ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, zetaC q (-1) ^ A.ncard *
        (M✶.contractTo A).charPoly.eval₂ (algebraMap ℤ ℂ) q := by
  have hneg : zetaC q (-1) = zetaZ q (-1) := by simpa using zetaC_intCast q (-1)
  have hone : zetaC q 1 = zetaZ q 1 := by simpa using zetaC_intCast q 1
  rw [hone, charPoly_div_pow_mul_zetaZ_one hq0 hq1]
  exact finsum_mem_congr rfl fun _ _ ↦ by rw [hneg]

/-- Complex `zetaC` form of the second identity of the matroid Matiyasevich formula
(`q ∉ {0, 1}`). -/
theorem charPoly_dual_div_pow_mul_zetaC_one [M.Finite] {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M✶.charPoly.eval₂ (algebraMap ℤ ℂ) q / q ^ M✶.rank * zetaC q 1 ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, zetaC q (-1) ^ (M.E.ncard - A.ncard) *
        (M ／ A).charPoly.eval₂ (algebraMap ℤ ℂ) q := by
  have hneg : zetaC q (-1) = zetaZ q (-1) := by simpa using zetaC_intCast q (-1)
  have hone : zetaC q 1 = zetaZ q 1 := by simpa using zetaC_intCast q 1
  rw [hone, charPoly_dual_div_pow_mul_zetaZ_one hq0 hq1]
  exact finsum_mem_congr rfl fun _ _ ↦ by rw [hneg]

/-! ### 4. Contraction Expansion of the Dual Characteristic Polynomial -/

/-- Exact polynomial contraction expansion of the dual characteristic polynomial in $\mathbb{Z}[X]$:
$X^{r(M)} \chi_{M^*}(X) = (-1)^{|E|} \sum_{A \subseteq E} (1 - X)^{|A|} \chi_{M / A}(X)$. -/
theorem charPoly_dual_mul_X_pow [M.Finite] :
    Polynomial.X ^ M.rank * M✶.charPoly =
      (-1 : Polynomial ℤ) ^ M.E.ncard *
        ∑ᶠ A ∈ 𝒫 M.E, (1 - Polynomial.X) ^ A.ncard * (M ／ A).charPoly := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ (n + 2 : ℚ))
    (fun m n h ↦ by
      dsimp only at h
      exact Nat.cast_injective (R := ℚ) (by linarith))).mono ?_
  rintro q ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_map]
  have hq0 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have hq1 : ((n : ℚ) + 2) ≠ 1 := by linarith
  set x : ℚ := (n : ℚ) + 2
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hmain := charPoly_dual_div_pow_mul_zetaZ_one (M := M) hq0 hq1
  have hzeta_cancel : zetaZ x (-1) * (1 - x) = 1 := by
    rw [zetaZ_neg_one_eq, one_div_mul_cancel h1mx]
  have hlhs : x ^ M.rank * M✶.charPoly.eval₂ (algebraMap ℤ ℚ) x =
      (-1 : ℚ) ^ M.E.ncard * (1 - x) ^ M.E.ncard *
        (M✶.charPoly.eval₂ (algebraMap ℤ ℚ) x / x ^ M✶.rank * zetaZ x 1 ^ M.E.ncard) := by
    have hrk := M.rank_add_dual_rank
    have hpow_x : x ^ M.E.ncard / x ^ M✶.rank = x ^ M.rank := by
      rw [← hrk, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero M✶.rank hq0)]
    have hneg_sq : (-1 : ℚ) ^ M.E.ncard * (-1 : ℚ) ^ M.E.ncard = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [zetaZ_one_eq_neg_mul_neg_one hq0 hq1,
      show (-x * zetaZ x (-1) : ℚ) = (-1) * x * zetaZ x (-1) by ring, mul_pow, mul_pow]
    calc x ^ M.rank * M✶.charPoly.eval₂ (algebraMap ℤ ℚ) x
        = (x ^ M.E.ncard / x ^ M✶.rank) * M✶.charPoly.eval₂ (algebraMap ℤ ℚ) x *
            ((-1 : ℚ) ^ M.E.ncard * (-1 : ℚ) ^ M.E.ncard) *
            (zetaZ x (-1) * (1 - x)) ^ M.E.ncard := by
              rw [hpow_x, hneg_sq, hzeta_cancel, one_pow]; ring
      _ = (-1 : ℚ) ^ M.E.ncard * (1 - x) ^ M.E.ncard *
            (M✶.charPoly.eval₂ (algebraMap ℤ ℚ) x / x ^ M✶.rank *
              (((-1 : ℚ) ^ M.E.ncard * x ^ M.E.ncard) * zetaZ x (-1) ^ M.E.ncard)) := by
              rw [mul_pow]; ring
  have hrhs_eval : Polynomial.eval₂ (algebraMap ℤ ℚ) x
      ((-1 : Polynomial ℤ) ^ M.E.ncard *
        ∑ᶠ A ∈ 𝒫 M.E, (1 - Polynomial.X) ^ A.ncard * (M ／ A).charPoly) =
      (-1 : ℚ) ^ M.E.ncard * ∑ᶠ A ∈ 𝒫 M.E,
        (1 - x) ^ A.ncard * (M ／ A).charPoly.eval₂ (algebraMap ℤ ℚ) x := by
    change Polynomial.eval₂RingHom (algebraMap ℤ ℚ) x _ = _
    rw [map_mul, map_finsum_powerset (Polynomial.eval₂RingHom (algebraMap ℤ ℚ) x) M.ground_finite]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow, Polynomial.eval₂_neg,
      Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hrhs_eval, hlhs, hmain, mul_assoc,
    mul_finsum_mem]
  congr 1
  refine finsum_mem_congr rfl fun A hA ↦ ?_
  have hAle : A.ncard ≤ M.E.ncard := ncard_le_ncard hA M.ground_finite
  have h1mx_split : (1 - x) ^ M.E.ncard = (1 - x) ^ (M.E.ncard - A.ncard) * (1 - x) ^ A.ncard := by
    rw [← pow_add, Nat.sub_add_cancel hAle]
  calc (1 - x) ^ M.E.ncard *
        (zetaZ x (-1) ^ (M.E.ncard - A.ncard) * (M ／ A).charPoly.eval₂ (algebraMap ℤ ℚ) x)
      = (zetaZ x (-1) * (1 - x)) ^ (M.E.ncard - A.ncard) *
          ((1 - x) ^ A.ncard * (M ／ A).charPoly.eval₂ (algebraMap ℤ ℚ) x) := by
            rw [h1mx_split, mul_pow]; ring
    _ = (1 - x) ^ A.ncard * (M ／ A).charPoly.eval₂ (algebraMap ℤ ℚ) x := by
          rw [hzeta_cancel, one_pow, one_mul]

/-- Field-evaluation contraction formula for the dual characteristic polynomial: for any finite
matroid `M`, any field `K`, and any nonzero `x : K` (including `x = 1`),
$\chi_{M^*}(x) = \frac{(-1)^{|E|}}{x^{r(M)}} \sum_{A \subseteq E} (1 - x)^{|A|} \chi_{M / A}(x)$. -/
theorem charPoly_dual_eval_eq_finsum_contract [M.Finite] {K : Type*} [Field K] {x : K}
    (hx : x ≠ 0) :
    M✶.charPoly.eval₂ (algebraMap ℤ K) x =
      (-1 : K) ^ M.E.ncard / x ^ M.rank *
        ∑ᶠ A ∈ 𝒫 M.E, (1 - x) ^ A.ncard * (M ／ A).charPoly.eval₂ (algebraMap ℤ K) x := by
  have hpoly := congr_arg (Polynomial.eval₂RingHom (algebraMap ℤ K) x)
    (charPoly_dual_mul_X_pow (M := M))
  rw [map_mul, map_mul, map_finsum_powerset _ M.ground_finite] at hpoly
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_pow,
    Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_X] at hpoly
  have hnz : x ^ M.rank ≠ 0 := pow_ne_zero M.rank hx
  rw [div_mul_eq_mul_div, eq_div_iff hnz, mul_comm]
  exact hpoly

end MainTheorem

/-! ### 5. Uniform Matroids $U_{m, n}$: Duality, Minors, and Characteristic Polynomial -/

section UniformMatroids

/-- Whitney duality for uniform matroids: for `m ≤ n`, $(U_{m, n})^* = U_{n - m, n}$. -/
theorem unif_dual_eq_of_le {m n : ℕ} (hm : m ≤ n) :
    (unif m n)✶ = unif (n - m) n :=
  unif_dual_eq hm

/-- Bundled isomorphism from `(unif m n) ↾ A` to `unif (min m A.ncard) A.ncard`. -/
private noncomputable def unifRestrictIso (m : ℕ) {n : ℕ} (A : Set (Fin n)) :
    ((unif m n) ↾ A).Iso (unif (min m A.ncard) A.ncard) := by
  let _ : Fintype A := (Set.toFinite A).fintype
  have hcardA : Fintype.card A = A.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let e0 : A ≃ Fin A.ncard := Fintype.equivFinOfCardEq hcardA
  let f : ((unif m n) ↾ A).E ≃ (unif (min m A.ncard) A.ncard).E :=
    { toFun := fun x ↦ ⟨e0 x, mem_univ _⟩
      invFun := fun y ↦ e0.symm y.1
      left_inv := fun x ↦ e0.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (e0.apply_symm_apply y.1) }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have hsubA : ((↑) '' I : Set (Fin n)) ⊆ A := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
  have hcard_eq : (((↑) '' (f '' I) : Set (Fin A.ncard))).encard =
      (((↑) '' I : Set (Fin n))).encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  have hle_A : (((↑) '' I : Set (Fin n))).encard ≤ (A.ncard : ℕ∞) := by
    rw [(Set.toFinite A).cast_ncard_eq]
    exact encard_le_encard hsubA
  have hmin_cast : ((min m A.ncard : ℕ) : ℕ∞) = min (m : ℕ∞) (A.ncard : ℕ∞) := by
    rcases le_total m A.ncard with h | h
    · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
    · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
  rw [restrict_indep_iff, and_iff_left hsubA, unif_indep_iff, unif_indep_iff, hcard_eq,
    hmin_cast, le_min_iff, and_iff_left hle_A]

/-- Restriction of a uniform matroid $U_{m, n}$ to a subset `A : Set (Fin n)` of cardinality `k` is
isomorphic to $U_{\min(m, k), k}$. -/
theorem unif_restrict_isIso {m n : ℕ} (A : Set (Fin n)) :
    ((unif m n) ↾ A).IsIso (unif (min m A.ncard) A.ncard) :=
  ⟨unifRestrictIso m A⟩

/-- Contraction of a uniform matroid $U_{m, n}$ (`m ≤ n`) onto `A : Set (Fin n)` of cardinality `k`
is isomorphic to $U_{\max(0, m - n + k), k} = U_{m + k - n, k}$. -/
theorem unif_contractTo_isIso {m n : ℕ} (hm : m ≤ n) (A : Set (Fin n)) :
    ((unif m n).contractTo A).IsIso (unif (m + A.ncard - n) A.ncard) := by
  have hdual : ((unif m n).contractTo A)✶ = (unif (n - m) n) ↾ A := by
    rw [Matroid.contractTo_dual_of_subset (subset_univ A), unif_dual_eq hm]
  have e1 : ((unif m n).contractTo A)✶.Iso (unif (min (n - m) A.ncard) A.ncard) :=
    hdual ▸ unifRestrictIso (n - m) A
  have e2 : ((unif m n).contractTo A).Iso (unif (min (n - m) A.ncard) A.ncard)✶ :=
    ((unif m n).contractTo A).dual_dual ▸ e1.dual
  have hAle : A.ncard ≤ n := by
    simpa using ncard_le_ncard (subset_univ A) finite_univ
  have hrk_eq : A.ncard - min (n - m) A.ncard = m + A.ncard - n := by omega
  have htarget : (unif (min (n - m) A.ncard) A.ncard)✶ = unif (m + A.ncard - n) A.ncard := by
    rw [unif_dual_eq (min_le_right _ _), hrk_eq]
  exact ⟨htarget ▸ e2⟩

/-- The characteristic polynomial of the empty uniform matroid $U_{0, 0}$ equals `1`. -/
theorem unif_zero_zero_charPoly : (unif 0 0).charPoly = 1 := by
  have hE : (unif 0 0).E = ∅ := eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x
  rw [ground_eq_empty_iff.mp hE, emptyOn_charPoly]

/-- Closed-form characteristic polynomial of a uniform matroid $U_{m, n}$ for `m ≤ n` and
`(m, n) ≠ (0, 0)`:
$\chi_{U_{m, n}}(X) = \sum_{i = 0}^{m - 1} (-1)^i \binom{n}{i} (X^{m - i} - 1)$. -/
theorem unif_charPoly_eq_sum {m n : ℕ} (hm : m ≤ n) (hne : (m, n) ≠ (0, 0)) :
    (unif m n).charPoly =
      ∑ i ∈ Finset.range m,
        (-1 : Polynomial ℤ) ^ i * (n.choose i : Polynomial ℤ) * (Polynomial.X ^ (m - i) - 1) := by
  have hn0 : n ≠ 0 := fun hn ↦ hne (Prod.ext (Nat.le_zero.mp (hn ▸ hm)) hn)
  have htoFin : (unif m n).ground_finite.toFinset = (Finset.univ : Finset (Fin n)) := by
    ext x; simp
  rw [charPoly_eq_finsum_powerset_ground,
    finsum_powerset_eq_sum_finset_powerset (unif m n).ground_finite, htoFin,
    unif_rank_eq, min_eq_right hm]
  have hsum_card : (∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : Polynomial ℤ) ^ (A : Set (Fin n)).ncard * Polynomial.X ^ (m - (unif m n).rk A)) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : Polynomial ℤ) ^ i * (n.choose i : Polynomial ℤ) * Polynomial.X ^ (m - min i m) := by
    rw [Finset.powerset_univ, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (n + 1)) (fun A _ ↦ Finset.mem_range.mpr (by
        have := Finset.card_le_univ A; simpa using this))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ A ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = i),
        (-1 : Polynomial ℤ) ^ (A : Set (Fin n)).ncard * Polynomial.X ^ (m - (unif m n).rk A) =
          (-1 : Polynomial ℤ) ^ i * Polynomial.X ^ (m - min i m) := fun A hA ↦ by
      have hcard : A.card = i := (Finset.mem_filter.mp hA).2
      rw [unif_rk_eq, Set.ncard_coe_finset, hcard]
    have hfilter : Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = i) =
        (Finset.univ : Finset (Fin n)).powersetCard i := by
      ext s; simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfilter, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have halt_zero : ∑ i ∈ Finset.range (n + 1),
      (-1 : Polynomial ℤ) ^ i * (n.choose i : Polynomial ℤ) = 0 := by
    have hbin := Commute.add_pow (Commute.all (-1 : Polynomial ℤ) 1) n
    rw [neg_add_cancel, zero_pow hn0] at hbin
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hbin.symm
    rw [one_pow, mul_one]
  rw [hsum_card, ← sub_zero (∑ i ∈ Finset.range (n + 1), _), ← halt_zero,
    ← Finset.sum_sub_distrib]
  have hsub_term : ∀ i ∈ Finset.range (n + 1),
      (-1 : Polynomial ℤ) ^ i * (n.choose i : Polynomial ℤ) * Polynomial.X ^ (m - min i m) -
        (-1 : Polynomial ℤ) ^ i * (n.choose i : Polynomial ℤ) =
        (-1 : Polynomial ℤ) ^ i * (n.choose i : Polynomial ℤ) *
          (Polynomial.X ^ (m - min i m) - 1) := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hsub_term, ← Finset.sum_subset
    (Finset.range_mono (hm.trans (Nat.le_succ n))) (fun i _ him ↦ ?_)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [min_eq_left (Finset.mem_range.mp hi).le]
  · have hmi : m ≤ i := le_of_not_gt (mt Finset.mem_range.mpr him)
    rw [min_eq_right hmi, Nat.sub_self, pow_zero, sub_self, mul_zero]

end UniformMatroids

end Papers.arxiv_2404_09347
