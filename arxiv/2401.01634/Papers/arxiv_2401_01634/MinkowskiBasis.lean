module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Papers.arxiv_2401_01634.HighestWeightIdeal

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.TensorProduct

/-!
# Polynomial Comultiplication, Minkowski Basis Propagation, and Lifting to $V(\lambda)$

Comultiplication compatibility of PBW-degenerate ideals $I^a(\lambda)$ across Cartan components
$V(\lambda + \mu) \hookrightarrow V(\lambda) \otimes_K V(\mu)$, Minkowski linear-independence
propagation from $I^a(\lambda)$ and $I^a(\mu)$ to $I^a(\lambda + \mu)$, finite-sum induction
from fundamental weights $\omega_1, \dots, \omega_n$, and monomial basis lifting to
$V^a(\lambda)$ and $V(\lambda)$, proved under standard Lean axioms.

## Main declarations

* `comulPoly`, `comulPoly_monomial`, `comulPoly_eval_pair`: cocommutative polynomial
  comultiplication $\Delta(X_i) = X_i \otimes 1 + 1 \otimes X_i$ and its binomial expansion.
* `map_comulPoly_eq_zero_of_mem_pbwDegenerateIdeal`: $\Delta(I^a(\lambda + \mu))$ vanishes in
  $(S(\mathfrak{n}^-) / I^a(\lambda)) \otimes_K (S(\mathfrak{n}^-) / I^a(\mu))$.
* `linearIndependent_pbwDegenerate_add`, `isDominantIntegral_natCast_smul`,
  `isDominantIntegral_sum_natCast_smul`, `linearIndependent_pbwDegenerate_of_fundamental`:
  Minkowski linear-independence propagation for $I^a(\lambda + \mu)$ and finite-sum induction
  from fundamental weights to $\sum_k m_k \omega_k$.
* `linearIndependent_irreducibleQuotient_of_pbwDegenerate`, `basisQuotientPbwDegenerate`,
  `basisIrreducibleQuotientOfPbwDegenerate`, `basis_irreducibleQuotient_of_pbwDegenerate`,
  `basis_irreducibleQuotient_of_fundamental`: lifting linear independence and spanning sets from
  $I^a(\lambda)$ to monomial bases of $V^a(\lambda)$ and $V(\lambda)$.

## Source correspondence

Section 2.1 of Ghislain Fourier and León van Eß, *A minimal Gröbner basis for simple
$\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules*, `arXiv:2401.01634v2` (formalizing the
Feigin--Fourier--Littelmann Minkowski propagation argument).
-/

public section

namespace Papers.arxiv_2401_01634

open scoped MonomialOrder TensorProduct
open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open MvPolynomial (monomial homogeneousComponent IsHomogeneous lcoeff
  homogeneousComponent_isHomogeneous homogeneousComponent_eq_self homogeneousComponent_of_mem
  isHomogeneous_monomial)
open TauCeti (irreducibleQuotient irreducibleQuotientGenerator IsDominantIntegral
  negativeNilradical)
open TauCeti.UniversalEnvelopingAlgebra (representation pbwFiltration pbwFiltrationPrevious
  asModule isScalarTower_asModule asModule_smul_def pbwFiltrationPrevious_le map_representation)

universe u v w

/-! ### Part 1: Polynomial Comultiplication & Compatibility with $I^a(\lambda)$ -/

section Comultiplication

variable {K : Type u} [Field K]

private theorem sub_single_add {κ : Type*} {i : κ} {n k : ℕ} {t b : κ →₀ ℕ}
    (hi : i ∉ t.support) (hb : b ≤ t) :
    (Finsupp.single i n + t) - (Finsupp.single i k + b) =
      Finsupp.single i (n - k) + (t - b) := by
  classical
  have hti : t i = 0 := Finsupp.notMem_support_iff.mp hi
  have hbi : b i = 0 := Nat.eq_zero_of_le_zero (hti ▸ hb i)
  ext j; by_cases hij : j = i
  · subst hij; simp [hti, hbi]
  · simp [Finsupp.single_eq_of_ne hij]

private theorem sum_Iic_single_add {κ M : Type*} [DecidableEq κ] [AddCommMonoid M]
    {i : κ} {n : ℕ} {t : κ →₀ ℕ} (hi : i ∉ t.support) (f : (κ →₀ ℕ) → M) :
    ∑ a ∈ Finset.Iic (Finsupp.single i n + t), f a =
      ∑ k ∈ Finset.range (n + 1), ∑ b ∈ Finset.Iic t, f (Finsupp.single i k + b) := by
  have hti : t i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [← Finset.sum_product']; symm
  refine Finset.sum_nbij (fun kb : ℕ × (κ →₀ ℕ) ↦ Finsupp.single i kb.1 + kb.2)
    (fun kb hkb ↦ ?_) (fun kb₁ hkb₁ kb₂ hkb₂ heq ↦ ?_) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_product.mp hkb with ⟨hk, hb⟩
    refine Finset.mem_Iic.mpr fun j ↦ ?_; by_cases hij : j = i
    · subst hij; simp [hti, Nat.eq_zero_of_le_zero (hti ▸ Finset.mem_Iic.mp hb j),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    · simpa [Finsupp.single_eq_of_ne hij] using Finset.mem_Iic.mp hb j
  · have hb₁i : kb₁.2 i = 0 :=
      Nat.eq_zero_of_le_zero (hti ▸ Finset.mem_Iic.mp (Finset.mem_product.mp hkb₁).2 i)
    have hb₂i : kb₂.2 i = 0 :=
      Nat.eq_zero_of_le_zero (hti ▸ Finset.mem_Iic.mp (Finset.mem_product.mp hkb₂).2 i)
    refine Prod.ext (by simpa [hb₁i, hb₂i] using congrArg (fun g : κ →₀ ℕ ↦ g i) heq) ?_
    ext j; by_cases hij : j = i
    · subst hij; rw [hb₁i, hb₂i]
    · simpa [Finsupp.single_eq_of_ne hij] using congrArg (fun g : κ →₀ ℕ ↦ g j) heq
  · rw [Finset.mem_coe, Finset.mem_Iic] at ha
    let b : κ →₀ ℕ := a - Finsupp.single i (a i)
    refine ⟨(a i, b), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hti] using ha i)),
        Finset.mem_Iic.mpr fun j ↦ by
          by_cases hij : j = i
          · subst hij; simp [b]
          · simpa [b, Finsupp.single_eq_of_ne hij] using ha j⟩), ?_⟩
    ext j; by_cases hij : j = i <;> [(subst hij; simp [b]); simp [b]]

private theorem prod_choose_single_add {κ : Type*} {i : κ} {n k : ℕ} {t b : κ →₀ ℕ}
    (hi : i ∉ t.support) (hn : n ≠ 0) (hb : b ≤ t) :
    (∏ j ∈ (Finsupp.single i n + t).support,
        (((Finsupp.single i n + t) j).choose ((Finsupp.single i k + b) j) : K)) =
      (n.choose k : K) * ∏ j ∈ t.support, ((t j).choose (b j) : K) := by
  classical
  have hti : t i = 0 := Finsupp.notMem_support_iff.mp hi
  have hbi : b i = 0 := Nat.eq_zero_of_le_zero (hti ▸ hb i)
  have hsupp : (Finsupp.single i n + t).support = insert i t.support := by
    rw [Finsupp.support_add_eq (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      rw [Finsupp.support_single i hn, Finset.mem_singleton] at hj1; exact hi (hj1 ▸ hj2)),
      Finsupp.support_single i hn, Finset.singleton_union]
  rw [hsupp, Finset.prod_insert hi]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, hti, hbi, add_zero]
  exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
    simp only [Finsupp.single_eq_of_ne (fun h : j = i ↦ hi (h ▸ hj)), zero_add])

/-- The cocommutative comultiplication on `MvPolynomial κ K` (`X i ↦ X i ⊗ₜ 1 + 1 ⊗ₜ X i`). -/
noncomputable def comulPoly {κ : Type w} :
    MvPolynomial κ K →ₐ[K] (MvPolynomial κ K ⊗[K] MvPolynomial κ K) :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i ⊗ₜ[K] 1 + 1 ⊗ₜ[K] MvPolynomial.X i)

theorem comulPoly_def {κ : Type w} :
    (comulPoly : MvPolynomial κ K →ₐ[K] (MvPolynomial κ K ⊗[K] MvPolynomial κ K)) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i ⊗ₜ[K] 1 + 1 ⊗ₜ[K] MvPolynomial.X i) := (rfl)

@[simp] theorem comulPoly_X {κ : Type w} (i : κ) :
    comulPoly (K := K) (MvPolynomial.X i) =
      MvPolynomial.X i ⊗ₜ[K] 1 + 1 ⊗ₜ[K] MvPolynomial.X i := MvPolynomial.aeval_X _ i

/-- Binomial expansion of `comulPoly (monomial s 1)` over all sub-exponents `a ≤ s`. -/
theorem comulPoly_monomial {κ : Type w} [DecidableEq κ] (s : κ →₀ ℕ) :
    comulPoly (K := K) (monomial s (1 : K)) =
      ∑ a ∈ Finset.Iic s, (∏ i ∈ s.support, ((s i).choose (a i) : K)) •
        (monomial a (1 : K) ⊗ₜ[K] monomial (s - a) (1 : K)) := by
  induction s using Finsupp.induction with
  | zero =>
    have hIic : Finset.Iic (0 : κ →₀ ℕ) = {0} := by ext a; simp
    simp [hIic, MvPolynomial.monomial_zero', Algebra.TensorProduct.one_def]
  | single_add i n t hi hn ih =>
    rw [show monomial (Finsupp.single i n + t) (1 : K) = MvPolynomial.X i ^ n * monomial t 1 by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
      map_mul, map_pow, comulPoly_X, add_pow, ih, sum_Iic_single_add hi]
    have hpow :
        (∑ k ∈ Finset.range (n + 1),
          (MvPolynomial.X i ⊗ₜ[K] (1 : MvPolynomial κ K)) ^ k *
            ((1 : MvPolynomial κ K) ⊗ₜ[K] MvPolynomial.X i) ^ (n - k) *
            ((n.choose k : ℕ) : MvPolynomial κ K ⊗[K] MvPolynomial κ K)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : K) •
          (monomial (Finsupp.single i k) (1 : K) ⊗ₜ[K]
            monomial (Finsupp.single i (n - k)) (1 : K)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
    rw [hpow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_le : b ≤ t := Finset.mem_Iic.mp hb
    rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      sub_single_add hi hb_le, prod_choose_single_add hi hn hb_le]

/-- Pairing two `K`-linear functionals on `MvPolynomial κ K` against `comulPoly (monomial s 1)`
yields the binomial convolution over all sub-exponents `a ≤ s`. -/
theorem comulPoly_eval_pair {κ : Type w} [DecidableEq κ]
    (φ ψ : MvPolynomial κ K →ₗ[K] K) (s : κ →₀ ℕ) :
    TensorProduct.lid K K (TensorProduct.map φ ψ (comulPoly (K := K) (monomial s (1 : K)))) =
      ∑ a ∈ Finset.Iic s, (∏ i ∈ s.support, ((s i).choose (a i) : K)) *
        φ (monomial a 1) * ψ (monomial (s - a) 1) := by
  rw [comulPoly_monomial, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul,
      smul_eq_mul, mul_assoc]

private theorem comul_pbwBasis {L₀ : Type v} {κ : Type w} [LieRing L₀] [LieAlgebra K L₀]
    [LinearOrder κ] (b₀ : Basis κ K L₀) (s : κ →₀ ℕ) :
    Coalgebra.comul (R := K) (b₀.pbwBasis s) =
      ∑ a ∈ Finset.Iic s, (∏ i ∈ s.support, ((s i).choose (a i) : K)) •
        (b₀.pbwBasis a ⊗ₜ[K] b₀.pbwBasis (s - a)) := by
  have haux : ∀ (l : List κ), l.Pairwise (· < ·) → ∀ (s : κ →₀ ℕ), s.support.sort (· ≤ ·) = l →
      Coalgebra.comul (R := K) (b₀.pbwBasis s) =
        ∑ a ∈ Finset.Iic s, (∏ i ∈ s.support, ((s i).choose (a i) : K)) •
          (b₀.pbwBasis a ⊗ₜ[K] b₀.pbwBasis (s - a)) := by
    intro l; induction l with
    | nil =>
      intro _ s hs
      have hs0 : s = 0 := Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr
        fun j hj ↦ List.not_mem_nil (hs ▸ (Finset.mem_sort (· ≤ ·)).mpr hj))
      subst hs0; have hIic : Finset.Iic (0 : κ →₀ ℕ) = {0} := by ext a; simp
      rw [hIic, Finset.sum_singleton, b₀.pbwBasis_zero, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, Finsupp.support_zero, Finset.prod_empty, one_smul, tsub_zero,
        b₀.pbwBasis_zero]
    | cons i l ih =>
      intro hpair s hs
      obtain ⟨hlt, hlpair⟩ := List.pairwise_cons.mp hpair
      have hni : s i ≠ 0 := Finsupp.mem_support_iff.mp
        ((Finset.mem_sort (· ≤ ·)).mp (hs ▸ List.mem_cons_self))
      let t : κ →₀ ℕ := s - Finsupp.single i (s i)
      have hi_not_t : i ∉ t.support := by simp [t]
      have hs_eq : s = Finsupp.single i (s i) + t := by
        ext j; by_cases hij : j = i <;> [(subst hij; simp [t]); simp [t]]
      have ht_sort : t.support.sort (· ≤ ·) = l := by
        refine t.support.sortedLT_sort.pairwise.eq_of_mem_iff hlpair fun j ↦ ?_
        rw [Finset.mem_sort, Finsupp.mem_support_iff]
        have hmem_s : j ∈ s.support ↔ j = i ∨ j ∈ l := by
          rw [← Finset.mem_sort (· ≤ ·), hs, List.mem_cons]
        by_cases hij : j = i
        · subst hij; exact ⟨fun h ↦ absurd (by simp [t]) h, fun h ↦ absurd (hlt j h) (lt_irrefl j)⟩
        · rw [show t j = s j by simp [t, Finsupp.single_eq_of_ne hij], ← Finsupp.mem_support_iff,
            hmem_s]
          exact ⟨fun h ↦ h.resolve_left hij, Or.inr⟩
      have hmul_left : ∀ (k : ℕ) {b : κ →₀ ℕ}, b ≤ t →
          ι K (b₀ i) ^ k * b₀.pbwBasis b = b₀.pbwBasis (Finsupp.single i k + b) := fun k b hb ↦ by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hb_lt : ∀ j ∈ b.support, i < j := fun j hj ↦
            hlt j (ht_sort ▸ (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.support_mono hb hj))
          have hbi0 : b i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ lt_irrefl i (hb_lt i h)
          have hsb_sort : (Finsupp.single i k + b).support.sort (· ≤ ·) =
              i :: b.support.sort (· ≤ ·) := by
            refine (Finsupp.single i k + b).support.sortedLT_sort.pairwise.eq_of_mem_iff
              (List.pairwise_cons.mpr ⟨fun j hj ↦ hb_lt j ((Finset.mem_sort (· ≤ ·)).mp hj),
                b.support.sortedLT_sort.pairwise⟩) fun j ↦ ?_
            rw [Finset.mem_sort, List.mem_cons, Finset.mem_sort]
            by_cases hij : j = i
            · subst hij; simp [Finsupp.mem_support_iff, hbi0, hk0]
            · simp [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hij, hij]
          rw [b₀.pbwBasis_eq_prod_pow (Finsupp.single i k + b), hsb_sort, List.map_cons,
            List.prod_cons, b₀.pbwBasis_eq_prod_pow b]
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hbi0, add_zero]
          exact congrArg (_ * List.prod ·) (List.map_congr_left fun j hj ↦ by
            simp [Finsupp.single_eq_of_ne (ne_of_gt (hb_lt j ((Finset.mem_sort (· ≤ ·)).mp hj)))])
      rw [show b₀.pbwBasis s = ι K (b₀ i) ^ s i * b₀.pbwBasis t by
            rw [hmul_left (s i) le_rfl, ← hs_eq],
        Bialgebra.comul_mul, TauCeti.UniversalEnvelopingAlgebra.comul_ι_pow, ih hlpair t ht_sort,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ (s i).choose k •
          ((ι K (b₀ i) ^ k) ⊗ₜ[K] (ι K (b₀ i) ^ j)))]
      simp_rw [← Nat.cast_smul_eq_nsmul K]; rw [Finset.sum_mul_sum]
      conv_rhs => rw [hs_eq, sum_Iic_single_add hi_not_t]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_le : b ≤ t := Finset.mem_Iic.mp hb
      rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, hmul_left k hb_le,
        hmul_left (s i - k) tsub_le_self, sub_single_add hi_not_t hb_le,
        prod_choose_single_add hi_not_t hni hb_le]
  exact haux (s.support.sort (· ≤ ·)) s.support.sortedLT_sort.pairwise s rfl

private theorem eq_zero_of_forall_lid_map_eq_zero {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {z : A ⊗[K] B}
    (h : ∀ (α : A →ₗ[K] K) (β : B →ₗ[K] K),
      TensorProduct.lid K K (TensorProduct.map α β z) = 0) : z = 0 := by
  let bA := Basis.ofVectorSpace K A; let bB := Basis.ofVectorSpace K B
  let bAB := bA.tensorProduct bB
  have hrepr : ∀ (z' : A ⊗[K] B) (i j), bAB.repr z' (i, j) =
      TensorProduct.lid K K (TensorProduct.map (bA.coord i) (bB.coord j) z') := fun z' i j ↦ by
    induction z' using TensorProduct.inductionOn with
    | tmul a b => simp [bAB, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
    | add x y hx hy => rw [map_add, Finsupp.add_apply, map_add, map_add, hx, hy]
  apply bAB.repr.injective; rw [map_zero]; ext ⟨i, j⟩
  rw [hrepr z i j, h (bA.coord i) (bB.coord j), Finsupp.zero_apply]

private theorem exists_normalForm_projection {κ : Type w} (mo : MonomialOrder κ)
    (I : Ideal (MvPolynomial κ K)) (S : Set (κ →₀ ℕ))
    (hRed : ∀ u : κ →₀ ℕ, ∃ q : MvPolynomial κ K,
      (∀ α ∈ q.support, α ∈ S ∧ α ≼[mo] u) ∧ monomial u 1 - q ∈ I)
    (hLI : ∀ p ∈ I, (∀ α ∈ p.support, α ∈ S) → p = 0) :
    ∃ red : MvPolynomial κ K →ₗ[K] MvPolynomial κ K,
      (∀ f ∈ I, red f = 0) ∧
      (∀ u : κ →₀ ℕ, ∀ α ∈ (red (monomial u 1)).support, α ∈ S ∧ α ≼[mo] u) ∧
      (∀ u ∈ S, red (monomial u 1) = monomial u 1) := by
  classical
  let q := fun u ↦ (hRed u).choose
  let red := (MvPolynomial.basisMonomials κ K).constr K q
  have hred_mon : ∀ u, red (monomial u (1 : K)) = q u := fun u ↦ by
    simpa [red] using (MvPolynomial.basisMonomials κ K).constr_basis K q u
  have hdiff : ∀ f : MvPolynomial κ K, f - red f ∈ I := fun f ↦ by
    rw [show f - red f = ∑ u ∈ f.support, f.coeff u • (monomial u (1 : K) - q u) by
      conv_lhs => rw [as_sum_smul_monomial f]
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, hred_mon, ← smul_sub]]
    exact Ideal.sum_mem I fun u _ ↦ by
      rw [← MvPolynomial.C_mul']; exact I.mul_mem_left _ (hRed u).choose_spec.2
  have hsupp_all : ∀ f : MvPolynomial κ K, ∀ α ∈ (red f).support, α ∈ S := fun f α hα ↦ by
    rw [as_sum_smul_monomial f, map_sum] at hα
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
    rw [map_smul, hred_mon] at hu
    exact ((hRed u).choose_spec.1 α (MvPolynomial.support_smul hu)).1
  refine ⟨red, fun f hf ↦ hLI (red f)
    (by rw [show red f = f - (f - red f) by abel]; exact sub_mem hf (hdiff f)) (hsupp_all f),
    fun u ↦ hred_mon u ▸ (hRed u).choose_spec.1, fun u hu ↦ Eq.symm <| sub_eq_zero.mp <|
      hLI (monomial u 1 - red (monomial u 1)) (hred_mon u ▸ (hRed u).choose_spec.2) fun α hα ↦ ?_⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hα
  by_cases h1 : (monomial u (1 : K)).coeff α = 0
  · rw [h1, zero_sub, neg_ne_zero] at hα; exact hsupp_all _ α (MvPolynomial.mem_support_iff.mpr hα)
  · rw [MvPolynomial.coeff_monomial] at h1
    by_cases hua : u = α <;> [exact hua ▸ hu; simp [hua] at h1]

section ComulCompatibility

variable {L : Type v} [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {ιNeg : Type w} [LinearOrder ιNeg]

private theorem exists_linearMap_pbwFiltrationPrevious (b : (IsKilling.rootSystem H).Base)
    (bNeg : Basis ιNeg K (negativeNilradical H b)) (lam : Dual K H) (k : ℕ)
    (α : (MvPolynomial ιNeg K ⧸ (pbwDegenerateIdeal b bNeg lam).restrictScalars K) →ₗ[K] K) :
    ∃ F : irreducibleQuotient b lam →ₗ[K] K,
      (∀ v ∈ pbwModuleFiltrationPrevious b lam k, F v = 0) ∧
      (∀ q : MvPolynomial ιNeg K, q.IsHomogeneous k →
        F (evalNeg b lam (bNeg.pbwEquiv.symm q)) = α (Submodule.Quotient.mk q)) := by
  let I := (pbwDegenerateIdeal b bNeg lam).restrictScalars K
  let Hk := MvPolynomial.homogeneousSubmodule ιNeg K k
  let π := (Submodule.mkQ (pbwModuleFiltrationPrevious b lam k)).comp
    ((evalNeg b lam).comp (bNeg.pbwEquiv.symm.toLinearMap.comp Hk.subtype))
  let αHk := (α.comp (Submodule.mkQ I)).comp Hk.subtype
  have hker : LinearMap.ker π ≤ LinearMap.ker αHk := fun q hq ↦ by
    rw [LinearMap.mem_ker] at hq ⊢
    simp only [π, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearEquiv.coe_coe, Submodule.coe_subtype, mem_pbwModuleFiltrationPrevious_iff] at hq
    obtain ⟨x', hx'_prev, hx'_eq⟩ := hq
    have hq_mem : bNeg.pbwEquiv.symm q.1 ∈ pbwFiltration K (negativeNilradical H b) k :=
      homogeneousComponent_eq_self q.2 ▸
        pbwEquiv_symm_homogeneousComponent_mem_pbwFiltration bNeg k q.1
    have hx'_filt := pbwFiltrationPrevious_le K _ k hx'_prev
    have hqI : q.1 ∈ I := (mem_pbwDegenerateIdeal_of_isHomogeneous b bNeg lam q.2).mpr
      ⟨bNeg.pbwEquiv.symm q.1 - x', by rw [mem_negIdeal_iff, map_sub, hx'_eq, sub_self],
        sub_mem hq_mem hx'_filt, by
          rw [map_sub, map_sub, LinearEquiv.apply_symm_apply, homogeneousComponent_eq_self q.2,
            (mem_pbwFiltrationPrevious_iff_homogeneousComponent_eq_zero bNeg hx'_filt).mp hx'_prev,
            sub_zero]⟩
    simp only [αHk, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero I).mpr hqI, map_zero]
  obtain ⟨ext, hext⟩ := ((Submodule.liftQ (LinearMap.ker π) αHk hker).comp
    π.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨ext.comp (Submodule.mkQ (pbwModuleFiltrationPrevious b lam k)), fun v hv ↦ by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hv, map_zero], fun q hq ↦ ?_⟩
  have hsymm : π.quotKerEquivRange.symm ⟨π ⟨q, hq⟩, LinearMap.mem_range_self π ⟨q, hq⟩⟩ =
      Submodule.Quotient.mk ⟨q, hq⟩ :=
    π.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  have happ := LinearMap.congr_fun hext ⟨π ⟨q, hq⟩, LinearMap.mem_range_self π ⟨q, hq⟩⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, hsymm,
    Submodule.liftQ_apply] at happ
  exact happ

private theorem representation_map_pbwBasis_tmul (b : (IsKilling.rootSystem H).Base)
    (bNeg : Basis ιNeg K (negativeNilradical H b)) (lam mu : Dual K H) (s : ιNeg →₀ ℕ) :
    representation K L (irreducibleQuotient b lam ⊗[K] irreducibleQuotient b mu)
      (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl (bNeg.pbwBasis s))
      (irreducibleQuotientGenerator b lam ⊗ₜ[K] irreducibleQuotientGenerator b mu) =
      ∑ a ∈ Finset.Iic s, (∏ i ∈ s.support, ((s i).choose (a i) : K)) •
        (evalNeg b lam (bNeg.pbwBasis a) ⊗ₜ[K] evalNeg b mu (bNeg.pbwBasis (s - a))) := by
  let _ := asModule K L (irreducibleQuotient b lam)
  have _ := isScalarTower_asModule K L (irreducibleQuotient b lam)
  let _ := asModule K L (irreducibleQuotient b mu)
  have _ := isScalarTower_asModule K L (irreducibleQuotient b mu)
  rw [← TauCeti.UniversalEnvelopingAlgebra.tensorAction_eq_representation,
    TauCeti.BialgebraModule.tensorAction_apply]
  let m := TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl
  let mb := TauCeti.UniversalEnvelopingAlgebra.mapBialgHom K (negativeNilradical H b).incl
  have halg : mb.toAlgHom = m :=
    TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_toAlgHom K (negativeNilradical H b).incl
  have hcomul : Coalgebra.comul (R := K) (m (bNeg.pbwBasis s)) =
      TensorProduct.map m.toLinearMap m.toLinearMap
        (Coalgebra.comul (R := K) (bNeg.pbwBasis s)) := by
    rw [show (m : _ → _) = mb from congrArg DFunLike.coe halg.symm,
      show m.toLinearMap = (mb : _ →ₗ[K] _) from congrArg AlgHom.toLinearMap halg.symm]
    exact (CoalgHomClass.map_comp_comul_apply mb (bNeg.pbwBasis s)).symm
  rw [hcomul, comul_pbwBasis, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, TensorProduct.map_tmul]
  congr 1
  rw [TauCeti.BialgebraModule.tensorPairAction_tmul, asModule_smul_def, asModule_smul_def,
    evalNeg_apply, evalNeg_apply]; rfl

/-- **Comultiplication compatibility of PBW-degenerate ideals**: for dominant integral `lam, mu`
and `p ∈ pbwDegenerateIdeal b bNeg (lam + mu)`, the image of `comulPoly p` in
`(MvPolynomial ιNeg K ⧸ I^a(lam)) ⊗[K] (MvPolynomial ιNeg K ⧸ I^a(mu))` vanishes. -/
theorem map_comulPoly_eq_zero_of_mem_pbwDegenerateIdeal (b : (IsKilling.rootSystem H).Base)
    (bNeg : Basis ιNeg K (negativeNilradical H b)) {lam mu : Dual K H}
    (hlam : IsDominantIntegral b lam) (hmu : IsDominantIntegral b mu)
    {p : MvPolynomial ιNeg K} (hp : p ∈ pbwDegenerateIdeal b bNeg (lam + mu)) :
    TensorProduct.map
      (Submodule.mkQ ((pbwDegenerateIdeal b bNeg lam).restrictScalars K))
      (Submodule.mkQ ((pbwDegenerateIdeal b bNeg mu).restrictScalars K))
      (comulPoly p) = 0 := by
  let qLam := Submodule.mkQ ((pbwDegenerateIdeal b bNeg lam).restrictScalars K)
  let qMu := Submodule.mkQ ((pbwDegenerateIdeal b bNeg mu).restrictScalars K)
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  set pd := homogeneousComponent d p
  obtain ⟨y, hy_id, hy_filt, hy_eq⟩ := (mem_pbwDegenerateIdeal_iff b bNeg (lam + mu)).mp hp d
  obtain ⟨φ, -, hφ_gen⟩ := exists_injective_cartanComponent b hlam hmu
  refine eq_zero_of_forall_lid_map_eq_zero fun α β ↦ ?_
  rw [← LinearMap.comp_apply (TensorProduct.map α β), ← TensorProduct.map_comp]
  have hsplit :
      TensorProduct.lid K K (TensorProduct.map (α.comp qLam) (β.comp qMu) (comulPoly pd)) =
      ∑ kl ∈ Finset.antidiagonal d, TensorProduct.lid K K (TensorProduct.map
        ((α.comp qLam).comp (homogeneousComponent kl.1))
        ((β.comp qMu).comp (homogeneousComponent kl.2)) (comulPoly pd)) := by
    conv_lhs => rw [as_sum_smul_monomial pd]
    conv_rhs => arg 2; ext kl; rw [as_sum_smul_monomial pd]
    simp only [map_sum, map_smul, comulPoly_eval_pair]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_deg : s.degree = d := by
      rw [MvPolynomial.support_homogeneousComponent] at hs; exact (Finset.mem_filter.mp hs).2
    rw [← Finset.smul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg_add : a.degree + (s - a).degree = d := by
      rw [← map_add, add_tsub_cancel_of_le (Finset.mem_Iic.mp ha), hs_deg]
    symm; rw [Finset.sum_eq_single (a.degree, (s - a).degree)]
    · simp only [LinearMap.comp_apply,
        homogeneousComponent_eq_self (isHomogeneous_monomial (1 : K) rfl)]
    · intro kl _ hne
      rcases (by_contra fun h ↦ by push Not at h; exact hne (Prod.ext h.1 h.2) :
          kl.1 ≠ a.degree ∨ kl.2 ≠ (s - a).degree) with h1 | h2
      · simp [homogeneousComponent_of_mem (isHomogeneous_monomial (1 : K) rfl), h1]
      · simp [homogeneousComponent_of_mem (isHomogeneous_monomial (1 : K) rfl), h2]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr hdeg_add) hnot
  rw [hsplit]; refine Finset.sum_eq_zero fun kl hkl ↦ ?_
  have hkl_eq : kl.1 + kl.2 = d := Finset.mem_antidiagonal.mp hkl
  obtain ⟨F, hF_prev, hF_hom⟩ := exists_linearMap_pbwFiltrationPrevious b bNeg lam kl.1 α
  obtain ⟨G, hG_prev, hG_hom⟩ := exists_linearMap_pbwFiltrationPrevious b bNeg mu kl.2 β
  have hy_expand : y =
      ∑ s ∈ (bNeg.pbwEquiv y).support, (bNeg.pbwEquiv y).coeff s • bNeg.pbwBasis s :=
    bNeg.pbwEquiv.injective <| by
      conv_lhs => rw [as_sum_smul_monomial (bNeg.pbwEquiv y)]
      simp only [map_sum, map_smul, Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis]
  have hφ_eval : ∀ s : ιNeg →₀ ℕ, φ (evalNeg b (lam + mu) (bNeg.pbwBasis s)) =
      ∑ a ∈ Finset.Iic s, (∏ i ∈ s.support, ((s i).choose (a i) : K)) •
        (evalNeg b lam (bNeg.pbwBasis a) ⊗ₜ[K] evalNeg b mu (bNeg.pbwBasis (s - a))) := fun s ↦ by
    rw [evalNeg_apply, map_representation, hφ_gen]
    exact representation_map_pbwBasis_tmul b bNeg lam mu s
  have hFG_kill : ∀ {s a : ιNeg →₀ ℕ}, a.degree < kl.1 ∨ (s - a).degree < kl.2 →
      F (evalNeg b lam (bNeg.pbwBasis a)) * G (evalNeg b mu (bNeg.pbwBasis (s - a))) = 0 := by
    rintro s a (hlt1 | hlt2)
    · rw [hF_prev _ ((mem_pbwModuleFiltrationPrevious_iff b lam).mpr
        ⟨bNeg.pbwBasis a, pbwBasis_mem_pbwFiltrationPrevious bNeg hlt1, rfl⟩), zero_mul]
    · rw [hG_prev _ ((mem_pbwModuleFiltrationPrevious_iff b mu).mpr
        ⟨bNeg.pbwBasis (s - a), pbwBasis_mem_pbwFiltrationPrevious bNeg hlt2, rfl⟩), mul_zero]
  suffices hcalc :
      TensorProduct.lid K K (TensorProduct.map F G (φ (evalNeg b (lam + mu) y))) =
      TensorProduct.lid K K (TensorProduct.map
        ((α.comp qLam).comp (homogeneousComponent kl.1))
        ((β.comp qMu).comp (homogeneousComponent kl.2)) (comulPoly pd)) by
    rw [← hcalc, (mem_negIdeal_iff b (lam + mu)).mp hy_id, map_zero, map_zero, map_zero]
  conv_lhs => rw [hy_expand]
  conv_rhs => rw [show pd = ∑ s ∈ (bNeg.pbwEquiv y).support with s.degree = d,
      (bNeg.pbwEquiv y).coeff s • monomial s (1 : K) by
    dsimp only [pd]; rw [← hy_eq, MvPolynomial.homogeneousComponent_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  simp only [map_sum, map_smul, hφ_eval, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    smul_eq_mul, comulPoly_eval_pair]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s.degree ≤ d := (mem_pbwFiltration_pbwEquiv_iff bNeg).mp hy_filt s hs
  split_ifs with hs_eq
  · congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg_add : a.degree + (s - a).degree = kl.1 + kl.2 := by
      rw [← map_add, add_tsub_cancel_of_le (Finset.mem_Iic.mp ha), hs_eq, hkl_eq]
    rw [mul_assoc]; congr 1
    by_cases ha_eq : a.degree = kl.1
    · have hsa_eq : (s - a).degree = kl.2 := by omega
      rw [← bNeg.pbwEquiv_symm_monomial a, ← bNeg.pbwEquiv_symm_monomial (s - a),
        hF_hom _ (isHomogeneous_monomial (1 : K) ha_eq),
        hG_hom _ (isHomogeneous_monomial (1 : K) hsa_eq)]
      simp [qLam, qMu, homogeneousComponent_eq_self (isHomogeneous_monomial (1 : K) ha_eq),
        homogeneousComponent_eq_self (isHomogeneous_monomial (1 : K) hsa_eq)]
    · rw [show ((α.comp qLam).comp (homogeneousComponent kl.1)) (monomial a (1 : K)) = 0 by
        simp [homogeneousComponent_of_mem (isHomogeneous_monomial (1 : K) rfl), Ne.symm ha_eq],
        zero_mul, hFG_kill (by omega)]
  · have hs_lt : s.degree < kl.1 + kl.2 := hkl_eq ▸ lt_of_le_of_ne hs_le hs_eq
    rw [Finset.sum_eq_zero fun a ha ↦ ?_, mul_zero]
    have hdeg_add : a.degree + (s - a).degree = s.degree := by
      rw [← map_add, add_tsub_cancel_of_le (Finset.mem_Iic.mp ha)]
    rw [hFG_kill (by omega), mul_zero]

/-! ### Part 2: Minkowski Propagation & Basis Lifting to $V^a(\lambda)$ and $V(\lambda)$ -/

/-- **Minkowski linear-independence propagation**: if `S_lam` and `S_mu` admit monomial-order
reductions and are linearly independent modulo `I^a(lam)` and `I^a(mu)` respectively, and every
element of `S_sum` is a Minkowski sum `a + c` (`a ∈ S_lam`, `c ∈ S_mu`), then `S_sum` is linearly
independent modulo `I^a(lam + mu)`. -/
theorem linearIndependent_pbwDegenerate_add (b : (IsKilling.rootSystem H).Base)
    (bNeg : Basis ιNeg K (negativeNilradical H b)) (mo : MonomialOrder ιNeg)
    {lam mu : Dual K H} (hlam : IsDominantIntegral b lam) (hmu : IsDominantIntegral b mu)
    (S_lam S_mu S_sum : Set (ιNeg →₀ ℕ))
    (hRed_lam : ∀ u : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S_lam ∧ α ≼[mo] u) ∧
      monomial u 1 - q ∈ pbwDegenerateIdeal b bNeg lam)
    (hRed_mu : ∀ u : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S_mu ∧ α ≼[mo] u) ∧
      monomial u 1 - q ∈ pbwDegenerateIdeal b bNeg mu)
    (hLI_lam : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S_lam) → p = 0)
    (hLI_mu : ∀ p ∈ pbwDegenerateIdeal b bNeg mu, (∀ α ∈ p.support, α ∈ S_mu) → p = 0)
    (hMink : ∀ s ∈ S_sum, ∃ a ∈ S_lam, ∃ c ∈ S_mu, a + c = s)
    {p : MvPolynomial ιNeg K} (hp : p ∈ pbwDegenerateIdeal b bNeg (lam + mu))
    (hp_supp : ∀ α ∈ p.support, α ∈ S_sum) : p = 0 := by
  by_contra hp0
  set s := mo.degree p
  have hs_coeff : p.coeff s ≠ 0 := mo.leadingCoeff_ne_zero_iff.mpr hp0
  have hs_mem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hs_coeff
  obtain ⟨a, ha_lam, c, hc_mu, hac⟩ := hMink s (hp_supp s hs_mem)
  obtain ⟨red_lam, hred_lam_ker, hred_lam_supp, hred_lam_fix⟩ :=
    exists_normalForm_projection mo (pbwDegenerateIdeal b bNeg lam) S_lam hRed_lam hLI_lam
  obtain ⟨red_mu, hred_mu_ker, hred_mu_supp, hred_mu_fix⟩ :=
    exists_normalForm_projection mo (pbwDegenerateIdeal b bNeg mu) S_mu hRed_mu hLI_mu
  let I_lam := (pbwDegenerateIdeal b bNeg lam).restrictScalars K
  let I_mu := (pbwDegenerateIdeal b bNeg mu).restrictScalars K
  have hred_zero : TensorProduct.map red_lam red_mu (comulPoly p) = 0 := by
    rw [← show (Submodule.liftQ I_lam red_lam fun f hf ↦ hred_lam_ker f hf).comp
        (Submodule.mkQ I_lam) = red_lam from LinearMap.ext fun _ ↦ rfl,
      ← show (Submodule.liftQ I_mu red_mu fun f hf ↦ hred_mu_ker f hf).comp
        (Submodule.mkQ I_mu) = red_mu from LinearMap.ext fun _ ↦ rfl,
      TensorProduct.map_comp, LinearMap.comp_apply,
      map_comulPoly_eq_zero_of_mem_pbwDegenerateIdeal b bNeg hlam hmu hp, map_zero]
  let φ := (lcoeff K a).comp red_lam; let ψ := (lcoeff K c).comp red_mu
  have hval_zero : TensorProduct.lid K K (TensorProduct.map φ ψ (comulPoly p)) = 0 := by
    rw [show TensorProduct.map φ ψ = (TensorProduct.map (lcoeff K a) (lcoeff K c)).comp
        (TensorProduct.map red_lam red_mu) by rw [← TensorProduct.map_comp],
      LinearMap.comp_apply, hred_zero, map_zero, map_zero]
  rw [as_sum_smul_monomial p, map_sum, map_sum, map_sum] at hval_zero
  simp only [map_smul, comulPoly_eval_pair, smul_eq_mul] at hval_zero
  have hnz_le : ∀ {t u : ιNeg →₀ ℕ},
      (∏ i ∈ t.support, ((t i).choose (u i) : K)) *
        φ (monomial u 1) * ψ (monomial (t - u) 1) ≠ 0 → a ≼[mo] u ∧ c ≼[mo] t - u := fun hnz ↦
    ⟨(hred_lam_supp _ a (MvPolynomial.mem_support_iff.mpr fun h ↦ hnz (by simp [φ, h]))).2,
      (hred_mu_supp _ c (MvPolynomial.mem_support_iff.mpr fun h ↦ hnz (by simp [ψ, h]))).2⟩
  rw [Finset.sum_eq_single s (fun t ht hts ↦ by
    rw [Finset.sum_eq_zero, mul_zero]; intro u hu; by_contra hnz
    obtain ⟨ha_le_u, hc_le_tu⟩ := hnz_le hnz
    exact hts (mo.toSyn.injective (le_antisymm (mo.le_degree ht) <| by
      rw [← hac, ← add_tsub_cancel_of_le (Finset.mem_Iic.mp hu), map_add, map_add]
      exact add_le_add ha_le_u hc_le_tu))) (fun h ↦ absurd hs_mem h)] at hval_zero
  have ha_le_s : a ≤ s := hac ▸ le_self_add
  rw [Finset.sum_eq_single a (fun u hu hua ↦ by
    by_contra hnz; obtain ⟨ha_le_u, hc_le_su⟩ := hnz_le hnz
    have ha_lt_u : a ≺[mo] u := lt_of_le_of_ne ha_le_u (fun h ↦ hua (mo.toSyn.injective h.symm))
    exact lt_irrefl (mo.toSyn s) <| calc
      mo.toSyn s = mo.toSyn a + mo.toSyn c := by rw [← hac, map_add]
      _ < mo.toSyn u + mo.toSyn (s - u) := add_lt_add_of_lt_of_le ha_lt_u hc_le_su
      _ = mo.toSyn s := by rw [← map_add, add_tsub_cancel_of_le (Finset.mem_Iic.mp hu)])
    (fun h ↦ absurd (Finset.mem_Iic.mpr ha_le_s) h)] at hval_zero
  rw [show φ (monomial a 1) = 1 by simp [φ, hred_lam_fix a ha_lam],
    show ψ (monomial (s - a) 1) = 1 by
      simp [ψ, show s - a = c by rw [← hac, add_tsub_cancel_left], hred_mu_fix c hc_mu],
    mul_one, mul_one] at hval_zero
  exact mul_ne_zero hs_coeff
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.choose_pos (ha_le_s i)).ne')
    hval_zero

/-- Dominant integral weights are closed under natural-number scalar multiples `(c : K) • lam`. -/
theorem isDominantIntegral_natCast_smul (b : (IsKilling.rootSystem H).Base) {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) (c : ℕ) : IsDominantIntegral b ((c : K) • lam) := by
  induction c with
  | zero => simpa using (TauCeti.isDominantIntegral_zero : IsDominantIntegral b 0)
  | succ c ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add hlam

/-- Dominant integral weights are closed under finite `ℕ`-linear combinations. -/
theorem isDominantIntegral_sum_natCast_smul {ι : Type*} (s : Finset ι)
    (b : (IsKilling.rootSystem H).Base) (ω : ι → Dual K H)
    (hω : ∀ k ∈ s, IsDominantIntegral b (ω k)) (m : ι → ℕ) :
    IsDominantIntegral b (∑ k ∈ s, (m k : K) • ω k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TauCeti.isDominantIntegral_zero : IsDominantIntegral b 0)
  | insert k s hks ih =>
    rw [Finset.sum_insert hks]
    exact (isDominantIntegral_natCast_smul b (hω k (Finset.mem_insert_self k s)) (m k)).add
      (ih fun j hj ↦ hω j (Finset.mem_insert_of_mem hj))

/-- **Finite-sum Minkowski linear-independence propagation from fundamental weights**: if a family
of exponent sets `S m` (`m : Fin n → ℕ`) satisfies `S 0 = {0}`, admits `mo`-compatible reductions
modulo `I^a(∑ k, m k • ω k)`, is linearly independent modulo `I^a(ω k)` at each unit vector
`Pi.single k 1`, and decomposes under Minkowski addition `S (m₁ + m₂) ⊆ S m₁ + S m₂`, then `S m`
is linearly independent modulo `I^a(∑ k, m k • ω k)` for every `m : Fin n → ℕ`. -/
theorem linearIndependent_pbwDegenerate_of_fundamental {n : ℕ}
    (b : (IsKilling.rootSystem H).Base) (bNeg : Basis ιNeg K (negativeNilradical H b))
    (mo : MonomialOrder ιNeg) (ω : Fin n → Dual K H) (hω : ∀ k, IsDominantIntegral b (ω k))
    (S : (Fin n → ℕ) → Set (ιNeg →₀ ℕ)) (hS0 : S 0 = {0})
    (hRed : ∀ (m : Fin n → ℕ) (u : ιNeg →₀ ℕ), ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S m ∧ α ≼[mo] u) ∧
      monomial u 1 - q ∈ pbwDegenerateIdeal b bNeg (∑ k, (m k : K) • ω k))
    (hFund : ∀ (k : Fin n), ∀ p ∈ pbwDegenerateIdeal b bNeg (ω k),
      (∀ α ∈ p.support, α ∈ S (Pi.single k 1)) → p = 0)
    (hMink : ∀ (m₁ m₂ : Fin n → ℕ), ∀ s ∈ S (m₁ + m₂), ∃ a ∈ S m₁, ∃ c ∈ S m₂, a + c = s)
    (m : Fin n → ℕ) {p : MvPolynomial ιNeg K}
    (hp : p ∈ pbwDegenerateIdeal b bNeg (∑ k, (m k : K) • ω k))
    (hp_supp : ∀ α ∈ p.support, α ∈ S m) : p = 0 := by
  suffices haux : ∀ (N : ℕ) (m : Fin n → ℕ), (∑ k, m k) = N →
      ∀ p ∈ pbwDegenerateIdeal b bNeg (∑ k, (m k : K) • ω k),
        (∀ α ∈ p.support, α ∈ S m) → p = 0 from haux (∑ k, m k) m rfl p hp hp_supp
  intro N; induction N with
  | zero =>
    intro m hm0 p hp hp_supp
    have hm_eq : m = 0 := by
      ext k; exact Finset.sum_eq_zero_iff.mp hm0 k (Finset.mem_univ k)
    subst hm_eq
    have hw0 : (∑ k : Fin n, (((0 : Fin n → ℕ) k : ℕ) : K) • ω k) = 0 := by simp
    exact eq_zero_of_mem_pbwDegenerateIdeal_of_support_eq_zero b bNeg 0 (hw0 ▸ hp)
      fun α hα ↦ Set.mem_singleton_iff.mp (hS0 ▸ hp_supp α hα)
  | succ N ih =>
    intro m hm_sum p hp hp_supp
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, m k₀ ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hm_sum
    let e₀ : Fin n → ℕ := Pi.single k₀ 1
    let m' : Fin n → ℕ := m - e₀
    have hm_split : m' + e₀ = m := by
      ext j; simp only [m', e₀, Pi.add_apply, Pi.sub_apply]
      by_cases hj : j = k₀
      · subst hj; simp only [Pi.single_eq_same]; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀)
      · simp [Pi.single_eq_of_ne hj]
    have he₀_sum : (∑ k : Fin n, e₀ k) = 1 := by
      rw [Finset.sum_eq_single k₀]
      · simp [e₀]
      · intro k _ hk; simp [e₀, Pi.single_eq_of_ne hk]
      · exact fun hnot ↦ absurd (Finset.mem_univ k₀) hnot
    have hm'_sum : (∑ k : Fin n, m' k) = N := by
      have h1 : (∑ k : Fin n, (m' + e₀) k) = N + 1 := hm_split.symm ▸ hm_sum
      simp only [Pi.add_apply, Finset.sum_add_distrib, he₀_sum] at h1; omega
    have hw_e₀ : (∑ k : Fin n, (e₀ k : K) • ω k) = ω k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [e₀]
      · intro k _ hk; simp [e₀, Pi.single_eq_of_ne hk]
      · exact fun hnot ↦ absurd (Finset.mem_univ k₀) hnot
    have hw_split : (∑ k : Fin n, (m k : K) • ω k) =
        (∑ k : Fin n, (m' k : K) • ω k) + ω k₀ := by
      rw [← hm_split, ← hw_e₀, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [add_smul]
    exact linearIndependent_pbwDegenerate_add b bNeg mo
      (isDominantIntegral_sum_natCast_smul Finset.univ b ω (fun k _ ↦ hω k) m') (hω k₀)
      (S m') (S e₀) (S m) (hRed m')
      (fun u ↦ let ⟨q, hq1, hq2⟩ := hRed e₀ u; ⟨q, hq1, hw_e₀ ▸ hq2⟩)
      (ih m' hm'_sum) (hFund k₀) (fun s hs ↦ hMink m' e₀ s (hm_split.symm ▸ hs))
      (hw_split ▸ hp) hp_supp

section BasisLifting

variable (b : (IsKilling.rootSystem H).Base) (bNeg : Basis ιNeg K (negativeNilradical H b))
  (lam : Dual K H) (S : Set (ιNeg →₀ ℕ))

/-- Lifting linear independence from $I^a(\lambda)$ to $V(\lambda)$ along PBW representatives. -/
theorem linearIndependent_irreducibleQuotient_of_pbwDegenerate
    (hLI : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S) → p = 0)
    (u : (ιNeg →₀ ℕ) → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b))
    (hu : ∀ s : ιNeg →₀ ℕ,
      u s - bNeg.pbwBasis s ∈ pbwFiltrationPrevious K (negativeNilradical H b) s.degree) :
    LinearIndependent K (fun s : S ↦ evalNeg b lam (u s.1)) := by
  classical
  rw [linearIndependent_iff]; intro c hc; by_contra hc0
  let d := c.support.sup fun s : S ↦ s.1.degree
  obtain ⟨s₀, hs₀_mem, hs₀_deg⟩ := Finset.exists_mem_eq_sup c.support
    (Finsupp.support_nonempty_iff.mpr hc0) fun s : S ↦ s.1.degree
  let y := ∑ s ∈ c.support, c s • u s.1
  have hy_id : y ∈ negIdeal b lam := by
    rw [mem_negIdeal_iff, map_sum]; simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  have hy_filt : y ∈ pbwFiltration K (negativeNilradical H b) d :=
    Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _
      (mem_pbwFiltration_of_sub_mem_pbwFiltrationPrevious bNeg
        (Finset.le_sup (f := fun t : S ↦ t.1.degree) hs) (hu s.1))
  let p := homogeneousComponent d (bNeg.pbwEquiv y)
  have hp_mem : p ∈ pbwDegenerateIdeal b bNeg lam :=
    (mem_pbwDegenerateIdeal_of_isHomogeneous b bNeg lam
      (homogeneousComponent_isHomogeneous d _)).mpr ⟨y, hy_id, hy_filt, rfl⟩
  have hp_eq : p = ∑ s ∈ c.support with s.1.degree = d, c s • monomial s.1 (1 : K) := by
    simp only [p, y, map_sum, map_smul]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [homogeneousComponent_pbwEquiv_of_sub_mem_pbwFiltrationPrevious bNeg d
      (Finset.le_sup (f := fun t : S ↦ t.1.degree) hs) (hu s.1)]
    simp only [smul_ite, smul_zero, eq_comm]
  have hp_supp : ∀ α ∈ p.support, α ∈ S := fun α hα ↦ by
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum (hp_eq ▸ hα))
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset
      (MvPolynomial.support_smul hs)) ▸ s.2
  have hcoeff := congrArg (lcoeff K s₀.1) (hLI p hp_mem hp_supp)
  rw [hp_eq, map_sum, map_zero, Finset.sum_eq_single s₀] at hcoeff
  · simp only [map_smul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ↓reduceIte,
      smul_eq_mul, mul_one] at hcoeff; exact (Finsupp.mem_support_iff.mp hs₀_mem) hcoeff
  · intro s _ hne; simp [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
      show s.1 ≠ s₀.1 from fun h ↦ hne (Subtype.ext h)]
  · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨hs₀_mem, hs₀_deg.symm⟩) hnot

/-- Monomial `K`-basis of $V^a(\lambda) \simeq S(\mathfrak{n}^-) / I^a(\lambda)$ indexed by `S`. -/
noncomputable def basisQuotientPbwDegenerate
    (hLI : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S) → p = 0)
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam) :
    Basis S K (MvPolynomial ιNeg K ⧸ (pbwDegenerateIdeal b bNeg lam).restrictScalars K) := by
  classical
  let I := (pbwDegenerateIdeal b bNeg lam).restrictScalars K
  refine Basis.mk (v := fun s : S ↦ Submodule.Quotient.mk (p := I) (monomial s.1 (1 : K))) ?_ ?_
  · rw [linearIndependent_iff]; intro c hc
    let p : MvPolynomial ιNeg K := ∑ s ∈ c.support, c s • monomial s.1 (1 : K)
    have hmk : I.mkQ p = 0 := by
      rw [map_sum]; simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hc
    have hp0 : p = 0 := hLI p ((Submodule.Quotient.mk_eq_zero I).mp hmk) fun α hα ↦ by
      obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
      exact Finset.mem_singleton.mp
        (MvPolynomial.support_monomial_subset (MvPolynomial.support_smul hs)) ▸ s.2
    ext s; simp only [Finsupp.coe_zero, Pi.zero_apply]
    have hs0 := congrArg (lcoeff K s.1) hp0
    simp only [p, map_sum, map_smul, map_zero, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero, Subtype.ext_iff.symm,
      Finset.sum_ite_eq'] at hs0
    split_ifs at hs0 with hs_mem <;> [exact hs0; exact Finsupp.notMem_support_iff.mp hs_mem]
  · rintro x -; obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective I x
    change I.mkQ f ∈ _; rw [as_sum_smul_monomial f, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    obtain ⟨q, hq_supp, hq_mem⟩ := hSpan m
    have hq_eq : I.mkQ (monomial m (1 : K)) = I.mkQ q :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero I).mpr hq_mem)
    rw [hq_eq, as_sum_smul_monomial q, map_sum, ← Finset.sum_attach]
    exact Submodule.sum_mem _ fun α _ ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α.1, hq_supp _ α.2⟩, rfl⟩)

@[simp] theorem basisQuotientPbwDegenerate_apply
    (hLI : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S) → p = 0)
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam) (s : S) :
    basisQuotientPbwDegenerate b bNeg lam S hLI hSpan s =
      Submodule.Quotient.mk (monomial s.1 (1 : K)) := by simp [basisQuotientPbwDegenerate]

/-- Lifting spanning sets from $I^a(\lambda)$ to `irreducibleQuotient b lam` along PBW
representatives `u`. -/
theorem span_irreducibleQuotient_of_pbwDegenerate
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam)
    (u : (ιNeg →₀ ℕ) → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b))
    (hu : ∀ s : ιNeg →₀ ℕ,
      u s - bNeg.pbwBasis s ∈ pbwFiltrationPrevious K (negativeNilradical H b) s.degree) :
    ⊤ ≤ Submodule.span K (Set.range fun s : S ↦ evalNeg b lam (u s.1)) := by
  classical
  set W := Submodule.span K (Set.range fun s : S ↦ evalNeg b lam (u s.1))
  rw [← iSup_pbwModuleFiltration_eq_top b lam, iSup_le_iff]
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx; obtain ⟨z, hz_filt, rfl⟩ := (mem_pbwModuleFiltration_iff b lam).mp hx
    set p₀ := homogeneousComponent d (bNeg.pbwEquiv z)
    choose q hq_supp hq_mem using hSpan
    let Q : MvPolynomial ιNeg K := ∑ m ∈ p₀.support, p₀.coeff m • q m
    have hpQ : p₀ - Q ∈ pbwDegenerateIdeal b bNeg lam := by
      rw [show p₀ - Q = ∑ m ∈ p₀.support, p₀.coeff m • (monomial m (1 : K) - q m) by
        conv_lhs => rw [as_sum_smul_monomial p₀]
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ (smul_sub _ _ _).symm]
      exact Ideal.sum_mem _ fun m _ ↦ by
        rw [← MvPolynomial.C_mul']; exact (pbwDegenerateIdeal b bNeg lam).mul_mem_left _ (hq_mem m)
    set Qd := homogeneousComponent d Q
    have hQd_supp : ∀ α ∈ Qd.support, α ∈ S ∧ α.degree = d := fun α hα ↦ by
      rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at hα
      obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα.1)
      exact ⟨hq_supp m α (MvPolynomial.support_smul hm), hα.2⟩
    obtain ⟨y, hy_id, hy_filt, hy_hom⟩ := (mem_pbwDegenerateIdeal_iff b bNeg lam).mp hpQ d
    rw [map_sub, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d _)] at hy_hom
    let w : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b) :=
      ∑ α ∈ Qd.support, Qd.coeff α • u α
    have hw_mem : evalNeg b lam w ∈ W := by
      rw [map_sum, ← Finset.sum_attach]; exact Submodule.sum_mem W fun α _ ↦ by
        rw [map_smul]
        exact Submodule.smul_mem W _ (Submodule.subset_span ⟨⟨α.1, (hQd_supp α.1 α.2).1⟩, rfl⟩)
    have hw_filt : w ∈ pbwFiltration K (negativeNilradical H b) d :=
      Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _
        (mem_pbwFiltration_of_sub_mem_pbwFiltrationPrevious bNeg (hQd_supp α hα).2.le (hu α))
    have hw_hom : homogeneousComponent d (bNeg.pbwEquiv w) = Qd := by
      conv_rhs => rw [as_sum_smul_monomial Qd]
      simp only [w, map_sum, map_smul]
      refine Finset.sum_congr rfl fun α hα ↦ congrArg (Qd.coeff α • ·) ?_
      have hdeg := (hQd_supp α hα).2
      rw [homogeneousComponent_pbwEquiv_of_sub_mem_pbwFiltrationPrevious bNeg d hdeg.le (hu α)]
      simp [hdeg.symm]
    let r := z - y - w
    have hr_prev : r ∈ pbwFiltrationPrevious K (negativeNilradical H b) d := by
      rw [mem_pbwFiltrationPrevious_iff_homogeneousComponent_eq_zero bNeg
        (sub_mem (sub_mem hz_filt hy_filt) hw_filt)]; simp only [map_sub, hy_hom, hw_hom]; abel
    have hr_W : evalNeg b lam r ∈ W := by
      cases d with
      | zero =>
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_zero,
          Submodule.mem_bot] at hr_prev; simp [hr_prev]
      | succ d' =>
        rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltrationPrevious_succ] at hr_prev
        exact ih d' (Nat.lt_succ_self d')
          ((mem_pbwModuleFiltration_iff b lam).mpr ⟨r, hr_prev, rfl⟩)
    rw [show evalNeg b lam z = evalNeg b lam r + evalNeg b lam w by
      rw [← map_add, show r + w = z - y by simp [r], map_sub,
        (mem_negIdeal_iff b lam).mp hy_id, sub_zero]]
    exact add_mem hr_W hw_mem

/-- Monomial `K`-basis of `irreducibleQuotient b lam` lifted from `S` along representatives `u`. -/
noncomputable def basisIrreducibleQuotientOfPbwDegenerate
    (hLI : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S) → p = 0)
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam)
    (u : (ιNeg →₀ ℕ) → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b))
    (hu : ∀ s : ιNeg →₀ ℕ,
      u s - bNeg.pbwBasis s ∈ pbwFiltrationPrevious K (negativeNilradical H b) s.degree) :
    Basis S K (irreducibleQuotient b lam) :=
  Basis.mk (linearIndependent_irreducibleQuotient_of_pbwDegenerate b bNeg lam S hLI u hu)
    (span_irreducibleQuotient_of_pbwDegenerate b bNeg lam S hSpan u hu)

@[simp] theorem basisIrreducibleQuotientOfPbwDegenerate_apply
    (hLI : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S) → p = 0)
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam)
    (u : (ιNeg →₀ ℕ) → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b))
    (hu : ∀ s : ιNeg →₀ ℕ,
      u s - bNeg.pbwBasis s ∈ pbwFiltrationPrevious K (negativeNilradical H b) s.degree) (s : S) :
    basisIrreducibleQuotientOfPbwDegenerate b bNeg lam S hLI hSpan u hu s =
      evalNeg b lam (u s.1) := by simp [basisIrreducibleQuotientOfPbwDegenerate]

/-- Combined PBW-degenerate and lifted basis theorem for $V^a(\lambda)$ and $V(\lambda)$. -/
theorem basis_irreducibleQuotient_of_pbwDegenerate
    (hLI : ∀ p ∈ pbwDegenerateIdeal b bNeg lam, (∀ α ∈ p.support, α ∈ S) → p = 0)
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam) :
    (∃ B : Basis S K (MvPolynomial ιNeg K ⧸ (pbwDegenerateIdeal b bNeg lam).restrictScalars K),
      ⇑B = fun s : S ↦ Submodule.Quotient.mk (monomial s.1 (1 : K))) ∧
    ∀ (u : (ιNeg →₀ ℕ) → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)),
      (∀ s : ιNeg →₀ ℕ,
        u s - bNeg.pbwBasis s ∈ pbwFiltrationPrevious K (negativeNilradical H b) s.degree) →
      ∃ B : Basis S K (irreducibleQuotient b lam), ⇑B = fun s : S ↦ evalNeg b lam (u s.1) :=
  ⟨⟨basisQuotientPbwDegenerate b bNeg lam S hLI hSpan, by ext; simp⟩,
    fun u hu ↦ ⟨basisIrreducibleQuotientOfPbwDegenerate b bNeg lam S hLI hSpan u hu, by ext; simp⟩⟩

end BasisLifting

/-- **FFLV-type basis propagation from fundamental weights**: under the hypotheses of
`linearIndependent_pbwDegenerate_of_fundamental`, `S m` indexes both a monomial basis of
$V^a(\sum_k m_k \omega_k)$ and, for any PBW-compatible representatives `u`, a basis of
$V(\sum_k m_k \omega_k)$. -/
theorem basis_irreducibleQuotient_of_fundamental {n : ℕ}
    (b : (IsKilling.rootSystem H).Base) (bNeg : Basis ιNeg K (negativeNilradical H b))
    (mo : MonomialOrder ιNeg) (ω : Fin n → Dual K H) (hω : ∀ k, IsDominantIntegral b (ω k))
    (S : (Fin n → ℕ) → Set (ιNeg →₀ ℕ)) (hS0 : S 0 = {0})
    (hRed : ∀ (m : Fin n → ℕ) (u : ιNeg →₀ ℕ), ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S m ∧ α ≼[mo] u) ∧
      monomial u 1 - q ∈ pbwDegenerateIdeal b bNeg (∑ k, (m k : K) • ω k))
    (hFund : ∀ (k : Fin n), ∀ p ∈ pbwDegenerateIdeal b bNeg (ω k),
      (∀ α ∈ p.support, α ∈ S (Pi.single k 1)) → p = 0)
    (hMink : ∀ (m₁ m₂ : Fin n → ℕ), ∀ s ∈ S (m₁ + m₂), ∃ a ∈ S m₁, ∃ c ∈ S m₂, a + c = s)
    (m : Fin n → ℕ) :
    let lam := ∑ k, (m k : K) • ω k
    (∃ B : Basis (S m) K (MvPolynomial ιNeg K ⧸ (pbwDegenerateIdeal b bNeg lam).restrictScalars K),
      ⇑B = fun s : S m ↦ Submodule.Quotient.mk (monomial s.1 (1 : K))) ∧
    ∀ (u : (ιNeg →₀ ℕ) → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b)),
      (∀ s : ιNeg →₀ ℕ,
        u s - bNeg.pbwBasis s ∈ pbwFiltrationPrevious K (negativeNilradical H b) s.degree) →
      ∃ B : Basis (S m) K (irreducibleQuotient b lam), ⇑B = fun s : S m ↦ evalNeg b lam (u s.1) :=
  basis_irreducibleQuotient_of_pbwDegenerate b bNeg (∑ k, (m k : K) • ω k) (S m)
    (fun _ hp hp_supp ↦ linearIndependent_pbwDegenerate_of_fundamental b bNeg mo ω hω S hS0 hRed
      hFund hMink m hp hp_supp)
    (fun u ↦ let ⟨q, hq1, hq2⟩ := hRed m u; ⟨q, fun α hα ↦ (hq1 α hα).1, hq2⟩)

end ComulCompatibility

end Comultiplication

end Papers.arxiv_2401_01634
