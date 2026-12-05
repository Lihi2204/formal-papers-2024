module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoming Wang, "An explicit formula for
   zonal polynomials", arXiv:2410.13558, https://arxiv.org/abs/2410.13558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13558/README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2410_13558.OrthogonalMoments
public import Papers.arxiv_2410_13558.RadialLaplaceBeltramiCore
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import Mathlib.Data.Fintype.Card
import Papers.arxiv_2410_13558.GivensTrace

/-!
# Bivariate Trace Moment Expansion on `O(n)`

Formalizes the Section 5 (Eqs. (5.2)–(5.5)) bivariate monomial symmetric expansion of orthogonal
group trace moments `𝔼[(tr(D_β Q D_l Qᵀ))^f]` and top-row partition moment evaluations of Haoming
Wang, *An explicit formula for zonal polynomials* (`arXiv:2410.13558`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2410_13558.rowSumFinsupp`, `Papers.arxiv_2410_13558.colSumFinsupp`,
  `Papers.arxiv_2410_13558.pairExp`: row-sum, column-sum, and bivariate exponent multi-indices.
* `Papers.arxiv_2410_13558.orthTraceMomentPoly`,
  `Papers.arxiv_2410_13558.aeval_orthTraceMomentPoly`: bivariate polynomial representing
  `𝔼_{Q ∈ O(n)}[(tr(D_β Q D_l Qᵀ))^f]` (Eq. (5.2)).
* `Papers.arxiv_2410_13558.orthMomentPartitionCoeff`,
  `Papers.arxiv_2410_13558.orthMomentPartitionCoeff_symm`,
  `Papers.arxiv_2410_13558.orthHaarExpectation_trace_pow_eq_sum_msymm`: bivariate monomial
  symmetric expansion `∑_{μ, ν ⊢ f} a_{μ;ν} m_μ(β) m_ν(l)` and symmetry `a_{μ;ν} = a_{ν;μ}`
  (Eq. (5.2)).
* `Papers.arxiv_2410_13558.orthMomentPartitionCoeff_top`,
  `Papers.arxiv_2410_13558.zonalCommonDenom_mul_orthMomentPartitionCoeff_indiscrete`,
  `Papers.arxiv_2410_13558.orthMomentPartitionCoeff_top_bottom`,
  `Papers.arxiv_2410_13558.orthMomentPartitionCoeff_bottom_top`: exact top-row orthogonal moment
  evaluations (Eqs. (5.4)–(5.5)).

## Source correspondence

* `inventiones.tex` Section 5 (lines 557–585, Eqs. (5.2)–(5.5)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_13558

open Finset Matrix MvPolynomial
open scoped Matrix

/-! ### Bivariate trace moment expansion in monomial symmetric polynomials (Eqs. (5.2)–(5.5)) -/

section TraceMomentExpansion

/-- Row-sum multi-index `r ↦ ∑_c k(r, c)` of a matrix exponent `k : Fin n × Fin n → ℕ`. -/
noncomputable def rowSumFinsupp {n : ℕ} (k : Fin n × Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun r ↦ ∑ c : Fin n, k (r, c)) (fun _ _ ↦ Finset.mem_univ _)

theorem rowSumFinsupp_def {n : ℕ} (k : Fin n × Fin n → ℕ) :
    rowSumFinsupp k =
      Finsupp.onFinset Finset.univ (fun r ↦ ∑ c : Fin n, k (r, c)) (fun _ _ ↦ Finset.mem_univ _) :=
  by rfl

@[simp]
theorem rowSumFinsupp_apply {n : ℕ} (k : Fin n × Fin n → ℕ) (r : Fin n) :
    rowSumFinsupp k r = ∑ c : Fin n, k (r, c) := by rfl

/-- Column-sum multi-index `c ↦ ∑_r k(r, c)` of a matrix exponent `k : Fin n × Fin n → ℕ`. -/
noncomputable def colSumFinsupp {n : ℕ} (k : Fin n × Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun c ↦ ∑ r : Fin n, k (r, c)) (fun _ _ ↦ Finset.mem_univ _)

theorem colSumFinsupp_def {n : ℕ} (k : Fin n × Fin n → ℕ) :
    colSumFinsupp k =
      Finsupp.onFinset Finset.univ (fun c ↦ ∑ r : Fin n, k (r, c)) (fun _ _ ↦ Finset.mem_univ _) :=
  by rfl

@[simp]
theorem colSumFinsupp_apply {n : ℕ} (k : Fin n × Fin n → ℕ) (c : Fin n) :
    colSumFinsupp k c = ∑ r : Fin n, k (r, c) := by rfl

private lemma mapDomain_apply_inj {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    (x.mapDomain f) (f a) = x a := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single a]
  · simp
  · intro b _ hba; simp only [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hf h) hba
  · intro _; simp

private lemma mapDomain_apply_notMem_range {α β M : Type*} [AddCommMonoid M] (f : α → β)
    {x : α →₀ M} {b : β} (hb : b ∉ Set.range f) :
    (x.mapDomain f) b = 0 := by
  classical
  rw [Finsupp.mapDomain_apply]
  exact Finset.sum_eq_zero fun a _ ↦ by
    simp only [Finsupp.single_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hb

@[simp]
private lemma mapDomain_inl_apply_inl {α β M : Type*} [AddCommMonoid M] (x : α →₀ M) (a : α) :
    (x.mapDomain (@Sum.inl α β)) (Sum.inl a) = x a :=
  mapDomain_apply_inj Sum.inl_injective x a

@[simp]
private lemma mapDomain_inr_apply_inr {α β M : Type*} [AddCommMonoid M] (x : β →₀ M) (b : β) :
    (x.mapDomain (@Sum.inr α β)) (Sum.inr b) = x b :=
  mapDomain_apply_inj Sum.inr_injective x b

@[simp]
private lemma mapDomain_inl_apply_inr {α β M : Type*} [AddCommMonoid M] (x : α →₀ M) (b : β) :
    (x.mapDomain (@Sum.inl α β)) (Sum.inr b) = 0 :=
  mapDomain_apply_notMem_range Sum.inl (fun ⟨_, h⟩ ↦ nomatch h)

@[simp]
private lemma mapDomain_inr_apply_inl {α β M : Type*} [AddCommMonoid M] (x : β →₀ M) (a : α) :
    (x.mapDomain (@Sum.inr α β)) (Sum.inl a) = 0 :=
  mapDomain_apply_notMem_range Sum.inr (fun ⟨_, h⟩ ↦ nomatch h)

/-- Bivariate exponent in `(Fin n ⊕ Fin n) →₀ ℕ` recording row sums on `Sum.inl` and column sums
on `Sum.inr`. -/
noncomputable def pairExp {n : ℕ} (k : Fin n × Fin n → ℕ) : (Fin n ⊕ Fin n) →₀ ℕ :=
  (rowSumFinsupp k).mapDomain Sum.inl + (colSumFinsupp k).mapDomain Sum.inr

theorem pairExp_def {n : ℕ} (k : Fin n × Fin n → ℕ) :
    pairExp k = (rowSumFinsupp k).mapDomain Sum.inl + (colSumFinsupp k).mapDomain Sum.inr := by rfl

@[simp]
theorem pairExp_apply_inl {n : ℕ} (k : Fin n × Fin n → ℕ) (r : Fin n) :
    pairExp k (Sum.inl r) = ∑ c : Fin n, k (r, c) := by
  simp [pairExp]

@[simp]
theorem pairExp_apply_inr {n : ℕ} (k : Fin n × Fin n → ℕ) (c : Fin n) :
    pairExp k (Sum.inr c) = ∑ r : Fin n, k (r, c) := by
  simp [pairExp]

private lemma row_col_degree_eq {n f : ℕ} {k : Fin n × Fin n → ℕ}
    (hk : k ∈ Finset.piAntidiag Finset.univ f) :
    (rowSumFinsupp k).degree = f ∧ (colSumFinsupp k).degree = f := by
  rw [Finset.mem_piAntidiag] at hk; refine ⟨?_, ?_⟩
  · simp only [Finsupp.degree_eq_sum, rowSumFinsupp_apply]
    rw [← hk.1, Fintype.sum_prod_type]
  · simp only [Finsupp.degree_eq_sum, colSumFinsupp_apply]
    rw [← hk.1, Fintype.sum_prod_type, Finset.sum_comm]

theorem pairExp_degree {n f : ℕ} {k : Fin n × Fin n → ℕ}
    (hk : k ∈ Finset.piAntidiag Finset.univ f) : (pairExp k).degree = 2 * f := by
  have ⟨hr, hc⟩ := row_col_degree_eq hk
  have hadd : ∀ a b : (Fin n ⊕ Fin n) →₀ ℕ, (a + b).degree = a.degree + b.degree := fun a b ↦ by
    simp only [Finsupp.degree_eq_sum, Finsupp.add_apply, Finset.sum_add_distrib]
  rw [pairExp, hadd, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, hr, hc]; omega

/-- Bivariate polynomial representing `𝔼_{Q ∈ O(n)}[(tr(D_β Q D_l Qᵀ))^f]` in
`MvPolynomial (Fin n ⊕ Fin n) ℝ`. -/
noncomputable def orthTraceMomentPoly (n f : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  ∑ k ∈ Finset.piAntidiag Finset.univ f,
    MvPolynomial.monomial (pairExp k)
      ((Nat.multinomial Finset.univ k : ℝ) *
        orthHaarExpectation n (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k p)))

theorem orthTraceMomentPoly_def (n f : ℕ) :
    orthTraceMomentPoly n f =
      ∑ k ∈ Finset.piAntidiag Finset.univ f,
        MvPolynomial.monomial (pairExp k)
          ((Nat.multinomial Finset.univ k : ℝ) *
            orthHaarExpectation n (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k p))) := by rfl

/-- Evaluating `orthTraceMomentPoly n f` at `Sum.elim β l` recovers the Haar expectation
`𝔼_{Q ∈ O(n)}[(tr(D_β Q D_l Qᵀ))^f]`. -/
theorem aeval_orthTraceMomentPoly (n f : ℕ) (β l : Fin n → ℝ) :
    MvPolynomial.aeval (Sum.elim β l) (orthTraceMomentPoly n f) =
      orthHaarExpectation n
        (fun Q ↦ (Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) ^ f) := by
  simp_rw [trace_diagonal_mul_mul_diagonal_mul_transpose, ← Fintype.sum_prod_type',
    Finset.sum_pow_eq_sum_piAntidiag]
  rw [orthHaarExpectation_sum _ n _ (fun _ _ ↦ by fun_prop)]
  dsimp only [orthTraceMomentPoly]; rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, orthHaarExpectation_smul]
  have hsplit : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      (∏ p : Fin n × Fin n, (β p.1 * l p.2 * Q p.1 p.2 ^ 2) ^ k p) =
      ((∏ r : Fin n, β r ^ pairExp k (Sum.inl r)) *
        (∏ c : Fin n, l c ^ pairExp k (Sum.inr c))) *
        (∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k p)) := fun Q ↦ by
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, pairExp_apply_inl, pairExp_apply_inr]
    have hβ : (∏ p : Fin n × Fin n, β p.1 ^ k p) = ∏ r : Fin n, β r ^ ∑ c : Fin n, k (r, c) := by
      rw [Fintype.prod_prod_type]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Finset.prod_pow_eq_pow_sum]
    have hl : (∏ p : Fin n × Fin n, l p.2 ^ k p) = ∏ c : Fin n, l c ^ ∑ r : Fin n, k (r, c) := by
      rw [Fintype.prod_prod_type, Finset.prod_comm]; refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [← Finset.prod_pow_eq_pow_sum]
    rw [hβ, hl]
  simp_rw [hsplit, orthHaarExpectation_smul]
  have hfprod : (pairExp k).prod (fun x e ↦ Sum.elim β l x ^ e) =
      (∏ r : Fin n, β r ^ pairExp k (Sum.inl r)) *
        (∏ c : Fin n, l c ^ pairExp k (Sum.inr c)) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type]; simp
  rw [hfprod]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

private lemma multinomial_comp_equiv {α : Type*} [Fintype α] (e : α ≃ α) (k : α → ℕ) :
    Nat.multinomial Finset.univ (fun p ↦ k (e p)) = Nat.multinomial Finset.univ k := by
  classical
  have h1 := Nat.multinomial_spec (s := Finset.univ) (f := fun p ↦ k (e p))
  have h2 := Nat.multinomial_spec (s := Finset.univ) (f := k)
  rw [Fintype.prod_equiv e (fun p ↦ (k (e p)).factorial) (fun p ↦ (k p).factorial) (fun _ ↦ rfl),
    Fintype.sum_equiv e (fun p ↦ k (e p)) k (fun _ ↦ rfl)] at h1
  exact Nat.mul_left_cancel (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) (h1.trans h2.symm)

private lemma orthTraceMomentPoly_rename_sumCongr (n f : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename (Equiv.sumCongr σ τ) (orthTraceMomentPoly n f) =
      orthTraceMomentPoly n f := by
  dsimp only [orthTraceMomentPoly]; rw [map_sum]; let ep := Equiv.prodCongr σ τ
  refine Finset.sum_bij (fun k _ ↦ fun p ↦ k (ep.symm p))
    (fun k hk ↦ Finset.mem_piAntidiag.mpr ⟨(Fintype.sum_equiv ep.symm _ _ fun _ ↦ rfl).trans
      (Finset.mem_piAntidiag.mp hk).1, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ by ext p; simpa using congrFun h (ep p))
    (fun k' hk' ↦ ⟨fun p ↦ k' (ep p), Finset.mem_piAntidiag.mpr ⟨(Fintype.sum_equiv ep _ _
      fun _ ↦ rfl).trans (Finset.mem_piAntidiag.mp hk').1,
      fun _ _ ↦ Finset.mem_univ _⟩, by ext p; simp⟩) (fun k _ ↦ ?_)
  rw [MvPolynomial.rename_monomial]
  have hexp : (pairExp k).mapDomain (Equiv.sumCongr σ τ) = pairExp (fun p ↦ k (ep.symm p)) := by
    ext x; rcases x with r | c
    · conv_lhs =>
        rw [show (Sum.inl r : Fin n ⊕ Fin n) = Equiv.sumCongr σ τ (Sum.inl (σ.symm r)) by simp]
      rw [mapDomain_apply_inj (Equiv.sumCongr σ τ).injective, pairExp_apply_inl, pairExp_apply_inl]
      exact (Fintype.sum_equiv τ.symm (fun x ↦ k (σ.symm r, τ.symm x))
        (fun x ↦ k (σ.symm r, x)) fun _ ↦ rfl).symm
    · conv_lhs =>
        rw [show (Sum.inr c : Fin n ⊕ Fin n) = Equiv.sumCongr σ τ (Sum.inr (τ.symm c)) by simp]
      rw [mapDomain_apply_inj (Equiv.sumCongr σ τ).injective, pairExp_apply_inr, pairExp_apply_inr]
      exact (Fintype.sum_equiv σ.symm (fun x ↦ k (σ.symm x, τ.symm c))
        (fun x ↦ k (x, τ.symm c)) fun _ ↦ rfl).symm
  have hexp_q : orthHaarExpectation n (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k p)) =
      orthHaarExpectation n (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k (ep.symm p))) := by
    rw [← orthHaarExpectation_perm_rows n σ, ← orthHaarExpectation_perm_cols n τ]
    congr 1; ext Q; simp only [Matrix.submatrix_apply, id_eq]
    exact Fintype.prod_equiv ep
      (fun p ↦ Q (σ p.1) (τ p.2) ^ (2 * k p))
      (fun p ↦ Q p.1 p.2 ^ (2 * k (ep.symm p))) fun p ↦ by rw [ep.symm_apply_apply]; rfl
  rw [hexp, multinomial_comp_equiv ep.symm k, hexp_q]

private lemma orthTraceMomentPoly_coeff_eq_partWeight {n f : ℕ} {a b : Fin n →₀ ℕ}
    (ha : a.degree = f) (hb : b.degree = f) :
    (orthTraceMomentPoly n f).coeff (a.mapDomain Sum.inl + b.mapDomain Sum.inr) =
      (orthTraceMomentPoly n f).coeff
        ((TauCeti.partWeight (Fin n) (TauCeti.weightPartition a ha)).mapDomain Sum.inl +
          (TauCeti.partWeight (Fin n) (TauCeti.weightPartition b hb)).mapDomain Sum.inr) := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight a ha
  obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_mapDomain_eq_partWeight b hb
  rw [← hσ, ← hτ, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have hcomp_eq : (a.mapDomain (Sum.inl ∘ ⇑σ) + b.mapDomain (Sum.inr ∘ ⇑τ)) =
      (a.mapDomain Sum.inl + b.mapDomain Sum.inr).mapDomain (Equiv.sumCongr σ τ) := by
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
  rw [hcomp_eq]; conv_rhs => rw [← orthTraceMomentPoly_rename_sumCongr n f σ τ]
  exact (MvPolynomial.coeff_rename_mapDomain _ (Equiv.sumCongr σ τ).injective _ _).symm

/-- Coefficient `a_{μ;ν}` of `m_μ(β) m_ν(l)` in `𝔼_{Q ∈ O(n)}[(tr(D_β Q D_l Qᵀ))^f]`. -/
noncomputable def orthMomentPartitionCoeff (n f : ℕ) (μ ν : f.Partition) : ℝ :=
  (orthTraceMomentPoly n f).coeff
    ((TauCeti.partWeight (Fin n) μ).mapDomain Sum.inl +
      (TauCeti.partWeight (Fin n) ν).mapDomain Sum.inr)

theorem orthMomentPartitionCoeff_eq_coeff (n f : ℕ) (μ ν : f.Partition) :
    orthMomentPartitionCoeff n f μ ν =
      (orthTraceMomentPoly n f).coeff
        ((TauCeti.partWeight (Fin n) μ).mapDomain Sum.inl +
          (TauCeti.partWeight (Fin n) ν).mapDomain Sum.inr) := by rfl

theorem orthMomentPartitionCoeff_def (n f : ℕ) (μ ν : f.Partition) :
    orthMomentPartitionCoeff n f μ ν =
      ∑ k ∈ (Finset.univ : Finset (Fin n × Fin n)).piAntidiag f,
        if pairExp k =
            Finsupp.mapDomain Sum.inl (TauCeti.partWeight (Fin n) μ) +
              Finsupp.mapDomain Sum.inr (TauCeti.partWeight (Fin n) ν) then
          (Nat.multinomial Finset.univ k : ℝ) *
            orthHaarExpectation n (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k p))
        else 0 := by
  simp only [orthMomentPartitionCoeff, orthTraceMomentPoly, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]

/-- Symmetry `a_{μ;ν} = a_{ν;μ}` of the bivariate orthogonal moment coefficients. -/
theorem orthMomentPartitionCoeff_symm (n f : ℕ) (μ ν : f.Partition) :
    orthMomentPartitionCoeff n f μ ν = orthMomentPartitionCoeff n f ν μ := by
  rw [orthMomentPartitionCoeff_def, orthMomentPartitionCoeff_def]
  refine Finset.sum_bij (fun k _ ↦ fun p ↦ k (p.2, p.1))
    (fun k hk ↦ Finset.mem_piAntidiag.mpr ⟨(Fintype.sum_equiv (Equiv.prodComm _ _) _ _
      fun _ ↦ rfl).trans (Finset.mem_piAntidiag.mp hk).1, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ by ext ⟨r, c⟩; exact congrFun h (c, r))
    (fun k' hk' ↦ ⟨fun p ↦ k' (p.2, p.1), Finset.mem_piAntidiag.mpr ⟨(Fintype.sum_equiv
      (Equiv.prodComm _ _) _ _ fun _ ↦ rfl).trans (Finset.mem_piAntidiag.mp hk').1,
      fun _ _ ↦ Finset.mem_univ _⟩, by ext ⟨r, c⟩; rfl⟩) (fun k _ ↦ ?_)
  have hswap_exp : (pairExp (fun p ↦ k (p.2, p.1)) =
      (TauCeti.partWeight (Fin n) ν).mapDomain Sum.inl +
        (TauCeti.partWeight (Fin n) μ).mapDomain Sum.inr) ↔
      (pairExp k = (TauCeti.partWeight (Fin n) μ).mapDomain Sum.inl +
        (TauCeti.partWeight (Fin n) ν).mapDomain Sum.inr) := by
    simp only [Finsupp.ext_iff, Sum.forall, pairExp_apply_inl, pairExp_apply_inr,
      Finsupp.add_apply, mapDomain_inl_apply_inl, mapDomain_inr_apply_inr,
      mapDomain_inl_apply_inr, mapDomain_inr_apply_inl, add_zero, zero_add]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hexp_t : orthHaarExpectation n
        (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k (p.2, p.1))) =
      orthHaarExpectation n (fun Q ↦ ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k p)) := by
    rw [← orthHaarExpectation_transpose n]; congr 1; ext Q
    exact (Fintype.prod_equiv (Equiv.prodComm _ _) (fun p ↦ Q p.1 p.2 ^ (2 * k p))
      (fun p ↦ Qᵀ p.1 p.2 ^ (2 * k (p.2, p.1))) fun _ ↦ rfl).symm
  have hmult : Nat.multinomial Finset.univ (fun p : Fin n × Fin n ↦ k (p.2, p.1)) =
      Nat.multinomial Finset.univ k :=
    multinomial_comp_equiv (Equiv.prodComm (Fin n) (Fin n)) k
  split_ifs with h1 h2 h3
  · rw [hmult, hexp_t]
  · exact absurd (hswap_exp.mpr h1) h2
  · exact absurd (hswap_exp.mp h3) h1
  · rfl

private lemma coeff_rename_eq_zero_of_forall {σ τ R : Type*} [CommSemiring R] (f : σ → τ)
    (P : MvPolynomial σ R) (y : τ →₀ ℕ) (h : ∀ a : σ →₀ ℕ, a.mapDomain f = y → P.coeff a = 0) :
    (MvPolynomial.rename f P).coeff y = 0 := by
  classical
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
  exact ite_eq_right_iff.mpr fun ha ↦ h a ha

/-- **Bivariate monomial symmetric expansion of orthogonal trace moments**:
`𝔼_{Q ∈ O(n)}[(tr(D_β Q D_l Qᵀ))^f] = ∑_{μ, ν ⊢ f} a_{μ;ν} m_μ(β) m_ν(l)`. -/
theorem orthHaarExpectation_trace_pow_eq_sum_msymm (n f : ℕ) (β l : Fin n → ℝ) :
    orthHaarExpectation n
        (fun Q ↦ (Matrix.trace (Matrix.diagonal β * Q * Matrix.diagonal l * Qᵀ)) ^ f) =
      ∑ μ : f.Partition, ∑ ν : f.Partition, orthMomentPartitionCoeff n f μ ν *
        MvPolynomial.aeval β (MvPolynomial.msymm (Fin n) ℝ μ) *
        MvPolynomial.aeval l (MvPolynomial.msymm (Fin n) ℝ ν) := by
  rw [← aeval_orthTraceMomentPoly]
  have hpoly_eq : orthTraceMomentPoly n f =
      ∑ μ : f.Partition, ∑ ν : f.Partition, orthMomentPartitionCoeff n f μ ν •
        ((MvPolynomial.msymm (Fin n) ℝ μ).rename Sum.inl *
          (MvPolynomial.msymm (Fin n) ℝ ν).rename Sum.inr) := by
    ext d; rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
      smul_eq_mul]
    by_cases hd : ∃ (a b : Fin n →₀ ℕ), a.degree = f ∧ b.degree = f ∧
        a.mapDomain Sum.inl + b.mapDomain Sum.inr = d
    · obtain ⟨a, b, ha, hb, rfl⟩ := hd
      have hsplit_eq : ∀ (a' b' : Fin n →₀ ℕ), a'.mapDomain Sum.inl + b'.mapDomain Sum.inr =
          a.mapDomain Sum.inl + b.mapDomain Sum.inr ↔ a' = a ∧ b' = b := fun a' b' ↦ by
        simp only [Finsupp.ext_iff, Sum.forall, Finsupp.add_apply,
          mapDomain_inl_apply_inl, mapDomain_inr_apply_inr,
          mapDomain_inl_apply_inr, mapDomain_inr_apply_inl, add_zero, zero_add]
      have hprod_coeff : ∀ μ ν : f.Partition,
          ((MvPolynomial.msymm (Fin n) ℝ μ).rename Sum.inl *
            (MvPolynomial.msymm (Fin n) ℝ ν).rename Sum.inr).coeff
            (a.mapDomain Sum.inl + b.mapDomain Sum.inr) =
          (if TauCeti.weightPartition a ha = μ then 1 else 0) *
            (if TauCeti.weightPartition b hb = ν then 1 else 0) := fun μ ν ↦ by
        rw [MvPolynomial.coeff_mul]
        have h1 : ∀ x ∈ Finset.antidiagonal (a.mapDomain Sum.inl + b.mapDomain Sum.inr),
            ((MvPolynomial.msymm (Fin n) ℝ μ).rename Sum.inl).coeff x.1 *
              ((MvPolynomial.msymm (Fin n) ℝ ν).rename Sum.inr).coeff x.2 =
            if x = (a.mapDomain Sum.inl, b.mapDomain Sum.inr) then
              (if TauCeti.weightPartition a ha = μ then 1 else 0) *
                (if TauCeti.weightPartition b hb = ν then 1 else 0) else 0 := fun x hx ↦ by
          by_cases hxeq : x = (a.mapDomain Sum.inl, b.mapDomain Sum.inr)
          · subst hxeq; simp only [↓reduceIte]
            rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
              MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective,
              TauCeti.coeff_msymm (σ := Fin n) ℝ μ ha, TauCeti.coeff_msymm (σ := Fin n) ℝ ν hb]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxeq]
            by_cases h1s : ∃ a' : Fin n →₀ ℕ, a'.mapDomain Sum.inl = x.1
            · obtain ⟨a', ha'⟩ := h1s
              by_cases h2s : ∃ b' : Fin n →₀ ℕ, b'.mapDomain Sum.inr = x.2
              · obtain ⟨b', hb'⟩ := h2s
                have hsum := Finset.mem_antidiagonal.mp hx; rw [← ha', ← hb'] at hsum
                obtain ⟨rfl, rfl⟩ := (hsplit_eq a' b').mp hsum
                exact absurd (Prod.ext ha'.symm hb'.symm) hxeq
              · rw [coeff_rename_eq_zero_of_forall _ _ _ fun b' h ↦ absurd ⟨b', h⟩ h2s, mul_zero]
            · rw [coeff_rename_eq_zero_of_forall _ _ _ fun a' h ↦ absurd ⟨a', h⟩ h1s, zero_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']; simp [Finset.mem_antidiagonal]
      simp_rw [hprod_coeff]; rw [Finset.sum_eq_single (TauCeti.weightPartition a ha)]
      · rw [Finset.sum_eq_single (TauCeti.weightPartition b hb)]
        · simp only [↓reduceIte, mul_one]; exact orthTraceMomentPoly_coeff_eq_partWeight ha hb
        · intro ν _ hν; simp [Ne.symm hν]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [Ne.symm hμ]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · push Not at hd
      have h_lhs0 : (orthTraceMomentPoly n f).coeff d = 0 := by
        dsimp only [orthTraceMomentPoly]; rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [MvPolynomial.coeff_monomial]
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        obtain ⟨hr, hc⟩ := row_col_degree_eq hk; exact absurd h (hd _ _ hr hc)
      rw [h_lhs0]; refine (Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_).symm
      suffices ((MvPolynomial.msymm (Fin n) ℝ μ).rename Sum.inl *
          (MvPolynomial.msymm (Fin n) ℝ ν).rename Sum.inr).coeff d = 0 by simp [this]
      rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases h1 : ∃ a : Fin n →₀ ℕ, a.mapDomain Sum.inl = x.1 ∧ a.degree = f
      · obtain ⟨a, ha1, ha_deg⟩ := h1
        rw [coeff_rename_eq_zero_of_forall Sum.inr (MvPolynomial.msymm (Fin n) ℝ ν) x.2
          fun b hbx ↦ TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ ν fun hdeg ↦
            hd a b ha_deg hdeg (by rw [ha1, hbx]; exact Finset.mem_antidiagonal.mp hx), mul_zero]
      · rw [coeff_rename_eq_zero_of_forall Sum.inl (MvPolynomial.msymm (Fin n) ℝ μ) x.1
          fun a hax ↦ TauCeti.coeff_msymm_eq_zero_of_degree_ne (σ := Fin n) ℝ μ fun hdeg ↦
            h1 ⟨a, hax, hdeg⟩, zero_mul]
  rw [hpoly_eq, map_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, smul_eq_mul, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  have h1 : Sum.elim β l ∘ Sum.inl = β := rfl; have h2 : Sum.elim β l ∘ Sum.inr = l := rfl
  rw [h1, h2, mul_assoc]

private noncomputable def finEquivFin (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (Fin.castOrderIso (Fintype.card_fin n)).toEquiv

private lemma partWeight_indiscrete_apply {n f : ℕ} (r : Fin n) :
    TauCeti.partWeight (Fin n) (Nat.Partition.indiscrete f) r =
      if (finEquivFin n r).1 = 0 then f else 0 := by
  rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition]
  change ((Nat.Partition.indiscrete f).parts.sort (· ≥ ·)).getD (finEquivFin n r).1 0 = _
  cases f with
  | zero =>
    have hcard : (Nat.Partition.indiscrete 0).parts.card = 0 := by
      have := (Nat.Partition.indiscrete 0).card_parts_le; omega
    have hsort : (Nat.Partition.indiscrete 0).parts.sort (· ≥ ·) = [] :=
      List.length_eq_zero_iff.mp (by rw [Multiset.length_sort]; exact hcard)
    rw [hsort]; simp
  | succ m =>
    have hp : (Nat.Partition.indiscrete (m + 1)).parts = {m + 1} := rfl
    rw [hp, Multiset.sort_singleton]
    rcases eq_or_ne (finEquivFin n r).1 0 with hr0 | hr0 <;> simp [hr0]

private lemma pairExp_eq_indiscrete_row_iff {n f : ℕ} (hn : 0 < n) (k : Fin n × Fin n → ℕ)
    {ν : f.Partition} (hν : ν.parts.card ≤ n) :
    pairExp k = (TauCeti.partWeight (Fin n) (Nat.Partition.indiscrete f)).mapDomain Sum.inl +
        (TauCeti.partWeight (Fin n) ν).mapDomain Sum.inr ↔
      ∀ r c : Fin n,
        k (r, c) = if r = (finEquivFin n).symm ⟨0, hn⟩ then
          TauCeti.partWeight (Fin n) ν c else 0 := by
  let idx0 : Fin n := (finEquivFin n).symm ⟨0, hn⟩
  have h0_iff : ∀ r : Fin n, (finEquivFin n r).1 = 0 ↔ r = idx0 := fun r ↦
    ⟨fun h ↦ (finEquivFin n).injective (Fin.ext (h.trans (by simp [idx0]))),
      fun h ↦ by subst h; simp [idx0]⟩
  refine ⟨fun hpair r c ↦ ?_, fun hk ↦ ?_⟩
  · have hr_eq := DFunLike.congr_fun hpair (Sum.inl r)
    have hc_eq := DFunLike.congr_fun hpair (Sum.inr c)
    simp only [pairExp_apply_inl, pairExp_apply_inr, Finsupp.add_apply,
      mapDomain_inl_apply_inl, mapDomain_inr_apply_inr,
      mapDomain_inl_apply_inr, mapDomain_inr_apply_inl, add_zero, zero_add] at hr_eq hc_eq
    by_cases hr0 : r = idx0
    · subst hr0
      have h_other : ∀ r' : Fin n, r' ≠ idx0 → k (r', c) = 0 := fun r' hr' ↦ by
        have hr'_eq := DFunLike.congr_fun hpair (Sum.inl r')
        simp only [pairExp_apply_inl, Finsupp.add_apply, mapDomain_inl_apply_inl,
          mapDomain_inr_apply_inl, partWeight_indiscrete_apply, mt (h0_iff r').mp hr',
          ↓reduceIte, add_zero] at hr'_eq
        exact Finset.sum_eq_zero_iff.mp hr'_eq c (Finset.mem_univ c)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0),
        Finset.sum_eq_zero (fun r' hr' ↦ h_other r' (Finset.ne_of_mem_erase hr')),
        add_zero] at hc_eq
      simp only [idx0, ↓reduceIte, hc_eq]
    · simp only [partWeight_indiscrete_apply, mt (h0_iff r).mp hr0, ↓reduceIte] at hr_eq
      rw [Finset.sum_eq_zero_iff.mp hr_eq c (Finset.mem_univ c)]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hr0).symm
  · ext x; rcases x with r | c
    · simp only [pairExp_apply_inl, Finsupp.add_apply, mapDomain_inl_apply_inl,
        mapDomain_inr_apply_inl, hk, add_zero]
      rcases eq_or_ne r idx0 with rfl | hr
      · simp only [idx0, ↓reduceIte, partWeight_indiscrete_apply, (h0_iff idx0).mpr rfl]
        rw [← Finsupp.degree_eq_sum]
        exact TauCeti.degree_partWeight ν (by simp [hν])
      · simp only [idx0] at hr
        simp only [hr, ↓reduceIte, Finset.sum_const_zero, partWeight_indiscrete_apply,
          mt (h0_iff r).mp hr]
    · simp only [pairExp_apply_inr, Finsupp.add_apply, mapDomain_inr_apply_inr,
        mapDomain_inl_apply_inr, hk, zero_add]
      rw [Finset.sum_eq_single idx0]
      · simp only [idx0, ↓reduceIte]
      · intro r _ hr; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr
      · intro hm; exact absurd (Finset.mem_univ idx0) hm

/-- Top diagonal moment coefficient `a_{(f);(f)} = (2f - 1)!! / c_n`. -/
theorem orthMomentPartitionCoeff_top {n f : ℕ} (hn : 0 < n) :
    orthMomentPartitionCoeff n f (Nat.Partition.indiscrete f) (Nat.Partition.indiscrete f) =
      (Nat.doubleFactorial (2 * f - 1) : ℝ) / zonalCommonDenom n f := by
  rw [orthMomentPartitionCoeff_def]
  let idx0 : Fin n := (finEquivFin n).symm ⟨0, hn⟩
  have h0_iff : ∀ r : Fin n, (finEquivFin n r).1 = 0 ↔ r = idx0 := fun r ↦
    ⟨fun h ↦ (finEquivFin n).injective (Fin.ext (h.trans (by simp [idx0]))),
      fun h ↦ by subst h; simp [idx0]⟩
  let k0 : Fin n × Fin n → ℕ := Finsupp.single (idx0, idx0) f
  have hk0_spec : ∀ r c : Fin n,
      k0 (r, c) = if r = idx0 then
        TauCeti.partWeight (Fin n) (Nat.Partition.indiscrete f) c else 0 :=
    fun r c ↦ by
      simp only [k0, Finsupp.single_apply, Prod.mk.injEq, partWeight_indiscrete_apply]
      by_cases hr : r = idx0 <;> by_cases hc : c = idx0
      · subst hr hc; simp [(h0_iff idx0).mpr rfl]
      · subst hr; simp [Ne.symm hc, mt (h0_iff c).mp hc]
      · simp [hr, Ne.symm hr]
      · simp [hr, Ne.symm hr]
  have hcard1 : (Nat.Partition.indiscrete f).parts.card ≤ n := by
    cases f with
    | zero => have := (Nat.Partition.indiscrete 0).card_parts_le; omega
    | succ m =>
      have hp : (Nat.Partition.indiscrete (m + 1)).parts = {m + 1} := rfl
      rw [hp]; simp; omega
  rw [Finset.sum_eq_single k0]
  · rw [ite_eq_left_iff.mpr fun h ↦
      absurd ((pairExp_eq_indiscrete_row_iff hn k0 hcard1).mpr hk0_spec) h]
    have hprod : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
        (∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k0 p)) = Q idx0 idx0 ^ (2 * f) := fun Q ↦ by
      rw [Finset.prod_eq_single (idx0, idx0)]
      · simp [k0]
      · intro p _ hp; simp [k0, Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hmult_k0 : Nat.multinomial Finset.univ k0 = 1 := by
      have hs := Nat.multinomial_spec (s := Finset.univ) (f := k0)
      have hsum_k0 : ∑ i : Fin n × Fin n, k0 i = f := by simp [k0]
      have hprod_k0 : ∏ i : Fin n × Fin n, (k0 i).factorial = f.factorial := by
        rw [Finset.prod_eq_single (idx0, idx0)]
        · simp [k0]
        · intro p _ hp; simp [k0, Ne.symm hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_k0, hprod_k0] at hs
      exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos f) (hs.trans (mul_one _).symm)
    simp_rw [hprod]; rw [hmult_k0, Nat.cast_one, one_mul]
    have hswap : orthHaarExpectation n (fun Q ↦ Q idx0 idx0 ^ (2 * f)) =
        orthHaarExpectation n (fun Q ↦ Q ⟨0, hn⟩ ⟨0, hn⟩ ^ (2 * f)) := by
      rw [← orthHaarExpectation_perm_rows n (Equiv.swap idx0 ⟨0, hn⟩),
        ← orthHaarExpectation_perm_cols n (Equiv.swap idx0 ⟨0, hn⟩)]
      congr 1; ext Q; simp [Equiv.swap_apply_left]
    rw [hswap, orthHaarExpectation_entry_zero_zero_pow_two_mul hn f]
  · intro k _ hkne
    refine ite_eq_right_iff.mpr fun hpair ↦ False.elim (hkne (by
      ext ⟨r, c⟩; rw [(pairExp_eq_indiscrete_row_iff hn k hcard1).mp hpair r c, hk0_spec r c]))
  · intro hm
    exact absurd (Finset.mem_piAntidiag.mpr ⟨by simp [k0], fun _ _ ↦ Finset.mem_univ _⟩) hm

private lemma prod_range_getD_eq_prod_map (L : List ℕ) (φ : ℕ → ℝ) (hφ0 : φ 0 = 1) :
    ∀ {n : ℕ}, L.length ≤ n → (∏ j ∈ Finset.range n, φ (L.getD j 0)) = (L.map φ).prod := by
  induction L with
  | nil => intro n _; exact Finset.prod_eq_one fun j _ ↦ by simp [hφ0]
  | cons hd tl ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      rw [Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hn
      have h0 : (hd :: tl).getD 0 0 = hd := rfl
      have hs : ∀ j, (hd :: tl).getD (j + 1) 0 = tl.getD j 0 := fun _ ↦ rfl
      simp_rw [h0, hs]
      rw [ih hn]

/-- **General top-row orthogonal moment evaluation**: for `f ≤ n` and any `g ⊢ f`,
`c_n * a_{(f); g} = f! * ∏_{p ∈ g} ((2p - 1)!! / p!)`. -/
theorem zonalCommonDenom_mul_orthMomentPartitionCoeff_indiscrete {n f : ℕ} (hfn : f ≤ n)
    (g : f.Partition) :
    zonalCommonDenom n f * orthMomentPartitionCoeff n f (Nat.Partition.indiscrete f) g =
      (f.factorial : ℝ) *
        (g.parts.map fun p : ℕ ↦
          (Nat.doubleFactorial (2 * p - 1) : ℝ) / (p.factorial : ℝ)).prod := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have hsub : Subsingleton (0 : ℕ).Partition := inferInstance
    rw [Subsingleton.elim g (bottomPartition 0), bottomPartition_parts,
      orthMomentPartitionCoeff_def]
    simp only [Multiset.replicate_zero, Multiset.map_zero, Multiset.prod_zero, mul_one,
      Finset.piAntidiag_zero, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
      zonalCommonDenom_zero, one_mul]
    have hmult0 : Nat.multinomial (Finset.univ : Finset (Fin n × Fin n)) 0 = 1 := by
      simpa using Nat.multinomial_spec (s := (Finset.univ : Finset (Fin n × Fin n))) (f := 0)
    have hpair0 : pairExp (0 : Fin n × Fin n → ℕ) =
        (TauCeti.partWeight (Fin n) (Nat.Partition.indiscrete 0)).mapDomain Sum.inl +
          (TauCeti.partWeight (Fin n) (bottomPartition 0)).mapDomain Sum.inr := by
      ext x; rcases x with r | c
      · simp [pairExp_apply_inl]
      · simp [pairExp_apply_inr]
    simp [hmult0, hpair0]
  · have hn : 0 < n := by omega
    have hcard_g : g.parts.card ≤ n := le_trans g.card_parts_le hfn
    rw [orthMomentPartitionCoeff_def]
    let idx0 : Fin n := (finEquivFin n).symm ⟨0, hn⟩
    let α : Fin n → ℕ := fun c ↦ TauCeti.partWeight (Fin n) g c
    let k0 : Fin n × Fin n → ℕ := fun p ↦ if p.1 = idx0 then α p.2 else 0
    have hk0_spec : ∀ r c : Fin n,
        k0 (r, c) = if r = idx0 then TauCeti.partWeight (Fin n) g c else 0 := fun _ _ ↦ rfl
    have hα_sum : ∑ c : Fin n, α c = f := by
      dsimp only [α]; rw [← Finsupp.degree_eq_sum]
      exact TauCeti.degree_partWeight g (by simpa using hcard_g)
    have hk0_mem : k0 ∈ Finset.piAntidiag Finset.univ f :=
      Finset.mem_piAntidiag.mpr ⟨by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single idx0]
        · simpa [k0] using hα_sum
        · intro r _ hr; exact Finset.sum_eq_zero fun c _ ↦ by dsimp only [k0]; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ idx0) hm,
        fun _ _ ↦ Finset.mem_univ _⟩
    rw [Finset.sum_eq_single k0]
    · rw [ite_eq_left_iff.mpr fun h ↦
          absurd ((pairExp_eq_indiscrete_row_iff hn k0 hcard_g).mpr hk0_spec) h]
      have hprod_q : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦
          ∏ p : Fin n × Fin n, Q p.1 p.2 ^ (2 * k0 p)) =
          fun Q ↦ ∏ c : Fin n, Q idx0 c ^ (2 * α c) := by
        ext Q; rw [Fintype.prod_prod_type, Finset.prod_eq_single idx0]
        · simp [k0]
        · intro r _ hr; exact Finset.prod_eq_one fun c _ ↦ by dsimp only [k0]; simp [hr]
        · intro hm; exact absurd (Finset.mem_univ idx0) hm
      have hswap_q : orthHaarExpectation n (fun Q ↦ ∏ c : Fin n, Q idx0 c ^ (2 * α c)) =
          orthHaarExpectation n (fun Q ↦ ∏ c : Fin n, Q ⟨0, hn⟩ c ^ (2 * α c)) := by
        rw [← orthHaarExpectation_perm_rows n (Equiv.swap idx0 ⟨0, hn⟩)]
        congr 1; ext Q; refine Finset.prod_congr rfl fun c _ ↦ ?_
        simp [Matrix.submatrix_apply, Equiv.swap_apply_left]
      have hmult_eq : (∏ c : Fin n, ((α c).factorial : ℝ)) *
          (Nat.multinomial Finset.univ k0 : ℝ) = (f.factorial : ℝ) := by
        have hspec := Nat.multinomial_spec (s := Finset.univ) (f := k0)
        rw [(Finset.mem_piAntidiag.mp hk0_mem).1] at hspec
        have hpf : ∏ p : Fin n × Fin n, (k0 p).factorial = ∏ c : Fin n, (α c).factorial := by
          rw [Fintype.prod_prod_type, Finset.prod_eq_single idx0]
          · simp [k0]
          · intro r _ hr; exact Finset.prod_eq_one fun c _ ↦ by dsimp only [k0]; simp [hr]
          · intro hm; exact absurd (Finset.mem_univ idx0) hm
        rw [hpf] at hspec
        exact_mod_cast hspec
      have hpf_ne : (∏ c : Fin n, ((α c).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      let φ : ℕ → ℝ := fun p ↦ (Nat.doubleFactorial (2 * p - 1) : ℝ) / (p.factorial : ℝ)
      have hφ0 : φ 0 = 1 := by
        dsimp only [φ]
        have hdf0 : Nat.doubleFactorial (2 * 0 - 1) = 1 := by decide
        rw [hdf0, Nat.factorial_zero]; norm_num
      have hprod_φ : (∏ c : Fin n, φ (α c)) = (g.parts.map φ).prod := by
        let L : List ℕ := g.parts.sort (· ≥ ·)
        have hL_coe : (L : Multiset ℕ) = g.parts := Multiset.sort_eq _ _
        have hL_len : L.length ≤ n := by rw [Multiset.length_sort]; exact hcard_g
        have hα_L : ∀ c : Fin n, α c = L.getD (finEquivFin n c).1 0 := fun c ↦ by
          dsimp only [α, L]
          rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition]
          rfl
        have heq1 : (∏ c : Fin n, φ (α c)) = ∏ i : Fin n, φ (L.getD i.1 0) :=
          Fintype.prod_equiv (finEquivFin n) (fun c ↦ φ (α c))
            (fun i ↦ φ (L.getD i.1 0)) fun c ↦ by rw [hα_L]
        rw [heq1, Fin.prod_univ_eq_prod_range (fun k ↦ φ (L.getD k 0)) n,
          prod_range_getD_eq_prod_map L φ hφ0 hL_len, ← hL_coe, Multiset.map_coe, Multiset.prod_coe]
      rw [hprod_q, hswap_q, orthHaarExpectation_prod_entry_zero_pow_two_mul hfn hn α hα_sum]
      have hden_ne := zonalCommonDenom_ne_zero hn f
      have hmult_div : (Nat.multinomial Finset.univ k0 : ℝ) =
          (f.factorial : ℝ) / ∏ c : Fin n, ((α c).factorial : ℝ) :=
        (eq_div_iff hpf_ne).mpr (mul_comm (Nat.multinomial Finset.univ k0 : ℝ) _ ▸ hmult_eq)
      calc zonalCommonDenom n f * ((Nat.multinomial Finset.univ k0 : ℝ) *
            ((∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ)) / zonalCommonDenom n f))
          = (Nat.multinomial Finset.univ k0 : ℝ) *
              ∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ) := by
              field_simp [hden_ne]
        _ = ((f.factorial : ℝ) / ∏ c : Fin n, ((α c).factorial : ℝ)) *
              ∏ c : Fin n, (Nat.doubleFactorial (2 * α c - 1) : ℝ) := by
              rw [hmult_div]
        _ = (f.factorial : ℝ) * ∏ c : Fin n, φ (α c) := by
              dsimp only [φ]; rw [Finset.prod_div_distrib]; field_simp [hpf_ne]
        _ = (f.factorial : ℝ) * (g.parts.map φ).prod := by rw [hprod_φ]
    · intro k _ hkne
      refine ite_eq_right_iff.mpr fun hpair ↦ False.elim (hkne (by
        ext ⟨r, c⟩; rw [(pairExp_eq_indiscrete_row_iff hn k hcard_g).mp hpair r c, hk0_spec r c]))
    · intro hm; exact absurd hk0_mem hm

/-- Top-bottom moment coefficient `a_{(f);(1^f)} = f! / c_n`. -/
theorem orthMomentPartitionCoeff_top_bottom {n f : ℕ} (hfn : f ≤ n) :
    orthMomentPartitionCoeff n f (Nat.Partition.indiscrete f) (bottomPartition f) =
      (f.factorial : ℝ) / zonalCommonDenom n f := by
  have hden_ne : zonalCommonDenom n f ≠ 0 := by
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · exact zonalCommonDenom_ne_zero (by omega) f
  have hmain := zonalCommonDenom_mul_orthMomentPartitionCoeff_indiscrete hfn (bottomPartition f)
  have hdf1 : Nat.doubleFactorial (2 * 1 - 1) = 1 := by decide
  rw [bottomPartition_parts, Multiset.map_replicate, hdf1, Nat.factorial_one, Nat.cast_one,
    div_one, Multiset.prod_replicate, one_pow, mul_one] at hmain
  exact (eq_div_iff hden_ne).mpr
    (mul_comm (orthMomentPartitionCoeff n f (Nat.Partition.indiscrete f) (bottomPartition f))
      (zonalCommonDenom n f) ▸ hmain)

/-- Bottom-top moment coefficient `a_{(1^f);(f)} = f! / c_n`. -/
theorem orthMomentPartitionCoeff_bottom_top {n f : ℕ} (hfn : f ≤ n) :
    orthMomentPartitionCoeff n f (bottomPartition f) (Nat.Partition.indiscrete f) =
      (f.factorial : ℝ) / zonalCommonDenom n f := by
  rw [orthMomentPartitionCoeff_symm, orthMomentPartitionCoeff_top_bottom hfn]

end TraceMomentExpansion

end Papers.arxiv_2410_13558
