module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09378.FeketeLagrangeBounds

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Normalized and Normalized Concatenated Segmental Fekete Problems

Formalizes the non-normalized concatenated Fekete determinant formula and uniqueness theorem, the
normalized concatenated determinant formula `\det V^{\mathfrak{M}}(\mathcal{S})`, the
endpoint-collapse theorem (`3 ≤ r`), and the `r = 2` counterexample showing `3 ≤ r` is sharp, from
Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem in segmental polynomial interpolation*
(`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.det_vandermondeSegment_monomial_concatSupports`,
  `Papers.arxiv_2403_09378.abs_det_vandermondeSegment_concatSupports_le`,
  `Papers.arxiv_2403_09378.abs_det_vandermondeSegment_concatSupports_eq_iff`: exact determinant
  formula and uniqueness of the Gauss–Lobatto–Legendre (GLL) solution to the non-normalized
  concatenated Fekete problem.
* `Papers.arxiv_2403_09378.det_vandermondeSupport_monomial_concatSupports`: product formula
  `\frac{1}{r!} \prod_{i + 1 < j} (\xi_j - \xi_i)` for all monotone endpoint tuples in `[-1, 1]`.
* `Papers.arxiv_2403_09378.concatSupports_fekete_endpoints_collapse`: endpoint-collapse theorem
  (`\xi_0 = \xi_1 = -1` and `\xi_{r-1} = \xi_r = 1` for `3 ≤ r`).
* `Papers.arxiv_2403_09378.extremashrinking_counterexample_r_eq_two`: counterexample at `r = 2`
  showing neither extremal segment need collapse when `r = 2`.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Non-normalized concatenated Fekete theorem (`\eqref{eq:detVdmsegments}`, `main.tex:541-581`):
  `det_vandermondeSegment_monomial_concatSupports`, `abs_det_vandermondeSegment_concatSupports_le`,
  `abs_det_vandermondeSegment_concatSupports_eq_iff`.
* Normalized concatenated Fekete endpoint collapse (`\eqref{eq:detaveraged}`, repaired to `3 ≤ r`)
  and `r = 2` counterexample (`main.tex:603-641`): `det_vandermondeSupport_monomial_concatSupports`,
  `concatSupports_fekete_endpoints_collapse`, `extremashrinking_counterexample_r_eq_two`.

## Formalization Notes

The endpoint-collapse statement (`\label{prop:extremashrinking}`, `main.tex:630-632`) claims that
any normalized concatenated Fekete maximizer satisfies `\xi_1 = \xi_2 = -1` and
`\xi_r = \xi_{r+1} = 1` without assuming `r ≥ 3`. At `r = 2`,
`\det V^{\mathfrak{M}}(\mathcal{S}) = (\xi_3 - \xi_1)/2` is uniquely maximized in `|\det|` by
`\xi_1 = -1`, `\xi_3 = 1` independently of `\xi_2 \in [-1, 1]`, so `\xi = (-1, 0, 1)` is a
maximizer with neither extremal segment degenerating to a node
(`extremashrinking_counterexample_r_eq_two`). Repair requires `3 ≤ r`
(`concatSupports_fekete_endpoints_collapse`).
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-! ### 1. Non-Normalized Fekete Problem for Concatenated Segments -/

private lemma integral_pow_eq (a b : ℝ) (k : ℕ) :
    ∫ x in a..b, (Polynomial.X ^ k : ℝ[X]).eval x =
      (b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1) := by
  simp_rw [Polynomial.eval_pow, Polynomial.eval_X, integral_pow]

private def diffBidiag (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i : ℕ) = (j : ℕ) + 1 then -1
    else 0

private lemma det_diffBidiag (r : ℕ) : (diffBidiag r).det = 1 := by
  have htri : (diffBidiag r).IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have h1 : i ≠ j := ne_of_lt hij
    have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp [diffBidiag, h1, h2]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [diffBidiag]

private lemma diffBidiag_mul_vandermonde_zero_zero (r : ℕ) (ξ : Fin (r + 1) → ℝ) :
    (diffBidiag r * Matrix.vandermonde ξ) 0 0 = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [diffBidiag, Matrix.vandermonde_apply]
  · intro k _ hk
    have hk0 : (0 : Fin (r + 1)) ≠ k := hk.symm
    simp [diffBidiag, hk0]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

private lemma diffBidiag_mul_vandermonde_succ_zero (r : ℕ) (ξ : Fin (r + 1) → ℝ) (i : Fin r) :
    (diffBidiag r * Matrix.vandermonde ξ) i.succ 0 = 0 := by
  rw [Matrix.mul_apply]
  have hcast_ne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hsum :
      (∑ k : Fin (r + 1), diffBidiag r i.succ k * Matrix.vandermonde ξ k 0) =
        diffBidiag r i.succ i.succ * Matrix.vandermonde ξ i.succ 0 +
          diffBidiag r i.succ i.castSucc * Matrix.vandermonde ξ i.castSucc 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hcast_ne, Finset.mem_univ _⟩)]
    have hrest :
        ∑ k ∈ (Finset.univ.erase i.succ).erase i.castSucc,
          diffBidiag r i.succ k * Matrix.vandermonde ξ k 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := Finset.mem_erase.mp hk
      have hk2 := Finset.mem_erase.mp hk1.2
      have hne1 : i.succ ≠ k := hk2.1.symm
      have hne2 : (i.succ : ℕ) ≠ (k : ℕ) + 1 := by
        intro heq
        apply hk1.1
        ext
        simp only [Fin.val_castSucc, Fin.val_succ] at heq ⊢
        omega
      simp only [diffBidiag, Matrix.of_apply, hne1, ↓reduceIte]
      split_ifs with h
      · exact False.elim (hne2 (by omega))
      · ring
    rw [hrest, add_zero]
  rw [hsum]
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  simp [diffBidiag, Matrix.vandermonde_apply, hne]

private lemma diffBidiag_mul_vandermonde_succ_succ (r : ℕ) (ξ : Fin (r + 1) → ℝ)
    (i j : Fin r) :
    (diffBidiag r * Matrix.vandermonde ξ) i.succ j.succ =
      ξ i.succ ^ (j.1 + 1) - ξ i.castSucc ^ (j.1 + 1) := by
  rw [Matrix.mul_apply]
  have hcast_ne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have hsum :
      (∑ k : Fin (r + 1), diffBidiag r i.succ k * Matrix.vandermonde ξ k j.succ) =
        diffBidiag r i.succ i.succ * Matrix.vandermonde ξ i.succ j.succ +
          diffBidiag r i.succ i.castSucc * Matrix.vandermonde ξ i.castSucc j.succ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hcast_ne, Finset.mem_univ _⟩)]
    have hrest :
        ∑ k ∈ (Finset.univ.erase i.succ).erase i.castSucc,
          diffBidiag r i.succ k * Matrix.vandermonde ξ k j.succ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 := Finset.mem_erase.mp hk
      have hk2 := Finset.mem_erase.mp hk1.2
      have hne1 : i.succ ≠ k := hk2.1.symm
      have hne2 : (i.succ : ℕ) ≠ (k : ℕ) + 1 := by
        intro heq
        apply hk1.1
        ext
        simp only [Fin.val_castSucc, Fin.val_succ] at heq ⊢
        omega
      simp only [diffBidiag, Matrix.of_apply, hne1, ↓reduceIte]
      split_ifs with h
      · exact False.elim (hne2 (by omega))
      · ring
    rw [hrest, add_zero]
  rw [hsum]
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have hd1 : diffBidiag r i.succ i.succ = 1 := by simp [diffBidiag]
  have hd2 : diffBidiag r i.succ i.castSucc = -1 := by
    simp [diffBidiag, hne]
  rw [hd1, hd2]
  simp only [Matrix.vandermonde_apply, Fin.val_succ]
  ring

private lemma det_diffMatrix_eq_vandermonde (r : ℕ) (ξ : Fin (r + 1) → ℝ) :
    (Matrix.of fun i j : Fin r ↦ ξ i.succ ^ (j.1 + 1) - ξ i.castSucc ^ (j.1 + 1)).det =
      (Matrix.vandermonde ξ).det := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := diffBidiag r * Matrix.vandermonde ξ
  have hdetM : M.det = (Matrix.vandermonde ξ).det := by
    dsimp [M]
    rw [Matrix.det_mul, det_diffBidiag, one_mul]
  have h00 : M 0 0 = 1 := diffBidiag_mul_vandermonde_zero_zero r ξ
  have hrest :
      ∑ i : Fin r,
        (-1 : ℝ) ^ ((i.succ : ℕ)) * M i.succ 0 *
          (M.submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : M i.succ 0 = 0 := diffBidiag_mul_vandermonde_succ_zero r ξ i
    rw [hi0, mul_zero, zero_mul]
  have hsub :
      M.submatrix Fin.succ Fin.succ =
        Matrix.of fun i j : Fin r ↦ ξ i.succ ^ (j.1 + 1) - ξ i.castSucc ^ (j.1 + 1) := by
    ext i j
    exact diffBidiag_mul_vandermonde_succ_succ r ξ i j
  rw [← hdetM, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, h00,
    Fin.val_zero, pow_zero, one_mul, one_mul, hrest, add_zero, hsub]

/-- Exact product formula for the non-normalized concatenated Vandermonde determinant:
`\det \widehat{V}^{\mathfrak{M}}(\mathcal{S}) = \frac{1}{r!} \prod_{i < j} (\xi_j - \xi_i)`. -/
theorem det_vandermondeSegment_monomial_concatSupports {r : ℕ} (hr : 1 ≤ r)
    (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (vandermondeSegment (monomialBasis hr) (concatSupports ξ hmem hmono)).det =
      ((r.factorial : ℝ))⁻¹ * (Matrix.vandermonde ξ).det := by
  let W : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j : Fin r ↦ ξ i.succ ^ (j.1 + 1) - ξ i.castSucc ^ (j.1 + 1)
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j : Fin r ↦ ((j.1 : ℝ) + 1)⁻¹
  have hfac : vandermondeSegment (monomialBasis hr) (concatSupports ξ hmem hmono) = W * D := by
    ext i j
    rw [vandermondeSegment_apply, monomialBasis_coe_apply, concatSupports_left,
      concatSupports_right, integral_pow_eq, Matrix.mul_diagonal]
    simp [W, div_eq_mul_inv]
  have hdetD : D.det = ((r.factorial : ℝ))⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_inv_distrib]
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((j : ℝ) + 1)) r]
    have hfac_prod : ∀ n : ℕ, (∏ j ∈ Finset.range n, ((j : ℝ) + 1)) = (n.factorial : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
    rw [hfac_prod r]
  rw [hfac, Matrix.det_mul, det_diffMatrix_eq_vandermonde, hdetD, mul_comm]

/-- Non-normalized concatenated Fekete bound: for `1 ≤ r` and any monotone `(r + 1)`-tuple `\xi`
in `[-1, 1]`, `|\det \widehat{V}^B(\mathcal{S})|` is bounded above by the GLL configuration. -/
theorem abs_det_vandermondeSegment_concatSupports_le {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    |(vandermondeSegment B (concatSupports ξ hmem hmono)).det| ≤
      |(vandermondeSegment B (concatSupports (Quadrature.gaussLobattoNodes r)
        (Quadrature.gaussLobattoNodes_mem_Icc r)
        (Quadrature.strictMono_gaussLobattoNodes hr).monotone)).det| := by
  rw [← abs_det_vandermondeSegment_le_iff_of_basis (monomialBasis hr) B]
  rw [det_vandermondeSegment_monomial_concatSupports hr ξ hmem hmono,
    det_vandermondeSegment_monomial_concatSupports hr (Quadrature.gaussLobattoNodes r)
      (Quadrature.gaussLobattoNodes_mem_Icc r)
      (Quadrature.strictMono_gaussLobattoNodes hr).monotone]
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left
    (Quadrature.abs_det_vandermonde_le_gaussLobattoNodes hr hmem) (abs_nonneg _)

/-- Uniqueness of the non-normalized concatenated Fekete maximizer: for `1 ≤ r` and monotone
`\xi : \mathrm{Fin}(r + 1) \to [-1, 1]`, equality holds if and only if `\xi` equals the
`(r + 1)`-point GLL nodes. -/
theorem abs_det_vandermondeSegment_concatSupports_eq_iff {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    |(vandermondeSegment B (concatSupports ξ hmem hmono)).det| =
        |(vandermondeSegment B (concatSupports (Quadrature.gaussLobattoNodes r)
          (Quadrature.gaussLobattoNodes_mem_Icc r)
          (Quadrature.strictMono_gaussLobattoNodes hr).monotone)).det| ↔
      ξ = Quadrature.gaussLobattoNodes r := by
  let gll := Quadrature.gaussLobattoNodes r
  have hgll_mem : ∀ i, gll i ∈ Set.Icc (-1 : ℝ) 1 := Quadrature.gaussLobattoNodes_mem_Icc r
  have hgll_mono : Monotone gll := (Quadrature.strictMono_gaussLobattoNodes hr).monotone
  have hBpos : 0 < |((monomialBasis hr).toMatrix B).det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp ((monomialBasis hr).isUnit_det B))
  have hfacpos : 0 < |((r.factorial : ℝ))⁻¹| := by positivity
  rw [vandermondeSegment_basis_change (monomialBasis hr) B (concatSupports ξ hmem hmono),
    vandermondeSegment_basis_change (monomialBasis hr) B (concatSupports gll hgll_mem hgll_mono),
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, mul_left_inj' hBpos.ne',
    det_vandermondeSegment_monomial_concatSupports hr ξ hmem hmono,
    det_vandermondeSegment_monomial_concatSupports hr gll hgll_mem hgll_mono,
    abs_mul, abs_mul, mul_right_inj' hfacpos.ne']
  constructor
  · intro heq
    have hgll_det_ne : (Matrix.vandermonde gll).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      exact Quadrature.injective_gaussLobattoNodes r
    have hdet_ne : (Matrix.vandermonde ξ).det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at heq
      exact (abs_pos.mpr hgll_det_ne).ne' heq.symm
    have hinj : Function.Injective ξ := Matrix.det_vandermonde_ne_zero_iff.mp hdet_ne
    have hsm : StrictMono ξ := hmono.strictMono_of_injective hinj
    exact (Quadrature.abs_det_vandermonde_eq_gaussLobattoNodes_iff_of_strictMono hr hsm hmem).mp
      heq
  · rintro rfl
    rfl

/-! ### 2. Normalized Fekete Problem for Concatenated Segments -/

private lemma det_vandermondeSupport_monomial_concatSupports_of_strictMono {r : ℕ} (hr : 1 ≤ r)
    (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hstrict : StrictMono ξ) :
    (vandermondeSupport (monomialBasis hr) (concatSupports ξ hmem hstrict.monotone)).det =
      ((r.factorial : ℝ))⁻¹ *
        ∏ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1),
          (ξ p.2 - ξ p.1) := by
  let S := concatSupports ξ hmem hstrict.monotone
  have hseg : IsPureSegmental S := (isRegular_concatSupports_of_strictMono hmem hstrict).1
  have hseg_i : ∀ i, (S i).IsSegment := (isPureSegmental_iff S).mp hseg
  have hinv_diag : (Matrix.diagonal fun i : Fin r ↦ (S i).length)⁻¹ =
      Matrix.diagonal fun i : Fin r ↦ ((S i).length)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) using 2
    ext i
    exact inv_mul_cancel₀ (((S i).isSegment_iff_length_pos).mp (hseg_i i)).ne'
  rw [vandermondeSupport_eq_inv_diagonal_mul_vandermondeSegment (monomialBasis hr) hseg,
    Matrix.det_mul, hinv_diag, Matrix.det_diagonal, Finset.prod_inv_distrib,
    det_vandermondeSegment_monomial_concatSupports hr ξ hmem hstrict.monotone,
    Matrix.det_vandermonde]
  have hlen : (∏ i : Fin r, (S i).length) = ∏ i : Fin r, (ξ i.succ - ξ i.castSucc) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [S]
  have hlen_pos : 0 < ∏ i : Fin r, (ξ i.succ - ξ i.castSucc) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hstrict i.castSucc_lt_succ)
  rw [hlen]
  let P_all : Finset (Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1 < p.2)
  let P_adj : Finset (Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 = p.2.1)
  let P_far : Finset (Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1)
  have hprod_all :
      (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (ξ j - ξ i)) =
        ∏ p ∈ P_all, (ξ p.2 - ξ p.1) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun (p : Σ i : Fin (r + 1), Fin (r + 1)) _ ↦ (p.1, p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        simp [P_all, hp])
      (fun a _ b _ hab ↦ by
        rcases a with ⟨a1, a2⟩
        rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        rfl)
      (fun p hp ↦ by
        simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)
      (fun p _ ↦ rfl)
  have hprod_adj :
      (∏ i : Fin r, (ξ i.succ - ξ i.castSucc)) = ∏ p ∈ P_adj, (ξ p.2 - ξ p.1) := by
    refine Finset.prod_bij (fun i _ ↦ (i.castSucc, i.succ))
      (fun i _ ↦ by simp [P_adj])
      (fun a _ b _ hab ↦ by
        have h1 : a.castSucc = b.castSucc := (Prod.mk.injEq _ _ _ _).mp hab |>.1
        exact Fin.castSucc_injective r h1)
      (fun p hp ↦ by
        simp only [P_adj, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hi : p.1.1 < r := by omega
        refine ⟨⟨p.1.1, hi⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [hp])
      (fun i _ ↦ rfl)
  have hdisj : Disjoint P_adj P_far := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P_adj, P_far, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  have hunion : P_adj ∪ P_far = P_all := by
    ext p
    simp only [Finset.mem_union, P_adj, P_far, P_all, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.lt_def]
    omega
  rw [hprod_all, hprod_adj, ← hunion, Finset.prod_union hdisj]
  have hpos_adj : 0 < ∏ p ∈ P_adj, (ξ p.2 - ξ p.1) := by
    rw [← hprod_adj]
    exact hlen_pos
  change (∏ p ∈ P_adj, (ξ p.2 - ξ p.1))⁻¹ *
      (((r.factorial : ℝ))⁻¹ * ((∏ p ∈ P_adj, (ξ p.2 - ξ p.1)) * ∏ p ∈ P_far, (ξ p.2 - ξ p.1))) =
    ((r.factorial : ℝ))⁻¹ * ∏ p ∈ P_far, (ξ p.2 - ξ p.1)
  field_simp [hpos_adj.ne']

/-- Exact product formula for the normalized concatenated Vandermonde determinant
`\eqref{eq:detaveraged}`:
`\det V^{\mathfrak{M}}(\mathcal{S}) = \frac{1}{r!} \prod_{i + 1 < j} (\xi_j - \xi_i)`, holding for
all monotone tuples `\xi` in `[-1, 1]` including collapsed endpoint segments. -/
theorem det_vandermondeSupport_monomial_concatSupports {r : ℕ} (hr : 1 ≤ r)
    (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (vandermondeSupport (monomialBasis hr) (concatSupports ξ hmem hmono)).det =
      ((r.factorial : ℝ))⁻¹ *
        ∏ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1),
          (ξ p.2 - ξ p.1) := by
  let w : Fin (r + 1) → ℝ := equidistantNodes (r + 1)
  have hw_mem : ∀ i, w i ∈ Set.Icc (-1 : ℝ) 1 := equidistantNodes_mem_Icc (r + 1)
  have hw_strict : StrictMono w := strictMono_equidistantNodes (r + 1)
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith
  let ξn : ℕ → Fin (r + 1) → ℝ := fun n i ↦ (1 - t n) * ξ i + t n * w i
  have hξn_mem : ∀ n i, ξn n i ∈ Set.Icc (-1 : ℝ) 1 := fun n i ↦ by
    have ht0 : 0 ≤ t n := (ht_pos n).le
    have ht1 : 0 ≤ 1 - t n := sub_nonneg.mpr (ht_lt n).le
    have hxi := hmem i
    have hwi := hw_mem i
    exact ⟨by nlinarith [hxi.1, hwi.1], by nlinarith [hxi.2, hwi.2]⟩
  have hξn_strict : ∀ n, StrictMono (ξn n) := fun n i j hij ↦ by
    have ht0 : 0 ≤ 1 - t n := sub_nonneg.mpr (ht_lt n).le
    have h1 : (1 - t n) * ξ i ≤ (1 - t n) * ξ j :=
      mul_le_mul_of_nonneg_left (hmono hij.le) ht0
    have h2 : t n * w i < t n * w j := mul_lt_mul_of_pos_left (hw_strict hij) (ht_pos n)
    dsimp [ξn]
    linarith
  have ht_tend : Filter.Tendsto t Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hξn_tend : ∀ i, Filter.Tendsto (fun n ↦ ξn n i) Filter.atTop (nhds (ξ i)) := fun i ↦ by
    have h1 : Filter.Tendsto (fun n ↦ (1 - t n) * ξ i + t n * w i) Filter.atTop
        (nhds ((1 - 0) * ξ i + 0 * w i)) :=
      ((tendsto_const_nhds.sub ht_tend).mul_const _).add (ht_tend.mul_const _)
    simpa using h1
  have hleft : ∀ i : Fin r,
      Filter.Tendsto (fun n ↦ (concatSupports (ξn n) (hξn_mem n) (hξn_strict n).monotone i).left)
        Filter.atTop (nhds ((concatSupports ξ hmem hmono i).left)) := fun i ↦ by
    simpa using hξn_tend i.castSucc
  have hright : ∀ i : Fin r,
      Filter.Tendsto (fun n ↦ (concatSupports (ξn n) (hξn_mem n) (hξn_strict n).monotone i).right)
        Filter.atTop (nhds ((concatSupports ξ hmem hmono i).right)) := fun i ↦ by
    simpa using hξn_tend i.succ
  have hdet_lhs :
      Filter.Tendsto
        (fun n ↦ (vandermondeSupport (monomialBasis hr)
          (concatSupports (ξn n) (hξn_mem n) (hξn_strict n).monotone)).det)
        Filter.atTop
        (nhds (vandermondeSupport (monomialBasis hr) (concatSupports ξ hmem hmono)).det) :=
    (continuous_id.matrix_det.tendsto _).comp
      (tendsto_vandermondeSupport (monomialBasis hr) hleft hright)
  have hdet_rhs :
      Filter.Tendsto
        (fun n ↦ ((r.factorial : ℝ))⁻¹ *
          ∏ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1),
            (ξn n p.2 - ξn n p.1))
        Filter.atTop
        (nhds (((r.factorial : ℝ))⁻¹ *
          ∏ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1),
            (ξ p.2 - ξ p.1))) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_finsetProd _ fun p _ ↦ ?_
    exact (hξn_tend p.2).sub (hξn_tend p.1)
  have heq_n : ∀ n,
      (vandermondeSupport (monomialBasis hr)
        (concatSupports (ξn n) (hξn_mem n) (hξn_strict n).monotone)).det =
      ((r.factorial : ℝ))⁻¹ *
        ∏ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1),
          (ξn n p.2 - ξn n p.1) := fun n ↦
    det_vandermondeSupport_monomial_concatSupports_of_strictMono hr (ξn n) (hξn_mem n)
      (hξn_strict n)
  exact tendsto_nhds_unique (hdet_lhs.congr heq_n) hdet_rhs

private def leftClampTuple (r : ℕ) (ξ : Fin (r + 1) → ℝ) (k : Fin (r + 1)) : ℝ :=
  if k.1 ≤ 1 then -1 else ξ k

private lemma leftClampTuple_mem_Icc {r : ℕ} (ξ : Fin (r + 1) → ℝ)
    (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (k : Fin (r + 1)) :
    leftClampTuple r ξ k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [leftClampTuple]
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · exact hmem k

private lemma leftClampTuple_mono {r : ℕ} (ξ : Fin (r + 1) → ℝ)
    (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    Monotone (leftClampTuple r ξ) := by
  intro a b hab
  rw [leftClampTuple, leftClampTuple]
  split_ifs with ha hb hb
  · exact le_refl _
  · exact (hmem b).1
  · omega
  · exact hmono hab

private def rightClampTuple (r : ℕ) (ξ : Fin (r + 1) → ℝ) (k : Fin (r + 1)) : ℝ :=
  if r - 1 ≤ k.1 then 1 else ξ k

private lemma rightClampTuple_mem_Icc {r : ℕ} (ξ : Fin (r + 1) → ℝ)
    (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (k : Fin (r + 1)) :
    rightClampTuple r ξ k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [rightClampTuple]
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · exact hmem k

private lemma rightClampTuple_mono {r : ℕ} (ξ : Fin (r + 1) → ℝ)
    (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    Monotone (rightClampTuple r ξ) := by
  intro a b hab
  rw [rightClampTuple, rightClampTuple]
  split_ifs with ha hb hb
  · exact le_refl _
  · exfalso
    have : (a : ℕ) ≤ (b : ℕ) := hab
    omega
  · exact (hmem a).2
  · exact hmono hab

private lemma exists_pos_det_concatSupports {r : ℕ} (hr : 1 ≤ r) :
    ∃ (ξ : Fin (r + 1) → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ),
      0 < |(vandermondeSupport (monomialBasis hr) (concatSupports ξ hmem hmono)).det| := by
  obtain ⟨ξ, hmem, hmono, _, _, hunis⟩ := exists_isRegular_concatSupports hr
  exact ⟨ξ, hmem, hmono, abs_pos.mpr
    ((isUnisolvent_iff_det_vandermondeSupport_ne_zero (monomialBasis hr) _).mp hunis)⟩

/-- Endpoint-collapse theorem for normalized concatenated Fekete maximizers (`3 ≤ r`): any
maximizer `\xi : \mathrm{Fin}(r + 1) \to [-1, 1]` satisfies `\xi_0 = \xi_1 = -1` and
`\xi_{r-1} = \xi_r = 1`. -/
theorem concatSupports_fekete_endpoints_collapse {r : ℕ} (hr : 3 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ξ : Fin (r + 1) → ℝ} (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ)
    (hmax : ∀ (ξ' : Fin (r + 1) → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1)
      (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) :
    ξ 0 = -1 ∧ ξ ⟨1, by omega⟩ = -1 ∧
      ξ ⟨r - 1, by omega⟩ = 1 ∧ ξ ⟨r, by omega⟩ = 1 := by
  have hr1 : 1 ≤ r := by omega
  have hmaxM : ∀ (ξ' : Fin (r + 1) → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1)
      (hmono' : Monotone ξ'),
      |(vandermondeSupport (monomialBasis hr1) (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport (monomialBasis hr1) (concatSupports ξ hmem hmono)).det| := by
    intro ξ' hmem' hmono'
    exact (abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis hr1) B _ _).mpr
      (hmax ξ' hmem' hmono')
  let P := Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1)
  have hdet_pos :
      0 < |(vandermondeSupport (monomialBasis hr1) (concatSupports ξ hmem hmono)).det| := by
    obtain ⟨ξ₀, hmem₀, hmono₀, hpos₀⟩ := exists_pos_det_concatSupports hr1
    exact lt_of_lt_of_le hpos₀ (hmaxM ξ₀ hmem₀ hmono₀)
  rw [det_vandermondeSupport_monomial_concatSupports hr1 ξ hmem hmono, abs_mul] at hdet_pos
  have hprod_ne0 : ∏ p ∈ P, |ξ p.2 - ξ p.1| ≠ 0 := by
    intro h0
    have h1 : |∏ p ∈ P, (ξ p.2 - ξ p.1)| = 0 := by
      rw [Finset.abs_prod]
      exact h0
    rw [h1, mul_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  have hfac_pos : ∀ p ∈ P, 0 < ξ p.2 - ξ p.1 := fun p hp ↦ by
    have hmem_p := (Finset.mem_filter.mp hp).2
    have hle : p.1 ≤ p.2 := Fin.le_def.mpr (by omega)
    have hnonneg : 0 ≤ ξ p.2 - ξ p.1 := sub_nonneg.mpr (hmono hle)
    have hne : ξ p.2 - ξ p.1 ≠ 0 := by
      intro h0
      apply hprod_ne0
      exact Finset.prod_eq_zero hp (by rw [h0, abs_zero])
    exact lt_of_le_of_ne hnonneg hne.symm
  have h1_eq : ξ ⟨1, by omega⟩ = -1 := by
    by_contra hne
    have hgt : -1 < ξ ⟨1, by omega⟩ := lt_of_le_of_ne (hmem ⟨1, by omega⟩).1 (Ne.symm hne)
    let ξL := leftClampTuple r ξ
    have hL_mem := leftClampTuple_mem_Icc ξ hmem
    have hL_mono := leftClampTuple_mono ξ hmem hmono
    have hfactor_le : ∀ p ∈ P, ξ p.2 - ξ p.1 ≤ ξL p.2 - ξL p.1 := by
      intro p hp
      have h12 : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
      have hp2 : ¬ p.2.1 ≤ 1 := by omega
      have hR : ξL p.2 = ξ p.2 := by simp [ξL, leftClampTuple, hp2]
      rw [hR]
      by_cases hp1 : p.1.1 ≤ 1
      · have hL : ξL p.1 = -1 := by simp [ξL, leftClampTuple, hp1]
        rw [hL]
        linarith [(hmem p.1).1]
      · have hL : ξL p.1 = ξ p.1 := by simp [ξL, leftClampTuple, hp1]
        rw [hL]
    let q : Fin (r + 1) × Fin (r + 1) := (⟨1, by omega⟩, ⟨r, by omega⟩)
    have hq_mem : q ∈ P := by simp [P, q]; omega
    have hq_lt : ξ q.2 - ξ q.1 < ξL q.2 - ξL q.1 := by
      have hr2 : ¬ r ≤ 1 := by omega
      have hL1 : ξL ⟨1, by omega⟩ = -1 := by simp [ξL, leftClampTuple]
      have hLr : ξL ⟨r, by omega⟩ = ξ ⟨r, by omega⟩ := by simp [ξL, leftClampTuple, hr2]
      change ξ ⟨r, by omega⟩ - ξ ⟨1, by omega⟩ < ξL ⟨r, by omega⟩ - ξL ⟨1, by omega⟩
      rw [hL1, hLr]
      linarith
    have hprod_lt : ∏ p ∈ P, (ξ p.2 - ξ p.1) < ∏ p ∈ P, (ξL p.2 - ξL p.1) := by
      rw [← Finset.mul_prod_erase P (fun p ↦ ξ p.2 - ξ p.1) hq_mem,
        ← Finset.mul_prod_erase P (fun p ↦ ξL p.2 - ξL p.1) hq_mem]
      have herase_pos : 0 < ∏ p ∈ P.erase q, (ξ p.2 - ξ p.1) :=
        Finset.prod_pos fun p hp ↦ hfac_pos p (Finset.mem_of_mem_erase hp)
      have herase_le :
          ∏ p ∈ P.erase q, (ξ p.2 - ξ p.1) ≤ ∏ p ∈ P.erase q, (ξL p.2 - ξL p.1) :=
        Finset.prod_le_prod₀ (fun p hp ↦ (hfac_pos p (Finset.mem_of_mem_erase hp)).le)
          (fun p hp ↦ hfactor_le p (Finset.mem_of_mem_erase hp))
      have hmul_strict := mul_lt_mul_of_pos_right hq_lt herase_pos
      exact lt_of_lt_of_le hmul_strict (mul_le_mul_of_nonneg_left herase_le
        (by linarith [hfac_pos q hq_mem, hq_lt]))
    have hdet_lt :
        |(vandermondeSupport (monomialBasis hr1) (concatSupports ξ hmem hmono)).det| <
          |(vandermondeSupport (monomialBasis hr1) (concatSupports ξL hL_mem hL_mono)).det| := by
      rw [det_vandermondeSupport_monomial_concatSupports hr1 ξ hmem hmono,
        det_vandermondeSupport_monomial_concatSupports hr1 ξL hL_mem hL_mono, abs_mul, abs_mul]
      have hprod_nn1 : 0 ≤ ∏ p ∈ P, (ξ p.2 - ξ p.1) :=
        Finset.prod_nonneg fun p hp ↦ (hfac_pos p hp).le
      have hprod_nn2 : 0 ≤ ∏ p ∈ P, (ξL p.2 - ξL p.1) :=
        le_trans hprod_nn1 hprod_lt.le
      rw [abs_of_nonneg hprod_nn1, abs_of_nonneg hprod_nn2]
      exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
    linarith [hmaxM ξL hL_mem hL_mono]
  have h0_eq : ξ 0 = -1 :=
    le_antisymm (h1_eq ▸ hmono (by simp)) (hmem 0).1
  have hr1_eq : ξ ⟨r - 1, by omega⟩ = 1 := by
    by_contra hne
    have hlt : ξ ⟨r - 1, by omega⟩ < 1 := lt_of_le_of_ne (hmem ⟨r - 1, by omega⟩).2 hne
    let ξR := rightClampTuple r ξ
    have hR_mem := rightClampTuple_mem_Icc ξ hmem
    have hR_mono := rightClampTuple_mono ξ hmem hmono
    have hfactor_le : ∀ p ∈ P, ξ p.2 - ξ p.1 ≤ ξR p.2 - ξR p.1 := by
      intro p hp
      have h12 : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
      have hp1 : ¬ r - 1 ≤ p.1.1 := by omega
      have hL : ξR p.1 = ξ p.1 := by simp [ξR, rightClampTuple, hp1]
      rw [hL]
      by_cases hp2 : r - 1 ≤ p.2.1
      · have hR : ξR p.2 = 1 := by simp [ξR, rightClampTuple, hp2]
        rw [hR]
        linarith [(hmem p.2).2]
      · have hR : ξR p.2 = ξ p.2 := by simp [ξR, rightClampTuple, hp2]
        rw [hR]
    let q : Fin (r + 1) × Fin (r + 1) := (0, ⟨r - 1, by omega⟩)
    have hq_mem : q ∈ P := by simp [P, q]; omega
    have hq_lt : ξ q.2 - ξ q.1 < ξR q.2 - ξR q.1 := by
      have h0not : ¬ r - 1 ≤ 0 := by omega
      have hR0 : ξR 0 = ξ 0 := by simp [ξR, rightClampTuple, h0not]
      have hRr1 : ξR ⟨r - 1, by omega⟩ = 1 := by simp [ξR, rightClampTuple]
      change ξ ⟨r - 1, by omega⟩ - ξ 0 < ξR ⟨r - 1, by omega⟩ - ξR 0
      rw [hR0, hRr1]
      linarith
    have hprod_lt : ∏ p ∈ P, (ξ p.2 - ξ p.1) < ∏ p ∈ P, (ξR p.2 - ξR p.1) := by
      rw [← Finset.mul_prod_erase P (fun p ↦ ξ p.2 - ξ p.1) hq_mem,
        ← Finset.mul_prod_erase P (fun p ↦ ξR p.2 - ξR p.1) hq_mem]
      have herase_pos : 0 < ∏ p ∈ P.erase q, (ξ p.2 - ξ p.1) :=
        Finset.prod_pos fun p hp ↦ hfac_pos p (Finset.mem_of_mem_erase hp)
      have herase_le :
          ∏ p ∈ P.erase q, (ξ p.2 - ξ p.1) ≤ ∏ p ∈ P.erase q, (ξR p.2 - ξR p.1) :=
        Finset.prod_le_prod₀ (fun p hp ↦ (hfac_pos p (Finset.mem_of_mem_erase hp)).le)
          (fun p hp ↦ hfactor_le p (Finset.mem_of_mem_erase hp))
      have hmul_strict := mul_lt_mul_of_pos_right hq_lt herase_pos
      exact lt_of_lt_of_le hmul_strict (mul_le_mul_of_nonneg_left herase_le
        (by linarith [hfac_pos q hq_mem, hq_lt]))
    have hdet_lt :
        |(vandermondeSupport (monomialBasis hr1) (concatSupports ξ hmem hmono)).det| <
          |(vandermondeSupport (monomialBasis hr1) (concatSupports ξR hR_mem hR_mono)).det| := by
      rw [det_vandermondeSupport_monomial_concatSupports hr1 ξ hmem hmono,
        det_vandermondeSupport_monomial_concatSupports hr1 ξR hR_mem hR_mono, abs_mul, abs_mul]
      have hprod_nn1 : 0 ≤ ∏ p ∈ P, (ξ p.2 - ξ p.1) :=
        Finset.prod_nonneg fun p hp ↦ (hfac_pos p hp).le
      have hprod_nn2 : 0 ≤ ∏ p ∈ P, (ξR p.2 - ξR p.1) :=
        le_trans hprod_nn1 hprod_lt.le
      rw [abs_of_nonneg hprod_nn1, abs_of_nonneg hprod_nn2]
      exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
    linarith [hmaxM ξR hR_mem hR_mono]
  have hr_eq : ξ ⟨r, by omega⟩ = 1 :=
    le_antisymm (hmem ⟨r, by omega⟩).2 (hr1_eq ▸ hmono (Fin.le_def.mpr (by simp)))
  exact ⟨h0_eq, h1_eq, hr1_eq, hr_eq⟩

/-- Clamping helper for `r ≥ 3`: any monotone configuration `ξ : Fin (r + 1) → [-1, 1]` has
normalized Vandermonde determinant bounded by the maximum over endpoint-clamped configurations. -/
theorem abs_det_vandermondeSupport_clamp_le {r : ℕ} (hr : 3 ≤ r)
    (ξ : Fin (r + 1) → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ)
    (b : ℝ)
    (hbd : ∀ (η : Fin (r + 1) → ℝ) (hm : ∀ k, η k ∈ Set.Icc (-1 : ℝ) 1) (hmo : Monotone η),
      η 0 = -1 → η ⟨1, by omega⟩ = -1 → η ⟨r - 1, by omega⟩ = 1 → η ⟨r, by omega⟩ = 1 →
      |(vandermondeSupport (monomialBasis (by omega : 1 ≤ r))
        (concatSupports η hm hmo)).det| ≤ b) :
    |(vandermondeSupport (monomialBasis (by omega : 1 ≤ r))
      (concatSupports ξ hmem hmono)).det| ≤ b := by
  let ξL := leftClampTuple r ξ
  let ξR := rightClampTuple r ξL
  have hL_mem := leftClampTuple_mem_Icc ξ hmem
  have hL_mono := leftClampTuple_mono ξ hmem hmono
  have hR_mem := rightClampTuple_mem_Icc ξL hL_mem
  have hR_mono := rightClampTuple_mono ξL hL_mem hL_mono
  have hr1 : 1 ≤ r := by omega
  let P : Finset (Fin (r + 1) × Fin (r + 1)) :=
    Finset.univ.filter (fun p : Fin (r + 1) × Fin (r + 1) ↦ p.1.1 + 1 < p.2.1)
  have hP_le : ∀ p ∈ P, ξ p.2 - ξ p.1 ≤ ξR p.2 - ξR p.1 := fun p hp ↦ by
    have h12 : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
    have hL_diff : ξ p.2 - ξ p.1 ≤ ξL p.2 - ξL p.1 := by
      have hp2 : ¬ p.2.1 ≤ 1 := by omega
      by_cases hp1 : p.1.1 ≤ 1
      · simp [ξL, leftClampTuple, hp1, hp2]
        linarith [(hmem p.1).1]
      · simp [ξL, leftClampTuple, hp1, hp2]
    have hR_diff : ξL p.2 - ξL p.1 ≤ ξR p.2 - ξR p.1 := by
      have hp1 : ¬ r - 1 ≤ p.1.1 := by omega
      by_cases hp2 : r - 1 ≤ p.2.1
      · simp [ξR, rightClampTuple, hp1, hp2]
        linarith [(hL_mem p.2).2]
      · simp [ξR, rightClampTuple, hp1, hp2]
    exact hL_diff.trans hR_diff
  have hprod_le : ∏ p ∈ P, (ξ p.2 - ξ p.1) ≤ ∏ p ∈ P, (ξR p.2 - ξR p.1) := by
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) hP_le
    exact sub_nonneg.mpr (hmono (Fin.le_def.mpr (by
      have h12 : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
      omega)))
  have hprod_nn : 0 ≤ ∏ p ∈ P, (ξ p.2 - ξ p.1) := by
    refine Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (hmono (Fin.le_def.mpr (by
      have h12 : p.1.1 + 1 < p.2.1 := (Finset.mem_filter.mp hp).2
      omega)))
  have hclamp :
      |(vandermondeSupport (monomialBasis hr1) (concatSupports ξ hmem hmono)).det| ≤
        |(vandermondeSupport (monomialBasis hr1) (concatSupports ξR hR_mem hR_mono)).det| := by
    rw [det_vandermondeSupport_monomial_concatSupports hr1 ξ hmem hmono,
      det_vandermondeSupport_monomial_concatSupports hr1 ξR hR_mem hR_mono,
      abs_mul, abs_mul, abs_of_nonneg hprod_nn, abs_of_nonneg (hprod_nn.trans hprod_le)]
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  have h0R : ξR 0 = -1 := by
    have hnot : ¬ r - 1 ≤ 0 := by omega
    simp [ξR, rightClampTuple, hnot, ξL, leftClampTuple]
  have h1R : ξR ⟨1, by omega⟩ = -1 := by
    have hnot : ¬ r - 1 ≤ 1 := by omega
    simp [ξR, rightClampTuple, hnot, ξL, leftClampTuple]
  have hr1R : ξR ⟨r - 1, by omega⟩ = 1 := by simp [ξR, rightClampTuple]
  have hrR : ξR ⟨r, by omega⟩ = 1 := by simp [ξR, rightClampTuple]
  exact hclamp.trans (hbd ξR hR_mem hR_mono h0R h1R hr1R hrR)

/-- Formula for the `r = 2` normalized concatenated Vandermonde determinant:
`\det V^{\mathfrak{M}}(\mathcal{S}) = (\xi_2 - \xi_0) / 2`, independent of `\xi_1`. -/
private lemma det_vandermondeSupport_concat_r_two
    (ξ : Fin 3 → ℝ) (hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ) :
    (vandermondeSupport (monomialBasis (by decide : 1 ≤ 2))
      (concatSupports ξ hmem hmono)).det = (ξ 2 - ξ 0) / 2 := by
  rw [det_vandermondeSupport_monomial_concatSupports (by decide : 1 ≤ 2) ξ hmem hmono]
  have hP : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1.1 + 1 < p.2.1) = {(0, 2)} := by
    decide
  rw [hP, Finset.prod_singleton]
  norm_num
  ring

/-- Counterexample at `r = 2` refuting the unrestricted endpoint-collapse claim: `\xi = (-1, 0, 1)`
is strictly monotone in `[-1, 1]` and globally maximizes the normalized concatenated Vandermonde
determinant, yet neither extremal segment collapses to a node (`\xi_1 = 0 \ne -1, 1`). -/
theorem extremashrinking_counterexample_r_eq_two
    (B : Module.Basis (Fin 2) ℝ (Polynomial.degreeLE ℝ (2 - 1 : ℕ))) :
    let ξ : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]
    have hmem : ∀ k, ξ k ∈ Set.Icc (-1 : ℝ) 1 := by
      intro k
      fin_cases k <;> simp [ξ]
    have hmono : Monotone ξ := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [ξ]
    (∀ (ξ' : Fin 3 → ℝ) (hmem' : ∀ k, ξ' k ∈ Set.Icc (-1 : ℝ) 1) (hmono' : Monotone ξ'),
      |(vandermondeSupport B (concatSupports ξ' hmem' hmono')).det| ≤
        |(vandermondeSupport B (concatSupports ξ hmem hmono)).det|) ∧
      (ξ 0 ≠ ξ 1 ∧ ξ 1 ≠ ξ 2) := by
  intro ξ hmem hmono
  refine ⟨fun ξ' hmem' hmono' ↦ ?_, by simp [ξ]⟩
  rw [← abs_det_vandermondeSupport_le_iff_of_basis (monomialBasis (by decide : 1 ≤ 2)) B]
  rw [det_vandermondeSupport_concat_r_two ξ' hmem' hmono',
    det_vandermondeSupport_concat_r_two ξ hmem hmono]
  have hval : ξ 2 - ξ 0 = 2 := by simp [ξ]; norm_num
  have hle : 0 ≤ ξ' 2 - ξ' 0 := sub_nonneg.mpr (hmono' (by decide : (0 : Fin 3) ≤ 2))
  have hle2 : ξ' 2 - ξ' 0 ≤ 2 := by linarith [(hmem' 0).1, (hmem' 2).2]
  rw [hval, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

end Papers.arxiv_2403_09378
