module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan-Esteban Suarez Cardona, Shashank
   Reddy, Michael Hecht, "Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial
   Differential Equations with Finite Shock-Type Discontinuities", arXiv:2408.02497 (v1),
   https://arxiv.org/abs/2408.02497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02497/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2408_02497.Domains

/-!
# Hybrid Surrogate Models: Multivariate Polynomial Bases and Surrogate Spaces

This module formalizes the multi-index set $A_{n, d}$, the multivariate polynomial space
$\Pi_{n, d}$ of maximum $\ell_\infty$-degree $n$, its three polynomial bases (canonical monomials,
Chebyshev polynomials of the first kind, and tensor-product Lagrange polynomials), and the
Hybrid Surrogate Model (HSM) parameterizations $\theta = (\xi, \mathfrak{h}, C)$ and surrogate
spaces $\Psi_\theta(\mathcal{B})$ from Sections 1.1 and 2 of `arXiv:2408.02497v1`.

## Main declarations

* `Papers.arxiv_2408_02497.MultiIndex`, `evalPoly`: multi-index set $A_{n, d}$ (`Fin d → Fin
  (n + 1)`) and Euclidean evaluation of $d$-variate polynomials.
* `Papers.arxiv_2408_02497.canonicalBasisPoly`, `chebyshevBasisPoly`, `lagrangeBasisPoly`:
  canonical monomials $x^\alpha$, tensor-product Chebyshev polynomials $T_\alpha$, and
  tensor-product Lagrange basis polynomials $L_\alpha$ in
  $\Pi_{n, d} = \mathrm{MvPolynomial.restrictDegree}\;(\mathrm{Fin}\;d)\;\mathbb{R}\;n$.
* `Papers.arxiv_2408_02497.HSMCoefficients`, `hsmParamDim`, `smoothSurrogate`, `polyShock`,
  `hsmEval`, `hsmSpace`: HSM coefficient structure, smooth Chebyshev surrogate $Q_\xi$, canonical
  polynomial shock surfaces $s_C$, HSM evaluation $\psi_\theta$, and surrogate space
  $\Psi_\theta(\mathcal{B})$.

## Source correspondence

* `Main.tex`, lines 212–218 (multi-indices $A_{n, d}$, space
  $\Pi_{n, d}$, items i–iii).
* `Main.tex`, lines 259–269.

## Formalization Notes

* On line 216, $T_k(x)$ is printed as $\arccos(k\cos(\pi x))$ rather than the standard Chebyshev
  first-kind trigonometric identity $\cos(k\arccos(x))$ for $x \in [-1, 1]$; we use canonical
  `Polynomial.Chebyshev.T ℝ k` and prove `evalPoly_chebyshevBasisPoly_eq_prod_cos_arccos`.
* On lines 267–268, the shock sum lower index is printed as $i = 0$ (immediately followed by
  $\{h_i\}_{i=1}^l$) and parameter dimension $p$ writes $|A_{n,d}|$ rather than $|A_{n,d+1}|$;
  `Fin l` and `hsmParamDim` use the consistent $l$-shock indexing and $(d+1)$-variate Chebyshev
  dimension $(n + 1)^{d+1} + l + l(m + 1)^d$.
-/

public section

namespace Papers.arxiv_2408_02497

open Set
open scoped ContDiff

/-! ### Multi-indices $A_{n, d}$ and multivariate polynomial evaluation -/

/-- Multi-index type $A_{n, d} = \{\alpha \in \mathbb{N}^d : \|\alpha\|_\infty \le n\}$,
represented canonically as `Fin d → Fin (n + 1)` (`Main.tex`, line 212). -/
abbrev MultiIndex (n d : ℕ) := Fin d → Fin (n + 1)

/-- Underlying natural-number exponent tuple of a multi-index $\alpha \in A_{n, d}$. -/
def multiIndexToNat {n d : ℕ} (α : MultiIndex n d) : Fin d → ℕ :=
  fun j ↦ (α j).val

@[simp]
theorem multiIndexToNat_apply {n d : ℕ} (α : MultiIndex n d) (j : Fin d) :
    multiIndexToNat α j = (α j).val := by
  rfl

theorem multiIndexToNat_le {n d : ℕ} (α : MultiIndex n d) (j : Fin d) :
    multiIndexToNat α j ≤ n :=
  Nat.le_of_lt_succ (α j).isLt

/-- Finitely supported exponent tuple `Fin d →₀ ℕ` associated to $\alpha \in A_{n, d}$. -/
noncomputable def multiIndexToFinsupp {n d : ℕ} (α : MultiIndex n d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (multiIndexToNat α)

@[simp]
theorem multiIndexToFinsupp_apply {n d : ℕ} (α : MultiIndex n d) (j : Fin d) :
    multiIndexToFinsupp α j = (α j).val := by
  rfl

theorem card_multiIndex (n d : ℕ) : Fintype.card (MultiIndex n d) = (n + 1) ^ d := by
  simp [MultiIndex]

/-- Evaluation of a $d$-variate polynomial $p \in \mathbb{R}[X_0, \dots, X_{d-1}]$ at a Euclidean
point $x \in \mathbb{R}^d$. -/
noncomputable def evalPoly {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  MvPolynomial.eval (fun j ↦ x j) p

theorem evalPoly_def {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly p x = MvPolynomial.eval (fun j ↦ x j) p := by
  rfl

@[simp]
theorem evalPoly_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : evalPoly 0 x = 0 := by
  simp [evalPoly]

@[simp]
theorem evalPoly_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : evalPoly 1 x = 1 := by
  simp [evalPoly]

@[simp]
theorem evalPoly_C {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (MvPolynomial.C c) x = c := by
  simp [evalPoly]

@[simp]
theorem evalPoly_X {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (MvPolynomial.X j) x = x j := by
  simp [evalPoly]

@[simp]
theorem evalPoly_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (p + q) x = evalPoly p x + evalPoly q x := by
  simp [evalPoly]

@[simp]
theorem evalPoly_sub {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (p - q) x = evalPoly p x - evalPoly q x := by
  simp [evalPoly]

@[simp]
theorem evalPoly_neg {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (-p) x = -evalPoly p x := by
  simp [evalPoly]

@[simp]
theorem evalPoly_mul {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (p * q) x = evalPoly p x * evalPoly q x := by
  simp [evalPoly]

@[simp]
theorem evalPoly_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (c • p) x = c * evalPoly p x := by
  simp [evalPoly, Algebra.smul_def]

theorem evalPoly_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (∑ i ∈ s, f i) x = ∑ i ∈ s, evalPoly (f i) x := by
  simp [evalPoly]

theorem evalPoly_finset_prod {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (∏ i ∈ s, f i) x = ∏ i ∈ s, evalPoly (f i) x := by
  simp [evalPoly]

private lemma evalPoly_aeval_X {d : ℕ} (q : Polynomial ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (q.aeval (MvPolynomial.X j)) x = q.eval (x j) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp [map_add, hp, hr, Polynomial.eval_add]
  | monomial k c =>
    simp [evalPoly_def, Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma degreeOf_finset_sum_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (i : Fin d) (m : ℕ)
    (hf : ∀ k ∈ s, (f k).degreeOf i ≤ m) :
    (∑ k ∈ s, f k).degreeOf i ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_add_le i _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))

private lemma degreeOf_aeval_X_le {d : ℕ} (q : Polynomial ℝ) (j i : Fin d) :
    (q.aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)).degreeOf i ≤
      if i = j then q.natDegree else 0 := by
  conv_lhs => rw [q.as_sum_range]
  rw [map_sum]
  refine degreeOf_finset_sum_le _ _ i _ fun k hk ↦ ?_
  have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.degreeOf_le_iff]
  intro s hs
  have hs_eq : s = Finsupp.single j k :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  subst hs_eq
  split_ifs with hij
  · subst hij
    simpa using hk_le
  · simp [Ne.symm hij]

private lemma prod_aeval_X_mem_restrictDegree {d n : ℕ} (p : Fin d → Polynomial ℝ)
    (hp : ∀ j : Fin d, (p j).natDegree ≤ n) :
    (∏ j : Fin d, (p j).aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)) ∈
      MvPolynomial.restrictDegree (Fin d) ℝ n := by
  rw [MvPolynomial.mem_restrictDegree]
  have hdeg : ∀ (S : Finset (Fin d)) (i : Fin d),
      (∏ j ∈ S, (p j).aeval (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)).degreeOf i ≤
        ∑ j ∈ S, if i = j then (p j).natDegree else 0 := by
    intro S i
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.degreeOf_mul_le i _ _).trans
        (Nat.add_le_add (degreeOf_aeval_X_le (p a) a i) ih)
  intro s hs i
  refine (MvPolynomial.monomial_le_degreeOf i hs).trans ?_
  refine (hdeg Finset.univ i).trans ?_
  simpa using hp i

/-- Every multivariate polynomial induces a $C^\infty$ function on Euclidean space. -/
theorem contDiff_evalPoly {d : ℕ} (p : MvPolynomial (Fin d) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : evalPoly (d := d) (MvPolynomial.C c) = fun _ ↦ c := by ext x; simp
    rw [hc]
    exact contDiff_const
  | add p q hp hq =>
    have hsum : evalPoly (p + q) = fun x ↦ evalPoly p x + evalPoly q x := by ext x; simp
    rw [hsum]
    exact hp.add hq
  | mul_X p j hp =>
    have hmul : evalPoly (p * MvPolynomial.X j) = fun x ↦ evalPoly p x * x j := by ext x; simp
    rw [hmul]
    exact hp.mul (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

/-! ### Three multivariate polynomial bases of $\Pi_{n, d}$ (`Main.tex`, lines 213–218) -/

/-- Canonical monomial basis polynomial $x^\alpha = \prod_{j=1}^d x_j^{\alpha_j} \in \Pi_{n, d}$
(`Main.tex`, line 214, item i). -/
noncomputable def canonicalBasisPoly {n d : ℕ} (α : MultiIndex n d) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.monomial (multiIndexToFinsupp α) 1

theorem canonicalBasisPoly_def {n d : ℕ} (α : MultiIndex n d) :
    canonicalBasisPoly α = MvPolynomial.monomial (multiIndexToFinsupp α) 1 := by
  rfl

theorem canonicalBasisPoly_mem_restrictDegree {n d : ℕ} (α : MultiIndex n d) :
    canonicalBasisPoly α ∈ MvPolynomial.restrictDegree (Fin d) ℝ n := by
  rw [MvPolynomial.mem_restrictDegree]
  intro s hs j
  have hs_eq : s = multiIndexToFinsupp α :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  subst hs_eq
  exact multiIndexToNat_le α j

@[simp]
theorem evalPoly_canonicalBasisPoly {n d : ℕ} (α : MultiIndex n d)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (canonicalBasisPoly α) x = ∏ j : Fin d, (x j) ^ (α j).val := by
  rw [evalPoly_def, canonicalBasisPoly_def, MvPolynomial.eval_monomial, one_mul]
  exact Finsupp.prod_fintype (multiIndexToFinsupp α) (fun j e ↦ (x j) ^ e) (fun _ ↦ pow_zero _)

/-- Tensor-product Chebyshev polynomial of the first kind $T_\alpha(x) = \prod_{j=1}^d
T_{\alpha_j}(x_j) \in \Pi_{n, d}$ (`Main.tex`, lines 215–216, item ii). -/
noncomputable def chebyshevBasisPoly {n d : ℕ} (α : MultiIndex n d) : MvPolynomial (Fin d) ℝ :=
  Polynomial.Chebyshev.mvChebyshev ℝ (multiIndexToNat α)

theorem chebyshevBasisPoly_def {n d : ℕ} (α : MultiIndex n d) :
    chebyshevBasisPoly α = Polynomial.Chebyshev.mvChebyshev ℝ (multiIndexToNat α) := by
  rfl

theorem chebyshevBasisPoly_mem_restrictDegree {n d : ℕ} (α : MultiIndex n d) :
    chebyshevBasisPoly α ∈ MvPolynomial.restrictDegree (Fin d) ℝ n := by
  rw [chebyshevBasisPoly_def, Polynomial.Chebyshev.mvChebyshev_def]
  refine prod_aeval_X_mem_restrictDegree _ fun j ↦ ?_
  exact (Polynomial.natDegree_le_iff_degree_le.mpr
    ((Polynomial.Chebyshev.degree_T_le (R := ℝ) (α j).val).trans
      (Nat.cast_le.mpr (multiIndexToNat_le α j))))

@[simp]
theorem evalPoly_chebyshevBasisPoly {n d : ℕ} (α : MultiIndex n d)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (chebyshevBasisPoly α) x =
      ∏ j : Fin d, (Polynomial.Chebyshev.T ℝ (α j).val).eval (x j) :=
  Polynomial.Chebyshev.eval_mvChebyshev (multiIndexToNat α) (fun j ↦ x j)

/-- On the closed hypercube $\overline{\Omega} = [-1, 1]^d$, $T_\alpha(x) = \prod_j \cos(\alpha_j
\arccos(x_j))$. -/
theorem evalPoly_chebyshevBasisPoly_eq_prod_cos_arccos {n d : ℕ} (α : MultiIndex n d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d) :
    evalPoly (chebyshevBasisPoly α) x =
      ∏ j : Fin d, Real.cos (((α j).val : ℝ) * Real.arccos (x j)) := by
  rw [evalPoly_chebyshevBasisPoly]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact Polynomial.Chebyshev.eval_T_eq_cos_arccos (α j).val (mem_closedCube_iff.mp hx j)

/-- Tensor-product grid node $p_\beta = ((P_1)_{\beta_1}, \dots, (P_d)_{\beta_d}) \in \mathbb{R}^d$
for 1D coordinate node families `nodes : Fin d → Fin (n + 1) → ℝ`. -/
noncomputable def tensorGridNode {n d : ℕ} (nodes : Fin d → Fin (n + 1) → ℝ)
    (β : MultiIndex n d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ nodes j (β j)

theorem tensorGridNode_def {n d : ℕ} (nodes : Fin d → Fin (n + 1) → ℝ) (β : MultiIndex n d) :
    tensorGridNode nodes β = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ nodes j (β j) := by
  rfl

@[simp]
theorem tensorGridNode_apply {n d : ℕ} (nodes : Fin d → Fin (n + 1) → ℝ) (β : MultiIndex n d)
    (j : Fin d) :
    tensorGridNode nodes β j = nodes j (β j) := by
  rfl

/-- Tensor-product Lagrange basis polynomial $L_\alpha(x) = \prod_{j=1}^d \ell_{\alpha_j}^{(j)}(x_j)
\in \Pi_{n, d}$ associated to coordinate node families `nodes` (`Main.tex`, line 217, item iii). -/
noncomputable def lagrangeBasisPoly {n d : ℕ} (nodes : Fin d → Fin (n + 1) → ℝ)
    (α : MultiIndex n d) : MvPolynomial (Fin d) ℝ :=
  ∏ j : Fin d, (Lagrange.basis Finset.univ (nodes j) (α j)).aeval (MvPolynomial.X j)

theorem lagrangeBasisPoly_def {n d : ℕ} (nodes : Fin d → Fin (n + 1) → ℝ) (α : MultiIndex n d) :
    lagrangeBasisPoly nodes α =
      ∏ j : Fin d, (Lagrange.basis Finset.univ (nodes j) (α j)).aeval (MvPolynomial.X j) := by
  rfl

theorem lagrangeBasisPoly_mem_restrictDegree {n d : ℕ} {nodes : Fin d → Fin (n + 1) → ℝ}
    (hnodes : ∀ j, Function.Injective (nodes j)) (α : MultiIndex n d) :
    lagrangeBasisPoly nodes α ∈ MvPolynomial.restrictDegree (Fin d) ℝ n := by
  rw [lagrangeBasisPoly_def]
  refine prod_aeval_X_mem_restrictDegree _ fun j ↦ ?_
  have hdeg := Lagrange.degree_basis (hnodes j).injOn (Finset.mem_univ (α j))
  rw [Finset.card_univ, Fintype.card_fin] at hdeg
  exact Polynomial.natDegree_le_iff_degree_le.mpr (le_of_eq (by simpa using hdeg))

@[simp]
theorem evalPoly_lagrangeBasisPoly {n d : ℕ} (nodes : Fin d → Fin (n + 1) → ℝ)
    (α : MultiIndex n d) (x : EuclideanSpace ℝ (Fin d)) :
    evalPoly (lagrangeBasisPoly nodes α) x =
      ∏ j : Fin d, (Lagrange.basis Finset.univ (nodes j) (α j)).eval (x j) := by
  rw [lagrangeBasisPoly_def, evalPoly_finset_prod]
  exact Finset.prod_congr rfl fun j _ ↦ evalPoly_aeval_X _ j x

/-- Kronecker delta property $L_\alpha(p_\beta) = \delta_{\alpha, \beta}$ of the tensor-product
Lagrange basis on injective coordinate nodes (`Main.tex`, line 217). -/
theorem evalPoly_lagrangeBasisPoly_tensorGridNode {n d : ℕ} {nodes : Fin d → Fin (n + 1) → ℝ}
    (hnodes : ∀ j, Function.Injective (nodes j)) (α β : MultiIndex n d) :
    evalPoly (lagrangeBasisPoly nodes α) (tensorGridNode nodes β) =
      if α = β then 1 else 0 := by
  rw [evalPoly_lagrangeBasisPoly]
  split_ifs with hαβ
  · subst hαβ
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [Lagrange.eval_basis_self (hnodes j).injOn (Finset.mem_univ (α j))]
  · have hex : ∃ j : Fin d, α j ≠ β j := by
      by_contra hall
      push Not at hall
      exact hαβ (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [Lagrange.eval_basis_of_ne hj₀ (Finset.mem_univ (β j₀))]

/-! ### Hybrid Surrogate Model (HSM) parameterization -/

/-- Coefficient tuple $\theta = (\xi, \mathfrak{h}, C) \in \Theta$ of a Hybrid Surrogate Model with
Chebyshev polynomial degree $n$, shock polynomial degree $m$, spatial dimension $d$, and $l$ jump
discontinuities (`Main.tex`, lines 260–268). -/
@[ext]
structure HSMCoefficients (n m d l : ℕ) where
  /-- Chebyshev expansion coefficients $\xi = \{\xi_\alpha\}_{\alpha \in A_{n, d+1}}$ of the smooth
  surrogate $Q_\xi$. -/
  xi : MultiIndex n (d + 1) → ℝ
  /-- Constant jump heights $\mathfrak{h} = \{h_i\}_{i=1}^l$. -/
  heights : Fin l → ℝ
  /-- Canonical polynomial coefficients $C_i = \{(C_i)_\alpha\}_{\alpha \in A_{m, d}}$ of the
  $i$-th shock surface $s_i$. -/
  shockCoeffs : Fin l → MultiIndex m d → ℝ

/-- Equivalence between `HSMCoefficients n m d l` and the product space of its three coefficient
arrays. -/
def hsmCoefficientsEquivTuple (n m d l : ℕ) :
    HSMCoefficients n m d l ≃
      (MultiIndex n (d + 1) → ℝ) × (Fin l → ℝ) × (Fin l → MultiIndex m d → ℝ) where
  toFun θ := (θ.xi, θ.heights, θ.shockCoeffs)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total parameter dimension $p = |A_{n, d+1}| + l + l \cdot |A_{m, d}|$ of
`HSMCoefficients n m d l` (`Main.tex`, line 268). -/
def hsmParamDim (n m d l : ℕ) : ℕ :=
  (n + 1) ^ (d + 1) + l + l * (m + 1) ^ d

theorem hsmParamDim_def (n m d l : ℕ) :
    hsmParamDim n m d l = (n + 1) ^ (d + 1) + l + l * (m + 1) ^ d := by
  rfl

/-- The real vector space of HSM coefficient arrays has dimension `hsmParamDim n m d l`. -/
theorem finrank_hsmCoefficients_tuple (n m d l : ℕ) :
    Module.finrank ℝ ((MultiIndex n (d + 1) → ℝ) × (Fin l → ℝ) × (Fin l → MultiIndex m d → ℝ)) =
      hsmParamDim n m d l := by
  simp [hsmParamDim, MultiIndex, Module.finrank_pi_fintype, Nat.add_assoc]

/-- Smooth surrogate polynomial $Q_\xi = \sum_{\alpha \in A_{n, d+1}} \xi_\alpha T_\alpha \in
\Pi_{n, d+1}$ (`Main.tex`, line 261). -/
noncomputable def smoothSurrogatePoly {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ α : MultiIndex n (d + 1), ξ α • chebyshevBasisPoly α

theorem smoothSurrogatePoly_def {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ) :
    smoothSurrogatePoly ξ = ∑ α : MultiIndex n (d + 1), ξ α • chebyshevBasisPoly α := by
  rfl

theorem smoothSurrogatePoly_mem_restrictDegree {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ) :
    smoothSurrogatePoly ξ ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n :=
  Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (chebyshevBasisPoly_mem_restrictDegree α)

/-- Evaluation function $Q_\xi(x, t)$ of the smooth Chebyshev surrogate (`Main.tex`, line 261). -/
noncomputable def smoothSurrogate {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  evalPoly (smoothSurrogatePoly ξ) z

theorem smoothSurrogate_def {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ) :
    smoothSurrogate ξ = evalPoly (smoothSurrogatePoly ξ) := by
  rfl

@[simp]
theorem smoothSurrogate_apply {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    smoothSurrogate ξ z =
      ∑ α : MultiIndex n (d + 1), ξ α * evalPoly (chebyshevBasisPoly α) z := by
  simp [smoothSurrogate, smoothSurrogatePoly, evalPoly_finset_sum]

theorem contDiff_smoothSurrogate {n d : ℕ} (ξ : MultiIndex n (d + 1) → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (smoothSurrogate ξ) :=
  contDiff_evalPoly (smoothSurrogatePoly ξ)

/-- Shock surface polynomial $s_C(x) = \sum_{\alpha \in A_{m, d}} C_\alpha x^\alpha \in \Pi_{m, d}$
in the canonical monomial basis (`Main.tex`, line 261). -/
noncomputable def polyShockPoly {m d : ℕ} (c : MultiIndex m d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ α : MultiIndex m d, c α • canonicalBasisPoly α

theorem polyShockPoly_def {m d : ℕ} (c : MultiIndex m d → ℝ) :
    polyShockPoly c = ∑ α : MultiIndex m d, c α • canonicalBasisPoly α := by
  rfl

theorem polyShockPoly_mem_restrictDegree {m d : ℕ} (c : MultiIndex m d → ℝ) :
    polyShockPoly c ∈ MvPolynomial.restrictDegree (Fin d) ℝ m :=
  Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (canonicalBasisPoly_mem_restrictDegree α)

/-- Evaluation function $s_C(x)$ of the polynomial shock surface (`Main.tex`, line 261). -/
noncomputable def polyShock {m d : ℕ} (c : MultiIndex m d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  evalPoly (polyShockPoly c) x

theorem polyShock_def {m d : ℕ} (c : MultiIndex m d → ℝ) :
    polyShock c = evalPoly (polyShockPoly c) := by
  rfl

@[simp]
theorem polyShock_apply {m d : ℕ} (c : MultiIndex m d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyShock c x = ∑ α : MultiIndex m d, c α * ∏ j : Fin d, (x j) ^ (α j).val := by
  simp [polyShock, polyShockPoly, evalPoly_finset_sum]

theorem contDiff_polyShock {m d : ℕ} (c : MultiIndex m d → ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (polyShock c) :=
  contDiff_evalPoly (polyShockPoly c)

/-- Family of $l$ polynomial shock parametrizations determined by $\theta \in \Theta$. -/
noncomputable def hsmShocks {n m d l : ℕ} (θ : HSMCoefficients n m d l) :
    Fin l → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun i ↦ polyShock (θ.shockCoeffs i)

theorem hsmShocks_def {n m d l : ℕ} (θ : HSMCoefficients n m d l) :
    hsmShocks θ = fun i ↦ polyShock (θ.shockCoeffs i) := by
  rfl

@[simp]
theorem hsmShocks_apply {n m d l : ℕ} (θ : HSMCoefficients n m d l) (i : Fin l)
    (x : EuclideanSpace ℝ (Fin d)) :
    hsmShocks θ i x = polyShock (θ.shockCoeffs i) x := by
  rfl

/-- Hybrid Surrogate Model evaluation $\psi_\theta = Q_\xi + \mathfrak{h}^T H_{\mathbb{S}}$
(`Main.tex`, lines 263–268). -/
noncomputable def hsmEval {n m d l : ℕ} (θ : HSMCoefficients n m d l)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  smoothSurrogate θ.xi z + heavisideSum (hsmShocks θ) θ.heights z

theorem hsmEval_def {n m d l : ℕ} (θ : HSMCoefficients n m d l) :
    hsmEval θ = smoothSurrogate θ.xi + heavisideSum (hsmShocks θ) θ.heights := by
  rfl

@[simp]
theorem hsmEval_apply {n m d l : ℕ} (θ : HSMCoefficients n m d l)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    hsmEval θ z = smoothSurrogate θ.xi z + heavisideSum (hsmShocks θ) θ.heights z := by
  rfl

@[simp]
theorem stitchMap_hsmEval {n m d l : ℕ} (θ : HSMCoefficients n m d l) :
    stitchMap (hsmShocks θ) θ.heights (hsmEval θ) = smoothSurrogate θ.xi := by
  rw [hsmEval_def, stitchMap_add_heavisideSum]

/-- Space of Hybrid Surrogate Models $\Psi_\theta(\mathcal{B}) = \{Q_\xi + \mathfrak{h}^T
H_{\mathbb{S}} : Q_\xi \in \Pi_{n, d+1}\}$ for fixed shock surfaces $\mathbb{S}$ and heights
$\mathfrak{h}$ (`\label{def:HSM_space}`, `Main.tex`, lines 263–265). -/
def hsmSpace (n d : ℕ) {l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :=
  {ψ | ∃ Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n, ψ = evalPoly Q + heavisideSum S h}

theorem hsmSpace_def (n d : ℕ) {l : ℕ} (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → ℝ) :
    hsmSpace n d S h =
      {ψ | ∃ Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n,
        ψ = evalPoly Q + heavisideSum S h} := by
  rfl

@[simp]
theorem mem_hsmSpace_iff {n d l : ℕ} {S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ} {h : Fin l → ℝ}
    {ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} :
    ψ ∈ hsmSpace n d S h ↔
      ∃ Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n, ψ = evalPoly Q + heavisideSum S h := by
  rfl

/-- Every parameterized HSM $\psi_\theta$ belongs to $\Psi_\theta(\mathcal{B})$ (`Main.tex`,
line 264). -/
theorem hsmEval_mem_hsmSpace {n m d l : ℕ} (θ : HSMCoefficients n m d l) :
    hsmEval θ ∈ hsmSpace n d (hsmShocks θ) θ.heights :=
  ⟨smoothSurrogatePoly θ.xi, smoothSurrogatePoly_mem_restrictDegree θ.xi, hsmEval_def θ⟩

end Papers.arxiv_2408_02497

end
