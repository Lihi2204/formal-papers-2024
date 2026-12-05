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

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2408_02497.PolynomialHSM
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hybrid Surrogate Models: Polynomial Module Bases and Sobolev Cubatures

This module constructs `Module.Basis` structures on $\Pi_{n, d}$ (`MvPolynomial.restrictDegree
(Fin d) ℝ n`) for the canonical monomial, Chebyshev, and Lagrange polynomial families, introduces
the rescaled Gauss-Legendre space-time quadrature grid and weights on $\mathcal{B} = \Omega \times
(0, T)$, proves exactness of tensor-product Gauss-Legendre quadrature and $L^2(\mathcal{B})$
orthogonality of the Lagrange basis, and formalizes the polynomial differentiation matrices
$\mathbb{D}^\beta$, Sobolev weight matrices $\mathbb{W}^k_{n, d+1}$, positive definiteness, and
polynomial $H^k(\mathcal{B})$ cubature exactness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02497.canonicalBasis`, `finrank_restrictDegree`, `chebyshevBasis`,
  `lagrangeBasis`, `eq_sum_evalPoly_lagrangeBasisPoly`, `existsUnique_smoothSurrogatePoly`,
  `hsmSpace_eq_range_smoothSurrogate`: `Module.Basis` structures on $\Pi_{n, d}$, dimension
  $(n + 1)^d$, nodal Lagrange expansion, and Chebyshev coordinate bijection for $Q_\xi$.
* `Papers.arxiv_2408_02497.spatialLegendreNodes`, `spatialLegendreWeights`,
  `temporalLegendreNodes`, `temporalLegendreWeights`, `spaceTimeLegendreGrid`,
  `spaceTimeLagrangePoly`, `spaceTimeLegendreWeight`, `spaceTimeQuadrature_exact`,
  `integral_spaceTimeLagrangePoly_mul`, `spaceTimeLegendreWeight_eq_integral_sq`: rescaled
  Gauss-Legendre nodes and weights on $\Omega = (-1, 1)^d$, $(0, T)$, and $\mathcal{B}$,
  quadrature exactness up to coordinate degree $2n + 1$, and $\omega_\alpha =
  \|L_\alpha\|_{L^2(\mathcal{B})}^2$.
* `Papers.arxiv_2408_02497.iteratedPDeriv`, `weightMatrix`, `coordDiffMatrix`,
  `multiDiffMatrix`, `nodalEvalVec`, `boundedL1MultiIndices`, `sobolevWeightMatrix`,
  `sobolevCubature`, `isSymm_sobolevWeightMatrix`, `posDef_sobolevWeightMatrix`,
  `sobolevCubature_nonneg`, `sobolevCubature_evalPoly`: polynomial differentiation operators and
  Sobolev cubatures on $\mathcal{B}$.

## Source correspondence

* `Main.tex`, lines 212–218 (`\label{sec:not}`, polynomial bases).
* `Main.tex`, lines 219–230 (`\label{sec:SOB}`, Sobolev cubatures).

## Formalization Notes

* Equation `\eqref{eq:sob_cub}` (`Main.tex`, line 227) writes $\|u\|_{H^k}(\mathcal{B}) \approx
  \mathfrak{u}^T \mathbb{W}^k_{n, d+1} \mathfrak{u}$, omitting the exponent $2$ on the squared
  Sobolev norm $\|u\|_{H^k(\mathcal{B})}^2$; `sobolevCubature_evalPoly` proves exact equality of
  $\mathfrak{u}^T \mathbb{W}^k_{n, d+1} \mathfrak{u}$ with the squared multi-index $H^k$ norm
  $\sum_{\|\beta\|_1 \le k} \int_{\mathcal{B}} (\partial^\beta u)^2$ for all $u \in \Pi_{n, d+1}$.
-/

public section

namespace Papers.arxiv_2408_02497

open MeasureTheory Set
open scoped Matrix

/-! ### `Module.Basis` structures on $\Pi_{n, d}$ -/

private lemma injective_multiIndexToNat (n d : ℕ) :
    Function.Injective (multiIndexToNat (n := n) (d := d)) := by
  intro α β h
  ext j
  have hj : multiIndexToNat α j = multiIndexToNat β j := congrFun h j
  simpa using hj

private lemma injective_multiIndexToFinsupp (n d : ℕ) :
    Function.Injective (multiIndexToFinsupp (n := n) (d := d)) := by
  intro α β h
  ext j
  have hj : multiIndexToFinsupp α j = multiIndexToFinsupp β j := DFunLike.congr_fun h j
  simpa using hj

private lemma linearIndependent_canonicalBasis_family (n d : ℕ) :
    LinearIndependent ℝ
      (fun α : MultiIndex n d ↦
        (⟨canonicalBasisPoly α, canonicalBasisPoly_mem_restrictDegree α⟩ :
          MvPolynomial.restrictDegree (Fin d) ℝ n)) := by
  refine LinearIndependent.of_comp (MvPolynomial.restrictDegree (Fin d) ℝ n).subtype ?_
  have hmon :
      (⇑(MvPolynomial.restrictDegree (Fin d) ℝ n).subtype ∘
          fun α : MultiIndex n d ↦
            (⟨canonicalBasisPoly α, canonicalBasisPoly_mem_restrictDegree α⟩ :
              MvPolynomial.restrictDegree (Fin d) ℝ n)) =
        (MvPolynomial.basisMonomials (Fin d) ℝ) ∘ multiIndexToFinsupp := by
    ext α : 1
    simp [canonicalBasisPoly_def]
  rw [hmon]
  exact (MvPolynomial.basisMonomials (Fin d) ℝ).linearIndependent.comp
    multiIndexToFinsupp (injective_multiIndexToFinsupp n d)

private lemma top_le_span_canonicalBasis_family (n d : ℕ) :
    ⊤ ≤ Submodule.span ℝ
      (Set.range fun α : MultiIndex n d ↦
        (⟨canonicalBasisPoly α, canonicalBasisPoly_mem_restrictDegree α⟩ :
          MvPolynomial.restrictDegree (Fin d) ℝ n)) := by
  classical
  intro p _
  have hmem := p.2
  rw [MvPolynomial.mem_restrictDegree] at hmem
  let idxOf : ∀ s ∈ p.1.support, MultiIndex n d :=
    fun s hs j ↦ ⟨s j, Nat.lt_succ_of_le (hmem s hs j)⟩
  have hsum : p = ∑ s ∈ p.1.support.attach,
      p.1.coeff s.1 •
        (⟨canonicalBasisPoly (idxOf s.1 s.2),
          canonicalBasisPoly_mem_restrictDegree (idxOf s.1 s.2)⟩ :
          MvPolynomial.restrictDegree (Fin d) ℝ n) := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, canonicalBasisPoly_def,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hcongr : ∀ s : {s // s ∈ p.1.support},
        multiIndexToFinsupp (idxOf s.1 s.2) = s.1 := by
      intro s
      ext j
      simp [idxOf]
    simp_rw [hcongr]
    rw [Finset.sum_attach (f := fun s ↦ MvPolynomial.monomial s (p.1.coeff s))]
    exact p.1.as_sum
  rw [hsum]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Canonical monomial basis $\{x^\alpha\}_{\alpha \in A_{n, d}}$ of $\Pi_{n, d}$. -/
noncomputable def canonicalBasis (n d : ℕ) :
    Module.Basis (MultiIndex n d) ℝ (MvPolynomial.restrictDegree (Fin d) ℝ n) :=
  Module.Basis.mk (linearIndependent_canonicalBasis_family n d)
    (top_le_span_canonicalBasis_family n d)

@[simp]
theorem coe_canonicalBasis_apply {n d : ℕ} (α : MultiIndex n d) :
    ((canonicalBasis n d α : MvPolynomial.restrictDegree (Fin d) ℝ n) : MvPolynomial (Fin d) ℝ) =
      canonicalBasisPoly α := by
  simp [canonicalBasis]

/-- The multivariate polynomial space $\Pi_{n, d}$ has dimension $(n + 1)^d$. -/
theorem finrank_restrictDegree (n d : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictDegree (Fin d) ℝ n) = (n + 1) ^ d := by
  rw [Module.finrank_eq_card_basis (canonicalBasis n d), card_multiIndex]

private lemma linearIndependent_chebyshevBasis_family (n d : ℕ) :
    LinearIndependent ℝ
      (fun α : MultiIndex n d ↦
        (⟨chebyshevBasisPoly α, chebyshevBasisPoly_mem_restrictDegree α⟩ :
          MvPolynomial.restrictDegree (Fin d) ℝ n)) := by
  refine LinearIndependent.of_comp (MvPolynomial.restrictDegree (Fin d) ℝ n).subtype ?_
  have hsum : ∀ α : MultiIndex n d, ∑ j : Fin d, multiIndexToNat α j ≤ d * n := by
    intro α
    calc
      ∑ j : Fin d, multiIndexToNat α j ≤ ∑ _j : Fin d, n :=
        Finset.sum_le_sum fun j _ ↦ multiIndexToNat_le α j
      _ = d * n := by simp
  let emb : MultiIndex n d → {β : Fin d → ℕ // ∑ j : Fin d, β j ≤ d * n} :=
    fun α ↦ ⟨multiIndexToNat α, hsum α⟩
  have hemb : Function.Injective emb := fun α β h ↦
    injective_multiIndexToNat n d (congrArg Subtype.val h)
  have hli_ambient :
      LinearIndependent ℝ
        (fun β : {β : Fin d → ℕ // ∑ j : Fin d, β j ≤ d * n} ↦
          Polynomial.Chebyshev.mvChebyshev ℝ β.1) :=
    (Polynomial.Chebyshev.linearIndependent_mvChebyshev (σ := Fin d) ℝ (d * n)).map'
      (MvPolynomial.restrictTotalDegree (Fin d) ℝ (d * n)).subtype
      (MvPolynomial.restrictTotalDegree (Fin d) ℝ (d * n)).ker_subtype
  have hfun :
      (⇑(MvPolynomial.restrictDegree (Fin d) ℝ n).subtype ∘
          fun α : MultiIndex n d ↦
            (⟨chebyshevBasisPoly α, chebyshevBasisPoly_mem_restrictDegree α⟩ :
              MvPolynomial.restrictDegree (Fin d) ℝ n)) =
        (fun β : {β : Fin d → ℕ // ∑ j : Fin d, β j ≤ d * n} ↦
          Polynomial.Chebyshev.mvChebyshev ℝ β.1) ∘ emb := by
    ext α : 1
    simp [emb, chebyshevBasisPoly_def]
  rw [hfun]
  exact hli_ambient.comp emb hemb

/-- Tensor-product Chebyshev basis $\{T_\alpha\}_{\alpha \in A_{n, d}}$ of $\Pi_{n, d}$. -/
noncomputable def chebyshevBasis (n d : ℕ) :
    Module.Basis (MultiIndex n d) ℝ (MvPolynomial.restrictDegree (Fin d) ℝ n) := by
  let _ : FiniteDimensional ℝ (MvPolynomial.restrictDegree (Fin d) ℝ n) :=
    Module.Finite.of_basis (canonicalBasis n d)
  exact basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_chebyshevBasis_family n d)
    ((card_multiIndex n d).trans (finrank_restrictDegree n d).symm)

@[simp]
theorem coe_chebyshevBasis_apply {n d : ℕ} (α : MultiIndex n d) :
    ((chebyshevBasis n d α : MvPolynomial.restrictDegree (Fin d) ℝ n) : MvPolynomial (Fin d) ℝ) =
      chebyshevBasisPoly α := by
  simp [chebyshevBasis]

private lemma linearIndependent_lagrangeBasis_family {n d : ℕ}
    {nodes : Fin d → Fin (n + 1) → ℝ} (hnodes : ∀ j, Function.Injective (nodes j)) :
    LinearIndependent ℝ
      (fun α : MultiIndex n d ↦
        (⟨lagrangeBasisPoly nodes α, lagrangeBasisPoly_mem_restrictDegree hnodes α⟩ :
          MvPolynomial.restrictDegree (Fin d) ℝ n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg β
  have hval :
      evalPoly
        ((∑ α : MultiIndex n d,
          g α • (⟨lagrangeBasisPoly nodes α, lagrangeBasisPoly_mem_restrictDegree hnodes α⟩ :
            MvPolynomial.restrictDegree (Fin d) ℝ n) :
          MvPolynomial.restrictDegree (Fin d) ℝ n) : MvPolynomial (Fin d) ℝ)
        (tensorGridNode nodes β) = 0 := by
    rw [hg]
    simp
  simp only [Submodule.coe_sum, Submodule.coe_smul, evalPoly_finset_sum, evalPoly_smul,
    evalPoly_lagrangeBasisPoly_tensorGridNode hnodes] at hval
  simpa using hval

/-- Tensor-product Lagrange basis $\{L_\alpha\}_{\alpha \in A_{n, d}}$ of $\Pi_{n, d}$ associated
to coordinate interpolation nodes. -/
noncomputable def lagrangeBasis {n d : ℕ} {nodes : Fin d → Fin (n + 1) → ℝ}
    (hnodes : ∀ j, Function.Injective (nodes j)) :
    Module.Basis (MultiIndex n d) ℝ (MvPolynomial.restrictDegree (Fin d) ℝ n) := by
  let _ : FiniteDimensional ℝ (MvPolynomial.restrictDegree (Fin d) ℝ n) :=
    Module.Finite.of_basis (canonicalBasis n d)
  exact basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_lagrangeBasis_family hnodes)
    ((card_multiIndex n d).trans (finrank_restrictDegree n d).symm)

@[simp]
theorem coe_lagrangeBasis_apply {n d : ℕ} {nodes : Fin d → Fin (n + 1) → ℝ}
    (hnodes : ∀ j, Function.Injective (nodes j)) (α : MultiIndex n d) :
    ((lagrangeBasis hnodes α : MvPolynomial.restrictDegree (Fin d) ℝ n) :
      MvPolynomial (Fin d) ℝ) = lagrangeBasisPoly nodes α := by
  simp [lagrangeBasis]

/-- Every polynomial $P \in \Pi_{n, d}$ expands in the tensor-product Lagrange basis with
coefficients equal to its nodal evaluations $P(p_\alpha)$. -/
theorem eq_sum_evalPoly_lagrangeBasisPoly {n d : ℕ} {nodes : Fin d → Fin (n + 1) → ℝ}
    (hnodes : ∀ j, Function.Injective (nodes j)) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin d) ℝ n) :
    P = ∑ α : MultiIndex n d,
      evalPoly P (tensorGridNode nodes α) • lagrangeBasisPoly nodes α := by
  let b := lagrangeBasis hnodes
  have hcoe : P = ∑ α : MultiIndex n d, b.repr ⟨P, hP⟩ α • lagrangeBasisPoly nodes α := by
    have h := congrArg Subtype.val (b.sum_repr ⟨P, hP⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, coe_lagrangeBasis_apply, b] at h ⊢
    exact h
  have hcoeff : ∀ β : MultiIndex n d, b.repr ⟨P, hP⟩ β = evalPoly P (tensorGridNode nodes β) := by
    intro β
    have heval := congrArg (fun Q ↦ evalPoly Q (tensorGridNode nodes β)) hcoe
    simp only [evalPoly_finset_sum, evalPoly_smul,
      evalPoly_lagrangeBasisPoly_tensorGridNode hnodes] at heval
    simpa using heval.symm
  simpa [hcoeff] using hcoe

/-- Every polynomial $Q \in \Pi_{n, d+1}$ admits a unique Chebyshev coefficient array $\xi$ such
that $Q_\xi = Q$. -/
theorem existsUnique_smoothSurrogatePoly {n d : ℕ} {Q : MvPolynomial (Fin (d + 1)) ℝ}
    (hQ : Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n) :
    ∃! ξ : MultiIndex n (d + 1) → ℝ, smoothSurrogatePoly ξ = Q := by
  let b := chebyshevBasis n (d + 1)
  have hsub : ∀ ξ : MultiIndex n (d + 1) → ℝ,
      smoothSurrogatePoly ξ = Q ↔
        (∑ α : MultiIndex n (d + 1), ξ α • b α) = ⟨Q, hQ⟩ := by
    intro ξ
    rw [← Subtype.coe_inj]
    simp [b, smoothSurrogatePoly_def]
  refine ⟨fun α ↦ b.repr ⟨Q, hQ⟩ α, ?_, ?_⟩
  · dsimp only
    rw [hsub]
    exact b.sum_repr ⟨Q, hQ⟩
  · intro ξ hξ
    rw [hsub] at hξ
    ext α
    have hlin : b.repr (∑ γ : MultiIndex n (d + 1), ξ γ • b γ) α = b.repr ⟨Q, hQ⟩ α :=
      congrArg (fun x ↦ b.repr x α) hξ
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using hlin

/-- The HSM space $\Psi_\theta(\mathcal{B})$ coincides with the family of functions
$Q_\xi + \mathfrak{h}^T H_{\mathbb{S}}$ ranged over Chebyshev coefficient arrays $\xi$. -/
theorem hsmSpace_eq_range_smoothSurrogate (n d : ℕ) {l : ℕ}
    (S : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → ℝ) :
    hsmSpace n d S h =
      {ψ | ∃ ξ : MultiIndex n (d + 1) → ℝ, ψ = smoothSurrogate ξ + heavisideSum S h} := by
  ext ψ
  simp only [mem_hsmSpace_iff, mem_ofPred]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨ξ, rfl, -⟩ := existsUnique_smoothSurrogatePoly hQ
    exact ⟨ξ, by rw [smoothSurrogate_def]⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨smoothSurrogatePoly ξ, smoothSurrogatePoly_mem_restrictDegree ξ,
      by rw [smoothSurrogate_def]⟩

/-! ### Rescaled Gauss-Legendre grids and tensor-product quadrature -/

/-- Rescaled 1D Gauss-Legendre nodes on $(-1, 1)$. -/
noncomputable def spatialLegendreNodes (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  -1 + 2 * Quadrature.gaussLegendreUnitNodes n j

theorem spatialLegendreNodes_def (n : ℕ) :
    spatialLegendreNodes n = fun j ↦ -1 + 2 * Quadrature.gaussLegendreUnitNodes n j := by
  rfl

@[simp]
theorem spatialLegendreNodes_apply (n : ℕ) (j : Fin (n + 1)) :
    spatialLegendreNodes n j = -1 + 2 * Quadrature.gaussLegendreUnitNodes n j := by
  rfl

theorem strictMono_spatialLegendreNodes (n : ℕ) : StrictMono (spatialLegendreNodes n) := by
  intro i j hij
  have h := Quadrature.strictMono_gaussLegendreUnitNodes n hij
  simp only [spatialLegendreNodes_apply]
  linarith

theorem injective_spatialLegendreNodes (n : ℕ) : Function.Injective (spatialLegendreNodes n) :=
  (strictMono_spatialLegendreNodes n).injective

theorem spatialLegendreNodes_mem_Ioo (n : ℕ) (j : Fin (n + 1)) :
    spatialLegendreNodes n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo n j
  simp only [spatialLegendreNodes_apply, mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-- Rescaled 1D Gauss-Legendre quadrature weights on $(-1, 1)$. -/
noncomputable def spatialLegendreWeights (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule n).weights j

theorem spatialLegendreWeights_def (n : ℕ) :
    spatialLegendreWeights n = fun j ↦ 2 * (Quadrature.gaussLegendreUnitRule n).weights j := by
  rfl

@[simp]
theorem spatialLegendreWeights_apply (n : ℕ) (j : Fin (n + 1)) :
    spatialLegendreWeights n j = 2 * (Quadrature.gaussLegendreUnitRule n).weights j := by
  rfl

theorem spatialLegendreWeights_pos (n : ℕ) (j : Fin (n + 1)) :
    0 < spatialLegendreWeights n j := by
  have hpos := (Quadrature.UnitRule.isPositive_iff (Quadrature.gaussLegendreUnitRule n)).mp
    (Quadrature.isPositive_gaussLegendreUnitRule n) j
  simp only [spatialLegendreWeights_apply]
  linarith

theorem sum_spatialLegendreWeights (n : ℕ) :
    ∑ j : Fin (n + 1), spatialLegendreWeights n j = 2 := by
  simp only [spatialLegendreWeights_apply, ← Finset.mul_sum]
  rw [(Quadrature.isExactOfDegree_gaussLegendreUnitRule n).sum_weights, mul_one]

/-- Exactness of the $(n + 1)$-point spatial Gauss-Legendre quadrature on $(-1, 1)$ for
univariate polynomials of degree at most $2n + 1$. -/
theorem spatialLegendreQuadrature_exact {n : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * n + 1) :
    ∑ j : Fin (n + 1), spatialLegendreWeights n j * p.eval (spatialLegendreNodes n j) =
      ∫ x in Set.Ioo (-1 : ℝ) 1, p.eval x := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly (-1) 2 hp
  rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLegendreUnitRule_nodes] at hex
  simp only [smul_eq_mul, Finset.mul_sum, ← mul_assoc] at hex
  have hnum : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [hnum, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hex
  simpa [spatialLegendreWeights_apply, spatialLegendreNodes_apply] using hex

/-- Rescaled 1D Gauss-Legendre nodes on $(0, T)$. -/
noncomputable def temporalLegendreNodes (n : ℕ) (T : ℝ) (j : Fin (n + 1)) : ℝ :=
  T * Quadrature.gaussLegendreUnitNodes n j

theorem temporalLegendreNodes_def (n : ℕ) (T : ℝ) :
    temporalLegendreNodes n T = fun j ↦ T * Quadrature.gaussLegendreUnitNodes n j := by
  rfl

@[simp]
theorem temporalLegendreNodes_apply (n : ℕ) (T : ℝ) (j : Fin (n + 1)) :
    temporalLegendreNodes n T j = T * Quadrature.gaussLegendreUnitNodes n j := by
  rfl

theorem strictMono_temporalLegendreNodes {n : ℕ} {T : ℝ} (hT : 0 < T) :
    StrictMono (temporalLegendreNodes n T) := by
  intro i j hij
  simp only [temporalLegendreNodes_apply]
  exact mul_lt_mul_of_pos_left (Quadrature.strictMono_gaussLegendreUnitNodes n hij) hT

theorem injective_temporalLegendreNodes {n : ℕ} {T : ℝ} (hT : 0 < T) :
    Function.Injective (temporalLegendreNodes n T) :=
  (strictMono_temporalLegendreNodes hT).injective

theorem temporalLegendreNodes_mem_Ioo {n : ℕ} {T : ℝ} (hT : 0 < T) (j : Fin (n + 1)) :
    temporalLegendreNodes n T j ∈ Set.Ioo 0 T := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo n j
  simp only [temporalLegendreNodes_apply, mem_Ioo]
  exact ⟨mul_pos hT h0, by nlinarith⟩

/-- Rescaled 1D Gauss-Legendre quadrature weights on $(0, T)$. -/
noncomputable def temporalLegendreWeights (n : ℕ) (T : ℝ) (j : Fin (n + 1)) : ℝ :=
  T * (Quadrature.gaussLegendreUnitRule n).weights j

theorem temporalLegendreWeights_def (n : ℕ) (T : ℝ) :
    temporalLegendreWeights n T = fun j ↦ T * (Quadrature.gaussLegendreUnitRule n).weights j := by
  rfl

@[simp]
theorem temporalLegendreWeights_apply (n : ℕ) (T : ℝ) (j : Fin (n + 1)) :
    temporalLegendreWeights n T j = T * (Quadrature.gaussLegendreUnitRule n).weights j := by
  rfl

theorem temporalLegendreWeights_pos {n : ℕ} {T : ℝ} (hT : 0 < T) (j : Fin (n + 1)) :
    0 < temporalLegendreWeights n T j := by
  have hpos := (Quadrature.UnitRule.isPositive_iff (Quadrature.gaussLegendreUnitRule n)).mp
    (Quadrature.isPositive_gaussLegendreUnitRule n) j
  simp only [temporalLegendreWeights_apply]
  exact mul_pos hT hpos

/-- Exactness of the $(n + 1)$-point temporal Gauss-Legendre quadrature on $(0, T)$ for
univariate polynomials of degree at most $2n + 1$. -/
theorem temporalLegendreQuadrature_exact {n : ℕ} {T : ℝ} (hT : 0 < T) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * n + 1) :
    ∑ j : Fin (n + 1), temporalLegendreWeights n T j * p.eval (temporalLegendreNodes n T j) =
      ∫ t in Set.Ioo 0 T, p.eval t := by
  have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly 0 T hp
  rw [Quadrature.UnitRule.evalInterval_apply, Quadrature.gaussLegendreUnitRule_nodes] at hex
  simp only [zero_add, smul_eq_mul, Finset.mul_sum, ← mul_assoc] at hex
  rw [intervalIntegral.integral_of_le hT.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hex
  simpa [temporalLegendreWeights_apply, temporalLegendreNodes_apply] using hex

/-- Coordinatewise 1D Gauss-Legendre node families for $\mathcal{B} = (-1, 1)^d \times (0, T)$. -/
noncomputable def spaceTimeLegendreCoordNodes (n d : ℕ) (T : ℝ) :
    Fin (d + 1) → Fin (n + 1) → ℝ :=
  Fin.lastCases (temporalLegendreNodes n T) (fun _ ↦ spatialLegendreNodes n)

theorem spaceTimeLegendreCoordNodes_def (n d : ℕ) (T : ℝ) :
    spaceTimeLegendreCoordNodes n d T =
      Fin.lastCases (temporalLegendreNodes n T) (fun _ ↦ spatialLegendreNodes n) := by
  rfl

@[simp]
theorem spaceTimeLegendreCoordNodes_castSucc (n d : ℕ) (T : ℝ) (i : Fin d) :
    spaceTimeLegendreCoordNodes n d T i.castSucc = spatialLegendreNodes n := by
  simp [spaceTimeLegendreCoordNodes]

@[simp]
theorem spaceTimeLegendreCoordNodes_last (n d : ℕ) (T : ℝ) :
    spaceTimeLegendreCoordNodes n d T (Fin.last d) = temporalLegendreNodes n T := by
  simp [spaceTimeLegendreCoordNodes]

theorem injective_spaceTimeLegendreCoordNodes {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (j : Fin (d + 1)) :
    Function.Injective (spaceTimeLegendreCoordNodes n d T j) := by
  refine Fin.lastCases ?_ ?_ j
  · simpa using injective_temporalLegendreNodes hT
  · intro i
    simpa using injective_spatialLegendreNodes n

/-- Coordinatewise 1D Gauss-Legendre weight families for $\mathcal{B} = (-1, 1)^d \times
(0, T)$. -/
noncomputable def spaceTimeLegendreCoordWeights (n d : ℕ) (T : ℝ) :
    Fin (d + 1) → Fin (n + 1) → ℝ :=
  Fin.lastCases (temporalLegendreWeights n T) (fun _ ↦ spatialLegendreWeights n)

theorem spaceTimeLegendreCoordWeights_def (n d : ℕ) (T : ℝ) :
    spaceTimeLegendreCoordWeights n d T =
      Fin.lastCases (temporalLegendreWeights n T) (fun _ ↦ spatialLegendreWeights n) := by
  rfl

@[simp]
theorem spaceTimeLegendreCoordWeights_castSucc (n d : ℕ) (T : ℝ) (i : Fin d) :
    spaceTimeLegendreCoordWeights n d T i.castSucc = spatialLegendreWeights n := by
  simp [spaceTimeLegendreCoordWeights]

@[simp]
theorem spaceTimeLegendreCoordWeights_last (n d : ℕ) (T : ℝ) :
    spaceTimeLegendreCoordWeights n d T (Fin.last d) = temporalLegendreWeights n T := by
  simp [spaceTimeLegendreCoordWeights]

/-- Space-time Gauss-Legendre tensor-product grid $P_{n, d+1} = P_{n, d} \times P_T \subseteq
\mathcal{B}$. -/
noncomputable def spaceTimeLegendreGrid (n d : ℕ) (T : ℝ) (α : MultiIndex n (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  tensorGridNode (spaceTimeLegendreCoordNodes n d T) α

theorem spaceTimeLegendreGrid_def (n d : ℕ) (T : ℝ) :
    spaceTimeLegendreGrid n d T = tensorGridNode (spaceTimeLegendreCoordNodes n d T) := by
  rfl

@[simp]
theorem spaceTimeLegendreGrid_apply (n d : ℕ) (T : ℝ) (α : MultiIndex n (d + 1))
    (j : Fin (d + 1)) :
    spaceTimeLegendreGrid n d T α j = spaceTimeLegendreCoordNodes n d T j (α j) := by
  rw [spaceTimeLegendreGrid_def, tensorGridNode_apply]

theorem spaceTimeLegendreGrid_mem_spaceTimeBox {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (α : MultiIndex n (d + 1)) :
    spaceTimeLegendreGrid n d T α ∈ spaceTimeBox d T := by
  rw [mem_spaceTimeBox_iff, mem_openCube_iff, timeProj_apply]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa using spatialLegendreNodes_mem_Ioo n (α i.castSucc)
  · simpa using temporalLegendreNodes_mem_Ioo hT (α (Fin.last d))

theorem injective_spaceTimeLegendreGrid {n d : ℕ} {T : ℝ} (hT : 0 < T) :
    Function.Injective (spaceTimeLegendreGrid n d T) := by
  intro α β h
  ext j
  have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z j) h
  exact congrArg Fin.val (injective_spaceTimeLegendreCoordNodes hT j (by simpa using hj))

/-- Space-time tensor-product Lagrange basis polynomial $L_\alpha \in \Pi_{n, d+1}$ associated to
$P_{n, d+1}$. -/
noncomputable def spaceTimeLagrangePoly (n d : ℕ) (T : ℝ) (α : MultiIndex n (d + 1)) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  lagrangeBasisPoly (spaceTimeLegendreCoordNodes n d T) α

theorem spaceTimeLagrangePoly_def (n d : ℕ) (T : ℝ) :
    spaceTimeLagrangePoly n d T = lagrangeBasisPoly (spaceTimeLegendreCoordNodes n d T) := by
  rfl

theorem spaceTimeLagrangePoly_mem_restrictDegree {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (α : MultiIndex n (d + 1)) :
    spaceTimeLagrangePoly n d T α ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n :=
  lagrangeBasisPoly_mem_restrictDegree (injective_spaceTimeLegendreCoordNodes hT) α

theorem evalPoly_spaceTimeLagrangePoly_grid {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (α β : MultiIndex n (d + 1)) :
    evalPoly (spaceTimeLagrangePoly n d T α) (spaceTimeLegendreGrid n d T β) =
      if α = β then 1 else 0 :=
  evalPoly_lagrangeBasisPoly_tensorGridNode (injective_spaceTimeLegendreCoordNodes hT) α β

/-- Space-time tensor-product Gauss-Legendre quadrature weight $\omega_\alpha$ on
$\mathcal{B}$. -/
noncomputable def spaceTimeLegendreWeight (n d : ℕ) (T : ℝ) (α : MultiIndex n (d + 1)) : ℝ :=
  ∏ j : Fin (d + 1), spaceTimeLegendreCoordWeights n d T j (α j)

theorem spaceTimeLegendreWeight_def (n d : ℕ) (T : ℝ) :
    spaceTimeLegendreWeight n d T =
      fun α ↦ ∏ j : Fin (d + 1), spaceTimeLegendreCoordWeights n d T j (α j) := by
  rfl

theorem spaceTimeLegendreWeight_apply (n d : ℕ) (T : ℝ) (α : MultiIndex n (d + 1)) :
    spaceTimeLegendreWeight n d T α =
      ∏ j : Fin (d + 1), spaceTimeLegendreCoordWeights n d T j (α j) := by
  rfl

theorem spaceTimeLegendreWeight_pos {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (α : MultiIndex n (d + 1)) :
    0 < spaceTimeLegendreWeight n d T α := by
  rw [spaceTimeLegendreWeight_apply]
  refine Finset.prod_pos fun j _ ↦ ?_
  refine Fin.lastCases ?_ ?_ j
  · simpa using temporalLegendreWeights_pos hT (α (Fin.last d))
  · intro i
    simpa using spatialLegendreWeights_pos n (α i.castSucc)

private def spaceTimeCoordInterval (d : ℕ) (T : ℝ) : Fin (d + 1) → Set ℝ :=
  Fin.lastCases (Set.Ioo 0 T) (fun _ ↦ Set.Ioo (-1 : ℝ) 1)

private lemma mem_spaceTimeBox_iff_forall_coord {d : ℕ} {T : ℝ}
    {z : EuclideanSpace ℝ (Fin (d + 1))} :
    z ∈ spaceTimeBox d T ↔ ∀ j : Fin (d + 1), z j ∈ spaceTimeCoordInterval d T j := by
  rw [mem_spaceTimeBox_iff, mem_openCube_iff, timeProj_apply]
  constructor
  · rintro ⟨hx, ht⟩ j
    refine Fin.lastCases ?_ ?_ j
    · simpa [spaceTimeCoordInterval] using ht
    · intro i
      simpa [spaceTimeCoordInterval] using hx i
  · intro hj
    exact ⟨fun i ↦ by simpa [spaceTimeCoordInterval] using hj i.castSucc,
      by simpa [spaceTimeCoordInterval] using hj (Fin.last d)⟩

private lemma coordQuadrature_exact_pow {n d : ℕ} {T : ℝ} (hT : 0 < T) (j : Fin (d + 1))
    {e : ℕ} (he : e ≤ 2 * n + 1) :
    ∑ k : Fin (n + 1),
        spaceTimeLegendreCoordWeights n d T j k *
          (spaceTimeLegendreCoordNodes n d T j k) ^ e =
      ∫ u in spaceTimeCoordInterval d T j, u ^ e := by
  have hp : (Polynomial.X ^ e : Polynomial ℝ).natDegree ≤ 2 * n + 1 := by
    simpa using he
  refine Fin.lastCases ?_ ?_ j
  · simpa [spaceTimeCoordInterval] using temporalLegendreQuadrature_exact hT hp
  · intro i
    simpa [spaceTimeCoordInterval] using spatialLegendreQuadrature_exact hp

private lemma measurableSet_spaceTimeCoordInterval (d : ℕ) (T : ℝ) (j : Fin (d + 1)) :
    MeasurableSet (spaceTimeCoordInterval d T j) := by
  refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [spaceTimeCoordInterval]

private lemma integral_spaceTimeBox_prod_pow {d : ℕ} (T : ℝ) (e : Fin (d + 1) → ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin (d + 1)) in (spaceTimeBox d T : Set _),
        (∏ j : Fin (d + 1), (z j) ^ e j) =
      ∏ j : Fin (d + 1), ∫ u in spaceTimeCoordInterval d T j, u ^ e j := by
  classical
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  let em := MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
  have hmp' : MeasurePreserving em volume volume := hmp.symm
  have hpre : em ⁻¹' (spaceTimeBox d T : Set _) = Set.univ.pi (spaceTimeCoordInterval d T) := by
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_spaceTimeBox_iff_forall_coord,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [← hmp'.setIntegral_preimage_emb em.measurableEmbedding _ (spaceTimeBox d T : Set _), hpre]
  rw [← integral_indicator (MeasurableSet.univ_pi (measurableSet_spaceTimeCoordInterval d T))]
  have hind :
      (Set.univ.pi (spaceTimeCoordInterval d T)).indicator
          (fun y : Fin (d + 1) → ℝ ↦ ∏ j : Fin (d + 1), (em y j) ^ e j) =
        fun y : Fin (d + 1) → ℝ ↦
          ∏ j : Fin (d + 1),
            (spaceTimeCoordInterval d T j).indicator (fun u : ℝ ↦ u ^ e j) (y j) := by
    ext y
    by_cases hy : y ∈ Set.univ.pi (spaceTimeCoordInterval d T)
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hy j trivial)]
      rfl
    · rw [Set.indicator_of_notMem hy]
      have hex : ∃ j : Fin (d + 1), y j ∉ spaceTimeCoordInterval d T j := by
        by_contra hall
        push Not at hall
        exact hy fun j _ ↦ hall j
      obtain ⟨j₀, hj₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀)
        (Set.indicator_of_notMem hj₀ (fun u : ℝ ↦ u ^ e j₀))).symm
  rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_indicator (measurableSet_spaceTimeCoordInterval d T j)

private lemma integrableOn_evalPoly_spaceTimeBox {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    IntegrableOn (evalPoly P) (spaceTimeBox d T) volume := by
  have hcomp : IntegrableOn (evalPoly P) (closedSpaceTimeBox d T) volume :=
    (contDiff_evalPoly (k := 0) P).continuous.continuousOn.integrableOn_compact
      (isCompact_closedSpaceTimeBox d hT)
  exact hcomp.mono_set (spaceTimeBox_subset_closedSpaceTimeBox d T)

private lemma integrableOn_and_setIntegral_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m) → ℝ) (A : Set (EuclideanSpace ℝ (Fin m)))
    (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun z ↦ ∑ i ∈ s, f i z) A volume ∧
      ∫ z in A, (∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in A, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert a s ha ih =>
    obtain ⟨hint_s, hsum_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hfn : (fun z ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨ha_int.add hint_s, by rw [MeasureTheory.integral_add ha_int hint_s, hsum_s]⟩

/-- Exactness of the space-time tensor-product Gauss-Legendre quadrature on $\mathcal{B} = \Omega
\times (0, T)$ for all polynomials $P \in \Pi_{2n+1, d+1}$. -/
theorem spaceTimeQuadrature_exact {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ (2 * n + 1)) :
    ∑ α : MultiIndex n (d + 1),
        spaceTimeLegendreWeight n d T α * evalPoly P (spaceTimeLegendreGrid n d T α) =
      ∫ z in spaceTimeBox d T, evalPoly P z := by
  let b := canonicalBasis (2 * n + 1) (d + 1)
  have hrepr : P = ∑ γ : MultiIndex (2 * n + 1) (d + 1),
      b.repr ⟨P, hP⟩ γ • canonicalBasisPoly γ := by
    have h := congrArg Subtype.val (b.sum_repr ⟨P, hP⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, coe_canonicalBasis_apply, b] at h ⊢
    exact h
  have hmon : ∀ γ : MultiIndex (2 * n + 1) (d + 1),
      ∑ α : MultiIndex n (d + 1),
          spaceTimeLegendreWeight n d T α *
            evalPoly (canonicalBasisPoly γ) (spaceTimeLegendreGrid n d T α) =
        ∫ z in spaceTimeBox d T, evalPoly (canonicalBasisPoly γ) z := by
    intro γ
    simp only [spaceTimeLegendreWeight_apply, evalPoly_canonicalBasisPoly,
      spaceTimeLegendreGrid_apply, ← Finset.prod_mul_distrib]
    have hprod := (Fintype.prod_sum (fun (j : Fin (d + 1)) (k : Fin (n + 1)) ↦
      spaceTimeLegendreCoordWeights n d T j k *
        spaceTimeLegendreCoordNodes n d T j k ^ (γ j).val)).symm
    rw [hprod, integral_spaceTimeBox_prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact coordQuadrature_exact_pow hT j (Nat.le_of_lt_succ (γ j).isLt)
  rw [hrepr]
  simp only [evalPoly_finset_sum, evalPoly_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [(integrableOn_and_setIntegral_finset_sum Finset.univ
    (fun γ z ↦ b.repr ⟨P, hP⟩ γ * evalPoly (canonicalBasisPoly γ) z) (spaceTimeBox d T)
    fun γ _ ↦ (integrableOn_evalPoly_spaceTimeBox hT.le (canonicalBasisPoly γ)).const_mul _).2]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpull :
      ∑ x : MultiIndex n (d + 1),
          spaceTimeLegendreWeight n d T x *
            (b.repr ⟨P, hP⟩ γ * evalPoly (canonicalBasisPoly γ) (spaceTimeLegendreGrid n d T x)) =
        b.repr ⟨P, hP⟩ γ *
          ∑ x : MultiIndex n (d + 1),
            spaceTimeLegendreWeight n d T x *
              evalPoly (canonicalBasisPoly γ) (spaceTimeLegendreGrid n d T x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hpull, hmon γ, MeasureTheory.integral_const_mul]

private lemma mul_mem_restrictDegree {σ : Type*} {m₁ m₂ : ℕ} {P Q : MvPolynomial σ ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree σ ℝ m₁)
    (hQ : Q ∈ MvPolynomial.restrictDegree σ ℝ m₂) :
    P * Q ∈ MvPolynomial.restrictDegree σ ℝ (m₁ + m₂) := by
  classical
  rw [MvPolynomial.mem_restrictDegree] at hP hQ ⊢
  intro s hs i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hs)
  exact Nat.add_le_add (hP a ha i) (hQ b hb i)

private lemma restrictDegree_mono {σ : Type*} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {P : MvPolynomial σ ℝ} (hP : P ∈ MvPolynomial.restrictDegree σ ℝ m₁) :
    P ∈ MvPolynomial.restrictDegree σ ℝ m₂ := by
  rw [MvPolynomial.mem_restrictDegree] at hP ⊢
  exact fun s hs i ↦ (hP s hs i).trans hm

/-- $L^2(\mathcal{B})$ orthogonality of the space-time Gauss-Legendre Lagrange basis polynomials
and equality of the diagonal inner products with the Gauss-Legendre weights $\omega_\alpha$. -/
theorem integral_spaceTimeLagrangePoly_mul {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (α β : MultiIndex n (d + 1)) :
    ∫ z in spaceTimeBox d T,
        evalPoly (spaceTimeLagrangePoly n d T α) z *
          evalPoly (spaceTimeLagrangePoly n d T β) z =
      if α = β then spaceTimeLegendreWeight n d T α else 0 := by
  have hprod_mem :
      spaceTimeLagrangePoly n d T α * spaceTimeLagrangePoly n d T β ∈
        MvPolynomial.restrictDegree (Fin (d + 1)) ℝ (2 * n + 1) :=
    restrictDegree_mono (by omega : n + n ≤ 2 * n + 1)
      (mul_mem_restrictDegree (spaceTimeLagrangePoly_mem_restrictDegree hT α)
        (spaceTimeLagrangePoly_mem_restrictDegree hT β))
  have heq :
      (∫ z in spaceTimeBox d T,
          evalPoly (spaceTimeLagrangePoly n d T α) z *
            evalPoly (spaceTimeLagrangePoly n d T β) z) =
        ∫ z in spaceTimeBox d T,
          evalPoly (spaceTimeLagrangePoly n d T α * spaceTimeLagrangePoly n d T β) z := by
    simp only [evalPoly_mul]
  rw [heq, ← spaceTimeQuadrature_exact hT hprod_mem]
  simp only [evalPoly_mul, evalPoly_spaceTimeLagrangePoly_grid hT]
  split_ifs with hαβ
  · subst hαβ
    have hterm : ∀ γ : MultiIndex n (d + 1),
        spaceTimeLegendreWeight n d T γ *
            ((if α = γ then (1 : ℝ) else 0) * (if α = γ then 1 else 0)) =
          if γ = α then spaceTimeLegendreWeight n d T α else 0 := by
      intro γ
      by_cases hγα : γ = α
      · subst hγα; simp
      · have hαγ : α ≠ γ := Ne.symm hγα
        simp [hγα, hαγ]
    simp_rw [hterm]
    simp
  · refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hαγ : α = γ
    · subst hαγ
      simp [Ne.symm hαβ]
    · simp [hαγ]

/-- Each space-time Gauss-Legendre weight equals the squared $L^2(\mathcal{B})$ norm of the
corresponding Lagrange basis polynomial: $\omega_\alpha = \|L_\alpha\|_{L^2(\mathcal{B})}^2$. -/
theorem spaceTimeLegendreWeight_eq_integral_sq {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (α : MultiIndex n (d + 1)) :
    spaceTimeLegendreWeight n d T α =
      ∫ z in spaceTimeBox d T, (evalPoly (spaceTimeLagrangePoly n d T α) z) ^ 2 := by
  simpa [sq] using (integral_spaceTimeLagrangePoly_mul hT α α).symm

/-! ### Polynomial differentiation matrices and Sobolev cubatures -/

/-- Iterated partial derivative $\partial^\beta P$ of an $m$-variate polynomial with respect to a
multi-index $\beta \in \mathbb{N}^m$. -/
noncomputable def iteratedPDeriv {m : ℕ} (β : Fin m → ℕ) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  (List.finRange m).foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[β i] Q) P

theorem iteratedPDeriv_def {m : ℕ} (β : Fin m → ℕ) (P : MvPolynomial (Fin m) ℝ) :
    iteratedPDeriv β P =
      (List.finRange m).foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[β i] Q) P := by
  rfl

@[simp]
theorem iteratedPDeriv_zero {m : ℕ} (P : MvPolynomial (Fin m) ℝ) :
    iteratedPDeriv 0 P = P := by
  rw [iteratedPDeriv_def]
  have hfold : ∀ (l : List (Fin m)) (Q : MvPolynomial (Fin m) ℝ),
      l.foldl (fun R i ↦ (MvPolynomial.pderiv i)^[(0 : Fin m → ℕ) i] R) Q = Q := by
    intro l
    induction l with
    | nil => intro Q; rfl
    | cons a l ih => intro Q; exact ih Q
  exact hfold (List.finRange m) P

private lemma pderiv_mem_restrictDegree {m n : ℕ} (i : Fin m) {P : MvPolynomial (Fin m) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin m) ℝ n) :
    MvPolynomial.pderiv i P ∈ MvPolynomial.restrictDegree (Fin m) ℝ n := by
  rw [MvPolynomial.mem_restrictDegree] at hP ⊢
  intro s hs j
  have hcoeff : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hsupp : s + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro hzero
    simp [hzero] at hcoeff
  exact (Nat.le_add_right (s j) _).trans (hP _ hsupp j)

private lemma iterate_pderiv_mem_restrictDegree {m n : ℕ} (i : Fin m) (k : ℕ)
    {P : MvPolynomial (Fin m) ℝ} (hP : P ∈ MvPolynomial.restrictDegree (Fin m) ℝ n) :
    (MvPolynomial.pderiv i)^[k] P ∈ MvPolynomial.restrictDegree (Fin m) ℝ n := by
  induction k generalizing P with
  | zero => exact hP
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (pderiv_mem_restrictDegree i hP)

/-- Iterated partial differentiation preserves $\Pi_{n, m}$. -/
theorem iteratedPDeriv_mem_restrictDegree {m n : ℕ} (β : Fin m → ℕ)
    {P : MvPolynomial (Fin m) ℝ} (hP : P ∈ MvPolynomial.restrictDegree (Fin m) ℝ n) :
    iteratedPDeriv β P ∈ MvPolynomial.restrictDegree (Fin m) ℝ n := by
  rw [iteratedPDeriv_def]
  have hfold : ∀ (l : List (Fin m)) {Q : MvPolynomial (Fin m) ℝ},
      Q ∈ MvPolynomial.restrictDegree (Fin m) ℝ n →
        l.foldl (fun R i ↦ (MvPolynomial.pderiv i)^[β i] R) Q ∈
          MvPolynomial.restrictDegree (Fin m) ℝ n := by
    intro l
    induction l with
    | nil => intro Q hQ; exact hQ
    | cons i l ih => intro Q hQ; exact ih (iterate_pderiv_mem_restrictDegree i (β i) hQ)
  exact hfold (List.finRange m) hP

private lemma hasDerivAt_evalPoly_coord {m : ℕ} (i : Fin m) (P : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun t : ℝ ↦ evalPoly P (z + t • EuclideanSpace.single i 1))
      (evalPoly (MvPolynomial.pderiv i P) z) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun t : ℝ ↦ evalPoly (MvPolynomial.C c) (z + t • EuclideanSpace.single i 1)) =
        fun _ : ℝ ↦ c := by
      ext t; simp
    rw [hfn, MvPolynomial.pderiv_C, evalPoly_zero]
    exact hasDerivAt_const (0 : ℝ) c
  | add p q hp hq =>
    have hfn : (fun t : ℝ ↦ evalPoly (p + q) (z + t • EuclideanSpace.single i 1)) =
        (fun t : ℝ ↦ evalPoly p (z + t • EuclideanSpace.single i 1)) +
          fun t : ℝ ↦ evalPoly q (z + t • EuclideanSpace.single i 1) := by
      ext t; simp
    rw [hfn, map_add, evalPoly_add]
    exact hp.add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t : ℝ ↦ (z + t • EuclideanSpace.single i (1 : ℝ)) j)
        (evalPoly (MvPolynomial.pderiv i (MvPolynomial.X j)) z) 0 := by
      have hd := ((hasDerivAt_id (0 : ℝ)).mul_const
        (EuclideanSpace.single i (1 : ℝ) j)).const_add (z j)
      rw [one_mul] at hd
      have hlin : (fun t : ℝ ↦ (z + t • EuclideanSpace.single i (1 : ℝ)) j) =
          fun t : ℝ ↦ z j + id t * EuclideanSpace.single i (1 : ℝ) j := by
        ext t; simp
      rw [hlin]
      have hval : EuclideanSpace.single i (1 : ℝ) j =
          evalPoly (MvPolynomial.pderiv i (MvPolynomial.X j)) z := by
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
      rwa [← hval]
    have hfn2 :
        (fun t : ℝ ↦ evalPoly (p * MvPolynomial.X j) (z + t • EuclideanSpace.single i 1)) =
          (fun t : ℝ ↦ evalPoly p (z + t • EuclideanSpace.single i 1)) *
            fun t : ℝ ↦ (z + t • EuclideanSpace.single i (1 : ℝ)) j := by
      ext t; simp
    have hder2 : evalPoly (MvPolynomial.pderiv i (p * MvPolynomial.X j)) z =
        evalPoly (MvPolynomial.pderiv i p) z *
            (z + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) j +
          evalPoly p (z + (0 : ℝ) • EuclideanSpace.single i 1) *
            evalPoly (MvPolynomial.pderiv i (MvPolynomial.X j)) z := by
      simp [Derivation.leibniz, smul_eq_mul]
      ring
    rw [hfn2, hder2]
    exact hp.mul hj

/-- Evaluating the algebraic partial derivative $\partial_i P$ at $z \in \mathbb{R}^m$ coincides
with the directional derivative of `evalPoly P` along the $i$-th standard basis vector. -/
theorem evalPoly_pderiv_eq_lineDeriv {m : ℕ} (i : Fin m) (P : MvPolynomial (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    evalPoly (MvPolynomial.pderiv i P) z =
      lineDeriv ℝ (evalPoly P) z (EuclideanSpace.single i 1) := by
  have hld : HasLineDerivAt ℝ (evalPoly P) (evalPoly (MvPolynomial.pderiv i P) z) z
      (EuclideanSpace.single i 1) :=
    hasDerivAt_evalPoly_coord i P z
  exact hld.lineDeriv.symm

private lemma pderiv_comm {m : ℕ} (i j : Fin m) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    have hpi : MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.X k :
        MvPolynomial (Fin m) ℝ)) = 0 := by
      by_cases hik : i = k <;> simp [MvPolynomial.pderiv_X, hik]
    have hpj : MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.X k :
        MvPolynomial (Fin m) ℝ)) = 0 := by
      by_cases hjk : j = k <;> simp [MvPolynomial.pderiv_X, hjk]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, hpi, hpj, mul_zero]
    ring

private lemma commute_iterate_pderiv {m : ℕ} (i j : Fin m) (a b : ℕ) :
    Function.Commute ((MvPolynomial.pderiv i : MvPolynomial (Fin m) ℝ → _)^[a])
      ((MvPolynomial.pderiv j : MvPolynomial (Fin m) ℝ → _)^[b]) := by
  have hc : Function.Commute (MvPolynomial.pderiv i : MvPolynomial (Fin m) ℝ → _)
      (MvPolynomial.pderiv j) := pderiv_comm i j
  exact (hc.iterate_left a).iterate_right b

private lemma foldl_cons_iterate_pderiv {m : ℕ} (β : Fin m → ℕ) (a : Fin m) (l : List (Fin m))
    (P : MvPolynomial (Fin m) ℝ) :
    (a :: l).foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[β i] Q) P =
      (MvPolynomial.pderiv a)^[β a]
        (l.foldl (fun Q i ↦ (MvPolynomial.pderiv i)^[β i] Q) P) := by
  induction l generalizing P with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [commute_iterate_pderiv b a (β b) (β a) P]
    exact ih ((MvPolynomial.pderiv b)^[β b] P)

/-- Diagonal Gauss-Legendre weight matrix $\mathbb{W}_{n, d+1} =
\mathrm{diag}(\{\omega_\alpha\}_{\alpha \in A_{n, d+1}})$. -/
noncomputable def weightMatrix (n d : ℕ) (T : ℝ) :
    Matrix (MultiIndex n (d + 1)) (MultiIndex n (d + 1)) ℝ :=
  Matrix.diagonal (spaceTimeLegendreWeight n d T)

theorem weightMatrix_def (n d : ℕ) (T : ℝ) :
    weightMatrix n d T = Matrix.diagonal (spaceTimeLegendreWeight n d T) := by
  rfl

/-- Coordinate polynomial differentiation matrix $(\mathbb{D}_i)_{\alpha, \gamma} =
(\partial_i L_\gamma)(p_\alpha)$ with respect to the space-time Lagrange basis. -/
noncomputable def coordDiffMatrix (n d : ℕ) (T : ℝ) (i : Fin (d + 1)) :
    Matrix (MultiIndex n (d + 1)) (MultiIndex n (d + 1)) ℝ :=
  Matrix.of fun α γ ↦
    evalPoly (MvPolynomial.pderiv i (spaceTimeLagrangePoly n d T γ))
      (spaceTimeLegendreGrid n d T α)

theorem coordDiffMatrix_def (n d : ℕ) (T : ℝ) (i : Fin (d + 1)) :
    coordDiffMatrix n d T i =
      Matrix.of fun α γ ↦
        evalPoly (MvPolynomial.pderiv i (spaceTimeLagrangePoly n d T γ))
          (spaceTimeLegendreGrid n d T α) := by
  rfl

@[simp]
theorem coordDiffMatrix_apply (n d : ℕ) (T : ℝ) (i : Fin (d + 1))
    (α γ : MultiIndex n (d + 1)) :
    coordDiffMatrix n d T i α γ =
      evalPoly (MvPolynomial.pderiv i (spaceTimeLagrangePoly n d T γ))
        (spaceTimeLegendreGrid n d T α) := by
  rfl

/-- Multi-index polynomial differentiation matrix $\mathbb{D}^\beta = \prod_{i=1}^{d+1}
\mathbb{D}_i^{\beta_i}$. -/
noncomputable def multiDiffMatrix (n d : ℕ) (T : ℝ) (β : Fin (d + 1) → ℕ) :
    Matrix (MultiIndex n (d + 1)) (MultiIndex n (d + 1)) ℝ :=
  ((List.finRange (d + 1)).map fun i ↦ coordDiffMatrix n d T i ^ β i).prod

theorem multiDiffMatrix_def (n d : ℕ) (T : ℝ) (β : Fin (d + 1) → ℕ) :
    multiDiffMatrix n d T β =
      ((List.finRange (d + 1)).map fun i ↦ coordDiffMatrix n d T i ^ β i).prod := by
  rfl

@[simp]
theorem multiDiffMatrix_zero (n d : ℕ) (T : ℝ) :
    multiDiffMatrix n d T 0 = 1 := by
  rw [multiDiffMatrix_def]
  have hones : ∀ l : List (Fin (d + 1)),
      (l.map fun i ↦ coordDiffMatrix n d T i ^ (0 : Fin (d + 1) → ℕ) i).prod = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      simp
  exact hones (List.finRange (d + 1))

/-- Nodal evaluation vector $\mathfrak{u} = u(P_{n, d+1}) \in \mathbb{R}^{A_{n, d+1}}$. -/
noncomputable def nodalEvalVec (n d : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    MultiIndex n (d + 1) → ℝ :=
  fun α ↦ u (spaceTimeLegendreGrid n d T α)

theorem nodalEvalVec_def (n d : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    nodalEvalVec n d T u = fun α ↦ u (spaceTimeLegendreGrid n d T α) := by
  rfl

@[simp]
theorem nodalEvalVec_apply (n d : ℕ) (T : ℝ) (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (α : MultiIndex n (d + 1)) :
    nodalEvalVec n d T u α = u (spaceTimeLegendreGrid n d T α) := by
  rfl

private lemma coordDiffMatrix_mulVec_nodalEvalVec {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (i : Fin (d + 1)) {Q : MvPolynomial (Fin (d + 1)) ℝ}
    (hQ : Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n) :
    coordDiffMatrix n d T i *ᵥ nodalEvalVec n d T (evalPoly Q) =
      nodalEvalVec n d T (evalPoly (MvPolynomial.pderiv i Q)) := by
  have hexp := eq_sum_evalPoly_lagrangeBasisPoly (injective_spaceTimeLegendreCoordNodes hT) hQ
  have hpderiv : MvPolynomial.pderiv i Q =
      ∑ γ : MultiIndex n (d + 1),
        evalPoly Q (spaceTimeLegendreGrid n d T γ) •
          MvPolynomial.pderiv i (spaceTimeLagrangePoly n d T γ) := by
    conv_lhs => rw [hexp]
    simp [map_sum, spaceTimeLagrangePoly_def, spaceTimeLegendreGrid_def]
  ext α
  simp only [Matrix.mulVec, dotProduct, coordDiffMatrix_apply, nodalEvalVec_apply, hpderiv,
    evalPoly_finset_sum, evalPoly_smul, mul_comm]

private lemma coordDiffMatrix_pow_mulVec_nodalEvalVec {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (i : Fin (d + 1)) (k : ℕ) {Q : MvPolynomial (Fin (d + 1)) ℝ}
    (hQ : Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n) :
    (coordDiffMatrix n d T i ^ k) *ᵥ nodalEvalVec n d T (evalPoly Q) =
      nodalEvalVec n d T (evalPoly ((MvPolynomial.pderiv i)^[k] Q)) := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, coordDiffMatrix_mulVec_nodalEvalVec hT i hQ,
      ih (pderiv_mem_restrictDegree i hQ), Function.iterate_succ_apply]

/-- Applying $\mathbb{D}^\beta$ to the nodal evaluation vector of any polynomial $P \in
\Pi_{n, d+1}$ yields the nodal evaluation vector of $\partial^\beta P$. -/
theorem multiDiffMatrix_mulVec_nodalEvalVec {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (β : Fin (d + 1) → ℕ) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n) :
    multiDiffMatrix n d T β *ᵥ nodalEvalVec n d T (evalPoly P) =
      nodalEvalVec n d T (evalPoly (iteratedPDeriv β P)) := by
  rw [multiDiffMatrix_def, iteratedPDeriv_def]
  have hlist : ∀ (l : List (Fin (d + 1))) {Q : MvPolynomial (Fin (d + 1)) ℝ},
      Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n →
        (l.map fun i ↦ coordDiffMatrix n d T i ^ β i).prod *ᵥ nodalEvalVec n d T (evalPoly Q) =
          nodalEvalVec n d T
            (evalPoly (l.foldl (fun R i ↦ (MvPolynomial.pderiv i)^[β i] R) Q)) := by
    intro l
    induction l with
    | nil => intro Q _; simp
    | cons a l ih =>
      intro Q hQ
      have hfold_mem :
          l.foldl (fun R i ↦ (MvPolynomial.pderiv i)^[β i] R) Q ∈
            MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n := by
        clear ih
        induction l generalizing Q with
        | nil => exact hQ
        | cons b l ihl => exact ihl (iterate_pderiv_mem_restrictDegree b (β b) hQ)
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hQ,
        coordDiffMatrix_pow_mulVec_nodalEvalVec hT a (β a) hfold_mem,
        ← foldl_cons_iterate_pderiv]
  exact hlist (List.finRange (d + 1)) hP

/-- Finite set of multi-indices $\beta \in \mathbb{N}^m$ of $\ell_1$-norm $\|\beta\|_1 \le k$. -/
def boundedL1MultiIndices (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun β ↦ ∑ i : Fin m, β i ≤ k

theorem boundedL1MultiIndices_def (m k : ℕ) :
    boundedL1MultiIndices m k =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun β ↦
        ∑ i : Fin m, β i ≤ k := by
  rfl

@[simp]
theorem mem_boundedL1MultiIndices_iff {m k : ℕ} {β : Fin m → ℕ} :
    β ∈ boundedL1MultiIndices m k ↔ ∑ i : Fin m, β i ≤ k := by
  rw [boundedL1MultiIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : β i ≤ ∑ j : Fin m, β j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Sobolev cubature weight matrix $\mathbb{W}^k_{n, d+1} = \sum_{\|\beta\|_1 \le k}
(\mathbb{D}^\beta)^T \mathbb{W}_{n, d+1} \mathbb{D}^\beta$. -/
noncomputable def sobolevWeightMatrix (n d : ℕ) (T : ℝ) (k : ℕ) :
    Matrix (MultiIndex n (d + 1)) (MultiIndex n (d + 1)) ℝ :=
  ∑ β ∈ boundedL1MultiIndices (d + 1) k,
    (multiDiffMatrix n d T β).transpose * weightMatrix n d T * multiDiffMatrix n d T β

theorem sobolevWeightMatrix_def (n d : ℕ) (T : ℝ) (k : ℕ) :
    sobolevWeightMatrix n d T k =
      ∑ β ∈ boundedL1MultiIndices (d + 1) k,
        (multiDiffMatrix n d T β).transpose * weightMatrix n d T * multiDiffMatrix n d T β := by
  rfl

@[simp]
theorem sobolevWeightMatrix_zero (n d : ℕ) (T : ℝ) :
    sobolevWeightMatrix n d T 0 = weightMatrix n d T := by
  have hset : boundedL1MultiIndices (d + 1) 0 = {0} := by
    ext β
    simp only [mem_boundedL1MultiIndices_iff, Finset.mem_singleton, Nat.le_zero,
      Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
    exact funext_iff.symm
  rw [sobolevWeightMatrix_def, hset, Finset.sum_singleton, multiDiffMatrix_zero,
    Matrix.transpose_one, one_mul, mul_one]

/-- Order-$k$ Sobolev cubature quadratic form $\mathfrak{u}^T \mathbb{W}^k_{n, d+1} \mathfrak{u}$
on $\mathcal{B}$. -/
noncomputable def sobolevCubature (n d : ℕ) (T : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  dotProduct (nodalEvalVec n d T u) (sobolevWeightMatrix n d T k *ᵥ nodalEvalVec n d T u)

theorem sobolevCubature_def (n d : ℕ) (T : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    sobolevCubature n d T k u =
      dotProduct (nodalEvalVec n d T u)
        (sobolevWeightMatrix n d T k *ᵥ nodalEvalVec n d T u) := by
  rfl

private lemma dotProduct_gram_weightMatrix (n d : ℕ) (T : ℝ)
    (B : Matrix (MultiIndex n (d + 1)) (MultiIndex n (d + 1)) ℝ)
    (x : MultiIndex n (d + 1) → ℝ) :
    dotProduct x ((B.transpose * weightMatrix n d T * B) *ᵥ x) =
      ∑ α : MultiIndex n (d + 1), spaceTimeLegendreWeight n d T α * (B *ᵥ x) α ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, weightMatrix_def, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

private lemma dotProduct_sobolevWeightMatrix_mulVec (n d : ℕ) (T : ℝ) (k : ℕ)
    (x : MultiIndex n (d + 1) → ℝ) :
    dotProduct x (sobolevWeightMatrix n d T k *ᵥ x) =
      ∑ β ∈ boundedL1MultiIndices (d + 1) k,
        ∑ α : MultiIndex n (d + 1),
          spaceTimeLegendreWeight n d T α * (multiDiffMatrix n d T β *ᵥ x) α ^ 2 := by
  rw [sobolevWeightMatrix_def, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun β _ ↦ dotProduct_gram_weightMatrix n d T _ x

/-- The Sobolev cubature weight matrix $\mathbb{W}^k_{n, d+1}$ is symmetric. -/
theorem isSymm_sobolevWeightMatrix (n d : ℕ) (T : ℝ) (k : ℕ) :
    (sobolevWeightMatrix n d T k).IsSymm := by
  rw [Matrix.IsSymm, sobolevWeightMatrix_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, weightMatrix_def,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- For $T > 0$, the Sobolev cubature weight matrix $\mathbb{W}^k_{n, d+1}$ is symmetric positive
definite. -/
theorem posDef_sobolevWeightMatrix {n d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (sobolevWeightMatrix n d T k).PosDef := by
  have hherm : (sobolevWeightMatrix n d T k).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_sobolevWeightMatrix n d T k)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  rw [star_trivial, dotProduct_sobolevWeightMatrix_mulVec]
  have hzero_mem : (0 : Fin (d + 1) → ℕ) ∈ boundedL1MultiIndices (d + 1) k := by simp
  let term : (Fin (d + 1) → ℕ) → ℝ := fun β ↦
    ∑ α : MultiIndex n (d + 1),
      spaceTimeLegendreWeight n d T α * (multiDiffMatrix n d T β *ᵥ x) α ^ 2
  have hpos0 : 0 < term 0 := by
    have hex : ∃ α₀ : MultiIndex n (d + 1), x α₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨α₀, hα₀⟩ := hex
    refine Finset.sum_pos' (fun α _ ↦ mul_nonneg (spaceTimeLegendreWeight_pos hT α).le
      (sq_nonneg _)) ⟨α₀, Finset.mem_univ α₀, ?_⟩
    rw [multiDiffMatrix_zero, Matrix.one_mulVec]
    exact mul_pos (spaceTimeLegendreWeight_pos hT α₀) (sq_pos_of_ne_zero hα₀)
  exact lt_of_lt_of_le hpos0
    (Finset.single_le_sum (f := term)
      (fun β _ ↦ Finset.sum_nonneg fun α _ ↦
        mul_nonneg (spaceTimeLegendreWeight_pos hT α).le (sq_nonneg _))
      hzero_mem)

/-- Nonnegativity of the Sobolev cubature quadratic form for $T > 0$. -/
theorem sobolevCubature_nonneg {n d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    0 ≤ sobolevCubature n d T k u := by
  rw [sobolevCubature_def, dotProduct_sobolevWeightMatrix_mulVec]
  exact Finset.sum_nonneg fun β _ ↦
    Finset.sum_nonneg fun α _ ↦
      mul_nonneg (spaceTimeLegendreWeight_pos hT α).le (sq_nonneg _)

/-- Exactness of the order-$k$ Sobolev cubature on $\Pi_{n, d+1}$: for every polynomial
$P \in \Pi_{n, d+1}$, $\mathfrak{u}^T \mathbb{W}^k_{n, d+1} \mathfrak{u}$ equals the squared
multi-index $H^k(\mathcal{B})$ norm $\sum_{\|\beta\|_1 \le k} \int_{\mathcal{B}}
(\partial^\beta P)^2$. -/
theorem sobolevCubature_evalPoly {n d : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ)
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n) :
    sobolevCubature n d T k (evalPoly P) =
      ∑ β ∈ boundedL1MultiIndices (d + 1) k,
        ∫ z in spaceTimeBox d T, (evalPoly (iteratedPDeriv β P) z) ^ 2 := by
  rw [sobolevCubature_def, dotProduct_sobolevWeightMatrix_mulVec]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [multiDiffMatrix_mulVec_nodalEvalVec hT β hP]
  let Q := iteratedPDeriv β P
  have hQ : Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ n :=
    iteratedPDeriv_mem_restrictDegree β hP
  have hQ2 : Q * Q ∈ MvPolynomial.restrictDegree (Fin (d + 1)) ℝ (2 * n + 1) :=
    restrictDegree_mono (by omega : n + n ≤ 2 * n + 1) (mul_mem_restrictDegree hQ hQ)
  have hquad := spaceTimeQuadrature_exact hT hQ2
  simpa [Q, nodalEvalVec_apply, evalPoly_mul, sq] using hquad

end Papers.arxiv_2408_02497

end
