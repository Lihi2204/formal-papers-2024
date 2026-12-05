module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v1),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14738.Defs

/-!
# Ergodic Least Squares and Discretized Stochastic Gradient Descent

This module formalizes the mathematical properties of the second-order SDE, ergodic least-squares
objective, Fisher information matrix, standard discretized SGD, and shifted unbiased SGD updates
from Sections 1, 2, and 3 of Jan Albrecht and Sebastian Reich, *Parameter estimation for partially
observed second-order diffusion processes* (`arXiv:2406.14738v1`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_14738.isSecondOrderSDE_indep_pos_iff`,
  `Papers.arxiv_2406_14738.IsSecondOrderSDE.pos_eq_initial_add_integral`,
  `Papers.arxiv_2406_14738.isSecondOrderRefProcess_indep_pos_iff`,
  `Papers.arxiv_2406_14738.IsSecondOrderRefProcess.pos_eq_initial_add_integral`:
  first-order diffusion reduction when $f, F, g$ are independent of position and pathwise
  position-integral representation.
* `Papers.arxiv_2406_14738.isSymm_fisherInfoMatrix`,
  `Papers.arxiv_2406_14738.integrable_transpose_mul_self_of_memLp`,
  `Papers.arxiv_2406_14738.integrable_transpose_mul_res_of_memLp`,
  `Papers.arxiv_2406_14738.integrable_norm_sq_res_of_memLp`,
  `Papers.arxiv_2406_14738.posSemidef_fisherInfoMatrix`,
  `Papers.arxiv_2406_14738.posDef_fisherInfoMatrix_iff_isUnit`,
  `Papers.arxiv_2406_14738.ergodicLeastSquares_nonneg`,
  `Papers.arxiv_2406_14738.ergodicLeastSquares_unique_minimizer_of_posDef`:
  symmetry, positive semidefiniteness, invertibility, and unique global minimization of the
  ergodic least-squares functional whenever the Fisher information matrix is positive definite
  (both without and under realizability).
* `Papers.arxiv_2406_14738.ergodicLeastSquares_eq_quadratic`,
  `Papers.arxiv_2406_14738.ergodicLeastSquares_at_true`,
  `Papers.arxiv_2406_14738.ergodicLeastSquares_eq_zero_iff`,
  `Papers.arxiv_2406_14738.ergodicLeastSquares_lt_of_ne`:
  quadratic representation and zero-set characterization under realizability
  $g(x, u) = f(x, u) + F(x, u)\theta_\ast$.
* `Papers.arxiv_2406_14738.standardSGDStep_oneDim_ou`,
  `Papers.arxiv_2406_14738.shiftedSGDStep_oneDim_ou`,
  `Papers.arxiv_2406_14738.shiftedSGDStep_sub_shiftedSGDStepAlt`,
  `Papers.arxiv_2406_14738.norm_shiftedSGDStep_sub_shiftedSGDStepAlt_le`:
  one-dimensional Ornstein–Uhlenbeck specializations of standard and shifted SGD and $O(\tau)$
  comparison of the two unbiased shifted SGD updates.

## Source correspondence

* Section 1 (`draft_v1.tex`, lines 34–104): first-order reduction remark (line 56), ergodic least
  squares and Fisher information matrix (`\label{eq:least squares}`, Eq. (3)–(4), lines 59–66),
  and specialization of standard SGD (`\label{eq:standard SGD}`, Eq. (6), lines 81–87) to the 1D
  Ornstein–Uhlenbeck update (`\label{eq:SGD OU}`, Eq. (18a), lines 172–178).
* Section 2 (`\label{sec:Example}`, `draft_v1.tex`, lines 205–208) and Section 3 (`\label{sec:SGD}`,
  lines 286–306): specialization of the shifted unbiased SGD update (`\label{eq:new SGD}`, Eq. (34),
  lines 292–294) to the sign-corrected 1D shifted OU update `shiftedSGDStepOU` (`\label{eq:SGD}`,
  Eq. (23), lines 205–208), and $O(\tau)$ drift-evaluation comparison with the alternative shifted
  SGD update (Eq. (35), lines 298–304).
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators Real InnerProductSpace

namespace Papers.arxiv_2406_14738

/-! ### Section 1: First-order reduction, ergodic least squares, and standard SGD -/

section Section1

/-- When $f(x, u) = f_0(u)$ and $F(x, u) = F_0(u)$ are independent of position $x$,
`IsSecondOrderSDE` decouples into a first-order SDE for $U_t$ together with the position
integral relation $X_t - X_s = \int_s^t U_r\,\mathrm{d}r$. -/
theorem isSecondOrderSDE_indep_pos_iff {Ω : Type*} {d d_θ : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) (σ : ℝ)
    (W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderSDE (fun _ u ↦ f₀ u) (fun _ u ↦ F₀ u) θ σ W X U ↔
      (∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        U t ω - U s ω =
          (∫ r in s..t, f₀ (U r ω)) +
            (∫ r in s..t, Matrix.toEuclideanLin (F₀ (U r ω)) θ) +
            Real.sqrt σ • (W t ω - W s ω)) ∧
      (∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        X t ω - X s ω = ∫ r in s..t, U r ω) := by
  rw [isSecondOrderSDE_def]
  constructor
  · intro h
    exact ⟨fun ω s t hs hst ↦ (h ω s t hs hst).2, fun ω s t hs hst ↦ (h ω s t hs hst).1⟩
  · rintro ⟨hU, hX⟩ ω s t hs hst
    exact ⟨hX ω s t hs hst, hU ω s t hs hst⟩

/-- Pathwise position trajectory $X_t = X_0 + \int_0^t U_r\,\mathrm{d}r$ for any solution of
`IsSecondOrderSDE` at $t \ge 0$. -/
theorem IsSecondOrderSDE.pos_eq_initial_add_integral {Ω : Type*} {d d_θ : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    {θ : EuclideanSpace ℝ (Fin d_θ)} {σ : ℝ} {W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsSecondOrderSDE f F θ σ W X U) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    X t ω = X 0 ω + ∫ r in (0 : ℝ)..t, U r ω := by
  rw [isSecondOrderSDE_def] at h
  exact eq_add_of_sub_eq' ((h ω 0 t le_rfl ht).1)

/-- When $g(x, u) = g_0(u)$ is independent of position $x$, `IsSecondOrderRefProcess` decouples
into a first-order reference SDE for $U_t^\dagger$ together with position integration
$X_t^\dagger - X_s^\dagger = \int_s^t U_r^\dagger\,\mathrm{d}r$. -/
theorem isSecondOrderRefProcess_indep_pos_iff {Ω : Type*} {d : ℕ}
    (g₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSecondOrderRefProcess (fun _ u ↦ g₀ u) σ W X U ↔
      (∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        U t ω - U s ω = (∫ r in s..t, g₀ (U r ω)) + Real.sqrt σ • (W t ω - W s ω)) ∧
      (∀ ω : Ω, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        X t ω - X s ω = ∫ r in s..t, U r ω) := by
  rw [isSecondOrderRefProcess_def]
  constructor
  · intro h
    exact ⟨fun ω s t hs hst ↦ (h ω s t hs hst).2, fun ω s t hs hst ↦ (h ω s t hs hst).1⟩
  · rintro ⟨hU, hX⟩ ω s t hs hst
    exact ⟨hX ω s t hs hst, hU ω s t hs hst⟩

/-- Pathwise reference position $X_t^\dagger = X_0^\dagger + \int_0^t U_r^\dagger\,\mathrm{d}r$
for any solution of `IsSecondOrderRefProcess` at $t \ge 0$. -/
theorem IsSecondOrderRefProcess.pos_eq_initial_add_integral {Ω : Type*} {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} {W X U : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsSecondOrderRefProcess g σ W X U) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    X t ω = X 0 ω + ∫ r in (0 : ℝ)..t, U r ω := by
  rw [isSecondOrderRefProcess_def] at h
  exact eq_add_of_sub_eq' ((h ω 0 t le_rfl ht).1)

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin A v).ofLp i = ∑ j : Fin n, A i j * v.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma sum_univ_comm {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → β → M) :
    ∑ i : α, ∑ j : β, f i j = ∑ j : β, ∑ i : α, f i j :=
  Finset.sum_comm

private lemma norm_sq_toEuclideanLin_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A v‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, v.ofLp i * (Aᵀ * A) i j * v.ofLp j := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, toEuclideanLin_apply_ofLp, sq, abs_mul_abs_self, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_univ_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_univ_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (Matrix.toEuclideanLin M v) =
      ∑ i : Fin n, ∑ j : Fin n, v.ofLp i * M i j * v.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (Matrix.toEuclideanLin M v) = inner ℝ v (Matrix.toEuclideanLin M u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congr_fun (congr_fun hM i) j
  rw [hij]
  ring

private lemma inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin A u) y = inner ℝ u (Matrix.toEuclideanLin Aᵀ y) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [sum_univ_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_toEuclideanLin_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < inner ℝ v (Matrix.toEuclideanLin M v) := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 (by simpa using h))
  have hpos := hM.dotProduct_mulVec_pos hv'
  simpa [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    mul_comm] using hpos

/-- The Fisher information matrix $\mathbb{E}_\mu[F(X, U)^\top F(X, U)]$ is symmetric. -/
theorem isSymm_fisherInfoMatrix {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ) :
    (fisherInfoMatrix μ F).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherInfoMatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Matrix.mul_apply, mul_comm]

/-- Entrywise square-integrability of $F(X, U)$ implies entrywise integrability of
$F(X, U)^\top F(X, U)$. -/
theorem integrable_transpose_mul_self_of_memLp {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    (hF : ∀ k j, MemLp (fun z ↦ F z.1 z.2 k j) 2 μ) (i j : Fin d_θ) :
    Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hF k i).integrable_mul (hF k j)

/-- Entrywise square-integrability of $F(X, U)$ and componentwise square-integrability of the
residual $g(X, U) - f(X, U)$ imply $\mu$-integrability of $F(X, U)^\top (g(X, U) - f(X, U))$. -/
theorem integrable_transpose_mul_res_of_memLp {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    (hF : ∀ k j, MemLp (fun z ↦ F z.1 z.2 k j) 2 μ)
    (hr : ∀ k, MemLp (fun z ↦ (g z.1 z.2 - f z.1 z.2).ofLp k) 2 μ) :
    Integrable (fun z ↦ Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)) μ := by
  have hcomp : ∀ i : Fin d_θ,
      Integrable
        (fun z ↦ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)).ofLp i) μ := by
    intro i
    simp_rw [toEuclideanLin_apply_ofLp, Matrix.transpose_apply]
    exact integrable_finsetSum Finset.univ fun k _ ↦ (hF k i).integrable_mul (hr k)
  have hdecomp :
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)) =
        fun z ↦ ∑ i : Fin d_θ,
          (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)).ofLp i •
            EuclideanSpace.single i (1 : ℝ) := by
    funext z
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hcomp i).smul_const _

/-- Componentwise square-integrability of the residual $g(X, U) - f(X, U)$ implies
$\mu$-integrability of $\|g(X, U) - f(X, U)\|^2$. -/
theorem integrable_norm_sq_res_of_memLp {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : ∀ k, MemLp (fun z ↦ (g z.1 z.2 - f z.1 z.2).ofLp k) 2 μ) :
    Integrable (fun z ↦ ‖g z.1 z.2 - f z.1 z.2‖ ^ 2) μ := by
  have heq :
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖g z.1 z.2 - f z.1 z.2‖ ^ 2) =
        fun z ↦ ∑ k : Fin d,
          (g z.1 z.2 - f z.1 z.2).ofLp k * (g z.1 z.2 - f z.1 z.2).ofLp k := by
    funext z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Real.norm_eq_abs, sq, abs_mul_abs_self]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun k _ ↦ (hr k).integrable_mul (hr k)

/-- The Fisher information matrix $\mathbb{E}_\mu[F(X, U)^\top F(X, U)]$ is positive
semidefinite whenever its entries are $\mu$-integrable. -/
theorem posSemidef_fisherInfoMatrix {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    (hInt : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ) :
    (fisherInfoMatrix μ F).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_fisherInfoMatrix μ F), fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ (fisherInfoMatrix μ F *ᵥ x) =
      ∫ z, ∑ i : Fin d_θ, ∑ j : Fin d_θ, x i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * x j ∂μ := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, fisherInfoMatrix_apply, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hInt i j).const_mul (x i)).mul_const (x j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hInt i j).const_mul (x i)).mul_const (x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_const_mul]
    ring
  rw [hquad]
  refine integral_nonneg fun z ↦ ?_
  have hpt := norm_sq_toEuclideanLin_eq_sum (F z.1 z.2) (toLp 2 x)
  rw [← hpt]
  exact sq_nonneg _

/-- Quadratic representation of the ergodic least-squares objective under realizability
$g(x, u) = f(x, u) + F(x, u)\theta_\ast$:
$\mathcal{L}(\theta) = \frac{1}{2}(\theta - \theta_\ast)^\top \mathbb{E}_\mu[F^\top F]
(\theta - \theta_\ast)$. -/
theorem ergodicLeastSquares_eq_quadratic {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d_θ)}
    (hg : ∀ x u, g x u = f x u + Matrix.toEuclideanLin (F x u) θ_star)
    (hInt : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    ergodicLeastSquares μ g f F θ =
      (1 / 2 : ℝ) *
        inner ℝ (θ - θ_star) (Matrix.toEuclideanLin (fisherInfoMatrix μ F) (θ - θ_star)) := by
  let v : EuclideanSpace ℝ (Fin d_θ) := θ - θ_star
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖g z.1 z.2 - f z.1 z.2 - Matrix.toEuclideanLin (F z.1 z.2) θ‖ ^ 2 =
        ∑ i : Fin d_θ, ∑ j : Fin d_θ, v.ofLp i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * v.ofLp j := by
    intro z
    have hdiff : g z.1 z.2 - f z.1 z.2 - Matrix.toEuclideanLin (F z.1 z.2) θ =
        -Matrix.toEuclideanLin (F z.1 z.2) v := by
      rw [hg z.1 z.2, add_sub_cancel_left, ← map_sub, ← neg_sub θ θ_star, map_neg]
    rw [hdiff, norm_neg, norm_sq_toEuclideanLin_eq_sum]
  rw [ergodicLeastSquares_def, inner_toEuclideanLin_eq_sum]
  simp_rw [hpt, fisherInfoMatrix_apply]
  congr 1
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      ((hInt i j).const_mul (v.ofLp i)).mul_const (v.ofLp j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((hInt i j).const_mul (v.ofLp i)).mul_const (v.ofLp j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

/-- Under realizability $g(x, u) = f(x, u) + F(x, u)\theta_\ast$, the ergodic least-squares
objective vanishes at $\theta_\ast$. -/
theorem ergodicLeastSquares_at_true {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d_θ)}
    (hg : ∀ x u, g x u = f x u + Matrix.toEuclideanLin (F x u) θ_star) :
    ergodicLeastSquares μ g f F θ_star = 0 := by
  simp [ergodicLeastSquares_def, hg]

/-- The ergodic least-squares objective is always nonnegative. -/
theorem ergodicLeastSquares_nonneg {d d_θ : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    0 ≤ ergodicLeastSquares μ g f F θ := by
  rw [ergodicLeastSquares_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Because `fisherInfoMatrix μ F` is symmetric positive semidefinite, it is positive definite
if and only if it is nonsingular (`IsUnit`). -/
theorem posDef_fisherInfoMatrix_iff_isUnit {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    (hInt : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ) :
    (fisherInfoMatrix μ F).PosDef ↔ IsUnit (fisherInfoMatrix μ F) :=
  (posSemidef_fisherInfoMatrix hInt).posDef_iff_isUnit

/-- Zero-set characterization for `ergodicLeastSquares` when the Fisher information matrix is
positive definite and realizability holds. -/
theorem ergodicLeastSquares_eq_zero_iff {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d_θ)}
    (hg : ∀ x u, g x u = f x u + Matrix.toEuclideanLin (F x u) θ_star)
    (hInt : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ)
    (hPos : (fisherInfoMatrix μ F).PosDef) (θ : EuclideanSpace ℝ (Fin d_θ)) :
    ergodicLeastSquares μ g f F θ = 0 ↔ θ = θ_star := by
  constructor
  · intro h0
    by_contra hne
    have hpos := inner_toEuclideanLin_pos_of_posDef hPos (sub_ne_zero.mpr hne)
    rw [ergodicLeastSquares_eq_quadratic hg hInt θ] at h0
    linarith
  · rintro rfl
    exact ergodicLeastSquares_at_true μ hg

/-- Unique global minimization of `ergodicLeastSquares` at $\theta_\ast$ when the Fisher information
matrix is positive definite and realizability holds. -/
theorem ergodicLeastSquares_lt_of_ne {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    {θ_star : EuclideanSpace ℝ (Fin d_θ)}
    (hg : ∀ x u, g x u = f x u + Matrix.toEuclideanLin (F x u) θ_star)
    (hInt : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ)
    (hPos : (fisherInfoMatrix μ F).PosDef) {θ : EuclideanSpace ℝ (Fin d_θ)}
    (hθ : θ ≠ θ_star) :
    ergodicLeastSquares μ g f F θ_star < ergodicLeastSquares μ g f F θ := by
  rw [ergodicLeastSquares_at_true μ hg, ergodicLeastSquares_eq_quadratic hg hInt θ]
  exact mul_pos (by norm_num) (inner_toEuclideanLin_pos_of_posDef hPos (sub_ne_zero.mpr hθ))

/-- Without assuming realizability $g = f + F\theta_\ast$, if the Fisher information matrix
$G = \mathbb{E}_\mu[F^\top F]$ is positive definite and $F^\top F$, $F^\top (g - f)$, and
$\|g - f\|^2$ are $\mu$-integrable, then the normal-equation solution
$\theta_{\min} = G^{-1}\mathbb{E}_\mu[F^\top (g - f)]$ satisfies the exact quadratic excess
identity and is the unique global minimizer of `ergodicLeastSquares`. -/
theorem ergodicLeastSquares_unique_minimizer_of_posDef {d d_θ : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ}
    (hFF : ∀ i j, Integrable (fun z ↦ ((F z.1 z.2)ᵀ * F z.1 z.2) i j) μ)
    (hFr : Integrable (fun z ↦ Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)) μ)
    (hr : Integrable (fun z ↦ ‖g z.1 z.2 - f z.1 z.2‖ ^ 2) μ)
    (hPos : (fisherInfoMatrix μ F).PosDef) :
    let b : EuclideanSpace ℝ (Fin d_θ) :=
      ∫ z, Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2) ∂μ
    let θ_min : EuclideanSpace ℝ (Fin d_θ) :=
      Matrix.toEuclideanLin (fisherInfoMatrix μ F)⁻¹ b
    (∀ θ, ergodicLeastSquares μ g f F θ - ergodicLeastSquares μ g f F θ_min =
      (1 / 2 : ℝ) * inner ℝ (θ - θ_min)
        (Matrix.toEuclideanLin (fisherInfoMatrix μ F) (θ - θ_min))) ∧
      (∀ θ, θ ≠ θ_min →
        ergodicLeastSquares μ g f F θ_min < ergodicLeastSquares μ g f F θ) := by
  intro b θ_min
  let G := fisherInfoMatrix μ F
  have hGsymm : G.IsSymm := isSymm_fisherInfoMatrix μ F
  have hNormal : Matrix.toEuclideanLin G θ_min = b := by
    have hmul : G * G⁻¹ = 1 :=
      Matrix.mul_nonsing_inv G (G.isUnit_iff_isUnit_det.mp hPos.isUnit)
    ext i
    have happly := congr_arg
      (fun L : EuclideanSpace ℝ (Fin d_θ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_θ) ↦ (L b).ofLp i)
      (show Matrix.toEuclideanLin (G * G⁻¹) = LinearMap.id by simp [hmul])
    simpa [θ_min, Matrix.toEuclideanLin, Matrix.toLpLin_mul] using happly
  have hexpand : ∀ θ : EuclideanSpace ℝ (Fin d_θ),
      ergodicLeastSquares μ g f F θ =
        (1 / 2 : ℝ) * (∫ z, ‖g z.1 z.2 - f z.1 z.2‖ ^ 2 ∂μ) -
          inner ℝ θ b +
          (1 / 2 : ℝ) * inner ℝ θ (Matrix.toEuclideanLin G θ) := by
    intro θ
    have hquad_int : Integrable
        (fun z ↦ ∑ i : Fin d_θ, ∑ j : Fin d_θ,
          θ.ofLp i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * θ.ofLp j) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hFF i j).const_mul (θ.ofLp i)).mul_const (θ.ofLp j)
    have hcross_int : Integrable
        (fun z ↦ inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2))) μ :=
      (innerSL ℝ θ).integrable_comp hFr
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖g z.1 z.2 - f z.1 z.2 - Matrix.toEuclideanLin (F z.1 z.2) θ‖ ^ 2 =
          ‖g z.1 z.2 - f z.1 z.2‖ ^ 2 +
            (-2 * inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2))) +
            ∑ i : Fin d_θ, ∑ j : Fin d_θ,
              θ.ofLp i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * θ.ofLp j := by
      intro z
      rw [norm_sub_sq_real, real_inner_comm (Matrix.toEuclideanLin (F z.1 z.2) θ),
        inner_toEuclideanLin_transpose, norm_sq_toEuclideanLin_eq_sum]
      ring
    have hsum_int :
        (∫ z, ‖g z.1 z.2 - f z.1 z.2‖ ^ 2 +
          (-2 * inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2))) ∂μ) =
        (∫ z, ‖g z.1 z.2 - f z.1 z.2‖ ^ 2 ∂μ) +
          ∫ z, -2 * inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)) ∂μ :=
      integral_add hr (hcross_int.const_mul (-2))
    have htotal_int :
        (∫ z, (‖g z.1 z.2 - f z.1 z.2‖ ^ 2 +
            (-2 * inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)))) +
          ∑ i : Fin d_θ, ∑ j : Fin d_θ,
            θ.ofLp i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * θ.ofLp j ∂μ) =
        (∫ z, ‖g z.1 z.2 - f z.1 z.2‖ ^ 2 +
            (-2 * inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2))) ∂μ) +
          ∫ z, ∑ i : Fin d_θ, ∑ j : Fin d_θ,
            θ.ofLp i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * θ.ofLp j ∂μ :=
      integral_add (hr.add (hcross_int.const_mul (-2))) hquad_int
    have hquad_val :
        (∫ z, ∑ i : Fin d_θ, ∑ j : Fin d_θ,
          θ.ofLp i * ((F z.1 z.2)ᵀ * F z.1 z.2) i j * θ.ofLp j ∂μ) =
        inner ℝ θ (Matrix.toEuclideanLin G θ) := by
      rw [inner_toEuclideanLin_eq_sum]
      simp_rw [G, fisherInfoMatrix_apply]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hFF i j).const_mul (θ.ofLp i)).mul_const (θ.ofLp j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦
        ((hFF i j).const_mul (θ.ofLp i)).mul_const (θ.ofLp j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]
    have hcross_val :
        (∫ z, -2 * inner ℝ θ (Matrix.toEuclideanLin (F z.1 z.2)ᵀ (g z.1 z.2 - f z.1 z.2)) ∂μ) =
        -2 * inner ℝ θ b := by
      rw [integral_const_mul]
      congr 1
      simpa [b] using (innerSL ℝ θ).integral_comp_comm hFr
    rw [ergodicLeastSquares_def]
    simp_rw [hpt]
    rw [htotal_int, hsum_int, hcross_val, hquad_val]
    ring
  have hdiff : ∀ θ : EuclideanSpace ℝ (Fin d_θ),
      ergodicLeastSquares μ g f F θ - ergodicLeastSquares μ g f F θ_min =
        (1 / 2 : ℝ) * inner ℝ (θ - θ_min) (Matrix.toEuclideanLin G (θ - θ_min)) := by
    intro θ
    rw [hexpand θ, hexpand θ_min, ← hNormal]
    have hinner_diff : inner ℝ (θ - θ_min) (Matrix.toEuclideanLin G (θ - θ_min)) =
        inner ℝ θ (Matrix.toEuclideanLin G θ) -
          2 * inner ℝ θ (Matrix.toEuclideanLin G θ_min) +
          inner ℝ θ_min (Matrix.toEuclideanLin G θ_min) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      rw [inner_toEuclideanLin_symm hGsymm θ_min θ]
      ring
    rw [hinner_diff]
    ring
  refine ⟨hdiff, fun θ hne ↦ ?_⟩
  have hpos := mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (inner_toEuclideanLin_pos_of_posDef hPos (sub_ne_zero.mpr hne))
  linarith [hdiff θ]

private lemma velHalfApprox_oneDim_apply (X : ℝ → ℝ) (τ : ℝ) (k : ℤ) :
    velHalfApprox (fun t ↦ (!₂[X t] : EuclideanSpace ℝ (Fin 1))) τ k 0 = velHalfApprox X τ k := by
  simp [velHalfApprox_def]

private lemma velCenteredApprox_oneDim_apply (X : ℝ → ℝ) (τ : ℝ) (k : ℤ) :
    velCenteredApprox (fun t ↦ (!₂[X t] : EuclideanSpace ℝ (Fin 1))) τ k 0 =
      velCenteredApprox X τ k := by
  simp only [velCenteredApprox_def, PiLp.smul_apply, PiLp.add_apply, velHalfApprox_oneDim_apply,
    smul_eq_mul]

/-- Specialization of `standardSGDStep` in dimension $d = 1, d_\theta = 1$ with $f(x, u) = 0$
and $F(x, u) = [-u]$ to `standardSGDStepOU`. -/
theorem standardSGDStep_oneDim_ou (X : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℤ) (θ : ℝ) :
    standardSGDStep
        (fun _ _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ u : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ -(u 0))
        (fun t ↦ (!₂[X t] : EuclideanSpace ℝ (Fin 1))) τ c₁ c₂ n (!₂[θ]) 0 =
      standardSGDStepOU X τ c₁ c₂ n θ := by
  simp only [standardSGDStep_def, innovationDiscrete_def, standardSGDStepOU_def, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply,
    velHalfApprox_oneDim_apply, velCenteredApprox_oneDim_apply, Matrix.cons_val_zero,
    smul_eq_mul, zero_add]
  ring

end Section1

/-! ### Section 3: Unbiased discrete-time SGD updates -/

section Section3

/-- Specialization of `shiftedSGDStep` in dimension $d = 1, d_\theta = 1$ with $f(x, u) = 0$ and
$F(x, u) = [-u]$ to the sign-corrected shifted 1D Ornstein–Uhlenbeck update `shiftedSGDStepOU`. -/
theorem shiftedSGDStep_oneDim_ou (X : ℝ → ℝ) (τ c₁ c₂ : ℝ) (n : ℤ) (θ : ℝ) :
    shiftedSGDStep
        (fun _ _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ u : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ : Fin 1 ↦ -(u 0))
        (fun t ↦ (!₂[X t] : EuclideanSpace ℝ (Fin 1))) τ c₁ c₂ n (!₂[θ]) 0 =
      shiftedSGDStepOU X τ c₁ c₂ n θ := by
  have hn2 : n + 2 - 1 = n + 1 := by ring
  simp only [shiftedSGDStep_def, shiftedSGDStepOU_def, innovationDiscrete_def, hn2,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply,
    velHalfApprox_oneDim_apply, velCenteredApprox_oneDim_apply, Matrix.cons_val_zero,
    smul_eq_mul, zero_add]
  ring

/-- Exact difference identity between the two unbiased SGD formulations `shiftedSGDStep` and
`shiftedSGDStepAlt`: the second-order velocity difference $\tilde U_{n+5/2} - \tilde U_{n+3/2}$
cancels identically, leaving only the $O(\tau)$ drift evaluation discrepancy between
$(X_{t_n}, \tilde U_n)$ and $(X_{t_{n+2}}, \tilde U_{n+2})$. -/
theorem shiftedSGDStep_sub_shiftedSGDStepAlt {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (τ c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    shiftedSGDStep f F X τ c₁ c₂ n θ - shiftedSGDStepAlt f F X τ c₁ c₂ n θ =
      (learningRate c₁ c₂ (sampleTime τ n) * τ) •
        Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
          ((f (X (sampleTime τ n)) (velCenteredApprox X τ n) +
              Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) -
            (f (X (sampleTime τ (n + 2))) (velCenteredApprox X τ (n + 2)) +
              Matrix.toEuclideanLin
                (F (X (sampleTime τ (n + 2))) (velCenteredApprox X τ (n + 2))) θ)) := by
  have hn2 : n + 2 - 1 = n + 1 := by ring
  simp only [shiftedSGDStep_def, shiftedSGDStepAlt_def, innovationDiscrete_def, hn2]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, sub_sub_sub_cancel_left, ← smul_sub,
    map_smul, smul_smul]

/-- Explicit $O(\tau)$ norm bound on the per-step difference between `shiftedSGDStep` and
`shiftedSGDStepAlt` for $\tau \ge 0$. -/
theorem norm_shiftedSGDStep_sub_shiftedSGDStepAlt_le {d d_θ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d_θ) ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 ≤ τ) (c₁ c₂ : ℝ) (n : ℤ)
    (θ : EuclideanSpace ℝ (Fin d_θ)) :
    ‖shiftedSGDStep f F X τ c₁ c₂ n θ - shiftedSGDStepAlt f F X τ c₁ c₂ n θ‖ ≤
      |learningRate c₁ c₂ (sampleTime τ n)| * τ *
        ‖Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n))ᵀ
          ((f (X (sampleTime τ n)) (velCenteredApprox X τ n) +
              Matrix.toEuclideanLin (F (X (sampleTime τ n)) (velCenteredApprox X τ n)) θ) -
            (f (X (sampleTime τ (n + 2))) (velCenteredApprox X τ (n + 2)) +
              Matrix.toEuclideanLin
                (F (X (sampleTime τ (n + 2))) (velCenteredApprox X τ (n + 2))) θ))‖ := by
  rw [shiftedSGDStep_sub_shiftedSGDStepAlt, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hτ]

end Section3

end Papers.arxiv_2406_14738
