module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Carriers and Operators for Low-Rank Tensor-Train HJB Approximations

Shared mathematical definitions and foundational lemmas for `arXiv:2402.15285v1`,
*Generative Modelling with Tensor Train approximations of Hamilton--Jacobi--Bellman equations*
by David Sommer, Robert Gruhlke, Max Kirstein, Martin Eigel, and Claudia Schillings:

1. **Coordinate calculus and HJB differential operators** (`02_diffusion_processes.tex`,
   `\eqref{eq:hjb_const}`–`\eqref{eq:hjb_nonlin}`, `03_TTs.tex`, `\eqref{eq:LinOpt_cont}`):
   partial and second partial derivatives, Euclidean gradient `gradVec` valued in
   `EuclideanSpace ℝ (Fin d)`, Laplacian, divergence, univariate Ornstein–Uhlenbeck operator
   `univarDiffOp`, and HJB decomposition `hjbConst`, `hjbLin`, `hjbNonLin`, `hjbRhs`.
2. **Compact hypercubes and Functional Tensor Trains (FTT)** (`03_TTs.tex`, Table 1 and
   `\eqref{eq:ftt}`): compact box domain `hypercube a b`, matrix-chain FTT representations
   `FTTRep` and bounded-rank predicate `AdmitsFTTRep`, bond-rank combinators `scaleBondRank`,
   `mulBondRank`, and `sqBondRank`, and rank-monotonicity padding.
3. **Orthonormal Legendre polynomial tensor basis and basis transformation** (`03_TTs.tex`,
   `\eqref{eq:TT_poly_format}`–`\eqref{eq:TT_repr}`, `08_Appendix.tex`):
   $L^2([a_i, b_i])$-orthonormal univariate Legendre polynomials `orthonormalLegendrePoly` /
   `orthonormalLegendre`, multivariate tensor-product basis `tensorLegendre`, polynomial
   reconstruction `polyEval` ($v_{\bm{A}}$), bridge to `TensorTrain.fttEval`, $L^2(K)$
   orthonormality and injectivity on `hypercube a b`, and invertible Legendre-to-monomial
   transformation matrix `legendreToMonomialMat` ($T_{i, n}$).

## Main declarations

* `Papers.arxiv_2402_15285.partialDeriv`, `Papers.arxiv_2402_15285.secondPartialDeriv`,
  `Papers.arxiv_2402_15285.gradVec`, `Papers.arxiv_2402_15285.laplacian`,
  `Papers.arxiv_2402_15285.divergence`, `Papers.arxiv_2402_15285.univarDiffOp`,
  `Papers.arxiv_2402_15285.hjbConst`, `Papers.arxiv_2402_15285.hjbLin`,
  `Papers.arxiv_2402_15285.hjbNonLin`, `Papers.arxiv_2402_15285.hjbRhs`.
* `Papers.arxiv_2402_15285.hypercube`, `Papers.arxiv_2402_15285.FTTRep`,
  `Papers.arxiv_2402_15285.AdmitsFTTRep`, `Papers.arxiv_2402_15285.scaleBondRank`,
  `Papers.arxiv_2402_15285.mulBondRank`, `Papers.arxiv_2402_15285.sqBondRank`.
* `Papers.arxiv_2402_15285.orthonormalLegendrePoly`,
  `Papers.arxiv_2402_15285.orthonormalLegendre`, `Papers.arxiv_2402_15285.tensorLegendre`,
  `Papers.arxiv_2402_15285.polySpace`, `Papers.arxiv_2402_15285.polyEval`,
  `Papers.arxiv_2402_15285.legendreToMonomialMat`.

## Source correspondence

* `02_diffusion_processes.tex` (`arXiv:2402.15285v1`),
  `\eqref{eq:ornstein_hjb}`–`\eqref{eq:hjb_nonlin}`.
* `03_TTs.tex` (`arXiv:2402.15285v1`), Table `\ref{tab:notation}`,
  `\eqref{eq:ftt}`–`\eqref{eq:LinOpt_cont}`, lines 380–389.
* `08_Appendix.tex` (`arXiv:2402.15285v1`),
  `\label{app:hjb_details}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for downstream statement notes).
-/

@[expose] public section

namespace Papers.arxiv_2402_15285

open Finset MeasureTheory PaperLib Polynomial TauCeti.Probability
open scoped InnerProductSpace Matrix Polynomial

/-! ### 1. Coordinate Calculus and HJB Differential Operators -/

section DifferentialOperators

variable {d : ℕ}

/-- Coordinate partial derivative $\partial_{x_i} f(x)$ on $\mathbb{R}^d$ (`Fin d → ℝ`). -/
noncomputable def partialDeriv (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i)

theorem partialDeriv_def (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    partialDeriv i f x = deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i) := rfl

@[simp]
theorem partialDeriv_const (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by simp [partialDeriv_def]

theorem partialDeriv_eq_of_hasDerivAt {i : Fin d} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {v : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ f (Function.update x i s)) v (x i)) :
    partialDeriv i f x = v := h.deriv

/-- Pure second coordinate partial derivative $\partial_{x_i}^2 f(x)$ on $\mathbb{R}^d$. -/
noncomputable def secondPartialDeriv (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  partialDeriv i (partialDeriv i f) x

theorem secondPartialDeriv_def (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    secondPartialDeriv i f x = partialDeriv i (partialDeriv i f) x := rfl

/-- `secondPartialDeriv i f x` coincides with the univariate second derivative along `i`. -/
theorem secondPartialDeriv_eq_deriv_deriv (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    secondPartialDeriv i f x = deriv (deriv fun u : ℝ ↦ f (Function.update x i u)) (x i) := by
  rw [secondPartialDeriv_def, partialDeriv_def]
  congr 1; ext s; rw [partialDeriv_def, Function.update_self]; congr 1; ext u
  rw [Function.update_idem]

@[simp]
theorem secondPartialDeriv_const (i : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    secondPartialDeriv i (fun _ ↦ c) x = 0 := by
  rw [secondPartialDeriv_eq_deriv_deriv]; simp

/-- Euclidean gradient $\nabla f(x) \in \mathbb{R}^d$ valued in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gradVec (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ partialDeriv i f x

theorem gradVec_def (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    gradVec f x = WithLp.toLp 2 fun i ↦ partialDeriv i f x := rfl

@[simp]
theorem gradVec_ofLp_apply (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    (gradVec f x).ofLp i = partialDeriv i f x := rfl

@[simp]
theorem gradVec_const (c : ℝ) (x : Fin d → ℝ) :
    gradVec (fun _ : Fin d → ℝ ↦ c) x = 0 := by
  ext i; simp [gradVec_def]

/-- Squared Euclidean norm $\|\nabla f(x)\|_2^2 = \sum_{i=1}^d (\partial_{x_i} f(x))^2$. -/
theorem norm_gradVec_sq (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ‖gradVec f x‖ ^ 2 = ∑ i : Fin d, partialDeriv i f x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

/-- Euclidean inner product $\langle \nabla g(x), \nabla f(x) \rangle$. -/
theorem inner_gradVec (g f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ⟪gradVec g x, gradVec f x⟫_ℝ = ∑ i : Fin d, partialDeriv i g x * partialDeriv i f x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Inner product $x \cdot \nabla f(x)$ in `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_toLp_gradVec (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ⟪WithLp.toLp 2 x, gradVec f x⟫_ℝ = ∑ i : Fin d, x i * partialDeriv i f x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Spatial Laplacian $\Delta f(x) = \sum_{i=1}^d \partial_{x_i}^2 f(x)$. -/
noncomputable def laplacian (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, secondPartialDeriv i f x

theorem laplacian_def (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    laplacian f x = ∑ i : Fin d, secondPartialDeriv i f x := rfl

@[simp]
theorem laplacian_const (c : ℝ) (x : Fin d → ℝ) :
    laplacian (fun _ : Fin d → ℝ ↦ c) x = 0 := by
  simp [laplacian_def]

/-- Spatial divergence $\mathrm{div}(V)(x) = \sum_{i=1}^d \partial_{x_i} V_i(x)$. -/
noncomputable def divergence (V : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, partialDeriv i (fun y ↦ V y i) x

theorem divergence_def (V : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    divergence V x = ∑ i : Fin d, partialDeriv i (fun y ↦ V y i) x := rfl

/-- Univariate Ornstein–Uhlenbeck differential operator $\mathcal{D}v(x) = v''(x) + x v'(x)$. -/
noncomputable def univarDiffOp (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv g) x + x * deriv g x

theorem univarDiffOp_def (g : ℝ → ℝ) (x : ℝ) :
    univarDiffOp g x = deriv (deriv g) x + x * deriv g x := rfl

/-- Constant contribution $\mathrm{Const}(v) = d$ of the reverse-time HJB operator. -/
def hjbConst (d : ℕ) (_ : (Fin d → ℝ) → ℝ) (_ : Fin d → ℝ) : ℝ := (d : ℝ)

@[simp]
theorem hjbConst_apply (d : ℕ) (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbConst d v x = (d : ℝ) := rfl

/-- Linear contribution $\mathrm{Lin}(v)(x) = \Delta v(x) + x \cdot \nabla v(x)$ of the HJB
equation. -/
noncomputable def hjbLin (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  laplacian v x + ⟪WithLp.toLp 2 x, gradVec v x⟫_ℝ

theorem hjbLin_def (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbLin v x = laplacian v x + ⟪WithLp.toLp 2 x, gradVec v x⟫_ℝ := rfl

/-- Coordinate-sum expansion
$\mathrm{Lin}(v)(x) = \sum_i (\partial_{x_i}^2 v(x) + x_i \partial_{x_i} v(x))$. -/
theorem hjbLin_eq_sum_univarDiffOp (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbLin v x = ∑ i : Fin d, univarDiffOp (fun s ↦ v (Function.update x i s)) (x i) := by
  rw [hjbLin_def, laplacian_def, inner_toLp_gradVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [secondPartialDeriv_eq_deriv_deriv, partialDeriv_def, univarDiffOp_def]

/-- Nonlinear contribution $\mathrm{NonLin}(v)(x) = -\|\nabla v(x)\|_2^2$ of the HJB equation. -/
noncomputable def hjbNonLin (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -‖gradVec v x‖ ^ 2

theorem hjbNonLin_def (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbNonLin v x = -‖gradVec v x‖ ^ 2 := rfl

theorem hjbNonLin_eq_neg_sum_sq (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbNonLin v x = -∑ i : Fin d, partialDeriv i v x ^ 2 := by
  rw [hjbNonLin_def, norm_gradVec_sq]

/-- Full unshifted HJB right-hand side $F(v) = \Delta v + x \cdot \nabla v - \|\nabla v\|_2^2 - d$.
-/
noncomputable def hjbRhs (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  hjbLin v x + hjbNonLin v x - hjbConst d v x

theorem hjbRhs_def (v : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    hjbRhs v x = hjbLin v x + hjbNonLin v x - hjbConst d v x := rfl

end DifferentialOperators

/-! ### 2. Compact Hypercubes and Functional Tensor Trains (FTT) -/

section FunctionalTensorTrains

/-- Compact hypercube $K = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$. -/
def hypercube {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (a i) (b i)

theorem hypercube_def {d : ℕ} (a b : Fin d → ℝ) :
    hypercube a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := rfl

@[simp]
theorem mem_hypercube_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ hypercube a b ↔ ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i) :=
  ⟨fun h i ↦ h i trivial, fun h i _ ↦ h i⟩

/-- `hypercube a b` is nonempty whenever `a i ≤ b i` for every `i`. -/
theorem hypercube_nonempty {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    (hypercube a b).Nonempty :=
  ⟨a, mem_hypercube_iff.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- Functional Tensor Train (FTT) matrix-chain representation $F_1(x_1) F_2(x_2) \cdots F_d(x_d)$
with bond-rank profile `r : Fin (d + 1) → ℕ`. -/
structure FTTRep (d : ℕ) (r : Fin (d + 1) → ℕ) where
  /-- Univariate matrix-valued core $F_i : \mathbb{R} \to \mathbb{R}^{r_i \times r_{i+1}}$. -/
  cores : (i : Fin d) → ℝ →
    Matrix (Fin (r ⟨i.1, Nat.lt_succ_of_le i.2.le⟩)) (Fin (r ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) ℝ

namespace FTTRep

variable {d : ℕ} {r : Fin (d + 1) → ℕ}

/-- Left-prefix matrix chain $F_0(x_0) \cdots F_{k-1}(x_{k-1})$ for $k \le d$. -/
def prefixMat (F : FTTRep d r) :
    (k : ℕ) → (hk : k ≤ d) → (Fin d → ℝ) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _, _ => 1
  | k + 1, hk, x => F.prefixMat k (Nat.le_of_succ_le hk) x * F.cores ⟨k, hk⟩ (x ⟨k, hk⟩)

@[simp]
theorem prefixMat_zero (F : FTTRep d r) (h₀ : 0 ≤ d) (x : Fin d → ℝ) :
    F.prefixMat 0 h₀ x = 1 := rfl

@[simp]
theorem prefixMat_succ (F : FTTRep d r) (k : ℕ) (hk : k + 1 ≤ d) (x : Fin d → ℝ) :
    F.prefixMat (k + 1) hk x =
      F.prefixMat k (Nat.le_of_succ_le hk) x * F.cores ⟨k, hk⟩ (x ⟨k, hk⟩) := rfl

/-- Right-suffix matrix chain $F_k(x_k) \cdots F_{d-1}(x_{d-1})$ for $k \le d$. -/
def suffixMat (F : FTTRep d r) (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) ℝ :=
  if hlt : k < d then F.cores ⟨k, hlt⟩ (x ⟨k, hlt⟩) * F.suffixMat (k + 1) hlt x
  else Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0
termination_by d - k
decreasing_by omega

@[simp]
theorem suffixMat_last (F : FTTRep d r) (x : Fin d → ℝ) : F.suffixMat d le_rfl x = 1 := by
  rw [suffixMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]

theorem suffixMat_of_lt (F : FTTRep d r) (k : ℕ) (hk : k < d) (x : Fin d → ℝ) :
    F.suffixMat k hk.le x = F.cores ⟨k, hk⟩ (x ⟨k, hk⟩) * F.suffixMat (k + 1) hk x := by
  rw [suffixMat]; simp [hk]

private lemma suffix_ind {d : ℕ} (P : (k : ℕ) → k ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ k (hk : k < d), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ d) : P k hk := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd; exact hd
  | succ m ih =>
    have hlt : k < d := by omega
    exact hstep k hlt (ih (k + 1) hlt (by omega))

/-- Split factorization `F.prefixMat k hk x * F.suffixMat k hk x = F.prefixMat d le_rfl x`. -/
theorem prefixMat_mul_suffixMat (F : FTTRep d r) (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ) :
    F.prefixMat k hk x * F.suffixMat k hk x = F.prefixMat d le_rfl x := by
  refine suffix_ind (fun k hk ↦ F.prefixMat k hk x * F.suffixMat k hk x = F.prefixMat d le_rfl x)
    (by rw [suffixMat_last, Matrix.mul_one]) (fun k hlt ih ↦ ?_) k hk
  rwa [F.suffixMat_of_lt k hlt x, ← Matrix.mul_assoc, ← F.prefixMat_succ k hlt x]

/-- Single-core isolation `prefixMat i * cores i * suffixMat (i + 1) = prefixMat d`. -/
theorem prefixMat_mul_core_mul_suffixMat (F : FTTRep d r) (i : Fin d) (x : Fin d → ℝ) :
    F.prefixMat i.1 i.2.le x * F.cores i (x i) * F.suffixMat (i.1 + 1) i.2 x =
      F.prefixMat d le_rfl x := by
  rw [← F.prefixMat_succ i.1 i.2 x]; exact F.prefixMat_mul_suffixMat (i.1 + 1) i.2 x

theorem prefixMat_eq_of_eq_lt (F : FTTRep d r) (k : ℕ) (hk : k ≤ d) {x y : Fin d → ℝ}
    (h : ∀ q : Fin d, q.1 < k → x q = y q) :
    F.prefixMat k hk x = F.prefixMat k hk y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixMat_succ, prefixMat_succ,
      ih (Nat.le_of_succ_le hk) (fun q hq ↦ h q (Nat.lt_succ_of_lt hq)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

theorem suffixMat_eq_of_eq_ge (F : FTTRep d r) (k : ℕ) (hk : k ≤ d) {x y : Fin d → ℝ}
    (h : ∀ q : Fin d, k ≤ q.1 → x q = y q) :
    F.suffixMat k hk x = F.suffixMat k hk y := by
  refine suffix_ind (fun k hk ↦ (∀ q : Fin d, k ≤ q.1 → x q = y q) →
      F.suffixMat k hk x = F.suffixMat k hk y)
    (fun _ ↦ by simp) (fun k hlt ih h' ↦ ?_) k hk h
  rw [F.suffixMat_of_lt k hlt x, F.suffixMat_of_lt k hlt y, h' ⟨k, hlt⟩ le_rfl,
    ih (fun q hq ↦ h' q (Nat.le_of_succ_le hq))]

/-- Scalar evaluation of an FTT representation extracting the `(0, 0)` entry of the full product. -/
def eval [NeZero (r 0)] [NeZero (r (Fin.last d))] (F : FTTRep d r) (x : Fin d → ℝ) : ℝ :=
  F.prefixMat d le_rfl x ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

theorem eval_def [NeZero (r 0)] [NeZero (r (Fin.last d))] (F : FTTRep d r) (x : Fin d → ℝ) :
    F.eval x = F.prefixMat d le_rfl x ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := rfl

end FTTRep

/-- Predicate asserting that `f` admits a functional Tensor Train representation on domain `K` with
bond-rank profile `r` and unit boundary ranks `r 0 = 1`, `r (Fin.last d) = 1`. -/
def AdmitsFTTRep {d : ℕ} (K : Set (Fin d → ℝ)) (r : Fin (d + 1) → ℕ) (f : (Fin d → ℝ) → ℝ) :
    Prop :=
  ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r),
    ∀ x ∈ K,
      F.prefixMat d le_rfl x ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ = f x

theorem admitsFTTRep_def {d : ℕ} (K : Set (Fin d → ℝ)) (r : Fin (d + 1) → ℕ)
    (f : (Fin d → ℝ) → ℝ) :
    AdmitsFTTRep K r f ↔
      ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r),
        ∀ x ∈ K,
          F.prefixMat d le_rfl x ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩
            ⟨0, hrd.symm ▸ Nat.zero_lt_one⟩ = f x := Iff.rfl

/-- Domain restriction of `AdmitsFTTRep`. -/
theorem AdmitsFTTRep.anti_set {d : ℕ} {K₁ K₂ : Set (Fin d → ℝ)} {r : Fin (d + 1) → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hsub : K₁ ⊆ K₂) (hf : AdmitsFTTRep K₂ r f) :
    AdmitsFTTRep K₁ r f := by
  obtain ⟨hr0, hrd, F, hF⟩ := hf
  exact ⟨hr0, hrd, F, fun x hx ↦ hF x (hsub hx)⟩

/-- Zero-padding bond-rank monotonicity for `AdmitsFTTRep`. -/
theorem AdmitsFTTRep.mono {d : ℕ} {K : Set (Fin d → ℝ)} {r r' : Fin (d + 1) → ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : AdmitsFTTRep K r f) (hr : ∀ k, r k ≤ r' k)
    (hr'0 : r' 0 = 1) (hr'd : r' (Fin.last d) = 1) :
    AdmitsFTTRep K r' f := by
  obtain ⟨hr0, hrd, F, hF⟩ := hf
  let F' : FTTRep d r' :=
    { cores := fun i s ↦ Matrix.of fun α β ↦
        if hα : α.1 < r ⟨i.1, Nat.lt_succ_of_le i.2.le⟩ then
          if hβ : β.1 < r ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ then
            F.cores i s ⟨α.1, hα⟩ ⟨β.1, hβ⟩ else 0
        else 0 }
  have hpref : ∀ (k : ℕ) (hk : k ≤ d) (x : Fin d → ℝ)
      (β : Fin (r' ⟨k, Nat.lt_succ_of_le hk⟩)),
      F'.prefixMat k hk x ⟨0, hr'0.symm ▸ Nat.zero_lt_one⟩ β =
        if hβ : β.1 < r ⟨k, Nat.lt_succ_of_le hk⟩ then
          F.prefixMat k hk x ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ ⟨β.1, hβ⟩
        else 0 := by
    intro k hk x
    induction k with
    | zero =>
      intro β
      have h0' : r' ⟨0, Nat.zero_lt_succ d⟩ = 1 := hr'0
      have hβ0 : β = ⟨0, hr'0.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by omega)
      have h0pos : 0 < r ⟨0, Nat.lt_succ_of_le hk⟩ := hr0.symm ▸ Nat.zero_lt_one
      subst hβ0; simp only [FTTRep.prefixMat_zero, h0pos, ↓reduceDIte]; rfl
    | succ k ih =>
      intro β
      rw [FTTRep.prefixMat_succ, Matrix.mul_apply]
      have hkle : k ≤ d := Nat.le_of_succ_le hk
      have hrk : r ⟨k, Nat.lt_succ_of_le hkle⟩ ≤ r' ⟨k, Nat.lt_succ_of_le hkle⟩ := hr _
      by_cases hβ : β.1 < r ⟨k + 1, Nat.lt_succ_of_le hk⟩
      · simp only [hβ, ↓reduceDIte]
        rw [FTTRep.prefixMat_succ, Matrix.mul_apply]
        have hsum : (∑ γ : Fin (r' ⟨k, Nat.lt_succ_of_le hkle⟩),
            F'.prefixMat k hkle x ⟨0, hr'0.symm ▸ Nat.zero_lt_one⟩ γ *
              F'.cores ⟨k, hk⟩ (x ⟨k, hk⟩) γ β) =
            ∑ γ : Fin (r ⟨k, Nat.lt_succ_of_le hkle⟩),
              F'.prefixMat k hkle x ⟨0, hr'0.symm ▸ Nat.zero_lt_one⟩ (Fin.castLE hrk γ) *
                F'.cores ⟨k, hk⟩ (x ⟨k, hk⟩) (Fin.castLE hrk γ) β := by
          rw [← Finset.sum_image (f := fun γ ↦
              F'.prefixMat k hkle x ⟨0, hr'0.symm ▸ Nat.zero_lt_one⟩ γ *
                F'.cores ⟨k, hk⟩ (x ⟨k, hk⟩) γ β)
            (fun _ _ _ _ h ↦ Fin.castLE_injective hrk h)]
          refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_).symm
          have hγ : ¬ (γ.1 < r ⟨k, Nat.lt_succ_of_le hkle⟩) := fun hlt ↦
            hnot (Finset.mem_image.mpr ⟨⟨γ.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp only [F', Matrix.of_apply, hγ, ↓reduceDIte, mul_zero]
        rw [hsum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [ih hkle (Fin.castLE hrk γ)]
        simp only [F', Matrix.of_apply, Fin.val_castLE, γ.2, hβ, ↓reduceDIte]
      · simp only [hβ, ↓reduceDIte]
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        simp only [F', Matrix.of_apply, hβ, ↓reduceDIte]
        split_ifs <;> exact mul_zero _
  refine ⟨hr'0, hr'd, F', fun x hx ↦ ?_⟩
  rw [hpref d le_rfl x ⟨0, hr'd.symm ▸ Nat.zero_lt_one⟩]
  have hlt : (0 : ℕ) < r ⟨d, Nat.lt_succ_self d⟩ := by
    change 0 < r (Fin.last d); omega
  simp only [hlt, ↓reduceDIte]
  exact hF x hx

/-- Interior bond-rank scaling $c \bm{r}$ preserving unit boundary ranks $r_0 = r_d = 1$. -/
def scaleBondRank {d : ℕ} (c : ℕ) (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = d then 1 else c * r k

theorem scaleBondRank_def {d : ℕ} (c : ℕ) (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    scaleBondRank c r k = if k.1 = 0 ∨ k.1 = d then 1 else c * r k := rfl

@[simp]
theorem scaleBondRank_zero {d : ℕ} (c : ℕ) (r : Fin (d + 1) → ℕ) :
    scaleBondRank c r 0 = 1 := by simp [scaleBondRank]

@[simp]
theorem scaleBondRank_last {d : ℕ} (c : ℕ) (r : Fin (d + 1) → ℕ) :
    scaleBondRank c r (Fin.last d) = 1 := by simp [scaleBondRank]

theorem scaleBondRank_interior {d : ℕ} (c : ℕ) (r : Fin (d + 1) → ℕ) {k : Fin (d + 1)}
    (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) :
    scaleBondRank c r k = c * r k := by simp [scaleBondRank, hk0, hkd]

/-- Componentwise bond-rank product $\bm{r}^1 \bm{r}^2$. -/
def mulBondRank {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ :=
  r₁ k * r₂ k

@[simp]
theorem mulBondRank_apply {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    mulBondRank r₁ r₂ k = r₁ k * r₂ k := rfl

/-- Componentwise squared bond-rank profile $\bm{r}^2$. -/
def sqBondRank {d : ℕ} (r : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  mulBondRank r r

@[simp]
theorem sqBondRank_apply {d : ℕ} (r : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    sqBondRank r k = r k * r k := rfl

end FunctionalTensorTrains

/-! ### 3. Orthonormal Legendre Basis $\Pi_{\bm{n}}$, Polynomial Evaluation $v_{\bm{A}}$, and
$T_{i,n}$ -/

section LegendreBasis

/-- Univariate $L^2([a, b])$-orthonormal Legendre polynomial $p_\alpha^{[a,b]} \in \mathbb{R}[X]$:
$\sqrt{\frac{2\alpha + 1}{b - a}}\, P_\alpha\!\left(\frac{2X - (a + b)}{b - a}\right)$. -/
noncomputable def orthonormalLegendrePoly (a b : ℝ) (α : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 * (α : ℝ) + 1) / Real.sqrt (b - a)) *
    ((Polynomial.legendre α).map (algebraMap ℚ ℝ)).comp
      ((Polynomial.C 2 * Polynomial.X - Polynomial.C (a + b)) * Polynomial.C ((b - a)⁻¹))

theorem orthonormalLegendrePoly_def (a b : ℝ) (α : ℕ) :
    orthonormalLegendrePoly a b α =
      Polynomial.C (Real.sqrt (2 * (α : ℝ) + 1) / Real.sqrt (b - a)) *
        ((Polynomial.legendre α).map (algebraMap ℚ ℝ)).comp
          ((Polynomial.C 2 * Polynomial.X - Polynomial.C (a + b)) * Polynomial.C ((b - a)⁻¹)) := rfl

/-- Pointwise univariate $L^2([a, b])$-orthonormal Legendre function $p_\alpha^{[a,b]}(x)$. -/
noncomputable def orthonormalLegendre (a b : ℝ) (α : ℕ) (x : ℝ) : ℝ :=
  (orthonormalLegendrePoly a b α).eval x

theorem orthonormalLegendre_def (a b : ℝ) (α : ℕ) (x : ℝ) :
    orthonormalLegendre a b α x = (orthonormalLegendrePoly a b α).eval x := rfl

/-- Bridge expressing `orthonormalLegendre` in terms of `Polynomial.probLegendreFun`. -/
theorem orthonormalLegendre_eq_probLegendreFun_div (a b : ℝ) (α : ℕ) (x : ℝ) :
    orthonormalLegendre a b α x = Polynomial.probLegendreFun a b α x / Real.sqrt (b - a) := by
  rw [orthonormalLegendre_def, orthonormalLegendrePoly_def, Polynomial.probLegendreFun_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_map, ← Polynomial.aeval_def, div_eq_mul_inv]
  ring

theorem continuous_orthonormalLegendre (a b : ℝ) (α : ℕ) :
    Continuous (orthonormalLegendre a b α) :=
  (orthonormalLegendrePoly a b α).continuous

private lemma affine_poly_eq (a b : ℝ) :
    (Polynomial.C 2 * Polynomial.X - Polynomial.C (a + b)) * Polynomial.C ((b - a)⁻¹) =
      Polynomial.C (2 * (b - a)⁻¹) * Polynomial.X + Polynomial.C (-(a + b) * (b - a)⁻¹) := by
  ext k; rcases k with _ | _ | k <;>
    simp [Polynomial.coeff_mul_C, sub_eq_add_neg, add_mul]

private lemma affine_poly_natDegree {a b : ℝ} (hab : a < b) :
    ((Polynomial.C 2 * Polynomial.X - Polynomial.C (a + b)) *
      Polynomial.C ((b - a)⁻¹)).natDegree = 1 := by
  have hba : 0 < (b - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  rw [affine_poly_eq]; compute_degree!; positivity

private lemma affine_poly_leadingCoeff_pos {a b : ℝ} (hab : a < b) :
    0 < ((Polynomial.C 2 * Polynomial.X - Polynomial.C (a + b)) *
      Polynomial.C ((b - a)⁻¹)).leadingCoeff := by
  have hba : 0 < (b - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  rw [Polynomial.leadingCoeff, affine_poly_natDegree hab, affine_poly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
    Polynomial.coeff_C_succ, mul_one, add_zero]
  positivity

/-- For $a < b$, `orthonormalLegendrePoly a b α` has exact degree $\alpha$. -/
theorem natDegree_orthonormalLegendrePoly {a b : ℝ} (hab : a < b) (α : ℕ) :
    (orthonormalLegendrePoly a b α).natDegree = α := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc : Real.sqrt (2 * (α : ℝ) + 1) / Real.sqrt (b - a) ≠ 0 := by positivity
  rw [orthonormalLegendrePoly_def, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp,
    Polynomial.natDegree_map_legendre, affine_poly_natDegree hab, mul_one]

/-- For $a < b$, `orthonormalLegendrePoly a b α` has strictly positive leading coefficient. -/
theorem leadingCoeff_orthonormalLegendrePoly_pos {a b : ℝ} (hab : a < b) (α : ℕ) :
    0 < (orthonormalLegendrePoly a b α).leadingCoeff := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc : 0 < Real.sqrt (2 * (α : ℝ) + 1) / Real.sqrt (b - a) := by positivity
  have hqd : ((Polynomial.C 2 * Polynomial.X - Polynomial.C (a + b)) *
      Polynomial.C ((b - a)⁻¹)).natDegree ≠ 0 := by
    rw [affine_poly_natDegree hab]; exact one_ne_zero
  have hleg_pos : 0 < ((Polynomial.legendre α).map (algebraMap ℚ ℝ)).leadingCoeff := by
    have h1 : ((Polynomial.legendre α).map (algebraMap ℚ ℝ)).leadingCoeff =
        algebraMap ℚ ℝ (Polynomial.legendre α).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_map_legendre, Polynomial.coeff_map,
        Polynomial.leadingCoeff, Polynomial.natDegree_legendre]
    rw [h1]; exact Rat.cast_pos.mpr (Polynomial.leadingCoeff_legendre_pos α)
  rw [orthonormalLegendrePoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    Polynomial.leadingCoeff_comp hqd]
  exact mul_pos hc (mul_pos hleg_pos (pow_pos (affine_poly_leadingCoeff_pos hab) _))

/-- Univariate $L^2([a, b])$ orthonormality of `orthonormalLegendre a b` for $a < b$. -/
theorem integral_orthonormalLegendre_mul {a b : ℝ} (hab : a < b) (α β : ℕ) :
    (∫ x in Set.Icc a b, orthonormalLegendre a b α x * orthonormalLegendre a b β x) =
      if α = β then 1 else 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hba).ne'
  have hunif := Polynomial.integral_probLegendreFun_mul_uniformMeasure hab α β
  rw [integral_uniformMeasure hab.le, smul_eq_mul,
    intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hunif
  have hrew : (fun x : ℝ ↦ orthonormalLegendre a b α x * orthonormalLegendre a b β x) =
      fun x ↦ (b - a)⁻¹ * (Polynomial.probLegendreFun a b α x *
        Polynomial.probLegendreFun a b β x) := by
    ext x; rw [orthonormalLegendre_eq_probLegendreFun_div,
      orthonormalLegendre_eq_probLegendreFun_div]
    field_simp [hsqrt, hba.ne']; rw [Real.sq_sqrt hba.le]
  rw [hrew, integral_const_mul, hunif]

/-- Interval-integral form of `integral_orthonormalLegendre_mul`. -/
theorem intervalIntegral_orthonormalLegendre_mul {a b : ℝ} (hab : a < b) (α β : ℕ) :
    (∫ x in a..b, orthonormalLegendre a b α x * orthonormalLegendre a b β x) =
      if α = β then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    integral_orthonormalLegendre_mul hab]

/-- Multivariate tensor-product orthonormal Legendre basis function
$p_{\bm{\alpha}}(x) = \prod_{i=1}^d p_{\alpha_i}^i(x_i)$. -/
noncomputable def tensorLegendre {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, orthonormalLegendre (a i) (b i) (α i) (x i)

theorem tensorLegendre_def {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorLegendre a b α x = ∏ i : Fin d, orthonormalLegendre (a i) (b i) (α i) (x i) := rfl

theorem continuous_tensorLegendre {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ) :
    Continuous (tensorLegendre a b α) := by
  have hfn : tensorLegendre a b α =
      ∏ i : Fin d, fun x : Fin d → ℝ ↦ orthonormalLegendre (a i) (b i) (α i) (x i) := by
    ext x; simp [tensorLegendre_def]
  rw [hfn]
  exact Finset.prod_induction _ (fun g : (Fin d → ℝ) → ℝ ↦ Continuous g)
    (fun _ _ hf hg ↦ hf.mul hg) continuous_const fun i _ ↦
      (continuous_orthonormalLegendre (a i) (b i) (α i)).comp (continuous_apply i)

/-- Multivariate $L^2(K)$ orthonormality $\int_K p_{\bm{\alpha}}(x) p_{\bm{\beta}}(x)\,\mathrm{d}x =
\delta_{\bm{\alpha},\bm{\beta}}$ on `hypercube a b` for `∀ i, a i < b i`. -/
theorem integral_tensorLegendre_mul_hypercube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (α β : Fin d → ℕ) :
    (∫ x in hypercube a b, tensorLegendre a b α x * tensorLegendre a b β x) =
      if α = β then 1 else 0 := by
  have hvol : (volume : Measure (Fin d → ℝ)).restrict (hypercube a b) =
      Measure.pi fun i : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (a i) (b i)) := by
    rw [hypercube_def]
    exact Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun i ↦ Set.Icc (a i) (b i))
  have hprod : (fun x : Fin d → ℝ ↦ tensorLegendre a b α x * tensorLegendre a b β x) =
      fun x ↦ ∏ i : Fin d,
        (orthonormalLegendre (a i) (b i) (α i) (x i) *
          orthonormalLegendre (a i) (b i) (β i) (x i)) := by
    ext x; simp [tensorLegendre_def, Finset.prod_mul_distrib]
  rw [hvol, hprod, integral_fintype_prod_eq_prod
    (f := fun i s ↦ orthonormalLegendre (a i) (b i) (α i) s *
      orthonormalLegendre (a i) (b i) (β i) s)]
  simp_rw [fun i ↦ integral_orthonormalLegendre_mul (hab i) (α i) (β i)]
  split_ifs with hαβ
  · subst hαβ; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Polynomial expansion $v_{\bm{A}}(x) = \sum_{\bm{\alpha} \in [\bm{n}]} \bm{A}[\bm{\alpha}]
p_{\bm{\alpha}}(x)$ in the orthonormal Legendre tensor basis. -/
noncomputable def polyEval {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ α : (i : Fin d) → Fin (n i + 1), A α * tensorLegendre a b (fun i ↦ (α i).1) x

theorem polyEval_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n A x =
      ∑ α : (i : Fin d) → Fin (n i + 1), A α * tensorLegendre a b (fun i ↦ (α i).1) x := rfl

@[simp]
theorem polyEval_zero {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) :
    polyEval a b n 0 x = 0 := by simp [polyEval_def]

theorem polyEval_add {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A B : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (A + B) x = polyEval a b n A x + polyEval a b n B x := by
  simp only [polyEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem polyEval_sub {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A B : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (A - B) x = polyEval a b n A x - polyEval a b n B x := by
  simp only [polyEval_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem polyEval_smul {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (c : ℝ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (c • A) x = c * polyEval a b n A x := by
  simp only [polyEval_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem polyEval_neg {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ)
    (A : ((i : Fin d) → Fin (n i + 1)) → ℝ) (x : Fin d → ℝ) :
    polyEval a b n (-A) x = -polyEval a b n A x := by
  simp only [polyEval_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Linear map $\bm{A} \mapsto v_{\bm{A}}$ from coefficient tensors to functions on $\mathbb{R}^d$.
-/
noncomputable def polyEvalLinearMap {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) :
    (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] ((Fin d → ℝ) → ℝ) where
  toFun := polyEval a b n
  map_add' A B := funext (polyEval_add a b n A B)
  map_smul' c A := funext (polyEval_smul a b n c A)

/-- Finite-degree multivariate polynomial space $\mathrm{span}\,\Pi_{\bm{n}}$ as the range of
`polyEvalLinearMap a b n`. -/
noncomputable def polySpace {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) :
    Submodule ℝ ((Fin d → ℝ) → ℝ) :=
  LinearMap.range (polyEvalLinearMap a b n)

@[simp]
theorem mem_polySpace_iff {d : ℕ} {a b : Fin d → ℝ} {n : Fin d → ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ polySpace a b n ↔ ∃ A : ((i : Fin d) → Fin (n i + 1)) → ℝ, polyEval a b n A = f :=
  Iff.rfl

/-- Bridge connecting `TensorTrain.fttEval` on `TTDecomposition` directly to `polyEval`. -/
theorem fttEval_eq_polyEval {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TensorTrain.TTDecomposition d (fun i ↦ n i + 1) r ℝ) (x : Fin d → ℝ) :
    TensorTrain.fttEval (fun i (α : Fin (n i + 1)) s ↦ orthonormalLegendre (a i) (b i) α.1 s) T x =
      polyEval a b n T.eval x := by
  rw [TensorTrain.fttEval_eq_sum_eval_mul_prod, polyEval_def]; rfl

/-- $L^2(K)$ coordinate extraction $\int_K v_{\bm{A}}(x) p_{\bm{\beta}}(x)\,\mathrm{d}x =
\bm{A}[\bm{\beta}]$. -/
theorem integral_polyEval_mul_tensorLegendre {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (A : ((i : Fin d) → Fin (n i + 1)) → ℝ)
    (β : (i : Fin d) → Fin (n i + 1)) :
    (∫ x in hypercube a b,
      polyEval a b n A x * tensorLegendre a b (fun i ↦ (β i).1) x) = A β := by
  have hcpt : IsCompact (hypercube a b) := isCompact_univ_pi fun i ↦ isCompact_Icc
  have hsum : (fun x : Fin d → ℝ ↦ polyEval a b n A x * tensorLegendre a b (fun i ↦ (β i).1) x) =
      fun x ↦ ∑ α : (i : Fin d) → Fin (n i + 1),
        A α * (tensorLegendre a b (fun i ↦ (α i).1) x *
          tensorLegendre a b (fun i ↦ (β i).1) x) := by
    ext x; simp [polyEval_def, Finset.sum_mul, mul_assoc]
  rw [hsum, integral_finsetSum Finset.univ fun α _ ↦ ?_]
  · simp_rw [integral_const_mul, integral_tensorLegendre_mul_hypercube hab]
    rw [Finset.sum_eq_single β (fun α _ hαβ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ β) h)]
    · simp
    · have hne : (fun i ↦ (α i).1) ≠ (fun i ↦ (β i).1) := fun h ↦
        hαβ (funext fun i ↦ Fin.ext (congr_fun h i))
      simp [hne]
  · exact (((continuous_tensorLegendre a b _).mul (continuous_tensorLegendre a b _)).const_mul
      (A α)).continuousOn.integrableOn_compact hcpt

/-- Equality of `polyEval a b n A` and `polyEval a b n B` on `hypercube a b` forces `A = B`
whenever `∀ i, a i < b i`. -/
theorem polyEval_eq_on_hypercube_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (n : Fin d → ℕ) (A B : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
    (∀ x ∈ hypercube a b, polyEval a b n A x = polyEval a b n B x) ↔ A = B := by
  refine ⟨fun h ↦ funext fun β ↦ ?_, fun h ↦ by subst h; exact fun _ _ ↦ rfl⟩
  rw [← integral_polyEval_mul_tensorLegendre hab n A β,
    ← integral_polyEval_mul_tensorLegendre hab n B β]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦
    by rw [h x hx]

/-- Injectivity of $\bm{A} \mapsto v_{\bm{A}}$ when `∀ i, a i < b i`. -/
theorem polyEval_injective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ) :
    Function.Injective (polyEval a b n) := fun A B h ↦
  (polyEval_eq_on_hypercube_iff hab n A B).mp fun x _ ↦ congr_fun h x

/-- Univariate Legendre-to-monomial basis transformation matrix
$T_{i, n} \in \mathbb{R}^{(n+1) \times (n+1)}$. -/
noncomputable def legendreToMonomialMat (a b : ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun α α' ↦ (orthonormalLegendrePoly a b α'.1).coeff α.1

theorem legendreToMonomialMat_def (a b : ℝ) (n : ℕ) :
    legendreToMonomialMat a b n =
      Matrix.of fun α α' ↦ (orthonormalLegendrePoly a b α'.1).coeff α.1 := rfl

@[simp]
theorem legendreToMonomialMat_apply (a b : ℝ) (n : ℕ) (α α' : Fin (n + 1)) :
    legendreToMonomialMat a b n α α' = (orthonormalLegendrePoly a b α'.1).coeff α.1 := rfl

/-- `legendreToMonomialMat a b n` maps orthonormal Legendre coefficients $c \in \mathbb{R}^{n+1}$
to standard monomial coefficients. -/
theorem sum_orthonormalLegendre_eq_sum_monomial {a b : ℝ} (hab : a < b) (n : ℕ)
    (c : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ α' : Fin (n + 1), c α' * orthonormalLegendre a b α'.1 x) =
      ∑ α : Fin (n + 1), (legendreToMonomialMat a b n *ᵥ c) α * x ^ α.1 := by
  have hexp : ∀ α' : Fin (n + 1), orthonormalLegendre a b α'.1 x =
      ∑ α : Fin (n + 1), (orthonormalLegendrePoly a b α'.1).coeff α.1 * x ^ α.1 := fun α' ↦ by
    rw [orthonormalLegendre_def, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
      (by rw [natDegree_orthonormalLegendrePoly hab]; omega) (Nat.lt_succ_self n)),
      ← Fin.sum_univ_eq_sum_range]
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, legendreToMonomialMat_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Upper-triangularity of `legendreToMonomialMat a b n` when $a < b$. -/
theorem isUpperTriangular_legendreToMonomialMat {a b : ℝ} (hab : a < b) (n : ℕ) :
    (legendreToMonomialMat a b n).BlockTriangular id := fun α α' hlt ↦ by
  rw [legendreToMonomialMat_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_orthonormalLegendrePoly hab α'.1).trans_lt (Fin.lt_def.mp hlt))

/-- Strictly positive determinant of `legendreToMonomialMat a b n` for $a < b$. -/
theorem det_legendreToMonomialMat_pos {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 < (legendreToMonomialMat a b n).det := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_legendreToMonomialMat hab n)]
  refine Finset.prod_pos fun α _ ↦ ?_
  rw [legendreToMonomialMat_apply]
  have hlc := leadingCoeff_orthonormalLegendrePoly_pos hab α.1
  rwa [Polynomial.leadingCoeff, natDegree_orthonormalLegendrePoly hab α.1] at hlc

/-- `legendreToMonomialMat a b n` has unit determinant (is invertible) whenever $a < b$. -/
theorem isUnit_det_legendreToMonomialMat {a b : ℝ} (hab : a < b) (n : ℕ) :
    IsUnit (legendreToMonomialMat a b n).det :=
  isUnit_iff_ne_zero.mpr (det_legendreToMonomialMat_pos hab n).ne'

theorem legendreToMonomialMat_mul_inv {a b : ℝ} (hab : a < b) (n : ℕ) :
    legendreToMonomialMat a b n * (legendreToMonomialMat a b n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_legendreToMonomialMat hab n)

theorem inv_mul_legendreToMonomialMat {a b : ℝ} (hab : a < b) (n : ℕ) :
    (legendreToMonomialMat a b n)⁻¹ * legendreToMonomialMat a b n = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_legendreToMonomialMat hab n)

/-- Inverse transformation `(legendreToMonomialMat a b n)⁻¹` maps monomial coefficients up to
degree $n$ back to orthonormal Legendre coefficients. -/
theorem sum_monomial_eq_sum_orthonormalLegendre {a b : ℝ} (hab : a < b) (n : ℕ)
    (m : Fin (n + 1) → ℝ) (x : ℝ) :
    (∑ α : Fin (n + 1), m α * x ^ α.1) =
      ∑ α' : Fin (n + 1),
        ((legendreToMonomialMat a b n)⁻¹ *ᵥ m) α' * orthonormalLegendre a b α'.1 x := by
  rw [sum_orthonormalLegendre_eq_sum_monomial hab, Matrix.mulVec_mulVec,
    legendreToMonomialMat_mul_inv hab, Matrix.one_mulVec]

end LegendreBasis

end Papers.arxiv_2402_15285
