module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Contour
public import PaperLib.Analysis.SpecialFunctions.FoxH.GaussEuler
public import PaperLib.Analysis.SpecialFunctions.FoxH.WrightSeries

/-!
# Operators, Characteristic Parameters, and Solution Ansätze for `arXiv:2405.07285v1`

Defines the differential operators, characteristic quantities, similarity variable, and explicit
Fox $H$-function, generalized Wright (${}_p\Psi_q$), and exponential solution families studied in
Bat-Ochir, Dorjgotov, and Zunderiya (`arXiv:2405.07285v1`) on canonical `Mathlib` and
`PaperLib` carriers (`MeasureTheory.riemannLiouvilleDerivOrder`, `iteratedDeriv`, `deriv`,
`Polynomial.eulerCauchyCharPoly`, `Complex.foxHAuto`, `Complex.foxWright`, and `Real.foxWright`).

## Main declarations

* `Papers.arxiv_2405_07285.anomalousSpatialOp`,
  `Papers.arxiv_2405_07285.realAnomalousSpatialOp`: spatial differential operator
  $A x^d \partial_x^2 u + B x^{d-1} \partial_x u + C x^{d-2} u$ of equation `(1)`.
* `Papers.arxiv_2405_07285.eulerCauchyOp`,
  `Papers.arxiv_2405_07285.realEulerCauchyOp`: $n$-th order Euler–Cauchy differential operator
  $\sum_{k=0}^n a_k z^k y^{(k)}(z)$ of equation `(11)`.
* `Papers.arxiv_2405_07285.eulerCauchyFoxHLowerB`,
  `Papers.arxiv_2405_07285.eulerCauchyFoxHArg`,
  `Papers.arxiv_2405_07285.eulerCauchyFoxHSol`: Fox $H_{1,n+m}^{n+m,0}$ solution `(14)` of
  equation `(11)` for $0 < \alpha < n$.
* `Papers.arxiv_2405_07285.eulerCauchyWrightUpperA`,
  `Papers.arxiv_2405_07285.eulerCauchyWrightUpperPairs`,
  `Papers.arxiv_2405_07285.eulerCauchyWrightMode`,
  `Papers.arxiv_2405_07285.eulerCauchyWrightSol`: generalized Wright ${}_{n+m+1}\Psi_1$ modes and
  finite sum `(15)` of equation `(11)` for $\alpha > n$.
* `Papers.arxiv_2405_07285.charConstantK`,
  `Papers.arxiv_2405_07285.charDiscriminant`,
  `Papers.arxiv_2405_07285.charSqrtDiscriminant`,
  `Papers.arxiv_2405_07285.charRootPlus`, `Papers.arxiv_2405_07285.charRootMinus`,
  `Papers.arxiv_2405_07285.charRootPair`, `Papers.arxiv_2405_07285.realCharRootPlus`,
  `Papers.arxiv_2405_07285.realCharRootMinus`, `Papers.arxiv_2405_07285.realCharRootPair`:
  characteristic constant $K$ and characteristic roots $s_{1,2}$ of `(9)`.
* `Papers.arxiv_2405_07285.similarityVar`, `Papers.arxiv_2405_07285.reducedCoeffs`:
  similarity variable $z = x^{(d-2)/(\alpha+m)} t$ of `(17)` and reduced Euler–Cauchy coefficients
  of `(18)`.
* `Papers.arxiv_2405_07285.anomalousFoxHSol`,
  `Papers.arxiv_2405_07285.anomalousWrightMode`,
  `Papers.arxiv_2405_07285.anomalousWrightSol`,
  `Papers.arxiv_2405_07285.realAnomalousWrightMode`,
  `Papers.arxiv_2405_07285.realAnomalousWrightSol`,
  `Papers.arxiv_2405_07285.anomalousDegenerateMode`,
  `Papers.arxiv_2405_07285.anomalousDegenerateSol`,
  `Papers.arxiv_2405_07285.realAnomalousDegenerateMode`,
  `Papers.arxiv_2405_07285.realAnomalousDegenerateSol`,
  `Papers.arxiv_2405_07285.anomalousExpSol`,
  `Papers.arxiv_2405_07285.realAnomalousExpSol`: solution families of the main theorem and its
  $\alpha = 1$ exponential corollary, together with mode-sum and real-to-complex coercion bridges.

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{appl}` (`main.tex:44-48`): `anomalousSpatialOp`, `realAnomalousSpatialOp`.
  * `\label{main}`, `\label{nem1}` (`main.tex:133-158`): `charConstantK`, `charDiscriminant`,
    `charSqrtDiscriminant`, `charRootPlus`, `charRootMinus`, `charRootPair`, `realCharRootPlus`,
    `realCharRootMinus`, `realCharRootPair`, `anomalousFoxHSol`, `anomalousWrightMode`,
    `anomalousWrightSol`, `realAnomalousWrightMode`, `realAnomalousWrightSol`,
    `anomalousDegenerateMode`, `anomalousDegenerateSol`, `realAnomalousDegenerateMode`,
    `realAnomalousDegenerateSol`.
  * `\label{uuu1}` and Corollary (`main.tex:160-182`): `anomalousExpSol`, `realAnomalousExpSol`.
  * `\label{a1}`, `\label{char}` (`main.tex:246-264`): `eulerCauchyOp`, `realEulerCauchyOp`.
  * `\label{thm1}`, `\label{uuu3}` (`main.tex:279-295`): `eulerCauchyFoxHLowerB`,
    `eulerCauchyFoxHArg`, `eulerCauchyFoxHSol`, `eulerCauchyWrightUpperA`,
    `eulerCauchyWrightUpperPairs`, `eulerCauchyWrightMode`, `eulerCauchyWrightSol`.
  * `\label{ansatz}`, `\label{a3}` (`main.tex:385-419`): `similarityVar`, `reducedCoeffs`.

## Formalization Notes

In the $d = 2$ item of `\label{main}` (`main.tex:150-153`), `anomalousDegenerateMode` and
`anomalousDegenerateSol` incorporate the factor $(\alpha + m)^m$ in the argument
$K (\alpha + m)^m t^{\alpha + m}$ and the lower parameter $(1 + \alpha - k, \alpha + m)$ derived in
the proof (`main.tex:416-417`); see `README.md#formalization-notes`.
-/

public section

open scoped Real

namespace Papers.arxiv_2405_07285

/-! ### Spatial and Euler–Cauchy Differential Operators -/

/-- Spatial Euler-type second-order operator
$A x^d \partial_x^2 u(x, t) + B x^{d-1} \partial_x u(x, t) + C x^{d-2} u(x, t)$ appearing on the
right-hand side of the anomalous diffusion equation on $(0, \infty)^2$, acting on complex-valued
fields $u \colon \mathbb{R} \to \mathbb{R} \to \mathbb{C}$. -/
noncomputable def anomalousSpatialOp (d A B C : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  ((A * x ^ d : ℝ) : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x +
    ((B * x ^ (d - 1) : ℝ) : ℂ) * deriv (fun y ↦ u y t) x +
    ((C * x ^ (d - 2) : ℝ) : ℂ) * u x t

lemma anomalousSpatialOp_def (d A B C : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    anomalousSpatialOp d A B C u x t =
      ((A * x ^ d : ℝ) : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x +
        ((B * x ^ (d - 1) : ℝ) : ℂ) * deriv (fun y ↦ u y t) x +
        ((C * x ^ (d - 2) : ℝ) : ℂ) * u x t := by rfl

@[simp, grind =]
theorem anomalousSpatialOp_apply (d A B C : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    anomalousSpatialOp d A B C u x t =
      ((A * x ^ d : ℝ) : ℂ) * iteratedDeriv 2 (fun y ↦ u y t) x +
        ((B * x ^ (d - 1) : ℝ) : ℂ) * deriv (fun y ↦ u y t) x +
        ((C * x ^ (d - 2) : ℝ) : ℂ) * u x t := by rfl

/-- Real-valued spatial operator
$A x^d \partial_x^2 u(x, t) + B x^{d-1} \partial_x u(x, t) + C x^{d-2} u(x, t)$ acting on
real-valued fields $u \colon \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def realAnomalousSpatialOp (d A B C : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  A * x ^ d * iteratedDeriv 2 (fun y ↦ u y t) x +
    B * x ^ (d - 1) * deriv (fun y ↦ u y t) x +
    C * x ^ (d - 2) * u x t

lemma realAnomalousSpatialOp_def (d A B C : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    realAnomalousSpatialOp d A B C u x t =
      A * x ^ d * iteratedDeriv 2 (fun y ↦ u y t) x +
        B * x ^ (d - 1) * deriv (fun y ↦ u y t) x +
        C * x ^ (d - 2) * u x t := by rfl

@[simp, grind =]
theorem realAnomalousSpatialOp_apply (d A B C : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    realAnomalousSpatialOp d A B C u x t =
      A * x ^ d * iteratedDeriv 2 (fun y ↦ u y t) x +
        B * x ^ (d - 1) * deriv (fun y ↦ u y t) x +
        C * x ^ (d - 2) * u x t := by rfl

/-- Complex-valued $n$-th order Euler–Cauchy differential operator
$P(y)(z) = \sum_{k=0}^n a_k z^k y^{(k)}(z)$ with real coefficients $a_0, \dots, a_n \in \mathbb{R}$.
-/
noncomputable def eulerCauchyOp (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∑ k : Fin (n + 1), (a k : ℂ) * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z

lemma eulerCauchyOp_def (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ → ℂ) (z : ℝ) :
    eulerCauchyOp n a y z =
      ∑ k : Fin (n + 1), (a k : ℂ) * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z := by rfl

@[simp, grind =]
theorem eulerCauchyOp_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ → ℂ) (z : ℝ) :
    eulerCauchyOp n a y z =
      ∑ k : Fin (n + 1), (a k : ℂ) * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z := by rfl

/-- Real-valued $n$-th order Euler–Cauchy differential operator
$P(y)(z) = \sum_{k=0}^n a_k z^k y^{(k)}(z)$ acting on $y \colon \mathbb{R} \to \mathbb{R}$. -/
noncomputable def realEulerCauchyOp (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z

lemma realEulerCauchyOp_def (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ → ℝ) (z : ℝ) :
    realEulerCauchyOp n a y z =
      ∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z := by rfl

@[simp, grind =]
theorem realEulerCauchyOp_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (y : ℝ → ℝ) (z : ℝ) :
    realEulerCauchyOp n a y z =
      ∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z := by rfl

/-! ### Solution Ansätze for the Fractional Euler–Cauchy ODE -/

/-- Lower parameter tuple
$\bigl((-s_1 / (\alpha + m), \dots, -s_n / (\alpha + m)), (1 / (\alpha + m), \dots,
m / (\alpha + m))\bigr)$ of length $n + m$ for the Fox $H$-function solution of the fractional
Euler–Cauchy equation when $0 < \alpha < n$. -/
noncomputable def eulerCauchyFoxHLowerB (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) :
    Fin (n + m) → ℂ :=
  Fin.append
    (fun j : Fin n ↦ -s j / ((α + (m : ℝ) : ℝ) : ℂ))
    (fun j : Fin m ↦ (((j.1 + 1 : ℕ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ))

lemma eulerCauchyFoxHLowerB_def (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) :
    eulerCauchyFoxHLowerB α m n s =
      Fin.append
        (fun j : Fin n ↦ -s j / ((α + (m : ℝ) : ℝ) : ℂ))
        (fun j : Fin m ↦ (((j.1 + 1 : ℕ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ)) := by rfl

/-- Scaled power argument $z^{-(\alpha + m)} / (a_n (\alpha + m)^{m + n})$ of the Fox $H$-function
solution of the fractional Euler–Cauchy equation. -/
noncomputable def eulerCauchyFoxHArg (α : ℝ) (m n : ℕ) (a_top z : ℝ) : ℝ :=
  z ^ (-(α + (m : ℝ))) / (a_top * (α + (m : ℝ)) ^ (m + n))

lemma eulerCauchyFoxHArg_def (α : ℝ) (m n : ℕ) (a_top z : ℝ) :
    eulerCauchyFoxHArg α m n a_top z =
      z ^ (-(α + (m : ℝ))) / (a_top * (α + (m : ℝ)) ^ (m + n)) := by rfl

@[simp, grind =]
theorem eulerCauchyFoxHArg_apply (α : ℝ) (m n : ℕ) (a_top z : ℝ) :
    eulerCauchyFoxHArg α m n a_top z =
      z ^ (-(α + (m : ℝ))) / (a_top * (α + (m : ℝ)) ^ (m + n)) := by rfl

/-- Fox $H$-function solution
$y(z) = c_1 H_{1, n+m}^{n+m, 0}\bigl[z^{-(\alpha+m)} / (a_n (\alpha+m)^{m+n})\bigr]$ of the
fractional Euler–Cauchy equation in the regime $0 < \alpha < n$. -/
noncomputable def eulerCauchyFoxHSol (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ)
    (c₁ : ℂ) (z : ℝ) : ℂ :=
  c₁ * Complex.foxHAuto (n + m) 0 1 (n + m)
    (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
    (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ 1)
    ((eulerCauchyFoxHArg α m n a_top z : ℝ) : ℂ)

lemma eulerCauchyFoxHSol_def (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ)
    (c₁ : ℂ) (z : ℝ) :
    eulerCauchyFoxHSol α m n a_top s c₁ z =
      c₁ * Complex.foxHAuto (n + m) 0 1 (n + m)
        (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
        (eulerCauchyFoxHLowerB α m n s) (fun _ ↦ 1)
        ((eulerCauchyFoxHArg α m n a_top z : ℝ) : ℂ) := by rfl

/-- Upper shift parameter tuple
$\bigl(((\alpha - k - s_i)/(\alpha + m))_{1,n}, ((\alpha - k + i)/(\alpha + m))_{1,m}, 1\bigr)$ of
length $(n + m) + 1$ for the $k$-th generalized Wright mode of the fractional Euler–Cauchy equation
when $\alpha > n$. -/
noncomputable def eulerCauchyWrightUpperA (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ) :
    Fin ((n + m) + 1) → ℂ :=
  Fin.snoc
    (Fin.append
      (fun i : Fin n ↦ (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ))
      (fun i : Fin m ↦
        (((α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ))))
    1

lemma eulerCauchyWrightUpperA_def (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ) :
    eulerCauchyWrightUpperA α m n s k =
      Fin.snoc
        (Fin.append
          (fun i : Fin n ↦ (((α - (k : ℝ) : ℝ) : ℂ) - s i) / ((α + (m : ℝ) : ℝ) : ℂ))
          (fun i : Fin m ↦
            (((α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) / ((α + (m : ℝ) : ℝ) : ℂ))))
        1 := by rfl

/-- Paired complex upper parameters `(A_i, 1)` of length `(n + m) + 1` for the $k$-th generalized
Wright mode of the fractional Euler–Cauchy equation when $\alpha > n$. -/
noncomputable def eulerCauchyWrightUpperPairs (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ) :
    Fin ((n + m) + 1) → ℂ × ℝ :=
  fun i ↦ (eulerCauchyWrightUpperA α m n s k i, 1)

lemma eulerCauchyWrightUpperPairs_def (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ) :
    eulerCauchyWrightUpperPairs α m n s k = fun i ↦ (eulerCauchyWrightUpperA α m n s k i, 1) := by
  rfl

@[simp, grind =]
theorem eulerCauchyWrightUpperPairs_apply (α : ℝ) (m n : ℕ) (s : Fin n → ℂ) (k : ℕ)
    (i : Fin ((n + m) + 1)) :
    eulerCauchyWrightUpperPairs α m n s k i = (eulerCauchyWrightUpperA α m n s k i, 1) := by rfl

/-- The $k$-th generalized Wright basis mode
$z^{\alpha - k} {}_{n+m+1}\Psi_1[a_n (\alpha + m)^{m+n} z^{\alpha + m}]$ of the fractional
Euler–Cauchy equation when $\alpha > n$. -/
noncomputable def eulerCauchyWrightMode (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ)
    (k : ℕ) (z : ℝ) : ℂ :=
  ((z ^ (α - (k : ℝ)) : ℝ) : ℂ) *
    Complex.foxWright
      (eulerCauchyWrightUpperPairs α m n s k)
      ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
      ((a_top * (α + (m : ℝ)) ^ (m + n) * z ^ (α + (m : ℝ)) : ℝ) : ℂ)

lemma eulerCauchyWrightMode_def (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ)
    (k : ℕ) (z : ℝ) :
    eulerCauchyWrightMode α m n a_top s k z =
      ((z ^ (α - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright
          (eulerCauchyWrightUpperPairs α m n s k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          ((a_top * (α + (m : ℝ)) ^ (m + n) * z ^ (α + (m : ℝ)) : ℝ) : ℂ) := by rfl

/-- Superposition $\sum_{k=1}^{\lfloor \alpha \rfloor_+ + 1} c_k y_k(z)$ of generalized Wright
modes for the fractional Euler–Cauchy equation when $\alpha > n$. -/
noncomputable def eulerCauchyWrightSol (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ)
    (c : ℕ → ℂ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * eulerCauchyWrightMode α m n a_top s k z

lemma eulerCauchyWrightSol_def (α : ℝ) (m n : ℕ) (a_top : ℝ) (s : Fin n → ℂ)
    (c : ℕ → ℂ) (z : ℝ) :
    eulerCauchyWrightSol α m n a_top s c z =
      ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * eulerCauchyWrightMode α m n a_top s k z := by rfl

/-! ### Characteristic Parameters, Similarity Variable, and Anomalous Diffusion Solutions -/

/-- Characteristic constant $K = A a^2 - A a + B a + C$ associated with spatial power $x^a$. -/
def charConstantK (A B C a : ℝ) : ℝ :=
  A * a ^ 2 - A * a + B * a + C

lemma charConstantK_def (A B C a : ℝ) :
    charConstantK A B C a = A * a ^ 2 - A * a + B * a + C := by rfl

@[simp, grind =]
theorem charConstantK_apply (A B C a : ℝ) :
    charConstantK A B C a = A * a ^ 2 - A * a + B * a + C := by rfl

/-- Normalized discriminant $(1 - B / A)^2 - 4 C / A$ of the spatial Euler quadratic. -/
noncomputable def charDiscriminant (A B C : ℝ) : ℝ :=
  (1 - B / A) ^ 2 - 4 * C / A

lemma charDiscriminant_def (A B C : ℝ) :
    charDiscriminant A B C = (1 - B / A) ^ 2 - 4 * C / A := by rfl

@[simp, grind =]
theorem charDiscriminant_apply (A B C : ℝ) :
    charDiscriminant A B C = (1 - B / A) ^ 2 - 4 * C / A := by rfl

/-- Principal complex square root $((1 - B / A)^2 - 4 C / A)^{1/2} \in \mathbb{C}$, avoiding
negative-discriminant truncation when $4 A C > (A - B)^2$. -/
noncomputable def charSqrtDiscriminant (A B C : ℝ) : ℂ :=
  ((charDiscriminant A B C : ℝ) : ℂ) ^ (1 / 2 : ℂ)

lemma charSqrtDiscriminant_def (A B C : ℝ) :
    charSqrtDiscriminant A B C = ((charDiscriminant A B C : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by rfl

/-- First characteristic root
$s_1 = \frac{\alpha + m}{2(2 - d)}\bigl(\frac{B}{A} + 2a - 1 + \sqrt{(1 - B/A)^2 - 4C/A}\bigr)$ in
$\mathbb{C}$. -/
noncomputable def charRootPlus (α : ℝ) (m : ℕ) (d A B C a : ℝ) : ℂ :=
  (((α + (m : ℝ)) / (2 * (2 - d)) : ℝ) : ℂ) *
    (((B / A + 2 * a - 1 : ℝ) : ℂ) + charSqrtDiscriminant A B C)

lemma charRootPlus_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    charRootPlus α m d A B C a =
      (((α + (m : ℝ)) / (2 * (2 - d)) : ℝ) : ℂ) *
        (((B / A + 2 * a - 1 : ℝ) : ℂ) + charSqrtDiscriminant A B C) := by rfl

/-- Second characteristic root
$s_2 = \frac{\alpha + m}{2(2 - d)}\bigl(\frac{B}{A} + 2a - 1 - \sqrt{(1 - B/A)^2 - 4C/A}\bigr)$ in
$\mathbb{C}$. -/
noncomputable def charRootMinus (α : ℝ) (m : ℕ) (d A B C a : ℝ) : ℂ :=
  (((α + (m : ℝ)) / (2 * (2 - d)) : ℝ) : ℂ) *
    (((B / A + 2 * a - 1 : ℝ) : ℂ) - charSqrtDiscriminant A B C)

lemma charRootMinus_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    charRootMinus α m d A B C a =
      (((α + (m : ℝ)) / (2 * (2 - d)) : ℝ) : ℂ) *
        (((B / A + 2 * a - 1 : ℝ) : ℂ) - charSqrtDiscriminant A B C) := by rfl

/-- Ordered pair $(s_1, s_2) \colon \mathrm{Fin}\,2 \to \mathbb{C}$ of characteristic roots. -/
noncomputable def charRootPair (α : ℝ) (m : ℕ) (d A B C a : ℝ) : Fin 2 → ℂ :=
  ![charRootPlus α m d A B C a, charRootMinus α m d A B C a]

lemma charRootPair_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    charRootPair α m d A B C a =
      ![charRootPlus α m d A B C a, charRootMinus α m d A B C a] := by rfl

@[simp, grind =]
theorem charRootPair_zero (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    charRootPair α m d A B C a 0 = charRootPlus α m d A B C a := by rfl

@[simp, grind =]
theorem charRootPair_one (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    charRootPair α m d A B C a 1 = charRootMinus α m d A B C a := by rfl

/-- Real first characteristic root $s_1 \in \mathbb{R}$ when $(1 - B/A)^2 - 4C/A \ge 0$. -/
noncomputable def realCharRootPlus (α : ℝ) (m : ℕ) (d A B C a : ℝ) : ℝ :=
  ((α + (m : ℝ)) / (2 * (2 - d))) *
    (B / A + 2 * a - 1 + Real.sqrt (charDiscriminant A B C))

lemma realCharRootPlus_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    realCharRootPlus α m d A B C a =
      ((α + (m : ℝ)) / (2 * (2 - d))) *
        (B / A + 2 * a - 1 + Real.sqrt (charDiscriminant A B C)) := by rfl

/-- Real second characteristic root $s_2 \in \mathbb{R}$ when $(1 - B/A)^2 - 4C/A \ge 0$. -/
noncomputable def realCharRootMinus (α : ℝ) (m : ℕ) (d A B C a : ℝ) : ℝ :=
  ((α + (m : ℝ)) / (2 * (2 - d))) *
    (B / A + 2 * a - 1 - Real.sqrt (charDiscriminant A B C))

lemma realCharRootMinus_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    realCharRootMinus α m d A B C a =
      ((α + (m : ℝ)) / (2 * (2 - d))) *
        (B / A + 2 * a - 1 - Real.sqrt (charDiscriminant A B C)) := by rfl

/-- Real ordered root pair $(s_1, s_2) \colon \mathrm{Fin}\,2 \to \mathbb{R}$ when
$(1 - B/A)^2 - 4C/A \ge 0$. -/
noncomputable def realCharRootPair (α : ℝ) (m : ℕ) (d A B C a : ℝ) : Fin 2 → ℝ :=
  ![realCharRootPlus α m d A B C a, realCharRootMinus α m d A B C a]

lemma realCharRootPair_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    realCharRootPair α m d A B C a =
      ![realCharRootPlus α m d A B C a, realCharRootMinus α m d A B C a] := by rfl

@[simp, grind =]
theorem realCharRootPair_zero (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    realCharRootPair α m d A B C a 0 = realCharRootPlus α m d A B C a := by rfl

@[simp, grind =]
theorem realCharRootPair_one (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    realCharRootPair α m d A B C a 1 = realCharRootMinus α m d A B C a := by rfl

/-- Scale-invariant similarity variable $z = x^{(d - 2)/(\alpha + m)} t$. -/
noncomputable def similarityVar (α : ℝ) (m : ℕ) (d x t : ℝ) : ℝ :=
  x ^ ((d - 2) / (α + (m : ℝ))) * t

lemma similarityVar_def (α : ℝ) (m : ℕ) (d x t : ℝ) :
    similarityVar α m d x t = x ^ ((d - 2) / (α + (m : ℝ))) * t := by rfl

@[simp, grind =]
theorem similarityVar_apply (α : ℝ) (m : ℕ) (d x t : ℝ) :
    similarityVar α m d x t = x ^ ((d - 2) / (α + (m : ℝ))) * t := by rfl

/-- Coefficients $(a_0, a_1, a_2) \colon \mathrm{Fin}\,3 \to \mathbb{R}$ of the second-order
reduced Euler–Cauchy equation obtained from $u(x, t) = x^a \varphi(x^{(d-2)/(\alpha+m)} t)$. -/
noncomputable def reducedCoeffs (α : ℝ) (m : ℕ) (d A B C a : ℝ) : Fin 3 → ℝ :=
  ![A * a ^ 2 - A * a + B * a + C,
    ((d - 2) / (α + (m : ℝ))) * (A * (d - 2) / (α + (m : ℝ)) + B + 2 * A * a - A),
    A * (d - 2) ^ 2 / (α + (m : ℝ)) ^ 2]

lemma reducedCoeffs_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    reducedCoeffs α m d A B C a =
      ![A * a ^ 2 - A * a + B * a + C,
        ((d - 2) / (α + (m : ℝ))) * (A * (d - 2) / (α + (m : ℝ)) + B + 2 * A * a - A),
        A * (d - 2) ^ 2 / (α + (m : ℝ)) ^ 2] := by rfl

@[simp, grind =]
theorem reducedCoeffs_zero (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    reducedCoeffs α m d A B C a 0 = A * a ^ 2 - A * a + B * a + C := by rfl

@[simp, grind =]
theorem reducedCoeffs_one (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    reducedCoeffs α m d A B C a 1 =
      ((d - 2) / (α + (m : ℝ))) * (A * (d - 2) / (α + (m : ℝ)) + B + 2 * A * a - A) := by rfl

@[simp, grind =]
theorem reducedCoeffs_two (α : ℝ) (m : ℕ) (d A B C a : ℝ) :
    reducedCoeffs α m d A B C a 2 = A * (d - 2) ^ 2 / (α + (m : ℝ)) ^ 2 := by rfl

/-- Fox $H$-function solution
$u(x, t) = c_1 x^a H_{1, 2+m}^{2+m, 0}\bigl[x^{2-d} / (A(d-2)^2 (\alpha+m)^m t^{\alpha+m})\bigr]$
of the anomalous diffusion equation for $0 < \alpha < 2$ and $d \ne 2$. -/
noncomputable def anomalousFoxHSol (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c₁ : ℂ) (x t : ℝ) : ℂ :=
  c₁ * ((x ^ a : ℝ) : ℂ) *
    Complex.foxHAuto (2 + m) 0 1 (2 + m)
      (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
      (eulerCauchyFoxHLowerB α m 2 (charRootPair α m d A B C a)) (fun _ ↦ 1)
      (((x ^ (2 - d) / (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ))) : ℝ) : ℂ))

lemma anomalousFoxHSol_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c₁ : ℂ) (x t : ℝ) :
    anomalousFoxHSol α m d A B C a c₁ x t =
      c₁ * ((x ^ a : ℝ) : ℂ) *
        Complex.foxHAuto (2 + m) 0 1 (2 + m)
          (fun _ ↦ 1) (fun _ ↦ α + (m : ℝ))
          (eulerCauchyFoxHLowerB α m 2 (charRootPair α m d A B C a)) (fun _ ↦ 1)
          (((x ^ (2 - d) /
            (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ))) : ℝ) : ℂ)) := by rfl

/-- The $k$-th generalized Wright mode
$x^a x^{(d-2)(\alpha-k)/(\alpha+m)} t^{\alpha-k} {}_{m+3}\Psi_1[A(d-2)^2(\alpha+m)^m x^{d-2}
t^{\alpha+m}]$ of the anomalous diffusion equation for $\alpha > 2$ and $d \ne 2$. -/
noncomputable def anomalousWrightMode (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) (x t : ℝ) : ℂ :=
  ((x ^ a * x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
    Complex.foxWright
      (eulerCauchyWrightUpperPairs α m 2 (charRootPair α m d A B C a) k)
      ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
      (((A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ)) : ℝ) : ℂ))

lemma anomalousWrightMode_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    anomalousWrightMode α m d A B C a k x t =
      ((x ^ a * x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright
          (eulerCauchyWrightUpperPairs α m 2 (charRootPair α m d A B C a) k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) *
            t ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by rfl

/-- Generalized Wright solution sum for $\alpha > 2$ and $d \ne 2$ over $\mathbb{C}$. -/
noncomputable def anomalousWrightSol (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℂ)
    (x t : ℝ) : ℂ :=
  ((x ^ a : ℝ) : ℂ) *
    ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
      c k * (((x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright
          (eulerCauchyWrightUpperPairs α m 2 (charRootPair α m d A B C a) k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) *
            t ^ (α + (m : ℝ)) : ℝ) : ℂ)))

lemma anomalousWrightSol_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℂ) (x t : ℝ) :
    anomalousWrightSol α m d A B C a c x t =
      ((x ^ a : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
          c k * (((x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
            Complex.foxWright
              (eulerCauchyWrightUpperPairs α m 2 (charRootPair α m d A B C a) k)
              ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
              (((A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) *
                t ^ (α + (m : ℝ)) : ℝ) : ℂ))) := by rfl

/-- Real upper shift tuple
$\bigl(((\alpha - k - s_i)/(\alpha + m))_{1,2}, ((\alpha - k + i)/(\alpha + m))_{1,m}, 1\bigr)$ of
length `(2 + m) + 1` for the real $k$-th generalized Wright mode when $(1 - B/A)^2 - 4C/A \ge 0$.
-/
noncomputable def realAnomalousWrightUpperA (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) :
    Fin ((2 + m) + 1) → ℝ :=
  Fin.snoc
    (Fin.append
      (fun i : Fin 2 ↦ (α - (k : ℝ) - realCharRootPair α m d A B C a i) / (α + (m : ℝ)))
      (fun i : Fin m ↦ (α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ)) / (α + (m : ℝ))))
    1

lemma realAnomalousWrightUpperA_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) :
    realAnomalousWrightUpperA α m d A B C a k =
      Fin.snoc
        (Fin.append
          (fun i : Fin 2 ↦ (α - (k : ℝ) - realCharRootPair α m d A B C a i) / (α + (m : ℝ)))
          (fun i : Fin m ↦ (α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ)) / (α + (m : ℝ))))
        1 := by rfl

/-- Paired real upper parameters `(A_i, 1)` of length `(2 + m) + 1` for `realAnomalousWrightMode`.
-/
noncomputable def realAnomalousWrightUpperPairs (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) :
    Fin ((2 + m) + 1) → ℝ × ℝ :=
  fun i ↦ (realAnomalousWrightUpperA α m d A B C a k i, 1)

lemma realAnomalousWrightUpperPairs_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) :
    realAnomalousWrightUpperPairs α m d A B C a k =
      fun i ↦ (realAnomalousWrightUpperA α m d A B C a k i, 1) := by rfl

@[simp, grind =]
theorem realAnomalousWrightUpperPairs_apply (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ)
    (i : Fin ((2 + m) + 1)) :
    realAnomalousWrightUpperPairs α m d A B C a k i =
      (realAnomalousWrightUpperA α m d A B C a k i, 1) := by rfl

/-- Real generalized Wright mode for $\alpha > 2$, $d \ne 2$, and $(1 - B/A)^2 - 4C/A \ge 0$. -/
noncomputable def realAnomalousWrightMode (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ)
    (x t : ℝ) : ℝ :=
  x ^ a * x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) *
    Real.foxWright
      (realAnomalousWrightUpperPairs α m d A B C a k)
      ![(1 + α - (k : ℝ), α + (m : ℝ))]
      (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ)))

lemma realAnomalousWrightMode_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    realAnomalousWrightMode α m d A B C a k x t =
      x ^ a * x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) *
        Real.foxWright
          (realAnomalousWrightUpperPairs α m d A B C a k)
          ![(1 + α - (k : ℝ), α + (m : ℝ))]
          (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ))) := by rfl

/-- Real generalized Wright solution sum for $\alpha > 2$, $d \ne 2$, and
$(1 - B/A)^2 - 4C/A \ge 0$. -/
noncomputable def realAnomalousWrightSol (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℝ)
    (x t : ℝ) : ℝ :=
  x ^ a *
    ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
      c k * (x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) *
        Real.foxWright
          (realAnomalousWrightUpperPairs α m d A B C a k)
          ![(1 + α - (k : ℝ), α + (m : ℝ))]
          (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ))))

lemma realAnomalousWrightSol_def (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℝ) (x t : ℝ) :
    realAnomalousWrightSol α m d A B C a c x t =
      x ^ a *
        ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
          c k * (x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) * t ^ (α - (k : ℝ)) *
            Real.foxWright
              (realAnomalousWrightUpperPairs α m d A B C a k)
              ![(1 + α - (k : ℝ), α + (m : ℝ))]
              (A * (d - 2) ^ 2 * (α + (m : ℝ)) ^ m * x ^ (d - 2) * t ^ (α + (m : ℝ)))) := by rfl

/-- Upper shift tuple $\bigl(((\alpha - k + i)/(\alpha + m))_{1,m}, 1\bigr)$ of length `m + 1`
for the complex $d = 2$ generalized Wright mode. -/
noncomputable def anomalousDegenerateUpperA (α : ℝ) (m k : ℕ) : Fin (m + 1) → ℂ :=
  Fin.snoc
    (fun i : Fin m ↦ (((α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ)) / (α + (m : ℝ)) : ℝ) : ℂ))
    1

lemma anomalousDegenerateUpperA_def (α : ℝ) (m k : ℕ) :
    anomalousDegenerateUpperA α m k =
      Fin.snoc
        (fun i : Fin m ↦ (((α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ)) / (α + (m : ℝ)) : ℝ) : ℂ))
        1 := by rfl

/-- Paired complex upper parameters `(A_i, 1)` of length `m + 1` for `anomalousDegenerateMode`. -/
noncomputable def anomalousDegenerateUpperPairs (α : ℝ) (m k : ℕ) : Fin (m + 1) → ℂ × ℝ :=
  fun i ↦ (anomalousDegenerateUpperA α m k i, 1)

lemma anomalousDegenerateUpperPairs_def (α : ℝ) (m k : ℕ) :
    anomalousDegenerateUpperPairs α m k = fun i ↦ (anomalousDegenerateUpperA α m k i, 1) := by rfl

@[simp, grind =]
theorem anomalousDegenerateUpperPairs_apply (α : ℝ) (m k : ℕ) (i : Fin (m + 1)) :
    anomalousDegenerateUpperPairs α m k i = (anomalousDegenerateUpperA α m k i, 1) := by rfl

/-- Complex $k$-th generalized Wright mode for the critical spatial exponent $d = 2$:
$x^a t^{\alpha - k} {}_{m+1}\Psi_1\bigl[K (\alpha + m)^m t^{\alpha + m} \mid
((\alpha - k + i)/(\alpha + m), 1)_{1,m}, (1, 1) ; (1 + \alpha - k, \alpha + m)\bigr]$. -/
noncomputable def anomalousDegenerateMode (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ)
    (x t : ℝ) : ℂ :=
  ((x ^ a * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
    Complex.foxWright
      (anomalousDegenerateUpperPairs α m k)
      ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
      (((charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ)) : ℝ) : ℂ))

lemma anomalousDegenerateMode_def (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    anomalousDegenerateMode α m A B C a k x t =
      ((x ^ a * t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright
          (anomalousDegenerateUpperPairs α m k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ)) : ℝ) : ℂ)) := by
  rfl

/-- Complex generalized Wright solution sum for $d = 2$ and $\alpha > 0$. -/
noncomputable def anomalousDegenerateSol (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ)
    (x t : ℝ) : ℂ :=
  ((x ^ a : ℝ) : ℂ) *
    ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
      c k * (((t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
        Complex.foxWright
          (anomalousDegenerateUpperPairs α m k)
          ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
          (((charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ)) : ℝ) : ℂ)))

lemma anomalousDegenerateSol_def (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ) (x t : ℝ) :
    anomalousDegenerateSol α m A B C a c x t =
      ((x ^ a : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
          c k * (((t ^ (α - (k : ℝ)) : ℝ) : ℂ) *
            Complex.foxWright
              (anomalousDegenerateUpperPairs α m k)
              ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))]
              (((charConstantK A B C a * (α + (m : ℝ)) ^ m *
                t ^ (α + (m : ℝ)) : ℝ) : ℂ))) := by rfl

/-- Real upper shift tuple $\bigl(((\alpha - k + i)/(\alpha + m))_{1,m}, 1\bigr)$ of length
`m + 1` for the real $d = 2$ generalized Wright mode. -/
noncomputable def realAnomalousDegenerateUpperA (α : ℝ) (m k : ℕ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun i : Fin m ↦ (α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ)) / (α + (m : ℝ))) 1

lemma realAnomalousDegenerateUpperA_def (α : ℝ) (m k : ℕ) :
    realAnomalousDegenerateUpperA α m k =
      Fin.snoc (fun i : Fin m ↦ (α - (k : ℝ) + ((i.1 + 1 : ℕ) : ℝ)) / (α + (m : ℝ))) 1 := by
  rfl

/-- Paired real upper parameters `(A_i, 1)` of length `m + 1` for
`realAnomalousDegenerateMode`. -/
noncomputable def realAnomalousDegenerateUpperPairs (α : ℝ) (m k : ℕ) : Fin (m + 1) → ℝ × ℝ :=
  fun i ↦ (realAnomalousDegenerateUpperA α m k i, 1)

lemma realAnomalousDegenerateUpperPairs_def (α : ℝ) (m k : ℕ) :
    realAnomalousDegenerateUpperPairs α m k =
      fun i ↦ (realAnomalousDegenerateUpperA α m k i, 1) := by rfl

@[simp, grind =]
theorem realAnomalousDegenerateUpperPairs_apply (α : ℝ) (m k : ℕ) (i : Fin (m + 1)) :
    realAnomalousDegenerateUpperPairs α m k i =
      (realAnomalousDegenerateUpperA α m k i, 1) := by rfl

/-- Real $k$-th generalized Wright mode for $d = 2$ and $\alpha > 0$. -/
noncomputable def realAnomalousDegenerateMode (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ)
    (x t : ℝ) : ℝ :=
  x ^ a * t ^ (α - (k : ℝ)) *
    Real.foxWright
      (realAnomalousDegenerateUpperPairs α m k)
      ![(1 + α - (k : ℝ), α + (m : ℝ))]
      (charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ)))

lemma realAnomalousDegenerateMode_def (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ) (x t : ℝ) :
    realAnomalousDegenerateMode α m A B C a k x t =
      x ^ a * t ^ (α - (k : ℝ)) *
        Real.foxWright
          (realAnomalousDegenerateUpperPairs α m k)
          ![(1 + α - (k : ℝ), α + (m : ℝ))]
          (charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ))) := by rfl

/-- Real generalized Wright solution sum for $d = 2$ and $\alpha > 0$. -/
noncomputable def realAnomalousDegenerateSol (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ)
    (x t : ℝ) : ℝ :=
  x ^ a *
    ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
      c k * (t ^ (α - (k : ℝ)) *
        Real.foxWright
          (realAnomalousDegenerateUpperPairs α m k)
          ![(1 + α - (k : ℝ), α + (m : ℝ))]
          (charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ))))

lemma realAnomalousDegenerateSol_def (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ) (x t : ℝ) :
    realAnomalousDegenerateSol α m A B C a c x t =
      x ^ a *
        ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1),
          c k * (t ^ (α - (k : ℝ)) *
            Real.foxWright
              (realAnomalousDegenerateUpperPairs α m k)
              ![(1 + α - (k : ℝ), α + (m : ℝ))]
              (charConstantK A B C a * (α + (m : ℝ)) ^ m * t ^ (α + (m : ℝ)))) := by rfl

/-- Complex closed-form exponential solution for $\alpha = 1$, $d \ne 2$, and sign choice
$\varepsilon \in \{1, -1\}$. -/
noncomputable def anomalousExpSol (m : ℕ) (d A B C ε : ℝ) (c : ℂ) (x t : ℝ) : ℂ :=
  c * (x : ℂ) ^ (-((1 : ℂ) / 2) * (((B / A - 1 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)) *
    (t : ℂ) ^ (-(((1 + (m : ℝ)) / (d - 2) : ℝ) : ℂ) *
      (((d - 2 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)) *
    Complex.exp (-((((1 + (m : ℝ)) * x ^ (2 - d) /
      (A * (d - 2) ^ 2 * t ^ (1 + m)) : ℝ) : ℂ)))

lemma anomalousExpSol_def (m : ℕ) (d A B C ε : ℝ) (c : ℂ) (x t : ℝ) :
    anomalousExpSol m d A B C ε c x t =
      c * (x : ℂ) ^
          (-((1 : ℂ) / 2) * (((B / A - 1 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)) *
        (t : ℂ) ^ (-(((1 + (m : ℝ)) / (d - 2) : ℝ) : ℂ) *
          (((d - 2 : ℝ) : ℂ) + (ε : ℂ) * charSqrtDiscriminant A B C)) *
        Complex.exp (-((((1 + (m : ℝ)) * x ^ (2 - d) /
          (A * (d - 2) ^ 2 * t ^ (1 + m)) : ℝ) : ℂ))) := by rfl

/-- Real closed-form exponential solution for $\alpha = 1$, $d \ne 2$, sign choice
$\varepsilon \in \{1, -1\}$, and $(1 - B/A)^2 - 4C/A \ge 0$. -/
noncomputable def realAnomalousExpSol (m : ℕ) (d A B C ε c x t : ℝ) : ℝ :=
  c * x ^ (-(1 / 2 : ℝ) * (B / A - 1 + ε * Real.sqrt (charDiscriminant A B C))) *
    t ^ (-((1 + (m : ℝ)) / (d - 2)) * (d - 2 + ε * Real.sqrt (charDiscriminant A B C))) *
    Real.exp (-((1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (1 + m))))

lemma realAnomalousExpSol_def (m : ℕ) (d A B C ε c x t : ℝ) :
    realAnomalousExpSol m d A B C ε c x t =
      c * x ^ (-(1 / 2 : ℝ) * (B / A - 1 + ε * Real.sqrt (charDiscriminant A B C))) *
        t ^ (-((1 + (m : ℝ)) / (d - 2)) * (d - 2 + ε * Real.sqrt (charDiscriminant A B C))) *
        Real.exp (-((1 + (m : ℝ)) * x ^ (2 - d) / (A * (d - 2) ^ 2 * t ^ (1 + m)))) := by rfl

/-! ### Mode-Sum Expansions and Real-to-Complex Coercion Bridges -/

/-- Expansion of `anomalousWrightSol` as a linear combination of `anomalousWrightMode`s. -/
theorem anomalousWrightSol_eq_sum_modes (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℂ)
    (x t : ℝ) :
    anomalousWrightSol α m d A B C a c x t =
      ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * anomalousWrightMode α m d A B C a k x t := by
  rw [anomalousWrightSol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [anomalousWrightMode_def]
  have hx : ((x ^ a * x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) *
      t ^ (α - (k : ℝ)) : ℝ) : ℂ) =
      ((x ^ a : ℝ) : ℂ) * ((x ^ ((d - 2) * (α - (k : ℝ)) / (α + (m : ℝ))) *
        t ^ (α - (k : ℝ)) : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.ofReal_mul]
  rw [hx]
  ring

/-- Expansion of `realAnomalousWrightSol` as a linear combination of `realAnomalousWrightMode`s.
-/
theorem realAnomalousWrightSol_eq_sum_modes (α : ℝ) (m : ℕ) (d A B C a : ℝ) (c : ℕ → ℝ)
    (x t : ℝ) :
    realAnomalousWrightSol α m d A B C a c x t =
      ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * realAnomalousWrightMode α m d A B C a k x t := by
  rw [realAnomalousWrightSol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realAnomalousWrightMode_def]
  ring

/-- Expansion of `anomalousDegenerateSol` as a linear combination of `anomalousDegenerateMode`s.
-/
theorem anomalousDegenerateSol_eq_sum_modes (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℂ)
    (x t : ℝ) :
    anomalousDegenerateSol α m A B C a c x t =
      ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * anomalousDegenerateMode α m A B C a k x t := by
  rw [anomalousDegenerateSol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [anomalousDegenerateMode_def]
  have hx : ((x ^ a * t ^ (α - (k : ℝ)) : ℝ) : ℂ) =
      ((x ^ a : ℝ) : ℂ) * ((t ^ (α - (k : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
  rw [hx]
  ring

/-- Expansion of `realAnomalousDegenerateSol` as a linear combination of
`realAnomalousDegenerateMode`s. -/
theorem realAnomalousDegenerateSol_eq_sum_modes (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ)
    (x t : ℝ) :
    realAnomalousDegenerateSol α m A B C a c x t =
      ∑ k ∈ Finset.Icc 1 (⌊α⌋₊ + 1), c k * realAnomalousDegenerateMode α m A B C a k x t := by
  rw [realAnomalousDegenerateSol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [realAnomalousDegenerateMode_def]
  ring

/-- Real-to-complex coercion identity for `realAnomalousDegenerateMode`. -/
@[simp, norm_cast]
theorem ofReal_realAnomalousDegenerateMode (α : ℝ) (m : ℕ) (A B C a : ℝ) (k : ℕ)
    (x t : ℝ) :
    ((realAnomalousDegenerateMode α m A B C a k x t : ℝ) : ℂ) =
      anomalousDegenerateMode α m A B C a k x t := by
  rw [realAnomalousDegenerateMode_def, anomalousDegenerateMode_def, Complex.ofReal_mul,
    Complex.ofReal_foxWright]
  have ha : (fun i : Fin (m + 1) ↦ (((realAnomalousDegenerateUpperPairs α m k i).1 : ℂ),
      (realAnomalousDegenerateUpperPairs α m k i).2)) =
      anomalousDegenerateUpperPairs α m k := by
    ext i
    · refine Fin.lastCases ?_ ?_ i
      · simp [anomalousDegenerateUpperA_def, realAnomalousDegenerateUpperA_def]
      · intro j
        simp [anomalousDegenerateUpperA_def, realAnomalousDegenerateUpperA_def]
    · simp
  have hb : (fun j : Fin 1 ↦ (((![(1 + α - (k : ℝ), α + (m : ℝ))] j).1 : ℂ),
      (![(1 + α - (k : ℝ), α + (m : ℝ))] j).2)) =
      ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))] := by
    ext j <;> fin_cases j <;> simp
  rw [ha, hb]

/-- Real-to-complex coercion identity for `realAnomalousDegenerateSol`. -/
@[simp, norm_cast]
theorem ofReal_realAnomalousDegenerateSol (α : ℝ) (m : ℕ) (A B C a : ℝ) (c : ℕ → ℝ)
    (x t : ℝ) :
    ((realAnomalousDegenerateSol α m A B C a c x t : ℝ) : ℂ) =
      anomalousDegenerateSol α m A B C a (fun k ↦ (c k : ℂ)) x t := by
  rw [realAnomalousDegenerateSol_eq_sum_modes, anomalousDegenerateSol_eq_sum_modes,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, ofReal_realAnomalousDegenerateMode]

/-- Real-to-complex coercion identity for `realAnomalousWrightMode` when
`0 ≤ charDiscriminant A B C`. -/
theorem ofReal_realAnomalousWrightMode (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hD : 0 ≤ charDiscriminant A B C) (k : ℕ) (x t : ℝ) :
    ((realAnomalousWrightMode α m d A B C a k x t : ℝ) : ℂ) =
      anomalousWrightMode α m d A B C a k x t := by
  have hsqrt : charSqrtDiscriminant A B C = ((Real.sqrt (charDiscriminant A B C) : ℝ) : ℂ) := by
    rw [charSqrtDiscriminant_def, Real.sqrt_eq_rpow, Complex.ofReal_cpow hD]
    norm_num
  have hpair : ∀ j : Fin 2,
      charRootPair α m d A B C a j = (realCharRootPair α m d A B C a j : ℂ) := by
    intro j
    fin_cases j
    · simp [charRootPlus_def, realCharRootPlus_def, hsqrt]
    · simp [charRootMinus_def, realCharRootMinus_def, hsqrt]
  rw [realAnomalousWrightMode_def, anomalousWrightMode_def, Complex.ofReal_mul,
    Complex.ofReal_foxWright]
  have ha : (fun i : Fin ((2 + m) + 1) ↦ (((realAnomalousWrightUpperPairs α m d A B C a k i).1 : ℂ),
      (realAnomalousWrightUpperPairs α m d A B C a k i).2)) =
      eulerCauchyWrightUpperPairs α m 2 (charRootPair α m d A B C a) k := by
    ext i
    · simp only [eulerCauchyWrightUpperPairs_apply, realAnomalousWrightUpperPairs_apply]
      refine Fin.lastCases ?_ ?_ i
      · simp [eulerCauchyWrightUpperA_def, realAnomalousWrightUpperA_def]
      · intro j
        simp only [eulerCauchyWrightUpperA_def, realAnomalousWrightUpperA_def, Fin.snoc_castSucc]
        refine Fin.addCases ?_ ?_ j
        · intro i₀
          simp [hpair i₀]
        · intro i₁
          simp
    · simp
  have hb : (fun j : Fin 1 ↦ (((![(1 + α - (k : ℝ), α + (m : ℝ))] j).1 : ℂ),
      (![(1 + α - (k : ℝ), α + (m : ℝ))] j).2)) =
      ![(((1 + α - (k : ℝ) : ℝ) : ℂ), α + (m : ℝ))] := by
    ext j <;> fin_cases j <;> simp
  rw [ha, hb]

/-- Real-to-complex coercion identity for `realAnomalousWrightSol` when
`0 ≤ charDiscriminant A B C`. -/
theorem ofReal_realAnomalousWrightSol (α : ℝ) (m : ℕ) (d A B C a : ℝ)
    (hD : 0 ≤ charDiscriminant A B C) (c : ℕ → ℝ) (x t : ℝ) :
    ((realAnomalousWrightSol α m d A B C a c x t : ℝ) : ℂ) =
      anomalousWrightSol α m d A B C a (fun k ↦ (c k : ℂ)) x t := by
  rw [realAnomalousWrightSol_eq_sum_modes, anomalousWrightSol_eq_sum_modes, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, ofReal_realAnomalousWrightMode α m d A B C a hD k x t]

/-- Real-to-complex coercion identity for `realAnomalousExpSol` when `0 < x`, `0 < t`, and
`0 ≤ charDiscriminant A B C`. -/
theorem ofReal_realAnomalousExpSol (m : ℕ) (d A B C ε c : ℝ) (hD : 0 ≤ charDiscriminant A B C)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ((realAnomalousExpSol m d A B C ε c x t : ℝ) : ℂ) =
      anomalousExpSol m d A B C ε (c : ℂ) x t := by
  have hsqrt : charSqrtDiscriminant A B C = ((Real.sqrt (charDiscriminant A B C) : ℝ) : ℂ) := by
    rw [charSqrtDiscriminant_def, Real.sqrt_eq_rpow, Complex.ofReal_cpow hD]
    norm_num
  rw [realAnomalousExpSol_def, anomalousExpSol_def, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_cpow hx.le, Complex.ofReal_cpow ht.le, Complex.ofReal_exp,
    hsqrt]
  push_cast
  rfl

end Papers.arxiv_2405_07285
