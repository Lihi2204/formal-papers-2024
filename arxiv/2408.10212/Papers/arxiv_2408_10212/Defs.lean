module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2408_10212.Prelim

/-!
# Fractional Lane–Emden BVPs, Haar Ansatz, and Lower-Order Caputo Derivatives

Formalizes Section 1 (`\eqref{3}`, `\eqref{P3_1}`) and the first half of Section 3
(`\label{P3_Method}`, `\eqref{P3_3_1}`, `\eqref{P3_3_5}`, `\eqref{P3_3_6}`) of Kumar, Kannaujiya,
and Verma (`arXiv:2408.10212v1`):

- Classical Lane–Emden equation `\eqref{3}` (`IsClassicalLaneEmdenEq`) and nonlinear fractional
  regular $\beta$-singular Lane–Emden BVP `\eqref{P3_1}` (`BetaSingularBVP`), including its exact
  reduction at $(\alpha, \beta) = (2, 1)$ (`BetaSingularBVP.isEqAt_two_one_iff`).
- Quasilinearization equation `\eqref{P3_3_1}` (`IsQuasilinearizedAt`) and uniform Haar ansatz
  `\eqref{P3_3_5}` (`haarApproxSol`), its boundary condition satisfaction
  (`haarApproxSol_hasBoundaryCond`), first derivative (`hasDerivAt_haarApproxSol_of_pos`,
  `hasDerivWithinAt_haarApproxSol`), and exact Caputo derivative of order $\beta \in (0, 1]$
  (`caputoDerivCeil_beta_haarApproxSol`).

## Main declarations

- `Papers.arxiv_2408_10212.IsClassicalLaneEmdenEq`
- `Papers.arxiv_2408_10212.BetaSingularBVP`,
  `Papers.arxiv_2408_10212.BetaSingularBVP.ValidOrders`,
  `Papers.arxiv_2408_10212.BetaSingularBVP.HasBoundaryCond`,
  `Papers.arxiv_2408_10212.BetaSingularBVP.IsEqAt`,
  `Papers.arxiv_2408_10212.BetaSingularBVP.IsSolution`,
  `Papers.arxiv_2408_10212.BetaSingularBVP.isEqAt_two_one_iff`
- `Papers.arxiv_2408_10212.IsQuasilinearizedAt`,
  `Papers.arxiv_2408_10212.bcOffset`,
  `Papers.arxiv_2408_10212.haarApproxSol`,
  `Papers.arxiv_2408_10212.haarApproxSol_hasBoundaryCond`,
  `Papers.arxiv_2408_10212.caputoDerivCeil_beta_haarApproxSol`

## Source correspondence

- `LN3.tex`:
  - Section 1 (`\eqref{3}`, `\eqref{P3_1}`)
  - Section 3 (`\label{P3_Method}`, `\eqref{P3_3_1}`, `\eqref{P3_3_1_bc}`, `\eqref{P3_3_5}`,
    `\eqref{P3_3_6}`)

## Formalization Notes

None for these definitions (we make the standard implicit assumption $\mathbf{d} \neq 0$ in the
normalized representation `\eqref{P3_3_5}` explicit).
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10212

/-! ### Section 1: Classical and Fractional Lane–Emden BVPs -/

/-- Classical Lane–Emden differential equation at $\tau$:
$-\{\theta''(\tau) + \frac{\kappa}{\tau} \theta'(\tau)\} = \psi(\tau, \theta(\tau))$. -/
def IsClassicalLaneEmdenEq (κ : ℝ) (ψ : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) (τ : ℝ) : Prop :=
  -(iteratedDeriv 2 θ τ + (κ / τ) * deriv θ τ) = ψ τ (θ τ)

theorem isClassicalLaneEmdenEq_def (κ : ℝ) (ψ : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) (τ : ℝ) :
    IsClassicalLaneEmdenEq κ ψ θ τ ↔
      -(iteratedDeriv 2 θ τ + (κ / τ) * deriv θ τ) = ψ τ (θ τ) := by
  rw [IsClassicalLaneEmdenEq]

/-- Parameters specifying the nonlinear fractional regular $\beta$-singular Lane–Emden BVP:
$D^\alpha y(x) + \frac{\lambda}{x^\beta} D^\beta y(x) + f(y(x)) = 0$ on $(0, 1)$,
subject to $y'(0) = \mathbf{a}$ and $\mathbf{c} y'(1) + \mathbf{d} y(1) = \mathbf{b}$. -/
@[ext] structure BetaSingularBVP where
  /-- Highest Caputo derivative order $\alpha \in (1, 2]$. -/
  alpha : ℝ
  /-- Lower Caputo derivative order $\beta \in (0, 1]$. -/
  beta : ℝ
  /-- Singularity coefficient $\lambda \in \mathbb{R}$. -/
  lam : ℝ
  /-- Nonlinear forcing function $f : \mathbb{R} \to \mathbb{R}$. -/
  forcing : ℝ → ℝ
  /-- Left Neumann boundary value $\mathbf{a} = y'(0)$. -/
  bcA : ℝ
  /-- Right Robin boundary value $\mathbf{b} = \mathbf{c} y'(1) + \mathbf{d} y(1)$. -/
  bcB : ℝ
  /-- Right derivative coefficient $\mathbf{c}$. -/
  bcC : ℝ
  /-- Right value coefficient $\mathbf{d}$. -/
  bcD : ℝ

namespace BetaSingularBVP

/-- Admissible fractional order range $1 < \alpha \le 2$ and $0 < \beta \le 1$. -/
def ValidOrders (P : BetaSingularBVP) : Prop :=
  1 < P.alpha ∧ P.alpha ≤ 2 ∧ 0 < P.beta ∧ P.beta ≤ 1

@[simp] theorem validOrders_iff {P : BetaSingularBVP} :
    P.ValidOrders ↔ 1 < P.alpha ∧ P.alpha ≤ 2 ∧ 0 < P.beta ∧ P.beta ≤ 1 := by
  rw [ValidOrders]

/-- Boundary conditions for `P` on $[0, 1]$:
$y'_{[0,1]}(0) = \mathbf{a}$ and $\mathbf{c} y'_{[0,1]}(1) + \mathbf{d} y(1) = \mathbf{b}$. -/
def HasBoundaryCond (P : BetaSingularBVP) (y : ℝ → ℝ) : Prop :=
  derivWithin y (Set.Icc 0 1) 0 = P.bcA ∧
    P.bcC * derivWithin y (Set.Icc 0 1) 1 + P.bcD * y 1 = P.bcB

theorem hasBoundaryCond_iff (P : BetaSingularBVP) (y : ℝ → ℝ) :
    P.HasBoundaryCond y ↔
      derivWithin y (Set.Icc 0 1) 0 = P.bcA ∧
        P.bcC * derivWithin y (Set.Icc 0 1) 1 + P.bcD * y 1 = P.bcB := by
  rw [HasBoundaryCond]

/-- When $\mathbf{c} = 0$ and $\mathbf{d} = 1$, `P.HasBoundaryCond y` reduces to the classical
Dirichlet–Neumann boundary conditions $y'_{[0,1]}(0) = \mathbf{a}$ and $y(1) = \mathbf{b}$. -/
theorem hasBoundaryCond_classical_iff {P : BetaSingularBVP} (hc : P.bcC = 0) (hd : P.bcD = 1)
    {y : ℝ → ℝ} :
    P.HasBoundaryCond y ↔ derivWithin y (Set.Icc 0 1) 0 = P.bcA ∧ y 1 = P.bcB := by
  rw [hasBoundaryCond_iff, hc, hd, zero_mul, zero_add, one_mul]

/-- Pointwise fractional Lane–Emden equation at $x$. -/
def IsEqAt (P : BetaSingularBVP) (y : ℝ → ℝ) (x : ℝ) : Prop :=
  caputoDerivCeil P.alpha 0 y x + (P.lam / x ^ P.beta) * caputoDerivCeil P.beta 0 y x +
    P.forcing (y x) = 0

theorem isEqAt_iff (P : BetaSingularBVP) (y : ℝ → ℝ) (x : ℝ) :
    P.IsEqAt y x ↔
      caputoDerivCeil P.alpha 0 y x + (P.lam / x ^ P.beta) * caputoDerivCeil P.beta 0 y x +
        P.forcing (y x) = 0 := by
  rw [IsEqAt]

/-- A function $y$ is a solution of `P` on $(0, 1)$ when it satisfies the boundary conditions and
the fractional differential equation at every $x \in (0, 1)$. -/
def IsSolution (P : BetaSingularBVP) (y : ℝ → ℝ) : Prop :=
  P.HasBoundaryCond y ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, P.IsEqAt y x

theorem isSolution_iff (P : BetaSingularBVP) (y : ℝ → ℝ) :
    P.IsSolution y ↔ P.HasBoundaryCond y ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, P.IsEqAt y x := by
  rw [IsSolution]

/-- At $(\alpha, \beta) = (2, 1)$, `P.IsEqAt y x` coincides unconditionally with the classical
Lane–Emden equation `IsClassicalLaneEmdenEq P.lam (fun _ u ↦ P.forcing u) y x` for every
`y : ℝ → ℝ` and `x : ℝ`. -/
theorem isEqAt_two_one_iff {P : BetaSingularBVP} (hα : P.alpha = 2) (hβ : P.beta = 1)
    {y : ℝ → ℝ} {x : ℝ} :
    P.IsEqAt y x ↔ IsClassicalLaneEmdenEq P.lam (fun _ u ↦ P.forcing u) y x := by
  rw [isEqAt_iff, isClassicalLaneEmdenEq_def, hα, hβ, caputoDerivCeil_two, caputoDerivCeil_one,
    Real.rpow_one]
  constructor <;> intro h <;> linarith

end BetaSingularBVP

/-! ### Section 3: Quasilinearization, Haar Ansatz, and $\beta$-Order Caputo Evaluation -/

/-- Quasilinearized fractional Lane–Emden equation at $x$:
$D^\alpha y_{r+1}(x) + \frac{\lambda}{x^\beta} D^\beta y_{r+1}(x) =
-\bigl[f(y_r(x)) + (y_{r+1}(x) - y_r(x)) f'(y_r(x))\bigr]$. -/
def IsQuasilinearizedAt (P : BetaSingularBVP) (yPrev yNext : ℝ → ℝ) (x : ℝ) : Prop :=
  caputoDerivCeil P.alpha 0 yNext x + (P.lam / x ^ P.beta) * caputoDerivCeil P.beta 0 yNext x =
    -(P.forcing (yPrev x) + (yNext x - yPrev x) * deriv P.forcing (yPrev x))

theorem isQuasilinearizedAt_iff (P : BetaSingularBVP) (yPrev yNext : ℝ → ℝ) (x : ℝ) :
    IsQuasilinearizedAt P yPrev yNext x ↔
      caputoDerivCeil P.alpha 0 yNext x + (P.lam / x ^ P.beta) * caputoDerivCeil P.beta 0 yNext x =
        -(P.forcing (yPrev x) + (yNext x - yPrev x) * deriv P.forcing (yPrev x)) := by
  rw [IsQuasilinearizedAt]

/-- Normalized boundary offset constant $(\mathbf{b} - \mathbf{a}\mathbf{c} - \mathbf{a}\mathbf{d})
/ \mathbf{d}$. -/
noncomputable def bcOffset (P : BetaSingularBVP) : ℝ :=
  (P.bcB - P.bcA * P.bcC - P.bcA * P.bcD) / P.bcD

theorem bcOffset_def (P : BetaSingularBVP) :
    bcOffset P = (P.bcB - P.bcA * P.bcC - P.bcA * P.bcD) / P.bcD := by
  rw [bcOffset]

/-- The uniform Haar wavelet approximate solution $y_M(x)$ built from wavelet coefficients
$a \in \mathbb{R}^{2M}$. -/
noncomputable def haarApproxSol (P : BetaSingularBVP) (J : ℕ) (a : Fin (2 * haarM J) → ℝ)
    (x : ℝ) : ℝ :=
  (∑ i : Fin (2 * haarM J),
    a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
      (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
      riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1)) +
    P.bcA * x + bcOffset P

theorem haarApproxSol_def (P : BetaSingularBVP) (J : ℕ) (a : Fin (2 * haarM J) → ℝ) (x : ℝ) :
    haarApproxSol P J a x =
      (∑ i : Fin (2 * haarM J),
        a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
          (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
          riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1)) +
        P.bcA * x + bcOffset P := by
  rw [haarApproxSol]

/-- On $x \in [0, 1]$, `haarApproxSol` matches the closed-form `fracIntHaar` formula
identically. -/
theorem haarApproxSol_eq_fracIntHaar {P : BetaSingularBVP} (hα : 1 < P.alpha) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    haarApproxSol P J a x =
      (∑ i : Fin (2 * haarM J), a i * fracIntHaar J P.alpha (i.1 + 1) x) +
        P.bcA * x -
        (P.bcC / P.bcD) * ∑ i : Fin (2 * haarM J), a i * fracIntHaar J (P.alpha - 1) (i.1 + 1) 1 -
        (∑ i : Fin (2 * haarM J), a i * fracIntHaar J P.alpha (i.1 + 1) 1) +
        bcOffset P := by
  have hα0 : 0 < P.alpha := by linarith
  have hα1 : 0 < P.alpha - 1 := by linarith
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [haarApproxSol_def]
  have hterm : ∀ i : Fin (2 * haarM J),
      a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
        (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
        riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) =
      a i * fracIntHaar J P.alpha (i.1 + 1) x -
        (P.bcC / P.bcD) * (a i * fracIntHaar J (P.alpha - 1) (i.1 + 1) 1) -
        a i * fracIntHaar J P.alpha (i.1 + 1) 1 := fun i ↦ by
    rw [← fracIntHaar_eq_riemannLiouvilleIntegral hα0 (by omega) hx,
      ← fracIntHaar_eq_riemannLiouvilleIntegral hα1 (by omega) h1,
      ← fracIntHaar_eq_riemannLiouvilleIntegral hα0 (by omega) h1]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma uniformHaar_fun_eq_haar1D (J ϱ : ℕ) (hϱ : 1 ≤ ϱ) :
    uniformHaar J ϱ = haar1D (toHaar1DPair ϱ).1 (toHaar1DPair ϱ).2 :=
  funext (uniformHaar_eq_haar1D_toPair hϱ)

/-- Isolates the constant boundary-offset sum in `haarApproxSol P J a`. -/
theorem haarApproxSol_constPart_split (P : BetaSingularBVP) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, haarApproxSol P J a x =
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x) +
      P.bcA * x + C := by
  refine ⟨bcOffset P - (∑ i : Fin (2 * haarM J),
      a i * ((P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0
        (uniformHaar J (i.1 + 1)) 1 +
        riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1)), fun x ↦ ?_⟩
  rw [haarApproxSol_def]
  have hsplit : ∀ i : Fin (2 * haarM J),
      a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
        (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
        riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) =
      a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) x -
      a i * ((P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0
        (uniformHaar J (i.1 + 1)) 1 +
        riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) := fun i ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  ring

/-- Derivative within $[0, 1]$ of `haarApproxSol P J a` at any $x \in [0, 1]$:
$y_M'(x) = \sum_{\varrho = 1}^{2 M} a_\varrho I^{\alpha - 1} h_\varrho(x) + \mathbf{a}$. -/
theorem hasDerivWithinAt_haarApproxSol {P : BetaSingularBVP} (hα : 1 < P.alpha) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) (x : ℝ) :
    HasDerivWithinAt (haarApproxSol P J a)
      ((∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) x) + P.bcA)
      (Set.Icc 0 1) x := by
  obtain ⟨C, hC⟩ := haarApproxSol_constPart_split P J a
  rw [show haarApproxSol P J a = fun t ↦
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t) +
      (P.bcA * t + C) from funext fun t ↦ by rw [hC t]; ring]
  have hsum : HasDerivWithinAt
      (fun t ↦ ∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t)
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) x)
      (Set.Icc 0 1) x := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    rw [uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega)]
    exact (hasDerivWithinAt_riemannLiouvilleIntegral_haar1D_Icc hα
      (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 x).const_mul (a i)
  have hlin : HasDerivWithinAt (fun t ↦ P.bcA * t + C) P.bcA (Set.Icc 0 1) x := by
    simpa using (((hasDerivWithinAt_id x (Set.Icc 0 1)).const_mul P.bcA).add_const C)
  exact hsum.add hlin

/-- Explicit evaluation of `derivWithin (haarApproxSol P J a) (Set.Icc 0 1) x` for $1 < \alpha$
and $x \in [0, 1]$. -/
theorem derivWithin_haarApproxSol {P : BetaSingularBVP} (hα : 1 < P.alpha) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (haarApproxSol P J a) (Set.Icc 0 1) x =
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) x) + P.bcA :=
  (hasDerivWithinAt_haarApproxSol hα J a x).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

/-- Exact satisfaction of the boundary conditions `P.HasBoundaryCond` by `haarApproxSol P J a`
whenever $1 < \alpha$ and $\mathbf{d} \neq 0$. -/
theorem haarApproxSol_hasBoundaryCond {P : BetaSingularBVP} (hα : 1 < P.alpha) (hd : P.bcD ≠ 0)
    (J : ℕ) (a : Fin (2 * haarM J) → ℝ) :
    P.HasBoundaryCond (haarApproxSol P J a) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [BetaSingularBVP.hasBoundaryCond_iff]
  refine ⟨?_, ?_⟩
  · rw [derivWithin_haarApproxSol hα J a h0]
    simp
  · rw [derivWithin_haarApproxSol hα J a h1, haarApproxSol_def, bcOffset_def]
    have hsimp : (∑ i : Fin (2 * haarM J),
        a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1 -
          (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 -
          riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1)) =
      -(P.bcC / P.bcD) * ∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) 1 := by
      simp_rw [show ∀ i : Fin (2 * haarM J),
          a i * (riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1 -
            (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0
              (uniformHaar J (i.1 + 1)) 1 -
            riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1) =
          -(P.bcC / P.bcD) * (a i * riemannLiouvilleIntegral (P.alpha - 1) 0
            (uniformHaar J (i.1 + 1)) 1) from fun i ↦ by ring,
        ← Finset.mul_sum]
    rw [hsimp, mul_one]
    field_simp [hd]
    ring

private lemma hasDerivAt_riemannLiouvilleIntegral_uniformHaar {α : ℝ} (hα : 1 < α)
    (J ϱ : ℕ) (hϱ : 1 ≤ ϱ) (t : ℝ) :
    HasDerivAt (riemannLiouvilleIntegral α 0 (uniformHaar J ϱ))
      (riemannLiouvilleIntegral (α - 1) 0 (uniformHaar J ϱ) t) t := by
  rw [uniformHaar_fun_eq_haar1D J ϱ hϱ]
  exact hasDerivAt_riemannLiouvilleIntegral_haar1D hα _ _ t

private lemma continuousOn_riemannLiouvilleIntegral_uniformHaar {ν : ℝ} (hν : 0 < ν)
    (J ϱ : ℕ) (hϱ : 1 ≤ ϱ) :
    ContinuousOn (riemannLiouvilleIntegral ν 0 (uniformHaar J ϱ)) (Set.Ici 0) := by
  rw [uniformHaar_fun_eq_haar1D J ϱ hϱ]
  exact continuousOn_riemannLiouvilleIntegral_haar1D hν _ _

/-- Everywhere differentiability of `haarApproxSol P J a` for $1 < \alpha$:
$y_M'(x) = \sum_{\varrho = 1}^{2 M} a_\varrho I^{\alpha - 1} h_\varrho(x) + \mathbf{a}$. -/
theorem hasDerivAt_haarApproxSol {P : BetaSingularBVP} (hα : 1 < P.alpha) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) (x : ℝ) :
    HasDerivAt (haarApproxSol P J a)
      ((∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) x) + P.bcA) x := by
  obtain ⟨C, hC⟩ := haarApproxSol_constPart_split P J a
  rw [show haarApproxSol P J a = fun t ↦
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t) +
      (P.bcA * t + C) from funext fun t ↦ by rw [hC t]; ring]
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) t)
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) x) x :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_riemannLiouvilleIntegral_uniformHaar hα J (i.1 + 1) (by omega) x).const_mul (a i)
  have hlin : HasDerivAt (fun t ↦ P.bcA * t + C) P.bcA x := by
    simpa using (((hasDerivAt_id' x).const_mul P.bcA).add_const C)
  exact hsum.add hlin

/-- Exact Caputo fractional derivative of order $\beta \in (0, 1]$ of `haarApproxSol` on
$(0, \infty)$:
$D^\beta y_M(x) = \sum_{\varrho = 1}^{2 M} a_\varrho I^{\alpha - \beta} h_\varrho(x) +
\frac{\mathbf{a} \Gamma(2)}{\Gamma(2 - \beta)} x^{1 - \beta}$. -/
theorem caputoDerivCeil_beta_haarApproxSol {P : BetaSingularBVP} (hα : 1 < P.alpha)
    (hβ0 : 0 < P.beta) (hβ1 : P.beta ≤ 1) (J : ℕ) (a : Fin (2 * haarM J) → ℝ)
    {x : ℝ} (hx : 0 < x) :
    caputoDerivCeil P.beta 0 (haarApproxSol P J a) x =
      (∑ i : Fin (2 * haarM J),
        a i * riemannLiouvilleIntegral (P.alpha - P.beta) 0 (uniformHaar J (i.1 + 1)) x) +
      P.bcA * (Real.Gamma 2 / Real.Gamma (2 - P.beta)) * x ^ (1 - P.beta) := by
  have hα1 : 0 < P.alpha - 1 := by linarith
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (haarApproxSol P J a) t =
        (∑ i : Fin (2 * haarM J),
          a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t) + P.bcA :=
    fun t _ ↦ (hasDerivAt_haarApproxSol hα J a t).deriv
  rcases eq_or_lt_of_le hβ1 with hβeq | hβlt
  · rw [hβeq, caputoDerivCeil_one, hderiv x hx, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
      show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    simp [sub_eq_add_neg]
  · rw [caputoDerivCeil_eq_caputoDeriv hβ0 hβlt, caputoDeriv_def]
    have hcongr : riemannLiouvilleIntegral (1 - P.beta) 0 (deriv (haarApproxSol P J a)) x =
        riemannLiouvilleIntegral (1 - P.beta) 0
          ((fun t ↦ ∑ i : Fin (2 * haarM J),
            a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t) +
            fun _ ↦ P.bcA) x :=
      riemannLiouvilleIntegral_congr fun t ht ↦ hderiv t ht.1
    have h1β : 0 < 1 - P.beta := sub_pos.mpr hβlt
    have hint_term : ∀ i : Fin (2 * haarM J),
        RiemannLiouvilleIntegrable (1 - P.beta) 0
          (fun t ↦ a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t)
          x := fun i ↦ by
      have hc : ContinuousOn
          (fun t ↦ a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t)
          (Set.Icc 0 x) :=
        continuousOn_const.mul
          ((continuousOn_riemannLiouvilleIntegral_uniformHaar hα1 J (i.1 + 1) (by omega)).mono
            (fun t ht ↦ ht.1))
      exact hc.riemannLiouvilleIntegrable h1β
    have hsub (s : Finset (Fin (2 * haarM J))) :
        RiemannLiouvilleIntegrable (1 - P.beta) 0
          (fun t ↦ ∑ i ∈ s,
            a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t) x ∧
        riemannLiouvilleIntegral (1 - P.beta) 0
          (fun t ↦ ∑ i ∈ s,
            a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t) x =
          ∑ i ∈ s, riemannLiouvilleIntegral (1 - P.beta) 0
            (fun t ↦ a i * riemannLiouvilleIntegral (P.alpha - 1) 0
              (uniformHaar J (i.1 + 1)) t) x := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨riemannLiouvilleIntegrable_zero _ _ _, riemannLiouvilleIntegral_zero _ _ _⟩
      | @insert i s hi ih =>
        have hfn : (fun t ↦ ∑ j ∈ insert i s,
              a j * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (j.1 + 1)) t) =
            (fun t ↦ a i * riemannLiouvilleIntegral (P.alpha - 1) 0
              (uniformHaar J (i.1 + 1)) t) +
            (fun t ↦ ∑ j ∈ s, a j * riemannLiouvilleIntegral (P.alpha - 1) 0
              (uniformHaar J (j.1 + 1)) t) :=
          funext fun t ↦ by rw [Finset.sum_insert hi, Pi.add_apply]
        rw [hfn, Finset.sum_insert hi]
        exact ⟨(hint_term i).add ih.1,
          by rw [riemannLiouvilleIntegral_add (hint_term i) ih.1, ih.2]⟩
    have hint_sum : RiemannLiouvilleIntegrable (1 - P.beta) 0
        (fun t ↦ ∑ i : Fin (2 * haarM J),
          a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t) x :=
      (hsub Finset.univ).1
    have hint_const : RiemannLiouvilleIntegrable (1 - P.beta) 0 (fun _ : ℝ ↦ P.bcA) x :=
      ContinuousOn.riemannLiouvilleIntegrable h1β continuousOn_const
    have hsum_int :
        riemannLiouvilleIntegral (1 - P.beta) 0
          (fun t ↦ ∑ i : Fin (2 * haarM J),
            a i * riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1)) t) x =
          ∑ i : Fin (2 * haarM J),
            a i * riemannLiouvilleIntegral (P.alpha - P.beta) 0 (uniformHaar J (i.1 + 1)) x := by
      rw [(hsub Finset.univ).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change riemannLiouvilleIntegral (1 - P.beta) 0
          (a i • riemannLiouvilleIntegral (P.alpha - 1) 0 (uniformHaar J (i.1 + 1))) x = _
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
        uniformHaar_fun_eq_haar1D J (i.1 + 1) (by omega),
        riemannLiouvilleIntegral_riemannLiouvilleIntegral_haar1D h1β hα1 _ _ x]
      congr 2; ring
    have hconst_int :
        riemannLiouvilleIntegral (1 - P.beta) 0 (fun _ : ℝ ↦ P.bcA) x =
          P.bcA * (Real.Gamma 2 / Real.Gamma (2 - P.beta)) * x ^ (1 - P.beta) := by
      rw [riemannLiouvilleIntegral_const h1β hx.le P.bcA, sub_zero, smul_eq_mul,
        show (1 - P.beta + 1 : ℝ) = 2 - P.beta by ring,
        show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      simp only [Nat.factorial_one, Nat.cast_one]
      ring
    rw [hcongr, riemannLiouvilleIntegral_add hint_sum hint_const, hsum_int, hconst_int]

end Papers.arxiv_2408_10212
