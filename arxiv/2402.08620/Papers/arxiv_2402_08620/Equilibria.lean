module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and
Santiago F. Elena, "Quasineutral multistability in an epidemiological-like model for
defective-helper betacoronavirus infection in cell cultures", arXiv:2402.08620 (v2),
https://arxiv.org/abs/2402.08620. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_08620.Model
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization Spectra and Local Stability of the Equilibrium Planes

This module computes the exact characteristic polynomials, eigenvalues, algebraic and geometric
multiplicities (semisimplicity), and local stability regimes for the origin equilibrium
$\mathcal{O}$ and the three planes of equilibria $\Pi_{C C_D}$, $\Pi_{C_D D}$, and $\Pi_{V D}$ of
the defective-helper betacoronavirus model.

## Main declarations

* **Origin equilibrium** (`charpoly_jacobian_origin`, `finrank_ker_jacobian_origin`,
  `finrank_eigenspace_neg_alpha_origin`): exact characteristic polynomial $X^4 (X + \alpha)^2$
  and semisimplicity of eigenvalues $0$ (multiplicity $4$) and $-\alpha$ (multiplicity $2$).
* **Plane $\Pi_{C C_D}$** (`discriminantCCD`, `eigCCDPlus`, `eigCCDMinus`,
  `charpoly_jacobian_planeCCD`, `eigCCDPlus_nonneg_iff`, `eigCCDPlus_neg_iff`,
  `eigCCDPlus_pos_iff`, `eigCCDPlus_eq_zero_iff`, `eigCCDMinus_neg`,
  `finrank_ker_jacobian_planeCCD_of_c_pos`, `not_semisimple_zero_planeCCD_on_critical_line`):
  exact polynomial $X^2 (X + \alpha)(X + \iota C)(X - \varepsilon_+)(X - \varepsilon_-)$,
  nonnegativity of the discriminant, realness of all eigenvalues, exact sign criteria
  $\varepsilon_+ \ge 0 \iff (B/(1+\beta) - 1) C \ge (1 - B/(1+\beta+\delta)) C_D$, and
  semisimplicity of the double $0$-eigenvalue for $C > 0$ away from the critical line.
* **Plane $\Pi_{C_D D}$** (`discriminantCDD`, `eigCDDPlus`, `eigCDDMinus`,
  `charpoly_jacobian_planeCDD`, `eigCDDPlus_nonneg_iff`, `eigCDDPlus_pos_iff`,
  `eigCDDPlus_neg_iff`, `eigCDDMinus_neg`, `eigCDDPlus_eq_eigCCDPlus_zero`,
  `finrank_ker_jacobian_planeCDD_of_pos`, `finrank_ker_jacobian_planeCDD_of_cd_zero`): exact
  charpoly $X^2 (X + \iota D)(X + \iota D + \alpha)(X - \lambda_+)(X - \lambda_-)$,
  nonnegativity of the discriminant, exact sign criterion $\lambda_+ \ge 0 \iff
  B \ge 1 + \beta + \delta$ for $C_D > 0$, semisimplicity of $0$ on the interior and at
  $C_D = 0, D > 0$, and the identity $\lambda_+(C_D) = \varepsilon_+(0, C_D)$.
* **Plane $\Pi_{V D}$** (`charpoly_jacobian_planeVD`, `eigenvalues_planeVD_nonpos`,
  `eigenvalues_planeVD_neg`, `finrank_ker_jacobian_planeVD_of_v_pos`): exact characteristic
  polynomial $X^2 (X + \iota V)(X + \alpha)(X + \iota(V+D))(X + \iota D + \alpha)$, nonpositivity of
  all six eigenvalues, and semisimplicity of the $0$-eigenvalue for $V > 0$.
* **Three parameter regimes** (`stability_case_high_burst`, `stability_case_intermediate_burst`,
  `stability_case_low_burst`, `stability_intermediate_separating_line`,
  `stability_intermediate_eta_kappa_form`): complete characterization of the three regimes
  $B > 1 + \beta + \delta$, $1 + \beta < B < 1 + \beta + \delta$ (including the separating line
  $C / C_D = (1 - B/(1+\beta+\delta)) / (B/(1+\beta) - 1)$), and $0 < B < 1 + \beta$.
* **Counterexamples for edge-case semisimplicity and boundary degeneracies**
  (`not_semisimple_neg_alpha_planeVD_witness`, `eigCDDPlus_zero_of_cd_zero`): explicit verified
  witnesses documenting the exact boundary cases noted in `README.md#formalization-notes`.

## Source correspondence

All references are to `MunozLazHillOlmSardElena24_v2.tex`
(`arXiv:2402.08620v2`):
* Section 4.1, Lemma (The origin and its local stability, lines 356–358):
  `charpoly_jacobian_origin`, `finrank_ker_jacobian_origin`,
  `finrank_eigenspace_neg_alpha_origin`.
* Section 4.1, Proposition `\label{lem:equilibria}` (lines 360–412) and Eqs.
  `\label{Pi:C:CD:vaps}`, `\label{Pi:VD:vaps}`: `charpoly_jacobian_planeCCD`,
  `discriminantCCD_nonneg`, `charpoly_jacobian_planeCDD`, `discriminantCDD_nonneg`,
  `charpoly_jacobian_planeVD`.
* Section 4.1, Eqs. `\label{lambda_plus:nonnegative}`, Table `\label{tab:stability}`, and
  Remark 1 (lines 415–520): `eigCDDPlus_nonneg_iff`, `eigCCDPlus_nonneg_iff`,
  `stability_case_high_burst`, `stability_case_intermediate_burst`, `stability_case_low_burst`,
  `eigCDDPlus_eq_eigCCDPlus_zero`.

## Formalization Notes

Documents two edge-case subtleties in Section 4.1 with explicit counterexamples:
1. On $\Pi_{V D}$ when $\iota V = \alpha$ (with $D > 0$), the repeated eigenvalue $-\alpha$ has a
   non-trivial Jordan block of size $2$ and is therefore not semisimple
   (`not_semisimple_neg_alpha_planeVD_witness`).
2. On the boundary $C_D = 0, D > 0$ of $\Pi_{C_D D}$, $\lambda_+(0) = 0$ identically regardless of
   $B$ (`eigCDDPlus_zero_of_cd_zero`); the strict equivalences $\lambda_+ \ge 0 \iff B \ge
   1 + \beta + \delta$ and $\lambda_+ < 0 \iff B < 1 + \beta + \delta$ hold for $C_D > 0$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08620

open Polynomial Matrix

/-! ### Discriminants and non-trivial eigenvalues on $\Pi_{C C_D}$ and $\Pi_{C_D D}$ -/

/-- Discriminant appearing in the eigenvalues $\varepsilon_\pm$ on $\Pi_{C C_D}$:
$\Delta_{C C_D}(C, C_D) = 4 \alpha C \eta \iota + (\iota(C + C_D) - \alpha)^2 +
4 \alpha C_D \eta \iota / \kappa$. -/
noncomputable def discriminantCCD (p : Params) (c cd : ℝ) : ℝ :=
  4 * p.α * c * p.eta * p.ι + (p.ι * (c + cd) - p.α) ^ 2 + 4 * p.α * cd * p.eta * p.ι / p.kappa

/-- Definitional equation for `discriminantCCD`. -/
lemma discriminantCCD_def (p : Params) (c cd : ℝ) :
    discriminantCCD p c cd =
      4 * p.α * c * p.eta * p.ι + (p.ι * (c + cd) - p.α) ^ 2 +
        4 * p.α * cd * p.eta * p.ι / p.kappa := rfl

/-- The discriminant on $\Pi_{C C_D}$ is nonnegative whenever $C, C_D \ge 0$. -/
lemma discriminantCCD_nonneg (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    0 ≤ discriminantCCD p c cd := by
  rw [discriminantCCD_def]
  have h1 : 0 ≤ 4 * p.α * c * p.eta * p.ι := by
    have := p.α_pos.le; have := p.eta_pos.le; have := p.ι_pos.le; positivity
  have h2 : 0 ≤ (p.ι * (c + cd) - p.α) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ 4 * p.α * cd * p.eta * p.ι / p.kappa := by
    have := p.α_pos.le; have := p.eta_pos.le; have := p.ι_pos.le; have := p.kappa_pos.le; positivity
  linarith

/-- The larger nontrivial eigenvalue $\varepsilon_+$ of the Jacobian on $\Pi_{C C_D}$. -/
noncomputable def eigCCDPlus (p : Params) (c cd : ℝ) : ℝ :=
  -(p.ι * (c + cd) + p.α) / 2 + Real.sqrt (discriminantCCD p c cd) / 2

/-- Definitional equation for `eigCCDPlus`. -/
lemma eigCCDPlus_def (p : Params) (c cd : ℝ) :
    eigCCDPlus p c cd =
      -(p.ι * (c + cd) + p.α) / 2 + Real.sqrt (discriminantCCD p c cd) / 2 := rfl

/-- The smaller nontrivial eigenvalue $\varepsilon_-$ of the Jacobian on $\Pi_{C C_D}$. -/
noncomputable def eigCCDMinus (p : Params) (c cd : ℝ) : ℝ :=
  -(p.ι * (c + cd) + p.α) / 2 - Real.sqrt (discriminantCCD p c cd) / 2

/-- Definitional equation for `eigCCDMinus`. -/
lemma eigCCDMinus_def (p : Params) (c cd : ℝ) :
    eigCCDMinus p c cd =
      -(p.ι * (c + cd) + p.α) / 2 - Real.sqrt (discriminantCCD p c cd) / 2 := rfl

/-- Sum of the quadratic eigenvalues on $\Pi_{C C_D}$:
$\varepsilon_+ + \varepsilon_- = -(\iota(C + C_D) + \alpha)$. -/
lemma eigCCDPlus_add_eigCCDMinus (p : Params) (c cd : ℝ) :
    eigCCDPlus p c cd + eigCCDMinus p c cd = -(p.ι * (c + cd) + p.α) := by
  unfold eigCCDPlus eigCCDMinus
  ring

/-- Product of the quadratic eigenvalues on $\Pi_{C C_D}$:
$\varepsilon_+ \varepsilon_- = \alpha \iota (C + C_D) - \alpha \eta \iota C
- \alpha \eta \iota C_D / \kappa$. -/
lemma eigCCDPlus_mul_eigCCDMinus (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    eigCCDPlus p c cd * eigCCDMinus p c cd =
      p.α * p.ι * (c + cd) - p.α * p.eta * p.ι * c - p.α * p.eta * p.ι * cd / p.kappa := by
  unfold eigCCDPlus eigCCDMinus
  have hsq : Real.sqrt (discriminantCCD p c cd) ^ 2 = discriminantCCD p c cd :=
    Real.sq_sqrt (discriminantCCD_nonneg p hc hcd)
  have hcalc :
      (-(p.ι * (c + cd) + p.α) / 2 + Real.sqrt (discriminantCCD p c cd) / 2) *
        (-(p.ι * (c + cd) + p.α) / 2 - Real.sqrt (discriminantCCD p c cd) / 2) =
      ((p.ι * (c + cd) + p.α) ^ 2 - Real.sqrt (discriminantCCD p c cd) ^ 2) / 4 := by ring
  rw [hcalc, hsq, discriminantCCD_def]
  ring

/-- Discriminant appearing in the eigenvalues $\lambda_\pm$ on $\Pi_{C_D D}$:
$\Delta_{C_D D}(C_D) = (\iota C_D - \alpha)^2 + 4 \alpha C_D \eta \iota / \kappa$. -/
noncomputable def discriminantCDD (p : Params) (cd : ℝ) : ℝ :=
  (p.ι * cd - p.α) ^ 2 + 4 * p.α * cd * p.eta * p.ι / p.kappa

/-- Definitional equation for `discriminantCDD`. -/
lemma discriminantCDD_def (p : Params) (cd : ℝ) :
    discriminantCDD p cd = (p.ι * cd - p.α) ^ 2 + 4 * p.α * cd * p.eta * p.ι / p.kappa := rfl

/-- The discriminant on $\Pi_{C_D D}$ is nonnegative whenever $C_D \ge 0$. -/
lemma discriminantCDD_nonneg (p : Params) {cd : ℝ} (hcd : 0 ≤ cd) :
    0 ≤ discriminantCDD p cd := by
  rw [discriminantCDD_def]
  have h1 : 0 ≤ (p.ι * cd - p.α) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 4 * p.α * cd * p.eta * p.ι / p.kappa := by
    have := p.α_pos.le; have := p.eta_pos.le; have := p.ι_pos.le; have := p.kappa_pos.le; positivity
  linarith

/-- The larger nontrivial eigenvalue $\lambda_+$ of the Jacobian on $\Pi_{C_D D}$. -/
noncomputable def eigCDDPlus (p : Params) (cd : ℝ) : ℝ :=
  -(p.ι * cd + p.α) / 2 + Real.sqrt (discriminantCDD p cd) / 2

/-- Definitional equation for `eigCDDPlus`. -/
lemma eigCDDPlus_def (p : Params) (cd : ℝ) :
    eigCDDPlus p cd = -(p.ι * cd + p.α) / 2 + Real.sqrt (discriminantCDD p cd) / 2 := rfl

/-- The smaller nontrivial eigenvalue $\lambda_-$ of the Jacobian on $\Pi_{C_D D}$. -/
noncomputable def eigCDDMinus (p : Params) (cd : ℝ) : ℝ :=
  -(p.ι * cd + p.α) / 2 - Real.sqrt (discriminantCDD p cd) / 2

/-- Definitional equation for `eigCDDMinus`. -/
lemma eigCDDMinus_def (p : Params) (cd : ℝ) :
    eigCDDMinus p cd = -(p.ι * cd + p.α) / 2 - Real.sqrt (discriminantCDD p cd) / 2 := rfl

/-- Remark 1 (item 4): $\lambda_+(C_D) = \varepsilon_+(0, C_D)$. -/
lemma eigCDDPlus_eq_eigCCDPlus_zero (p : Params) (cd : ℝ) :
    eigCDDPlus p cd = eigCCDPlus p 0 cd := by
  unfold eigCDDPlus eigCCDPlus discriminantCDD discriminantCCD
  simp

/-- Corresponding identity for the minus branch: $\lambda_-(C_D) = \varepsilon_-(0, C_D)$. -/
lemma eigCDDMinus_eq_eigCCDMinus_zero (p : Params) (cd : ℝ) :
    eigCDDMinus p cd = eigCCDMinus p 0 cd := by
  unfold eigCDDMinus eigCCDMinus discriminantCDD discriminantCCD
  simp

/-- Sum of the quadratic eigenvalues on $\Pi_{C_D D}$:
$\lambda_+ + \lambda_- = -(\iota C_D + \alpha)$. -/
lemma eigCDDPlus_add_eigCDDMinus (p : Params) (cd : ℝ) :
    eigCDDPlus p cd + eigCDDMinus p cd = -(p.ι * cd + p.α) := by
  unfold eigCDDPlus eigCDDMinus
  ring

/-- Product of the quadratic eigenvalues on $\Pi_{C_D D}$:
$\lambda_+ \lambda_- = \alpha \iota C_D (1 - \eta / \kappa)$. -/
lemma eigCDDPlus_mul_eigCDDMinus (p : Params) {cd : ℝ} (hcd : 0 ≤ cd) :
    eigCDDPlus p cd * eigCDDMinus p cd = p.α * p.ι * cd * (1 - p.eta / p.kappa) := by
  rw [eigCDDPlus_eq_eigCCDPlus_zero, eigCDDMinus_eq_eigCCDMinus_zero,
    eigCCDPlus_mul_eigCCDMinus p le_rfl hcd]
  ring

/-- The smaller eigenvalue $\varepsilon_-$ is strictly negative for all $C, C_D \ge 0$. -/
lemma eigCCDMinus_neg (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    eigCCDMinus p c cd < 0 := by
  unfold eigCCDMinus
  have h1 : 0 < p.ι * (c + cd) + p.α := by nlinarith [p.ι_pos, p.α_pos]
  have h2 : 0 ≤ Real.sqrt (discriminantCCD p c cd) := Real.sqrt_nonneg _
  linarith

/-- The smaller eigenvalue $\lambda_-$ is strictly negative for all $C_D \ge 0$. -/
lemma eigCDDMinus_neg (p : Params) {cd : ℝ} (hcd : 0 ≤ cd) :
    eigCDDMinus p cd < 0 := by
  rw [eigCDDMinus_eq_eigCCDMinus_zero]
  exact eigCCDMinus_neg p le_rfl hcd

/-! ### Exact characteristic polynomials of the $6 \times 6$ Jacobian -/

/-- Helper lemma to compute the determinant of a $6 \times 6$ matrix over a commutative ring
by expanding along row 0, or via explicit Laplace expansion on sparse matrices. Here we compute
characteristic polynomials directly using `Matrix.det_succ_row_zero` and `Fin.sum_univ_six`. -/
private lemma det_fin6 {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = ∑ σ : Equiv.Perm (Fin 6), Equiv.Perm.sign σ • ∏ i : Fin 6, M (σ i) i :=
  Matrix.det_apply M

/-- Helper: characteristic polynomial of a lower-triangular $6 \times 6$ matrix is the product
of $(X - M_{ii})$. -/
private lemma charpoly_of_isLowerTriangular (M : Matrix (Fin 6) (Fin 6) ℝ)
    (hL : ∀ i j : Fin 6, i < j → M i j = 0) :
    M.charpoly = ∏ i : Fin 6, (X - C (M i i)) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have htri : (Matrix.scalar (Fin 6) X - C.mapMatrix M).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := OrderDual.ofDual_lt_ofDual.mp hij
    have h0 : M i j = 0 := hL i j hlt
    simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      h0, map_zero, sub_zero]
    exact Matrix.diagonal_apply_ne _ hlt.ne
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma state_origin_coords :
    stateC origin = 0 ∧ stateCV origin = 0 ∧ stateCD origin = 0 ∧
      stateCDV origin = 0 ∧ stateV origin = 0 ∧ stateD origin = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Lemma (The origin and its local stability): the characteristic polynomial of the Jacobian
at the origin $\mathcal{O} = (0,0,0,0,0,0)$ is $X^4 (X + \alpha)^2$. -/
theorem charpoly_jacobian_origin (p : Params) :
    (jacobianMatrix p origin).charpoly = X ^ 4 * (X + C p.α) ^ 2 := by
  have hcoord := state_origin_coords
  have hL : ∀ i j : Fin 6, i < j → jacobianMatrix p origin i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simp [jacobianMatrix_apply, hcoord.1, hcoord.2.1, hcoord.2.2.1]
  rw [charpoly_of_isLowerTriangular _ hL, Fin.prod_univ_six]
  simp only [jacobianMatrix_apply, hcoord.1, hcoord.2.1, hcoord.2.2.1, hcoord.2.2.2.2.1,
    hcoord.2.2.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, mul_zero, add_zero, zero_add,
    map_zero, sub_zero, map_neg, sub_neg_eq_add]
  ring

private lemma finrank_span_eq_of_coord_basis {k : ℕ} (f : Fin k → (Fin 6 → ℝ))
    (idx : Fin k → Fin 6) (hbasis : ∀ a b : Fin k, f a (idx b) = if a = b then 1 else 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = k := by
  have hind : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hj := congrFun hg (idx b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hbasis] at hj
    simpa using hj
  rw [finrank_span_eq_card hind, Fintype.card_fin]

private lemma finrank_span_pair_of_coords {u₁ u₂ : Fin 6 → ℝ} {i₁ i₂ : Fin 6}
    (h11 : u₁ i₁ = 1) (h12 : u₁ i₂ = 0) (h21 : u₂ i₁ = 0) (h22 : u₂ i₂ = 1) :
    Module.finrank ℝ (Submodule.span ℝ {u₁, u₂}) = 2 := by
  let f : Fin 2 → (Fin 6 → ℝ) := ![u₁, u₂]
  have hrange : Set.range f = {u₁, u₂} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [f]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange]
  refine finrank_span_eq_of_coord_basis f ![i₁, i₂] fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [f, h11, h12, h21, h22]

private lemma finrank_span_piSingle_of_injective {k : ℕ} (idx : Fin k → Fin 6)
    (hinj : Function.Injective idx) :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun a : Fin k => (Pi.single (idx a) (1 : ℝ) : Fin 6 → ℝ))) =
      k := by
  refine finrank_span_eq_of_coord_basis (fun a => Pi.single (idx a) 1) idx fun a b => ?_
  by_cases h : a = b
  · subst h; simp
  · simp [h, hinj.ne (Ne.symm h)]

private lemma finrank_span_pair_piSingle {i₁ i₂ : Fin 6} (hne : i₁ ≠ i₂) :
    Module.finrank ℝ
      (Submodule.span ℝ {(Pi.single i₁ (1 : ℝ) : Fin 6 → ℝ), Pi.single i₂ 1}) = 2 := by
  let idx : Fin 2 → Fin 6 := ![i₁, i₂]
  have hrange : Set.range (fun a : Fin 2 => (Pi.single (idx a) (1 : ℝ) : Fin 6 → ℝ)) =
      {(Pi.single i₁ (1 : ℝ) : Fin 6 → ℝ), Pi.single i₂ 1} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [idx]
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange]
  refine finrank_span_piSingle_of_injective idx ?_
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [idx]

/-- The $0$-eigenspace of the Jacobian at the origin has dimension $4$ (matching its algebraic
multiplicity $4$, so $0$ is semisimple). -/
theorem finrank_ker_jacobian_origin (p : Params) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p origin))) = 4 := by
  have hcoord := state_origin_coords
  have hker_mem : ∀ v : Fin 6 → ℝ,
      v ∈ LinearMap.ker (Matrix.toLin' (jacobianMatrix p origin)) ↔ v 1 = 0 ∧ v 3 = 0 := by
    intro v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      refine ⟨?_, ?_⟩
      · have h := congrFun hv 1
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          jacobianMatrix_apply, hcoord.1, hcoord.2.1, hcoord.2.2.2.2.1, hcoord.2.2.2.2.2,
          Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
          show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          mul_zero, zero_mul, add_zero, zero_add, Pi.zero_apply] at h
        nlinarith [p.α_pos]
      · have h := congrFun hv 3
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          jacobianMatrix_apply, hcoord.2.1, hcoord.2.2.1, hcoord.2.2.2.2.1, hcoord.2.2.2.2.2,
          Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
          show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          mul_zero, zero_mul, add_zero, zero_add, Pi.zero_apply] at h
        nlinarith [p.α_pos]
    · rintro ⟨hv1, hv3⟩
      ext i
      fin_cases i <;>
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
          jacobianMatrix_apply, hcoord.1, hcoord.2.1, hcoord.2.2.1, hcoord.2.2.2.2.1,
          hcoord.2.2.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, hv1, hv3, mul_zero, zero_mul, add_zero,
          zero_add, Pi.zero_apply]
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p origin)) =
      Submodule.span ℝ {Pi.single (0 : Fin 6) (1 : ℝ), Pi.single 2 1,
        Pi.single 4 1, Pi.single 5 1} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨h1, h3⟩ := (hker_mem v).mp hv
      have hv_eq : v = v 0 • Pi.single (0 : Fin 6) (1 : ℝ) + v 2 • Pi.single 2 1 +
          v 4 • Pi.single 4 1 + v 5 • Pi.single 5 1 := by
        ext i; fin_cases i <;> simp [h1, h3]
      rw [hv_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro v (rfl | rfl | rfl | rfl) <;>
        exact (hker_mem _).mpr ⟨by simp, by simp⟩
  rw [hker]
  let idx : Fin 4 → Fin 6 := ![0, 2, 4, 5]
  have hrange : Set.range (fun a : Fin 4 => (Pi.single (idx a) (1 : ℝ) : Fin 6 → ℝ)) =
      {Pi.single (0 : Fin 6) (1 : ℝ), Pi.single 2 1, Pi.single 4 1, Pi.single 5 1} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [idx]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rw [← hrange]
  refine finrank_span_piSingle_of_injective idx ?_
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [idx]

/-- The $(-\alpha)$-eigenspace of the Jacobian at the origin has dimension $2$ (matching its
algebraic multiplicity $2$, so $-\alpha$ is semisimple). -/
theorem finrank_eigenspace_neg_alpha_origin (p : Params) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p origin) +
      p.α • LinearMap.id)) = 2 := by
  have hcoord := state_origin_coords
  let u₁ : Fin 6 → ℝ := ![0, 1, 0, 0, -p.eta, -(p.β * p.eta)]
  let u₂ : Fin 6 → ℝ := ![0, 0, 0, 1, -(p.eta / p.kappa), -((p.β + p.δ) * p.eta / p.kappa)]
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p origin) +
      p.α • LinearMap.id) = Submodule.span ℝ {u₁, u₂} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hα_ne : p.α ≠ 0 := ne_of_gt p.α_pos
      have hmul_eval : ∀ i : Fin 6,
          (∑ j : Fin 6, jacobianMatrix p origin i j * v j) + p.α * v i = 0 := fun i => by
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using congrFun hv i
      have h0 : v 0 = 0 := by
        have h := hmul_eval 0
        simp only [Fin.sum_univ_six, jacobianMatrix_apply, hcoord.1, hcoord.2.2.2.2.1,
          hcoord.2.2.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, add_zero, mul_zero, zero_mul, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hα_ne
      have h2 : v 2 = 0 := by
        have h := hmul_eval 2
        simp only [Fin.sum_univ_six, jacobianMatrix_apply, hcoord.1, hcoord.2.2.1,
          hcoord.2.2.2.2.1, hcoord.2.2.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, mul_zero, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hα_ne
      have h4 : v 4 = -p.eta * v 1 - (p.eta / p.kappa) * v 3 := by
        have h := hmul_eval 4
        simp only [Fin.sum_univ_six, jacobianMatrix_apply, hcoord.1, hcoord.2.2.1,
          hcoord.2.2.2.2.1, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, mul_zero, zero_mul, add_zero, zero_add] at h
        have hmul : p.α * (v 4 + p.eta * v 1 + p.eta / p.kappa * v 3) = 0 := by
          linear_combination h
        linarith [(mul_eq_zero.mp hmul).resolve_left hα_ne]
      have h5 : v 5 = -(p.β * p.eta) * v 1 - ((p.β + p.δ) * p.eta / p.kappa) * v 3 := by
        have h := hmul_eval 5
        simp only [Fin.sum_univ_six, jacobianMatrix_apply, hcoord.1, hcoord.2.1,
          hcoord.2.2.2.2.2, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, mul_zero, zero_mul, add_zero, zero_add,
          sub_zero] at h
        have hmul : p.α * (v 5 + p.β * p.eta * v 1 +
            (p.β + p.δ) * p.eta / p.kappa * v 3) = 0 := by
          linear_combination h
        linarith [(mul_eq_zero.mp hmul).resolve_left hα_ne]
      have hv_eq : v = v 1 • u₁ + v 3 • u₂ := by
        ext i
        fin_cases i
        · simp [u₁, u₂, h0]
        · simp [u₁, u₂]
        · simp [u₁, u₂, h2]
        · simp [u₁, u₂]
        · simp [u₁, u₂, h4]; ring
        · simp [u₁, u₂, h5]; ring
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      rintro v (rfl | rfl) <;>
      · rw [SetLike.mem_coe, LinearMap.mem_ker]
        ext i; fin_cases i <;>
          simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
            jacobianMatrix_apply, hcoord.1, hcoord.2.1, hcoord.2.2.1, hcoord.2.2.2.2.1,
            hcoord.2.2.2.2.2, u₁, u₂] <;> ring
  rw [hker]
  exact finrank_span_pair_of_coords (i₁ := 1) (i₂ := 3) rfl rfl rfl rfl

/-- Explicit expansion of a $6 \times 6$ determinant via successive row expansions along row 0. -/
private lemma det_fin6_expand {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 6) R) :
    M.det = ∑ j : Fin 6, (-1 : R) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero M

/-- Explicit expansion of a $5 \times 5$ determinant along row 0. -/
private lemma det_fin5_expand {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det = ∑ j : Fin 5, (-1 : R) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero M

/-- Explicit expansion of a $4 \times 4$ determinant along row 0. -/
private lemma det_fin4_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = ∑ j : Fin 4, (-1 : R) ^ (j : ℕ) * M 0 j * (M.submatrix Fin.succ j.succAbove).det :=
  Matrix.det_succ_row_zero M

/-- Proposition `\label{lem:equilibria}` (c): the characteristic polynomial of the Jacobian at
any point $(0, 0, 0, 0, V, D) \in \Pi_{V D}$ is
$X^2 (X + \iota V)(X + \alpha)(X + \iota(V+D))(X + \iota D + \alpha)$. -/
theorem charpoly_jacobian_planeVD (p : Params) (v d : ℝ) :
    (jacobianMatrix p (mkState 0 0 0 0 v d)).charpoly =
      X ^ 2 * (X + C (p.ι * v)) * (X + C p.α) *
        (X + C (p.ι * (v + d))) * (X + C (p.ι * d + p.α)) := by
  have hL : ∀ i j : Fin 6, i < j → jacobianMatrix p (mkState 0 0 0 0 v d) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simp [jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState]
  rw [charpoly_of_isLowerTriangular _ hL, Fin.prod_univ_six]
  simp only [jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
    stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, mul_zero, add_zero, map_zero, sub_zero,
    neg_mul, map_neg, sub_neg_eq_add, map_add, map_mul]
  ring

/-- Proposition `\label{lem:equilibria}` (a): the characteristic polynomial of the Jacobian at
any point $(C, 0, C_D, 0, 0, 0) \in \Pi_{C C_D}$ is
$X^2 (X + \alpha)(X + \iota C)(X - \varepsilon_+)(X - \varepsilon_-)$ for $C, C_D \ge 0$. -/
theorem charpoly_jacobian_planeCCD (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    (jacobianMatrix p (mkState c 0 cd 0 0 0)).charpoly =
      X ^ 2 * (X + C p.α) * (X + C (p.ι * c)) *
        (X - C (eigCCDPlus p c cd)) * (X - C (eigCCDMinus p c cd)) := by
  have hquad : (X - C (eigCCDPlus p c cd)) * (X - C (eigCCDMinus p c cd)) =
      X ^ 2 + C (p.ι * (c + cd) + p.α) * X +
        C (p.α * p.ι * (c + cd) - p.α * p.eta * p.ι * c -
          p.α * p.eta * p.ι * cd / p.kappa) := by
    have hsum := eigCCDPlus_add_eigCCDMinus p c cd
    have hprod := eigCCDPlus_mul_eigCCDMinus p hc hcd
    calc (X - C (eigCCDPlus p c cd)) * (X - C (eigCCDMinus p c cd))
        = X ^ 2 - C (eigCCDPlus p c cd + eigCCDMinus p c cd) * X +
            C (eigCCDPlus p c cd * eigCCDMinus p c cd) := by
          simp only [map_add, map_mul]; ring
      _ = _ := by rw [hsum, hprod, map_neg]; ring
  rw [mul_assoc (X ^ 2 * (X + C p.α) * (X + C (p.ι * c))), hquad]
  rw [Matrix.charpoly, Matrix.charmatrix]
  let fwd : Fin 6 → Fin 6 := ![0, 2, 5, 1, 3, 4]
  let bwd : Fin 6 → Fin 6 := ![0, 3, 1, 4, 5, 2]
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := fwd, invFun := bwd
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let M : Matrix (Fin 6) (Fin 6) ℝ[X] :=
    ((Matrix.scalar (Fin 6) X - C.mapMatrix (jacobianMatrix p (mkState c 0 cd 0 0 0)))ᵀ).reindex
      e.symm e.symm
  have hMdet : (Matrix.scalar (Fin 6) X -
      C.mapMatrix (jacobianMatrix p (mkState c 0 cd 0 0 0))).det = M.det := by
    rw [← Matrix.det_transpose, ← Matrix.det_reindex_self e.symm]
  rw [hMdet]
  have hM : ∀ i j : Fin 6, M i j =
      (if i = j then X else 0) -
        C (jacobianMatrix p (mkState c 0 cd 0 0 0) (e j) (e i)) := by
    intro i j
    have hij : e j = e i ↔ i = j := by rw [e.injective.eq_iff, eq_comm]
    dsimp only [M]
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    simp only [hij]
  rw [det_fin6_expand M, Fin.sum_univ_six]
  have hr0 : M 0 0 = X ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 0 4 = 0 ∧ M 0 5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hM, e, fwd, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2.1, hr0.2.2.2.2.1, hr0.2.2.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  set M1 : Matrix (Fin 5) (Fin 5) ℝ[X] := M.submatrix Fin.succ (0 : Fin 6).succAbove
  rw [det_fin5_expand M1, Fin.sum_univ_five]
  have hr1 : M1 0 0 = X ∧ M1 0 1 = 0 ∧ M1 0 2 = 0 ∧ M1 0 3 = 0 ∧ M1 0 4 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [M1, Matrix.submatrix_apply, hM, e, fwd, Fin.succ_zero_eq_one,
        Fin.succAbove_zero, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  set M2 : Matrix (Fin 4) (Fin 4) ℝ[X] := M1.submatrix Fin.succ (0 : Fin 5).succAbove
  rw [det_fin4_expand M2, Fin.sum_univ_four]
  have hr2 : M2 0 0 = X + C (p.ι * c) ∧ M2 0 1 = 0 ∧ M2 0 2 = 0 ∧ M2 0 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [M2, M1, Matrix.submatrix_apply, hM, e, fwd, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Fin.succAbove_zero, jacobianMatrix_apply, stateC_mkState,
        stateCV_mkState, stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  set M3 : Matrix (Fin 3) (Fin 3) ℝ[X] := M2.submatrix Fin.succ (0 : Fin 4).succAbove
  rw [Matrix.det_fin_three]
  have hM3_eval : ∀ i j : Fin 3, M3 i j =
      (if i = j then X else 0) -
        C (jacobianMatrix p (mkState c 0 cd 0 0 0)
          (e j.succ.succ.succ) (e i.succ.succ.succ)) := fun i j => by
    simp only [M3, M2, M1, Matrix.submatrix_apply, hM, Fin.succAbove_zero, Fin.succ_inj]
  have e00 : M3 0 0 = X + C p.α := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply, stateD_mkState]
  have e01 : M3 0 1 = 0 := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply, stateD_mkState]
  have e02 : M3 0 2 = -C (p.α * p.eta) := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply]
  have e10 : M3 1 0 = 0 := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply]
  have e11 : M3 1 1 = X + C p.α := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply]
  have e12 : M3 1 2 = -C (p.α * p.eta / p.kappa) := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply]
  have e20 : M3 2 0 = -C (p.ι * c) := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply, stateC_mkState]
  have e21 : M3 2 1 = -C (p.ι * cd) := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply, stateCD_mkState]
  have e22 : M3 2 2 = X + C (p.ι * (c + cd)) := by
    simp [hM3_eval, e, fwd, jacobianMatrix_apply, stateC_mkState, stateCD_mkState,
      neg_mul, map_neg]
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  simp only [div_eq_mul_inv, map_add, map_sub, map_mul]
  ring

/-- Proposition `\label{lem:equilibria}` (b): the characteristic polynomial of the Jacobian at
any point $(0, 0, C_D, 0, 0, D) \in \Pi_{C_D D}$ is
$X^2 (X + \iota D)(X + \iota D + \alpha)(X - \lambda_+)(X - \lambda_-)$ for $C_D \ge 0$. -/
theorem charpoly_jacobian_planeCDD (p : Params) {cd : ℝ} (hcd : 0 ≤ cd) (d : ℝ) :
    (jacobianMatrix p (mkState 0 0 cd 0 0 d)).charpoly =
      X ^ 2 * (X + C (p.ι * d)) * (X + C (p.ι * d + p.α)) *
        (X - C (eigCDDPlus p cd)) * (X - C (eigCDDMinus p cd)) := by
  have hquad : (X - C (eigCDDPlus p cd)) * (X - C (eigCDDMinus p cd)) =
      X ^ 2 + C (p.ι * cd + p.α) * X + C (p.α * p.ι * cd * (1 - p.eta / p.kappa)) := by
    have hsum := eigCDDPlus_add_eigCDDMinus p cd
    have hprod := eigCDDPlus_mul_eigCDDMinus p hcd
    calc (X - C (eigCDDPlus p cd)) * (X - C (eigCDDMinus p cd))
        = X ^ 2 - C (eigCDDPlus p cd + eigCDDMinus p cd) * X +
            C (eigCDDPlus p cd * eigCDDMinus p cd) := by
          simp only [map_add, map_mul]; ring
      _ = _ := by rw [hsum, hprod, map_neg]; ring
  rw [mul_assoc (X ^ 2 * (X + C (p.ι * d)) * (X + C (p.ι * d + p.α))), hquad]
  rw [Matrix.charpoly, Matrix.charmatrix]
  let fwd : Fin 6 → Fin 6 := ![0, 1, 3, 4, 2, 5]
  let bwd : Fin 6 → Fin 6 := ![0, 1, 4, 2, 3, 5]
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := fwd, invFun := bwd
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let M : Matrix (Fin 6) (Fin 6) ℝ[X] :=
    (Matrix.scalar (Fin 6) X - C.mapMatrix (jacobianMatrix p (mkState 0 0 cd 0 0 d))).reindex
      e.symm e.symm
  rw [← Matrix.det_reindex_self e.symm]
  change M.det = _
  have hM : ∀ i j : Fin 6, M i j =
      (if i = j then X else 0) -
        C (jacobianMatrix p (mkState 0 0 cd 0 0 d) (e i) (e j)) := by
    intro i j
    have hij : e i = e j ↔ i = j := e.injective.eq_iff
    dsimp only [M]
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [hij]
  have hr0 : M 0 0 = X + C (p.ι * d) ∧
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 0 4 = 0 ∧ M 0 5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [hM, e, fwd, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [det_fin6_expand M, Fin.sum_univ_six,
    hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2.1, hr0.2.2.2.2.1, hr0.2.2.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  set M1 : Matrix (Fin 5) (Fin 5) ℝ[X] := M.submatrix Fin.succ (0 : Fin 6).succAbove
  rw [det_fin5_expand M1, Fin.sum_univ_five]
  have hr1 : M1 0 0 = X + C (p.ι * d + p.α) ∧
      M1 0 1 = 0 ∧ M1 0 2 = 0 ∧ M1 0 3 = 0 ∧ M1 0 4 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [M1, Matrix.submatrix_apply, hM, e, fwd, jacobianMatrix_apply]
      ring
    · simp only [M1, Matrix.submatrix_apply, hM, e, fwd, Fin.succ_zero_eq_one,
        Fin.succAbove_zero, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
    · simp only [M1, Matrix.submatrix_apply, hM, e, fwd, Fin.succ_zero_eq_one,
        Fin.succAbove_zero, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
    · simp only [M1, Matrix.submatrix_apply, hM, e, fwd, Fin.succ_zero_eq_one,
        Fin.succAbove_zero, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
    · simp only [M1, Matrix.submatrix_apply, hM, e, fwd, Fin.succ_zero_eq_one,
        Fin.succAbove_zero, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1, hr1.2.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  set M2 : Matrix (Fin 4) (Fin 4) ℝ[X] := M1.submatrix Fin.succ (0 : Fin 5).succAbove
  have hM2_eval : ∀ i j : Fin 4, M2 i j =
      (if i = j then X else 0) -
        C (jacobianMatrix p (mkState 0 0 cd 0 0 d)
          (e i.succ.succ) (e j.succ.succ)) := fun i j => by
    simp only [M2, M1, Matrix.submatrix_apply, hM, Fin.succAbove_zero, Fin.succ_inj]
  rw [← Matrix.det_transpose, Matrix.det_succ_row M2ᵀ 3, Fin.sum_univ_four]
  have hr3 : M2ᵀ 3 0 = 0 ∧ M2ᵀ 3 1 = 0 ∧ M2ᵀ 3 2 = 0 ∧ M2ᵀ 3 3 = X := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.transpose_apply, hM2_eval, e, fwd, jacobianMatrix_apply,
        stateC_mkState, stateCV_mkState, stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2]
  simp only [show (3 : Fin 4).val = 3 from rfl, mul_zero, zero_mul, zero_add]
  set M3 : Matrix (Fin 3) (Fin 3) ℝ[X] :=
    M2ᵀ.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove
  rw [Matrix.det_succ_row M3 2, Fin.sum_univ_three]
  have hM3_eval : ∀ i j : Fin 3, M3 i j =
      (if j = i then X else 0) -
        C (jacobianMatrix p (mkState 0 0 cd 0 0 d)
          (e ((3 : Fin 4).succAbove j).succ.succ)
          (e ((3 : Fin 4).succAbove i).succ.succ)) := fun i j => by
    simp only [M3, Matrix.submatrix_apply, Matrix.transpose_apply, hM2_eval,
      Fin.succAbove_right_injective.eq_iff]
  have h30 : (e ((3 : Fin 4).succAbove 0).succ.succ) = 3 := rfl
  have h31 : (e ((3 : Fin 4).succAbove 1).succ.succ) = 4 := rfl
  have h32 : (e ((3 : Fin 4).succAbove 2).succ.succ) = 2 := rfl
  have hr2 : M3 2 0 = 0 ∧ M3 2 1 = 0 ∧ M3 2 2 = X := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hM3_eval, h30, h32, show (0 : Fin 3) ≠ 2 by decide, ite_false,
        jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState, stateV_mkState,
        stateD_mkState]
      norm_num
    · simp only [hM3_eval, h31, h32, show (1 : Fin 3) ≠ 2 by decide, ite_false,
        jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState, stateV_mkState,
        stateD_mkState]
      norm_num
    · simp only [hM3_eval, h32, ite_true, jacobianMatrix_apply, stateC_mkState, stateCV_mkState,
        stateCD_mkState, stateV_mkState, stateD_mkState]
      norm_num
  rw [hr2.1, hr2.2.1, hr2.2.2]
  simp only [Fin.val_two, mul_zero, zero_mul, zero_add]
  set M4 : Matrix (Fin 2) (Fin 2) ℝ[X] :=
    M3.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove
  rw [Matrix.det_fin_two]
  have hM4_eval : ∀ i j : Fin 2, M4 i j =
      (if j = i then X else 0) -
        C (jacobianMatrix p (mkState 0 0 cd 0 0 d)
          (e ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove j)).succ.succ)
          (e ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove i)).succ.succ)) := fun i j => by
    simp only [M4, Matrix.submatrix_apply, hM3_eval, Fin.succAbove_right_injective.eq_iff]
  have hM4_00_idx : (e ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove 0)).succ.succ) = 3 := rfl
  have hM4_01_idx : (e ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove 1)).succ.succ) = 4 := rfl
  have f00 : M4 0 0 = X + C p.α := by
    simp only [hM4_eval, hM4_00_idx, ite_true, jacobianMatrix_apply, stateC_mkState,
      stateCV_mkState, stateCD_mkState, stateV_mkState, stateD_mkState]
    norm_num
  have f01 : M4 0 1 = -C (p.α * p.eta / p.kappa) := by
    simp only [hM4_eval, hM4_00_idx, hM4_01_idx, show (1 : Fin 2) ≠ 0 by decide, ite_false,
      jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState, stateV_mkState,
      stateD_mkState]
    norm_num
  have f10 : M4 1 0 = -C (p.ι * cd) := by
    simp only [hM4_eval, hM4_00_idx, hM4_01_idx, show (0 : Fin 2) ≠ 1 by decide, ite_false,
      jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState, stateV_mkState,
      stateD_mkState]
    norm_num
  have f11 : M4 1 1 = X + C (p.ι * cd) := by
    simp only [hM4_eval, hM4_01_idx, ite_true, jacobianMatrix_apply, stateC_mkState,
      stateCV_mkState, stateCD_mkState, stateV_mkState, stateD_mkState]
    norm_num
  rw [f00, f01, f10, f11]
  simp only [pow_add, neg_one_sq, one_mul, div_eq_mul_inv, map_add, map_sub, map_mul, map_one]
  ring

/-! ### Exact sign criteria for $\lambda_+$ and $\varepsilon_+$ and the three parameter regimes -/

/-- Eq. `\label{lambda_plus:nonnegative}`: for $C_D > 0$,
$\lambda_+(C_D) \ge 0 \iff B \ge 1 + \beta + \delta$. -/
theorem eigCDDPlus_nonneg_iff (p : Params) {cd : ℝ} (hcd : 0 < cd) :
    0 ≤ eigCDDPlus p cd ↔ 1 + p.β + p.δ ≤ p.B := by
  unfold eigCDDPlus
  have hsum_pos : 0 < p.ι * cd + p.α := by nlinarith [p.ι_pos, p.α_pos]
  have hdisc : 0 ≤ discriminantCDD p cd := discriminantCDD_nonneg p hcd.le
  have h1 : 0 ≤ -(p.ι * cd + p.α) / 2 + Real.sqrt (discriminantCDD p cd) / 2 ↔
      p.ι * cd + p.α ≤ Real.sqrt (discriminantCDD p cd) := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.le_sqrt hsum_pos.le hdisc, discriminantCDD_def]
  have h4 : 0 < 4 * p.α * cd * p.ι := by
    have := p.α_pos; have := p.ι_pos; positivity
  have halg : (p.ι * cd + p.α) ^ 2 - (p.ι * cd - p.α) ^ 2 = 4 * p.α * cd * p.ι * 1 := by ring
  have halg2 : 4 * p.α * cd * p.eta * p.ι / p.kappa =
      4 * p.α * cd * p.ι * (p.eta / p.kappa) := by ring
  have hdiff : (p.ι * cd + p.α) ^ 2 ≤
      (p.ι * cd - p.α) ^ 2 + 4 * p.α * cd * p.eta * p.ι / p.kappa ↔
      4 * p.α * cd * p.ι * 1 ≤ 4 * p.α * cd * p.ι * (p.eta / p.kappa) := by
    rw [halg2]; constructor <;> intro h <;> linarith
  rw [hdiff, mul_le_mul_iff_right₀ h4, p.eta_div_kappa,
    le_div_iff₀ p.one_add_β_add_δ_pos, one_mul]

/-- Strict positivity version of Eq. `\label{lambda_plus:nonnegative}`: for $C_D > 0$,
$\lambda_+(C_D) > 0 \iff B > 1 + \beta + \delta$. -/
theorem eigCDDPlus_pos_iff (p : Params) {cd : ℝ} (hcd : 0 < cd) :
    0 < eigCDDPlus p cd ↔ 1 + p.β + p.δ < p.B := by
  unfold eigCDDPlus
  have hsum_pos : 0 < p.ι * cd + p.α := by nlinarith [p.ι_pos, p.α_pos]
  have h1 : 0 < -(p.ι * cd + p.α) / 2 + Real.sqrt (discriminantCDD p cd) / 2 ↔
      p.ι * cd + p.α < Real.sqrt (discriminantCDD p cd) := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.lt_sqrt hsum_pos.le, discriminantCDD_def]
  have h4 : 0 < 4 * p.α * cd * p.ι := by
    have := p.α_pos; have := p.ι_pos; positivity
  have halg : (p.ι * cd + p.α) ^ 2 - (p.ι * cd - p.α) ^ 2 = 4 * p.α * cd * p.ι * 1 := by ring
  have halg2 : 4 * p.α * cd * p.eta * p.ι / p.kappa =
      4 * p.α * cd * p.ι * (p.eta / p.kappa) := by ring
  have hdiff : (p.ι * cd + p.α) ^ 2 <
      (p.ι * cd - p.α) ^ 2 + 4 * p.α * cd * p.eta * p.ι / p.kappa ↔
      4 * p.α * cd * p.ι * 1 < 4 * p.α * cd * p.ι * (p.eta / p.kappa) := by
    rw [halg2]; constructor <;> intro h <;> linarith
  rw [hdiff, mul_lt_mul_iff_right₀ h4, p.eta_div_kappa,
    lt_div_iff₀ p.one_add_β_add_δ_pos, one_mul]

/-- Strict negativity version of Eq. `\label{lambda_plus:nonnegative}`: for $C_D > 0$,
$\lambda_+(C_D) < 0 \iff B < 1 + \beta + \delta$. -/
theorem eigCDDPlus_neg_iff (p : Params) {cd : ℝ} (hcd : 0 < cd) :
    eigCDDPlus p cd < 0 ↔ p.B < 1 + p.β + p.δ := by
  rw [← not_le, eigCDDPlus_nonneg_iff p hcd, not_le]

/-- Boundary degeneracy on $\Pi_{C_D D}$ at $C_D = 0$: $\lambda_+(0) = 0$ identically for any
parameter values, showing that $C_D > 0$ is necessary in Eq. `\label{lambda_plus:nonnegative}`. -/
theorem eigCDDPlus_zero_of_cd_zero (p : Params) : eigCDDPlus p 0 = 0 := by
  unfold eigCDDPlus discriminantCDD
  have h : (p.ι * 0 - p.α) ^ 2 + 4 * p.α * 0 * p.eta * p.ι / p.kappa = p.α ^ 2 := by ring
  rw [h, Real.sqrt_sq p.α_pos.le]
  ring

/-- Counterexample witnessing that the unguarded equivalences
$\lambda_+(C_D) \ge 0 \iff B \ge 1 + \beta + \delta$ and
$\lambda_+(C_D) < 0 \iff B < 1 + \beta + \delta$ fail along the boundary ray
$(0, 0, 0, 0, 0, D) \in \Pi_{C_D D}$ ($C_D = 0, D > 0$) whenever $B < 1 + \beta + \delta$. -/
theorem eigCDDPlus_nonneg_iff_false_at_cd_zero (p : Params) {d : ℝ} (hd : 0 < d)
    (hB : p.B < 1 + p.β + p.δ) :
    mkState 0 0 0 0 0 d ∈ planeCDD ∧
    ¬ (0 ≤ eigCDDPlus p 0 ↔ 1 + p.β + p.δ ≤ p.B) ∧
    ¬ (eigCDDPlus p 0 < 0 ↔ p.B < 1 + p.β + p.δ) := by
  refine ⟨⟨0, d, le_rfl, hd.le, fun h => ne_of_gt hd (Prod.mk.inj h).2, rfl⟩, ?_, ?_⟩
  · intro hiff
    have hle : 1 + p.β + p.δ ≤ p.B := hiff.mp (by rw [eigCDDPlus_zero_of_cd_zero])
    linarith
  · intro hiff
    have hlt : eigCDDPlus p 0 < 0 := hiff.mpr hB
    rw [eigCDDPlus_zero_of_cd_zero] at hlt
    exact lt_irrefl 0 hlt

/-- Eq. `\label{mu_plus:positive}`: for any $C, C_D \ge 0$,
$\varepsilon_+(C, C_D) \ge 0 \iff
(B / (1 + \beta) - 1) C \ge (1 - B / (1 + \beta + \delta)) C_D$. -/
theorem eigCCDPlus_nonneg_iff (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    0 ≤ eigCCDPlus p c cd ↔
      (p.B / (1 + p.β) - 1) * c ≥ (1 - p.B / (1 + p.β + p.δ)) * cd := by
  unfold eigCCDPlus
  have hsum_pos : 0 < p.ι * (c + cd) + p.α := by nlinarith [p.ι_pos, p.α_pos]
  have hdisc : 0 ≤ discriminantCCD p c cd := discriminantCCD_nonneg p hc hcd
  have h1 : 0 ≤ -(p.ι * (c + cd) + p.α) / 2 + Real.sqrt (discriminantCCD p c cd) / 2 ↔
      p.ι * (c + cd) + p.α ≤ Real.sqrt (discriminantCCD p c cd) := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.le_sqrt hsum_pos.le hdisc, discriminantCCD_def]
  have h4 : 0 < 4 * p.α * p.ι := by have := p.α_pos; have := p.ι_pos; positivity
  rw [← p.eta_def, ← p.eta_div_kappa]
  have halg : (4 * p.α * c * p.eta * p.ι + (p.ι * (c + cd) - p.α) ^ 2 +
      4 * p.α * cd * p.eta * p.ι / p.kappa) - (p.ι * (c + cd) + p.α) ^ 2 =
      4 * p.α * p.ι * ((p.eta - 1) * c) - 4 * p.α * p.ι * ((1 - p.eta / p.kappa) * cd) := by
    ring
  have hdiff : (p.ι * (c + cd) + p.α) ^ 2 ≤
      4 * p.α * c * p.eta * p.ι + (p.ι * (c + cd) - p.α) ^ 2 +
        4 * p.α * cd * p.eta * p.ι / p.kappa ↔
      4 * p.α * p.ι * ((1 - p.eta / p.kappa) * cd) ≤
        4 * p.α * p.ι * ((p.eta - 1) * c) := by
    constructor <;> intro h <;> linarith
  rw [hdiff, mul_le_mul_iff_right₀ h4]

/-- Strict positivity version of Eq. `\label{mu_plus:positive}`: for $C, C_D \ge 0$,
$\varepsilon_+(C, C_D) > 0 \iff (B / (1 + \beta) - 1) C > (1 - B / (1 + \beta + \delta)) C_D$. -/
theorem eigCCDPlus_pos_iff (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    0 < eigCCDPlus p c cd ↔
      (1 - p.B / (1 + p.β + p.δ)) * cd < (p.B / (1 + p.β) - 1) * c := by
  unfold eigCCDPlus
  have hsum_pos : 0 < p.ι * (c + cd) + p.α := by nlinarith [p.ι_pos, p.α_pos]
  have h1 : 0 < -(p.ι * (c + cd) + p.α) / 2 + Real.sqrt (discriminantCCD p c cd) / 2 ↔
      p.ι * (c + cd) + p.α < Real.sqrt (discriminantCCD p c cd) := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.lt_sqrt hsum_pos.le, discriminantCCD_def]
  have h4 : 0 < 4 * p.α * p.ι := by have := p.α_pos; have := p.ι_pos; positivity
  rw [← p.eta_def, ← p.eta_div_kappa]
  have halg : (4 * p.α * c * p.eta * p.ι + (p.ι * (c + cd) - p.α) ^ 2 +
      4 * p.α * cd * p.eta * p.ι / p.kappa) - (p.ι * (c + cd) + p.α) ^ 2 =
      4 * p.α * p.ι * ((p.eta - 1) * c) - 4 * p.α * p.ι * ((1 - p.eta / p.kappa) * cd) := by
    ring
  have hdiff : (p.ι * (c + cd) + p.α) ^ 2 <
      4 * p.α * c * p.eta * p.ι + (p.ι * (c + cd) - p.α) ^ 2 +
        4 * p.α * cd * p.eta * p.ι / p.kappa ↔
      4 * p.α * p.ι * ((1 - p.eta / p.kappa) * cd) <
        4 * p.α * p.ι * ((p.eta - 1) * c) := by
    constructor <;> intro h <;> linarith
  rw [hdiff, mul_lt_mul_iff_right₀ h4]

/-- Strict negativity version of Eq. `\label{mu_plus:positive}`: for $C, C_D \ge 0$,
$\varepsilon_+(C, C_D) < 0 \iff (B / (1 + \beta) - 1) C < (1 - B / (1 + \beta + \delta)) C_D$. -/
theorem eigCCDPlus_neg_iff (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    eigCCDPlus p c cd < 0 ↔
      (p.B / (1 + p.β) - 1) * c < (1 - p.B / (1 + p.β + p.δ)) * cd := by
  rw [← not_le, eigCCDPlus_nonneg_iff p hc hcd, ge_iff_le, not_le]

/-- Zero criterion for $\varepsilon_+(C, C_D)$: for $C, C_D \ge 0$,
$\varepsilon_+(C, C_D) = 0 \iff (B / (1 + \beta) - 1) C = (1 - B / (1 + \beta + \delta)) C_D$. -/
theorem eigCCDPlus_eq_zero_iff (p : Params) {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    eigCCDPlus p c cd = 0 ↔
      (p.B / (1 + p.β) - 1) * c = (1 - p.B / (1 + p.β + p.δ)) * cd := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt, eigCCDPlus_pos_iff p hc hcd,
    eigCCDPlus_neg_iff p hc hcd]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

/-- All four non-zero eigenvalues of the Jacobian on $\Pi_{V D}$ are non-positive for all
$V, D \ge 0$, and strictly negative whenever $V > 0$ (and $D \ge 0$). -/
theorem eigenvalues_planeVD_nonpos (p : Params) {v d : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d) :
    -(p.ι * v) ≤ 0 ∧ -p.α < 0 ∧ -(p.ι * (v + d)) ≤ 0 ∧ -(p.ι * d + p.α) < 0 := by
  refine ⟨by nlinarith [p.ι_pos], by linarith [p.α_pos],
    by nlinarith [p.ι_pos], by nlinarith [p.ι_pos, p.α_pos]⟩

/-- For $V > 0$ and $D \ge 0$, all four transverse eigenvalues on $\Pi_{V D}$ are strictly
negative, making $(0,0,0,0,V,D) \in \Pi_{V D}$ transversely attracting. -/
theorem eigenvalues_planeVD_neg (p : Params) {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    -(p.ι * v) < 0 ∧ -p.α < 0 ∧ -(p.ι * (v + d)) < 0 ∧ -(p.ι * d + p.α) < 0 := by
  refine ⟨by nlinarith [p.ι_pos], by linarith [p.α_pos],
    by nlinarith [p.ι_pos], by nlinarith [p.ι_pos, p.α_pos]⟩

/-- Case (i) of Section 4.1 & Table `\label{tab:stability}`: when $B > 1 + \beta + \delta$,
every interior point of $\Pi_{C_D D}$ ($C_D > 0$) has $\lambda_+ > 0$ (unstable) and every
point of $\Pi_{C C_D}$ ($C, C_D \ge 0$, $(C, C_D) \ne (0, 0)$) has $\varepsilon_+ > 0$
(unstable). -/
theorem stability_case_high_burst (p : Params) (hB : 1 + p.β + p.δ < p.B) :
    (∀ cd : ℝ, 0 < cd → 0 < eigCDDPlus p cd) ∧
    (∀ c cd : ℝ, 0 ≤ c → 0 ≤ cd → (c, cd) ≠ (0, 0) → 0 < eigCCDPlus p c cd) := by
  refine ⟨fun cd hcd => (eigCDDPlus_pos_iff p hcd).mpr hB, fun c cd hc hcd hne => ?_⟩
  rw [eigCCDPlus_pos_iff p hc hcd]
  have h1 : 0 < p.B / (1 + p.β) - 1 := by
    rw [sub_pos, lt_div_iff₀ p.one_add_β_pos, one_mul]
    linarith [p.δ_pos]
  have h2 : 1 - p.B / (1 + p.β + p.δ) < 0 := by
    rw [sub_neg, lt_div_iff₀ p.one_add_β_add_δ_pos, one_mul]
    exact hB
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hcd_pos : 0 < cd := lt_of_le_of_ne hcd (fun h => hne (Prod.ext rfl h.symm))
    nlinarith
  · nlinarith

/-- Case (ii) of Section 4.1 & Table `\label{tab:stability}` (Eqs.
`\label{c:cd:loc_attracting}`): when $1 + \beta < B < 1 + \beta + \delta$, every point of
$\Pi_{C_D D}$ with $C_D > 0$ has $\lambda_+ < 0$ (transversely attracting), and for
$(C, 0, C_D, 0, 0, 0) \in \Pi_{C C_D}$ with $C \ge 0, C_D > 0$:
(iia) $\varepsilon_+ < 0 \iff C / C_D < (1 - B/(1+\beta+\delta)) / (B/(1+\beta) - 1)$;
(iib) $\varepsilon_+ > 0 \iff C / C_D > (1 - B/(1+\beta+\delta)) / (B/(1+\beta) - 1)$. -/
theorem stability_case_intermediate_burst (p : Params)
    (hB_lo : 1 + p.β < p.B) (hB_hi : p.B < 1 + p.β + p.δ) :
    (∀ cd : ℝ, 0 < cd → eigCDDPlus p cd < 0) ∧
    (∀ c cd : ℝ, 0 ≤ c → 0 < cd →
      (eigCCDPlus p c cd < 0 ↔
        c / cd < (1 - p.B / (1 + p.β + p.δ)) / (p.B / (1 + p.β) - 1)) ∧
      (0 < eigCCDPlus p c cd ↔
        (1 - p.B / (1 + p.β + p.δ)) / (p.B / (1 + p.β) - 1) < c / cd)) := by
  have hden : 0 < p.B / (1 + p.β) - 1 := by
    rw [sub_pos, lt_div_iff₀ p.one_add_β_pos, one_mul]
    exact hB_lo
  refine ⟨fun cd hcd => (eigCDDPlus_neg_iff p hcd).mpr hB_hi, fun c cd hc hcd => ⟨?_, ?_⟩⟩
  · rw [eigCCDPlus_neg_iff p hc hcd.le, div_lt_div_iff₀ hcd hden]
    constructor <;> intro h <;> linarith
  · rw [eigCCDPlus_pos_iff p hc hcd.le, div_lt_div_iff₀ hden hcd]
    constructor <;> intro h <;> linarith

/-- Remark 1 (item 3): when $1 + \beta < B < 1 + \beta + \delta$, the separating line on
$\Pi_{C C_D}$ ($C \ge 0, C_D > 0$) where $\varepsilon_+(C, C_D) = 0$ has positive slope
$(1 - B / (1 + \beta + \delta)) / (B / (1 + \beta) - 1) > 0$ and satisfies
$\varepsilon_+(C, C_D) = 0 \iff
C / C_D = (1 - B / (1 + \beta + \delta)) / (B / (1 + \beta) - 1)$. -/
theorem stability_intermediate_separating_line (p : Params)
    (hB_lo : 1 + p.β < p.B) (hB_hi : p.B < 1 + p.β + p.δ)
    {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 < cd) :
    0 < (1 - p.B / (1 + p.β + p.δ)) / (p.B / (1 + p.β) - 1) ∧
    (eigCCDPlus p c cd = 0 ↔
      c / cd = (1 - p.B / (1 + p.β + p.δ)) / (p.B / (1 + p.β) - 1)) := by
  have hden : 0 < p.B / (1 + p.β) - 1 := by
    rw [sub_pos, lt_div_iff₀ p.one_add_β_pos, one_mul]
    exact hB_lo
  have hnum : 0 < 1 - p.B / (1 + p.β + p.δ) := by
    rw [sub_pos, div_lt_one p.one_add_β_add_δ_pos]
    exact hB_hi
  refine ⟨div_pos hnum hden, ?_⟩
  rw [eigCCDPlus_eq_zero_iff p hc hcd.le, div_eq_div_iff (ne_of_gt hcd) (ne_of_gt hden)]
  constructor <;> intro h <;> linarith

/-- Equivalent $(\eta, \kappa)$ form of Eq. `\label{c:cd:loc_attracting}`:
when $1 + \beta < B < 1 + \beta + \delta$ (equivalently $1 < \eta < \kappa$),
$\varepsilon_+(C, C_D) < 0 \iff C < \frac{1 - \eta/\kappa}{\eta - 1} C_D$. -/
theorem stability_intermediate_eta_kappa_form (p : Params)
    (hB_lo : 1 + p.β < p.B) (hB_hi : p.B < 1 + p.β + p.δ)
    {c cd : ℝ} (hc : 0 ≤ c) (hcd : 0 ≤ cd) :
    (1 < p.eta ∧ p.eta < p.kappa) ∧
    (eigCCDPlus p c cd < 0 ↔ c < ((1 - p.eta / p.kappa) / (p.eta - 1)) * cd) := by
  have h1 : 1 < p.eta := by
    rw [Params.eta_def, lt_div_iff₀ p.one_add_β_pos, one_mul]
    exact hB_lo
  have h2 : p.eta < p.kappa := by
    rw [← div_lt_one p.kappa_pos, p.eta_div_kappa, div_lt_one p.one_add_β_add_δ_pos]
    exact hB_hi
  have hden : 0 < p.eta - 1 := by linarith
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [eigCCDPlus_neg_iff p hc hcd, ← p.eta_def, ← p.eta_div_kappa, div_mul_eq_mul_div,
    lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Case (iii) of Section 4.1 & Table `\label{tab:stability}`: when $0 < B < 1 + \beta$,
every point of $\Pi_{C_D D}$ ($C_D > 0$) has $\lambda_+ < 0$ and every point of $\Pi_{C C_D}$
($C, C_D \ge 0$, $(C, C_D) \ne (0,0)$) has $\varepsilon_+ < 0$ (both planes transversely
attracting). -/
theorem stability_case_low_burst (p : Params) (hB : p.B < 1 + p.β) :
    (∀ cd : ℝ, 0 < cd → eigCDDPlus p cd < 0) ∧
    (∀ c cd : ℝ, 0 ≤ c → 0 ≤ cd → (c, cd) ≠ (0, 0) → eigCCDPlus p c cd < 0) := by
  have hB_hi : p.B < 1 + p.β + p.δ := by linarith [p.δ_pos]
  refine ⟨fun cd hcd => (eigCDDPlus_neg_iff p hcd).mpr hB_hi, fun c cd hc hcd hne => ?_⟩
  rw [eigCCDPlus_neg_iff p hc hcd]
  have h1 : p.B / (1 + p.β) - 1 < 0 := by
    rw [sub_neg, div_lt_one p.one_add_β_pos]
    exact hB
  have h2 : 0 < 1 - p.B / (1 + p.β + p.δ) := by
    rw [sub_pos, div_lt_one p.one_add_β_add_δ_pos]
    exact hB_hi
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hcd_pos : 0 < cd := lt_of_le_of_ne hcd (fun h => hne (Prod.ext rfl h.symm))
    nlinarith
  · nlinarith

/-! ### Semisimplicity of the $0$-eigenvalue and non-semisimple edge-case witness -/

private lemma mem_ker_jacobian_mkState_iff (p : Params) (c cd v d : ℝ) (w : Fin 6 → ℝ) :
    w ∈ LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState c 0 cd 0 v d))) ↔
      (-p.ι * (v + d) * w 0 - p.ι * c * w 4 - p.ι * c * w 5 = 0) ∧
      (p.ι * v * w 0 - (p.ι * d + p.α) * w 1 + p.ι * c * w 4 = 0) ∧
      (p.ι * d * w 0 - p.ι * v * w 2 - p.ι * cd * w 4 + p.ι * c * w 5 = 0) ∧
      (p.ι * d * w 1 + p.ι * v * w 2 - p.α * w 3 + p.ι * cd * w 4 = 0) ∧
      (-p.ι * v * w 0 + p.α * p.eta * w 1 - p.ι * v * w 2 +
        (p.α * p.eta / p.kappa) * w 3 - p.ι * (c + cd) * w 4 = 0) ∧
      (-p.ι * d * w 0 + (p.α * p.β * p.eta - p.ι * d) * w 1 +
        (p.α * (p.β + p.δ) * p.eta / p.kappa) * w 3 - p.ι * c * w 5 = 0) := by
  have hforall : ∀ P : Fin 6 → Prop,
      (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
      fun ⟨h0, h1, h2, h3, h4, h5⟩ i => by
        fin_cases i <;> assumption⟩
  rw [LinearMap.mem_ker, funext_iff, hforall]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
    jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
    stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))) <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

private lemma mem_span_pair_piSingle {i₁ i₂ : Fin 6} (hne : i₁ ≠ i₂) {w : Fin 6 → ℝ}
    (h : ∀ j : Fin 6, j ≠ i₁ → j ≠ i₂ → w j = 0) :
    w ∈ Submodule.span ℝ {(Pi.single i₁ (1 : ℝ) : Fin 6 → ℝ), Pi.single i₂ 1} := by
  have hw_eq : w = w i₁ • (Pi.single i₁ (1 : ℝ) : Fin 6 → ℝ) + w i₂ • Pi.single i₂ 1 := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hj1 : j = i₁
    · subst hj1; simp [hne]
    · by_cases hj2 : j = i₂
      · subst hj2; simp [hj1]
      · simp [hj1, hj2, h j hj1 hj2]
  rw [hw_eq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- At any interior point $(0, 0, 0, 0, V, D) \in \Pi_{V D}$ with $V > 0$ and $D \ge 0$,
the kernel of the Jacobian has dimension $2$ (matching the algebraic multiplicity $2$ of the
eigenvalue $0$), spanned by the tangent directions $\partial_V, \partial_D$ to $\Pi_{V D}$. -/
theorem finrank_ker_jacobian_planeVD_of_v_pos (p : Params) {v d : ℝ} (hv : 0 < v) (hd : 0 ≤ d) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 0 0 v d)))) =
      2 := by
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 0 0 v d))) =
      Submodule.span ℝ {Pi.single (4 : Fin 6) (1 : ℝ), Pi.single 5 1} := by
    apply le_antisymm
    · intro w hw
      rcases (mem_ker_jacobian_mkState_iff p 0 0 v d w).mp hw with ⟨hr0, hr1, hr2, hr3, -, -⟩
      have h0 : w 0 = 0 := by
        have hmul : (-p.ι * (v + d)) * w 0 = 0 := by linear_combination hr0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h1 : w 1 = 0 := by
        have hmul : (-(p.ι * d + p.α)) * w 1 = 0 := by linear_combination hr1 - p.ι * v * h0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos, p.α_pos])
      have h2 : w 2 = 0 := by
        have hmul : (-p.ι * v) * w 2 = 0 := by linear_combination hr2 - p.ι * d * h0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h3 : w 3 = 0 := by
        have hmul : (-p.α) * w 3 = 0 := by linear_combination hr3 - p.ι * d * h1 - p.ι * v * h2
        nlinarith [p.α_pos]
      exact mem_span_pair_piSingle (by decide) fun j hj1 hj2 => by
        fin_cases j <;> simp_all
    · rw [Submodule.span_le]
      rintro w (rfl | rfl) <;>
        exact (mem_ker_jacobian_mkState_iff p 0 0 v d _).mpr (by simp)
  rw [hker]
  exact finrank_span_pair_piSingle (by decide)

/-- Counterexample witnessing that on $\Pi_{V D}$, the eigenvalues are not semisimple everywhere:
whenever $\iota V = \alpha$ and $D > 0$, the eigenvalue $-\alpha$ has algebraic multiplicity $2$
(since $-\iota V = -\alpha$ coincides with $-\alpha$), yet its geometric multiplicity
$\dim \ker(DF + \alpha I) = 1$, because $(DF + \alpha I) e_2$ has nonzero $3$rd component
$\iota V = \alpha \ne 0$ while $(DF + \alpha I)^2$ annihilates a $2$-dimensional subspace. -/
theorem not_semisimple_neg_alpha_planeVD_witness (p : Params) {d : ℝ} (hd : 0 < d) :
    let x := mkState 0 0 0 0 (p.α / p.ι) d
    x ∈ planeVD ∧
    (X + C p.α) ^ 2 ∣ (jacobianMatrix p x).charpoly ∧
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p x) +
      p.α • LinearMap.id)) = 1 := by
  set v : ℝ := p.α / p.ι
  have hv_pos : 0 < v := div_pos p.α_pos p.ι_pos
  have hιv : p.ι * v = p.α := mul_div_cancel₀ p.α (ne_of_gt p.ι_pos)
  refine ⟨⟨v, d, hv_pos.le, hd.le, fun h => ne_of_gt hv_pos (Prod.mk.inj h).1, rfl⟩, ?_, ?_⟩
  · rw [charpoly_jacobian_planeVD p v d, hιv]
    refine ⟨X ^ 2 * (X + C (p.ι * (v + d))) * (X + C (p.ι * d + p.α)), ?_⟩
    ring
  let u : Fin 6 → ℝ := ![0, 0, 0, 1, -(p.eta / p.kappa), -((p.β + p.δ) * p.eta / p.kappa)]
  have hu_ne : u ≠ 0 := by
    intro h
    have := congrFun h 3
    simp [u] at this
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 0 0 v d)) +
      p.α • LinearMap.id) = Submodule.span ℝ {u} := by
    apply le_antisymm
    · intro w hw
      rw [LinearMap.mem_ker] at hw
      have h0 : w 0 = 0 := by
        have h := congrFun hw 0
        simp only [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
          stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, LinearMap.smul_apply, LinearMap.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_mul,
          add_zero] at h
        have hsimp : -(p.ι * d) * w 0 = 0 := by
          have : -p.ι * (v + d) * w 0 + p.α * w 0 = -(p.ι * d) * w 0 := by
            linear_combination -w 0 * hιv
          linarith
        exact (mul_eq_zero.mp hsimp).resolve_left (neg_ne_zero.mpr (ne_of_gt (mul_pos p.ι_pos hd)))
      have h1 : w 1 = 0 := by
        have h := congrFun hw 1
        simp only [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
          stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, LinearMap.smul_apply, LinearMap.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, mul_zero,
          zero_mul, add_zero, zero_add] at h
        have hsimp : -(p.ι * d) * w 1 = 0 := by linarith
        exact (mul_eq_zero.mp hsimp).resolve_left (neg_ne_zero.mpr (ne_of_gt (mul_pos p.ι_pos hd)))
      have h2 : w 2 = 0 := by
        have h := congrFun hw 3
        simp only [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
          stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, LinearMap.smul_apply, LinearMap.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h1, mul_zero, zero_mul,
          add_zero, zero_add] at h
        have hsimp : p.α * w 2 = 0 := by
          have : p.ι * v * w 2 + (-p.α * w 3) + p.α * w 3 = p.α * w 2 := by
            linear_combination w 2 * hιv
          linarith
        exact (mul_eq_zero.mp hsimp).resolve_left (ne_of_gt p.α_pos)
      have h4 : w 4 = -(p.eta / p.kappa) * w 3 := by
        have h := congrFun hw 4
        simp only [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
          stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, LinearMap.smul_apply, LinearMap.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, h1, h2, mul_zero,
          zero_mul, add_zero, zero_add] at h
        have hα : p.α ≠ 0 := ne_of_gt p.α_pos
        have : p.α * (w 4 + p.eta / p.kappa * w 3) = 0 := by
          have heq : p.α * p.eta / p.kappa * w 3 + p.α * w 4 =
              p.α * (w 4 + p.eta / p.kappa * w 3) := by ring
          linarith
        linarith [(mul_eq_zero.mp this).resolve_left hα]
      have h5 : w 5 = -((p.β + p.δ) * p.eta / p.kappa) * w 3 := by
        have h := congrFun hw 5
        simp only [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, jacobianMatrix_apply, stateC_mkState, stateCV_mkState, stateCD_mkState,
          stateV_mkState, stateD_mkState, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (5 : Fin 6).val = 5 from rfl, LinearMap.smul_apply, LinearMap.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h0, h1, mul_zero,
          zero_mul, add_zero, zero_add] at h
        have hα : p.α ≠ 0 := ne_of_gt p.α_pos
        have : p.α * (w 5 + (p.β + p.δ) * p.eta / p.kappa * w 3) = 0 := by
          have heq : p.α * (p.β + p.δ) * p.eta / p.kappa * w 3 + p.α * w 5 =
              p.α * (w 5 + (p.β + p.δ) * p.eta / p.kappa * w 3) := by ring
          linarith
        linarith [(mul_eq_zero.mp this).resolve_left hα]
      have hw_eq : w = w 3 • u := by
        ext i
        fin_cases i
        · simp [u, h0]
        · simp [u, h1]
        · simp [u, h2]
        · simp [u]
        · simp [u, h4]; ring
        · simp [u, h5]; ring
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      ext i
      fin_cases i <;>
        simp [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, jacobianMatrix_apply, u] <;> ring
  rw [hker, finrank_span_singleton hu_ne]

/-- At any point $(C, 0, C_D, 0, 0, 0) \in \Pi_{C C_D}$ with $C > 0$ and $C_D \ge 0$,
the kernel of the Jacobian has dimension $2$, spanned by the tangent directions
$\partial_C, \partial_{C_D}$ to $\Pi_{C C_D}$ (matching the double $0$-eigenvalue away from the
critical line and $C = 0$). -/
theorem finrank_ker_jacobian_planeCCD_of_c_pos (p : Params) {c cd : ℝ}
    (hc : 0 < c) (hcd : 0 ≤ cd) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState c 0 cd 0 0 0)))) =
      2 := by
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState c 0 cd 0 0 0))) =
      Submodule.span ℝ {Pi.single (0 : Fin 6) (1 : ℝ), Pi.single 2 1} := by
    apply le_antisymm
    · intro w hw
      rcases (mem_ker_jacobian_mkState_iff p c cd 0 0 w).mp hw with ⟨hr0, hr1, hr2, hr3, -, -⟩
      have h45 : w 4 + w 5 = 0 := by
        have hmul : (-p.ι * c) * (w 4 + w 5) = 0 := by linear_combination hr0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h4 : w 4 = 0 := by
        have hmul : (p.ι * (c + cd)) * w 4 = 0 := by linear_combination -hr2 + p.ι * c * h45
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h5 : w 5 = 0 := by linarith
      have h1 : w 1 = 0 := by
        have hmul : (-p.α) * w 1 = 0 := by linear_combination hr1 - p.ι * c * h4
        nlinarith [p.α_pos]
      have h3 : w 3 = 0 := by
        have hmul : (-p.α) * w 3 = 0 := by linear_combination hr3 - p.ι * cd * h4
        nlinarith [p.α_pos]
      exact mem_span_pair_piSingle (by decide) fun j hj1 hj2 => by
        fin_cases j <;> simp_all
    · rw [Submodule.span_le]
      rintro w (rfl | rfl) <;>
        exact (mem_ker_jacobian_mkState_iff p c cd 0 0 _).mpr (by simp)
  rw [hker]
  exact finrank_span_pair_piSingle (by decide)

/-- Along the separating line $\varepsilon_+(C, C_D) = 0$ on $\Pi_{C C_D}$ with $C > 0$,
$0$ has algebraic multiplicity at least $3$ (`X ^ 3` divides the characteristic polynomial) while
its geometric multiplicity remains $2$. -/
theorem not_semisimple_zero_planeCCD_on_critical_line (p : Params) {c cd : ℝ}
    (hc : 0 < c) (hcd : 0 ≤ cd) (hcrit : eigCCDPlus p c cd = 0) :
    X ^ 3 ∣ (jacobianMatrix p (mkState c 0 cd 0 0 0)).charpoly ∧
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState c 0 cd 0 0 0)))) =
      2 := by
  refine ⟨?_, finrank_ker_jacobian_planeCCD_of_c_pos p hc hcd⟩
  rw [charpoly_jacobian_planeCCD p hc.le hcd, hcrit, map_zero, sub_zero]
  refine ⟨(X + C p.α) * (X + C (p.ι * c)) * (X - C (eigCCDMinus p c cd)), ?_⟩
  ring

/-- At any interior point $(0, 0, C_D, 0, 0, D) \in \Pi_{C_D D}$ with $C_D > 0$ and $D > 0$,
the kernel of the Jacobian has dimension $2$, spanned by $\partial_{C_D}$ and $\partial_D$. -/
theorem finrank_ker_jacobian_planeCDD_of_pos (p : Params) {cd d : ℝ}
    (hcd : 0 < cd) (hd : 0 < d) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 cd 0 0 d)))) =
      2 := by
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 cd 0 0 d))) =
      Submodule.span ℝ {Pi.single (2 : Fin 6) (1 : ℝ), Pi.single 5 1} := by
    apply le_antisymm
    · intro w hw
      rcases (mem_ker_jacobian_mkState_iff p 0 cd 0 d w).mp hw with ⟨hr0, hr1, hr2, hr3, -, -⟩
      have h0 : w 0 = 0 := by
        have hmul : (-p.ι * d) * w 0 = 0 := by linear_combination hr0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h1 : w 1 = 0 := by
        have hmul : (-(p.ι * d + p.α)) * w 1 = 0 := by linear_combination hr1
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos, p.α_pos])
      have h4 : w 4 = 0 := by
        have hmul : (-p.ι * cd) * w 4 = 0 := by linear_combination hr2 - p.ι * d * h0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h3 : w 3 = 0 := by
        have hmul : (-p.α) * w 3 = 0 := by linear_combination hr3 - p.ι * d * h1 - p.ι * cd * h4
        nlinarith [p.α_pos]
      exact mem_span_pair_piSingle (by decide) fun j hj1 hj2 => by
        fin_cases j <;> simp_all
    · rw [Submodule.span_le]
      rintro w (rfl | rfl) <;>
        exact (mem_ker_jacobian_mkState_iff p 0 cd 0 d _).mpr (by simp)
  rw [hker]
  exact finrank_span_pair_piSingle (by decide)

/-- Along the boundary ray $(0, 0, 0, 0, 0, D)$ ($C_D = V = 0$, $D > 0$) shared by $\Pi_{C_D D}$
and $\Pi_{V D}$, $0$ has algebraic multiplicity $3$ and geometric multiplicity $3$ (spanned by
$\partial_{C_D}, \partial_V, \partial_D$), so $0$ remains semisimple there. -/
theorem finrank_ker_jacobian_planeCDD_of_cd_zero (p : Params) {d : ℝ} (hd : 0 < d) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 0 0 0 d)))) =
      3 := by
  have hker : LinearMap.ker (Matrix.toLin' (jacobianMatrix p (mkState 0 0 0 0 0 d))) =
      Submodule.span ℝ {Pi.single (2 : Fin 6) (1 : ℝ), Pi.single 4 1, Pi.single 5 1} := by
    apply le_antisymm
    · intro w hw
      rcases (mem_ker_jacobian_mkState_iff p 0 0 0 d w).mp hw with ⟨hr0, hr1, -, hr3, -, -⟩
      have h0 : w 0 = 0 := by
        have hmul : (-p.ι * d) * w 0 = 0 := by linear_combination hr0
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos])
      have h1 : w 1 = 0 := by
        have hmul : (-(p.ι * d + p.α)) * w 1 = 0 := by linear_combination hr1
        exact (mul_eq_zero.mp hmul).resolve_left (by nlinarith [p.ι_pos, p.α_pos])
      have h3 : w 3 = 0 := by
        have hmul : (-p.α) * w 3 = 0 := by linear_combination hr3 - p.ι * d * h1
        nlinarith [p.α_pos]
      have hw_eq : w = w 2 • Pi.single (2 : Fin 6) (1 : ℝ) + w 4 • Pi.single 4 1 +
          w 5 • Pi.single 5 1 := by
        ext i; fin_cases i <;> simp [h0, h1, h3]
      rw [hw_eq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro w (rfl | rfl | rfl) <;>
        exact (mem_ker_jacobian_mkState_iff p 0 0 0 d _).mpr (by simp)
  rw [hker]
  let idx : Fin 3 → Fin 6 := ![2, 4, 5]
  have hrange : Set.range (fun a : Fin 3 => (Pi.single (idx a) (1 : ℝ) : Fin 6 → ℝ)) =
      {Pi.single (2 : Fin 6) (1 : ℝ), Pi.single 4 1, Pi.single 5 1} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [idx]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [← hrange]
  refine finrank_span_piSingle_of_injective idx ?_
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [idx]

end Papers.arxiv_2402_08620
