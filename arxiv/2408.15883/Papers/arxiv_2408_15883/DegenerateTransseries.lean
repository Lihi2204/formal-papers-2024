module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Papers.arxiv_2408_15883.Transseries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degenerate Repeated-Root Transseries, Two-Scale Frobenius Analysis, and Word Asymptotics

Formalizes the degenerate equal-parameter case ($a_1 = a_2$) and its combinatorial heuristics from
Section 4.2 of `arXiv:2408.15883v1` under standard Lean axioms:

1. **Degenerate perturbative expansion and obstruction to the single-scale ansatz**: computes the
   formal perturbative series $\gamma_{\mathrm{formal}}(x) = x + 2x^2 + 13x^3 + 134x^4 + 1811x^5 +
   29568x^6 + \dots$ for $a_1 = a_2 = 1$, and proves that whenever $a$ has a repeated nonzero
   parameter $a_p = a_q \ne 0$, the subleading indicial equation of `conjODEChain` evaluates to
   $-a_q \ne 0$, ruling out any normalized single-scale solution $x^{-\beta} e^{-1/(\alpha x)}
   (1 + O(x))$ for $a_1 = a_2 = 1$.
2. **Real-analytic conjugation for the two-scale $\sqrt{x}$ Frobenius ansatz**: proves via
   `HasDerivAt` and `deriv` on $(0, \infty)$ that conjugating $2x \frac{\mathrm{d}}{\mathrm{d}x} -
   1$ by $x^{-\rho} \exp\left(-\frac{1}{2x} + \frac{\kappa}{\sqrt{x}}\right)$ transforms the
   pointing operator in $u = \sqrt{x}$ into
   $\left(\frac{1}{u^2} - \frac{\kappa}{u} - (2\rho + 1) + u \frac{\mathrm{d}}{\mathrm{d}u}\right)
   \Psi(u)$.
3. **Formal Frobenius analysis and all-orders $\sqrt{x}$ transseries**: formalizes the two-scale
   conjugated linearized operator in both `LaurentSeries` and pole-cleared `PowerSeries` in
   $u = \sqrt{x}$, proving that vanishing of the singular indicial terms uniquely forces
   $\kappa \in \{1, -1\}$ and $\rho = 1$ (yielding the prefactors
   $\frac{1}{x} e^{-\frac{1}{2x} \pm \frac{1}{\sqrt{x}}} (1 + O(\sqrt{x}))$) and constructing the
   unique normalized all-orders formal power series solutions $\Psi_+(u), \Psi_-(u) \in
   F\llbracket u \rrbracket$.
4. **Two-alphabet admissible-word combinatorics and asymptotic dichotomy**: enumerates admissible
   words of length $n$ on two finite alphabets $\Omega_1, \Omega_2$ and proves the polynomial
   factor $(n + 1) a^n$ when $a_1 = a_2 = a$ versus the bounded-ratio geometric formula
   $a_2^n \frac{1 - (a_1 / a_2)^{n+1}}{1 - a_1 / a_2}$ when $0 \le a_1 < a_2$.

## Main declarations

- `Papers.arxiv_2408_15883.degenerateTwoAnomalousDim`,
  `Papers.arxiv_2408_15883.coeff_degenerateTwoAnomalousDim`: perturbative expansion up to $x^6$
  for $a_1 = a_2 = 1$.
- `Papers.arxiv_2408_15883.coeff_one_conjODEChain_of_repeated`,
  `Papers.arxiv_2408_15883.no_singleScale_transseries_degenerateTwo`: impossibility of normalized
  single-scale transseries solutions in the degenerate case.
- `Papers.arxiv_2408_15883.realPointingOp_frobeniusAnsatz`: real-analytic derivative conjugation
  on $(0, \infty)$ for $x^{-\rho} \exp(-1 / (2x) + \kappa / \sqrt{x}) \Psi(\sqrt{x})$.
- `Papers.arxiv_2408_15883.FrobeniusTransAnsatz`, `Papers.arxiv_2408_15883.frobODEChain`,
  `Papers.arxiv_2408_15883.frobODEChainLaurent`: formal Frobenius $\sqrt{x}$ operators.
- `Papers.arxiv_2408_15883.eq_sq_one_and_rho_one_of_frobODEChain_eq_zero`,
  `Papers.arxiv_2408_15883.frobeniusProfilePlus`,
  `Papers.arxiv_2408_15883.frobeniusProfileMinus`,
  `Papers.arxiv_2408_15883.existsUnique_frobeniusProfile`: Frobenius indicial theorem and unique
  all-orders profiles $\Psi_\pm(u)$.
- `Papers.arxiv_2408_15883.IsTwoAlphabetAdmissibleWord`,
  `Papers.arxiv_2408_15883.card_twoAlphabetAdmissibleWords`,
  `Papers.arxiv_2408_15883.tendsto_twoAlphabetWordRatio_self`,
  `Papers.arxiv_2408_15883.tendsto_twoAlphabetWordRatio_lt`: two-alphabet admissible-word count
  and $n \to \infty$ growth dichotomy.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v1`):
  - Example 4.6 (Section 4.2, lines 893–918): `coeff_degenerateTwoAnomalousDim`,
    `no_singleScale_transseries_degenerateTwo`, `realPointingOp_frobeniusAnsatz`,
    `eq_sq_one_and_rho_one_of_frobODEChain_eq_zero`, `existsUnique_frobeniusProfile`.
  - Remark 4.7 (Section 4.2, lines 925–940): `card_twoAlphabetAdmissibleWords`,
    `twoAlphabetWordSum_self`, `twoAlphabetWordSum_ne`, `tendsto_twoAlphabetWordRatio_self`,
    `tendsto_twoAlphabetWordRatio_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15883

open Filter Finset PowerSeries Topology
open scoped BigOperators

section DegeneratePerturbativeAndImpossibility

/-- Formal power series anomalous dimension for the degenerate second-order model
$a_1 = a_2 = 1$. -/
def degenerateTwoAnomalousDim : PowerSeries ℚ :=
  anomalousDimODE (![(1 : ℚ), 1] : Fin 2 → ℚ)

theorem degenerateTwoAnomalousDim_def :
    degenerateTwoAnomalousDim = anomalousDimODE (![(1 : ℚ), 1] : Fin 2 → ℚ) := by rfl

private theorem degenerateTwo_int_coeffs :
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 0 = 0 ∧
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 1 = 1 ∧
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 2 = 2 ∧
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 3 = 13 ∧
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 4 = 134 ∧
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 5 = 1811 ∧
    anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) 6 = 29568 := by decide

/-- Perturbative expansion $\gamma_{\mathrm{formal}}(x) = x + 2x^2 + 13x^3 + 134x^4 + 1811x^5 +
29568x^6 + \dots$ for $a_1 = a_2 = 1$ over any commutative ring. -/
theorem coeff_anomalousDimODE_one_one {R : Type*} [CommRing R] :
    let γ := anomalousDimODE (![(1 : R), 1] : Fin 2 → R)
    coeff 0 γ = 0 ∧ coeff 1 γ = 1 ∧ coeff 2 γ = 2 ∧ coeff 3 γ = 13 ∧
      coeff 4 γ = 134 ∧ coeff 5 γ = 1811 ∧ coeff 6 γ = 29568 := by
  have hcast : ∀ n, coeff n (anomalousDimODE (![(1 : R), 1] : Fin 2 → R)) =
      (Int.castRingHom R) (anomalousDimCoeff (![(1 : ℤ), 1] : Fin 2 → ℤ) n) := fun n ↦ by
    rw [coeff_anomalousDimODE, map_anomalousDimCoeff]
    congr 1; ext i; fin_cases i <;> simp
  simp only [hcast, degenerateTwo_int_coeffs, map_zero, map_one, map_ofNat, and_self]

/-- First six nonzero perturbative coefficients of `degenerateTwoAnomalousDim` over $\mathbb{Q}$. -/
theorem coeff_degenerateTwoAnomalousDim :
    coeff 0 degenerateTwoAnomalousDim = 0 ∧
    coeff 1 degenerateTwoAnomalousDim = 1 ∧
    coeff 2 degenerateTwoAnomalousDim = 2 ∧
    coeff 3 degenerateTwoAnomalousDim = 13 ∧
    coeff 4 degenerateTwoAnomalousDim = 134 ∧
    coeff 5 degenerateTwoAnomalousDim = 1811 ∧
    coeff 6 degenerateTwoAnomalousDim = 29568 :=
  coeff_anomalousDimODE_one_one

/-- Repeated-root obstruction: whenever $a_p = a_q \ne 0$ for distinct indices $p \ne q$, the
subleading coefficient $[x^1]$ of `conjODEChain a (2 * a q)⁻¹ β Φ` collapses to
$-a_q \cdot [x^0]\Phi$, independent of $\beta$. -/
theorem coeff_one_conjODEChain_of_repeated {F : Type*} [Field F] [CharZero F] {m : ℕ}
    (a : Fin m → F) {p q : Fin m} (hpq : p ≠ q) (heq : a p = a q) (haq : a q ≠ 0) (β : F)
    (Φ : PowerSeries F) :
    coeff 1 (conjODEChain a (2 * a q)⁻¹ β Φ) = -a q * constantCoeff Φ := by
  have hc1 := (coeff_conjODEChain_at_alpha a haq two_ne_zero β 0 (Φ := Φ) (fun _ hn ↦ by omega)).2
  rw [Nat.cast_zero, sub_zero, coeff_zero_eq_constantCoeff] at hc1
  have hprod_zero : (∏ i ∈ univ.erase q, (a q - a i) / a q) = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hpq, mem_univ p⟩) (by rw [heq, sub_self, zero_div])
  rw [hc1, hprod_zero, mul_zero, zero_mul, zero_sub]

/-- For equal nonzero parameters $a = (c, c)$, no normalized formal power series $\Phi$
(`constantCoeff Φ = 1`) can satisfy the single-scale conjugated linearized ODE for any
$\alpha \ne 0$ and $\beta$. -/
theorem no_singleScale_transseries_pair_self {F : Type*} [Field F] [CharZero F] {c : F}
    (hc : c ≠ 0) :
    ¬∃ (α β : F) (Φ : PowerSeries F),
      α ≠ 0 ∧ constantCoeff Φ = 1 ∧ conjODEChain (![c, c] : Fin 2 → F) α⁻¹ β Φ = 0 := by
  rintro ⟨α, β, Φ, hα, hΦ, hode⟩
  let a : Fin 2 → F := ![c, c]
  have h0 : constantCoeff (conjODEChain a α⁻¹ β Φ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hode, map_zero]
  obtain ⟨q, hαq⟩ := (constantCoeff_conjODEChain_eq_zero_iff a hα β hΦ).mp h0
  have haq : a q = c := by fin_cases q <;> rfl
  rw [transseriesAlpha_apply, haq] at hαq
  have h1 : coeff 1 (conjODEChain a (2 * a 0)⁻¹ β Φ) = 0 := by
    have ha0 : a 0 = c := rfl
    rw [ha0, ← hαq, hode, map_zero]
  have hobstr := coeff_one_conjODEChain_of_repeated a (p := 1) (q := 0) (by decide) rfl hc β Φ
  rw [hΦ, mul_one, show a 0 = c from rfl] at hobstr
  exact hc (neg_eq_zero.mp (hobstr.symm.trans h1))

/-- Impossibility of any normalized single-scale exponential transseries solution
$x^{-\beta} \exp(-1 / (\alpha x)) (1 + O(x))$ in the degenerate case $a_1 = a_2 = 1$, in both
`PowerSeries F` and `LaurentSeries F`. -/
theorem no_singleScale_transseries_degenerateTwo {F : Type*} [Field F] [CharZero F] :
    (¬∃ (α β : F) (Φ : PowerSeries F),
      α ≠ 0 ∧ constantCoeff Φ = 1 ∧ conjODEChain (![(1 : F), 1]) α⁻¹ β Φ = 0) ∧
    (¬∃ (α β : F) (Φ : PowerSeries F),
      α ≠ 0 ∧ constantCoeff Φ = 1 ∧
        conjODEChainLaurent (![(1 : F), 1]) α⁻¹ β (Φ : LaurentSeries F) = 0) := by
  refine ⟨no_singleScale_transseries_pair_self one_ne_zero, ?_⟩
  rintro ⟨α, β, Φ, hα, hΦ, hL⟩
  exact no_singleScale_transseries_pair_self one_ne_zero
    ⟨α, β, Φ, hα, hΦ, (conjODEChainLaurent_coe_eq_zero_iff _ _ _ _).mp hL⟩

end DegeneratePerturbativeAndImpossibility

section RealAnalyticFrobeniusConjugation

/-- Product-and-chain-rule derivative of the two-scale Frobenius transseries ansatz
$t \mapsto t^{-\rho} \exp\left(-\frac{1}{2t} + \frac{\kappa}{\sqrt{t}}\right) \Psi(\sqrt{t})$ on
$x > 0$. -/
theorem hasDerivAt_frobeniusAnsatz {κ ρ x : ℝ} (hx : 0 < x) {Ψ : ℝ → ℝ} {Ψ' : ℝ}
    (hΨ : HasDerivAt Ψ Ψ' (Real.sqrt x)) :
    HasDerivAt (fun t ↦ t ^ (-ρ) * Real.exp (-1 / (2 * t) + κ / Real.sqrt t) * Ψ (Real.sqrt t))
      (x ^ (-ρ) * Real.exp (-1 / (2 * x) + κ / Real.sqrt x) *
        ((1 / (2 * x ^ 2) - κ / (2 * x * Real.sqrt x) - ρ / x) * Ψ (Real.sqrt x) +
          Ψ' / (2 * Real.sqrt x))) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsqrt_ne : Real.sqrt x ≠ 0 := hsqrt_pos.ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-ρ)) (-ρ * x ^ (-ρ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx_ne)
  have hdiv1 : HasDerivAt (fun t : ℝ ↦ -1 / (2 * t)) (-(-(2 * 1) / (2 * x) ^ 2)) x := by
    have heq : (fun t : ℝ ↦ -1 / (2 * t)) = fun t ↦ -(2 * t)⁻¹ := funext fun t ↦ by ring
    rw [heq]; exact (((hasDerivAt_id x).const_mul 2).inv (mul_ne_zero two_ne_zero hx_ne)).neg
  have hdiv2 : HasDerivAt (fun t : ℝ ↦ κ / Real.sqrt t)
      (κ * (-(1 / (2 * Real.sqrt x)) / Real.sqrt x ^ 2)) x := by
    have heq : (fun t : ℝ ↦ κ / Real.sqrt t) = fun t ↦ κ * (Real.sqrt t)⁻¹ :=
      funext fun t ↦ div_eq_mul_inv κ (Real.sqrt t)
    rw [heq]; exact ((Real.hasDerivAt_sqrt hx_ne).inv hsqrt_ne).const_mul κ
  have hcomp : HasDerivAt (fun t : ℝ ↦ Ψ (Real.sqrt t)) (Ψ' * (1 / (2 * Real.sqrt x))) x :=
    hΨ.comp x (Real.hasDerivAt_sqrt hx_ne)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-1 / (2 * t) + κ / Real.sqrt t))
      (Real.exp (-1 / (2 * x) + κ / Real.sqrt x) *
        (-(-(2 * 1) / (2 * x) ^ 2) + κ * (-(1 / (2 * Real.sqrt x)) / Real.sqrt x ^ 2))) x :=
    (hdiv1.add hdiv2).exp
  refine ((hpow.mul hexp).mul hcomp).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  set E := Real.exp (-1 / (2 * x) + κ / Real.sqrt x)
  have hrpow : x ^ (-ρ - 1) = x ^ (-ρ) / x := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrpow, hsq]; field_simp [hx_ne, hsqrt_ne]; ring

/-- Real-analytic Frobenius conjugation identity on $(0, \infty)$: in terms of $u = \sqrt{x}$,
acting with $2x \frac{\mathrm{d}}{\mathrm{d}x} - 1$ on
$x^{-\rho} \exp\left(-\frac{1}{2x} + \frac{\kappa}{\sqrt{x}}\right) \Psi(\sqrt{x})$ factors out the
exponential-algebraic prefactor and yields
$\left(\frac{1}{u^2} - \frac{\kappa}{u} - (2\rho + 1)\right) \Psi(u) + u \Psi'(u)$. -/
theorem realPointingOp_frobeniusAnsatz {κ ρ x : ℝ} (hx : 0 < x) {Ψ : ℝ → ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (Real.sqrt x)) :
    let u := Real.sqrt x
    realPointingOp
        (fun t ↦ t ^ (-ρ) * Real.exp (-1 / (2 * t) + κ / Real.sqrt t) * Ψ (Real.sqrt t)) x =
      x ^ (-ρ) * Real.exp (-1 / (2 * x) + κ / u) *
        ((1 / u ^ 2 - κ / u - (2 * ρ + 1)) * Ψ u + u * deriv Ψ u) := by
  intro u
  rw [realPointingOp_apply, (hasDerivAt_frobeniusAnsatz hx hΨ.hasDerivAt).deriv]
  have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hux : x = u ^ 2 := (Real.sq_sqrt hx.le).symm
  set E := x ^ (-ρ) * Real.exp (-1 / (2 * x) + κ / u)
  set P := Ψ u
  set D := deriv Ψ u
  change 2 * x * (E * ((1 / (2 * x ^ 2) - κ / (2 * x * u) - ρ / x) * P + D / (2 * u))) - E * P =
    E * ((1 / u ^ 2 - κ / u - (2 * ρ + 1)) * P + u * D)
  rw [hux]; field_simp [hu_ne]; ring

end RealAnalyticFrobeniusConjugation

section FormalFrobeniusOperators

/-- Formal two-scale Frobenius transseries ansatz representing
$x^{-\rho} \exp\left(-\frac{1}{2x} + \frac{\kappa}{\sqrt{x}}\right) \Psi(\sqrt{x})$ via its
secondary-scale phase $\kappa$, algebraic exponent $\rho$, and formal power series profile
$\Psi(u) \in R\llbracket u \rrbracket$ in $u = \sqrt{x}$. -/
structure FrobeniusTransAnsatz (R : Type*) [CommRing R] where
  /-- Secondary exponential scale parameter $\kappa$ in $\exp(\kappa / \sqrt{x})$. -/
  kappa : R
  /-- Algebraic prefactor exponent $\rho$ in $x^{-\rho}$. -/
  rho : R
  /-- Formal power series profile $\Psi(u) = \sum_{k \ge 0} \psi_k u^k$ in $u = \sqrt{x}$. -/
  profile : PowerSeries R

variable {R : Type*} [CommRing R]

/-- Formal substitution $f(u^2) = \sum_{n \ge 0} [x^n]f \cdot u^{2n}$ passing from $x$ to
$u = \sqrt{x}$. -/
noncomputable def substSq (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n % 2 = 0 then coeff (n / 2) f else 0

theorem substSq_def (f : PowerSeries R) :
    substSq f = PowerSeries.mk fun n ↦ if n % 2 = 0 then coeff (n / 2) f else 0 := by rfl

@[simp]
theorem coeff_substSq (n : ℕ) (f : PowerSeries R) :
    coeff n (substSq f) = if n % 2 = 0 then coeff (n / 2) f else 0 := coeff_mk n _

theorem coeff_substSq_two_mul (k : ℕ) (f : PowerSeries R) :
    coeff (2 * k) (substSq f) = coeff k f := by simp

theorem coeff_substSq_two_mul_add_one (k : ℕ) (f : PowerSeries R) :
    coeff (2 * k + 1) (substSq f) = 0 := by
  rw [coeff_substSq, ite_eq_right_iff.mpr fun h ↦ by omega]

@[simp]
theorem constantCoeff_substSq (f : PowerSeries R) :
    constantCoeff (substSq f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_substSq]; simp

theorem substSq_X : substSq (X : PowerSeries R) = X ^ 2 := by
  ext n
  rw [coeff_substSq, coeff_X_pow]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, coeff_X]
    split_ifs with h2 h3 <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

theorem substSq_eq_X_sq_mul {γ : PowerSeries R} (hγ : constantCoeff γ = 0) :
    substSq γ = X ^ 2 * substSq (seriesDivX γ) := by
  ext (_ | _ | k)
  · simp [hγ]
  · change coeff (2 * 0 + 1) (substSq γ) = coeff 1 (X ^ 2 * substSq (seriesDivX γ))
    rw [coeff_substSq_two_mul_add_one, sq, mul_assoc, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
  · rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_substSq, coeff_substSq]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have h0' : (k + 2) % 2 = 0 := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0' h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h, hdiv,
        coeff_seriesDivX]
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

theorem substSq_pointingOp (f : PowerSeries R) :
    substSq (pointingOp f) = eulerOp (substSq f) - substSq f := by
  ext n
  rw [map_sub, coeff_eulerOp, coeff_substSq, coeff_substSq]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
      coeff_pointingOp]
    have hn : n = 2 * (n / 2) := by omega
    conv_rhs => enter [1, 1]; rw [hn]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]; ring

/-- The Frobenius-conjugated pointing operator
$\left(U^{-2} - \kappa U^{-1} - (2\rho + 1) + U \frac{\mathrm{d}}{\mathrm{d}U}\right) \Psi(U)$ in
`LaurentSeries R` ($U = \sqrt{X}$). -/
noncomputable def frobPointingLaurent (κ ρ : R) (Ψ : LaurentSeries R) : LaurentSeries R :=
  (HahnSeries.single (-2 : ℤ) (1 : R) - HahnSeries.single (-1 : ℤ) κ -
      HahnSeries.C (2 * ρ + 1)) * Ψ +
    HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R Ψ

/-- A single Frobenius-conjugated linearized step in `LaurentSeries R` ($U = \sqrt{X}$). -/
noncomputable def frobStepLaurent (a κ ρ : R) (γU fU Φ Ψ : LaurentSeries R) : LaurentSeries R :=
  Ψ - HahnSeries.C a * (γU * frobPointingLaurent κ ρ Ψ) -
    HahnSeries.C a * Φ * (HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R fU - fU)

/-- Auxiliary $m$-step recursion for the Frobenius-conjugated linearized operator in
`LaurentSeries R`. -/
noncomputable def frobODEChainLaurentAux : ∀ {m : ℕ}, (Fin m → R) → R → R → PowerSeries R →
    PowerSeries R → LaurentSeries R → LaurentSeries R → LaurentSeries R
  | 0, _, _, _, _, _, _, Ψ => Ψ
  | m + 1, a, κ, ρ, γ, f, Φ, Ψ =>
      frobODEChainLaurentAux (fun i : Fin m ↦ a i.castSucc) κ ρ γ
        (odeStepOp (a (Fin.last m)) γ f) Φ
        (frobStepLaurent (a (Fin.last m)) κ ρ (substSq γ : LaurentSeries R)
          (substSq f : LaurentSeries R) Φ Ψ)

/-- The $m$-th order Frobenius-conjugated linearized ODE operator in `LaurentSeries R` around
`anomalousDimODE a`. -/
noncomputable def frobODEChainLaurent {m : ℕ} (a : Fin m → R) (κ ρ : R)
    (Φ : LaurentSeries R) : LaurentSeries R :=
  frobODEChainLaurentAux a κ ρ (anomalousDimODE a) (anomalousDimODE a) Φ Φ

/-- Pole-cleared Frobenius bracket
$(1 - \kappa U - (2\rho + 1) U^2) \Psi(U) + U^2 (U \partial_U \Psi)(U)$ in `PowerSeries R`. -/
noncomputable def frobBracket (κ ρ : R) (Ψ : PowerSeries R) : PowerSeries R :=
  (1 - C κ * X - C (2 * ρ + 1) * X ^ 2) * Ψ + X ^ 2 * eulerOp Ψ

theorem frobBracket_def (κ ρ : R) (Ψ : PowerSeries R) :
    frobBracket κ ρ Ψ = (1 - C κ * X - C (2 * ρ + 1) * X ^ 2) * Ψ + X ^ 2 * eulerOp Ψ := by rfl

/-- Pole-cleared product $\gamma(U^2) \cdot P^{\mathrm{frob}}_{\kappa, \rho}(\Psi)(U) \in
R\llbracket U \rrbracket$ for zero-constant-term $\gamma$. -/
noncomputable def frobMulPointing (κ ρ : R) (γ Ψ : PowerSeries R) : PowerSeries R :=
  substSq (seriesDivX γ) * frobBracket κ ρ Ψ

theorem frobMulPointing_def (κ ρ : R) (γ Ψ : PowerSeries R) :
    frobMulPointing κ ρ γ Ψ = substSq (seriesDivX γ) * frobBracket κ ρ Ψ := by rfl

/-- Pole-cleared Frobenius-conjugated linearized step operator on `PowerSeries R`. -/
noncomputable def frobStepOp (a κ ρ : R) (γ f Φ Ψ : PowerSeries R) : PowerSeries R :=
  Ψ - C a * frobMulPointing κ ρ γ Ψ - C a * Φ * substSq (pointingOp f)

theorem frobStepOp_def (a κ ρ : R) (γ f Φ Ψ : PowerSeries R) :
    frobStepOp a κ ρ γ f Φ Ψ =
      Ψ - C a * frobMulPointing κ ρ γ Ψ - C a * Φ * substSq (pointingOp f) := by rfl

/-- Auxiliary $m$-step recursion for the pole-cleared Frobenius-conjugated linearized operator on
`PowerSeries R`. -/
noncomputable def frobODEChainAux : ∀ {m : ℕ}, (Fin m → R) → R → R → PowerSeries R →
    PowerSeries R → PowerSeries R → PowerSeries R → PowerSeries R
  | 0, _, _, _, _, _, _, Ψ => Ψ
  | m + 1, a, κ, ρ, γ, f, Φ, Ψ =>
      frobODEChainAux (fun i : Fin m ↦ a i.castSucc) κ ρ γ
        (odeStepOp (a (Fin.last m)) γ f) Φ (frobStepOp (a (Fin.last m)) κ ρ γ f Φ Ψ)

/-- The pole-cleared $m$-th order Frobenius-conjugated linearized ODE operator around
`anomalousDimODE a` on `PowerSeries R` ($U = \sqrt{X}$). -/
noncomputable def frobODEChain {m : ℕ} (a : Fin m → R) (κ ρ : R) (Φ : PowerSeries R) :
    PowerSeries R :=
  frobODEChainAux a κ ρ (anomalousDimODE a) (anomalousDimODE a) Φ Φ

theorem frobODEChain_def {m : ℕ} (a : Fin m → R) (κ ρ : R) (Φ : PowerSeries R) :
    frobODEChain a κ ρ Φ =
      frobODEChainAux a κ ρ (anomalousDimODE a) (anomalousDimODE a) Φ Φ := by rfl

private theorem frobODEChainAux_add {m : ℕ} (a : Fin m → R) (κ ρ : R)
    (γ f Φ₁ Φ₂ Ψ₁ Ψ₂ : PowerSeries R) :
    frobODEChainAux a κ ρ γ f (Φ₁ + Φ₂) (Ψ₁ + Ψ₂) =
      frobODEChainAux a κ ρ γ f Φ₁ Ψ₁ + frobODEChainAux a κ ρ γ f Φ₂ Ψ₂ := by
  induction m generalizing f Ψ₁ Ψ₂ with
  | zero => rfl
  | succ m ih =>
    simp only [frobODEChainAux]; rw [← ih]; congr 1
    simp only [frobStepOp_def, frobMulPointing_def, frobBracket_def, map_add]; ring

private theorem frobODEChainAux_smul {m : ℕ} (a : Fin m → R) (κ ρ : R) (γ f : PowerSeries R)
    (c : R) (Φ Ψ : PowerSeries R) :
    frobODEChainAux a κ ρ γ f (c • Φ) (c • Ψ) = c • frobODEChainAux a κ ρ γ f Φ Ψ := by
  induction m generalizing f Ψ with
  | zero => rfl
  | succ m ih =>
    simp only [frobODEChainAux]; rw [← ih]; congr 1
    rw [frobStepOp_def, frobStepOp_def, frobMulPointing_def, frobMulPointing_def, frobBracket_def,
      frobBracket_def, eulerOp.map_smul]
    simp only [Algebra.smul_def]; ring

/-- `frobODEChain a κ ρ` packaged as an $R$-linear operator on `PowerSeries R`. -/
noncomputable def frobODEChainLinear {m : ℕ} (a : Fin m → R) (κ ρ : R) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun := frobODEChain a κ ρ
  map_add' Φ₁ Φ₂ := frobODEChainAux_add a κ ρ _ _ Φ₁ Φ₂ Φ₁ Φ₂
  map_smul' c Φ := by
    rw [RingHom.id_apply, frobODEChain_def, frobODEChain_def]
    exact frobODEChainAux_smul a κ ρ _ _ c Φ Φ

@[simp]
theorem frobODEChainLinear_apply {m : ℕ} (a : Fin m → R) (κ ρ : R) (Φ : PowerSeries R) :
    frobODEChainLinear a κ ρ Φ = frobODEChain a κ ρ Φ := by rfl

private theorem coe_derivative_laurent' (f : PowerSeries R) :
    LaurentSeries.derivative R (f : LaurentSeries R) =
      ((PowerSeries.derivative f : PowerSeries R) : LaurentSeries R) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases n with k | (_ | k)
  · simp only [Int.ofNat_eq_natCast, Nat.cast_one]
    have hk0 : ¬((k : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
    have hk1 : ¬((k : ℤ) + 1 < 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
      Int.natAbs_natCast, show ((k : ℤ) + 1).natAbs = k + 1 by omega,
      show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul, coeff_derivative,
      mul_comm, nsmul_eq_mul]
    push_cast; rfl
  · change ((-1 : ℤ) + 1) • _ = if (-1 : ℤ) < 0 then 0 else _; simp
  · simp only [Nat.cast_one]
    have hneg1 : (Int.negSucc (k + 1) + 1) < 0 := by omega
    have hneg2 : Int.negSucc (k + 1) < 0 := Int.negSucc_lt_zero _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg1 h, ite_eq_left_iff.mpr fun h ↦ absurd hneg2 h,
      smul_zero]

private theorem coe_frobMulPointing_laurent {γ : PowerSeries R} (hγ : constantCoeff γ = 0)
    (κ ρ : R) (Ψ : PowerSeries R) :
    ((frobMulPointing κ ρ γ Ψ : PowerSeries R) : LaurentSeries R) =
      (substSq γ : LaurentSeries R) * frobPointingLaurent κ ρ (Ψ : LaurentSeries R) := by
  have hX2 : ((X ^ 2 : PowerSeries R) : LaurentSeries R) = HahnSeries.single (2 : ℤ) (1 : R) := by
    rw [sq, PowerSeries.coe_mul, PowerSeries.coe_X, HahnSeries.single_mul_single, one_mul]; rfl
  have hγU : (substSq γ : LaurentSeries R) =
      (substSq (seriesDivX γ) : LaurentSeries R) * HahnSeries.single (2 : ℤ) (1 : R) := by
    conv_lhs => rw [substSq_eq_X_sq_mul hγ]
    rw [PowerSeries.coe_mul, hX2, mul_comm]
  have hs2 : HahnSeries.single (2 : ℤ) (1 : R) * HahnSeries.single (-2 : ℤ) (1 : R) = 1 := by
    rw [HahnSeries.single_mul_single, show (2 + -2 : ℤ) = 0 by omega, one_mul]; rfl
  have hs1 : HahnSeries.single (2 : ℤ) (1 : R) * HahnSeries.single (-1 : ℤ) κ =
      HahnSeries.C κ * HahnSeries.single (1 : ℤ) (1 : R) := by
    rw [HahnSeries.single_mul_single, show (2 + -1 : ℤ) = 1 by omega, one_mul]
    change HahnSeries.single 1 κ = HahnSeries.single 0 κ * HahnSeries.single 1 1
    rw [HahnSeries.single_mul_single, zero_add, mul_one]
  rw [frobMulPointing_def, frobBracket_def, eulerOp_def, PowerSeries.coe_mul, PowerSeries.coe_add,
    PowerSeries.coe_mul, PowerSeries.coe_sub, PowerSeries.coe_sub, PowerSeries.coe_one,
    PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_X, PowerSeries.coe_mul,
    PowerSeries.coe_C, hX2, PowerSeries.coe_mul, hX2, PowerSeries.coe_mul, PowerSeries.coe_X,
    ← coe_derivative_laurent', hγU, frobPointingLaurent]
  calc (substSq (seriesDivX γ) : LaurentSeries R) *
          ((1 - HahnSeries.C κ * HahnSeries.single 1 1 -
              HahnSeries.C (2 * ρ + 1) * HahnSeries.single 2 1) * (Ψ : LaurentSeries R) +
            HahnSeries.single 2 1 *
              (HahnSeries.single 1 1 * LaurentSeries.derivative R (Ψ : LaurentSeries R)))
      = (substSq (seriesDivX γ) : LaurentSeries R) *
          ((HahnSeries.single 2 1 * HahnSeries.single (-2 : ℤ) 1 -
              HahnSeries.single 2 1 * HahnSeries.single (-1 : ℤ) κ -
              HahnSeries.C (2 * ρ + 1) * HahnSeries.single 2 1) * (Ψ : LaurentSeries R) +
            HahnSeries.single 2 1 *
              (HahnSeries.single 1 1 * LaurentSeries.derivative R (Ψ : LaurentSeries R))) := by
          rw [hs2, hs1]
    _ = (substSq (seriesDivX γ) : LaurentSeries R) * HahnSeries.single 2 1 *
          ((HahnSeries.single (-2 : ℤ) 1 - HahnSeries.single (-1 : ℤ) κ -
              HahnSeries.C (2 * ρ + 1)) * (Ψ : LaurentSeries R) +
            HahnSeries.single 1 1 * LaurentSeries.derivative R (Ψ : LaurentSeries R)) := by ring

/-- Embedding `PowerSeries R ↪ LaurentSeries R` identifies the pole-cleared operator `frobODEChain`
with the Laurent-series operator `frobODEChainLaurent`. -/
theorem coe_frobODEChain_eq_laurent {m : ℕ} (a : Fin m → R) (κ ρ : R) (Φ : PowerSeries R) :
    ((frobODEChain a κ ρ Φ : PowerSeries R) : LaurentSeries R) =
      frobODEChainLaurent a κ ρ (Φ : LaurentSeries R) := by
  let γ := anomalousDimODE a
  have hγ : constantCoeff γ = 0 := constantCoeff_anomalousDimODE a
  suffices haux : ∀ {k : ℕ} (b : Fin k → R) (f Φ₀ Ψ₀ : PowerSeries R),
      ((frobODEChainAux b κ ρ γ f Φ₀ Ψ₀ : PowerSeries R) : LaurentSeries R) =
        frobODEChainLaurentAux b κ ρ γ f (Φ₀ : LaurentSeries R) (Ψ₀ : LaurentSeries R) from
    haux a γ Φ Φ
  intro k b f Φ₀ Ψ₀
  induction k generalizing f Ψ₀ with
  | zero => rfl
  | succ k ih =>
    simp only [frobODEChainAux, frobODEChainLaurentAux]
    rw [ih (fun i : Fin k ↦ b i.castSucc)]
    congr 1
    rw [frobStepOp_def, PowerSeries.coe_sub, PowerSeries.coe_sub, PowerSeries.coe_mul,
      PowerSeries.coe_C, coe_frobMulPointing_laurent hγ, PowerSeries.coe_mul, PowerSeries.coe_mul,
      PowerSeries.coe_C, substSq_pointingOp, eulerOp_def, PowerSeries.coe_sub, PowerSeries.coe_mul,
      PowerSeries.coe_X, ← coe_derivative_laurent', frobStepLaurent]

/-- Equivalence between solving `frobODEChainLaurent = 0` in `LaurentSeries R` and solving
`frobODEChain = 0` in `PowerSeries R`. -/
theorem frobODEChainLaurent_coe_eq_zero_iff {m : ℕ} (a : Fin m → R) (κ ρ : R)
    (Φ : PowerSeries R) :
    frobODEChainLaurent a κ ρ (Φ : LaurentSeries R) = 0 ↔ frobODEChain a κ ρ Φ = 0 := by
  rw [← coe_frobODEChain_eq_laurent, ← PowerSeries.coe_zero]
  exact HahnSeries.ofPowerSeries_injective.eq_iff

end FormalFrobeniusOperators

section FrobeniusIndicialAndAllOrders

private theorem coeff_X_sq_mul {R : Type*} [CommRing R] (k : ℕ) (g : PowerSeries R) :
    coeff (k + 2) (X ^ 2 * g) = coeff k g := by
  rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]

private theorem coeff_frobBracket_zero {R : Type*} [CommRing R] (κ ρ : R) (Ψ : PowerSeries R) :
    coeff 0 (frobBracket κ ρ Ψ) = coeff 0 Ψ := by
  rw [frobBracket_def, map_add, coeff_zero_eq_constantCoeff]
  simp

private theorem coeff_frobBracket_one {R : Type*} [CommRing R] (κ ρ : R) (Ψ : PowerSeries R) :
    coeff 1 (frobBracket κ ρ Ψ) = coeff 1 Ψ - κ * coeff 0 Ψ := by
  have hsub : frobBracket κ ρ Ψ =
      Ψ - X * (C κ * Ψ) - X ^ 2 * (C (2 * ρ + 1) * Ψ - eulerOp Ψ) := by
    rw [frobBracket_def]; ring
  rw [hsub, map_sub, map_sub, coeff_succ_X_mul, coeff_C_mul]
  have h0 : coeff 1 (X ^ 2 * (C (2 * ρ + 1) * Ψ - eulerOp Ψ)) = 0 := by
    rw [sq, mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
      zero_mul]
  rw [h0, sub_zero]

private theorem coeff_frobBracket_add_two {R : Type*} [CommRing R] (κ ρ : R) (n : ℕ)
    (Ψ : PowerSeries R) :
    coeff (n + 2) (frobBracket κ ρ Ψ) =
      coeff (n + 2) Ψ - κ * coeff (n + 1) Ψ + ((n : R) - (2 * ρ + 1)) * coeff n Ψ := by
  have hsub : frobBracket κ ρ Ψ =
      Ψ - X * (C κ * Ψ) + X ^ 2 * (eulerOp Ψ - C (2 * ρ + 1) * Ψ) := by
    rw [frobBracket_def]; ring
  rw [hsub, map_add, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_X_sq_mul, map_sub,
    coeff_eulerOp, coeff_C_mul]
  ring

private theorem coeff_sub_frobMulPointing_one_one {R : Type*} [CommRing R] (κ ρ : R) (K : ℕ)
    {Ψ : PowerSeries R} (hΨ : ∀ n < K, coeff n Ψ = 0) :
    let γ := anomalousDimODE (![(1 : R), 1] : Fin 2 → R)
    (∀ n ≤ K, coeff n (Ψ - frobMulPointing κ ρ γ Ψ) = 0) ∧
    coeff (K + 1) (Ψ - frobMulPointing κ ρ γ Ψ) = κ * coeff K Ψ ∧
    coeff (K + 2) (Ψ - frobMulPointing κ ρ γ Ψ) =
      κ * coeff (K + 1) Ψ + (2 * ρ - 1 - (K : R)) * coeff K Ψ := by
  intro γ
  set G := substSq (seriesDivX γ)
  set B := frobBracket κ ρ Ψ
  obtain ⟨_, hγ1, hγ2, _, _, _, _⟩ := coeff_anomalousDimODE_one_one (R := R)
  have hG0 : coeff 0 G = 1 := by
    change coeff (2 * 0) (substSq (seriesDivX γ)) = 1
    rw [coeff_substSq_two_mul, coeff_seriesDivX, hγ1]
  have hG1 : coeff 1 G = 0 := coeff_substSq_two_mul_add_one 0 (seriesDivX γ)
  have hG2 : coeff 2 G = 2 := by
    change coeff (2 * 1) (substSq (seriesDivX γ)) = 2
    rw [coeff_substSq_two_mul, coeff_seriesDivX, hγ2]
  have hB_lt : ∀ n < K, coeff n B = 0 := by
    intro n hn; dsimp only [B]
    rcases n with _ | _ | m
    · rw [coeff_frobBracket_zero, hΨ 0 hn]
    · rw [coeff_frobBracket_one, hΨ 1 hn, hΨ 0 (by omega)]; ring
    · rw [coeff_frobBracket_add_two, hΨ (m + 2) hn, hΨ (m + 1) (by omega), hΨ m (by omega)]; ring
  have hBK : coeff K B = coeff K Ψ := by
    dsimp only [B]
    rcases K with _ | _ | m
    · exact coeff_frobBracket_zero κ ρ Ψ
    · rw [coeff_frobBracket_one, hΨ 0 (by omega), mul_zero, sub_zero]
    · rw [coeff_frobBracket_add_two, hΨ (m + 1) (by omega), hΨ m (by omega)]; ring
  have hBK1 : coeff (K + 1) B = coeff (K + 1) Ψ - κ * coeff K Ψ := by
    dsimp only [B]
    rcases K with _ | m
    · exact coeff_frobBracket_one κ ρ Ψ
    · rw [coeff_frobBracket_add_two, hΨ m (by omega)]; ring
  have hBK2 : coeff (K + 2) B =
      coeff (K + 2) Ψ - κ * coeff (K + 1) Ψ + ((K : R) - (2 * ρ + 1)) * coeff K Ψ :=
    coeff_frobBracket_add_two κ ρ K Ψ
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · rw [map_sub, frobMulPointing_def]
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [hΨ n hlt, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i G * coeff k B, sum_eq_zero fun i hi ↦ by
          rw [hB_lt (n - i) (by have := mem_range.mp hi; omega), mul_zero], sub_zero]
    · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦
        coeff i G * coeff k B, sum_range_succ', sum_eq_zero fun i hi ↦ by
          rw [hB_lt (n - (i + 1)) (by have := mem_range.mp hi; omega), mul_zero],
        zero_add, Nat.sub_zero, hG0, hBK, one_mul, sub_self]
  · rw [map_sub, frobMulPointing_def, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦ coeff i G * coeff k B,
      sum_range_succ', sum_range_succ', sum_eq_zero fun i hi ↦ by
        rw [hB_lt (K + 1 - (i + 1 + 1)) (by have := mem_range.mp hi; omega), mul_zero],
      zero_add, show K + 1 - (0 + 1) = K by omega, Nat.sub_zero, hG1, hG0, hBK1]
    ring
  · rw [map_sub, frobMulPointing_def, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦ coeff i G * coeff k B,
      sum_range_succ', sum_range_succ', sum_range_succ', sum_eq_zero fun i hi ↦ by
        rw [hB_lt (K + 2 - (i + 1 + 1 + 1)) (by have := mem_range.mp hi; omega), mul_zero],
      zero_add, show K + 2 - (0 + 1 + 1) = K by omega, show K + 2 - (0 + 1) = K + 1 by omega,
      Nat.sub_zero, hG2, hG1, hG0, hBK, hBK1, hBK2]
    ring

private theorem coeff_mul_substSq_pointingOp_stage {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin m → R) (j : Fin (m + 1)) (M : ℕ) {Φ : PowerSeries R}
    (hΦ : ∀ n < M, coeff n Φ = 0) :
    let F := substSq (pointingOp (gammaStageODE a j))
    (∀ n ≤ M + 1, coeff n (Φ * F) = 0) ∧
    coeff (M + 2) (Φ * F) = coeff M Φ ∧
    coeff (M + 3) (Φ * F) = coeff (M + 1) Φ := by
  intro F
  have hF0 : coeff 0 F = 0 := by
    dsimp only [F]
    rw [coeff_zero_eq_constantCoeff, constantCoeff_substSq, constantCoeff_pointingOp,
      constantCoeff_gammaStageODE, neg_zero]
  have hF1 : coeff 1 F = 0 := coeff_substSq_two_mul_add_one 0 _
  have hF2 : coeff 2 F = 1 := by
    change coeff (2 * 1) (substSq (pointingOp (gammaStageODE a j))) = 1
    rw [coeff_substSq_two_mul, coeff_pointingOp, coeff_gammaStageODE, gammaStageCoeff_one]
    push_cast; ring
  have hF3 : coeff 3 F = 0 := coeff_substSq_two_mul_add_one 1 _
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦ coeff i Φ * coeff k F]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hiM : i < M
    · rw [hΦ i hiM, zero_mul]
    · have hk : n - i = 0 ∨ n - i = 1 := by omega
      rcases hk with hk0 | hk1
      · rw [hk0, hF0, mul_zero]
      · rw [hk1, hF1, mul_zero]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦ coeff i Φ * coeff k F,
      sum_range_succ, sum_range_succ, sum_range_succ,
      sum_eq_zero fun i hi ↦ by rw [hΦ i (mem_range.mp hi), zero_mul],
      zero_add, show M + 2 - M = 2 by omega, show M + 2 - (M + 1) = 1 by omega, Nat.sub_self,
      hF2, hF1, hF0]
    ring
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i k ↦ coeff i Φ * coeff k F,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_eq_zero fun i hi ↦ by rw [hΦ i (mem_range.mp hi), zero_mul],
      zero_add, show M + 3 - M = 3 by omega, show M + 3 - (M + 1) = 2 by omega,
      show M + 3 - (M + 2) = 1 by omega, Nat.sub_self, hF3, hF2, hF1, hF0]
    ring

/-- Master Frobenius indicial identity for $a = (1, 1)$: if $\Phi(u)$ vanishes below degree $M$,
then `frobODEChain (![1, 1]) κ ρ Φ` vanishes up to degree $M + 1$, its degree-$(M + 2)$ coefficient
is $(\kappa^2 - 1) [u^M]\Phi$, and its degree-$(M + 3)$ coefficient is
$(\kappa^2 - 1) [u^{M+1}]\Phi + 2 \kappa (2(\rho - 1) - M) [u^M]\Phi$. -/
theorem coeff_frobODEChain_one_one {R : Type*} [CommRing R] (κ ρ : R) (M : ℕ) {Φ : PowerSeries R}
    (hΦ : ∀ n < M, coeff n Φ = 0) :
    let L := frobODEChain (![(1 : R), 1] : Fin 2 → R) κ ρ Φ
    (∀ n ≤ M + 1, coeff n L = 0) ∧
    coeff (M + 2) L = (κ ^ 2 - 1) * coeff M Φ ∧
    coeff (M + 3) L =
      (κ ^ 2 - 1) * coeff (M + 1) Φ + 2 * κ * (2 * (ρ - 1) - (M : R)) * coeff M Φ := by
  let a : Fin 2 → R := ![(1 : R), 1]
  let γ := anomalousDimODE a
  let Ψ₁ := frobStepOp 1 κ ρ γ γ Φ Φ
  have hchain : frobODEChain a κ ρ Φ = frobStepOp 1 κ ρ γ (gammaStageODE a 1) Φ Ψ₁ := by
    rw [frobODEChain_def]
    simp only [frobODEChainAux]
    have ha1 : a (Fin.last 1) = 1 := rfl
    have ha0 : a (Fin.last 0).castSucc = 1 := rfl
    have hstep1 : odeStepOp 1 γ γ = gammaStageODE a 1 := by
      have h := odeStepOp_gammaStageODE_succ a 1
      have hlast : (1 : Fin 2).succ = Fin.last 2 := rfl
      have hcast1 : (1 : Fin 2).castSucc = 1 := rfl
      have ha1' : a 1 = 1 := rfl
      rw [hlast, ← anomalousDimODE_def, hcast1, ha1'] at h
      exact h
    change frobStepOp (a (Fin.last 0).castSucc) κ ρ γ
      (odeStepOp (a (Fin.last 1)) γ γ) Φ
      (frobStepOp (a (Fin.last 1)) κ ρ γ γ Φ Φ) = _
    rw [ha1, ha0, hstep1]
  obtain ⟨hd1_le, hd1_1, hd1_2⟩ := coeff_sub_frobMulPointing_one_one κ ρ M hΦ
  obtain ⟨hf2_le, hf2_2, _⟩ :=
    coeff_mul_substSq_pointingOp_stage a (Fin.last 2) M hΦ
  rw [← anomalousDimODE_def] at hf2_le hf2_2
  have hΨ₁_eq : Ψ₁ = (Φ - frobMulPointing κ ρ γ Φ) - Φ * substSq (pointingOp γ) := by
    dsimp only [Ψ₁]; rw [frobStepOp_def, map_one, one_mul, one_mul]
  have hΨ₁_lt : ∀ n < M + 1, coeff n Ψ₁ = 0 := fun n hn ↦ by
    rw [hΨ₁_eq, map_sub, hd1_le n (Nat.lt_succ_iff.mp hn), hf2_le n (by omega), sub_zero]
  have hΨ₁_1 : coeff (M + 1) Ψ₁ = κ * coeff M Φ := by
    rw [hΨ₁_eq, map_sub, hd1_1, hf2_le (M + 1) le_rfl, sub_zero]
  have hΨ₁_2 : coeff (M + 2) Ψ₁ =
      κ * coeff (M + 1) Φ + (2 * ρ - 2 - (M : R)) * coeff M Φ := by
    rw [hΨ₁_eq, map_sub, hd1_2, hf2_2]; ring
  obtain ⟨hd0_le, hd0_1, hd0_2⟩ := coeff_sub_frobMulPointing_one_one κ ρ (M + 1) hΨ₁_lt
  obtain ⟨hf1_le, hf1_2, hf1_3⟩ := coeff_mul_substSq_pointingOp_stage a 1 M hΦ
  have hL_eq : frobODEChain a κ ρ Φ =
      (Ψ₁ - frobMulPointing κ ρ γ Ψ₁) - Φ * substSq (pointingOp (gammaStageODE a 1)) := by
    rw [hchain, frobStepOp_def, map_one, one_mul, one_mul]
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · change coeff n (frobODEChain a κ ρ Φ) = 0
    rw [hL_eq, map_sub, hd0_le n hn, hf1_le n hn, sub_zero]
  · change coeff (M + 2) (frobODEChain a κ ρ Φ) = _
    rw [hL_eq, map_sub, show M + 2 = (M + 1) + 1 from rfl, hd0_1, hΨ₁_1, hf1_2]; ring
  · change coeff (M + 3) (frobODEChain a κ ρ Φ) = _
    rw [hL_eq, map_sub, show M + 3 = (M + 1) + 2 from rfl, hd0_2, hΨ₁_2, hΨ₁_1, hf1_3]
    push_cast; ring

/-- Indicial uniqueness for the degenerate second-order model $a_1 = a_2 = 1$: any normalized
formal profile $\Psi(u) = 1 + O(u)$ annihilating the $[u^2]$ and $[u^3]$ singular terms of
`frobODEChain` uniquely forces $\kappa \in \{1, -1\}$ and $\rho = 1$. -/
theorem eq_sq_one_and_rho_one_of_frobODEChain_eq_zero {F : Type*} [Field F] [CharZero F]
    {κ ρ : F} {Ψ : PowerSeries F} (hΨ : constantCoeff Ψ = 1)
    (h2 : coeff 2 (frobODEChain (![(1 : F), 1]) κ ρ Ψ) = 0)
    (h3 : coeff 3 (frobODEChain (![(1 : F), 1]) κ ρ Ψ) = 0) :
    (κ = 1 ∨ κ = -1) ∧ ρ = 1 := by
  obtain ⟨_, hc2, hc3⟩ := coeff_frobODEChain_one_one κ ρ 0 (Φ := Ψ) (fun _ hn ↦ by omega)
  rw [coeff_zero_eq_constantCoeff, hΨ, mul_one] at hc2
  have hκ2 : κ ^ 2 = 1 := sub_eq_zero.mp (hc2.symm.trans h2)
  have hκ_or : κ = 1 ∨ κ = -1 := sq_eq_one_iff.mp hκ2
  refine ⟨hκ_or, ?_⟩
  rw [Nat.cast_zero, sub_zero, coeff_zero_eq_constantCoeff, hΨ, hκ2, sub_self, zero_mul, zero_add,
    mul_one] at hc3
  have hκ_ne : κ ≠ 0 := by rcases hκ_or with rfl | rfl <;> norm_num
  have hprod : (4 * κ) * (ρ - 1) = 0 := by linear_combination hc3.symm.trans h3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (by norm_num) hκ_ne))

private theorem coeff_sum_range_C_mul_X_pow' {R : Type*} [CommRing R] (M n : ℕ) (c : ℕ → R) :
    coeff n (∑ r ∈ range M, C (c r) * X ^ r) = if n < M then c n else 0 := by
  rw [map_sum]
  have hX : ∀ r, coeff n (C (c r) * X ^ r) = if n = r then c r else 0 := fun r ↦ by
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> ring
  simp_rw [hX]
  rw [Finset.sum_ite_eq (range M) n c]
  simp [mem_range]

private noncomputable def frobeniusPolyUpTo {F : Type*} [Field F] (κ : F) : ℕ → PowerSeries F
  | 0 => 1
  | k + 1 =>
      let P := frobeniusPolyUpTo κ k
      let kap : F := -2 * κ * ((k + 1 : ℕ) : F)
      let c : F := -kap⁻¹ * coeff (k + 4) (frobODEChain (![(1 : F), 1]) κ 1 P)
      P + C c * X ^ (k + 1)

/-- Recursive coefficient sequence of the normalized Frobenius profile $\Psi_\kappa(u)$ at
$\rho = 1$. -/
noncomputable def frobeniusProfileCoeff {F : Type*} [Field F] (κ : F) (n : ℕ) : F :=
  coeff n (frobeniusPolyUpTo κ n)

/-- Normalized all-orders formal power series Frobenius profile $\Psi_\kappa(u) \in
F\llbracket u \rrbracket$ at $\rho = 1$ ($u = \sqrt{x}$). -/
noncomputable def frobeniusProfile {F : Type*} [Field F] (κ : F) : PowerSeries F :=
  PowerSeries.mk (frobeniusProfileCoeff κ)

/-- The positive-phase ($\kappa = +1$) formal Frobenius profile $\Psi_+(u)$ corresponding to
$\frac{1}{x} \exp\left(-\frac{1}{2x} + \frac{1}{\sqrt{x}}\right) \Psi_+(\sqrt{x})$. -/
noncomputable def frobeniusProfilePlus (F : Type*) [Field F] : PowerSeries F :=
  frobeniusProfile (1 : F)

/-- The negative-phase ($\kappa = -1$) formal Frobenius profile $\Psi_-(u)$ corresponding to
$\frac{1}{x} \exp\left(-\frac{1}{2x} - \frac{1}{\sqrt{x}}\right) \Psi_-(\sqrt{x})$. -/
noncomputable def frobeniusProfileMinus (F : Type*) [Field F] : PowerSeries F :=
  frobeniusProfile (-1 : F)

@[simp]
theorem coeff_frobeniusProfile {F : Type*} [Field F] (κ : F) (n : ℕ) :
    coeff n (frobeniusProfile κ) = frobeniusProfileCoeff κ n := coeff_mk n _

@[simp]
theorem constantCoeff_frobeniusProfile {F : Type*} [Field F] (κ : F) :
    constantCoeff (frobeniusProfile κ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_frobeniusProfile, frobeniusProfileCoeff,
    frobeniusPolyUpTo, coeff_zero_eq_constantCoeff, map_one]

@[simp]
theorem constantCoeff_frobeniusProfilePlus (F : Type*) [Field F] :
    constantCoeff (frobeniusProfilePlus F) = 1 := constantCoeff_frobeniusProfile 1

@[simp]
theorem constantCoeff_frobeniusProfileMinus (F : Type*) [Field F] :
    constantCoeff (frobeniusProfileMinus F) = 1 := constantCoeff_frobeniusProfile (-1)

private theorem coeff_frobeniusPolyUpTo_gt {F : Type*} [Field F] (κ : F) (k n : ℕ) (hkn : k < n) :
    coeff n (frobeniusPolyUpTo κ k) = 0 := by
  induction k with
  | zero => rw [frobeniusPolyUpTo, coeff_one, ite_eq_right_iff.mpr fun h0 ↦ by omega]
  | succ k ih =>
    rw [frobeniusPolyUpTo, map_add, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, add_zero]
    exact ih (by omega)

private theorem coeff_frobeniusPolyUpTo_eq_profile {F : Type*} [Field F] (κ : F) {k n : ℕ}
    (hnk : n ≤ k) :
    coeff n (frobeniusPolyUpTo κ k) = frobeniusProfileCoeff κ n := by
  induction k with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · rfl
    · rw [frobeniusPolyUpTo, map_add, coeff_C_mul, coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, add_zero]
      exact ih (Nat.lt_succ_iff.mp hlt)

private theorem frobeniusPolyUpTo_eq_sum {F : Type*} [Field F] (κ : F) (k : ℕ) :
    frobeniusPolyUpTo κ k =
      ∑ r ∈ range (k + 1), C (coeff r (frobeniusProfile κ)) * X ^ r := by
  ext n; rw [coeff_sum_range_C_mul_X_pow']; split_ifs with hlt
  · rw [coeff_frobeniusProfile]
    exact coeff_frobeniusPolyUpTo_eq_profile κ (Nat.lt_succ_iff.mp hlt)
  · exact coeff_frobeniusPolyUpTo_gt κ k n (by omega)

private theorem coeff_frobODEChain_decomp {F : Type*} [Field F] {κ : F} (hκ : κ ^ 2 = 1) (k : ℕ)
    (Ψ : PowerSeries F) :
    coeff (k + 4) (frobODEChain (![(1 : F), 1]) κ 1 Ψ) =
      coeff (k + 4) (frobODEChain (![(1 : F), 1]) κ 1
        (∑ r ∈ range (k + 1), C (coeff r Ψ) * X ^ r)) +
      (-2 * κ * ((k + 1 : ℕ) : F)) * coeff (k + 1) Ψ := by
  set L := frobODEChainLinear (![(1 : F), 1] : Fin 2 → F) κ 1
  set P := ∑ r ∈ range (k + 1), C (coeff r Ψ) * X ^ r
  set R := Ψ - P - C (coeff (k + 1) Ψ) * X ^ (k + 1)
  have hΨ_eq : Ψ = P + C (coeff (k + 1) Ψ) * X ^ (k + 1) + R := by dsimp [R]; abel
  have hR : ∀ n < k + 2, coeff n R = 0 := by
    intro n hn; dsimp only [R, P]
    rw [map_sub, map_sub, coeff_sum_range_C_mul_X_pow', coeff_C_mul, coeff_X_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, sub_self, sub_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, sub_zero, sub_self]
  have hLR : coeff (k + 4) (L R) = 0 := by
    have hc := (coeff_frobODEChain_one_one κ 1 (k + 2) hR).2.1
    change coeff ((k + 2) + 2) (frobODEChain (![(1 : F), 1]) κ 1 R) = 0
    rw [hc, hκ, sub_self, zero_mul]
  have hXk_lt : ∀ n < k + 1, coeff n (X ^ (k + 1) : PowerSeries F) = 0 := fun n hn ↦ by
    rw [coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hLXk : coeff (k + 4) (L (X ^ (k + 1))) = -2 * κ * ((k + 1 : ℕ) : F) := by
    have hc := (coeff_frobODEChain_one_one κ 1 (k + 1) hXk_lt).2.2
    change coeff ((k + 1) + 3) (frobODEChain (![(1 : F), 1]) κ 1 (X ^ (k + 1))) = _
    rw [hc, hκ, sub_self, zero_mul, zero_add, coeff_X_pow_self]
    ring
  change coeff (k + 4) (L Ψ) = coeff (k + 4) (L P) + _
  conv_lhs => rw [hΨ_eq]
  have hsmul : C (coeff (k + 1) Ψ) * X ^ (k + 1) = coeff (k + 1) Ψ • (X ^ (k + 1) : F⟦X⟧) := by
    rw [Algebra.smul_def]; rfl
  rw [hsmul, L.map_add, L.map_add, L.map_smul, map_add, map_add, hLR, add_zero,
    LinearMap.map_smul, smul_eq_mul, hLXk, mul_comm]

/-- When $\kappa^2 = 1$ ($\kappa \in \{1, -1\}$) and $\rho = 1$, `frobeniusProfile κ` solves the
Frobenius-conjugated linearized ODE to all orders in $u = \sqrt{x}$. -/
theorem frobODEChain_frobeniusProfile {F : Type*} [Field F] [CharZero F] {κ : F}
    (hκ : κ ^ 2 = 1) :
    frobODEChain (![(1 : F), 1]) κ 1 (frobeniusProfile κ) = 0 := by
  have hκ_ne : κ ≠ 0 := by
    rcases sq_eq_one_iff.mp hκ with rfl | rfl <;> norm_num
  obtain ⟨h01, hc2, hc3⟩ := coeff_frobODEChain_one_one κ 1 0
    (Φ := frobeniusProfile κ) (fun _ hn ↦ by omega)
  ext (_ | _ | _ | _ | k)
  · rw [map_zero]; exact h01 0 (by omega)
  · rw [map_zero]; exact h01 1 (by omega)
  · rw [map_zero, hc2, hκ, sub_self, zero_mul]
  · rw [map_zero, hc3, hκ]; ring
  · rw [map_zero, coeff_frobODEChain_decomp hκ k (frobeniusProfile κ),
      ← frobeniusPolyUpTo_eq_sum κ k]
    set kap : F := -2 * κ * ((k + 1 : ℕ) : F)
    have hkap_ne : kap ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hκ_ne)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hcoeff : coeff (k + 1) (frobeniusProfile κ) =
        -kap⁻¹ * coeff (k + 4) (frobODEChain (![(1 : F), 1]) κ 1 (frobeniusPolyUpTo κ k)) := by
      rw [coeff_frobeniusProfile, frobeniusProfileCoeff, frobeniusPolyUpTo, map_add,
        coeff_frobeniusPolyUpTo_gt κ k (k + 1) (by omega), zero_add, coeff_C_mul,
        coeff_X_pow_self, mul_one]
    rw [hcoeff]; field_simp [hkap_ne]; ring

/-- All-orders existence and uniqueness of the normalized formal Frobenius profiles
$\Psi_\pm(u) \in F\llbracket u \rrbracket$ solving `frobODEChain (![1, 1]) κ 1 Ψ = 0` for
$\kappa^2 = 1$. -/
theorem existsUnique_frobeniusProfile {F : Type*} [Field F] [CharZero F] {κ : F}
    (hκ : κ ^ 2 = 1) :
    ∃! Ψ : PowerSeries F,
      constantCoeff Ψ = 1 ∧ frobODEChain (![(1 : F), 1]) κ 1 Ψ = 0 := by
  have hκ_ne : κ ≠ 0 := by
    rcases sq_eq_one_iff.mp hκ with rfl | rfl <;> norm_num
  refine ⟨frobeniusProfile κ,
    ⟨constantCoeff_frobeniusProfile κ, frobODEChain_frobeniusProfile hκ⟩, ?_⟩
  rintro Ψ ⟨hΨ0, hΨode⟩
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · rw [coeff_zero_eq_constantCoeff, hΨ0, constantCoeff_frobeniusProfile]
    · have h1 := congrArg (coeff (k + 4)) hΨode
      have h2 := congrArg (coeff (k + 4)) (frobODEChain_frobeniusProfile hκ)
      rw [map_zero, coeff_frobODEChain_decomp hκ k Ψ] at h1
      rw [map_zero, coeff_frobODEChain_decomp hκ k (frobeniusProfile κ)] at h2
      have hsum_eq : (∑ r ∈ range (k + 1), C (coeff r Ψ) * X ^ r) =
          (∑ r ∈ range (k + 1), C (coeff r (frobeniusProfile κ)) * X ^ r) :=
        sum_congr rfl fun r hr ↦ by rw [ih r (by have := mem_range.mp hr; omega)]
      rw [hsum_eq] at h1
      have hkap_ne : (-2 * κ * ((k + 1 : ℕ) : F)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hκ_ne)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      exact mul_left_cancel₀ hkap_ne (by linear_combination h1 - h2)

/-- Both `frobeniusProfilePlus F` and `frobeniusProfileMinus F` solve the genuine Laurent-series
Frobenius ODE `frobODEChainLaurent (![1, 1]) (±1) 1 = 0`. -/
theorem frobODEChainLaurent_frobeniusProfiles (F : Type*) [Field F] [CharZero F] :
    frobODEChainLaurent (![(1 : F), 1]) 1 1 (frobeniusProfilePlus F : LaurentSeries F) = 0 ∧
      frobODEChainLaurent (![(1 : F), 1]) (-1) 1
        (frobeniusProfileMinus F : LaurentSeries F) = 0 :=
  ⟨(frobODEChainLaurent_coe_eq_zero_iff _ _ _ _).mpr (frobODEChain_frobeniusProfile (by norm_num)),
   (frobODEChainLaurent_coe_eq_zero_iff _ _ _ _).mpr (frobODEChain_frobeniusProfile (by norm_num))⟩

/-- The canonical positive-phase ($\kappa = +1, \rho = 1$) formal Frobenius transseries ansatz. -/
noncomputable def canonicalFrobeniusAnsatzPlus (F : Type*) [Field F] : FrobeniusTransAnsatz F where
  kappa := 1
  rho := 1
  profile := frobeniusProfilePlus F

/-- The canonical negative-phase ($\kappa = -1, \rho = 1$) formal Frobenius transseries ansatz. -/
noncomputable def canonicalFrobeniusAnsatzMinus (F : Type*) [Field F] :
    FrobeniusTransAnsatz F where
  kappa := -1
  rho := 1
  profile := frobeniusProfileMinus F

/-- Both canonical Frobenius ansätze have normalized profiles and satisfy `frobODEChain = 0`. -/
theorem frobODEChain_canonicalFrobeniusAnsaetze (F : Type*) [Field F] [CharZero F] :
    let Ap := canonicalFrobeniusAnsatzPlus F
    let Am := canonicalFrobeniusAnsatzMinus F
    (constantCoeff Ap.profile = 1 ∧
      frobODEChain (![(1 : F), 1]) Ap.kappa Ap.rho Ap.profile = 0) ∧
    (constantCoeff Am.profile = 1 ∧
      frobODEChain (![(1 : F), 1]) Am.kappa Am.rho Am.profile = 0) :=
  ⟨⟨constantCoeff_frobeniusProfilePlus F,
      frobODEChain_frobeniusProfile (show (1 : F) ^ 2 = 1 by norm_num)⟩,
   ⟨constantCoeff_frobeniusProfileMinus F,
      frobODEChain_frobeniusProfile (show (-1 : F) ^ 2 = 1 by norm_num)⟩⟩

end FrobeniusIndicialAndAllOrders

section TwoAlphabetCombinatorics

/-- Admissibility of a length-$n$ word $w$ over two disjoint alphabets $\Omega_1 \oplus \Omega_2$
(in innermost-to-outermost tube order): letters from $\Omega_1$ precede letters from $\Omega_2$,
meaning once a letter from $\Omega_2$ occurs at position $i$, every subsequent position $j \ge i$
also carries a letter from $\Omega_2$. -/
def IsTwoAlphabetAdmissibleWord {n : ℕ} {Ω₁ Ω₂ : Type*} (w : Fin n → Ω₁ ⊕ Ω₂) : Prop :=
  ∀ i j : Fin n, i ≤ j → (w i).isRight = true → (w j).isRight = true

theorem isTwoAlphabetAdmissibleWord_def {n : ℕ} {Ω₁ Ω₂ : Type*} (w : Fin n → Ω₁ ⊕ Ω₂) :
    IsTwoAlphabetAdmissibleWord w =
      ∀ i j : Fin n, i ≤ j → (w i).isRight = true → (w j).isRight = true := by rfl

/-- Decidability of `IsTwoAlphabetAdmissibleWord` on finite-length words. -/
scoped instance instDecidableIsTwoAlphabetAdmissibleWord {n : ℕ} {Ω₁ Ω₂ : Type*}
    (w : Fin n → Ω₁ ⊕ Ω₂) : Decidable (IsTwoAlphabetAdmissibleWord w) := by
  rw [isTwoAlphabetAdmissibleWord_def]; infer_instance

private def extractRight {Ω₁ Ω₂ : Type*} : ∀ s : Ω₁ ⊕ Ω₂, s.isRight = true → Ω₂
  | Sum.inr b, _ => b
  | Sum.inl _, h => absurd h Bool.false_ne_true

private theorem sumInr_extractRight {Ω₁ Ω₂ : Type*} :
    ∀ (s : Ω₁ ⊕ Ω₂) (h : s.isRight = true), Sum.inr (extractRight s h) = s
  | Sum.inr _, _ => rfl
  | Sum.inl _, h => absurd h Bool.false_ne_true

private def extractLeft {Ω₁ Ω₂ : Type*} : ∀ s : Ω₁ ⊕ Ω₂, ¬(s.isRight = true) → Ω₁
  | Sum.inl a, _ => a
  | Sum.inr _, h => absurd rfl h

private theorem sumInl_extractLeft {Ω₁ Ω₂ : Type*} :
    ∀ (s : Ω₁ ⊕ Ω₂) (h : ¬(s.isRight = true)), Sum.inl (extractLeft s h) = s
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => absurd rfl h

private def twoAlphabetAdmissibleEquivSucc (n : ℕ) (Ω₁ Ω₂ : Type*) :
    (Fin (n + 1) → Ω₂) ⊕ (Ω₁ × {u : Fin n → Ω₁ ⊕ Ω₂ // IsTwoAlphabetAdmissibleWord u}) ≃
      {w : Fin (n + 1) → Ω₁ ⊕ Ω₂ // IsTwoAlphabetAdmissibleWord w} where
  toFun
    | Sum.inl f => ⟨fun j ↦ Sum.inr (f j), fun _ _ _ _ ↦ rfl⟩
    | Sum.inr (x, ⟨u, hu⟩) =>
      ⟨Fin.cons (Sum.inl x) u, fun i j ↦ by
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · intro _ h0; exact absurd h0 Bool.false_ne_true
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · intro hj0 _; exact absurd (Fin.le_zero_iff.mp hj0) (Fin.succ_ne_zero i')
          · intro hij hi'; exact hu i' j' (Fin.succ_le_succ_iff.mp hij) hi'⟩
  invFun w :=
    if h0 : (w.1 0).isRight = true then
      Sum.inl fun j ↦ extractRight (w.1 j) (w.2 0 j (Fin.zero_le j) h0)
    else
      Sum.inr (extractLeft (w.1 0) h0, ⟨fun i ↦ w.1 i.succ,
        fun i j hij ↦ w.2 i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)⟩)
  left_inv
    | Sum.inl f => by rfl
    | Sum.inr (x, ⟨u, hu⟩) => by rfl
  right_inv := fun ⟨w, hw⟩ ↦ by
    apply Subtype.ext
    dsimp only
    split_ifs with h0
    · ext j
      exact sumInr_extractRight (w j) (hw 0 j (Fin.zero_le j) h0)
    · ext j
      refine Fin.cases ?_ (fun _ ↦ rfl) j
      exact sumInl_extractLeft (w 0) h0

/-- Exact enumeration of admissible words of length $n$ on two finite alphabets $\Omega_1, \Omega_2$
with $|\Omega_1| = a_1$ and $|\Omega_2| = a_2$:
$|\mathcal{W}_n(\Omega_1, \Omega_2)| = \sum_{k=0}^n |\Omega_1|^k |\Omega_2|^{n - k}$. -/
theorem card_twoAlphabetAdmissibleWords (n : ℕ) (Ω₁ Ω₂ : Type*) [Fintype Ω₁] [Fintype Ω₂] :
    Fintype.card {w : Fin n → Ω₁ ⊕ Ω₂ // IsTwoAlphabetAdmissibleWord w} =
      ∑ k ∈ range (n + 1), (Fintype.card Ω₁) ^ k * (Fintype.card Ω₂) ^ (n - k) := by
  induction n with
  | zero =>
    have huniq : Unique {w : Fin 0 → Ω₁ ⊕ Ω₂ // IsTwoAlphabetAdmissibleWord w} :=
      { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
        uniq := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    rw [@Fintype.card_unique _ huniq _]; simp
  | succ n ih =>
    rw [← Fintype.card_congr (twoAlphabetAdmissibleEquivSucc n Ω₁ Ω₂), Fintype.card_sum,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ih, mul_sum]
    conv_rhs => rw [sum_range_succ', pow_zero, one_mul, Nat.sub_zero, add_comm]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

/-- Degenerate word-count identity ($a_1 = a_2 = a$):
$\sum_{k=0}^n a^k a^{n - k} = (n + 1) a^n$. -/
theorem twoAlphabetWordSum_self {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    (∑ k ∈ range (n + 1), a ^ k * a ^ (n - k)) = ((n + 1 : ℕ) : R) * a ^ n := by
  have hterm : ∀ k ∈ range (n + 1), a ^ k * a ^ (n - k) = a ^ n := fun k hk ↦ by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]

/-- Non-degenerate word-count identity ($a_1 \ne a_2$, $a_2 \ne 0$):
$\sum_{k=0}^n a_1^k a_2^{n - k} = a_2^n \frac{1 - (a_1 / a_2)^{n + 1}}{1 - a_1 / a_2}$. -/
theorem twoAlphabetWordSum_ne {F : Type*} [Field F] {a₁ a₂ : F} (hne : a₁ ≠ a₂) (ha₂ : a₂ ≠ 0)
    (n : ℕ) :
    (∑ k ∈ range (n + 1), a₁ ^ k * a₂ ^ (n - k)) =
      a₂ ^ n * ((1 - (a₁ / a₂) ^ (n + 1)) / (1 - a₁ / a₂)) := by
  have hfactor : (∑ k ∈ range (n + 1), a₁ ^ k * a₂ ^ (n - k)) =
      a₂ ^ n * ∑ k ∈ range (n + 1), (a₁ / a₂) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have ha₂k : a₂ ^ k ≠ 0 := pow_ne_zero k ha₂
    rw [div_pow, show a₂ ^ n = a₂ ^ (n - k) * a₂ ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkn]]
    field_simp [ha₂k]
  have hr_ne : a₁ / a₂ ≠ 1 := fun hdiv ↦ hne ((div_eq_one_iff_eq ha₂).mp hdiv)
  have h1r_ne : 1 - a₁ / a₂ ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  have hr1_ne : a₁ / a₂ - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
  rw [hfactor, geom_sum_eq hr_ne (n + 1)]
  congr 1
  field_simp [h1r_ne, hr1_ne]
  ring

/-- Subexponential divergence in the degenerate case $a_1 = a_2 = a > 0$: normalizing the
admissible-word count by $a^n$ yields $n + 1 \to +\infty$ as $n \to \infty$. -/
theorem tendsto_twoAlphabetWordRatio_self {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range (n + 1), a ^ k * a ^ (n - k)) / a ^ n)
      atTop atTop := by
  have heq : (fun n : ℕ ↦ (∑ k ∈ range (n + 1), a ^ k * a ^ (n - k)) / a ^ n) =
      fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    rw [twoAlphabetWordSum_self, mul_div_cancel_right₀ _ (pow_ne_zero n ha.ne')]
    push_cast; rfl
  rw [heq]
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

/-- Bounded exponential ratio in the non-degenerate case $0 \le a_1 < a_2$: normalizing the
admissible-word count by $a_2^n$ converges to the finite constant $(1 - a_1 / a_2)^{-1}$ as
$n \to \infty$. -/
theorem tendsto_twoAlphabetWordRatio_lt {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (hlt : a₁ < a₂) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range (n + 1), a₁ ^ k * a₂ ^ (n - k)) / a₂ ^ n)
      atTop (𝓝 ((1 - a₁ / a₂)⁻¹)) := by
  have ha₂_pos : 0 < a₂ := lt_of_le_of_lt ha₁ hlt
  have ha₂_ne : a₂ ≠ 0 := ha₂_pos.ne'
  have hr_nonneg : 0 ≤ a₁ / a₂ := div_nonneg ha₁ ha₂_pos.le
  have hr_lt : a₁ / a₂ < 1 := (div_lt_one ha₂_pos).mpr hlt
  have heq : (fun n : ℕ ↦ (∑ k ∈ range (n + 1), a₁ ^ k * a₂ ^ (n - k)) / a₂ ^ n) =
      fun n : ℕ ↦ (1 - (a₁ / a₂) ^ (n + 1)) / (1 - a₁ / a₂) := by
    ext n
    rw [twoAlphabetWordSum_ne hlt.ne ha₂_ne n, mul_div_cancel_left₀ _ (pow_ne_zero n ha₂_ne)]
  rw [heq, ← one_div]
  have hpow : Tendsto (fun n : ℕ ↦ (a₁ / a₂) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun n : ℕ ↦ 1 - (a₁ / a₂) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  exact hnum.div_const (1 - a₁ / a₂)

end TwoAlphabetCombinatorics

end Papers.arxiv_2408_15883
