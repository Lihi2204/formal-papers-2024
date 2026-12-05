module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Francois Glineur, Ion
   Necoara, "Proximal gradient methods with inexact oracle of degree q for composite
   optimization", arXiv:2401.10624, https://arxiv.org/abs/2401.10624. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, François Glineur, and Ion Necoara,
"Proximal gradient methods with inexact oracle of degree q for composite optimization",
arXiv:2401.10624 (arXiv:2401.10624v1), https://arxiv.org/abs/2401.10624 (Optimization Letters,
2024). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_10624/README.md.
-/

public import Papers.arxiv_2401_10624.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convex Convergence Analysis of I-PGM and FI-PGM

Convergence analysis of I-PGM and FI-PGM on a real Hilbert space `H` for convex composite
optimization `min_x F(x) + h(x)` with a convex inexact `(δ, L)`-oracle of degree `q ∈ [0, 2)`.

## Main declarations
* **Averaged I-PGM & Corollary 2**: `ipgmAvgIter`, `ipgmAvgIter_def`, `ipgmAvgIter_zero`,
  `ipgmAvgIter_ne_top`, `compositeObj_ipgmIter_succ_sub_le`, `compositeObj_ipgmAvgIter_sub_le`,
  `compositeObj_ipgmAvgIter_sub_le_div_nat`, `compositeObj_ipgmAvgIter_sub_le_opt_rho_sharp`,
  `compositeObj_ipgmAvgIter_sub_le_opt_rho`, `compositeObj_ipgmAvgIter_sub_le_opt_rho_div_nat`.
* **FI-PGM (Algorithm 3)**: `fipgmCumWeight`, `fipgmTau`, `IsFipgmWeightSeq`,
  `isFipgmWeightSeq_const_nesterov`, `fipgmState`, `fipgmX`, `fipgmY`, `fipgmZ`, `fipgmZ_isMinOn`.
* **Repaired FI-PGM & Corollary 3**: `fipgmRepairedState`, `fipgmRepairedX`, `fipgmRepairedY`,
  `fipgmRepairedZ`, `fipgmRepairedZ_isMinOn`, `compositeObj_fipgmRepairedY_sub_le_sharp`,
  `compositeObj_fipgmRepairedY_sub_le`, `compositeObj_fipgmRepairedY_sub_le_opt_rho`,
  `not_compositeObj_fipgmY_sub_le_paper_algo2_counterexample`.

## Source correspondence
Read against `sn-article.tex` (`arXiv:2401.10624v1`):
* `\label{th:nonac_q}`, `\label{eq:rate-cxe}` (Section 4.2, Corollary 2, lines 629–649):
  `ipgmAvgIter`, `compositeObj_ipgmIter_succ_sub_le`, `compositeObj_ipgmAvgIter_sub_le`,
  `compositeObj_ipgmAvgIter_sub_le_div_nat`, `compositeObj_ipgmAvgIter_sub_le_opt_rho_sharp`,
  `compositeObj_ipgmAvgIter_sub_le_opt_rho`, `compositeObj_ipgmAvgIter_sub_le_opt_rho_div_nat`.
* `\label{eq:cond_seq}`, `\label{algo2}` (Section 4.2, Algorithm 3, lines 653–674):
  `fipgmCumWeight`, `fipgmTau`, `IsFipgmWeightSeq`, `isFipgmWeightSeq_const_nesterov`,
  `fipgmState`, `fipgmX`, `fipgmY`, `fipgmZ`, `fipgmZ_isMinOn`.
* `\label{eq:cve-acc}` (Section 4.2, Corollary 3, lines 676–700):
  `fipgmRepairedState`, `fipgmRepairedY`, `compositeObj_fipgmRepairedY_sub_le_sharp`,
  `compositeObj_fipgmRepairedY_sub_le`, `compositeObj_fipgmRepairedY_sub_le_opt_rho`.

## Formalization Notes
* In Algorithm 3 (`\label{algo2}`, Step 6, line 671), `x_{k+1} = \tau_k y_k + (1 - \tau_k) z_k` with
  `\tau_k = \theta_{k+1} / (A_{k+1} L_{k+1})` transposes `y_k` and `z_k` relative to
  `x_{k+1} = (1 - \tau_k) y_k + \tau_k z_k`. On `F(x) = (1 / 2) ‖x‖ ^ 2`, `h = 0`, `L = 1`,
  `δ = 0`, `q = 1`, `ρ = 1 / 10`, `x₀ = 1`, and `k = 13`, the transposed step refutes Corollary 3
  (`not_compositeObj_fipgmY_sub_le_paper_algo2_counterexample`), while `fipgmRepairedState` and
  `compositeObj_fipgmRepairedY_sub_le` establish Corollary 3 under the repaired update.
-/

@[expose] public section
namespace Papers.arxiv_2401_10624

/-- Exact rational recurrence for the transposed Algorithm 3 Step 6 update on `Fin 1`. -/
def paperAlgo2Rat : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (1, 1 / 11, 6 / 11, 5 / 11)
  | k + 1 =>
    let prev := paperAlgo2Rat k
    let tau : ℚ := 2 / ((k : ℚ) + 3)
    let xNext : ℚ := tau * prev.2.1 + (1 - tau) * prev.2.2.1
    let yNext : ℚ := (1 / 11) * xNext
    let sNext : ℚ := prev.2.2.2 + (((k : ℚ) + 2) / 2) / (11 / 10) * xNext
    (xNext, yNext, 1 - sNext, sNext)
noncomputable section
open Filter Set Topology
open scoped NNReal InnerProductSpace
private lemma opt_rho_sum_eq {P B δ q : ℝ} (hP : 0 < P) (hB : 0 < B) (hδ : 0 < δ)
    (hq2 : 2 - q ≠ 0) :
    let ρ := (P ^ ((2 - q) / 2) / B ^ ((2 - q) / 2)) * δ
    q * ρ * (B / (2 * P)) + (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) =
      B ^ (q / 2) / P ^ (q / 2) * δ := by
  intro ρ
  have hP_ne : P ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos hP _).ne'
  have hB_ne : B ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  have hδ_ne : δ ^ (q / (2 - q)) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  have hB_div : B / B ^ ((2 - q) / 2) = B ^ (q / 2) := by
    conv_lhs => lhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_sub hB]; congr 1; ring
  have hP_div : P ^ ((2 - q) / 2) / P = (P ^ (q / 2))⁻¹ := by
    rw [← Real.rpow_neg hP.le, show P ^ ((2 - q) / 2) / P =
      P ^ ((2 - q) / 2) / P ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_sub hP]; congr 1; ring
  have hρ_pow : ρ ^ (q / (2 - q)) = P ^ (q / 2) / B ^ (q / 2) * δ ^ (q / (2 - q)) := by
    dsimp [ρ]
    rw [Real.mul_rpow (by positivity) hδ.le, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hP.le, ← Real.rpow_mul hB.le,
      show (2 - q) / 2 * (q / (2 - q)) = q / 2 by field_simp [hq2]]
  have hδ_pow : δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q)) = δ := by
    rw [← Real.rpow_sub hδ, show 2 / (2 - q) - q / (2 - q) = 1 by field_simp [hq2], Real.rpow_one]
  rw [show q * ρ * (B / (2 * P)) = q * (B / B ^ ((2 - q) / 2)) * (P ^ ((2 - q) / 2) / P) / 2 * δ by
      dsimp [ρ]; ring, hB_div, hP_div, hρ_pow,
    show (2 - q) * δ ^ (2 / (2 - q)) / (2 * (P ^ (q / 2) / B ^ (q / 2) * δ ^ (q / (2 - q)))) =
      (2 - q) * B ^ (q / 2) / (2 * P ^ (q / 2)) * (δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q))) by
        field_simp [hB_ne, hP_ne, hδ_ne], hδ_pow, div_eq_mul_inv, div_eq_mul_inv]
  field_simp [hP_ne]; ring
private lemma sum_range_succ_mul_add_two (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) * ((i : ℝ) + 2) =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) / 3 := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-! ### Part 1: Averaged I-PGM iterates and Corollary 2 -/
/-- Cesàro-averaged I-PGM iterate `\hat{x}_k = (k + 1)⁻¹ • ∑_{i=0}^k x_{i+1}`. -/
def ipgmAvgIter (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  ((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), ipgmIter g h α x₀ (i + 1)
theorem ipgmAvgIter_def (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    ipgmAvgIter g h α x₀ k =
      ((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), ipgmIter g h α x₀ (i + 1) := rfl
@[simp, grind =] theorem ipgmAvgIter_zero (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) :
    ipgmAvgIter g h α x₀ 0 = TauCeti.proxGradStep (g 0) h (Real.toNNReal (α 0)) x₀ := by
  simp [ipgmAvgIter_def]
/-- Any function admitting a convex inexact oracle on a convex set `S` is convex on `S`. -/
theorem convexOn_of_isConvexInexactOracleOfDegree {F : H → ℝ} {S : Set H} {δ L q : ℝ} {g : H → H}
    (horacle : IsConvexInexactOracleOfDegree F S δ L q g) (hS : Convex ℝ S) : ConvexOn ℝ S F := by
  refine ⟨hS, fun x hx z hz a b ha hb hab ↦ ?_⟩
  set y := a • x + b • z
  have hy := hS hx hz ha hb hab
  have h1 := horacle.add_inner_le hy hx
  have h2 := horacle.add_inner_le hy hz
  have hcomb : a • (x - y) + b • (z - y) = 0 := by
    calc a • (x - y) + b • (z - y) = (a • x + b • z) - (a + b) • y := by simp only [y]; module
      _ = 0 := by rw [hab, one_smul]; simp [y]
  have hinner : a * ⟪g y, x - y⟫_ℝ + b * ⟪g y, z - y⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  simp only [smul_eq_mul]; nlinarith [show a * F y + b * F y = F y by rw [← add_mul, hab, one_mul]]

/-- Every averaged I-PGM iterate stays in `{x | h x ≠ ⊤}` whenever `0 < α j` for all `j`. -/
theorem ipgmAvgIter_ne_top [CompleteSpace H] (g : ℕ → H → H) {h : H → EReal} {α : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hα : ∀ j, 0 < α j) (x₀ : H) (k : ℕ) :
    h (ipgmAvgIter g h α x₀ k) ≠ ⊤ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  change ipgmAvgIter g h α x₀ k ∈ {x : H | h x ≠ ⊤}
  rw [ipgmAvgIter_def, Finset.smul_sum]
  exact (TauCeti.convex_setOf_ne_top hconv).sum_mem (fun _ _ ↦ inv_nonneg.2 hk1.le)
    (by simp [hk1.ne']) (fun i _ ↦ ipgmIter_succ_ne_top g hh hlsc hconv x₀ (hα i))

section ConvexConvergenceRates

variable [CompleteSpace H] {F : H → ℝ} {g : H → H} {h : H → EReal} {δ L q : ℝ} {x₀ xStar : H}
  (horacle : IsConvexInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q g) (hh : TauCeti.IsProper h)
  (hlsc : LowerSemicontinuous h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
  (hL : 0 < L)

include horacle hh hlsc hconv hx₀ hL

/-- **Convex one-step three-point inequality for I-PGM** with stepsize `α _ = 1 / (L + q * ρ)`. -/
theorem compositeObj_ipgmIter_succ_sub_le {ρ : ℝ} (hρ : 0 < ρ) (hxStar : h xStar ≠ ⊤) (i : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.compositeObj F h (ipgmIter (fun _ ↦ g) h α x₀ (i + 1)) -
        TauCeti.compositeObj F h xStar ≤
      ((L + q * ρ) / 2) * (‖ipgmIter (fun _ ↦ g) h α x₀ i - xStar‖ ^ 2 -
        ‖ipgmIter (fun _ ↦ g) h α x₀ (i + 1) - xStar‖ ^ 2) +
        (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  intro α
  have hLeff : 0 < L + q * ρ := by linarith [mul_nonneg horacle.q_nonneg hρ.le]
  have hα : ∀ j, 0 < α j := fun _ ↦ one_div_pos.2 hLeff
  set xi := ipgmIter (fun _ ↦ g) h α x₀ i
  set xi1 := ipgmIter (fun _ ↦ g) h α x₀ (i + 1)
  set pi1 := ipgmSubgrad (fun _ ↦ g) h α x₀ i
  have hup := horacle.quad_upper_bound hρ (ipgmIter_ne_top (fun _ ↦ g) hh hlsc hconv hx₀ hα i)
    (ipgmIter_ne_top (fun _ ↦ g) hh hlsc hconv hx₀ hα (i + 1))
  have hlow := horacle.add_inner_le (ipgmIter_ne_top (fun _ ↦ g) hh hlsc hconv hx₀ hα i) hxStar
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (ipgmSubgrad_mem_subdifferential (fun _ ↦ g) hh hlsc hconv x₀ (hα i)) hxStar
  change (h xi1).toReal + ⟪xStar - xi1, pi1⟫_ℝ ≤ (h xStar).toReal at hsub
  have hgp : g xi + pi1 = -(L + q * ρ) • (xi1 - xi) := by
    have h1 := add_ipgmSubgrad_eq (fun _ ↦ g) h α x₀ i
    change g xi + pi1 = -(α i)⁻¹ • (xi1 - xi) at h1; simpa [α] using h1
  have hinner_diff : ⟪g xi, xi1 - xi⟫_ℝ - ⟪g xi, xStar - xi⟫_ℝ - ⟪xStar - xi1, pi1⟫_ℝ =
      -(L + q * ρ) * ⟪xi1 - xi, xi1 - xStar⟫_ℝ := by
    have hcomm : ⟪xStar - xi1, pi1⟫_ℝ = -⟪pi1, xi1 - xStar⟫_ℝ := by
      rw [real_inner_comm, show xStar - xi1 = -(xi1 - xStar) by abel, inner_neg_right]
    rw [show ⟪g xi, xi1 - xi⟫_ℝ - ⟪g xi, xStar - xi⟫_ℝ - ⟪xStar - xi1, pi1⟫_ℝ =
        ⟪g xi + pi1, xi1 - xStar⟫_ℝ by
      rw [inner_add_left, ← inner_sub_right,
        show (xi1 - xi) - (xStar - xi) = xi1 - xStar by abel, hcomm]; linarith,
      hgp, neg_smul, inner_neg_left, real_inner_smul_left]; ring
  have hexp := norm_sub_sq_real (xi1 - xi) (xi1 - xStar)
  rw [show (xi1 - xi) - (xi1 - xStar) = xStar - xi by abel, norm_sub_rev xStar xi] at hexp
  simp only [TauCeti.compositeObj_def]; nlinarith [hLeff]

/-- **Corollary 2 (sharp `(k + 1)`-denominator convex I-PGM convergence rate)** for all `k : ℕ`. -/
theorem compositeObj_ipgmAvgIter_sub_le {ρ : ℝ} (hρ : 0 < ρ) (hxStar : h xStar ≠ ⊤) (k : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.compositeObj F h (ipgmAvgIter (fun _ ↦ g) h α x₀ k) - TauCeti.compositeObj F h xStar ≤
      (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) +
        (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  intro α
  have hLeff : 0 < L + q * ρ := by linarith [mul_nonneg horacle.q_nonneg hρ.le]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set c : ℝ := (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))
  have htel : ∀ n : ℕ, (∑ i ∈ Finset.range n,
      (TauCeti.compositeObj F h (ipgmIter (fun _ ↦ g) h α x₀ (i + 1)) -
        TauCeti.compositeObj F h xStar)) ≤
      ((L + q * ρ) / 2) * (‖x₀ - xStar‖ ^ 2 - ‖ipgmIter (fun _ ↦ g) h α x₀ n - xStar‖ ^ 2) +
        (n : ℝ) * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hstep := compositeObj_ipgmIter_succ_sub_le horacle hh hlsc hconv hx₀ hL hρ hxStar n
      dsimp only at hstep; linarith
  have hjensen :=
    ((convexOn_of_isConvexInexactOracleOfDegree horacle (TauCeti.convex_setOf_ne_top hconv)).add
      (TauCeti.convexOn_toReal hconv hh.ne_bot)).map_sum_le
        (t := Finset.range (k + 1)) (w := fun _ ↦ ((k : ℝ) + 1)⁻¹)
        (p := fun i ↦ ipgmIter (fun _ ↦ g) h α x₀ (i + 1)) (fun _ _ ↦ inv_nonneg.2 hk1.le)
        (by simp [hk1.ne'])
        (fun i _ ↦ ipgmIter_succ_ne_top (fun _ ↦ g) hh hlsc hconv x₀ (one_div_pos.2 hLeff))
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.smul_sum, ← Finset.mul_sum] at hjensen
  have hsum_sub : ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1),
      (TauCeti.compositeObj F h (ipgmIter (fun _ ↦ g) h α x₀ (i + 1)) -
        TauCeti.compositeObj F h xStar) =
      ((k : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        TauCeti.compositeObj F h (ipgmIter (fun _ ↦ g) h α x₀ (i + 1)) -
        TauCeti.compositeObj F h xStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hk1.ne', one_mul]
  have hbound_sum := htel (k + 1)
  rw [Nat.cast_succ] at hbound_sum
  have hmul_inv := mul_le_mul_of_nonneg_left (hbound_sum.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_self (‖x₀ - xStar‖ ^ 2) (sq_nonneg _))
      (half_pos hLeff).le) _)) (inv_nonneg.2 hk1.le)
  have hdiv : ((k : ℝ) + 1)⁻¹ * (((L + q * ρ) / 2) * ‖x₀ - xStar‖ ^ 2 + ((k : ℝ) + 1) * c) =
      (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) + c := by field_simp [hk1.ne']
  exact (sub_le_sub_right hjensen _).trans ((hsum_sub.symm.trans_le hmul_inv).trans_eq hdiv)

/-- **Corollary 2 (`1 / k` display, `1 ≤ k`):** convex I-PGM rate. -/
theorem compositeObj_ipgmAvgIter_sub_le_div_nat {ρ : ℝ} (hρ : 0 < ρ) (hxStar : h xStar ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.compositeObj F h (ipgmAvgIter (fun _ ↦ g) h α x₀ k) - TauCeti.compositeObj F h xStar ≤
      (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (2 * (k : ℝ)) +
        (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  exact (compositeObj_ipgmAvgIter_sub_le horacle hh hlsc hconv hx₀ hL hρ hxStar k).trans
    (add_le_add_left (div_le_div_of_nonneg_left (mul_nonneg (by
      linarith [mul_nonneg horacle.q_nonneg hρ.le]) (sq_nonneg _)) (by positivity) (by linarith)) _)

/-- **Sharp optimal-`ρ` convex I-PGM convergence rate** (exact constant `1` on the `δ` term). -/
theorem compositeObj_ipgmAvgIter_sub_le_opt_rho_sharp (hδ : 0 < δ) (hx : x₀ ≠ xStar)
    (hxStar : h xStar ≠ ⊤) (k : ℕ) :
    let ρ : ℝ := (δ / ‖x₀ - xStar‖ ^ (2 - q)) * ((k : ℝ) + 1) ^ ((2 - q) / 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.compositeObj F h (ipgmAvgIter (fun _ ↦ g) h α x₀ k) - TauCeti.compositeObj F h xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) +
        δ * ‖x₀ - xStar‖ ^ q / ((k : ℝ) + 1) ^ (q / 2) := by
  intro ρ α
  have hR : 0 < ‖x₀ - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set P : ℝ := (k : ℝ) + 1
  set B : ℝ := ‖x₀ - xStar‖ ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hbase := compositeObj_ipgmAvgIter_sub_le horacle hh hlsc hconv hx₀ hL
    (ρ := ρ) (by positivity) hxStar k
  refine hbase.trans_eq ?_
  have hopt := opt_rho_sum_eq hP hB hδ horacle.two_sub_q_pos.ne'
  rw [show (P ^ ((2 - q) / 2) / B ^ ((2 - q) / 2)) * δ = ρ by
      dsimp [ρ, B, P]
      rw [← Real.rpow_two, ← Real.rpow_mul hR.le, show 2 * ((2 - q) / 2) = 2 - q by ring]; ring,
    show B ^ (q / 2) = ‖x₀ - xStar‖ ^ q by
      rw [show B = ‖x₀ - xStar‖ ^ 2 from rfl, ← Real.rpow_two, ← Real.rpow_mul hR.le]
      congr 1; ring] at hopt
  rw [show (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) +
      (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) =
    L * ‖x₀ - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) +
      (q * ρ * (B / (2 * P)) + (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))) by
    dsimp [B, P]; ring, hopt]
  dsimp [P]; ring

/-- **Optimal-`ρ` convex I-PGM upper bound (line 647 display with `k + 1`).** -/
theorem compositeObj_ipgmAvgIter_sub_le_opt_rho (hδ : 0 < δ) (hx : x₀ ≠ xStar)
    (hxStar : h xStar ≠ ⊤) (k : ℕ) :
    let ρ : ℝ := (δ / ‖x₀ - xStar‖ ^ (2 - q)) * ((k : ℝ) + 1) ^ ((2 - q) / 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.compositeObj F h (ipgmAvgIter (fun _ ↦ g) h α x₀ k) - TauCeti.compositeObj F h xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) +
        δ * ((2 + q) * ‖x₀ - xStar‖ ^ q) / (2 * ((k : ℝ) + 1) ^ (q / 2)) := by
  refine (compositeObj_ipgmAvgIter_sub_le_opt_rho_sharp horacle hh hlsc hconv hx₀ hL hδ hx
    hxStar k).trans (add_le_add_right ?_ _)
  have hk_ne : ((k : ℝ) + 1) ^ (q / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [show δ * ‖x₀ - xStar‖ ^ q / ((k : ℝ) + 1) ^ (q / 2) =
      δ * (2 * ‖x₀ - xStar‖ ^ q) / (2 * ((k : ℝ) + 1) ^ (q / 2)) by field_simp [hk_ne]]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by nlinarith [horacle.q_nonneg, Real.rpow_nonneg (norm_nonneg (x₀ - xStar)) q]) hδ.le)
    (by positivity)

/-- **Optimal-`ρ` convex I-PGM upper bound (`1 / k` display for `1 ≤ k`, line 647).** -/
theorem compositeObj_ipgmAvgIter_sub_le_opt_rho_div_nat (hδ : 0 < δ) (hx : x₀ ≠ xStar)
    (hxStar : h xStar ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    let ρ : ℝ := (δ / ‖x₀ - xStar‖ ^ (2 - q)) * ((k : ℝ) + 1) ^ ((2 - q) / 2)
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ)
    TauCeti.compositeObj F h (ipgmAvgIter (fun _ ↦ g) h α x₀ k) - TauCeti.compositeObj F h xStar ≤
      L * ‖x₀ - xStar‖ ^ 2 / (2 * (k : ℝ)) +
        δ * ((2 + q) * ‖x₀ - xStar‖ ^ q) / (2 * (k : ℝ) ^ (q / 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have h2q : 0 ≤ 2 + q := by linarith [horacle.q_nonneg]
  exact (compositeObj_ipgmAvgIter_sub_le_opt_rho horacle hh hlsc hconv hx₀ hL hδ hx hxStar k).trans
    (add_le_add
      (div_le_div_of_nonneg_left (mul_nonneg hL.le (sq_nonneg _)) (by positivity) (by linarith))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le (by linarith)
          (div_nonneg horacle.q_nonneg zero_le_two)) zero_le_two)))

end ConvexConvergenceRates

/-! ### Part 2: Fast Inexact Proximal Gradient Method (Algorithm 3) -/
section FipgmDefs

/-- Cumulative weight `A_k = ∑_{i=0}^k θ_i / L_i` in FI-PGM. -/
def fipgmCumWeight (θ L : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), θ i / L i
@[simp, grind =] theorem fipgmCumWeight_zero (θ L : ℕ → ℝ) : fipgmCumWeight θ L 0 = θ 0 / L 0 := by
  simp [fipgmCumWeight]
theorem fipgmCumWeight_succ (θ L : ℕ → ℝ) (k : ℕ) :
    fipgmCumWeight θ L (k + 1) = fipgmCumWeight θ L k + θ (k + 1) / L (k + 1) := by
  simp [fipgmCumWeight, Finset.sum_range_succ]
/-- Extrapolation parameter `τ_k = θ_{k+1} / (A_{k+1} * L_{k+1})` in FI-PGM. -/
def fipgmTau (θ L : ℕ → ℝ) (k : ℕ) : ℝ := θ (k + 1) / (fipgmCumWeight θ L (k + 1) * L (k + 1))
/-- FI-PGM weight sequence condition. -/
def IsFipgmWeightSeq (θ L : ℕ → ℝ) : Prop :=
  0 < θ 0 ∧ θ 0 ≤ 1 ∧ (∀ k, 0 < θ k) ∧ (∀ k, 0 < L k) ∧
    ∀ k, θ (k + 1) ^ 2 / L (k + 1) ≤ fipgmCumWeight θ L (k + 1)

namespace IsFipgmWeightSeq
variable {θ L : ℕ → ℝ}
theorem cumWeight_pos (hseq : IsFipgmWeightSeq θ L) (k : ℕ) : 0 < fipgmCumWeight θ L k := by
  induction k with
  | zero => rw [fipgmCumWeight_zero]; exact div_pos hseq.1 (hseq.2.2.2.1 0)
  | succ k ih =>
    rw [fipgmCumWeight_succ]; linarith [div_pos (hseq.2.2.1 (k + 1)) (hseq.2.2.2.1 (k + 1))]
theorem tau_pos (hseq : IsFipgmWeightSeq θ L) (k : ℕ) : 0 < fipgmTau θ L k :=
  div_pos (hseq.2.2.1 (k + 1)) (mul_pos (hseq.cumWeight_pos (k + 1)) (hseq.2.2.2.1 (k + 1)))
theorem tau_le_one (hseq : IsFipgmWeightSeq θ L) (k : ℕ) : fipgmTau θ L k ≤ 1 := by
  have hL := hseq.2.2.2.1 (k + 1)
  dsimp [fipgmTau]; rw [div_le_one (mul_pos (hseq.cumWeight_pos (k + 1)) hL), fipgmCumWeight_succ,
    add_mul, div_mul_cancel₀ _ hL.ne']; linarith [mul_pos (hseq.cumWeight_pos k) hL]
theorem one_sub_tau_eq (hseq : IsFipgmWeightSeq θ L) (k : ℕ) :
    1 - fipgmTau θ L k = fipgmCumWeight θ L k / fipgmCumWeight θ L (k + 1) := by
  have hL : L (k + 1) ≠ 0 := (hseq.2.2.2.1 (k + 1)).ne'
  have hden : fipgmCumWeight θ L (k + 1) * L (k + 1) ≠ 0 :=
    mul_ne_zero (hseq.cumWeight_pos (k + 1)).ne' hL
  dsimp [fipgmTau]
  rw [one_sub_div hden, fipgmCumWeight_succ, add_mul, div_mul_cancel₀ _ hL, add_sub_cancel_right,
    div_eq_div_iff (by simpa [fipgmCumWeight_succ, add_mul, div_mul_cancel₀ _ hL] using hden)
      (by rw [← fipgmCumWeight_succ]; exact (hseq.cumWeight_pos (k + 1)).ne')]
  field_simp [hL]
end IsFipgmWeightSeq

/-- Exact cumulative weight `A_k = (k + 1) * (k + 2) / (4 * L_eff)` for `θ i = (i + 1) / 2`. -/
theorem fipgmCumWeight_const_nesterov {L_eff : ℝ} (hL : 0 < L_eff) (k : ℕ) :
    fipgmCumWeight (fun i ↦ ((i : ℝ) + 1) / 2) (fun _ ↦ L_eff) k =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / (4 * L_eff) := by
  induction k with
  | zero => simp; field_simp [hL.ne']; ring
  | succ k ih => rw [fipgmCumWeight_succ, ih]; push_cast; field_simp [hL.ne']; ring

/-- Exact extrapolation formula `τ_k = 2 / (k + 3)` for Nesterov's standard weight sequence. -/
theorem fipgmTau_const_nesterov {L_eff : ℝ} (hL : 0 < L_eff) (k : ℕ) :
    fipgmTau (fun i ↦ ((i : ℝ) + 1) / 2) (fun _ ↦ L_eff) k = 2 / ((k : ℝ) + 3) := by
  dsimp [fipgmTau]; rw [fipgmCumWeight_const_nesterov hL (k + 1)]; push_cast
  field_simp [hL.ne', show (k : ℝ) + 2 ≠ 0 by positivity, show (k : ℝ) + 3 ≠ 0 by positivity]; ring

/-- Nesterov's standard sequence `θ i = (i + 1) / 2` with constant `L_eff > 0` satisfies
`IsFipgmWeightSeq`. -/
theorem isFipgmWeightSeq_const_nesterov {L_eff : ℝ} (hL : 0 < L_eff) :
    IsFipgmWeightSeq (fun i ↦ ((i : ℝ) + 1) / 2) (fun _ ↦ L_eff) := by
  refine ⟨by norm_num, by norm_num, fun k ↦ by positivity, fun _ ↦ hL, fun k ↦ ?_⟩
  rw [fipgmCumWeight_const_nesterov hL (k + 1), div_le_div_iff₀ hL (by positivity)]
  push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 + 1 by positivity]

/-- Parameterized 4-tuple state recursion `(x_k, y_k, z_k, s_k)` for FI-PGM (`rep = false` for
printed Step 6, `rep = true` for repaired Step 6). -/
def fipgmGenAuxState (rep : Bool) (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ)
    (x₀ : H) : ℕ → H × H × H × H
  | 0 =>
    let s₀ := (θ 0 / L 0) • g 0 x₀
    (x₀, TauCeti.proxGradStep (g 0) h (Real.toNNReal (α 0)) x₀,
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L 0)) (x₀ - s₀), s₀)
  | k + 1 =>
    let prev := fipgmGenAuxState rep g h α θ L x₀ k
    let xNext := if rep then (1 - fipgmTau θ L k) • prev.2.1 + fipgmTau θ L k • prev.2.2.1
      else fipgmTau θ L k • prev.2.1 + (1 - fipgmTau θ L k) • prev.2.2.1
    let sNext := prev.2.2.2 + (θ (k + 1) / L (k + 1)) • g (k + 1) xNext
    (xNext, TauCeti.proxGradStep (g (k + 1)) h (Real.toNNReal (α (k + 1))) xNext,
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L (k + 1))) (x₀ - sNext), sNext)

private lemma fipgmGenAuxState_gradSum (rep : Bool) (g : ℕ → H → H) (h : H → EReal)
    (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    (fipgmGenAuxState rep g h α θ L x₀ k).2.2.2 =
      ∑ i ∈ Finset.range (k + 1), (θ i / L i) • g i (fipgmGenAuxState rep g h α θ L x₀ i).1 := by
  induction k with
  | zero => simp [fipgmGenAuxState]
  | succ k ih => simp [fipgmGenAuxState, Finset.sum_range_succ, ih]

private lemma fipgmGenZ_eq_proximalMap (rep : Bool) (g : ℕ → H → H) (h : H → EReal)
    (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    (fipgmGenAuxState rep g h α θ L x₀ k).2.2.1 =
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L k))
        (x₀ - ∑ i ∈ Finset.range (k + 1),
          (θ i / L i) • g i (fipgmGenAuxState rep g h α θ L x₀ i).1) := by
  cases k with
  | zero => simp [fipgmGenAuxState]
  | succ k => rw [Finset.sum_range_succ, ← fipgmGenAuxState_gradSum]; dsimp only [fipgmGenAuxState]

private lemma proximalMap_estSeq_quad_le [CompleteSpace H] {h : H → EReal} {θ L : ℕ → ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hseq : IsFipgmWeightSeq θ L)
    (gseq xseq : ℕ → H) (k : ℕ) {u : H} (hu : h u ≠ ⊤) :
    let z := TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L k))
      (x₀ - ∑ i ∈ Finset.range (k + 1), (θ i / L i) • gseq i)
    (1 / 2) * ‖z - x₀‖ ^ 2 +
        ∑ i ∈ Finset.range (k + 1), (θ i / L i) * (⟪gseq i, z - xseq i⟫_ℝ + (h z).toReal) +
        (1 / 2) * ‖u - z‖ ^ 2 ≤
      (1 / 2) * ‖u - x₀‖ ^ 2 +
        ∑ i ∈ Finset.range (k + 1), (θ i / L i) * (⟪gseq i, u - xseq i⟫_ℝ + (h u).toReal) := by
  intro z; set A := fipgmCumWeight θ L k; set s := ∑ i ∈ Finset.range (k + 1), (θ i / L i) • gseq i
  have hA := hseq.cumWeight_pos k
  have hsub := mul_le_mul_of_nonneg_left
    (TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
      (TauCeti.smul_sub_proximalMap_mem_subdifferential hh hconv hlsc
        (Real.toNNReal_pos.2 hA) (x₀ - s)) hu) hA.le
  change A * ((h z).toReal + ⟪u - z, (Real.toNNReal A : ℝ)⁻¹ • (x₀ - s - z)⟫_ℝ) ≤
      A * (h u).toReal at hsub
  rw [Real.coe_toNNReal A hA.le, real_inner_smul_right, mul_add, ← mul_assoc,
    mul_inv_cancel₀ hA.ne', one_mul] at hsub
  have hs_inner : ∀ w : H,
      ∑ i ∈ Finset.range (k + 1), (θ i / L i) * (⟪gseq i, w - xseq i⟫_ℝ + (h w).toReal) =
      ⟪s, w⟫_ℝ + A * (h w).toReal -
        ∑ i ∈ Finset.range (k + 1), (θ i / L i) * ⟪gseq i, xseq i⟫_ℝ := fun w ↦ by
    have h1 : ∀ i, (θ i / L i) * (⟪gseq i, w - xseq i⟫_ℝ + (h w).toReal) =
        ⟪(θ i / L i) • gseq i, w⟫_ℝ + (θ i / L i) * (h w).toReal -
          (θ i / L i) * ⟪gseq i, xseq i⟫_ℝ := fun i ↦ by
      rw [real_inner_smul_left, inner_sub_right]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    dsimp only [s, A]; rw [sum_inner, ← Finset.sum_mul]; rfl
  have hexp := norm_sub_sq_real (u - z) (x₀ - z)
  rw [show (u - z) - (x₀ - z) = u - x₀ by abel, norm_sub_rev x₀ z] at hexp
  have hcomm : ⟪u - z, s⟫_ℝ = ⟪s, u⟫_ℝ - ⟪s, z⟫_ℝ := by rw [real_inner_comm, inner_sub_right]
  have hsplit : ⟪u - z, x₀ - s - z⟫_ℝ = ⟪u - z, x₀ - z⟫_ℝ - ⟪s, u⟫_ℝ + ⟪s, z⟫_ℝ := by
    rw [show x₀ - s - z = (x₀ - z) - s by abel, inner_sub_right, hcomm]; ring
  rw [hs_inner z, hs_inner u]; linarith

private lemma fipgmGenZ_isMinOn [CompleteSpace H] (rep : Bool) (g : ℕ → H → H) {h : H → EReal}
    {α θ L : ℕ → ℝ} (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hseq : IsFipgmWeightSeq θ L)
    (x₀ : H) (k : ℕ) :
    IsMinOn (fun u ↦ (1 / 2) * ‖u - x₀‖ ^ 2 +
        ∑ i ∈ Finset.range (k + 1), (θ i / L i) *
          (⟪g i (fipgmGenAuxState rep g h α θ L x₀ i).1,
            u - (fipgmGenAuxState rep g h α θ L x₀ i).1⟫_ℝ + (h u).toReal))
      {u | h u ≠ ⊤} (fipgmGenAuxState rep g h α θ L x₀ k).2.2.1 := by
  intro u hu; rw [Set.mem_ofPred_eq] at hu ⊢; rw [fipgmGenZ_eq_proximalMap]
  linarith [proximalMap_estSeq_quad_le (x₀ := x₀) hh hlsc hconv hseq
    (fun i ↦ g i (fipgmGenAuxState rep g h α θ L x₀ i).1)
    (fun i ↦ (fipgmGenAuxState rep g h α θ L x₀ i).1) k hu,
    sq_nonneg ‖u - TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L k))
      (x₀ - ∑ i ∈ Finset.range (k + 1),
        (θ i / L i) • g i (fipgmGenAuxState rep g h α θ L x₀ i).1)‖]

/-- Internal 4-tuple state `(x_k, y_k, z_k, s_k)` of FI-PGM where
`s_k = ∑_{i=0}^k (θ_i / L_i) • g_i(x_i)`. -/
def fipgmAuxState (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) :
    ℕ → H × H × H × H := fipgmGenAuxState false g h α θ L x₀
/-- State sequence `(x_k, y_k, z_k)` of FI-PGM as printed in Algorithm 3 (`\label{algo2}`,
line 671). -/
def fipgmState (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H × H × H :=
  let st := fipgmAuxState g h α θ L x₀ k; (st.1, st.2.1, st.2.2.1)
/-- Extrapolated sequence `x_k` of FI-PGM (Algorithm 3). -/
def fipgmX (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fipgmAuxState g h α θ L x₀ k).1
/-- Proximal-gradient sequence `y_k` of FI-PGM (Algorithm 3). -/
def fipgmY (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fipgmAuxState g h α θ L x₀ k).2.1
/-- Dual-averaging sequence `z_k` of FI-PGM (Algorithm 3). -/
def fipgmZ (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fipgmAuxState g h α θ L x₀ k).2.2.1
@[simp, grind =] theorem fipgmX_zero (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) :
    fipgmX g h α θ L x₀ 0 = x₀ := rfl
@[simp, grind =] theorem fipgmY_zero (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) :
    fipgmY g h α θ L x₀ 0 = TauCeti.proxGradStep (g 0) h (Real.toNNReal (α 0)) x₀ := rfl
@[simp, grind =] theorem fipgmZ_zero (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) :
    fipgmZ g h α θ L x₀ 0 =
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L 0)) (x₀ - (θ 0 / L 0) • g 0 x₀) :=
  rfl
@[simp, grind =] theorem fipgmX_succ (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H)
    (k : ℕ) : fipgmX g h α θ L x₀ (k + 1) =
      fipgmTau θ L k • fipgmY g h α θ L x₀ k + (1 - fipgmTau θ L k) • fipgmZ g h α θ L x₀ k := rfl
@[simp, grind =] theorem fipgmY_succ (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H)
    (k : ℕ) : fipgmY g h α θ L x₀ (k + 1) =
      TauCeti.proxGradStep (g (k + 1)) h (Real.toNNReal (α (k + 1)))
        (fipgmX g h α θ L x₀ (k + 1)) := rfl

/-- Closed-form proximal expression for `fipgmZ g h α θ L x₀ k` for all `k : ℕ`. -/
theorem fipgmZ_eq_proximalMap (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fipgmZ g h α θ L x₀ k =
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L k))
        (x₀ - ∑ i ∈ Finset.range (k + 1), (θ i / L i) • g i (fipgmX g h α θ L x₀ i)) :=
  fipgmGenZ_eq_proximalMap false g h α θ L x₀ k
/-- **Algorithm 3 Step 4 optimality:** `fipgmZ g h α θ L x₀ k` minimizes the quadratic surrogate
over `{u | h u ≠ ⊤}`. -/
theorem fipgmZ_isMinOn [CompleteSpace H] (g : ℕ → H → H) {h : H → EReal} {α θ L : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hseq : IsFipgmWeightSeq θ L)
    (x₀ : H) (k : ℕ) :
    IsMinOn (fun u ↦ (1 / 2) * ‖u - x₀‖ ^ 2 +
        ∑ i ∈ Finset.range (k + 1),
          (θ i / L i) * (⟪g i (fipgmX g h α θ L x₀ i), u - fipgmX g h α θ L x₀ i⟫_ℝ + (h u).toReal))
      {u | h u ≠ ⊤} (fipgmZ g h α θ L x₀ k) :=
  fipgmGenZ_isMinOn false g hh hlsc hconv hseq x₀ k

end FipgmDefs

/-! ### Part 3: Repaired FI-PGM recurrence and Corollary 3 -/
section FipgmConvexConvergence

/-- Internal 4-tuple state `(x_k, y_k, z_k, s_k)` of repaired FI-PGM. -/
def fipgmRepairedAuxState (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) :
    ℕ → H × H × H × H := fipgmGenAuxState true g h α θ L x₀
/-- State sequence `(x_k, y_k, z_k)` of FI-PGM with `x_{k+1} = (1 - τ_k) • y_k + τ_k • z_k`. -/
def fipgmRepairedState (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    H × H × H :=
  let st := fipgmRepairedAuxState g h α θ L x₀ k; (st.1, st.2.1, st.2.2.1)
/-- Extrapolated sequence `x_k` of repaired FI-PGM. -/
def fipgmRepairedX (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fipgmRepairedAuxState g h α θ L x₀ k).1
/-- Proximal-gradient sequence `y_k` of repaired FI-PGM. -/
def fipgmRepairedY (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fipgmRepairedAuxState g h α θ L x₀ k).2.1
/-- Dual-averaging sequence `z_k` of repaired FI-PGM. -/
def fipgmRepairedZ (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fipgmRepairedAuxState g h α θ L x₀ k).2.2.1
@[simp, grind =] theorem fipgmRepairedX_zero (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ)
    (x₀ : H) : fipgmRepairedX g h α θ L x₀ 0 = x₀ := rfl
@[simp, grind =] theorem fipgmRepairedY_zero (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ)
    (x₀ : H) :
    fipgmRepairedY g h α θ L x₀ 0 = TauCeti.proxGradStep (g 0) h (Real.toNNReal (α 0)) x₀ := rfl
@[simp, grind =] theorem fipgmRepairedZ_zero (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ)
    (x₀ : H) :
    fipgmRepairedZ g h α θ L x₀ 0 =
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L 0)) (x₀ - (θ 0 / L 0) • g 0 x₀) :=
  rfl
@[simp, grind =] theorem fipgmRepairedX_succ (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ)
    (x₀ : H) (k : ℕ) : fipgmRepairedX g h α θ L x₀ (k + 1) =
      (1 - fipgmTau θ L k) • fipgmRepairedY g h α θ L x₀ k +
        fipgmTau θ L k • fipgmRepairedZ g h α θ L x₀ k := rfl
@[simp, grind =] theorem fipgmRepairedY_succ (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ)
    (x₀ : H) (k : ℕ) : fipgmRepairedY g h α θ L x₀ (k + 1) =
      TauCeti.proxGradStep (g (k + 1)) h (Real.toNNReal (α (k + 1)))
        (fipgmRepairedX g h α θ L x₀ (k + 1)) := rfl
/-- Closed-form proximal expression for `fipgmRepairedZ g h α θ L x₀ k`. -/
theorem fipgmRepairedZ_eq_proximalMap (g : ℕ → H → H) (h : H → EReal) (α θ L : ℕ → ℝ) (x₀ : H)
    (k : ℕ) :
    fipgmRepairedZ g h α θ L x₀ k =
      TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L k))
        (x₀ - ∑ i ∈ Finset.range (k + 1),
          (θ i / L i) • g i (fipgmRepairedX g h α θ L x₀ i)) :=
  fipgmGenZ_eq_proximalMap true g h α θ L x₀ k

variable [CompleteSpace H]
/-- Surrogate optimality of `fipgmRepairedZ g h α θ L x₀ k` over `{u | h u ≠ ⊤}`. -/
theorem fipgmRepairedZ_isMinOn (g : ℕ → H → H) {h : H → EReal} {α θ L : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hseq : IsFipgmWeightSeq θ L)
    (x₀ : H) (k : ℕ) :
    IsMinOn (fun u ↦ (1 / 2) * ‖u - x₀‖ ^ 2 +
        ∑ i ∈ Finset.range (k + 1), (θ i / L i) *
          (⟪g i (fipgmRepairedX g h α θ L x₀ i), u - fipgmRepairedX g h α θ L x₀ i⟫_ℝ +
            (h u).toReal))
      {u | h u ≠ ⊤} (fipgmRepairedZ g h α θ L x₀ k) :=
  fipgmGenZ_isMinOn true g hh hlsc hconv hseq x₀ k

private lemma fipgmRepaired_mem_dom (g : ℕ → H → H) {h : H → EReal} {α θ L : ℕ → ℝ} {x₀ : H}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤)
    (hα : ∀ j, 0 < α j) (hseq : IsFipgmWeightSeq θ L) (k : ℕ) :
    h (fipgmRepairedX g h α θ L x₀ k) ≠ ⊤ ∧ h (fipgmRepairedY g h α θ L x₀ k) ≠ ⊤ ∧
      h (fipgmRepairedZ g h α θ L x₀ k) ≠ ⊤ := by
  have hpg : ∀ j x, h (TauCeti.proxGradStep (g j) h (Real.toNNReal (α j)) x) ≠ ⊤ := fun j x ↦
    TauCeti.apply_proxGradStep_ne_top (g j) hh hlsc hconv (Real.toNNReal_pos.2 (hα j)) x
  have hpm : ∀ j x, h (TauCeti.proximalMap h (Real.toNNReal (fipgmCumWeight θ L j)) x) ≠ ⊤ :=
    fun j x ↦ TauCeti.apply_proximalMap_ne_top hh hconv hlsc
      (Real.toNNReal_pos.2 (hseq.cumWeight_pos j)) x
  induction k with
  | zero => exact ⟨hx₀, hpg 0 x₀, hpm 0 _⟩
  | succ k ih =>
    refine ⟨?_, hpg (k + 1) _, hpm (k + 1) _⟩
    rw [fipgmRepairedX_succ]
    exact TauCeti.convex_setOf_ne_top hconv ih.2.1 ih.2.2
      (sub_nonneg.2 (hseq.tau_le_one k)) (hseq.tau_pos k).le (sub_add_cancel 1 _)

section FipgmConvergenceRates
variable {F : H → ℝ} {g : H → H} {h : H → EReal} {δ L q : ℝ} {x₀ xStar : H}
  (horacle : IsConvexInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q g)
  (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
  (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hx₀ : h x₀ ≠ ⊤) (hL : 0 < L)
include horacle hh hlsc hconv hx₀ hL

omit hL in
private lemma fipgmRepaired_estSeq_induction {ρ L_eff : ℝ} {θ Lseq : ℕ → ℝ}
    (hρ : 0 < ρ) (hLeff : L_eff = L + q * ρ) (hLeff_pos : 0 < L_eff)
    (hLseq : Lseq = fun _ ↦ L_eff) (hseq : IsFipgmWeightSeq θ Lseq) (k : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / L_eff
    let c : ℝ := (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))
    let x := fipgmRepairedX (fun _ ↦ g) h α θ Lseq x₀
    let y := fipgmRepairedY (fun _ ↦ g) h α θ Lseq x₀
    let z := fipgmRepairedZ (fun _ ↦ g) h α θ Lseq x₀
    fipgmCumWeight θ Lseq k * TauCeti.compositeObj F h (y k) ≤
      (1 / 2) * ‖z k - x₀‖ ^ 2 +
        ∑ i ∈ Finset.range (k + 1),
          (θ i / Lseq i) * (F (x i) + ⟪g (x i), z k - x i⟫_ℝ + (h (z k)).toReal) +
        c * ∑ i ∈ Finset.range (k + 1), fipgmCumWeight θ Lseq i := by
  intro α c x y z
  have hα : ∀ j, 0 < α j := fun _ ↦ one_div_pos.2 hLeff_pos
  have hy_opt : ∀ (u w : H), h u ≠ ⊤ → h w ≠ ⊤ →
      let yNext := TauCeti.proxGradStep g h (Real.toNNReal (α 0)) u
      TauCeti.compositeObj F h yNext ≤
        F u + ⟪g u, w - u⟫_ℝ + (L_eff / 2) * ‖w - u‖ ^ 2 + c + (h w).toReal := by
    intro u w hu hw yNext
    have hF_up := horacle.quad_upper_bound hρ hu
      (TauCeti.apply_proxGradStep_ne_top g hh hlsc hconv (Real.toNNReal_pos.2 (hα 0)) u)
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
      (ipgmSubgrad_mem_subdifferential (fun _ ↦ g) hh hlsc hconv u (hα 0)) hw
    change (h yNext).toReal + ⟪w - yNext, -(α 0)⁻¹ • (yNext - u) - g u⟫_ℝ ≤ (h w).toReal at hsub
    rw [show (α 0)⁻¹ = L_eff by change (1 / L_eff)⁻¹ = L_eff; rw [one_div, inv_inv],
      inner_sub_right, neg_smul, inner_neg_right, real_inner_smul_right] at hsub
    have hexp := norm_add_sq_real (w - yNext) (yNext - u)
    rw [show (w - yNext) + (yNext - u) = w - u by abel] at hexp
    have hginner : ⟪w - yNext, g u⟫_ℝ = ⟪g u, w - u⟫_ℝ - ⟪g u, yNext - u⟫_ℝ := by
      rw [real_inner_comm, show w - yNext = (w - u) - (yNext - u) by abel, inner_sub_right]
    simp only [TauCeti.compositeObj_def, hLeff]; nlinarith [sq_nonneg ‖w - yNext‖]
  induction k with
  | zero =>
    have hmul := mul_le_mul_of_nonneg_left
      (hy_opt x₀ (z 0) hx₀ (fipgmRepaired_mem_dom (fun _ ↦ g) hh hlsc hconv hx₀ hα hseq 0).2.2)
      (hseq.cumWeight_pos 0).le
    have hquad_le := mul_le_mul_of_nonneg_right
      (show fipgmCumWeight θ Lseq 0 * (L_eff / 2) ≤ 1 / 2 by
        rw [fipgmCumWeight_zero, hLseq]; have hθ0 := hseq.2.1; field_simp [hLeff_pos.ne']; linarith)
      (sq_nonneg ‖z 0 - x₀‖)
    rw [Finset.range_one, Finset.sum_singleton]
    dsimp only [x, y] at hmul ⊢; rw [fipgmRepairedY_zero, fipgmRepairedX_zero, Finset.sum_singleton]
    linarith [show fipgmCumWeight θ Lseq 0 *
        (F x₀ + ⟪g x₀, z 0 - x₀⟫_ℝ + (L_eff / 2) * ‖z 0 - x₀‖ ^ 2 + c + (h (z 0)).toReal) =
      (θ 0 / Lseq 0) * (F x₀ + ⟪g x₀, z 0 - x₀⟫_ℝ + (h (z 0)).toReal) +
        fipgmCumWeight θ Lseq 0 * (L_eff / 2) * ‖z 0 - x₀‖ ^ 2 + c * fipgmCumWeight θ Lseq 0 by
      rw [fipgmCumWeight_zero]; ring]
  | succ k ih =>
    have hdom_k := fipgmRepaired_mem_dom (fun _ ↦ g) hh hlsc hconv hx₀ hα hseq k
    have hdom_k1 := fipgmRepaired_mem_dom (fun _ ↦ g) hh hlsc hconv hx₀ hα hseq (k + 1)
    set Ak := fipgmCumWeight θ Lseq k; set Ak1 := fipgmCumWeight θ Lseq (k + 1)
    set ak1 := θ (k + 1) / Lseq (k + 1); set τk := fipgmTau θ Lseq k
    have hAk_pos := hseq.cumWeight_pos k; have hAk1_pos := hseq.cumWeight_pos (k + 1)
    have hτ_pos := hseq.tau_pos k; have h1τ_nn : 0 ≤ 1 - τk := sub_nonneg.2 (hseq.tau_le_one k)
    have h1τ_eq := hseq.one_sub_tau_eq k; have hAk1_eq := fipgmCumWeight_succ θ Lseq k
    have hτ_eq : τk = ak1 / Ak1 := by dsimp [τk, ak1, Ak1, fipgmTau]; rw [div_div, mul_comm]
    set wk1 := (1 - τk) • y k + τk • z (k + 1)
    have hwk1_sub : wk1 - x (k + 1) = τk • (z (k + 1) - z k) := by
      dsimp only [x, wk1]; rw [fipgmRepairedX_succ]; module
    have hcomb_vec : Ak • (y k - x (k + 1)) + ak1 • (z (k + 1) - x (k + 1)) =
        Ak1 • (wk1 - x (k + 1)) := by
      have h1 : Ak1 • x (k + 1) = Ak • y k + ak1 • z k := by
        rw [show x (k + 1) = (1 - τk) • y k + τk • z k from fipgmRepairedX_succ _ _ _ _ _ _ k,
          smul_add, smul_smul, smul_smul, h1τ_eq, hτ_eq,
          mul_div_cancel₀ _ hAk1_pos.ne', mul_div_cancel₀ _ hAk1_pos.ne']
      calc Ak • (y k - x (k + 1)) + ak1 • (z (k + 1) - x (k + 1))
          = (Ak • y k + ak1 • z (k + 1)) - (Ak + ak1) • x (k + 1) := by module
        _ = Ak1 • (wk1 - x (k + 1)) := by
            rw [← hAk1_eq, h1, hwk1_sub, smul_smul, hτ_eq, mul_div_cancel₀ _ hAk1_pos.ne']; module
    have hwk1_h : Ak1 * (h wk1).toReal ≤ Ak * (h (y k)).toReal + ak1 * (h (z (k + 1))).toReal := by
      have hmul := mul_le_mul_of_nonneg_left
        ((TauCeti.convexOn_toReal hconv hh.ne_bot).2 hdom_k.2.1 hdom_k1.2.2
          h1τ_nn hτ_pos.le (sub_add_cancel 1 τk)) hAk1_pos.le
      simp only [smul_eq_mul] at hmul
      change Ak1 * (h ((1 - τk) • y k + τk • z (k + 1))).toReal ≤
        Ak1 * ((1 - τk) * (h (y k)).toReal + τk * (h (z (k + 1))).toReal) at hmul
      rw [mul_add, ← mul_assoc, ← mul_assoc, h1τ_eq, hτ_eq,
        mul_div_cancel₀ _ hAk1_pos.ne', mul_div_cancel₀ _ hAk1_pos.ne'] at hmul
      rwa [show (Ak / Ak1) • y k + (ak1 / Ak1) • z (k + 1) = wk1 by
        dsimp [wk1]; rw [h1τ_eq, hτ_eq]] at hmul
    have hopt1 := hy_opt (x (k + 1)) wk1 hdom_k1.1
      (TauCeti.convex_setOf_ne_top hconv hdom_k.2.1 hdom_k1.2.2 h1τ_nn hτ_pos.le
        (sub_add_cancel 1 τk))
    have hquad_coeff :
        Ak1 * (L_eff / 2) * ‖wk1 - x (k + 1)‖ ^ 2 ≤ (1 / 2) * ‖z (k + 1) - z k‖ ^ 2 := by
      rw [hwk1_sub, norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
      have hcond : θ (k + 1) ^ 2 / L_eff ≤ Ak1 := by simpa [hLseq, Ak1] using hseq.2.2.2.2 k
      have hcoeff : Ak1 * (L_eff / 2) * τk ^ 2 ≤ 1 / 2 := by
        rw [show τk = θ (k + 1) / (Ak1 * L_eff) by simp [τk, fipgmTau, hLseq, Ak1],
          show Ak1 * (L_eff / 2) * (θ (k + 1) / (Ak1 * L_eff)) ^ 2 =
            (θ (k + 1) ^ 2 / L_eff) / (2 * Ak1) by field_simp [hAk1_pos.ne', hLeff_pos.ne'],
          div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
      nlinarith [sq_nonneg ‖z (k + 1) - z k‖]
    have hzk_min := proximalMap_estSeq_quad_le (x₀ := x₀) hh hlsc hconv hseq
      (fun i ↦ g (x i)) x k hdom_k1.2.2
    rw [← fipgmRepairedZ_eq_proximalMap (fun _ ↦ g) h α θ Lseq x₀ k] at hzk_min
    simp only [mul_add, Finset.sum_add_distrib] at hzk_min
    have hopt1_mul := mul_le_mul_of_nonneg_left hopt1 hAk1_pos.le
    dsimp only [y]; rw [fipgmRepairedY_succ, show α (k + 1) = α 0 from rfl]
    conv_rhs => lhs; rhs; rw [Finset.sum_range_succ]
    conv_rhs => rhs; rhs; rw [Finset.sum_range_succ]
    have hFy_mul := mul_le_mul_of_nonneg_left (horacle.add_inner_le hdom_k1.1 hdom_k.2.1) hAk_pos.le
    simp only [TauCeti.compositeObj_def] at ih hFy_mul hopt1_mul ⊢
    rw [mul_add, mul_add, mul_add, mul_add, mul_add] at hopt1_mul
    simp only [mul_add, Finset.sum_add_distrib] at ih hFy_mul ⊢
    linarith [show Ak1 * ⟪g (x (k + 1)), wk1 - x (k + 1)⟫_ℝ =
        Ak * ⟪g (x (k + 1)), y k - x (k + 1)⟫_ℝ + ak1 * ⟪g (x (k + 1)), z (k + 1) - x (k + 1)⟫_ℝ by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← real_inner_smul_right,
        ← inner_add_right, hcomb_vec],
      show Ak1 * F (x (k + 1)) = Ak * F (x (k + 1)) + ak1 * F (x (k + 1)) by
        dsimp [Ak1, Ak, ak1]; rw [hAk1_eq, add_mul],
      show Ak1 * (L_eff / 2 * ‖wk1 - x (k + 1)‖ ^ 2) =
        Ak1 * (L_eff / 2) * ‖wk1 - x (k + 1)‖ ^ 2 by ring,
      show c * fipgmCumWeight θ Lseq (k + 1) = Ak1 * c by dsimp [Ak1]; ring]

/-- **Sharp Corollary 3 bound for FI-PGM** (factor `2` on the `‖x₀ - xStar‖ ^ 2` term and
`(k + 3) / 3` on the `δ` term). -/
theorem compositeObj_fipgmRepairedY_sub_le_sharp
    {ρ : ℝ} (hρ : 0 < ρ) (hxStar : h xStar ≠ ⊤) (k : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ); let θ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) / 2
    let Lseq : ℕ → ℝ := fun _ ↦ L + q * ρ
    TauCeti.compositeObj F h (fipgmRepairedY (fun _ ↦ g) h α θ Lseq x₀ k) -
        TauCeti.compositeObj F h xStar ≤
      2 * (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        (((k : ℝ) + 3) / 3) * (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  intro α θ Lseq; set L_eff : ℝ := L + q * ρ
  have hLeff_pos : 0 < L_eff := by dsimp [L_eff]; linarith [mul_nonneg horacle.q_nonneg hρ.le]
  have hα : ∀ j, 0 < α j := fun _ ↦ one_div_pos.2 hLeff_pos
  have hseq := isFipgmWeightSeq_const_nesterov hLeff_pos
  have hAk_eq := fipgmCumWeight_const_nesterov hLeff_pos k
  have hind := fipgmRepaired_estSeq_induction horacle hh hlsc hconv hx₀ hρ rfl hLeff_pos rfl hseq k
  dsimp only [α, θ, Lseq] at hind; set x := fipgmRepairedX (fun _ ↦ g) h α θ Lseq x₀
  have hz_min := add_le_add_left (Set.mem_ofPred_eq ▸
    fipgmRepairedZ_isMinOn (fun _ ↦ g) (α := α) hh hlsc hconv hseq x₀ k hxStar)
    (∑ i ∈ Finset.range (k + 1), (θ i / Lseq i) * F (x i))
  have hrearr : ∀ w : H, ((1 / 2) * ‖w - x₀‖ ^ 2 +
      ∑ i ∈ Finset.range (k + 1), (θ i / Lseq i) * (⟪g (x i), w - x i⟫_ℝ + (h w).toReal)) +
      (∑ i ∈ Finset.range (k + 1), (θ i / Lseq i) * F (x i)) = (1 / 2) * ‖w - x₀‖ ^ 2 +
      ∑ i ∈ Finset.range (k + 1),
        (θ i / Lseq i) * (F (x i) + ⟪g (x i), w - x i⟫_ℝ + (h w).toReal) := fun w ↦ by
    rw [add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hrearr, hrearr, norm_sub_rev xStar x₀] at hz_min
  have hsup : ∑ i ∈ Finset.range (k + 1),
      (θ i / Lseq i) * (F (x i) + ⟪g (x i), xStar - x i⟫_ℝ + (h xStar).toReal) ≤
      fipgmCumWeight θ Lseq k * TauCeti.compositeObj F h xStar := by
    rw [fipgmCumWeight, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlow := horacle.add_inner_le
      (fipgmRepaired_mem_dom (fun _ ↦ g) hh hlsc hconv hx₀ hα hseq i).1 hxStar
    simp only [TauCeti.compositeObj_def]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (hseq.2.2.1 i).le (hseq.2.2.2.1 i).le)
  have hsum_A : ∑ i ∈ Finset.range (k + 1), fipgmCumWeight θ Lseq i =
      (((k : ℝ) + 3) / 3) * fipgmCumWeight θ Lseq k := by
    rw [Finset.sum_congr rfl fun i _ ↦ fipgmCumWeight_const_nesterov hLeff_pos i, ← Finset.sum_div,
      sum_range_succ_mul_add_two k, hAk_eq]; field_simp [hLeff_pos.ne']
  rw [hsum_A] at hind
  set c : ℝ := (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))
  have hrhs : fipgmCumWeight θ Lseq k *
      (2 * (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        (((k : ℝ) + 3) / 3) * (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))) =
      (1 / 2) * ‖x₀ - xStar‖ ^ 2 + c * (((k : ℝ) + 3) / 3 * fipgmCumWeight θ Lseq k) := by
    have hρ_pow_ne : ρ ^ (q / (2 - q)) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    rw [hAk_eq]
    field_simp [hLeff_pos.ne', show (k : ℝ) + 1 ≠ 0 by positivity,
      show (k : ℝ) + 2 ≠ 0 by positivity]
    dsimp [L_eff, c]; field_simp [hρ_pow_ne]; ring
  exact le_of_mul_le_mul_left ((by linarith : fipgmCumWeight θ Lseq k *
    (TauCeti.compositeObj F h (fipgmRepairedY (fun _ ↦ g) h α θ Lseq x₀ k) -
      TauCeti.compositeObj F h xStar) ≤ _).trans_eq hrhs.symm) (hseq.cumWeight_pos k)

/-- **Corollary 3 (`\label{eq:cve-acc}`, line 679) for FI-PGM** for all `k : ℕ`. -/
theorem compositeObj_fipgmRepairedY_sub_le {ρ : ℝ} (hρ : 0 < ρ) (hxStar : h xStar ≠ ⊤) (k : ℕ) :
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ); let θ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) / 2
    let Lseq : ℕ → ℝ := fun _ ↦ L + q * ρ
    TauCeti.compositeObj F h (fipgmRepairedY (fun _ ↦ g) h α θ Lseq x₀ k) -
        TauCeti.compositeObj F h xStar ≤
      4 * (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        ((k : ℝ) + 3) * (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  have hbase := compositeObj_fipgmRepairedY_sub_le_sharp horacle hh hlsc hconv hx₀ hL hρ hxStar k
  dsimp only at hbase ⊢
  have hLeff_nn : 0 ≤ L + q * ρ := by linarith [mul_nonneg horacle.q_nonneg hρ.le]
  have h1 : 0 ≤ (2 - q) * δ ^ (2 / (2 - q)) :=
    mul_nonneg horacle.two_sub_q_pos.le (Real.rpow_nonneg horacle.δ_nonneg _)
  exact hbase.trans (add_le_add
    (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hLeff_nn (sq_nonneg ‖x₀ - xStar‖)])
      (by positivity))
    (div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 3 by positivity])
      (by positivity)))

/-- **Optimal-`ρ` FI-PGM convergence rate (lines 687–698).** -/
theorem compositeObj_fipgmRepairedY_sub_le_opt_rho (hδ : 0 < δ) (hx : x₀ ≠ xStar)
    (hxStar : h xStar ≠ ⊤) (k : ℕ) :
    let ρ : ℝ := ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) ^ ((2 - q) / 2) /
        (8 * ‖x₀ - xStar‖ ^ 2) ^ ((2 - q) / 2)) * δ
    let α : ℕ → ℝ := fun _ ↦ 1 / (L + q * ρ); let θ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) / 2
    let Lseq : ℕ → ℝ := fun _ ↦ L + q * ρ
    TauCeti.compositeObj F h (fipgmRepairedY (fun _ ↦ g) h α θ Lseq x₀ k) -
        TauCeti.compositeObj F h xStar ≤
      4 * L * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        8 ^ (q / 2) * ‖x₀ - xStar‖ ^ q * ((k : ℝ) + 3) /
          (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) ^ (q / 2) * δ := by
  intro ρ α θ Lseq
  have hR : 0 < ‖x₀ - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set P : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3); set B : ℝ := 8 * ‖x₀ - xStar‖ ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hbase := compositeObj_fipgmRepairedY_sub_le horacle hh hlsc hconv hx₀ hL
    (ρ := ρ) (by positivity) hxStar k
  refine hbase.trans_eq ?_
  have hk12 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≠ 0 := by positivity
  have hopt := congrArg (((k : ℝ) + 3) * ·) (opt_rho_sum_eq hP hB hδ horacle.two_sub_q_pos.ne')
  rw [mul_add, show ((k : ℝ) + 3) * (q * ρ * (B / (2 * P))) =
      4 * (q * ρ) * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by
    dsimp [B, P]; field_simp [hk12]; ring, show B ^ (q / 2) = 8 ^ (q / 2) * ‖x₀ - xStar‖ ^ q by
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_two,
      ← Real.rpow_mul hR.le]; congr 2; ring] at hopt
  rw [show 4 * (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
      ((k : ℝ) + 3) * (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) =
    4 * L * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
      (4 * (q * ρ) * ‖x₀ - xStar‖ ^ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        ((k : ℝ) + 3) * ((2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))))) by ring, hopt]
  ring

end FipgmConvergenceRates
end FipgmConvexConvergence

/-! ### Counterexample to the literal Algorithm 3 Step 6 update -/
section CounterexampleAlgo2

private lemma paperAlgo2Rat_step {k : ℕ} {a b c d : ℚ} (h : paperAlgo2Rat k = (a, b, c, d)) :
    let tau : ℚ := 2 / ((k : ℚ) + 3)
    let xNext : ℚ := tau * b + (1 - tau) * c
    let sNext : ℚ := d + (((k : ℚ) + 2) / 2) / (11 / 10) * xNext
    paperAlgo2Rat (k + 1) = (xNext, (1 / 11) * xNext, 1 - sNext, sNext) := by rw [paperAlgo2Rat, h]

private lemma fipgmState_eq_paperAlgo2Rat (x₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
    let θ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) / 2
    let st := fipgmState (fun _ ↦ id) (0 : EuclideanSpace ℝ (Fin 1) → EReal)
      (fun _ ↦ 10 / 11) θ (fun _ ↦ 11 / 10) x₀
    st k = (((paperAlgo2Rat k).1 : ℝ) • x₀, ((paperAlgo2Rat k).2.1 : ℝ) • x₀,
        ((paperAlgo2Rat k).2.2.1 : ℝ) • x₀) ∧
      (∑ i ∈ Finset.range (k + 1), (θ i / (11 / 10)) • (st i).1) =
        ((paperAlgo2Rat k).2.2.2 : ℝ) • x₀ := by
  intro θ st
  have hprox0 : ∀ (τ : ℝ≥0) (u : EuclideanSpace ℝ (Fin 1)), TauCeti.proximalMap 0 τ u = u :=
    fun τ u ↦ by
      rw [← TauCeti.proxGradStep_zero_grad 0 τ u, TauCeti.proxGradStep_zero_regularizer]; simp
  have hpgs : ∀ (u : EuclideanSpace ℝ (Fin 1)),
      TauCeti.proxGradStep id 0 (Real.toNNReal (10 / 11 : ℝ)) u = (1 / 11 : ℝ) • u := fun u ↦ by
    simp only [TauCeti.proxGradStep_zero_regularizer, Real.coe_toNNReal (10 / 11 : ℝ) (by norm_num),
      id_eq]; module
  induction k with
  | zero =>
    dsimp only [st, θ, fipgmState, fipgmAuxState, fipgmGenAuxState, paperAlgo2Rat]
    rw [Finset.range_one, Finset.sum_singleton, hpgs, hprox0]
    refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), ?_⟩ <;>
      (simp only [fipgmGenAuxState, Nat.cast_zero, id_eq]
       push_cast; norm_num; first | done | module)
  | succ k ih =>
    have htau := fipgmTau_const_nesterov (by norm_num : (0 : ℝ) < 11 / 10) k
    have hyk : (st k).2.1 = ((paperAlgo2Rat k).2.1 : ℝ) • x₀ := congrArg (fun t ↦ t.2.1) ih.1
    have hzk : (st k).2.2 = ((paperAlgo2Rat k).2.2.1 : ℝ) • x₀ := congrArg (fun t ↦ t.2.2) ih.1
    have hx1 : (st (k + 1)).1 = ((paperAlgo2Rat (k + 1)).1 : ℝ) • x₀ := by
      change fipgmTau θ (fun _ ↦ 11 / 10) k • (st k).2.1 +
          (1 - fipgmTau θ (fun _ ↦ 11 / 10) k) • (st k).2.2 = _
      rw [htau, hyk, hzk]; dsimp only [paperAlgo2Rat]; push_cast; module
    have hsum1 : (∑ i ∈ Finset.range (k + 2), (θ i / (11 / 10)) • (st i).1) =
        ((paperAlgo2Rat (k + 1)).2.2.2 : ℝ) • x₀ := by
      rw [Finset.sum_range_succ, ih.2, hx1]; dsimp only [paperAlgo2Rat, θ]; push_cast; module
    refine ⟨Prod.ext hx1 (Prod.ext ?_ ?_), hsum1⟩
    · change TauCeti.proxGradStep id 0 (Real.toNNReal (10 / 11 : ℝ)) (st (k + 1)).1 = _
      rw [hx1, hpgs]; dsimp only [paperAlgo2Rat]; push_cast; module
    · change fipgmZ (fun _ ↦ id) 0 (fun _ ↦ 10 / 11) θ (fun _ ↦ 11 / 10) x₀ (k + 1) = _
      rw [fipgmZ_eq_proximalMap, hprox0]
      change x₀ - ∑ i ∈ Finset.range (k + 2), (θ i / (11 / 10)) • (st i).1 = _
      rw [hsum1]; dsimp only [paperAlgo2Rat]; push_cast; module

/-- **Counterexample to Corollary 3 under the literal Algorithm 3 Step 6 update (`\label{algo2}`,
line 671):** on `EuclideanSpace ℝ (Fin 1)` with `F x = (1 / 2) * ‖x‖ ^ 2`, `h = 0`, `g = id`,
`L = 1`, `δ = 0`, `q = 1`, `ρ = 1 / 10`, `x₀ = single 0 1`, `xStar = 0`, and `k = 13`. -/
theorem not_compositeObj_fipgmY_sub_le_paper_algo2_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → EReal := 0
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let δ : ℝ := 0; let L : ℝ := 1; let q : ℝ := 1; let ρ : ℝ := 1 / 10
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let L_eff : ℝ := L + q * ρ; let α : ℕ → ℝ := fun _ ↦ 1 / L_eff
    let θ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) / 2; let Lseq : ℕ → ℝ := fun _ ↦ L_eff
    TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ p.2} ∧
      h x₀ ≠ ⊤ ∧ h xStar ≠ ⊤ ∧ 0 < L ∧ 0 < ρ ∧
      IsConvexInexactOracleOfDegree F {x | h x ≠ ⊤} δ L q g ∧
      ¬ (TauCeti.compositeObj F h (fipgmY (fun _ ↦ g) h α θ Lseq x₀ 13) -
          TauCeti.compositeObj F h xStar ≤
        4 * (L + q * ρ) * ‖x₀ - xStar‖ ^ 2 / ((((13 : ℕ) : ℝ) + 1) * (((13 : ℕ) : ℝ) + 2)) +
          (((13 : ℕ) : ℝ) + 3) * (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))) := by
  intro F h g δ L q ρ x₀ xStar L_eff α θ Lseq
  refine ⟨TauCeti.isProper_coe (fun _ ↦ (0 : ℝ)), lowerSemicontinuous_const,
    fun _ hp _ hu a b ha hb _ ↦ EReal.coe_nonneg.2
      (add_nonneg (mul_nonneg ha (EReal.coe_nonneg.1 hp)) (mul_nonneg hb (EReal.coe_nonneg.1 hu))),
    by simp [h], by simp [h], zero_lt_one, by norm_num [ρ],
    ⟨le_rfl, zero_le_one, zero_le_one, one_lt_two, fun y _ x _ ↦ by
      have h1 := norm_add_sq_real (x - y) y; rw [sub_add_cancel, real_inner_comm] at h1
      simp only [F, g, L, δ, q, id_eq, zero_mul, add_zero]
      exact ⟨by linarith [sq_nonneg ‖x - y‖], by linarith⟩⟩, ?_⟩
  have hLeff_eq : L_eff = 11 / 10 := by norm_num [L_eff, L, q, ρ]
  rw [show fipgmY (fun _ ↦ g) h α θ Lseq x₀ 13 = ((paperAlgo2Rat 13).2.1 : ℝ) • x₀ by
    have hst := (fipgmState_eq_paperAlgo2Rat x₀ 13).1
    simp only [g, h, α, θ, Lseq,
      show α = fun _ ↦ 10 / 11 from funext fun _ ↦ by norm_num [α, hLeff_eq],
      show Lseq = fun _ ↦ 11 / 10 from funext fun _ ↦ hLeff_eq]
    exact congrArg (fun t ↦ t.2.1) hst]
  have hgt : (1 / 4 : ℝ) < ((paperAlgo2Rat 13).2.1 : ℝ) := by
    have r0 : paperAlgo2Rat 0 = (1, 1 / 11, 6 / 11, 5 / 11) := rfl
    have r1 := paperAlgo2Rat_step r0; norm_num at r1
    have r2 := paperAlgo2Rat_step r1; norm_num at r2
    have r3 := paperAlgo2Rat_step r2; norm_num at r3
    have r4 := paperAlgo2Rat_step r3; norm_num at r4
    have r5 := paperAlgo2Rat_step r4; norm_num at r5
    have r6 := paperAlgo2Rat_step r5; norm_num at r6
    have r7 := paperAlgo2Rat_step r6; norm_num at r7
    have r8 := paperAlgo2Rat_step r7; norm_num at r8
    have r9 := paperAlgo2Rat_step r8; norm_num at r9
    have r10 := paperAlgo2Rat_step r9; norm_num at r10
    have r11 := paperAlgo2Rat_step r10; norm_num at r11
    have r12 := paperAlgo2Rat_step r11; norm_num at r12
    have r13 := paperAlgo2Rat_step r12; norm_num at r13
    have hcast : ((1 / 4 : ℚ) : ℝ) < ((paperAlgo2Rat 13).2.1 : ℝ) :=
      Rat.cast_lt.2 (by rw [r13]; norm_num)
    norm_num at hcast; exact hcast
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  simp only [TauCeti.compositeObj_zero_right, F, h, xStar, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, norm_smul,
    Real.norm_eq_abs, hx₀_norm, mul_one, sq_abs]
  dsimp only [L, q, ρ, δ]; nlinarith
end CounterexampleAlgo2
end
end Papers.arxiv_2401_10624
