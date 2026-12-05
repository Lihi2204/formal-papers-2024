module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_14934.ParabolicTarget

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Corrector Step Convergence and Predictor Ray Existence

Develops the self-concordant corrector step analysis and general predictor-ray step existence
for Nesterov's Parabolic Target-Following Methods (`arXiv:2412.14934v1`, Sections 2, 4, 5, and 6):

1. **Barrier identities and proximity bounds**: duality-gap cost forms (`barrierF_eq_cost`,
   `funcProxPsi_eq_cost`), Nesterov upper bound from `chiZero` and `proxDelta`
   (`funcProxPsi_le_nesterovOmegaStar_of_chiZero_lt`, `funcProxPsi_lt_of_proxDelta_le`), and
   two-sided normalized residual bounds (`cMinus`, `cPlus`, `residualVec_div_targetRho_bounds`).
2. **Self-concordant corrector step**: right-hand side `correctorRhs`, feasible ray domain
   `correctorDomain`, 1D standard self-concordance of `α ↦ barrierF (x + α • dx) (s + α • ds) v0 v`
   (`isSelfConcordant1DOn_barrierF_along_corrector`), boundary blowup
   (`tendsto_barrierF_atTop_corrector_boundary`), exact first/second derivatives at `0`, and
   damped Newton existence and constant potential decrease (`exists_correctorStep`).
3. **General predictor-ray step existence**: intermediate-value dichotomy on `[0, 1)` for any
   continuous affine-feasible primal-dual curve (`exists_predictorStep_on_ray`).

## Main declarations

- `barrierF_eq_cost`, `funcProxPsi_eq_cost`, `funcProxPsi_le_nesterovOmegaStar_of_chiZero_lt`,
  `funcProxPsi_lt_of_proxDelta_le`, `cMinus`, `cPlus`, `residualVec_div_targetRho_bounds`.
- `correctorRhs`, `sum_correctorRhs`, `correctorDomain`, `isOpen_correctorDomain`,
  `zero_mem_correctorDomain`, `isStrictPrimalDualFeasible_along_utd`,
  `isSelfConcordant1DOn_barrierF_along_corrector`, `tendsto_barrierF_atTop_corrector_boundary`,
  `deriv_barrierF_along_corrector_zero`, `deriv_deriv_barrierF_along_corrector_zero_pos`,
  `deriv_deriv_barrierF_along_corrector_zero_le`, `exists_correctorStep`.
- `exists_predictorStep_on_ray`.

## Source correspondence

Compiled source `arXiv:2412.14934v1` (`main.tex`):
- `\label{eq-cost}`, `\label{def-FProx}`: `barrierF_eq_cost`, `funcProxPsi_eq_cost`,
  `funcProxPsi_le_nesterovOmegaStar_of_chiZero_lt`, `funcProxPsi_lt_of_proxDelta_le`,
  `residualVec_div_targetRho_bounds`.
- `\label{met-AffinePT}` (Step b/c), `\label{met-AutoPT}` (Step b/c), `\label{met-PT2}` (Step b/c):
  `correctorRhs`, `exists_correctorStep`, `exists_predictorStep_on_ray`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_14934

open scoped Matrix

/-! ### 1. Barrier Identities and Residual Bounds from Functional Proximity -/

section BarrierBounds

variable {m n : Type*} [Fintype n]

/-- Under strict primal-dual feasibility, `barrierF` equals the duality-gap form
`-∑ i, Real.log (x i * s i - v i ^ 2) - Real.log (v0 - (c ⬝ᵥ x - b ⬝ᵥ y))`. -/
theorem barrierF_eq_cost [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ}
    {y : m → ℝ} (hfeas : IsStrictPrimalDualFeasible A b c x s y) (v0 : ℝ) (v : n → ℝ) :
    barrierF x s v0 v =
      -∑ i, Real.log (x i * s i - v i ^ 2) - Real.log (v0 - (c ⬝ᵥ x - b ⬝ᵥ y)) := by
  rw [barrierF_def, hfeas.duality_gap_eq]

/-- Under strict primal-dual feasibility, `funcProxPsi` equals the duality-gap form. -/
theorem funcProxPsi_eq_cost [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ}
    {y : m → ℝ} (hfeas : IsStrictPrimalDualFeasible A b c x s y) (v0 : ℝ) (v : n → ℝ) :
    funcProxPsi x s v0 v =
      -∑ i, Real.log (x i * s i - v i ^ 2) - Real.log (v0 - (c ⬝ᵥ x - b ⬝ᵥ y)) -
        barrierOptPhi v0 v := by
  rw [funcProxPsi_def, barrierF_eq_cost hfeas]

/-- Upper bound on the functional proximity measure in terms of `chiZero`:
`funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar (chiZero x s v0 v)` whenever all residuals are
positive and `chiZero x s v0 v < 1`. -/
theorem funcProxPsi_le_nesterovOmegaStar_of_chiZero_lt {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hchi : chiZero x s v0 v < 1) :
    funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar (chiZero x s v0 v) := by
  set ρ := targetRho v0 v
  have hρ : 0 < ρ := targetRho_pos_of_residualVec_pos hr
  let b : Option n → ℝ := fun i ↦ (residualVec x s v0 v i - ρ) / ρ
  have hb_sum : ∑ i : Option n, b i = 0 := by
    simp only [b, ← Finset.sum_div, Finset.sum_sub_distrib, sum_residualVec, Finset.sum_const,
      Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change (((Fintype.card n : ℝ) + 1) * ρ - ((Fintype.card n : ℝ) + 1) * ρ) / ρ = 0
    rw [sub_self, zero_div]
  have hb_sq : ∑ i : Option n, b i ^ 2 = chiZero x s v0 v ^ 2 := by
    rw [chiZero_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _)
      (sq_nonneg _))]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [b]; rw [div_pow]
  have hb_sq_lt : ∑ i : Option n, b i ^ 2 < 1 := by
    rw [hb_sq]
    nlinarith [chiZero_nonneg x s v0 v, hchi]
  have hbound := Conic.neg_sum_log_one_add_le_nesterovOmegaStar hb_sq_lt hb_sum
  rw [hb_sq, Real.sqrt_sq (chiZero_nonneg x s v0 v)] at hbound
  have hrew : -∑ i : Option n, Real.log (1 + b i) = funcProxPsi x s v0 v := by
    rw [funcProxPsi_eq_neg_sum_log hr]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [b]; rw [show 1 + (residualVec x s v0 v i - ρ) / ρ =
        residualVec x s v0 v i / ρ by field_simp [hρ.ne']; ring]
  exact hrew ▸ hbound

/-- For `0 < r < 1` and `β = r / (2 + r)`, `proxDelta x s v0 v ≤ β` implies
`funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar (r / 2) < Conic.nesterovOmegaStar r`. -/
theorem funcProxPsi_lt_of_proxDelta_le {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {r : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hr0 : 0 < r) (hr1 : r < 1)
    (hδ : proxDelta x s v0 v ≤ r / (2 + r)) :
    funcProxPsi x s v0 v < Conic.nesterovOmegaStar r := by
  set β := r / (2 + r)
  have hβ0 : 0 ≤ β := div_nonneg hr0.le (by linarith)
  have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : β / (1 - β) = r / 2 := by
    dsimp only [β]; have h2r : (2 + r : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hc0 : chiZero x s v0 v ≤ r / 2 :=
    (chiZero_le_of_proxDelta_le hr hβ0 hβ1 hδ).trans_eq hratio
  have hc0_lt : chiZero x s v0 v < 1 := lt_of_le_of_lt hc0 (by linarith)
  have hle := funcProxPsi_le_nesterovOmegaStar_of_chiZero_lt hr hc0_lt
  have hmono : Conic.nesterovOmegaStar (chiZero x s v0 v) < Conic.nesterovOmegaStar r :=
    Conic.strictMonoOn_nesterovOmegaStar ⟨chiZero_nonneg x s v0 v, hc0_lt⟩ ⟨hr0.le, hr1⟩
      (lt_of_le_of_lt hc0 (by linarith))
  exact lt_of_le_of_lt hle hmono

/-- Lower normalized residual factor `cMinus r = exp (-(ω_*(r) + 1))`. -/
noncomputable def cMinus (r : ℝ) : ℝ := Real.exp (-(Conic.nesterovOmegaStar r + 1))

lemma cMinus_def (r : ℝ) : cMinus r = Real.exp (-(Conic.nesterovOmegaStar r + 1)) := rfl

/-- `cMinus r` is always strictly positive. -/
theorem cMinus_pos (r : ℝ) : 0 < cMinus r := Real.exp_pos _

/-- Upper normalized residual factor `cPlus r = 2 * (ω_*(r) + log 2)`. -/
noncomputable def cPlus (r : ℝ) : ℝ := 2 * (Conic.nesterovOmegaStar r + Real.log 2)

lemma cPlus_def (r : ℝ) : cPlus r = 2 * (Conic.nesterovOmegaStar r + Real.log 2) := rfl

/-- `cPlus r` is strictly positive whenever `r < 1`. -/
theorem cPlus_pos {r : ℝ} (hr1 : r < 1) : 0 < cPlus r := by
  have hω := Conic.nesterovOmegaStar_nonneg hr1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [cPlus_def]; positivity

/-- Under `funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r`, every normalized residual
`residualVec i / targetRho v0 v` lies in `[cMinus r, cPlus r]`. -/
theorem residualVec_div_targetRho_bounds {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ} {r : ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i)
    (hpsi : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) (i : Option n) :
    cMinus r * targetRho v0 v ≤ residualVec x s v0 v i ∧
      residualVec x s v0 v i ≤ cPlus r * targetRho v0 v := by
  set ρ := targetRho v0 v
  have hρ : 0 < ρ := targetRho_pos_of_residualVec_pos hr
  let t : Option n → ℝ := fun j ↦ residualVec x s v0 v j / ρ
  have ht_pos : ∀ j, 0 < t j := fun j ↦ div_pos (hr j) hρ
  have hterm_nn : ∀ j, 0 ≤ t j - 1 - Real.log (t j) := fun j ↦
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (ht_pos j))
  have hsum_eq : ∑ j : Option n, (t j - 1 - Real.log (t j)) = funcProxPsi x s v0 v := by
    have hz : ∑ j : Option n, (t j - 1) = 0 := by
      simp only [t, Finset.sum_sub_distrib, ← Finset.sum_div, sum_residualVec, Finset.sum_const,
        Finset.card_univ, Fintype.card_option, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      change ((Fintype.card n : ℝ) + 1) * ρ / ρ - ((Fintype.card n : ℝ) + 1) = 0
      rw [mul_div_cancel_right₀ _ hρ.ne', sub_self]
    rw [funcProxPsi_eq_neg_sum_log hr, Finset.sum_sub_distrib, hz, zero_sub]
  have hi_le : t i - 1 - Real.log (t i) ≤ Conic.nesterovOmegaStar r := by
    have hs := Finset.single_le_sum (f := fun j : Option n ↦ t j - 1 - Real.log (t j))
      (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
    linarith
  have hti_pos : 0 < t i := ht_pos i
  have hlow_t : cMinus r ≤ t i := by
    have hlog_ge : -(Conic.nesterovOmegaStar r + 1) ≤ Real.log (t i) := by linarith
    calc cMinus r = Real.exp (-(Conic.nesterovOmegaStar r + 1)) := cMinus_def r
      _ ≤ Real.exp (Real.log (t i)) := Real.exp_le_exp.mpr hlog_ge
      _ = t i := Real.exp_log hti_pos
  have hup_t : t i ≤ cPlus r := by
    have hlog2 : Real.log (t i / 2) ≤ t i / 2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hti_pos (by norm_num))
    have hlog_split : Real.log (t i) = Real.log (t i / 2) + Real.log 2 := by
      rw [Real.log_div hti_pos.ne' (by norm_num)]; ring
    rw [cPlus_def]; linarith
  exact ⟨(le_div_iff₀ hρ).mp hlow_t, (div_le_iff₀ hρ).mp hup_t⟩

end BarrierBounds

/-! ### 2. Self-Concordant Corrector Step Analysis -/

section CorrectorStep

variable {m n : Type*}

/-- Corrector step right-hand side `d_c(z) i = targetRho v0 v - residualVec x s v0 v (some i)`. -/
noncomputable def correctorRhs [Fintype n] (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : n → ℝ :=
  fun i ↦ targetRho v0 v - residualVec x s v0 v (some i)

lemma correctorRhs_def [Fintype n] (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    correctorRhs x s v0 v = fun i ↦ targetRho v0 v - residualVec x s v0 v (some i) := rfl

@[simp, grind =] lemma correctorRhs_apply [Fintype n] (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ)
    (i : n) : correctorRhs x s v0 v i = targetRho v0 v - residualVec x s v0 v (some i) := rfl

/-- Sum of the `n` coordinates of `correctorRhs` equals `residualVec none - targetRho`. -/
theorem sum_correctorRhs [Fintype n] (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    ∑ i : n, correctorRhs x s v0 v i = residualVec x s v0 v none - targetRho v0 v := by
  have hsum := sum_residualVec x s v0 v
  rw [Fintype.sum_option] at hsum
  simp only [correctorRhs_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  linarith

/-- Feasible parameter domain `{α | u + α Δ ∈ int F}` along a corrector ray at fixed `(v0, v)`. -/
def correctorDomain [Fintype n] (x s dx ds : n → ℝ) (v0 : ℝ) (v : n → ℝ) : Set ℝ :=
  {α : ℝ | (∀ j, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j) ∧
    ∀ i : Option n, 0 < residualVec (x + α • dx) (s + α • ds) v0 v i}

lemma mem_correctorDomain_iff [Fintype n] {x s dx ds : n → ℝ} {v0 : ℝ} {v : n → ℝ} {α : ℝ} :
    α ∈ correctorDomain x s dx ds v0 v ↔
      (∀ j, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j) ∧
        ∀ i : Option n, 0 < residualVec (x + α • dx) (s + α • ds) v0 v i := Iff.rfl

/-- `correctorDomain` is an open subset of `ℝ`. -/
theorem isOpen_correctorDomain [Fintype n] (x s dx ds : n → ℝ) (v0 : ℝ) (v : n → ℝ) :
    IsOpen (correctorDomain x s dx ds v0 v) := by
  have h1 : IsOpen {α : ℝ | ∀ j : n, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j} := by
    rw [show {α : ℝ | ∀ j : n, 0 < (x + α • dx) j ∧ 0 < (s + α • ds) j} =
        ⋂ j : n, {α : ℝ | 0 < x j + α * dx j} ∩ {α : ℝ | 0 < s j + α * ds j} by
      ext α; simp]
    exact isOpen_iInter_of_finite fun j ↦
      (isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop))
  have h2 : IsOpen {α : ℝ | ∀ i : Option n,
      0 < residualVec (x + α • dx) (s + α • ds) v0 v i} := by
    rw [show {α : ℝ | ∀ i : Option n, 0 < residualVec (x + α • dx) (s + α • ds) v0 v i} =
        ⋂ i : Option n, {α : ℝ | 0 < residualVec (x + α • dx) (s + α • ds) v0 v i} by
      ext α; simp]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    cases i with
    | none =>
      simp only [residualVec_none, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    | some j =>
      simp only [residualVec_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
  exact h1.inter h2

/-- Zero belongs to `correctorDomain` for any `IsFeasibleTargetPair`. -/
theorem zero_mem_correctorDomain [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s : n → ℝ} {y : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (dx ds : n → ℝ) :
    (0 : ℝ) ∈ correctorDomain x s dx ds v0 v := by
  rw [mem_correctorDomain_iff]
  simp only [zero_smul, add_zero]
  exact ⟨fun j ↦ ⟨hfeas.isStrictPrimalDualFeasible.x_pos j,
    hfeas.isStrictPrimalDualFeasible.s_pos j⟩, hfeas.residualVec_pos⟩

/-- Moving along any UTD vector `(dx, ds, dy)` preserves `IsStrictPrimalDualFeasible` whenever
the shifted primal and slack coordinates stay positive. -/
theorem isStrictPrimalDualFeasible_along_utd [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {c x s d dx ds : n → ℝ} {y dy : m → ℝ}
    (hfeas : IsStrictPrimalDualFeasible A b c x s y) (hutd : IsUTD A x s d dx ds dy)
    {α : ℝ} (hx : ∀ j, 0 < (x + α • dx) j) (hs : ∀ j, 0 < (s + α • ds) j) :
    IsStrictPrimalDualFeasible A b c (x + α • dx) (s + α • ds) (y + α • dy) := by
  refine ⟨⟨?_, hx⟩, ?_, hs⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hutd.primal_eq, smul_zero, add_zero]
    exact hfeas.primal_eq
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    calc s + α • ds + (Aᵀ *ᵥ y + α • (Aᵀ *ᵥ dy))
        = (s + Aᵀ *ᵥ y) + α • (ds + Aᵀ *ᵥ dy) := by ext j; simp; ring
      _ = c := by rw [hfeas.dual_eq, hutd.dual_eq, smul_zero, add_zero]

private lemma dotProduct_along_utd_corrector [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {x s dx ds : n → ℝ} {dy : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hutd : IsUTD A x s (correctorRhs x s v0 v) dx ds dy) (α : ℝ) :
    v0 - (s + α • ds) ⬝ᵥ (x + α • dx) =
      residualVec x s v0 v none + (targetRho v0 v - residualVec x s v0 v none) * α := by
  have horth : ds ⬝ᵥ dx = 0 := hutd.dotProduct_eq_zero
  have hcross : s ⬝ᵥ dx + ds ⬝ᵥ x = residualVec x s v0 v none - targetRho v0 v := by
    calc s ⬝ᵥ dx + ds ⬝ᵥ x = ∑ j : n, (s j * dx j + x j * ds j) := by
          simp only [dotProduct, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
      _ = ∑ j : n, (x j * ds j + s j * dx j) := Finset.sum_congr rfl fun j _ ↦ add_comm _ _
      _ = ∑ j : n, correctorRhs x s v0 v j := Finset.sum_congr rfl fun j _ ↦ hutd.comp_eq j
      _ = residualVec x s v0 v none - targetRho v0 v := sum_correctorRhs x s v0 v
  have hdot : (s + α • ds) ⬝ᵥ (x + α • dx) =
      s ⬝ᵥ x + α * (s ⬝ᵥ dx + ds ⬝ᵥ x) + α ^ 2 * (ds ⬝ᵥ dx) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hdot, horth, mul_zero, add_zero, hcross, residualVec_none]; ring

/-- Along the corrector UTD ray `u + α • Δ`, `α ↦ barrierF (x + α • dx) (s + α • ds) v0 v` is
1D standard self-concordant on `correctorDomain x s dx ds v0 v`. -/
theorem isSelfConcordant1DOn_barrierF_along_corrector [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {x s dx ds : n → ℝ} {dy : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hutd : IsUTD A x s (correctorRhs x s v0 v) dx ds dy) :
    Conic.IsSelfConcordant1DOn (fun α ↦ barrierF (x + α • dx) (s + α • ds) v0 v)
      (correctorDomain x s dx ds v0 v) := by
  classical
  let D := correctorDomain x s dx ds v0 v
  have hD : IsOpen D := isOpen_correctorDomain x s dx ds v0 v
  let Fterm : n → ℝ → ℝ := fun j α ↦ -Real.log ((x j + dx j * α) * (s j + ds j * α) - v j ^ 2)
  have hFterm : ∀ j ∈ (Finset.univ : Finset n), Conic.IsSelfConcordant1DOn (Fterm j) D := by
    intro j _
    refine (Conic.isSelfConcordant1DOn_neg_log_prod_sub_sq
      (x j) (s j) (dx j) (ds j) (v j)).mono (fun α hα ↦ ?_) hD
    have h1 := (mem_correctorDomain_iff.mp hα).1 j
    have h2 := (mem_correctorDomain_iff.mp hα).2 (some j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, residualVec_some] at h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hsum : Conic.IsSelfConcordant1DOn (fun α ↦ ∑ j : n, Fterm j α) D :=
    Conic.IsSelfConcordant1DOn.sum hD hFterm
  let c₀ := residualVec x s v0 v none
  let c₁ := targetRho v0 v - residualVec x s v0 v none
  have hnone : Conic.IsSelfConcordant1DOn (fun α ↦ -Real.log (c₀ + c₁ * α - 0 * α ^ 2)) D := by
    refine (Conic.isSelfConcordant1DOn_neg_log_concave_quad (c₀ := c₀) (c₁ := c₁)
      (c₂ := 0) le_rfl).mono (fun α hα ↦ ?_) hD
    have h0 := (mem_correctorDomain_iff.mp hα).2 none
    rw [residualVec_none, dotProduct_along_utd_corrector hutd] at h0
    simpa [c₀, c₁] using h0
  have htot := hsum.add hnone
  convert htot using 1
  ext α
  rw [barrierF_def, ← Finset.sum_neg_distrib, dotProduct_along_utd_corrector hutd]
  simp only [Fterm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₀, c₁, zero_mul, sub_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun u ↦ -Real.log u) (by ring)

private lemma neg_sum_log_tendsto_atTop_of_boundary {n : Type*} [Fintype n]
    {xCurve sCurve : ℝ → n → ℝ} {rFun : Option n → ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hx_cont : Continuous xCurve) (hs_cont : Continuous sCurve)
    (hr_cont : ∀ i : Option n, Continuous (rFun i))
    (hr_some : ∀ α j, rFun (some j) α ≤ xCurve α j * sCurve α j)
    (hx_pos : ∀ α ∈ Set.Ico 0 t₀, ∀ j, 0 < xCurve α j)
    (hs_pos : ∀ α ∈ Set.Ico 0 t₀, ∀ j, 0 < sCurve α j)
    (hr_pos : ∀ α ∈ Set.Ico 0 t₀, ∀ i, 0 < rFun i α)
    (hfail : ¬ ((∀ j, 0 < xCurve t₀ j ∧ 0 < sCurve t₀ j) ∧ ∀ i, 0 < rFun i t₀)) :
    Filter.Tendsto (fun α ↦ -∑ i : Option n, Real.log (rFun i α))
      (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop := by
  classical
  have hr_nonneg_at : ∀ i : Option n, 0 ≤ rFun i t₀ := fun i ↦
    ge_of_tendsto ((hr_cont i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀) fun α hα ↦ (hr_pos α hα i).le)
  have hx_nonneg_at : ∀ j : n, 0 ≤ xCurve t₀ j := fun j ↦
    ge_of_tendsto (((continuous_apply j).comp hx_cont).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀) fun α hα ↦ (hx_pos α hα j).le)
  have hs_nonneg_at : ∀ j : n, 0 ≤ sCurve t₀ j := fun j ↦
    ge_of_tendsto (((continuous_apply j).comp hs_cont).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀) fun α hα ↦ (hs_pos α hα j).le)
  have hexists_zero : ∃ i₀ : Option n, rFun i₀ t₀ = 0 := by
    by_contra hno
    push Not at hno
    have hr_pos_at : ∀ i : Option n, 0 < rFun i t₀ := fun i ↦
      lt_of_le_of_ne (hr_nonneg_at i) (Ne.symm (hno i))
    have hx_pos_at : ∀ j : n, 0 < xCurve t₀ j := fun j ↦ by
      refine lt_of_le_of_ne (hx_nonneg_at j) fun h0 ↦ ?_
      have hbad := hr_pos_at (some j)
      have hle := hr_some t₀ j
      rw [← h0, zero_mul] at hle
      linarith
    have hs_pos_at : ∀ j : n, 0 < sCurve t₀ j := fun j ↦ by
      refine lt_of_le_of_ne (hs_nonneg_at j) fun h0 ↦ ?_
      have hbad := hr_pos_at (some j)
      have hle := hr_some t₀ j
      rw [← h0, mul_zero] at hle
      linarith
    exact hfail ⟨fun j ↦ ⟨hx_pos_at j, hs_pos_at j⟩, hr_pos_at⟩
  obtain ⟨i₀, hi₀⟩ := hexists_zero
  have hterm_tendsto : Filter.Tendsto (fun α ↦ -Real.log (rFun i₀ α))
      (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop := by
    have ht_nhds : Filter.Tendsto (rFun i₀)
        (nhdsWithin t₀ (Set.Iio t₀)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((hr_cont i₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
            (by rw [hi₀]),
          by filter_upwards [Ico_mem_nhdsLT ht₀] with α hα; exact hr_pos α hα i₀⟩
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht_nhds)
  have hother_bdd : ∀ i : Option n, ∃ M : ℝ, 0 < M ∧ ∀ α ∈ Set.Ico 0 t₀, rFun i α ≤ M :=
    fun i ↦ by
      obtain ⟨y, _, hy_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht₀.le⟩
        (hr_cont i).continuousOn
      refine ⟨max (rFun i y) 1, by positivity, fun α hα ↦ ?_⟩
      exact (hy_max ⟨hα.1, hα.2.le⟩).trans (le_max_left _ _)
  choose M hM_pos hM_le using hother_bdd
  let C : ℝ := ∑ i ∈ Finset.univ.erase i₀, -Real.log (M i)
  have hrew : (fun α ↦ -∑ i : Option n, Real.log (rFun i α)) =
      fun α ↦ -Real.log (rFun i₀ α) + ∑ i ∈ Finset.univ.erase i₀, -Real.log (rFun i α) := by
    ext α
    rw [← Finset.sum_neg_distrib, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  rw [hrew, Filter.tendsto_atTop]
  intro B
  have h1 := Filter.tendsto_atTop.mp hterm_tendsto (B - C)
  filter_upwards [h1, Ico_mem_nhdsLT ht₀] with α hα1 hα_mem
  have hsum_ge : C ≤ ∑ i ∈ Finset.univ.erase i₀, -Real.log (rFun i α) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact neg_le_neg (Real.log_le_log (hr_pos α hα_mem i) (hM_le i α hα_mem))
  linarith

/-- At any right boundary point `t₀ > 0` of `correctorDomain`, the corrector barrier blows up to
`+∞` from the left. -/
theorem tendsto_barrierF_atTop_corrector_boundary [Fintype n]
    {x s dx ds : n → ℝ} {v0 : ℝ} {v : n → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hIco : Set.Ico 0 t₀ ⊆ correctorDomain x s dx ds v0 v)
    (ht₀_not : t₀ ∉ correctorDomain x s dx ds v0 v) :
    Filter.Tendsto (fun α ↦ barrierF (x + α • dx) (s + α • ds) v0 v)
      (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop := by
  let rFun : Option n → ℝ → ℝ := fun i α ↦ residualVec (x + α • dx) (s + α • ds) v0 v i
  have hrew : (fun α ↦ barrierF (x + α • dx) (s + α • ds) v0 v) =
      fun α ↦ -∑ i : Option n, Real.log (rFun i α) := by
    ext α
    rw [barrierF_def, Fintype.sum_option]
    dsimp only [rFun, residualVec_none, residualVec_some]
    ring
  rw [hrew]
  refine neg_sum_log_tendsto_atTop_of_boundary ht₀
    (by fun_prop) (by fun_prop) (fun i ↦ ?_) (fun α j ↦ ?_)
    (fun α hα j ↦ ((hIco hα).1 j).1) (fun α hα j ↦ ((hIco hα).1 j).2)
    (fun α hα i ↦ (hIco hα).2 i) ht₀_not
  · cases i with
    | none =>
      simp only [rFun, residualVec_none, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    | some j =>
      simp only [rFun, residualVec_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
  · simp only [rFun, residualVec_some]; linarith [sq_nonneg (v j)]

private lemma barrierF_deriv_formula_at_zero [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (correctorRhs x s v0 v) dx ds dy) :
    deriv (fun α : ℝ ↦ barrierF (x + α • dx) (s + α • ds) v0 v) (0 : ℝ) =
        -(chiOne x s v0 v) ^ 2 ∧
      deriv (deriv (fun α : ℝ ↦ barrierF (x + α • dx) (s + α • ds) v0 v)) (0 : ℝ) =
        chiTwo x s v0 v ^ 2 - ∑ j : n, 2 * (dx j * ds j) / residualVec x s v0 v (some j) ∧
      deriv (deriv (fun α : ℝ ↦ barrierF (x + α • dx) (s + α • ds) v0 v)) (0 : ℝ) =
        (residualVec x s v0 v none - targetRho v0 v) ^ 2 / residualVec x s v0 v none ^ 2 +
          ∑ j : n, ((1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
            (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2) /
            (1 - v j ^ 2 / (x j * s j)) ^ 2 := by
  set r := residualVec x s v0 v
  set ρ := targetRho v0 v
  have hr : ∀ i : Option n, 0 < r i := hfeas.residualVec_pos
  have hρ : 0 < ρ := targetRho_pos_of_residualVec_pos hr
  have hx : ∀ j, 0 < x j := hfeas.isStrictPrimalDualFeasible.x_pos
  have hs : ∀ j, 0 < s j := hfeas.isStrictPrimalDualFeasible.s_pos
  let D := correctorDomain x s dx ds v0 v
  have hD : IsOpen D := isOpen_correctorDomain x s dx ds v0 v
  have h0D : (0 : ℝ) ∈ D := zero_mem_correctorDomain hfeas dx ds
  let q : n → ℝ → ℝ := fun j α ↦ (x j + dx j * α) * (s j + ds j * α) - v j ^ 2
  let q' : n → ℝ → ℝ := fun j α ↦ dx j * (s j + ds j * α) + ds j * (x j + dx j * α)
  let q'' : n → ℝ := fun j ↦ 2 * (dx j * ds j)
  let l : ℝ → ℝ := fun α ↦ r none + (ρ - r none) * α
  let l' : ℝ := ρ - r none
  have hq_deriv : ∀ j (α : ℝ), HasDerivAt (q j) (q' j α) α := fun j α ↦ by
    have hx_d : HasDerivAt (fun t : ℝ ↦ x j + dx j * t) (dx j) α := by
      simpa using (hasDerivAt_const α (x j)).fun_add ((hasDerivAt_id α).const_mul (dx j))
    have hs_d : HasDerivAt (fun t : ℝ ↦ s j + ds j * t) (ds j) α := by
      simpa using (hasDerivAt_const α (s j)).fun_add ((hasDerivAt_id α).const_mul (ds j))
    convert (hx_d.fun_mul hs_d).fun_sub (hasDerivAt_const α (v j ^ 2)) using 1
    dsimp only [q']; ring
  have hq'_deriv : ∀ j (α : ℝ), HasDerivAt (q' j) (q'' j) α := fun j α ↦ by
    have hs_d : HasDerivAt (fun t : ℝ ↦ dx j * (s j + ds j * t)) (dx j * ds j) α := by
      have h := (hasDerivAt_const α (s j)).fun_add ((hasDerivAt_id α).const_mul (ds j))
      simpa using h.const_mul (dx j)
    have hx_d : HasDerivAt (fun t : ℝ ↦ ds j * (x j + dx j * t)) (ds j * dx j) α := by
      have h := (hasDerivAt_const α (x j)).fun_add ((hasDerivAt_id α).const_mul (dx j))
      simpa using h.const_mul (ds j)
    convert hs_d.fun_add hx_d using 1
    dsimp only [q'']; ring
  have hl_deriv : ∀ α : ℝ, HasDerivAt l l' α := fun α ↦ by
    simpa [l, l'] using (hasDerivAt_const α (r none)).fun_add ((hasDerivAt_id α).const_mul l')
  let g₁ : ℝ → ℝ := fun α ↦ (∑ j : n, -(q' j α) / q j α) - l' / l α
  let g₂ : ℝ → ℝ := fun α ↦
    (∑ j : n, (q' j α ^ 2 - q'' j * q j α) / q j α ^ 2) + l' ^ 2 / l α ^ 2
  have hq_pos : ∀ α ∈ D, ∀ j, 0 < q j α := fun α hα j ↦ by
    have h := (mem_correctorDomain_iff.mp hα).2 (some j)
    simp only [residualVec_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa [q, mul_comm (dx j) α, mul_comm (ds j) α] using h
  have hl_pos : ∀ α ∈ D, 0 < l α := fun α hα ↦ by
    have h := (mem_correctorDomain_iff.mp hα).2 none
    rw [residualVec_none, dotProduct_along_utd_corrector hutd] at h
    exact h
  have hderiv1 : ∀ α ∈ D,
      HasDerivAt (fun t : ℝ ↦ barrierF (x + t • dx) (s + t • ds) v0 v) (g₁ α) α := by
    intro α hα
    have hsum_fn : (fun t : ℝ ↦ ∑ j : n, Real.log (q j t)) =
        ∑ j : n, fun t : ℝ ↦ Real.log (q j t) := by ext t; simp
    have hsum0 : HasDerivAt (fun t : ℝ ↦ ∑ j : n, Real.log (q j t))
        (∑ j : n, q' j α / q j α) α := by
      rw [hsum_fn]
      exact HasDerivAt.sum fun j _ ↦ (hq_deriv j α).log (hq_pos α hα j).ne'
    have hsum : HasDerivAt (fun t : ℝ ↦ -∑ j : n, Real.log (q j t))
        (∑ j : n, -(q' j α) / q j α) α := by
      convert hsum0.fun_neg using 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hnone : HasDerivAt (fun t : ℝ ↦ -Real.log (l t)) (-(l' / l α)) α :=
      ((hl_deriv α).log (hl_pos α hα).ne').fun_neg
    have hfun : (fun t : ℝ ↦ barrierF (x + t • dx) (s + t • ds) v0 v) =
        fun t : ℝ ↦ (-∑ j : n, Real.log (q j t)) + (-Real.log (l t)) := by
      ext t
      rw [barrierF_def, dotProduct_along_utd_corrector hutd]
      dsimp only [r, ρ, q, l]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlog_eq : ∑ j : n, Real.log ((x j + t * dx j) * (s j + t * ds j) - v j ^ 2) =
          ∑ j : n, Real.log ((x j + dx j * t) * (s j + ds j * t) - v j ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ congrArg Real.log (by ring)
      rw [hlog_eq]; ring
    rw [hfun]
    convert hsum.fun_add hnone using 1
  have hderiv2 : ∀ α ∈ D, HasDerivAt g₁ (g₂ α) α := by
    intro α hα
    have hsum_fn : (fun t : ℝ ↦ ∑ j : n, -(q' j t) / q j t) =
        ∑ j : n, fun t : ℝ ↦ -(q' j t) / q j t := by ext t; simp
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : n, -(q' j t) / q j t)
        (∑ j : n, (q' j α ^ 2 - q'' j * q j α) / q j α ^ 2) α := by
      rw [hsum_fn]
      refine HasDerivAt.sum fun j _ ↦ ?_
      have hne := (hq_pos α hα j).ne'
      convert ((hq'_deriv j α).fun_neg.fun_div (hq_deriv j α) hne) using 1
      field_simp [hne]; ring
    have hnone : HasDerivAt (fun t : ℝ ↦ l' / l t) (-(l' ^ 2 / l α ^ 2)) α := by
      have hne := (hl_pos α hα).ne'
      convert ((hasDerivAt_const α l').fun_div (hl_deriv α) hne) using 1
      field_simp [hne]; ring
    convert hsum.fun_sub hnone using 1
    dsimp only [g₂]; ring
  have hg1_ev :
      deriv (fun t : ℝ ↦ barrierF (x + t • dx) (s + t • ds) v0 v) =ᶠ[nhds (0 : ℝ)] g₁ := by
    filter_upwards [hD.mem_nhds h0D] with α hα
    exact (hderiv1 α hα).deriv
  have hq0 : ∀ j, q j 0 = r (some j) := fun j ↦ by simp [q, r]
  have hq'0 : ∀ j, q' j 0 = ρ - r (some j) := fun j ↦ by
    have hc := hutd.comp_eq j
    rw [correctorRhs_apply] at hc
    simp only [q', mul_zero, add_zero]
    linarith
  have hl0 : l 0 = r none := by simp [l]
  have hd1_val : deriv (fun t : ℝ ↦ barrierF (x + t • dx) (s + t • ds) v0 v) (0 : ℝ) =
      -(chiOne x s v0 v) ^ 2 := by
    rw [(hderiv1 (0 : ℝ) h0D).deriv]
    have hsum0 : ∑ i : Option n, (r i - ρ) / ρ = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_residualVec, Finset.sum_const,
        Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      change (((Fintype.card n : ℝ) + 1) * ρ - ((Fintype.card n : ℝ) + 1) * ρ) / ρ = 0
      rw [sub_self, zero_div]
    have hchi1_sq : chiOne x s v0 v ^ 2 = ∑ i : Option n, (r i - ρ) ^ 2 / (r i * ρ) := by
      rw [chiOne_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
        div_nonneg (sq_nonneg _) (mul_pos (hr i) hρ).le)]
    rw [hchi1_sq]
    dsimp only [g₁, l']
    simp_rw [hq0, hq'0, hl0]
    have hterm : ∀ i : Option n, (r i - ρ) / r i - (r i - ρ) / ρ =
        -((r i - ρ) ^ 2 / (r i * ρ)) := fun i ↦ by
      field_simp [(hr i).ne', hρ.ne']; ring
    have hg1_eq : (∑ j : n, -(ρ - r (some j)) / r (some j)) - (ρ - r none) / r none =
        ∑ i : Option n, (r i - ρ) / r i := by
      have h1 : -((ρ - r none) / r none) = (r none - ρ) / r none := by ring
      have h2 : ∑ j : n, -(ρ - r (some j)) / r (some j) =
          ∑ j : n, (r (some j) - ρ) / r (some j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Fintype.sum_option, add_comm, sub_eq_add_neg, h1, h2]
    calc (∑ j : n, -(ρ - r (some j)) / r (some j)) - (ρ - r none) / r none
        = ∑ i : Option n, (r i - ρ) / r i := hg1_eq
      _ = ∑ i : Option n, ((r i - ρ) / r i - (r i - ρ) / ρ) := by
            rw [Finset.sum_sub_distrib, hsum0, sub_zero]
      _ = -(∑ i : Option n, (r i - ρ) ^ 2 / (r i * ρ)) := by
            simp_rw [hterm, Finset.sum_neg_distrib]
  have hd2_eq : deriv (deriv (fun t : ℝ ↦ barrierF (x + t • dx) (s + t • ds) v0 v)) (0 : ℝ) =
      g₂ (0 : ℝ) := by
    rw [hg1_ev.deriv_eq, (hderiv2 (0 : ℝ) h0D).deriv]
  have hg2_val1 : g₂ (0 : ℝ) =
      chiTwo x s v0 v ^ 2 - ∑ j : n, 2 * (dx j * ds j) / r (some j) := by
    have hchi2_sq : chiTwo x s v0 v ^ 2 = ∑ i : Option n, (r i - ρ) ^ 2 / r i ^ 2 := by
      rw [chiTwo_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦
        div_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp only [g₂, l', q'']
    simp_rw [hq0, hq'0, hl0]
    have hsplit : ∀ j : n,
        ((ρ - r (some j)) ^ 2 - 2 * (dx j * ds j) * r (some j)) / r (some j) ^ 2 =
          (r (some j) - ρ) ^ 2 / r (some j) ^ 2 - 2 * (dx j * ds j) / r (some j) := fun j ↦ by
      have hj := (hr (some j)).ne'; field_simp [hj]; ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hsplit j), Finset.sum_sub_distrib, hchi2_sq,
      Fintype.sum_option]
    ring
  have hg2_val2 : g₂ (0 : ℝ) =
      (r none - ρ) ^ 2 / r none ^ 2 +
        ∑ j : n, ((1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
          (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2) /
          (1 - v j ^ 2 / (x j * s j)) ^ 2 := by
    dsimp only [g₂, l', q'']
    simp_rw [hq0, hl0]
    rw [add_comm]
    congr 1
    · exact congrArg (· / r none ^ 2) (by ring)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxj : x j ≠ 0 := (hx j).ne'
      have hsj : s j ≠ 0 := (hs j).ne'
      have hrj : r (some j) = x j * s j * (1 - v j ^ 2 / (x j * s j)) := by
        simp only [r, residualVec_some]; field_simp [hxj, hsj]
      have hrj_pos : 0 < r (some j) := hr (some j)
      have h1q : 1 - v j ^ 2 / (x j * s j) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hrj; exact hrj_pos.ne' hrj
      have hq'j : q' j 0 = x j * s j * (dx j / x j + ds j / s j) := by
        simp only [q', mul_zero, add_zero]; field_simp [hxj, hsj]
      rw [hrj, hq'j]
      field_simp [hxj, hsj, h1q]; ring
  exact ⟨hd1_val, hd2_eq.trans hg2_val1, hd2_eq.trans hg2_val2⟩

/-- Exact first derivative of `α ↦ barrierF (x + α • dx) (s + α • ds) v0 v` at `α = 0`:
equals `-(chiOne x s v0 v) ^ 2`. -/
theorem deriv_barrierF_along_corrector_zero [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (correctorRhs x s v0 v) dx ds dy) :
    deriv (fun α : ℝ ↦ barrierF (x + α • dx) (s + α • ds) v0 v) (0 : ℝ) =
      -(chiOne x s v0 v) ^ 2 :=
  (barrierF_deriv_formula_at_zero hfeas hutd).1

/-- Strict positivity of the second derivative of `α ↦ barrierF (x + α • dx) (s + α • ds) v0 v`
at `α = 0` whenever `0 < proxDelta x s v0 v`. -/
theorem deriv_deriv_barrierF_along_corrector_zero_pos [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (correctorRhs x s v0 v) dx ds dy)
    (hδ : 0 < proxDelta x s v0 v) :
    0 < deriv (deriv (fun α : ℝ ↦ barrierF (x + α • dx) (s + α • ds) v0 v)) (0 : ℝ) := by
  have hform := barrierF_deriv_formula_at_zero hfeas hutd
  rw [hform.2.2]
  have hr : ∀ i : Option n, 0 < residualVec x s v0 v i := hfeas.residualVec_pos
  have hx : ∀ j, 0 < x j := hfeas.isStrictPrimalDualFeasible.x_pos
  have hs : ∀ j, 0 < s j := hfeas.isStrictPrimalDualFeasible.s_pos
  have hq : ∀ j, 0 ≤ v j ^ 2 / (x j * s j) ∧ v j ^ 2 / (x j * s j) < 1 := fun j ↦
    ⟨div_nonneg (sq_nonneg _) (mul_pos (hx j) (hs j)).le,
      (div_lt_one (mul_pos (hx j) (hs j))).mpr (hfeas.sq_lt_mul j)⟩
  have hterm_nn : ∀ j : n, 0 ≤
      ((1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
        (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2) /
        (1 - v j ^ 2 / (x j * s j)) ^ 2 := fun j ↦ by
    have h1q : 0 < 1 - v j ^ 2 / (x j * s j) := sub_pos.mpr (hq j).2
    have hq0 : 0 ≤ v j ^ 2 / (x j * s j) := (hq j).1
    positivity
  have hnn : 0 ≤ (residualVec x s v0 v none - targetRho v0 v) ^ 2 /
        residualVec x s v0 v none ^ 2 +
      ∑ j : n, ((1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
        (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2) /
        (1 - v j ^ 2 / (x j * s j)) ^ 2 :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have h0_sum : (residualVec x s v0 v none - targetRho v0 v) ^ 2 /
        residualVec x s v0 v none ^ 2 = 0 ∧
      ∑ j : n, ((1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
        (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2) /
        (1 - v j ^ 2 / (x j * s j)) ^ 2 = 0 := by
    have h1 : 0 ≤ (residualVec x s v0 v none - targetRho v0 v) ^ 2 /
        residualVec x s v0 v none ^ 2 := by positivity
    have h2 : 0 ≤ ∑ j : n, ((1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
        (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2) /
        (1 - v j ^ 2 / (x j * s j)) ^ 2 := Finset.sum_nonneg fun j _ ↦ hterm_nn j
    exact ⟨by linarith, by linarith⟩
  have hnone_eq : residualVec x s v0 v none = targetRho v0 v :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0_sum.1).resolve_right
      (pow_ne_zero 2 (hr none).ne')))
  have hj_eq : ∀ j : n, residualVec x s v0 v (some j) = targetRho v0 v := fun j ↦ by
    have htj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp
      h0_sum.2 j (Finset.mem_univ j)
    have h1q : 0 < 1 - v j ^ 2 / (x j * s j) := sub_pos.mpr (hq j).2
    have hnum : (1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) +
        (v j ^ 2 / (x j * s j)) * (dx j / x j + ds j / s j) ^ 2 = 0 :=
      (div_eq_zero_iff.mp htj).resolve_right (pow_ne_zero 2 h1q.ne')
    have hq0 : 0 ≤ v j ^ 2 / (x j * s j) := (hq j).1
    have hprod_z : (1 - v j ^ 2 / (x j * s j)) * ((dx j / x j) ^ 2 + (ds j / s j) ^ 2) = 0 := by
      nlinarith [sq_nonneg (dx j / x j + ds j / s j)]
    have hsq_z : (dx j / x j) ^ 2 + (ds j / s j) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod_z).resolve_left h1q.ne'
    have hdx0 : dx j = 0 := div_eq_zero_iff.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (dx j / x j), sq_nonneg (ds j / s j)])) |>.resolve_right (hx j).ne'
    have hds0 : ds j = 0 := div_eq_zero_iff.mp (sq_eq_zero_iff.mp
      (by linarith [sq_nonneg (dx j / x j), sq_nonneg (ds j / s j)])) |>.resolve_right (hs j).ne'
    have hc := hutd.comp_eq j
    rw [hdx0, hds0, mul_zero, mul_zero, add_zero, correctorRhs_apply] at hc
    linarith
  have hall : ∀ i : Option n, residualVec x s v0 v i = targetRho v0 v := fun i ↦ by
    cases i with | none => exact hnone_eq | some j => exact hj_eq j
  have hchi1 : chiOne x s v0 v = 0 := by rw [chiOne_def]; simp [hall]
  rw [proxDelta_def, hchi1] at hδ; norm_num at hδ

/-- Upper bound on the second derivative of the corrector barrier at `α = 0` under
`funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r` (`r < 1`):
`f'' 0 ≤ (1 + cPlus r / cMinus r) * chiTwo x s v0 v ^ 2`. -/
theorem deriv_deriv_barrierF_along_corrector_zero_le [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ}
    {r : ℝ} (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (correctorRhs x s v0 v) dx ds dy)
    (hr1 : r < 1) (hpsi : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) :
    deriv (deriv (fun α : ℝ ↦ barrierF (x + α • dx) (s + α • ds) v0 v)) (0 : ℝ) ≤
      (1 + cPlus r / cMinus r) * chiTwo x s v0 v ^ 2 := by
  set ρ := targetRho v0 v
  have hr : ∀ i : Option n, 0 < residualVec x s v0 v i := hfeas.residualVec_pos
  have hρ : 0 < ρ := targetRho_pos_of_residualVec_pos hr
  have hcM : 0 < cMinus r := cMinus_pos r
  have hcP : 0 < cPlus r := cPlus_pos hr1
  have hbounds := residualVec_div_targetRho_bounds hr hpsi
  have henergy : ∑ j : n, 2 * |dx j * ds j| ≤
      ∑ j : n, (residualVec x s v0 v (some j) - ρ) ^ 2 / residualVec x s v0 v (some j) := by
    calc ∑ j : n, 2 * |dx j * ds j|
        = 2 * ∑ j : n, |dx j * ds j| := (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : n, (s j / x j) * dx j ^ 2 + ∑ j : n, (x j / s j) * ds j ^ 2 :=
          two_mul_sum_abs_mul_le_energy fun j ↦
            ⟨hfeas.isStrictPrimalDualFeasible.x_pos j, hfeas.isStrictPrimalDualFeasible.s_pos j⟩
      _ = ∑ j : n, correctorRhs x s v0 v j ^ 2 / (x j * s j) := hutd.energy_eq fun j ↦
          ⟨(hfeas.isStrictPrimalDualFeasible.x_pos j).ne',
           (hfeas.isStrictPrimalDualFeasible.s_pos j).ne'⟩
      _ ≤ ∑ j : n, (residualVec x s v0 v (some j) - ρ) ^ 2 / residualVec x s v0 v (some j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [correctorRhs_apply, show (ρ - residualVec x s v0 v (some j)) ^ 2 =
            (residualVec x s v0 v (some j) - ρ) ^ 2 by ring]
          refine div_le_div_of_nonneg_left (sq_nonneg _) (hr (some j)) ?_
          rw [residualVec_some]; linarith [sq_nonneg (v j)]
  have hneg_cross : -(∑ j : n, 2 * (dx j * ds j) / residualVec x s v0 v (some j)) ≤
      (cPlus r / cMinus r) * chiTwo x s v0 v ^ 2 := by
    calc -(∑ j : n, 2 * (dx j * ds j) / residualVec x s v0 v (some j))
        = ∑ j : n, -(2 * (dx j * ds j) / residualVec x s v0 v (some j)) :=
          by rw [← Finset.sum_neg_distrib]
      _ ≤ ∑ j : n, (2 * |dx j * ds j|) / residualVec x s v0 v (some j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (dx j * ds j)])
            (hr (some j)).le
      _ ≤ ∑ j : n, (2 * |dx j * ds j|) / (cMinus r * ρ) := by
          refine Finset.sum_le_sum fun j _ ↦
            div_le_div_of_nonneg_left (by positivity) (mul_pos hcM hρ) (hbounds (some j)).1
      _ = (∑ j : n, 2 * |dx j * ds j|) / (cMinus r * ρ) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ j : n, (residualVec x s v0 v (some j) - ρ) ^ 2 / residualVec x s v0 v (some j)) /
            (cMinus r * ρ) := div_le_div_of_nonneg_right henergy (mul_pos hcM hρ).le
      _ ≤ (∑ j : n, (cPlus r * ρ) * ((residualVec x s v0 v (some j) - ρ) ^ 2 /
            residualVec x s v0 v (some j) ^ 2)) / (cMinus r * ρ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (mul_pos hcM hρ).le
          have hrj : 0 < residualVec x s v0 v (some j) := hr (some j)
          have hrj_ne : residualVec x s v0 v (some j) ≠ 0 := hrj.ne'
          calc (residualVec x s v0 v (some j) - ρ) ^ 2 / residualVec x s v0 v (some j)
              = residualVec x s v0 v (some j) *
                  ((residualVec x s v0 v (some j) - ρ) ^ 2 /
                    residualVec x s v0 v (some j) ^ 2) := by field_simp [hrj_ne]
            _ ≤ (cPlus r * ρ) * ((residualVec x s v0 v (some j) - ρ) ^ 2 /
                  residualVec x s v0 v (some j) ^ 2) :=
                mul_le_mul_of_nonneg_right (hbounds (some j)).2 (by positivity)
      _ = (cPlus r / cMinus r) * ∑ j : n,
            (residualVec x s v0 v (some j) - ρ) ^ 2 / residualVec x s v0 v (some j) ^ 2 := by
          rw [← Finset.mul_sum]; field_simp [hcM.ne', hρ.ne']
      _ ≤ (cPlus r / cMinus r) * chiTwo x s v0 v ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hcP.le hcM.le)
          rw [chiTwo_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _)
            (sq_nonneg _)), Fintype.sum_option]
          linarith [div_nonneg (sq_nonneg (residualVec x s v0 v none - ρ))
            (sq_nonneg (residualVec x s v0 v none))]
  rw [(barrierF_deriv_formula_at_zero hfeas hutd).2.1]
  linarith

/-- Existence and constant potential decrease of a damped-Newton corrector step whenever
`β < proxDelta x s v0 v` (`0 < β`) and `funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r`:
returns `(α, dx, ds, dy)` with `α > 0`, `IsFeasibleTargetPair` preserved, and
`Ψ(u + α Δ, w) ≤ Ψ(u, w) - ω(β / √(1 + cPlus r / cMinus r))`. -/
theorem exists_correctorStep [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s : n → ℝ} {y : m → ℝ} {v0 : ℝ} {v : n → ℝ} {r β : ℝ}
    (hA : A.HasFullRowRank) (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hr1 : r < 1) (hpsi : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r)
    (hβ0 : 0 < β) (hδ : β < proxDelta x s v0 v) :
    ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
      0 < α ∧ IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧
      IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) v0 v ∧
      funcProxPsi (x + α • dx) (s + α • ds) v0 v ≤
        funcProxPsi x s v0 v - Conic.nesterovOmega (β / Real.sqrt (1 + cPlus r / cMinus r)) := by
  obtain ⟨⟨dx, ds, dy⟩, hutd, _⟩ := existsUnique_isUTD hA
    (fun j ↦ ⟨hfeas.isStrictPrimalDualFeasible.x_pos j,
      hfeas.isStrictPrimalDualFeasible.s_pos j⟩) (correctorRhs x s v0 v)
  let f : ℝ → ℝ := fun α ↦ barrierF (x + α • dx) (s + α • ds) v0 v
  have hf_sc := isSelfConcordant1DOn_barrierF_along_corrector hutd
  have h0D : (0 : ℝ) ∈ correctorDomain x s dx ds v0 v := zero_mem_correctorDomain hfeas dx ds
  have hδ_pos : 0 < proxDelta x s v0 v := hβ0.trans hδ
  have hf''0 : 0 < deriv (deriv f) (0 : ℝ) :=
    deriv_deriv_barrierF_along_corrector_zero_pos hfeas hutd hδ_pos
  have hc1_pos : 0 < chiOne x s v0 v := by
    by_contra hle; push Not at hle
    have hc1_0 : chiOne x s v0 v = 0 := le_antisymm hle (chiOne_nonneg x s v0 v)
    rw [proxDelta_def, hc1_0] at hδ_pos; norm_num at hδ_pos
  have hc2_pos : 0 < chiTwo x s v0 v := by
    by_contra hle; push Not at hle
    have hc2_0 : chiTwo x s v0 v = 0 := le_antisymm hle (chiTwo_nonneg x s v0 v)
    rw [proxDelta_def, hc2_0, div_zero] at hδ_pos; exact lt_irrefl 0 hδ_pos
  have hf'0 : deriv f (0 : ℝ) < 0 := by
    rw [deriv_barrierF_along_corrector_zero hfeas hutd]
    exact neg_lt_zero.mpr (sq_pos_of_pos hc1_pos)
  have hdn := hf_sc.Icc_subset_and_dampedNewton_decrease_of_boundary_atTop h0D hf''0 hf'0
    (fun t₀ ht₀ hIco ht₀_not ↦ tendsto_barrierF_atTop_corrector_boundary ht₀.1 hIco ht₀_not)
  set α := (-deriv f 0) / ((1 + (-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) * deriv (deriv f) 0)
  have hα_pos : 0 < α := by
    have hneg : 0 < -deriv f 0 := neg_pos.mpr hf'0
    positivity
  have hα_mem : α ∈ correctorDomain x s dx ds v0 v := hdn.1 ⟨hα_pos.le, le_rfl⟩
  have hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) v0 v := by
    refine ⟨isStrictPrimalDualFeasible_along_utd hfeas.isStrictPrimalDualFeasible hutd
      (fun j ↦ (hα_mem.1 j).1) (fun j ↦ (hα_mem.1 j).2), hfeas.isParabolicTarget,
      fun j ↦ ?_, ?_⟩
    · have h := hα_mem.2 (some j); rw [residualVec_some] at h; linarith
    · have h := hα_mem.2 none; rw [residualVec_none] at h; linarith
  have hf''_le := deriv_deriv_barrierF_along_corrector_zero_le hfeas hutd hr1 hpsi
  have hcM : 0 < cMinus r := cMinus_pos r
  have hcP : 0 < cPlus r := cPlus_pos hr1
  have hC_pos : 0 < 1 + cPlus r / cMinus r := by positivity
  have hsqrt_le : Real.sqrt (deriv (deriv f) (0 : ℝ)) ≤
      Real.sqrt (1 + cPlus r / cMinus r) * chiTwo x s v0 v := by
    calc Real.sqrt (deriv (deriv f) (0 : ℝ))
        ≤ Real.sqrt ((1 + cPlus r / cMinus r) * chiTwo x s v0 v ^ 2) :=
          Real.sqrt_le_sqrt hf''_le
      _ = Real.sqrt (1 + cPlus r / cMinus r) * chiTwo x s v0 v := by
          rw [Real.sqrt_mul hC_pos.le, Real.sqrt_sq hc2_pos.le]
  have hlam_ge : β / Real.sqrt (1 + cPlus r / cMinus r) ≤
      (-deriv f (0 : ℝ)) / Real.sqrt (deriv (deriv f) (0 : ℝ)) := by
    rw [deriv_barrierF_along_corrector_zero hfeas hutd, neg_neg]
    calc β / Real.sqrt (1 + cPlus r / cMinus r)
        ≤ proxDelta x s v0 v / Real.sqrt (1 + cPlus r / cMinus r) :=
          div_le_div_of_nonneg_right hδ.le (Real.sqrt_nonneg _)
      _ = chiOne x s v0 v ^ 2 / (Real.sqrt (1 + cPlus r / cMinus r) * chiTwo x s v0 v) := by
          rw [proxDelta_def, div_div, mul_comm (chiTwo x s v0 v)]
      _ ≤ chiOne x s v0 v ^ 2 / Real.sqrt (deriv (deriv f) (0 : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hf''0) hsqrt_le
  have hω_le : Conic.nesterovOmega (β / Real.sqrt (1 + cPlus r / cMinus r)) ≤
      Conic.nesterovOmega ((-deriv f (0 : ℝ)) / Real.sqrt (deriv (deriv f) (0 : ℝ))) :=
    Conic.nesterovOmega_mono (div_nonneg hβ0.le (Real.sqrt_nonneg _)) hlam_ge
  have hpsi_dec : funcProxPsi (x + α • dx) (s + α • ds) v0 v ≤
      funcProxPsi x s v0 v - Conic.nesterovOmega (β / Real.sqrt (1 + cPlus r / cMinus r)) := by
    have h1 := hdn.2
    have h0 : f 0 = barrierF x s v0 v := by simp [f]
    have hα : f α = barrierF (x + α • dx) (s + α • ds) v0 v := rfl
    change Conic.nesterovOmega ((-deriv f 0) / Real.sqrt (deriv (deriv f) 0)) ≤ f 0 - f α at h1
    rw [funcProxPsi_def, funcProxPsi_def, ← h0, ← hα]
    linarith
  exact ⟨α, dx, ds, dy, hα_pos, hutd, hfeas', hpsi_dec⟩

end CorrectorStep

/-! ### 3. General Predictor-Ray Step Existence -/

section PredictorRayExistence

private lemma continuousAt_finset_sum_log {ι : Type*} {rFun : ι → ℝ → ℝ} {α : ℝ}
    (hr_cont : ∀ i, Continuous (rFun i)) (s : Finset ι) (hs : ∀ i ∈ s, 0 < rFun i α) :
    ContinuousAt (fun t : ℝ ↦ ∑ i ∈ s, Real.log (rFun i t)) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
    have hsum_fn : (fun t : ℝ ↦ ∑ j ∈ insert i s, Real.log (rFun j t)) =
        fun t : ℝ ↦ Real.log (rFun i t) + ∑ j ∈ s, Real.log (rFun j t) := by
      ext t; exact Finset.sum_insert hi
    rw [hsum_fn]
    exact ((hr_cont i).continuousAt.log (hs i (Finset.mem_insert_self i s)).ne').add
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

/-- Intermediate-value step existence along any continuous affine-feasible primal-dual curve
starting inside the parabolic target feasible set with `funcProxPsi < Conic.nesterovOmegaStar r`:
either there exists `α ∈ (0, 1)` staying strictly feasible where `funcProxPsi = ω_*(r)`, or the
entire ray `[0, 1)` stays strictly feasible with `funcProxPsi < ω_*(r)`. -/
theorem exists_predictorStep_on_ray {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xCurve sCurve : ℝ → n → ℝ} {yCurve : ℝ → m → ℝ} {v0 : ℝ} {v : n → ℝ} {r : ℝ}
    (hx_cont : Continuous xCurve) (hs_cont : Continuous sCurve)
    (haff : ∀ α ∈ Set.Ico (0 : ℝ) 1, A *ᵥ xCurve α = b ∧ sCurve α + Aᵀ *ᵥ yCurve α = c)
    (hfeas0 : IsFeasibleTargetPair A b c (xCurve 0) (sCurve 0) (yCurve 0) v0 v)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hpsi0 : funcProxPsi (xCurve 0) (sCurve 0) v0 v < Conic.nesterovOmegaStar r) :
    (∃ α ∈ Set.Ioo (0 : ℝ) 1,
      IsFeasibleTargetPair A b c (xCurve α) (sCurve α) (yCurve α) ((1 - α) * v0) ((1 - α) • v) ∧
        funcProxPsi (xCurve α) (sCurve α) ((1 - α) * v0) ((1 - α) • v) =
          Conic.nesterovOmegaStar r) ∨
    (∀ α ∈ Set.Ico (0 : ℝ) 1,
      IsFeasibleTargetPair A b c (xCurve α) (sCurve α) (yCurve α) ((1 - α) * v0) ((1 - α) • v) ∧
        funcProxPsi (xCurve α) (sCurve α) ((1 - α) * v0) ((1 - α) • v) <
          Conic.nesterovOmegaStar r) := by
  let rFun : Option n → ℝ → ℝ :=
    fun i α ↦ residualVec (xCurve α) (sCurve α) ((1 - α) * v0) ((1 - α) • v) i
  let V : Set ℝ := {α : ℝ | (∀ j, 0 < xCurve α j ∧ 0 < sCurve α j) ∧ ∀ i, 0 < rFun i α}
  have hr_cont : ∀ i : Option n, Continuous (rFun i) := fun i ↦ by
    cases i with
    | none =>
      simp only [rFun, residualVec_none, dotProduct]
      have hx_coord : ∀ j : n, Continuous (fun α ↦ xCurve α j) := fun j ↦
        (continuous_apply j).comp hx_cont
      have hs_coord : ∀ j : n, Continuous (fun α ↦ sCurve α j) := fun j ↦
        (continuous_apply j).comp hs_cont
      fun_prop
    | some j =>
      simp only [rFun, residualVec_some, Pi.smul_apply, smul_eq_mul]
      have hx_coord : Continuous (fun α ↦ xCurve α j) := (continuous_apply j).comp hx_cont
      have hs_coord : Continuous (fun α ↦ sCurve α j) := (continuous_apply j).comp hs_cont
      fun_prop
  have hV_open : IsOpen V := by
    have h1 : IsOpen {α : ℝ | ∀ j : n, 0 < xCurve α j ∧ 0 < sCurve α j} := by
      rw [show {α : ℝ | ∀ j : n, 0 < xCurve α j ∧ 0 < sCurve α j} =
          ⋂ j : n, {α : ℝ | 0 < xCurve α j} ∩ {α : ℝ | 0 < sCurve α j} by ext α; simp]
      exact isOpen_iInter_of_finite fun j ↦
        (isOpen_lt continuous_const ((continuous_apply j).comp hx_cont)).inter
          (isOpen_lt continuous_const ((continuous_apply j).comp hs_cont))
    have h2 : IsOpen {α : ℝ | ∀ i : Option n, 0 < rFun i α} := by
      rw [show {α : ℝ | ∀ i : Option n, 0 < rFun i α} =
          ⋂ i : Option n, {α : ℝ | 0 < rFun i α} by ext α; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hr_cont i)
    exact h1.inter h2
  have h0V : (0 : ℝ) ∈ V := by
    refine ⟨fun j ↦ ⟨hfeas0.isStrictPrimalDualFeasible.x_pos j,
      hfeas0.isStrictPrimalDualFeasible.s_pos j⟩, fun i ↦ ?_⟩
    simpa [rFun] using hfeas0.residualVec_pos i
  have htarget : ∀ α ∈ Set.Ico (0 : ℝ) 1, IsParabolicTarget ((1 - α) * v0) ((1 - α) • v) := by
    intro α hα
    rw [isParabolicTarget_iff]
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have h1α_le : 1 - α ≤ 1 := by linarith [hα.1]
    have hdot : ((1 - α) • v) ⬝ᵥ ((1 - α) • v) = (1 - α) ^ 2 * (v ⬝ᵥ v) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hsq_le : (1 - α) ^ 2 * (v ⬝ᵥ v) ≤ (1 - α) * (v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hvv_nn
    have hlt : (1 - α) * (v ⬝ᵥ v) < (1 - α) * v0 :=
      mul_lt_mul_of_pos_left hfeas0.isParabolicTarget h1α
    rw [hdot]; exact lt_of_le_of_lt hsq_le hlt
  have hfeas_of_mem : ∀ α ∈ Set.Ico (0 : ℝ) 1, α ∈ V →
      IsFeasibleTargetPair A b c (xCurve α) (sCurve α) (yCurve α) ((1 - α) * v0) ((1 - α) • v) := by
    intro α hα hαV
    refine ⟨⟨⟨(haff α hα).1, fun j ↦ (hαV.1 j).1⟩, (haff α hα).2, fun j ↦ (hαV.1 j).2⟩,
      htarget α hα, fun j ↦ ?_, ?_⟩
    · have h := hαV.2 (some j); simp only [rFun, residualVec_some] at h; linarith
    · have h := hαV.2 none; simp only [rFun, residualVec_none] at h; linarith
  let ψ : ℝ → ℝ := fun α ↦ funcProxPsi (xCurve α) (sCurve α) ((1 - α) * v0) ((1 - α) • v)
  have hψ_eq : ∀ t : ℝ, ψ t = (-∑ i : Option n, Real.log (rFun i t)) -
      (-((Fintype.card n : ℝ) + 1) * Real.log (targetRho ((1 - t) * v0) ((1 - t) • v))) := by
    intro t
    dsimp only [ψ]
    rw [funcProxPsi_def, barrierF_def, barrierOptPhi_def, Fintype.sum_option, neg_add_rev,
      add_comm]
    simp only [rFun, residualVec_none, residualVec_some]; ring
  have hψ_cont : ∀ α ∈ Set.Ico (0 : ℝ) 1, α ∈ V → ContinuousAt ψ α := by
    intro α hα hαV
    have hρ_pos : 0 < targetRho ((1 - α) * v0) ((1 - α) • v) :=
      targetRho_pos (htarget α hα)
    have hr_pos_α : ∀ i : Option n, 0 < rFun i α := hαV.2
    have hfun : ψ = fun t ↦ (-∑ i : Option n, Real.log (rFun i t)) -
        (-((Fintype.card n : ℝ) + 1) * Real.log (targetRho ((1 - t) * v0) ((1 - t) • v))) :=
      funext hψ_eq
    rw [hfun]
    have hsum_c : ContinuousAt (fun t ↦ -∑ i : Option n, Real.log (rFun i t)) α :=
      (continuousAt_finset_sum_log hr_cont Finset.univ fun i _ ↦ hr_pos_α i).neg
    have hρ_cont : Continuous (fun t ↦ targetRho ((1 - t) * v0) ((1 - t) • v)) := by
      simp only [targetRho_def, dotProduct, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hphi_c : ContinuousAt (fun t ↦ -((Fintype.card n : ℝ) + 1) *
        Real.log (targetRho ((1 - t) * v0) ((1 - t) • v))) α :=
      continuousAt_const.mul (hρ_cont.continuousAt.log hρ_pos.ne')
    exact hsum_c.sub hphi_c
  have hψ0 : ψ 0 < Conic.nesterovOmegaStar r := by simpa [ψ] using hpsi0
  by_cases hsub : Set.Ico (0 : ℝ) 1 ⊆ V
  · by_cases hall : ∀ α ∈ Set.Ico (0 : ℝ) 1, ψ α < Conic.nesterovOmegaStar r
    · exact Or.inr fun α hα ↦ ⟨hfeas_of_mem α hα (hsub hα), hall α hα⟩
    · push Not at hall
      obtain ⟨α₁, hα₁, hψ₁⟩ := hall
      have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁.1 fun h0 ↦ by linarith [h0 ▸ hψ0]
      have hcont_Icc : ContinuousOn ψ (Set.Icc 0 α₁) := fun t ht ↦
        (hψ_cont t ⟨ht.1, ht.2.trans_lt hα₁.2⟩
          (hsub ⟨ht.1, ht.2.trans_lt hα₁.2⟩)).continuousWithinAt
      obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hα₁_pos.le hcont_Icc
        ⟨hψ0.le, hψ₁⟩
      have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 fun h0 ↦ by linarith [h0 ▸ hψ0]
      have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα_mem.1, hα_mem.2.trans_lt hα₁.2⟩
      exact Or.inl ⟨α, ⟨hα_pos, hα_Ico.2⟩, hfeas_of_mem α hα_Ico (hsub hα_Ico), hα_eq⟩
  · obtain ⟨t_bad, ht_bad_Ico, ht_bad_notV⟩ := Set.not_subset.mp hsub
    let B : Set ℝ := Set.Icc 0 1 ∩ Vᶜ
    have hB_ne : B.Nonempty := ⟨t_bad, ⟨ht_bad_Ico.1, ht_bad_Ico.2.le⟩, ht_bad_notV⟩
    have hB_bdd : BddBelow B := ⟨0, fun x hx ↦ hx.1.1⟩
    have hB_closed : IsClosed B := isClosed_Icc.inter hV_open.isClosed_compl
    let t₀ : ℝ := sInf B
    have ht₀_mem : t₀ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ht₀_mem.2 (h0 ▸ h0V)
    have ht₀_lt : t₀ < 1 :=
      lt_of_le_of_lt (csInf_le hB_bdd ⟨⟨ht_bad_Ico.1, ht_bad_Ico.2.le⟩, ht_bad_notV⟩)
        ht_bad_Ico.2
    have hIco_V : Set.Ico 0 t₀ ⊆ V := fun t ht ↦ by
      by_contra htnV
      exact (csInf_le hB_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, htnV⟩).not_gt ht.2
    have hF_top : Filter.Tendsto (fun α ↦ -∑ i : Option n, Real.log (rFun i α))
        (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop :=
      neg_sum_log_tendsto_atTop_of_boundary ht₀_pos hx_cont hs_cont hr_cont
        (fun α j ↦ by simp only [rFun, residualVec_some, Pi.smul_apply, smul_eq_mul]
                      linarith [sq_nonneg ((1 - α) * v j)])
        (fun α hα j ↦ ((hIco_V hα).1 j).1) (fun α hα j ↦ ((hIco_V hα).1 j).2)
        (fun α hα i ↦ (hIco_V hα).2 i) ht₀_mem.2
    have hρ₀ : 0 < targetRho ((1 - t₀) * v0) ((1 - t₀) • v) :=
      targetRho_pos (htarget t₀ ⟨ht₀_pos.le, ht₀_lt⟩)
    have hρ_cont : Continuous (fun t ↦ targetRho ((1 - t) * v0) ((1 - t) • v)) := by
      simp only [targetRho_def, dotProduct, Pi.smul_apply, smul_eq_mul]; fun_prop
    let φ₀ := -((Fintype.card n : ℝ) + 1) *
      Real.log (targetRho ((1 - t₀) * v0) ((1 - t₀) • v))
    have hphi_tend : Filter.Tendsto (fun t ↦ -((Fintype.card n : ℝ) + 1) *
        Real.log (targetRho ((1 - t) * v0) ((1 - t) • v)))
        (nhdsWithin t₀ (Set.Iio t₀)) (nhds φ₀) :=
      (continuousAt_const.mul (hρ_cont.continuousAt.log hρ₀.ne')).tendsto.mono_left
        nhdsWithin_le_nhds
    have hψ_top : Filter.Tendsto ψ (nhdsWithin t₀ (Set.Iio t₀)) Filter.atTop := by
      have hfun : ψ = fun t ↦ (-∑ i : Option n, Real.log (rFun i t)) -
          (-((Fintype.card n : ℝ) + 1) * Real.log (targetRho ((1 - t) * v0) ((1 - t) • v))) :=
        funext hψ_eq
      rw [hfun]
      exact Filter.tendsto_atTop.mpr fun M ↦ by
        have hF := Filter.tendsto_atTop.mp hF_top (M + φ₀ + 1)
        have hP := (Metric.tendsto_nhds.mp hphi_tend) 1 zero_lt_one
        filter_upwards [hF, hP] with t htF htP
        rw [Real.dist_eq] at htP
        have htP' : -((Fintype.card n : ℝ) + 1) *
            Real.log (targetRho ((1 - t) * v0) ((1 - t) • v)) < φ₀ + 1 :=
          by linarith [le_abs_self (-((Fintype.card n : ℝ) + 1) *
            Real.log (targetRho ((1 - t) * v0) ((1 - t) • v)) - φ₀)]
        linarith
    have hev_ge := Filter.tendsto_atTop.mp hψ_top (Conic.nesterovOmegaStar r)
    obtain ⟨α₁, hψ₁, hα₁_mem⟩ := (hev_ge.and (Ico_mem_nhdsLT ht₀_pos)).exists
    have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁_mem.1 fun h0 ↦ by linarith [h0 ▸ hψ0]
    have hcont_Icc : ContinuousOn ψ (Set.Icc 0 α₁) := fun t ht ↦
      (hψ_cont t ⟨ht.1, ht.2.trans_lt (hα₁_mem.2.trans ht₀_lt)⟩
        (hIco_V ⟨ht.1, ht.2.trans_lt hα₁_mem.2⟩)).continuousWithinAt
    obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hα₁_pos.le hcont_Icc ⟨hψ0.le, hψ₁⟩
    have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 fun h0 ↦ by linarith [h0 ▸ hψ0]
    have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα_mem.1, (hα_mem.2.trans_lt hα₁_mem.2).trans ht₀_lt⟩
    exact Or.inl ⟨α, ⟨hα_pos, hα_Ico.2⟩,
      hfeas_of_mem α hα_Ico (hIco_V ⟨hα_mem.1, hα_mem.2.trans_lt hα₁_mem.2⟩), hα_eq⟩

end PredictorRayExistence

end Papers.arxiv_2412_14934
