module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Liu, Fukai Chen, Junqing Chen,
   Lingyun Qiu, Zuoqiang Shi, "Neumann Series-based Neural Operator for Solving Inverse Medium
   Problem", arXiv:2409.09480 (v1), https://arxiv.org/abs/2409.09480v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09480.HelmholtzIntegral
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lippmann–Schwinger Operator, Weak-Scattering Neumann Series, and NSNO Architectures

Formalization of the Lippmann–Schwinger integral equation `u^s = \hat{S}(q u^s + q u^i)`, the
forward scattering operator `S(q) = (I - \hat{S} M_q)^{-1} \hat{S}`, the Neumann series
iteration `u^{(0)} = u^i`, `u^{(j+1)} = \hat{S}(q u^{(j)})`, weak-scattering contraction and
geometric convergence of `U^{(L)} = \sum_{j=1}^L u^{(j)}` to `S(q)(q u^i)`, and the implicit
(NSFNO) and explicit (FNONS) `L^∞`-normalized operator recurrences.

## Main declarations

* `Papers.arxiv_2409_09480.IsLippmannSchwingerInvertible`, `scatteringOp`: invertibility of
  `1 - \hat{S} ∘L mulOp q` and the forward scattering operator `S(q)`.
* `Papers.arxiv_2409_09480.scatteringOp_lippmannSchwinger`, `scatteringOp_unique`: fixed-point
  equation `S(q) f = \hat{S}(q S(q) f + f)` and uniqueness.
* `Papers.arxiv_2409_09480.neumannTerm`, `neumannPartialSum`: Neumann series iterates `u^{(j)}`
  and partial sums `U^{(L)} = \sum_{j=1}^L u^{(j)}`.
* `Papers.arxiv_2409_09480.norm_Shat_mulOp_apply_le`, `tendsto_neumannPartialSum`,
  `norm_neumannPartialSum_sub_le`: weak-scattering contraction under
  `‖q‖_{L^∞} < 1 / (2 C_1)` and geometric convergence to `S(q)(q u^i)`.
* `Papers.arxiv_2409_09480.implicitNSNOStep`, `implicitNSNOOutput`, `explicitNSNOStep`,
  `explicitNSNOOutput`: implicit and explicit Neumann Series Neural Operator recurrences with
  `L^∞` normalization and exact recovery theorems.

## Source correspondence

* `main.tex` (`arXiv:2409.09480v1`):
  - Section 2, eqs. `\eqref{NS_base}`, `\eqref{LS}`, `\eqref{derive}`, `\eqref{NS}`, and the
    weak-scattering bound `‖q‖_{L^∞(Ω)} < 1 / (2 C_1(k, Ω))`.
  - Section 3.1 (`\label{Implicit approach}`, Fig. `\ref{Implicit}`): implicit NSNO recurrence.
  - Section 3.2 (`\label{Explicit approach}`, Fig. `\ref{Explicit}`): explicit NSNO recurrence.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2409_09480

/-! ### 1. Lippmann–Schwinger Equation and Forward Scattering Operator `S(q)` -/

section LippmannSchwinger

variable {μ : Measure E2}

/-- Invertibility condition for `I - \hat{S} M_q` in the Banach algebra `H2 μ →L[ℂ] H2 μ`. -/
@[expose] def IsLippmannSchwingerInvertible (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) : Prop :=
  IsUnit (1 - Shat ∘L mulOp q)

/-- Definitional unfolding of `IsLippmannSchwingerInvertible`. -/
lemma isLippmannSchwingerInvertible_def (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) :
    IsLippmannSchwingerInvertible Shat q = IsUnit (1 - Shat ∘L mulOp q) :=
  rfl

/-- Forward scattering operator `S(q) = (I - \hat{S} M_q)^{-1} \hat{S}` (eq. `\eqref{LS}`). -/
@[expose] def scatteringOp (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) : H2 μ →L[ℂ] H2 μ :=
  Ring.inverse (1 - Shat ∘L mulOp q) ∘L Shat

/-- Left inverse identity `(1 - \hat{S} M_q) ∘L S(q) = \hat{S}` when `I - \hat{S} M_q` is
invertible. -/
theorem one_sub_comp_scatteringOp {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) :
    (1 - Shat ∘L mulOp q) ∘L scatteringOp Shat q = Shat := by
  have hmul : (1 - Shat ∘L mulOp q) * Ring.inverse (1 - Shat ∘L mulOp q) = 1 :=
    Ring.mul_inverse_cancel (1 - Shat ∘L mulOp q) hq
  change ((1 - Shat ∘L mulOp q) * Ring.inverse (1 - Shat ∘L mulOp q)) * Shat = Shat
  rw [hmul, one_mul]

/-- Right inverse identity `S(q) ∘L (1 - M_q \hat{S}) = \hat{S}` when `I - \hat{S} M_q` is
invertible. -/
theorem scatteringOp_comp_one_sub {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) :
    scatteringOp Shat q ∘L (1 - mulOp q ∘L Shat) = Shat := by
  have hcomm : Shat ∘L (1 - mulOp q ∘L Shat) = (1 - Shat ∘L mulOp q) ∘L Shat := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp [sub_eq_add_neg]
  have hmul : Ring.inverse (1 - Shat ∘L mulOp q) * (1 - Shat ∘L mulOp q) = 1 :=
    Ring.inverse_mul_cancel (1 - Shat ∘L mulOp q) hq
  rw [scatteringOp, ContinuousLinearMap.comp_assoc, hcomm]
  change (Ring.inverse (1 - Shat ∘L mulOp q) * (1 - Shat ∘L mulOp q)) * Shat = Shat
  rw [hmul, one_mul]

/-- Lippmann–Schwinger equation `S(q) f = \hat{S}(q S(q) f + f)` for any source `f ∈ L²(μ; ℂ)`
(eq. `\eqref{LS}`). -/
theorem scatteringOp_lippmannSchwinger {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) (f : H2 μ) :
    scatteringOp Shat q f = Shat (mulOp q (scatteringOp Shat q f) + f) := by
  have h1 := congrArg (fun A : H2 μ →L[ℂ] H2 μ ↦ A f) (one_sub_comp_scatteringOp hq)
  simp only [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply] at h1
  rw [map_add, add_comm]
  exact sub_eq_iff_eq_add.mp h1

/-- Scattered-field Lippmann–Schwinger equation `u^s = \hat{S}(q u^s + q u^i)` for
`u^s = S(q)(q u^i)`. -/
theorem scatteredWave_lippmannSchwinger {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) (uᵢ : H2 μ) :
    scatteringOp Shat q (mulOp q uᵢ) =
      Shat (mulOp q (scatteringOp Shat q (mulOp q uᵢ)) + mulOp q uᵢ) :=
  scatteringOp_lippmannSchwinger hq (mulOp q uᵢ)

/-- Uniqueness of solutions to the Lippmann–Schwinger fixed-point equation
`u = \hat{S}(q u + f)` when `I - \hat{S} M_q` is invertible. -/
theorem scatteringOp_unique {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (hq : IsLippmannSchwingerInvertible Shat q) {u f : H2 μ}
    (hu : u = Shat (mulOp q u + f)) :
    u = scatteringOp Shat q f := by
  have h1 : (1 - Shat ∘L mulOp q) u = Shat f := by
    calc (1 - Shat ∘L mulOp q) u
        = u - Shat (mulOp q u) := by simp [sub_apply]
      _ = Shat (mulOp q u + f) - Shat (mulOp q u) := by conv_lhs => arg 1; rw [hu]
      _ = Shat f := by rw [map_add, add_sub_cancel_left]
  have hmul : Ring.inverse (1 - Shat ∘L mulOp q) * (1 - Shat ∘L mulOp q) = 1 :=
    Ring.inverse_mul_cancel (1 - Shat ∘L mulOp q) hq
  have hinv := congrArg (fun A : H2 μ →L[ℂ] H2 μ ↦ A u) hmul
  rw [mul_apply_eq_comp, one_apply_eq_self, h1] at hinv
  exact hinv.symm

end LippmannSchwinger

/-! ### 2. Neumann Series Iteration and Weak-Scattering Convergence -/

section NeumannConvergence

variable {μ : Measure E2}

/-- Neumann series iterates `u^{(0)} = u^i`, `u^{(j+1)} = \hat{S}(q u^{(j)})` (eq. `\eqref{NS}`). -/
@[expose] def neumannTerm (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) : ℕ → H2 μ
  | 0 => uᵢ
  | j + 1 => Shat (mulOp q (neumannTerm Shat q uᵢ j))

/-- Base case `u^{(0)} = u^i`. -/
@[simp, grind =]
theorem neumannTerm_zero (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) :
    neumannTerm Shat q uᵢ 0 = uᵢ := rfl

/-- Recursive step `u^{(j+1)} = \hat{S}(q u^{(j)})`. -/
@[simp, grind =]
theorem neumannTerm_succ (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) (j : ℕ) :
    neumannTerm Shat q uᵢ (j + 1) = Shat (mulOp q (neumannTerm Shat q uᵢ j)) := rfl

/-- Operator power representation `u^{(j)} = (\hat{S} M_q)^j u^i`. -/
theorem neumannTerm_eq_pow (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) (j : ℕ) :
    neumannTerm Shat q uᵢ j = ((Shat ∘L mulOp q) ^ j) uᵢ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [neumannTerm_succ, ih, pow_succ', mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply]

/-- Finite `L`-term Neumann series partial sum `U^{(L)} = \sum_{j=1}^L u^{(j)}`. -/
def neumannPartialSum (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) (L : ℕ) : H2 μ :=
  ∑ j ∈ Finset.Icc 1 L, neumannTerm Shat q uᵢ j

/-- Zero-term partial sum `U^{(0)} = 0`. -/
@[simp, grind =]
theorem neumannPartialSum_zero (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) :
    neumannPartialSum Shat q uᵢ 0 = 0 := by
  simp [neumannPartialSum]

/-- Recurrence `U^{(L+1)} = U^{(L)} + u^{(L+1)}`. -/
theorem neumannPartialSum_succ (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) (L : ℕ) :
    neumannPartialSum Shat q uᵢ (L + 1) =
      neumannPartialSum Shat q uᵢ L + neumannTerm Shat q uᵢ (L + 1) := by
  have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [neumannPartialSum, hIcc, Finset.sum_insert (by simp), add_comm]
  rfl

/-- Factoring the Neumann partial sum as a geometric operator sum applied to `\hat{S}(q u^i)`:
`U^{(L)} = (\sum_{r=0}^{L-1} (\hat{S} M_q)^r) (\hat{S}(q u^i))`. -/
theorem neumannPartialSum_eq_geom_sum (Shat : H2 μ →L[ℂ] H2 μ) (q : LInf μ) (uᵢ : H2 μ) (L : ℕ) :
    neumannPartialSum Shat q uᵢ L =
      (∑ r ∈ Finset.range L, (Shat ∘L mulOp q) ^ r) (Shat (mulOp q uᵢ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [neumannPartialSum_succ, ih, Finset.sum_range_succ, add_apply,
      neumannTerm_eq_pow, pow_succ, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply]

/-- Weak-scattering contraction estimate (Section 2, lines 213–217): if `‖\hat{S}‖ ≤ C₁` and
`‖q‖_{L^∞} < 1 / (2 C₁)` with `0 < C₁`, then `‖\hat{S}(q f)‖ ≤ C₁ ‖q‖_{L^∞} ‖f‖ ≤ (1/2) ‖f‖`
and strictly `‖\hat{S}(q f)‖ < ‖f‖` whenever `f ≠ 0`. -/
theorem norm_Shat_mulOp_apply_le {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ} {C₁ : ℝ}
    (hC₁ : 0 < C₁) (hS : ‖Shat‖ ≤ C₁) (hq : ‖q‖ < 1 / (2 * C₁)) (f : H2 μ) :
    ‖Shat (mulOp q f)‖ ≤ C₁ * ‖q‖ * ‖f‖ ∧
      ‖Shat (mulOp q f)‖ ≤ (1 / 2) * ‖f‖ ∧
      (f ≠ 0 → ‖Shat (mulOp q f)‖ < ‖f‖) := by
  have h1 : ‖Shat (mulOp q f)‖ ≤ C₁ * ‖q‖ * ‖f‖ := by
    calc ‖Shat (mulOp q f)‖ ≤ ‖Shat‖ * ‖mulOp q f‖ := Shat.le_opNorm _
      _ ≤ C₁ * (‖q‖ * ‖f‖) := by
          gcongr
          exact norm_mulOp_apply_le q f
      _ = C₁ * ‖q‖ * ‖f‖ := by ring
  have hCq : C₁ * ‖q‖ < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hq hC₁
    have hcalc : C₁ * (1 / (2 * C₁)) = 1 / 2 := by
      field_simp [hC₁.ne']
    linarith
  have h2 : ‖Shat (mulOp q f)‖ ≤ (1 / 2) * ‖f‖ :=
    h1.trans (mul_le_mul_of_nonneg_right hCq.le (norm_nonneg f))
  refine ⟨h1, h2, fun hf ↦ ?_⟩
  have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  linarith

/-- Operator norm bound `‖\hat{S} ∘L mulOp q‖ < 1 / 2 < 1` under the weak-scattering condition
`‖\hat{S}‖ ≤ C₁` and `‖q‖_{L^∞} < 1 / (2 C₁)`. -/
theorem opNorm_Shat_comp_mulOp_lt_half {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ} {C₁ : ℝ}
    (hC₁ : 0 < C₁) (hS : ‖Shat‖ ≤ C₁) (hq : ‖q‖ < 1 / (2 * C₁)) :
    ‖Shat ∘L mulOp q‖ < 1 / 2 := by
  have hle : ‖Shat ∘L mulOp q‖ ≤ C₁ * ‖q‖ := by
    calc ‖Shat ∘L mulOp q‖ ≤ ‖Shat‖ * ‖mulOp q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₁ * ‖q‖ := by
          gcongr
          exact norm_mulOp_le q
  have hCq : C₁ * ‖q‖ < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hq hC₁
    have hcalc : C₁ * (1 / (2 * C₁)) = 1 / 2 := by
      field_simp [hC₁.ne']
    linarith
  exact hle.trans_lt hCq

/-- Invertibility of `1 - \hat{S} M_q` whenever `‖\hat{S} ∘L mulOp q‖ < 1`. -/
theorem isLippmannSchwingerInvertible_of_norm_lt_one {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    (h : ‖Shat ∘L mulOp q‖ < 1) :
    IsLippmannSchwingerInvertible Shat q :=
  isUnit_one_sub_of_norm_lt_one h

/-- Invertibility of `1 - \hat{S} M_q` under the weak-scattering condition
`‖\hat{S}‖ ≤ C₁` and `‖q‖_{L^∞} < 1 / (2 C₁)`. -/
theorem isLippmannSchwingerInvertible_of_weak_scattering {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ}
    {C₁ : ℝ} (hC₁ : 0 < C₁) (hS : ‖Shat‖ ≤ C₁) (hq : ‖q‖ < 1 / (2 * C₁)) :
    IsLippmannSchwingerInvertible Shat q :=
  isLippmannSchwingerInvertible_of_norm_lt_one
    ((opNorm_Shat_comp_mulOp_lt_half hC₁ hS hq).trans (by norm_num))

/-- Convergence of the Neumann series partial sums `U^{(L)} = \sum_{j=1}^L u^{(j)}` to the exact
scattered wave `u^s = S(q)(q u^i)` in `L²(μ; ℂ)` as `L → ∞` whenever `‖\hat{S} ∘L mulOp q‖ < 1`. -/
theorem tendsto_neumannPartialSum {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ} (uᵢ : H2 μ)
    (h : ‖Shat ∘L mulOp q‖ < 1) :
    Tendsto (neumannPartialSum Shat q uᵢ) atTop (𝓝 (scatteringOp Shat q (mulOp q uᵢ))) := by
  have hsum_op : HasSum (fun r : ℕ ↦ (Shat ∘L mulOp q) ^ r)
      (Ring.inverse (1 - Shat ∘L mulOp q)) :=
    hasSum_geom_series_inverse (Shat ∘L mulOp q) h
  let evalCLM : (H2 μ →L[ℂ] H2 μ) →L[ℂ] H2 μ :=
    ContinuousLinearMap.apply ℂ (H2 μ) (Shat (mulOp q uᵢ))
  have hsum_vec : HasSum (fun r : ℕ ↦ ((Shat ∘L mulOp q) ^ r) (Shat (mulOp q uᵢ)))
      (scatteringOp Shat q (mulOp q uᵢ)) :=
    hsum_op.map evalCLM evalCLM.continuous
  have ht := hsum_vec.tendsto_sum_nat
  refine ht.congr fun L ↦ ?_
  rw [neumannPartialSum_eq_geom_sum, sum_apply]

private lemma one_sub_mul_geom_sum_ring {R : Type*} [Ring R] (A : R) (L : ℕ) :
    (1 - A) * (∑ r ∈ Finset.range L, A ^ r) = 1 - A ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

private lemma opNorm_pow_le_pow (A : H2 μ →L[ℂ] H2 μ) (L : ℕ) :
    ‖A ^ L‖ ≤ ‖A‖ ^ L := by
  induction L with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ L ih =>
    rw [pow_succ, pow_succ]
    change ‖(A ^ L) ∘L A‖ ≤ ‖A‖ ^ L * ‖A‖
    exact (ContinuousLinearMap.opNorm_comp_le (A ^ L) A).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

/-- Geometric truncation error bound for `U^{(L)}`:
`‖U^{(L)} - S(q)(q u^i)‖ ≤ (‖\hat{S} M_q‖ ^ L / (1 - ‖\hat{S} M_q‖)) * ‖\hat{S}(q u^i)‖`. -/
theorem norm_neumannPartialSum_sub_le {Shat : H2 μ →L[ℂ] H2 μ} {q : LInf μ} (uᵢ : H2 μ)
    (h : ‖Shat ∘L mulOp q‖ < 1) (L : ℕ) :
    ‖neumannPartialSum Shat q uᵢ L - scatteringOp Shat q (mulOp q uᵢ)‖ ≤
      (‖Shat ∘L mulOp q‖ ^ L / (1 - ‖Shat ∘L mulOp q‖)) * ‖Shat (mulOp q uᵢ)‖ := by
  set A := Shat ∘L mulOp q
  set b := Shat (mulOp q uᵢ)
  have hu : IsUnit (1 - A) := isUnit_one_sub_of_norm_lt_one h
  have hgeom : (1 - A) * (∑ r ∈ Finset.range L, A ^ r) = 1 - A ^ L :=
    one_sub_mul_geom_sum_ring A L
  have hdiff_op : Ring.inverse (1 - A) - ∑ r ∈ Finset.range L, A ^ r =
      Ring.inverse (1 - A) * (A ^ L) := by
    calc Ring.inverse (1 - A) - ∑ r ∈ Finset.range L, A ^ r
        = Ring.inverse (1 - A) * (1 - (1 - A) * ∑ r ∈ Finset.range L, A ^ r) := by
            rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel (1 - A) hu, one_mul]
      _ = Ring.inverse (1 - A) * (A ^ L) := by rw [hgeom, sub_sub_cancel]
  have hdiff_vec : scatteringOp Shat q (mulOp q uᵢ) - neumannPartialSum Shat q uᵢ L =
      (Ring.inverse (1 - A)) ((A ^ L) b) := by
    rw [neumannPartialSum_eq_geom_sum, scatteringOp, ContinuousLinearMap.comp_apply]
    change (Ring.inverse (1 - A)) b - (∑ r ∈ Finset.range L, A ^ r) b = _
    rw [← sub_apply, hdiff_op, mul_apply_eq_comp]
  have hinv_norm : ‖Ring.inverse (1 - A)‖ ≤ (1 - ‖A‖)⁻¹ := by
    have hsum : HasSum (fun r : ℕ ↦ ‖A‖ ^ r) (1 - ‖A‖)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (by simpa using h)
    have hsumm : Summable (fun r : ℕ ↦ ‖A ^ r‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (opNorm_pow_le_pow A) hsum.summable
    rw [← (hasSum_geom_series_inverse A h).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm).trans
      ((Summable.tsum_le_tsum (opNorm_pow_le_pow A) hsumm hsum.summable).trans_eq hsum.tsum_eq)
  rw [norm_sub_rev, hdiff_vec]
  calc ‖(Ring.inverse (1 - A)) ((A ^ L) b)‖
      ≤ ‖Ring.inverse (1 - A)‖ * ‖(A ^ L) b‖ := (Ring.inverse (1 - A)).le_opNorm _
    _ ≤ (1 - ‖A‖)⁻¹ * (‖A ^ L‖ * ‖b‖) := by
        gcongr
        exact (A ^ L).le_opNorm b
    _ ≤ (1 - ‖A‖)⁻¹ * (‖A‖ ^ L * ‖b‖) := by
        gcongr
        exact opNorm_pow_le_pow A L
    _ = (‖A‖ ^ L / (1 - ‖A‖)) * ‖b‖ := by ring

end NeumannConvergence

/-! ### 3. Implicit (NSFNO) and Explicit (FNONS) `L^∞`-Normalized NSNO Recurrences -/

section NSNOArchitectures

variable {μ : Measure E2}

private lemma memLp_mul_LInf_LInf (q u : LInf μ) :
    MemLp (fun x ↦ q x * u x) ⊤ μ := by
  have hq : ∀ᵐ x ∂μ, ‖q x‖ₑ ≤ eLpNormEssSup (q : E2 → ℂ) μ := ae_le_eLpNormEssSup
  have hq_eq : eLpNormEssSup (q : E2 → ℂ) μ = ENNReal.ofReal ‖q‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable q), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top q)]
  refine (Lp.memLp u).of_le_mul (c := ‖q‖)
    ((Lp.aestronglyMeasurable q).mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hq] with x hqx
  rw [hq_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg q)] at hqx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hqx (norm_nonneg _)

/-- Pointwise product `q · u` in `L^∞(μ; ℂ)` for `q, u ∈ L^∞(μ; ℂ)`. -/
def mulLInf (q u : LInf μ) : LInf μ :=
  (memLp_mul_LInf_LInf q u).toLp (fun x ↦ q x * u x)

/-- Pointwise a.e. evaluation of `mulLInf q u`. -/
theorem mulLInf_coeFn (q u : LInf μ) :
    (mulLInf q u : E2 → ℂ) =ᵐ[μ] fun x ↦ q x * u x :=
  (memLp_mul_LInf_LInf q u).coeFn_toLp

/-- `L^∞` normalization `w / ‖w‖_{L^∞}` (totalized to `0` when `‖w‖_{L^∞} = 0`), as used in
Section 3.1 (Fig. 2(b)) and Section 3.2 (Fig. 3(c)). -/
def linfNormalize (w : LInf μ) : LInf μ :=
  if ‖w‖ = 0 then 0 else ((‖w‖⁻¹ : ℝ) : ℂ) • w

/-- Exact rescaling identity `‖w‖_{L^∞} · linfNormalize w = w`. -/
@[simp, grind =]
theorem norm_smul_linfNormalize (w : LInf μ) :
    ‖w‖ • linfNormalize w = w := by
  by_cases hw : ‖w‖ = 0
  · simp [linfNormalize, norm_eq_zero.mp hw]
  · simp only [linfNormalize, ite_eq_right hw, Complex.coe_smul]
    exact smul_inv_smul₀ hw w

/-- Real-valued `L^∞` normalization `w / ‖w‖_{L^∞}` (totalized to `0` when `‖w‖_{L^∞} = 0`). -/
def linfNormalizeReal (w : LInfReal μ) : LInfReal μ :=
  if ‖w‖ = 0 then 0 else ‖w‖⁻¹ • w

/-- Exact rescaling identity `‖w‖_{L^∞} · linfNormalizeReal w = w`. -/
@[simp, grind =]
theorem norm_smul_linfNormalizeReal (w : LInfReal μ) :
    ‖w‖ • linfNormalizeReal w = w := by
  by_cases hw : ‖w‖ = 0
  · simp [linfNormalizeReal, norm_eq_zero.mp hw]
  · simp only [linfNormalizeReal, ite_eq_right hw, smul_smul, mul_inv_cancel₀ hw, one_smul]

/-- Single stage of the implicit Neumann Series Neural Operator (Section 3.1, Fig. 2(b)):
`u_{\theta}^{(j)} = ‖q u_{\theta}^{(j-1)}‖_{L^∞} N_{\theta_j}(q u_{\theta}^{(j-1)} /
‖q u_{\theta}^{(j-1)}‖_{L^∞})`. -/
def implicitNSNOStep (N : LInf μ → LInf μ) (q u : LInf μ) : LInf μ :=
  (‖mulLInf q u‖ : ℂ) • N (linfNormalize (mulLInf q u))

/-- Multi-stage implicit NSNO iterates `u_{\theta}^{(0)} = u^i`,
`u_{\theta}^{(j)} = implicitNSNOStep N_{\theta_j} q u_{\theta}^{(j-1)}`. -/
def implicitNSNOIter (nets : ℕ → LInf μ → LInf μ) (q uᵢ : LInf μ) : ℕ → LInf μ
  | 0 => uᵢ
  | j + 1 => implicitNSNOStep (nets (j + 1)) q (implicitNSNOIter nets q uᵢ j)

/-- `L`-term implicit NSNO output `U_{\theta}^{(L)} = \sum_{j=1}^L u_{\theta}^{(j)}`
(Section 3.1, Fig. 2(a)). -/
def implicitNSNOOutput (nets : ℕ → LInf μ → LInf μ) (q uᵢ : LInf μ) (L : ℕ) : LInf μ :=
  ∑ j ∈ Finset.Icc 1 L, implicitNSNOIter nets q uᵢ j

/-- When a subnetwork `N` is positively homogeneous (`N(c • w) = c • N(w)` for `0 ≤ c : ℝ`), the
`L^∞` normalization-rescaling step reduces identically to `N(q u)`. -/
theorem implicitNSNOStep_of_posHom {N : LInf μ → LInf μ}
    (hhom : ∀ (c : ℝ) (w : LInf μ), 0 ≤ c → N (c • w) = (c : ℂ) • N w) (q u : LInf μ) :
    implicitNSNOStep N q u = N (mulLInf q u) := by
  set w := mulLInf q u
  by_cases hw : ‖w‖ = 0
  · have hw0 : w = 0 := norm_eq_zero.mp hw
    have h0 : N 0 = 0 := by simpa using hhom 0 0 le_rfl
    simp [implicitNSNOStep, w, hw0, h0]
  · simp only [implicitNSNOStep, w, linfNormalize, ite_eq_right hw]
    have hsmul : ((‖w‖⁻¹ : ℝ) : ℂ) • w = (‖w‖⁻¹ : ℝ) • w := (Complex.coe_smul _ _).symm
    rw [hsmul, hhom ‖w‖⁻¹ w (inv_nonneg.mpr (norm_nonneg w)), smul_smul]
    have hmul : (‖w‖ : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hw
    rw [hmul, one_smul]

/-- Single stage of the explicit Neumann Series Neural Operator (Section 3.2, Fig. 3(c)):
the real and imaginary parts of `w = q u^{(j-1)}` are separately normalized in `L^∞`, passed
through a complex-valued subnetwork `N_θ : L^∞(μ; ℝ) → L^∞(μ; ℂ)`, and recombined as
`u^{(j)} = ‖Re(w)‖_{L^∞} N_θ(Re(w)/‖Re(w)‖_{L^∞}) + i ‖Im(w)‖_{L^∞} N_θ(Im(w)/‖Im(w)‖_{L^∞})`. -/
def explicitNSNOStep (N : LInfReal μ → LInf μ) (q u : LInf μ) : LInf μ :=
  let w := mulLInf q u
  let wr := reLInf w
  let wi := imLInf w
  (‖wr‖ : ℂ) • N (linfNormalizeReal wr) + Complex.I • ((‖wi‖ : ℂ) • N (linfNormalizeReal wi))

/-- Multi-stage explicit NSNO iterates using a single shared subnetwork `N_θ`
(Section 3.2, Fig. 3(b)). -/
def explicitNSNOIter (N : LInfReal μ → LInf μ) (q uᵢ : LInf μ) : ℕ → LInf μ
  | 0 => uᵢ
  | j + 1 => explicitNSNOStep N q (explicitNSNOIter N q uᵢ j)

/-- `L`-term explicit NSNO output `U^{(L)} = \sum_{j=1}^L u^{(j)}`. -/
def explicitNSNOOutput (N : LInfReal μ → LInf μ) (q uᵢ : LInf μ) (L : ℕ) : LInf μ :=
  ∑ j ∈ Finset.Icc 1 L, explicitNSNOIter N q uᵢ j

/-- When `N : L^∞(μ; ℝ) → L^∞(μ; ℂ)` is positively homogeneous (`N (c • r) = (c : ℂ) • N r` for
`0 ≤ c : ℝ`) and agrees with a `ℂ`-linear operator `S_lin : L^∞(μ; ℂ) →ₗ[ℂ] L^∞(μ; ℂ)` on real
inputs (`N r = S_lin (ofRealLInf r)`), `explicitNSNOStep N q u` reproduces `S_lin (mulLInf q u)`
identically. -/
theorem explicitNSNOStep_of_linear {N : LInfReal μ → LInf μ}
    {S_lin : LInf μ →ₗ[ℂ] LInf μ}
    (hhom : ∀ (c : ℝ) (r : LInfReal μ), 0 ≤ c → N (c • r) = (c : ℂ) • N r)
    (hagree : ∀ r : LInfReal μ, N r = S_lin (ofRealLInf r))
    (q u : LInf μ) :
    explicitNSNOStep N q u = S_lin (mulLInf q u) := by
  have hstep_real : ∀ r : LInfReal μ, (‖r‖ : ℂ) • N (linfNormalizeReal r) = N r := by
    intro r
    by_cases hr : ‖r‖ = 0
    · have hr0 : r = 0 := norm_eq_zero.mp hr
      have h0 : N 0 = 0 := by simpa using hhom 0 0 le_rfl
      simp [hr0, h0]
    · simp only [linfNormalizeReal, ite_eq_right hr]
      rw [hhom ‖r‖⁻¹ r (inv_nonneg.mpr (norm_nonneg r)), smul_smul]
      have hmul : (‖r‖ : ℂ) * ((‖r‖⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hr
      rw [hmul, one_smul]
  dsimp only [explicitNSNOStep]
  rw [hstep_real, hstep_real, hagree, hagree, ← map_smul, ← map_add]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (ofRealLInf (reLInf (mulLInf q u)))
      (Complex.I • ofRealLInf (imLInf (mulLInf q u))),
    ofRealLInf_coeFn (reLInf (mulLInf q u)),
    Lp.coeFn_smul Complex.I (ofRealLInf (imLInf (mulLInf q u))),
    ofRealLInf_coeFn (imLInf (mulLInf q u)),
    reLInf_coeFn (mulLInf q u), imLInf_coeFn (mulLInf q u)] with x hx1 hx2 hx3 hx4 hx5 hx6
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx3 ⊢
  rw [hx1, hx2, hx3, hx4, hx5, hx6]
  have hreim := Complex.re_add_im (mulLInf q u x)
  linear_combination hreim

/-- Any `ℂ`-linear operator `S_lin : L^∞(μ; ℂ) →ₗ[ℂ] L^∞(μ; ℂ)` is reproduced on `mulLInf q u` by
`explicitNSNOStep (fun r ↦ S_lin (ofRealLInf r)) q u`. -/
theorem explicitNSNOStep_of_clm (S_lin : LInf μ →ₗ[ℂ] LInf μ) (q u : LInf μ) :
    explicitNSNOStep (fun r ↦ S_lin (ofRealLInf r)) q u = S_lin (mulLInf q u) :=
  explicitNSNOStep_of_linear
    (fun c r _ ↦ by rw [ofRealLInf_smul, map_smul])
    (fun _ ↦ rfl) q u

end NSNOArchitectures

end Papers.arxiv_2409_09480
