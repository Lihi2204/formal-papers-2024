module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.DiscreteSPPA
public import Papers.arxiv_2412_09077.ExistingPPARates

/-!
# SPPA Realization of Güler's Accelerated Proximal Point Algorithm

This module formalizes the SPPA realization of Güler's accelerated proximal point method from
Section 3 of Yuan–Zhang (`arXiv:2412.09077v1`), including the step-weight and parameter sequences
(`Papers.arxiv_2412_09077.appaSppaBigA`, `Papers.arxiv_2412_09077.appaSppaA`,
`Papers.arxiv_2412_09077.appaSppaB`, `Papers.arxiv_2412_09077.appaSppaC`), the
$O(1 / (\sum_{i < k} \sqrt{\rho_i})^2)$ rate theorem
(`Papers.arxiv_2412_09077.sppa_appa_rate_bound`), and dominance inequalities over Güler's APPA
rate bound (`Papers.arxiv_2412_09077.sppa_appa_rate_le_guler`,
`Papers.arxiv_2412_09077.sppa_appa_rate_lt_guler`).

## Main declarations

* `Papers.arxiv_2412_09077.appaSppaBigA`, `Papers.arxiv_2412_09077.appaSppaA`,
  `Papers.arxiv_2412_09077.appaSppaB`, `Papers.arxiv_2412_09077.appaSppaC`: SPPA realization of
  Güler's APPA parameter schedule.
* `Papers.arxiv_2412_09077.appaSppaC_div_b_add_one`,
  `Papers.arxiv_2412_09077.isSPPAParamSeq_appaSppa`,
  `Papers.arxiv_2412_09077.appaSppaBigA_eq_mul`,
  `Papers.arxiv_2412_09077.appaSppaBigA_succ_sub`,
  `Papers.arxiv_2412_09077.appaSppa_half_a_le_c`: algebraic identities and admissibility bounds.
* `Papers.arxiv_2412_09077.sppa_appa_rate_bound`: $O(1 / (\sum_{i < k} \sqrt{\rho_i})^2)$
  convergence rate for the SPPA realization of Güler's APPA.
* `Papers.arxiv_2412_09077.sppa_appa_rate_le_guler`,
  `Papers.arxiv_2412_09077.sppa_appa_rate_lt_guler`: non-strict and strict dominance of the SPPA
  rate bound over Güler's APPA rate bound (`Papers.arxiv_2412_09077.gulerX_rate_bound`).

## Source correspondence

* Section 3 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 488–512, SPPA vs Güler APPA):
  `Papers.arxiv_2412_09077.appaSppaBigA`, `Papers.arxiv_2412_09077.appaSppaA`,
  `Papers.arxiv_2412_09077.appaSppaB`, `Papers.arxiv_2412_09077.appaSppaC`,
  `Papers.arxiv_2412_09077.sppa_appa_rate_bound`,
  `Papers.arxiv_2412_09077.sppa_appa_rate_le_guler`,
  `Papers.arxiv_2412_09077.sppa_appa_rate_lt_guler`.

## Formalization Notes

* Section 3, lines 494 and 501–506: the source prints `c_k ≥ a_k / 2` as `a_k ≤ c_k / 2` in
  line 501 (`c_k ≥ a_k / 2` holds and is proven in
  `Papers.arxiv_2412_09077.appaSppa_half_a_le_c`).
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section AppaEmbedding

/-- Step-weight sequence `A_k = (1 / 2) * (∑ i < k, √(ρ i)) ^ 2` for the SPPA realization of
Güler's accelerated proximal point method. -/
def appaSppaBigA (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2

/-- Definitional formula for `Papers.arxiv_2412_09077.appaSppaBigA`. -/
theorem appaSppaBigA_def (ρ : ℕ → ℝ) (k : ℕ) :
    appaSppaBigA ρ k = (1 / 2 : ℝ) * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := (rfl)

/-- Parameter sequence `a_k` for the SPPA realization of Güler's accelerated PPA. -/
def appaSppaA (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (ρ k) / 2) * (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i))

/-- Definitional formula for `Papers.arxiv_2412_09077.appaSppaA`. -/
theorem appaSppaA_def (ρ : ℕ → ℝ) (k : ℕ) :
    appaSppaA ρ k =
      (Real.sqrt (ρ k) / 2) * (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i)) :=
  (rfl)

/-- Parameter sequence `b_k` for the SPPA realization of Güler's accelerated PPA. -/
def appaSppaB (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 /
    (Real.sqrt (ρ k) * (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i)))

/-- Definitional formula for `Papers.arxiv_2412_09077.appaSppaB`. -/
theorem appaSppaB_def (ρ : ℕ → ℝ) (k : ℕ) :
    appaSppaB ρ k =
      (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 /
        (Real.sqrt (ρ k) * (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i))) :=
  (rfl)

/-- Parameter sequence `c_k` for the SPPA realization of Güler's accelerated PPA. -/
def appaSppaC (ρ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (ρ k) * (∑ i ∈ Finset.range (k + 1), Real.sqrt (ρ i)) ^ 2) /
    (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i))

/-- Definitional formula for `Papers.arxiv_2412_09077.appaSppaC`. -/
theorem appaSppaC_def (ρ : ℕ → ℝ) (k : ℕ) :
    appaSppaC ρ k =
      (Real.sqrt (ρ k) * (∑ i ∈ Finset.range (k + 1), Real.sqrt (ρ i)) ^ 2) /
        (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i)) := (rfl)

private lemma appaSppa_sum_nonneg (ρ : ℕ → ℝ) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma appaSppa_denom_pos {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (k : ℕ) :
    0 < Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i) := by
  have h1 : 0 < Real.sqrt (ρ k) := Real.sqrt_pos.2 (hρ k)
  have h2 : 0 ≤ ∑ i ∈ Finset.range k, Real.sqrt (ρ i) := appaSppa_sum_nonneg ρ k
  linarith

/-- Proximal step-size ratio identity `appaSppaC ρ k / (appaSppaB ρ k + 1) = ρ k`. -/
theorem appaSppaC_div_b_add_one {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (k : ℕ) :
    appaSppaC ρ k / (appaSppaB ρ k + 1) = ρ k := by
  have hr : 0 < Real.sqrt (ρ k) := Real.sqrt_pos.2 (hρ k)
  have hd : 0 < Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
    appaSppa_denom_pos hρ k
  have hs : 0 < ∑ i ∈ Finset.range (k + 1), Real.sqrt (ρ i) := by
    rw [Finset.sum_range_succ]
    linarith [appaSppa_sum_nonneg ρ k]
  have hsq : Real.sqrt (ρ k) * Real.sqrt (ρ k) = ρ k := Real.mul_self_sqrt (hρ k).le
  have hb1 : appaSppaB ρ k + 1 =
      (∑ i ∈ Finset.range (k + 1), Real.sqrt (ρ i)) ^ 2 /
        (Real.sqrt (ρ k) * (Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i))) := by
    rw [appaSppaB_def, Finset.sum_range_succ]
    field_simp [hr.ne', hd.ne']
    nlinarith [hsq]
  rw [hb1, appaSppaC_def]
  field_simp [hr.ne', hd.ne', hs.ne']
  nlinarith [hsq]

/-- Positivity of the SPPA parameter triple `(appaSppaA ρ, appaSppaB ρ, appaSppaC ρ)`. -/
theorem isSPPAParamSeq_appaSppa {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) :
    IsSPPAParamSeq (appaSppaA ρ) (appaSppaB ρ) (appaSppaC ρ) := by
  rw [isSPPAParamSeq_iff]
  refine ⟨?_, ?_, fun k hk ↦ ⟨?_, ?_⟩, fun k ↦ ?_⟩
  · rw [appaSppaA_def]
    exact mul_nonneg (half_pos (Real.sqrt_pos.2 (hρ 0))).le (appaSppa_denom_pos hρ 0).le
  · rw [appaSppaB_def, Finset.range_zero, Finset.sum_empty]
    simp
  · rw [appaSppaA_def]
    exact mul_pos (half_pos (Real.sqrt_pos.2 (hρ k))) (appaSppa_denom_pos hρ k)
  · rw [appaSppaB_def]
    have hs : 0 < ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
      Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.2 (hρ i)) ⟨0, Finset.mem_range.2 hk⟩
    exact div_pos (sq_pos_of_pos hs)
      (mul_pos (Real.sqrt_pos.2 (hρ k)) (appaSppa_denom_pos hρ k))
  · rw [appaSppaC_def]
    have hs : 0 < ∑ i ∈ Finset.range (k + 1), Real.sqrt (ρ i) := by
      rw [Finset.sum_range_succ]
      linarith [Real.sqrt_pos.2 (hρ k), appaSppa_sum_nonneg ρ k]
    exact div_pos (mul_pos (Real.sqrt_pos.2 (hρ k)) (sq_pos_of_pos hs))
      (appaSppa_denom_pos hρ k)

/-- Weight factorization `appaSppaBigA ρ k = appaSppaA ρ k * appaSppaB ρ k`. -/
theorem appaSppaBigA_eq_mul {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (k : ℕ) :
    appaSppaBigA ρ k = appaSppaA ρ k * appaSppaB ρ k := by
  have hr : 0 < Real.sqrt (ρ k) := Real.sqrt_pos.2 (hρ k)
  have hd : 0 < Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
    appaSppa_denom_pos hρ k
  rw [appaSppaBigA_def, appaSppaA_def, appaSppaB_def]
  field_simp [hr.ne', hd.ne']

/-- First-difference identity `appaSppaBigA ρ (k + 1) - appaSppaBigA ρ k = appaSppaA ρ k`. -/
theorem appaSppaBigA_succ_sub (ρ : ℕ → ℝ) (k : ℕ) :
    appaSppaBigA ρ (k + 1) - appaSppaBigA ρ k = appaSppaA ρ k := by
  rw [appaSppaBigA_def, appaSppaBigA_def, appaSppaA_def, Finset.sum_range_succ]
  ring

/-- Proximal damping lower bound `appaSppaA ρ k / 2 ≤ appaSppaC ρ k`. -/
theorem appaSppa_half_a_le_c {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) (k : ℕ) :
    appaSppaA ρ k / 2 ≤ appaSppaC ρ k := by
  have hr : 0 < Real.sqrt (ρ k) := Real.sqrt_pos.2 (hρ k)
  have hd : 0 < Real.sqrt (ρ k) + 2 * ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
    appaSppa_denom_pos hρ k
  rw [appaSppaA_def, appaSppaC_def, div_le_div_iff₀ (by norm_num) hd, Finset.sum_range_succ]
  set S := ∑ i ∈ Finset.range k, Real.sqrt (ρ i)
  have hS : 0 ≤ S := appaSppa_sum_nonneg ρ k
  nlinarith [sq_nonneg (Real.sqrt (ρ k))]

section HAppaEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **SPPA realization of Güler's accelerated PPA rate.** For any `hL : IsPosDefOp L`, closed
proper convex `f` with nonempty minimizer set, finite initial point `f x₀ ≠ ⊤`, positive `ρ`, and
`k ≥ 1`,
`(f (sppaX L f (appaSppaA ρ) (appaSppaB ρ) (appaSppaC ρ) x₀ k)).toReal - minValue f ≤
  distL L x₀ (minimizerSet f) ^ 2 / (∑ i ∈ Finset.range k, √(ρ i)) ^ 2`. -/
theorem sppa_appa_rate_bound {L : H →L[ℝ] H} {f : H → EReal}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (f (sppaX L f (appaSppaA ρ) (appaSppaB ρ) (appaSppaC ρ) x₀ k)).toReal - minValue f ≤
      distL L x₀ (minimizerSet f) ^ 2 / (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := by
  have hparam := isSPPAParamSeq_appaSppa hρ
  have hrate := sppa_rate_bound hL hf hΩ hparam (appaSppaBigA_eq_mul hρ)
    (fun j ↦ by rw [appaSppaBigA_succ_sub]; exact hparam.a_nonneg j)
    (fun j ↦ by rw [appaSppaBigA_succ_sub]) (appaSppa_half_a_le_c hρ) hx₀ hk
  have hA0 : appaSppaBigA ρ 0 = 0 := by simp [appaSppaBigA_def]
  have h2Ak : 2 * appaSppaBigA ρ k = (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := by
    rw [appaSppaBigA_def]; ring
  rw [hA0, zero_div, zero_mul, zero_add, h2Ak] at hrate
  exact hrate

private lemma guler_rhs_split {A S f₀ fStar d₀ : ℝ} (hA : A ≠ 0) (hS : S ≠ 0) :
    (4 / (A * S ^ 2)) * (f₀ - fStar + (A / 2) * d₀ ^ 2) =
      (4 / (A * S ^ 2)) * (f₀ - fStar) + 2 * (d₀ ^ 2 / S ^ 2) := by
  field_simp [hA, hS]; ring

omit [CompleteSpace H] in
/-- **Dominance of the SPPA rate bound over Güler's APPA rate bound.** For any `f ∈ Γ₀(H)` with
nonempty minimizer set, `f x₀ ≠ ⊤`, `0 < A` (in particular `0 < A ≤ 2`), positive `ρ`, and
`k ≥ 1`, the SPPA bound is at most Güler's bound. -/
theorem sppa_appa_rate_le_guler {f : H → EReal}
    (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {A : ℝ} (hA : 0 < A)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) {k : ℕ} (hk : 1 ≤ k) :
    distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 /
        (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 ≤
      (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
        ((f x₀).toReal - minValue f +
          (A / 2) * distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2) := by
  have hS : 0 < ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.2 (hρ i)) ⟨0, Finset.mem_range.2 hk⟩
  have hgap := sub_minValue_nonneg hf.isProper hΩ hx₀
  rw [guler_rhs_split hA.ne' hS.ne']
  have h1 : 0 ≤ (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
      ((f x₀).toReal - minValue f) := by positivity
  have h2 : 0 ≤ distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 /
      (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := by positivity
  linarith

omit [CompleteSpace H] in
/-- **Strict dominance of the SPPA rate bound over Güler's APPA rate bound** whenever either the
initial point is not a minimizer (`minValue f < (f x₀).toReal`) or its distance to `minimizerSet f`
is strictly positive (`0 < distL (id) x₀ (minimizerSet f)`). -/
theorem sppa_appa_rate_lt_guler {f : H → EReal}
    (hf : IsClosedProperConvex f) (hΩ : (minimizerSet f).Nonempty)
    {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {A : ℝ} (hA : 0 < A)
    {ρ : ℕ → ℝ} (hρ : ∀ i, 0 < ρ i) {k : ℕ} (hk : 1 ≤ k)
    (hstrict : 0 < distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ∨
      minValue f < (f x₀).toReal) :
    distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 /
        (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 <
      (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
        ((f x₀).toReal - minValue f +
          (A / 2) * distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2) := by
  have hS : 0 < ∑ i ∈ Finset.range k, Real.sqrt (ρ i) :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.2 (hρ i)) ⟨0, Finset.mem_range.2 hk⟩
  have hgap := sub_minValue_nonneg hf.isProper hΩ hx₀
  rw [guler_rhs_split hA.ne' hS.ne']
  rcases hstrict with hd | hf0
  · have h1 : 0 ≤ (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
        ((f x₀).toReal - minValue f) := by positivity
    have h2 : 0 < distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 /
        (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := div_pos (sq_pos_of_pos hd) (sq_pos_of_pos hS)
    linarith
  · have h1 : 0 < (4 / (A * (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2)) *
        ((f x₀).toReal - minValue f) :=
      mul_pos (div_pos (by norm_num) (mul_pos hA (sq_pos_of_pos hS))) (sub_pos.2 hf0)
    have h2 : 0 ≤ distL (ContinuousLinearMap.id ℝ H) x₀ (minimizerSet f) ^ 2 /
        (∑ i ∈ Finset.range k, Real.sqrt (ρ i)) ^ 2 := by positivity
    linarith

end HAppaEmbedding

end AppaEmbedding

end Papers.arxiv_2412_09077
