module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Bhattacharjee, Ravi Tandon, "CURATE:
   Scaling-up Differentially Private Causal Graph Discovery", arXiv:2409.19060 (v1),
   https://arxiv.org/abs/2409.19060. Original paper copyright (c) 2024 Payel Bhattacharjee,
   Ravi Tandon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19060.AdaptiveComposition
public import Papers.arxiv_2409_19060.ConstraintCurate

namespace Papers.arxiv_2409_19060

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

/-!
# Constraint-Based CURATE Optimization Problem `(2)`–`(3)` and Algorithm 1 Privacy

Formalizes Equations `(2)`–`(3)` and Algorithm 1 in Section 3.1 of Bhattacharjee and Tandon (2024),
*CURATE: Scaling-up Differentially Private Causal Graph Discovery* (`arXiv:2409.19060v1`):
- `multiOrderErrorSurrogate` `(2)`, `curateOptObjective` `(3)`, and `[0, 2]` bounds.
- Guarded `IsFeasibleCurateBudget`, zero and positive feasible witnesses, and `OPT` minimizer
  existence (`exists_curateOpt_minimizer`) via compactness.
- Algorithm 1 remaining budget invariant `adaptiveRemainingBudget_nonneg_of_feasible`.
- Callback-free `constraintCurate_cumulative_privacy` and `Bool` DP-CI instantiation
  `constraintCurate_dpCITest_cumulative_privacy`.
-/

section ErrorSurrogateObjective

/-- Multi-order surrogate error objective `(2)` (`\label{edgeerror}`, main.tex:250):
`∏_{j=i}^{d-2} q₁(j) + (1 - ∏_{j=i}^{d-2} (1 - q₂(j)))`. -/
def multiOrderErrorSurrogate (i d : ℕ) (q₁ q₂ : ℕ → ℝ) : ℝ :=
  (∏ j ∈ Finset.Icc i (d - 2), q₁ j) + (1 - ∏ j ∈ Finset.Icc i (d - 2), (1 - q₂ j))

lemma multiOrderErrorSurrogate_def (i d : ℕ) (q₁ q₂ : ℕ → ℝ) :
    multiOrderErrorSurrogate i d q₁ q₂ =
      (∏ j ∈ Finset.Icc i (d - 2), q₁ j) +
        (1 - ∏ j ∈ Finset.Icc i (d - 2), (1 - q₂ j)) := by rfl

/-- When `q₁(j), q₂(j) ∈ [0, 1]` for all `j ∈ [i, d - 2]`, `multiOrderErrorSurrogate ∈ [0, 2]`. -/
theorem multiOrderErrorSurrogate_mem_Icc {i d : ℕ} {q₁ q₂ : ℕ → ℝ}
    (hq : ∀ j ∈ Finset.Icc i (d - 2), q₁ j ∈ Set.Icc 0 1 ∧ q₂ j ∈ Set.Icc 0 1) :
    multiOrderErrorSurrogate i d q₁ q₂ ∈ Set.Icc 0 2 := by
  rw [multiOrderErrorSurrogate_def]
  have hp₁0 : 0 ≤ ∏ j ∈ Finset.Icc i (d - 2), q₁ j := Finset.prod_nonneg fun j hj ↦ (hq j hj).1.1
  have hp₁1 : (∏ j ∈ Finset.Icc i (d - 2), q₁ j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ (hq j hj).1.1) (fun j hj ↦ (hq j hj).1.2)
  have hp₂0 : 0 ≤ ∏ j ∈ Finset.Icc i (d - 2), (1 - q₂ j) :=
    Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hq j hj).2.2
  have hp₂1 : (∏ j ∈ Finset.Icc i (d - 2), (1 - q₂ j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (hq j hj).2.2)
      (fun j hj ↦ sub_le_self 1 (hq j hj).2.1)
  exact ⟨by linarith, by linarith⟩

/-- Instantiated CURATE surrogate objective `(3)` (`\label{prberreq}`, main.tex:259) as a
function of the per-order privacy budget schedule `ε : ℕ → ℝ`. -/
noncomputable def curateOptObjective (i d : ℕ) (c₁ c₂ : ℕ → ℝ) (T β₁ β₂ Δ₁ : ℝ)
    (ε : ℕ → ℝ) : ℝ :=
  multiOrderErrorSurrogate i d
    (fun j ↦ qBoundTypeI (c₁ j) T β₁ Δ₁ (ε j))
    (fun j ↦ qBoundTypeII (c₂ j) T β₂ Δ₁ (ε j))

lemma curateOptObjective_def (i d : ℕ) (c₁ c₂ : ℕ → ℝ) (T β₁ β₂ Δ₁ : ℝ) (ε : ℕ → ℝ) :
    curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ ε =
      multiOrderErrorSurrogate i d
        (fun j ↦ qBoundTypeI (c₁ j) T β₁ Δ₁ (ε j))
        (fun j ↦ qBoundTypeII (c₂ j) T β₂ Δ₁ (ε j)) := by rfl

/-- Boundedness of `curateOptObjective` in `[0, 2]` for valid parameters. -/
theorem curateOptObjective_mem_Icc {i d : ℕ} {c₁ c₂ : ℕ → ℝ} {T β₁ β₂ Δ₁ : ℝ} {ε : ℕ → ℝ}
    (hc : ∀ j ∈ Finset.Icc i (d - 2), c₁ j ∈ Set.Icc 0 1 ∧ c₂ j ∈ Set.Icc 0 1)
    (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hΔ : 0 < Δ₁)
    (hε : ∀ j ∈ Finset.Icc i (d - 2), 0 ≤ ε j) :
    curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ ε ∈ Set.Icc 0 2 := by
  rw [curateOptObjective_def]
  exact multiOrderErrorSurrogate_mem_Icc fun j hj ↦
    ⟨qBoundTypeI_mem_Icc (hc j hj).1 hT hβ₁ hΔ (hε j hj),
      qBoundTypeII_mem_Icc (hc j hj).2 hT hβ₂ hΔ (hε j hj)⟩

end ErrorSurrogateObjective

section BudgetOptimizationProblem

/-- Guarded feasibility predicate for `OPT(ε_Total^{(i)}, e_i, i)` in Equation `(3)`
(`\label{prberreq}`, main.tex:256–264). -/
def IsFeasibleCurateBudget (i d : ℕ) (t : ℕ → ℝ) (εTot δ' : ℝ) (ε : ℕ → ℝ) : Prop :=
  2 ≤ d ∧ 0 < δ' ∧ δ' < 1 ∧ (∀ j, 0 ≤ ε j) ∧
    (∀ j ∈ Finset.Icc i (d - 2), j + 1 ≤ d - 2 → ε (j + 1) ≤ ε j) ∧
    (∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (ε j) δ') ≤ εTot

lemma isFeasibleCurateBudget_def (i d : ℕ) (t : ℕ → ℝ) (εTot δ' : ℝ) (ε : ℕ → ℝ) :
    IsFeasibleCurateBudget i d t εTot δ' ε =
      (2 ≤ d ∧ 0 < δ' ∧ δ' < 1 ∧ (∀ j, 0 ≤ ε j) ∧
        (∀ j ∈ Finset.Icc i (d - 2), j + 1 ≤ d - 2 → ε (j + 1) ≤ ε j) ∧
        (∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (ε j) δ') ≤ εTot) := by rfl

@[simp]
lemma isFeasibleCurateBudget_iff (i d : ℕ) (t : ℕ → ℝ) (εTot δ' : ℝ) (ε : ℕ → ℝ) :
    IsFeasibleCurateBudget i d t εTot δ' ε ↔
      2 ≤ d ∧ 0 < δ' ∧ δ' < 1 ∧ (∀ j, 0 ≤ ε j) ∧
        (∀ j ∈ Finset.Icc i (d - 2), j + 1 ≤ d - 2 → ε (j + 1) ≤ ε j) ∧
        (∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (ε j) δ') ≤ εTot := by rfl

/-- Non-vacuity witness: for `2 ≤ d`, `0 < δ' < 1`, and `εTot ≥ 0`, `fun _ ↦ 0` is feasible. -/
theorem zero_isFeasibleCurateBudget {i d : ℕ} {t : ℕ → ℝ} {εTot δ' : ℝ}
    (hd : 2 ≤ d) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hεTot : 0 ≤ εTot) :
    IsFeasibleCurateBudget i d t εTot δ' (fun _ ↦ 0) := by
  rw [isFeasibleCurateBudget_iff]
  refine ⟨hd, hδ'0, hδ'1, fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
  simp [hεTot]

/-- Strictly positive feasible witness: whenever `εTot > 0`, `2 ≤ d`, `0 < δ' < 1`, and
`0 ≤ t j` on `[i, d - 2]`, there exists an everywhere strictly positive feasible schedule. -/
theorem exists_pos_isFeasibleCurateBudget {i d : ℕ} {t : ℕ → ℝ} {εTot δ' : ℝ}
    (hd : 2 ≤ d) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hεTot : 0 < εTot)
    (ht : ∀ j ∈ Finset.Icc i (d - 2), 0 ≤ t j) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ IsFeasibleCurateBudget i d t εTot δ' ε := by
  let denom : ℝ :=
    1 + ∑ j ∈ Finset.Icc i (d - 2), (t j + Real.sqrt (2 * Real.log (1 / δ') * t j))
  let c : ℝ := min 1 (εTot / denom)
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.Icc i (d - 2), (t j + Real.sqrt (2 * Real.log (1 / δ') * t j)) :=
    Finset.sum_nonneg fun j hj ↦ add_nonneg (ht j hj) (Real.sqrt_nonneg _)
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
  have hc_pos : 0 < c := lt_min zero_lt_one (div_pos hεTot hdenom_pos)
  have hc_sq_le : c ^ 2 ≤ c := by nlinarith [min_le_left 1 (εTot / denom), hc_pos]
  refine ⟨fun _ ↦ c, fun _ ↦ hc_pos, ?_⟩
  rw [isFeasibleCurateBudget_iff]
  refine ⟨hd, hδ'0, hδ'1, fun _ ↦ hc_pos.le, fun _ _ _ ↦ le_rfl, ?_⟩
  have hterm : ∀ j ∈ Finset.Icc i (d - 2),
      orderCurateEps (t j) c δ' ≤ c * (t j + Real.sqrt (2 * Real.log (1 / δ') * t j)) := by
    intro j hj
    rw [orderCurateEps_eq_mul_sqrt (ht j hj) hc_pos.le hδ'0 hδ'1.le]
    have hsq : t j * c ^ 2 ≤ c * t j := by
      rw [mul_comm (t j)]; exact mul_le_mul_of_nonneg_right hc_sq_le (ht j hj)
    rw [show Real.sqrt (2 * t j * Real.log (1 / δ')) =
        Real.sqrt (2 * Real.log (1 / δ') * t j) by ring_nf]
    exact (add_le_add hsq le_rfl).trans_eq (by ring)
  calc
    ∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) c δ'
      ≤ ∑ j ∈ Finset.Icc i (d - 2),
          c * (t j + Real.sqrt (2 * Real.log (1 / δ') * t j)) := Finset.sum_le_sum hterm
    _ = c * ∑ j ∈ Finset.Icc i (d - 2), (t j + Real.sqrt (2 * Real.log (1 / δ') * t j)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ c * denom := mul_le_mul_of_nonneg_left (by dsimp [denom]; linarith) hc_pos.le
    _ ≤ (εTot / denom) * denom := mul_le_mul_of_nonneg_right (min_le_right _ _) hdenom_pos.le
    _ = εTot := div_mul_cancel₀ εTot hdenom_pos.ne'

private def curateExt (i d : ℕ) (hd : 2 ≤ d) (v : Fin (d - 1 - i) → ℝ) (j : ℕ) : ℝ :=
  if h : i ≤ j ∧ j ≤ d - 2 then v ⟨j - i, by omega⟩ else 0

private lemma curateExt_apply_mem {i d : ℕ} (hd : 2 ≤ d) (v : Fin (d - 1 - i) → ℝ)
    {j : ℕ} (hj : j ∈ Finset.Icc i (d - 2)) :
    curateExt i d hd v j = v ⟨j - i, by have := Finset.mem_Icc.mp hj; omega⟩ := by
  have hj' := Finset.mem_Icc.mp hj; simp [curateExt, hj'.1, hj'.2]

private lemma curateExt_apply_not_mem {i d : ℕ} (hd : 2 ≤ d) (v : Fin (d - 1 - i) → ℝ)
    {j : ℕ} (hj : j ∉ Finset.Icc i (d - 2)) : curateExt i d hd v j = 0 := by
  simp [curateExt, show ¬ (i ≤ j ∧ j ≤ d - 2) from fun h ↦ hj (Finset.mem_Icc.mpr h)]

private lemma continuous_curateExt_coord (i d : ℕ) (hd : 2 ≤ d) (j : ℕ) :
    Continuous (fun v : Fin (d - 1 - i) → ℝ ↦ curateExt i d hd v j) := by
  by_cases h : i ≤ j ∧ j ≤ d - 2
  · rw [show (fun v : Fin (d - 1 - i) → ℝ ↦ curateExt i d hd v j) =
      fun v ↦ v ⟨j - i, by omega⟩ by ext v; simp [curateExt, h]]
    exact continuous_apply _
  · rw [show (fun v : Fin (d - 1 - i) → ℝ ↦ curateExt i d hd v j) = fun _ ↦ 0 by
      ext v; simp [curateExt, h]]
    exact continuous_const

private lemma continuous_orderCurateEps (t δ' : ℝ) :
    Continuous (fun x : ℝ ↦ orderCurateEps t x δ') := by
  rw [show (fun x : ℝ ↦ orderCurateEps t x δ') =
      fun x ↦ t * x ^ 2 + Real.sqrt (2 * Real.log (1 / δ') * t * x ^ 2) by
    ext x; rw [orderCurateEps_def]]
  exact (continuous_const.mul (continuous_id.pow 2)).add
    ((continuous_const.mul (continuous_id.pow 2)).sqrt)

private lemma continuous_curateOptObjective_ext (i d : ℕ) (hd : 2 ≤ d)
    (c₁ c₂ : ℕ → ℝ) (T β₁ β₂ Δ₁ : ℝ) :
    Continuous (fun v : Fin (d - 1 - i) → ℝ ↦
      curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ (curateExt i d hd v)) := by
  simp only [curateOptObjective_def, multiOrderErrorSurrogate_def]
  refine Continuous.add (continuous_finsetProd _ fun j _ ↦ ?_)
    (continuous_const.sub (continuous_finsetProd _ fun j _ ↦ ?_))
  · have hq₁ : Continuous (fun x : ℝ ↦ qBoundTypeI (c₁ j) T β₁ Δ₁ x) := by
      rw [show (fun x : ℝ ↦ qBoundTypeI (c₁ j) T β₁ Δ₁ x) =
          fun x ↦ c₁ j / 2 + (1 / 2) * Real.exp (-T * β₁ * x / Δ₁) by
        ext x; rw [qBoundTypeI_def]]
      exact continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const Δ₁)))
    exact hq₁.comp (continuous_curateExt_coord i d hd j)
  · have hq₂ : Continuous (fun x : ℝ ↦ 1 - qBoundTypeII (c₂ j) T β₂ Δ₁ x) := by
      rw [show (fun x : ℝ ↦ 1 - qBoundTypeII (c₂ j) T β₂ Δ₁ x) =
          fun x ↦ 1 - (c₂ j / 2 + (1 / 2) * Real.exp (-T * β₂ * x / Δ₁)) by
        ext x; rw [qBoundTypeII_def]]
      exact continuous_const.sub (continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const Δ₁))))
    exact hq₂.comp (continuous_curateExt_coord i d hd j)

/-- **Existence of an `OPT` Minimizer** (Equation `(3)`, main.tex:256–264):
under valid CURATE parameters, `curateOptObjective` attains a global minimum on
`IsFeasibleCurateBudget i d t εTot δ'`, with objective value in `[0, 2]`. -/
theorem exists_curateOpt_minimizer {i d : ℕ} {t c₁ c₂ : ℕ → ℝ} {T β₁ β₂ Δ₁ εTot δ' : ℝ}
    (hd : 2 ≤ d) (hi : i ≤ d - 2) (hεTot : 0 ≤ εTot) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hT : 0 ≤ T) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hΔ : 0 < Δ₁)
    (hc : ∀ j ∈ Finset.Icc i (d - 2), c₁ j ∈ Set.Icc 0 1 ∧ c₂ j ∈ Set.Icc 0 1)
    (ht : ∀ j ∈ Finset.Icc i (d - 2), 0 ≤ t j) (hti : 0 < t i) :
    ∃ εStar : ℕ → ℝ,
      IsFeasibleCurateBudget i d t εTot δ' εStar ∧
        (∀ ε, IsFeasibleCurateBudget i d t εTot δ' ε →
          curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ εStar ≤
            curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ ε) ∧
        curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ εStar ∈ Set.Icc 0 2 := by
  let B : ℝ := Real.sqrt (εTot / t i)
  let box : Set (Fin (d - 1 - i) → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 B)
  let F₁ : Set (Fin (d - 1 - i) → ℝ) := ⋂ j : ℕ, {v | 0 ≤ curateExt i d hd v j}
  let F₂ : Set (Fin (d - 1 - i) → ℝ) :=
    ⋂ j ∈ Finset.Icc i (d - 2),
      ⋂ (_ : j + 1 ≤ d - 2), {v | curateExt i d hd v (j + 1) ≤ curateExt i d hd v j}
  let F₃ : Set (Fin (d - 1 - i) → ℝ) :=
    {v | (∑ j ∈ Finset.Icc i (d - 2), orderCurateEps (t j) (curateExt i d hd v j) δ') ≤ εTot}
  have hF₁ : IsClosed F₁ :=
    isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_curateExt_coord i d hd j)
  have hF₂ : IsClosed F₂ := isClosed_biInter fun j _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_curateExt_coord i d hd (j + 1)) (continuous_curateExt_coord i d hd j)
  have hF₃ : IsClosed F₃ := isClosed_le (continuous_finsetSum _ fun j _ ↦
    (continuous_orderCurateEps (t j) δ').comp (continuous_curateExt_coord i d hd j))
    continuous_const
  let S : Set (Fin (d - 1 - i) → ℝ) := box ∩ (F₁ ∩ (F₂ ∩ F₃))
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (hF₁.inter (hF₂.inter hF₃))
  have hzero_ext : curateExt i d hd (fun _ ↦ 0) = fun _ ↦ 0 := by
    ext j; by_cases h : i ≤ j ∧ j ≤ d - 2 <;> simp [curateExt, h]
  have hS_nonempty : S.Nonempty := by
    have hzero := (isFeasibleCurateBudget_iff _ _ _ _ _ _).mp
      (zero_isFeasibleCurateBudget (i := i) (t := t) hd hδ'0 hδ'1 hεTot)
    refine ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, Real.sqrt_nonneg _⟩, ?_, ?_, ?_⟩
    · simp [F₁, hzero_ext]
    · simp only [F₂, Set.mem_iInter, Set.mem_ofPred_eq, hzero_ext]; exact fun _ _ _ ↦ le_rfl
    · simpa [F₃, hzero_ext] using hzero.2.2.2.2.2
  obtain ⟨vStar, hvStar, hvMin⟩ := hS_compact.exists_isMinOn hS_nonempty
    (continuous_curateOptObjective_ext i d hd c₁ c₂ T β₁ β₂ Δ₁).continuousOn
  have hvStar_feas : IsFeasibleCurateBudget i d t εTot δ' (curateExt i d hd vStar) := by
    rw [isFeasibleCurateBudget_iff]
    exact ⟨hd, hδ'0, hδ'1, fun j ↦ Set.mem_iInter.mp hvStar.2.1 j,
      fun j hj hle ↦ Set.mem_iInter.mp (Set.mem_iInter.mp
        (Set.mem_iInter.mp hvStar.2.2.1 j) hj) hle, hvStar.2.2.2⟩
  refine ⟨curateExt i d hd vStar, hvStar_feas, ?_, ?_⟩
  · intro ε hε
    have hε' := (isFeasibleCurateBudget_iff _ _ _ _ _ _).mp hε
    have hanti_i : ∀ k : ℕ, i + k ≤ d - 2 → ε (i + k) ≤ ε i := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hk_mem : i + k ∈ Finset.Icc i (d - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (hε'.2.2.2.2.1 (i + k) hk_mem (by omega)).trans (ih (by omega))
    have hi_le : orderCurateEps (t i) (ε i) δ' ≤ εTot :=
      sum_orderCurateEps_le_of_budget ht hε'.2.2.2.2.2 (Finset.left_mem_Icc.mpr hi)
    have hsq_le : (ε i) ^ 2 ≤ εTot / t i := by
      rw [orderCurateEps_def] at hi_le
      exact (le_div_iff₀' hti).mpr
        (by linarith [Real.sqrt_nonneg (2 * Real.log (1 / δ') * t i * (ε i) ^ 2)])
    let v : Fin (d - 1 - i) → ℝ := fun r ↦ ε (i + r.1)
    have hv_eq : ∀ j ∈ Finset.Icc i (d - 2), curateExt i d hd v j = ε j := fun j hj ↦ by
      rw [curateExt_apply_mem hd v hj]; simp only [v]; congr 1
      have := Finset.mem_Icc.mp hj; omega
    have hv_S : v ∈ S := by
      refine ⟨fun r _ ↦ ⟨hε'.2.2.2.1 _,
        (hanti_i r.1 (by omega)).trans (Real.le_sqrt_of_sq_le hsq_le)⟩, ?_, ?_, ?_⟩
      · rw [Set.mem_iInter]; intro j; by_cases hj : j ∈ Finset.Icc i (d - 2)
        · simp [hv_eq j hj, hε'.2.2.2.1 j]
        · simp [curateExt_apply_not_mem hd v hj]
      · simp only [F₂, Set.mem_iInter, Set.mem_ofPred_eq]; intro j hj hle
        rw [hv_eq (j + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, hle⟩),
          hv_eq j hj]
        exact hε'.2.2.2.2.1 j hj hle
      · simp only [F₃, Set.mem_ofPred_eq]
        rw [Finset.sum_congr rfl fun j hj ↦ congrArg (fun x ↦ orderCurateEps (t j) x δ')
          (hv_eq j hj)]
        exact hε'.2.2.2.2.2
    have hobj_eq : curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ (curateExt i d hd v) =
        curateOptObjective i d c₁ c₂ T β₁ β₂ Δ₁ ε := by
      simp only [curateOptObjective_def, multiOrderErrorSurrogate_def]
      rw [Finset.prod_congr rfl fun j hj ↦ congrArg (qBoundTypeI (c₁ j) T β₁ Δ₁) (hv_eq j hj),
        Finset.prod_congr rfl fun j hj ↦
          congrArg (fun x ↦ 1 - qBoundTypeII (c₂ j) T β₂ Δ₁ x) (hv_eq j hj)]
    exact (hvMin hv_S).trans_eq hobj_eq
  · exact curateOptObjective_mem_Icc hc hT hβ₁ hβ₂ hΔ
      fun j _ ↦ ((isFeasibleCurateBudget_iff _ _ _ _ _ _).mp hvStar_feas).2.2.2.1 j

end BudgetOptimizationProblem

section Algorithm1RemainingBudget

/-- Recursive remaining budget `ε_Total^{(k)}` in Algorithm 1 (`\label{online_CURATE_algo}`,
main.tex:290–305): `ε_Total - ∑_{j < k} orderCurateEps (t j) (εExec j) δ'`. -/
noncomputable def adaptiveRemainingBudget (εTot δ' : ℝ) (t εExec : ℕ → ℝ) (k : ℕ) : ℝ :=
  εTot - ∑ j ∈ Finset.range k, orderCurateEps (t j) (εExec j) δ'

lemma adaptiveRemainingBudget_def (εTot δ' : ℝ) (t εExec : ℕ → ℝ) (k : ℕ) :
    adaptiveRemainingBudget εTot δ' t εExec k =
      εTot - ∑ j ∈ Finset.range k, orderCurateEps (t j) (εExec j) δ' := by rfl

@[simp]
theorem adaptiveRemainingBudget_zero (εTot δ' : ℝ) (t εExec : ℕ → ℝ) :
    adaptiveRemainingBudget εTot δ' t εExec 0 = εTot := by rw [adaptiveRemainingBudget_def]; simp

theorem adaptiveRemainingBudget_succ (εTot δ' : ℝ) (t εExec : ℕ → ℝ) (k : ℕ) :
    adaptiveRemainingBudget εTot δ' t εExec (k + 1) =
      remainingBudgetNext (adaptiveRemainingBudget εTot δ' t εExec k) (t k) (εExec k) δ' := by
  rw [adaptiveRemainingBudget_def, remainingBudgetNext_def, adaptiveRemainingBudget_def,
    Finset.sum_range_succ]; ring

/-- **Algorithm 1 Adaptive Budget Invariant** (`\label{online_CURATE_algo}`, main.tex:293–306):
when `2 ≤ d`, `0 < δ' < 1`, `εTot ≥ 0`, and each `εPlan i` is feasible for `ε_Total^{(i)}`,
the remaining budget stays nonnegative for all `k ≤ d - 1`, cumulative leakage never exceeds
`εTot`, and each executed leakage matches `t j * (εPlan j j)^2 + εPlan j j * √(2 t_j log(1/δ'))`. -/
theorem adaptiveRemainingBudget_nonneg_of_feasible {d : ℕ} {t : ℕ → ℝ} {εPlan : ℕ → ℕ → ℝ}
    {εTot δ' : ℝ}
    (hd : 2 ≤ d) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hεTot : 0 ≤ εTot)
    (ht : ∀ j ≤ d - 2, 0 ≤ t j)
    (hfeas : ∀ i ≤ d - 2,
      IsFeasibleCurateBudget i d t
        (adaptiveRemainingBudget εTot δ' t (fun j ↦ εPlan j j) i) δ' (εPlan i)) :
    ∀ k ≤ d - 1,
      0 ≤ adaptiveRemainingBudget εTot δ' t (fun j ↦ εPlan j j) k ∧
        (∑ j ∈ Finset.range k, orderCurateEps (t j) (εPlan j j) δ' ≤ εTot) ∧
        (∀ j ∈ Finset.range k,
          orderCurateEps (t j) (εPlan j j) δ' =
            t j * (εPlan j j) ^ 2 +
              (εPlan j j) * Real.sqrt (2 * t j * Real.log (1 / δ'))) := by
  intro k hk
  induction k with
  | zero => simp [hεTot]
  | succ k ih =>
    have hk_le : k ≤ d - 2 := by omega
    have ih' := ih (Nat.le_of_succ_le hk)
    have hfk := (isFeasibleCurateBudget_iff _ _ _ _ _ _).mp (hfeas k hk_le)
    have hrem_succ : 0 ≤ adaptiveRemainingBudget εTot δ' t (fun j ↦ εPlan j j) (k + 1) := by
      rw [adaptiveRemainingBudget_succ]
      exact remainingBudgetNext_nonneg_of_budget hd hk_le
        (fun j hj ↦ ht j (Finset.mem_Icc.mp hj).2) hfk.2.2.2.2.2
    refine ⟨hrem_succ, ?_, ?_⟩
    · rw [adaptiveRemainingBudget_def, sub_nonneg] at hrem_succ; exact hrem_succ
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hj_k | rfl
      · exact ih'.2.2 j (Finset.mem_range.mpr hj_k)
      · exact orderCurateEps_eq_mul_sqrt (ht j hk_le) (hfk.2.2.2.1 j) hδ'0 hδ'1.le

end Algorithm1RemainingBudget

section Algorithm1CumulativePrivacy

/-- Per-order adaptive sequence of `tNat j` conditional independence tests in constraint-based
CURATE, sequentially executing `tNat j` test steps given `D` and prior orders `prevO`. -/
noncomputable def orderCurateMechanism {Z W : Type*} [MeasurableSpace W] {n : ℕ}
    (tNat : ℕ → ℕ)
    (K : (j r : ℕ) → (Fin n → Z) → OrderHistory (fun j ↦ Fin (tNat j) → W) j →
      (Fin r → W) → Measure W)
    (j : ℕ) (D : Fin n → Z)
    (prevO : OrderHistory (fun j ↦ Fin (tNat j) → W) j) :
    Measure (Fin (tNat j) → W) :=
  composeAdaptiveK (tNat j) (fun r D' prevT ↦ K j r D' prevO prevT) D

lemma orderCurateMechanism_def {Z W : Type*} [MeasurableSpace W] {n : ℕ}
    (tNat : ℕ → ℕ)
    (K : (j r : ℕ) → (Fin n → Z) → OrderHistory (fun j ↦ Fin (tNat j) → W) j →
      (Fin r → W) → Measure W)
    (j : ℕ) (D : Fin n → Z)
    (prevO : OrderHistory (fun j ↦ Fin (tNat j) → W) j) :
    orderCurateMechanism tNat K j D prevO =
      composeAdaptiveK (tNat j) (fun r D' prevT ↦ K j r D' prevO prevT) D := by rfl

private lemma measurable_finSnoc_pair {W : Type*} [MeasurableSpace W] {k : ℕ} :
    Measurable (fun q : (Fin k → W) × W ↦
      Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) q.1 q.2) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  refine Fin.lastCases ?_ ?_ r
  · simp only [Fin.snoc_last]; exact measurable_snd
  · intro j; simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

private lemma composeAdaptiveK_zero_eq {Z W : Type*} [MeasurableSpace W] {n : ℕ}
    (K : (j : ℕ) → (Fin n → Z) → (Fin j → W) → Measure W) (D : Fin n → Z) :
    composeAdaptiveK 0 K D = Measure.dirac (fun r : Fin 0 ↦ Fin.elim0 r) :=
  composeAdaptiveOrders_zero (fun _ ↦ W) K D

private lemma composeAdaptiveK_succ_eq {Z W : Type*} [MeasurableSpace W] {n : ℕ}
    (k : ℕ) (K : (j : ℕ) → (Fin n → Z) → (Fin j → W) → Measure W) (D : Fin n → Z) :
    composeAdaptiveK (k + 1) K D = (composeAdaptiveK k K D).bind fun prev ↦
      (K k D prev).map (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) prev) :=
  composeAdaptiveOrders_succ (fun _ ↦ W) k K D

private lemma composeAdaptiveK_isProbabilityMeasure_at {α Z W : Type*}
    [MeasurableSpace W] {n : ℕ} (k : ℕ)
    (K' : α → (r : ℕ) → (Fin n → Z) → (Fin r → W) → Measure W) (D : Fin n → Z)
    (hKm : ∀ r < k, ∀ a, Measurable (fun prevT ↦ K' a r D prevT))
    (hProb : ∀ r < k, ∀ a prevT, IsProbabilityMeasure (K' a r D prevT)) (a : α) :
    IsProbabilityMeasure (composeAdaptiveK k (K' a) D) := by
  induction k with
  | zero => rw [composeAdaptiveK_zero_eq]; infer_instance
  | succ k ih =>
    have hμ : IsProbabilityMeasure (composeAdaptiveK k (K' a) D) :=
      ih (fun r hr ↦ hKm r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ hProb r (Nat.lt_succ_of_lt hr))
    have hm := measurable_map_finSnoc (Y := fun _ ↦ W)
      (hKm k (Nat.lt_succ_self k) a) (hProb k (Nat.lt_succ_self k) a)
    refine ⟨?_⟩
    rw [composeAdaptiveK_succ_eq, Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
    have huniv : ∀ prev : Fin k → W,
        ((K' a k D prev).map (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) prev)) Set.univ = 1 := by
      intro prev
      have _ := hProb k (Nat.lt_succ_self k) a prev
      have hsn : Measurable (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) prev) :=
        measurable_finSnoc_pair.comp measurable_prodMk_left
      rw [Measure.map_apply hsn MeasurableSet.univ]; simp
    simp [huniv]

/-- Parametric measurability of `k`-step adaptive composition: whenever `K'` is jointly measurable
in `(a, prevT)` and probability-valued at every step `r < k`, `a ↦ composeAdaptiveK k (K' a) D`
is measurable. -/
theorem measurable_composeAdaptiveK_param {α Z W : Type*}
    [MeasurableSpace α] [MeasurableSpace W] {n : ℕ} (k : ℕ)
    (K' : α → (r : ℕ) → (Fin n → Z) → (Fin r → W) → Measure W) (D : Fin n → Z)
    (hKm : ∀ r < k, Measurable (Function.uncurry (fun a prevT ↦ K' a r D prevT)))
    (hProb : ∀ r < k, ∀ a prevT, IsProbabilityMeasure (K' a r D prevT)) :
    Measurable (fun a ↦ composeAdaptiveK k (K' a) D) := by
  induction k with
  | zero =>
    rw [show (fun a : α ↦ composeAdaptiveK 0 (K' a) D) = fun _ ↦
      Measure.dirac (fun r : Fin 0 ↦ Fin.elim0 r) by ext a E _; rw [composeAdaptiveK_zero_eq]]
    exact measurable_const
  | succ k ih =>
    have hKm_k : ∀ r < k, Measurable (Function.uncurry (fun a prevT ↦ K' a r D prevT)) :=
      fun r hr ↦ hKm r (Nat.lt_succ_of_lt hr)
    have hProb_k : ∀ r < k, ∀ a prevT, IsProbabilityMeasure (K' a r D prevT) :=
      fun r hr ↦ hProb r (Nat.lt_succ_of_lt hr)
    let H : ProbabilityTheory.Kernel α (Fin k → W) :=
      ⟨fun a ↦ composeAdaptiveK k (K' a) D, ih hKm_k hProb_k⟩
    have _ : ProbabilityTheory.IsMarkovKernel H := ⟨composeAdaptiveK_isProbabilityMeasure_at
      k K' D (fun r hr _ ↦ (hKm_k r hr).comp measurable_prodMk_left) hProb_k⟩
    let K_step : ProbabilityTheory.Kernel (α × (Fin k → W)) W :=
      ⟨Function.uncurry (fun a prevT ↦ K' a k D prevT), hKm k (Nat.lt_succ_self k)⟩
    have _ : ProbabilityTheory.IsMarkovKernel K_step :=
      ⟨fun p ↦ hProb k (Nat.lt_succ_self k) p.1 p.2⟩
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    let g : (Fin k → W) × W → (Fin (k + 1) → W) :=
      fun q ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) q.1 q.2
    have hg : Measurable g := measurable_finSnoc_pair
    let ind : (α × (Fin k → W)) × W → ℝ≥0∞ :=
      fun q ↦ (g ⁻¹' E).indicator (1 : (Fin k → W) × W → ℝ≥0∞) (q.1.2, q.2)
    have hind_meas : Measurable ind :=
      (measurable_const.indicator (hg hE)).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hstep_meas : Measurable (fun p : α × (Fin k → W) ↦
        ((K' p.1 k D p.2).map (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) p.2)) E) := by
      have heq : (fun p : α × (Fin k → W) ↦
          ((K' p.1 k D p.2).map (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) p.2)) E) =
          fun p ↦ ∫⁻ w, ind (p, w) ∂(K_step p) := by
        ext p
        rw [show (K' p.1 k D p.2).map (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) p.2) =
            (K' p.1 k D p.2).map (g ∘ Prod.mk p.2) from rfl,
          Measure.map_apply (hg.comp measurable_prodMk_left) hE]
        have hpre : (fun w : W ↦ ind (p, w)) =
            ((g ∘ Prod.mk p.2) ⁻¹' E).indicator (1 : W → ℝ≥0∞) := by
          ext w; by_cases hw : g (p.2, w) ∈ E <;> simp [ind, hw]
        rw [hpre, lintegral_indicator (hg.comp measurable_prodMk_left hE)]
        dsimp [K_step, Function.uncurry]; simp
      rw [heq]; exact hind_meas.lintegral_kernel_prod_right
    have heq_bind : (fun a : α ↦ composeAdaptiveK (k + 1) (K' a) D E) = fun a ↦
        ∫⁻ prevT, ((K' a k D prevT).map
          (Fin.snoc (α := fun _ : Fin (k + 1) ↦ W) prevT)) E ∂(H a) := by
      ext a
      have hm_a : Measurable (fun prevT : Fin k → W ↦ K' a k D prevT) :=
        (hKm k (Nat.lt_succ_self k)).comp measurable_prodMk_left
      have hm_step := measurable_map_finSnoc (Y := fun _ ↦ W) hm_a (hProb k (Nat.lt_succ_self k) a)
      rw [composeAdaptiveK_succ_eq, Measure.bind_apply hE hm_step.aemeasurable]
      rfl
    rw [heq_bind]; exact hstep_meas.lintegral_kernel_prod_right

/-- **Cumulative Differential Privacy of Constraint-Based CURATE** (Section 3.1, main.tex:228–229,
Figure 2 `\label{curate_composition}`, Algorithm 1 `\label{online_CURATE_algo}`, main.tex:305–310):
if at every order `j ∈ [0, m]` (`m ≤ d - 2`, `2 ≤ d`) each of the `tNat j` adaptive CI tests is
jointly measurable in `(prevO, prevT)`, probability-valued, and pure `(ε j)`-DP (`ε j ≥ 0`), then
under the Advanced-Composition budget constraints (`0 < δ' ≤ 1`), the joint multi-order execution
satisfies `(εTot, δTot)`-differential privacy. -/
theorem constraintCurate_cumulative_privacy {Z W : Type*} [MeasurableSpace W] {n d m : ℕ}
    (tNat : ℕ → ℕ)
    (K : (j r : ℕ) → (Fin n → Z) → OrderHistory (fun j ↦ Fin (tNat j) → W) j →
      (Fin r → W) → Measure W)
    {ε : ℕ → ℝ} {δ' εTot δTot : ℝ}
    (hd : 2 ≤ d) (hm : m ≤ d - 2) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hKm : ∀ j ∈ Finset.Icc 0 m, ∀ r < tNat j, ∀ D,
      Measurable (Function.uncurry (fun prevO prevT ↦ K j r D prevO prevT)))
    (hProb : ∀ j ∈ Finset.Icc 0 m, ∀ r < tNat j, ∀ D prevO prevT,
      IsProbabilityMeasure (K j r D prevO prevT))
    (hDP : ∀ j ∈ Finset.Icc 0 m, ∀ r < tNat j, ∀ prevO prevT,
      IsPureDPMechanism (fun D ↦ K j r D prevO prevT) (ε j))
    (hε : ∀ j ∈ Finset.Icc 0 m, 0 ≤ ε j)
    (hEpsBud : ∑ j ∈ Finset.Icc 0 (d - 2), orderCurateEps (tNat j : ℝ) (ε j) δ' ≤ εTot)
    (hDeltaBud : ((m + 1 : ℕ) : ℝ) * δ' ≤ δTot) :
    IsApproxDPMechanism
      (composeAdaptiveOrders (fun j ↦ Fin (tNat j) → W) (m + 1)
        (orderCurateMechanism tNat K))
      εTot δTot := by
  have hm2 : m + 2 ≤ d := Nat.add_le_of_le_sub hd hm
  have hsub : Finset.Icc 0 m ⊆ Finset.Icc 0 (d - 2) :=
    Finset.Icc_subset_Icc_right (Nat.le_sub_of_add_le hm2)
  have hMm_order :
      ∀ j ∈ Finset.Icc 0 m, ∀ D, Measurable (orderCurateMechanism tNat K j D) :=
    fun j hj D ↦ measurable_composeAdaptiveK_param (tNat j)
      (fun prevO r D' prevT ↦ K j r D' prevO prevT) D
      (fun r hr ↦ hKm j hj r hr D) (fun r hr prevO prevT ↦ hProb j hj r hr D prevO prevT)
  have hProb_order : ∀ j ∈ Finset.Icc 0 m, ∀ D prevO,
      IsProbabilityMeasure (orderCurateMechanism tNat K j D prevO) :=
    fun j hj D prevO ↦ isProbabilityMeasure_composeAdaptiveK (tNat j)
      (fun r D' prevT ↦ K j r D' prevO prevT)
      (fun r hr D' ↦ (hKm j hj r hr D').comp measurable_prodMk_left)
      (fun r hr D' prevT ↦ hProb j hj r hr D' prevO prevT) D
  have hOrderDP :
      ∀ j ∈ Finset.Icc 0 m, ∀ prevO,
        IsApproxDPMechanism (fun D ↦ orderCurateMechanism tNat K j D prevO)
          (orderCurateEps (tNat j : ℝ) (ε j) δ') δ' :=
    fun j hj prevO ↦ adaptive_pureDP_advanced_composition (tNat j)
      (fun r D' prevT ↦ K j r D' prevO prevT)
      (fun r hr D' ↦ (hKm j hj r hr D').comp measurable_prodMk_left)
      (fun r hr D' prevT ↦ hProb j hj r hr D' prevO prevT)
      (fun r hr prevT ↦ hDP j hj r hr prevO prevT) (hε j hj) hδ'0 hδ'1
  have hadapt := adaptive_multiOrder_basic_composition (fun j ↦ Fin (tNat j) → W)
    (orderCurateMechanism tNat K) hMm_order hProb_order hOrderDP
  have heps_sum :
      (∑ j ∈ Finset.Icc 0 m, orderCurateEps (tNat j : ℝ) (ε j) δ') ≤ εTot :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ ↦ orderCurateEps_nonneg (Nat.cast_nonneg (tNat j)))).trans hEpsBud
  have hdelta_sum : (∑ _j ∈ Finset.Icc 0 m, δ') ≤ δTot := by
    simpa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] using hDeltaBud
  rw [isApproxDPMechanism_iff] at hadapt ⊢
  exact hadapt.mono heps_sum hdelta_sum

/-- Randomized Laplace three-region DP-CI test kernel `dpCICurateTestK` for Algorithm 1
(`W = Bool`, Section 3.1, main.tex:231–236, 298–303). -/
noncomputable def dpCICurateTestK {Z : Type*} {n : ℕ} (tNat : ℕ → ℕ)
    (f : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (fun j ↦ Fin (tNat j) → Bool) j → (Fin r → Bool) → ℝ)
    (T β₁ β₂ Δ₁ : ℝ) (ε : ℕ → ℝ) (j r : ℕ) (D : Fin n → Z)
    (prevO : OrderHistory (fun j ↦ Fin (tNat j) → Bool) j) (prevT : Fin r → Bool) :
    Measure Bool :=
  dpCITestMeasure (f j r D prevO prevT) T β₁ β₂ Δ₁ (ε j)

lemma dpCICurateTestK_def {Z : Type*} {n : ℕ} (tNat : ℕ → ℕ)
    (f : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (fun j ↦ Fin (tNat j) → Bool) j → (Fin r → Bool) → ℝ)
    (T β₁ β₂ Δ₁ : ℝ) (ε : ℕ → ℝ) (j r : ℕ) (D : Fin n → Z)
    (prevO : OrderHistory (fun j ↦ Fin (tNat j) → Bool) j) (prevT : Fin r → Bool) :
    dpCICurateTestK tNat f T β₁ β₂ Δ₁ ε j r D prevO prevT =
      dpCITestMeasure (f j r D prevO prevT) T β₁ β₂ Δ₁ (ε j) := by rfl

/-- **End-to-End Cumulative Privacy of Constraint-Based CURATE with Laplace DP-CI Tests**
(Section 3.1, main.tex:228–237, 293–310):
when each adaptive CI test statistic `f j r · prevO prevT` has scalar `ℓ₁`-sensitivity `Δ₁ > 0`
and per-order privacy parameter `ε j > 0`, running the three-region randomized Laplace DP-CI test
across orders `0 .. m` (`m ≤ d - 2`, `2 ≤ d`) under the CURATE budget constraints satisfies
`(εTot, δTot)`-differential privacy. -/
theorem constraintCurate_dpCITest_cumulative_privacy {Z : Type*} {n d m : ℕ}
    (tNat : ℕ → ℕ)
    (f : (j r : ℕ) → (Fin n → Z) →
      OrderHistory (fun j ↦ Fin (tNat j) → Bool) j → (Fin r → Bool) → ℝ)
    {T β₁ β₂ Δ₁ : ℝ} {ε : ℕ → ℝ} {δ' εTot δTot : ℝ}
    (hd : 2 ≤ d) (hm : m ≤ d - 2) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (hΔ : 0 < Δ₁) (hε : ∀ j ∈ Finset.Icc 0 m, 0 < ε j)
    (hfSens : ∀ j ∈ Finset.Icc 0 m, ∀ r < tNat j, ∀ prevO prevT,
      HasScalarL1Sensitivity (fun D ↦ f j r D prevO prevT) Δ₁)
    (hEpsBud : ∑ j ∈ Finset.Icc 0 (d - 2), orderCurateEps (tNat j : ℝ) (ε j) δ' ≤ εTot)
    (hDeltaBud : ((m + 1 : ℕ) : ℝ) * δ' ≤ δTot) :
    IsApproxDPMechanism
      (composeAdaptiveOrders (fun j ↦ Fin (tNat j) → Bool) (m + 1)
        (orderCurateMechanism tNat (dpCICurateTestK tNat f T β₁ β₂ Δ₁ ε)))
      εTot δTot := by
  refine constraintCurate_cumulative_privacy tNat (dpCICurateTestK tNat f T β₁ β₂ Δ₁ ε)
    hd hm hδ'0 hδ'1 ?_ ?_ ?_ (fun j hj ↦ (hε j hj).le) hEpsBud hDeltaBud
  · intro _ _ _ _ _; exact measurable_of_finite _
  · intro j hj _ _ D prevO prevT
    rw [dpCICurateTestK_def]; exact isProbabilityMeasure_dpCITestMeasure hΔ (hε j hj)
  · intro j hj r hr prevO prevT
    exact dpCITestMeasure_isPureDP hΔ (hε j hj) (hfSens j hj r hr prevO prevT)

end Algorithm1CumulativePrivacy

end

end Papers.arxiv_2409_19060
