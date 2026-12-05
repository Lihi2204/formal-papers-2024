module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Fogg, Jaime Ortiz, Ivan Pocrnić, J. A.
   Julian Hall, Gregor Gorjanc, "Robust Optimal Contribution Selection", arXiv:2412.02888,
   https://arxiv.org/abs/2412.02888. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Standard Optimal Contribution Selection, Pareto Efficiency, and QP Form

This module formalizes Section 1 of *Robust Optimal Contribution Selection*
(`arXiv:2412.02888`):

1. **Candidate feasibility and sire/dam split constraints**: box bounds `IsBoxFeasible`, sire/dam
   equal-contribution constraints `IsSireDamFeasible`, their `0/1` matrix representation
   `sireDamMatrix *ᵥ w = sireDamRHS`, and general linear-equality OCS feasibility
   `IsOCSFeasible` with compactness and convexity of `ocsFeasibleSet`.
2. **Dual-objective and penalized single-objective OCS**: `ocsDualObj` (minimizing inbreeding
   risk `(1 / 2) * w ⬝ᵥ (Sigma *ᵥ w)` and maximizing genetic merit `w ⬝ᵥ mu`), scalarized
   penalized objective `ocsObj`, Pareto efficiency of scalarized optima for `0 < lam`, and weak
   Pareto efficiency for `0 ≤ lam`.
3. **Standard quadratic programming reduction**: exact equivalence between `IsOCSOptimal` and
   `Optimization.IsQPPrimalOpt`, existence and uniqueness of the standard OCS optimum when
   `0 < lam` and `Sigma.PosDef`, and exact KKT characterization via `Optimization.IsQPKKT`.

## Main declarations

- `Papers.arxiv_2412_02888.IsBoxFeasible`, `Papers.arxiv_2412_02888.IsSireDamFeasible`,
  `Papers.arxiv_2412_02888.sireDamMatrix`, `Papers.arxiv_2412_02888.sireDamRHS`,
  `Papers.arxiv_2412_02888.IsOCSFeasible`, `Papers.arxiv_2412_02888.ocsFeasibleSet`.
- `Papers.arxiv_2412_02888.ocsDualObj`, `Papers.arxiv_2412_02888.ocsObj`,
  `Papers.arxiv_2412_02888.IsOCSOptimal`.
- `Papers.arxiv_2412_02888.isEfficient_ocsDualObj_of_isOCSOptimal`,
  `Papers.arxiv_2412_02888.isWeaklyEfficient_ocsDualObj_of_isOCSOptimal`.
- `Papers.arxiv_2412_02888.ocsQPMatrix`, `Papers.arxiv_2412_02888.ocsQPRHS`,
  `Papers.arxiv_2412_02888.isOCSOptimal_iff_isQPPrimalOpt`,
  `Papers.arxiv_2412_02888.existsUnique_isOCSOptimal_of_posDef`,
  `Papers.arxiv_2412_02888.isOCSOptimal_iff_exists_isQPKKT`.

## Source correspondence

- `\label{eq:ocs-dual-objective}`: `ocsDualObj`, `IsSireDamFeasible`,
  `isEfficient_ocsDualObj_of_isOCSOptimal`, `isWeaklyEfficient_ocsDualObj_of_isOCSOptimal`.
- `\label{eq:ocs-single-objective}`: `ocsObj`, `IsOCSOptimal`, `weightedObj_ocsDualObj`.
- `\label{eq:ocs-standard-form}`: `sireDamMatrix`, `sireDamRHS`, `sireDamMatrix_mulVec_eq_iff`,
  `IsOCSFeasible`, `ocsQPMatrix`, `ocsQPRHS`, `isOCSOptimal_iff_isQPPrimalOpt`,
  `existsUnique_isOCSOptimal_of_posDef`, `isOCSOptimal_iff_exists_isQPKKT`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02888

open Matrix

section Feasibility

variable {ι κ : Type*}

/-- Componentwise box bounds `l i ≤ w i ≤ u i` on selection candidate contributions. -/
def IsBoxFeasible (l u w : ι → ℝ) : Prop := ∀ i, l i ≤ w i ∧ w i ≤ u i

/-- Definitional equality for `IsBoxFeasible`. -/
theorem isBoxFeasible_def (l u w : ι → ℝ) :
    IsBoxFeasible l u w = (∀ i, l i ≤ w i ∧ w i ≤ u i) := rfl

/-- Characterization of `IsBoxFeasible`. -/
@[simp, grind =]
theorem isBoxFeasible_iff {l u w : ι → ℝ} :
    IsBoxFeasible l u w ↔ ∀ i, l i ≤ w i ∧ w i ≤ u i := Iff.rfl

/-- Sire/dam equal-contribution split `∑ i ∈ S, w i = 1 / 2` and `∑ i ∈ D, w i = 1 / 2`. -/
def IsSireDamFeasible (S D : Finset ι) (w : ι → ℝ) : Prop :=
  (∑ i ∈ S, w i = (1 / 2 : ℝ)) ∧ (∑ i ∈ D, w i = (1 / 2 : ℝ))

/-- Definitional equality for `IsSireDamFeasible`. -/
theorem isSireDamFeasible_def (S D : Finset ι) (w : ι → ℝ) :
    IsSireDamFeasible S D w =
      ((∑ i ∈ S, w i = (1 / 2 : ℝ)) ∧ (∑ i ∈ D, w i = (1 / 2 : ℝ))) := rfl

/-- Characterization of `IsSireDamFeasible`. -/
@[simp, grind =]
theorem isSireDamFeasible_iff {S D : Finset ι} {w : ι → ℝ} :
    IsSireDamFeasible S D w ↔
      (∑ i ∈ S, w i = (1 / 2 : ℝ)) ∧ (∑ i ∈ D, w i = (1 / 2 : ℝ)) := Iff.rfl

/-- Total contribution sum across disjoint sire and dam cohorts equals `1`. -/
theorem sum_sire_union_dam_eq_one [DecidableEq ι] {S D : Finset ι} (hdisj : Disjoint S D)
    {w : ι → ℝ} (hSD : IsSireDamFeasible S D w) : ∑ i ∈ S ∪ D, w i = 1 := by
  rw [Finset.sum_union hdisj, hSD.1, hSD.2]
  norm_num

/-- Standard-form `0/1` matrix encoding the sire (`k = 0`) and dam (`k = 1`) contribution sums. -/
def sireDamMatrix [DecidableEq ι] (S D : Finset ι) : Matrix (Fin 2) ι ℝ :=
  Matrix.of fun k i ↦ if k = 0 then (if i ∈ S then 1 else 0) else (if i ∈ D then 1 else 0)

/-- Definitional equality for `sireDamMatrix`. -/
theorem sireDamMatrix_def [DecidableEq ι] (S D : Finset ι) :
    sireDamMatrix S D = Matrix.of
      fun k i ↦ if k = 0 then (if i ∈ S then 1 else 0) else (if i ∈ D then 1 else 0) := rfl

/-- Entrywise evaluation of `sireDamMatrix`. -/
@[simp, grind =]
theorem sireDamMatrix_apply [DecidableEq ι] (S D : Finset ι) (k : Fin 2) (i : ι) :
    sireDamMatrix S D k i =
      if k = 0 then (if i ∈ S then 1 else 0) else (if i ∈ D then 1 else 0) := rfl

/-- Right-hand side vector `![1 / 2, 1 / 2]` for sire/dam equality constraints. -/
noncomputable def sireDamRHS : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional equality for `sireDamRHS`. -/
theorem sireDamRHS_def : sireDamRHS = ![1 / 2, 1 / 2] := rfl

/-- Entrywise evaluation of `sireDamRHS`. -/
@[simp, grind =]
theorem sireDamRHS_apply (k : Fin 2) : sireDamRHS k = (![1 / 2, 1 / 2] : Fin 2 → ℝ) k := rfl

/-- Equivalence between `sireDamMatrix S D *ᵥ w = sireDamRHS` and `IsSireDamFeasible S D w`. -/
theorem sireDamMatrix_mulVec_eq_iff [Fintype ι] [DecidableEq ι] (S D : Finset ι) (w : ι → ℝ) :
    sireDamMatrix S D *ᵥ w = sireDamRHS ↔ IsSireDamFeasible S D w := by
  rw [funext_iff, Fin.forall_fin_two, isSireDamFeasible_iff]
  simp [Matrix.mulVec, dotProduct, sireDamMatrix_apply, sireDamRHS_apply]

/-- Standard-form OCS feasibility: box bounds `l ≤ w ≤ u` and linear equality `M *ᵥ w = m`. -/
def IsOCSFeasible [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) (w : ι → ℝ) :
    Prop :=
  IsBoxFeasible l u w ∧ M *ᵥ w = m

/-- Definitional equality for `IsOCSFeasible`. -/
theorem isOCSFeasible_def [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) (w : ι → ℝ) :
    IsOCSFeasible l u M m w = (IsBoxFeasible l u w ∧ M *ᵥ w = m) := rfl

/-- Logical characterization of `IsOCSFeasible`. -/
@[simp, grind =]
theorem isOCSFeasible_iff [Fintype ι] {l u : ι → ℝ} {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ} :
    IsOCSFeasible l u M m w ↔ IsBoxFeasible l u w ∧ M *ᵥ w = m := Iff.rfl

/-- The standard-form OCS feasible set `{w | IsOCSFeasible l u M m w}`. -/
def ocsFeasibleSet [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) : Set (ι → ℝ) :=
  {w | IsOCSFeasible l u M m w}

/-- Definitional equality for `ocsFeasibleSet`. -/
theorem ocsFeasibleSet_def [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) :
    ocsFeasibleSet l u M m = {w | IsOCSFeasible l u M m w} := rfl

/-- Membership characterization for `ocsFeasibleSet`. -/
@[simp, grind =]
theorem mem_ocsFeasibleSet_iff [Fintype ι] {l u : ι → ℝ} {M : Matrix κ ι ℝ} {m : κ → ℝ}
    {w : ι → ℝ} : w ∈ ocsFeasibleSet l u M m ↔ IsOCSFeasible l u M m w := Iff.rfl

/-- `ocsFeasibleSet l u M m` is convex. -/
theorem convex_ocsFeasibleSet [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) :
    Convex ℝ (ocsFeasibleSet l u M m) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · calc l i = a * l i + b * l i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * w₁ i + b * w₂ i :=
        add_le_add (mul_le_mul_of_nonneg_left (hw₁.1 i).1 ha)
          (mul_le_mul_of_nonneg_left (hw₂.1 i).1 hb)
  · calc a * w₁ i + b * w₂ i
        ≤ a * u i + b * u i :=
          add_le_add (mul_le_mul_of_nonneg_left (hw₁.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hw₂.1 i).2 hb)
      _ = u i := by rw [← add_mul, hab, one_mul]
  · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hw₁.2, hw₂.2]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hab, one_mul]

/-- `ocsFeasibleSet l u M m` is closed. -/
theorem isClosed_ocsFeasibleSet [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) :
    IsClosed (ocsFeasibleSet l u M m) := by
  have heq : ocsFeasibleSet l u M m =
      (⋂ i : ι, {w : ι → ℝ | l i ≤ w i} ∩ {w : ι → ℝ | w i ≤ u i}) ∩
        (⋂ k : κ, {w : ι → ℝ | (M *ᵥ w) k = m k}) := by
    ext w
    simp [Set.mem_iInter, IsOCSFeasible, IsBoxFeasible, funext_iff]
  rw [heq]
  refine (isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)).inter (isClosed_iInter fun k ↦ ?_)
  have hcont : Continuous fun w : ι → ℝ ↦ (M *ᵥ w) k :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact isClosed_eq hcont continuous_const

/-- `ocsFeasibleSet l u M m` is compact for arbitrary bounds `l`, `u` and equality data. -/
theorem isCompact_ocsFeasibleSet [Fintype ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) :
    IsCompact (ocsFeasibleSet l u M m) := by
  let R : ℝ := ∑ i : ι, max |l i| |u i|
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
  refine (isCompact_closedBall (0 : ι → ℝ) R).of_isClosed_subset
    (isClosed_ocsFeasibleSet l u M m) fun w hw ↦ ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff hR]
  intro i
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  have hbox := hw.1 i
  have hwi : |w i| ≤ max |l i| |u i| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -max |l i| |u i| ≤ -|l i| := neg_le_neg (le_max_left _ _)
      linarith [neg_abs_le (l i), hbox.1]
    · exact hbox.2.trans ((le_abs_self (u i)).trans (le_max_right _ _))
  exact hwi.trans (Finset.single_le_sum (f := fun j : ι ↦ max |l j| |u j|)
    (fun j _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)) (Finset.mem_univ i))

end Feasibility

section DualAndSingleObjective

variable {ι κ : Type*} [Fintype ι]

/-- Dual-objective OCS vector criterion: minimize inbreeding risk `(1 / 2) * w ⬝ᵥ (Sigma *ᵥ w)`
and maximize genetic merit `w ⬝ᵥ mu` (equivalently minimize `-(w ⬝ᵥ mu)`). -/
noncomputable def ocsDualObj (Sigma : Matrix ι ι ℝ) (mu w : ι → ℝ) : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ) * (w ⬝ᵥ (Sigma *ᵥ w)), -(w ⬝ᵥ mu)]

/-- Definitional equality for `ocsDualObj`. -/
theorem ocsDualObj_def (Sigma : Matrix ι ι ℝ) (mu w : ι → ℝ) :
    ocsDualObj Sigma mu w = ![(1 / 2 : ℝ) * (w ⬝ᵥ (Sigma *ᵥ w)), -(w ⬝ᵥ mu)] := rfl

/-- Evaluation of coordinate `0` (inbreeding risk) of `ocsDualObj`. -/
@[simp, grind =]
theorem ocsDualObj_zero (Sigma : Matrix ι ι ℝ) (mu w : ι → ℝ) :
    ocsDualObj Sigma mu w 0 = (1 / 2 : ℝ) * (w ⬝ᵥ (Sigma *ᵥ w)) := rfl

/-- Evaluation of coordinate `1` (negated genetic merit) of `ocsDualObj`. -/
@[simp, grind =]
theorem ocsDualObj_one (Sigma : Matrix ι ι ℝ) (mu w : ι → ℝ) :
    ocsDualObj Sigma mu w 1 = -(w ⬝ᵥ mu) := rfl

/-- Penalized single-objective OCS objective `w ⬝ᵥ mu - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w))`. -/
noncomputable def ocsObj (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) : ℝ :=
  w ⬝ᵥ mu - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w))

/-- Definitional equality for `ocsObj`. -/
theorem ocsObj_def (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) :
    ocsObj mu Sigma lam w = w ⬝ᵥ mu - (lam / 2) * (w ⬝ᵥ (Sigma *ᵥ w)) := rfl

/-- At `lam = 0`, `ocsObj` reduces to linear genetic merit `w ⬝ᵥ mu`. -/
@[simp, grind =]
theorem ocsObj_zero_lam (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ) (w : ι → ℝ) :
    ocsObj mu Sigma 0 w = w ⬝ᵥ mu := by
  simp [ocsObj_def]

/-- Exact weighted-sum scalarization identity linking `Multiobjective.weightedObj` and `ocsObj`. -/
theorem weightedObj_ocsDualObj (Sigma : Matrix ι ι ℝ) (mu : ι → ℝ) (lam : ℝ) (w : ι → ℝ) :
    Multiobjective.weightedObj ![lam, 1] (ocsDualObj Sigma mu) w = -ocsObj mu Sigma lam w := by
  rw [Multiobjective.weightedObj_fin_two, ocsDualObj_zero, ocsDualObj_one, ocsObj_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Global optimality predicate for the penalized single-objective OCS problem. -/
def IsOCSOptimal (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ) (lam : ℝ) (l u : ι → ℝ)
    (M : Matrix κ ι ℝ) (m : κ → ℝ) (w : ι → ℝ) : Prop :=
  IsOCSFeasible l u M m w ∧
    ∀ v, IsOCSFeasible l u M m v → ocsObj mu Sigma lam v ≤ ocsObj mu Sigma lam w

/-- Definitional equality for `IsOCSOptimal`. -/
theorem isOCSOptimal_def (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ) (lam : ℝ) (l u : ι → ℝ)
    (M : Matrix κ ι ℝ) (m : κ → ℝ) (w : ι → ℝ) :
    IsOCSOptimal mu Sigma lam l u M m w =
      (IsOCSFeasible l u M m w ∧
        ∀ v, IsOCSFeasible l u M m v → ocsObj mu Sigma lam v ≤ ocsObj mu Sigma lam w) := rfl

/-- Logical characterization of `IsOCSOptimal`. -/
@[simp, grind =]
theorem isOCSOptimal_iff {mu : ι → ℝ} {Sigma : Matrix ι ι ℝ} {lam : ℝ} {l u : ι → ℝ}
    {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ} :
    IsOCSOptimal mu Sigma lam l u M m w ↔
      IsOCSFeasible l u M m w ∧
        ∀ v, IsOCSFeasible l u M m v → ocsObj mu Sigma lam v ≤ ocsObj mu Sigma lam w := Iff.rfl

/-- Characterization of `IsOCSOptimal` via `IsMaxOn` on `ocsFeasibleSet`. -/
theorem isOCSOptimal_iff_isMaxOn {mu : ι → ℝ} {Sigma : Matrix ι ι ℝ} {lam : ℝ} {l u : ι → ℝ}
    {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ} :
    IsOCSOptimal mu Sigma lam l u M m w ↔
      w ∈ ocsFeasibleSet l u M m ∧ IsMaxOn (ocsObj mu Sigma lam) (ocsFeasibleSet l u M m) w :=
  Iff.rfl

/-- Characterization of `IsOCSOptimal` as minimizing `Multiobjective.weightedObj ![lam, 1]`. -/
theorem isOCSOptimal_iff_isMinOn_weightedObj {mu : ι → ℝ} {Sigma : Matrix ι ι ℝ} {lam : ℝ}
    {l u : ι → ℝ} {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ} :
    IsOCSOptimal mu Sigma lam l u M m w ↔
      w ∈ ocsFeasibleSet l u M m ∧
        IsMinOn (Multiobjective.weightedObj ![lam, 1] (ocsDualObj Sigma mu))
          (ocsFeasibleSet l u M m) w := by
  rw [isOCSOptimal_iff_isMaxOn]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · change Multiobjective.weightedObj ![lam, 1] (ocsDualObj Sigma mu) w ≤
      Multiobjective.weightedObj ![lam, 1] (ocsDualObj Sigma mu) v
    rw [weightedObj_ocsDualObj, weightedObj_ocsDualObj]
    exact neg_le_neg (h hv)
  · have hle : Multiobjective.weightedObj ![lam, 1] (ocsDualObj Sigma mu) w ≤
        Multiobjective.weightedObj ![lam, 1] (ocsDualObj Sigma mu) v := h hv
    rw [weightedObj_ocsDualObj, weightedObj_ocsDualObj] at hle
    exact neg_le_neg_iff.mp hle

/-- Every optimal solution to the penalized OCS problem with `0 < lam` is Pareto optimal for the
dual-objective OCS problem. -/
theorem isEfficient_ocsDualObj_of_isOCSOptimal {mu : ι → ℝ} {Sigma : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 < lam) {l u : ι → ℝ} {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ}
    (hw : IsOCSOptimal mu Sigma lam l u M m w) :
    Multiobjective.IsEfficient (ocsFeasibleSet l u M m) (ocsDualObj Sigma mu) w := by
  obtain ⟨hmem, hmin⟩ := isOCSOptimal_iff_isMinOn_weightedObj.mp hw
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj hmem (fun i ↦ ?_) hmin
  fin_cases i
  · simpa using hlam
  · norm_num

/-- Every optimal solution to the penalized OCS problem with `0 ≤ lam` is weakly Pareto optimal
for the dual-objective OCS problem. -/
theorem isWeaklyEfficient_ocsDualObj_of_isOCSOptimal {mu : ι → ℝ} {Sigma : Matrix ι ι ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) {l u : ι → ℝ} {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ}
    (hw : IsOCSOptimal mu Sigma lam l u M m w) :
    Multiobjective.IsWeaklyEfficient (ocsFeasibleSet l u M m) (ocsDualObj Sigma mu) w := by
  obtain ⟨hmem, hmin⟩ := isOCSOptimal_iff_isMinOn_weightedObj.mp hw
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hmem (fun i ↦ ?_)
    ⟨1, by norm_num⟩ hmin
  fin_cases i
  · simpa using hlam
  · norm_num

/-- Any unique maximizer of the penalized OCS problem with `0 ≤ lam` is Pareto optimal for the
dual-objective OCS problem. -/
theorem isEfficient_ocsDualObj_of_unique_isOCSOptimal {mu : ι → ℝ} {Sigma : Matrix ι ι ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {l u : ι → ℝ} {M : Matrix κ ι ℝ} {m : κ → ℝ} {w : ι → ℝ}
    (hw : IsOCSOptimal mu Sigma lam l u M m w)
    (huniq : ∀ v, IsOCSOptimal mu Sigma lam l u M m v → v = w) :
    Multiobjective.IsEfficient (ocsFeasibleSet l u M m) (ocsDualObj Sigma mu) w := by
  obtain ⟨hmem, hmin⟩ := isOCSOptimal_iff_isMinOn_weightedObj.mp hw
  refine Multiobjective.isEfficient_of_unique_isMinOn_weightedObj hmem (fun i ↦ ?_) hmin
    fun v hv hminv ↦ huniq v (isOCSOptimal_iff_isMinOn_weightedObj.mpr ⟨hv, hminv⟩)
  fin_cases i
  · simpa using hlam
  · norm_num

end DualAndSingleObjective

section StandardQP

variable {ι κ : Type*}

/-- Inequality constraint matrix stacking `M`, `-M`, `I`, `-I` to encode `M *ᵥ w = m` and
`l ≤ w ≤ u` in standard QP form. -/
def ocsQPMatrix [DecidableEq ι] (M : Matrix κ ι ℝ) : Matrix ((κ ⊕ κ) ⊕ (ι ⊕ ι)) ι ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl (Sum.inl k) => M k j
    | Sum.inl (Sum.inr k) => -M k j
    | Sum.inr (Sum.inl i) => if i = j then 1 else 0
    | Sum.inr (Sum.inr i) => -(if i = j then 1 else 0)

/-- Definitional equality for `ocsQPMatrix`. -/
theorem ocsQPMatrix_def [DecidableEq ι] (M : Matrix κ ι ℝ) :
    ocsQPMatrix M = Matrix.of fun r j ↦ match r with
      | Sum.inl (Sum.inl k) => M k j
      | Sum.inl (Sum.inr k) => -M k j
      | Sum.inr (Sum.inl i) => if i = j then 1 else 0
      | Sum.inr (Sum.inr i) => -(if i = j then 1 else 0) := rfl

@[simp, grind =]
theorem ocsQPMatrix_inl_inl [DecidableEq ι] (M : Matrix κ ι ℝ) (k : κ) (j : ι) :
    ocsQPMatrix M (Sum.inl (Sum.inl k)) j = M k j := rfl

@[simp, grind =]
theorem ocsQPMatrix_inl_inr [DecidableEq ι] (M : Matrix κ ι ℝ) (k : κ) (j : ι) :
    ocsQPMatrix M (Sum.inl (Sum.inr k)) j = -M k j := rfl

@[simp, grind =]
theorem ocsQPMatrix_inr_inl [DecidableEq ι] (M : Matrix κ ι ℝ) (i j : ι) :
    ocsQPMatrix M (Sum.inr (Sum.inl i)) j = if i = j then 1 else 0 := rfl

@[simp, grind =]
theorem ocsQPMatrix_inr_inr [DecidableEq ι] (M : Matrix κ ι ℝ) (i j : ι) :
    ocsQPMatrix M (Sum.inr (Sum.inr i)) j = -(if i = j then 1 else 0) := rfl

/-- Right-hand side vector stacking `m`, `-m`, `u`, `-l` for `ocsQPMatrix`. -/
def ocsQPRHS (l u : ι → ℝ) (m : κ → ℝ) : (κ ⊕ κ) ⊕ (ι ⊕ ι) → ℝ
  | Sum.inl (Sum.inl k) => m k
  | Sum.inl (Sum.inr k) => -m k
  | Sum.inr (Sum.inl i) => u i
  | Sum.inr (Sum.inr i) => -l i

/-- Definitional equality for `ocsQPRHS`. -/
theorem ocsQPRHS_def (l u : ι → ℝ) (m : κ → ℝ) :
    ocsQPRHS l u m = fun r ↦ match r with
      | Sum.inl (Sum.inl k) => m k
      | Sum.inl (Sum.inr k) => -m k
      | Sum.inr (Sum.inl i) => u i
      | Sum.inr (Sum.inr i) => -l i := by
  ext r; rcases r with (k | k) | (i | i) <;> rfl

@[simp, grind =]
theorem ocsQPRHS_inl_inl (l u : ι → ℝ) (m : κ → ℝ) (k : κ) :
    ocsQPRHS l u m (Sum.inl (Sum.inl k)) = m k := rfl

@[simp, grind =]
theorem ocsQPRHS_inl_inr (l u : ι → ℝ) (m : κ → ℝ) (k : κ) :
    ocsQPRHS l u m (Sum.inl (Sum.inr k)) = -m k := rfl

@[simp, grind =]
theorem ocsQPRHS_inr_inl (l u : ι → ℝ) (m : κ → ℝ) (i : ι) :
    ocsQPRHS l u m (Sum.inr (Sum.inl i)) = u i := rfl

@[simp, grind =]
theorem ocsQPRHS_inr_inr (l u : ι → ℝ) (m : κ → ℝ) (i : ι) :
    ocsQPRHS l u m (Sum.inr (Sum.inr i)) = -l i := rfl

variable [Fintype ι]

/-- Exact equivalence between `Optimization.IsQPFeasible (ocsQPMatrix M) (ocsQPRHS l u m) w`
and `IsOCSFeasible l u M m w`. -/
theorem isQPFeasible_ocs_iff [DecidableEq ι] (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ)
    (w : ι → ℝ) :
    Optimization.IsQPFeasible (ocsQPMatrix M) (ocsQPRHS l u m) w ↔ IsOCSFeasible l u M m w := by
  have h1 : ∀ k, (ocsQPMatrix M *ᵥ w) (Sum.inl (Sum.inl k)) = (M *ᵥ w) k := fun _ ↦ rfl
  have h2 : ∀ k, (ocsQPMatrix M *ᵥ w) (Sum.inl (Sum.inr k)) = -(M *ᵥ w) k := fun k ↦ by
    simp [ocsQPMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have h3 : ∀ i, (ocsQPMatrix M *ᵥ w) (Sum.inr (Sum.inl i)) = w i := fun i ↦ by
    simp [ocsQPMatrix, Matrix.mulVec, dotProduct]
  have h4 : ∀ i, (ocsQPMatrix M *ᵥ w) (Sum.inr (Sum.inr i)) = -w i := fun i ↦ by
    simp [ocsQPMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  rw [Optimization.isQPFeasible_iff, isOCSFeasible_iff, isBoxFeasible_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · have := h (Sum.inr (Sum.inr i))
      rw [h4 i] at this
      exact neg_le_neg_iff.mp this
    · have := h (Sum.inr (Sum.inl i))
      rwa [h3 i] at this
    · ext k
      have hk1 := h (Sum.inl (Sum.inl k))
      have hk2 := h (Sum.inl (Sum.inr k))
      rw [h1 k] at hk1
      rw [h2 k] at hk2
      exact le_antisymm hk1 (neg_le_neg_iff.mp hk2)
  · rintro ⟨hbox, heq⟩ r
    rcases r with (k | k) | (i | i)
    · rw [h1 k, heq]; exact le_rfl
    · rw [h2 k, heq]; exact le_rfl
    · rw [h3 i]; exact (hbox i).2
    · rw [h4 i]; exact neg_le_neg (hbox i).1

/-- `Optimization.qpObj (lam • Sigma) (-mu) w = -ocsObj mu Sigma lam w`. -/
theorem qpObj_ocs_eq (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ) (lam : ℝ) (w : ι → ℝ) :
    Optimization.qpObj (lam • Sigma) (-mu) w = -ocsObj mu Sigma lam w := by
  rw [Optimization.qpObj_def, ocsObj_def, Matrix.smul_mulVec, dotProduct_smul, neg_dotProduct,
    dotProduct_comm mu w]
  simp only [smul_eq_mul]
  ring

/-- Equivalence between `IsOCSOptimal` and `Optimization.IsQPPrimalOpt` for standard-form OCS. -/
theorem isOCSOptimal_iff_isQPPrimalOpt [DecidableEq ι] (mu : ι → ℝ) (Sigma : Matrix ι ι ℝ)
    (lam : ℝ) (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) (w : ι → ℝ) :
    IsOCSOptimal mu Sigma lam l u M m w ↔
      Optimization.IsQPPrimalOpt (lam • Sigma) (-mu) (ocsQPMatrix M) (ocsQPRHS l u m) w := by
  rw [isOCSOptimal_iff, Optimization.isQPPrimalOpt_iff, isQPFeasible_ocs_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [isQPFeasible_ocs_iff, qpObj_ocs_eq, qpObj_ocs_eq, neg_le_neg_iff]

/-- Existence and uniqueness of the standard OCS optimum whenever `0 < lam`, `Sigma.PosDef`,
and the feasible set is nonempty. -/
theorem existsUnique_isOCSOptimal_of_posDef (mu : ι → ℝ) {Sigma : Matrix ι ι ℝ}
    (hSigma : Sigma.PosDef) {lam : ℝ} (hlam : 0 < lam) (l u : ι → ℝ) (M : Matrix κ ι ℝ)
    (m : κ → ℝ) (hfeas : ∃ w₀, IsOCSFeasible l u M m w₀) :
    ∃! w, IsOCSOptimal mu Sigma lam l u M m w := by
  classical
  have hH : (lam • Sigma).PosDef := hSigma.smul hlam
  obtain ⟨w₀, hw₀⟩ := hfeas
  have hqpFeas : ∃ w₀, Optimization.IsQPFeasible (ocsQPMatrix M) (ocsQPRHS l u m) w₀ :=
    ⟨w₀, (isQPFeasible_ocs_iff l u M m w₀).mpr hw₀⟩
  obtain ⟨wStar, hwStar, huniq⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef hH (-mu) (ocsQPMatrix M) (ocsQPRHS l u m)
      hqpFeas
  exact ⟨wStar, (isOCSOptimal_iff_isQPPrimalOpt mu Sigma lam l u M m wStar).mpr hwStar,
    fun v hv ↦ huniq v ((isOCSOptimal_iff_isQPPrimalOpt mu Sigma lam l u M m v).mp hv)⟩

/-- Exact KKT characterization of `IsOCSOptimal` when `0 ≤ lam` and `Sigma.PosSemidef`. -/
theorem isOCSOptimal_iff_exists_isQPKKT [Fintype κ] [DecidableEq ι] (mu : ι → ℝ)
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (l u : ι → ℝ) (M : Matrix κ ι ℝ) (m : κ → ℝ) (w : ι → ℝ) :
    IsOCSOptimal mu Sigma lam l u M m w ↔
      ∃ dual : (κ ⊕ κ) ⊕ (ι ⊕ ι) → ℝ,
        Optimization.IsQPKKT (lam • Sigma) (-mu) (ocsQPMatrix M) (ocsQPRHS l u m) w dual := by
  rw [isOCSOptimal_iff_isQPPrimalOpt]
  exact Optimization.isQPPrimalOpt_iff_exists_isQPKKT (hSigma.smul hlam) (-mu)
    (ocsQPMatrix M) (ocsQPRHS l u m) w

end StandardQP

end Papers.arxiv_2412_02888
