module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill V. Kaymakov, Dmitry S. Malyshev,
   "Efficient Online Sensitivity Analysis For The Injective Bottleneck Path Problem",
   arXiv:2408.09443, https://arxiv.org/abs/2408.09443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Optimization Sensitivity Analysis and Statement 1

Formalization of the sensitivity analysis framework and Statement 1 from Section 1 of
Kirill V. Kaymakov and Dmitry S. Malyshev, *Efficient Online Sensitivity Analysis For The Injective
Bottleneck Path Problem* (`arXiv:2408.09443`, `main.tex:88-140`).

## Main definitions

* `perturbCost`: perturbed cost function `c_{e, α}` shifting `c e` by `α`.
* `sumObj`, `maxObj`, `minObj`: additive, bottleneck min-max, and bottleneck max-min objectives.
* `IsMinOpt`, `IsMaxOpt`: optimality predicates for minimization and maximization problems.
* `minVal`, `maxVal`, `feasibleWith`, `feasibleWithout`: optimal values on `F`, `F_{+e}`, `F_{-e}`.
* `upperToleranceMin`, `lowerToleranceMin`, `upperToleranceMax`, `lowerToleranceMax`: upper and
  lower tolerances `u_{S^*}(e)` and `l_{S^*}(e)` in `EReal`.

## Main results

* `upperToleranceMin_sum`, `lowerToleranceMin_sum`: Statement 1 (`main.tex:119-120`) for additive
  minimization problems.
* `upperToleranceMax_sum`, `lowerToleranceMax_sum`: Statement 1 (`main.tex:130-131`) for additive
  maximization problems.
* `upperToleranceMin_max`, `lowerToleranceMin_max_notMem`, `lowerToleranceMin_max_mem`: exact
  formulas for min-max bottleneck problems (repaired Statement 1, `main.tex:124-126`).
* `lowerToleranceMax_min`, `upperToleranceMax_min_notMem`, `upperToleranceMax_min_mem`: exact
  formulas for max-min bottleneck problems (repaired Statement 1, `main.tex:135-137`).
* `lowerToleranceMin_max_counterexample_notMem`, `lowerToleranceMin_max_counterexample_mem`,
  `upperToleranceMax_min_counterexample_notMem`, `upperToleranceMax_min_counterexample_mem`:
  three-element injective-cost counterexamples showing that the literal bottleneck conditions in
  `main.tex:125-126`, `main.tex:135-136`, and the bottleneck case of `main.tex:140` fail as printed.
-/

public section

namespace Papers.arxiv_2408_09443

section Definitions

variable {E : Type*}

/-- Perturbed cost function `c_{e, α}` that shifts `c e` by `α` and leaves all other costs
unchanged (`main.tex:97`). -/
def perturbCost [DecidableEq E] (c : E → ℝ) (e : E) (α : ℝ) : E → ℝ :=
  Function.update c e (c e + α)

@[simp]
theorem perturbCost_same [DecidableEq E] (c : E → ℝ) (e : E) (α : ℝ) :
    perturbCost c e α e = c e + α := by
  unfold perturbCost
  exact Function.update_self e (c e + α) c

@[simp]
theorem perturbCost_ne [DecidableEq E] (c : E → ℝ) {e e' : E} (h : e' ≠ e) (α : ℝ) :
    perturbCost c e α e' = c e' := by
  unfold perturbCost
  exact Function.update_of_ne h (c e + α) c

@[simp]
theorem perturbCost_zero [DecidableEq E] (c : E → ℝ) (e : E) :
    perturbCost c e 0 = c := by
  funext x
  by_cases hx : x = e
  · subst hx; simp
  · simp [hx]

/-- Additive (sum) objective function `f_c(S) = ∑_{e ∈ S} c(e)` (`main.tex:91`). -/
def sumObj (c : E → ℝ) (S : Finset E) : ℝ :=
  ∑ e ∈ S, c e

/-- Additive objective viewed in `EReal`. -/
def sumObjEReal (c : E → ℝ) (S : Finset E) : EReal :=
  (sumObj c S : EReal)

/-- Bottleneck max objective `f_c(S) = max_{e ∈ S} c(e)` in `EReal` (`⊥` on `∅`)
(`main.tex:91`). -/
noncomputable def maxObj (c : E → ℝ) (S : Finset E) : EReal :=
  S.sup fun e ↦ (c e : EReal)

/-- Bottleneck min objective `f_c(S) = min_{e ∈ S} c(e)` in `EReal` (`⊤` on `∅`)
(`main.tex:91`). -/
noncomputable def minObj (c : E → ℝ) (S : Finset E) : EReal :=
  S.inf fun e ↦ (c e : EReal)

/-- `S` is an optimal solution of the minimization problem `(F, c, obj)` (`main.tex:90`). -/
def IsMinOpt (obj : (E → ℝ) → Finset E → EReal) (F : Finset (Finset E))
    (c : E → ℝ) (S : Finset E) : Prop :=
  S ∈ F ∧ ∀ T ∈ F, obj c S ≤ obj c T

/-- `S` is an optimal solution of the maximization problem `(F, c, obj)` (`main.tex:91`). -/
def IsMaxOpt (obj : (E → ℝ) → Finset E → EReal) (F : Finset (Finset E))
    (c : E → ℝ) (S : Finset E) : Prop :=
  S ∈ F ∧ ∀ T ∈ F, obj c T ≤ obj c S

/-- Optimal minimization value `f_c(F) = min_{S ∈ F} f_c(S)` in `EReal` (`⊤` on `∅`)
(`main.tex:110`). -/
noncomputable def minVal (obj : (E → ℝ) → Finset E → EReal) (F : Finset (Finset E))
    (c : E → ℝ) : EReal :=
  F.inf (obj c)

/-- Optimal maximization value `f_c(F) = max_{S ∈ F} f_c(S)` in `EReal` (`⊥` on `∅`)
(`main.tex:111`). -/
noncomputable def maxVal (obj : (E → ℝ) → Finset E → EReal) (F : Finset (Finset E))
    (c : E → ℝ) : EReal :=
  F.sup (obj c)

/-- Feasible solutions containing `e`: `F_{+e} = {S ∈ F : e ∈ S}` (`main.tex:108`). -/
def feasibleWith [DecidableEq E] (F : Finset (Finset E)) (e : E) : Finset (Finset E) :=
  F.filter fun S ↦ e ∈ S

/-- Feasible solutions not containing `e`: `F_{-e} = {S ∈ F : e ∉ S}` (`main.tex:108`). -/
def feasibleWithout [DecidableEq E] (F : Finset (Finset E)) (e : E) : Finset (Finset E) :=
  F.filter fun S ↦ e ∉ S

/-- Upper tolerance `u_{S^*}(e)` for a combinatorial minimization problem (`main.tex:100`). -/
noncomputable def upperToleranceMin [DecidableEq E] (obj : (E → ℝ) → Finset E → EReal)
    (F : Finset (Finset E)) (c : E → ℝ) (S : Finset E) (e : E) : EReal :=
  ⨆ (α : ℝ) (_ : 0 ≤ α) (_ : IsMinOpt obj F (perturbCost c e α) S), (α : EReal)

/-- Lower tolerance `l_{S^*}(e)` for a combinatorial minimization problem (`main.tex:104`). -/
noncomputable def lowerToleranceMin [DecidableEq E] (obj : (E → ℝ) → Finset E → EReal)
    (F : Finset (Finset E)) (c : E → ℝ) (S : Finset E) (e : E) : EReal :=
  ⨆ (α : ℝ) (_ : 0 ≤ α) (_ : IsMinOpt obj F (perturbCost c e (-α)) S), (α : EReal)

/-- Upper tolerance `u_{S^*}(e)` for a combinatorial maximization problem (`main.tex:100`). -/
noncomputable def upperToleranceMax [DecidableEq E] (obj : (E → ℝ) → Finset E → EReal)
    (F : Finset (Finset E)) (c : E → ℝ) (S : Finset E) (e : E) : EReal :=
  ⨆ (α : ℝ) (_ : 0 ≤ α) (_ : IsMaxOpt obj F (perturbCost c e α) S), (α : EReal)

/-- Lower tolerance `l_{S^*}(e)` for a combinatorial maximization problem (`main.tex:104`). -/
noncomputable def lowerToleranceMax [DecidableEq E] (obj : (E → ℝ) → Finset E → EReal)
    (F : Finset (Finset E)) (c : E → ℝ) (S : Finset E) (e : E) : EReal :=
  ⨆ (α : ℝ) (_ : 0 ≤ α) (_ : IsMaxOpt obj F (perturbCost c e (-α)) S), (α : EReal)

end Definitions

section BasicAPI

variable {E : Type*}

theorem sumObj_eq_sum (c : E → ℝ) (S : Finset E) :
    sumObj c S = ∑ e ∈ S, c e := by
  unfold sumObj; rfl

theorem sumObjEReal_eq (c : E → ℝ) (S : Finset E) :
    sumObjEReal c S = (sumObj c S : EReal) := by
  unfold sumObjEReal; rfl

theorem isMinOpt_iff {obj : (E → ℝ) → Finset E → EReal} {F : Finset (Finset E)}
    {c : E → ℝ} {S : Finset E} :
    IsMinOpt obj F c S ↔ S ∈ F ∧ ∀ T ∈ F, obj c S ≤ obj c T := by
  unfold IsMinOpt; rfl

theorem isMaxOpt_iff {obj : (E → ℝ) → Finset E → EReal} {F : Finset (Finset E)}
    {c : E → ℝ} {S : Finset E} :
    IsMaxOpt obj F c S ↔ S ∈ F ∧ ∀ T ∈ F, obj c T ≤ obj c S := by
  unfold IsMaxOpt; rfl

theorem minVal_empty (obj : (E → ℝ) → Finset E → EReal) (c : E → ℝ) :
    minVal obj ∅ c = ⊤ := by
  unfold minVal; exact Finset.inf_empty

theorem maxVal_empty (obj : (E → ℝ) → Finset E → EReal) (c : E → ℝ) :
    maxVal obj ∅ c = ⊥ := by
  unfold maxVal; exact Finset.sup_empty

theorem minObj_le_of_mem {c : E → ℝ} {S : Finset E} {e : E} (he : e ∈ S) :
    minObj c S ≤ (c e : EReal) := by
  unfold minObj; exact Finset.inf_le (f := fun x ↦ (c x : EReal)) he

theorem le_minObj_iff {c : E → ℝ} {S : Finset E} {x : EReal} :
    x ≤ minObj c S ↔ ∀ e ∈ S, x ≤ (c e : EReal) := by
  unfold minObj; exact Finset.le_inf_iff

theorem le_maxObj_of_mem {c : E → ℝ} {S : Finset E} {e : E} (he : e ∈ S) :
    (c e : EReal) ≤ maxObj c S := by
  unfold maxObj; exact Finset.le_sup (f := fun x ↦ (c x : EReal)) he

theorem maxObj_le_iff {c : E → ℝ} {S : Finset E} {x : EReal} :
    maxObj c S ≤ x ↔ ∀ e ∈ S, (c e : EReal) ≤ x := by
  unfold maxObj; exact Finset.sup_le_iff

@[simp]
theorem mem_feasibleWith [DecidableEq E] {F : Finset (Finset E)} {e : E} {S : Finset E} :
    S ∈ feasibleWith F e ↔ S ∈ F ∧ e ∈ S :=
  Finset.mem_filter

@[simp]
theorem mem_feasibleWithout [DecidableEq E] {F : Finset (Finset E)} {e : E} {S : Finset E} :
    S ∈ feasibleWithout F e ↔ S ∈ F ∧ e ∉ S :=
  Finset.mem_filter

theorem minVal_eq_of_isMinOpt {obj : (E → ℝ) → Finset E → EReal} {F : Finset (Finset E)}
    {c : E → ℝ} {S : Finset E} (hS : IsMinOpt obj F c S) :
    minVal obj F c = obj c S := by
  apply le_antisymm
  · exact Finset.inf_le hS.1
  · exact Finset.le_inf hS.2

theorem maxVal_eq_of_isMaxOpt {obj : (E → ℝ) → Finset E → EReal} {F : Finset (Finset E)}
    {c : E → ℝ} {S : Finset E} (hS : IsMaxOpt obj F c S) :
    maxVal obj F c = obj c S := by
  apply le_antisymm
  · exact Finset.sup_le hS.2
  · exact Finset.le_sup hS.1

theorem maxObj_eq_sup' {c : E → ℝ} {S : Finset E} (hS : S.Nonempty) :
    maxObj c S = ((S.sup' hS c : ℝ) : EReal) := by
  unfold maxObj
  apply le_antisymm
  · refine Finset.sup_le fun e he ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (Finset.le_sup' c he)
  · obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup' hS c
    rw [hmax]
    exact Finset.le_sup (f := fun x ↦ (c x : EReal)) he

theorem minObj_eq_inf' {c : E → ℝ} {S : Finset E} (hS : S.Nonempty) :
    minObj c S = ((S.inf' hS c : ℝ) : EReal) := by
  unfold minObj
  apply le_antisymm
  · obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hS c
    rw [hmin]
    exact Finset.inf_le (f := fun x ↦ (c x : EReal)) he
  · refine Finset.le_inf fun e he ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (Finset.inf'_le c he)

theorem maxObj_ne_bot {c : E → ℝ} {S : Finset E} (hS : S.Nonempty) :
    maxObj c S ≠ ⊥ := by
  rw [maxObj_eq_sup' hS]
  exact EReal.coe_ne_bot _

theorem maxObj_ne_top {c : E → ℝ} {S : Finset E} :
    maxObj c S ≠ ⊤ := by
  by_cases hS : S.Nonempty
  · rw [maxObj_eq_sup' hS]; exact EReal.coe_ne_top _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [maxObj]

theorem minObj_ne_top {c : E → ℝ} {S : Finset E} (hS : S.Nonempty) :
    minObj c S ≠ ⊤ := by
  rw [minObj_eq_inf' hS]
  exact EReal.coe_ne_top _

theorem minObj_ne_bot {c : E → ℝ} {S : Finset E} :
    minObj c S ≠ ⊥ := by
  by_cases hS : S.Nonempty
  · rw [minObj_eq_inf' hS]; exact EReal.coe_ne_bot _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [minObj]

theorem sumObj_perturbCost_of_mem [DecidableEq E] (c : E → ℝ) {S : Finset E} {e : E}
    (he : e ∈ S) (α : ℝ) :
    sumObj (perturbCost c e α) S = sumObj c S + α := by
  unfold sumObj
  rw [← Finset.add_sum_erase _ _ he, ← Finset.add_sum_erase _ _ he, perturbCost_same]
  have hrest : ∑ x ∈ S.erase e, perturbCost c e α x = ∑ x ∈ S.erase e, c x :=
    Finset.sum_congr rfl fun x hx ↦ perturbCost_ne c (Finset.ne_of_mem_erase hx) α
  rw [hrest]
  ring

theorem sumObj_perturbCost_of_notMem [DecidableEq E] (c : E → ℝ) {S : Finset E} {e : E}
    (he : e ∉ S) (α : ℝ) :
    sumObj (perturbCost c e α) S = sumObj c S := by
  unfold sumObj
  exact Finset.sum_congr rfl fun x hx ↦ perturbCost_ne c (fun h ↦ by subst h; exact he hx) α

theorem maxObj_perturbCost_of_mem [DecidableEq E] (c : E → ℝ) {S : Finset E} {e : E}
    (he : e ∈ S) (α : ℝ) :
    maxObj (perturbCost c e α) S = ((c e + α : ℝ) : EReal) ⊔ maxObj c (S.erase e) := by
  unfold maxObj
  conv_lhs => rw [← Finset.insert_erase he]
  rw [Finset.sup_insert, perturbCost_same]
  congr 1
  exact Finset.sup_congr rfl fun x hx ↦ by rw [perturbCost_ne c (Finset.ne_of_mem_erase hx) α]

theorem maxObj_perturbCost_of_notMem [DecidableEq E] (c : E → ℝ) {S : Finset E} {e : E}
    (he : e ∉ S) (α : ℝ) :
    maxObj (perturbCost c e α) S = maxObj c S := by
  unfold maxObj
  exact Finset.sup_congr rfl fun x hx ↦ by
    rw [perturbCost_ne c (fun h ↦ by subst h; exact he hx) α]

theorem minObj_perturbCost_of_mem [DecidableEq E] (c : E → ℝ) {S : Finset E} {e : E}
    (he : e ∈ S) (α : ℝ) :
    minObj (perturbCost c e α) S = ((c e + α : ℝ) : EReal) ⊓ minObj c (S.erase e) := by
  unfold minObj
  conv_lhs => rw [← Finset.insert_erase he]
  rw [Finset.inf_insert, perturbCost_same]
  congr 1
  exact Finset.inf_congr rfl fun x hx ↦ by rw [perturbCost_ne c (Finset.ne_of_mem_erase hx) α]

theorem minObj_perturbCost_of_notMem [DecidableEq E] (c : E → ℝ) {S : Finset E} {e : E}
    (he : e ∉ S) (α : ℝ) :
    minObj (perturbCost c e α) S = minObj c S := by
  unfold minObj
  exact Finset.inf_congr rfl fun x hx ↦ by
    rw [perturbCost_ne c (fun h ↦ by subst h; exact he hx) α]

private theorem iSup_nonneg_eq_top {P : ℝ → Prop} (hP : ∀ α : ℝ, 0 ≤ α → P α) :
    (⨆ (α : ℝ) (_ : 0 ≤ α) (_ : P α), (α : EReal)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  cases x with
  | bot => exact bot_le
  | top => exact absurd hx (lt_irrefl _)
  | coe r =>
    have hmax : 0 ≤ max r 0 := le_max_right r 0
    calc ((r : ℝ) : EReal) ≤ ((max r 0 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (le_max_left r 0)
      _ ≤ ⨆ (α : ℝ) (_ : 0 ≤ α) (_ : P α), (α : EReal) :=
          le_iSup_of_le (max r 0) (le_iSup_of_le hmax (le_iSup_of_le (hP _ hmax) le_rfl))

private theorem iSup_nonneg_eq_coe {P : ℝ → Prop} {M : ℝ} (hM : 0 ≤ M)
    (hiff : ∀ α : ℝ, 0 ≤ α → (P α ↔ α ≤ M)) :
    (⨆ (α : ℝ) (_ : 0 ≤ α) (_ : P α), (α : EReal)) = (M : EReal) := by
  apply le_antisymm
  · refine iSup_le fun α ↦ iSup_le fun hα ↦ iSup_le fun hP ↦ ?_
    exact EReal.coe_le_coe_iff.mpr ((hiff α hα).mp hP)
  · exact le_iSup_of_le M (le_iSup_of_le hM (le_iSup_of_le ((hiff M hM).mpr le_rfl) le_rfl))

theorem upperToleranceMax_eq_top_of_forall [DecidableEq E] {obj : (E → ℝ) → Finset E → EReal}
    {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E} {e : E}
    (h : ∀ α : ℝ, 0 ≤ α → IsMaxOpt obj F (perturbCost c e α) S) :
    upperToleranceMax obj F c S e = ⊤ :=
  iSup_nonneg_eq_top h

theorem lowerToleranceMax_eq_top_of_forall [DecidableEq E] {obj : (E → ℝ) → Finset E → EReal}
    {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E} {e : E}
    (h : ∀ α : ℝ, 0 ≤ α → IsMaxOpt obj F (perturbCost c e (-α)) S) :
    lowerToleranceMax obj F c S e = ⊤ :=
  iSup_nonneg_eq_top h

theorem upperToleranceMax_eq_coe_of_iff [DecidableEq E] {obj : (E → ℝ) → Finset E → EReal}
    {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E} {e : E} {M : ℝ} (hM : 0 ≤ M)
    (hiff : ∀ α : ℝ, 0 ≤ α → (IsMaxOpt obj F (perturbCost c e α) S ↔ α ≤ M)) :
    upperToleranceMax obj F c S e = (M : EReal) :=
  iSup_nonneg_eq_coe hM hiff

theorem lowerToleranceMax_eq_coe_of_iff [DecidableEq E] {obj : (E → ℝ) → Finset E → EReal}
    {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E} {e : E} {M : ℝ} (hM : 0 ≤ M)
    (hiff : ∀ α : ℝ, 0 ≤ α → (IsMaxOpt obj F (perturbCost c e (-α)) S ↔ α ≤ M)) :
    lowerToleranceMax obj F c S e = (M : EReal) :=
  iSup_nonneg_eq_coe hM hiff

private theorem finset_inf_eq_top_or_coe {α : Type*} (s : Finset α) (f : α → EReal)
    (hbot : ∀ x ∈ s, f x ≠ ⊥) (htop : ∀ x ∈ s, f x ≠ ⊤) :
    s = ∅ ∧ s.inf f = ⊤ ∨ ∃ r : ℝ, s.Nonempty ∧ s.inf f = (r : EReal) := by
  by_cases hs : s.Nonempty
  · right
    obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    have hinf : s.inf f = f x := by
      rw [← hmin]
      apply le_antisymm
      · exact Finset.le_inf' hs _ fun y hy ↦ Finset.inf_le hy
      · exact Finset.le_inf fun y hy ↦ Finset.inf'_le f hy
    cases hx_val : f x using EReal.rec with
    | bot => exact absurd hx_val (hbot x hx)
    | coe r => exact ⟨r, hs, hinf.trans hx_val⟩
    | top => exact absurd hx_val (htop x hx)
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨rfl, Finset.inf_empty⟩

private theorem finset_sup_eq_bot_or_coe {α : Type*} (s : Finset α) (f : α → EReal)
    (hbot : ∀ x ∈ s, f x ≠ ⊥) (htop : ∀ x ∈ s, f x ≠ ⊤) :
    s = ∅ ∧ s.sup f = ⊥ ∨ ∃ r : ℝ, s.Nonempty ∧ s.sup f = (r : EReal) := by
  by_cases hs : s.Nonempty
  · right
    obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    have hsup : s.sup f = f x := by
      rw [← hmax]
      apply le_antisymm
      · exact Finset.sup_le fun y hy ↦ Finset.le_sup' f hy
      · exact Finset.sup'_le hs _ fun y hy ↦ Finset.le_sup hy
    cases hx_val : f x using EReal.rec with
    | bot => exact absurd hx_val (hbot x hx)
    | coe r => exact ⟨r, hs, hsup.trans hx_val⟩
    | top => exact absurd hx_val (htop x hx)
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨rfl, Finset.sup_empty⟩

end BasicAPI

section Statement1Additive

variable {E : Type*} [DecidableEq E]

private lemma mem_of_feasibleWithout_eq_empty {F : Finset (Finset E)} {e : E}
    (hempty : feasibleWithout F e = ∅) {T : Finset E} (hT : T ∈ F) : e ∈ T := by
  by_contra hnot
  have : T ∈ feasibleWithout F e := mem_feasibleWithout.mpr ⟨hT, hnot⟩
  rw [hempty] at this
  exact Finset.notMem_empty T this

/-- **Statement 1 (additive minimization, upper tolerance)** (`main.tex:119`):
for an additive minimization problem with optimal solution `S*`,
`u_{S*}(e) = f_c(F_{-e}) - f_c(F)` if `e ∈ S*`, and `u_{S*}(e) = +∞` if `e ∉ S*`. -/
theorem upperToleranceMin_sum {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E}
    (hS : IsMinOpt sumObjEReal F c S) (e : E) :
    upperToleranceMin sumObjEReal F c S e =
      if e ∈ S then minVal sumObjEReal (feasibleWithout F e) c - minVal sumObjEReal F c
      else ⊤ := by
  unfold upperToleranceMin
  split_ifs with he
  · rw [minVal_eq_of_isMinOpt hS]
    rcases finset_inf_eq_top_or_coe (feasibleWithout F e) (sumObjEReal c)
        (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _) with
        ⟨hempty, hinf⟩ | ⟨r, hne, hinf⟩
    · rw [minVal, hinf, sumObjEReal, EReal.top_sub_coe]
      apply iSup_nonneg_eq_top
      intro α _
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      have heT : e ∈ T := mem_of_feasibleWithout_eq_empty hempty hT
      simp only [sumObjEReal, sumObj_perturbCost_of_mem c he, sumObj_perturbCost_of_mem c heT]
      exact EReal.coe_le_coe_iff.mpr
        (add_le_add_left (EReal.coe_le_coe_iff.mp (hS.2 T hT)) α)
    · rw [minVal, hinf, sumObjEReal, ← EReal.coe_sub]
      have hle : sumObj c S ≤ r := by
        rw [← EReal.coe_le_coe_iff, ← hinf]
        exact Finset.le_inf fun T hT ↦ hS.2 T (mem_feasibleWithout.mp hT).1
      apply iSup_nonneg_eq_coe (sub_nonneg.mpr hle)
      intro α _
      constructor
      · intro hopt
        have hr : ((sumObj c S + α : ℝ) : EReal) ≤ (r : EReal) := by
          rw [← hinf]
          refine Finset.le_inf fun T hT ↦ ?_
          have hT' := mem_feasibleWithout.mp hT
          have h1 := hopt.2 T hT'.1
          simp only [sumObjEReal, sumObj_perturbCost_of_mem c he,
            sumObj_perturbCost_of_notMem c hT'.2] at h1
          exact h1
        linarith [EReal.coe_le_coe_iff.mp hr]
      · intro hα
        refine ⟨hS.1, fun T hT ↦ ?_⟩
        by_cases heT : e ∈ T
        · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he, sumObj_perturbCost_of_mem c heT]
          exact EReal.coe_le_coe_iff.mpr
            (add_le_add_left (EReal.coe_le_coe_iff.mp (hS.2 T hT)) α)
        · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he,
            sumObj_perturbCost_of_notMem c heT]
          have hrT : (r : EReal) ≤ sumObjEReal c T := by
            rw [← hinf]
            exact Finset.inf_le (mem_feasibleWithout.mpr ⟨hT, heT⟩)
          have h1 : r ≤ sumObj c T := EReal.coe_le_coe_iff.mp hrT
          exact EReal.coe_le_coe_iff.mpr (by linarith)
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    by_cases heT : e ∈ T
    · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he, sumObj_perturbCost_of_mem c heT]
      have h1 : sumObj c S ≤ sumObj c T := EReal.coe_le_coe_iff.mp (hS.2 T hT)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
        sumObj_perturbCost_of_notMem c heT]
      exact hS.2 T hT

/-- **Statement 1 (additive minimization, lower tolerance)** (`main.tex:120`):
for an additive minimization problem with optimal solution `S*`,
`l_{S*}(e) = f_c(F_{+e}) - f_c(F)` if `e ∉ S*`, and `l_{S*}(e) = +∞` if `e ∈ S*`. -/
theorem lowerToleranceMin_sum {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E}
    (hS : IsMinOpt sumObjEReal F c S) (e : E) :
    lowerToleranceMin sumObjEReal F c S e =
      if e ∈ S then ⊤
      else minVal sumObjEReal (feasibleWith F e) c - minVal sumObjEReal F c := by
  unfold lowerToleranceMin
  split_ifs with he
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    by_cases heT : e ∈ T
    · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he, sumObj_perturbCost_of_mem c heT]
      have h1 : sumObj c S ≤ sumObj c T := EReal.coe_le_coe_iff.mp (hS.2 T hT)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he,
        sumObj_perturbCost_of_notMem c heT]
      have h1 : sumObj c S ≤ sumObj c T := EReal.coe_le_coe_iff.mp (hS.2 T hT)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · rw [minVal_eq_of_isMinOpt hS]
    rcases finset_inf_eq_top_or_coe (feasibleWith F e) (sumObjEReal c)
        (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _) with
        ⟨hempty, hinf⟩ | ⟨r, _, hinf⟩
    · rw [minVal, hinf, sumObjEReal, EReal.top_sub_coe]
      apply iSup_nonneg_eq_top
      intro α _
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      have heT : e ∉ T := fun hm ↦ by
        have : T ∈ feasibleWith F e := mem_feasibleWith.mpr ⟨hT, hm⟩
        rw [hempty] at this
        exact Finset.notMem_empty T this
      simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
        sumObj_perturbCost_of_notMem c heT]
      exact hS.2 T hT
    · rw [minVal, hinf, sumObjEReal, ← EReal.coe_sub]
      have hle : sumObj c S ≤ r := by
        rw [← EReal.coe_le_coe_iff, ← hinf]
        exact Finset.le_inf fun T hT ↦ hS.2 T (mem_feasibleWith.mp hT).1
      apply iSup_nonneg_eq_coe (sub_nonneg.mpr hle)
      intro α _
      constructor
      · intro hopt
        have hr : ((sumObj c S + α : ℝ) : EReal) ≤ (r : EReal) := by
          rw [← hinf]
          refine Finset.le_inf fun T hT ↦ ?_
          have hT' := mem_feasibleWith.mp hT
          have h1 := hopt.2 T hT'.1
          simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
            sumObj_perturbCost_of_mem c hT'.2] at h1
          exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp h1])
        linarith [EReal.coe_le_coe_iff.mp hr]
      · intro hα
        refine ⟨hS.1, fun T hT ↦ ?_⟩
        by_cases heT : e ∈ T
        · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
            sumObj_perturbCost_of_mem c heT]
          have hrT : (r : EReal) ≤ sumObjEReal c T := by
            rw [← hinf]
            exact Finset.inf_le (mem_feasibleWith.mpr ⟨hT, heT⟩)
          have h1 : r ≤ sumObj c T := EReal.coe_le_coe_iff.mp hrT
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
            sumObj_perturbCost_of_notMem c heT]
          exact hS.2 T hT

/-- **Statement 1 (additive maximization, upper tolerance)** (`main.tex:130`):
for an additive maximization problem with optimal solution `S*`,
`u_{S*}(e) = f_c(F) - f_c(F_{+e})` if `e ∉ S*`, and `u_{S*}(e) = +∞` if `e ∈ S*`. -/
theorem upperToleranceMax_sum {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E}
    (hS : IsMaxOpt sumObjEReal F c S) (e : E) :
    upperToleranceMax sumObjEReal F c S e =
      if e ∈ S then ⊤
      else maxVal sumObjEReal F c - maxVal sumObjEReal (feasibleWith F e) c := by
  unfold upperToleranceMax
  split_ifs with he
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    by_cases heT : e ∈ T
    · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he, sumObj_perturbCost_of_mem c heT]
      have h1 : sumObj c T ≤ sumObj c S := EReal.coe_le_coe_iff.mp (hS.2 T hT)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he,
        sumObj_perturbCost_of_notMem c heT]
      have h1 : sumObj c T ≤ sumObj c S := EReal.coe_le_coe_iff.mp (hS.2 T hT)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · rw [maxVal_eq_of_isMaxOpt hS]
    rcases finset_sup_eq_bot_or_coe (feasibleWith F e) (sumObjEReal c)
        (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _) with
        ⟨hempty, hsup⟩ | ⟨r, _, hsup⟩
    · rw [maxVal, hsup, sumObjEReal, EReal.coe_sub_bot]
      apply iSup_nonneg_eq_top
      intro α _
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      have heT : e ∉ T := fun hm ↦ by
        have : T ∈ feasibleWith F e := mem_feasibleWith.mpr ⟨hT, hm⟩
        rw [hempty] at this
        exact Finset.notMem_empty T this
      simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
        sumObj_perturbCost_of_notMem c heT]
      exact hS.2 T hT
    · rw [maxVal, hsup, sumObjEReal, ← EReal.coe_sub]
      have hle : r ≤ sumObj c S := by
        rw [← EReal.coe_le_coe_iff, ← hsup]
        exact Finset.sup_le fun T hT ↦ hS.2 T (mem_feasibleWith.mp hT).1
      apply iSup_nonneg_eq_coe (sub_nonneg.mpr hle)
      intro α _
      constructor
      · intro hopt
        have hr : (r : EReal) ≤ ((sumObj c S - α : ℝ) : EReal) := by
          rw [← hsup]
          refine Finset.sup_le fun T hT ↦ ?_
          have hT' := mem_feasibleWith.mp hT
          have h1 := hopt.2 T hT'.1
          simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
            sumObj_perturbCost_of_mem c hT'.2] at h1
          exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp h1])
        linarith [EReal.coe_le_coe_iff.mp hr]
      · intro hα
        refine ⟨hS.1, fun T hT ↦ ?_⟩
        by_cases heT : e ∈ T
        · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
            sumObj_perturbCost_of_mem c heT]
          have hTr : sumObjEReal c T ≤ (r : EReal) := by
            rw [← hsup]
            exact Finset.le_sup (mem_feasibleWith.mpr ⟨hT, heT⟩)
          have h1 : sumObj c T ≤ r := EReal.coe_le_coe_iff.mp hTr
          exact EReal.coe_le_coe_iff.mpr (by linarith)
        · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
            sumObj_perturbCost_of_notMem c heT]
          exact hS.2 T hT

/-- **Statement 1 (additive maximization, lower tolerance)** (`main.tex:131`):
for an additive maximization problem with optimal solution `S*`,
`l_{S*}(e) = f_c(F) - f_c(F_{-e})` if `e ∈ S*`, and `l_{S*}(e) = +∞` if `e ∉ S*`. -/
theorem lowerToleranceMax_sum {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E}
    (hS : IsMaxOpt sumObjEReal F c S) (e : E) :
    lowerToleranceMax sumObjEReal F c S e =
      if e ∈ S then maxVal sumObjEReal F c - maxVal sumObjEReal (feasibleWithout F e) c
      else ⊤ := by
  unfold lowerToleranceMax
  split_ifs with he
  · rw [maxVal_eq_of_isMaxOpt hS]
    rcases finset_sup_eq_bot_or_coe (feasibleWithout F e) (sumObjEReal c)
        (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _) with
        ⟨hempty, hsup⟩ | ⟨r, hne, hsup⟩
    · rw [maxVal, hsup, sumObjEReal, EReal.coe_sub_bot]
      apply iSup_nonneg_eq_top
      intro α _
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      have heT : e ∈ T := mem_of_feasibleWithout_eq_empty hempty hT
      simp only [sumObjEReal, sumObj_perturbCost_of_mem c he, sumObj_perturbCost_of_mem c heT]
      exact EReal.coe_le_coe_iff.mpr
        (add_le_add_left (EReal.coe_le_coe_iff.mp (hS.2 T hT)) (-α))
    · rw [maxVal, hsup, sumObjEReal, ← EReal.coe_sub]
      have hle : r ≤ sumObj c S := by
        rw [← EReal.coe_le_coe_iff, ← hsup]
        exact Finset.sup_le fun T hT ↦ hS.2 T (mem_feasibleWithout.mp hT).1
      apply iSup_nonneg_eq_coe (sub_nonneg.mpr hle)
      intro α _
      constructor
      · intro hopt
        have hr : (r : EReal) ≤ ((sumObj c S - α : ℝ) : EReal) := by
          rw [← hsup]
          refine Finset.sup_le fun T hT ↦ ?_
          have hT' := mem_feasibleWithout.mp hT
          have h1 := hopt.2 T hT'.1
          simp only [sumObjEReal, sumObj_perturbCost_of_mem c he,
            sumObj_perturbCost_of_notMem c hT'.2] at h1
          exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp h1])
        linarith [EReal.coe_le_coe_iff.mp hr]
      · intro hα
        refine ⟨hS.1, fun T hT ↦ ?_⟩
        by_cases heT : e ∈ T
        · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he, sumObj_perturbCost_of_mem c heT]
          exact EReal.coe_le_coe_iff.mpr
            (add_le_add_left (EReal.coe_le_coe_iff.mp (hS.2 T hT)) (-α))
        · simp only [sumObjEReal, sumObj_perturbCost_of_mem c he,
            sumObj_perturbCost_of_notMem c heT]
          have hTr : sumObjEReal c T ≤ (r : EReal) := by
            rw [← hsup]
            exact Finset.le_sup (mem_feasibleWithout.mpr ⟨hT, heT⟩)
          have h1 : sumObj c T ≤ r := EReal.coe_le_coe_iff.mp hTr
          exact EReal.coe_le_coe_iff.mpr (by linarith)
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    by_cases heT : e ∈ T
    · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he, sumObj_perturbCost_of_mem c heT]
      have h1 : sumObj c T ≤ sumObj c S := EReal.coe_le_coe_iff.mp (hS.2 T hT)
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    · simp only [sumObjEReal, sumObj_perturbCost_of_notMem c he,
        sumObj_perturbCost_of_notMem c heT]
      exact hS.2 T hT

/-- For an additive minimization problem, any two optimal solutions that both have finite upper
tolerance at `e` assign the exact same upper tolerance (`main.tex:140`). -/
theorem upperToleranceMin_sum_indep {F : Finset (Finset E)} {c : E → ℝ} {S₁ S₂ : Finset E}
    (h₁ : IsMinOpt sumObjEReal F c S₁) (h₂ : IsMinOpt sumObjEReal F c S₂) {e : E}
    (hfin₁ : upperToleranceMin sumObjEReal F c S₁ e ≠ ⊤)
    (hfin₂ : upperToleranceMin sumObjEReal F c S₂ e ≠ ⊤) :
    upperToleranceMin sumObjEReal F c S₁ e = upperToleranceMin sumObjEReal F c S₂ e := by
  rw [upperToleranceMin_sum h₁] at hfin₁ ⊢
  rw [upperToleranceMin_sum h₂] at hfin₂ ⊢
  split_ifs at hfin₁ hfin₂ ⊢ with h1 h2
  · rfl
  · exact absurd rfl hfin₂
  · exact absurd rfl hfin₁
  · exact absurd rfl hfin₁

/-- For an additive maximization problem, any two optimal solutions that both have finite lower
tolerance at `e` assign the exact same lower tolerance (`main.tex:140`). -/
theorem lowerToleranceMax_sum_indep {F : Finset (Finset E)} {c : E → ℝ} {S₁ S₂ : Finset E}
    (h₁ : IsMaxOpt sumObjEReal F c S₁) (h₂ : IsMaxOpt sumObjEReal F c S₂) {e : E}
    (hfin₁ : lowerToleranceMax sumObjEReal F c S₁ e ≠ ⊤)
    (hfin₂ : lowerToleranceMax sumObjEReal F c S₂ e ≠ ⊤) :
    lowerToleranceMax sumObjEReal F c S₁ e = lowerToleranceMax sumObjEReal F c S₂ e := by
  rw [lowerToleranceMax_sum h₁] at hfin₁ ⊢
  rw [lowerToleranceMax_sum h₂] at hfin₂ ⊢
  split_ifs at hfin₁ hfin₂ ⊢ with h1 h2
  · rfl
  · exact absurd rfl hfin₂
  · exact absurd rfl hfin₁
  · exact absurd rfl hfin₁

end Statement1Additive

section Statement1Bottleneck

variable {E : Type*} [DecidableEq E]

/-- **Statement 1 (min-max bottleneck, upper tolerance)** (`main.tex:124`):
for a min-max bottleneck problem on nonempty feasible subsets with optimal solution `S*`,
`u_{S*}(e) = f_c(F_{-e}) - c(e)` if `e ∈ S*`, and `u_{S*}(e) = +∞` if `e ∉ S*`. -/
theorem upperToleranceMin_max {F : Finset (Finset E)} (hF : ∀ S ∈ F, S.Nonempty)
    {c : E → ℝ} {S : Finset E} (hS : IsMinOpt maxObj F c S) (e : E) :
    upperToleranceMin maxObj F c S e =
      if e ∈ S then minVal maxObj (feasibleWithout F e) c - (c e : EReal)
      else ⊤ := by
  unfold upperToleranceMin
  split_ifs with he
  · rcases finset_inf_eq_top_or_coe (feasibleWithout F e) (maxObj c)
        (fun T hT ↦ maxObj_ne_bot (hF T (mem_feasibleWithout.mp hT).1))
        (fun _ _ ↦ maxObj_ne_top) with ⟨hempty, hinf⟩ | ⟨r, _, hinf⟩
    · rw [minVal, hinf, EReal.top_sub_coe]
      apply iSup_nonneg_eq_top
      intro α _
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      have heT : e ∈ T := mem_of_feasibleWithout_eq_empty hempty hT
      rw [maxObj_perturbCost_of_mem c he, maxObj_perturbCost_of_mem c heT]
      have hST : maxObj c S ≤ maxObj c T := hS.2 T hT
      have hS_eq : maxObj c S = (c e : EReal) ⊔ maxObj c (S.erase e) := by
        simpa using maxObj_perturbCost_of_mem c he 0
      have hT_eq : maxObj c T = (c e : EReal) ⊔ maxObj c (T.erase e) := by
        simpa using maxObj_perturbCost_of_mem c heT 0
      refine sup_le le_sup_left ?_
      have h1 : maxObj c (S.erase e) ≤ maxObj c T :=
        (le_sup_right.trans_eq hS_eq.symm).trans hST
      rw [hT_eq] at h1
      rcases le_max_iff.mp h1 with hce | hTe
      · exact hce.trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans le_sup_left)
      · exact hTe.trans le_sup_right
    · rw [minVal, hinf, ← EReal.coe_sub]
      have hce_le_r : c e ≤ r := by
        rw [← EReal.coe_le_coe_iff, ← hinf]
        refine Finset.le_inf fun T hT ↦ ?_
        have hceS : (c e : EReal) ≤ maxObj c S := Finset.le_sup (f := fun x ↦ (c x : EReal)) he
        exact hceS.trans (hS.2 T (mem_feasibleWithout.mp hT).1)
      apply iSup_nonneg_eq_coe (sub_nonneg.mpr hce_le_r)
      intro α hα
      constructor
      · intro hopt
        have hr : ((c e + α : ℝ) : EReal) ≤ (r : EReal) := by
          rw [← hinf]
          refine Finset.le_inf fun T hT ↦ ?_
          have hT' := mem_feasibleWithout.mp hT
          have h1 := hopt.2 T hT'.1
          rw [maxObj_perturbCost_of_mem c he, maxObj_perturbCost_of_notMem c hT'.2] at h1
          exact le_sup_left.trans h1
        linarith [EReal.coe_le_coe_iff.mp hr]
      · intro hαle
        refine ⟨hS.1, fun T hT ↦ ?_⟩
        by_cases heT : e ∈ T
        · rw [maxObj_perturbCost_of_mem c he, maxObj_perturbCost_of_mem c heT]
          have hS_eq : maxObj c S = (c e : EReal) ⊔ maxObj c (S.erase e) := by
            simpa using maxObj_perturbCost_of_mem c he 0
          have hT_eq : maxObj c T = (c e : EReal) ⊔ maxObj c (T.erase e) := by
            simpa using maxObj_perturbCost_of_mem c heT 0
          refine sup_le le_sup_left ?_
          have h1 : maxObj c (S.erase e) ≤ maxObj c T :=
            (le_sup_right.trans_eq hS_eq.symm).trans (hS.2 T hT)
          rw [hT_eq] at h1
          rcases le_max_iff.mp h1 with hce | hTe
          · exact hce.trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans le_sup_left)
          · exact hTe.trans le_sup_right
        · rw [maxObj_perturbCost_of_mem c he, maxObj_perturbCost_of_notMem c heT]
          have hrT : (r : EReal) ≤ maxObj c T := by
            rw [← hinf]; exact Finset.inf_le (mem_feasibleWithout.mpr ⟨hT, heT⟩)
          have hS_eq : maxObj c S = (c e : EReal) ⊔ maxObj c (S.erase e) := by
            simpa using maxObj_perturbCost_of_mem c he 0
          refine sup_le ((EReal.coe_le_coe_iff.mpr (by linarith)).trans hrT) ?_
          exact (le_sup_right.trans_eq hS_eq.symm).trans (hS.2 T hT)
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    rw [maxObj_perturbCost_of_notMem c he]
    by_cases heT : e ∈ T
    · rw [maxObj_perturbCost_of_mem c heT]
      have hT_eq : maxObj c T = (c e : EReal) ⊔ maxObj c (T.erase e) := by
        simpa using maxObj_perturbCost_of_mem c heT 0
      refine (hS.2 T hT).trans ?_
      rw [hT_eq]
      exact sup_le_sup_right (EReal.coe_le_coe_iff.mpr (by linarith)) _
    · rw [maxObj_perturbCost_of_notMem c heT]
      exact hS.2 T hT

/-- **Statement 1 (min-max bottleneck, lower tolerance, `e ∉ S*`)** (repaired from
`main.tex:125-126`):
for `e ∉ S*`, `l_{S*}(e) = c(e) - f_c(F)` when `min_{T ∈ F_{+e}} max_{e' ∈ T \ {e}} c(e') < f_c(F)`,
and `+∞` otherwise. -/
theorem lowerToleranceMin_max_notMem {F : Finset (Finset E)} (hF : ∀ S ∈ F, S.Nonempty)
    {c : E → ℝ} {S : Finset E} (hS : IsMinOpt maxObj F c S) {e : E} (he : e ∉ S) :
    lowerToleranceMin maxObj F c S e =
      if ((feasibleWith F e).inf fun T ↦ maxObj c (T.erase e)) < minVal maxObj F c
      then (c e : EReal) - minVal maxObj F c
      else ⊤ := by
  unfold lowerToleranceMin
  rw [minVal_eq_of_isMinOpt hS]
  have hS_ne : S.Nonempty := hF S hS.1
  set v : ℝ := S.sup' hS_ne c
  have hv : maxObj c S = (v : EReal) := maxObj_eq_sup' hS_ne
  rw [hv]
  split_ifs with hlt
  · rw [← EReal.coe_sub]
    have hex : ∃ T₀ ∈ feasibleWith F e, maxObj c (T₀.erase e) < (v : EReal) := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (Finset.le_inf hall) hlt
    obtain ⟨T₀, hT₀, hT₀lt⟩ := hex
    have hT₀' := mem_feasibleWith.mp hT₀
    have hv_le_ce : v ≤ c e := by
      have h1 : (v : EReal) ≤ maxObj c T₀ := hv ▸ hS.2 T₀ hT₀'.1
      have hT₀_eq : maxObj c T₀ = (c e : EReal) ⊔ maxObj c (T₀.erase e) := by
        simpa using maxObj_perturbCost_of_mem c hT₀'.2 0
      rw [hT₀_eq] at h1
      rcases le_max_iff.mp h1 with hce | hrest
      · exact EReal.coe_le_coe_iff.mp hce
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    apply iSup_nonneg_eq_coe (sub_nonneg.mpr hv_le_ce)
    intro α _
    constructor
    · intro hopt
      have h1 := hopt.2 T₀ hT₀'.1
      rw [maxObj_perturbCost_of_notMem c he, hv, maxObj_perturbCost_of_mem c hT₀'.2] at h1
      rcases le_max_iff.mp h1 with hce | hrest
      · linarith [EReal.coe_le_coe_iff.mp hce]
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    · intro hαle
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      rw [maxObj_perturbCost_of_notMem c he, hv]
      by_cases heT : e ∈ T
      · rw [maxObj_perturbCost_of_mem c heT]
        exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans le_sup_left
      · rw [maxObj_perturbCost_of_notMem c heT]
        exact hv ▸ hS.2 T hT
  · apply iSup_nonneg_eq_top
    intro α _
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    rw [maxObj_perturbCost_of_notMem c he, hv]
    by_cases heT : e ∈ T
    · rw [maxObj_perturbCost_of_mem c heT]
      have hge : (v : EReal) ≤ maxObj c (T.erase e) :=
        (le_of_not_gt hlt).trans (Finset.inf_le (mem_feasibleWith.mpr ⟨hT, heT⟩))
      exact hge.trans le_sup_right
    · rw [maxObj_perturbCost_of_notMem c heT]
      exact hv ▸ hS.2 T hT

/-- **Statement 1 (min-max bottleneck, lower tolerance, `e ∈ S*`)** (repaired from
`main.tex:125-126`):
for `e ∈ S*`, `l_{S*}(e) = c(e) - max_{e' ∈ S* \ {e}} c(e')` when
`min_{T ∈ F_{+e}} max_{e' ∈ T \ {e}} c(e') < max_{e' ∈ S* \ {e}} c(e')`, and `+∞` otherwise. -/
theorem lowerToleranceMin_max_mem {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E}
    (hS : IsMinOpt maxObj F c S) {e : E} (he : e ∈ S) :
    lowerToleranceMin maxObj F c S e =
      if ((feasibleWith F e).inf fun T ↦ maxObj c (T.erase e)) < maxObj c (S.erase e)
      then (c e : EReal) - maxObj c (S.erase e)
      else ⊤ := by
  unfold lowerToleranceMin
  split_ifs with hlt
  · have hSerase_ne : (S.erase e).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hlt
      exact not_lt_bot hlt
    set a : ℝ := (S.erase e).sup' hSerase_ne c
    have ha : maxObj c (S.erase e) = (a : EReal) := maxObj_eq_sup' hSerase_ne
    rw [ha] at hlt ⊢
    rw [← EReal.coe_sub]
    have hex : ∃ T₀ ∈ feasibleWith F e, maxObj c (T₀.erase e) < (a : EReal) := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (Finset.le_inf hall) hlt
    obtain ⟨T₀, hT₀, hT₀lt⟩ := hex
    have hT₀' := mem_feasibleWith.mp hT₀
    have ha_le_ce : a ≤ c e := by
      have hS_eq : maxObj c S = (c e : EReal) ⊔ (a : EReal) := by
        rw [← ha]; simpa using maxObj_perturbCost_of_mem c he 0
      have hT₀_eq : maxObj c T₀ = (c e : EReal) ⊔ maxObj c (T₀.erase e) := by
        simpa using maxObj_perturbCost_of_mem c hT₀'.2 0
      have h1 : (a : EReal) ≤ maxObj c T₀ :=
        (le_sup_right.trans_eq hS_eq.symm).trans (hS.2 T₀ hT₀'.1)
      rw [hT₀_eq] at h1
      rcases le_max_iff.mp h1 with hce | hrest
      · exact EReal.coe_le_coe_iff.mp hce
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    apply iSup_nonneg_eq_coe (sub_nonneg.mpr ha_le_ce)
    intro α hα
    constructor
    · intro hopt
      have h1 := hopt.2 T₀ hT₀'.1
      rw [maxObj_perturbCost_of_mem c he, ha, maxObj_perturbCost_of_mem c hT₀'.2] at h1
      have h2 : (a : EReal) ≤ ((c e + -α : ℝ) : EReal) ⊔ maxObj c (T₀.erase e) :=
        le_sup_right.trans h1
      rcases le_max_iff.mp h2 with hce | hrest
      · linarith [EReal.coe_le_coe_iff.mp hce]
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    · intro hαle
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      by_cases heT : e ∈ T
      · rw [maxObj_perturbCost_of_mem c he, ha, maxObj_perturbCost_of_mem c heT]
        exact sup_le le_sup_left ((EReal.coe_le_coe_iff.mpr (by linarith)).trans le_sup_left)
      · rw [maxObj_perturbCost_of_mem c he, ha, maxObj_perturbCost_of_notMem c heT]
        have hS_eq : maxObj c S = (c e : EReal) ⊔ (a : EReal) := by
          rw [← ha]; simpa using maxObj_perturbCost_of_mem c he 0
        have hleS : ((c e + -α : ℝ) : EReal) ⊔ (a : EReal) ≤ maxObj c S := by
          rw [hS_eq]
          exact sup_le_sup_right (EReal.coe_le_coe_iff.mpr (by linarith)) _
        exact hleS.trans (hS.2 T hT)
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    by_cases heT : e ∈ T
    · rw [maxObj_perturbCost_of_mem c he, maxObj_perturbCost_of_mem c heT]
      have hge : maxObj c (S.erase e) ≤ maxObj c (T.erase e) :=
        (le_of_not_gt hlt).trans (Finset.inf_le (mem_feasibleWith.mpr ⟨hT, heT⟩))
      exact sup_le_sup_left hge _
    · rw [maxObj_perturbCost_of_mem c he, maxObj_perturbCost_of_notMem c heT]
      have hS_eq : maxObj c S = (c e : EReal) ⊔ maxObj c (S.erase e) := by
        simpa using maxObj_perturbCost_of_mem c he 0
      have hleS : ((c e + -α : ℝ) : EReal) ⊔ maxObj c (S.erase e) ≤ maxObj c S := by
        rw [hS_eq]
        exact sup_le_sup_right (EReal.coe_le_coe_iff.mpr (by linarith)) _
      exact hleS.trans (hS.2 T hT)

/-- **Statement 1 (max-min bottleneck, lower tolerance)** (`main.tex:137`):
for a max-min bottleneck problem on nonempty feasible subsets with optimal solution `S*`,
`l_{S*}(e) = c(e) - f_c(F_{-e})` if `e ∈ S*`, and `l_{S*}(e) = +∞` if `e ∉ S*`. -/
theorem lowerToleranceMax_min {F : Finset (Finset E)} (hF : ∀ S ∈ F, S.Nonempty)
    {c : E → ℝ} {S : Finset E} (hS : IsMaxOpt minObj F c S) (e : E) :
    lowerToleranceMax minObj F c S e =
      if e ∈ S then (c e : EReal) - maxVal minObj (feasibleWithout F e) c
      else ⊤ := by
  unfold lowerToleranceMax
  split_ifs with he
  · rcases finset_sup_eq_bot_or_coe (feasibleWithout F e) (minObj c)
        (fun _ _ ↦ minObj_ne_bot)
        (fun T hT ↦ minObj_ne_top (hF T (mem_feasibleWithout.mp hT).1)) with
        ⟨hempty, hsup⟩ | ⟨r, _, hsup⟩
    · rw [maxVal, hsup, EReal.coe_sub_bot]
      apply iSup_nonneg_eq_top
      intro α hα
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      have heT : e ∈ T := mem_of_feasibleWithout_eq_empty hempty hT
      rw [minObj_perturbCost_of_mem c he, minObj_perturbCost_of_mem c heT]
      have hS_eq : minObj c S = (c e : EReal) ⊓ minObj c (S.erase e) := by
        simpa using minObj_perturbCost_of_mem c he 0
      have hT_eq : minObj c T = (c e : EReal) ⊓ minObj c (T.erase e) := by
        simpa using minObj_perturbCost_of_mem c heT 0
      refine le_inf inf_le_left ?_
      have h1 : minObj c T ≤ minObj c (S.erase e) :=
        (hS.2 T hT).trans (hS_eq ▸ inf_le_right)
      rw [hT_eq] at h1
      rcases min_le_iff.mp h1 with hce | hTe
      · exact inf_le_left.trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans hce)
      · exact inf_le_right.trans hTe
    · rw [maxVal, hsup, ← EReal.coe_sub]
      have hr_le_ce : r ≤ c e := by
        rw [← EReal.coe_le_coe_iff, ← hsup]
        refine Finset.sup_le fun T hT ↦ ?_
        have hSce : minObj c S ≤ (c e : EReal) := Finset.inf_le (f := fun x ↦ (c x : EReal)) he
        exact (hS.2 T (mem_feasibleWithout.mp hT).1).trans hSce
      apply iSup_nonneg_eq_coe (sub_nonneg.mpr hr_le_ce)
      intro α hα
      constructor
      · intro hopt
        have hr : (r : EReal) ≤ ((c e + -α : ℝ) : EReal) := by
          rw [← hsup]
          refine Finset.sup_le fun T hT ↦ ?_
          have hT' := mem_feasibleWithout.mp hT
          have h1 := hopt.2 T hT'.1
          rw [minObj_perturbCost_of_mem c he, minObj_perturbCost_of_notMem c hT'.2] at h1
          exact h1.trans inf_le_left
        linarith [EReal.coe_le_coe_iff.mp hr]
      · intro hαle
        refine ⟨hS.1, fun T hT ↦ ?_⟩
        by_cases heT : e ∈ T
        · rw [minObj_perturbCost_of_mem c he, minObj_perturbCost_of_mem c heT]
          have hS_eq : minObj c S = (c e : EReal) ⊓ minObj c (S.erase e) := by
            simpa using minObj_perturbCost_of_mem c he 0
          have hT_eq : minObj c T = (c e : EReal) ⊓ minObj c (T.erase e) := by
            simpa using minObj_perturbCost_of_mem c heT 0
          refine le_inf inf_le_left ?_
          have h1 : minObj c T ≤ minObj c (S.erase e) :=
            (hS.2 T hT).trans (hS_eq ▸ inf_le_right)
          rw [hT_eq] at h1
          rcases min_le_iff.mp h1 with hce | hTe
          · exact inf_le_left.trans ((EReal.coe_le_coe_iff.mpr (by linarith)).trans hce)
          · exact inf_le_right.trans hTe
        · rw [minObj_perturbCost_of_mem c he, minObj_perturbCost_of_notMem c heT]
          have hTr : minObj c T ≤ (r : EReal) := by
            rw [← hsup]; exact Finset.le_sup (mem_feasibleWithout.mpr ⟨hT, heT⟩)
          have hS_eq : minObj c S = (c e : EReal) ⊓ minObj c (S.erase e) := by
            simpa using minObj_perturbCost_of_mem c he 0
          refine le_inf (hTr.trans (EReal.coe_le_coe_iff.mpr (by linarith))) ?_
          exact (hS.2 T hT).trans (hS_eq ▸ inf_le_right)
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    rw [minObj_perturbCost_of_notMem c he]
    by_cases heT : e ∈ T
    · rw [minObj_perturbCost_of_mem c heT]
      have hT_eq : minObj c T = (c e : EReal) ⊓ minObj c (T.erase e) := by
        simpa using minObj_perturbCost_of_mem c heT 0
      refine le_trans ?_ (hS.2 T hT)
      rw [hT_eq]
      exact inf_le_inf_right _ (EReal.coe_le_coe_iff.mpr (by linarith))
    · rw [minObj_perturbCost_of_notMem c heT]
      exact hS.2 T hT

/-- **Statement 1 (max-min bottleneck, upper tolerance, `e ∉ S*`)** (repaired from
`main.tex:135-136`):
for `e ∉ S*`, `u_{S*}(e) = f_c(F) - c(e)` when `max_{T ∈ F_{+e}} min_{e' ∈ T \ {e}} c(e') > f_c(F)`,
and `+∞` otherwise. -/
theorem upperToleranceMax_min_notMem {F : Finset (Finset E)} (hF : ∀ S ∈ F, S.Nonempty)
    {c : E → ℝ} {S : Finset E} (hS : IsMaxOpt minObj F c S) {e : E} (he : e ∉ S) :
    upperToleranceMax minObj F c S e =
      if maxVal minObj F c < ((feasibleWith F e).sup fun T ↦ minObj c (T.erase e))
      then maxVal minObj F c - (c e : EReal)
      else ⊤ := by
  unfold upperToleranceMax
  rw [maxVal_eq_of_isMaxOpt hS]
  have hS_ne : S.Nonempty := hF S hS.1
  set v : ℝ := S.inf' hS_ne c
  have hv : minObj c S = (v : EReal) := minObj_eq_inf' hS_ne
  rw [hv]
  split_ifs with hlt
  · rw [← EReal.coe_sub]
    have hex : ∃ T₀ ∈ feasibleWith F e, (v : EReal) < minObj c (T₀.erase e) := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (Finset.sup_le hall) hlt
    obtain ⟨T₀, hT₀, hT₀lt⟩ := hex
    have hT₀' := mem_feasibleWith.mp hT₀
    have hce_le_v : c e ≤ v := by
      have h1 : minObj c T₀ ≤ (v : EReal) := hv ▸ hS.2 T₀ hT₀'.1
      have hT₀_eq : minObj c T₀ = (c e : EReal) ⊓ minObj c (T₀.erase e) := by
        simpa using minObj_perturbCost_of_mem c hT₀'.2 0
      rw [hT₀_eq] at h1
      rcases min_le_iff.mp h1 with hce | hrest
      · exact EReal.coe_le_coe_iff.mp hce
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    apply iSup_nonneg_eq_coe (sub_nonneg.mpr hce_le_v)
    intro α _
    constructor
    · intro hopt
      have h1 := hopt.2 T₀ hT₀'.1
      rw [minObj_perturbCost_of_notMem c he, hv, minObj_perturbCost_of_mem c hT₀'.2] at h1
      rcases min_le_iff.mp h1 with hce | hrest
      · linarith [EReal.coe_le_coe_iff.mp hce]
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    · intro hαle
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      rw [minObj_perturbCost_of_notMem c he, hv]
      by_cases heT : e ∈ T
      · rw [minObj_perturbCost_of_mem c heT]
        exact inf_le_left.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      · rw [minObj_perturbCost_of_notMem c heT]
        exact hv ▸ hS.2 T hT
  · apply iSup_nonneg_eq_top
    intro α _
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    rw [minObj_perturbCost_of_notMem c he, hv]
    by_cases heT : e ∈ T
    · rw [minObj_perturbCost_of_mem c heT]
      have hle : minObj c (T.erase e) ≤ (v : EReal) :=
        (Finset.le_sup (mem_feasibleWith.mpr ⟨hT, heT⟩)).trans (le_of_not_gt hlt)
      exact inf_le_right.trans hle
    · rw [minObj_perturbCost_of_notMem c heT]
      exact hv ▸ hS.2 T hT

/-- **Statement 1 (max-min bottleneck, upper tolerance, `e ∈ S*`)** (repaired from
`main.tex:135-136`):
for `e ∈ S*`, `u_{S*}(e) = min_{e' ∈ S* \ {e}} c(e') - c(e)` when
`min_{e' ∈ S* \ {e}} c(e') < max_{T ∈ F_{+e}} min_{e' ∈ T \ {e}} c(e')`, and `+∞` otherwise. -/
theorem upperToleranceMax_min_mem {F : Finset (Finset E)} {c : E → ℝ} {S : Finset E}
    (hS : IsMaxOpt minObj F c S) {e : E} (he : e ∈ S) :
    upperToleranceMax minObj F c S e =
      if minObj c (S.erase e) < ((feasibleWith F e).sup fun T ↦ minObj c (T.erase e))
      then minObj c (S.erase e) - (c e : EReal)
      else ⊤ := by
  unfold upperToleranceMax
  split_ifs with hlt
  · have hSerase_ne : (S.erase e).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hlt
      exact not_top_lt hlt
    set a : ℝ := (S.erase e).inf' hSerase_ne c
    have ha : minObj c (S.erase e) = (a : EReal) := minObj_eq_inf' hSerase_ne
    rw [ha] at hlt ⊢
    rw [← EReal.coe_sub]
    have hex : ∃ T₀ ∈ feasibleWith F e, (a : EReal) < minObj c (T₀.erase e) := by
      by_contra hall
      push Not at hall
      exact not_lt_of_ge (Finset.sup_le hall) hlt
    obtain ⟨T₀, hT₀, hT₀lt⟩ := hex
    have hT₀' := mem_feasibleWith.mp hT₀
    have hce_le_a : c e ≤ a := by
      have hS_eq : minObj c S = (c e : EReal) ⊓ (a : EReal) := by
        rw [← ha]; simpa using minObj_perturbCost_of_mem c he 0
      have hT₀_eq : minObj c T₀ = (c e : EReal) ⊓ minObj c (T₀.erase e) := by
        simpa using minObj_perturbCost_of_mem c hT₀'.2 0
      have h1 : minObj c T₀ ≤ (a : EReal) := (hS.2 T₀ hT₀'.1).trans (hS_eq ▸ inf_le_right)
      rw [hT₀_eq] at h1
      rcases min_le_iff.mp h1 with hce | hrest
      · exact EReal.coe_le_coe_iff.mp hce
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    apply iSup_nonneg_eq_coe (sub_nonneg.mpr hce_le_a)
    intro α hα
    constructor
    · intro hopt
      have h1 := hopt.2 T₀ hT₀'.1
      rw [minObj_perturbCost_of_mem c he, ha, minObj_perturbCost_of_mem c hT₀'.2] at h1
      have h2 : ((c e + α : ℝ) : EReal) ⊓ minObj c (T₀.erase e) ≤ (a : EReal) :=
        h1.trans inf_le_right
      rcases min_le_iff.mp h2 with hce | hrest
      · linarith [EReal.coe_le_coe_iff.mp hce]
      · exact absurd hT₀lt (not_lt_of_ge hrest)
    · intro hαle
      refine ⟨hS.1, fun T hT ↦ ?_⟩
      by_cases heT : e ∈ T
      · rw [minObj_perturbCost_of_mem c he, ha, minObj_perturbCost_of_mem c heT]
        exact le_inf inf_le_left (inf_le_left.trans (EReal.coe_le_coe_iff.mpr (by linarith)))
      · rw [minObj_perturbCost_of_mem c he, ha, minObj_perturbCost_of_notMem c heT]
        have hS_eq : minObj c S = (c e : EReal) ⊓ (a : EReal) := by
          rw [← ha]; simpa using minObj_perturbCost_of_mem c he 0
        have hSle : minObj c S ≤ ((c e + α : ℝ) : EReal) ⊓ (a : EReal) := by
          rw [hS_eq]
          exact inf_le_inf_right _ (EReal.coe_le_coe_iff.mpr (by linarith))
        exact (hS.2 T hT).trans hSle
  · apply iSup_nonneg_eq_top
    intro α hα
    refine ⟨hS.1, fun T hT ↦ ?_⟩
    by_cases heT : e ∈ T
    · rw [minObj_perturbCost_of_mem c he, minObj_perturbCost_of_mem c heT]
      have hle : minObj c (T.erase e) ≤ minObj c (S.erase e) :=
        (Finset.le_sup (mem_feasibleWith.mpr ⟨hT, heT⟩)).trans (le_of_not_gt hlt)
      exact inf_le_inf_left _ hle
    · rw [minObj_perturbCost_of_mem c he, minObj_perturbCost_of_notMem c heT]
      have hS_eq : minObj c S = (c e : EReal) ⊓ minObj c (S.erase e) := by
        simpa using minObj_perturbCost_of_mem c he 0
      have hSle : minObj c S ≤ ((c e + α : ℝ) : EReal) ⊓ minObj c (S.erase e) := by
        rw [hS_eq]
        exact inf_le_inf_right _ (EReal.coe_le_coe_iff.mpr (by linarith))
      exact (hS.2 T hT).trans hSle

end Statement1Bottleneck

section Statement1Counterexamples

private lemma pair_nonempty_mem {α : Type*} [DecidableEq α] {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∀ T ∈ ({A, B} : Finset (Finset α)), T.Nonempty := by
  intro T hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl
  · exact hA
  · exact hB

/-- Counterexample to the literal min-max lower-tolerance condition in Statement 1
(`main.tex:125-126`) for `e ∉ S*`: on `Fin 3` with injective costs `c = (1, 5, 10)` and
`F = {{0}, {1, 2}}`, `S* = {0}` is optimal, `2 ∉ S*`, and
`min_{T ∈ F_{+2}} max_{e' ∈ T \ {2}} c(e') = 5 < 10 = c(2)`, yet `l_{S*}(2) = +∞ ≠ 9`. -/
theorem lowerToleranceMin_max_counterexample_notMem :
    let F : Finset (Finset (Fin 3)) := {{0}, {1, 2}}
    let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 5 | 2 => 10
    let S : Finset (Fin 3) := {0}
    (∀ T ∈ F, T.Nonempty) ∧ Function.Injective c ∧ IsMinOpt maxObj F c S ∧ (2 : Fin 3) ∉ S ∧
      ((feasibleWith F 2).inf fun T ↦ maxObj c (T.erase 2)) < (c 2 : EReal) ∧
      lowerToleranceMin maxObj F c S 2 = ⊤ ∧
      lowerToleranceMin maxObj F c S 2 ≠ (c 2 : EReal) - minVal maxObj F c := by
  intro F c S
  have hFne : ∀ T ∈ F, T.Nonempty := pair_nonempty_mem (by simp) (by simp)
  have hinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  have hS : IsMinOpt maxObj F c S := by
    refine ⟨by simp [F, S], fun T hT ↦ ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact le_rfl
    · simp only [S, maxObj, Finset.sup_insert, Finset.sup_singleton, c]
      exact le_sup_of_le_left (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hnotMem : (2 : Fin 3) ∉ S := by decide
  have hF2 : feasibleWith F 2 = {{1, 2}} := by decide
  have hval : ((feasibleWith F 2).inf fun T ↦ maxObj c (T.erase 2)) = ((5 : ℝ) : EReal) := by
    rw [hF2, Finset.inf_singleton]
    have herase : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    rw [herase]
    simp [maxObj, c]
  have hminF : minVal maxObj F c = ((1 : ℝ) : EReal) := by
    rw [minVal_eq_of_isMinOpt hS]
    simp [S, maxObj, c]
  have htol : lowerToleranceMin maxObj F c S 2 = ⊤ := by
    rw [lowerToleranceMin_max_notMem hFne hS hnotMem, hval, hminF]
    split_ifs with h
    · exfalso
      exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr (by norm_num)) h
    · rfl
  refine ⟨hFne, hinj, hS, hnotMem, ?_, htol, ?_⟩
  · rw [hval]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num [c])
  · rw [htol, hminF]
    simp only [c]
    rw [← EReal.coe_sub]
    exact EReal.top_ne_coe _

/-- Counterexample to the literal min-max lower-tolerance formula in Statement 1
(`main.tex:125-126`) for `e ∈ S*` (and to solution-independence in `main.tex:140`): on `Fin 3`
with injective costs `c = (10, 5, 1)` and `F = {{0, 1}, {0, 2}}`, both `S₁ = {0, 1}` and
`S₂ = {0, 2}` are optimal, `0 ∈ S₁`, yet `l_{S₁}(0) = 5 ≠ +∞` while `l_{S₂}(0) = +∞`. -/
theorem lowerToleranceMin_max_counterexample_mem :
    let F : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
    let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 10 | 1 => 5 | 2 => 1
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {0, 2}
    (∀ T ∈ F, T.Nonempty) ∧ Function.Injective c ∧
      IsMinOpt maxObj F c S₁ ∧ IsMinOpt maxObj F c S₂ ∧ (0 : Fin 3) ∈ S₁ ∧
      lowerToleranceMin maxObj F c S₁ 0 = (5 : EReal) ∧
      lowerToleranceMin maxObj F c S₁ 0 ≠ ⊤ ∧
      lowerToleranceMin maxObj F c S₂ 0 = ⊤ := by
  intro F c S₁ S₂
  have hFne : ∀ T ∈ F, T.Nonempty := pair_nonempty_mem (by simp) (by simp)
  have hinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  have hobj1 : maxObj c S₁ = (10 : EReal) := by
    simp only [S₁, maxObj, Finset.sup_insert, Finset.sup_singleton, c]
    exact sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hobj2 : maxObj c S₂ = (10 : EReal) := by
    simp only [S₂, maxObj, Finset.sup_insert, Finset.sup_singleton, c]
    exact sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hS₁ : IsMinOpt maxObj F c S₁ := by
    refine ⟨by simp [F, S₁], fun T hT ↦ ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact le_rfl
    · rw [hobj1, hobj2]
  have hS₂ : IsMinOpt maxObj F c S₂ := by
    refine ⟨by simp [F, S₂], fun T hT ↦ ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [hobj1, hobj2]
    · exact le_rfl
  have hF0 : feasibleWith F 0 = F := by decide
  have he1 : S₁.erase 0 = {1} := by decide
  have he2 : S₂.erase 0 = {2} := by decide
  have hinf : ((feasibleWith F 0).inf fun T ↦ maxObj c (T.erase 0)) = ((1 : ℝ) : EReal) := by
    rw [hF0]
    simp only [F, Finset.inf_insert, Finset.inf_singleton]
    change maxObj c (S₁.erase 0) ⊓ maxObj c (S₂.erase 0) = ((1 : ℝ) : EReal)
    rw [he1, he2]
    simp only [maxObj, Finset.sup_singleton, c]
    exact inf_eq_right.mpr (EReal.coe_le_coe_iff.mpr (by norm_num))
  have htol1 : lowerToleranceMin maxObj F c S₁ 0 = (5 : EReal) := by
    rw [lowerToleranceMin_max_mem hS₁ (by decide), hinf, he1]
    simp only [maxObj, Finset.sup_singleton, c]
    split_ifs with h
    · rw [← EReal.coe_sub]
      norm_num
      rfl
    · exfalso
      exact h (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have htol2 : lowerToleranceMin maxObj F c S₂ 0 = ⊤ := by
    rw [lowerToleranceMin_max_mem hS₂ (by decide), hinf, he2]
    simp only [maxObj, Finset.sup_singleton, c]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · rfl
  exact ⟨hFne, hinj, hS₁, hS₂, by decide, htol1, by rw [htol1]; exact EReal.coe_ne_top _, htol2⟩

/-- Counterexample to the literal max-min upper-tolerance condition in Statement 1
(`main.tex:135-136`) for `e ∉ S*`: on `Fin 3` with injective costs `c = (10, 5, 1)` and
`F = {{0}, {1, 2}}`, `S* = {0}` is optimal, `2 ∉ S*`, and
`max_{T ∈ F_{+2}} min_{e' ∈ T \ {2}} c(e') = 5 > 1 = c(2)`, yet `u_{S*}(2) = +∞ ≠ 9`. -/
theorem upperToleranceMax_min_counterexample_notMem :
    let F : Finset (Finset (Fin 3)) := {{0}, {1, 2}}
    let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 10 | 1 => 5 | 2 => 1
    let S : Finset (Fin 3) := {0}
    (∀ T ∈ F, T.Nonempty) ∧ Function.Injective c ∧ IsMaxOpt minObj F c S ∧ (2 : Fin 3) ∉ S ∧
      (c 2 : EReal) < ((feasibleWith F 2).sup fun T ↦ minObj c (T.erase 2)) ∧
      upperToleranceMax minObj F c S 2 = ⊤ ∧
      upperToleranceMax minObj F c S 2 ≠ maxVal minObj F c - (c 2 : EReal) := by
  intro F c S
  have hFne : ∀ T ∈ F, T.Nonempty := pair_nonempty_mem (by simp) (by simp)
  have hinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  have hS : IsMaxOpt minObj F c S := by
    refine ⟨by simp [F, S], fun T hT ↦ ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact le_rfl
    · simp only [S, minObj, Finset.inf_insert, Finset.inf_singleton, c]
      exact inf_le_of_left_le (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hnotMem : (2 : Fin 3) ∉ S := by decide
  have hF2 : feasibleWith F 2 = {{1, 2}} := by decide
  have hval : ((feasibleWith F 2).sup fun T ↦ minObj c (T.erase 2)) = ((5 : ℝ) : EReal) := by
    rw [hF2, Finset.sup_singleton]
    have herase : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
    rw [herase]
    simp [minObj, c]
  have hmaxF : maxVal minObj F c = ((10 : ℝ) : EReal) := by
    rw [maxVal_eq_of_isMaxOpt hS]
    simp [S, minObj, c]
  have htol : upperToleranceMax minObj F c S 2 = ⊤ := by
    rw [upperToleranceMax_min_notMem hFne hS hnotMem, hval, hmaxF]
    split_ifs with h
    · exfalso
      exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr (by norm_num)) h
    · rfl
  refine ⟨hFne, hinj, hS, hnotMem, ?_, htol, ?_⟩
  · rw [hval]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num [c])
  · rw [htol, hmaxF]
    simp only [c]
    rw [← EReal.coe_sub]
    exact EReal.top_ne_coe _

/-- Counterexample to the literal max-min upper-tolerance formula in Statement 1
(`main.tex:135-136`) for `e ∈ S*` (and to solution-independence in `main.tex:140`): on `Fin 3`
with injective costs `c = (1, 2, 5)` and `F = {{0, 1}, {0, 2}}`, both `S₁ = {0, 1}` and
`S₂ = {0, 2}` are optimal, `0 ∈ S₁`, yet `u_{S₁}(0) = 1 ≠ +∞` while `u_{S₂}(0) = +∞`. -/
theorem upperToleranceMax_min_counterexample_mem :
    let F : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
    let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 5
    let S₁ : Finset (Fin 3) := {0, 1}
    let S₂ : Finset (Fin 3) := {0, 2}
    (∀ T ∈ F, T.Nonempty) ∧ Function.Injective c ∧
      IsMaxOpt minObj F c S₁ ∧ IsMaxOpt minObj F c S₂ ∧ (0 : Fin 3) ∈ S₁ ∧
      upperToleranceMax minObj F c S₁ 0 = (1 : EReal) ∧
      upperToleranceMax minObj F c S₁ 0 ≠ ⊤ ∧
      upperToleranceMax minObj F c S₂ 0 = ⊤ := by
  intro F c S₁ S₂
  have hFne : ∀ T ∈ F, T.Nonempty := pair_nonempty_mem (by simp) (by simp)
  have hinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  have hobj1 : minObj c S₁ = (1 : EReal) := by
    simp only [S₁, minObj, Finset.inf_insert, Finset.inf_singleton, c]
    exact inf_eq_left.mpr (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hobj2 : minObj c S₂ = (1 : EReal) := by
    simp only [S₂, minObj, Finset.inf_insert, Finset.inf_singleton, c]
    exact inf_eq_left.mpr (EReal.coe_le_coe_iff.mpr (by norm_num))
  have hS₁ : IsMaxOpt minObj F c S₁ := by
    refine ⟨by simp [F, S₁], fun T hT ↦ ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact le_rfl
    · rw [hobj1, hobj2]
  have hS₂ : IsMaxOpt minObj F c S₂ := by
    refine ⟨by simp [F, S₂], fun T hT ↦ ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [hobj1, hobj2]
    · exact le_rfl
  have hF0 : feasibleWith F 0 = F := by decide
  have he1 : S₁.erase 0 = {1} := by decide
  have he2 : S₂.erase 0 = {2} := by decide
  have hsup : ((feasibleWith F 0).sup fun T ↦ minObj c (T.erase 0)) = ((5 : ℝ) : EReal) := by
    rw [hF0]
    simp only [F, Finset.sup_insert, Finset.sup_singleton]
    change minObj c (S₁.erase 0) ⊔ minObj c (S₂.erase 0) = ((5 : ℝ) : EReal)
    rw [he1, he2]
    simp only [minObj, Finset.inf_singleton, c]
    exact sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr (by norm_num))
  have htol1 : upperToleranceMax minObj F c S₁ 0 = (1 : EReal) := by
    rw [upperToleranceMax_min_mem hS₁ (by decide), hsup, he1]
    simp only [minObj, Finset.inf_singleton, c]
    split_ifs with h
    · rw [← EReal.coe_sub]
      norm_num
    · exfalso
      exact h (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have htol2 : upperToleranceMax minObj F c S₂ 0 = ⊤ := by
    rw [upperToleranceMax_min_mem hS₂ (by decide), hsup, he2]
    simp only [minObj, Finset.inf_singleton, c]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · rfl
  exact ⟨hFne, hinj, hS₁, hS₂, by decide, htol1, by rw [htol1]; exact EReal.coe_ne_top _, htol2⟩

end Statement1Counterexamples

end Papers.arxiv_2408_09443
