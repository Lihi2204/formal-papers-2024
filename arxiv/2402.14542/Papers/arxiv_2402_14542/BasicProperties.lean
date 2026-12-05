module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Marcel Turkensteen,
   "Extending the definition of set tolerances", arXiv:2402.14542,
   https://arxiv.org/abs/2402.14542. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14542.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fundamental Properties of Perturbations and Tolerances

This module proves the foundational structural properties of single and set tolerances
from Sections 2, 5, and 6 of Gerold Jäger and Marcel Turkensteen,
*"Extending the definition of set tolerances"* (`arXiv:2402.14542`):

- **Observation 1** (`obs_settol`, `main.tex:253-271`): monotonicity comparing optimal solutions
  under upper (`obs_settol_a`) and lower (`obs_settol_b`) set perturbations.
- **Equivalence of old and modified definitions** on `UTS_𝒫` and `LTS_𝒫` (Sections 2.4–2.5),
  including coincidence of the quantifier-swapped eq. (2) variant on `UTS_𝒫`.
- **Remark 1** (`rem_newdef`, `main.tex:739-750`) and **Remark 3** (`rem_newdef2`,
  `main.tex:1021-1032`): subset monotonicity of regular set tolerances and antitonicity of
  reverse set tolerances.
- **Singleton identities, downward closure, infimum characterizations, and finite attainment**
  for single and set tolerances.

## Main results

- `Papers.arxiv_2402_14542.CMP.obs_settol_a` / `CMP.obs_settol_b`: Observation 1(a)–(b).
- `Papers.arxiv_2402_14542.CMP.extRegSetUpperTol_eq_old`, `CMP.extRevSetUpperTol_eq_old`,
  `CMP.extRegSetUpperTol_eq_alt`, `CMP.regSetLowerTol_eq_old`, `CMP.revSetLowerTol_eq_old`.
- `Papers.arxiv_2402_14542.CMP.rem_newdef_a` / `CMP.rem_newdef_b`: Remark 1(a)–(b).
- `Papers.arxiv_2402_14542.CMP.rem_newdef2_a` / `CMP.rem_newdef2_b`: Remark 3(a)–(b).
- `Papers.arxiv_2402_14542.CMP.extSingleUpperTol_attained`, `CMP.extRevSetUpperTol_singleton`,
  `CMP.extRevSetUpperTol_le_extRegSetUpperTol`, `CMP.newRevSetLowerTol_singleton_of_lt_or_top`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2402_14542

universe u

variable {α : Type u}

/-! ### Explicit Formulas for Single-Element Perturbations -/

/-- For a sum-type CMP, increasing `c(e)` by `a ≥ 0` adds `a` to the objective value of any
set `S` containing `e`. -/
lemma CMP.addSingle_objVal_sum_of_mem (P : CMP α) (hsum : P.objType = .sum) {e : α} {a : ℝ}
    (ha : 0 ≤ a) {S : Finset α} (he : e ∈ S) :
    (P.addSingle e ha).objVal S = P.objVal S + a := by
  classical
  rw [CMP.objVal_sum _ (by simp [hsum]), P.objVal_sum hsum]
  simp only [CMP.addSingle_cost]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.add_sum_erase _ _ he, singlePerturb_self]
  have hzero : ∑ x ∈ S.erase e, singlePerturb e a x = 0 :=
    Finset.sum_eq_zero (fun x hx ↦ singlePerturb_ne (Finset.ne_of_mem_erase hx) a)
  rw [hzero, add_zero]

/-- For a sum-type CMP, decreasing `c(e)` by `a ≥ 0` subtracts `a` from the objective value
of any set `S` containing `e`. -/
lemma CMP.subSingle_objVal_sum_of_mem (P : CMP α) (hsum : P.objType = .sum) {e : α} {a : ℝ}
    (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) {S : Finset α} (he : e ∈ S) :
    (P.subSingle e ha hlt).objVal S = P.objVal S - a := by
  classical
  rw [CMP.objVal_sum _ (by simp [hsum]), P.objVal_sum hsum]
  simp only [CMP.subSingle_cost]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.add_sum_erase _ _ he, singlePerturb_self]
  have hzero : ∑ x ∈ S.erase e, singlePerturb e a x = 0 :=
    Finset.sum_eq_zero (fun x hx ↦ singlePerturb_ne (Finset.ne_of_mem_erase hx) a)
  rw [hzero, add_zero]

/-- For a product-type CMP, increasing `c(e)` by `a ≥ 0` multiplies the objective value of any
set `S` containing `e` by `(c(e) + a) / c(e)`. -/
lemma CMP.addSingle_objVal_product_of_mem (P : CMP α) (hprod : P.objType = .product) {e : α}
    {a : ℝ} (ha : 0 ≤ a) {S : Finset α} (he : e ∈ S) :
    (P.addSingle e ha).objVal S = P.objVal S * ((P.cost e + a) / P.cost e) := by
  classical
  have hce : P.cost e ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod e)
  rw [CMP.objVal_product _ (by simp [hprod]), P.objVal_product hprod]
  rw [← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase _ _ he]
  simp only [CMP.addSingle_cost, singlePerturb_self]
  have hrest : ∏ x ∈ S.erase e, (P.cost x + singlePerturb e a x) = ∏ x ∈ S.erase e, P.cost x := by
    refine Finset.prod_congr rfl (fun x hx ↦ ?_)
    rw [singlePerturb_ne (Finset.ne_of_mem_erase hx), add_zero]
  rw [hrest]
  field_simp [hce]

/-- For a product-type CMP, decreasing `c(e)` by `0 ≤ a < c(e)` multiplies the objective value
of any set `S` containing `e` by `(c(e) - a) / c(e)`. -/
lemma CMP.subSingle_objVal_product_of_mem (P : CMP α) (hprod : P.objType = .product) {e : α}
    {a : ℝ} (ha : 0 ≤ a) (hlt : P.objType = .product → a < P.cost e) {S : Finset α}
    (he : e ∈ S) :
    (P.subSingle e ha hlt).objVal S = P.objVal S * ((P.cost e - a) / P.cost e) := by
  classical
  have hce : P.cost e ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod e)
  rw [CMP.objVal_product _ (by simp [hprod]), P.objVal_product hprod]
  rw [← Finset.mul_prod_erase _ _ he, ← Finset.mul_prod_erase _ _ he]
  simp only [CMP.subSingle_cost, singlePerturb_self]
  have hrest : ∏ x ∈ S.erase e, (P.cost x - singlePerturb e a x) = ∏ x ∈ S.erase e, P.cost x := by
    refine Finset.prod_congr rfl (fun x hx ↦ ?_)
    rw [singlePerturb_ne (Finset.ne_of_mem_erase hx), sub_zero]
  rw [hrest]
  field_simp [hce]

/-- For a bottleneck-type CMP, increasing `c(e)` by `a ≥ 0` changes the objective value of any
set `S` containing `e` to `max (P.objVal S) (c(e) + a)`. -/
lemma CMP.addSingle_objVal_bottleneck_of_mem (P : CMP α) (hb : P.objType = .bottleneck) {e : α}
    {a : ℝ} (ha : 0 ≤ a) {S : Finset α} (he : e ∈ S) :
    (P.addSingle e ha).objVal S = max (P.objVal S) (P.cost e + a) := by
  classical
  have hS : S.Nonempty := ⟨e, he⟩
  refine le_antisymm ?_ ?_
  · rw [CMP.objVal_bottleneck _ (by simp [hb]) hS]
    refine Finset.sup'_le hS _ (fun x hx ↦ ?_)
    simp only [CMP.addSingle_cost]
    by_cases hxe : x = e
    · subst hxe; simp
    · rw [singlePerturb_ne hxe, add_zero]
      exact le_max_of_le_left (P.objVal_bottleneck hb hS ▸ Finset.le_sup' P.cost hx)
  · refine max_le (P.objVal_le_addSingle e ha S) ?_
    rw [CMP.objVal_bottleneck _ (by simp [hb]) hS]
    have hle := Finset.le_sup' (P.addSingle e ha).cost he
    rw [CMP.addSingle_cost, singlePerturb_self] at hle
    exact hle

/-! ### Explicit Formulas for Set Perturbations -/

/-- For a sum-type CMP, adding an upper perturbation `v` supported on `E` increases `f_c(S)` by
`∑ e ∈ S, v e`. -/
lemma CMP.addPerturb_objVal_sum (P : CMP α) (hsum : P.objType = .sum) {E : Finset α}
    {v : α → ℝ} (hv : IsUpperPerturb E v) (S : Finset α) :
    (P.addPerturb hv).objVal S = P.objVal S + ∑ e ∈ S, v e := by
  rw [CMP.objVal_sum _ (by simp [hsum]), P.objVal_sum hsum]
  simp only [CMP.addPerturb_cost, Finset.sum_add_distrib]

/-- For a product-type CMP, adding an upper perturbation `v` supported on `E` multiplies
`f_c(S)` by `∏ e ∈ S, (c(e) + v(e)) / c(e)`. -/
lemma CMP.addPerturb_objVal_product (P : CMP α) (hprod : P.objType = .product) {E : Finset α}
    {v : α → ℝ} (hv : IsUpperPerturb E v) (S : Finset α) :
    (P.addPerturb hv).objVal S = P.objVal S * ∏ e ∈ S, ((P.cost e + v e) / P.cost e) := by
  rw [CMP.objVal_product _ (by simp [hprod]), P.objVal_product hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun e _ ↦ ?_)
  have hce : P.cost e ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod e)
  simp only [CMP.addPerturb_cost]
  field_simp [hce]

/-- For a sum-type CMP, subtracting a lower perturbation `v` supported on `E` decreases `f_c(S)`
by `∑ e ∈ S, v e`. -/
lemma CMP.subPerturb_objVal_sum (P : CMP α) (hsum : P.objType = .sum) {E : Finset α}
    {v : α → ℝ} (hv : P.IsLowerPerturb E v) (S : Finset α) :
    (P.subPerturb hv).objVal S = P.objVal S - ∑ e ∈ S, v e := by
  rw [CMP.objVal_sum _ (by simp [hsum]), P.objVal_sum hsum]
  simp only [CMP.subPerturb_cost, Finset.sum_sub_distrib]

/-- For a product-type CMP, subtracting a lower perturbation `v` multiplies `f_c(S)` by
`∏ e ∈ S, (c(e) - v(e)) / c(e)`. -/
lemma CMP.subPerturb_objVal_product (P : CMP α) (hprod : P.objType = .product) {E : Finset α}
    {v : α → ℝ} (hv : P.IsLowerPerturb E v) (S : Finset α) :
    (P.subPerturb hv).objVal S = P.objVal S * ∏ e ∈ S, ((P.cost e - v e) / P.cost e) := by
  rw [CMP.objVal_product _ (by simp [hprod]), P.objVal_product hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun e _ ↦ ?_)
  have hce : P.cost e ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod e)
  simp only [CMP.subPerturb_cost]
  field_simp [hce]

/-! ### Observation 1 (`obs_settol`, `main.tex:253-271`) -/

/-- **Observation 1(a)** (`obs_settol`, `main.tex:260-264`, slightly generalized by omitting the
redundant hypothesis `¬ E ⊆ S₂`): if `S₁` and `S₂` are optimal for `P` and `E ⊆ S₁`, then for
every non-negative upper perturbation `v` supported on `E`,
`f_{c + v}(S₂) ≤ f_{c + v}(S₁)`. -/
theorem CMP.obs_settol_a (P : CMP α) {E S₁ S₂ : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (hS₁ : P.IsOptimal S₁) (hS₂ : P.IsOptimal S₂)
    (hsub : E ⊆ S₁) :
    (P.addPerturb hv).objVal S₂ ≤ (P.addPerturb hv).objVal S₁ := by
  classical
  have hval : P.objVal S₂ = P.objVal S₁ := hS₂.objVal_eq.trans hS₁.objVal_eq.symm
  cases ht : P.objType
  · rw [P.addPerturb_objVal_sum ht hv S₂, P.addPerturb_objVal_sum ht hv S₁, hval]
    have hsum_le : ∑ e ∈ S₂, v e ≤ ∑ e ∈ S₁, v e := by
      calc ∑ e ∈ S₂, v e
          = ∑ e ∈ S₂ ∩ E, v e := by
            symm
            exact Finset.sum_subset Finset.inter_subset_left (fun e heS₂ he ↦
              hv.eq_zero_of_not_mem (fun hE ↦ he (Finset.mem_inter.2 ⟨heS₂, hE⟩)))
        _ ≤ ∑ e ∈ E, v e :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun e _ _ ↦ isUpperPerturb_nonneg hv e)
        _ ≤ ∑ e ∈ S₁, v e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ isUpperPerturb_nonneg hv e)
    linarith
  · rw [P.addPerturb_objVal_product ht hv S₂, P.addPerturb_objVal_product ht hv S₁, hval]
    have hpos : 0 ≤ P.objVal S₁ := le_of_lt (P.objVal_pos_of_product ht S₁)
    refine mul_le_mul_of_nonneg_left ?_ hpos
    have hratio_ge : ∀ e, 1 ≤ (P.cost e + v e) / P.cost e := fun e ↦ by
      have hc : 0 < P.cost e := P.cost_pos_of_product ht e
      rw [one_le_div hc]
      linarith [isUpperPerturb_nonneg hv e]
    have hratio_nonneg : ∀ e, 0 ≤ (P.cost e + v e) / P.cost e :=
      fun e ↦ le_trans zero_le_one (hratio_ge e)
    calc ∏ e ∈ S₂, ((P.cost e + v e) / P.cost e)
        = ∏ e ∈ S₂ ∩ E, ((P.cost e + v e) / P.cost e) := by
          symm
          refine Finset.prod_subset Finset.inter_subset_left (fun e heS₂ heInt ↦ ?_)
          have heE : e ∉ E := fun hE ↦ heInt (Finset.mem_inter.2 ⟨heS₂, hE⟩)
          have hce : P.cost e ≠ 0 := ne_of_gt (P.cost_pos_of_product ht e)
          rw [hv.eq_zero_of_not_mem heE, add_zero, div_self hce]
      _ ≤ ∏ e ∈ E, ((P.cost e + v e) / P.cost e) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
            (fun e _ ↦ hratio_nonneg e) (fun e _ _ ↦ hratio_ge e)
      _ ≤ ∏ e ∈ S₁, ((P.cost e + v e) / P.cost e) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun e _ ↦ hratio_nonneg e) (fun e _ _ ↦ hratio_ge e)
  · have hS₂ne : S₂.Nonempty := P.mem_nonempty S₂ hS₂.mem
    have hS₁ne : S₁.Nonempty := P.mem_nonempty S₁ hS₁.mem
    rw [CMP.objVal_bottleneck _ (by simp [ht]) hS₂ne]
    refine Finset.sup'_le hS₂ne _ (fun a ha ↦ ?_)
    simp only [CMP.addPerturb_cost]
    by_cases haE : a ∈ E
    · rw [CMP.objVal_bottleneck _ (by simp [ht]) hS₁ne]
      have hle := Finset.le_sup' (P.addPerturb hv).cost (hsub haE)
      rw [CMP.addPerturb_cost] at hle
      exact hle
    · rw [hv.eq_zero_of_not_mem haE, add_zero]
      have h1 : P.cost a ≤ P.objVal S₂ := by
        rw [P.objVal_bottleneck ht hS₂ne]
        exact Finset.le_sup' P.cost ha
      exact le_trans (hval ▸ h1) (P.objVal_le_addPerturb hv S₁)

/-- **Observation 1(b)** (`obs_settol`, `main.tex:265-269`, slightly generalized by omitting the
redundant hypothesis `¬ Disjoint E S₂`): if `S₁` and `S₂` are optimal for `P` and `Disjoint E S₁`,
then for every admissible lower perturbation `v` supported on `E`,
`f_{c - v}(S₂) ≤ f_{c - v}(S₁)`. -/
theorem CMP.obs_settol_b (P : CMP α) {E S₁ S₂ : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (hS₁ : P.IsOptimal S₁) (hS₂ : P.IsOptimal S₂)
    (hdisj : Disjoint E S₁) :
    (P.subPerturb hv).objVal S₂ ≤ (P.subPerturb hv).objVal S₁ := by
  calc (P.subPerturb hv).objVal S₂
      ≤ P.objVal S₂ := P.subPerturb_objVal_le hv S₂
    _ = P.objVal S₁ := hS₂.objVal_eq.trans hS₁.objVal_eq.symm
    _ = (P.subPerturb hv).objVal S₁ := (P.subPerturb_objVal_of_disjoint hv hdisj).symm

/-! ### Consequences of Observation 1: Equivalence of Old and Modified Definitions -/

/-- If `S₁` is optimal for `P` with `E ⊆ S₁` and remains optimal for `P.addPerturb hv`, then
every optimal solution `S₂` of `P` remains optimal for `P.addPerturb hv`. -/
lemma CMP.isOptimal_addPerturb_of_subset (P : CMP α) {E S₁ S₂ : Finset α} {v : α → ℝ}
    (hv : IsUpperPerturb E v) (hS₁ : P.IsOptimal S₁) (hsub : E ⊆ S₁)
    (hopt : (P.addPerturb hv).IsOptimal S₁) (hS₂ : P.IsOptimal S₂) :
    (P.addPerturb hv).IsOptimal S₂ := by
  rw [CMP.isOptimal_iff_forall_le] at hopt ⊢
  refine ⟨by simp [hS₂.mem], fun T hT ↦ ?_⟩
  exact le_trans (P.obs_settol_a hv hS₁ hS₂ hsub) (hopt.2 T hT)

/-- If `S₁` is optimal for `P` with `Disjoint E S₁` and remains optimal for `P.subPerturb hv`,
then every optimal solution `S₂` of `P` remains optimal for `P.subPerturb hv`. -/
lemma CMP.isOptimal_subPerturb_of_disjoint (P : CMP α) {E S₁ S₂ : Finset α} {v : α → ℝ}
    (hv : P.IsLowerPerturb E v) (hS₁ : P.IsOptimal S₁) (hdisj : Disjoint E S₁)
    (hopt : (P.subPerturb hv).IsOptimal S₁) (hS₂ : P.IsOptimal S₂) :
    (P.subPerturb hv).IsOptimal S₂ := by
  rw [CMP.isOptimal_iff_forall_le] at hopt ⊢
  refine ⟨by simp [hS₂.mem], fun T hT ↦ ?_⟩
  exact le_trans (P.obs_settol_b hv hS₁ hS₂ hdisj) (hopt.2 T hT)

/-- Equivalence of modified and `[JT18]` regular set upper tolerances on `UTS_𝒫`
(`main.tex:385-390`). -/
theorem CMP.extRegSetUpperTol_eq_old (P : CMP α) {E : Finset α} (hE : E ∈ P.uts) :
    P.extRegSetUpperTol E = P.oldRegSetUpperTol E := by
  obtain ⟨S₁, hS₁, hsub⟩ := P.mem_uts_iff.1 hE
  refine le_antisymm ?_ ?_
  · refine P.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
    exact P.le_oldRegSetUpperTol hv (fun S hS _ ↦ hopt S hS)
  · refine P.oldRegSetUpperTol_le (fun v hv hopt ↦ ?_)
    refine P.le_extRegSetUpperTol hv (fun S hS ↦ ?_)
    exact P.isOptimal_addPerturb_of_subset hv hS₁ hsub (hopt S₁ hS₁ hsub) hS

/-- Equivalence of modified and `[JT24]` reverse set upper tolerances on `UTS_𝒫`
(`main.tex:418-423`). -/
theorem CMP.extRevSetUpperTol_eq_old (P : CMP α) {E : Finset α} (hE : E ∈ P.uts) :
    P.extRevSetUpperTol E = P.oldRevSetUpperTol E := by
  obtain ⟨S₁, hS₁, hsub⟩ := P.mem_uts_iff.1 hE
  refine le_antisymm ?_ ?_
  · refine P.le_oldRevSetUpperTol (fun v hv ⟨S, hS, _, hnot⟩ ↦ ?_)
    exact P.extRevSetUpperTol_le hv ⟨S, hS, hnot⟩
  · refine P.le_extRevSetUpperTol (fun v hv ⟨S, hS, hnot⟩ ↦ ?_)
    refine P.oldRevSetUpperTol_le hv ⟨S₁, hS₁, hsub, ?_⟩
    intro hopt
    exact hnot (P.isOptimal_addPerturb_of_subset hv hS₁ hsub hopt hS)

/-- On `UTS_𝒫`, the quantifier-swapped reading `altRegSetUpperTol` of eq. (2) coincides with
`extRegSetUpperTol` (explaining why the two orders are equivalent on `UTS_𝒫` while differing
outside `UTS_𝒫`). -/
theorem CMP.extRegSetUpperTol_eq_alt (P : CMP α) {E : Finset α} (hE : E ∈ P.uts) :
    P.extRegSetUpperTol E = P.altRegSetUpperTol E := by
  obtain ⟨S₁, hS₁, hsub⟩ := P.mem_uts_iff.1 hE
  refine le_antisymm ?_ ?_
  · refine P.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
    exact P.le_altRegSetUpperTol (isUpperPerturb_sum_nonneg hv)
      (fun S hS ↦ ⟨v, hv, rfl, hopt S hS⟩)
  · refine P.altRegSetUpperTol_le (fun a _ hall ↦ ?_)
    obtain ⟨v, hv, rfl, hopt₁⟩ := hall S₁ hS₁
    exact P.le_extRegSetUpperTol hv
      (fun S hS ↦ P.isOptimal_addPerturb_of_subset hv hS₁ hsub hopt₁ hS)

/-- Equivalence of modified and `[JT18]` regular set lower tolerances on `LTS_𝒫`
(`main.tex:462-467`). -/
theorem CMP.regSetLowerTol_eq_old (P : CMP α) {E : Finset α} (hE : E ∈ P.lts) :
    P.regSetLowerTol E = P.oldRegSetLowerTol E := by
  obtain ⟨S₁, hS₁, hdisj⟩ := P.mem_lts_iff.1 hE
  refine le_antisymm ?_ ?_
  · refine P.regSetLowerTol_le (fun v hv hopt ↦ ?_)
    exact P.le_oldRegSetLowerTol hv (fun S hS _ ↦ hopt S hS)
  · refine P.oldRegSetLowerTol_le (fun v hv hopt ↦ ?_)
    refine P.le_regSetLowerTol hv (fun S hS ↦ ?_)
    exact P.isOptimal_subPerturb_of_disjoint hv hS₁ hdisj (hopt S₁ hS₁ hdisj) hS

/-- Equivalence of modified and `[JT24]` reverse set lower tolerances on `LTS_𝒫`
(`main.tex:497-503`). -/
theorem CMP.revSetLowerTol_eq_old (P : CMP α) {E : Finset α} (hE : E ∈ P.lts) :
    P.revSetLowerTol E = P.oldRevSetLowerTol E := by
  obtain ⟨S₁, hS₁, hdisj⟩ := P.mem_lts_iff.1 hE
  refine le_antisymm ?_ ?_
  · refine P.le_oldRevSetLowerTol (fun v hv ⟨S, hS, _, hnot⟩ ↦ ?_)
    exact P.revSetLowerTol_le hv ⟨S, hS, hnot⟩
  · refine P.le_revSetLowerTol (fun v hv ⟨S, hS, hnot⟩ ↦ ?_)
    refine P.oldRevSetLowerTol_le hv ⟨S₁, hS₁, hdisj, ?_⟩
    intro hopt
    exact hnot (P.isOptimal_subPerturb_of_disjoint hv hS₁ hdisj hopt hS)

/-! ### Remark 1 (`rem_newdef`) & Remark 3 (`rem_newdef2`) -/

/-- **Remark 1(a)** (`rem_newdef`, `main.tex:745-746`): extended regular set upper tolerance is
monotone under subset inclusion, `u'_𝒫(Ē) ≤ u'_𝒫(E)` for `Ē ⊆ E`. -/
theorem CMP.rem_newdef_a (P : CMP α) {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    P.extRegSetUpperTol E₁ ≤ P.extRegSetUpperTol E₂ := by
  refine P.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
  have hv₂ : IsUpperPerturb E₂ v := isUpperPerturb_mono hsub hv
  have hcongr : P.addPerturb hv = P.addPerturb hv₂ := P.addPerturb_congr hv hv₂ rfl
  rw [← isUpperPerturb_sum_subset hsub hv]
  exact P.le_extRegSetUpperTol hv₂ (fun S hS ↦ hcongr ▸ hopt S hS)

/-- **Remark 1(b)** (`rem_newdef`, `main.tex:747-748`): extended reverse set upper tolerance is
antitone under subset inclusion, `ū'_𝒫(E) ≤ ū'_𝒫(Ē)` for `Ē ⊆ E`. -/
theorem CMP.rem_newdef_b (P : CMP α) {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    P.extRevSetUpperTol E₂ ≤ P.extRevSetUpperTol E₁ := by
  refine P.le_extRevSetUpperTol (fun v hv hnot ↦ ?_)
  have hv₂ : IsUpperPerturb E₂ v := isUpperPerturb_mono hsub hv
  have hcongr : P.addPerturb hv = P.addPerturb hv₂ := P.addPerturb_congr hv hv₂ rfl
  rw [← isUpperPerturb_sum_subset hsub hv]
  refine P.extRevSetUpperTol_le hv₂ ?_
  obtain ⟨S, hS, hSnot⟩ := hnot
  exact ⟨S, hS, hcongr ▸ hSnot⟩

/-- **Remark 3(a)** (`rem_newdef2`, `main.tex:1027-1028`): new regular set lower tolerance is
monotone under subset inclusion, `l'_𝒫(Ē) ≤ l'_𝒫(E)` for `Ē ⊆ E`. -/
theorem CMP.rem_newdef2_a (P : CMP α) {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    P.newRegSetLowerTol E₁ ≤ P.newRegSetLowerTol E₂ := by
  refine P.newRegSetLowerTol_le (fun v hv hopt ↦ ?_)
  have hv₂ : P.IsLowerPerturb E₂ v := isLowerPerturb_mono hsub hv
  have hcongr : P.subPerturb hv = P.subPerturb hv₂ := P.subPerturb_congr hv hv₂ rfl
  rw [← isLowerPerturb_sum_subset hsub hv]
  exact P.le_newRegSetLowerTol hv₂ (hcongr ▸ hopt)

/-- **Remark 3(b)** (`rem_newdef2`, `main.tex:1029-1030`): new reverse set lower tolerance is
antitone under subset inclusion, `l̄'_𝒫(E) ≤ l̄'_𝒫(Ē)` for `Ē ⊆ E`. -/
theorem CMP.rem_newdef2_b (P : CMP α) {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    P.newRevSetLowerTol E₂ ≤ P.newRevSetLowerTol E₁ := by
  refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
  have hv₂ : P.IsLowerPerturb E₂ v := isLowerPerturb_mono hsub hv
  have hcongr : P.subPerturb hv = P.subPerturb hv₂ := P.subPerturb_congr hv hv₂ rfl
  rw [← isLowerPerturb_sum_subset hsub hv]
  exact P.newRevSetLowerTol_le hv₂ (hcongr ▸ hlt)

/-! ### Singleton Identities, Downward Closure, and Attainment -/

/-- Extended regular set upper tolerance on a singleton `{e}` equals the extended single upper
tolerance `u'_𝒫(e)`. -/
theorem CMP.extRegSetUpperTol_singleton (P : CMP α) (e : α) :
    P.extRegSetUpperTol {e} = P.extSingleUpperTol e := by
  refine le_antisymm ?_ ?_
  · refine P.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
    have hv_eq : v = singlePerturb e (v e) := eq_singlePerturb_of_isUpperPerturb hv
    have ha : 0 ≤ v e := isUpperPerturb_nonneg hv e
    have hcongr : P.addPerturb hv = P.addSingle e ha := by
      rw [P.addSingle_eq_addPerturb]
      exact P.addPerturb_congr _ _ hv_eq
    simp only [Finset.sum_singleton]
    exact P.le_extSingleUpperTol ha (fun S hS ↦ hcongr ▸ hopt S hS)
  · refine P.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
    have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e a x = a := by simp
    rw [← hsum]
    refine P.le_extRegSetUpperTol (isUpperPerturb_singlePerturb e ha) (fun S hS ↦ ?_)
    rw [← P.addSingle_eq_addPerturb e ha]
    exact hopt S hS

/-- Current regular set lower tolerance on a singleton `{e}` equals `l_𝒫(e)`. -/
theorem CMP.regSetLowerTol_singleton (P : CMP α) (e : α) :
    P.regSetLowerTol {e} = P.singleLowerTol e := by
  refine le_antisymm ?_ ?_
  · refine P.regSetLowerTol_le (fun v hv hopt ↦ ?_)
    have hv_eq : v = singlePerturb e (v e) := eq_singlePerturb_of_isLowerPerturb hv
    have ha : 0 ≤ v e := isLowerPerturb_nonneg hv e
    have hlt : P.objType = .product → v e < P.cost e := fun h ↦ isLowerPerturb_lt_cost hv h e
    have hcongr : P.subPerturb hv = P.subSingle e ha hlt := by
      rw [P.subSingle_eq_subPerturb]
      exact P.subPerturb_congr _ _ hv_eq
    simp only [Finset.sum_singleton]
    exact P.le_singleLowerTol ha hlt (fun S hS ↦ hcongr ▸ hopt S hS)
  · refine P.singleLowerTol_le (fun a ha hlt hopt ↦ ?_)
    have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e a x = a := by simp
    rw [← hsum]
    refine P.le_regSetLowerTol (P.isLowerPerturb_singlePerturb e ha hlt) (fun S hS ↦ ?_)
    rw [← P.subSingle_eq_subPerturb e ha hlt]
    exact hopt S hS

/-- New regular set lower tolerance on a singleton `{e}` equals `l'_𝒫(e)`. -/
theorem CMP.newRegSetLowerTol_singleton (P : CMP α) (e : α) :
    P.newRegSetLowerTol {e} = P.newSingleLowerTol e := by
  refine le_antisymm ?_ ?_
  · refine P.newRegSetLowerTol_le (fun v hv hopt ↦ ?_)
    have hv_eq : v = singlePerturb e (v e) := eq_singlePerturb_of_isLowerPerturb hv
    have ha : 0 ≤ v e := isLowerPerturb_nonneg hv e
    have hlt : P.objType = .product → v e < P.cost e := fun h ↦ isLowerPerturb_lt_cost hv h e
    have hcongr : P.subPerturb hv = P.subSingle e ha hlt := by
      rw [P.subSingle_eq_subPerturb]
      exact P.subPerturb_congr _ _ hv_eq
    simp only [Finset.sum_singleton]
    exact P.le_newSingleLowerTol ha hlt (hcongr ▸ hopt)
  · refine P.newSingleLowerTol_le (fun a ha hlt hopt ↦ ?_)
    have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e a x = a := by simp
    rw [← hsum]
    refine P.le_newRegSetLowerTol (P.isLowerPerturb_singlePerturb e ha hlt) ?_
    rw [← P.subSingle_eq_subPerturb e ha hlt]
    exact hopt

/-- If both `S` and `T` contain `e` and `P.objVal S ≤ P.objVal T`, then increasing `c(e)` by
any `a ≥ 0` preserves `objVal S ≤ objVal T`. -/
lemma CMP.addSingle_objVal_le_of_mem_mem (P : CMP α) {e : α} {a : ℝ} (ha : 0 ≤ a)
    {S T : Finset α} (heS : e ∈ S) (heT : e ∈ T) (hle : P.objVal S ≤ P.objVal T) :
    (P.addSingle e ha).objVal S ≤ (P.addSingle e ha).objVal T := by
  cases ht : P.objType
  · rw [P.addSingle_objVal_sum_of_mem ht ha heS, P.addSingle_objVal_sum_of_mem ht ha heT]
    linarith
  · rw [P.addSingle_objVal_product_of_mem ht ha heS, P.addSingle_objVal_product_of_mem ht ha heT]
    have hfac : 0 ≤ (P.cost e + a) / P.cost e :=
      div_nonneg (by linarith [P.cost_pos_of_product ht e]) (le_of_lt (P.cost_pos_of_product ht e))
    exact mul_le_mul_of_nonneg_right hle hfac
  · rw [P.addSingle_objVal_bottleneck_of_mem ht ha heS,
      P.addSingle_objVal_bottleneck_of_mem ht ha heT]
    exact max_le_max_right _ hle

/-- Downward closure of single-element upper optimality: if `0 ≤ a₁ ≤ a₂` and `S` is optimal
for `P` and remains optimal for `P.addSingle e ha₂`, then `S` remains optimal for
`P.addSingle e ha₁`. -/
lemma CMP.addSingle_isOptimal_anti (P : CMP α) {e : α} {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hle : a₁ ≤ a₂) {S : Finset α} (hS : P.IsOptimal S)
    (hopt₂ : (P.addSingle e ha₂).IsOptimal S) :
    (P.addSingle e ha₁).IsOptimal S := by
  classical
  rw [CMP.isOptimal_iff_forall_le] at hopt₂ ⊢
  refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
  have hTP : T ∈ P.feasible := by simpa only [CMP.addSingle_feasible] using hT
  by_cases heS : e ∈ S
  · by_cases heT : e ∈ T
    · exact P.addSingle_objVal_le_of_mem_mem ha₁ heS heT (hS.objVal_eq ▸ P.optVal_le hTP)
    · have hmono := P.addSingle_objVal_mono e ha₁ ha₂ hle S
      have hT₁ := P.addSingle_objVal_of_not_mem ha₁ heT
      have hT₂ := P.addSingle_objVal_of_not_mem ha₂ heT
      rw [hT₁, ← hT₂]
      exact le_trans hmono (hopt₂.2 T (by simpa only [CMP.addSingle_feasible] using hTP))
  · rw [P.addSingle_objVal_of_not_mem ha₁ heS]
    exact le_trans (hS.objVal_eq ▸ P.optVal_le hTP) (P.objVal_le_addSingle e ha₁ T)

/-- For any `0 ≤ a` with `ENNReal.ofReal a < P.extSingleUpperTol e`, every optimal solution
of `P` remains optimal for `P.addSingle e ha`. -/
lemma CMP.addSingle_isOptimal_of_lt_extSingleUpperTol (P : CMP α) {e : α} {a : ℝ} (ha : 0 ≤ a)
    (hlt : ENNReal.ofReal a < P.extSingleUpperTol e) :
    ∀ S, P.IsOptimal S → (P.addSingle e ha).IsOptimal S := by
  obtain ⟨b, hb, hlt', hopt⟩ := P.exists_of_lt_extSingleUpperTol hlt
  have hab : a ≤ b := le_of_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).1 hlt')
  exact fun S hS ↦ P.addSingle_isOptimal_anti ha hb hab hS (hopt S hS)

/-- Attainment of finite single upper tolerance (`main.tex:300`): if `u'_𝒫(e) < ∞`, then every
optimal solution of `P` remains optimal at the exact increase `a = (u'_𝒫(e)).toReal`. -/
theorem CMP.extSingleUpperTol_attained (P : CMP α) {e : α} (hfin : P.extSingleUpperTol e ≠ ⊤) :
    ∀ S, P.IsOptimal S →
      (P.addSingle e (ENNReal.toReal_nonneg (a := P.extSingleUpperTol e))).IsOptimal S := by
  classical
  set m : ℝ := (P.extSingleUpperTol e).toReal
  have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
  have hm_eq : ENNReal.ofReal m = P.extSingleUpperTol e := ENNReal.ofReal_toReal hfin
  by_cases hm0 : m = 0
  · intro S hS
    have hEq : P.addSingle e hm_nonneg = P := by
      have h1 : P.addSingle e hm_nonneg = P.addSingle e le_rfl := by
        rw [P.addSingle_eq_addPerturb, P.addSingle_eq_addPerturb]
        exact P.addPerturb_congr _ _ (by simp [hm0])
      rw [h1, P.addSingle_zero]
    rwa [hEq]
  · have hm_pos : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
    intro S hS
    rw [CMP.isOptimal_iff_forall_le]
    refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
    have hTP : T ∈ P.feasible := by simpa only [CMP.addSingle_feasible] using hT
    by_cases heS : e ∈ S
    · by_cases heT : e ∈ T
      · exact P.addSingle_objVal_le_of_mem_mem hm_nonneg heS heT (hS.objVal_eq ▸ P.optVal_le hTP)
      · rw [P.addSingle_objVal_of_not_mem hm_nonneg heT]
        have hlt_imp : ∀ (a : ℝ) (ha : 0 ≤ a), a < m →
            (P.addSingle e ha).objVal S ≤ P.objVal T := by
          intro a ha ham
          have hltE : ENNReal.ofReal a < P.extSingleUpperTol e := by
            rw [← hm_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).2 ham
          have hopt := (CMP.isOptimal_iff_forall_le _ |>.1
            (P.addSingle_isOptimal_of_lt_extSingleUpperTol ha hltE S hS)).2 T
            (by simpa only [CMP.addSingle_feasible] using hTP)
          rwa [P.addSingle_objVal_of_not_mem ha heT] at hopt
        cases ht : P.objType
        · rw [P.addSingle_objVal_sum_of_mem ht hm_nonneg heS]
          refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
          let a := max 0 (m - ε)
          have ha0 : 0 ≤ a := le_max_left _ _
          have ham : a < m := max_lt hm_pos (by linarith)
          have h1 := hlt_imp a ha0 ham
          rw [P.addSingle_objVal_sum_of_mem ht ha0 heS] at h1
          have hma : m - ε ≤ a := le_max_right _ _
          linarith
        · rw [P.addSingle_objVal_product_of_mem ht hm_nonneg heS]
          have hce : 0 < P.cost e := P.cost_pos_of_product ht e
          have hSpos : 0 < P.objVal S := P.objVal_pos_of_product ht S
          refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
          set δ : ℝ := min (m / 2) (ε * P.cost e / P.objVal S)
          have hδ_pos : 0 < δ :=
            lt_min (half_pos hm_pos) (div_pos (mul_pos hε hce) hSpos)
          have hδ_lt_m : δ < m := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm_pos)
          have ha0 : 0 ≤ m - δ := by linarith
          have ham : m - δ < m := by linarith
          have h1 := hlt_imp (m - δ) ha0 ham
          rw [P.addSingle_objVal_product_of_mem ht ha0 heS] at h1
          have hδ_bound : δ ≤ ε * P.cost e / P.objVal S := min_le_right _ _
          have hmul : P.objVal S * (δ / P.cost e) ≤ ε := by
            have h2 : P.objVal S * δ ≤ ε * P.cost e := by
              have h3 := (le_div_iff₀ hSpos).1 hδ_bound
              linarith
            calc P.objVal S * (δ / P.cost e) = (P.objVal S * δ) / P.cost e := by ring
              _ ≤ (ε * P.cost e) / P.cost e := div_le_div_of_nonneg_right h2 (le_of_lt hce)
              _ = ε := mul_div_cancel_right₀ ε (ne_of_gt hce)
          have hdecomp : P.objVal S * ((P.cost e + m) / P.cost e) =
              P.objVal S * ((P.cost e + (m - δ)) / P.cost e) + P.objVal S * (δ / P.cost e) := by
            ring
          linarith
        · rw [P.addSingle_objVal_bottleneck_of_mem ht hm_nonneg heS]
          refine max_le (hS.objVal_eq ▸ P.optVal_le hTP) ?_
          refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
          let a := max 0 (m - ε)
          have ha0 : 0 ≤ a := le_max_left _ _
          have ham : a < m := max_lt hm_pos (by linarith)
          have h1 := hlt_imp a ha0 ham
          rw [P.addSingle_objVal_bottleneck_of_mem ht ha0 heS] at h1
          have h2 : P.cost e + a ≤ P.objVal T := le_trans (le_max_right _ _) h1
          have hma : m - ε ≤ a := le_max_right _ _
          linarith
    · rw [P.addSingle_objVal_of_not_mem hm_nonneg heS]
      exact le_trans (hS.objVal_eq ▸ P.optVal_le hTP) (P.objVal_le_addSingle e hm_nonneg T)

/-- Extended reverse set upper tolerance on a singleton `{e}` equals `u'_𝒫(e)`
(`main.tex:427-428`). -/
theorem CMP.extRevSetUpperTol_singleton (P : CMP α) (e : α) :
    P.extRevSetUpperTol {e} = P.extSingleUpperTol e := by
  refine le_antisymm ?_ ?_
  · by_cases htop : P.extSingleUpperTol e = ⊤
    · simp [htop]
    · set m : ℝ := (P.extSingleUpperTol e).toReal
      have hm_eq : ENNReal.ofReal m = P.extSingleUpperTol e := ENNReal.ofReal_toReal htop
      rw [← hm_eq]
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ ↦ ?_)
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
      have ha : 0 ≤ m + (ε : ℝ) := add_nonneg ENNReal.toReal_nonneg (le_of_lt hε_pos)
      have hnot_all : ¬ ∀ S, P.IsOptimal S → (P.addSingle e ha).IsOptimal S := by
        intro hall
        have hle : ENNReal.ofReal (m + (ε : ℝ)) ≤ P.extSingleUpperTol e :=
          P.le_extSingleUpperTol ha hall
        rw [← hm_eq] at hle
        have hpos_m : 0 < m + (ε : ℝ) := by
          linarith [ENNReal.toReal_nonneg (a := P.extSingleUpperTol e)]
        have hlt : ENNReal.ofReal m < ENNReal.ofReal (m + (ε : ℝ)) :=
          (ENNReal.ofReal_lt_ofReal_iff hpos_m).2 (by linarith)
        exact not_lt_of_ge hle hlt
      push Not at hnot_all
      have hnot_p : ∃ S, P.IsOptimal S ∧
          ¬ (P.addPerturb (isUpperPerturb_singlePerturb e ha)).IsOptimal S := by
        simpa only [← P.addSingle_eq_addPerturb e ha] using hnot_all
      have hle := P.extRevSetUpperTol_le (isUpperPerturb_singlePerturb e ha) hnot_p
      have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e (m + (ε : ℝ)) x = m + (ε : ℝ) := by simp
      rw [hsum, ENNReal.ofReal_add ENNReal.toReal_nonneg (le_of_lt hε_pos),
        ENNReal.ofReal_coe_nnreal] at hle
      exact hle
  · refine P.le_extRevSetUpperTol (fun v hv ⟨S, hS, hnot⟩ ↦ ?_)
    have hv_eq : v = singlePerturb e (v e) := eq_singlePerturb_of_isUpperPerturb hv
    have hve : 0 ≤ v e := isUpperPerturb_nonneg hv e
    have hcongr : P.addPerturb hv = P.addSingle e hve := by
      rw [P.addSingle_eq_addPerturb]
      exact P.addPerturb_congr _ _ hv_eq
    rw [hcongr] at hnot
    simp only [Finset.sum_singleton]
    refine P.extSingleUpperTol_le (fun a ha hall ↦ ?_)
    have hav : a ≤ v e := by
      by_contra hlt
      push Not at hlt
      exact hnot (P.addSingle_isOptimal_anti hve ha (le_of_lt hlt) hS (hall S hS))
    exact ENNReal.ofReal_le_ofReal hav

/-- Infimum characterization of the extended single upper tolerance (`main.tex:295-298`, with
the intended `+α` increase rather than the typographical `-α`). -/
theorem CMP.extSingleUpperTol_eq_inf (P : CMP α) (e : α) :
    P.extSingleUpperTol e =
      sInf { r : ℝ≥0∞ | ∃ (a : ℝ) (ha : 0 ≤ a), r = ENNReal.ofReal a ∧
        ∃ S, P.IsOptimal S ∧ ¬ (P.addSingle e ha).IsOptimal S } := by
  rw [← P.extRevSetUpperTol_singleton e]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl, S, hS, hnot⟩
    have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e a x = a := by simp
    rw [← hsum]
    refine P.extRevSetUpperTol_le (isUpperPerturb_singlePerturb e ha) ?_
    exact ⟨S, hS, by rwa [← P.addSingle_eq_addPerturb e ha]⟩
  · refine P.le_extRevSetUpperTol (fun v hv ⟨S, hS, hnot⟩ ↦ ?_)
    have hv_eq := eq_singlePerturb_of_isUpperPerturb hv
    have hve := isUpperPerturb_nonneg hv e
    have hcongr : P.addPerturb hv = P.addSingle e hve := by
      rw [P.addSingle_eq_addPerturb]
      exact P.addPerturb_congr _ _ hv_eq
    simp only [Finset.sum_singleton]
    exact sInf_le ⟨v e, hve, rfl, S, hS, hcongr ▸ hnot⟩

/-- For any nonempty `E : Finset α`, the extended reverse set upper tolerance is bounded above
by the extended regular set upper tolerance: `ū'_𝒫(E) ≤ u'_𝒫(E)` (`main.tex:426`). -/
theorem CMP.extRevSetUpperTol_le_extRegSetUpperTol (P : CMP α) {E : Finset α}
    (hE : E.Nonempty) :
    P.extRevSetUpperTol E ≤ P.extRegSetUpperTol E := by
  obtain ⟨e, he⟩ := hE
  have hsub : {e} ⊆ E := Finset.singleton_subset_iff.2 he
  calc P.extRevSetUpperTol E
      ≤ P.extRevSetUpperTol {e} := P.rem_newdef_b hsub
    _ = P.extSingleUpperTol e := P.extRevSetUpperTol_singleton e
    _ = P.extRegSetUpperTol {e} := (P.extRegSetUpperTol_singleton e).symm
    _ ≤ P.extRegSetUpperTol E := P.rem_newdef_a hsub

/-- Downward closure of optimal-value preservation under single-element lower perturbations. -/
lemma CMP.subSingle_optVal_eq_anti (P : CMP α) {e : α} {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hlt₁ : P.objType = .product → a₁ < P.cost e)
    (hlt₂ : P.objType = .product → a₂ < P.cost e) (hle : a₁ ≤ a₂)
    (heq : (P.subSingle e ha₂ hlt₂).optVal = P.optVal) :
    (P.subSingle e ha₁ hlt₁).optVal = P.optVal := by
  have h1 := P.subSingle_optVal_anti_le e ha₁ ha₂ hlt₁ hlt₂ hle
  have h2 := P.subSingle_optVal_le e ha₁ hlt₁
  linarith

/-- Whenever `l'_𝒫(e) < δ(e)` or `δ(e) = ∞`, the new reverse set lower tolerance on `{e}`
equals the new single lower tolerance `l'_𝒫(e)` (`main.tex:507`, `667-675`). -/
theorem CMP.newRevSetLowerTol_singleton_of_lt_or_top (P : CMP α) (e : α)
    (h : P.newSingleLowerTol e < P.maxDec e ∨ P.maxDec e = ⊤) :
    P.newRevSetLowerTol {e} = P.newSingleLowerTol e := by
  refine le_antisymm ?_ ?_
  · by_cases htop : P.newSingleLowerTol e = ⊤
    · simp [htop]
    · set m : ℝ := (P.newSingleLowerTol e).toReal
      have hm_nonneg : 0 ≤ m := ENNReal.toReal_nonneg
      have hm_eq : ENNReal.ofReal m = P.newSingleLowerTol e := ENNReal.ofReal_toReal htop
      rw [← hm_eq]
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ ↦ ?_)
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
      have hex_step : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (ε : ℝ) ∧
          (P.objType = .product → m + δ < P.cost e) := by
        cases h with
        | inl hlt =>
          cases ht : P.objType
          · exact ⟨ε, hε_pos, le_rfl, by simp⟩
          · rw [P.maxDec_product ht e, ← hm_eq] at hlt
            have hm_lt_c : m < P.cost e :=
              (ENNReal.ofReal_lt_ofReal_iff (P.cost_pos_of_product ht e)).1 hlt
            refine ⟨min (ε : ℝ) ((P.cost e - m) / 2),
              lt_min hε_pos (half_pos (sub_pos.2 hm_lt_c)), min_le_left _ _, fun _ ↦ ?_⟩
            have hle' : min (ε : ℝ) ((P.cost e - m) / 2) ≤ (P.cost e - m) / 2 := min_le_right _ _
            linarith
          · exact ⟨ε, hε_pos, le_rfl, by simp⟩
        | inr hmaxtop =>
          have hne_prod : P.objType ≠ .product := by
            intro hprod
            rw [P.maxDec_product hprod e] at hmaxtop
            exact ENNReal.ofReal_ne_top hmaxtop
          exact ⟨ε, hε_pos, le_rfl, fun hprod ↦ absurd hprod hne_prod⟩
      obtain ⟨δ, hδ_pos, hδ_le, hδ_lt⟩ := hex_step
      have ha : 0 ≤ m + δ := by linarith
      have hne_eq : (P.subSingle e ha hδ_lt).optVal ≠ P.optVal := by
        intro heq
        have hle := P.le_newSingleLowerTol ha hδ_lt heq
        rw [← hm_eq] at hle
        have hlt : ENNReal.ofReal m < ENNReal.ofReal (m + δ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        exact not_lt_of_ge hle hlt
      have hlt_opt : (P.subSingle e ha hδ_lt).optVal < P.optVal :=
        lt_of_le_of_ne (P.subSingle_optVal_le e ha hδ_lt) hne_eq
      have hlt_p :
          (P.subPerturb (P.isLowerPerturb_singlePerturb e ha hδ_lt)).optVal < P.optVal := by
        rwa [← P.subSingle_eq_subPerturb e ha hδ_lt]
      have hle := P.newRevSetLowerTol_le (P.isLowerPerturb_singlePerturb e ha hδ_lt) hlt_p
      have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e (m + δ) x = m + δ := by simp
      rw [hsum] at hle
      calc P.newRevSetLowerTol {e}
          ≤ ENNReal.ofReal (m + δ) := hle
        _ ≤ ENNReal.ofReal (m + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal m + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add hm_nonneg (le_of_lt hε_pos), ENNReal.ofReal_coe_nnreal]
  · refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
    have hv_eq := eq_singlePerturb_of_isLowerPerturb hv
    have hve := isLowerPerturb_nonneg hv e
    have hvlt : P.objType = .product → v e < P.cost e := fun hp ↦ isLowerPerturb_lt_cost hv hp e
    have hcongr : P.subPerturb hv = P.subSingle e hve hvlt := by
      rw [P.subSingle_eq_subPerturb]
      exact P.subPerturb_congr _ _ hv_eq
    rw [hcongr] at hlt
    simp only [Finset.sum_singleton]
    refine P.newSingleLowerTol_le (fun a ha halt heq ↦ ?_)
    have hav : a ≤ v e := by
      by_contra hgt
      push Not at hgt
      have hveq := P.subSingle_optVal_eq_anti hve ha hvlt halt (le_of_lt hgt) heq
      exact ne_of_lt hlt hveq
    exact ENNReal.ofReal_le_ofReal hav

/-- For sum and bottleneck instances, `l̄'_𝒫({e}) = l'_𝒫(e)` holds unconditionally for all `e`. -/
theorem CMP.newRevSetLowerTol_singleton_of_ne_product (P : CMP α)
    (hne : P.objType ≠ .product) (e : α) :
    P.newRevSetLowerTol {e} = P.newSingleLowerTol e := by
  refine P.newRevSetLowerTol_singleton_of_lt_or_top e (Or.inr ?_)
  cases ht : P.objType
  · exact P.maxDec_sum ht e
  · exact absurd ht hne
  · exact P.maxDec_bottleneck ht e

/-- Infimum characterization of `l'_𝒫(e)` (`main.tex:673-675`) whenever `l'_𝒫(e) < δ(e)` or
`δ(e) = ∞`. -/
theorem CMP.newSingleLowerTol_eq_inf (P : CMP α) (e : α)
    (h : P.newSingleLowerTol e < P.maxDec e ∨ P.maxDec e = ⊤) :
    P.newSingleLowerTol e =
      sInf { r : ℝ≥0∞ | ∃ (a : ℝ) (ha : 0 ≤ a)
        (hlt : P.objType = .product → a < P.cost e), r = ENNReal.ofReal a ∧
        (P.subSingle e ha hlt).optVal < P.optVal } := by
  rw [← P.newRevSetLowerTol_singleton_of_lt_or_top e h]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨a, ha, halt, rfl, hlt⟩
    have hsum : ∑ x ∈ ({e} : Finset α), singlePerturb e a x = a := by simp
    rw [← hsum]
    refine P.newRevSetLowerTol_le (P.isLowerPerturb_singlePerturb e ha halt) ?_
    rwa [← P.subSingle_eq_subPerturb e ha halt]
  · refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
    have hv_eq := eq_singlePerturb_of_isLowerPerturb hv
    have hve := isLowerPerturb_nonneg hv e
    have hvlt : P.objType = .product → v e < P.cost e := fun hp ↦ isLowerPerturb_lt_cost hv hp e
    have hcongr : P.subPerturb hv = P.subSingle e hve hvlt := by
      rw [P.subSingle_eq_subPerturb]
      exact P.subPerturb_congr _ _ hv_eq
    simp only [Finset.sum_singleton]
    exact sInf_le ⟨v e, hve, hvlt, rfl, hcongr ▸ hlt⟩

/-- For any nonempty `E` containing at least one element `e` where `l'_𝒫(e) < δ(e)` or
`δ(e) = ∞`, we have `l̄'_𝒫(E) ≤ l'_𝒫(E)`. -/
theorem CMP.newRevSetLowerTol_le_newRegSetLowerTol (P : CMP α) {E : Finset α}
    (h : ∃ e ∈ E, P.newSingleLowerTol e < P.maxDec e ∨ P.maxDec e = ⊤) :
    P.newRevSetLowerTol E ≤ P.newRegSetLowerTol E := by
  obtain ⟨e, he, hcond⟩ := h
  have hsub : {e} ⊆ E := Finset.singleton_subset_iff.2 he
  calc P.newRevSetLowerTol E
      ≤ P.newRevSetLowerTol {e} := P.rem_newdef2_b hsub
    _ = P.newSingleLowerTol e := P.newRevSetLowerTol_singleton_of_lt_or_top e hcond
    _ = P.newRegSetLowerTol {e} := (P.newRegSetLowerTol_singleton e).symm
    _ ≤ P.newRegSetLowerTol E := P.rem_newdef2_a hsub

end Papers.arxiv_2402_14542
