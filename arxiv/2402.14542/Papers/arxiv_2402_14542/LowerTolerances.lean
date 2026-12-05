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

public import Mathlib.Data.EReal.Inv
public import Papers.arxiv_2402_14542.BasicProperties
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# New Lower Tolerances (Section 6)

This module formalizes all results of Section 6 of Gerold Jäger and Marcel Turkensteen,
*"Extending the definition of set tolerances"* (`arXiv:2402.14542`):

- **Theorem 3** (`thm_cons`, `main.tex:1037-1052`): consistency of the new single, regular set,
  and reverse set lower tolerances with the current definitions on `LTE_𝒫` and `LTS_𝒫`.
- **Theorem 4** (`thm_lt_newdef`, `main.tex:1107-1144`): for `e ∉ LTE_𝒫`, `l'_𝒫(e) ∈ {0, ∞}`
  (and `= 0` for sum and product); exact single lower tolerance computation formulas for all
  `e : α` under sum, product (both exact on `D_+(e) ≠ ∅` and unified with `D_+(e) = ∅`), and
  bottleneck objectives (proving `[GJM06b, Theorem 11]` and its extension directly).
- **Observation 2** (`obs_bottl`, `main.tex:1227-1237`): lower bound on the perturbed optimal
  objective value of a bottleneck problem under simultaneous element cost decreases.
- **Theorem 5** (`lrg_comp2`, `main.tex:1244-1258`): `max_{e ∈ E} l'_𝒫(e) ≤ l'_𝒫(E) ≤ ∑_{e ∈ E}
  l'_𝒫(e)` in general, with equality `l'_𝒫(E) = ∑_{e ∈ E} l'_𝒫(e)` for bottleneck problems.
- **Theorem 6** (`lrv_comp2`, `main.tex:1354-1368`): both unconditional forms (in terms of
  `l̄'_𝒫({e})`) and sharp repaired forms (in terms of `l'_𝒫(e)` under the condition
  `P.objType = .product → ∀ e ∈ E, (P.Dplus e).Nonempty`), proving `[JT24, Theorem 9(b)]` and its
  extension directly via the Weierstrass product inequality, together with compiling counterexample
  witnesses (`lrv_comp2_product_counterexample` and `lrv_comp2_product_counterexample_two_elem`)
  showing why the condition `D_+(e) ≠ ∅` is needed for product instances.

## Main results

- `Papers.arxiv_2402_14542.CMP.thm_cons_a`, `CMP.thm_cons_b`, `CMP.thm_cons_c`.
- `Papers.arxiv_2402_14542.CMP.thm_lt_newdef_a`, `CMP.thm_lt_newdef_a_sum_or_product`,
  `CMP.thm_lt_newdef_b`, `CMP.thm_lt_newdef_c`, `CMP.thm_lt_newdef_c_empty`,
  `CMP.thm_lt_newdef_c_unified`, `CMP.thm_lt_newdef_d`.
- `Papers.arxiv_2402_14542.CMP.obs_bottl`, `CMP.obs_bottl_subPerturb`.
- `Papers.arxiv_2402_14542.CMP.lrg_comp2_a`, `CMP.lrg_comp2_b`.
- `Papers.arxiv_2402_14542.CMP.lrv_comp2_a`, `CMP.lrv_comp2_b`,
  `CMP.lrv_comp2_a_uncond`, `CMP.lrv_comp2_b_uncond`,
  `lrv_comp2_product_counterexample`, `lrv_comp2_product_counterexample_two_elem`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2402_14542

universe u

variable {α : Type u}

/-! ### Theorem 3 (`thm_cons`, `main.tex:1037-1052`) -/

/-- For `E ∈ LTS_𝒫` and any admissible lower perturbation `v` supported on `E`, every optimal
solution of `P` remains optimal for `P.subPerturb hv` iff the optimal objective value is
unchanged (`main.tex:1067-1074`). -/
lemma CMP.forall_isOptimal_subPerturb_iff_optVal_eq (P : CMP α) {E : Finset α} (hE : E ∈ P.lts)
    {v : α → ℝ} (hv : P.IsLowerPerturb E v) :
    (∀ S, P.IsOptimal S → (P.subPerturb hv).IsOptimal S) ↔
      (P.subPerturb hv).optVal = P.optVal := by
  obtain ⟨S₀, hS₀, hdisj⟩ := P.mem_lts_iff.1 hE
  constructor
  · intro hall
    have hopt₀ := (hall S₀ hS₀).objVal_eq
    rw [P.subPerturb_objVal_of_disjoint hv hdisj, hS₀.objVal_eq] at hopt₀
    exact hopt₀.symm
  · intro heq S hS
    rw [CMP.isOptimal_iff]
    refine ⟨by simp [hS.mem], le_antisymm ?_ ?_⟩
    · calc (P.subPerturb hv).objVal S
          ≤ P.objVal S := P.subPerturb_objVal_le hv S
        _ = P.optVal := hS.objVal_eq
        _ = (P.subPerturb hv).optVal := heq.symm
    · exact (P.subPerturb hv).optVal_le (by simp [hS.mem])

/-- For `E ∈ LTS_𝒫` and any admissible lower perturbation `v` supported on `E`, some optimal
solution of `P` loses optimality under `P.subPerturb hv` iff the optimal objective value strictly
decreases (`main.tex:1080-1087`). -/
lemma CMP.exists_not_isOptimal_subPerturb_iff_optVal_lt (P : CMP α) {E : Finset α} (hE : E ∈ P.lts)
    {v : α → ℝ} (hv : P.IsLowerPerturb E v) :
    (∃ S, P.IsOptimal S ∧ ¬ (P.subPerturb hv).IsOptimal S) ↔
      (P.subPerturb hv).optVal < P.optVal := by
  have hle : (P.subPerturb hv).optVal ≤ P.optVal := P.subPerturb_optVal_le hv
  have hiff := P.forall_isOptimal_subPerturb_iff_optVal_eq hE hv
  constructor
  · rintro ⟨S, hS, hnot⟩
    refine lt_of_le_of_ne hle (fun heq ↦ hnot (hiff.2 heq S hS))
  · intro hlt
    by_contra hno
    push Not at hno
    exact ne_of_lt hlt (hiff.1 hno)

/-- **Theorem 3(b)** (`thm_cons`, `main.tex:1046-1047`): for every `E ∈ LTS_𝒫`,
`l'_𝒫(E) = l_𝒫(E)`. -/
theorem CMP.thm_cons_b (P : CMP α) {E : Finset α} (hE : E ∈ P.lts) :
    P.newRegSetLowerTol E = P.regSetLowerTol E := by
  refine le_antisymm ?_ ?_
  · refine P.newRegSetLowerTol_le (fun v hv heq ↦ ?_)
    exact P.le_regSetLowerTol hv ((P.forall_isOptimal_subPerturb_iff_optVal_eq hE hv).2 heq)
  · refine P.regSetLowerTol_le (fun v hv hall ↦ ?_)
    exact P.le_newRegSetLowerTol hv ((P.forall_isOptimal_subPerturb_iff_optVal_eq hE hv).1 hall)

/-- **Theorem 3(c)** (`thm_cons`, `main.tex:1049-1050`): for every `E ∈ LTS_𝒫`,
`l̄'_𝒫(E) = l̄_𝒫(E)`. -/
theorem CMP.thm_cons_c (P : CMP α) {E : Finset α} (hE : E ∈ P.lts) :
    P.newRevSetLowerTol E = P.revSetLowerTol E := by
  refine le_antisymm ?_ ?_
  · refine P.le_revSetLowerTol (fun v hv hnot ↦ ?_)
    exact P.newRevSetLowerTol_le hv ((P.exists_not_isOptimal_subPerturb_iff_optVal_lt hE hv).1 hnot)
  · refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
    exact P.revSetLowerTol_le hv ((P.exists_not_isOptimal_subPerturb_iff_optVal_lt hE hv).2 hlt)

/-- **Theorem 3(a)** (`thm_cons`, `main.tex:1043-1045`): for every `e ∈ LTE_𝒫`,
`l'_𝒫(e) = l_𝒫(e)`. -/
theorem CMP.thm_cons_a (P : CMP α) {e : α} (he : e ∈ P.lte) :
    P.newSingleLowerTol e = P.singleLowerTol e := by
  rw [← P.newRegSetLowerTol_singleton e, ← P.regSetLowerTol_singleton e]
  exact P.thm_cons_b (P.singleton_mem_lts_iff.2 he)

/-! ### Theorem 4 (`thm_lt_newdef`, `main.tex:1107-1144`) -/

/-- **Theorem 4(b)** (`thm_lt_newdef`, `main.tex:1118-1120`): for any sum-type CMP and any
`e : α`, `l'_𝒫(e) = f_c(D_+(e)) - f_c(𝒫)` (in `EReal`, with `⊤` when `D_+(e) = ∅`). -/
theorem CMP.thm_lt_newdef_b (P : CMP α) (hsum : P.objType = .sum) (e : α) :
    (P.newSingleLowerTol e : EReal) = P.setCost (P.Dplus e) - (P.optVal : EReal) := by
  classical
  by_cases hne : (P.Dplus e).Nonempty
  · obtain ⟨S₀, hS₀, hset⟩ := P.exists_mem_setCost_eq (P.Dplus_subset e) hne
    have hS₀_mem : S₀ ∈ P.feasible := (P.mem_Dplus_iff.1 hS₀).1
    have heS₀ : e ∈ S₀ := (P.mem_Dplus_iff.1 hS₀).2
    have hge : P.optVal ≤ P.objVal S₀ := P.optVal_le hS₀_mem
    have htol : P.newSingleLowerTol e = ENNReal.ofReal (P.objVal S₀ - P.optVal) := by
      refine le_antisymm ?_ ?_
      · refine P.newSingleLowerTol_le (fun a ha hlt heq ↦ ?_)
        have h1 : P.optVal ≤ (P.subSingle e ha hlt).objVal S₀ :=
          heq ▸ (P.subSingle e ha hlt).optVal_le (by simp [hS₀_mem])
        rw [P.subSingle_objVal_sum_of_mem hsum ha hlt heS₀] at h1
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · have ha : 0 ≤ P.objVal S₀ - P.optVal := sub_nonneg.2 hge
        have hlt : P.objType = .product → P.objVal S₀ - P.optVal < P.cost e := by simp [hsum]
        refine P.le_newSingleLowerTol ha hlt (le_antisymm (P.subSingle_optVal_le e ha hlt) ?_)
        rw [CMP.le_optVal_iff]
        intro S hS
        have hSP : S ∈ P.feasible := by simpa only [CMP.subSingle_feasible] using hS
        by_cases heS : e ∈ S
        · rw [P.subSingle_objVal_sum_of_mem hsum ha hlt heS]
          have hS_ge : P.objVal S₀ ≤ P.objVal S := by
            have h1 := P.setCost_le (P.mem_Dplus_iff.2 ⟨hSP, heS⟩)
            rw [hset] at h1
            exact EReal.coe_le_coe_iff.1 h1
          linarith
        · rw [P.subSingle_objVal_of_not_mem ha hlt heS]
          exact P.optVal_le hSP
    rw [htol, hset, ← EReal.coe_sub, EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 hge)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have htop : P.newSingleLowerTol e = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt (fun r hr ↦ ?_)
      set M : ℝ := max 0 (r.toReal + 1)
      have hM0 : 0 ≤ M := le_max_left _ _
      have hlt_r : r < ENNReal.ofReal M := by
        have hfin : r ≠ ⊤ := ne_top_of_lt hr
        rw [← ENNReal.ofReal_toReal hfin]
        have hpos : 0 < M := lt_of_lt_of_le (by linarith [ENNReal.toReal_nonneg (a := r)])
          (le_max_right _ _)
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2
          (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      have hMlt : P.objType = .product → M < P.cost e := by simp [hsum]
      refine lt_of_lt_of_le hlt_r (P.le_newSingleLowerTol hM0 hMlt
        (le_antisymm (P.subSingle_optVal_le e hM0 hMlt) ?_))
      rw [CMP.le_optVal_iff]
      intro S hS
      have hSP : S ∈ P.feasible := by simpa only [CMP.subSingle_feasible] using hS
      have heS : e ∉ S := fun hmem ↦ by
        have h1 : S ∈ P.Dplus e := P.mem_Dplus_iff.2 ⟨hSP, hmem⟩
        rw [hne] at h1
        exact h1
      rw [P.subSingle_objVal_of_not_mem hM0 hMlt heS]
      exact P.optVal_le hSP
    rw [htop, hne, P.setCost_empty, EReal.coe_ennreal_top, EReal.top_sub_coe]

/-- **Theorem 4(c)** (`thm_lt_newdef`, `main.tex:1121-1124`, when `D_+(e) ≠ ∅`): for any
product-type CMP and any `e : α` appearing in at least one feasible solution,
`l'_𝒫(e) = ((f_c(D_+(e)) - f_c(𝒫)) / f_c(D_+(e))) * c(e)` (and strictly `< c(e)`). -/
theorem CMP.thm_lt_newdef_c (P : CMP α) (hprod : P.objType = .product) {e : α}
    (hne : (P.Dplus e).Nonempty) :
    (P.newSingleLowerTol e : EReal) =
      ((P.setCost (P.Dplus e) - (P.optVal : EReal)) / P.setCost (P.Dplus e)) * (P.cost e : EReal) ∧
      P.newSingleLowerTol e < P.maxDec e := by
  classical
  obtain ⟨S₀, hS₀, hset⟩ := P.exists_mem_setCost_eq (P.Dplus_subset e) hne
  have hS₀_mem : S₀ ∈ P.feasible := (P.mem_Dplus_iff.1 hS₀).1
  have heS₀ : e ∈ S₀ := (P.mem_Dplus_iff.1 hS₀).2
  have hm_pos : 0 < P.objVal S₀ := P.objVal_pos_of_product hprod S₀
  have hopt_pos : 0 < P.optVal := P.optVal_pos_of_product hprod
  have hce_pos : 0 < P.cost e := P.cost_pos_of_product hprod e
  have hge : P.optVal ≤ P.objVal S₀ := P.optVal_le hS₀_mem
  set astar : ℝ := ((P.objVal S₀ - P.optVal) / P.objVal S₀) * P.cost e
  have hastar_nonneg : 0 ≤ astar :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hge) (le_of_lt hm_pos)) (le_of_lt hce_pos)
  have hastar_lt : astar < P.cost e := by
    have hfrac : (P.objVal S₀ - P.optVal) / P.objVal S₀ < 1 := by
      rw [div_lt_one hm_pos]
      linarith
    calc astar = ((P.objVal S₀ - P.optVal) / P.objVal S₀) * P.cost e := rfl
      _ < 1 * P.cost e := mul_lt_mul_of_pos_right hfrac hce_pos
      _ = P.cost e := one_mul _
  have htol : P.newSingleLowerTol e = ENNReal.ofReal astar := by
    refine le_antisymm ?_ ?_
    · refine P.newSingleLowerTol_le (fun a ha hlt heq ↦ ?_)
      have h1 : P.optVal ≤ (P.subSingle e ha hlt).objVal S₀ :=
        heq ▸ (P.subSingle e ha hlt).optVal_le (by simp [hS₀_mem])
      rw [P.subSingle_objVal_product_of_mem hprod ha hlt heS₀] at h1
      have ha_le : a ≤ astar := by
        have h2 : P.optVal * P.cost e ≤ P.objVal S₀ * (P.cost e - a) := by
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hce_pos)
          have hsimp : P.objVal S₀ * ((P.cost e - a) / P.cost e) * P.cost e =
              P.objVal S₀ * (P.cost e - a) := by
            field_simp [ne_of_gt hce_pos]
          linarith
        have h3 : P.objVal S₀ * a ≤ (P.objVal S₀ - P.optVal) * P.cost e := by linarith
        have h4 : a ≤ ((P.objVal S₀ - P.optVal) * P.cost e) / P.objVal S₀ :=
          (le_div_iff₀ hm_pos).2 (by linarith [h3])
        calc a ≤ ((P.objVal S₀ - P.optVal) * P.cost e) / P.objVal S₀ := h4
          _ = astar := by simp only [astar]; ring
      exact ENNReal.ofReal_le_ofReal ha_le
    · refine P.le_newSingleLowerTol hastar_nonneg (fun _ ↦ hastar_lt)
        (le_antisymm (P.subSingle_optVal_le e hastar_nonneg (fun _ ↦ hastar_lt)) ?_)
      rw [CMP.le_optVal_iff]
      intro S hS
      have hSP : S ∈ P.feasible := by simpa only [CMP.subSingle_feasible] using hS
      by_cases heS : e ∈ S
      · rw [P.subSingle_objVal_product_of_mem hprod hastar_nonneg (fun _ ↦ hastar_lt) heS]
        have hS_ge : P.objVal S₀ ≤ P.objVal S := by
          have h1 := P.setCost_le (P.mem_Dplus_iff.2 ⟨hSP, heS⟩)
          rw [hset] at h1
          exact EReal.coe_le_coe_iff.1 h1
        have hratio : (P.cost e - astar) / P.cost e = P.optVal / P.objVal S₀ := by
          simp only [astar]
          field_simp [ne_of_gt hce_pos, ne_of_gt hm_pos]
          ring
        rw [hratio]
        calc P.optVal = P.objVal S₀ * (P.optVal / P.objVal S₀) := by
              field_simp [ne_of_gt hm_pos]
          _ ≤ P.objVal S * (P.optVal / P.objVal S₀) :=
              mul_le_mul_of_nonneg_right hS_ge (div_nonneg (le_of_lt hopt_pos) (le_of_lt hm_pos))
      · rw [P.subSingle_objVal_of_not_mem hastar_nonneg (fun _ ↦ hastar_lt) heS]
        exact P.optVal_le hSP
  refine ⟨?_, ?_⟩
  · rw [htol, hset, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul,
      EReal.coe_ennreal_ofReal, max_eq_left hastar_nonneg]
  · rw [htol, P.maxDec_product hprod e]
    exact (ENNReal.ofReal_lt_ofReal_iff hce_pos).2 hastar_lt

/-- **Theorem 4(c), empty `D_+(e)` branch**: for a product-type CMP and an element `e : α`
occurring in no feasible solution (`D_+(e) = ∅`), `l'_𝒫(e) = c(e)`. -/
theorem CMP.thm_lt_newdef_c_empty (P : CMP α) (hprod : P.objType = .product) {e : α}
    (hempty : P.Dplus e = ∅) :
    P.newSingleLowerTol e = ENNReal.ofReal (P.cost e) := by
  have hce_pos : 0 < P.cost e := P.cost_pos_of_product hprod e
  refine le_antisymm ?_ ?_
  · refine P.newSingleLowerTol_le (fun a _ hlt _ ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (le_of_lt (hlt hprod))
  · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ ↦ ?_)
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
    let a : ℝ := max 0 (P.cost e - (ε : ℝ))
    have ha0 : 0 ≤ a := le_max_left _ _
    have halt : P.objType = .product → a < P.cost e := fun _ ↦ max_lt hce_pos (by linarith)
    have heq : (P.subSingle e ha0 halt).optVal = P.optVal := by
      refine le_antisymm (P.subSingle_optVal_le e ha0 halt) ?_
      rw [CMP.le_optVal_iff]
      intro S hS
      have hSP : S ∈ P.feasible := by simpa only [CMP.subSingle_feasible] using hS
      have heS : e ∉ S := fun hmem ↦ by
        have h1 : S ∈ P.Dplus e := P.mem_Dplus_iff.2 ⟨hSP, hmem⟩
        rw [hempty] at h1
        exact h1
      rw [P.subSingle_objVal_of_not_mem ha0 halt heS]
      exact P.optVal_le hSP
    have hle := P.le_newSingleLowerTol ha0 halt heq
    have hc_le : P.cost e ≤ a + (ε : ℝ) := by
      have : P.cost e - (ε : ℝ) ≤ a := le_max_right _ _
      linarith
    calc ENNReal.ofReal (P.cost e)
        ≤ ENNReal.ofReal (a + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hc_le
      _ = ENNReal.ofReal a + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add ha0 (le_of_lt hε_pos), ENNReal.ofReal_coe_nnreal]
      _ ≤ P.newSingleLowerTol e + (ε : ℝ≥0∞) := add_le_add hle le_rfl

/-- **Theorem 4(c), unified `ℝ≥0∞` formula** covering all `e : α` (both `D_+(e) ≠ ∅` and
`D_+(e) = ∅`): `l'_𝒫(e) = (1 - f_c(𝒫) / f_c(D_+(e))) * c(e)`. -/
theorem CMP.thm_lt_newdef_c_unified (P : CMP α) (hprod : P.objType = .product) (e : α) :
    P.newSingleLowerTol e =
      (1 - ENNReal.ofReal P.optVal / (P.setCost (P.Dplus e)).toENNReal) *
        ENNReal.ofReal (P.cost e) := by
  by_cases hne : (P.Dplus e).Nonempty
  · obtain ⟨S₀, hS₀, hset⟩ := P.exists_mem_setCost_eq (P.Dplus_subset e) hne
    have hS₀_mem : S₀ ∈ P.feasible := (P.mem_Dplus_iff.1 hS₀).1
    have hm_pos : 0 < P.objVal S₀ := P.objVal_pos_of_product hprod S₀
    have hopt_pos : 0 < P.optVal := P.optVal_pos_of_product hprod
    have hce_pos : 0 < P.cost e := P.cost_pos_of_product hprod e
    have hge : P.optVal ≤ P.objVal S₀ := P.optVal_le hS₀_mem
    have hmain := (P.thm_lt_newdef_c hprod hne).1
    rw [hset, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul] at hmain
    have htol_eq : P.newSingleLowerTol e =
        ENNReal.ofReal (((P.objVal S₀ - P.optVal) / P.objVal S₀) * P.cost e) := by
      have hnn : 0 ≤ ((P.objVal S₀ - P.optVal) / P.objVal S₀) * P.cost e :=
        mul_nonneg (div_nonneg (sub_nonneg.2 hge) (le_of_lt hm_pos)) (le_of_lt hce_pos)
      rw [← max_eq_left hnn, ← EReal.coe_ennreal_ofReal] at hmain
      exact EReal.coe_ennreal_injective hmain
    have htoENN : ((P.objVal S₀ : ℝ) : EReal).toENNReal = ENNReal.ofReal (P.objVal S₀) := by
      have h1 : ((P.objVal S₀ : ℝ) : EReal) = (ENNReal.ofReal (P.objVal S₀) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hm_pos)]
      rw [h1, EReal.toENNReal_coe]
    rw [htol_eq, hset, htoENN, ← ENNReal.ofReal_div_of_pos hm_pos,
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (div_nonneg (le_of_lt hopt_pos) (le_of_lt hm_pos)),
      ← ENNReal.ofReal_mul (sub_nonneg.2 ((div_le_one hm_pos).2 hge))]
    congr 1
    field_simp [ne_of_gt hm_pos]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [P.thm_lt_newdef_c_empty hprod hne, hne, P.setCost_empty, EReal.toENNReal_top,
      ENNReal.div_top, tsub_zero, one_mul]

/-- **Theorem 4(d)** (`thm_lt_newdef`, `main.tex:1125-1141`): for any bottleneck-type CMP and any
`e : α`, `l'_𝒫(e) = c(e) - c*` if `g(e) < c*`, and `l'_𝒫(e) = ∞` otherwise. -/
theorem CMP.thm_lt_newdef_d (P : CMP α) (hb : P.objType = .bottleneck) (e : α) :
    P.newSingleLowerTol e =
      if P.bottleneckGap e < (P.optVal : EReal) then
        ENNReal.ofReal (P.cost e - P.optVal)
      else ⊤ := by
  classical
  split_ifs with hgap
  · obtain ⟨S₀, hS₀, hlt_other⟩ := (P.bottleneckGap_lt_iff e P.optVal).1 hgap
    have hS₀_mem : S₀ ∈ P.feasible := (P.mem_Dplus_iff.1 hS₀).1
    have heS₀ : e ∈ S₀ := (P.mem_Dplus_iff.1 hS₀).2
    have hS₀_ne : S₀.Nonempty := ⟨e, heS₀⟩
    have hopt_le_ce : P.optVal ≤ P.cost e := by
      have h1 : P.optVal ≤ S₀.sup' hS₀_ne P.cost := by
        rw [← P.objVal_bottleneck hb hS₀_ne]
        exact P.optVal_le hS₀_mem
      obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hS₀_ne P.cost
      rw [hmax] at h1
      by_cases hae : a₀ = e
      · rwa [hae] at h1
      · linarith [hlt_other a₀ ha₀ hae]
    refine le_antisymm ?_ ?_
    · refine P.newSingleLowerTol_le (fun a ha hlt heq ↦ ?_)
      have h1 : P.optVal ≤ (P.subSingle e ha hlt).objVal S₀ :=
        heq ▸ (P.subSingle e ha hlt).optVal_le (by simp [hS₀_mem])
      rw [CMP.objVal_bottleneck _ (by simp [hb]) hS₀_ne] at h1
      obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hS₀_ne (P.subSingle e ha hlt).cost
      rw [hmax, CMP.subSingle_cost] at h1
      by_cases hae : a₀ = e
      · rw [hae, singlePerturb_self] at h1
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [singlePerturb_ne hae, sub_zero] at h1
        linarith [hlt_other a₀ ha₀ hae]
    · have ha : 0 ≤ P.cost e - P.optVal := sub_nonneg.2 hopt_le_ce
      have hlt : P.objType = .product → P.cost e - P.optVal < P.cost e := by simp [hb]
      refine P.le_newSingleLowerTol ha hlt (le_antisymm (P.subSingle_optVal_le e ha hlt) ?_)
      rw [CMP.le_optVal_iff]
      intro S hS
      have hSP : S ∈ P.feasible := by simpa only [CMP.subSingle_feasible] using hS
      have hSne : S.Nonempty := P.mem_nonempty S hSP
      obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hSne P.cost
      have ha₀_ge : P.optVal ≤ P.cost a₀ := by
        rw [← hmax, ← P.objVal_bottleneck hb hSne]
        exact P.optVal_le hSP
      rw [CMP.objVal_bottleneck _ (by simp [hb]) hSne]
      have hle := Finset.le_sup' (P.subSingle e ha hlt).cost ha₀
      rw [CMP.subSingle_cost] at hle
      by_cases hae : a₀ = e
      · subst hae
        rw [singlePerturb_self] at hle
        linarith
      · rw [singlePerturb_ne hae, sub_zero] at hle
        linarith
  · have hno : ∀ S ∈ P.Dplus e, ∃ a ∈ S, a ≠ e ∧ P.optVal ≤ P.cost a := by
      intro S hS
      by_contra hall
      push Not at hall
      exact hgap ((P.bottleneckGap_lt_iff e P.optVal).2 ⟨S, hS, hall⟩)
    rw [eq_top_iff]
    refine le_of_forall_lt (fun r hr ↦ ?_)
    set M : ℝ := max 0 (r.toReal + 1)
    have hM0 : 0 ≤ M := le_max_left _ _
    have hlt_r : r < ENNReal.ofReal M := by
      have hfin : r ≠ ⊤ := ne_top_of_lt hr
      rw [← ENNReal.ofReal_toReal hfin]
      have hpos : 0 < M := lt_of_lt_of_le (by linarith [ENNReal.toReal_nonneg (a := r)])
        (le_max_right _ _)
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have hMlt : P.objType = .product → M < P.cost e := by simp [hb]
    refine lt_of_lt_of_le hlt_r (P.le_newSingleLowerTol hM0 hMlt
      (le_antisymm (P.subSingle_optVal_le e hM0 hMlt) ?_))
    rw [CMP.le_optVal_iff]
    intro S hS
    have hSP : S ∈ P.feasible := by simpa only [CMP.subSingle_feasible] using hS
    by_cases heS : e ∈ S
    · obtain ⟨a₀, ha₀S, hne, hge⟩ := hno S (P.mem_Dplus_iff.2 ⟨hSP, heS⟩)
      have hSne : S.Nonempty := ⟨a₀, ha₀S⟩
      rw [CMP.objVal_bottleneck _ (by simp [hb]) hSne]
      have hle := Finset.le_sup' (P.subSingle e hM0 hMlt).cost ha₀S
      rw [CMP.subSingle_cost, singlePerturb_ne hne, sub_zero] at hle
      exact le_trans hge hle
    · rw [P.subSingle_objVal_of_not_mem hM0 hMlt heS]
      exact P.optVal_le hSP

/-- **Theorem 4(a)** (`thm_lt_newdef`, `main.tex:1111-1116`): if `e ∉ LTE_𝒫`, then
`l'_𝒫(e) ∈ {0, ∞}`. -/
theorem CMP.thm_lt_newdef_a (P : CMP α) {e : α} (he : e ∉ P.lte) :
    P.newSingleLowerTol e = 0 ∨ P.newSingleLowerTol e = ⊤ := by
  obtain ⟨S, hS⟩ := P.exists_optimal
  have heS : e ∈ S := by
    by_contra hnot
    exact he (P.mem_lte_iff.2 ⟨S, hS, hnot⟩)
  have hS_Dplus : S ∈ P.Dplus e := P.mem_Dplus_iff.2 ⟨hS.mem, heS⟩
  have hset : P.setCost (P.Dplus e) = (P.optVal : EReal) :=
    le_antisymm (hS.objVal_eq ▸ P.setCost_le hS_Dplus) (P.optVal_le_setCost (P.Dplus_subset e))
  cases ht : P.objType
  · left
    have h1 := P.thm_lt_newdef_b ht e
    rw [hset, ← EReal.coe_sub, sub_self, EReal.coe_zero, ← EReal.coe_ennreal_zero] at h1
    exact EReal.coe_ennreal_injective h1
  · left
    have h1 := (P.thm_lt_newdef_c ht ⟨S, hS_Dplus⟩).1
    rw [hset, ← EReal.coe_sub, sub_self, ← EReal.coe_div, zero_div, ← EReal.coe_mul,
      zero_mul, EReal.coe_zero, ← EReal.coe_ennreal_zero] at h1
    exact EReal.coe_ennreal_injective h1
  · rw [P.thm_lt_newdef_d ht e]
    split_ifs with hgap
    · left
      have hce_le : P.cost e ≤ P.optVal := by
        have hSne : S.Nonempty := ⟨e, heS⟩
        rw [← hS.objVal_eq, P.objVal_bottleneck ht hSne]
        exact Finset.le_sup' P.cost heS
      exact ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 hce_le)
    · exact Or.inr rfl

/-- **Theorem 4(a), sum/product clause** (`thm_lt_newdef`, `main.tex:1115-1116`): if `e ∉ LTE_𝒫`
and `P` is of type sum or product, then `l'_𝒫(e) = 0`. -/
theorem CMP.thm_lt_newdef_a_sum_or_product (P : CMP α)
    (htype : P.objType = .sum ∨ P.objType = .product) {e : α} (he : e ∉ P.lte) :
    P.newSingleLowerTol e = 0 := by
  obtain ⟨S, hS⟩ := P.exists_optimal
  have heS : e ∈ S := by
    by_contra hnot
    exact he (P.mem_lte_iff.2 ⟨S, hS, hnot⟩)
  have hS_Dplus : S ∈ P.Dplus e := P.mem_Dplus_iff.2 ⟨hS.mem, heS⟩
  have hset : P.setCost (P.Dplus e) = (P.optVal : EReal) :=
    le_antisymm (hS.objVal_eq ▸ P.setCost_le hS_Dplus) (P.optVal_le_setCost (P.Dplus_subset e))
  rcases htype with hsum | hprod
  · have h1 := P.thm_lt_newdef_b hsum e
    rw [hset, ← EReal.coe_sub, sub_self, EReal.coe_zero, ← EReal.coe_ennreal_zero] at h1
    exact EReal.coe_ennreal_injective h1
  · have h1 := (P.thm_lt_newdef_c hprod ⟨S, hS_Dplus⟩).1
    rw [hset, ← EReal.coe_sub, sub_self, ← EReal.coe_div, zero_div, ← EReal.coe_mul,
      zero_mul, EReal.coe_zero, ← EReal.coe_ennreal_zero] at h1
    exact EReal.coe_ennreal_injective h1

/-! ### Observation 2 (`obs_bottl`, `main.tex:1227-1237`) -/

/-- **Observation 2** (`obs_bottl`, `main.tex:1227-1237`): for any bottleneck-type CMP `P`,
any subset `E : Finset α`, and any vector `v : α → ℝ` vanishing outside `E`, the optimal value
after subtracting `v` satisfies
`min { c*, min_{e ∈ E} (c(e) - v(e)) } ≤ f_{c - v}(𝒫_{c - v})`. -/
theorem CMP.obs_bottl (P : CMP α) (hb : P.objType = .bottleneck) (E : Finset α)
    (v : α → ℝ) (hsupp : ∀ e, e ∉ E → v e = 0) :
    min (P.optVal : EReal) (E.inf (fun e ↦ ((P.cost e - v e : ℝ) : EReal))) ≤
      ((P.withCost (fun e ↦ P.cost e - v e) (by simp [hb])).optVal : EReal) := by
  classical
  set P' : CMP α := P.withCost (fun e ↦ P.cost e - v e) (by simp [hb])
  obtain ⟨S, hS_opt⟩ := P'.exists_optimal
  have hSP : S ∈ P.feasible := by simpa only [P', CMP.withCost_feasible] using hS_opt.mem
  have hSne : S.Nonempty := P.mem_nonempty S hSP
  obtain ⟨a₀, ha₀S, hmax⟩ := Finset.exists_mem_eq_sup' hSne P.cost
  have ha₀_ge : P.optVal ≤ P.cost a₀ := by
    rw [← hmax, ← P.objVal_bottleneck hb hSne]
    exact P.optVal_le hSP
  have hP'_ge : P.cost a₀ - v a₀ ≤ P'.optVal := by
    rw [← hS_opt.objVal_eq, CMP.objVal_bottleneck _ (by simp [P', hb]) hSne]
    have hle := Finset.le_sup' P'.cost ha₀S
    simpa only [P', CMP.withCost_cost] using hle
  by_cases ha₀E : a₀ ∈ E
  · calc min (P.optVal : EReal) (E.inf (fun e ↦ ((P.cost e - v e : ℝ) : EReal)))
        ≤ E.inf (fun e ↦ ((P.cost e - v e : ℝ) : EReal)) := min_le_right _ _
      _ ≤ ((P.cost a₀ - v a₀ : ℝ) : EReal) := Finset.inf_le ha₀E
      _ ≤ (P'.optVal : EReal) := EReal.coe_le_coe_iff.2 hP'_ge
  · rw [hsupp a₀ ha₀E, sub_zero] at hP'_ge
    calc min (P.optVal : EReal) (E.inf (fun e ↦ ((P.cost e - v e : ℝ) : EReal)))
        ≤ (P.optVal : EReal) := min_le_left _ _
      _ ≤ (P'.optVal : EReal) := EReal.coe_le_coe_iff.2 (le_trans ha₀_ge hP'_ge)

/-- Specialization of Observation 2 to `P.subPerturb hv`. -/
lemma CMP.obs_bottl_subPerturb (P : CMP α) (hb : P.objType = .bottleneck) {E : Finset α}
    {v : α → ℝ} (hv : P.IsLowerPerturb E v) :
    min (P.optVal : EReal) (E.inf (fun e ↦ ((P.cost e - v e : ℝ) : EReal))) ≤
      ((P.subPerturb hv).optVal : EReal) := by
  have hEq : P.subPerturb hv = P.withCost (fun e ↦ P.cost e - v e) (by simp [hb]) := by
    rw [P.subPerturb_eq_withCost]
  rw [hEq]
  exact P.obs_bottl hb E v (fun e he ↦ hv.eq_zero_of_not_mem he)

/-! ### Theorem 5 (`lrg_comp2`, `main.tex:1244-1258`) -/

/-- **Theorem 5(a)** (`lrg_comp2`, `main.tex:1250-1252`): for any CMP instance `P` and any
`E : Finset α`, `max_{e ∈ E} l'_𝒫(e) ≤ l'_𝒫(E) ≤ ∑_{e ∈ E} l'_𝒫(e)`. -/
theorem CMP.lrg_comp2_a (P : CMP α) (E : Finset α) :
    E.sup P.newSingleLowerTol ≤ P.newRegSetLowerTol E ∧
      P.newRegSetLowerTol E ≤ ∑ e ∈ E, P.newSingleLowerTol e := by
  classical
  constructor
  · refine Finset.sup_le (fun e he ↦ ?_)
    rw [← P.newRegSetLowerTol_singleton e]
    exact P.rem_newdef2_a (Finset.singleton_subset_iff.2 he)
  · refine P.newRegSetLowerTol_le (fun v hv heq ↦ ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ isLowerPerturb_nonneg hv e)]
    refine Finset.sum_le_sum (fun e _ ↦ ?_)
    have hve : 0 ≤ v e := isLowerPerturb_nonneg hv e
    have hvlt : P.objType = .product → v e < P.cost e := fun hp ↦ isLowerPerturb_lt_cost hv hp e
    refine P.le_newSingleLowerTol hve hvlt ?_
    have h1 : (P.subPerturb hv).optVal ≤ (P.subSingle e hve hvlt).optVal := by
      rw [P.subSingle_eq_subPerturb]
      refine P.subPerturb_optVal_anti _ hv (fun x ↦ ?_)
      by_cases hxe : x = e
      · subst hxe; simp
      · rw [singlePerturb_ne hxe]; exact isLowerPerturb_nonneg hv x
    have h2 : (P.subSingle e hve hvlt).optVal ≤ P.optVal := P.subSingle_optVal_le e hve hvlt
    linarith

/-- **Theorem 5(b)** (`lrg_comp2`, `main.tex:1253-1256`): if `P` is a bottleneck-type CMP, then
`l'_𝒫(E) = ∑_{e ∈ E} l'_𝒫(e)` for every `E : Finset α`. -/
theorem CMP.lrg_comp2_b (P : CMP α) (hb : P.objType = .bottleneck) (E : Finset α) :
    P.newRegSetLowerTol E = ∑ e ∈ E, P.newSingleLowerTol e := by
  classical
  refine le_antisymm (P.lrg_comp2_a E).2 ?_
  by_cases htop : ∃ e ∈ E, P.newSingleLowerTol e = ⊤
  · obtain ⟨e, heE, het⟩ := htop
    have hE_top : P.newRegSetLowerTol E = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ℝ≥0∞) = P.newSingleLowerTol e := het.symm
        _ ≤ E.sup P.newSingleLowerTol := Finset.le_sup heE
        _ ≤ P.newRegSetLowerTol E := (P.lrg_comp2_a E).1
    rw [hE_top]
    exact le_top
  · push Not at htop
    have hchar : ∀ e ∈ E, P.optVal ≤ P.cost e ∧
        P.newSingleLowerTol e = ENNReal.ofReal (P.cost e - P.optVal) := by
      intro e heE
      have hd := P.thm_lt_newdef_d hb e
      have hgap : P.bottleneckGap e < (P.optVal : EReal) := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hd
        exact htop e heE hd
      simp only [hgap, ↓reduceIte] at hd
      obtain ⟨S₀, hS₀, hlt_other⟩ := (P.bottleneckGap_lt_iff e P.optVal).1 hgap
      have hS₀_mem : S₀ ∈ P.feasible := (P.mem_Dplus_iff.1 hS₀).1
      have heS₀ : e ∈ S₀ := (P.mem_Dplus_iff.1 hS₀).2
      have hS₀_ne : S₀.Nonempty := ⟨e, heS₀⟩
      have hopt_le : P.optVal ≤ P.cost e := by
        have h1 : P.optVal ≤ S₀.sup' hS₀_ne P.cost := by
          rw [← P.objVal_bottleneck hb hS₀_ne]
          exact P.optVal_le hS₀_mem
        obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_mem_eq_sup' hS₀_ne P.cost
        rw [hmax] at h1
        by_cases hae : a₀ = e
        · rwa [hae] at h1
        · linarith [hlt_other a₀ ha₀ hae]
      exact ⟨hopt_le, hd⟩
    let v : α → ℝ := fun e ↦ if e ∈ E then P.cost e - P.optVal else 0
    have hv : P.IsLowerPerturb E v :=
      CMP.IsLowerPerturb.mk' (fun e he ↦ by simp [v, he])
        (fun e he ↦ ⟨by simp only [v, he, ite_true]; exact sub_nonneg.2 (hchar e he).1,
          by simp [hb]⟩)
    have hsum_eq : ENNReal.ofReal (∑ e ∈ E, v e) = ∑ e ∈ E, P.newSingleLowerTol e := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ isLowerPerturb_nonneg hv e)]
      refine Finset.sum_congr rfl (fun e he ↦ ?_)
      simp only [v, he, ite_true]
      exact (hchar e he).2.symm
    rw [← hsum_eq]
    refine P.le_newRegSetLowerTol hv (le_antisymm (P.subPerturb_optVal_le hv) ?_)
    have hobs := P.obs_bottl_subPerturb hb hv
    have hmin_ge : (P.optVal : EReal) ≤
        min (P.optVal : EReal) (E.inf (fun e ↦ ((P.cost e - v e : ℝ) : EReal))) := by
      refine le_min le_rfl (Finset.le_inf (fun e he ↦ ?_))
      simp only [v, he, ite_true, sub_sub_cancel]
      exact le_rfl
    exact EReal.coe_le_coe_iff.1 (le_trans hmin_ge hobs)

/-! ### Theorem 6 (`lrv_comp2`, `main.tex:1354-1368`) & Product Counterexamples -/

/-- Weierstrass product inequality: for `0 ≤ f x ≤ 1` on a finite set `s`,
`1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x)`. -/
private lemma one_sub_sum_le_prod_one_sub {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    1 - ∑ x ∈ s, f x ≤ ∏ x ∈ s, (1 - f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_s : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg (fun x hx ↦ (hf_s x hx).1)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hf_s
    have hmul : (1 - f a) * (1 - ∑ x ∈ s, f x) ≤ (1 - f a) * ∏ x ∈ s, (1 - f x) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- **Theorem 6(a), unconditional form**: for any CMP instance `P` and any `E : Finset α`,
`l̄'_𝒫(E) ≤ min_{e ∈ E} l̄'_𝒫({e})`. -/
theorem CMP.lrv_comp2_a_uncond (P : CMP α) (E : Finset α) :
    P.newRevSetLowerTol E ≤ E.inf (fun e ↦ P.newRevSetLowerTol {e}) := by
  refine Finset.le_inf (fun e he ↦ ?_)
  exact P.rem_newdef2_b (Finset.singleton_subset_iff.2 he)

/-- **Theorem 6(a)** (`lrv_comp2`, `main.tex:1360-1362`, sharp repaired form): for any CMP
instance `P` and any `E : Finset α` such that every `e ∈ E` appears in at least one feasible
solution whenever `P` is of type product, `l̄'_𝒫(E) ≤ min_{e ∈ E} l'_𝒫(e)`. -/
theorem CMP.lrv_comp2_a (P : CMP α) (E : Finset α)
    (hdom : P.objType = .product → ∀ e ∈ E, (P.Dplus e).Nonempty) :
    P.newRevSetLowerTol E ≤ E.inf P.newSingleLowerTol := by
  refine Finset.le_inf (fun e he ↦ ?_)
  have hsing : P.newRevSetLowerTol {e} = P.newSingleLowerTol e := by
    cases ht : P.objType
    · exact P.newRevSetLowerTol_singleton_of_ne_product (by simp [ht]) e
    · exact P.newRevSetLowerTol_singleton_of_lt_or_top e
        (Or.inl (P.thm_lt_newdef_c ht (hdom ht e he)).2)
    · exact P.newRevSetLowerTol_singleton_of_ne_product (by simp [ht]) e
  rw [← hsing]
  exact P.rem_newdef2_b (Finset.singleton_subset_iff.2 he)

/-- **Theorem 6(b), unconditional form** (proving `[JT24, Theorem 9(b)]` and its extension
directly without requiring `D_+(e) ≠ ∅`): if `P` is of type sum or product, then
`l̄'_𝒫(E) = min_{e ∈ E} l̄'_𝒫({e})` for every `E : Finset α`. -/
theorem CMP.lrv_comp2_b_uncond (P : CMP α)
    (htype : P.objType = .sum ∨ P.objType = .product) (E : Finset α) :
    P.newRevSetLowerTol E = E.inf (fun e ↦ P.newRevSetLowerTol {e}) := by
  classical
  refine le_antisymm (P.lrv_comp2_a_uncond E) ?_
  refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
  obtain ⟨S, hS_opt⟩ := (P.subPerturb hv).exists_optimal
  have hSP : S ∈ P.feasible := by simpa only [CMP.subPerturb_feasible] using hS_opt.mem
  have hS_lt : (P.subPerturb hv).objVal S < P.optVal := hS_opt.objVal_eq.symm ▸ hlt
  have hopt_le_S : P.optVal ≤ P.objVal S := P.optVal_le hSP
  rcases htype with hsum | hprod
  · rw [P.subPerturb_objVal_sum hsum hv S] at hS_lt
    have hsum_S : ∑ x ∈ S, v x = ∑ x ∈ E ∩ S, v x := by
      symm
      exact Finset.sum_subset Finset.inter_subset_right (fun x hxS hxInt ↦
        hv.eq_zero_of_not_mem (fun hxE ↦ hxInt (Finset.mem_inter.2 ⟨hxE, hxS⟩)))
    rw [hsum_S] at hS_lt
    have hES_ne : (E ∩ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hS_lt
      linarith
    obtain ⟨e₀, he₀⟩ := hES_ne
    have he₀E : e₀ ∈ E := (Finset.mem_inter.1 he₀).1
    have he₀S : e₀ ∈ S := (Finset.mem_inter.1 he₀).2
    have hsing_eq : P.newRevSetLowerTol {e₀} = P.newSingleLowerTol e₀ :=
      P.newRevSetLowerTol_singleton_of_ne_product (by simp [hsum]) e₀
    have htol_le : P.newSingleLowerTol e₀ ≤ ENNReal.ofReal (P.objVal S - P.optVal) := by
      have h1 := P.thm_lt_newdef_b hsum e₀
      have hset_le : P.setCost (P.Dplus e₀) ≤ (P.objVal S : EReal) :=
        P.setCost_le (P.mem_Dplus_iff.2 ⟨hSP, he₀S⟩)
      have h2 : (P.newSingleLowerTol e₀ : EReal) ≤ ((P.objVal S - P.optVal : ℝ) : EReal) := by
        rw [h1, EReal.coe_sub]
        exact EReal.sub_le_sub hset_le le_rfl
      rw [← max_eq_left (sub_nonneg.2 hopt_le_S), ← EReal.coe_ennreal_ofReal] at h2
      exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h2
    have hsum_le : ∑ x ∈ E ∩ S, v x ≤ ∑ x ∈ E, v x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        (fun x _ _ ↦ isLowerPerturb_nonneg hv x)
    calc E.inf (fun e ↦ P.newRevSetLowerTol {e})
        ≤ P.newRevSetLowerTol {e₀} := Finset.inf_le he₀E
      _ = P.newSingleLowerTol e₀ := hsing_eq
      _ ≤ ENNReal.ofReal (P.objVal S - P.optVal) := htol_le
      _ ≤ ENNReal.ofReal (∑ x ∈ E, v x) := ENNReal.ofReal_le_ofReal (by linarith)
  · rw [P.subPerturb_objVal_product hprod hv S] at hS_lt
    have hS_pos : 0 < P.objVal S := P.objVal_pos_of_product hprod S
    have hopt_pos : 0 < P.optVal := P.optVal_pos_of_product hprod
    let q : α → ℝ := fun x ↦ v x / P.cost x
    have hq_bounds : ∀ x, 0 ≤ q x ∧ q x < 1 := fun x ↦ by
      have hcx : 0 < P.cost x := P.cost_pos_of_product hprod x
      exact ⟨div_nonneg (isLowerPerturb_nonneg hv x) (le_of_lt hcx),
        (div_lt_one hcx).2 (isLowerPerturb_lt_cost hv hprod x)⟩
    have hprod_eq : ∏ x ∈ S, ((P.cost x - v x) / P.cost x) = ∏ x ∈ E ∩ S, (1 - q x) := by
      have h1 : ∏ x ∈ S, ((P.cost x - v x) / P.cost x) =
          ∏ x ∈ E ∩ S, ((P.cost x - v x) / P.cost x) := by
        symm
        refine Finset.prod_subset Finset.inter_subset_right (fun x hxS hxInt ↦ ?_)
        have hxE : x ∉ E := fun hE' ↦ hxInt (Finset.mem_inter.2 ⟨hE', hxS⟩)
        have hcx : P.cost x ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod x)
        rw [hv.eq_zero_of_not_mem hxE, sub_zero, div_self hcx]
      rw [h1]
      refine Finset.prod_congr rfl (fun x _ ↦ ?_)
      have hcx : P.cost x ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod x)
      simp only [q]
      field_simp [hcx]
    rw [hprod_eq] at hS_lt
    have hES_ne : (E ∩ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.prod_empty, mul_one] at hS_lt
      linarith
    have hweier : 1 - ∑ x ∈ E ∩ S, q x ≤ ∏ x ∈ E ∩ S, (1 - q x) :=
      one_sub_sum_le_prod_one_sub (fun x _ ↦ ⟨(hq_bounds x).1, le_of_lt (hq_bounds x).2⟩)
    have hprod_lt : ∏ x ∈ E ∩ S, (1 - q x) < P.optVal / P.objVal S := by
      rw [lt_div_iff₀ hS_pos]
      linarith
    have hsum_q_gt : 1 - P.optVal / P.objVal S < ∑ x ∈ E ∩ S, q x := by linarith
    obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_mem_eq_inf' hES_ne P.cost
    have he₀E : e₀ ∈ E := (Finset.mem_inter.1 he₀).1
    have he₀S : e₀ ∈ S := (Finset.mem_inter.1 he₀).2
    have hce₀_pos : 0 < P.cost e₀ := P.cost_pos_of_product hprod e₀
    have hsum_q_le : ∑ x ∈ E ∩ S, q x ≤ (∑ x ∈ E ∩ S, v x) / P.cost e₀ := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun x hx ↦ ?_)
      have hle_c : P.cost e₀ ≤ P.cost x := hmin ▸ Finset.inf'_le P.cost hx
      exact div_le_div_of_nonneg_left (isLowerPerturb_nonneg hv x) hce₀_pos hle_c
    have hsum_gt : ((P.objVal S - P.optVal) / P.objVal S) * P.cost e₀ < ∑ x ∈ E ∩ S, v x := by
      have h1 : 1 - P.optVal / P.objVal S < (∑ x ∈ E ∩ S, v x) / P.cost e₀ :=
        lt_of_lt_of_le hsum_q_gt hsum_q_le
      have h2 : (1 - P.optVal / P.objVal S) * P.cost e₀ < ∑ x ∈ E ∩ S, v x :=
        (lt_div_iff₀ hce₀_pos).1 h1
      have h3 : (P.objVal S - P.optVal) / P.objVal S = 1 - P.optVal / P.objVal S := by
        field_simp [ne_of_gt hS_pos]
      rwa [h3]
    have hDplus_ne : (P.Dplus e₀).Nonempty := ⟨S, P.mem_Dplus_iff.2 ⟨hSP, he₀S⟩⟩
    have hth4 := P.thm_lt_newdef_c hprod hDplus_ne
    have hsing_eq : P.newRevSetLowerTol {e₀} = P.newSingleLowerTol e₀ :=
      P.newRevSetLowerTol_singleton_of_lt_or_top e₀ (Or.inl hth4.2)
    have htol_le : P.newSingleLowerTol e₀ ≤
        ENNReal.ofReal (((P.objVal S - P.optVal) / P.objVal S) * P.cost e₀) := by
      obtain ⟨S₁, hS₁, hset⟩ := P.exists_mem_setCost_eq (P.Dplus_subset e₀) hDplus_ne
      have hS₁_mem : S₁ ∈ P.feasible := (P.mem_Dplus_iff.1 hS₁).1
      have hS₁_pos : 0 < P.objVal S₁ := P.objVal_pos_of_product hprod S₁
      have hS₁_le_S : P.objVal S₁ ≤ P.objVal S := by
        have h1 := P.setCost_le (P.mem_Dplus_iff.2 ⟨hSP, he₀S⟩)
        rw [hset] at h1
        exact EReal.coe_le_coe_iff.1 h1
      have h1 := hth4.1
      rw [hset, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul] at h1
      have hnn₁ : 0 ≤ ((P.objVal S₁ - P.optVal) / P.objVal S₁) * P.cost e₀ :=
        mul_nonneg (div_nonneg (sub_nonneg.2 (P.optVal_le hS₁_mem)) (le_of_lt hS₁_pos))
          (le_of_lt hce₀_pos)
      rw [← max_eq_left hnn₁, ← EReal.coe_ennreal_ofReal] at h1
      rw [EReal.coe_ennreal_injective h1]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (le_of_lt hce₀_pos))
      have hfrac_le : P.optVal / P.objVal S ≤ P.optVal / P.objVal S₁ :=
        div_le_div_of_nonneg_left (le_of_lt hopt_pos) hS₁_pos hS₁_le_S
      have hrew₁ : (P.objVal S₁ - P.optVal) / P.objVal S₁ = 1 - P.optVal / P.objVal S₁ := by
        field_simp [ne_of_gt hS₁_pos]
      have hrew₂ : (P.objVal S - P.optVal) / P.objVal S = 1 - P.optVal / P.objVal S := by
        field_simp [ne_of_gt hS_pos]
      linarith
    have hsum_le : ∑ x ∈ E ∩ S, v x ≤ ∑ x ∈ E, v x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        (fun x _ _ ↦ isLowerPerturb_nonneg hv x)
    calc E.inf (fun e ↦ P.newRevSetLowerTol {e})
        ≤ P.newRevSetLowerTol {e₀} := Finset.inf_le he₀E
      _ = P.newSingleLowerTol e₀ := hsing_eq
      _ ≤ ENNReal.ofReal (((P.objVal S - P.optVal) / P.objVal S) * P.cost e₀) := htol_le
      _ ≤ ENNReal.ofReal (∑ x ∈ E, v x) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 6(b)** (`lrv_comp2`, `main.tex:1363-1366`, sharp repaired form): if `P` is of type
sum or product and every `e ∈ E` appears in at least one feasible solution when `P` is of type
product, then `l̄'_𝒫(E) = min_{e ∈ E} l'_𝒫(e)`. -/
theorem CMP.lrv_comp2_b (P : CMP α)
    (htype : P.objType = .sum ∨ P.objType = .product) (E : Finset α)
    (hdom : P.objType = .product → ∀ e ∈ E, (P.Dplus e).Nonempty) :
    P.newRevSetLowerTol E = E.inf P.newSingleLowerTol := by
  rw [P.lrv_comp2_b_uncond htype E]
  refine Finset.inf_congr rfl (fun e he ↦ ?_)
  rcases htype with hsum | hprod
  · exact P.newRevSetLowerTol_singleton_of_ne_product (by simp [hsum]) e
  · exact P.newRevSetLowerTol_singleton_of_lt_or_top e
      (Or.inl (P.thm_lt_newdef_c hprod (hdom hprod e he)).2)

/-! ### Counterexamples Showing `D_+(e) ≠ ∅` Is Necessary for Product Instances in Theorem 6 -/

/-- Counterexample witness for Theorem 6(a)–(b) and eq. (7) (`main.tex:667-675, 1354-1368`):
in a 2-element CPP with `c = (1, 2)`, `D = {{0}}`, and `E = {1} ∈ LTS_𝒫` (where `D_+(1) = ∅`),
we have `l'_𝒫(1) = 2` while `l̄'_𝒫({1}) = ∞`, so both `l̄'_𝒫(E) ≤ min_{e ∈ E} l'_𝒫(e)` and
`l̄'_𝒫(E) = min_{e ∈ E} l'_𝒫(e)` fail. -/
theorem lrv_comp2_product_counterexample :
    ∃ (P : CMP (Fin 2)) (E : Finset (Fin 2)),
      P.objType = .product ∧ E.Nonempty ∧ E ∈ P.lts ∧
      P.newSingleLowerTol 1 = 2 ∧ P.newRevSetLowerTol E = ⊤ ∧
      ¬ (P.newRevSetLowerTol E ≤ E.inf P.newSingleLowerTol) ∧
      P.newRevSetLowerTol E ≠ E.inf P.newSingleLowerTol := by
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let P : CMP (Fin 2) := {
    feasible := {{0}}
    feasible_nonempty := ⟨{0}, by simp⟩
    mem_nonempty := by
      intro S hS
      rw [Finset.mem_singleton.1 hS]
      exact Finset.singleton_nonempty 0
    cost := c
    objType := .product
    cost_pos_of_product := by
      intro _ i
      fin_cases i <;> norm_num [c]
  }
  have hDplus : P.Dplus 1 = ∅ := by
    ext S
    simp only [CMP.mem_Dplus_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hS
    have hEq : S = {0} := Finset.mem_singleton.1 hS
    subst hEq
    decide
  have hsingle : P.newSingleLowerTol 1 = 2 := by
    rw [P.thm_lt_newdef_c_empty rfl hDplus]
    norm_num [P, c]
  have hrev : P.newRevSetLowerTol {1} = ⊤ := by
    rw [eq_top_iff]
    refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
    exfalso
    have hopt_eq : (P.subPerturb hv).optVal = P.optVal := by
      obtain ⟨S, hS⟩ := (P.subPerturb hv).exists_optimal
      have hS0 : S = {0} := Finset.mem_singleton.1 (by simpa [P] using hS.mem)
      subst hS0
      have h1 : (P.subPerturb hv).optVal = (P.subPerturb hv).objVal {0} := hS.objVal_eq.symm
      have h2 : P.optVal = P.objVal {0} := by
        obtain ⟨T, hT⟩ := P.exists_optimal
        have hT0 : T = {0} := Finset.mem_singleton.1 (by simpa [P] using hT.mem)
        exact hT0 ▸ hT.objVal_eq.symm
      rw [h1, h2, P.subPerturb_objVal_of_disjoint hv (by decide)]
    exact ne_of_lt hlt hopt_eq
  have hlts : ({1} : Finset (Fin 2)) ∈ P.lts := by
    obtain ⟨S, hS⟩ := P.exists_optimal
    have hS0 : S = {0} := Finset.mem_singleton.1 (by simpa [P] using hS.mem)
    exact P.mem_lts_iff.2 ⟨S, hS, hS0 ▸ by decide⟩
  refine ⟨P, {1}, rfl, ⟨1, by simp⟩, hlts, hsingle, hrev, ?_, ?_⟩
  · rw [hrev, Finset.inf_singleton, hsingle]
    simp
  · rw [hrev, Finset.inf_singleton, hsingle]
    simp

/-- Finite-valued counterexample witness for Theorem 6(a)–(b): in a 3-element CPP with
`c = (1, 10, 2)`, `D = {{0}, {1}}`, and `E = {1, 2} ∈ LTS_𝒫` (where `D_+(1) ≠ ∅` and
`D_+(2) = ∅`), we have finite `l̄'_𝒫(E) = 9 > 2 = min(l'_𝒫(1), l'_𝒫(2))`. -/
theorem lrv_comp2_product_counterexample_two_elem :
    ∃ (P : CMP (Fin 3)) (E : Finset (Fin 3)),
      P.objType = .product ∧ E.Nonempty ∧ E ∈ P.lts ∧
      P.newRevSetLowerTol E = 9 ∧ E.inf P.newSingleLowerTol = 2 ∧
      ¬ (P.newRevSetLowerTol E ≤ E.inf P.newSingleLowerTol) := by
  let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 10 | 2 => 2
  let P : CMP (Fin 3) := {
    feasible := {{0}, {1}}
    feasible_nonempty := ⟨{0}, by simp⟩
    mem_nonempty := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> exact Finset.singleton_nonempty _
    cost := c
    objType := .product
    cost_pos_of_product := by
      intro _ i
      fin_cases i <;> norm_num [c]
  }
  have hval0 : P.objVal {0} = 1 := by
    rw [P.objVal_product rfl]; simp [P, c]
  have hval1 : P.objVal {1} = 10 := by
    rw [P.objVal_product rfl]; simp [P, c]
  have hopt : P.optVal = 1 := by
    refine le_antisymm (hval0 ▸ P.optVal_le (by simp [P])) ?_
    rw [P.le_optVal_iff]
    intro S hS
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · rw [hval0]
    · rw [hval1]; norm_num
  have hS0_opt : P.IsOptimal {0} := P.isOptimal_iff.2 ⟨by simp [P], hval0.trans hopt.symm⟩
  have hDplus1 : P.Dplus 1 = {{1}} := by
    ext S
    simp only [CMP.mem_Dplus_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hS, h1⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · simp at h1
      · rfl
    · rintro rfl
      exact ⟨by simp [P], by simp⟩
  have hDplus2 : P.Dplus 2 = ∅ := by
    ext S
    simp only [CMP.mem_Dplus_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hS
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> decide
  have htol1 : P.newSingleLowerTol 1 = 9 := by
    have hmain := (P.thm_lt_newdef_c rfl ⟨{1}, by rw [hDplus1]; rfl⟩).1
    have hset : P.setCost (P.Dplus 1) = ((10 : ℝ) : EReal) := by
      rw [hDplus1]
      refine le_antisymm ?_ ?_
      · have hle := P.setCost_le (show ({1} : Finset (Fin 3)) ∈ ({({1} : Finset (Fin 3))} : Set _)
          from rfl)
        rwa [hval1] at hle
      · rw [P.le_setCost_iff]
        intro S hS
        rw [Set.mem_singleton_iff.1 hS, hval1]
    rw [hset, hopt] at hmain
    have hc1 : P.cost 1 = 10 := rfl
    rw [hc1, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul] at hmain
    have hrhs : (((((10 : ℝ) - 1) / 10) * 10 : ℝ) : EReal) = ((9 : ℝ≥0∞) : EReal) := by
      have h9 : (((10 : ℝ) - 1) / 10) * 10 = 9 := by norm_num
      rw [h9]
      norm_cast
    rw [hrhs] at hmain
    exact EReal.coe_ennreal_injective hmain
  have htol2 : P.newSingleLowerTol 2 = 2 := by
    rw [P.thm_lt_newdef_c_empty rfl hDplus2]
    norm_num [P, c]
  have hrev1 : P.newRevSetLowerTol {1} = 9 := by
    rw [P.newRevSetLowerTol_singleton_of_lt_or_top 1
      (Or.inl (P.thm_lt_newdef_c rfl ⟨{1}, by rw [hDplus1]; rfl⟩).2), htol1]
  have hrev2 : P.newRevSetLowerTol {2} = ⊤ := by
    rw [eq_top_iff]
    refine P.le_newRevSetLowerTol (fun v hv hlt ↦ ?_)
    exfalso
    have hopt_eq : (P.subPerturb hv).optVal = P.optVal := by
      refine le_antisymm (P.subPerturb_optVal_le hv) ?_
      rw [CMP.le_optVal_iff]
      intro S hS
      have hSP : S ∈ P.feasible := by simpa only [CMP.subPerturb_feasible] using hS
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hSP
      rcases hSP with rfl | rfl
      · rw [P.subPerturb_objVal_of_disjoint hv (by decide), hval0, hopt]
      · rw [P.subPerturb_objVal_of_disjoint hv (by decide), hval1, hopt]; norm_num
    exact ne_of_lt hlt hopt_eq
  have hrevE : P.newRevSetLowerTol {1, 2} = 9 := by
    rw [P.lrv_comp2_b_uncond (Or.inr rfl) {1, 2}]
    simp only [Finset.inf_insert, Finset.inf_singleton, hrev1, hrev2, inf_top_eq]
  have hinfE : ({1, 2} : Finset (Fin 3)).inf P.newSingleLowerTol = 2 := by
    simp only [Finset.inf_insert, Finset.inf_singleton, htol1, htol2]
    norm_num
  have hlts : ({1, 2} : Finset (Fin 3)) ∈ P.lts :=
    P.mem_lts_iff.2 ⟨{0}, hS0_opt, by decide⟩
  refine ⟨P, {1, 2}, rfl, ⟨1, by simp⟩, hlts, hrevE, hinfE, ?_⟩
  rw [hrevE, hinfE]
  norm_num

end Papers.arxiv_2402_14542
