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

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Papers.arxiv_2402_14542.BasicProperties
import Papers.arxiv_2402_14542.Examples
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extended Upper Tolerances (Section 5)

This module formalizes all results of Section 5 of Gerold Jäger and Marcel Turkensteen,
*"Extending the definition of set tolerances"* (`arXiv:2402.14542`):

- **Remark 2** (`usi_comp2`, `main.tex:757-774`): for `e ∈ ℰ \ UTE_𝒫`, `u'_𝒫(e) = ∞`, and the
  classical `[GJM06b, Theorem 4]` single upper tolerance formulas for sum, product, and bottleneck
  fail (in fact for every `e ∉ UTE_𝒫`, as well as on concrete witnesses from Examples 1, 3, and 4).
- **Theorem 1** (`urg_comp2`, `main.tex:802-821`): lower bound
  `max_{e ∈ E} u'_𝒫(e) ≤ u'_𝒫(E)`, counterexamples showing `u'_𝒫(E) ≤ ∑_{e ∈ E} u'_𝒫(e)` fails
  in general for sum (Example 2) and product (Example 3), and the reversed lower bound
  `∑_{e ∈ E} u'_𝒫(e) ≤ u'_𝒫(E)` for bottleneck problems.
- **Unnumbered Remark after Theorem 1** (`main.tex:910-921`): `u'_𝒫(E) ≤ ∑_{e ∈ E} u'_𝒫(e)` still
  holds for sum and product whenever `E ∈ UTS_𝒫` (proving `[JT18, Theorem 9(b)]` directly) or
  whenever `E` contains an element outside `UTE_𝒫` (formalizing the intended non-vacuous condition
  matching `main.tex:917-919`).
- **Theorem 2** (`urv_comp2`, `main.tex:929-948`): `ū'_𝒫(E) ≤ min_{e ∈ E} u'_𝒫(e)` in general,
  exact equality `ū'_𝒫(E) = min_{e ∈ E} u'_𝒫(e)` for sum and bottleneck (proving
  `[JT24, Theorem 3(b)]` and its extension directly), and the `k`-th root lower bound for product
  (proving `[JT24, Theorem 4]` and its extension directly).

## Main results

- `Papers.arxiv_2402_14542.CMP.usi_comp2_a`, `CMP.usi_comp2_b_forall`, `usi_comp2_b`,
  `CMP.usi_comp2_c_forall`, `usi_comp2_c`, `CMP.usi_comp2_d_forall`, `usi_comp2_d`.
- `Papers.arxiv_2402_14542.CMP.urg_comp2_a`, `urg_comp2_b_sum`, `urg_comp2_b_product`,
  `CMP.urg_comp2_c`.
- `Papers.arxiv_2402_14542.CMP.urg_comp2_b_of_mem_uts`,
  `CMP.urg_comp2_b_of_not_subset_ute`.
- `Papers.arxiv_2402_14542.CMP.urv_comp2_a`, `CMP.urv_comp2_b`, `CMP.urv_comp2_c`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2402_14542

universe u

variable {α : Type u}

/-! ### Remark 2 (`usi_comp2`, `main.tex:757-774`) -/

/-- **Remark 2(a)** (`usi_comp2`, `main.tex:761-762`): if `e ∉ UTE_𝒫`, then `u'_𝒫(e) = ∞`. -/
theorem CMP.usi_comp2_a (P : CMP α) {e : α} (he : e ∉ P.ute) :
    P.extSingleUpperTol e = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt (fun r hr ↦ ?_)
  set M : ℝ := max 0 (r.toReal + 1)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hlt : r < ENNReal.ofReal M := by
    have hfin : r ≠ ⊤ := ne_top_of_lt hr
    rw [← ENNReal.ofReal_toReal hfin]
    have hpos : 0 < M := lt_of_lt_of_le (by linarith [ENNReal.toReal_nonneg (a := r)])
      (le_max_right _ _)
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  refine lt_of_lt_of_le hlt (P.le_extSingleUpperTol hM0 (fun S hS ↦ ?_))
  have heS : e ∉ S := fun hmem ↦ he (P.mem_ute_iff.2 ⟨S, hS, hmem⟩)
  rw [CMP.isOptimal_iff_forall_le]
  refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
  have hTP : T ∈ P.feasible := by simpa only [CMP.addSingle_feasible] using hT
  rw [P.addSingle_objVal_of_not_mem hM0 heS]
  exact le_trans (hS.objVal_eq ▸ P.optVal_le hTP) (P.objVal_le_addSingle e hM0 T)

/-- If `e ∉ UTE_𝒫`, then every optimal solution lies in `D_-(e)`, so `f_c(D_-(e)) = f_c(𝒫)`. -/
lemma CMP.setCost_Dminus_eq_optVal_of_not_mem_ute (P : CMP α) {e : α} (he : e ∉ P.ute) :
    P.setCost (P.Dminus e) = (P.optVal : EReal) := by
  obtain ⟨S, hS⟩ := P.exists_optimal
  have heS : e ∉ S := fun hmem ↦ he (P.mem_ute_iff.2 ⟨S, hS, hmem⟩)
  refine le_antisymm ?_ (P.optVal_le_setCost (P.Dminus_subset e))
  have hmem : S ∈ P.Dminus e := P.mem_Dminus_iff.2 ⟨hS.mem, heS⟩
  calc P.setCost (P.Dminus e)
      ≤ (P.objVal S : EReal) := P.setCost_le hmem
    _ = (P.optVal : EReal) := by rw [hS.objVal_eq]

/-- **Remark 2(b)** (`usi_comp2`, `main.tex:763-765`, universal form): for every CMP
and every `e ∉ UTE_𝒫`, the classical sum formula `f_c(D_-(e)) - f_c(𝒫)` fails to equal
`u'_𝒫(e)`. -/
theorem CMP.usi_comp2_b_forall (P : CMP α) {e : α} (he : e ∉ P.ute) :
    (P.extSingleUpperTol e : EReal) ≠ P.setCost (P.Dminus e) - (P.optVal : EReal) := by
  rw [P.usi_comp2_a he, P.setCost_Dminus_eq_optVal_of_not_mem_ute he, EReal.coe_ennreal_top,
    ← EReal.coe_sub]
  exact EReal.top_ne_coe _

/-- **Remark 2(b)** (`usi_comp2`, `main.tex:763-765`, existential witness): the sum upper
tolerance formula `u'_𝒫(e) = f_c(D_-(e)) - f_c(𝒫)` does not hold in general for `e ∉ UTE_𝒫`. -/
theorem usi_comp2_b :
    ∃ (P : CMP (Fin 4)) (e : Fin 4), P.objType = .sum ∧ e ∉ P.ute ∧
      (P.extSingleUpperTol e : EReal) ≠ P.setCost (P.Dminus e) - (P.optVal : EReal) :=
  ⟨examp0, 2, examp0_objType, examp0_y_not_mem_ute, examp0.usi_comp2_b_forall examp0_y_not_mem_ute⟩

/-- **Remark 2(c)** (`usi_comp2`, `main.tex:766-769`, universal form): for every CMP
and every `e ∉ UTE_𝒫`, the classical product formula `((f_c(D_-(e)) - f_c(𝒫)) / f_c(𝒫)) * c(e)`
fails to equal `u'_𝒫(e)`. -/
theorem CMP.usi_comp2_c_forall (P : CMP α) {e : α} (he : e ∉ P.ute) :
    (P.extSingleUpperTol e : EReal) ≠
      ((P.setCost (P.Dminus e) - (P.optVal : EReal)) / (P.optVal : EReal)) *
        (P.cost e : EReal) := by
  rw [P.usi_comp2_a he, P.setCost_Dminus_eq_optVal_of_not_mem_ute he, EReal.coe_ennreal_top,
    ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_mul]
  exact EReal.top_ne_coe _

/-- **Remark 2(c)** (`usi_comp2`, `main.tex:766-769`, existential witness): the product upper
tolerance formula does not hold in general for `e ∉ UTE_𝒫`. -/
theorem usi_comp2_c :
    ∃ (P : CMP (Fin 5)) (e : Fin 5), P.objType = .product ∧ e ∉ P.ute ∧
      (P.extSingleUpperTol e : EReal) ≠
        ((P.setCost (P.Dminus e) - (P.optVal : EReal)) / (P.optVal : EReal)) *
          (P.cost e : EReal) :=
  ⟨examp2, 4, examp2_objType, examp2_z_not_mem_ute, examp2.usi_comp2_c_forall examp2_z_not_mem_ute⟩

/-- **Remark 2(d)** (`usi_comp2`, `main.tex:770-772`, universal form): for every CMP
and every `e ∉ UTE_𝒫`, the classical bottleneck formula `f_c(D_-(e)) - c(e)` fails to equal
`u'_𝒫(e)`. -/
theorem CMP.usi_comp2_d_forall (P : CMP α) {e : α} (he : e ∉ P.ute) :
    (P.extSingleUpperTol e : EReal) ≠ P.setCost (P.Dminus e) - (P.cost e : EReal) := by
  rw [P.usi_comp2_a he, P.setCost_Dminus_eq_optVal_of_not_mem_ute he, EReal.coe_ennreal_top,
    ← EReal.coe_sub]
  exact EReal.top_ne_coe _

/-- **Remark 2(d)** (`usi_comp2`, `main.tex:770-772`, existential witness): the bottleneck upper
tolerance formula `u'_𝒫(e) = f_c(D_-(e)) - c(e)` does not hold in general for `e ∉ UTE_𝒫`. -/
theorem usi_comp2_d :
    ∃ (P : CMP (Fin 4)) (e : Fin 4), P.objType = .bottleneck ∧ e ∉ P.ute ∧
      (P.extSingleUpperTol e : EReal) ≠ P.setCost (P.Dminus e) - (P.cost e : EReal) :=
  ⟨examp3, 3, examp3_objType, examp3_z_not_mem_ute, examp3.usi_comp2_d_forall examp3_z_not_mem_ute⟩

/-! ### Theorem 1 (`urg_comp2`, `main.tex:802-821`) -/

/-- **Theorem 1(a)** (`urg_comp2`, `main.tex:808-809`): for any CMP instance `P` and any
`E : Finset α`, `max_{e ∈ E} u'_𝒫(e) ≤ u'_𝒫(E)`. -/
theorem CMP.urg_comp2_a (P : CMP α) (E : Finset α) :
    E.sup P.extSingleUpperTol ≤ P.extRegSetUpperTol E := by
  refine Finset.sup_le (fun e he ↦ ?_)
  rw [← P.extRegSetUpperTol_singleton e]
  exact P.rem_newdef_a (Finset.singleton_subset_iff.2 he)

/-- **Theorem 1(b)(A)** (`urg_comp2`, `main.tex:810-814, 830-839`): for sum-type CMPs,
`u'_𝒫(E) ≤ ∑_{e ∈ E} u'_𝒫(e)` does not hold in general (witnessed by Example 2 with `E = {v, w}`,
where `u'(E) = 2 > 0 = u'(v) + u'(w)`). -/
theorem urg_comp2_b_sum :
    ∃ (P : CMP (Fin 5)) (E : Finset (Fin 5)), P.objType = .sum ∧
      ¬ (P.extRegSetUpperTol E ≤ ∑ e ∈ E, P.extSingleUpperTol e) := by
  refine ⟨examp1, {0, 1}, examp1_objType, ?_⟩
  rw [examp1_extRegSetUpperTol_vw, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    examp1_extSingleUpperTol_v, examp1_extSingleUpperTol_w, add_zero]
  norm_num

/-- **Theorem 1(b)(B)** (`urg_comp2`, `main.tex:810-814, 840-850`): for product-type CMPs,
`u'_𝒫(E) ≤ ∑_{e ∈ E} u'_𝒫(e)` does not hold in general (witnessed by Example 3 with `E = {v, w}`,
where `u'(E) = 5 > 0 = u'(v) + u'(w)`). -/
theorem urg_comp2_b_product :
    ∃ (P : CMP (Fin 5)) (E : Finset (Fin 5)), P.objType = .product ∧
      ¬ (P.extRegSetUpperTol E ≤ ∑ e ∈ E, P.extSingleUpperTol e) := by
  refine ⟨examp2, {0, 1}, examp2_objType, ?_⟩
  rw [examp2_extRegSetUpperTol_vw, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    examp2_extSingleUpperTol_v, examp2_extSingleUpperTol_w, add_zero]
  norm_num

/-- **Theorem 1(c)** (`urg_comp2`, `main.tex:815-819`): if `P` is a bottleneck-type CMP, then
`∑_{e ∈ E} u'_𝒫(e) ≤ u'_𝒫(E)` for every `E : Finset α`. -/
theorem CMP.urg_comp2_c (P : CMP α) (hb : P.objType = .bottleneck) (E : Finset α) :
    ∑ e ∈ E, P.extSingleUpperTol e ≤ P.extRegSetUpperTol E := by
  classical
  by_cases htop : ∃ e ∈ E, P.extSingleUpperTol e = ⊤
  · obtain ⟨e, heE, het⟩ := htop
    have hE_top : P.extRegSetUpperTol E = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ℝ≥0∞) = P.extSingleUpperTol e := het.symm
        _ ≤ E.sup P.extSingleUpperTol := Finset.le_sup heE
        _ ≤ P.extRegSetUpperTol E := P.urg_comp2_a E
    rw [hE_top]
    exact le_top
  · push Not at htop
    let v : α → ℝ := fun e ↦ if e ∈ E then (P.extSingleUpperTol e).toReal else 0
    have hv : IsUpperPerturb E v :=
      IsUpperPerturb.mk' (fun e he ↦ by simp [v, he])
        (fun e he ↦ by simp [v, he, ENNReal.toReal_nonneg])
    have hsum_eq : ENNReal.ofReal (∑ e ∈ E, v e) = ∑ e ∈ E, P.extSingleUpperTol e := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun e he ↦ hv.nonneg_of_mem he)]
      refine Finset.sum_congr rfl (fun e he ↦ ?_)
      simp only [v, he, ite_true]
      exact ENNReal.ofReal_toReal (htop e he)
    rw [← hsum_eq]
    refine P.le_extRegSetUpperTol hv (fun S hS ↦ ?_)
    rw [CMP.isOptimal_iff_forall_le]
    refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
    have hTP : T ∈ P.feasible := by simpa only [CMP.addPerturb_feasible] using hT
    by_cases hdisj : Disjoint E S
    · rw [P.addPerturb_objVal_of_disjoint hv hdisj]
      exact le_trans (hS.objVal_eq ▸ P.optVal_le hTP) (P.objVal_le_addPerturb hv T)
    · have hinter : (E ∩ S).Nonempty := Finset.not_disjoint_iff_nonempty_inter.1 hdisj
      obtain ⟨t, htInt, hmax⟩ := Finset.exists_mem_eq_sup' hinter (fun e ↦ P.cost e + v e)
      have htE : t ∈ E := (Finset.mem_inter.1 htInt).1
      have htS : t ∈ S := (Finset.mem_inter.1 htInt).2
      have hvt : v t = (P.extSingleUpperTol t).toReal := by simp [v, htE]
      have ht_nonneg : 0 ≤ (P.extSingleUpperTol t).toReal := ENNReal.toReal_nonneg
      have hS_le : (P.addPerturb hv).objVal S ≤ (P.addSingle t ht_nonneg).objVal S := by
        have hSne : S.Nonempty := P.mem_nonempty S hS.mem
        rw [CMP.objVal_bottleneck _ (by simp [hb]) hSne]
        refine Finset.sup'_le hSne _ (fun a ha ↦ ?_)
        simp only [CMP.addPerturb_cost]
        by_cases haE : a ∈ E
        · have haInt : a ∈ E ∩ S := Finset.mem_inter.2 ⟨haE, ha⟩
          have h1 : P.cost a + v a ≤ P.cost t + v t := by
            rw [← hmax]
            exact Finset.le_sup' (fun e ↦ P.cost e + v e) haInt
          rw [hvt] at h1
          rw [P.addSingle_objVal_bottleneck_of_mem hb ht_nonneg htS]
          exact le_max_of_le_right h1
        · rw [hv.eq_zero_of_not_mem haE, add_zero]
          have h1 : P.cost a ≤ P.objVal S := by
            rw [P.objVal_bottleneck hb hSne]
            exact Finset.le_sup' P.cost ha
          exact le_trans h1 (P.objVal_le_addSingle t ht_nonneg S)
      have hT_le : (P.addSingle t ht_nonneg).objVal T ≤ (P.addPerturb hv).objVal T := by
        rw [P.addSingle_eq_addPerturb]
        refine P.addPerturb_objVal_mono _ hv (fun x ↦ ?_) T
        by_cases hxt : x = t
        · subst hxt; rw [singlePerturb_self, hvt]
        · rw [singlePerturb_ne hxt]; exact isUpperPerturb_nonneg hv x
      have hopt_t := (CMP.isOptimal_iff_forall_le _ |>.1
        (P.extSingleUpperTol_attained (htop t htE) S hS)).2 T
        (by simpa only [CMP.addSingle_feasible] using hTP)
      exact le_trans hS_le (le_trans hopt_t hT_le)

/-! ### Unnumbered Remark after Theorem 1 (`main.tex:910-921`) -/

/-- **Unnumbered Remark after Theorem 1, Part 1** (`main.tex:911, 917`; proving
`[JT18, Theorem 9(b)]` directly): if `P` is of type sum or product and `E ∈ UTS_𝒫`, then
`u'_𝒫(E) ≤ ∑_{e ∈ E} u'_𝒫(e)`. -/
theorem CMP.urg_comp2_b_of_mem_uts (P : CMP α)
    (htype : P.objType = .sum ∨ P.objType = .product) {E : Finset α} (hE : E ∈ P.uts) :
    P.extRegSetUpperTol E ≤ ∑ e ∈ E, P.extSingleUpperTol e := by
  classical
  obtain ⟨S₀, hS₀, hsub⟩ := P.mem_uts_iff.1 hE
  refine P.extRegSetUpperTol_le (fun v hv hopt ↦ ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun e he ↦ hv.nonneg_of_mem he)]
  refine Finset.sum_le_sum (fun e heE ↦ ?_)
  have heS₀ : e ∈ S₀ := hsub heE
  have hve : 0 ≤ v e := hv.nonneg_of_mem heE
  refine P.le_extSingleUpperTol hve (fun S hS ↦ ?_)
  rw [P.addSingle_eq_addPerturb]
  refine P.isOptimal_addPerturb_of_subset _ hS₀ (Finset.singleton_subset_iff.2 heS₀) ?_ hS
  rw [← P.addSingle_eq_addPerturb e hve, CMP.isOptimal_iff_forall_le]
  refine ⟨by simp [hS₀.mem], fun T hT ↦ ?_⟩
  have hTP : T ∈ P.feasible := by simpa only [CMP.addSingle_feasible] using hT
  by_cases heT : e ∈ T
  · exact P.addSingle_objVal_le_of_mem_mem hve heS₀ heT (hS₀.objVal_eq ▸ P.optVal_le hTP)
  · rw [P.addSingle_objVal_of_not_mem hve heT]
    have hopt₀ := (CMP.isOptimal_iff_forall_le _ |>.1 (hopt S₀ hS₀)).2 T
      (by simpa only [CMP.addPerturb_feasible] using hTP)
    have hTE_sub : T ∩ E ⊆ S₀.erase e := by
      intro x hx
      rw [Finset.mem_inter] at hx
      refine Finset.mem_erase.2 ⟨?_, hsub hx.2⟩
      intro hxe
      exact heT (hxe ▸ hx.1)
    rcases htype with hsum | hprod
    · rw [P.addSingle_objVal_sum_of_mem hsum hve heS₀]
      rw [P.addPerturb_objVal_sum hsum hv S₀, P.addPerturb_objVal_sum hsum hv T] at hopt₀
      rw [← Finset.add_sum_erase _ _ heS₀] at hopt₀
      have hT_sum : ∑ x ∈ T, v x ≤ ∑ x ∈ S₀.erase e, v x := by
        calc ∑ x ∈ T, v x
            = ∑ x ∈ T ∩ E, v x := by
              symm
              exact Finset.sum_subset Finset.inter_subset_left (fun x hxT hxInt ↦
                hv.eq_zero_of_not_mem (fun hxE ↦ hxInt (Finset.mem_inter.2 ⟨hxT, hxE⟩)))
          _ ≤ ∑ x ∈ S₀.erase e, v x :=
              Finset.sum_le_sum_of_subset_of_nonneg hTE_sub
                (fun x _ _ ↦ isUpperPerturb_nonneg hv x)
      linarith
    · rw [P.addSingle_objVal_product_of_mem hprod hve heS₀]
      rw [P.addPerturb_objVal_product hprod hv S₀,
        P.addPerturb_objVal_product hprod hv T] at hopt₀
      let r : α → ℝ := fun x ↦ (P.cost x + v x) / P.cost x
      have hr_ge : ∀ x, 1 ≤ r x := fun x ↦ by
        have hc : 0 < P.cost x := P.cost_pos_of_product hprod x
        rw [one_le_div hc]
        linarith [isUpperPerturb_nonneg hv x]
      have hr_pos : ∀ x, 0 < r x := fun x ↦ lt_of_lt_of_le zero_lt_one (hr_ge x)
      have hprod_S₀ : ∏ x ∈ S₀, r x = r e * ∏ x ∈ S₀.erase e, r x :=
        (Finset.mul_prod_erase S₀ r heS₀).symm
      have hprod_T : ∏ x ∈ T, r x ≤ ∏ x ∈ S₀.erase e, r x := by
        calc ∏ x ∈ T, r x
            = ∏ x ∈ T ∩ E, r x := by
              symm
              refine Finset.prod_subset Finset.inter_subset_left (fun x hxT hxInt ↦ ?_)
              have hxE : x ∉ E := fun hE' ↦ hxInt (Finset.mem_inter.2 ⟨hxT, hE'⟩)
              have hcx : P.cost x ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod x)
              simp only [r, hv.eq_zero_of_not_mem hxE, add_zero, div_self hcx]
          _ ≤ ∏ x ∈ S₀.erase e, r x :=
              Finset.prod_le_prod_of_subset_of_one_le₀ hTE_sub
                (fun x _ ↦ le_of_lt (hr_pos x)) (fun x _ _ ↦ hr_ge x)
      have hrest_pos : 0 < ∏ x ∈ S₀.erase e, r x := Finset.prod_pos (fun x _ ↦ hr_pos x)
      have hTpos : 0 ≤ P.objVal T := le_of_lt (P.objVal_pos_of_product hprod T)
      have hstep : P.objVal S₀ * r e * ∏ x ∈ S₀.erase e, r x ≤
          P.objVal T * ∏ x ∈ S₀.erase e, r x := by
        calc P.objVal S₀ * r e * ∏ x ∈ S₀.erase e, r x
            = P.objVal S₀ * ∏ x ∈ S₀, r x := by rw [hprod_S₀]; ring
          _ ≤ P.objVal T * ∏ x ∈ T, r x := hopt₀
          _ ≤ P.objVal T * ∏ x ∈ S₀.erase e, r x := mul_le_mul_of_nonneg_left hprod_T hTpos
      exact le_of_mul_le_mul_right hstep hrest_pos

/-- **Unnumbered Remark after Theorem 1, Part 2** (`main.tex:911-919`, formalizing the intended
non-vacuous condition `∃ e ∈ E, e ∉ UTE_𝒫` matching the proof at `main.tex:917-919` rather than
the typographical `E ⊆ UTE_𝒫` at `main.tex:912`): if `E` contains an element outside `UTE_𝒫`,
then `u'_𝒫(E) = ∞ = ∑_{e ∈ E} u'_𝒫(e)`, so `u'_𝒫(E) ≤ ∑_{e ∈ E} u'_𝒫(e)`. -/
theorem CMP.urg_comp2_b_of_not_subset_ute (P : CMP α) {E : Finset α}
    (hex : ∃ e ∈ E, e ∉ P.ute) :
    P.extRegSetUpperTol E = ⊤ ∧ P.extRegSetUpperTol E ≤ ∑ e ∈ E, P.extSingleUpperTol e := by
  obtain ⟨e, heE, heUte⟩ := hex
  have htop : P.extSingleUpperTol e = ⊤ := P.usi_comp2_a heUte
  have hEtop : P.extRegSetUpperTol E = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞) = P.extSingleUpperTol e := htop.symm
      _ ≤ E.sup P.extSingleUpperTol := Finset.le_sup heE
      _ ≤ P.extRegSetUpperTol E := P.urg_comp2_a E
  refine ⟨hEtop, ?_⟩
  have hsum_top : ∑ x ∈ E, P.extSingleUpperTol x = ⊤ :=
    ENNReal.sum_eq_top.2 ⟨e, heE, htop⟩
  rw [hEtop, hsum_top]

/-! ### Theorem 2 (`urv_comp2`, `main.tex:929-948`) -/

/-- **Theorem 2(a)** (`urv_comp2`, `main.tex:935-936`): for any CMP instance `P` and any
`E : Finset α`, `ū'_𝒫(E) ≤ min_{e ∈ E} u'_𝒫(e)`. -/
theorem CMP.urv_comp2_a (P : CMP α) (E : Finset α) :
    P.extRevSetUpperTol E ≤ E.inf P.extSingleUpperTol := by
  refine Finset.le_inf (fun e he ↦ ?_)
  rw [← P.extRevSetUpperTol_singleton e]
  exact P.rem_newdef_b (Finset.singleton_subset_iff.2 he)

/-- **Theorem 2(b)** (`urv_comp2`, `main.tex:937-940`; proving `[JT24, Theorem 3(b)]` and its
extension directly): if `P` is of type sum or bottleneck, then
`ū'_𝒫(E) = min_{e ∈ E} u'_𝒫(e)` for every `E : Finset α`. -/
theorem CMP.urv_comp2_b (P : CMP α)
    (htype : P.objType = .sum ∨ P.objType = .bottleneck) (E : Finset α) :
    P.extRevSetUpperTol E = E.inf P.extSingleUpperTol := by
  classical
  refine le_antisymm (P.urv_comp2_a E) ?_
  refine P.le_extRevSetUpperTol (fun v hv ⟨S, hS, hnot⟩ ↦ ?_)
  have hexT : ∃ T ∈ P.feasible, (P.addPerturb hv).objVal T < (P.addPerturb hv).objVal S := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [CMP.isOptimal_iff_forall_le]
    refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
    exact hall T (by simpa only [CMP.addPerturb_feasible] using hT)
  obtain ⟨T, hT, hlt⟩ := hexT
  rcases htype with hsum | hb
  · rw [P.addPerturb_objVal_sum hsum hv T, P.addPerturb_objVal_sum hsum hv S] at hlt
    have hdiff_nonneg : 0 ≤ P.objVal T - P.objVal S := by
      linarith [hS.objVal_eq ▸ P.optVal_le hT]
    have hS_split : ∑ x ∈ S, v x = ∑ x ∈ S \ T, v x + ∑ x ∈ S ∩ T, v x := by
      rw [← Finset.sdiff_inter_self_left S T]
      exact (Finset.sum_sdiff Finset.inter_subset_left).symm
    have hT_split : ∑ x ∈ T, v x = ∑ x ∈ T \ S, v x + ∑ x ∈ T ∩ S, v x := by
      rw [← Finset.sdiff_inter_self_left T S]
      exact (Finset.sum_sdiff Finset.inter_subset_left).symm
    have hinter_eq : ∑ x ∈ S ∩ T, v x = ∑ x ∈ T ∩ S, v x := by rw [Finset.inter_comm]
    have hTS_nonneg : 0 ≤ ∑ x ∈ T \ S, v x :=
      Finset.sum_nonneg (fun x _ ↦ isUpperPerturb_nonneg hv x)
    have hdiff_lt : P.objVal T - P.objVal S < ∑ x ∈ S \ T, v x := by linarith
    have hST_eq : ∑ x ∈ S \ T, v x = ∑ x ∈ (E ∩ S) \ T, v x := by
      symm
      refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hxST hxEST ↦ ?_)
      · simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.2, hx.2⟩
      · refine hv.eq_zero_of_not_mem (fun hxE ↦ hxEST ?_)
        simp only [Finset.mem_sdiff, Finset.mem_inter] at hxST ⊢
        exact ⟨⟨hxE, hxST.1⟩, hxST.2⟩
    rw [hST_eq] at hdiff_lt
    have hEST_ne : ((E ∩ S) \ T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hdiff_lt
      linarith
    obtain ⟨e₀, he₀⟩ := hEST_ne
    simp only [Finset.mem_sdiff, Finset.mem_inter] at he₀
    have he₀E : e₀ ∈ E := he₀.1.1
    have he₀S : e₀ ∈ S := he₀.1.2
    have he₀T : e₀ ∉ T := he₀.2
    have htol_le : P.extSingleUpperTol e₀ ≤ ENNReal.ofReal (P.objVal T - P.objVal S) := by
      refine P.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
      have hle := (CMP.isOptimal_iff_forall_le _ |>.1 (hopt S hS)).2 T
        (by simpa only [CMP.addSingle_feasible] using hT)
      rw [P.addSingle_objVal_sum_of_mem hsum ha he₀S,
        P.addSingle_objVal_of_not_mem ha he₀T] at hle
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hsum_le : ∑ x ∈ (E ∩ S) \ T, v x ≤ ∑ x ∈ E, v x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
        (fun x _ _ ↦ isUpperPerturb_nonneg hv x)
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hx
      exact hx.1.1
    calc E.inf P.extSingleUpperTol
        ≤ P.extSingleUpperTol e₀ := Finset.inf_le he₀E
      _ ≤ ENNReal.ofReal (P.objVal T - P.objVal S) := htol_le
      _ ≤ ENNReal.ofReal (∑ x ∈ E, v x) := ENNReal.ofReal_le_ofReal (by linarith)
  · have hSne : S.Nonempty := P.mem_nonempty S hS.mem
    have hTne : T.Nonempty := P.mem_nonempty T hT
    rw [CMP.objVal_bottleneck _ (by simp [hb]) hSne] at hlt
    obtain ⟨e₀, he₀S, hmax⟩ := Finset.exists_mem_eq_sup' hSne (P.addPerturb hv).cost
    rw [hmax, CMP.addPerturb_cost] at hlt
    have he₀E : e₀ ∈ E := by
      by_contra hnotE
      rw [hv.eq_zero_of_not_mem hnotE, add_zero] at hlt
      have h1 : P.cost e₀ ≤ P.objVal S := by
        rw [P.objVal_bottleneck hb hSne]
        exact Finset.le_sup' P.cost he₀S
      have h2 : P.objVal S ≤ (P.addPerturb hv).objVal T :=
        le_trans (hS.objVal_eq ▸ P.optVal_le hT) (P.objVal_le_addPerturb hv T)
      linarith
    have he₀T : e₀ ∉ T := by
      intro hmemT
      have h1 : P.cost e₀ + v e₀ ≤ (P.addPerturb hv).objVal T := by
        rw [CMP.objVal_bottleneck _ (by simp [hb]) hTne]
        have h2 := Finset.le_sup' (P.addPerturb hv).cost hmemT
        rwa [CMP.addPerturb_cost] at h2
      linarith
    have hve₀ : 0 ≤ v e₀ := hv.nonneg_of_mem he₀E
    have hnot_e₀ : ¬ (P.addSingle e₀ hve₀).IsOptimal S := by
      intro hopt_e₀
      have hle := (CMP.isOptimal_iff_forall_le _ |>.1 hopt_e₀).2 T
        (by simpa only [CMP.addSingle_feasible] using hT)
      rw [P.addSingle_objVal_bottleneck_of_mem hb hve₀ he₀S,
        P.addSingle_objVal_of_not_mem hve₀ he₀T] at hle
      have h1 : P.cost e₀ + v e₀ ≤ P.objVal T := le_trans (le_max_right _ _) hle
      have h2 : P.objVal T ≤ (P.addPerturb hv).objVal T := P.objVal_le_addPerturb hv T
      linarith
    have htol_le : P.extSingleUpperTol e₀ ≤ ENNReal.ofReal (v e₀) := by
      rw [← P.extRevSetUpperTol_singleton e₀]
      have hsum : ∑ x ∈ ({e₀} : Finset α), singlePerturb e₀ (v e₀) x = v e₀ := by simp
      rw [← hsum]
      refine P.extRevSetUpperTol_le (isUpperPerturb_singlePerturb e₀ hve₀) ?_
      exact ⟨S, hS, by rwa [← P.addSingle_eq_addPerturb e₀ hve₀]⟩
    have hv_le_sum : v e₀ ≤ ∑ x ∈ E, v x :=
      Finset.single_le_sum (fun x hx ↦ hv.nonneg_of_mem hx) he₀E
    calc E.inf P.extSingleUpperTol
        ≤ P.extSingleUpperTol e₀ := Finset.inf_le he₀E
      _ ≤ ENNReal.ofReal (v e₀) := htol_le
      _ ≤ ENNReal.ofReal (∑ x ∈ E, v x) := ENNReal.ofReal_le_ofReal hv_le_sum

/-- **Theorem 2(c)** (`urv_comp2`, `main.tex:941-946`; proving `[JT24, Theorem 4]` and its
extension directly): if `P` is a product-type CMP and `E : Finset α` is nonempty of cardinality
`k = E.card`, then
`((min_{e ∈ E} (u'_𝒫(e) / c(e)) + 1) ^ (1 / k) - 1) * min_{e ∈ E} c(e) ≤ ū'_𝒫(E)`. -/
theorem CMP.urv_comp2_c (P : CMP α) (hprod : P.objType = .product) {E : Finset α}
    (hE : E.Nonempty) :
    (((E.inf (fun e ↦ P.extSingleUpperTol e / ENNReal.ofReal (P.cost e)) + 1) ^
      (1 / (E.card : ℝ)) - 1) *
      ENNReal.ofReal (E.inf' hE P.cost)) ≤ P.extRevSetUpperTol E := by
  classical
  refine P.le_extRevSetUpperTol (fun v hv ⟨S, hS, hnot⟩ ↦ ?_)
  have hexT : ∃ T ∈ P.feasible, (P.addPerturb hv).objVal T < (P.addPerturb hv).objVal S := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [CMP.isOptimal_iff_forall_le]
    refine ⟨by simp [hS.mem], fun T hT ↦ ?_⟩
    exact hall T (by simpa only [CMP.addPerturb_feasible] using hT)
  obtain ⟨T, hT, hlt⟩ := hexT
  rw [P.addPerturb_objVal_product hprod hv T, P.addPerturb_objVal_product hprod hv S] at hlt
  let r : α → ℝ := fun x ↦ (P.cost x + v x) / P.cost x
  have hr_ge : ∀ x, 1 ≤ r x := fun x ↦ by
    have hc : 0 < P.cost x := P.cost_pos_of_product hprod x
    rw [one_le_div hc]
    linarith [isUpperPerturb_nonneg hv x]
  have hr_pos : ∀ x, 0 < r x := fun x ↦ lt_of_lt_of_le zero_lt_one (hr_ge x)
  have hS_pos : 0 < P.objVal S := P.objVal_pos_of_product hprod S
  have hT_pos : 0 < P.objVal T := P.objVal_pos_of_product hprod T
  have hST_le : P.objVal S ≤ P.objVal T := hS.objVal_eq ▸ P.optVal_le hT
  have hprod_S_eq : ∏ x ∈ S, r x = ∏ x ∈ E ∩ S, r x := by
    symm
    refine Finset.prod_subset Finset.inter_subset_right (fun x hxS hxInt ↦ ?_)
    have hxE : x ∉ E := fun hE' ↦ hxInt (Finset.mem_inter.2 ⟨hE', hxS⟩)
    have hcx : P.cost x ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod x)
    simp only [r, hv.eq_zero_of_not_mem hxE, add_zero, div_self hcx]
  have hprod_T_eq : ∏ x ∈ T, r x = ∏ x ∈ E ∩ T, r x := by
    symm
    refine Finset.prod_subset Finset.inter_subset_right (fun x hxT hxInt ↦ ?_)
    have hxE : x ∉ E := fun hE' ↦ hxInt (Finset.mem_inter.2 ⟨hE', hxT⟩)
    have hcx : P.cost x ≠ 0 := ne_of_gt (P.cost_pos_of_product hprod x)
    simp only [r, hv.eq_zero_of_not_mem hxE, add_zero, div_self hcx]
  have hEST_ne : ((E ∩ S) \ T).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : E ∩ S ⊆ E ∩ T := by
      intro x hx
      have hxT : x ∈ T := by
        by_contra hnotT
        have hmem : x ∈ (E ∩ S) \ T := Finset.mem_sdiff.2 ⟨hx, hnotT⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hxT⟩
    have hple : ∏ x ∈ S, r x ≤ ∏ x ∈ T, r x := by
      rw [hprod_S_eq, hprod_T_eq]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun x _ ↦ le_of_lt (hr_pos x)) (fun x _ _ ↦ hr_ge x)
    have hle : P.objVal S * ∏ x ∈ S, r x ≤ P.objVal T * ∏ x ∈ T, r x :=
      mul_le_mul hST_le hple (Finset.prod_nonneg (fun x _ ↦ le_of_lt (hr_pos x)))
        (le_of_lt hT_pos)
    exact not_lt_of_ge hle hlt
  obtain ⟨e₀, he₀⟩ := hEST_ne
  simp only [Finset.mem_sdiff, Finset.mem_inter] at he₀
  have he₀E : e₀ ∈ E := he₀.1.1
  have he₀S : e₀ ∈ S := he₀.1.2
  have he₀T : e₀ ∉ T := he₀.2
  -- Step 1: Bound `min_{e ∈ E} (u'_𝒫(e) / c(e)) + 1` by `f_c(T) / f_c(S)`.
  set R : ℝ := P.objVal T / P.objVal S
  have hR_ge_one : 1 ≤ R := (one_le_div hS_pos).2 hST_le
  have hR_nonneg : 0 ≤ R := le_trans zero_le_one hR_ge_one
  have htol_e₀ : P.extSingleUpperTol e₀ / ENNReal.ofReal (P.cost e₀) + 1 ≤ ENNReal.ofReal R := by
    have hc₀ : 0 < P.cost e₀ := P.cost_pos_of_product hprod e₀
    have hc₀_ne : ENNReal.ofReal (P.cost e₀) ≠ 0 := (ENNReal.ofReal_pos.2 hc₀).ne'
    have hR1 : ENNReal.ofReal R = ENNReal.ofReal (R - 1) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
      ring_nf
    rw [hR1]
    refine add_le_add_left ?_ 1
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc₀_ne) (Or.inl ENNReal.ofReal_ne_top)]
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine P.extSingleUpperTol_le (fun a ha hopt ↦ ?_)
    have hle := (CMP.isOptimal_iff_forall_le _ |>.1 (hopt S hS)).2 T
      (by simpa only [CMP.addSingle_feasible] using hT)
    rw [P.addSingle_objVal_product_of_mem hprod ha he₀S,
      P.addSingle_objVal_of_not_mem ha he₀T] at hle
    have ha_le : a ≤ (R - 1) * P.cost e₀ := by
      have h1 : (P.cost e₀ + a) / P.cost e₀ ≤ R := by
        rw [le_div_iff₀ hS_pos]
        linarith
      have h2 : P.cost e₀ + a ≤ R * P.cost e₀ := (div_le_iff₀ hc₀).1 h1
      linarith
    exact ENNReal.ofReal_le_ofReal ha_le
  have hinf_le_R : E.inf (fun e ↦ P.extSingleUpperTol e / ENNReal.ofReal (P.cost e)) + 1 ≤
      ENNReal.ofReal R :=
    le_trans (add_le_add_left (Finset.inf_le he₀E) 1) htol_e₀
  -- Step 2: Bound `R` by `(1 + (∑ e ∈ E, v e) / min_{e ∈ E} c(e)) ^ E.card`.
  set cmin : ℝ := E.inf' hE P.cost
  have hcmin_pos : 0 < cmin := by
    rw [Finset.lt_inf'_iff hE]
    exact fun e _ ↦ P.cost_pos_of_product hprod e
  set Ssum : ℝ := ∑ e ∈ E, v e
  have hSsum_nonneg : 0 ≤ Ssum := isUpperPerturb_sum_nonneg hv
  have hprod_T_ge_one : 1 ≤ ∏ x ∈ T, r x := by
    simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun x _ ↦ hr_ge x)
  have hR_le_pow : R ≤ (1 + Ssum / cmin) ^ E.card := by
    have hR_lt_prodS : R < ∏ x ∈ S, r x := by
      rw [div_lt_iff₀ hS_pos]
      have h1 : P.objVal T ≤ P.objVal T * ∏ x ∈ T, r x :=
        le_mul_of_one_le_right (le_of_lt hT_pos) hprod_T_ge_one
      linarith
    have hprodS_le_E : ∏ x ∈ S, r x ≤ ∏ x ∈ E, r x := by
      rw [hprod_S_eq]
      exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_left
        (fun x _ ↦ le_of_lt (hr_pos x)) (fun x _ _ ↦ hr_ge x)
    have hprodE_le : ∏ x ∈ E, r x ≤ (1 + Ssum / cmin) ^ E.card := by
      calc ∏ x ∈ E, r x
          ≤ ∏ _x ∈ E, (1 + Ssum / cmin) := by
            refine Finset.prod_le_prod₀ (fun x _ ↦ le_of_lt (hr_pos x)) (fun x hxE ↦ ?_)
            have hcx : 0 < P.cost x := P.cost_pos_of_product hprod x
            have hcmin_le : cmin ≤ P.cost x := Finset.inf'_le P.cost hxE
            have hvx_le : v x ≤ Ssum :=
              Finset.single_le_sum (fun e he ↦ hv.nonneg_of_mem he) hxE
            have hdiv : v x / P.cost x ≤ Ssum / cmin :=
              div_le_div₀ hSsum_nonneg hvx_le hcmin_pos hcmin_le
            have hr_eq : r x = 1 + v x / P.cost x := by
              simp only [r]
              field_simp [ne_of_gt hcx]
            rw [hr_eq]
            linarith
        _ = (1 + Ssum / cmin) ^ E.card := Finset.prod_const _
    exact le_of_lt (lt_of_lt_of_le hR_lt_prodS (le_trans hprodS_le_E hprodE_le))
  -- Step 3: Take the `k`-th root and transfer to `ℝ≥0∞`.
  have hk_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.2 hE.card_pos
  have hexp_nonneg : (0 : ℝ) ≤ 1 / (E.card : ℝ) := div_nonneg zero_le_one (le_of_lt hk_pos)
  have hbase_nonneg : 0 ≤ 1 + Ssum / cmin := by
    linarith [div_nonneg hSsum_nonneg (le_of_lt hcmin_pos)]
  have hroot_le : R ^ (1 / (E.card : ℝ)) ≤ 1 + Ssum / cmin := by
    calc R ^ (1 / (E.card : ℝ))
        ≤ ((1 + Ssum / cmin) ^ E.card) ^ (1 / (E.card : ℝ)) :=
          Real.rpow_le_rpow hR_nonneg hR_le_pow hexp_nonneg
      _ = ((1 + Ssum / cmin) ^ (E.card : ℝ)) ^ (1 / (E.card : ℝ)) := by rw [Real.rpow_natCast]
      _ = (1 + Ssum / cmin) ^ ((E.card : ℝ) * (1 / (E.card : ℝ))) :=
          (Real.rpow_mul hbase_nonneg _ _).symm
      _ = 1 + Ssum / cmin := by
          rw [mul_one_div_cancel (ne_of_gt hk_pos), Real.rpow_one]
  have hreal_bound : (R ^ (1 / (E.card : ℝ)) - 1) * cmin ≤ Ssum := by
    have h1 : R ^ (1 / (E.card : ℝ)) - 1 ≤ Ssum / cmin := by linarith
    exact (le_div_iff₀ hcmin_pos).1 h1
  have hroot_ge_one : 1 ≤ R ^ (1 / (E.card : ℝ)) := Real.one_le_rpow hR_ge_one hexp_nonneg
  calc (((E.inf (fun e ↦ P.extSingleUpperTol e / ENNReal.ofReal (P.cost e)) + 1) ^
        (1 / (E.card : ℝ)) - 1) * ENNReal.ofReal cmin)
      ≤ (((ENNReal.ofReal R) ^ (1 / (E.card : ℝ)) - 1) * ENNReal.ofReal cmin) := by
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        exact tsub_le_tsub_right (ENNReal.rpow_le_rpow hinf_le_R hexp_nonneg) 1
    _ = ENNReal.ofReal ((R ^ (1 / (E.card : ℝ)) - 1) * cmin) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hR_nonneg hexp_nonneg, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ zero_le_one, ← ENNReal.ofReal_mul (by linarith)]
    _ ≤ ENNReal.ofReal Ssum := ENNReal.ofReal_le_ofReal hreal_bound

end Papers.arxiv_2402_14542
