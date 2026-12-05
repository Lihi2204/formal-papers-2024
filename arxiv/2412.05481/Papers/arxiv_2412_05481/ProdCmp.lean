module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05481.ProdCmpDef

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tractable Product with Compatibility (`PROD-CMP`): Properties and Theorem 2

This module establishes the structural properties, complexity bounds, and main results for
Algorithm 2 (`alg:prodcmp`, `prodCmpCircuit`) from *"A Compositional Atlas for Algebraic Circuits"*
(`arXiv:2412.05481`, Section 3.2 & Appendix A.2.1):

- Smoothness (`prodCmpCircuit_isSmooth`), decomposability (`prodCmpCircuit_isDecomposable`),
  univariate preservation (`prodCmpCircuit_isUnivariate`), and quadratic size bounds
  (`prodCmpCircuit_numEdges_le`, `prodCmpCircuit_numEdges_le_reachable`,
  `prodCmpCircuit_numNodes_le`).
- **(5.6)** `X`-compatibility preservation (`prodCmpCircuit_isXCompatible`).
- **Theorem 2 (`thm:cmp`, `tractable_product_compatible`)**.
- **Omni-compatibility (`omni_compatible_factorized`)**.
- **Counterexample (`counterexample_thm2_literal_vars_ne`)** refuting literal `V`-compatibility
  when `V ≠ V'` at the reachable root node of `prodCmpCircuit`.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N N' : Type*} [Fintype N] [Fintype N']

/-! ## Scope and Evaluation Semantics of `prodCmpCircuit` -/

/-- Expected scope of a node in `prodCmpCircuit C C'`. -/
def prodCmpExpectedScope (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') :
    ProdCmpNode N N' → Finset ι
  | .left u => C.scope u
  | .right u' => C'.scope u'
  | .pair u u' => C.scope u ∪ C'.scope u'

/-- Expected evaluation of a node in `prodCmpCircuit C C'`. -/
def prodCmpExpectedEval (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') :
    ProdCmpNode N N' → (∀ i, Dom i) → S
  | .left u => C.eval u
  | .right u' => C'.eval u'
  | .pair u u' => prodFn (C.eval u) (C'.eval u')

private theorem foldr_union_const_nonempty {α : Type*} (l : List α) (hne : l ≠ [])
    (A : Finset ι) : (l.map fun _ ↦ A).foldr (· ∪ ·) ∅ = A := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, List.foldr_cons, ih (List.cons_ne_nil b bs), Finset.union_idempotent]

private theorem foldr_union_flatMap_const {α β : Type*} (l₁ : List α) (l₂ : List β)
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) (A : Finset ι) :
    ((l₁.flatMap fun _ ↦ l₂.map fun _ ↦ A)).foldr (· ∪ ·) ∅ = A := by
  have hmap : l₁.flatMap (fun _ ↦ l₂.map fun _ ↦ A) =
      (l₁.flatMap fun _ ↦ l₂).map fun _ ↦ A := by simp [List.map_flatMap]
  rw [hmap]
  apply foldr_union_const_nonempty
  intro hnil
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l₁ h1
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l₂ h2
  have hm : b ∈ l₁.flatMap fun _ ↦ l₂ := List.mem_flatMap.mpr ⟨a, ha, hb⟩
  rw [hnil] at hm
  exact List.not_mem_nil hm

private theorem sum_flatMap_mul {α β : Type*} (l₁ : List α) (l₂ : List β)
    (f : α → S) (g : β → S) :
    (l₁.flatMap fun a ↦ l₂.map fun b ↦ f a * g b).sum = (l₁.map f).sum * (l₂.map g).sum := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih, add_mul]
    congr 1; clear ih l₁
    induction l₂ with
    | nil => simp
    | cons b l₂ ih₂ => simp [mul_add, ih₂]

private theorem sum_map_mul_right {α : Type*} (l : List α) (f : α → S) (c : S) :
    (l.map fun a ↦ f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]

private theorem sum_map_mul_left {α : Type*} (l : List α) (c : S) (g : α → S) :
    (l.map fun b ↦ c * g b).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [mul_add, ih]

/-- Scope characterization for every node of `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_scope (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    (p : ProdCmpVNode C C') :
    (C.prodCmpCircuit C' hcmp huni huni').scope p = prodCmpExpectedScope C C' p.1 := by
  set P := C.prodCmpCircuit C' hcmp huni huni'
  have hcmpx := (isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp ((isCompatible_iff C C').mp hcmp)
  have hsm := hcmpx.1; have hdec := hcmpx.2.1
  have hsm' := hcmpx.2.2.1; have hdec' := hcmpx.2.2.2.1
  induction p using P.induction_on with
  | h p ih =>
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
    · cases hku : C.kind u with
      | input s fn dep =>
        rw [P.scope_input (C.prodCmpCircuit_kind_left_input C' hcmp huni huni' hku),
            prodCmpExpectedScope, C.scope_input hku]
      | prod l r =>
        obtain ⟨hl, hr, hk⟩ := C.prodCmpCircuit_kind_left_prod C' hcmp huni huni' (hval := hval) hku
        have hlt := P.prod_lt _ _ _ hk
        rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope, prodCmpExpectedScope,
            prodCmpExpectedScope, C.scope_prod hku]
      | sum cs hne =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodCmpCircuit_kind_left_sum C' hcmp huni huni' (hval := hval) hku
        rw [P.scope_sum hk, prodCmpExpectedScope, C.scope_sum hku]
        have hsc : csP.map P.scope = cs.map C.scope := by
          calc csP.map P.scope
              = (cs.map ProdCmpNode.left).map (prodCmpExpectedScope C C') := by
                rw [← hmap, List.map_map]
                exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
            _ = cs.map C.scope := by simp [prodCmpExpectedScope]
        rw [hsc]
    · cases hku' : C'.kind u' with
      | input s fn dep =>
        rw [P.scope_input (C.prodCmpCircuit_kind_right_input C' hcmp huni huni' hku'),
            prodCmpExpectedScope, C'.scope_input hku']
      | prod l' r' =>
        obtain ⟨hl, hr, hk⟩ :=
          C.prodCmpCircuit_kind_right_prod C' hcmp huni huni' (hval := hval) hku'
        have hlt := P.prod_lt _ _ _ hk
        rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope, prodCmpExpectedScope,
            prodCmpExpectedScope, C'.scope_prod hku']
      | sum cs' hne' =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodCmpCircuit_kind_right_sum C' hcmp huni huni' (hval := hval) hku'
        rw [P.scope_sum hk, prodCmpExpectedScope, C'.scope_sum hku']
        have hsc : csP.map P.scope = cs'.map C'.scope := by
          calc csP.map P.scope
              = (cs'.map ProdCmpNode.right).map (prodCmpExpectedScope C C') := by
                rw [← hmap, List.map_map]
                exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
            _ = cs'.map C'.scope := by simp [prodCmpExpectedScope]
        rw [hsc]
    · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
      · obtain ⟨hl, hr, hk⟩ :=
          C.prodCmpCircuit_kind_pair_disj C' hcmp huni huni' (hval := hval) hdisj
        have hlt := P.prod_lt _ _ _ hk
        rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2]; rfl
      · by_cases hsum : ∃ cs hne, C.kind u = .sum cs hne
        · obtain ⟨cs, hne, hku⟩ := hsum
          by_cases hsum' : ∃ cs' hne', C'.kind u' = .sum cs' hne'
          · obtain ⟨cs', hne', hku'⟩ := hsum'
            obtain ⟨csP, hneP, hk, hmap⟩ :=
              C.prodCmpCircuit_kind_pair_sum_sum C' hcmp huni huni' (hval := hval) hdisj hku hku'
            rw [P.scope_sum hk, prodCmpExpectedScope]
            have hsc : csP.map P.scope =
                cs.flatMap fun _ ↦ cs'.map fun _ ↦ C.scope u ∪ C'.scope u' := by
              calc csP.map P.scope
                  = (cs.flatMap fun v ↦ cs'.map fun v' ↦ .pair v v').map
                      (prodCmpExpectedScope C C') := by
                    rw [← hmap, List.map_map]
                    exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
                _ = cs.flatMap fun v ↦ cs'.map fun v' ↦ C.scope v ∪ C'.scope v' := by
                    simp [List.map_flatMap, Function.comp_def, prodCmpExpectedScope]
                _ = cs.flatMap fun _ ↦ cs'.map fun _ ↦ C.scope u ∪ C'.scope u' :=
                    List.flatMap_congr fun v hv ↦ List.map_congr_left fun v' hv' ↦ by
                      rw [C.scope_child_eq_of_smooth hsm hku hv,
                          C'.scope_child_eq_of_smooth hsm' hku' hv']
            rw [hsc, foldr_union_flatMap_const cs cs' hne hne']
          · push Not at hsum'
            obtain ⟨csP, hneP, hk, hmap⟩ :=
              C.prodCmpCircuit_kind_pair_sum_left C' hcmp huni huni' (hval := hval) hdisj hku hsum'
            rw [P.scope_sum hk, prodCmpExpectedScope]
            have hsc : csP.map P.scope = cs.map fun _ ↦ C.scope u ∪ C'.scope u' := by
              calc csP.map P.scope
                  = (cs.map fun v ↦ .pair v u').map (prodCmpExpectedScope C C') := by
                    rw [← hmap, List.map_map]
                    exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
                _ = cs.map fun v ↦ C.scope v ∪ C'.scope u' := by simp [prodCmpExpectedScope]
                _ = cs.map fun _ ↦ C.scope u ∪ C'.scope u' :=
                    List.map_congr_left fun v hv ↦ by rw [C.scope_child_eq_of_smooth hsm hku hv]
            rw [hsc, foldr_union_const_nonempty cs hne]
        · push Not at hsum
          by_cases hsum' : ∃ cs' hne', C'.kind u' = .sum cs' hne'
          · obtain ⟨cs', hne', hku'⟩ := hsum'
            obtain ⟨csP, hneP, hk, hmap⟩ :=
              C.prodCmpCircuit_kind_pair_sum_right C' hcmp huni huni' (hval := hval) hdisj hsum hku'
            rw [P.scope_sum hk, prodCmpExpectedScope]
            have hsc : csP.map P.scope = cs'.map fun _ ↦ C.scope u ∪ C'.scope u' := by
              calc csP.map P.scope
                  = (cs'.map fun v' ↦ .pair u v').map (prodCmpExpectedScope C C') := by
                    rw [← hmap, List.map_map]
                    exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
                _ = cs'.map fun v' ↦ C.scope u ∪ C'.scope v' := by simp [prodCmpExpectedScope]
                _ = cs'.map fun _ ↦ C.scope u ∪ C'.scope u' :=
                    List.map_congr_left fun v' hv' ↦ by
                      rw [C'.scope_child_eq_of_smooth hsm' hku' hv']
            rw [hsc, foldr_union_const_nonempty cs' hne']
          · push Not at hsum'
            by_cases hpeelL : ∃ l r, C.kind u = .prod l r ∧
                (Disjoint (C.scope l) (C.vars ∩ C'.vars) ∨ Disjoint (C.scope r) (C.vars ∩ C'.vars))
            · obtain ⟨l, r, hku, hdl | hdr⟩ := hpeelL
              · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l C' hcmp huni huni'
                  (hval := hval) hdisj hku hsum' hdl
                have hlt := P.prod_lt _ _ _ hk
                rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                    prodCmpExpectedScope, prodCmpExpectedScope, C.scope_prod hku]
                ext i; simp only [Finset.mem_union]; tauto
              · by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
                · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l C' hcmp huni huni'
                    (hval := hval) hdisj hku hsum' hdl
                  have hlt := P.prod_lt _ _ _ hk
                  rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                      prodCmpExpectedScope, prodCmpExpectedScope, C.scope_prod hku]
                  ext i; simp only [Finset.mem_union]; tauto
                · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_r C' hcmp huni huni'
                    (hval := hval) hdisj hku hsum' hdl hdr
                  have hlt := P.prod_lt _ _ _ hk
                  rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                      prodCmpExpectedScope, prodCmpExpectedScope, C.scope_prod hku]
                  ext i; simp only [Finset.mem_union]; tauto
            · have hnpeelL : ∀ l r, C.kind u = .prod l r →
                  ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧
                  ¬Disjoint (C.scope r) (C.vars ∩ C'.vars) := by
                intro l r hku; push Not at hpeelL; exact hpeelL l r hku
              by_cases hpeelR : ∃ l' r', C'.kind u' = .prod l' r' ∧
                  (Disjoint (C'.scope l') (C.vars ∩ C'.vars) ∨
                   Disjoint (C'.scope r') (C.vars ∩ C'.vars))
              · obtain ⟨l', r', hku', hdl' | hdr'⟩ := hpeelR
                · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l' C' hcmp huni huni'
                    (hval := hval) hdisj hsum hnpeelL hku' hdl'
                  have hlt := P.prod_lt _ _ _ hk
                  rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                      prodCmpExpectedScope, prodCmpExpectedScope, C'.scope_prod hku']
                  ext i; simp only [Finset.mem_union]; tauto
                · by_cases hdl' : Disjoint (C'.scope l') (C.vars ∩ C'.vars)
                  · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l' C' hcmp huni huni'
                      (hval := hval) hdisj hsum hnpeelL hku' hdl'
                    have hlt := P.prod_lt _ _ _ hk
                    rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                        prodCmpExpectedScope, prodCmpExpectedScope, C'.scope_prod hku']
                    ext i; simp only [Finset.mem_union]; tauto
                  · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_r' C' hcmp huni huni'
                      (hval := hval) hdisj hsum hnpeelL hku' hdl' hdr'
                    have hlt := P.prod_lt _ _ _ hk
                    rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                        prodCmpExpectedScope, prodCmpExpectedScope, C'.scope_prod hku']
                    ext i; simp only [Finset.mem_union]; tauto
              · push Not at hpeelR
                cases hku : C.kind u with
                | sum cs hne => exact (hsum cs hne hku).elim
                | input s fn dep =>
                  cases hku' : C'.kind u' with
                  | sum cs' hne' => exact (hsum' cs' hne' hku').elim
                  | input s' fn' dep' =>
                    obtain ⟨d, hk⟩ := C.prodCmpCircuit_kind_pair_input_input C' hcmp huni huni'
                      (hval := hval) hdisj hku hku'
                    rw [P.scope_input hk, prodCmpExpectedScope, C.scope_input hku,
                        C'.scope_input hku']
                  | prod l' r' =>
                    obtain ⟨hdl', hdr'⟩ := hpeelR l' r' hku'
                    exact (not_input_eq_splitting_prod C C' hdec' huni hku hku'
                      (splits_of_not_disjoint C' hdl' hdr')
                      ((prodCmpValid_pair_iff C C' u u').mp hval).2.2).elim
                | prod l r =>
                  obtain ⟨hdl, hdr⟩ := hnpeelL l r hku
                  cases hku' : C'.kind u' with
                  | sum cs' hne' => exact (hsum' cs' hne' hku').elim
                  | input s' fn' dep' =>
                    exact (not_input_eq_splitting_prod C' C hdec huni' hku' hku
                      (splits_of_not_disjoint C hdl hdr)
                      ((prodCmpValid_pair_iff C C' u u').mp hval).2.2.symm).elim
                  | prod l' r' =>
                    obtain ⟨hdl', hdr'⟩ := hpeelR l' r' hku'
                    obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_prod_prod C' hcmp huni huni'
                      (hval := hval) hdisj hku hku' hdl hdr hdl' hdr'
                    have hlt := P.prod_lt _ _ _ hk
                    rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedScope,
                        prodCmpExpectedScope, prodCmpExpectedScope, C.scope_prod hku,
                        C'.scope_prod hku']
                    ext i; simp only [Finset.mem_union]; tauto

/-- Variable set of `prodCmpCircuit C C'` equals `C.vars ∪ C'.vars`. -/
theorem prodCmpCircuit_vars (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').vars = C.vars ∪ C'.vars := by
  rw [vars_eq, C.prodCmpCircuit_scope C' hcmp huni huni', C.prodCmpCircuit_root,
      prodCmpExpectedScope, vars_eq, vars_eq]

/-- Evaluation correctness at every node of `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_eval (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    (p : ProdCmpVNode C C') (x : ∀ i, Dom i) :
    (C.prodCmpCircuit C' hcmp huni huni').eval p x = prodCmpExpectedEval C C' p.1 x := by
  set P := C.prodCmpCircuit C' hcmp huni huni'
  have hcmpx := (isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp ((isCompatible_iff C C').mp hcmp)
  have hdec := hcmpx.2.1; have hdec' := hcmpx.2.2.2.1
  induction p using P.induction_on with
  | h p ih =>
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u, u'⟩, hval⟩
    · cases hku : C.kind u with
      | input s fn dep =>
        rw [P.eval_input (C.prodCmpCircuit_kind_left_input C' hcmp huni huni' hku),
            prodCmpExpectedEval, C.eval_input hku]
      | prod l r =>
        obtain ⟨hl, hr, hk⟩ := C.prodCmpCircuit_kind_left_prod C' hcmp huni huni' (hval := hval) hku
        have hlt := P.prod_lt _ _ _ hk
        rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval, prodCmpExpectedEval,
            prodCmpExpectedEval, C.eval_prod hku]
      | sum cs hne =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodCmpCircuit_kind_left_sum C' hcmp huni huni' (hval := hval) hku
        rw [P.eval_sum hk, prodCmpExpectedEval, C.eval_sum hku]; congr 1
        calc csP.map (fun q ↦ P.eval q x)
            = (cs.map ProdCmpNode.left).map (fun r ↦ prodCmpExpectedEval C C' r x) := by
              rw [← hmap, List.map_map]
              exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
          _ = cs.map (fun v ↦ C.eval v x) := by simp [prodCmpExpectedEval]
    · cases hku' : C'.kind u' with
      | input s fn dep =>
        rw [P.eval_input (C.prodCmpCircuit_kind_right_input C' hcmp huni huni' hku'),
            prodCmpExpectedEval, C'.eval_input hku']
      | prod l' r' =>
        obtain ⟨hl, hr, hk⟩ :=
          C.prodCmpCircuit_kind_right_prod C' hcmp huni huni' (hval := hval) hku'
        have hlt := P.prod_lt _ _ _ hk
        rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval, prodCmpExpectedEval,
            prodCmpExpectedEval, C'.eval_prod hku']
      | sum cs' hne' =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodCmpCircuit_kind_right_sum C' hcmp huni huni' (hval := hval) hku'
        rw [P.eval_sum hk, prodCmpExpectedEval, C'.eval_sum hku']; congr 1
        calc csP.map (fun q ↦ P.eval q x)
            = (cs'.map ProdCmpNode.right).map (fun r ↦ prodCmpExpectedEval C C' r x) := by
              rw [← hmap, List.map_map]
              exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
          _ = cs'.map (fun v' ↦ C'.eval v' x) := by simp [prodCmpExpectedEval]
    · by_cases hdisj : Disjoint (C.scope u) (C'.scope u')
      · obtain ⟨hl, hr, hk⟩ :=
          C.prodCmpCircuit_kind_pair_disj C' hcmp huni huni' (hval := hval) hdisj
        have hlt := P.prod_lt _ _ _ hk
        rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval, prodCmpExpectedEval,
            prodCmpExpectedEval, prodFn_eq]
      · by_cases hsum : ∃ cs hne, C.kind u = .sum cs hne
        · obtain ⟨cs, hne, hku⟩ := hsum
          by_cases hsum' : ∃ cs' hne', C'.kind u' = .sum cs' hne'
          · obtain ⟨cs', hne', hku'⟩ := hsum'
            obtain ⟨csP, hneP, hk, hmap⟩ :=
              C.prodCmpCircuit_kind_pair_sum_sum C' hcmp huni huni' (hval := hval) hdisj hku hku'
            rw [P.eval_sum hk, prodCmpExpectedEval, prodFn_eq, C.eval_sum hku, C'.eval_sum hku']
            have hev : csP.map (fun q ↦ P.eval q x) =
                cs.flatMap fun v ↦ cs'.map fun v' ↦ C.eval v x * C'.eval v' x := by
              calc csP.map (fun q ↦ P.eval q x)
                  = (cs.flatMap fun v ↦ cs'.map fun v' ↦ .pair v v').map
                      (fun r ↦ prodCmpExpectedEval C C' r x) := by
                    rw [← hmap, List.map_map]
                    exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
                _ = cs.flatMap fun v ↦ cs'.map fun v' ↦ C.eval v x * C'.eval v' x := by
                    simp [List.map_flatMap, Function.comp_def, prodCmpExpectedEval, prodFn_eq]
            rw [hev, sum_flatMap_mul]
          · push Not at hsum'
            obtain ⟨csP, hneP, hk, hmap⟩ :=
              C.prodCmpCircuit_kind_pair_sum_left C' hcmp huni huni' (hval := hval) hdisj hku hsum'
            rw [P.eval_sum hk, prodCmpExpectedEval, prodFn_eq, C.eval_sum hku]
            have hev : csP.map (fun q ↦ P.eval q x) =
                cs.map fun v ↦ C.eval v x * C'.eval u' x := by
              calc csP.map (fun q ↦ P.eval q x)
                  = (cs.map fun v ↦ .pair v u').map (fun r ↦ prodCmpExpectedEval C C' r x) := by
                    rw [← hmap, List.map_map]
                    exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
                _ = cs.map fun v ↦ C.eval v x * C'.eval u' x := by
                    simp [prodCmpExpectedEval, prodFn_eq]
            rw [hev, sum_map_mul_right]
        · push Not at hsum
          by_cases hsum' : ∃ cs' hne', C'.kind u' = .sum cs' hne'
          · obtain ⟨cs', hne', hku'⟩ := hsum'
            obtain ⟨csP, hneP, hk, hmap⟩ :=
              C.prodCmpCircuit_kind_pair_sum_right C' hcmp huni huni' (hval := hval) hdisj hsum hku'
            rw [P.eval_sum hk, prodCmpExpectedEval, prodFn_eq, C'.eval_sum hku']
            have hev : csP.map (fun q ↦ P.eval q x) =
                cs'.map fun v' ↦ C.eval u x * C'.eval v' x := by
              calc csP.map (fun q ↦ P.eval q x)
                  = (cs'.map fun v' ↦ .pair u v').map (fun r ↦ prodCmpExpectedEval C C' r x) := by
                    rw [← hmap, List.map_map]
                    exact List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
                _ = cs'.map fun v' ↦ C.eval u x * C'.eval v' x := by
                    simp [prodCmpExpectedEval, prodFn_eq]
            rw [hev, sum_map_mul_left]
          · push Not at hsum'
            by_cases hpeelL : ∃ l r, C.kind u = .prod l r ∧
                (Disjoint (C.scope l) (C.vars ∩ C'.vars) ∨ Disjoint (C.scope r) (C.vars ∩ C'.vars))
            · obtain ⟨l, r, hku, hdl | hdr⟩ := hpeelL
              · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l C' hcmp huni huni'
                  (hval := hval) hdisj hku hsum' hdl
                have hlt := P.prod_lt _ _ _ hk
                rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                    prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                    C.eval_prod hku]; ac_rfl
              · by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
                · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l C' hcmp huni huni'
                    (hval := hval) hdisj hku hsum' hdl
                  have hlt := P.prod_lt _ _ _ hk
                  rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                      prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                      C.eval_prod hku]; ac_rfl
                · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_r C' hcmp huni huni'
                    (hval := hval) hdisj hku hsum' hdl hdr
                  have hlt := P.prod_lt _ _ _ hk
                  rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                      prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                      C.eval_prod hku]; ac_rfl
            · have hnpeelL : ∀ l r, C.kind u = .prod l r →
                  ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧
                  ¬Disjoint (C.scope r) (C.vars ∩ C'.vars) := by
                intro l r hku; push Not at hpeelL; exact hpeelL l r hku
              by_cases hpeelR : ∃ l' r', C'.kind u' = .prod l' r' ∧
                  (Disjoint (C'.scope l') (C.vars ∩ C'.vars) ∨
                   Disjoint (C'.scope r') (C.vars ∩ C'.vars))
              · obtain ⟨l', r', hku', hdl' | hdr'⟩ := hpeelR
                · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l' C' hcmp huni huni'
                    (hval := hval) hdisj hsum hnpeelL hku' hdl'
                  have hlt := P.prod_lt _ _ _ hk
                  rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                      prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                      C'.eval_prod hku']; ac_rfl
                · by_cases hdl' : Disjoint (C'.scope l') (C.vars ∩ C'.vars)
                  · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_l' C' hcmp huni huni'
                      (hval := hval) hdisj hsum hnpeelL hku' hdl'
                    have hlt := P.prod_lt _ _ _ hk
                    rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                        prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                        C'.eval_prod hku']; ac_rfl
                  · obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_peel_r' C' hcmp huni huni'
                      (hval := hval) hdisj hsum hnpeelL hku' hdl' hdr'
                    have hlt := P.prod_lt _ _ _ hk
                    rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                        prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                        C'.eval_prod hku']; ac_rfl
              · push Not at hpeelR
                cases hku : C.kind u with
                | sum cs hne => exact (hsum cs hne hku).elim
                | input s fn dep =>
                  cases hku' : C'.kind u' with
                  | sum cs' hne' => exact (hsum' cs' hne' hku').elim
                  | input s' fn' dep' =>
                    obtain ⟨d, hk⟩ := C.prodCmpCircuit_kind_pair_input_input C' hcmp huni huni'
                      (hval := hval) hdisj hku hku'
                    rw [P.eval_input hk, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                        C.eval_input hku, C'.eval_input hku']
                  | prod l' r' =>
                    obtain ⟨hdl', hdr'⟩ := hpeelR l' r' hku'
                    exact (not_input_eq_splitting_prod C C' hdec' huni hku hku'
                      (splits_of_not_disjoint C' hdl' hdr')
                      ((prodCmpValid_pair_iff C C' u u').mp hval).2.2).elim
                | prod l r =>
                  obtain ⟨hdl, hdr⟩ := hnpeelL l r hku
                  cases hku' : C'.kind u' with
                  | sum cs' hne' => exact (hsum' cs' hne' hku').elim
                  | input s' fn' dep' =>
                    exact (not_input_eq_splitting_prod C' C hdec huni' hku' hku
                      (splits_of_not_disjoint C hdl hdr)
                      ((prodCmpValid_pair_iff C C' u u').mp hval).2.2.symm).elim
                  | prod l' r' =>
                    obtain ⟨hdl', hdr'⟩ := hpeelR l' r' hku'
                    obtain ⟨h1, h2, hk⟩ := C.prodCmpCircuit_kind_pair_prod_prod C' hcmp huni huni'
                      (hval := hval) hdisj hku hku' hdl hdr hdl' hdr'
                    have hlt := P.prod_lt _ _ _ hk
                    rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodCmpExpectedEval,
                        prodCmpExpectedEval, prodCmpExpectedEval, prodFn_eq, prodFn_eq,
                        prodFn_eq, C.eval_prod hku, C'.eval_prod hku']; ac_rfl


/-- `prodCmpExpectedScope` on `.left u`. -/
theorem prodCmpExpectedScope_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N') (u : N) :
    prodCmpExpectedScope C C' (.left u) = C.scope u := by unfold prodCmpExpectedScope; rfl

/-- `prodCmpExpectedScope` on `.right u'`. -/
theorem prodCmpExpectedScope_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u' : N') : prodCmpExpectedScope C C' (.right u') = C'.scope u' := by
  unfold prodCmpExpectedScope; rfl

/-- `prodCmpExpectedScope` on `.pair u u'`. -/
theorem prodCmpExpectedScope_pair (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u : N) (u' : N') :
    prodCmpExpectedScope C C' (.pair u u') = C.scope u ∪ C'.scope u' := by
  unfold prodCmpExpectedScope; rfl

/-- `prodCmpExpectedEval` on `.left u`. -/
theorem prodCmpExpectedEval_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u : N) (x : ∀ i, Dom i) : prodCmpExpectedEval C C' (.left u) x = C.eval u x := by
  unfold prodCmpExpectedEval; rfl

/-- `prodCmpExpectedEval` on `.right u'`. -/
theorem prodCmpExpectedEval_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u' : N') (x : ∀ i, Dom i) : prodCmpExpectedEval C C' (.right u') x = C'.eval u' x := by
  unfold prodCmpExpectedEval; rfl

/-- `prodCmpExpectedEval` on `.pair u u'`. -/
theorem prodCmpExpectedEval_pair (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (u : N) (u' : N') (x : ∀ i, Dom i) :
    prodCmpExpectedEval C C' (.pair u u') x = prodFn (C.eval u) (C'.eval u') x := by
  unfold prodCmpExpectedEval; rfl

private theorem mem_map_subtype_val {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {csP : List (ProdCmpVNode C C')} {l : List (ProdCmpNode N N')}
    (hmap : csP.map Subtype.val = l) {q : ProdCmpVNode C C'} (hq : q ∈ csP) : q.1 ∈ l := by
  rw [← hmap]; exact List.mem_map_of_mem hq

/-- Smoothness of `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_isSmooth (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').IsSmooth := by
  have hcmpx := (isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp ((isCompatible_iff C C').mp hcmp)
  have hsm := hcmpx.1; have hsm' := hcmpx.2.2.1
  rw [isSmooth_iff]
  intro p csP hneP hk v hv w hw
  rw [C.prodCmpCircuit_scope C' hcmp huni huni', C.prodCmpCircuit_scope C' hcmp huni huni']
  rcases C.prodCmpCircuit_kind_sum_cases C' hcmp huni huni' hk with
    ⟨u, cs, hne, _, hku, hmap⟩ | ⟨u', cs', hne', _, hku', hmap⟩ |
    ⟨u, u', cs, hne, cs', hne', _, _, hku, hku', hmap⟩ |
    ⟨u, u', cs, hne, _, _, hku, _, hmap⟩ | ⟨u, u', cs', hne', _, _, _, hku', hmap⟩
  · obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hv)
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hw)
    rw [← hv_eq, ← hw_eq, prodCmpExpectedScope_left, prodCmpExpectedScope_left]
    exact (isSmooth_iff C).mp hsm u cs hne hku v₀ hv₀ w₀ hw₀
  · obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hv)
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hw)
    rw [← hv_eq, ← hw_eq, prodCmpExpectedScope_right, prodCmpExpectedScope_right]
    exact (isSmooth_iff C').mp hsm' u' cs' hne' hku' v₀ hv₀ w₀ hw₀
  · obtain ⟨v₁, hv₁, hv_m⟩ := List.mem_flatMap.mp (mem_map_subtype_val hmap hv)
    obtain ⟨v₂, hv₂, hv_eq⟩ := List.mem_map.mp hv_m
    obtain ⟨w₁, hw₁, hw_m⟩ := List.mem_flatMap.mp (mem_map_subtype_val hmap hw)
    obtain ⟨w₂, hw₂, hw_eq⟩ := List.mem_map.mp hw_m
    rw [← hv_eq, ← hw_eq, prodCmpExpectedScope_pair, prodCmpExpectedScope_pair,
        (isSmooth_iff C).mp hsm u cs hne hku v₁ hv₁ w₁ hw₁,
        (isSmooth_iff C').mp hsm' u' cs' hne' hku' v₂ hv₂ w₂ hw₂]
  · obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hv)
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hw)
    rw [← hv_eq, ← hw_eq, prodCmpExpectedScope_pair, prodCmpExpectedScope_pair,
        (isSmooth_iff C).mp hsm u cs hne hku v₀ hv₀ w₀ hw₀]
  · obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hv)
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp (mem_map_subtype_val hmap hw)
    rw [← hv_eq, ← hw_eq, prodCmpExpectedScope_pair, prodCmpExpectedScope_pair,
        (isSmooth_iff C').mp hsm' u' cs' hne' hku' v₀ hv₀ w₀ hw₀]

private theorem disjoint_of_disjoint_inter_left {A B V V' : Finset ι}
    (hA : A ⊆ V) (hB : B ⊆ V') (hd : Disjoint A (V ∩ V')) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  exact Finset.disjoint_left.mp hd hvA (Finset.mem_inter.mpr ⟨hA hvA, hB hvB⟩)

private theorem disjoint_of_disjoint_inter_right {A B V V' : Finset ι}
    (hA : A ⊆ V) (hB : B ⊆ V') (hd : Disjoint B (V ∩ V')) : Disjoint A B :=
  (disjoint_of_disjoint_inter_left hB hA (by rwa [Finset.inter_comm])).symm

/-- Decomposability of `prodCmpCircuit C C'` (applying Lemma 1 `decomposability_of_product`). -/
theorem prodCmpCircuit_isDecomposable (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').IsDecomposable := by
  have hcmpx := (isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp ((isCompatible_iff C C').mp hcmp)
  have hdec := hcmpx.2.1; have hdec' := hcmpx.2.2.2.1
  rw [isDecomposable_iff]
  intro p pl pr hk
  rw [C.prodCmpCircuit_scope C' hcmp huni huni', C.prodCmpCircuit_scope C' hcmp huni huni']
  rcases C.prodCmpCircuit_kind_prod_cases C' hcmp huni huni' hk with
    ⟨u, l, r, _, hku, hl, hr⟩ | ⟨u', l', r', _, hku', hl, hr⟩ |
    ⟨u, u', _, hdisj, hl, hr⟩ |
    ⟨u, l, r, u', hp, hku, hdl, hl, hr⟩ | ⟨u, l, r, u', hp, hku, hdr, hl, hr⟩ |
    ⟨u, u', l', r', hp, hku', hdl', hl, hr⟩ | ⟨u, u', l', r', hp, hku', hdr', hl, hr⟩ |
    ⟨u, l, r, u', l', r', hp, hku, hku', hsp, hsp', hl, hr⟩
  · rw [hl, hr, prodCmpExpectedScope_left, prodCmpExpectedScope_left]
    exact (isDecomposable_iff C).mp hdec u l r hku
  · rw [hl, hr, prodCmpExpectedScope_right, prodCmpExpectedScope_right]
    exact (isDecomposable_iff C').mp hdec' u' l' r' hku'
  · rw [hl, hr, prodCmpExpectedScope_left, prodCmpExpectedScope_right]; exact hdisj
  · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    rw [hl, hr, prodCmpExpectedScope_left, prodCmpExpectedScope_pair, Finset.disjoint_union_right]
    exact ⟨(isDecomposable_iff C).mp hdec u l r hku,
      disjoint_of_disjoint_inter_left ((C.scope_left_subset_prod hku).trans hval.1) hval.2.1 hdl⟩
  · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    rw [hl, hr, prodCmpExpectedScope_pair, prodCmpExpectedScope_left, Finset.disjoint_union_left]
    exact ⟨(isDecomposable_iff C).mp hdec u l r hku,
      (disjoint_of_disjoint_inter_left ((C.scope_right_subset_prod hku).trans hval.1)
        hval.2.1 hdr).symm⟩
  · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    rw [hl, hr, prodCmpExpectedScope_right, prodCmpExpectedScope_pair, Finset.disjoint_union_right]
    exact ⟨(disjoint_of_disjoint_inter_right hval.1
        ((C'.scope_left_subset_prod hku').trans hval.2.1) hdl').symm,
      (isDecomposable_iff C').mp hdec' u' l' r' hku'⟩
  · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    rw [hl, hr, prodCmpExpectedScope_pair, prodCmpExpectedScope_right, Finset.disjoint_union_left]
    exact ⟨disjoint_of_disjoint_inter_right hval.1
        ((C'.scope_right_subset_prod hku').trans hval.2.1) hdr',
      (isDecomposable_iff C').mp hdec' u' l' r' hku'⟩
  · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
    have hsplit := hcmpx.2.2.2.2.2 u l r hku hsp u' l' r' hku' hsp' hval.2.2
    have hinter : (C.scope l ∪ C.scope r) ∩ (C'.scope l' ∪ C'.scope r') ⊆ C.vars ∩ C'.vars := by
      rw [← C.scope_prod hku, ← C'.scope_prod hku']
      exact Finset.inter_subset_inter hval.1 hval.2.1
    rw [hl, hr, prodCmpExpectedScope_pair, prodCmpExpectedScope_pair]
    exact decomposability_of_product
      ((isDecomposable_iff C).mp hdec u l r hku)
      ((isDecomposable_iff C').mp hdec' u' l' r' hku')
      hinter hsplit.1 hsplit.2

/-- `prodCmpCircuit` preserves univariate/constant input nodes. -/
theorem prodCmpCircuit_isUnivariate (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').IsUnivariate := by
  rw [isUnivariate_iff]
  intro p s fn dep hk
  rcases C.prodCmpCircuit_kind_input_cases C' hcmp huni huni' hk with
    ⟨u, _, hku⟩ | ⟨u', _, hku'⟩ |
    ⟨u, u', s₁, fn₁, dep₁, s₂, fn₂, dep₂, _, hdisj, hku, hku', rfl⟩
  · exact (isUnivariate_iff C).mp huni u s fn dep hku
  · exact (isUnivariate_iff C').mp huni' u' s fn dep hku'
  · have hc1 : s₁.card ≤ 1 := (isUnivariate_iff C).mp huni u s₁ fn₁ dep₁ hku
    have hc2 : s₂.card ≤ 1 := (isUnivariate_iff C').mp huni' u' s₂ fn₂ dep₂ hku'
    rw [C.scope_input hku, C'.scope_input hku', Finset.not_disjoint_iff] at hdisj
    obtain ⟨v, hv1, hv2⟩ := hdisj
    have hs1 : s₁ = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv1, fun w hw ↦ Finset.card_le_one.mp hc1 w hw v hv1⟩
    have hs2 : s₂ = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv2, fun w hw ↦ Finset.card_le_one.mp hc2 w hw v hv2⟩
    rw [hs1, hs2]; simp

/-- Quadratic edge bound `O(|C| · |C'|)` for `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_numEdges_le (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').numEdges ≤
      C.numEdges + C'.numEdges +
      C.numEdges * C'.numEdges + C.numEdges * C'.numNodes + C.numNodes * C'.numEdges +
      2 * C.numNodes * C'.numNodes := by
  classical
  set P := C.prodCmpCircuit C' hcmp huni huni'
  let ub : ProdCmpNode N N' → ℕ
    | .left u => C.outDegree u
    | .right u' => C'.outDegree u'
    | .pair u u' =>
        C.outDegree u * C'.outDegree u' + C.outDegree u + C'.outDegree u' + 2
  have hle : ∀ p : ProdCmpVNode C C', P.outDegree p ≤ ub p.1 := by
    intro p
    cases hk : P.kind p with
    | input s fn dep =>
      rw [P.outDegree_input hk]; exact Nat.zero_le _
    | prod pl pr =>
      rw [P.outDegree_prod hk]
      rcases C.prodCmpCircuit_kind_prod_cases C' hcmp huni huni' hk with
        ⟨u, l, r, hp, hku, _, _⟩ | ⟨u', l', r', hp, hku', _, _⟩ |
        ⟨u, u', hp, _, _, _⟩ | ⟨u, _, _, u', hp, _, _, _, _⟩ |
        ⟨u, _, _, u', hp, _, _, _, _⟩ | ⟨u, u', _, _, hp, _, _, _, _⟩ |
        ⟨u, u', _, _, hp, _, _, _, _⟩ | ⟨u, _, _, u', _, _, hp, _, _, _, _, _, _⟩
      · rw [hp]; dsimp only [ub]; rw [C.outDegree_prod hku]
      · rw [hp]; dsimp only [ub]; rw [C'.outDegree_prod hku']
      all_goals rw [hp]; dsimp only [ub]; omega
    | sum csP hneP =>
      rw [P.outDegree_sum hk]
      rcases C.prodCmpCircuit_kind_sum_cases C' hcmp huni huni' hk with
        ⟨u, cs, hne, hp, hku, hmap⟩ | ⟨u', cs', hne', hp, hku', hmap⟩ |
        ⟨u, u', cs, hne, cs', hne', hp, _, hku, hku', hmap⟩ |
        ⟨u, u', cs, hne, hp, _, hku, _, hmap⟩ | ⟨u, u', cs', hne', hp, _, _, hku', hmap⟩
      · have hlen : csP.length = cs.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C.outDegree_sum hku]
      · have hlen : csP.length = cs'.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C'.outDegree_sum hku']
      · have hlen : csP.length = cs.length * cs'.length := by
          have := congrArg List.length hmap
          simpa [List.length_flatMap] using this
        rw [hp, hlen]; dsimp only [ub]; rw [C.outDegree_sum hku, C'.outDegree_sum hku']; omega
      · have hlen : csP.length = cs.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C.outDegree_sum hku]; omega
      · have hlen : csP.length = cs'.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C'.outDegree_sum hku']; omega
  have hsum_sub : P.numEdges ≤ ∑ q : ProdCmpNode N N', ub q := by
    rw [numEdges_eq]
    calc ∑ p : ProdCmpVNode C C', P.outDegree p
        ≤ ∑ p : ProdCmpVNode C C', ub p.1 := Finset.sum_le_sum fun p _ ↦ hle p
      _ = ∑ q ∈ Finset.univ.filter (ProdCmpValid C C'), ub q :=
          (Finset.sum_subtype (Finset.univ.filter (ProdCmpValid C C')) (fun q ↦ by simp) ub).symm
      _ ≤ ∑ q : ProdCmpNode N N', ub q :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_eq : ∑ q : ProdCmpNode N N', ub q =
      C.numEdges + C'.numEdges +
      C.numEdges * C'.numEdges + C.numEdges * C'.numNodes + C.numNodes * C'.numEdges +
      2 * C.numNodes * C'.numNodes := by
    rw [Fintype.sum_equiv (prodCmpNodeEquiv N N') ub
      (fun s ↦ ub ((prodCmpNodeEquiv N N').symm s)) (fun p ↦ by simp)]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, prodCmpNodeEquiv_symm_inl,
      prodCmpNodeEquiv_symm_inr_inl, prodCmpNodeEquiv_symm_inr_inr, ub, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← numEdges_eq]
    rw [numNodes_eq, numNodes_eq]
    ring
  omega

/-- For reachable circuits `C, C'`, `prodCmpCircuit` has at most `5 * (|C| + 1) * (|C'| + 1)`
edges (`O(|C||C'|)`). -/
theorem prodCmpCircuit_numEdges_le_reachable (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hreach : C.IsReachable) (hreach' : C'.IsReachable)
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').numEdges ≤
      5 * (C.numEdges + 1) * (C'.numEdges + 1) := by
  have h1 := C.prodCmpCircuit_numEdges_le C' hcmp huni huni'
  have hn1 := C.numNodes_le_numEdges_add_one hreach
  have hn2 := C'.numNodes_le_numEdges_add_one hreach'
  nlinarith

/-- Node bound `O(|N||N'|)` for `prodCmpCircuit C C'`. -/
theorem prodCmpCircuit_numNodes_le (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodCmpCircuit C' hcmp huni huni').numNodes ≤
      C.numNodes + C'.numNodes + C.numNodes * C'.numNodes := by
  rw [numNodes_eq, numNodes_eq, numNodes_eq]
  calc Fintype.card (ProdCmpVNode C C')
      ≤ Fintype.card (ProdCmpNode N N') := Fintype.card_subtype_le _
    _ = Fintype.card (N ⊕ N' ⊕ (N × N')) := Fintype.card_congr (prodCmpNodeEquiv N N')
    _ = Fintype.card N + Fintype.card N' + Fintype.card N * Fintype.card N' := by
        simp [Fintype.card_sum, Fintype.card_prod, Nat.add_assoc]

private theorem false_of_disjoint_nonempty_inter {A X Y : Finset ι}
    (hd : Disjoint A Y) (hXY : X ⊆ Y) (hne : (A ∩ X).Nonempty) : False := by
  obtain ⟨v, hv⟩ := hne
  exact Finset.disjoint_left.mp (hd.mono_right hXY)
    (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

private theorem inter_eq_of_inter_subset_eq {A B X Y : Finset ι}
    (hXY : X ⊆ Y) (heq : A ∩ Y = B ∩ Y) : A ∩ X = B ∩ X := by
  ext i; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hA, hX⟩; exact ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_inter.mpr ⟨hA, hXY hX⟩)).1, hX⟩
  · rintro ⟨hB, hX⟩
    exact ⟨(Finset.mem_inter.mp (heq.symm ▸ Finset.mem_inter.mpr ⟨hB, hXY hX⟩)).1, hX⟩

/-- **(5.6) `X`-Compatibility preservation through `PROD-CMP`** (also establishing Theorem 2's
`(V ∩ V')`-compatibility conclusion): if `C` and `C'` are both `X`-compatible with `C_other`
for `X ⊆ C.vars ∩ C'.vars`, then `prodCmpCircuit C C'` is `X`-compatible with `C_other`. -/
theorem prodCmpCircuit_isXCompatible {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate)
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (hCO : C.IsXCompatible C_other X) (_hC'O : C'.IsXCompatible C_other X) :
    (C.prodCmpCircuit C' hcmp huni huni').IsXCompatible C_other X := by
  set P := C.prodCmpCircuit C' hcmp huni huni'
  obtain ⟨_, _, hsmO, hdecO, hXO, hcmpCO⟩ := (isXCompatible_iff C C_other X).mp hCO
  rw [isXCompatible_iff]
  refine ⟨C.prodCmpCircuit_isSmooth C' hcmp huni huni',
    C.prodCmpCircuit_isDecomposable C' hcmp huni huni', hsmO, hdecO, ?_, ?_⟩
  · rw [C.prodCmpCircuit_vars]
    exact Finset.subset_inter (hX.trans (Finset.inter_subset_left.trans Finset.subset_union_left))
      (hXO.trans Finset.inter_subset_right)
  · intro p pl pr hk hsp uO lO rO hkO hspO hsc
    have hsp_p := (splits_iff P X pl pr).mp hsp
    rw [C.prodCmpCircuit_scope C' hcmp huni huni'] at hsc
    rw [C.prodCmpCircuit_scope C' hcmp huni huni',
        C.prodCmpCircuit_scope C' hcmp huni huni'] at hsp_p ⊢
    rcases C.prodCmpCircuit_kind_prod_cases C' hcmp huni huni' hk with
      ⟨u, l, r, hp, hku, hl, _⟩ | ⟨u', l', r', hp, hku', hl, _⟩ |
      ⟨u, u', hp, hdisj, hl, _⟩ |
      ⟨u, l, r, u', _, _, hdl, hl, _⟩ | ⟨u, l, r, u', _, _, hdr, _, hr⟩ |
      ⟨u, u', l', r', _, _, hdl', hl, _⟩ | ⟨u, u', l', r', _, _, hdr', _, hr⟩ |
      ⟨u, l, r, u', l', r', hp, hku, hku', hspC, hspC', hl, hr⟩
    · have hval := (prodCmpValid_left_iff C C' u).mp (hp ▸ p.2)
      rw [hl, prodCmpExpectedScope_left] at hsp_p
      exact (false_of_disjoint_nonempty_inter
        (hval.2.mono_left (C.scope_left_subset_prod hku)) hX hsp_p.1).elim
    · have hval := (prodCmpValid_right_iff C C' u').mp (hp ▸ p.2)
      rw [hl, prodCmpExpectedScope_right] at hsp_p
      exact (false_of_disjoint_nonempty_inter
        (hval.2.mono_left (C'.scope_left_subset_prod hku')) hX hsp_p.1).elim
    · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
      rw [hl, prodCmpExpectedScope_left] at hsp_p
      exact (false_of_disjoint_nonempty_inter
        (disjoint_inter_of_disjoint_and_eq hdisj hval.2.2).1 hX hsp_p.1).elim
    · rw [hl, prodCmpExpectedScope_left] at hsp_p
      exact (false_of_disjoint_nonempty_inter hdl hX hsp_p.1).elim
    · rw [hr, prodCmpExpectedScope_left] at hsp_p
      exact (false_of_disjoint_nonempty_inter hdr hX hsp_p.2).elim
    · rw [hl, prodCmpExpectedScope_right] at hsp_p
      exact (false_of_disjoint_nonempty_inter hdl' hX hsp_p.1).elim
    · rw [hr, prodCmpExpectedScope_right] at hsp_p
      exact (false_of_disjoint_nonempty_inter hdr' hX hsp_p.2).elim
    · have hval := (prodCmpValid_pair_iff C C' u u').mp (hp ▸ p.2)
      have hsplitV := ((isXCompatible_iff C C' (C.vars ∩ C'.vars)).mp
        ((isCompatible_iff C C').mp hcmp)).2.2.2.2.2 u l r hku hspC u' l' r' hku' hspC' hval.2.2
      have hu_u : (C.scope u ∪ C'.scope u') ∩ X = C.scope u ∩ X := by
        rw [Finset.union_inter_distrib_right,
            ← inter_eq_of_inter_subset_eq hX hval.2.2, Finset.union_idempotent]
      have hl_u : (C.scope l ∪ C'.scope l') ∩ X = C.scope l ∩ X := by
        rw [Finset.union_inter_distrib_right,
            ← inter_eq_of_inter_subset_eq hX hsplitV.1, Finset.union_idempotent]
      have hr_u : (C.scope r ∪ C'.scope r') ∩ X = C.scope r ∩ X := by
        rw [Finset.union_inter_distrib_right,
            ← inter_eq_of_inter_subset_eq hX hsplitV.2, Finset.union_idempotent]
      rw [hp, prodCmpExpectedScope_pair, hu_u] at hsc
      rw [hl, hr, prodCmpExpectedScope_pair, prodCmpExpectedScope_pair, hl_u, hr_u] at hsp_p ⊢
      exact hcmpCO u l r hku ((splits_iff C X l r).mpr hsp_p) uO lO rO hkO hspO hsc

/-- **Theorem 2 (Tractable Product - Compatibility)** (`thm:cmp`, `main.tex:502-504`):
Given compatible univariate circuits `C, C'` over the same semiring `S`,
`prodCmpCircuit C C'` computes their product `p_C ⊗ p_{C'}` over `C.vars ∪ C'.vars` as a
smooth, decomposable, univariate circuit in `O(|C| · |C'|)` size, preserving
`(C.vars ∩ C'.vars)`-compatibility with every circuit `(C.vars ∩ C'.vars)`-compatible with
both `C` and `C'` (in particular, compatible with `C` and `C'` when `C.vars = C'.vars` and
`C, C'` are structured decomposable). -/
theorem tractable_product_compatible (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hreach : C.IsReachable) (hreach' : C'.IsReachable)
    (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    let P := C.prodCmpCircuit C' hcmp huni huni'
    P.IsSmooth ∧
    P.IsDecomposable ∧
    P.IsUnivariate ∧
    P.vars = C.vars ∪ C'.vars ∧
    (∀ x, P.evalRoot x = prodFn C.evalRoot C'.evalRoot x) ∧
    P.numEdges ≤ 5 * (C.numEdges + 1) * (C'.numEdges + 1) ∧
    (∀ {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
        (C_other : AlgCircuit ι Dom S₀ N₀),
      C.IsXCompatible C_other (C.vars ∩ C'.vars) →
      C'.IsXCompatible C_other (C.vars ∩ C'.vars) →
      P.IsXCompatible C_other (C.vars ∩ C'.vars)) := by
  refine ⟨C.prodCmpCircuit_isSmooth C' hcmp huni huni',
    C.prodCmpCircuit_isDecomposable C' hcmp huni huni',
    C.prodCmpCircuit_isUnivariate C' hcmp huni huni',
    C.prodCmpCircuit_vars C' hcmp huni huni',
    ?_,
    C.prodCmpCircuit_numEdges_le_reachable C' hreach hreach' hcmp huni huni',
    fun C_other hCO hC'O ↦
      C.prodCmpCircuit_isXCompatible C' C_other hcmp huni huni' Finset.Subset.rfl hCO hC'O⟩
  intro x
  rw [evalRoot_eq, C.prodCmpCircuit_eval C' hcmp huni huni', C.prodCmpCircuit_root,
      prodCmpExpectedEval_pair, prodFn_eq, prodFn_eq, evalRoot_eq, evalRoot_eq]

/-- **Omni-compatibility of fully factorized functions** (`main.tex:506`):
Given any smooth, decomposable circuit `C` and a fully factorized function
`ω(W)(x) = ∏_{v ∈ W} ω_v(x v)` (`W ⊆ C.vars`), `factorizedMul C W ω` computes `p_C ⊗ ω`
in `O(|C|)` preserving exact size, smoothness, decomposability, `X`-determinism,
`X`-compatibility, and `X`-support-compatibility. -/
theorem omni_compatible_factorized (C : AlgCircuit ι Dom S N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    {W : Finset ι} (hW : W ⊆ C.vars) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).IsSmooth ∧
    (C.factorizedMul W ω).IsDecomposable ∧
    (C.factorizedMul W ω).vars = C.vars ∧
    (∀ x, (C.factorizedMul W ω).evalRoot x = prodFn C.evalRoot (factorizedFn W ω) x) ∧
    (C.factorizedMul W ω).numEdges = C.numEdges :=
  ⟨C.factorizedMul_isSmooth hsm W ω, C.factorizedMul_isDecomposable hdec W ω,
   C.factorizedMul_vars W ω, fun x ↦ C.factorizedMul_evalRoot hsm hdec hW ω x,
   C.factorizedMul_numEdges W ω⟩

/-- **Counterexample to literal Theorem 2 ("compatible with them") when `V ≠ V'`**
(`Formalization Notes` for `thm:cmp`, `main.tex:502-504`):
Take `C = l(1) × l(2)` over `V = {1, 2}` and `C' = l'(3) × (l'(1) × l'(2))` over
`V' = {1, 2, 3}`. Both circuits are reachable, smooth, structured decomposable, univariate,
and compatible over `V ∩ V' = {1, 2}`. Yet the **root** of Algorithm 2's output
`P = prodCmpCircuit C C'` peels off `l'(3)` and decomposes `{1, 2}` as `(∅, {1, 2})` rather
than `({1}, {2})`, refuting `IsXCompatibleLiteral C C.vars` at the reachable root itself,
whereas the `X`-splitting relation `IsXCompatible` holds cleanly. -/
theorem counterexample_thm2_literal_vars_ne :
    ∃ (C : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 3))
      (C' : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 5))
      (hcmp : C.IsCompatible C') (huni : C.IsUnivariate) (huni' : C'.IsUnivariate),
      C.IsReachable ∧ C'.IsReachable ∧
      C.IsStructuredDecomposable ∧ C'.IsStructuredDecomposable ∧
      ¬(C.prodCmpCircuit C' hcmp huni huni').IsXCompatibleLiteral C C.vars := by
  let C : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 3) :=
    { kind := fun u ↦
        match u with
        | ⟨0, _⟩ => .input {1} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨1, _⟩ => .input {2} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨2, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
      rank := fun u ↦ u.1
      root := ⟨2, by omega⟩
      sum_lt := fun u _ _ _ hk _ ↦ by fin_cases u <;> cases hk
      prod_lt := fun u _ _ hk ↦ by
        fin_cases u
        · cases hk
        · cases hk
        · cases hk; exact ⟨by decide, by decide⟩ }
  let C' : AlgCircuit (Fin 4) (fun _ ↦ Bool) ℕ (Fin 5) :=
    { kind := fun u ↦
        match u with
        | ⟨0, _⟩ => .input {1} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨1, _⟩ => .input {2} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨2, _⟩ => .input {3} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        | ⟨3, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
        | ⟨4, _⟩ => .prod ⟨2, by omega⟩ ⟨3, by omega⟩
      rank := fun u ↦ u.1
      root := ⟨4, by omega⟩
      sum_lt := fun u _ _ _ hk _ ↦ by fin_cases u <;> cases hk
      prod_lt := fun u _ _ hk ↦ by
        fin_cases u
        · cases hk
        · cases hk
        · cases hk
        · cases hk; exact ⟨by decide, by decide⟩
        · cases hk; exact ⟨by decide, by decide⟩ }
  have hsC0 : C.scope ⟨0, by omega⟩ = {1} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hsC1 : C.scope ⟨1, by omega⟩ = {2} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hsC2 : C.scope ⟨2, by omega⟩ = {1, 2} := by
    rw [C.scope_prod (u := ⟨2, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl, hsC0, hsC1]
    rfl
  have hvarsC : C.vars = {1, 2} := by rw [vars_eq]; exact hsC2
  have hsC'0 : C'.scope ⟨0, by omega⟩ = {1} := C'.scope_input (u := ⟨0, by omega⟩) rfl
  have hsC'1 : C'.scope ⟨1, by omega⟩ = {2} := C'.scope_input (u := ⟨1, by omega⟩) rfl
  have hsC'2 : C'.scope ⟨2, by omega⟩ = {3} := C'.scope_input (u := ⟨2, by omega⟩) rfl
  have hsC'3 : C'.scope ⟨3, by omega⟩ = {1, 2} := by
    rw [C'.scope_prod (u := ⟨3, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩) rfl,
        hsC'0, hsC'1]
    rfl
  have hsC'4 : C'.scope ⟨4, by omega⟩ = {3, 1, 2} := by
    rw [C'.scope_prod (u := ⟨4, by omega⟩) (l := ⟨2, by omega⟩) (r := ⟨3, by omega⟩) rfl,
        hsC'2, hsC'3]
    decide
  have hvarsC' : C'.vars = {3, 1, 2} := by rw [vars_eq]; exact hsC'4
  have hsmC : C.IsSmooth := (isSmooth_iff C).mpr fun u _ _ hk ↦ by fin_cases u <;> cases hk
  have hsmC' : C'.IsSmooth := (isSmooth_iff C').mpr fun u _ _ hk ↦ by fin_cases u <;> cases hk
  have hdecC : C.IsDecomposable := (isDecomposable_iff C).mpr fun u _ _ hk ↦ by
    fin_cases u
    · cases hk
    · cases hk
    · cases hk; rw [hsC0, hsC1]; decide
  have hdecC' : C'.IsDecomposable := (isDecomposable_iff C').mpr fun u _ _ hk ↦ by
    fin_cases u
    · cases hk
    · cases hk
    · cases hk
    · cases hk; rw [hsC'0, hsC'1]; decide
    · cases hk; rw [hsC'2, hsC'3]; decide
  have huniC : C.IsUnivariate := (isUnivariate_iff C).mpr fun u _ _ _ hk ↦ by
    fin_cases u <;> cases hk <;> simp
  have huniC' : C'.IsUnivariate := (isUnivariate_iff C').mpr fun u _ _ _ hk ↦ by
    fin_cases u <;> cases hk <;> simp
  have hcmp : C.IsCompatible C' := by
    rw [isCompatible_iff, isXCompatible_iff]
    refine ⟨hsmC, hdecC, hsmC', hdecC', Finset.Subset.rfl, ?_⟩
    intro u l r hk _ u' l' r' hk' hsp' _
    fin_cases u <;> cases hk; fin_cases u' <;> cases hk'
    · rw [hsC0, hsC1, hsC'0, hsC'1, hvarsC, hvarsC']; exact ⟨by decide, by decide⟩
    · exfalso
      have hsp'_p := (splits_iff ..).mp hsp'
      rw [hsC'2, hvarsC, hvarsC'] at hsp'_p
      have hne := hsp'_p.1; revert hne; decide
  refine ⟨C, C', hcmp, huniC, huniC', ?_, ?_, ?_, ?_, ?_⟩
  · rw [isReachable_iff]; intro u
    have r2 : C.Reachable ⟨2, by omega⟩ := Reachable.root
    fin_cases u
    · exact Reachable.prod_left r2 rfl
    · exact Reachable.prod_right r2 rfl
    · exact r2
  · rw [isReachable_iff]; intro u
    have r4 : C'.Reachable ⟨4, by omega⟩ := Reachable.root
    have r3 : C'.Reachable ⟨3, by omega⟩ := Reachable.prod_right r4 rfl
    fin_cases u
    · exact Reachable.prod_left r3 rfl
    · exact Reachable.prod_right r3 rfl
    · exact Reachable.prod_left r4 rfl
    · exact r3
    · exact r4
  · rw [isStructuredDecomposable_iff, isCompatible_iff, isXCompatible_iff]
    refine ⟨hsmC, hdecC, hsmC, hdecC, Finset.Subset.rfl, ?_⟩
    intro u _ _ hk _ u' _ _ hk' _ _
    fin_cases u <;> cases hk; fin_cases u' <;> cases hk'
    exact ⟨rfl, rfl⟩
  · rw [isStructuredDecomposable_iff, isCompatible_iff, isXCompatible_iff]
    refine ⟨hsmC', hdecC', hsmC', hdecC', Finset.Subset.rfl, ?_⟩
    intro u _ _ hk _ u' _ _ hk' _ hsc
    fin_cases u <;> cases hk <;> fin_cases u' <;> cases hk'
    · exact ⟨rfl, rfl⟩
    · rw [hsC'3, hsC'4, hvarsC'] at hsc; exfalso; revert hsc; decide
    · rw [hsC'4, hsC'3, hvarsC'] at hsc; exfalso; revert hsc; decide
    · exact ⟨rfl, rfl⟩
  · intro hlit
    set P := C.prodCmpCircuit C' hcmp huniC huniC'
    have hdisj : ¬Disjoint (C.scope ⟨2, by omega⟩) (C'.scope ⟨4, by omega⟩) := by
      rw [hsC2, hsC'4]; decide
    have hnsum : ∀ cs hne, C.kind ⟨2, by omega⟩ ≠ .sum cs hne := fun _ _ h ↦ by cases h
    have hnpeel : ∀ l r, C.kind ⟨2, by omega⟩ = .prod l r →
        ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) ∧ ¬Disjoint (C.scope r) (C.vars ∩ C'.vars) := by
      intro l r hk; cases hk
      rw [hsC0, hsC1, hvarsC, hvarsC']; exact ⟨by decide, by decide⟩
    have hdl' : Disjoint (C'.scope ⟨2, by omega⟩) (C.vars ∩ C'.vars) := by
      rw [hsC'2, hvarsC, hvarsC']; decide
    have hkr : ∃ (hvl : ProdCmpValid C C' (.right ⟨2, by omega⟩))
        (hvr : ProdCmpValid C C' (.pair ⟨2, by omega⟩ ⟨3, by omega⟩)),
        P.kind P.root = .prod ⟨.right ⟨2, by omega⟩, hvl⟩
          ⟨.pair ⟨2, by omega⟩ ⟨3, by omega⟩, hvr⟩ := by
      have hroot : P.root.1 = .pair ⟨2, by omega⟩ ⟨4, by omega⟩ := C.prodCmpCircuit_root ..
      rcases hrt : P.root with ⟨r1, hvalr⟩
      rw [hrt] at hroot; dsimp at hroot; subst hroot
      exact C.prodCmpCircuit_kind_pair_peel_l' C' hcmp huniC huniC'
        (hval := hvalr) hdisj hnsum hnpeel rfl hdl'
    obtain ⟨hvl, hvr, hkr⟩ := hkr
    have hpair := ((isXCompatibleLiteral_iff ..).mp hlit).2.2.2.2.2
      P.root ⟨.right ⟨2, by omega⟩, hvl⟩ ⟨.pair ⟨2, by omega⟩ ⟨3, by omega⟩, hvr⟩ hkr
      ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ rfl (by
        rw [C.prodCmpCircuit_scope C' hcmp huniC huniC', C.prodCmpCircuit_root,
            prodCmpExpectedScope_pair, hsC2, hsC'4, hvarsC]
        decide)
    have h1 := hpair.1
    rw [C.prodCmpCircuit_scope C' hcmp huniC huniC', prodCmpExpectedScope_right,
        hsC'2, hsC0, hvarsC] at h1
    revert h1; decide

end AlgCircuit

end Papers.arxiv_2412_05481
