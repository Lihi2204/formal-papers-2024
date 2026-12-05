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

public import Papers.arxiv_2412_05481.ProdScmpDef

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Product with Support-Compatibility (`PROD-SCMP`): Semantics and Theorem 3

This module proves the scope and evaluation semantics, smoothness, decomposability, univariate
preservation, linear size bounds (`≤ 3 |C| + |C'| + 2` edges), `(5.10)` `X`-support-compatibility
preservation, **Theorem 3 (`thm:scmp`, `tractable_product_support_compatible`)**, and the
disjoint-scope counterexample (`counterexample_thm3_vars_ne`) from *"A Compositional Atlas for
Algebraic Circuits"* (`arXiv:2412.05481`, Section 3.2 & Appendix A.2.2).
-/

public section

namespace Papers.arxiv_2412_05481

open scoped BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N N' : Type*} [Fintype N] [Fintype N']

/-! ## Scope and Evaluation Semantics of `prodScmpCircuit` -/

/-- Expected scope of a node in `prodScmpCircuit`. -/
def prodScmpExpectedScope (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) : ProdScmpVNode C C' ι' → Finset ι
  | ⟨.left u, _⟩ => C.scope u
  | ⟨.right u', _⟩ => C'.scope u'
  | ⟨.paired u, hval⟩ =>
    let hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
    C.scope u ∪ C'.scope (ι'.equiv ⟨u, hu⟩).1
  | ⟨.bridge u, hval⟩ =>
    let hu := ((prodScmpValid_bridge_iff C C' ι' u).mp hval).2.1.1
    match C.kind u, C'.kind (ι'.equiv ⟨u, hu⟩).1 with
    | .prod l r, .prod l' r' =>
      if Disjoint (C.scope l) (C.vars ∩ C'.vars) then C.scope l ∪ C'.scope l'
      else C.scope r ∪ C'.scope r'
    | _, _ => ∅
  | ⟨.rootDisj, _⟩ => C.vars ∪ C'.vars

/-- Expected evaluation of a node in `prodScmpCircuit`. -/
def prodScmpExpectedEval (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    ProdScmpVNode C C' ι' → (∀ i, Dom i) → S
  | ⟨.left u, _⟩ => C.eval u
  | ⟨.right u', _⟩ => C'.eval u'
  | ⟨.paired u, hval⟩ =>
    let hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
    prodFn (C.eval u) (C'.eval (ι'.equiv ⟨u, hu⟩).1)
  | ⟨.bridge u, hval⟩ =>
    let hu := ((prodScmpValid_bridge_iff C C' ι' u).mp hval).2.1.1
    match C.kind u, C'.kind (ι'.equiv ⟨u, hu⟩).1 with
    | .prod l r, .prod l' r' =>
      if Disjoint (C.scope l) (C.vars ∩ C'.vars) then prodFn (C.eval l) (C'.eval l')
      else prodFn (C.eval r) (C'.eval r')
    | _, _ => fun _ ↦ 0
  | ⟨.rootDisj, _⟩ => prodFn C.evalRoot C'.evalRoot

/-- `prodScmpExpectedScope` on `.left u`. -/
theorem prodScmpExpectedScope_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u : N} (hval : ProdScmpValid C C' ι' (.left u)) :
    prodScmpExpectedScope C C' ι' ⟨.left u, hval⟩ = C.scope u := by
  unfold prodScmpExpectedScope; rfl

/-- `prodScmpExpectedScope` on `.right u'`. -/
theorem prodScmpExpectedScope_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u' : N'}
    (hval : ProdScmpValid C C' ι' (.right u')) :
    prodScmpExpectedScope C C' ι' ⟨.right u', hval⟩ = C'.scope u' := by
  unfold prodScmpExpectedScope; rfl

/-- `prodScmpExpectedScope` on `.paired u`. -/
theorem prodScmpExpectedScope_paired (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u : N}
    (hval : ProdScmpValid C C' ι' (.paired u))
    (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty) :
    prodScmpExpectedScope C C' ι' ⟨.paired u, hval⟩ =
      C.scope u ∪ C'.scope (ι'.equiv ⟨u, hu⟩).1 := by
  unfold prodScmpExpectedScope; rfl

/-- `prodScmpExpectedScope` on `.bridge u` when the left child is disjoint from
`C.vars ∩ C'.vars`. -/
theorem prodScmpExpectedScope_bridge_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u l r : N}
    (hval : ProdScmpValid C C' ι' (.bridge u))
    (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty)
    (hku : C.kind u = .prod l r) {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)) :
    prodScmpExpectedScope C C' ι' ⟨.bridge u, hval⟩ = C.scope l ∪ C'.scope l' := by
  simp only [prodScmpExpectedScope, hku, hku', hdl, ↓reduceIte]

/-- `prodScmpExpectedScope` on `.bridge u` when the left child is not disjoint from
`C.vars ∩ C'.vars`. -/
theorem prodScmpExpectedScope_bridge_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u l r : N}
    (hval : ProdScmpValid C C' ι' (.bridge u))
    (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty)
    (hku : C.kind u = .prod l r) {l' r' : N'} (hku' : C'.kind (ι'.equiv ⟨u, hu⟩).1 = .prod l' r')
    (hdl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars)) :
    prodScmpExpectedScope C C' ι' ⟨.bridge u, hval⟩ = C.scope r ∪ C'.scope r' := by
  simp only [prodScmpExpectedScope, hku, hku', hdl, ↓reduceIte]

/-- `prodScmpExpectedEval` on `.left u`. -/
theorem prodScmpExpectedEval_left (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u : N} (hval : ProdScmpValid C C' ι' (.left u))
    (x : ∀ i, Dom i) : prodScmpExpectedEval C C' ι' ⟨.left u, hval⟩ x = C.eval u x := by
  unfold prodScmpExpectedEval; rfl

/-- `prodScmpExpectedEval` on `.right u'`. -/
theorem prodScmpExpectedEval_right (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u' : N'} (hval : ProdScmpValid C C' ι' (.right u'))
    (x : ∀ i, Dom i) : prodScmpExpectedEval C C' ι' ⟨.right u', hval⟩ x = C'.eval u' x := by
  unfold prodScmpExpectedEval; rfl

/-- `prodScmpExpectedEval` on `.paired u`. -/
theorem prodScmpExpectedEval_paired (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) {u : N} (hval : ProdScmpValid C C' ι' (.paired u))
    (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty) (x : ∀ i, Dom i) :
    prodScmpExpectedEval C C' ι' ⟨.paired u, hval⟩ x =
      prodFn (C.eval u) (C'.eval (ι'.equiv ⟨u, hu⟩).1) x := by
  unfold prodScmpExpectedEval; rfl

private theorem foldr_union_const_nonempty_scmp {α : Type*} (l : List α) (hne : l ≠ [])
    (A : Finset ι) : (l.map fun _ ↦ A).foldr (· ∪ ·) ∅ = A := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, List.foldr_cons, ih (List.cons_ne_nil b bs), Finset.union_idempotent]

private theorem list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → S) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private theorem diag_mul_sum {n : ℕ} (f g : Fin n → S)
    (hdiag : ∀ i j : Fin n, i ≠ j → f i * g j = 0) :
    (∑ i : Fin n, f i) * (∑ j : Fin n, g j) = ∑ i : Fin n, f i * g i := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · intro j _ hji; exact hdiag i j hji.symm
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Scope characterization at every node of `prodScmpCircuit`. -/
theorem prodScmpCircuit_scope (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (p : ProdScmpVNode C C' ι') :
    (C.prodScmpCircuit C' hsm hsm' ι').scope p = prodScmpExpectedScope C C' ι' p := by
  set P := C.prodScmpCircuit C' hsm hsm' ι'
  induction p using P.induction_on with
  | h p ih =>
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
    · cases hku : C.kind u with
      | input s fn dep =>
        rw [P.scope_input (C.prodScmpCircuit_kind_left_input C' hsm hsm' ι' hku),
            prodScmpExpectedScope, C.scope_input hku]
      | prod l r =>
        obtain ⟨hl, hr, hk⟩ := C.prodScmpCircuit_kind_left_prod C' hsm hsm' ι' (hval := hval) hku
        have hlt := P.prod_lt _ _ _ hk
        rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedScope, prodScmpExpectedScope,
            prodScmpExpectedScope, C.scope_prod hku]
      | sum cs hne =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodScmpCircuit_kind_left_sum C' hsm hsm' ι' (hval := hval) hku
        rw [P.scope_sum hk, prodScmpExpectedScope, C.scope_sum hku]
        have hsc : csP.map P.scope = cs.map C.scope := by
          have h1 : csP.map P.scope = csP.map (fun q ↦ prodScmpExpectedScope C C' ι' q) :=
            List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
          have h2 : csP.map (fun q ↦ prodScmpExpectedScope C C' ι' q) =
              (csP.map Subtype.val).map (fun r ↦ match r with | .left v => C.scope v | _ => ∅) := by
            rw [List.map_map]
            refine List.map_congr_left fun q hq ↦ ?_
            have hmem : q.1 ∈ cs.map ProdScmpNode.left := by
              rw [← hmap]; exact List.mem_map_of_mem hq
            obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
            rcases q with ⟨q1, hqval⟩; dsimp at hv; subst hv; rfl
          rw [h1, h2, hmap]; simp
        rw [hsc]
    · cases hku' : C'.kind u' with
      | input s fn dep =>
        rw [P.scope_input (C.prodScmpCircuit_kind_right_input C' hsm hsm' ι' hku'),
            prodScmpExpectedScope, C'.scope_input hku']
      | prod l' r' =>
        obtain ⟨hl, hr, hk⟩ :=
          C.prodScmpCircuit_kind_right_prod C' hsm hsm' ι' (hval := hval) hku'
        have hlt := P.prod_lt _ _ _ hk
        rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedScope, prodScmpExpectedScope,
            prodScmpExpectedScope, C'.scope_prod hku']
      | sum cs' hne' =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodScmpCircuit_kind_right_sum C' hsm hsm' ι' (hval := hval) hku'
        rw [P.scope_sum hk, prodScmpExpectedScope, C'.scope_sum hku']
        have hsc : csP.map P.scope = cs'.map C'.scope := by
          have h1 : csP.map P.scope = csP.map (fun q ↦ prodScmpExpectedScope C C' ι' q) :=
            List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
          have h2 : csP.map (fun q ↦ prodScmpExpectedScope C C' ι' q) =
              (csP.map Subtype.val).map
                (fun r ↦ match r with | .right v' => C'.scope v' | _ => ∅) := by
            rw [List.map_map]
            refine List.map_congr_left fun q hq ↦ ?_
            have hmem : q.1 ∈ cs'.map ProdScmpNode.right := by
              rw [← hmap]; exact List.mem_map_of_mem hq
            obtain ⟨v', _, hv'⟩ := List.mem_map.mp hmem
            rcases q with ⟨q1, hqval⟩; dsimp at hv'; subst hv'; rfl
          rw [h1, h2, hmap]; simp
        rw [hsc]
    · have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
      cases hku : C.kind u with
      | input s fn dep =>
        obtain ⟨s', fn', dep', hku'⟩ := ι'.map_input ⟨u, hu⟩ s fn dep hku
        obtain ⟨d, hk⟩ :=
          C.prodScmpCircuit_kind_paired_input C' hsm hsm' ι' (hval := hval) hku hku'
        rw [P.scope_input hk, prodScmpExpectedScope_paired C C' ι' hval hu,
            C.scope_input hku, C'.scope_input hku']
      | prod l r =>
        obtain ⟨l', r', hku', hl1, _, hr1, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        by_cases hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty
        · by_cases hr : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty
          · obtain ⟨h1, h2, hk⟩ :=
              C.prodScmpCircuit_kind_paired_prod_both C' hsm hsm' ι' (hval := hval) hku hku' hl hr
            have hlt := P.prod_lt _ _ _ hk
            obtain ⟨_, heql⟩ := hl1 hl; obtain ⟨_, heqr⟩ := hr1 hr
            rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2,
                prodScmpExpectedScope_paired C C' ι' hval hu,
                prodScmpExpectedScope_paired C C' ι' h1 hl,
                prodScmpExpectedScope_paired C C' ι' h2 hr, heql, heqr,
                C.scope_prod hku, C'.scope_prod hku']
            ext i; simp only [Finset.mem_union]; tauto
          · obtain ⟨h1, h2, hk⟩ :=
              C.prodScmpCircuit_kind_paired_prod_left C' hsm hsm' ι' (hval := hval) hku hku' hl hr
            have hlt := P.prod_lt _ _ _ hk
            obtain ⟨_, heql⟩ := hl1 hl
            have hndl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) := fun hd ↦
              not_nonempty_inter_of_disjoint hd hl
            rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2,
                prodScmpExpectedScope_paired C C' ι' hval hu,
                prodScmpExpectedScope_paired C C' ι' h1 hl, prodScmpExpectedScope]
            simp only [hku, hku', hndl, ↓reduceIte, heql, C.scope_prod hku, C'.scope_prod hku']
            ext i; simp only [Finset.mem_union]; tauto
        · have hr := (nonempty_inter_left_or_right hku hu).resolve_left hl
          obtain ⟨h1, h2, hk⟩ :=
            C.prodScmpCircuit_kind_paired_prod_right C' hsm hsm' ι' (hval := hval) hku hku' hl
          have hlt := P.prod_lt _ _ _ hk
          obtain ⟨_, heqr⟩ := hr1 hr
          have hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars) := disjoint_of_not_nonempty_inter hl
          rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2,
              prodScmpExpectedScope_paired C C' ι' hval hu,
              prodScmpExpectedScope_paired C C' ι' h2 hr, prodScmpExpectedScope]
          simp only [hku, hku', hdl, ↓reduceIte, heqr, C.scope_prod hku, C'.scope_prod hku']
          ext i; simp only [Finset.mem_union]; tauto
      | sum cs hne =>
        obtain ⟨cs', hne', hlen, hku', hch, _⟩ := ι'.map_sum ⟨u, hu⟩ cs hne hku
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodScmpCircuit_kind_paired_sum C' hsm hsm' ι' (hval := hval) hku hku'
        rw [P.scope_sum hk, prodScmpExpectedScope_paired C C' ι' hval hu]
        have hsc : csP.map P.scope =
            cs.map fun _ ↦ C.scope u ∪ C'.scope (ι'.equiv ⟨u, hu⟩).1 := by
          have h1 : csP.map P.scope =
              csP.map fun _ ↦ C.scope u ∪ C'.scope (ι'.equiv ⟨u, hu⟩).1 := by
            refine List.map_congr_left fun q hq ↦ ?_
            rw [ih q (P.sum_lt _ _ _ q hk hq)]
            have hmem : q.1 ∈ cs.map ProdScmpNode.paired := by
              rw [← hmap]; exact List.mem_map_of_mem hq
            obtain ⟨v, hv, hvq⟩ := List.mem_map.mp hmem
            rcases q with ⟨q1, hqval⟩; dsimp at hvq; subst hvq
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
            have hqi := ((prodScmpValid_paired_iff C C' ι' _).mp hqval).2.1
            obtain ⟨_, heqi⟩ := hch i hqi
            rw [prodScmpExpectedScope_paired C C' ι' hqval hqi, heqi,
                C.scope_child_eq_of_smooth hsm hku (List.get_mem _ _),
                C'.scope_child_eq_of_smooth hsm' hku' (List.get_mem _ _)]
          have hlenP : csP.length = cs.length := by simpa using congrArg List.length hmap
          rw [h1, List.map_const', List.map_const', hlenP]
        rw [hsc, foldr_union_const_nonempty_scmp cs hne]
    · have hvb := (prodScmpValid_bridge_iff C C' ι' u).mp hval
      have hu := hvb.2.1.1
      cases hku : C.kind u with
      | input _ _ _ => have := hvb.2.2; rw [hku] at this; exact this.elim
      | sum _ _ => have := hvb.2.2; rw [hku] at this; exact this.elim
      | prod l r =>
        obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
        · obtain ⟨h1, h2, hk⟩ :=
            C.prodScmpCircuit_kind_bridge_left C' hsm hsm' ι' (hval := hval) hku hku' hdl
          have hlt := P.prod_lt _ _ _ hk
          rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedScope_left,
              prodScmpExpectedScope_right, prodScmpExpectedScope]
          simp only [hku, hku', hdl, ↓reduceIte]
        · obtain ⟨h1, h2, hk⟩ :=
            C.prodScmpCircuit_kind_bridge_right C' hsm hsm' ι' (hval := hval) hku hku' hdl
          have hlt := P.prod_lt _ _ _ hk
          rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedScope_left,
              prodScmpExpectedScope_right, prodScmpExpectedScope]
          simp only [hku, hku', hdl, ↓reduceIte]
    · obtain ⟨h1, h2, hk⟩ := C.prodScmpCircuit_kind_rootDisj C' hsm hsm' ι' (hval := hval)
      have hlt := P.prod_lt _ _ _ hk
      rw [P.scope_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedScope_left,
          prodScmpExpectedScope_right, prodScmpExpectedScope, vars_eq, vars_eq]

/-- Variable set of `prodScmpCircuit` equals `C.vars ∪ C'.vars`. -/
theorem prodScmpCircuit_vars (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').vars = C.vars ∪ C'.vars := by
  rw [vars_eq, C.prodScmpCircuit_scope C' hsm hsm' ι']
  by_cases hX : (C.vars ∩ C'.vars).Nonempty
  · have hr := C.prodScmpCircuit_root_nonempty C' hsm hsm' ι' hX
    rcases hrt : (C.prodScmpCircuit C' hsm hsm' ι').root with ⟨r1, hrval⟩
    rw [hrt] at hr; dsimp at hr; subst hr
    have hu := ((prodScmpValid_paired_iff C C' ι' C.root).mp hrval).2.1
    have hr' : (C'.scope C'.root ∩ (C.vars ∩ C'.vars)).Nonempty := by
      rw [← vars_eq]; convert hX using 1; ext i; simp only [Finset.mem_inter]; tauto
    rw [prodScmpExpectedScope_paired C C' ι' hrval hu, ι'.root_eq hu hr']
    dsimp only
    rw [vars_eq, vars_eq]
  · have hr := C.prodScmpCircuit_root_disjoint C' hsm hsm' ι' hX
    rcases hrt : (C.prodScmpCircuit C' hsm hsm' ι').root with ⟨r1, hrval⟩
    rw [hrt] at hr; dsimp at hr; subst hr
    rfl

/-- `prodScmpCircuit` always satisfies `HasBoundedScopes`. -/
theorem prodScmpCircuit_hasBoundedScopes (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').HasBoundedScopes := by
  rw [hasBoundedScopes_iff]
  intro p
  rw [C.prodScmpCircuit_scope C' hsm hsm' ι', C.prodScmpCircuit_vars C' hsm hsm' ι']
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
  · rw [prodScmpExpectedScope_left]
    exact ((prodScmpValid_left_iff C C' ι' u).mp hval).1.trans Finset.subset_union_left
  · rw [prodScmpExpectedScope_right]
    exact ((prodScmpValid_right_iff C C' ι' u').mp hval).1.trans Finset.subset_union_right
  · have hv := (prodScmpValid_paired_iff C C' ι' u).mp hval
    rw [prodScmpExpectedScope_paired C C' ι' hval hv.2.1]
    exact Finset.union_subset_union hv.1 (hv.2.2 hv.2.1)
  · have hv := (prodScmpValid_bridge_iff C C' ι' u).mp hval
    cases hku : C.kind u with
    | input _ _ _ => have := hv.2.2; rw [hku] at this; exact this.elim
    | sum _ _ => have := hv.2.2; rw [hku] at this; exact this.elim
    | prod l r =>
      obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hv.2.1.1⟩ l r hku
      simp only [prodScmpExpectedScope, hku, hku']
      split_ifs
      · exact Finset.union_subset_union ((C.scope_left_subset_prod hku).trans hv.1)
          ((C'.scope_left_subset_prod hku').trans (hv.2.1.2 hv.2.1.1))
      · exact Finset.union_subset_union ((C.scope_right_subset_prod hku).trans hv.1)
          ((C'.scope_right_subset_prod hku').trans (hv.2.1.2 hv.2.1.1))
  · exact Finset.Subset.rfl

/-- Evaluation correctness at every node of `prodScmpCircuit`. -/
theorem prodScmpCircuit_eval (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (p : ProdScmpVNode C C' ι') (x : ∀ i, Dom i) :
    (C.prodScmpCircuit C' hsm hsm' ι').eval p x = prodScmpExpectedEval C C' ι' p x := by
  set P := C.prodScmpCircuit C' hsm hsm' ι'
  induction p using P.induction_on with
  | h p ih =>
    rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
    · cases hku : C.kind u with
      | input s fn dep =>
        rw [P.eval_input (C.prodScmpCircuit_kind_left_input C' hsm hsm' ι' hku),
            prodScmpExpectedEval, C.eval_input hku]
      | prod l r =>
        obtain ⟨hl, hr, hk⟩ := C.prodScmpCircuit_kind_left_prod C' hsm hsm' ι' (hval := hval) hku
        have hlt := P.prod_lt _ _ _ hk
        rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedEval, prodScmpExpectedEval,
            prodScmpExpectedEval, C.eval_prod hku]
      | sum cs hne =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodScmpCircuit_kind_left_sum C' hsm hsm' ι' (hval := hval) hku
        rw [P.eval_sum hk, prodScmpExpectedEval, C.eval_sum hku]; congr 1
        have h1 : csP.map (fun q ↦ P.eval q x) =
            csP.map (fun q ↦ prodScmpExpectedEval C C' ι' q x) :=
          List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
        have h2 : csP.map (fun q ↦ prodScmpExpectedEval C C' ι' q x) =
            (csP.map Subtype.val).map (fun r ↦ match r with | .left v => C.eval v x | _ => 0) := by
          rw [List.map_map]
          refine List.map_congr_left fun q hq ↦ ?_
          have hmem : q.1 ∈ cs.map ProdScmpNode.left := by
            rw [← hmap]; exact List.mem_map_of_mem hq
          obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
          rcases q with ⟨q1, hqval⟩; dsimp at hv; subst hv; rfl
        rw [h1, h2, hmap]; simp
    · cases hku' : C'.kind u' with
      | input s fn dep =>
        rw [P.eval_input (C.prodScmpCircuit_kind_right_input C' hsm hsm' ι' hku'),
            prodScmpExpectedEval, C'.eval_input hku']
      | prod l' r' =>
        obtain ⟨hl, hr, hk⟩ :=
          C.prodScmpCircuit_kind_right_prod C' hsm hsm' ι' (hval := hval) hku'
        have hlt := P.prod_lt _ _ _ hk
        rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedEval, prodScmpExpectedEval,
            prodScmpExpectedEval, C'.eval_prod hku']
      | sum cs' hne' =>
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodScmpCircuit_kind_right_sum C' hsm hsm' ι' (hval := hval) hku'
        rw [P.eval_sum hk, prodScmpExpectedEval, C'.eval_sum hku']; congr 1
        have h1 : csP.map (fun q ↦ P.eval q x) =
            csP.map (fun q ↦ prodScmpExpectedEval C C' ι' q x) :=
          List.map_congr_left fun q hq ↦ ih q (P.sum_lt _ _ _ q hk hq)
        have h2 : csP.map (fun q ↦ prodScmpExpectedEval C C' ι' q x) =
            (csP.map Subtype.val).map
              (fun r ↦ match r with | .right v' => C'.eval v' x | _ => 0) := by
          rw [List.map_map]
          refine List.map_congr_left fun q hq ↦ ?_
          have hmem : q.1 ∈ cs'.map ProdScmpNode.right := by
            rw [← hmap]; exact List.mem_map_of_mem hq
          obtain ⟨v', _, hv'⟩ := List.mem_map.mp hmem
          rcases q with ⟨q1, hqval⟩; dsimp at hv'; subst hv'; rfl
        rw [h1, h2, hmap]; simp
    · have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
      cases hku : C.kind u with
      | input s fn dep =>
        obtain ⟨s', fn', dep', hku'⟩ := ι'.map_input ⟨u, hu⟩ s fn dep hku
        obtain ⟨d, hk⟩ :=
          C.prodScmpCircuit_kind_paired_input C' hsm hsm' ι' (hval := hval) hku hku'
        rw [P.eval_input hk, prodScmpExpectedEval_paired C C' ι' hval hu, prodFn_eq, prodFn_eq,
            C.eval_input hku, C'.eval_input hku']
      | prod l r =>
        obtain ⟨l', r', hku', hl1, _, hr1, _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        by_cases hl : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty
        · by_cases hr : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty
          · obtain ⟨h1, h2, hk⟩ :=
              C.prodScmpCircuit_kind_paired_prod_both C' hsm hsm' ι' (hval := hval) hku hku' hl hr
            have hlt := P.prod_lt _ _ _ hk
            obtain ⟨_, heql⟩ := hl1 hl; obtain ⟨_, heqr⟩ := hr1 hr
            rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2,
                prodScmpExpectedEval_paired C C' ι' hval hu,
                prodScmpExpectedEval_paired C C' ι' h1 hl,
                prodScmpExpectedEval_paired C C' ι' h2 hr, heql, heqr, prodFn_eq, prodFn_eq,
                prodFn_eq, C.eval_prod hku, C'.eval_prod hku']; ac_rfl
          · obtain ⟨h1, h2, hk⟩ :=
              C.prodScmpCircuit_kind_paired_prod_left C' hsm hsm' ι' (hval := hval) hku hku' hl hr
            have hlt := P.prod_lt _ _ _ hk
            obtain ⟨_, heql⟩ := hl1 hl
            have hndl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) := fun hd ↦
              not_nonempty_inter_of_disjoint hd hl
            rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2,
                prodScmpExpectedEval_paired C C' ι' hval hu,
                prodScmpExpectedEval_paired C C' ι' h1 hl, prodScmpExpectedEval]
            simp only [hku, hku', hndl, ↓reduceIte, heql, prodFn_eq,
              C.eval_prod hku, C'.eval_prod hku']; ac_rfl
        · have hr := (nonempty_inter_left_or_right hku hu).resolve_left hl
          obtain ⟨h1, h2, hk⟩ :=
            C.prodScmpCircuit_kind_paired_prod_right C' hsm hsm' ι' (hval := hval) hku hku' hl
          have hlt := P.prod_lt _ _ _ hk
          obtain ⟨_, heqr⟩ := hr1 hr
          have hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars) := disjoint_of_not_nonempty_inter hl
          rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2,
              prodScmpExpectedEval_paired C C' ι' hval hu,
              prodScmpExpectedEval_paired C C' ι' h2 hr, prodScmpExpectedEval]
          simp only [hku, hku', hdl, ↓reduceIte, heqr, prodFn_eq,
            C.eval_prod hku, C'.eval_prod hku']; ac_rfl
      | sum cs hne =>
        obtain ⟨cs', hne', hlen, hku', hch, hdisj⟩ := ι'.map_sum ⟨u, hu⟩ cs hne hku
        obtain ⟨csP, hneP, hk, hmap⟩ :=
          C.prodScmpCircuit_kind_paired_sum C' hsm hsm' ι' (hval := hval) hku hku'
        rw [P.eval_sum hk, prodScmpExpectedEval_paired C C' ι' hval hu, prodFn_eq,
            C.eval_sum hku, C'.eval_sum hku']
        have hlenP : csP.length = cs.length := by simpa using congrArg List.length hmap
        rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
        have hsum' : ∑ j : Fin cs'.length, C'.eval (cs'.get j) x =
            ∑ j : Fin cs.length, C'.eval (cs'.get (j.cast hlen)) x :=
          Fintype.sum_equiv (Fin.castOrderIso hlen).symm.toEquiv _ _ fun j ↦ by simp
        rw [hsum', diag_mul_sum]
        · refine Fintype.sum_equiv (Fin.castOrderIso hlenP).toEquiv _ _ fun i ↦ ?_
          rw [ih _ (P.sum_lt _ _ _ _ hk (List.get_mem csP i))]
          have hval_i : (csP.get i).1 = .paired (cs.get (i.cast hlenP)) := by
            have hget := congrArg (fun l ↦ l[i.1]?) hmap
            have hi1 : i.1 < csP.length := i.2
            have hi2 : i.1 < cs.length := hlenP ▸ i.2
            simpa [hi1, hi2] using hget
          rcases hget : csP.get i with ⟨q1, hqval⟩
          rw [hget] at hval_i; dsimp at hval_i; subst hval_i
          have hqi := ((prodScmpValid_paired_iff C C' ι' _).mp hqval).2.1
          obtain ⟨_, heqi⟩ := hch (i.cast hlenP) hqi
          have heqi' : (ι'.equiv ⟨cs[i.1], hqi⟩).1 = cs'.get ((i.cast hlenP).cast hlen) :=
            congrArg Subtype.val heqi
          rw [prodScmpExpectedEval_paired C C' ι' hqval hqi, prodFn_eq, heqi']
          rfl
        · intro i j hij
          by_cases h0 : C.eval (cs.get i) x = 0
          · rw [h0, zero_mul]
          · rw [hdisj i j hij x x (fun _ _ ↦ rfl) h0, mul_zero]
    · have hvb := (prodScmpValid_bridge_iff C C' ι' u).mp hval
      have hu := hvb.2.1.1
      cases hku : C.kind u with
      | input _ _ _ => have := hvb.2.2; rw [hku] at this; exact this.elim
      | sum _ _ => have := hvb.2.2; rw [hku] at this; exact this.elim
      | prod l r =>
        obtain ⟨l', r', hku', _⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
        by_cases hdl : Disjoint (C.scope l) (C.vars ∩ C'.vars)
        · obtain ⟨h1, h2, hk⟩ :=
            C.prodScmpCircuit_kind_bridge_left C' hsm hsm' ι' (hval := hval) hku hku' hdl
          have hlt := P.prod_lt _ _ _ hk
          rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedEval_left,
              prodScmpExpectedEval_right, prodScmpExpectedEval]
          simp only [hku, hku', hdl, ↓reduceIte, prodFn_eq]
        · obtain ⟨h1, h2, hk⟩ :=
            C.prodScmpCircuit_kind_bridge_right C' hsm hsm' ι' (hval := hval) hku hku' hdl
          have hlt := P.prod_lt _ _ _ hk
          rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedEval_left,
              prodScmpExpectedEval_right, prodScmpExpectedEval]
          simp only [hku, hku', hdl, ↓reduceIte, prodFn_eq]
    · obtain ⟨h1, h2, hk⟩ := C.prodScmpCircuit_kind_rootDisj C' hsm hsm' ι' (hval := hval)
      have hlt := P.prod_lt _ _ _ hk
      rw [P.eval_prod hk, ih _ hlt.1, ih _ hlt.2, prodScmpExpectedEval_left,
          prodScmpExpectedEval_right, prodScmpExpectedEval, prodFn_eq, evalRoot_eq, evalRoot_eq]

/-- Root evaluation of `prodScmpCircuit` equals `prodFn C.evalRoot C'.evalRoot`. -/
theorem prodScmpCircuit_evalRoot (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) (x : ∀ i, Dom i) :
    (C.prodScmpCircuit C' hsm hsm' ι').evalRoot x = prodFn C.evalRoot C'.evalRoot x := by
  rw [evalRoot_eq, C.prodScmpCircuit_eval C' hsm hsm' ι']
  by_cases hX : (C.vars ∩ C'.vars).Nonempty
  · have hr := C.prodScmpCircuit_root_nonempty C' hsm hsm' ι' hX
    rcases hrt : (C.prodScmpCircuit C' hsm hsm' ι').root with ⟨r1, hrval⟩
    rw [hrt] at hr; dsimp at hr; subst hr
    have hu := ((prodScmpValid_paired_iff C C' ι' C.root).mp hrval).2.1
    have hr' : (C'.scope C'.root ∩ (C.vars ∩ C'.vars)).Nonempty := by
      rw [← vars_eq]; convert hX using 1; ext i; simp only [Finset.mem_inter]; tauto
    rw [prodScmpExpectedEval_paired C C' ι' hrval hu, ι'.root_eq hu hr', prodFn_eq, prodFn_eq,
        evalRoot_eq, evalRoot_eq]
  · have hr := C.prodScmpCircuit_root_disjoint C' hsm hsm' ι' hX
    rcases hrt : (C.prodScmpCircuit C' hsm hsm' ι').root with ⟨r1, hrval⟩
    rw [hrt] at hr; dsimp at hr; subst hr
    rfl

/-! ## Structural Properties and Complexity Bounds -/

/-- Smoothness of `prodScmpCircuit`. -/
theorem prodScmpCircuit_isSmooth (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsSmooth := by
  rw [isSmooth_iff]
  intro p csP hneP hk v hv w hw
  rw [C.prodScmpCircuit_scope C' hsm hsm' ι', C.prodScmpCircuit_scope C' hsm hsm' ι']
  rcases C.prodScmpCircuit_kind_sum_cases C' hsm hsm' ι' hk with
    ⟨u, cs, hne, _, hku, hmap⟩ | ⟨u', cs', hne', _, hku', hmap⟩ |
    ⟨u, cs, hne, hp, hku, hmap⟩
  · have hv' : v.1 ∈ cs.map ProdScmpNode.left := by rw [← hmap]; exact List.mem_map_of_mem hv
    have hw' : w.1 ∈ cs.map ProdScmpNode.left := by rw [← hmap]; exact List.mem_map_of_mem hw
    obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp hv'
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp hw'
    rcases v with ⟨v1, hvv⟩; rcases w with ⟨w1, hww⟩; dsimp at hv_eq hw_eq; subst hv_eq hw_eq
    rw [prodScmpExpectedScope_left, prodScmpExpectedScope_left]
    exact (isSmooth_iff C).mp hsm u cs hne hku v₀ hv₀ w₀ hw₀
  · have hv' : v.1 ∈ cs'.map ProdScmpNode.right := by rw [← hmap]; exact List.mem_map_of_mem hv
    have hw' : w.1 ∈ cs'.map ProdScmpNode.right := by rw [← hmap]; exact List.mem_map_of_mem hw
    obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp hv'
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp hw'
    rcases v with ⟨v1, hvv⟩; rcases w with ⟨w1, hww⟩; dsimp at hv_eq hw_eq; subst hv_eq hw_eq
    rw [prodScmpExpectedScope_right, prodScmpExpectedScope_right]
    exact (isSmooth_iff C').mp hsm' u' cs' hne' hku' v₀ hv₀ w₀ hw₀
  · have hu := ((prodScmpValid_paired_iff C C' ι' u).mp (hp ▸ p.2)).2.1
    obtain ⟨cs', hne', _, hku', hch, _⟩ := ι'.map_sum ⟨u, hu⟩ cs hne hku
    have hv' : v.1 ∈ cs.map ProdScmpNode.paired := by rw [← hmap]; exact List.mem_map_of_mem hv
    have hw' : w.1 ∈ cs.map ProdScmpNode.paired := by rw [← hmap]; exact List.mem_map_of_mem hw
    obtain ⟨v₀, hv₀, hv_eq⟩ := List.mem_map.mp hv'
    obtain ⟨w₀, hw₀, hw_eq⟩ := List.mem_map.mp hw'
    rcases v with ⟨v1, hvv⟩; rcases w with ⟨w1, hww⟩; dsimp at hv_eq hw_eq; subst hv_eq hw_eq
    obtain ⟨iv, rfl⟩ := List.mem_iff_get.mp hv₀
    obtain ⟨iw, rfl⟩ := List.mem_iff_get.mp hw₀
    have hvi := ((prodScmpValid_paired_iff C C' ι' _).mp hvv).2.1
    have hwi := ((prodScmpValid_paired_iff C C' ι' _).mp hww).2.1
    obtain ⟨_, heqv⟩ := hch iv hvi; obtain ⟨_, heqw⟩ := hch iw hwi
    rw [prodScmpExpectedScope_paired C C' ι' hvv hvi,
        prodScmpExpectedScope_paired C C' ι' hww hwi, heqv, heqw,
        (isSmooth_iff C).mp hsm u cs hne hku _ (List.get_mem _ _) _ (List.get_mem _ _),
        (isSmooth_iff C').mp hsm' _ cs' hne' hku' _ (List.get_mem _ _) _ (List.get_mem _ _)]

/-- Decomposability of `prodScmpCircuit` (applying Lemma 1 `decomposability_of_product`). -/
theorem prodScmpCircuit_isDecomposable (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hsm' : C'.IsSmooth) (hdec' : C'.IsDecomposable)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsDecomposable := by
  rw [isDecomposable_iff]
  intro p pl pr hk
  rw [C.prodScmpCircuit_scope C' hsm hsm' ι', C.prodScmpCircuit_scope C' hsm hsm' ι']
  rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
    ⟨u, l, r, _, hku, hl, hr⟩ | ⟨u', l', r', _, hku', hl, hr⟩ |
    ⟨u, hu, l, r, l', r', hp, hku, hku', hcase⟩ |
    ⟨u, hu, l, r, l', r', hp, hku, hku', hcase⟩ | ⟨_, hdisj, hl, hr⟩
  · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
    rw [prodScmpExpectedScope_left, prodScmpExpectedScope_left]
    exact (isDecomposable_iff C).mp hdec u l r hku
  · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
    rw [prodScmpExpectedScope_right, prodScmpExpectedScope_right]
    exact (isDecomposable_iff C').mp hdec' u' l' r' hku'
  · have hvp := (prodScmpValid_paired_iff C C' ι' u).mp (hp ▸ p.2)
    obtain ⟨_, _, hk1, hl1, hl2, hr1, hr2⟩ := ι'.map_prod ⟨u, hu⟩ l r hku
    rw [hku'] at hk1; cases hk1
    have hinter : (C.scope l ∪ C.scope r) ∩ (C'.scope l' ∪ C'.scope r') ⊆ C.vars ∩ C'.vars := by
      rw [← C.scope_prod hku, ← C'.scope_prod hku']
      exact Finset.inter_subset_inter hvp.1 (hvp.2.2 hu)
    have hdecom : ∀ (hlX : C.scope l ∩ (C.vars ∩ C'.vars) = C'.scope l' ∩ (C.vars ∩ C'.vars))
        (hrX : C.scope r ∩ (C.vars ∩ C'.vars) = C'.scope r' ∩ (C.vars ∩ C'.vars)),
        Disjoint (C.scope l ∪ C'.scope l') (C.scope r ∪ C'.scope r') := fun hlX hrX ↦
      decomposability_of_product ((isDecomposable_iff C).mp hdec u l r hku)
        ((isDecomposable_iff C').mp hdec' _ l' r' hku') hinter hlX hrX
    rcases hcase with ⟨hlne, hrne, hl, hr⟩ | ⟨hlne, hdr, hl, hr⟩ | ⟨hdl, hrne, hl, hr⟩
    · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
      obtain ⟨_, heql⟩ := hl1 hlne; obtain ⟨_, heqr⟩ := hr1 hrne
      have hlX := ι'.scope_eq ⟨l, hlne⟩; rw [heql] at hlX
      have hrX := ι'.scope_eq ⟨r, hrne⟩; rw [heqr] at hrX
      rw [prodScmpExpectedScope_paired C C' ι' hvl hlne,
          prodScmpExpectedScope_paired C C' ι' hvr hrne, heql, heqr]
      exact hdecom hlX hrX
    · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
      obtain ⟨_, heql⟩ := hl1 hlne
      have hlX := ι'.scope_eq ⟨l, hlne⟩; rw [heql] at hlX
      have hrX : C.scope r ∩ (C.vars ∩ C'.vars) = C'.scope r' ∩ (C.vars ∩ C'.vars) := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdr]
        exact (Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
          not_nonempty_inter_of_disjoint hdr (hr2 hne).1).symm
      have hndl : ¬Disjoint (C.scope l) (C.vars ∩ C'.vars) :=
        fun hd ↦ not_nonempty_inter_of_disjoint hd hlne
      rw [prodScmpExpectedScope_paired C C' ι' hvl hlne, prodScmpExpectedScope]
      simp only [hku, hku', hndl, ↓reduceIte, heql]
      exact hdecom hlX hrX
    · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
      obtain ⟨_, heqr⟩ := hr1 hrne
      have hlX : C.scope l ∩ (C.vars ∩ C'.vars) = C'.scope l' ∩ (C.vars ∩ C'.vars) := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdl]
        exact (Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
          not_nonempty_inter_of_disjoint hdl (hl2 hne).1).symm
      have hrX := ι'.scope_eq ⟨r, hrne⟩; rw [heqr] at hrX
      rw [prodScmpExpectedScope_paired C C' ι' hvr hrne, prodScmpExpectedScope]
      simp only [hku, hku', hdl, ↓reduceIte, heqr]
      exact hdecom hlX hrX
  · have hvb := (prodScmpValid_bridge_iff C C' ι' u).mp (hp ▸ p.2)
    rcases hcase with ⟨hdl, hl, hr⟩ | ⟨_, hdr, hl, hr⟩
    · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
      rw [prodScmpExpectedScope_left, prodScmpExpectedScope_right, Finset.disjoint_left]
      intro v hvl' hvr'
      exact Finset.disjoint_left.mp hdl hvl'
        (Finset.mem_inter.mpr ⟨(C.scope_left_subset_prod hku).trans hvb.1 hvl',
          (C'.scope_left_subset_prod hku').trans (hvb.2.1.2 hu) hvr'⟩)
    · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
      rw [prodScmpExpectedScope_left, prodScmpExpectedScope_right, Finset.disjoint_left]
      intro v hvl' hvr'
      exact Finset.disjoint_left.mp hdr hvl'
        (Finset.mem_inter.mpr ⟨(C.scope_right_subset_prod hku).trans hvb.1 hvl',
          (C'.scope_right_subset_prod hku').trans (hvb.2.1.2 hu) hvr'⟩)
  · rcases pl with ⟨_, hvl⟩; rcases pr with ⟨_, hvr⟩; dsimp at hl hr; subst hl hr
    rw [prodScmpExpectedScope_left, prodScmpExpectedScope_right, ← vars_eq, ← vars_eq]
    exact hdisj

/-- `prodScmpCircuit` preserves univariate/constant input nodes. -/
theorem prodScmpCircuit_isUnivariate (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    (huni : C.IsUnivariate) (huni' : C'.IsUnivariate) :
    (C.prodScmpCircuit C' hsm hsm' ι').IsUnivariate := by
  rw [isUnivariate_iff]
  intro p s fn dep hk
  rcases C.prodScmpCircuit_kind_input_cases C' hsm hsm' ι' hk with
    ⟨u, _, hku⟩ | ⟨u', _, hku'⟩ | ⟨u, hu, s₁, fn₁, dep₁, s₂, fn₂, dep₂, _, hku, hku', rfl⟩
  · exact (isUnivariate_iff C).mp huni u s fn dep hku
  · exact (isUnivariate_iff C').mp huni' u' s fn dep hku'
  · have hc1 := (isUnivariate_iff C).mp huni u s₁ fn₁ dep₁ hku
    have hc2 := (isUnivariate_iff C').mp huni' _ s₂ fn₂ dep₂ hku'
    have ⟨v, hv⟩ := hu
    have hv1 : v ∈ s₁ := by rw [← C.scope_input hku]; exact (Finset.mem_inter.mp hv).1
    have hv2 : v ∈ s₂ := by
      rw [← C'.scope_input hku']
      exact (Finset.mem_inter.mp (ι'.scope_eq ⟨u, hu⟩ ▸ hv)).1
    have hs1 : s₁ = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv1, fun w hw ↦ Finset.card_le_one.mp hc1 w hw v hv1⟩
    have hs2 : s₂ = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv2, fun w hw ↦ Finset.card_le_one.mp hc2 w hw v hv2⟩
    rw [hs1, hs2]; simp

/-- Linear edge bound `|PROD-SCMP(C, C')| ≤ 3 * |C| + |C'| + 2` (hence `O(max(|C|, |C'|))`). -/
theorem prodScmpCircuit_numEdges_le (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').numEdges ≤ 3 * C.numEdges + C'.numEdges + 2 := by
  classical
  set P := C.prodScmpCircuit C' hsm hsm' ι'
  let ub : ProdScmpNode N N' → ℕ
    | .left u => C.outDegree u
    | .right u' => C'.outDegree u'
    | .paired u => C.outDegree u
    | .bridge u => C.outDegree u
    | .rootDisj => 2
  have hle : ∀ p : ProdScmpVNode C C' ι', P.outDegree p ≤ ub p.1 := by
    intro p
    cases hk : P.kind p with
    | input s fn dep => rw [P.outDegree_input hk]; exact Nat.zero_le _
    | prod pl pr =>
      rw [P.outDegree_prod hk]
      rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
        ⟨u, l, r, hp, hku, _, _⟩ | ⟨u', l', r', hp, hku', _, _⟩ |
        ⟨u, _, _, _, _, _, hp, hku, _, _⟩ | ⟨u, _, _, _, _, _, hp, hku, _, _⟩ | ⟨hp, _, _, _⟩
      · rw [hp]; dsimp only [ub]; rw [C.outDegree_prod hku]
      · rw [hp]; dsimp only [ub]; rw [C'.outDegree_prod hku']
      · rw [hp]; dsimp only [ub]; rw [C.outDegree_prod hku]
      · rw [hp]; dsimp only [ub]; rw [C.outDegree_prod hku]
      · rw [hp]
    | sum csP hneP =>
      rw [P.outDegree_sum hk]
      rcases C.prodScmpCircuit_kind_sum_cases C' hsm hsm' ι' hk with
        ⟨u, cs, hne, hp, hku, hmap⟩ | ⟨u', cs', hne', hp, hku', hmap⟩ |
        ⟨u, cs, hne, hp, hku, hmap⟩
      · have hlen : csP.length = cs.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C.outDegree_sum hku]
      · have hlen : csP.length = cs'.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C'.outDegree_sum hku']
      · have hlen : csP.length = cs.length := by simpa using congrArg List.length hmap
        rw [hp, hlen]; dsimp only [ub]; rw [C.outDegree_sum hku]
  have hsum_sub : P.numEdges ≤ ∑ q : ProdScmpNode N N', ub q := by
    rw [numEdges_eq]
    calc ∑ p : ProdScmpVNode C C' ι', P.outDegree p
        ≤ ∑ p : ProdScmpVNode C C' ι', ub p.1 := Finset.sum_le_sum fun p _ ↦ hle p
      _ = ∑ q ∈ Finset.univ.filter (ProdScmpValid C C' ι'), ub q :=
          (Finset.sum_subtype (Finset.univ.filter (ProdScmpValid C C' ι'))
            (fun q ↦ by simp) ub).symm
      _ ≤ ∑ q : ProdScmpNode N N', ub q :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_eq : ∑ q : ProdScmpNode N N', ub q = 3 * C.numEdges + C'.numEdges + 2 := by
    rw [Fintype.sum_equiv (prodScmpNodeEquiv N N') ub
      (fun s ↦ ub ((prodScmpNodeEquiv N N').symm s)) (fun p ↦ by simp)]
    have hdef : (default : Unit) = () := rfl
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, hdef, prodScmpNodeEquiv_symm_inl,
      prodScmpNodeEquiv_symm_inr_inl, prodScmpNodeEquiv_symm_paired,
      prodScmpNodeEquiv_symm_bridge, prodScmpNodeEquiv_symm_rootDisj, ub, ← numEdges_eq]
    ring
  omega

/-- Linear node bound `≤ 3 * C.numNodes + C'.numNodes + 1` for `prodScmpCircuit`. -/
theorem prodScmpCircuit_numNodes_le (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').numNodes ≤ 3 * C.numNodes + C'.numNodes + 1 := by
  rw [numNodes_eq, numNodes_eq, numNodes_eq]
  calc Fintype.card (ProdScmpVNode C C' ι')
      ≤ Fintype.card (ProdScmpNode N N') := Fintype.card_subtype_le _
    _ = Fintype.card (N ⊕ N' ⊕ N ⊕ N ⊕ Unit) := Fintype.card_congr (prodScmpNodeEquiv N N')
    _ = 3 * Fintype.card N + Fintype.card N' + 1 := by
        simp [Fintype.card_sum]; omega

/-! ## `(5.10)` Support-Compatibility Preservation and Theorem 3 -/

private theorem prodScmp_inter_eq_left {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)} {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    {u : N} (hu : (C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty) :
    (C.scope u ∪ C'.scope (ι'.equiv ⟨u, hu⟩).1) ∩ X = C.scope u ∩ X := by
  have heq := ι'.scope_eq ⟨u, hu⟩
  rw [Finset.union_inter_distrib_right]
  have hsub : C'.scope (ι'.equiv ⟨u, hu⟩).1 ∩ X = C.scope u ∩ X := by
    ext i; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hi2, hiX⟩
      exact ⟨(Finset.mem_inter.mp (heq.symm ▸ Finset.mem_inter.mpr ⟨hi2, hX hiX⟩)).1, hiX⟩
    · rintro ⟨hi1, hiX⟩
      exact ⟨(Finset.mem_inter.mp (heq ▸ Finset.mem_inter.mpr ⟨hi1, hX hiX⟩)).1, hiX⟩
  rw [hsub, Finset.union_idempotent]

private theorem prodScmp_not_nonempty_of_non_paired
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hsm : C.IsSmooth} {hsm' : C'.IsSmooth} {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)}
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (p : ProdScmpVNode C C' ι')
    (hne : ((C.prodScmpCircuit C' hsm hsm' ι').scope p ∩ X).Nonempty)
    (hnp : ∀ u, p.1 ≠ .paired u) : False := by
  rw [C.prodScmpCircuit_scope C' hsm hsm' ι'] at hne
  rcases p with ⟨⟨u⟩ | ⟨u'⟩ | ⟨u⟩ | ⟨u⟩ | ⟨⟩, hval⟩
  · have hv := (prodScmpValid_left_iff C C' ι' u).mp hval
    rw [prodScmpExpectedScope_left] at hne
    obtain ⟨v, hv'⟩ := hne
    exact Finset.disjoint_left.mp (hv.2.mono_right hX)
      (Finset.mem_inter.mp hv').1 (Finset.mem_inter.mp hv').2
  · have hv := (prodScmpValid_right_iff C C' ι' u').mp hval
    rw [prodScmpExpectedScope_right] at hne
    obtain ⟨v, hv'⟩ := hne
    exact Finset.disjoint_left.mp (hv.2.mono_right hX)
      (Finset.mem_inter.mp hv').1 (Finset.mem_inter.mp hv').2
  · exact hnp u rfl
  · have hv := (prodScmpValid_bridge_iff C C' ι' u).mp hval
    cases hku : C.kind u with
    | input _ _ _ => have := hv.2.2; rw [hku] at this; exact this
    | sum _ _ => have := hv.2.2; rw [hku] at this; exact this
    | prod l r =>
      obtain ⟨l', r', hku', _, hl2, _, hr2⟩ := ι'.map_prod ⟨u, hv.2.1.1⟩ l r hku
      simp only [prodScmpExpectedScope, hku, hku'] at hne
      split_ifs at hne with hdl
      · have hdl' : Disjoint (C'.scope l') (C.vars ∩ C'.vars) :=
          disjoint_of_not_nonempty_inter fun h ↦ not_nonempty_inter_of_disjoint hdl (hl2 h).1
        obtain ⟨v, hv'⟩ := hne
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hv').1 with h1 | h2
        · exact Finset.disjoint_left.mp (hdl.mono_right hX) h1 (Finset.mem_inter.mp hv').2
        · exact Finset.disjoint_left.mp (hdl'.mono_right hX) h2 (Finset.mem_inter.mp hv').2
      · have hdr : Disjoint (C.scope r) (C.vars ∩ C'.vars) := by
          have := hv.2.2; rw [hku] at this; exact this.resolve_left hdl
        have hdr' : Disjoint (C'.scope r') (C.vars ∩ C'.vars) :=
          disjoint_of_not_nonempty_inter fun h ↦ not_nonempty_inter_of_disjoint hdr (hr2 h).1
        obtain ⟨v, hv'⟩ := hne
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hv').1 with h1 | h2
        · exact Finset.disjoint_left.mp (hdr.mono_right hX) h1 (Finset.mem_inter.mp hv').2
        · exact Finset.disjoint_left.mp (hdr'.mono_right hX) h2 (Finset.mem_inter.mp hv').2
  · have hdisj := (prodScmpValid_rootDisj_iff C C' ι').mp hval
    obtain ⟨v, hv'⟩ := hne
    have hvX := hX (Finset.mem_inter.mp hv').2
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_inter.mp hvX).1 (Finset.mem_inter.mp hvX).2

private def prodScmpNodeEquivX (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (hb : C.HasBoundedScopes) (hb' : C'.HasBoundedScopes)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars) :
    { p : ProdScmpVNode C C' ι' // ((C.prodScmpCircuit C' hsm hsm' ι').scope p ∩ X).Nonempty } ≃
      { u : N // (C.scope u ∩ X).Nonempty } where
  toFun
    | ⟨⟨.paired u, hval⟩, hne⟩ =>
      ⟨u, by
        have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
        rw [C.prodScmpCircuit_scope C' hsm hsm' ι',
            prodScmpExpectedScope_paired C C' ι' hval hu, prodScmp_inter_eq_left hX hu] at hne
        exact hne⟩
    | ⟨⟨.left u, hval⟩, hne⟩ =>
      (prodScmp_not_nonempty_of_non_paired hX ⟨.left u, hval⟩ hne (fun _ h ↦ by cases h)).elim
    | ⟨⟨.right u', hval⟩, hne⟩ =>
      (prodScmp_not_nonempty_of_non_paired hX ⟨.right u', hval⟩ hne (fun _ h ↦ by cases h)).elim
    | ⟨⟨.bridge u, hval⟩, hne⟩ =>
      (prodScmp_not_nonempty_of_non_paired hX ⟨.bridge u, hval⟩ hne (fun _ h ↦ by cases h)).elim
    | ⟨⟨.rootDisj, hval⟩, hne⟩ =>
      (prodScmp_not_nonempty_of_non_paired hX ⟨.rootDisj, hval⟩ hne (fun _ h ↦ by cases h)).elim
  invFun u :=
    have hu : (C.scope u.1 ∩ (C.vars ∩ C'.vars)).Nonempty :=
      u.2.mono (Finset.inter_subset_inter Finset.Subset.rfl hX)
    have hval : ProdScmpValid C C' ι' (.paired u.1) :=
      (prodScmpValid_paired_iff C C' ι' u.1).mpr
        ⟨(hasBoundedScopes_iff C).mp hb u.1, hu,
         fun hu' ↦ (hasBoundedScopes_iff C').mp hb' (ι'.equiv ⟨u.1, hu'⟩).1⟩
    ⟨⟨.paired u.1, hval⟩, by
      rw [C.prodScmpCircuit_scope C' hsm hsm' ι', prodScmpExpectedScope_paired C C' ι' hval hu,
          prodScmp_inter_eq_left hX hu]
      exact u.2⟩
  left_inv p := by
    rcases p with ⟨⟨q1, hval⟩, hne⟩
    cases q1 with
    | paired u => ext; rfl
    | left u => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.left u, hval⟩ hne
        (fun _ h ↦ by cases h)).elim
    | right u' => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.right u', hval⟩ hne
        (fun _ h ↦ by cases h)).elim
    | bridge u => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.bridge u, hval⟩ hne
        (fun _ h ↦ by cases h)).elim
    | rootDisj => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.rootDisj, hval⟩ hne
        (fun _ h ↦ by cases h)).elim
  right_inv u := by ext; rfl

private theorem prodScmpNodeEquivX_paired {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S N'}
    {hsm : C.IsSmooth} {hsm' : C'.IsSmooth}
    {hb : C.HasBoundedScopes} {hb' : C'.HasBoundedScopes}
    {ι' : C.XSupportIso C' (C.vars ∩ C'.vars)} {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (p : { p : ProdScmpVNode C C' ι' //
      ((C.prodScmpCircuit C' hsm hsm' ι').scope p ∩ X).Nonempty }) :
    ∃ (u : N) (hval : ProdScmpValid C C' ι' (.paired u)),
      p.1 = ⟨.paired u, hval⟩ ∧
      (prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX p).1 = u := by
  rcases p with ⟨⟨q1, hval⟩, hne⟩
  cases q1 with
  | paired u => exact ⟨u, hval, rfl, rfl⟩
  | left u => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.left u, hval⟩ hne
      (fun _ h ↦ by cases h)).elim
  | right u' => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.right u', hval⟩ hne
      (fun _ h ↦ by cases h)).elim
  | bridge u => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.bridge u, hval⟩ hne
      (fun _ h ↦ by cases h)).elim
  | rootDisj => exact (prodScmp_not_nonempty_of_non_paired hX ⟨.rootDisj, hval⟩ hne
      (fun _ h ↦ by cases h)).elim

/-- **`(5.10)` `X`-Support-compatibility preservation through `PROD-SCMP`**:
for any `X ⊆ C.vars ∩ C'.vars`, composing `prodScmpCircuit C C'` with any
`ι_O : C.XSupportIso C_other X` yields `(prodScmpCircuit C C').XSupportIso C_other X`.
Taking `C_other = C'` and `ι_O = ι'` yields `(C.vars ∩ C'.vars)`-support-compatibility with `C'`. -/
def prodScmpXSupportIsoCompose {N₀ : Type*} [Fintype N₀] {S₀ : Type*} [CommSemiring S₀]
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (C_other : AlgCircuit ι Dom S₀ N₀)
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (hb : C.HasBoundedScopes) (hb' : C'.HasBoundedScopes)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars))
    {X : Finset ι} (hX : X ⊆ C.vars ∩ C'.vars)
    (ιO : C.XSupportIso C_other X) :
    (C.prodScmpCircuit C' hsm hsm' ι').XSupportIso C_other X where
  equiv := (prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX).trans ιO.equiv
  scope_eq p := by
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired hX p
    have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
    dsimp only [Equiv.trans_apply]
    rw [← ιO.scope_eq, hto, hp, C.prodScmpCircuit_scope C' hsm hsm' ι',
        prodScmpExpectedScope_paired C C' ι' hval hu, prodScmp_inter_eq_left hX hu]
  root_eq hrP hrO := by
    have hXne : (C.vars ∩ C'.vars).Nonempty := by
      obtain ⟨v, hv⟩ := hrP; exact ⟨v, hX (Finset.mem_inter.mp hv).2⟩
    have hrt := C.prodScmpCircuit_root_nonempty C' hsm hsm' ι' hXne
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired hX ⟨_, hrP⟩
    have hu_eq : u = C.root := by
      have : (ProdScmpNode.paired u : ProdScmpNode N N') = .paired C.root := by
        rw [← hrt]; exact (congrArg Subtype.val hp).symm
      cases this; rfl
    have hrC : (C.scope C.root ∩ X).Nonempty := by
      rw [← hu_eq, ← hto]; exact (prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX ⟨_, hrP⟩).2
    dsimp only [Equiv.trans_apply]
    have hsub : prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX ⟨_, hrP⟩ = ⟨C.root, hrC⟩ := by
      ext; rw [hto, hu_eq]
    rw [hsub, ιO.root_eq hrC hrO]
  map_input p s fn dep hk := by
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired hX p
    rcases C.prodScmpCircuit_kind_input_cases C' hsm hsm' ι' hk with
      ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨u₁, _, s₁, fn₁, dep₁, _, _, _, h1, hku, _, _⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
      dsimp only [Equiv.trans_apply]
      have hsub : prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX p =
          ⟨u, hto ▸ (prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX p).2⟩ := by ext; exact hto
      rw [hsub]
      exact ιO.map_input _ s₁ fn₁ dep₁ hku
  map_prod p pl pr hk := by
    set e := prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired hX p
    rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
      ⟨_, _, _, h1, _, _, _⟩ | ⟨_, _, _, h1, _, _, _⟩ |
      ⟨u₁, hu, l, r, l', r', h1, hku, hku', hcase⟩ |
      ⟨_, _, _, _, _, _, h1, _, _, _⟩ | ⟨h1, _, _, _⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
      have heu : e p = ⟨u, hto ▸ (e p).2⟩ := by ext; exact hto
      obtain ⟨lO, rO, hkO, hl1, hl2, hr1, hr2⟩ := ιO.map_prod (e p) l r (by rw [hto]; exact hku)
      refine ⟨lO, rO, hkO, ?_, ?_, ?_, ?_⟩
      · intro hpl
        obtain ⟨ul, hvl, hpl_eq, hto_l⟩ := prodScmpNodeEquivX_paired hX ⟨pl, hpl⟩
        have hpl_eq' : pl.1 = .paired ul := congrArg Subtype.val hpl_eq
        have hul : ul = l := by
          rcases hcase with ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩
          · rw [hpl_eq'] at hl; cases hl; rfl
          · rw [hpl_eq'] at hl; cases hl; rfl
          · rw [hpl_eq'] at hl; cases hl
        have hlX : (C.scope l ∩ X).Nonempty := by rw [← hul, ← hto_l]; exact (e ⟨pl, hpl⟩).2
        obtain ⟨hlO, heql⟩ := hl1 hlX
        refine ⟨hlO, ?_⟩
        dsimp only [Equiv.trans_apply]
        have : e ⟨pl, hpl⟩ = ⟨l, hlX⟩ := by ext; rw [hto_l, hul]
        rw [this, heql]
      · intro hlO
        obtain ⟨hlX, heql⟩ := hl2 hlO
        have hlV : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty :=
          hlX.mono (Finset.inter_subset_inter Finset.Subset.rfl hX)
        have hpl_val : pl.1 = .paired l := by
          rcases hcase with ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨hdl, _, _, _⟩
          · exact hl
          · exact hl
          · exact (not_nonempty_inter_of_disjoint hdl hlV).elim
        rcases pl with ⟨q1, hvl⟩; dsimp at hpl_val; subst hpl_val
        have hpl : ((C.prodScmpCircuit C' hsm hsm' ι').scope ⟨.paired l, hvl⟩ ∩ X).Nonempty := by
          rw [C.prodScmpCircuit_scope C' hsm hsm' ι',
              prodScmpExpectedScope_paired C C' ι' hvl hlV, prodScmp_inter_eq_left hX hlV]
          exact hlX
        refine ⟨hpl, ?_⟩
        dsimp only [Equiv.trans_apply]
        have : e ⟨⟨.paired l, hvl⟩, hpl⟩ = ⟨l, hlX⟩ := by ext; rfl
        rw [this, heql]
      · intro hpr
        obtain ⟨ur, hvr, hpr_eq, hto_r⟩ := prodScmpNodeEquivX_paired hX ⟨pr, hpr⟩
        have hpr_eq' : pr.1 = .paired ur := congrArg Subtype.val hpr_eq
        have hur : ur = r := by
          rcases hcase with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩
          · rw [hpr_eq'] at hr; cases hr; rfl
          · rw [hpr_eq'] at hr; cases hr
          · rw [hpr_eq'] at hr; cases hr; rfl
        have hrX : (C.scope r ∩ X).Nonempty := by rw [← hur, ← hto_r]; exact (e ⟨pr, hpr⟩).2
        obtain ⟨hrO, heqr⟩ := hr1 hrX
        refine ⟨hrO, ?_⟩
        dsimp only [Equiv.trans_apply]
        have : e ⟨pr, hpr⟩ = ⟨r, hrX⟩ := by ext; rw [hto_r, hur]
        rw [this, heqr]
      · intro hrO
        obtain ⟨hrX, heqr⟩ := hr2 hrO
        have hrV : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty :=
          hrX.mono (Finset.inter_subset_inter Finset.Subset.rfl hX)
        have hpr_val : pr.1 = .paired r := by
          rcases hcase with ⟨_, _, _, hr⟩ | ⟨_, hdr, _, _⟩ | ⟨_, _, _, hr⟩
          · exact hr
          · exact (not_nonempty_inter_of_disjoint hdr hrV).elim
          · exact hr
        rcases pr with ⟨q1, hvr⟩; dsimp at hpr_val; subst hpr_val
        have hpr : ((C.prodScmpCircuit C' hsm hsm' ι').scope ⟨.paired r, hvr⟩ ∩ X).Nonempty := by
          rw [C.prodScmpCircuit_scope C' hsm hsm' ι',
              prodScmpExpectedScope_paired C C' ι' hvr hrV, prodScmp_inter_eq_left hX hrV]
          exact hrX
        refine ⟨hpr, ?_⟩
        dsimp only [Equiv.trans_apply]
        have : e ⟨⟨.paired r, hvr⟩, hpr⟩ = ⟨r, hrX⟩ := by ext; rfl
        rw [this, heqr]
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
  map_sum p csP hneP hk := by
    set e := prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' hX
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired hX p
    rcases C.prodScmpCircuit_kind_sum_cases C' hsm hsm' ι' hk with
      ⟨_, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨u₁, cs, hne, h1, hku, hmap⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
      obtain ⟨csO, hneO, hlenO, hkO, hchO, hdisjO⟩ :=
        ιO.map_sum (e p) cs hne (by rw [hto]; exact hku)
      have hlenP : csP.length = cs.length := by simpa using congrArg List.length hmap
      have hget_val : ∀ i : Fin csP.length, (csP.get i).1 = .paired (cs.get (i.cast hlenP)) := by
        intro i
        have hget := congrArg (fun l ↦ l[i.1]?) hmap
        have hi1 : i.1 < csP.length := i.2
        have hi2 : i.1 < cs.length := hlenP ▸ i.2
        simpa [hi1, hi2] using hget
      refine ⟨csO, hneO, hlenP.trans hlenO, hkO, ?_, ?_⟩
      · intro i hi
        have hvi := hget_val i
        obtain ⟨ui, hvi', hp_i, hto_i⟩ := prodScmpNodeEquivX_paired hX ⟨csP.get i, hi⟩
        have hp_i' : (csP.get i).1 = .paired ui := congrArg Subtype.val hp_i
        rw [hp_i'] at hvi; cases hvi
        have hiC : (C.scope (cs.get (i.cast hlenP)) ∩ X).Nonempty := by
          rw [← hto_i]; exact (e ⟨csP.get i, hi⟩).2
        obtain ⟨hiO, heqi⟩ := hchO (i.cast hlenP) hiC
        refine ⟨hiO, ?_⟩
        dsimp only [Equiv.trans_apply]
        have : e ⟨csP.get i, hi⟩ = ⟨cs.get (i.cast hlenP), hiC⟩ := by ext; exact hto_i
        rw [this]; simpa using heqi
      · intro i j hij y₁ y₂ hagree hne1
        have hvi := hget_val i
        rcases hgi : csP.get i with ⟨q1, hqval⟩
        rw [hgi] at hvi; dsimp at hvi; subst hvi
        have hqi := ((prodScmpValid_paired_iff C C' ι' _).mp hqval).2.1
        rw [C.prodScmpCircuit_eval C' hsm hsm' ι', hgi,
            prodScmpExpectedEval_paired C C' ι' hqval hqi, prodFn_eq] at hne1
        have hneC : C.eval (cs.get (i.cast hlenP)) y₁ ≠ 0 := left_ne_zero_of_mul hne1
        have hagreeC : ∀ k ∈ C.scope (cs.get (i.cast hlenP)) ∩ X, y₁ k = y₂ k := by
          intro k hk_mem
          apply hagree k
          rw [C.prodScmpCircuit_scope C' hsm hsm' ι', hgi,
              prodScmpExpectedScope_paired C C' ι' hqval hqi, prodScmp_inter_eq_left hX hqi]
          exact hk_mem
        have hij' : i.cast hlenP ≠ j.cast hlenP := fun h ↦
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        simpa using hdisjO (i.cast hlenP) (j.cast hlenP) hij' y₁ y₂ hagreeC hneC

/-- Canonical `(C.vars ∩ C'.vars)`-support isomorphism between `prodScmpCircuit C C'` and `C`
(Theorem 3 left half). -/
def prodScmpXSupportIsoLeft (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S N')
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth)
    (hb : C.HasBoundedScopes) (hb' : C'.HasBoundedScopes)
    (ι' : C.XSupportIso C' (C.vars ∩ C'.vars)) :
    (C.prodScmpCircuit C' hsm hsm' ι').XSupportIso C (C.vars ∩ C'.vars) where
  equiv := prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' Finset.Subset.rfl
  scope_eq p := by
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl p
    have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
    rw [hto, hp, C.prodScmpCircuit_scope C' hsm hsm' ι',
        prodScmpExpectedScope_paired C C' ι' hval hu, prodScmp_inter_eq_left Finset.Subset.rfl hu]
  root_eq hrP hrC := by
    have hXne : (C.vars ∩ C'.vars).Nonempty := by
      obtain ⟨v, hv⟩ := hrC; exact ⟨v, (Finset.mem_inter.mp hv).2⟩
    have hrt := C.prodScmpCircuit_root_nonempty C' hsm hsm' ι' hXne
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl ⟨_, hrP⟩
    ext; dsimp only; rw [hto]
    have : (ProdScmpNode.paired u : ProdScmpNode N N') = .paired C.root := by
      rw [← hrt]; exact (congrArg Subtype.val hp).symm
    cases this; rfl
  map_input p s fn dep hk := by
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl p
    rcases C.prodScmpCircuit_kind_input_cases C' hsm hsm' ι' hk with
      ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨u₁, _, s₁, fn₁, dep₁, _, _, _, h1, hku, _, _⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1; rw [hto]; exact ⟨s₁, fn₁, dep₁, hku⟩
  map_prod p pl pr hk := by
    set e := prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' Finset.Subset.rfl
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl p
    rcases C.prodScmpCircuit_kind_prod_cases C' hsm hsm' ι' hk with
      ⟨_, _, _, h1, _, _, _⟩ | ⟨_, _, _, h1, _, _, _⟩ |
      ⟨u₁, hu, l, r, l', r', h1, hku, hku', hcase⟩ |
      ⟨_, _, _, _, _, _, h1, _, _, _⟩ | ⟨h1, _, _, _⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
      refine ⟨l, r, by rw [hto]; exact hku, ?_, ?_, ?_, ?_⟩
      · intro hpl
        obtain ⟨ul, hvl, hpl_eq, hto_l⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl ⟨pl, hpl⟩
        have hpl_eq' : pl.1 = .paired ul := congrArg Subtype.val hpl_eq
        have hul : ul = l := by
          rcases hcase with ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩
          · rw [hpl_eq'] at hl; cases hl; rfl
          · rw [hpl_eq'] at hl; cases hl; rfl
          · rw [hpl_eq'] at hl; cases hl
        have hlV : (C.scope l ∩ (C.vars ∩ C'.vars)).Nonempty := by
          rw [← hul, ← hto_l]; exact (e ⟨pl, hpl⟩).2
        exact ⟨hlV, by ext; exact hto_l.trans hul⟩
      · intro hlV
        have hpl_val : pl.1 = .paired l := by
          rcases hcase with ⟨_, _, hl, _⟩ | ⟨_, _, hl, _⟩ | ⟨hdl, _, _, _⟩
          · exact hl
          · exact hl
          · exact (not_nonempty_inter_of_disjoint hdl hlV).elim
        rcases pl with ⟨q1, hvl⟩; dsimp at hpl_val; subst hpl_val
        have hpl : ((C.prodScmpCircuit C' hsm hsm' ι').scope ⟨.paired l, hvl⟩ ∩
            (C.vars ∩ C'.vars)).Nonempty := by
          rw [C.prodScmpCircuit_scope C' hsm hsm' ι',
              prodScmpExpectedScope_paired C C' ι' hvl hlV,
              prodScmp_inter_eq_left Finset.Subset.rfl hlV]
          exact hlV
        exact ⟨hpl, by ext; rfl⟩
      · intro hpr
        obtain ⟨ur, hvr, hpr_eq, hto_r⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl ⟨pr, hpr⟩
        have hpr_eq' : pr.1 = .paired ur := congrArg Subtype.val hpr_eq
        have hur : ur = r := by
          rcases hcase with ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩ | ⟨_, _, _, hr⟩
          · rw [hpr_eq'] at hr; cases hr; rfl
          · rw [hpr_eq'] at hr; cases hr
          · rw [hpr_eq'] at hr; cases hr; rfl
        have hrV : (C.scope r ∩ (C.vars ∩ C'.vars)).Nonempty := by
          rw [← hur, ← hto_r]; exact (e ⟨pr, hpr⟩).2
        exact ⟨hrV, by ext; exact hto_r.trans hur⟩
      · intro hrV
        have hpr_val : pr.1 = .paired r := by
          rcases hcase with ⟨_, _, _, hr⟩ | ⟨_, hdr, _, _⟩ | ⟨_, _, _, hr⟩
          · exact hr
          · exact (not_nonempty_inter_of_disjoint hdr hrV).elim
          · exact hr
        rcases pr with ⟨q1, hvr⟩; dsimp at hpr_val; subst hpr_val
        have hpr : ((C.prodScmpCircuit C' hsm hsm' ι').scope ⟨.paired r, hvr⟩ ∩
            (C.vars ∩ C'.vars)).Nonempty := by
          rw [C.prodScmpCircuit_scope C' hsm hsm' ι',
              prodScmpExpectedScope_paired C C' ι' hvr hrV,
              prodScmp_inter_eq_left Finset.Subset.rfl hrV]
          exact hrV
        exact ⟨hpr, by ext; rfl⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
  map_sum p csP hneP hk := by
    set e := prodScmpNodeEquivX C C' hsm hsm' hb hb' ι' Finset.Subset.rfl
    obtain ⟨u, hval, hp, hto⟩ := prodScmpNodeEquivX_paired Finset.Subset.rfl p
    rcases C.prodScmpCircuit_kind_sum_cases C' hsm hsm' ι' hk with
      ⟨_, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨u₁, cs, hne, h1, hku, hmap⟩
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
    · rw [hp] at h1; cases h1
      have hu := ((prodScmpValid_paired_iff C C' ι' u).mp hval).2.1
      obtain ⟨cs', hne', hlen', hku', hch, hdisj⟩ := ι'.map_sum ⟨u, hu⟩ cs hne hku
      have hlenP : csP.length = cs.length := by simpa using congrArg List.length hmap
      have hget_val : ∀ i : Fin csP.length, (csP.get i).1 = .paired (cs.get (i.cast hlenP)) := by
        intro i
        have hget := congrArg (fun l ↦ l[i.1]?) hmap
        have hi1 : i.1 < csP.length := i.2
        have hi2 : i.1 < cs.length := hlenP ▸ i.2
        simpa [hi1, hi2] using hget
      refine ⟨cs, hne, hlenP, by rw [hto]; exact hku, ?_, ?_⟩
      · intro i hi
        have hvi := hget_val i
        obtain ⟨ui, hvi', hp_i, hto_i⟩ :=
          prodScmpNodeEquivX_paired Finset.Subset.rfl ⟨csP.get i, hi⟩
        have hp_i' : (csP.get i).1 = .paired ui := congrArg Subtype.val hp_i
        rw [hp_i'] at hvi; cases hvi
        have hiV : (C.scope (cs.get (i.cast hlenP)) ∩ (C.vars ∩ C'.vars)).Nonempty := by
          rw [← hto_i]; exact (e ⟨csP.get i, hi⟩).2
        exact ⟨hiV, by ext; exact hto_i⟩
      · intro i j hij y₁ y₂ hagree hne1
        have hvi := hget_val i
        rcases hgi : csP.get i with ⟨q1, hqval⟩
        rw [hgi] at hvi; dsimp at hvi; subst hvi
        have hqi := ((prodScmpValid_paired_iff C C' ι' _).mp hqval).2.1
        rw [C.prodScmpCircuit_eval C' hsm hsm' ι', hgi,
            prodScmpExpectedEval_paired C C' ι' hqval hqi, prodFn_eq] at hne1
        have hneC' : C'.eval (ι'.equiv ⟨cs.get (i.cast hlenP), hqi⟩).1 y₁ ≠ 0 :=
          right_ne_zero_of_mul hne1
        obtain ⟨_, heqi⟩ := hch (i.cast hlenP) hqi
        rw [heqi] at hneC'
        by_contra hneC
        have hji : j.cast hlenP ≠ i.cast hlenP := fun h ↦
          hij (Fin.ext (by simpa using (congrArg Fin.val h).symm))
        have hagree_ji : ∀ k ∈ C.scope (cs.get (j.cast hlenP)) ∩ (C.vars ∩ C'.vars),
            y₂ k = y₁ k := by
          intro k hk_mem
          have hk_i : k ∈ C.scope (cs.get (i.cast hlenP)) ∩ (C.vars ∩ C'.vars) := by
            rw [C.scope_child_eq_of_smooth hsm hku (List.get_mem _ _)] at hk_mem ⊢
            exact hk_mem
          exact (hagree k (by
            rw [C.prodScmpCircuit_scope C' hsm hsm' ι', hgi,
                prodScmpExpectedScope_paired C C' ι' hqval hqi,
                prodScmp_inter_eq_left Finset.Subset.rfl hqi]
            exact hk_i)).symm
        exact hneC' (hdisj (j.cast hlenP) (i.cast hlenP) hji y₂ y₁ hagree_ji hneC)

/-- **Theorem 3 (Linear-Time Product - Support-Compatibility)** (`thm:scmp`,
`main.tex:523-526`): Given support-compatible bounded-scope circuits `C, C'` over the same
semiring `S`, `prodScmpCircuit` computes `p_C ⊗ p_{C'}` over `C.vars ∪ C'.vars` as a smooth,
decomposable circuit in `O(max(|C|, |C'|))` size (`≤ 3 |C| + |C'| + 2` edges) that is
`(C.vars ∩ C'.vars)`-support-compatible with both `C` and `C'` (and preserves `IsUnivariate`). -/
theorem tractable_product_support_compatible.{uN, uN'}
    {M : Type uN} {M' : Type uN'} [Fintype M] [Fintype M']
    (C : AlgCircuit ι Dom S M) (C' : AlgCircuit ι Dom S M')
    (hb : C.HasBoundedScopes) (hb' : C'.HasBoundedScopes)
    (hscmp : C.IsSupportCompatible C') :
    ∃ (N'' : Type (max uN uN')) (_ : Fintype N'') (P : AlgCircuit ι Dom S N''),
      P.IsSmooth ∧
      P.IsDecomposable ∧
      P.HasBoundedScopes ∧
      P.vars = C.vars ∪ C'.vars ∧
      (∀ x, P.evalRoot x = prodFn C.evalRoot C'.evalRoot x) ∧
      P.numEdges ≤ 3 * C.numEdges + C'.numEdges + 2 ∧
      P.numNodes ≤ 3 * C.numNodes + C'.numNodes + 1 ∧
      P.IsXSupportCompatible C (C.vars ∩ C'.vars) ∧
      P.IsXSupportCompatible C' (C.vars ∩ C'.vars) ∧
      (C.IsUnivariate → C'.IsUnivariate → P.IsUnivariate) := by
  obtain ⟨hsm, hdec, hsm', hdec', _, ⟨ι'⟩⟩ :=
    (isXSupportCompatible_iff ..).mp ((isSupportCompatible_iff C C').mp hscmp)
  let P := C.prodScmpCircuit C' hsm hsm' ι'
  have hPsm := C.prodScmpCircuit_isSmooth C' hsm hsm' ι'
  have hPdec := C.prodScmpCircuit_isDecomposable C' hsm hdec hsm' hdec' ι'
  have hPb := C.prodScmpCircuit_hasBoundedScopes C' hsm hsm' ι'
  have hPvars := C.prodScmpCircuit_vars C' hsm hsm' ι'
  have hPC : P.IsXSupportCompatible C (C.vars ∩ C'.vars) :=
    (isXSupportCompatible_iff ..).mpr ⟨hPsm, hPdec, hsm, hdec,
      by rw [hPvars]
         exact Finset.subset_inter (Finset.inter_subset_left.trans Finset.subset_union_left)
           Finset.inter_subset_left,
      ⟨C.prodScmpXSupportIsoLeft C' hsm hsm' hb hb' ι'⟩⟩
  have hPC' : P.IsXSupportCompatible C' (C.vars ∩ C'.vars) :=
    (isXSupportCompatible_iff ..).mpr ⟨hPsm, hPdec, hsm', hdec',
      by rw [hPvars]
         exact Finset.subset_inter (Finset.inter_subset_right.trans Finset.subset_union_right)
           Finset.inter_subset_right,
      ⟨C.prodScmpXSupportIsoCompose C' C' hsm hsm' hb hb' ι' Finset.Subset.rfl ι'⟩⟩
  exact ⟨ProdScmpVNode C C' ι', inferInstance, P, hPsm, hPdec, hPb, hPvars,
    C.prodScmpCircuit_evalRoot C' hsm hsm' ι',
    C.prodScmpCircuit_numEdges_le C' hsm hsm' ι',
    C.prodScmpCircuit_numNodes_le C' hsm hsm' ι',
    hPC, hPC',
    fun huni huni' ↦ C.prodScmpCircuit_isUnivariate C' hsm hsm' ι' huni huni'⟩

/-- **Counterexample to literal Theorem 3 ("support-compatible with them") when `V ≠ V'`**
(`Formalization Notes` for `thm:scmp`, `main.tex:529-531`):
For disjoint univariate circuits `C = l(0)` over `{0}` and `C' = l'(1)` over `{1}`, `C` and `C'`
are reachable, smooth, decomposable, univariate, and support-compatible (vacuously over `∅`).
Yet **no** univariate smooth decomposable circuit `P` over `{0, 1}` can be `{0}`-support-compatible
with `C` (i.e., support-compatible with `C` under Def. 7, since `P.vars ∩ C.vars = {0}`), because
the isomorphism would force `P.root` to be an input node of scope `{0, 1}`, violating
`IsUnivariate`. -/
theorem counterexample_thm3_vars_ne :
    ∃ (C C' : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℕ Unit),
      C.IsReachable ∧ C'.IsReachable ∧
      C.IsUnivariate ∧ C'.IsUnivariate ∧
      C.IsSupportCompatible C' ∧
      ∀ {N'' : Type*} [Fintype N''] (P : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℕ N''),
        P.IsUnivariate → P.vars = C.vars ∪ C'.vars → ¬P.IsSupportCompatible C := by
  let C : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℕ Unit :=
    { kind := fun _ ↦ .input {0} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
      rank := fun _ ↦ 0
      root := ()
      sum_lt := fun _ _ _ _ hk _ ↦ by cases hk
      prod_lt := fun _ _ _ hk ↦ by cases hk }
  let C' : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℕ Unit :=
    { kind := fun _ ↦ .input {1} (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
      rank := fun _ ↦ 0
      root := ()
      sum_lt := fun _ _ _ _ hk _ ↦ by cases hk
      prod_lt := fun _ _ _ hk ↦ by cases hk }
  have hscC : C.scope () = {0} := C.scope_input (u := ()) rfl
  have hscC' : C'.scope () = {1} := C'.scope_input (u := ()) rfl
  have hvC : C.vars = {0} := by rw [vars_eq]; exact hscC
  have hvC' : C'.vars = {1} := by rw [vars_eq]; exact hscC'
  have hsmC : C.IsSmooth := (isSmooth_iff C).mpr fun _ _ _ hk ↦ by cases hk
  have hdecC : C.IsDecomposable := (isDecomposable_iff C).mpr fun _ _ _ hk ↦ by cases hk
  have hsmC' : C'.IsSmooth := (isSmooth_iff C').mpr fun _ _ _ hk ↦ by cases hk
  have hdecC' : C'.IsDecomposable := (isDecomposable_iff C').mpr fun _ _ _ hk ↦ by cases hk
  have hscmp : C.IsSupportCompatible C' := by
    rw [isSupportCompatible_iff, isXSupportCompatible_iff]
    refine ⟨hsmC, hdecC, hsmC', hdecC', Finset.Subset.rfl, ⟨?_⟩⟩
    have hemp : ∀ u : Unit, ¬(C.scope u ∩ (C.vars ∩ C'.vars)).Nonempty := by
      intro u h; rw [hscC, hvC, hvC'] at h; revert h; decide
    have hemp' : ∀ u' : Unit, ¬(C'.scope u' ∩ (C.vars ∩ C'.vars)).Nonempty := by
      intro u' h; rw [hscC', hvC, hvC'] at h; revert h; decide
    exact
      { equiv :=
          { toFun := fun u ↦ (hemp u.1 u.2).elim
            invFun := fun u' ↦ (hemp' u'.1 u'.2).elim
            left_inv := fun u ↦ (hemp u.1 u.2).elim
            right_inv := fun u' ↦ (hemp' u'.1 u'.2).elim }
        scope_eq := fun u ↦ (hemp u.1 u.2).elim
        root_eq := fun hr _ ↦ (hemp C.root hr).elim
        map_input := fun u _ _ _ _ ↦ (hemp u.1 u.2).elim
        map_prod := fun u _ _ _ ↦ (hemp u.1 u.2).elim
        map_sum := fun u _ _ _ ↦ (hemp u.1 u.2).elim }
  refine ⟨C, C', (isReachable_iff C).mpr fun _ ↦ Reachable.root,
    (isReachable_iff C').mpr fun _ ↦ Reachable.root,
    (isUnivariate_iff C).mpr fun _ _ _ _ hk ↦ by cases hk; simp,
    (isUnivariate_iff C').mpr fun _ _ _ _ hk ↦ by cases hk; simp,
    hscmp, ?_⟩
  intro N'' _ P huniP hvarsP hPscmp
  obtain ⟨hsmP, _, _, _, _, ⟨ιP⟩⟩ :=
    (isXSupportCompatible_iff ..).mp ((isSupportCompatible_iff ..).mp hPscmp)
  have hinter : P.vars ∩ C.vars = {0} := by rw [hvarsP, hvC, hvC']; decide
  have hrP : (P.scope P.root ∩ (P.vars ∩ C.vars)).Nonempty := by
    rw [← vars_eq, hvarsP, hvC, hvC']; decide
  have hrC : (C.scope C.root ∩ (P.vars ∩ C.vars)).Nonempty := by
    rw [← vars_eq, hvarsP, hvC, hvC']; decide
  have hsymm := ιP.symm hsmP hsmC
  have hroot_symm : hsymm.equiv ⟨C.root, hrC⟩ = ⟨P.root, hrP⟩ := hsymm.root_eq hrC hrP
  obtain ⟨s, fn, dep, hkP⟩ := hsymm.map_input ⟨C.root, hrC⟩ {0} (fun _ ↦ 1) (fun _ _ _ ↦ rfl) rfl
  rw [hroot_symm] at hkP
  have hcard1 : s.card ≤ 1 := (isUnivariate_iff P).mp huniP P.root s fn dep hkP
  have hs_eq : s = {0, 1} := by
    rw [← P.scope_input hkP, ← vars_eq, hvarsP, hvC, hvC']; decide
  rw [hs_eq] at hcard1
  revert hcard1; decide

end AlgCircuit

end Papers.arxiv_2412_05481
