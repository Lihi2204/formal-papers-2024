module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.ScalarReduction

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm

/-!
# Vector Diagram Reduction and Root/Floating Product Factorization

Formalizes the root/floating asymptotic factorization (`lem:scalar-to-vector` generalized to
arbitrary vector diagrams) and the full reduction of any order-1 vector diagram to a rooted tree
times an unlabeled scalar forest (`cor:classify-full` + iterated double-edge reduction from
`results-statement.tex:191-193`) of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"*
(`arXiv:2404.07881v2`):

- `VectorDiagram.quotientBy_bot_iso`: $(\alpha_{\smallrootpic} \sqcup_{\mathrm{mixed}}
  \alpha_{\textnormal{float}}) / \bot \cong \alpha$.
- `vectorDiagramEqInf_mul_scalar_zero_right` and `vectorDiagramEqInf_mul_scalar`: mixed
  vector-scalar $\simeq_\infty$ multiplication rules (`lem:comb-neg-scalar`).
- `VectorDiagram.evalVector_eqInf_root_mul_floating`:
  $n^{-(c + c_I)/2} Z_\alpha \simeq_\infty (n^{-(c + c_I)/2} Z_{\alpha_{\textnormal{float}}}) \cdot
  Z_{\alpha_{\smallrootpic}}$ (`lem:scalar-to-vector`).
- `VectorDiagram.eqInf_tree_mul_forest_of_orderOne`: every order-1 vector diagram with $c$ floating
  components ($c_I$ isolated) scaled by $n^{-(c + c_I)/2}$ is $\simeq_\infty$-equivalent to
  $Z_\tau \cdot n^{-c'/2} Z_\rho$ where $\tau \in \mathcal{T}$ and
  $\rho \in \mathcal{F}_{\mathrm{scalar}}$ has $c' = c - c_I$ components.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Mixed Vector-Scalar $\simeq_\infty$ Rules -/

private theorem finset_toList_map_sum_vred {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma compOf_nonempty_vred {V : Type*} [Fintype V] [DecidableEq V]
    {E : Multiset (Sym2 V)} {S : Finset V} (hS : S ∈ componentsFinset E) : S.Nonempty := by
  classical
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨w, mem_compOf_self E w⟩

/-- Right-hand product of an order-at-most-1 vector term with a combinatorially negligible
scalar term (`app-scalars.tex`, Lemma `lem:comb-neg-scalar`). -/
theorem vectorDiagramEqInf_mul_scalar_zero_right
    {y : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {d : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hy : IsOrderAtMostOneVectorExpr y) (hd : ScalarDiagramEqInf d (fun _ _ ↦ 0)) :
    VectorDiagramEqInf (fun n A i ↦ y n A i * d n A) (fun _ _ _ ↦ 0) := by
  have hL := scalarDiagramEqInf_mul_vector_zero_left hd hy
  have hcomm : (fun n A i ↦ y n A i * d n A) = (fun n A i ↦ d n A * y n A i) := by
    funext n A i; exact mul_comm _ _
  rw [hcomm]; exact hL

/-- Mixed vector-scalar product preserves $\simeq_\infty$ (`app-scalars.tex`,
Lemma `lem:comb-neg-scalar`). -/
theorem vectorDiagramEqInf_mul_scalar
    {x₁ y₁ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {x₂ y₂ : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ}
    (h₁ : VectorDiagramEqInf x₁ y₁) (h₂ : ScalarDiagramEqInf x₂ y₂)
    (hx₁ : IsOrderAtMostOneVectorExpr x₁) (hy₂ : IsOrderAtMostOneScalarExpr y₂) :
    VectorDiagramEqInf (fun n A i ↦ x₁ n A i * x₂ n A) (fun n A i ↦ y₁ n A i * y₂ n A) := by
  classical
  have hd₁ : VectorDiagramEqInf (fun n A i ↦ x₁ n A i - y₁ n A i) (fun _ _ _ ↦ 0) := by
    obtain ⟨L, hn, heq⟩ := h₁
    exact ⟨L, hn, fun n h A hA i ↦ by rw [sub_zero]; exact heq n h A hA i⟩
  have hd₂ : ScalarDiagramEqInf (fun n A ↦ x₂ n A - y₂ n A) (fun _ _ ↦ 0) := by
    obtain ⟨L, hn, heq⟩ := h₂
    exact ⟨L, hn, fun n h A hA ↦ by rw [sub_zero]; exact heq n h A hA⟩
  have hm₁ := vectorDiagramEqInf_mul_scalar_zero_right hx₁ hd₂
  have hmy : VectorDiagramEqInf (fun n A i ↦ (x₁ n A i - y₁ n A i) * y₂ n A)
      (fun _ _ _ ↦ 0) := by
    obtain ⟨L₁, hL1, heq1⟩ := hd₁
    obtain ⟨L₂, hL2, heq2⟩ := hy₂
    let mulPair (t₁ : (ℕ → ℝ) × VectorDiagram) (t₂ : (ℕ → ℝ) × ScalarDiagram) :
        List ((ℕ → ℝ) × VectorDiagram) :=
      (Finset.univ : Finset (MixedIntersectionPattern ![t₁.2] ![t₂.2])).toList.map
        (fun P ↦ (fun n ↦ t₁.1 n * t₂.1 n, (graftMixed ![t₁.2] ![t₂.2]).quotientBy P.1))
    refine ⟨L₁.flatMap (fun t₁ ↦ L₂.flatMap (fun t₂ ↦ mulPair t₁ t₂)), ?_, ?_⟩
    · intro s hs
      obtain ⟨t₁, ht₁, hs1⟩ := List.mem_flatMap.mp hs
      obtain ⟨t₂, ht₂, hs2⟩ := List.mem_flatMap.mp hs1
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp hs2
      obtain ⟨m₁, hd₁', he₁'⟩ := hL1 t₁ ht₁
      obtain ⟨m₂, hd₂', he₂'⟩ := hL2 t₂ ht₂
      refine ⟨m₁ + m₂, coeffDecayHalf_mul hd₁' hd₂', ?_⟩
      have hle := graftMixed_quotientBy_combExponent_le ![t₁.2] ![t₂.2] P
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hle
      dsimp only; omega
    · intro n hn A hA i
      dsimp only
      have hd_eq : x₁ n A i - y₁ n A i = (L₁.map fun t ↦ t.1 n * t.2.evalVector A i).sum := by
        simpa using heq1 n hn A hA i
      rw [sub_zero, hd_eq, heq2 n hn A hA]
      clear hL1 hL2 heq1 heq2 hd_eq
      induction L₁ with
      | nil => simp
      | cons t₁ l₁ ih₁ =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, add_mul, ih₁]
        congr 1; clear ih₁ l₁
        induction L₂ with
        | nil => simp
        | cons t₂ l₂ ih₂ =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
            List.sum_append, mul_add, ih₂]
          congr 1; dsimp only [mulPair]; rw [List.map_map]
          have hsum := finset_toList_map_sum_vred
            (Finset.univ : Finset (MixedIntersectionPattern ![t₁.2] ![t₂.2]))
            (fun P ↦ t₁.1 n * t₂.1 n *
              ((graftMixed ![t₁.2] ![t₂.2]).quotientBy P.1).evalVector A i)
          change _ = (Finset.univ.toList.map fun P : MixedIntersectionPattern ![t₁.2] ![t₂.2] ↦
              t₁.1 n * t₂.1 n *
                ((graftMixed ![t₁.2] ![t₂.2]).quotientBy P.1).evalVector A i).sum
          rw [hsum, ← Finset.mul_sum,
            ← prod_mixed_eval_eq_sum_intersectionPattern ![t₁.2] ![t₂.2] A i]
          simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
          ring
  obtain ⟨L, hneg, heq⟩ := hmy.add hm₁
  refine ⟨L, hneg, fun n hn A hA i ↦ ?_⟩
  have h := heq n hn A hA i
  simp only [add_zero, sub_zero] at h
  rw [← h]; ring

/-! ### Section 2: Bottom Mixed-Intersection Isomorphism -/

namespace VectorDiagram

/-- Quotienting `graftMixed (fun _ : Fin 1 ↦ α.rootComponent) (fun _ : Fin 1 ↦ α.floatingPart)`
by the discrete partition `⊥` gives a vector diagram isomorphic to `α`. -/
theorem quotientBy_bot_iso (α : VectorDiagram) :
    Nonempty (Iso ((graftMixed (fun _ : Fin 1 ↦ α.rootComponent)
      (fun _ : Fin 1 ↦ α.floatingPart)).quotientBy ⊥) α) := by
  classical
  let fR : Fin 1 → VectorDiagram := fun _ ↦ α.rootComponent
  let fF : Fin 1 → ScalarDiagram := fun _ ↦ α.floatingPart
  let G := graftMixed fR fF
  let Q := G.quotientBy (⊥ : Setoid (Fin (G.numNonRoot + 1)))
  let q := rootedQuotientMap (⊥ : Setoid (Fin (G.numNonRoot + 1)))
  have hq_bij : Function.Bijective q :=
    ⟨fun u v h ↦ (rootedQuotientMap_eq_iff ⊥ u v).mp h, rootedQuotientMap_surjective ⊥⟩
  let eqG : Fin (G.numNonRoot + 1) ≃ Fin (Q.numNonRoot + 1) := Equiv.ofBijective q hq_bij
  let N := (∑ j : Fin 1, (fR j).numNonRoot) + ∑ j : Fin 1, (fF j).numVerts
  let eVert :
      ((Σ j : Fin 1, Fin (fR j).numNonRoot) ⊕
       (Σ j : Fin 1, Fin (fF j).numVerts)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
  have h0R : (0 : Fin (α.numNonRoot + 1)) ∈ α.rootComponentSet := mem_compOf_self α.allEdges 0
  have hS_mem : α.rootComponentSet ∈ componentsFinset α.allEdges :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  let eR : { v // v ∈ α.rootComponentSet } ≃ Fin (α.rootComponent.numNonRoot + 1) := α.rootCompEquiv
  let eF : { v // v ∈ α.floatingVertsSet } ≃ Fin α.floatingPart.numVerts := α.floatVertsEquiv
  let eSplit : Fin (G.numNonRoot + 1) ≃ Fin (α.numNonRoot + 1) :=
    { toFun := fun v ↦
        if hv : v = 0 then 0
        else match eVert.symm (v.pred hv) with
          | Sum.inl ⟨_, u⟩ => (eR.symm u.succ).1
          | Sum.inr ⟨_, u⟩ => (eF.symm u).1
      invFun := fun x ↦
        if hx : x ∈ α.rootComponentSet then
          graftMixedInclV fR fF 0 (eR ⟨x, hx⟩)
        else
          graftMixedInclS fR fF 0
            (eF ⟨x, (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩ : x ∈ α.floatingVertsSet)⟩)
      left_inv := fun v ↦ by
        by_cases hv : v = 0
        · subst hv
          have heR0 : eR ⟨0, h0R⟩ = 0 := α.rootCompEquiv_zero
          simp only [↓reduceDIte, h0R, heR0]
          rfl
        · dsimp only
          rw [dite_eq_right hv]
          rcases h : eVert.symm (v.pred hv) with ⟨r, u⟩ | ⟨s, u⟩
          · have hr : r = 0 := Subsingleton.elim _ _
            subst hr
            have hxR : (eR.symm u.succ).1 ∈ α.rootComponentSet := (eR.symm u.succ).2
            rw [dite_eq_left hxR]
            have hsub : (⟨(eR.symm u.succ).1, hxR⟩ : { v // v ∈ α.rootComponentSet }) =
                eR.symm u.succ := rfl
            rw [hsub, eR.apply_symm_apply]
            have hpred : eVert (Sum.inl ⟨0, u⟩) = v.pred hv := by
              rw [← h, eVert.apply_symm_apply]
            change (eVert (Sum.inl ⟨0, u⟩)).succ = v
            rw [hpred, Fin.succ_pred]
          · have hs : s = 0 := Subsingleton.elim _ _
            subst hs
            have hxF := (eF.symm u).2
            have hnotR : (eF.symm u).1 ∉ α.rootComponentSet := (Finset.mem_sdiff.mp hxF).2
            rw [dite_eq_right hnotR]
            have hsub : (⟨(eF.symm u).1,
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩ :
                  (eF.symm u).1 ∈ α.floatingVertsSet)⟩ : { v // v ∈ α.floatingVertsSet }) =
                eF.symm u := rfl
            rw [hsub, eF.apply_symm_apply]
            have hpred : eVert (Sum.inr ⟨0, u⟩) = v.pred hv := by
              rw [← h, eVert.apply_symm_apply]
            change (eVert (Sum.inr ⟨0, u⟩)).succ = v
            rw [hpred, Fin.succ_pred]
      right_inv := fun x ↦ by
        by_cases hx : x ∈ α.rootComponentSet
        · dsimp only
          rw [dite_eq_left hx]
          cases hru : eR ⟨x, hx⟩ using Fin.cases with
          | zero =>
            have hx0 : (⟨x, hx⟩ : { v // v ∈ α.rootComponentSet }) = ⟨0, h0R⟩ :=
              eR.injective (hru.trans (α.rootCompEquiv_zero).symm)
            have hxm : graftMixedInclV fR fF 0 0 = 0 := rfl
            rw [hxm]; simp only [↓reduceDIte]
            exact (congrArg Subtype.val hx0).symm
          | succ u =>
            have hval : graftMixedInclV fR fF 0 u.succ = (eVert (Sum.inl ⟨0, u⟩)).succ := rfl
            rw [hval, dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ]
            change (match eVert.symm (eVert (Sum.inl ⟨0, u⟩)) with
              | Sum.inl ⟨_, w⟩ => (eR.symm w.succ).1
              | Sum.inr ⟨_, w⟩ => (eF.symm w).1) = x
            rw [eVert.symm_apply_apply]
            have hEq := congrArg eR.symm hru
            rw [eR.symm_apply_apply] at hEq
            exact congrArg Subtype.val hEq.symm
        · dsimp only
          rw [dite_eq_right hx]
          have hxF : x ∈ α.floatingVertsSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          have hval : graftMixedInclS fR fF 0 (eF ⟨x, hxF⟩) =
              (eVert (Sum.inr ⟨0, eF ⟨x, hxF⟩⟩)).succ := rfl
          rw [hval, dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ]
          change (match eVert.symm (eVert (Sum.inr ⟨0, eF ⟨x, hxF⟩⟩)) with
            | Sum.inl ⟨_, w⟩ => (eR.symm w.succ).1
            | Sum.inr ⟨_, w⟩ => (eF.symm w).1) = x
          rw [eVert.symm_apply_apply]; dsimp only; rw [eF.symm_apply_apply] }
  let eTot : Fin (Q.numNonRoot + 1) ≃ Fin (α.numNonRoot + 1) := eqG.symm.trans eSplit
  have heTot_zero : eTot 0 = 0 := by
    have hq0 : eqG 0 = 0 := rootedQuotientMap_zero ⊥
    dsimp only [eTot]
    rw [Equiv.trans_apply, ← hq0, eqG.symm_apply_apply]
    simp [eSplit]
  have hcomp_V : ∀ u : Fin (α.rootComponent.numNonRoot + 1),
      eTot (q (graftMixedInclV fR fF 0 u)) = (eR.symm u).1 := fun u ↦ by
    have hq_inv : eqG.symm (q (graftMixedInclV fR fF 0 u)) = graftMixedInclV fR fF 0 u :=
      eqG.symm_apply_apply _
    dsimp only [eTot]; rw [Equiv.trans_apply, hq_inv]
    cases hu : u using Fin.cases with
    | zero =>
      have h0eq : graftMixedInclV fR fF 0 0 = 0 := rfl
      have hsp0 : eSplit 0 = 0 := by simp [eSplit]
      have hx0 : eR.symm 0 = ⟨0, h0R⟩ := eR.symm_apply_eq.mpr α.rootCompEquiv_zero.symm
      rw [h0eq, hsp0, hx0]
    | succ x =>
      have hval : graftMixedInclV fR fF 0 x.succ = (eVert (Sum.inl ⟨0, x⟩)).succ := rfl
      rw [hval]
      change (if hv : (eVert (Sum.inl ⟨0, x⟩)).succ = 0 then 0
        else match eVert.symm ((eVert (Sum.inl ⟨0, x⟩)).succ.pred hv) with
          | Sum.inl ⟨_, w⟩ => (eR.symm w.succ).1
          | Sum.inr ⟨_, w⟩ => (eF.symm w).1) = _
      rw [dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ, eVert.symm_apply_apply]
  have hcomp_F : ∀ u : Fin α.floatingPart.numVerts,
      eTot (q (graftMixedInclS fR fF 0 u)) = (eF.symm u).1 := fun u ↦ by
    have hq_inv : eqG.symm (q (graftMixedInclS fR fF 0 u)) = graftMixedInclS fR fF 0 u :=
      eqG.symm_apply_apply _
    dsimp only [eTot]; rw [Equiv.trans_apply, hq_inv]
    have hval : graftMixedInclS fR fF 0 u = (eVert (Sum.inr ⟨0, u⟩)).succ := rfl
    rw [hval]
    change (if hv : (eVert (Sum.inr ⟨0, u⟩)).succ = 0 then 0
      else match eVert.symm ((eVert (Sum.inr ⟨0, u⟩)).succ.pred hv) with
        | Sum.inl ⟨_, w⟩ => (eR.symm w.succ).1
        | Sum.inr ⟨_, w⟩ => (eF.symm w).1) = _
    rw [dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ, eVert.symm_apply_apply]
  have hdisj_edges : ∀ M : Multiset (Sym2 (Fin (α.numNonRoot + 1))), M ≤ α.allEdges →
      M = edgesIn α.rootComponentSet M + edgesIn α.floatingVertsSet M := by
    intro M hM
    have hdisj_pred : ∀ e ∈ M,
        (∀ x ∈ e, x ∈ α.rootComponentSet) ↔ ¬ (∀ x ∈ e, x ∈ α.floatingVertsSet) := by
      intro e heM
      have heE : e ∈ α.allEdges := Multiset.mem_of_le hM heM
      induction e using Sym2.ind with | _ a b =>
      constructor
      · intro hR hF
        exact (Finset.mem_sdiff.mp (hF a (Sym2.mem_mk_left a b))).2
          (hR a (Sym2.mem_mk_left a b))
      · intro hnF
        by_cases haR : a ∈ α.rootComponentSet
        · exact all_mem_of_mem_component (compOf_closed hS_mem) heE haR (Sym2.mem_mk_left a b)
        · exfalso; apply hnF; intro x hx
          rw [floatingVertsSet_eq, Finset.mem_sdiff]
          refine ⟨Finset.mem_univ x, fun hxR ↦ haR ?_⟩
          exact all_mem_of_mem_component (compOf_closed hS_mem) heE hxR hx a
            (Sym2.mem_mk_left a b)
    rw [Multiset.ext]; intro e; rw [Multiset.count_add]
    by_cases hR : ∀ x ∈ e, x ∈ α.rootComponentSet
    · have hnotF : ¬ (∀ x ∈ e, x ∈ α.floatingVertsSet) := by
        intro hF
        by_cases heM : e ∈ M
        · exact (hdisj_pred e heM).mp hR hF
        · induction e using Sym2.ind with | _ a _ =>
          exact (Finset.mem_sdiff.mp (hF a (Sym2.mem_mk_left a _))).2
            (hR a (Sym2.mem_mk_left a _))
      have hcF : (edgesIn α.floatingVertsSet M).count e = 0 :=
        Multiset.count_eq_zero.mpr (fun hm ↦ hnotF (mem_edgesIn_iff.mp hm).2)
      rw [count_edgesIn_of_mem hR, hcF, add_zero]
    · have hcR : (edgesIn α.rootComponentSet M).count e = 0 :=
        Multiset.count_eq_zero.mpr (fun hm ↦ hR (mem_edgesIn_iff.mp hm).2)
      by_cases heM : e ∈ M
      · have hF : ∀ x ∈ e, x ∈ α.floatingVertsSet := by
          by_contra hnF; exact hR ((hdisj_pred e heM).mpr hnF)
        rw [hcR, zero_add, count_edgesIn_of_mem hF]
      · have hcM : M.count e = 0 := Multiset.count_eq_zero.mpr heM
        have hcF : (edgesIn α.floatingVertsSet M).count e = 0 :=
          Multiset.count_eq_zero.mpr (fun hm ↦ heM (mem_edgesIn_iff.mp hm).1)
        rw [hcM, hcR, hcF]
  have map_edges_aux : ∀ (M : Multiset (Sym2 (Fin (α.numNonRoot + 1)))), M ≤ α.allEdges →
      let rE : Multiset (Sym2 (Fin (α.rootComponent.numNonRoot + 1))) :=
        (edgesIn α.rootComponentSet M).map (Sym2.map (fun v ↦
          if hv : v ∈ α.rootComponentSet then eR ⟨v, hv⟩ else 0))
      let fE : Multiset (Sym2 (Fin α.floatingPart.numVerts)) :=
        if hne : α.floatingVertsSet.Nonempty then
          (edgesIn α.floatingVertsSet M).map (Sym2.map (fun v ↦
            if hv : v ∈ α.floatingVertsSet then eF ⟨v, hv⟩
            else eF ⟨hne.choose, hne.choose_spec⟩))
        else 0
      ((rE.map (Sym2.map (graftMixedInclV fR fF 0)) +
        fE.map (Sym2.map (graftMixedInclS fR fF 0))).map
          (Sym2.map q)).map (Sym2.map eTot) = M := by
    intro M hM rE fE
    rw [Multiset.map_map, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      Multiset.map_map]
    have h1 : (edgesIn α.rootComponentSet M).map
        (Sym2.map eTot ∘ Sym2.map q ∘ Sym2.map (graftMixedInclV fR fF 0) ∘ Sym2.map (fun v ↦
            if hv : v ∈ α.rootComponentSet then eR ⟨v, hv⟩ else 0)) =
        edgesIn α.rootComponentSet M := by
      refine (Multiset.map_congr rfl fun e he ↦ ?_).trans (Multiset.map_id' _)
      have hall := (mem_edgesIn_iff.mp he).2
      induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ α.rootComponentSet := hall a (Sym2.mem_mk_left a b)
      have hb : b ∈ α.rootComponentSet := hall b (Sym2.mem_mk_right a b)
      simp only [Function.comp_apply, Sym2.map_mk, dite_eq_left ha, dite_eq_left hb, hcomp_V,
        eR.symm_apply_apply]
    have h2 : (fE.map (Sym2.map eTot ∘ Sym2.map q ∘
        Sym2.map (graftMixedInclS fR fF 0))) =
        edgesIn α.floatingVertsSet M := by
      by_cases hne : α.floatingVertsSet.Nonempty
      · dsimp only [fE]
        rw [dite_eq_left hne, Multiset.map_map]
        refine (Multiset.map_congr rfl fun e he ↦ ?_).trans (Multiset.map_id' _)
        have hall := (mem_edgesIn_iff.mp he).2
        induction e using Sym2.ind with | _ a b =>
        have ha : a ∈ α.floatingVertsSet := hall a (Sym2.mem_mk_left a b)
        have hb : b ∈ α.floatingVertsSet := hall b (Sym2.mem_mk_right a b)
        simp only [Function.comp_apply, Sym2.map_mk, dite_eq_left ha, dite_eq_left hb, hcomp_F,
          eF.symm_apply_apply]
      · have hempty : edgesIn α.floatingVertsSet M = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro e he
          obtain ⟨_, hall⟩ := mem_edgesIn_iff.mp he
          induction e using Sym2.ind with | _ a _ =>
          exact hne ⟨a, hall a (Sym2.mem_mk_left a _)⟩
        dsimp only [fE]
        rw [dite_eq_right hne, hempty, Multiset.map_zero]
    exact (congrArg₂ (· + ·) h1 h2).trans (hdisj_edges M hM).symm
  refine ⟨{
    toEquiv := eTot
    map_root := heTot_zero
    map_edges1 := by
      change ((G.edges1).map (Sym2.map q)).map (Sym2.map eTot) = α.edges1
      have hG1 : G.edges1 =
          α.rootComponent.edges1.map (Sym2.map (graftMixedInclV fR fF 0)) +
          α.floatingPart.edges1.map (Sym2.map (graftMixedInclS fR fF 0)) :=
        congrArg₂ (· + ·) (Fin.sum_univ_one _) (Fin.sum_univ_one _)
      rw [hG1]
      exact map_edges_aux α.edges1 (Multiset.le_add_right _ _)
    map_edges2 := by
      change ((G.edges2).map (Sym2.map q)).map (Sym2.map eTot) = α.edges2
      have hG2 : G.edges2 =
          α.rootComponent.edges2.map (Sym2.map (graftMixedInclV fR fF 0)) +
          α.floatingPart.edges2.map (Sym2.map (graftMixedInclS fR fF 0)) :=
        congrArg₂ (· + ·) (Fin.sum_univ_one _) (Fin.sum_univ_one _)
      rw [hG2]
      exact map_edges_aux α.edges2 (Multiset.le_add_left _ _) }⟩

/-! ### Section 3: Root/Floating Factorization (`lem:scalar-to-vector`) -/

private lemma floating_comp_bound_of_mixed_quotient
    (αR γ : VectorDiagram) (αF : ScalarDiagram)
    (qR : Fin (αR.numNonRoot + 1) → Fin (γ.numNonRoot + 1))
    (qF : Fin αF.numVerts → Fin (γ.numNonRoot + 1))
    (hqF_inj : Function.Injective qF)
    (hall_γ : γ.allEdges = αR.allEdges.map (Sym2.map qR) + αF.allEdges.map (Sym2.map qF))
    (hR_reach : ∀ a : Fin (αR.numNonRoot + 1), γ.underlyingGraph.Reachable 0 (qR a))
    (hF_walk : ∀ {b₁ b₂ : Fin αF.numVerts},
      αF.underlyingGraph.Reachable b₁ b₂ → γ.underlyingGraph.Reachable (qF b₁) (qF b₂))
    (hfloat_pre : ∀ x ∈ γ.floatingVertsSet, ∃ b : Fin αF.numVerts, qF b = x)
    (b₀ : Fin αF.numVerts)
    (hB₀_reach : ∀ b ∈ compOf αF.allEdges b₀, γ.underlyingGraph.Reachable 0 (qF b)) :
    γ.floatingPart.numComponents + γ.floatingPart.numIsolatedComponents + 1 ≤
      αF.numComponents + αF.numIsolatedComponents := by
  classical
  let B₀ := compOf αF.allEdges b₀
  have hB₀_mem : B₀ ∈ componentsFinset αF.allEdges :=
    Finset.mem_image_of_mem _ (Finset.mem_univ b₀)
  have hfloat_notR : ∀ x ∈ γ.floatingVertsSet, ∀ a : Fin (αR.numNonRoot + 1), qR a ≠ x := by
    intro x hx a hEq
    exact (Finset.mem_sdiff.mp hx).2 (mem_compOf_iff.mpr (hEq ▸ hR_reach a))
  have hcomp_float : ∀ b : Fin αF.numVerts, qF b ∈ γ.floatingVertsSet →
      ∀ b' ∈ compOf αF.allEdges b, qF b' ∈ γ.floatingVertsSet := by
    intro b hb b' hb'
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hR' ↦ ?_⟩
    have hreach_b' : γ.underlyingGraph.Reachable 0 (qF b') := mem_compOf_iff.mp hR'
    have hreach_bb' : γ.underlyingGraph.Reachable (qF b) (qF b') :=
      hF_walk (mem_compOf_iff.mp hb')
    exact (Finset.mem_sdiff.mp hb).2 (mem_compOf_iff.mpr (hreach_b'.trans hreach_bb'.symm))
  by_cases hneF : γ.floatingVertsSet.Nonempty
  · let eF : { v // v ∈ γ.floatingVertsSet } ≃ Fin γ.floatingPart.numVerts := γ.floatVertsEquiv
    let mapF (x : Fin (γ.numNonRoot + 1)) : Fin γ.floatingPart.numVerts :=
      if hx : x ∈ γ.floatingVertsSet then eF ⟨x, hx⟩
      else eF ⟨hneF.choose, hneF.choose_spec⟩
    have hmapF_eq : ∀ (x : Fin (γ.numNonRoot + 1)) (hx : x ∈ γ.floatingVertsSet),
        mapF x = eF ⟨x, hx⟩ := fun x hx ↦ by
      dsimp only [mapF]; rw [dite_eq_left hx]
    have hE_float : γ.floatingPart.allEdges =
        (edgesIn γ.floatingVertsSet γ.allEdges).map (Sym2.map mapF) := by
      dsimp only [ScalarDiagram.allEdges_eq, floatingPart_edges1, floatingPart_edges2]
      simp only [hneF, ↓reduceDIte]
      rw [allEdges_eq, edgesIn_add, Multiset.map_add]; rfl
    let preB (y : Fin γ.floatingPart.numVerts) : Fin αF.numVerts :=
      Classical.choose (hfloat_pre (eF.symm y).1 (eF.symm y).2)
    have hpreB_spec : ∀ y : Fin γ.floatingPart.numVerts,
        qF (preB y) = (eF.symm y).1 := fun y ↦
      Classical.choose_spec (hfloat_pre (eF.symm y).1 (eF.symm y).2)
    have hpreB_inj : Function.Injective preB := by
      intro y₁ y₂ hEq
      have h1 : (eF.symm y₁).1 = (eF.symm y₂).1 := by
        rw [← hpreB_spec y₁, ← hpreB_spec y₂, hEq]
      exact eF.symm.injective (Subtype.ext h1)
    have hedge_iff : ∀ y₁ y₂ : Fin γ.floatingPart.numVerts,
        γ.floatingPart.underlyingGraph.Adj y₁ y₂ ↔
          αF.underlyingGraph.Adj (preB y₁) (preB y₂) := by
      intro y₁ y₂
      have hy1F := (eF.symm y₁).2
      have hy2F := (eF.symm y₂).2
      have hne_iff : y₁ ≠ y₂ ↔ preB y₁ ≠ preB y₂ :=
        ⟨fun h h' ↦ h (hpreB_inj h'), fun h h' ↦ h (h' ▸ rfl)⟩
      constructor
      · rintro ⟨hne, hmem⟩
        refine ⟨hne_iff.mp hne, ?_⟩
        rw [hE_float] at hmem
        obtain ⟨e, heIn, hmap⟩ := Multiset.mem_map.mp hmem
        obtain ⟨heγ, heF⟩ := mem_edgesIn_iff.mp heIn
        have hmem_e : e = s((eF.symm y₁).1, (eF.symm y₂).1) := by
          induction e using Sym2.ind with | _ a b =>
          have haF : a ∈ γ.floatingVertsSet := heF a (Sym2.mem_mk_left a b)
          have hbF : b ∈ γ.floatingVertsSet := heF b (Sym2.mem_mk_right a b)
          rw [Sym2.map_mk, hmapF_eq a haF, hmapF_eq b hbF] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha1 : a = (eF.symm y₁).1 := by rw [← h1, eF.symm_apply_apply]
            have hb2 : b = (eF.symm y₂).1 := by rw [← h2, eF.symm_apply_apply]
            rw [ha1, hb2]
          · have ha2 : a = (eF.symm y₂).1 := by rw [← h1, eF.symm_apply_apply]
            have hb1 : b = (eF.symm y₁).1 := by rw [← h2, eF.symm_apply_apply]
            rw [ha2, hb1, Sym2.eq_swap]
        rw [hmem_e, hall_γ] at heγ
        rcases Multiset.mem_add.mp heγ with hR' | hF'
        · obtain ⟨e₀, _, he₀⟩ := Multiset.mem_map.mp hR'
          obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp (he₀ ▸ Sym2.mem_mk_left _ _)
          exact False.elim (hfloat_notR _ hy1F a ha)
        · obtain ⟨e₀, he₀, hmap₀⟩ := Multiset.mem_map.mp hF'
          rw [← hpreB_spec y₁, ← hpreB_spec y₂] at hmap₀
          have hmk : s(qF (preB y₁), qF (preB y₂)) = s(preB y₁, preB y₂).map qF := rfl
          rw [hmk] at hmap₀
          have heq0 : e₀ = s(preB y₁, preB y₂) := Sym2.map.injective hqF_inj hmap₀
          rwa [← heq0]
      · rintro ⟨hne, hmem⟩
        refine ⟨hne_iff.mpr hne, ?_⟩
        rw [hE_float]
        have heγ : s((eF.symm y₁).1, (eF.symm y₂).1) ∈ γ.allEdges := by
          rw [hall_γ, ← hpreB_spec y₁, ← hpreB_spec y₂]
          have hmk : s(qF (preB y₁), qF (preB y₂)) = s(preB y₁, preB y₂).map qF := rfl
          rw [hmk]
          exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hmem))
        have hall : ∀ z ∈ s((eF.symm y₁).1, (eF.symm y₂).1),
            z ∈ γ.floatingVertsSet := fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hy1F
          · exact hy2F
        have hmk : s((eF.symm y₁).1, (eF.symm y₂).1).map mapF = s(y₁, y₂) := by
          rw [Sym2.map_mk, hmapF_eq _ hy1F, hmapF_eq _ hy2F]
          simp [eF.apply_symm_apply]
        rw [← hmk]
        exact Multiset.mem_map_of_mem _ (mem_edgesIn_iff.mpr ⟨heγ, hall⟩)
    have hreach_iff : ∀ y₁ y₂ : Fin γ.floatingPart.numVerts,
        γ.floatingPart.underlyingGraph.Reachable y₁ y₂ ↔
          αF.underlyingGraph.Reachable (preB y₁) (preB y₂) := by
      intro y₁ y₂
      constructor
      · rintro ⟨p⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj _ ih => exact ((hedge_iff a b).mp hadj).reachable.trans ih
      · intro hr
        have hwalk_F : ∀ {b₁ b₂ : Fin αF.numVerts} (p : αF.underlyingGraph.Walk b₁ b₂)
            (hb1 : qF b₁ ∈ γ.floatingVertsSet) (hb2 : qF b₂ ∈ γ.floatingVertsSet),
            γ.floatingPart.underlyingGraph.Reachable
              (eF ⟨qF b₁, hb1⟩) (eF ⟨qF b₂, hb2⟩) := by
          intro b₁ b₂ p hb1 hb2
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a b c hadj p' ih =>
            have hbF : qF b ∈ γ.floatingVertsSet :=
              hcomp_float a hb1 b (mem_compOf_iff.mpr hadj.reachable)
            have hpa : preB (eF ⟨qF a, hb1⟩) = a := by
              apply hqF_inj
              rw [hpreB_spec, eF.symm_apply_apply]
            have hpb : preB (eF ⟨qF b, hbF⟩) = b := by
              apply hqF_inj
              rw [hpreB_spec, eF.symm_apply_apply]
            have hadj' : γ.floatingPart.underlyingGraph.Adj
                (eF ⟨qF a, hb1⟩) (eF ⟨qF b, hbF⟩) :=
              (hedge_iff _ _).mpr (by rw [hpa, hpb]; exact hadj)
            exact hadj'.reachable.trans (ih hbF hb2)
        obtain ⟨p⟩ := hr
        have h1 : qF (preB y₁) ∈ γ.floatingVertsSet :=
          hpreB_spec y₁ ▸ (eF.symm y₁).2
        have h2 : qF (preB y₂) ∈ γ.floatingVertsSet :=
          hpreB_spec y₂ ▸ (eF.symm y₂).2
        have hres := hwalk_F p h1 h2
        have heq1 : eF ⟨qF (preB y₁), h1⟩ = y₁ := by
          have hsub : (⟨qF (preB y₁), h1⟩ : { x // x ∈ γ.floatingVertsSet }) =
              eF.symm y₁ := Subtype.ext (hpreB_spec y₁)
          rw [hsub, eF.apply_symm_apply]
        have heq2 : eF ⟨qF (preB y₂), h2⟩ = y₂ := by
          have hsub : (⟨qF (preB y₂), h2⟩ : { x // x ∈ γ.floatingVertsSet }) =
              eF.symm y₂ := Subtype.ext (hpreB_spec y₂)
          rw [hsub, eF.apply_symm_apply]
        rwa [heq1, heq2] at hres
    have hiso_pre : ∀ y : Fin γ.floatingPart.numVerts,
        y ∈ γ.floatingPart.isolatedSet → preB y ∈ αF.isolatedSet := by
      intro y hyI
      have hyF : qF (preB y) ∈ γ.floatingVertsSet :=
        hpreB_spec y ▸ (eF.symm y).2
      simp only [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        at hyI ⊢
      intro e he hye
      have hallF : ∀ b ∈ e, qF b ∈ γ.floatingVertsSet := by
        intro b hb
        have hr : αF.underlyingGraph.Reachable (preB y) b := by
          induction e using Sym2.ind with | _ u₁ u₂ =>
          rcases Sym2.mem_iff.mp hye with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hb with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · by_cases hEq : preB y = b
            · exact hEq ▸ SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable ⟨hEq, he⟩
          · by_cases hEq : preB y = b
            · exact hEq ▸ SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable ⟨hEq, by rwa [Sym2.eq_swap]⟩
          · exact SimpleGraph.Reachable.refl _
        exact hcomp_float (preB y) hyF b (mem_compOf_iff.mpr hr)
      have heγ : e.map qF ∈ γ.allEdges := by
        rw [hall_γ]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ he))
      have heIn : e.map qF ∈ edgesIn γ.floatingVertsSet γ.allEdges := by
        refine mem_edgesIn_iff.mpr ⟨heγ, fun x hx ↦ ?_⟩
        obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.mp hx
        exact hallF b hb
      have he_fl : (e.map qF).map mapF ∈ γ.floatingPart.allEdges := by
        rw [hE_float]; exact Multiset.mem_map_of_mem _ heIn
      have hy_in : y ∈ (e.map qF).map mapF := by
        refine Sym2.mem_map.mpr ⟨qF (preB y), Sym2.mem_map.mpr ⟨preB y, hye, rfl⟩, ?_⟩
        rw [hmapF_eq _ hyF]
        have hsub : (⟨qF (preB y), hyF⟩ : { x // x ∈ γ.floatingVertsSet }) =
            eF.symm y := Subtype.ext (hpreB_spec y)
        rw [hsub, eF.apply_symm_apply]
      rcases hyI ((e.map qF).map mapF) he_fl hy_in with hd | hcnt
      · left
        induction e using Sym2.ind with | _ u₁ u₂ =>
        have hu1 := hallF u₁ (Sym2.mem_mk_left u₁ u₂)
        have hu2 := hallF u₂ (Sym2.mem_mk_right u₁ u₂)
        rw [Sym2.map_mk, Sym2.map_mk, hmapF_eq _ hu1, hmapF_eq _ hu2,
          Sym2.mk_isDiag_iff] at hd
        have hEq := congrArg Subtype.val (eF.injective hd)
        rw [Sym2.mk_isDiag_iff]; exact hqF_inj hEq
      · right
        have hcnt_eq : γ.floatingPart.allEdges.count ((e.map qF).map mapF) =
            αF.allEdges.count e := by
          rw [hE_float]
          have hinj_mapF : ∀ e' ∈ edgesIn γ.floatingVertsSet γ.allEdges,
              e'.map mapF = (e.map qF).map mapF → e' = e.map qF := by
            intro e' he' hEq
            have hall' := (mem_edgesIn_iff.mp he').2
            induction e' using Sym2.ind with | _ x₁ x₂ =>
            induction e using Sym2.ind with | _ u₁ u₂ =>
            have hx1 := hall' x₁ (Sym2.mem_mk_left x₁ x₂)
            have hx2 := hall' x₂ (Sym2.mem_mk_right x₁ x₂)
            have hu1 := hallF u₁ (Sym2.mem_mk_left u₁ u₂)
            have hu2 := hallF u₂ (Sym2.mem_mk_right u₁ u₂)
            rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, hmapF_eq _ hx1, hmapF_eq _ hx2,
              hmapF_eq _ hu1, hmapF_eq _ hu2] at hEq
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : x₁ = qF u₁ := congrArg Subtype.val (eF.injective h1)
              have h2' : x₂ = qF u₂ := congrArg Subtype.val (eF.injective h2)
              rw [Sym2.map_mk, h1', h2']
            · have h1' : x₁ = qF u₂ := congrArg Subtype.val (eF.injective h1)
              have h2' : x₂ = qF u₁ := congrArg Subtype.val (eF.injective h2)
              rw [Sym2.map_mk, h1', h2', Sym2.eq_swap]
          rw [Multiset.count_map]
          have hfilt : (edgesIn γ.floatingVertsSet γ.allEdges).filter
              (fun e' ↦ (e.map qF).map mapF = e'.map mapF) =
              (edgesIn γ.floatingVertsSet γ.allEdges).filter (fun e' ↦ e.map qF = e') :=
            Multiset.filter_congr fun e' he' ↦
              ⟨fun h ↦ (hinj_mapF e' he' h.symm).symm, fun h ↦ by rw [h]⟩
          rw [hfilt, ← Multiset.countP_eq_card_filter]
          change (edgesIn γ.floatingVertsSet γ.allEdges).count (e.map qF) = αF.allEdges.count e
          rw [count_edgesIn_of_mem (mem_edgesIn_iff.mp heIn).2, hall_γ, Multiset.count_add]
          have hcR0 : (αR.allEdges.map (Sym2.map qR)).count (e.map qF) = 0 := by
            rw [Multiset.count_eq_zero]; intro hm
            obtain ⟨e₀, _, he₀⟩ := Multiset.mem_map.mp hm
            have hq_mem : qF (preB y) ∈ e₀.map qR := by
              rw [he₀]; exact Sym2.mem_map.mpr ⟨preB y, hye, rfl⟩
            obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hq_mem
            exact hfloat_notR _ hyF a ha
          rw [hcR0, zero_add,
            Multiset.count_map_eq_count' _ _ (Sym2.map.injective hqF_inj)]
        omega
    let fComp : Finset (Fin γ.floatingPart.numVerts) → Finset (Fin αF.numVerts) := fun S ↦
      if hne : S.Nonempty then compOf αF.allEdges (preB hne.choose) else ∅
    have hf_inj : Set.InjOn fComp (componentsFinset γ.floatingPart.allEdges : Set _) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_coe] at hS₁ hS₂
      have hne₁ := compOf_nonempty_vred hS₁
      have hne₂ := compOf_nonempty_vred hS₂
      dsimp only [fComp] at hEq
      simp only [hne₁, hne₂, ↓reduceDIte] at hEq
      have hmem : preB hne₁.choose ∈ compOf αF.allEdges (preB hne₂.choose) := by
        rw [← hEq]; exact mem_compOf_self αF.allEdges _
      have hrF : γ.floatingPart.underlyingGraph.Reachable hne₂.choose hne₁.choose :=
        (hreach_iff _ _).mpr (mem_compOf_iff.mp hmem)
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hS₂
      rw [← compOf_eq_of_mem hne₁.choose_spec, ← compOf_eq_of_mem hne₂.choose_spec]
      ext z; simp only [mem_compOf_iff]
      exact ⟨fun h ↦ hrF.trans h, fun h ↦ hrF.symm.trans h⟩
    have hnumC_le : γ.floatingPart.numComponents + 1 ≤ αF.numComponents := by
      dsimp only [ScalarDiagram.numComponents_eq]
      rw [← Finset.card_erase_add_one hB₀_mem]
      have hcard_le : (componentsFinset γ.floatingPart.allEdges).card ≤
          ((componentsFinset αF.allEdges).erase B₀).card := by
        refine Finset.card_le_card_of_injOn fComp ?_ hf_inj
        intro S hS
        rw [Finset.mem_coe] at hS ⊢
        have hne := compOf_nonempty_vred hS
        dsimp only [fComp]; simp only [hne, ↓reduceDIte]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        intro hEq
        have hmem : preB hne.choose ∈ B₀ := by
          rw [← hEq]; exact mem_compOf_self αF.allEdges _
        have hr0 := hB₀_reach (preB hne.choose) hmem
        rw [hpreB_spec] at hr0
        exact (Finset.mem_sdiff.mp (eF.symm hne.choose).2).2 (mem_compOf_iff.mpr hr0)
      omega
    have hnumI_le : γ.floatingPart.numIsolatedComponents ≤ αF.numIsolatedComponents := by
      dsimp only [ScalarDiagram.numIsolatedComponents_eq]
      refine Finset.card_le_card_of_injOn fComp ?_ (fun S₁ hS₁ S₂ hS₂ hEq ↦
        hf_inj (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 hEq)
      intro S hS
      rw [Finset.mem_coe] at hS ⊢
      obtain ⟨hSc, hSsub⟩ := Finset.mem_filter.mp hS
      have hne := compOf_nonempty_vred hSc
      dsimp only [fComp]; simp only [hne, ↓reduceDIte]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun b hb ↦ ?_⟩
      have hb_fl : qF b ∈ γ.floatingVertsSet :=
        hcomp_float (preB hne.choose) (hpreB_spec _ ▸ (eF.symm hne.choose).2) b hb
      let y : Fin γ.floatingPart.numVerts := eF ⟨qF b, hb_fl⟩
      have hpy : preB y = b := by
        apply hqF_inj; rw [hpreB_spec, eF.symm_apply_apply]
      have hrF : γ.floatingPart.underlyingGraph.Reachable hne.choose y :=
        (hreach_iff _ _).mpr (by rw [hpy]; exact mem_compOf_iff.mp hb)
      obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hSc
      have hchw : hne.choose ∈ compOf γ.floatingPart.allEdges v₀ := hv₀.symm ▸ hne.choose_spec
      have hyS : y ∈ S := by
        rw [← hv₀, ← compOf_eq_of_mem hchw]; exact mem_compOf_iff.mpr hrF
      exact hpy ▸ hiso_pre y (hSsub hyS)
    omega
  · have hempty : γ.floatingVertsSet = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneF
    have hnum0 : γ.floatingPart.numVerts = 0 := by
      dsimp only [floatingPart_numVerts]; rw [hempty, Finset.card_empty]
    have hC0 : γ.floatingPart.numComponents = 0 := by
      dsimp only [ScalarDiagram.numComponents_eq, componentsFinset_eq]
      rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty_iff]
      exact ⟨fun x ↦ Fin.elim0 (hnum0 ▸ x)⟩
    have hI0 : γ.floatingPart.numIsolatedComponents = 0 := by
      dsimp only [ScalarDiagram.numIsolatedComponents_eq]
      have hle : ((componentsFinset γ.floatingPart.allEdges).filter
          fun S ↦ S ⊆ γ.floatingPart.isolatedSet).card ≤
          (componentsFinset γ.floatingPart.allEdges).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      change _ ≤ γ.floatingPart.numComponents at hle
      omega
    have hαF_pos : 1 ≤ αF.numComponents := Finset.card_pos.mpr ⟨B₀, hB₀_mem⟩
    omega

/-- **Root/floating factorization (`lem:scalar-to-vector`)**: for any vector diagram $\alpha$
with $c$ floating components ($c_I$ of which are isolated),
$$n^{-(c + c_I)/2} Z_\alpha \simeq_\infty
\bigl(n^{-(c +
  c_I)/2} Z_{\alpha_{\textnormal{float}}}\bigr) \cdot Z_{\alpha_{\smallrootpic}}\,.$$ -/
theorem evalVector_eqInf_root_mul_floating (α : VectorDiagram) :
    let m := α.numFloatingComponents + α.numFloatingIsolatedComponents
    VectorDiagramEqInf
      (fun n A i ↦ (n : ℝ) ^ (-(m : ℝ) / 2) * α.evalVector A i)
      (fun n A i ↦ (n : ℝ) ^ (-(m : ℝ) / 2) * α.floatingPart.evalScalar A *
        α.rootComponent.evalVector A i) := by
  classical
  intro m
  let αR := α.rootComponent
  let αF := α.floatingPart
  let fR : Fin 1 → VectorDiagram := fun _ ↦ αR
  let fF : Fin 1 → ScalarDiagram := fun _ ↦ αF
  let G := graftMixed fR fF
  let N := (∑ j : Fin 1, (fR j).numNonRoot) + ∑ j : Fin 1, (fF j).numVerts
  let eVert :
      ((Σ j : Fin 1, Fin (fR j).numNonRoot) ⊕
       (Σ j : Fin 1, Fin (fF j).numVerts)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
  let P_bot : MixedIntersectionPattern fR fF :=
    ⟨⊥,
      fun r u v h ↦ by
        change graftMixedInclV fR fF r u = graftMixedInclV fR fF r v at h
        cases u using Fin.cases with
        | zero =>
          cases v using Fin.cases with
          | zero => rfl
          | succ v' => exact False.elim (Fin.succ_ne_zero _ h.symm)
        | succ u' =>
          cases v using Fin.cases with
          | zero => exact False.elim (Fin.succ_ne_zero _ h)
          | succ v' =>
            have hinj := eVert.injective (Fin.succ_inj.mp h)
            have hsig : (⟨r, u'⟩ : Σ j : Fin 1, Fin (fR j).numNonRoot) = ⟨r, v'⟩ :=
              Sum.inl.inj hinj
            exact congrArg Fin.succ (eq_of_heq (Sigma.mk.inj hsig).2),
      fun s u v h ↦ by
        change graftMixedInclS fR fF s u = graftMixedInclS fR fF s v at h
        have hinj := eVert.injective (Fin.succ_inj.mp h)
        have hsig : (⟨s, u⟩ : Σ j : Fin 1, Fin (fF j).numVerts) = ⟨s, v⟩ :=
          Sum.inr.inj hinj
        exact eq_of_heq (Sigma.mk.inj hsig).2⟩
  have hprod : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      (n : ℝ) ^ (-(m : ℝ) / 2) * αF.evalScalar A * αR.evalVector A i =
        (n : ℝ) ^ (-(m : ℝ) / 2) * α.evalVector A i +
          ∑ P ∈ (Finset.univ : Finset (MixedIntersectionPattern fR fF)).erase P_bot,
            (n : ℝ) ^ (-(m : ℝ) / 2) * (G.quotientBy P.1).evalVector A i := by
    intro n A i
    have hm_eq := prod_mixed_eval_eq_sum_intersectionPattern fR fF A i
    simp only [Fin.prod_univ_one] at hm_eq
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun P : MixedIntersectionPattern fR fF ↦ (G.quotientBy P.1).evalVector A i)
      (Finset.mem_univ P_bot)
    have hbot : (G.quotientBy P_bot.1).evalVector A i = α.evalVector A i :=
      (α.quotientBy_bot_iso).some.evalVector_eq A i
    calc (n : ℝ) ^ (-(m : ℝ) / 2) * αF.evalScalar A * αR.evalVector A i
      _ = (n : ℝ) ^ (-(m : ℝ) / 2) * (αR.evalVector A i * αF.evalScalar A) := by ring
      _ = (n : ℝ) ^ (-(m : ℝ) / 2) *
            ((G.quotientBy P_bot.1).evalVector A i +
              ∑ P ∈ Finset.univ.erase P_bot, (G.quotientBy P.1).evalVector A i) := by
          rw [hm_eq, ← hsplit]
      _ = (n : ℝ) ^ (-(m : ℝ) / 2) * α.evalVector A i +
            ∑ P ∈ Finset.univ.erase P_bot,
              (n : ℝ) ^ (-(m : ℝ) / 2) * (G.quotientBy P.1).evalVector A i := by
          rw [hbot, mul_add, Finset.mul_sum]
  have hneg_P : ∀ P : MixedIntersectionPattern fR fF, P ≠ P_bot →
      IsCombNegTerm (fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2)) (G.quotientBy P.1) := by
    intro P hP
    refine ⟨m, ScalarDiagram.coeffDecayHalf_pow_neg_half m, ?_⟩
    let γ := G.quotientBy P.1
    let q := rootedQuotientMap P.1
    let qR : Fin (αR.numNonRoot + 1) → Fin (γ.numNonRoot + 1) :=
      q ∘ graftMixedInclV fR fF 0
    let qF : Fin αF.numVerts → Fin (γ.numNonRoot + 1) :=
      q ∘ graftMixedInclS fR fF 0
    have hqR_inj : Function.Injective qR :=
      fun a b hab ↦ P.2.1 0 a b ((rootedQuotientMap_eq_iff P.1 _ _).mp hab)
    have hqF_inj : Function.Injective qF :=
      fun a b hab ↦ P.2.2 0 a b ((rootedQuotientMap_eq_iff P.1 _ _).mp hab)
    have hsrc : ∀ w : Fin (G.numNonRoot + 1),
        (∃ a : Fin (αR.numNonRoot + 1), w = graftMixedInclV fR fF 0 a) ∨
        (∃ b : Fin αF.numVerts, w = graftMixedInclS fR fF 0 b) := by
      intro w
      by_cases hw0 : w = 0
      · exact Or.inl ⟨0, hw0⟩
      · rcases h : eVert.symm (w.pred hw0) with ⟨r, x⟩ | ⟨s, x⟩
        · have hr : r = 0 := Subsingleton.elim _ _
          subst hr
          refine Or.inl ⟨x.succ, ?_⟩
          change w = (eVert (Sum.inl ⟨0, x⟩)).succ
          rw [← h, eVert.apply_symm_apply, Fin.succ_pred]
        · have hs : s = 0 := Subsingleton.elim _ _
          subst hs
          refine Or.inr ⟨x, ?_⟩
          change w = (eVert (Sum.inr ⟨0, x⟩)).succ
          rw [← h, eVert.apply_symm_apply, Fin.succ_pred]
    have hex_pair : ∃ u v : Fin (G.numNonRoot + 1), u ≠ v ∧ q u = q v := by
      by_contra hnone
      push Not at hnone
      apply hP
      ext u v
      change P.1.r u v ↔ u = v
      refine ⟨fun hr ↦ ?_, fun heq ↦ heq ▸ P.1.refl u⟩
      by_contra hne
      exact hnone u v hne ((rootedQuotientMap_eq_iff P.1 u v).mpr hr)
    obtain ⟨u, v, huv, hquv⟩ := hex_pair
    have hmap_RF : ∃ (a : Fin (αR.numNonRoot + 1)) (b : Fin αF.numVerts), qR a = qF b := by
      rcases hsrc u with ⟨au, rfl⟩ | ⟨bu, rfl⟩ <;> rcases hsrc v with ⟨av, rfl⟩ | ⟨bv, rfl⟩
      · exact False.elim (huv (congrArg _ (hqR_inj hquv)))
      · exact ⟨au, bv, hquv⟩
      · exact ⟨av, bu, hquv.symm⟩
      · exact False.elim (huv (congrArg _ (hqF_inj hquv)))
    obtain ⟨a₀, b₀, hab₀⟩ := hmap_RF
    have hall_γ : γ.allEdges =
        αR.allEdges.map (Sym2.map qR) + αF.allEdges.map (Sym2.map qF) := by
      have hG1 : G.edges1 =
          αR.edges1.map (Sym2.map (graftMixedInclV fR fF 0)) +
          αF.edges1.map (Sym2.map (graftMixedInclS fR fF 0)) :=
        congrArg₂ (· + ·) (Fin.sum_univ_one _) (Fin.sum_univ_one _)
      have hG2 : G.edges2 =
          αR.edges2.map (Sym2.map (graftMixedInclV fR fF 0)) +
          αF.edges2.map (Sym2.map (graftMixedInclS fR fF 0)) :=
        congrArg₂ (· + ·) (Fin.sum_univ_one _) (Fin.sum_univ_one _)
      change G.edges1.map (Sym2.map q) + G.edges2.map (Sym2.map q) = _
      rw [← Multiset.map_add, hG1, hG2]
      have hre : (αR.edges1.map (Sym2.map (graftMixedInclV fR fF 0)) +
          αF.edges1.map (Sym2.map (graftMixedInclS fR fF 0))) +
          (αR.edges2.map (Sym2.map (graftMixedInclV fR fF 0)) +
          αF.edges2.map (Sym2.map (graftMixedInclS fR fF 0))) =
          αR.allEdges.map (Sym2.map (graftMixedInclV fR fF 0)) +
          αF.allEdges.map (Sym2.map (graftMixedInclS fR fF 0)) := by
        dsimp only [allEdges_eq, ScalarDiagram.allEdges_eq]; simp_rw [Multiset.map_add]; abel
      rw [hre, Multiset.map_add, Multiset.map_map, Multiset.map_map]
      congr 1 <;> refine Multiset.map_congr rfl fun e _ ↦ ?_ <;>
        induction e using Sym2.ind with | _ x y => rfl
    have hR_walk : ∀ {a₁ a₂ : Fin (αR.numNonRoot + 1)},
        αR.underlyingGraph.Reachable a₁ a₂ → γ.underlyingGraph.Reachable (qR a₁) (qR a₂) := by
      intro a₁ a₂ hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj _ ih =>
        have hadj' : γ.underlyingGraph.Adj (qR x) (qR y) := by
          refine ⟨fun hEq ↦ hadj.1 (hqR_inj hEq), ?_⟩
          rw [hall_γ]
          have hmk : s(qR x, qR y) = s(x, y).map qR := rfl
          rw [hmk]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hadj.2))
        exact hadj'.reachable.trans ih
    have hR_reach : ∀ a : Fin (αR.numNonRoot + 1), γ.underlyingGraph.Reachable 0 (qR a) := by
      intro a
      have h0q : qR 0 = 0 := rootedQuotientMap_zero P.1
      have hr := hR_walk (α.rootComponent_isConnected.preconnected 0 a)
      rwa [h0q] at hr
    have hF_walk : ∀ {b₁ b₂ : Fin αF.numVerts},
        αF.underlyingGraph.Reachable b₁ b₂ → γ.underlyingGraph.Reachable (qF b₁) (qF b₂) := by
      intro b₁ b₂ hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj _ ih =>
        have hadj' : γ.underlyingGraph.Adj (qF x) (qF y) := by
          refine ⟨fun hEq ↦ hadj.1 (hqF_inj hEq), ?_⟩
          rw [hall_γ]
          have hmk : s(qF x, qF y) = s(x, y).map qF := rfl
          rw [hmk]
          exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hadj.2))
        exact hadj'.reachable.trans ih
    have hB₀_reach : ∀ b ∈ compOf αF.allEdges b₀, γ.underlyingGraph.Reachable 0 (qF b) :=
      fun b hb ↦ by
        have ha_r := hR_reach a₀
        rw [hab₀] at ha_r
        exact ha_r.trans (hF_walk (mem_compOf_iff.mp hb))
    have hfloat_pre : ∀ x ∈ γ.floatingVertsSet, ∃ b : Fin αF.numVerts, qF b = x := by
      intro x hx
      obtain ⟨w, hw⟩ := rootedQuotientMap_surjective P.1 x
      rcases hsrc w with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact False.elim ((Finset.mem_sdiff.mp hx).2 (mem_compOf_iff.mpr (hw ▸ hR_reach a)))
      · exact ⟨b, hw⟩
    have hcomp_bd := floating_comp_bound_of_mixed_quotient αR γ αF qR qF hqF_inj hall_γ hR_reach
      hF_walk hfloat_pre b₀ hB₀_reach
    have hγ_split := γ.combExponent_eq_root_add_floating
    have hγ_root_le : γ.rootComponent.combExponent ≤ 0 :=
      connected_combExponent_le_zero γ.rootComponent_isConnected
    have hγ_float_le := γ.floatingPart.combExponent_le_components
    change γ.combExponent ≤ (αF.numComponents + αF.numIsolatedComponents : ℤ) - 1
    omega
  let S_nonbot : Finset (MixedIntersectionPattern fR fF) := Finset.univ.erase P_bot
  refine ⟨S_nonbot.toList.map (fun P ↦ (fun n ↦ -((n : ℝ) ^ (-(m : ℝ) / 2)), G.quotientBy P.1)),
    ?_, ?_⟩
  · intro t ht
    obtain ⟨P, hP_mem, rfl⟩ := List.mem_map.mp ht
    have hP_ne : P ≠ P_bot := (Finset.mem_erase.mp (Finset.mem_toList.mp hP_mem)).1
    obtain ⟨k, ⟨C, hC, hbd⟩, hexp⟩ := hneg_P P hP_ne
    exact ⟨k, ⟨C, hC, fun n hn ↦ by simpa only [abs_neg] using hbd n hn⟩, hexp⟩
  · intro n hn A _ i
    dsimp only
    rw [hprod A i, List.map_map]
    have hsum := finset_toList_map_sum_vred S_nonbot
      (fun P ↦ -((n : ℝ) ^ (-(m : ℝ) / 2)) * (G.quotientBy P.1).evalVector A i)
    change _ = (S_nonbot.toList.map (fun P ↦
      -((n : ℝ) ^ (-(m : ℝ) / 2)) * (G.quotientBy P.1).evalVector A i)).sum
    rw [hsum]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring

/-! ### Section 4: Full Reduction of Order-1 Vector Diagrams (`cor:classify-full`) -/

private lemma scalar_isForest_numIsolatedComponents_zero {ρ : ScalarDiagram} (hρ : ρ.IsForest) :
    ρ.numIsolatedComponents = 0 := by
  classical
  dsimp only [ScalarDiagram.numIsolatedComponents_eq]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hsub
  obtain ⟨v, hvS⟩ := compOf_nonempty_vred hS
  obtain ⟨e, he, hve⟩ := ρ.no_isolated v
  have hvI := hsub hvS
  have hE_eq : ρ.allEdges = ρ.edges1 := by simp [ScalarDiagram.allEdges_eq, hρ.1.1]
  rcases (Finset.mem_filter.mp hvI).2 e he hve with hd | hge
  · exact hρ.1.2.2 e (by rw [← hE_eq]; exact he) hd
  · change 2 ≤ ρ.allEdges.count e at hge
    rw [hE_eq] at hge
    have hle := Multiset.nodup_iff_count_le_one.mp hρ.1.2.1 e
    omega

/-- **Full reduction of order-1 vector diagrams** (`cor:classify-full` +
`results-statement.tex:191-193`): every order-1 vector diagram $\alpha$ with $c$ floating
components ($c_I$ of which are isolated), scaled by $n^{-(c + c_I)/2}$, is
$\simeq_\infty$-equivalent to $Z_\tau \cdot n^{-c'/2} Z_\rho$ for a rooted tree $\tau \in
\mathcal{T}$ and an unlabeled forest $\rho \in \mathcal{F}_{\mathrm{scalar}}$ with
$c' = c - c_I$ components. -/
theorem eqInf_tree_mul_forest_of_orderOne (α : VectorDiagram)
    (hord : α.combExponent =
      (α.numFloatingComponents + α.numFloatingIsolatedComponents : ℤ)) :
    ∃ (τ : VectorDiagram) (ρ : ScalarDiagram),
      τ.IsTree ∧ ρ.IsForest ∧
      ρ.numComponents = α.numFloatingComponents - α.numFloatingIsolatedComponents ∧
      VectorDiagramEqInf
        (fun n A i ↦
          (n : ℝ) ^ (-((α.numFloatingComponents + α.numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
            α.evalVector A i)
        (fun n A i ↦
          τ.evalVector A i * ((n : ℝ) ^ (-(ρ.numComponents : ℝ) / 2) * ρ.evalScalar A)) := by
  have ⟨hroot_exp, hfloat_exp⟩ := (α.classify_full).2.mp hord
  obtain ⟨τ, hτ_tree, hτ_eq⟩ := α.rootComponent.eqInf_tree_of_connected_orderOne
    α.rootComponent_isConnected hroot_exp
  obtain ⟨ρ, hρ_for, hρ_c, hρ_eq⟩ := α.floatingPart.eqInf_forest_of_orderOne hfloat_exp
  refine ⟨τ, ρ, hτ_tree, hρ_for, hρ_c, ?_⟩
  have hfact := α.evalVector_eqInf_root_mul_floating
  have hcomm : VectorDiagramEqInf
      (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        (n : ℝ) ^ (-((α.numFloatingComponents + α.numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
          α.floatingPart.evalScalar A * α.rootComponent.evalVector A i)
      (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        α.rootComponent.evalVector A i *
          ((n : ℝ) ^ (-((α.numFloatingComponents + α.numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
            α.floatingPart.evalScalar A)) := by
    have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦
        (n : ℝ) ^ (-((α.numFloatingComponents + α.numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
          α.floatingPart.evalScalar A * α.rootComponent.evalVector A i) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) ↦ α.rootComponent.evalVector A i *
          ((n : ℝ) ^ (-((α.numFloatingComponents + α.numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
            α.floatingPart.evalScalar A)) := by
      funext n A i; ring
    rw [heq]; exact VectorDiagramEqInf.refl _
  have hordR : IsOrderAtMostOneVectorExpr (fun _ A i ↦ α.rootComponent.evalVector A i) := by
    refine ⟨[(fun _ ↦ 1, α.rootComponent)], ?_, fun n _ A _ i ↦ by simp⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    have hroot_le := connected_combExponent_le_zero α.rootComponent_isConnected
    exact ⟨0, coeffDecayHalf_const 1, by dsimp only; omega⟩
  have hordρ : IsOrderAtMostOneScalarExpr
      (fun n A ↦ (n : ℝ) ^ (-(ρ.numComponents : ℝ) / 2) * ρ.evalScalar A) := by
    refine ⟨[(fun n ↦ (n : ℝ) ^ (-(ρ.numComponents : ℝ) / 2), ρ)], ?_, fun n _ A _ ↦ by simp⟩
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    have hle := ρ.combExponent_le_components
    have hiso0 := scalar_isForest_numIsolatedComponents_zero hρ_for
    exact ⟨ρ.numComponents, ScalarDiagram.coeffDecayHalf_pow_neg_half _, by dsimp only; omega⟩
  have hmul := vectorDiagramEqInf_mul_scalar hτ_eq hρ_eq hordR hordρ
  exact VectorDiagramEqInf.trans (VectorDiagramEqInf.trans hfact hcomm) hmul

end VectorDiagram

end Papers.arxiv_2404_07881
