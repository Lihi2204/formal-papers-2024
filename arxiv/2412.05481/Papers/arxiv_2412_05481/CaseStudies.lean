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

public import Papers.arxiv_2412_05481.CaseStudiesCausal

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compositional Inference Case Studies — MFE, Reverse-MAP, and Theorem 7 (Appendix B.3 & Table 2)

This module completes **Theorem 7 (`thm:case_studies`, `tractability_of_compositional_queries`)**
by formalizing Appendix B.3 of *"A Compositional Atlas for Algebraic Circuits"*
(`arXiv:2412.05481`) and assembling all 8 rows (9 complexity bounds) of Table 2:

* **Most Frugal Explanation (MFE, `O(|C|)`)** (`appx:mfe`, `mfe_tractable`): proved via the
  bottom-up normalized-argmax circuit `mfeOptCircuit` (`≤ |C|` edges), together with
  `counterexample_mfe_mapping_step` refuting Appendix B.3.1's intermediate `MAPPING(·; 𝟙_{a=1})`
  step on `PROD-SCMP(τ_{-1}(AGG(C; H)), C)`.
* **Reverse-MAP (`O(|C|)`)** (`appx:rmap`, `reverseMAP_tractable`): `≤ 4 * |C| + 2` edges.
* **Theorem 7 (`tractability_of_compositional_queries`)**: unified packaging of all 9 bounds from
  Table 2.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal BigOperators

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}

/-! ## Section B.3.1: Most Frugal Explanation (MFE) and Counterexample to Appendix B.3.1 Step -/

/-- Semantic Most Frugal Explanation (MFE) query (`appx:mfe`, `main.tex:1661-1665`):
`max_h ∑_{i⁻} 𝟙[p(h, i⁻) = max_{h'} p(h', i⁻) > 0]`. -/
noncomputable def mfeValue [∀ i, Fintype (Dom i)]
    (H Iminus : Finset ι) (p : (∀ i, Dom i) → ℝ≥0) (x₀ : ∀ i, Dom i) : MaxTimesSemiring :=
  aggFn (fun x ↦
    (⟨(aggFn (fun y ↦
      if p y ≠ 0 ∧ p y = (aggFn (fun z ↦ (⟨p z⟩ : MaxTimesSemiring)) H y).val then (1 : ℕ)
      else 0) Iminus x : ℝ≥0)⟩ : MaxTimesSemiring)) H x₀

/-- Nodewise maximum over `H ∩ scope u` in `ℝ≥0` used by the normalized-argmax MFE circuit. -/
noncomputable def mfeNodeMax [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H : Finset ι) (u : N) (x : ∀ i, Dom i) : ℝ≥0 :=
  (aggFn (fun y ↦ (⟨C.eval u y⟩ : MaxTimesSemiring)) (H ∩ C.scope u) x).val

private theorem mfeNodeMax_congr [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H : Finset ι) (u : N) {x y : ∀ i, Dom i}
    (hxy : ∀ i ∈ C.scope u \ H, x i = y i) :
    mfeNodeMax C H u x = mfeNodeMax C H u y := by
  unfold mfeNodeMax
  congr 1
  apply aggFn_congr (V := C.scope u) (fun a b hab ↦ by congr 1; exact C.eval_congr u hab)
  intro i hi
  apply hxy i
  simp only [Finset.mem_sdiff, Finset.mem_inter] at hi ⊢
  exact ⟨hi.1, fun hH ↦ hi.2 ⟨hH, hi.1⟩⟩

private theorem eval_le_mfeNodeMax [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H : Finset ι) (u : N) (x : ∀ i, Dom i) :
    C.eval u x ≤ mfeNodeMax C H u x := by
  unfold mfeNodeMax
  rw [aggFn_eq_sum, MaxTimesSemiring.val_sum_eq_sup]
  let w : Assign Dom (H ∩ C.scope u) := restrict (H ∩ C.scope u) x
  have hov : override x w = x := by
    funext i; by_cases hi : i ∈ H ∩ C.scope u <;> simp [w, hi, restrict_eval]
  have hle : C.eval u (override x w) ≤
      Finset.univ.sup (fun w' : Assign Dom (H ∩ C.scope u) ↦ C.eval u (override x w')) :=
    Finset.le_sup (f := fun w' : Assign Dom (H ∩ C.scope u) ↦ C.eval u (override x w'))
      (Finset.mem_univ w)
  rwa [hov] at hle

private noncomputable def mfeInputMax [∀ i, Fintype (Dom i)]
    (H s : Finset ι) (fn : (∀ i, Dom i) → ℝ≥0) (x : ∀ i, Dom i) : ℝ≥0 :=
  (aggFn (fun y ↦ (⟨fn y⟩ : MaxTimesSemiring)) (H ∩ s) x).val

private theorem mfeInputMax_congr [∀ i, Fintype (Dom i)]
    (H s : Finset ι) {fn : (∀ i, Dom i) → ℝ≥0}
    (dep : ∀ x y, (∀ i ∈ s, x i = y i) → fn x = fn y)
    {x y : ∀ i, Dom i} (hxy : ∀ i ∈ s, x i = y i) :
    mfeInputMax H s fn x = mfeInputMax H s fn y := by
  unfold mfeInputMax
  congr 1
  apply aggFn_congr (V := s) (fun a b hab ↦ by congr 1; exact dep a b hab)
  intro i hi
  exact hxy i (Finset.mem_sdiff.mp hi).1

private theorem mfeInputMax_eq_mfeNodeMax [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H : Finset ι) {u : N} {s : Finset ι}
    {fn : (∀ i, Dom i) → ℝ≥0} {dep : ∀ x y, (∀ i ∈ s, x i = y i) → fn x = fn y}
    (hku : C.kind u = .input s fn dep) (x : ∀ i, Dom i) :
    mfeInputMax H s fn x = mfeNodeMax C H u x := by
  unfold mfeInputMax mfeNodeMax
  rw [C.scope_input hku]
  congr 1; rw [aggFn_eq_sum, aggFn_eq_sum]
  refine Finset.sum_congr rfl fun w _ ↦ by congr 1; exact (C.eval_input hku _).symm

/-- Bottom-up `O(|C|)` normalized-argmax circuit `mfeOptCircuit` over `ℕ` computing
`opt_u(x) = 𝟙[p_u(x) = max_{h ∈ H ∩ scope u} p_u(h, i⁻) > 0]` at every node `u` of `C`.
For `H`-only sum nodes (`scope u ⊆ H`, nonempty), retains only children achieving the scalar
maximum `M_u > 0`; for `I⁻`-overlapping sum nodes, retains all children; for product nodes,
keeps the binary product. -/
noncomputable def mfeOptCircuit [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H Iminus : Finset ι) (x₀ : ∀ i, Dom i) :
    AlgCircuit ι Dom ℕ N where
  kind u :=
    match C.kind u with
    | .input s fn dep =>
        .input s (fun x ↦ if fn x ≠ 0 ∧ fn x = mfeInputMax H s fn x then 1 else 0)
          fun x y hxy ↦ by
            rw [dep x y hxy, mfeInputMax_congr H s dep hxy]
    | .prod l r => .prod l r
    | .sum cs hne =>
        if (C.scope u ∩ Iminus).Nonempty then .sum cs hne
        else if C.scope u = ∅ then
          .input ∅ (fun _ ↦ if C.eval u x₀ ≠ 0 then 1 else 0) (fun _ _ _ ↦ rfl)
        else
          let mu := mfeNodeMax C H u x₀
          let kept := cs.filter fun v ↦ decide (mfeNodeMax C H v x₀ = mu ∧ mu ≠ 0)
          if hkept : kept ≠ [] then .sum kept hkept
          else .input (C.scope u) (fun _ ↦ 0) (fun _ _ _ ↦ rfl)
  rank := C.rank
  root := C.root
  sum_lt u cs hne v hk hv := by
    cases hku : C.kind u with
    | input _ _ _ => simp only [hku] at hk; cases hk
    | prod _ _ => simp only [hku] at hk; cases hk
    | sum cs0 hne0 =>
      simp only [hku] at hk
      by_cases hI : (C.scope u ∩ Iminus).Nonempty
      · simp only [hI, ↓reduceIte] at hk; cases hk; exact C.sum_lt u cs hne v hku hv
      · simp only [hI, ↓reduceIte] at hk
        by_cases hemp : C.scope u = ∅
        · simp only [hemp, ↓reduceIte] at hk; cases hk
        · simp only [hemp, ↓reduceIte] at hk
          split_ifs at hk with hkept
          cases hk
          exact C.sum_lt u cs0 hne0 v hku (List.mem_filter.mp hv).1
  prod_lt u l r hk := by
    cases hku : C.kind u with
    | input _ _ _ => simp only [hku] at hk; cases hk
    | sum cs0 hne0 =>
      simp only [hku] at hk
      by_cases hI : (C.scope u ∩ Iminus).Nonempty
      · simp only [hI, ↓reduceIte] at hk; cases hk
      · simp only [hI, ↓reduceIte] at hk
        by_cases hemp : C.scope u = ∅
        · simp only [hemp, ↓reduceIte] at hk; cases hk
        · simp only [hemp, ↓reduceIte] at hk
          split_ifs at hk with hkept
    | prod l0 r0 => simp only [hku] at hk; cases hk; exact C.prod_lt u l r hku

private theorem list_sum_map_eq_fin_sum {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ihl =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_cons_zero, ihl]
    rfl

private theorem foldr_union_const_mfe {α : Type*} (l : List α) (hne : l ≠ []) (A : Finset ι) :
    (l.map fun _ ↦ A).foldr (· ∪ ·) ∅ = A := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b bs =>
      rw [List.map_cons, List.foldr_cons, ih (List.cons_ne_nil b bs), Finset.union_idempotent]

private theorem mfeOptCircuit_kind_input [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H Iminus : Finset ι) (x₀ : ∀ i, Dom i)
    {u : N} {s : Finset ι} {fn : (∀ i, Dom i) → ℝ≥0}
    {dep : ∀ x y, (∀ i ∈ s, x i = y i) → fn x = fn y} (hku : C.kind u = .input s fn dep) :
    ∃ dep', (C.mfeOptCircuit H Iminus x₀).kind u =
      .input s (fun x ↦ if fn x ≠ 0 ∧ fn x = mfeInputMax H s fn x then 1 else 0) dep' :=
  ⟨fun x y hxy ↦ by rw [dep x y hxy, mfeInputMax_congr H s dep hxy],
    by simp only [mfeOptCircuit, hku]⟩

private theorem mfeOptCircuit_scope [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (hsm : C.IsSmooth) (H Iminus : Finset ι)
    (x₀ : ∀ i, Dom i) (u : N) :
    (C.mfeOptCircuit H Iminus x₀).scope u = C.scope u := by
  set M := C.mfeOptCircuit H Iminus x₀
  induction u using C.induction_on with
  | h u ih =>
    cases hku : C.kind u with
    | input s fn dep =>
      obtain ⟨_, hk⟩ := C.mfeOptCircuit_kind_input H Iminus x₀ hku
      rw [M.scope_input hk, C.scope_input hku]
    | prod l r =>
      have hk : M.kind u = .prod l r := by simp only [M, mfeOptCircuit, hku]
      have hlt := C.prod_lt u l r hku
      rw [M.scope_prod hk, C.scope_prod hku, ih l hlt.1, ih r hlt.2]
    | sum cs hne =>
      by_cases hI : (C.scope u ∩ Iminus).Nonempty
      · have hk : M.kind u = .sum cs hne := by simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]
        rw [M.scope_sum hk, C.scope_sum hku]
        congr 1; exact List.map_congr_left fun v hv ↦ ih v (C.sum_lt u cs hne v hku hv)
      · by_cases hemp : C.scope u = ∅
        · have hk : M.kind u =
              .input ∅ (fun _ ↦ if C.eval u x₀ ≠ 0 then 1 else 0) (fun _ _ _ ↦ rfl) := by
            simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
          rw [M.scope_input hk, hemp]
        · let mu := mfeNodeMax C H u x₀
          let kept := cs.filter fun v ↦ decide (mfeNodeMax C H v x₀ = mu ∧ mu ≠ 0)
          by_cases hkept : kept ≠ []
          · have hk : M.kind u = .sum kept hkept := by
              simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
              split_ifs with h'
              · rfl
              · exact (h' hkept).elim
            rw [M.scope_sum hk]
            have hmap : kept.map M.scope = kept.map fun _ ↦ C.scope u :=
              List.map_congr_left fun v hv ↦ by
                have hv' := (List.mem_filter.mp hv).1
                rw [ih v (C.sum_lt u cs hne v hku hv'), C.scope_child_eq_of_smooth hsm hku hv']
            rw [hmap, foldr_union_const_mfe kept hkept]
          · have hk : M.kind u = .input (C.scope u) (fun _ ↦ 0) (fun _ _ _ ↦ rfl) := by
              simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
              split_ifs with h'
              · exact (hkept h').elim
              · rfl
            rw [M.scope_input hk]

private theorem mfeOptCircuit_numEdges_le [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (H Iminus : Finset ι) (x₀ : ∀ i, Dom i) :
    (C.mfeOptCircuit H Iminus x₀).numEdges ≤ C.numEdges := by
  set M := C.mfeOptCircuit H Iminus x₀
  rw [numEdges_eq, numEdges_eq]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  cases hku : C.kind u with
  | input s fn dep =>
    obtain ⟨_, hk⟩ := C.mfeOptCircuit_kind_input H Iminus x₀ hku
    rw [M.outDegree_input hk, C.outDegree_input hku]
  | prod l r =>
    have hk : M.kind u = .prod l r := by simp only [M, mfeOptCircuit, hku]
    rw [M.outDegree_prod hk, C.outDegree_prod hku]
  | sum cs hne =>
    rw [C.outDegree_sum hku]
    by_cases hI : (C.scope u ∩ Iminus).Nonempty
    · have hk : M.kind u = .sum cs hne := by simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]
      rw [M.outDegree_sum hk]
    · by_cases hemp : C.scope u = ∅
      · have hk : M.kind u =
            .input ∅ (fun _ ↦ if C.eval u x₀ ≠ 0 then 1 else 0) (fun _ _ _ ↦ rfl) := by
          simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
        rw [M.outDegree_input hk]; exact Nat.zero_le _
      · let mu := mfeNodeMax C H u x₀
        let kept := cs.filter fun v ↦ decide (mfeNodeMax C H v x₀ = mu ∧ mu ≠ 0)
        by_cases hkept : kept ≠ []
        · have hk : M.kind u = .sum kept hkept := by
            simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
            split_ifs with h'
            · rfl
            · exact (h' hkept).elim
          rw [M.outDegree_sum hk]
          exact List.length_filter_le _ _
        · have hk : M.kind u = .input (C.scope u) (fun _ ↦ 0) (fun _ _ _ ↦ rfl) := by
            simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
            split_ifs with h'
            · exact (hkept h').elim
            · rfl
          rw [M.outDegree_input hk]
          exact Nat.zero_le _

private theorem mfeOptCircuit_eval [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N) (hsm : C.IsSmooth) (hdec : C.IsDecomposable)
    (hb : C.HasBoundedScopes) {H Iminus : Finset ι} (hdHI : Disjoint H Iminus)
    (hvars : C.vars = H ∪ Iminus)
    (hhdet : C.IsXDeterministic H) (hidet : C.IsXDeterministic Iminus)
    (x₀ : ∀ i, Dom i) (u : N) (x : ∀ i, Dom i) :
    (C.mfeOptCircuit H Iminus x₀).eval u x =
      if C.eval u x ≠ 0 ∧ C.eval u x = mfeNodeMax C H u x then 1 else 0 := by
  classical
  set M := C.mfeOptCircuit H Iminus x₀
  induction u using C.induction_on with
  | h u ih =>
    cases hku : C.kind u with
    | input s fn dep =>
      obtain ⟨_, hk⟩ := C.mfeOptCircuit_kind_input H Iminus x₀ hku
      rw [M.eval_input hk, C.eval_input hku, mfeInputMax_eq_mfeNodeMax C H hku x]
    | prod l r =>
      have hk : M.kind u = .prod l r := by simp [M, mfeOptCircuit, hku]
      have hlt := C.prod_lt u l r hku
      rw [M.eval_prod hk, ih l hlt.1, ih r hlt.2, C.eval_prod hku]
      have hMprod : mfeNodeMax C H u x = mfeNodeMax C H l x * mfeNodeMax C H r x := by
        unfold mfeNodeMax
        have hfun : (fun y ↦ (⟨C.eval u y⟩ : MaxTimesSemiring)) =
            prodFn (fun y ↦ (⟨C.eval l y⟩ : MaxTimesSemiring))
              (fun y ↦ (⟨C.eval r y⟩ : MaxTimesSemiring)) := by
          funext y; apply MaxTimesSemiring.ext; rw [prodFn_eq]; exact C.eval_prod hku y
        have hsub : H ∩ C.scope u ⊆ C.scope l ∪ C.scope r := by
          rw [← C.scope_prod hku]; exact Finset.inter_subset_right
        have hdlr : Disjoint (C.scope l) (C.scope r) := (isDecomposable_iff C).mp hdec u l r hku
        rw [hfun, aggFn_mul_of_disjoint
          (fun a b hab ↦ by congr 1; exact C.eval_congr l hab)
          (fun a b hab ↦ by congr 1; exact C.eval_congr r hab) hdlr hsub]
        have hl_eq : H ∩ C.scope u ∩ C.scope l = H ∩ C.scope l := by
          ext i; simp only [Finset.mem_inter, C.scope_prod hku, Finset.mem_union]; tauto
        have hr_eq : H ∩ C.scope u ∩ C.scope r = H ∩ C.scope r := by
          ext i; simp only [Finset.mem_inter, C.scope_prod hku, Finset.mem_union]; tauto
        rw [hl_eq, hr_eq, MaxTimesSemiring.mul_val]
      rw [hMprod]
      have hle_l := eval_le_mfeNodeMax C H l x
      have hle_r := eval_le_mfeNodeMax C H r x
      by_cases hl : C.eval l x ≠ 0 ∧ C.eval l x = mfeNodeMax C H l x
      · by_cases hr : C.eval r x ≠ 0 ∧ C.eval r x = mfeNodeMax C H r x
        · have hboth : C.eval l x * C.eval r x ≠ 0 ∧
              C.eval l x * C.eval r x = mfeNodeMax C H l x * mfeNodeMax C H r x :=
            ⟨mul_ne_zero hl.1 hr.1, by rw [hl.2, hr.2]⟩
          split_ifs; rfl
        · have hnot : ¬(C.eval l x * C.eval r x ≠ 0 ∧
              C.eval l x * C.eval r x = mfeNodeMax C H l x * mfeNodeMax C H r x) := by
            rintro ⟨hmne, hmeq⟩
            apply hr
            refine ⟨right_ne_zero_of_mul hmne, ?_⟩
            rw [hl.2] at hmeq
            exact mul_left_cancel₀ (hl.2 ▸ hl.1) hmeq
          split_ifs; rfl
      · have hnot : ¬(C.eval l x * C.eval r x ≠ 0 ∧
            C.eval l x * C.eval r x = mfeNodeMax C H l x * mfeNodeMax C H r x) := by
          rintro ⟨hmne, hmeq⟩
          apply hl
          have hln : C.eval l x ≠ 0 := left_ne_zero_of_mul hmne
          have hrn : C.eval r x ≠ 0 := right_ne_zero_of_mul hmne
          refine ⟨hln, le_antisymm hle_l ?_⟩
          by_contra hlt_l
          have hlt' : C.eval l x < mfeNodeMax C H l x := lt_of_not_ge hlt_l
          have h1 : C.eval l x * C.eval r x < mfeNodeMax C H l x * C.eval r x :=
            mul_lt_mul_of_pos_right hlt' (pos_iff_ne_zero.mpr hrn)
          have h2 : mfeNodeMax C H l x * C.eval r x ≤ mfeNodeMax C H l x * mfeNodeMax C H r x :=
            mul_le_mul_of_nonneg_left hle_r zero_le
          exact ne_of_lt (lt_of_lt_of_le h1 h2) hmeq
        split_ifs <;> rfl
    | sum cs hne =>
      by_cases hI : (C.scope u ∩ Iminus).Nonempty
      · have hk : M.kind u = .sum cs hne := by simp [M, mfeOptCircuit, hku, hI]
        rw [M.eval_sum hk]
        have hndisjI : ¬Disjoint (C.scope u) Iminus := fun hd ↦
          hI.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
        have hsuppI := ((isXDeterministic_iff C Iminus).mp hidet u cs hne hku).resolve_left hndisjI
        have hunique : ∀ (i j : Fin cs.length), i ≠ j →
            mfeNodeMax C H (cs.get i) x ≠ 0 →
            ∀ w : Assign Dom (H ∩ C.scope u), C.eval (cs.get j) (override x w) = 0 := by
          intro i j hij hneM w
          unfold mfeNodeMax at hneM
          rw [aggFn_eq_sum, MaxTimesSemiring.val_sum_eq_sup] at hneM
          have hex : ∃ w₁ : Assign Dom (H ∩ C.scope (cs.get i)),
              C.eval (cs.get i) (override x w₁) ≠ 0 := by
            by_contra hall; push Not at hall
            apply hneM
            exact le_antisymm (Finset.sup_le fun w₁ _ ↦ le_of_eq (hall w₁)) zero_le
          obtain ⟨w₁, hw₁⟩ := hex
          apply hsuppI i j hij (override x w₁) (override x w) _ hw₁
          intro k hk_mem
          have hkI : k ∈ Iminus := (Finset.mem_inter.mp hk_mem).2
          have hkH : k ∉ H := Finset.disjoint_right.mp hdHI hkI
          rw [override_not_mem _ _ (fun h ↦ hkH (Finset.mem_inter.mp h).1),
              override_not_mem _ _ (fun h ↦ hkH (Finset.mem_inter.mp h).1)]
        have hlhs : (cs.map fun v ↦ M.eval v x).sum =
            ∑ i : Fin cs.length,
              if C.eval (cs.get i) x ≠ 0 ∧ C.eval (cs.get i) x = mfeNodeMax C H (cs.get i) x
              then (1 : ℕ) else 0 := by
          have h1 : cs.map (fun v ↦ M.eval v x) = cs.map (fun v ↦
              if C.eval v x ≠ 0 ∧ C.eval v x = mfeNodeMax C H v x then 1 else 0) :=
            List.map_congr_left fun v hv ↦ ih v (C.sum_lt u cs hne v hku hv)
          rw [h1, list_sum_map_eq_fin_sum]
        rw [hlhs]
        by_cases hexM : ∃ i : Fin cs.length, mfeNodeMax C H (cs.get i) x ≠ 0
        · obtain ⟨i₀, hi₀⟩ := hexM
          have hzero_other : ∀ j : Fin cs.length, j ≠ i₀ →
              ∀ w : Assign Dom (H ∩ C.scope u), C.eval (cs.get j) (override x w) = 0 :=
            fun j hji w ↦ hunique i₀ j hji.symm hi₀ w
          have heval_other : ∀ j : Fin cs.length, j ≠ i₀ → C.eval (cs.get j) x = 0 := fun j hji ↦ by
            have hw := hzero_other j hji (restrict (H ∩ C.scope u) x)
            have hov : override x (restrict (H ∩ C.scope u) x) = x := by
              funext k; by_cases hk' : k ∈ H ∩ C.scope u <;> simp [hk', restrict_eval]
            rwa [hov] at hw
          have heval_u_w : ∀ w : Assign Dom (H ∩ C.scope u),
              C.eval u (override x w) = C.eval (cs.get i₀) (override x w) := fun w ↦ by
            rw [C.eval_sum hku, list_sum_map_eq_fin_sum, Finset.sum_eq_single i₀]
            · intro j _ hji; exact hzero_other j hji w
            · intro h; exact (h (Finset.mem_univ i₀)).elim
          have heval_u_x : C.eval u x = C.eval (cs.get i₀) x := by
            have hw := heval_u_w (restrict (H ∩ C.scope u) x)
            have hov : override x (restrict (H ∩ C.scope u) x) = x := by
              funext k; by_cases hk' : k ∈ H ∩ C.scope u <;> simp [hk', restrict_eval]
            rwa [hov] at hw
          have hM_eq : mfeNodeMax C H u x = mfeNodeMax C H (cs.get i₀) x := by
            unfold mfeNodeMax
            have hsc_i₀ : C.scope (cs.get i₀) = C.scope u :=
              C.scope_child_eq_of_smooth hsm hku (List.get_mem _ _)
            rw [hsc_i₀]; congr 1; rw [aggFn_eq_sum, aggFn_eq_sum]
            refine Finset.sum_congr rfl fun w _ ↦ by congr 1; exact heval_u_w w
          rw [Finset.sum_eq_single i₀, heval_u_x, hM_eq]
          · intro j _ hji
            rw [heval_other j hji]
            simp
          · intro h; exact (h (Finset.mem_univ i₀)).elim
        · push Not at hexM
          have hall0 : ∀ j : Fin cs.length, C.eval (cs.get j) x = 0 := fun j ↦
            le_antisymm ((eval_le_mfeNodeMax C H (cs.get j) x).trans (le_of_eq (hexM j))) zero_le
          have hu0 : C.eval u x = 0 := by
            rw [C.eval_sum hku, list_sum_map_eq_fin_sum]
            exact Finset.sum_eq_zero fun j _ ↦ hall0 j
          rw [hu0]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hall0 j]; simp
      · have huH : C.scope u ⊆ H := by
          intro v hv
          have hvV : v ∈ H ∪ Iminus := hvars ▸ (hasBoundedScopes_iff C).mp hb u hv
          rcases Finset.mem_union.mp hvV with hH | hIm
          · exact hH
          · exact (hI ⟨v, Finset.mem_inter.mpr ⟨hv, hIm⟩⟩).elim
        by_cases hemp : C.scope u = ∅
        · have hk : M.kind u =
              .input ∅ (fun _ ↦ if C.eval u x₀ ≠ 0 then 1 else 0) (fun _ _ _ ↦ rfl) := by
            simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
          rw [M.eval_input hk]
          have hconst : C.eval u x = C.eval u x₀ :=
            C.eval_congr u fun v hv ↦ (Finset.notMem_empty v (hemp ▸ hv)).elim
          have hM : mfeNodeMax C H u x = C.eval u x := by
            unfold mfeNodeMax; rw [hemp, Finset.inter_empty, aggFn_empty]
          rw [hM, hconst]; simp
        · have hM_const_u : mfeNodeMax C H u x = mfeNodeMax C H u x₀ :=
            mfeNodeMax_congr C H u fun i hi ↦
              ((Finset.mem_sdiff.mp hi).2 (huH (Finset.mem_sdiff.mp hi).1)).elim
          have hM_const_v : ∀ v ∈ cs, mfeNodeMax C H v x = mfeNodeMax C H v x₀ := fun v hv ↦
            mfeNodeMax_congr C H v fun i hi ↦ by
              have hi' := Finset.mem_sdiff.mp hi
              rw [C.scope_child_eq_of_smooth hsm hku hv] at hi'
              exact (hi'.2 (huH hi'.1)).elim
          have hndisjH : ¬Disjoint (C.scope u) H := by
            obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            exact Finset.not_disjoint_iff.mpr ⟨v, hv, huH hv⟩
          have hsuppH := ((isXDeterministic_iff C H).mp hhdet u cs hne hku).resolve_left hndisjH
          have heval_eq_max : ∀ y, (⟨C.eval u y⟩ : MaxTimesSemiring) =
              (cs.map fun v ↦ (⟨C.eval v y⟩ : MaxTimesSemiring)).sum := fun y ↦ by
            rw [C.eval_sum hku, list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
            have huniq_y : ∀ (i j : Fin cs.length), i ≠ j →
                C.eval (cs.get i) y ≠ 0 → C.eval (cs.get j) y = 0 :=
              fun i j hij hne1 ↦ hsuppH i j hij y y (fun _ _ ↦ rfl) hne1
            by_cases hex : ∃ i : Fin cs.length, C.eval (cs.get i) y ≠ 0
            · obtain ⟨i₀, hi₀⟩ := hex
              rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
              · intro j _ hji; apply MaxTimesSemiring.ext; exact huniq_y i₀ j hji.symm hi₀
              · intro h; exact (h (Finset.mem_univ i₀)).elim
              · intro j _ hji; exact huniq_y i₀ j hji.symm hi₀
              · intro h; exact (h (Finset.mem_univ i₀)).elim
            · push Not at hex
              apply MaxTimesSemiring.ext
              rw [Finset.sum_eq_zero fun i _ ↦ hex i, MaxTimesSemiring.val_sum_eq_sup]
              exact (le_antisymm (Finset.sup_le fun i _ ↦ le_of_eq (hex i)) zero_le).symm
          have hM_sum : mfeNodeMax C H u x₀ =
              ((cs.map fun v ↦ (⟨mfeNodeMax C H v x₀⟩ : MaxTimesSemiring)).sum).val := by
            unfold mfeNodeMax
            have h1 : aggFn (fun y ↦ (⟨C.eval u y⟩ : MaxTimesSemiring)) (H ∩ C.scope u) x₀ =
                (cs.map fun v ↦
                  aggFn (fun y ↦ (⟨C.eval v y⟩ : MaxTimesSemiring)) (H ∩ C.scope v) x₀).sum := by
              have hf : (fun y ↦ (⟨C.eval u y⟩ : MaxTimesSemiring)) =
                  fun y ↦ (cs.map fun v ↦ (⟨C.eval v y⟩ : MaxTimesSemiring)).sum :=
                funext heval_eq_max
              rw [hf, aggFn_list_sum]
              congr 1
              exact List.map_congr_left fun v hv ↦ by
                rw [C.scope_child_eq_of_smooth hsm hku hv]
            rw [h1]
          let mu := mfeNodeMax C H u x₀
          let kept := cs.filter fun v ↦ decide (mfeNodeMax C H v x₀ = mu ∧ mu ≠ 0)
          have hMv_le : ∀ v ∈ cs, mfeNodeMax C H v x₀ ≤ mu := fun v hv ↦ by
            change mfeNodeMax C H v x₀ ≤ mfeNodeMax C H u x₀
            rw [hM_sum]
            clear hM_sum hku hne hI hemp huH hM_const_u hM_const_v hndisjH hsuppH heval_eq_max ih
            induction cs with
            | nil => cases hv
            | cons a l ihl =>
              simp only [List.map_cons, List.sum_cons, MaxTimesSemiring.add_val]
              rcases List.mem_cons.mp hv with rfl | hvl
              · exact le_max_left _ _
              · exact (ihl hvl).trans (le_max_right _ _)
          by_cases hkept : kept ≠ []
          · have hk : M.kind u = .sum kept hkept := by
              simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
              split_ifs with h'
              · rfl
              · exact (h' hkept).elim
            rw [M.eval_sum hk, hM_const_u]
            have hkept_eval : (kept.map fun v ↦ M.eval v x).sum =
                (cs.map fun v ↦ if C.eval v x ≠ 0 ∧ C.eval v x = mu then (1 : ℕ) else 0).sum := by
              have h1 : kept.map (fun v ↦ M.eval v x) = kept.map (fun v ↦
                  if C.eval v x ≠ 0 ∧ C.eval v x = mu then (1 : ℕ) else 0) :=
                List.map_congr_left fun v hv ↦ by
                  have hfv := List.mem_filter.mp hv
                  have hveq : mfeNodeMax C H v x₀ = mu := (of_decide_eq_true hfv.2).1
                  rw [ih v (C.sum_lt u cs hne v hku hfv.1), hM_const_v v hfv.1, hveq]
              rw [h1]
              have hdrop : ∀ (l : List N), (∀ v ∈ l, mfeNodeMax C H v x = mfeNodeMax C H v x₀) →
                  (∀ v ∈ l, mfeNodeMax C H v x₀ ≤ mu) →
                  ((l.filter fun v ↦ decide (mfeNodeMax C H v x₀ = mu ∧ mu ≠ 0)).map
                    fun v ↦ if C.eval v x ≠ 0 ∧ C.eval v x = mu then (1 : ℕ) else 0).sum =
                  (l.map fun v ↦ if C.eval v x ≠ 0 ∧ C.eval v x = mu then (1 : ℕ) else 0).sum := by
                intro l hl_c hl_le
                induction l with
                | nil => simp
                | cons a l ihl =>
                  simp only [List.filter_cons, List.map_cons, List.sum_cons]
                  have ih' := ihl (fun v hv ↦ hl_c v (List.mem_cons_of_mem _ hv))
                    (fun v hv ↦ hl_le v (List.mem_cons_of_mem _ hv))
                  by_cases ha : mfeNodeMax C H a x₀ = mu ∧ mu ≠ 0
                  · simp only [decide_eq_true ha, ↓reduceIte, List.map_cons, List.sum_cons, ih']
                  · have hzero : ¬(C.eval a x ≠ 0 ∧ C.eval a x = mu) := by
                      rintro ⟨hne_a, heq_a⟩
                      apply ha
                      have hle1 : mu ≤ mfeNodeMax C H a x₀ := by
                        rw [← heq_a, ← hl_c a (List.mem_cons_self ..)]
                        exact eval_le_mfeNodeMax C H a x
                      exact ⟨le_antisymm (hl_le a (List.mem_cons_self ..)) hle1, heq_a ▸ hne_a⟩
                    simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, hzero, zero_add,
                      ih']
              exact hdrop cs hM_const_v hMv_le
            rw [hkept_eval, list_sum_map_eq_fin_sum, C.eval_sum hku, list_sum_map_eq_fin_sum]
            by_cases hex : ∃ i : Fin cs.length, C.eval (cs.get i) x ≠ 0
            · obtain ⟨i₀, hi₀⟩ := hex
              have h0o : ∀ j : Fin cs.length, j ≠ i₀ → C.eval (cs.get j) x = 0 :=
                fun j hji ↦ hsuppH i₀ j hji.symm x x (fun _ _ ↦ rfl) hi₀
              rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
              · intro j _ hji; exact h0o j hji
              · intro h; exact (h (Finset.mem_univ i₀)).elim
              · intro j _ hji; rw [h0o j hji]; simp
              · intro h; exact (h (Finset.mem_univ i₀)).elim
            · push Not at hex
              rw [Finset.sum_eq_zero fun i _ ↦ hex i]
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
              exact Finset.sum_eq_zero fun i _ ↦ by rw [hex i]; simp
          · have hk : M.kind u = .input (C.scope u) (fun _ ↦ 0) (fun _ _ _ ↦ rfl) := by
              simp only [M, mfeOptCircuit, hku, hI, ↓reduceIte]; simp only [hemp, ↓reduceIte]
              split_ifs with h'
              · exact (hkept h').elim
              · rfl
            rw [M.eval_input hk]
            have hmu0 : mu = 0 := by
              by_contra hne_mu
              have hex_max : ∃ v ∈ cs, mfeNodeMax C H v x₀ = mu := by
                have h1 : mu = ((cs.map fun v ↦
                    (⟨mfeNodeMax C H v x₀⟩ : MaxTimesSemiring)).sum).val := hM_sum
                clear hM_sum hkept hk hne_mu hMv_le hku hI hemp huH hM_const_u hM_const_v
                  hndisjH hsuppH heval_eq_max ih
                induction cs with
                | nil => exact (hne rfl).elim
                | cons a l ihl =>
                  cases l with
                  | nil =>
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                      at h1
                    exact ⟨a, List.mem_cons_self .., h1.symm⟩
                  | cons b bs =>
                    simp only [List.map_cons, List.sum_cons, MaxTimesSemiring.add_val] at h1
                    rcases max_choice (mfeNodeMax C H a x₀)
                        (((b :: bs).map fun v ↦
                          (⟨mfeNodeMax C H v x₀⟩ : MaxTimesSemiring)).sum).val with hmax | hmax
                    · exact ⟨a, List.mem_cons_self .., h1.symm ▸ hmax.symm⟩
                    · have ih' := ihl (List.cons_ne_nil b bs) (h1.trans hmax)
                      obtain ⟨v, hv, hveq⟩ := ih'
                      exact ⟨v, List.mem_cons_of_mem _ hv, hveq⟩
              obtain ⟨v, hv, hveq⟩ := hex_max
              have hv_kept : v ∈ kept :=
                List.mem_filter.mpr ⟨hv, decide_eq_true ⟨hveq, hne_mu⟩⟩
              exact hkept (List.ne_nil_of_mem hv_kept)
            have hu0 : C.eval u x = 0 :=
              le_antisymm
                ((eval_le_mfeNodeMax C H u x).trans (by rw [hM_const_u]; exact le_of_eq hmu0))
                zero_le
            simp [hu0]

/-- **Table 2, Row 7 — Most Frugal Explanation (MFE, `O(|C|)`)** (`appx:mfe`, `main.tex:1658-1687`):
Given a smooth, decomposable, bounded-scope circuit `C` over `H ∪ I⁻` (`Disjoint H I⁻`) that is
`H`-deterministic and `I⁻`-deterministic (strictly generalizing Table 2 Row 7, which additionally
lists `(H ∪ I⁻)`-determinism), the `O(|C|)` pipeline
`C_opt = mfeOptCircuit C → aggCircuit I⁻ → mapCircuit (ℕ → MaxTimesSemiring) → aggCircuit H`
computes `mfeValue H I⁻ C.evalRoot` with `≤ |C|` edges and `= C.numNodes` nodes. -/
theorem mfe_tractable [∀ i, Fintype (Dom i)] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom ℝ≥0 N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    {H Iminus : Finset ι} (hdHI : Disjoint H Iminus) (hvars : C.vars = H ∪ Iminus)
    (hhdet : C.IsXDeterministic H) (hidet : C.IsXDeterministic Iminus)
    (x₀ : ∀ i, Dom i) :
    let C₁ := C.mfeOptCircuit H Iminus x₀
    let C₂ := C₁.aggCircuit Iminus
    let C₃ := C₂.mapCircuit (fun k : ℕ ↦ (⟨(k : ℝ≥0)⟩ : MaxTimesSemiring))
    let C₄ := C₃.aggCircuit H
    C₄.IsSmooth ∧
    C₄.IsDecomposable ∧
    C₄.vars = ∅ ∧
    C₄.evalRoot x₀ = mfeValue H Iminus C.evalRoot x₀ ∧
    C₄.numEdges ≤ C.numEdges ∧
    C₄.numNodes = C.numNodes := by
  set C₁ := C.mfeOptCircuit H Iminus x₀
  set C₂ := C₁.aggCircuit Iminus
  set C₃ := C₂.mapCircuit (fun k : ℕ ↦ (⟨(k : ℝ≥0)⟩ : MaxTimesSemiring))
  set C₄ := C₃.aggCircuit H
  have hsc₁ : ∀ u, C₁.scope u = C.scope u := C.mfeOptCircuit_scope hsm H Iminus x₀
  have hv₁ : C₁.vars = H ∪ Iminus := by
    rw [vars_eq, show C₁.root = C.root from rfl, hsc₁, ← vars_eq, hvars]
  have hb₁ : C₁.HasBoundedScopes := by
    rw [hasBoundedScopes_iff]; intro u; rw [hsc₁, hv₁, ← hvars]
    exact (hasBoundedScopes_iff C).mp hb u
  have hsm₁ : C₁.IsSmooth := by
    rw [isSmooth_iff]; intro u cs hne hk v hv w hw
    rw [hsc₁, hsc₁]
    cases hku : C.kind u with
    | input _ _ _ => simp only [C₁, mfeOptCircuit, hku] at hk; cases hk
    | prod _ _ => simp only [C₁, mfeOptCircuit, hku] at hk; cases hk
    | sum cs0 hne0 =>
      simp only [C₁, mfeOptCircuit, hku] at hk
      by_cases hI : (C.scope u ∩ Iminus).Nonempty
      · simp only [hI, ↓reduceIte] at hk; cases hk
        exact (isSmooth_iff C).mp hsm u cs hne hku v hv w hw
      · simp only [hI, ↓reduceIte] at hk
        by_cases hemp : C.scope u = ∅
        · simp only [hemp, ↓reduceIte] at hk; cases hk
        · simp only [hemp, ↓reduceIte] at hk
          split_ifs at hk with hkept
          cases hk
          exact (isSmooth_iff C).mp hsm u cs0 hne0 hku v (List.mem_filter.mp hv).1
            w (List.mem_filter.mp hw).1
  have hdec₁ : C₁.IsDecomposable := by
    rw [isDecomposable_iff]; intro u l r hk
    rw [hsc₁, hsc₁]
    cases hku : C.kind u with
    | input _ _ _ => simp only [C₁, mfeOptCircuit, hku] at hk; cases hk
    | sum _ _ =>
      simp only [C₁, mfeOptCircuit, hku] at hk
      by_cases hI : (C.scope u ∩ Iminus).Nonempty
      · simp only [hI, ↓reduceIte] at hk; cases hk
      · simp only [hI, ↓reduceIte] at hk
        by_cases hemp : C.scope u = ∅
        · simp only [hemp, ↓reduceIte] at hk; cases hk
        · simp only [hemp, ↓reduceIte] at hk
          split_ifs at hk with hkept
    | prod l0 r0 =>
      simp only [C₁, mfeOptCircuit, hku] at hk; cases hk
      exact (isDecomposable_iff C).mp hdec u l r hku
  have hhdet₁ : C₁.IsXDeterministic H := by
    rw [isXDeterministic_iff]; intro u cs hne hk
    cases hku : C.kind u with
    | input _ _ _ => simp only [C₁, mfeOptCircuit, hku] at hk; cases hk
    | prod _ _ => simp only [C₁, mfeOptCircuit, hku] at hk; cases hk
    | sum cs0 hne0 =>
      rcases (isXDeterministic_iff C H).mp hhdet u cs0 hne0 hku with hdisj | hsupp
      · exact Or.inl (by rw [hsc₁]; exact hdisj)
      · right
        have hsub_inj : ∀ (i j : Fin cs.length), i ≠ j →
            ∃ (i0 j0 : Fin cs0.length), i0 ≠ j0 ∧ cs.get i = cs0.get i0 ∧
              cs.get j = cs0.get j0 := by
          simp only [C₁, mfeOptCircuit, hku] at hk
          by_cases hI : (C.scope u ∩ Iminus).Nonempty
          · simp only [hI, ↓reduceIte] at hk; cases hk
            intro i j hij; exact ⟨i, j, hij, rfl, rfl⟩
          · simp only [hI, ↓reduceIte] at hk
            by_cases hemp : C.scope u = ∅
            · simp only [hemp, ↓reduceIte] at hk; cases hk
            · simp only [hemp, ↓reduceIte] at hk
              split_ifs at hk with hkept
              cases hk
              have hfilt_inj : ∀ (p : N → Bool) (l : List N)
                  (i j : Fin (l.filter p).length), i ≠ j →
                  ∃ (i0 j0 : Fin l.length), i0 ≠ j0 ∧
                    (l.filter p).get i = l.get i0 ∧ (l.filter p).get j = l.get j0 := by
                intro p l
                induction l with
                | nil => intro i; exact i.elim0
                | cons a l ihl =>
                  intro i j hij
                  by_cases ha : p a = true
                  · have hfc : (a :: l).filter p = a :: l.filter p := by simp [ha]
                    let i' := i.cast (congrArg List.length hfc)
                    let j' := j.cast (congrArg List.length hfc)
                    have hij' : i' ≠ j' := fun h ↦
                      hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
                    have hgi : ((a :: l).filter p).get i = (a :: l.filter p).get i' := by
                      simp [i', hfc]
                    have hgj : ((a :: l).filter p).get j = (a :: l.filter p).get j' := by
                      simp [j', hfc]
                    rw [hgi, hgj]
                    rcases Fin.eq_zero_or_eq_succ i' with hi' | ⟨i1, hi'⟩ <;>
                      rcases Fin.eq_zero_or_eq_succ j' with hj' | ⟨j1, hj'⟩
                    · exact (hij' (hi'.trans hj'.symm)).elim
                    · rw [hi', hj']
                      obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp
                        (List.mem_filter.mp (List.get_mem (l.filter p) j1)).1
                      exact ⟨0, j0.succ, (Fin.succ_ne_zero j0).symm, rfl,
                        by simpa using hj0.symm⟩
                    · rw [hi', hj']
                      obtain ⟨i0, hi0⟩ := List.mem_iff_get.mp
                        (List.mem_filter.mp (List.get_mem (l.filter p) i1)).1
                      exact ⟨i0.succ, 0, Fin.succ_ne_zero i0, by simpa using hi0.symm, rfl⟩
                    · rw [hi', hj']
                      have hij1 : i1 ≠ j1 := fun h ↦
                        hij' (hi'.trans ((congrArg Fin.succ h).trans hj'.symm))
                      obtain ⟨i0, j0, hne0', hi0, hj0⟩ := ihl i1 j1 hij1
                      exact ⟨i0.succ, j0.succ, fun h ↦ hne0' (Fin.succ_injective _ h), hi0, hj0⟩
                  · have hfc : (a :: l).filter p = l.filter p := by simp [ha]
                    let i' := i.cast (congrArg List.length hfc)
                    let j' := j.cast (congrArg List.length hfc)
                    have hij' : i' ≠ j' := fun h ↦
                      hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
                    obtain ⟨i0, j0, hne0', hi0, hj0⟩ := ihl i' j' hij'
                    refine ⟨i0.succ, j0.succ, fun h ↦ hne0' (Fin.succ_injective _ h), ?_, ?_⟩
                    · simpa [i', hfc] using hi0
                    · simpa [j', hfc] using hj0
              exact hfilt_inj _ cs0
        intro i j hij y₁ y₂ hagree hne1
        obtain ⟨i0, j0, hij0, hi0, hj0⟩ := hsub_inj i j hij
        rw [C.mfeOptCircuit_eval hsm hdec hb hdHI hvars hhdet hidet x₀] at hne1 ⊢
        have hc1 : C.eval (cs0.get i0) y₁ ≠ 0 := by
          rw [← hi0]; intro hz; rw [hz] at hne1; simp at hne1
        have hagree0 : ∀ k ∈ C.scope (cs0.get i0) ∩ H, y₁ k = y₂ k := fun k hk_m ↦
          hagree k (by rw [hsc₁, hi0]; exact hk_m)
        have hc2 : C.eval (cs0.get j0) y₂ = 0 := hsupp i0 j0 hij0 y₁ y₂ hagree0 hc1
        rw [hj0, hc2]; simp
  have hagg₂ := C₁.tractable_aggregation hsm₁ hdec₁ (W := Iminus)
    (by rw [hv₁]; exact Finset.subset_union_right)
  have hsm₂ : C₂.IsSmooth := hagg₂.1
  have hdec₂ : C₂.IsDecomposable := hagg₂.2.1
  have hb₂ : C₂.HasBoundedScopes := C₁.aggCircuit_hasBoundedScopes hb₁ Iminus
  have hv₂ : C₂.vars = H := by rw [hagg₂.2.2.1, hv₁, Finset.union_sdiff_cancel_right hdHI]
  have hhdet₂ : C₂.IsXDeterministic H := C₁.aggCircuit_isXDeterministic hsm₁ hdec₁ hdHI.symm hhdet₁
  have hdet₂ : C₂.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb₂ (C₁.aggCircuit_hasNonemptySumScopes Iminus)
      (by rw [hv₂]) hhdet₂
  have hmap₃ := C₂.tractable_mapping
    (τ := fun k : ℕ ↦ (⟨(k : ℝ≥0)⟩ : MaxTimesSemiring)) hsm₂ hdec₂
    (by apply MaxTimesSemiring.ext; simp)
    ((distributesOverSums_iff ..).mpr (Or.inr hdet₂))
    ((distributesOverProds_iff ..).mpr (Or.inl (by
      rw [isMultiplicative_iff]; intro a b; apply MaxTimesSemiring.ext; simp)))
  have hsm₃ : C₃.IsSmooth := hmap₃.1
  have hdec₃ : C₃.IsDecomposable := hmap₃.2.1
  have hv₃ : C₃.vars = H := by rw [hmap₃.2.2.1, hv₂]
  have hagg₄ := C₃.tractable_aggregation hsm₃ hdec₃ (by rw [hv₃])
  refine ⟨hagg₄.1, hagg₄.2.1, by rw [hagg₄.2.2.1, hv₃, Finset.sdiff_self], ?_, ?_, ?_⟩
  · rw [hagg₄.2.2.2.1 x₀]
    unfold mfeValue
    rw [aggFn_eq_sum, aggFn_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmap₃.2.2.2.1, mapFn_eq, hagg₂.2.2.2.1]
    apply MaxTimesSemiring.ext
    dsimp only
    rw [aggFn_eq_sum, aggFn_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [evalRoot_eq, show C₁.root = C.root from rfl,
        C.mfeOptCircuit_eval hsm hdec hb hdHI hvars hhdet hidet x₀ C.root, ← evalRoot_eq]
    have hM_eq : mfeNodeMax C H C.root (override (override x₀ w) w') =
        (aggFn (fun z ↦ (⟨C.evalRoot z⟩ : MaxTimesSemiring)) H
          (override (override x₀ w) w')).val := by
      unfold mfeNodeMax
      rw [← vars_eq, hvars, Finset.inter_eq_left.mpr Finset.subset_union_left]
      simp only [evalRoot_eq]
    rw [hM_eq]; split_ifs <;> simp
  · calc C₄.numEdges ≤ C₃.numEdges := hagg₄.2.2.2.2.1
      _ = C₂.numEdges := hmap₃.2.2.2.2.1
      _ ≤ C₁.numEdges := hagg₂.2.2.2.2.1
      _ ≤ C.numEdges := C.mfeOptCircuit_numEdges_le H Iminus x₀
  · rw [hagg₄.2.2.2.2.2, hmap₃.2.2.2.2.2, hagg₂.2.2.2.2.2, numNodes_eq, numNodes_eq]

private noncomputable def mfeCounterLH (x : Fin 2 → Bool) : ℝ≥0 :=
  if x 0 then (2 / 3 : ℝ≥0) else (1 / 3 : ℝ≥0)

private noncomputable def mfeCounterC : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℝ≥0 (Fin 3) where
  kind
    | ⟨0, _⟩ => .input {0} mfeCounterLH (fun _ _ h ↦ by simp [mfeCounterLH, h 0 (by simp)])
    | ⟨1, _⟩ => .input {1} (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ _ _ ↦ rfl)
    | ⟨2, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
  rank u := u.1
  root := ⟨2, by omega⟩
  sum_lt u _ _ _ hk _ := by rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private noncomputable def mfeCounterQ : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℝ≥0 (Fin 3) where
  kind
    | ⟨0, _⟩ => .input {0} mfeCounterLH (fun _ _ h ↦ by simp [mfeCounterLH, h 0 (by simp)])
    | ⟨1, _⟩ => .input {1} (fun _ ↦ (3 / 2 : ℝ≥0)) (fun _ _ _ ↦ rfl)
    | ⟨2, _⟩ => .prod ⟨0, by omega⟩ ⟨1, by omega⟩
  rank u := u.1
  root := ⟨2, by omega⟩
  sum_lt u _ _ _ hk _ := by rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  prod_lt u _ _ hk := by
    rcases u with ⟨u, hu⟩
    match u with
    | 0 | 1 => cases hk
    | 2 => cases hk; exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **Counterexample to Appendix B.3.1's `MAPPING(·; 𝟙_{a=1})` step for MFE** (`Formalization Notes`
for `appx:mfe`, `main.tex:1668-1684`):
Take the 1-product circuit `C = l_H(H) × l_I(I⁻)` on `Fin 2` (`H = {0}`, `I⁻ = {1}`) with
`l_H(true) = 2/3, l_H(false) = 1/3` and `l_I(·) = 1/2`.
Then `C` is reachable, smooth, decomposable, univariate, `H`-deterministic, `I⁻`-deterministic,
and `(H ∪ I⁻)`-deterministic.
Yet in `Q = PROD-SCMP(τ_{-1}(AGG_max(C; H)), C)`, the `H`-input carries `l_H(true) = 2/3` and the
`I⁻`-input carries `3/2`, whose product is `(2/3) * (3/2) = 1`, while applying `𝟙_{a = 1}`
factor-by-factor yields `𝟙_{2/3 = 1} * 𝟙_{3/2 = 1} = 0 * 0 = 0 ≠ 1`. -/
theorem counterexample_mfe_mapping_step :
    let τ_eq1 : ℝ≥0 → ℕ := fun a ↦ if a = 1 then 1 else 0
    ∃ (C : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℝ≥0 (Fin 3)),
      C.IsReachable ∧ C.IsSmooth ∧ C.IsDecomposable ∧ C.IsUnivariate ∧
      C.IsXDeterministic {0} ∧ C.IsXDeterministic {1} ∧ C.IsXDeterministic {0, 1} ∧
      ∃ (Q : AlgCircuit (Fin 2) (fun _ ↦ Bool) ℝ≥0 (Fin 3)),
        Q.IsSmooth ∧ Q.IsDecomposable ∧ Q.IsUnivariate ∧ Q.IsNodeDeterministic ∧
        (∀ x, Q.evalRoot x =
          C.evalRoot x * invMap (aggFn (fun z ↦ (⟨C.evalRoot z⟩ : MaxTimesSemiring)) {0} x).val) ∧
        (Q.mapCircuit τ_eq1).evalRoot (fun _ ↦ true) ≠ τ_eq1 (Q.evalRoot (fun _ ↦ true)) := by
  intro τ_eq1
  let C := mfeCounterC
  let Q := mfeCounterQ
  have hsC0 : C.scope ⟨0, by omega⟩ = {0} := C.scope_input (u := ⟨0, by omega⟩) rfl
  have hsC1 : C.scope ⟨1, by omega⟩ = {1} := C.scope_input (u := ⟨1, by omega⟩) rfl
  have hsQ0 : Q.scope ⟨0, by omega⟩ = {0} := Q.scope_input (u := ⟨0, by omega⟩) rfl
  have hsQ1 : Q.scope ⟨1, by omega⟩ = {1} := Q.scope_input (u := ⟨1, by omega⟩) rfl
  have heC : ∀ x, C.evalRoot x = mfeCounterLH x * (1 / 2 : ℝ≥0) := fun x ↦ by
    rw [evalRoot_eq]; change C.eval ⟨2, by omega⟩ x = _
    rw [C.eval_prod (u := ⟨2, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩)
        rfl, C.eval_input (u := ⟨0, by omega⟩) rfl, C.eval_input (u := ⟨1, by omega⟩) rfl]
  have heQ : ∀ x, Q.evalRoot x = mfeCounterLH x * (3 / 2 : ℝ≥0) := fun x ↦ by
    rw [evalRoot_eq]; change Q.eval ⟨2, by omega⟩ x = _
    rw [Q.eval_prod (u := ⟨2, by omega⟩) (l := ⟨0, by omega⟩) (r := ⟨1, by omega⟩)
        rfl, Q.eval_input (u := ⟨0, by omega⟩) rfl, Q.eval_input (u := ⟨1, by omega⟩) rfl]
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isReachable_iff]; intro u
    have r2 : C.Reachable ⟨2, by omega⟩ := Reachable.root
    rcases u with ⟨u, hu⟩
    match u with
    | 0 => exact Reachable.prod_left r2 rfl
    | 1 => exact Reachable.prod_right r2 rfl
    | 2 => exact r2
  · rw [isSmooth_iff]; intro u _ _ hk; rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · rw [isDecomposable_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 => cases hk | 2 => cases hk; rw [hsC0, hsC1]; decide
  · rw [isUnivariate_iff]; intro u _ _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 => cases hk; simp | 2 => cases hk
  · rw [isXDeterministic_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · rw [isXDeterministic_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · rw [isXDeterministic_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · rw [isSmooth_iff]; intro u _ _ hk; rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · rw [isDecomposable_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 => cases hk | 2 => cases hk; rw [hsQ0, hsQ1]; decide
  · rw [isUnivariate_iff]; intro u _ _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 => cases hk; simp | 2 => cases hk
  · rw [isNodeDeterministic_iff]; intro u _ _ hk
    rcases u with ⟨u, hu⟩; match u with | 0 | 1 | 2 => cases hk
  · intro x
    have hmax : (aggFn (fun z ↦ (⟨C.evalRoot z⟩ : MaxTimesSemiring)) {0} x).val =
      (1 / 3 : ℝ≥0) := by
      rw [aggFn_eq_sum]
      let e0 : Assign (fun _ : Fin 2 ↦ Bool) {0} ≃ Bool :=
        { toFun := fun w ↦ w ⟨0, by simp⟩
          invFun := fun b _ ↦ b
          left_inv := fun w ↦ funext fun ⟨k, hk⟩ ↦ by
            have : k = 0 := by simpa using hk
            subst this; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e0 _
          (fun b ↦ (⟨(if b then (2 / 3 : ℝ≥0) else 1 / 3) * (1 / 2 : ℝ≥0)⟩ : MaxTimesSemiring))
          (fun w ↦ by
            apply MaxTimesSemiring.ext; rw [heC]; dsimp [mfeCounterLH]
            rw [override_mem x w (by simp)]; rfl)]
      rw [Fintype.sum_bool, MaxTimesSemiring.add_val]
      ext; push_cast; norm_num
    rw [heQ, heC, hmax, invMap_eq_inv]
    ext; push_cast; ring
  · have hQr : Q.evalRoot (fun _ ↦ true) = 1 := by
      rw [heQ]; dsimp [mfeCounterLH]; ext; push_cast; norm_num
    have hMQ : (Q.mapCircuit τ_eq1).evalRoot (fun _ ↦ true) = 0 := by
      rw [evalRoot_eq, Q.mapCircuit_root]
      change (Q.mapCircuit τ_eq1).eval ⟨2, by omega⟩ (fun _ ↦ true) = 0
      have hk2 : (Q.mapCircuit τ_eq1).kind ⟨2, by omega⟩ = .prod ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        Q.mapCircuit_kind_prod τ_eq1 (u := ⟨2, by omega⟩) rfl
      obtain ⟨_, hk0⟩ := Q.mapCircuit_kind_input τ_eq1 (u := ⟨0, by omega⟩) rfl
      obtain ⟨_, hk1⟩ := Q.mapCircuit_kind_input τ_eq1 (u := ⟨1, by omega⟩) rfl
      rw [(Q.mapCircuit τ_eq1).eval_prod hk2, (Q.mapCircuit τ_eq1).eval_input hk0,
          (Q.mapCircuit τ_eq1).eval_input hk1, mapFn_eq, mapFn_eq]
      have h23 : (2 / 3 : ℝ≥0) ≠ 1 := by
        intro h; have := congrArg NNReal.toReal h; push_cast at this; linarith
      simp [τ_eq1, mfeCounterLH, h23]
    rw [hQr, hMQ]; simp [τ_eq1]

/-! ## Section B.3.2: Reverse-MAP (`appx:rmap`, `main.tex:1689-1699`) -/

/-- Indicator weight function `𝟙_{i = e i}` on `E` (and `1` outside `E`) in `ℝ≥0`. -/
def evidenceWeight [∀ i, DecidableEq (Dom i)]
    (E : Finset ι) (e : Assign Dom E) (i : ι) (v : Dom i) : ℝ≥0 :=
  if h : i ∈ E then (if v = e ⟨i, h⟩ then 1 else 0) else 1

/-- Semantic Reverse-MAP query (`appx:rmap`, `main.tex:1692, 1697`):
`max_x (p(e₁, x, e₂) * τ_{-1}(∑_{e₁'} p(e₁', x, e₂)))` where `p(e₁, x, e₂) =
  ∑_h p(e₁, x, e₂, h)`. -/
noncomputable def reverseMAPValue [∀ i, Fintype (Dom i)] [∀ i, DecidableEq (Dom i)]
    (E₁ E₂ X H : Finset ι) (e₁ : Assign Dom E₁) (e₂ : Assign Dom E₂)
    (p : (∀ i, Dom i) → ℝ≥0) (x₀ : ∀ i, Dom i) : MaxTimesSemiring :=
  aggFn (fun x ↦
    (⟨aggFn (prodFn p (factorizedFn (E₁ ∪ E₂)
        (fun i v ↦ evidenceWeight E₁ e₁ i v * evidenceWeight E₂ e₂ i v))) (E₁ ∪ E₂ ∪ H) x *
      invMap (aggFn (prodFn p (factorizedFn E₂ (evidenceWeight E₂ e₂))) (E₁ ∪ E₂ ∪ H) x)⟩ :
      MaxTimesSemiring)) X x₀

/-- **Table 2, Row 8 — Reverse-MAP (`appx:rmap`, `main.tex:1689-1699`, `O(|C|)`)**:
Given a smooth, decomposable, bounded-scope, `X`-deterministic circuit `C` over
`E₁ ∪ E₂ ∪ X ∪ H` (with `X` disjoint from `E₁ ∪ E₂ ∪ H`), `reverseMAPValue` is computed in `O(|C|)`
(`≤ 4 * |C| + 2` edges and `≤ 4 * C.numNodes + 1` nodes). -/
theorem reverseMAP_tractable.{uN} [∀ i, Fintype (Dom i)] [∀ i, DecidableEq (Dom i)]
    {N : Type uN} [Fintype N] (C : AlgCircuit ι Dom ℝ≥0 N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (hb : C.HasBoundedScopes)
    {E₁ E₂ X H : Finset ι} (hdX : Disjoint (E₁ ∪ E₂ ∪ H) X)
    (hvars : C.vars = E₁ ∪ E₂ ∪ H ∪ X) (hxdet : C.IsXDeterministic X)
    (e₁ : Assign Dom E₁) (e₂ : Assign Dom E₂) :
    ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom MaxTimesSemiring N'),
      P.IsSmooth ∧
      P.IsDecomposable ∧
      P.vars = ∅ ∧
      (∀ x₀, P.evalRoot x₀ = reverseMAPValue E₁ E₂ X H e₁ e₂ C.evalRoot x₀) ∧
      P.numEdges ≤ 4 * C.numEdges + 2 ∧
      P.numNodes ≤ 4 * C.numNodes + 1 := by
  have hE12sub : E₁ ∪ E₂ ⊆ C.vars := by
    rw [hvars]; intro v hv; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hE2sub : E₂ ⊆ C.vars := Finset.subset_union_right.trans hE12sub
  have hXsub : X ⊆ C.vars := by rw [hvars]; exact Finset.subset_union_right
  let ω₁₂ : ∀ i, Dom i → ℝ≥0 := fun i v ↦ evidenceWeight E₁ e₁ i v * evidenceWeight E₂ e₂ i v
  let ω₂ : ∀ i, Dom i → ℝ≥0 := evidenceWeight E₂ e₂
  set C_n0 := C.factorizedMul (E₁ ∪ E₂) ω₁₂
  set C_num := C_n0.aggCircuit (E₁ ∪ E₂ ∪ H)
  have hsm_n0 := C.factorizedMul_isSmooth hsm (E₁ ∪ E₂) ω₁₂
  have hdec_n0 := C.factorizedMul_isDecomposable hdec (E₁ ∪ E₂) ω₁₂
  have hb_n0 := C.factorizedMul_hasBoundedScopes hb (E₁ ∪ E₂) ω₁₂
  have hv_n0 : C_n0.vars = E₁ ∪ E₂ ∪ H ∪ X := by rw [C.factorizedMul_vars, hvars]
  have hxdet_n0 := C.factorizedMul_isXDeterministic hsm hdec hxdet (E₁ ∪ E₂) ω₁₂
  have hagg_num := C_n0.tractable_aggregation hsm_n0 hdec_n0 (W := E₁ ∪ E₂ ∪ H)
    (by rw [hv_n0]; exact Finset.subset_union_left)
  have hsm_num : C_num.IsSmooth := hagg_num.1
  have hdec_num : C_num.IsDecomposable := hagg_num.2.1
  have hb_num := C_n0.aggCircuit_hasBoundedScopes hb_n0 (E₁ ∪ E₂ ∪ H)
  have hv_num : C_num.vars = X := by rw [hagg_num.2.2.1, hv_n0, Finset.union_sdiff_cancel_left hdX]
  have hxdet_num := C_n0.aggCircuit_isXDeterministic hsm_n0 hdec_n0 hdX hxdet_n0
  have hnes_num := C_n0.aggCircuit_hasNonemptySumScopes (E₁ ∪ E₂ ∪ H)
  set C_d0 := C.factorizedMul E₂ ω₂
  set C_den := C_d0.aggCircuit (E₁ ∪ E₂ ∪ H)
  have hsm_d0 := C.factorizedMul_isSmooth hsm E₂ ω₂
  have hdec_d0 := C.factorizedMul_isDecomposable hdec E₂ ω₂
  have hb_d0 := C.factorizedMul_hasBoundedScopes hb E₂ ω₂
  have hv_d0 : C_d0.vars = E₁ ∪ E₂ ∪ H ∪ X := by rw [C.factorizedMul_vars, hvars]
  have hxdet_d0 := C.factorizedMul_isXDeterministic hsm hdec hxdet E₂ ω₂
  have hagg_den := C_d0.tractable_aggregation hsm_d0 hdec_d0 (W := E₁ ∪ E₂ ∪ H)
    (by rw [hv_d0]; exact Finset.subset_union_left)
  have hsm_den : C_den.IsSmooth := hagg_den.1
  have hdec_den : C_den.IsDecomposable := hagg_den.2.1
  have hb_den := C_d0.aggCircuit_hasBoundedScopes hb_d0 (E₁ ∪ E₂ ∪ H)
  have hv_den : C_den.vars = X := by rw [hagg_den.2.2.1, hv_d0, Finset.union_sdiff_cancel_left hdX]
  have hxdet_den := C_d0.aggCircuit_isXDeterministic hsm_d0 hdec_d0 hdX hxdet_d0
  have hnes_den := C_d0.aggCircuit_hasNonemptySumScopes (E₁ ∪ E₂ ∪ H)
  have hdet_den : C_den.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb_den hnes_den (by rw [hv_den]) hxdet_den
  have hdsum_den : C_den.DistributesOverSums invMap :=
    (distributesOverSums_iff ..).mpr (Or.inr hdet_den)
  have hdprod_den : C_den.DistributesOverProds invMap :=
    (distributesOverProds_iff ..).mpr (Or.inl ((isMultiplicative_iff _).mpr invMap_mul))
  set C_inv := C_den.mapCircuit invMap
  have hmap_inv := C_den.tractable_mapping hsm_den hdec_den invMap_zero hdsum_den hdprod_den
  have hsm_inv : C_inv.IsSmooth := hmap_inv.1
  have hdec_inv : C_inv.IsDecomposable := hmap_inv.2.1
  have hb_inv := C_den.mapCircuit_hasBoundedScopes hb_den invMap
  have hv_inv : C_inv.vars = X := by rw [hmap_inv.2.2.1, hv_den]
  have hnes_inv := C_den.mapCircuit_hasNonemptySumScopes hnes_den invMap
  have hscC_C : C.IsXSupportCompatible C X :=
    C.isXSupportCompatible_self_of_isXDeterministic hsm hdec hXsub hxdet
  have hscC_num : C.IsXSupportCompatible C_num X :=
    C_n0.aggCircuit_isXSupportCompatible C hdX (C.factorizedMul_isXSupportCompatible C hscC_C _ _)
  have hsc_num_d0 : C_num.IsXSupportCompatible C_d0 X :=
    C.factorizedMul_isXSupportCompatible C_num hscC_num.symm _ _
  have hsc_num_den : C_num.IsXSupportCompatible C_den X :=
    C_d0.aggCircuit_isXSupportCompatible C_num hdX hsc_num_d0
  have hsc_num_inv : C_num.IsXSupportCompatible C_inv X :=
    C_den.mapCircuit_isXSupportCompatible C_num invMap_zero hdsum_den hdprod_den hsc_num_den
  have hinter_ni : C_num.vars ∩ C_inv.vars = X := by rw [hv_num, hv_inv, Finset.inter_self]
  have ⟨ιni⟩ : Nonempty (C_num.XSupportIso C_inv (C_num.vars ∩ C_inv.vars)) := by
    rw [hinter_ni]; exact ((isXSupportCompatible_iff ..).mp hsc_num_inv).2.2.2.2.2
  set C_cond := C_num.prodScmpCircuit C_inv hsm_num hsm_inv ιni
  have hsm_cond := C_num.prodScmpCircuit_isSmooth C_inv hsm_num hsm_inv ιni
  have hdec_cond := C_num.prodScmpCircuit_isDecomposable C_inv hsm_num hdec_num hsm_inv hdec_inv ιni
  have hb_cond := C_num.prodScmpCircuit_hasBoundedScopes C_inv hsm_num hsm_inv ιni
  have hv_cond : C_cond.vars = X := by
    rw [C_num.prodScmpCircuit_vars, hv_num, hv_inv, Finset.union_self]
  have hxdet_cond : C_cond.IsXDeterministic X :=
    C_num.prodScmpCircuit_isXDeterministic C_inv hsm_num hsm_inv ιni
      (by rw [hinter_ni]) hxdet_num
  have hnes_cond := C_num.prodScmpCircuit_hasNonemptySumScopes C_inv hsm_num hsm_inv ιni
    hnes_num hnes_inv
  have hdet_cond : C_cond.IsNodeDeterministic :=
    isNodeDeterministic_of_isXDeterministic hb_cond hnes_cond (by rw [hv_cond]) hxdet_cond
  set C_max := C_cond.mapCircuit (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring))
  have hmap_max := C_cond.tractable_mapping (τ := fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring))
    hsm_cond hdec_cond rfl
    ((distributesOverSums_iff ..).mpr (Or.inr hdet_cond))
    ((distributesOverProds_iff ..).mpr (Or.inl (by rw [isMultiplicative_iff]; intro a b; rfl)))
  have hv_max : C_max.vars = X := by rw [hmap_max.2.2.1, hv_cond]
  set C_rmap := C_max.aggCircuit X
  have hagg_rmap := C_max.tractable_aggregation hmap_max.1 hmap_max.2.1 (by rw [hv_max])
  refine ⟨ProdScmpVNode C_num C_inv ιni, inferInstance, C_rmap, hagg_rmap.1, hagg_rmap.2.1,
    by rw [hagg_rmap.2.2.1, hv_max, Finset.sdiff_self], ?_, ?_, ?_⟩
  · intro x₀
    rw [hagg_rmap.2.2.2.1 x₀]
    unfold reverseMAPValue
    rw [aggFn_eq_sum, aggFn_eq_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmap_max.2.2.2.1, mapFn_eq, C_num.prodScmpCircuit_evalRoot, prodFn_eq, hagg_num.2.2.2.1,
        hmap_inv.2.2.2.1, mapFn_eq, hagg_den.2.2.2.1]
    apply MaxTimesSemiring.ext
    dsimp only
    congr 1
    · rw [aggFn_eq_sum, aggFn_eq_sum]
      refine Finset.sum_congr rfl fun w' _ ↦
        C.factorizedMul_evalRoot hsm hdec hE12sub ω₁₂ _
    · congr 1
      rw [aggFn_eq_sum, aggFn_eq_sum]
      refine Finset.sum_congr rfl fun w' _ ↦
        C.factorizedMul_evalRoot hsm hdec hE2sub ω₂ _
  · have hE_num : C_num.numEdges ≤ C.numEdges := by
      have := hagg_num.2.2.2.2.1; rw [C.factorizedMul_numEdges] at this; exact this
    have hE_inv : C_inv.numEdges ≤ C.numEdges := by
      rw [hmap_inv.2.2.2.2.1]
      have := hagg_den.2.2.2.2.1; rw [C.factorizedMul_numEdges] at this; exact this
    have hE_cond : C_cond.numEdges ≤ 3 * C_num.numEdges + C_inv.numEdges + 2 :=
      C_num.prodScmpCircuit_numEdges_le C_inv hsm_num hsm_inv ιni
    have hE_max : C_max.numEdges = C_cond.numEdges := hmap_max.2.2.2.2.1
    have hE_rmap : C_rmap.numEdges ≤ C_max.numEdges := hagg_rmap.2.2.2.2.1
    omega
  · have hN_num : C_num.numNodes = C.numNodes := by
      rw [hagg_num.2.2.2.2.2, C.factorizedMul_numNodes]
    have hN_inv : C_inv.numNodes = C.numNodes := by
      rw [hmap_inv.2.2.2.2.2, hagg_den.2.2.2.2.2, C.factorizedMul_numNodes]
    have hN_cond : C_cond.numNodes ≤ 3 * C_num.numNodes + C_inv.numNodes + 1 :=
      C_num.prodScmpCircuit_numNodes_le C_inv hsm_num hsm_inv ιni
    have hN_max : C_max.numNodes = C_cond.numNodes := hmap_max.2.2.2.2.2
    have hN_rmap : C_rmap.numNodes = C_max.numNodes := hagg_rmap.2.2.2.2.2
    omega

/-! ## Theorem 7 (Unified Summary of Table 2) -/

/-- **Theorem 7 (Tractability of Compositional Queries)** (`thm:case_studies`, Table 2,
`main.tex:659-661`, `1501-1700`):
Packages all 8 compositional inference problems (9 complexity bounds) from Table 2:
1. PASP (Max-Credal) in `O(|C|)`,
2. PASP (MaxEnt) in `O(|C|)`,
3. MMAP in `O(|C|)`,
4. SDP in `O(|C|)`,
5. Causal Backdoor (quadratic, `O(|C|^2)`),
6. Causal Backdoor (linear, `O(|C|)`),
7. Causal Frontdoor (quadratic, `O(|C|^2)`),
8. MFE in `O(|C|)`,
9. Reverse-MAP in `O(|C|)`. -/
theorem tractability_of_compositional_queries.{uN}
    [∀ i, Fintype (Dom i)] [∀ i, DecidableEq (Dom i)] {N : Type uN} [Fintype N] :
    (∀ (C : AlgCircuit ι Dom BoolSemiring N) (X Y : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes → Disjoint X Y → C.vars = X ∪ Y →
      C.IsXDeterministic X → ∀ ωY ωX,
      ∃ (P : AlgCircuit ι Dom ℝ≥0 N), P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = ∅ ∧
        (∀ x₀, P.evalRoot x₀ =
          twoAMCValue X Y C.evalRoot ωY ωX (supportMap (S := BoolSemiring) (S' := ℝ≥0)) x₀) ∧
        P.numEdges ≤ C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom BoolSemiring N) (X Y : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes → C.IsNodeDeterministic →
      Disjoint X Y → C.vars = X ∪ Y → C.IsXDeterministic X → ∀ ωY ωX,
      ∃ (P : AlgCircuit ι Dom ℝ≥0 N), P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = ∅ ∧
        (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX maxEntDivMap x₀) ∧
        P.numEdges ≤ C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom BoolSemiring N) (X Y : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes → C.IsNodeDeterministic →
      Disjoint X Y → C.vars = X ∪ Y → C.IsXDeterministic X → ∀ ωY ωX,
      ∃ (P : AlgCircuit ι Dom MaxTimesSemiring N), P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = ∅ ∧
        (∀ x₀, P.evalRoot x₀ =
          twoAMCValue X Y C.evalRoot ωY ωX (fun a : ℝ≥0 ↦ (⟨a⟩ : MaxTimesSemiring)) x₀) ∧
        P.numEdges ≤ C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom BoolSemiring N) (X Y : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes → C.IsNodeDeterministic →
      Disjoint X Y → C.vars = X ∪ Y → C.IsXDeterministic X → C.IsXFirst X Y →
      ∀ ωY ωX (T : ℝ≥0), T ≤ 1 →
      ∃ (P : AlgCircuit ι Dom ℝ≥0 N), P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = ∅ ∧
        (∀ x₀, P.evalRoot x₀ = twoAMCValue X Y C.evalRoot ωY ωX (sdpMap T) x₀) ∧
        P.numEdges ≤ C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N) (X Y Z : Finset ι),
      C.IsReachable → C.IsSmooth → C.IsDecomposable → C.IsStructuredDecomposable →
      C.IsUnivariate → Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      C.vars = X ∪ Y ∪ Z → C.IsXDeterministic (X ∪ Z) →
      ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom ℝ≥0 N'),
        P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = X ∪ Y ∧
        (∀ x₀, P.evalRoot x₀ = backdoorValue X Y Z C.evalRoot x₀) ∧
        P.numEdges ≤ 20 * (C.numEdges + 1) ^ 2) ∧
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N) (X Y Z : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → C.vars = X ∪ Y ∪ Z →
      C.IsXDeterministic Z → C.IsXDeterministic (X ∪ Z) →
      ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom ℝ≥0 N'),
        P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = X ∪ Y ∧
        (∀ x₀, P.evalRoot x₀ = backdoorValue X Y Z C.evalRoot x₀) ∧
        P.numEdges ≤ 7 * C.numEdges + 4) ∧
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N) (X Y Z : Finset ι),
      C.IsReachable → C.IsSmooth → C.IsDecomposable → C.IsStructuredDecomposable →
      C.IsUnivariate → Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      C.vars = X ∪ Y ∪ Z → C.IsXDeterministic X → C.IsXDeterministic (X ∪ Z) →
      ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom ℝ≥0 N'),
        P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = X ∪ Y ∧
        (∀ x₀, P.evalRoot x₀ = frontdoorValue X Y Z C.evalRoot x₀) ∧
        P.numEdges ≤ 142 * (C.numEdges + 1) ^ 2) ∧
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N) (H Iminus : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes → Disjoint H Iminus →
      C.vars = H ∪ Iminus → C.IsXDeterministic H → C.IsXDeterministic Iminus → ∀ x₀,
      ∃ (P : AlgCircuit ι Dom MaxTimesSemiring N), P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = ∅ ∧
        P.evalRoot x₀ = mfeValue H Iminus C.evalRoot x₀ ∧ P.numEdges ≤ C.numEdges) ∧
    (∀ (C : AlgCircuit ι Dom ℝ≥0 N) (E₁ E₂ X H : Finset ι),
      C.IsSmooth → C.IsDecomposable → C.HasBoundedScopes → Disjoint (E₁ ∪ E₂ ∪ H) X →
      C.vars = E₁ ∪ E₂ ∪ H ∪ X → C.IsXDeterministic X → ∀ e₁ e₂,
      ∃ (N' : Type uN) (_ : Fintype N') (P : AlgCircuit ι Dom MaxTimesSemiring N'),
        P.IsSmooth ∧ P.IsDecomposable ∧ P.vars = ∅ ∧
        (∀ x₀, P.evalRoot x₀ = reverseMAPValue E₁ E₂ X H e₁ e₂ C.evalRoot x₀) ∧
        P.numEdges ≤ 4 * C.numEdges + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C X Y hsm hdec hb hd hv hx ωY ωX
    have h := C.pasp_maxCredal_tractable hsm hdec hb hd hv hx ωY ωX
    exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro C X Y hsm hdec hb hdet hd hv hx ωY ωX
    have h := C.pasp_maxEnt_tractable hsm hdec hb hdet hd hv hx ωY ωX
    exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro C X Y hsm hdec hb hdet hd hv hx ωY ωX
    have h := C.mmap_tractable hsm hdec hb hdet hd hv hx ωY ωX
    exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro C X Y hsm hdec hb hdet hd hv hx hxf ωY ωX T hT
    have h := C.sdp_tractable hsm hdec hb hdet hd hv hx hxf ωY ωX hT
    exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro C X Y Z hr hsm hdec hsd huni h1 h2 h3 hv hxz
    obtain ⟨N', _, P, h1', h2', _, h4', h5', h6'⟩ :=
      C.causal_backdoor_quadratic hr hsm hdec hsd huni h1 h2 h3 hv hxz
    exact ⟨N', inferInstance, P, h1', h2', h4', h5', h6'⟩
  · intro C X Y Z hsm hdec hb h1 h2 h3 hv hz hxz
    obtain ⟨N', _, P, h1', h2', _, h4', h5', h6', _, _, _⟩ :=
      C.causal_backdoor_linear hsm hdec hb h1 h2 h3 hv hz hxz
    exact ⟨N', inferInstance, P, h1', h2', h4', h5', h6'⟩
  · intro C X Y Z hr hsm hdec hsd huni h1 h2 h3 hv hx hxz
    obtain ⟨N', _, P, h1', h2', _, h4', h5', h6'⟩ :=
      C.causal_frontdoor_quadratic hr hsm hdec hsd huni h1 h2 h3 hv hx hxz
    exact ⟨N', inferInstance, P, h1', h2', h4', h5', h6'⟩
  · intro C H Iminus hsm hdec hb hd hv hh hi x₀
    have h := C.mfe_tractable hsm hdec hb hd hv hh hi x₀
    exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro C E₁ E₂ X H hsm hdec hb hd hv hx e₁ e₂
    obtain ⟨N', _, P, h1', h2', h3', h4', h5', _⟩ :=
      C.reverseMAP_tractable hsm hdec hb hd hv hx e₁ e₂
    exact ⟨N', inferInstance, P, h1', h2', h3', h4', h5'⟩

end AlgCircuit

end Papers.arxiv_2412_05481
