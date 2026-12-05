module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.DecisionTreeBound
public import Papers.arxiv_2401_12604.SheraliAdamsDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gluability and Theorem `thm:gluable-implies-pap`

This module formalizes the gluability framework of Section 6.1 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604):

## Main definitions

* `IsGluable`: `(d, dComp, dHard, t)`-gluability of a query total search problem `R`
  (`main.tex:1370`): every degree-`≤ d` conjunction `C` admits a depth-`≤ dComp` completion
  decision tree `complete C` such that merging any `t` individually non-witnessing, jointly
  consistent completions leaves `R` with query complexity strictly greater than `dHard`.
* `IsPolyLogGluable`: asymptotic family-level `(poly(log n), poly(log n))`-gluability.

## Main results

* `IsGluable.of_le_t`: monotonicity of gluability in the arity parameter `t` (`1 ≤ t₁ ≤ t₂`).
* `evalList_le_of_isGluable_of_isEpsNonwitnessing`: any `(d, t)`-witnessing family `F` satisfies
  `E[F] ≤ (t - 1) + F.length * 2 ^ dComp * ε` under any degree-`D` (`D ≥ (t - 1) * (d + dComp)^2`)
  `ε`-nonwitnessing pseudoexpectation `E`.
* `no_holePigeonReduction_of_isGluable_of_isEpsNonwitnessing`: quantitative separation ruling out
  depth-`d` reductions to `t-Pigeon^M_N` whenever `(t - 1) * N + N * M * 2 ^ (d + dComp) * ε < M`.
* `not_mem_tPPPdt_of_isPolyLogGluable_of_not_mem_PPADSdt`,
  `not_mem_PAPdt_of_isPolyLogGluable_of_not_mem_PPADSdt`: **Theorem `thm:gluable-implies-pap`**
  (`main.tex:1391`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### Helper Lemmas on Decision-Tree Leaf Completions -/

/-- The number of leaves in `treeLeavesAux C T` is at most `2 ^ T.depth`. -/
theorem treeLeavesAux_length_le {ι β : Type*} [DecidableEq ι] (C : Conjunction ι)
    (T : DecisionTree ι β) :
    (treeLeavesAux C T).length ≤ 2 ^ T.depth := by
  induction T generalizing C with
  | leaf _ => simp [treeLeavesAux_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [treeLeavesAux_node]
    split_ifs
    · exact (ih₁ C).trans (Nat.pow_le_pow_right (by omega)
        (by simp [DecisionTree.depth]; omega))
    · exact (ih₀ C).trans (Nat.pow_le_pow_right (by omega)
        (by simp [DecisionTree.depth]; omega))
    · rw [List.length_append]
      refine (Nat.add_le_add (ih₀ _) (ih₁ _)).trans ?_
      have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left t₀.depth t₁.depth)
      have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right t₀.depth t₁.depth)
      simp only [DecisionTree.depth, pow_succ']
      omega

/-- Every completion in `treeLeavesAux C T` extends the base conjunction `C`. -/
theorem treeLeavesAux_subset {ι β : Type*} [DecidableEq ι] (C : Conjunction ι)
    (T : DecisionTree ι β) :
    ∀ p ∈ treeLeavesAux C T, C.pos ⊆ p.1.pos ∧ C.neg ⊆ p.1.neg := by
  induction T generalizing C with
  | leaf _ =>
    intro p hp
    simp only [treeLeavesAux_leaf, List.mem_singleton] at hp
    subst hp
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    intro p hp
    rw [treeLeavesAux_node] at hp
    split_ifs at hp
    · exact ih₁ C p hp
    · exact ih₀ C p hp
    · rcases List.mem_append.mp hp with hp0 | hp1
      · obtain ⟨h1, h2⟩ := ih₀ _ p hp0
        exact ⟨h1, Finset.Subset.trans (by simp [Conjunction.neg_extend_false]) h2⟩
      · obtain ⟨h1, h2⟩ := ih₁ _ p hp1
        exact ⟨Finset.Subset.trans (by simp [Conjunction.pos_extend_true]) h1, h2⟩

/-- Distinct leaves of `treeLeavesAux C T` are pairwise inconsistent. -/
theorem treeLeavesAux_pairwise_inconsistent {ι β : Type*} [DecidableEq ι] (C : Conjunction ι)
    (T : DecisionTree ι β) :
    (treeLeavesAux C T).Pairwise fun a b => ¬ a.1.Consistent b.1 := by
  induction T generalizing C with
  | leaf _ => simp [treeLeavesAux_leaf]
  | node q t₀ t₁ ih₀ ih₁ =>
    rw [treeLeavesAux_node]
    split_ifs
    · exact ih₁ C
    · exact ih₀ C
    · rw [List.pairwise_append]
      refine ⟨ih₀ _, ih₁ _, fun a ha b hb hc => ?_⟩
      have hqa : q ∈ a.1.neg :=
        (treeLeavesAux_subset _ _ a ha).2 (by simp [Conjunction.neg_extend_false])
      have hqb : q ∈ b.1.pos :=
        (treeLeavesAux_subset _ _ b hb).1 (by simp [Conjunction.pos_extend_true])
      exact Finset.disjoint_left.mp hc.2 hqa hqb

/-! ### Gluability Definitions (`main.tex:1365–1375`) -/

/-- **Definition (Gluability, `main.tex:1370`)**: `R` is `(d, dComp, dHard, t)`-gluable if every
degree-`≤ d` conjunction `C` admits a depth-`≤ dComp` completion tree `complete C` such that
merging any `t` individually non-witnessing, jointly consistent completions leaves `R` with query
complexity strictly greater than `dHard`. -/
structure IsGluable {ι : Type*} [DecidableEq ι] {O : Type*} (R : QueryRel ι O)
    (d dComp dHard t : ℕ) where
  /-- Completion decision tree for any conjunction of degree `≤ d`. -/
  complete : ∀ (C : Conjunction ι), C.deg ≤ d → DecisionTree ι Unit
  /-- Every completion tree has depth at most `dComp`. -/
  depth_le : ∀ (C : Conjunction ι) (hC : C.deg ≤ d), (complete C hC).depth ≤ dComp
  /-- Any `t` non-witnessing, jointly consistent completions leave `R` hard (depth `> dHard`). -/
  hard : ∀ (Cs : Fin t → Conjunction ι) (hdeg : ∀ i, (Cs i).deg ≤ d)
      (C's : Fin t → Conjunction ι),
      (∀ i, (C's i, ()) ∈ treeLeavesAux (Cs i) (complete (Cs i) (hdeg i))) →
      (∀ i, ¬ (C's i).Witnesses R) →
      ∀ (hcons : Conjunction.JointlyConsistent (Finset.univ.image C's)),
      QueryComplexityGt (restrictRel R
        (Conjunction.mergeFinset (Finset.univ.image C's) hcons).toPartialAssignment) dHard

/-- Decreasing `t` (`1 ≤ t₁ ≤ t₂`) preserves gluability by repeating index `0`. -/
def IsGluable.of_le_t {ι : Type*} [DecidableEq ι] {O : Type*} {R : QueryRel ι O}
    {d dComp dHard t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂)
    (G : IsGluable R d dComp dHard t₂) :
    IsGluable R d dComp dHard t₁ where
  complete := G.complete
  depth_le := G.depth_le
  hard Cs hdeg C's hcomp hnonwit hcons := by
    let idxMap : Fin t₂ → Fin t₁ := fun j =>
      if h : j.val < t₁ then ⟨j.val, h⟩ else ⟨0, by omega⟩
    let Cs₂ : Fin t₂ → Conjunction ι := fun j => Cs (idxMap j)
    let C's₂ : Fin t₂ → Conjunction ι := fun j => C's (idxMap j)
    have himg_eq : Finset.univ.image C's₂ = Finset.univ.image C's := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, C's₂]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨idxMap j, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
        simp [idxMap, i.isLt]
    have hcons₂ : Conjunction.JointlyConsistent (Finset.univ.image C's₂) := by
      rwa [himg_eq]
    have hhard := G.hard Cs₂ (fun j => hdeg (idxMap j)) C's₂
      (fun j => hcomp (idxMap j)) (fun j => hnonwit (idxMap j)) hcons₂
    have hmerge_eq : Conjunction.mergeFinset (Finset.univ.image C's₂) hcons₂ =
        Conjunction.mergeFinset (Finset.univ.image C's) hcons := by
      ext v
      · simp [Conjunction.pos_mergeFinset, himg_eq]
      · simp [Conjunction.neg_mergeFinset, himg_eq]
    rwa [hmerge_eq] at hhard

/-- A query search family `R` is `(poly(log n), poly(log n))`-gluable if for every polynomial
degree/hardness target `A * L^a + A` and arity `B * L^b + B`, there is a completion-depth
polynomial `C * L^c + C` and threshold `n₀` such that `R.rel n` is gluable for all `n ≥ n₀`. -/
@[expose] def IsPolyLogGluable (R : SearchFamily) : Prop :=
  ∀ (A a B b : ℕ), ∃ (C c n₀ : ℕ), ∀ n ≥ n₀,
    let L := logSize (R.inputLen n)
    Nonempty (IsGluable (R.rel n) (A * L ^ a + A) (C * L ^ c + C) (A * L ^ a + A)
      (B * L ^ b + B))

/-! ### Weight Bound for Witnessing Families under Gluability + `ε`-Nonwitnessing `E` -/

/-- If `C₁` is a sub-conjunction of `C₂` (`pos ⊆ pos ∧ neg ⊆ neg`), then any decision tree solving
`R ↾ C₁` restricts to a decision tree of no greater depth solving `R ↾ C₂`. -/
private theorem queryComplexityLe_of_subset {ι O : Type*} [DecidableEq ι]
    {R : QueryRel ι O} {C₁ C₂ : Conjunction ι} {d : ℕ}
    (hpos : C₁.pos ⊆ C₂.pos) (hneg : C₁.neg ⊆ C₂.neg)
    (hQ : QueryComplexityLe (restrictRel R C₁.toPartialAssignment) d) :
    QueryComplexityLe (restrictRel R C₂.toPartialAssignment) d := by
  obtain ⟨T, hTd, hTsol⟩ := hQ
  refine ⟨T.restrict C₂.toPartialAssignment, (DecisionTree.depth_restrict_le _ _).trans hTd,
    fun x => ?_⟩
  rw [restrictRel_iff, DecisionTree.eval_restrict]
  let y := C₂.toPartialAssignment.fill x
  have hsat₂ : C₂.Satisfies y :=
    (C₂.satisfies_iff_agrees y).mpr (PartialAssignment.agrees_fill _ x)
  have hsat₁ : C₁.Satisfies y := ⟨fun i hi => hsat₂.1 i (hpos hi), fun j hj => hsat₂.2 j (hneg hj)⟩
  have hfill : C₁.toPartialAssignment.fill y = y := by
    funext i
    unfold PartialAssignment.fill
    rw [Conjunction.toPartialAssignment_apply]
    by_cases hp : i ∈ C₁.pos
    · simp only [hp, ↓reduceIte]; exact (hsat₁.1 i hp).symm
    · simp only [hp, ↓reduceIte]
      by_cases hn : i ∈ C₁.neg
      · simp only [hn, ↓reduceIte]; exact (hsat₁.2 i hn).symm
      · simp [hn]
  have hsol := hTsol y
  rw [restrictRel_iff] at hsol
  rwa [hfill] at hsol

/-- Core weight bound for gluability (`main.tex:1442–1462`): if `R` is `(d, dComp, dHard, t)`-
gluable with `d ≤ dHard` and `E` is a degree-`D` (`D ≥ (t - 1) * (d + dComp)^2`,
`D ≥ d + dComp`) `ε`-nonwitnessing pseudoexpectation (`ε ≥ 0`), then every `(d, t)`-witnessing
list `F` satisfies `E[F] ≤ (t - 1) + F.length * 2 ^ dComp * ε`. -/
theorem evalList_le_of_isGluable_of_isEpsNonwitnessing {ι : Type*} [DecidableEq ι] {O : Type*}
    {D d dComp dHard t : ℕ} {R : QueryRel ι O} {ε : ℝ}
    (ht : 1 ≤ t) (hdegD : d + dComp ≤ D) (hD : (t - 1) * (d + dComp) ^ 2 ≤ D) (hdHard : d ≤ dHard)
    (hε : 0 ≤ ε) (G : IsGluable R d dComp dHard t)
    (E : PseudoExpectation ι D) (hE : E.IsEpsNonwitnessing R ε)
    (F : List (Conjunction ι)) (hF : IsTWitnessing R d t F) :
    E.evalList F (fun C hC => (hF.1 C hC).trans (by omega)) ≤
      ((t - 1 : ℕ) : ℝ) + (F.length : ℝ) * ((2 ^ dComp : ℕ) : ℝ) * ε := by
  classical
  -- Tag every completion with its parent index `i : Fin F.length`.
  let compOf (i : Fin F.length) : List (Fin F.length × Conjunction ι) :=
    (treeLeavesAux (F.get i) (G.complete (F.get i) (hF.1 _ (List.get_mem F i)))).map
      fun p => (i, p.1)
  let taggedCF : List (Fin F.length × Conjunction ι) := (List.finRange F.length).flatMap compOf
  let CF : List (Conjunction ι) := taggedCF.map Prod.snd
  have hcomp_deg : ∀ i p, p ∈ compOf i → p.2.deg ≤ d + dComp := by
    intro i p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have h1 := treeLeavesAux_deg_le _ _ q hq
    have h2 := hF.1 (F.get i) (List.get_mem F i)
    have h3 := G.depth_le (F.get i) h2
    dsimp only; omega
  have htagged_deg : ∀ p ∈ taggedCF, p.2.deg ≤ d + dComp := by
    intro p hp
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
    exact hcomp_deg i p hi
  have hCF_deg : ∀ C ∈ CF, C.deg ≤ d + dComp := by
    intro C hC
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC
    exact htagged_deg p hp
  -- Step 1: `E[CF] = E[F]` via `sum_treeLeavesAux_evalConj`!
  have heval_CF : E.evalList CF (fun C hC => (hCF_deg C hC).trans hdegD) =
      E.evalList F (fun C hC => (hF.1 C hC).trans (by omega)) := by
    have hflat_eval : ∀ (is : List (Fin F.length)),
        E.evalList ((is.flatMap compOf).map Prod.snd)
          (fun C hC => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC
            obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
            exact (hcomp_deg i p hi).trans hdegD) =
        (is.map fun i => E.evalConj (F.get i)
          ((hF.1 _ (List.get_mem F i)).trans (by omega))).sum := by
      intro is
      induction is with
      | nil => simp [PseudoExpectation.evalList_nil]
      | cons i rest ih =>
        have hlist : (((i :: rest).flatMap compOf).map Prod.snd) =
            (compOf i).map Prod.snd ++ (rest.flatMap compOf).map Prod.snd := by
          simp [List.flatMap_cons, List.map_append]
        rw [E.evalList_congr hlist _ (fun C hC => by
          rcases List.mem_append.mp hC with h0 | h1
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h0
            exact (hcomp_deg i p hp).trans hdegD
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hp
            exact (hcomp_deg j p hj).trans hdegD),
          PseudoExpectation.evalList_append, ih, List.map_cons, List.sum_cons]
        congr 1
        have hmap_i : (compOf i).map Prod.snd =
            (treeLeavesAux (F.get i) (G.complete (F.get i) (hF.1 _ (List.get_mem F i)))).map
              Prod.fst := by
          dsimp only [compOf]; rw [List.map_map]; rfl
        have hD_i : (F.get i).deg +
            (G.complete (F.get i) (hF.1 _ (List.get_mem F i))).depth ≤ D := by
          have h1 := hF.1 (F.get i) (List.get_mem F i)
          have h2 := G.depth_le (F.get i) h1
          omega
        exact (E.evalList_congr hmap_i _ _).trans
          (sum_treeLeavesAux_evalConj E (F.get i) _ hD_i)
    have h1 := hflat_eval (List.finRange F.length)
    conv_rhs => rw [E.evalList_eq_sum_fin]
    have hsum_finRange :
        ((List.finRange F.length).map fun i =>
          E.evalConj (F.get i) ((hF.1 _ (List.get_mem F i)).trans (by omega))).sum =
        ∑ i : Fin F.length,
          E.evalConj (F.get i) ((hF.1 _ (List.get_mem F i)).trans (by omega)) := by
      rw [← Fin.sum_univ_def]
    exact h1.trans hsum_finRange
  -- Step 2: Partition `taggedCF` into witnessing `W_tag` and non-witnessing `X_tag`!
  let W_tag := taggedCF.filter fun p => decide (p.2.Witnesses R)
  let X_tag := taggedCF.filter fun p => !decide (p.2.Witnesses R)
  let W := W_tag.map Prod.snd
  let X := X_tag.map Prod.snd
  have hW_deg : ∀ C ∈ W, C.deg ≤ d + dComp := fun C hC => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC
    exact htagged_deg p (List.mem_of_mem_filter hp)
  have hX_deg : ∀ C ∈ X, C.deg ≤ d + dComp := fun C hC => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC
    exact htagged_deg p (List.mem_of_mem_filter hp)
  have hsplit : E.evalList W (fun C hC => (hW_deg C hC).trans hdegD) +
      E.evalList X (fun C hC => (hX_deg C hC).trans hdegD) =
      E.evalList CF (fun C hC => (hCF_deg C hC).trans hdegD) := by
    have hW_eq : W = CF.filter fun C => decide (C.Witnesses R) := by
      dsimp only [W, W_tag, CF]
      rw [List.filter_map]; rfl
    have hX_eq : X = CF.filter fun C => !decide (C.Witnesses R) := by
      dsimp only [X, X_tag, CF]
      rw [List.filter_map]; rfl
    rw [E.evalList_congr hW_eq _ (fun C hC => (hCF_deg C (List.mem_of_mem_filter hC)).trans hdegD),
        E.evalList_congr hX_eq _ (fun C hC => (hCF_deg C (List.mem_of_mem_filter hC)).trans hdegD)]
    exact E.evalList_filter_add CF (fun C => decide (C.Witnesses R)) _
  -- Step 3: Bound `E[W] ≤ F.length * 2 ^ dComp * ε`!
  have hW_len : W.length ≤ F.length * 2 ^ dComp := by
    have hcomp_len : ∀ i : Fin F.length, (compOf i).length ≤ 2 ^ dComp := fun i => by
      dsimp only [compOf]
      rw [List.length_map]
      exact (treeLeavesAux_length_le _ _).trans
        (Nat.pow_le_pow_right (by omega) (G.depth_le _ _))
    have htag_len : taggedCF.length ≤ F.length * 2 ^ dComp := by
      have hgen : ∀ (is : List (Fin F.length)), (is.flatMap compOf).length ≤
        is.length * 2 ^ dComp := by
        intro is
        induction is with
        | nil => simp
        | cons i rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have hi := hcomp_len i
          have : (rest.length + 1) * 2 ^ dComp = 2 ^ dComp + rest.length * 2 ^ dComp := by ring
          omega
      simpa [taggedCF] using hgen (List.finRange F.length)
    calc W.length = W_tag.length := List.length_map _
      _ ≤ taggedCF.length := List.length_filter_le _ _
      _ ≤ F.length * 2 ^ dComp := htag_len
  have hW_bound : E.evalList W (fun C hC => (hW_deg C hC).trans hdegD) ≤
      (F.length : ℝ) * ((2 ^ dComp : ℕ) : ℝ) * ε := by
    rw [E.evalList_eq_sum_fin]
    calc ∑ i : Fin W.length, E.evalConj (W.get i) ((hW_deg _ (List.get_mem W i)).trans hdegD)
        ≤ ∑ _i : Fin W.length, ε := Finset.sum_le_sum fun i _ => by
          have hmem : W.get i ∈ W := List.get_mem W i
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
          have hwit : (W.get i).Witnesses R := by
            rw [← hpeq]; exact of_decide_eq_true (List.mem_filter.mp hp).2
          exact hE (W.get i) _ hwit
      _ = (W.length : ℝ) * ε := by simp
      _ ≤ ((F.length * 2 ^ dComp : ℕ) : ℝ) * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hW_len) hε
      _ = (F.length : ℝ) * ((2 ^ dComp : ℕ) : ℝ) * ε := by push_cast; ring
  -- Step 4: Bound `E[X] ≤ t - 1` via `sum_evalConj_le_of_tInconsistent`!
  have hX_bound : E.evalList X (fun C hC => (hX_deg C hC).trans hdegD) ≤ ((t - 1 : ℕ) : ℝ) := by
    refine sum_evalConj_le_of_tInconsistent E ht hD X hX_deg fun idx hcard => ?_
    by_contra hcons_all
    push Not at hcons_all
    -- Show `taggedCF` has pairwise inconsistency within the same parent index `i : Fin F.length`!
    have hpw : taggedCF.Pairwise fun a b => a.1 = b.1 → ¬ a.2.Consistent b.2 := by
      dsimp only [taggedCF]
      rw [List.pairwise_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · dsimp only [compOf]
        rw [List.pairwise_map]
        dsimp only
        exact (treeLeavesAux_pairwise_inconsistent _ _).imp fun h _ => h
      · have hnd := List.nodup_finRange F.length
        rw [List.Nodup, List.pairwise_iff_getElem] at hnd
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab x hx y hy heq
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        exact False.elim (hnd a b ha hb hab heq)
    have hpw_X : X_tag.Pairwise fun a b => a.1 = b.1 → ¬ a.2.Consistent b.2 := hpw.filter _
    have hXlen : X.length = X_tag.length := List.length_map _
    let parent (a : Fin X.length) : Fin F.length := (X_tag.get (a.cast hXlen)).1
    have hX_eq : ∀ a : Fin X.length, X.get a = (X_tag.get (a.cast hXlen)).2 := fun a => by
      simp [X]
    -- `parent` is injective on `idx`!
    have hparent_inj : Set.InjOn parent (idx : Set (Fin X.length)) := by
      intro a ha b hb hpeq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hinc := (List.pairwise_iff_getElem.mp hpw_X) a.val b.val
          (by omega) (by omega) hlt hpeq
        have hc := hcons_all a ha b hb
        rw [hX_eq a, hX_eq b] at hc
        exact hinc hc
      · have hinc := (List.pairwise_iff_getElem.mp hpw_X) b.val a.val
          (by omega) (by omega) hlt hpeq.symm
        have hc := hcons_all b hb a ha
        rw [hX_eq b, hX_eq a] at hc
        exact hinc hc
    -- Each `X.get a` is a non-witnessing leaf completion of `F.get (parent a)`!
    have hX_leaf : ∀ a : Fin X.length,
        (X.get a, ()) ∈ treeLeavesAux (F.get (parent a))
          (G.complete (F.get (parent a)) (hF.1 _ (List.get_mem F (parent a)))) := by
      intro a
      have hm : X_tag.get (a.cast hXlen) ∈ taggedCF :=
        List.mem_of_mem_filter (List.get_mem X_tag (a.cast hXlen))
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨C', u⟩, hq, hpeq⟩ := List.mem_map.mp hi
      have h1 : parent a = i := by
        dsimp only [parent]; rw [← hpeq]
      have h2 : X.get a = C' := by
        rw [hX_eq a, ← hpeq]
      cases u
      rw [h1, h2]; exact hq
    have hX_nonwit : ∀ a : Fin X.length, ¬ (X.get a).Witnesses R := by
      intro a
      have hm : X_tag.get (a.cast hXlen) ∈ X_tag := List.get_mem X_tag (a.cast hXlen)
      have hf := (List.mem_filter.mp hm).2
      rw [hX_eq a]
      simpa using hf
    -- `parentIdx = idx.image parent` has cardinality `t` and pairwise consistent conjunctions!
    let parentIdx : Finset (Fin F.length) := idx.image parent
    have hparent_card : parentIdx.card = t := by
      rw [Finset.card_image_of_injOn hparent_inj, hcard]
    have hparent_cons : Conjunction.JointlyConsistent (parentIdx.image fun i => F.get i) := by
      intro C₁ hC₁ C₂ hC₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hC₂
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hi₂
      have hsub1 := treeLeavesAux_subset _ _ _ (hX_leaf a₁)
      have hsub2 := treeLeavesAux_subset _ _ _ (hX_leaf a₂)
      have hc := hcons_all a₁ ha₁ a₂ ha₂
      exact ⟨Disjoint.mono hsub1.1 hsub2.2 hc.1, Disjoint.mono hsub1.2 hsub2.1 hc.2⟩
    -- Since `F` is `(d, t)`-witnessing, `R ↾ merge(parents)` has query complexity `≤ d`!
    have hQ_parent : QueryComplexityLe (restrictRel R
        (Conjunction.mergeFinset
          (parentIdx.image fun i => F.get i) hparent_cons).toPartialAssignment)
        d := by
      rcases hF.2 parentIdx hparent_card with ⟨i₁, hi₁, i₂, hi₂, hinc⟩ | hle
      · exact False.elim (hinc (hparent_cons _ (Finset.mem_image_of_mem _ hi₁) _
          (Finset.mem_image_of_mem _ hi₂)))
      · exact hle hparent_cons
    -- Transport to `merge(idx.image X.get)` via `queryComplexityLe_of_subset`!
    have hidx_cons : Conjunction.JointlyConsistent (idx.image fun a => X.get a) := by
      intro C₁ hC₁ C₂ hC₂
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hC₂
      exact hcons_all a₁ ha₁ a₂ ha₂
    have hQ_X : QueryComplexityLe (restrictRel R
        (Conjunction.mergeFinset
          (idx.image fun a => X.get a) hidx_cons).toPartialAssignment) d := by
      refine queryComplexityLe_of_subset ?_ ?_ hQ_parent
      · intro v hv
        simp only [Conjunction.pos_mergeFinset, Finset.mem_biUnion, Finset.mem_image] at hv ⊢
        obtain ⟨_, ⟨i, hi, rfl⟩, hvp⟩ := hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨X.get a, ⟨a, ha, rfl⟩, (treeLeavesAux_subset _ _ _ (hX_leaf a)).1 hvp⟩
      · intro v hv
        simp only [Conjunction.neg_mergeFinset, Finset.mem_biUnion, Finset.mem_image] at hv ⊢
        obtain ⟨_, ⟨i, hi, rfl⟩, hvn⟩ := hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨X.get a, ⟨a, ha, rfl⟩, (treeLeavesAux_subset _ _ _ (hX_leaf a)).2 hvn⟩
    -- Enumerate `idx ≃ Fin t` and invoke `G.hard` to derive a contradiction!
    let eIdx : Fin t ≃ { a : Fin X.length // a ∈ idx } :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let Cs : Fin t → Conjunction ι := fun r => F.get (parent (eIdx r).1)
    let C's : Fin t → Conjunction ι := fun r => X.get (eIdx r).1
    have himg_eq : Finset.univ.image C's = idx.image fun a => X.get a := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, C's]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨(eIdx r).1, (eIdx r).2, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨eIdx.symm ⟨a, ha⟩, by simp⟩
    have hC's_cons : Conjunction.JointlyConsistent (Finset.univ.image C's) := by
      rwa [himg_eq]
    have hhard := G.hard Cs (fun r => hF.1 _ (List.get_mem F _)) C's
      (fun r => hX_leaf (eIdx r).1) (fun r => hX_nonwit (eIdx r).1) hC's_cons
    have hmerge_eq : Conjunction.mergeFinset (Finset.univ.image C's) hC's_cons =
        Conjunction.mergeFinset (idx.image fun a => X.get a) hidx_cons := by
      ext v
      · simp [Conjunction.pos_mergeFinset, himg_eq]
      · simp [Conjunction.neg_mergeFinset, himg_eq]
    rw [hmerge_eq] at hhard
    obtain ⟨T, hTd, hTsol⟩ := hQ_X
    exact hhard T (hTd.trans hdHard) hTsol
  linarith

/-! ### Ruling Out `HolePigeonReduction` from Gluability + `ε`-Nonwitnessing `E` -/

/-- Quantitative lower bound combining gluability, `ε`-nonwitnessing pseudoexpectations, and
Theorem `thm:psExp` (`main.tex:1462–1466`): if `(t - 1) * N + N * M * 2 ^ (d + dComp) * ε < M`,
there is no depth-`d` `HolePigeonReduction R t M N d`. -/
theorem no_holePigeonReduction_of_isGluable_of_isEpsNonwitnessing
    {ι : Type*} [DecidableEq ι] {O : Type*} {D d dComp dHard t M N : ℕ}
    {R : QueryRel ι O} {ε : ℝ}
    (ht : 1 ≤ t) (hdegD : d + dComp ≤ D) (hD : (t - 1) * (d + dComp) ^ 2 ≤ D) (hdHard : d ≤ dHard)
    (hε : 0 ≤ ε) (G : IsGluable R d dComp dHard t)
    (E : PseudoExpectation ι D) (hE : E.IsEpsNonwitnessing R ε)
    (hgap : ((t - 1 : ℕ) : ℝ) * (N : ℝ) +
      (N : ℝ) * (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε < (M : ℝ)) :
    IsEmpty (HolePigeonReduction R t M N d) := by
  classical
  refine ⟨fun red => ?_⟩
  let taggedLeaves : List (Fin M × Conjunction ι × Fin N) :=
    (List.finRange M).flatMap fun p =>
      (treeLeaves (red.pigeonTree p)).map fun pair => (p, pair)
  let Fh (h : Fin N) : List (Conjunction ι) :=
    (taggedLeaves.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1
  -- Length bound: `(Fh h).length ≤ M * 2 ^ d`!
  have hFh_len : ∀ h : Fin N, (Fh h).length ≤ M * 2 ^ d := by
    intro h
    have htag_len : taggedLeaves.length ≤ M * 2 ^ d := by
      have hgen : ∀ (ps : List (Fin M)),
          (ps.flatMap fun p => (treeLeaves (red.pigeonTree p)).map fun pair => (p, pair)).length ≤
            ps.length * 2 ^ d := by
        intro ps
        induction ps with
        | nil => simp
        | cons p rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_map]
          have hp : (treeLeaves (red.pigeonTree p)).length ≤ 2 ^ d :=
            (treeLeavesAux_length_le Conjunction.one (red.pigeonTree p)).trans
              (Nat.pow_le_pow_right (by omega) (red.depth_pigeon p))
          have : (rest.length + 1) * 2 ^ d = 2 ^ d + rest.length * 2 ^ d := by ring
          omega
      simpa [taggedLeaves] using hgen (List.finRange M)
    calc (Fh h).length = (taggedLeaves.filter fun item => decide (item.2.2 = h)).length :=
          List.length_map _
      _ ≤ taggedLeaves.length := List.length_filter_le _ _
      _ ≤ M * 2 ^ d := htag_len
  -- Each `Fh h` is `(d, t)`-witnessing for `R` (same argument as Theorem `thm:psExp`).
  have hFh_wit : ∀ h : Fin N, IsTWitnessing R d t (Fh h) := by
    intro h
    let items_h := taggedLeaves.filter fun item => decide (item.2.2 = h)
    have hlen : (Fh h).length = items_h.length := List.length_map _
    refine ⟨?_, ?_⟩
    · intro C hC
      obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
      have hmem : item ∈ taggedLeaves := List.mem_of_mem_filter hitem
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hmem
      obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp
      have hCeq : item.2.1 = pair.1 := by rw [← heq]
      rw [hCeq]
      exact (treeLeaves_deg_le (red.pigeonTree p) pair hpair).trans (red.depth_pigeon p)
    · intro idx hcard
      by_cases hcons_all : ∀ i ∈ idx, ∀ j ∈ idx, ((Fh h).get i).Consistent ((Fh h).get j)
      · right
        intro hcons
        let getItem (i : Fin (Fh h).length) : Fin M × Conjunction ι × Fin N :=
          items_h.get (i.cast hlen)
        have hgetC : ∀ i, (Fh h).get i = (getItem i).2.1 := fun i => by simp [Fh, items_h, getItem]
        have hgetH : ∀ i, (getItem i).2.2 = h := fun i =>
          of_decide_eq_true (List.mem_filter.mp (List.get_mem items_h (i.cast hlen))).2
        have hgetLeaf : ∀ i, (getItem i).2 ∈ treeLeaves (red.pigeonTree (getItem i).1) :=
          fun i => by
          have hm : getItem i ∈ taggedLeaves :=
            List.mem_of_mem_filter (List.get_mem items_h (i.cast hlen))
          obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
          obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp
          have hp1 : (getItem i).1 = p := by rw [← heq]
          have hp2 : (getItem i).2 = pair := by rw [← heq]
          rw [hp1, hp2]; exact hpair
        have hpw : taggedLeaves.Pairwise (fun a b => a.1 = b.1 → ¬ a.2.1.Consistent b.2.1) := by
          dsimp only [taggedLeaves]
          rw [List.pairwise_flatMap]
          refine ⟨fun p _ => ?_, ?_⟩
          · rw [List.pairwise_map]
            dsimp only
            exact (treeLeavesAux_pairwise_inconsistent Conjunction.one (red.pigeonTree p)).imp
              fun h _ => h
          · have hnd := List.nodup_finRange M
            rw [List.Nodup, List.pairwise_iff_getElem] at hnd
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab x hx y hy heq
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
            exact False.elim (hnd a b ha hb hab heq)
        have hpw_filt : items_h.Pairwise (fun a b => a.1 = b.1 → ¬ a.2.1.Consistent b.2.1) :=
          hpw.filter _
        have hpig_inj : Set.InjOn (fun i => (getItem i).1) (idx : Set (Fin (Fh h).length)) := by
          intro i hi j hj hpig_eq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
          · have hinc := (List.pairwise_iff_getElem.mp hpw_filt) i.val j.val
              (by omega) (by omega) hlt hpig_eq
            have hc := hcons_all i hi j hj
            rw [hgetC i, hgetC j] at hc
            exact hinc hc
          · have hinc := (List.pairwise_iff_getElem.mp hpw_filt) j.val i.val
              (by omega) (by omega) hlt hpig_eq.symm
            have hc := hcons_all j hj i hi
            rw [hgetC j, hgetC i] at hc
            exact hinc hc
        let S : Finset (Fin M) := idx.image (fun i => (getItem i).1)
        have hScard : S.card = t := by rw [Finset.card_image_of_injOn hpig_inj, hcard]
        let Cmerge := Conjunction.mergeFinset (idx.image (fun i => (Fh h).get i)) hcons
        refine ⟨(red.decodeTree S).restrict Cmerge.toPartialAssignment,
          (DecisionTree.depth_restrict_le _ _).trans (red.depth_decode S), fun x => ?_⟩
        rw [restrictRel_iff, DecisionTree.eval_restrict]
        apply red.correct (Cmerge.toPartialAssignment.fill x) S
        refine ⟨hScard, h, fun p hp => ?_⟩
        obtain ⟨i, hiIdx, rfl⟩ := Finset.mem_image.mp hp
        have hsat_merge : Cmerge.Satisfies (Cmerge.toPartialAssignment.fill x) :=
          (Cmerge.satisfies_iff_agrees _).mpr (PartialAssignment.agrees_fill _ x)
        have hsat_i : ((Fh h).get i).Satisfies (Cmerge.toPartialAssignment.fill x) :=
          (Conjunction.satisfies_mergeFinset_iff _ hcons _).mp hsat_merge _
            (Finset.mem_image_of_mem _ hiIdx)
        rw [hgetC i] at hsat_i
        have hev := treeLeaves_eval (red.pigeonTree (getItem i).1) (getItem i).2 (hgetLeaf i)
          (Cmerge.toPartialAssignment.fill x) hsat_i
        dsimp only
        rw [hev, hgetH i]
      · left; push Not at hcons_all; exact hcons_all
  -- Upper bound `∑ h, E[Fh h] ≤ N * ((t - 1) + M * 2^(d + dComp) * ε)`!
  have hsum_upper :
      ∑ h : Fin N, E.evalList (Fh h) (fun C hC => ((hFh_wit h).1 C hC).trans (by omega)) ≤
        ((t - 1 : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) * (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε := by
    have hper : ∀ h : Fin N,
        E.evalList (Fh h) (fun C hC => ((hFh_wit h).1 C hC).trans (by omega)) ≤
          ((t - 1 : ℕ) : ℝ) + (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε := by
      intro h
      have h1 := evalList_le_of_isGluable_of_isEpsNonwitnessing ht hdegD hD hdHard hε G E hE
        (Fh h) (hFh_wit h)
      have hlen_r : ((Fh h).length : ℝ) ≤ (M : ℝ) * ((2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast hFh_len h
      have hmul : ((Fh h).length : ℝ) * ((2 ^ dComp : ℕ) : ℝ) * ε ≤
          (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε := by
        have hpow : ((2 ^ d : ℕ) : ℝ) * ((2 ^ dComp : ℕ) : ℝ) = ((2 ^ (d + dComp) : ℕ) : ℝ) := by
          rw [pow_add]; push_cast; rfl
        calc ((Fh h).length : ℝ) * ((2 ^ dComp : ℕ) : ℝ) * ε
            ≤ ((M : ℝ) * ((2 ^ d : ℕ) : ℝ)) * ((2 ^ dComp : ℕ) : ℝ) * ε :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hlen_r (Nat.cast_nonneg _)) hε
          _ = (M : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((2 ^ dComp : ℕ) : ℝ)) * ε := by ring
          _ = (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε := by rw [hpow]
      linarith
    calc ∑ h : Fin N, E.evalList (Fh h) (fun C hC => ((hFh_wit h).1 C hC).trans (by omega))
        ≤ ∑ _h : Fin N, (((t - 1 : ℕ) : ℝ) + (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε) :=
          Finset.sum_le_sum fun h _ => hper h
      _ = (N : ℝ) * (((t - 1 : ℕ) : ℝ) + (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ((t - 1 : ℕ) : ℝ) * (N : ℝ) + (N : ℝ) * (M : ℝ) * ((2 ^ (d + dComp) : ℕ) : ℝ) * ε := by
          ring
  -- Exact identity `∑ h, E[Fh h] = M`!
  have hdeg_tagged : ∀ item ∈ taggedLeaves, item.2.1.deg ≤ D := fun item hitem => by
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hitem
    obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp
    have hCeq : item.2.1 = pair.1 := by rw [← heq]
    rw [hCeq]
    exact ((treeLeaves_deg_le (red.pigeonTree p) pair hpair).trans (red.depth_pigeon p)).trans
      (by omega)
  have hsum_part :
      ∑ h : Fin N, E.evalList (Fh h) (fun C hC => ((hFh_wit h).1 C hC).trans (by omega)) =
        E.evalList (taggedLeaves.map fun item => item.2.1)
          (fun C hC => by
            obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
            exact hdeg_tagged item hitem) := by
    suffices hgen : ∀ (L : List (Fin M × Conjunction ι × Fin N))
        (hL : ∀ item ∈ L, item.2.1.deg ≤ D),
        ∑ h : Fin N,
          E.evalList ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_of_mem_filter hitem)) =
          E.evalList (L.map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item hitem) from
      hgen taggedLeaves hdeg_tagged
    intro L
    induction L with
    | nil => intro _; simp [PseudoExpectation.evalList_nil]
    | cons a L ih =>
      intro hL
      rw [E.evalList_congr (List.map_cons (f := fun item : Fin M × Conjunction ι × Fin N =>
            item.2.1)) _
          (fun C hC => by
            rcases List.mem_cons.mp hC with rfl | hC
            · exact hL a List.mem_cons_self
            · obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_cons_of_mem a hitem)),
        PseudoExpectation.evalList_cons, ← ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
      have hterm : ∀ h : Fin N,
          E.evalList (((a :: L).filter fun item => decide (item.2.2 = h)).map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_of_mem_filter hitem)) =
          (if a.2.2 = h then E.evalConj a.2.1 (hL a List.mem_cons_self) else 0) +
          E.evalList ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_cons_of_mem a (List.mem_of_mem_filter hitem))) := by
        intro h
        by_cases hah : a.2.2 = h
        · have hlist : (((a :: L).filter fun item => decide (item.2.2 = h)).map
              fun item => item.2.1) =
              a.2.1 :: ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1) := by
            simp [hah]
          rw [E.evalList_congr hlist _ (fun C hC => by
            rcases List.mem_cons.mp hC with rfl | hC
            · exact hL a List.mem_cons_self
            · obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_cons_of_mem a (List.mem_of_mem_filter hitem))),
            PseudoExpectation.evalList_cons]
          simp [hah]
        · have hlist : (((a :: L).filter fun item => decide (item.2.2 = h)).map
              fun item => item.2.1) =
              ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1) := by
            simp [hah]
          rw [E.evalList_congr hlist _ (fun C hC => by
            obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
            exact hL item (List.mem_cons_of_mem a (List.mem_of_mem_filter hitem)))]
          simp [hah]
      rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq Finset.univ a.2.2]; simp
  have hsum_M :
      E.evalList (taggedLeaves.map fun item => item.2.1)
        (fun C hC => by
          obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
          exact hdeg_tagged item hitem) = (M : ℝ) := by
    have hmap : taggedLeaves.map (fun item => item.2.1) =
        (List.finRange M).flatMap fun p => (treeLeaves (red.pigeonTree p)).map Prod.fst := by
      dsimp only [taggedLeaves]; rw [List.map_flatMap]; congr 1; funext p; rw [List.map_map]; rfl
    have hflat : ∀ (ps : List (Fin M)),
        E.evalList (ps.flatMap fun p => (treeLeaves (red.pigeonTree p)).map Prod.fst)
          (fun C hC => by
            obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hC
            obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hp
            exact ((treeLeaves_deg_le _ pair hpair).trans (red.depth_pigeon p)).trans (by omega)) =
          (ps.length : ℝ) := by
      intro ps
      induction ps with
      | nil => simp [PseudoExpectation.evalList_nil]
      | cons p ps ih =>
        rw [E.evalList_congr (List.flatMap_cons (f := fun p =>
              (treeLeaves (red.pigeonTree p)).map Prod.fst)) _
            (fun C hC => by
              rcases List.mem_append.mp hC with h0 | h1
              · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp h0
                exact ((treeLeaves_deg_le _ pair hpair).trans (red.depth_pigeon p)).trans (by omega)
              · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h1
                obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hq
                exact ((treeLeaves_deg_le _ pair hpair).trans
                  (red.depth_pigeon q)).trans (by omega)),
          PseudoExpectation.evalList_append,
          sum_treeLeaves_evalConj E (red.pigeonTree p) ((red.depth_pigeon p).trans (by omega)), ih]
        simp [add_comm]
    have hfin := hflat (List.finRange M)
    rw [List.length_finRange] at hfin
    exact (E.evalList_congr hmap _ _).trans hfin
  linarith

/-! ### Theorem `thm:gluable-implies-pap` (`main.tex:1391`) -/

/-- **Theorem `thm:gluable-implies-pap`** (`main.tex:1391`):
if `R` is `(poly(log n), poly(log n))`-gluable and `R ∉ PPADS^{dt}`, then for every polynomially
bounded `t(n) ≥ 2`, `R ∉ t-PPP^{dt}`. -/
theorem not_mem_tPPPdt_of_isPolyLogGluable_of_not_mem_PPADSdt (R : SearchFamily)
    (hglu : IsPolyLogGluable R) (hPPADS : R ∉ PPADSdt)
    {t : ℕ → ℕ} (ht : ∀ n, 2 ≤ t n) (ht_poly : ∃ Bt bt : ℕ, ∀ n, t n ≤ Bt * n ^ bt + Bt) :
    R ∉ tPPPdt t ht := by
  intro hR
  obtain ⟨C, c, hred⟩ := hR
  obtain ⟨Bt, bt, htp⟩ := ht_poly
  -- Polynomial bounds for hole-reduction depth `d(L)` and collision parameter `t(m) ≤ tB(L)`.
  let A := 4 * (C + 1) ^ 2 + 4
  let a := 2 * c + 1
  let B := Bt * (2 * C + 2) ^ bt + Bt + 2
  let b := c * bt + 1
  obtain ⟨Cc, cc, n₀, hG⟩ := hglu A a B b
  -- Choose degree `D(L)` and exponent `E(L)` beating `(t - 1) * (d + dComp)^2` and `N * M * 2^(d +
  -- dComp)`!
  let AD := 2 * B * (2 * A + 2 * Cc + 2) ^ 2 + 4
  let aD := b + 2 * (max a cc) + 1
  let BE := 4 * C + 2 * B + 2 * A + 2 * Cc + 20
  let bE := max (max c b) (max a cc) + 1
  obtain ⟨n, hn, E, hE⟩ := exists_epsNonwitnessing_of_not_mem_PPADSdt R hPPADS AD aD BE bE n₀
  let L := logSize (R.inputLen n)
  have hL1 : 1 ≤ L := one_le_logSize _
  obtain ⟨m, hmSize, red, hred_d⟩ := hred n
  have hm_le : m ≤ C * L ^ c + C := (le_logSize_tightPigeon ht m).trans hmSize
  have hCL : C * L ^ c + C ≤ (2 * C) * L ^ c := by
    have : 1 ≤ L ^ c := one_le_pow₀ hL1; nlinarith
  have hbw : bitWidth (2 ^ m) ≤ m + 1 := by rw [bitWidth_two_pow]; omega
  -- Hole reduction depth `d := (C * L^c + C) * bitWidth (2^m) ≤ A * L^a + A`!
  let hred_hole := red.toHolePigeonReduction hred_d
  set d := (C * L ^ c + C) * bitWidth (2 ^ m)
  have hd_le : d ≤ A * L ^ a + A := by
    have h1 : d ≤ (2 * C * L ^ c) * (2 * C * L ^ c + 1) :=
      Nat.mul_le_mul hCL (by omega)
    have hpow1 : L ^ c ≤ L ^ a := Nat.pow_le_pow_right hL1 (by dsimp [a]; omega)
    have hpow2 : L ^ c * L ^ c ≤ L ^ a := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hL1 (by dsimp [a]; omega)
    have h2 : (2 * C * L ^ c) * (2 * C * L ^ c + 1) =
        (4 * C ^ 2) * (L ^ c * L ^ c) + (2 * C) * L ^ c := by ring
    have h3 : (4 * C ^ 2) * (L ^ c * L ^ c) + (2 * C) * L ^ c ≤
        (4 * C ^ 2) * L ^ a + (2 * C) * L ^ a :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hpow2) (Nat.mul_le_mul_left _ hpow1)
    have h4 : (4 * C ^ 2) * L ^ a + (2 * C) * L ^ a = (4 * C ^ 2 + 2 * C) * L ^ a := by ring
    have h5 : 4 * C ^ 2 + 2 * C ≤ A := by dsimp only [A]; nlinarith
    exact ((h1.trans_eq h2).trans (h3.trans_eq h4)).trans
      ((Nat.mul_le_mul_right _ h5).trans (Nat.le_add_right _ _))
  -- Bound `t m ≤ B * L ^ b + B`!
  have htm_le : t m ≤ B * L ^ b + B := by
    have h1 : t m ≤ Bt * m ^ bt + Bt := htp m
    have hm1 : m ≤ (2 * C + 2) * L ^ c := by
      have : 1 ≤ L ^ c := one_le_pow₀ hL1; nlinarith
    have hpow : m ^ bt ≤ (2 * C + 2) ^ bt * L ^ (c * bt) := by
      calc m ^ bt ≤ ((2 * C + 2) * L ^ c) ^ bt := Nat.pow_le_pow_left hm1 bt
        _ = (2 * C + 2) ^ bt * (L ^ c) ^ bt := Nat.mul_pow _ _ bt
        _ = (2 * C + 2) ^ bt * L ^ (c * bt) := by rw [← pow_mul]
    have hLbt : L ^ (c * bt) ≤ L ^ b := Nat.pow_le_pow_right hL1 (by dsimp [b]; omega)
    have hLb : 1 ≤ L ^ b := one_le_pow₀ hL1
    have hmul : Bt * m ^ bt ≤ (Bt * (2 * C + 2) ^ bt) * L ^ b := by
      calc Bt * m ^ bt ≤ Bt * ((2 * C + 2) ^ bt * L ^ (c * bt)) := Nat.mul_le_mul_left Bt hpow
        _ = (Bt * (2 * C + 2) ^ bt) * L ^ (c * bt) := by ring
        _ ≤ (Bt * (2 * C + 2) ^ bt) * L ^ b := Nat.mul_le_mul_left _ hLbt
    exact (h1.trans (Nat.add_le_add_right hmul Bt)).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by dsimp [B]; omega)) (by dsimp [B]; omega))
  -- Upgrade `hred_hole` from depth `d` to depth `dTarget := A * L ^ a + A`!
  let dTarget := A * L ^ a + A
  let dComp := Cc * L ^ cc + Cc
  let hred_pad : HolePigeonReduction (R.rel n) (t m) ((t m - 1) * 2 ^ m + 1) (2 ^ m) dTarget :=
    { pigeonTree := hred_hole.pigeonTree
      decodeTree := hred_hole.decodeTree
      depth_pigeon := fun p => (hred_hole.depth_pigeon p).trans hd_le
      depth_decode := fun S => (hred_hole.depth_decode S).trans hd_le
      correct := hred_hole.correct }
  -- Instantiate gluability at `n ≥ n₀` and restrict arity to `t m ≤ B * L ^ b + B`!
  obtain ⟨G_big⟩ := hG n hn
  let G := G_big.of_le_t (by have := ht m; omega) htm_le
  -- Verify degree budgets `dTarget + dComp ≤ AD * L^aD + AD` and `(t m - 1) * (dTarget + dComp)^2 ≤
  -- AD * L^aD + AD`!
  have hsum_d : dTarget + dComp ≤ (2 * A + 2 * Cc + 2) * L ^ (max a cc) := by
    have ha' : L ^ a ≤ L ^ (max a cc) := Nat.pow_le_pow_right hL1 (le_max_left a cc)
    have hcc' : L ^ cc ≤ L ^ (max a cc) := Nat.pow_le_pow_right hL1 (le_max_right a cc)
    have h1 : 1 ≤ L ^ (max a cc) := one_le_pow₀ hL1
    dsimp only [dTarget, dComp]; nlinarith
  have hD_quad : (t m - 1) * (dTarget + dComp) ^ 2 ≤ AD * L ^ aD + AD := by
    have htm_s : t m - 1 ≤ (2 * B) * L ^ b := by
      have hLb : 1 ≤ L ^ b := one_le_pow₀ hL1
      have hB_le : B ≤ B * L ^ b := Nat.le_mul_of_pos_right B (by omega)
      have h2B : B * L ^ b + B * L ^ b = (2 * B) * L ^ b := by ring
      exact (Nat.sub_le _ 1).trans (htm_le.trans ((Nat.add_le_add_left hB_le _).trans_eq h2B))
    have hsq : (dTarget + dComp) ^ 2 ≤ (2 * A + 2 * Cc + 2) ^ 2 * L ^ (2 * max a cc) := by
      calc (dTarget + dComp) ^ 2
          ≤ ((2 * A + 2 * Cc + 2) * L ^ (max a cc)) ^ 2 := Nat.pow_le_pow_left hsum_d 2
        _ = (2 * A + 2 * Cc + 2) ^ 2 * (L ^ (max a cc)) ^ 2 := Nat.mul_pow _ _ 2
        _ = (2 * A + 2 * Cc + 2) ^ 2 * L ^ (2 * max a cc) := by
            rw [← pow_mul, Nat.mul_comm (max a cc) 2]
    have hpow : L ^ b * L ^ (2 * max a cc) ≤ L ^ aD := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hL1 (by dsimp [aD]; omega)
    have hAD_le : (2 * B) * (2 * A + 2 * Cc + 2) ^ 2 ≤ AD := by
      dsimp only [AD]; omega
    calc (t m - 1) * (dTarget + dComp) ^ 2
        ≤ (2 * B * L ^ b) * ((2 * A + 2 * Cc + 2) ^ 2 * L ^ (2 * max a cc)) :=
          Nat.mul_le_mul htm_s hsq
      _ = ((2 * B) * (2 * A + 2 * Cc + 2) ^ 2) * (L ^ b * L ^ (2 * max a cc)) := by ring
      _ ≤ AD * L ^ aD := Nat.mul_le_mul hAD_le hpow
      _ ≤ AD * L ^ aD + AD := Nat.le_add_right _ _
  have hdegD : dTarget + dComp ≤ AD * L ^ aD + AD := by
    have h1 : 1 ≤ t m - 1 := by have := ht m; omega
    have h2 : dTarget + dComp ≤ (t m - 1) * (dTarget + dComp) ^ 2 := by
      calc dTarget + dComp ≤ (dTarget + dComp) * (dTarget + dComp) := Nat.le_mul_self _
        _ = 1 * (dTarget + dComp) ^ 2 := by rw [sq, one_mul]
        _ ≤ (t m - 1) * (dTarget + dComp) ^ 2 := Nat.mul_le_mul_right _ h1
    exact h2.trans hD_quad
  -- Verify exponential gap: `N * M * 2^(dTarget + dComp) < 2^(BE * L^bE + BE)`!
  set N := 2 ^ m
  set M := (t m - 1) * 2 ^ m + 1
  have hgap_nat : N * M * 2 ^ (dTarget + dComp) < 2 ^ (BE * L ^ bE + BE) := by
    have htm_pow : t m ≤ 2 ^ (B * L ^ b + B) := htm_le.trans Nat.lt_two_pow_self.le
    have hM_le : M ≤ 2 ^ (B * L ^ b + B + m) := by
      have h1 : (t m - 1) * 2 ^ m + 1 ≤ t m * 2 ^ m := by
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have ht1 : 1 ≤ t m := by have := ht m; omega
        have : t m * 2 ^ m = (t m - 1) * 2 ^ m + 2 ^ m := by
          conv_lhs => rw [show t m = (t m - 1) + 1 by omega]
          ring
        omega
      calc M ≤ t m * 2 ^ m := h1
        _ ≤ 2 ^ (B * L ^ b + B) * 2 ^ m := Nat.mul_le_mul_right _ htm_pow
        _ = 2 ^ (B * L ^ b + B + m) := (pow_add 2 _ _).symm
    have hprod : N * M * 2 ^ (dTarget + dComp) ≤
        2 ^ (m + (B * L ^ b + B + m) + (dTarget + dComp)) := by
      calc N * M * 2 ^ (dTarget + dComp)
          ≤ 2 ^ m * 2 ^ (B * L ^ b + B + m) * 2 ^ (dTarget + dComp) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_le)
        _ = 2 ^ (m + (B * L ^ b + B + m) + (dTarget + dComp)) := by
            rw [← pow_add, ← pow_add]
    have hexp_lt : m + (B * L ^ b + B + m) + (dTarget + dComp) < BE * L ^ bE + BE := by
      have hc' : L ^ c ≤ L ^ bE := Nat.pow_le_pow_right hL1 (by dsimp [bE]; omega)
      have hb' : L ^ b ≤ L ^ bE := Nat.pow_le_pow_right hL1 (by dsimp [bE]; omega)
      have ha' : L ^ a ≤ L ^ bE := Nat.pow_le_pow_right hL1 (by dsimp [bE]; omega)
      have hcc' : L ^ cc ≤ L ^ bE := Nat.pow_le_pow_right hL1 (by dsimp [bE]; omega)
      have h1 : 1 ≤ L ^ bE := one_le_pow₀ hL1
      dsimp only [dTarget, dComp, BE]; nlinarith
    exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp_lt)
  have hgap_real : ((t m - 1 : ℕ) : ℝ) * (N : ℝ) +
      (N : ℝ) * (M : ℝ) * ((2 ^ (dTarget + dComp) : ℕ) : ℝ) *
        (1 / ((2 ^ (BE * L ^ bE + BE) : ℕ) : ℝ)) < (M : ℝ) := by
    have hpos : (0 : ℝ) < ((2 ^ (BE * L ^ bE + BE) : ℕ) : ℝ) := by
      exact_mod_cast Nat.two_pow_pos (BE * L ^ bE + BE)
    have hfrac : (N : ℝ) * (M : ℝ) * ((2 ^ (dTarget + dComp) : ℕ) : ℝ) *
        (1 / ((2 ^ (BE * L ^ bE + BE) : ℕ) : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hpos]
      have : ((N * M * 2 ^ (dTarget + dComp) : ℕ) : ℝ) < ((2 ^ (BE * L ^ bE + BE) : ℕ) : ℝ) := by
        exact_mod_cast hgap_nat
      simpa only [Nat.cast_mul] using this
    have hM_eq : (M : ℝ) = ((t m - 1 : ℕ) : ℝ) * (N : ℝ) + 1 := by
      dsimp only [M, N]; push_cast; ring
    linarith
  have hempty := no_holePigeonReduction_of_isGluable_of_isEpsNonwitnessing
    (by have := ht m; omega) hdegD hD_quad le_rfl (by positivity) G E hE hgap_real
  exact hempty.elim hred_pad

/-- Special case of Theorem `thm:gluable-implies-pap` for `PAP^{dt} = n-PPP^{dt}`. -/
theorem not_mem_PAPdt_of_isPolyLogGluable_of_not_mem_PPADSdt (R : SearchFamily)
    (hglu : IsPolyLogGluable R) (hPPADS : R ∉ PPADSdt) :
    R ∉ PAPdt :=
  not_mem_tPPPdt_of_isPolyLogGluable_of_not_mem_PPADSdt R hglu hPPADS
    (fun n => le_max_left 2 n) ⟨2, 1, fun n => by simp; omega⟩

end Papers.arxiv_2401_12604
