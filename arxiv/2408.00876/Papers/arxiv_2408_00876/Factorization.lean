module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2408_00876.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Balanced Factorization and Rank Bounds for Structured-Decomposable PCs

This module formalizes the two structural lower-bound lemmas from Appendix A of Wang & Van den
Broeck, *"On the Relationship Between Monotone and Squared Probabilistic Circuits"*
(`arXiv:2408.00876`):

- **Appendix A Lemma 1 (`main.tex:489-495`, Martens & Medabalimi 2014)**: every smooth,
  structured-decomposable circuit `C` (with univariate/small input scopes) computing a function `F`
  over `V` (`|V| ≥ 2`) admits a balanced variable partition `(X, Y)` with
  `|V|/3 ≤ |X|, |Y| ≤ 2|V|/3` and a sum-of-products decomposition
  `F(X, Y) = ∑_{i=1}^N G_i(X) H_i(Y)` with `N < |C|`. Moreover, if `C` is monotone over `ℝ`, then
  all factors `G_i, H_i` are non-negative.
- **Appendix A Lemma 2 (`main.tex:503-505`, de Colnet & Mengel 2021)**: any such `N`-term
  factorization implies `rank(M_{F(X, Y)}) ≤ N`, and a non-negative factorization implies
  `nonnegRank(M_{F(X, Y)}) ≤ N`.

## Main results

- `ProbabilisticCircuit.strong_laminar`: reachable scopes of a smooth, structured-decomposable
  circuit form a laminar tree.
- `exists_balanced_factorization`: balanced sum-of-products factorization with `N < C.size`.
- `exists_balanced_nonneg_factorization`: non-negative balanced factorization for monotone PCs.
- `rank_valueMatrix_le_of_factorization`, `rank_binaryValueMatrix_le_of_factorization`:
  rank upper bound from a sum-of-products factorization.
- `nonnegRank_valueMatrix_le_of_nonneg_factorization`: non-negative rank upper bound from a
  non-negative factorization.
-/

public section

namespace Papers.arxiv_2408_00876

private theorem pairwise_disjoint_eq_or_disjoint {V : Type*} {α : Type*} {f : α → Finset V}
    {l : List α} (hpw : l.Pairwise (fun a b => Disjoint (f a) (f b)))
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    f a = f b ∨ Disjoint (f a) (f b) := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
    have hcons := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (hcons.1 b hb')
    · exact Or.inr (hcons.1 a ha').symm
    · exact ih hcons.2 ha' hb'

section LaminarScopeTree

variable {R : Type*} {V : Type*} [DecidableEq V] {Dom : V → Type*}

/-- Reachability from `C.root` in exactly `n` directed edges. -/
private inductive ReachableIn (C : ProbabilisticCircuit R Dom) : ℕ → Fin C.numNodes → Prop
  | zero : ReachableIn C 0 C.root
  | succ {n : ℕ} {p u : Fin C.numNodes} :
      ReachableIn C n p → C.IsChild p u → ReachableIn C (n + 1) u

private theorem isReachable_iff_exists_reachableIn {C : ProbabilisticCircuit R Dom}
    {u : Fin C.numNodes} :
    C.IsReachable u ↔ ∃ n, ReachableIn C n u := by
  rw [ProbabilisticCircuit.isReachable_iff]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, ReachableIn.zero⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, ReachableIn.succ hn hstep⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact Relation.ReflTransGen.refl
    | succ _ hstep ih => exact Relation.ReflTransGen.tail ih hstep

private theorem reachableIn_isReachable {C : ProbabilisticCircuit R Dom} {n : ℕ}
    {u : Fin C.numNodes} (h : ReachableIn C n u) : C.IsReachable u :=
  isReachable_iff_exists_reachableIn.mpr ⟨n, h⟩

/-- Strong laminar theorem: for any smooth, structured-decomposable circuit `C`, any reachable
node `u`, and any reachable product node `q` with children `cs`, either `sc(q) ⊆ sc(u)`,
`sc(q)` and `sc(u)` are disjoint, or `sc(u)` is contained in the scope of some child of `q`. -/
theorem ProbabilisticCircuit.strong_laminar (C : ProbabilisticCircuit R Dom)
    (hstruct : C.IsStructuredDecomposable)
    {u q : Fin C.numNodes} (hu : C.IsReachable u) (hq : C.IsReachable q)
    {cs : List (Fin q.1)} (hnq : C.nodes q = .prod cs) :
    C.scopeNode q ⊆ C.scopeNode u ∨
      Disjoint (C.scopeNode q) (C.scopeNode u) ∨
      ∃ c ∈ cs, C.scopeNode u ⊆ C.scopeNode ⟨c.1, lt_trans c.2 q.2⟩ := by
  have hmain : ∀ N : ℕ, ∀ (a b : ℕ) (u q : Fin C.numNodes) (cs : List (Fin q.1)),
      a + b ≤ N → ReachableIn C a u → ReachableIn C b q → C.nodes q = .prod cs →
      C.scopeNode q ⊆ C.scopeNode u ∨
        Disjoint (C.scopeNode q) (C.scopeNode u) ∨
        ∃ c ∈ cs, C.scopeNode u ⊆ C.scopeNode ⟨c.1, lt_trans c.2 q.2⟩ := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b u q cs hab hau hbq hnq
      cases hau with
      | zero =>
        have hsub := C.scopeNode_subset_of_isReachable (reachableIn_isReachable hbq)
        rw [C.scope_eq_scopeNode_root] at hsub
        exact Or.inl hsub
      | @succ a' p _ hap hpu =>
        have hlt : a' + b < N := by omega
        rcases ih (a' + b) hlt a' b p q cs le_rfl hap hbq hnq with
          hqp | hdisj | ⟨c, hc, hpc⟩
        · cases hnp : C.nodes p with
          | input sc fn =>
            exact (C.not_isChild_of_input hnp hpu).elim
          | sum cs_p =>
            rcases (C.isChild_sum_iff hnp).mp hpu with ⟨cp, hcp, hcpu⟩
            have hueq : C.scopeNode u = C.scopeNode p := by
              have hu' : u = ⟨cp.2.1, lt_trans cp.2.2 p.2⟩ := Fin.ext hcpu.symm
              rw [hu']
              exact hstruct.smooth.apply hnp hcp
            rw [hueq]
            exact Or.inl hqp
          | prod cs_p =>
            by_cases hsc_eq : C.scopeNode q = C.scopeNode p
            · rcases (C.isChild_prod_iff hnp).mp hpu with ⟨cp, hcp, hcpu⟩
              have hsc_pcs := hstruct.structured p q cs_p cs hnp hnq hsc_eq.symm
              have hmem_p : C.scopeNode u ∈ C.prodChildScopes cs_p := by
                rw [C.mem_prodChildScopes_iff]
                exact ⟨cp, hcp, by
                  have : (⟨cp.1, lt_trans cp.2 p.2⟩ : Fin C.numNodes) = u := Fin.ext hcpu
                  rw [this]⟩
              rw [hsc_pcs, C.mem_prodChildScopes_iff] at hmem_p
              rcases hmem_p with ⟨c, hc, hce⟩
              exact Or.inr (Or.inr ⟨c, hc, hce ▸ Finset.Subset.refl _⟩)
            · have hlt' : b + a' < N := by omega
              rcases ih (b + a') hlt' b a' q p cs_p le_rfl hbq hap hnp with
                hpq | hdisj' | ⟨cp, hcp, hqcp⟩
              · exact (hsc_eq (Finset.Subset.antisymm hqp hpq)).elim
              · have hqe : C.scopeNode q = ∅ :=
                  Finset.bot_eq_empty ▸ disjoint_self.mp (Disjoint.mono_left hqp hdisj')
                rw [hqe]
                exact Or.inl (Finset.empty_subset _)
              · rcases (C.isChild_prod_iff hnp).mp hpu with ⟨cu, hcu, hcuu⟩
                have hpw := hstruct.decomposable.apply hnp
                have hu_eq : (⟨cu.1, lt_trans cu.2 p.2⟩ : Fin C.numNodes) = u := Fin.ext hcuu
                rcases pairwise_disjoint_eq_or_disjoint
                    (f := fun c : Fin p.1 => C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩)
                    hpw hcp hcu with heq | hdisj_cu
                · rw [hu_eq] at heq
                  exact Or.inl (heq ▸ hqcp)
                · rw [hu_eq] at hdisj_cu
                  exact Or.inr (Or.inl (Disjoint.mono_left hqcp hdisj_cu))
        · exact Or.inr (Or.inl (Disjoint.mono_right (C.scopeNode_subset_of_isChild hpu) hdisj))
        · exact Or.inr (Or.inr ⟨c, hc, Finset.Subset.trans (C.scopeNode_subset_of_isChild hpu) hpc⟩)
  rcases isReachable_iff_exists_reachableIn.mp hu with ⟨a, ha⟩
  rcases isReachable_iff_exists_reachableIn.mp hq with ⟨b, hb⟩
  exact hmain (a + b) a b u q cs le_rfl ha hb hnq

end LaminarScopeTree

section BalancedFactorization

variable {R : Type*} [CommSemiring R] {V : Type*} [Fintype V] [DecidableEq V]
variable {Dom : V → Type*}

private theorem list_prod_filter_mul_filter_not {α : Type*} (L : List α)
    (f : α → R) (q : α → Bool) :
    (L.map f).prod = ((L.filter q).map f).prod * ((L.filter (fun a => !q a)).map f).prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases hqa : q a <;> simp [hqa, ih] <;> ring

omit [CommSemiring R] in
/-- Every smooth, structured-decomposable circuit over `V` (`|V| ≥ 2`) with small input scopes
(`≤ 1`) has a reachable product node `uStar` with `|sc(uStar)| > 2|V|/3` whose children all have
scope cardinality `≤ 2|V|/3`. -/
private theorem exists_minimal_large_prod (C : ProbabilisticCircuit R Dom)
    (hstruct : C.IsStructuredDecomposable)
    (hsmall : C.HasSmallInputScopes 1)
    (hscope : C.scope = Finset.univ)
    (hd : 2 ≤ Fintype.card V) :
    ∃ (uStar : Fin C.numNodes) (csStar : List (Fin uStar.1)),
      C.IsReachable uStar ∧
      C.nodes uStar = .prod csStar ∧
      2 * Fintype.card V < 3 * (C.scopeNode uStar).card ∧
      ∀ c ∈ csStar, 3 * (C.scopeNode ⟨c.1, lt_trans c.2 uStar.2⟩).card ≤ 2 * Fintype.card V := by
  let largeNodes :=
    C.reachableNodes.filter (fun u => 2 * Fintype.card V < 3 * (C.scopeNode u).card)
  have hroot_mem : C.root ∈ largeNodes := by
    rw [Finset.mem_filter]
    refine ⟨(C.mem_reachableNodes_iff C.root).mpr C.isReachable_root, ?_⟩
    rw [← C.scope_eq_scopeNode_root, hscope, Finset.card_univ]
    omega
  have hlarge_ne : largeNodes.Nonempty := ⟨C.root, hroot_mem⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    Finset.exists_min_image largeNodes (fun u => (C.scopeNode u).card) hlarge_ne
  let SStar := C.scopeNode u₀
  have hSStar_large : 2 * Fintype.card V < 3 * SStar.card := (Finset.mem_filter.mp hu₀_mem).2
  let sameScope := C.reachableNodes.filter (fun u => C.scopeNode u = SStar)
  have hsame_ne : sameScope.Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu₀_mem).1, rfl⟩⟩
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    Finset.exists_min_image sameScope (fun u => u.1) hsame_ne
  have huStar_reach : C.IsReachable uStar :=
    (C.mem_reachableNodes_iff uStar).mp (Finset.mem_filter.mp huStar_mem).1
  have huStar_scope : C.scopeNode uStar = SStar := (Finset.mem_filter.mp huStar_mem).2
  cases hn : C.nodes uStar with
  | input sc fn =>
    have hcard_le := hsmall.apply hn
    have hsc_eq : C.scopeNode uStar = sc := C.scopeNode_input uStar sc fn hn
    have hSsc : SStar = sc := huStar_scope.symm.trans hsc_eq
    rw [hSsc] at hSStar_large
    omega
  | sum cs =>
    cases cs with
    | nil =>
      have hsc_empty : C.scopeNode uStar = ∅ := by
        rw [C.scopeNode_sum uStar [] hn]; simp
      rw [hsc_empty] at huStar_scope
      have : SStar.card = 0 := by rw [← huStar_scope]; simp
      omega
    | cons c rest =>
      let cNode : Fin C.numNodes := ⟨c.2.1, lt_trans c.2.2 uStar.2⟩
      have hc_reach : C.IsReachable cNode :=
        C.isReachable_tail huStar_reach
          ((C.isChild_sum_iff hn).mpr ⟨c, List.mem_cons_self .., rfl⟩)
      have hc_scope : C.scopeNode cNode = SStar := by
        rw [← huStar_scope]
        exact hstruct.smooth.apply hn (List.mem_cons_self ..)
      have hc_mem : cNode ∈ sameScope :=
        Finset.mem_filter.mpr ⟨(C.mem_reachableNodes_iff cNode).mpr hc_reach, hc_scope⟩
      have hle := huStar_min cNode hc_mem
      have hlt : cNode.1 < uStar.1 := c.2.2
      omega
  | prod csStar =>
    refine ⟨uStar, csStar, huStar_reach, hn, huStar_scope ▸ hSStar_large, ?_⟩
    intro c hc
    let cNode : Fin C.numNodes := ⟨c.1, lt_trans c.2 uStar.2⟩
    have hc_reach : C.IsReachable cNode :=
      C.isReachable_tail huStar_reach ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
    have hc_sub : C.scopeNode cNode ⊆ SStar := by
      rw [← huStar_scope]
      exact C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
    have hc_ne : C.scopeNode cNode ≠ SStar := by
      intro heq
      have hc_mem : cNode ∈ sameScope :=
        Finset.mem_filter.mpr ⟨(C.mem_reachableNodes_iff cNode).mpr hc_reach, heq⟩
      have hle := huStar_min cNode hc_mem
      have hlt : cNode.1 < uStar.1 := c.2
      omega
    have hc_lt : (C.scopeNode cNode).card < SStar.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hc_sub, hc_ne⟩)
    by_contra hgt
    push Not at hgt
    have hc_large : cNode ∈ largeNodes :=
      Finset.mem_filter.mpr ⟨(C.mem_reachableNodes_iff cNode).mpr hc_reach, hgt⟩
    have hle : SStar.card ≤ (C.scopeNode cNode).card := hu₀_min cNode hc_large
    omega

omit [Fintype V] in
/-- Splitting a list of pairwise disjoint finsets whose union has size `> 2d/3` and each piece has
size `≤ 2d/3` into a balanced subset `X` of size in `[d/3, 2d/3]` respected by every piece. -/
private theorem exists_balanced_subset_of_disjoint_list (d : ℕ)
    (l : List (Finset V)) (hpw : l.Pairwise Disjoint)
    (hbig : 2 * d < 3 * (l.toFinset.biUnion id).card)
    (hsmall : ∀ S ∈ l, 3 * S.card ≤ 2 * d) :
    ∃ X : Finset V,
      X ⊆ l.toFinset.biUnion id ∧
      d ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * d ∧
      ∀ S ∈ l, S ⊆ X ∨ Disjoint S X := by
  by_cases hex : ∃ S ∈ l, d ≤ 3 * S.card
  · rcases hex with ⟨S, hS, hS_ge⟩
    refine ⟨S, Finset.subset_biUnion_of_mem id (List.mem_toFinset.mpr hS), hS_ge, hsmall S hS, ?_⟩
    intro T hT
    rcases pairwise_disjoint_eq_or_disjoint (f := id) hpw hT hS with heq | hdisj
    · change T = S at heq
      exact Or.inl (heq ▸ Finset.Subset.refl _)
    · exact Or.inr hdisj
  · push Not at hex
    have hprefix : ∀ (L : List (Finset V)),
        L.Pairwise Disjoint →
        (∀ S ∈ L, 3 * S.card < d) →
        d ≤ 3 * (L.toFinset.biUnion id).card →
        ∃ X : Finset V,
          X ⊆ L.toFinset.biUnion id ∧
          d ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * d ∧
          ∀ S ∈ L, S ⊆ X ∨ Disjoint S X := by
      intro L
      induction L with
      | nil =>
        intro _ _ hge
        simp only [List.toFinset_nil, Finset.biUnion_empty, Finset.card_empty, mul_zero,
          Nat.le_zero] at hge
        exact ⟨∅, Finset.Subset.refl _, by simp [hge], by simp [hge], by simp⟩
      | cons S rest ih =>
        intro hpwL hltL hgeL
        have hcons := List.pairwise_cons.mp hpwL
        by_cases hrest : d ≤ 3 * (rest.toFinset.biUnion id).card
        · rcases ih hcons.2 (fun T hT => hltL T (List.mem_cons_of_mem _ hT)) hrest with
            ⟨X, hXsub, hX1, hX2, hXmem⟩
          refine ⟨X, Finset.Subset.trans hXsub ?_, hX1, hX2, ?_⟩
          · intro v hv
            rcases Finset.mem_biUnion.mp hv with ⟨T, hT, hvT⟩
            exact Finset.mem_biUnion.mpr
              ⟨T, List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hT)), hvT⟩
          · intro T hT
            rcases List.mem_cons.mp hT with rfl | hT'
            · right
              have hdisjR : Disjoint T (rest.toFinset.biUnion id) := by
                rw [Finset.disjoint_biUnion_right]
                intro U hU
                exact hcons.1 U (List.mem_toFinset.mp hU)
              exact Disjoint.mono_right hXsub hdisjR
            · exact hXmem T hT'
        · push Not at hrest
          let X := (S :: rest).toFinset.biUnion id
          have hdisjR : Disjoint S (rest.toFinset.biUnion id) := by
            rw [Finset.disjoint_biUnion_right]
            intro U hU
            exact hcons.1 U (List.mem_toFinset.mp hU)
          have hXeq : X = S ∪ rest.toFinset.biUnion id := by
            ext v
            simp [X, Finset.mem_biUnion, Finset.mem_union]
          have hXcard : X.card = S.card + (rest.toFinset.biUnion id).card := by
            rw [hXeq, Finset.card_union_of_disjoint hdisjR]
          have hSlt : 3 * S.card < d := hltL S (List.mem_cons_self ..)
          refine ⟨X, Finset.Subset.refl _, hgeL, by omega, ?_⟩
          intro T hT
          exact Or.inl (Finset.subset_biUnion_of_mem id (List.mem_toFinset.mpr hT))
    exact hprefix l hpw hex (by omega)

/-- General balanced factorization theorem preserving any semiring-closed predicate `P : R → Prop`.
Instantiating `P := fun _ => True` gives Appendix A Lemma 1 (`main.tex:489-495`, Martens &
Medabalimi 2014); instantiating `P := (0 ≤ ·)` on `ℝ` gives the non-negative factorization for
monotone circuits. -/
theorem exists_balanced_factorization_of_pred (C : ProbabilisticCircuit R Dom)
    (hstruct : C.IsStructuredDecomposable)
    (hsmall : C.HasSmallInputScopes 1)
    (hscope : C.scope = Finset.univ)
    (hd : 2 ≤ Fintype.card V)
    (d₀ : ∀ v : V, Dom v)
    (P : R → Prop)
    (hP0 : P 0) (hP1 : P 1)
    (hPadd : ∀ a b, P a → P b → P (a + b))
    (hPmul : ∀ a b, P a → P b → P (a * b))
    (hP_eval : ∀ u x, P (C.evalNode x u))
    (hP_wt : ∀ (u : Fin C.numNodes) (cs : List (R × Fin u.1)),
      C.nodes u = .sum cs → ∀ c ∈ cs, P c.1) :
    ∃ (X Y : Finset V) (hunion : X ∪ Y = Finset.univ),
      Disjoint X Y ∧
      Fintype.card V ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card V ∧
      Fintype.card V ≤ 3 * Y.card ∧ 3 * Y.card ≤ 2 * Fintype.card V ∧
      ∃ (N : ℕ), N < C.size ∧
      ∃ (G : Fin N → (∀ v : X, Dom v.1) → R) (H : Fin N → (∀ v : Y, Dom v.1) → R),
        (∀ i x, P (G i x)) ∧ (∀ i y, P (H i y)) ∧
        ∀ x y, C.eval (mergePartition hunion x y) = ∑ i : Fin N, G i x * H i y := by
  classical
  -- Step 1: Locate minimal large-scope reachable product node `uStar`.
  obtain ⟨uStar, csStar, huStar_reach, hnStar, hStar_big, hStar_children⟩ :=
    exists_minimal_large_prod C hstruct hsmall hscope hd
  let SStar := C.scopeNode uStar
  have hSStar_big : 2 * Fintype.card V < 3 * SStar.card := hStar_big
  -- Step 2: Partition `SStar`'s child scopes into a balanced subset `X ⊆ SStar` and `Y = univ \ X`.
  let lStar := csStar.map (fun c => C.scopeNode ⟨c.1, lt_trans c.2 uStar.2⟩)
  have hpwStar : lStar.Pairwise Disjoint :=
    List.pairwise_map.mpr (hstruct.decomposable.apply hnStar)
  have hlStar_union : lStar.toFinset.biUnion id = SStar := by
    change (csStar.map (fun c => C.scopeNode ⟨c.1, lt_trans c.2 uStar.2⟩)).toFinset.biUnion id =
      C.scopeNode uStar
    rw [C.scopeNode_prod uStar csStar hnStar]
    ext v
    simp [Finset.mem_biUnion]
  have hStar_small_l : ∀ S ∈ lStar, 3 * S.card ≤ 2 * Fintype.card V := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨c, hc, rfl⟩
    exact hStar_children c hc
  obtain ⟨X, hXsub, hX1, hX2, hXsplit⟩ :=
    exists_balanced_subset_of_disjoint_list (Fintype.card V) lStar hpwStar
      (hlStar_union.symm ▸ hStar_big) hStar_small_l
  rw [hlStar_union] at hXsub
  let Y : Finset V := Finset.univ \ X
  have hdisj : Disjoint X Y := Finset.disjoint_sdiff
  have hunion : X ∪ Y = Finset.univ := by
    ext v; by_cases hv : v ∈ X <;> simp [Y]
  have hYcard : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hY1 : Fintype.card V ≤ 3 * Y.card := by omega
  have hY2 : 3 * Y.card ≤ 2 * Fintype.card V := by omega
  -- Step 3: Collect all reachable product nodes with scope `SStar`.
  let UStar : Finset (Fin C.numNodes) := C.reachableNodes.filter (fun p =>
    C.scopeNode p = SStar ∧
    match C.nodes p with
    | .prod _ => true
    | _ => false)
  have huStar_mem : uStar ∈ UStar := by
    rw [Finset.mem_filter]
    exact ⟨(C.mem_reachableNodes_iff uStar).mpr huStar_reach, rfl, by rw [hnStar]⟩
  -- Every `p ∈ UStar` has out-degree at least `2`, so `UStar.card < C.size`.
  have hp_deg_ge2 : ∀ p ∈ UStar, 2 ≤ (C.nodes p).outDegree := by
    intro p hp
    have hp_sc : C.scopeNode p = SStar := (Finset.mem_filter.mp hp).2.1
    have hp_isProd := (Finset.mem_filter.mp hp).2.2
    cases hnp : C.nodes p with
    | input _ _ => rw [hnp] at hp_isProd; simp at hp_isProd
    | sum _ => rw [hnp] at hp_isProd; simp at hp_isProd
    | prod cs =>
      have hsc_eq := hstruct.structured p uStar cs csStar hnp hnStar hp_sc
      change 2 ≤ cs.length
      rcases cs with _ | ⟨c₁, rest⟩
      · have hSempty : SStar = ∅ := by
          rw [← hp_sc, C.scopeNode_prod p [] hnp]; simp
        have hcard0 : SStar.card = 0 := by rw [hSempty]; simp
        omega
      · rcases rest with _ | ⟨c₂, rest'⟩
        · have hc₁_in : C.scopeNode ⟨c₁.1, lt_trans c₁.2 p.2⟩ ∈ C.prodChildScopes csStar := by
            rw [← hsc_eq, C.mem_prodChildScopes_iff]
            exact ⟨c₁, List.mem_cons_self .., rfl⟩
          rw [C.mem_prodChildScopes_iff] at hc₁_in
          rcases hc₁_in with ⟨c', hc', hce⟩
          have hc₁_small :
              3 * (C.scopeNode ⟨c₁.1, lt_trans c₁.2 p.2⟩).card ≤ 2 * Fintype.card V := by
            rw [← hce]; exact hStar_children c' hc'
          have hS_eq : SStar = C.scopeNode ⟨c₁.1, lt_trans c₁.2 p.2⟩ := by
            rw [← hp_sc, C.scopeNode_prod p [c₁] hnp]; simp
          rw [← hS_eq] at hc₁_small
          omega
        · simp
  have hN_lt : UStar.card < C.size := by
    have hpos : 1 ≤ UStar.card := Finset.card_pos.mpr ⟨uStar, huStar_mem⟩
    have h2 : 2 * UStar.card ≤ C.size := by
      calc 2 * UStar.card
          = ∑ _p ∈ UStar, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ UStar, (C.nodes p).outDegree := Finset.sum_le_sum hp_deg_ge2
        _ ≤ ∑ p : Fin C.numNodes, (C.nodes p).outDegree :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = C.size := C.size_eq_sum_outDegree.symm
    omega
  -- Step 4: For each `p ∈ UStar`, split `C.evalNode x p = Gp p x * Hp0 p x`.
  let Gp (p : Fin C.numNodes) (x : ∀ v : V, Dom v) : R :=
    match C.nodes p with
    | .prod cs =>
      ((cs.filter (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ X))).map
        (fun c => C.evalNode x ⟨c.1, lt_trans c.2 p.2⟩)).prod
    | _ => 1
  let Hp0 (p : Fin C.numNodes) (x : ∀ v : V, Dom v) : R :=
    match C.nodes p with
    | .prod cs =>
      ((cs.filter (fun c => !decide (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ X))).map
        (fun c => C.evalNode x ⟨c.1, lt_trans c.2 p.2⟩)).prod
    | _ => 1
  have hGp_P : ∀ p x, P (Gp p x) := by
    intro p x
    dsimp only [Gp]
    cases hnp : C.nodes p with
    | input _ _ => exact hP1
    | sum _ => exact hP1
    | prod cs =>
      have hprodP : ∀ L : List (Fin p.1),
          P ((L.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 p.2⟩)).prod) := by
        intro L
        induction L with
        | nil => simpa using hP1
        | cons c rest ihL =>
          simp only [List.map_cons, List.prod_cons]
          exact hPmul _ _ (hP_eval _ _) ihL
      exact hprodP _
  have hHp0_P : ∀ p x, P (Hp0 p x) := by
    intro p x
    dsimp only [Hp0]
    cases hnp : C.nodes p with
    | input _ _ => exact hP1
    | sum _ => exact hP1
    | prod cs =>
      have hprodP : ∀ L : List (Fin p.1),
          P ((L.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 p.2⟩)).prod) := by
        intro L
        induction L with
        | nil => simpa using hP1
        | cons c rest ihL =>
          simp only [List.map_cons, List.prod_cons]
          exact hPmul _ _ (hP_eval _ _) ihL
      exact hprodP _
  have hGp_congr : ∀ p x₁ x₂, (∀ v ∈ X, x₁ v = x₂ v) → Gp p x₁ = Gp p x₂ := by
    intro p x₁ x₂ hx
    dsimp only [Gp]
    cases hnp : C.nodes p with
    | input _ _ => rfl
    | sum _ => rfl
    | prod cs =>
      dsimp only
      congr 1
      apply List.map_congr_left
      intro c hc
      have hsub : C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ X :=
        of_decide_eq_true (List.mem_filter.mp hc).2
      exact C.evalNode_congr ⟨c.1, lt_trans c.2 p.2⟩ (fun v hv => hx v (hsub hv))
  have hHp0_congr : ∀ p ∈ UStar, ∀ x₁ x₂, (∀ v ∈ Y, x₁ v = x₂ v) → Hp0 p x₁ = Hp0 p x₂ := by
    intro p hp x₁ x₂ hy
    have hp_sc : C.scopeNode p = SStar := (Finset.mem_filter.mp hp).2.1
    have hp_isProd := (Finset.mem_filter.mp hp).2.2
    dsimp only [Hp0]
    cases hnp : C.nodes p with
    | input _ _ => rfl
    | sum _ => rfl
    | prod cs =>
      dsimp only
      have hsc_eq := hstruct.structured p uStar cs csStar hnp hnStar hp_sc
      congr 1
      apply List.map_congr_left
      intro c hc
      have hmem : c ∈ cs := (List.mem_filter.mp hc).1
      have hnot : ¬ C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ X := by
        have hbf := (List.mem_filter.mp hc).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hbf
        exact hbf
      have hin_l : C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ∈ lStar := by
        have hmem_s : C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ∈ C.prodChildScopes csStar := by
          rw [← hsc_eq, C.mem_prodChildScopes_iff]
          exact ⟨c, hmem, rfl⟩
        rw [C.mem_prodChildScopes_iff] at hmem_s
        rcases hmem_s with ⟨c', hc', hce⟩
        exact List.mem_map.mpr ⟨c', hc', hce⟩
      have hdisj_c : Disjoint (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩) X :=
        (hXsplit _ hin_l).resolve_left hnot
      have hsubY : C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ Y := by
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hdisj_c hv⟩
      exact C.evalNode_congr ⟨c.1, lt_trans c.2 p.2⟩ (fun v hv => hy v (hsubY hv))
  have hGp_mul_Hp0 : ∀ p ∈ UStar, ∀ x, C.evalNode x p = Gp p x * Hp0 p x := by
    intro p hp x
    have hp_isProd := (Finset.mem_filter.mp hp).2.2
    dsimp only [Gp, Hp0]
    cases hnp : C.nodes p with
    | input _ _ => rw [hnp] at hp_isProd; simp at hp_isProd
    | sum _ => rw [hnp] at hp_isProd; simp at hp_isProd
    | prod cs =>
      rw [C.evalNode_prod x p cs hnp]
      exact list_prod_filter_mul_filter_not cs
        (fun c => C.evalNode x ⟨c.1, lt_trans c.2 p.2⟩)
        (fun c => decide (C.scopeNode ⟨c.1, lt_trans c.2 p.2⟩ ⊆ X))
  -- Step 5: Strong induction on `u.1`: every reachable `u` with `SStar ⊆ sc(u)` decomposes over
  -- `UStar` with `Y`-dependent coefficients satisfying `P`.
  have hdecomp : ∀ (k : ℕ) (hk : k < C.numNodes),
      C.IsReachable ⟨k, hk⟩ → SStar ⊆ C.scopeNode ⟨k, hk⟩ →
      ∃ Hu : Fin C.numNodes → (∀ v : V, Dom v) → R,
        (∀ p ∈ UStar, ∀ x, P (Hu p x)) ∧
        (∀ p ∈ UStar, ∀ x₁ x₂, (∀ v ∈ Y, x₁ v = x₂ v) → Hu p x₁ = Hu p x₂) ∧
        (∀ x, C.evalNode x ⟨k, hk⟩ = ∑ p ∈ UStar, Gp p x * Hu p x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hreach hSsub
      let u : Fin C.numNodes := ⟨k, hk⟩
      cases hnu : C.nodes u with
      | input sc fn =>
        have hle := hsmall.apply hnu
        have hsc : C.scopeNode u = sc := C.scopeNode_input u sc fn hnu
        have hcard : SStar.card ≤ sc.card := hsc ▸ Finset.card_le_card hSsub
        omega
      | sum cs =>
        have hchild_decomp : ∀ c ∈ cs,
            ∃ Hc : Fin C.numNodes → (∀ v : V, Dom v) → R,
              (∀ p ∈ UStar, ∀ x, P (Hc p x)) ∧
              (∀ p ∈ UStar, ∀ x₁ x₂, (∀ v ∈ Y, x₁ v = x₂ v) → Hc p x₁ = Hc p x₂) ∧
              (∀ x, C.evalNode x ⟨c.2.1, lt_trans c.2.2 hk⟩ = ∑ p ∈ UStar, Gp p x * Hc p x) := by
          intro c hc
          have hc_reach : C.IsReachable ⟨c.2.1, lt_trans c.2.2 hk⟩ :=
            C.isReachable_tail hreach ((C.isChild_sum_iff hnu).mpr ⟨c, hc, rfl⟩)
          have hc_sc : C.scopeNode ⟨c.2.1, lt_trans c.2.2 hk⟩ = C.scopeNode u :=
            hstruct.smooth.apply hnu hc
          exact ih c.2.1 c.2.2 (lt_trans c.2.2 hk) hc_reach (hc_sc.symm ▸ hSsub)
        classical
        choose Hc hHcP hHcCongr hHcEq using hchild_decomp
        let Hu : Fin C.numNodes → (∀ v : V, Dom v) → R := fun p x =>
          (cs.attach.map (fun ⟨c, hc⟩ => c.1 * Hc c hc p x)).sum
        refine ⟨Hu, ?_, ?_, ?_⟩
        · intro p hp x
          have hsumP : ∀ (L : List {c // c ∈ cs}),
              P ((L.map (fun c => c.1.1 * Hc c.1 c.2 p x)).sum) := by
            intro L
            induction L with
            | nil => simpa using hP0
            | cons a rest ihL =>
              simp only [List.map_cons, List.sum_cons]
              exact hPadd _ _ (hPmul _ _ (hP_wt u cs hnu a.1 a.2) (hHcP a.1 a.2 p hp x)) ihL
          exact hsumP cs.attach
        · intro p hp x₁ x₂ hy
          dsimp only [Hu]
          congr 1
          apply List.map_congr_left
          intro ⟨c, hc⟩ _
          rw [hHcCongr c hc p hp x₁ x₂ hy]
        · intro x
          rw [C.evalNode_sum x u cs hnu]
          have hattach :
              (cs.map (fun c => c.1 * C.evalNode x ⟨c.2.1, lt_trans c.2.2 hk⟩)).sum =
              (cs.attach.map (fun ⟨c, hc⟩ =>
                c.1 * ∑ p ∈ UStar, Gp p x * Hc c hc p x)).sum := by
            rw [← List.attach_map_val]
            congr 1
            apply List.map_congr_left
            intro ⟨c, hc⟩ _
            exact congrArg (c.1 * ·) (hHcEq c hc x)
          rw [hattach]
          have hswap : ∀ (L : List {c // c ∈ cs}),
              (L.map (fun a => a.1.1 * ∑ p ∈ UStar, Gp p x * Hc a.1 a.2 p x)).sum =
              ∑ p ∈ UStar, Gp p x * (L.map (fun a => a.1.1 * Hc a.1 a.2 p x)).sum := by
            intro L
            induction L with
            | nil => simp
            | cons a rest ihL =>
              simp only [List.map_cons, List.sum_cons]
              rw [ihL, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro p _
              ring
          exact hswap cs.attach
      | prod cs =>
        by_cases hsc_eq : C.scopeNode u = SStar
        · have hu_mem : u ∈ UStar :=
            Finset.mem_filter.mpr ⟨(C.mem_reachableNodes_iff u).mpr hreach, hsc_eq, by rw [hnu]⟩
          let Hu : Fin C.numNodes → (∀ v : V, Dom v) → R :=
            fun p x => if p = u then Hp0 u x else 0
          refine ⟨Hu, ?_, ?_, ?_⟩
          · intro p _ x
            by_cases hpu : p = u
            · simp [Hu, hpu, hHp0_P]
            · simp [Hu, hpu, hP0]
          · intro p _ x₁ x₂ hy
            by_cases hpu : p = u
            · simp [Hu, hpu, hHp0_congr u hu_mem x₁ x₂ hy]
            · simp [Hu, hpu]
          · intro x
            rw [Finset.sum_eq_single u]
            · simp only [Hu, ↓reduceIte]
              exact hGp_mul_Hp0 u hu_mem x
            · intro p _ hpu; simp [Hu, hpu]
            · intro hnot; exact (hnot hu_mem).elim
        · rcases C.strong_laminar hstruct huStar_reach hreach hnu with
            hu_sub | hdisj_u | ⟨cStar, hcStar_mem, hS_sub_cStar⟩
          · exact (hsc_eq (Finset.Subset.antisymm hu_sub hSsub)).elim
          · have hSempty : SStar = ∅ :=
              Finset.bot_eq_empty ▸ disjoint_self.mp (Disjoint.mono_left hSsub hdisj_u)
            have hcard0 : SStar.card = 0 := by rw [hSempty]; simp
            omega
          · rcases List.append_of_mem hcStar_mem with ⟨L₁, L₂, hcs_eq⟩
            let cStarNode : Fin C.numNodes := ⟨cStar.1, lt_trans cStar.2 hk⟩
            have hcStar_reach : C.IsReachable cStarNode :=
              C.isReachable_tail hreach ((C.isChild_prod_iff hnu).mpr ⟨cStar, hcStar_mem, rfl⟩)
            obtain ⟨Hc, hHcP, hHcCongr, hHcEq⟩ :=
              ih cStar.1 cStar.2 (lt_trans cStar.2 hk) hcStar_reach hS_sub_cStar
            let otherProd (x : ∀ v : V, Dom v) : R :=
              (L₁.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 hk⟩)).prod *
              (L₂.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 hk⟩)).prod
            have hpw_cs := hstruct.decomposable.apply hnu
            rw [hcs_eq] at hpw_cs
            have hother_disj : ∀ c ∈ L₁ ++ L₂,
                Disjoint (C.scopeNode ⟨c.1, lt_trans c.2 hk⟩) (C.scopeNode cStarNode) := by
              have h1 := List.pairwise_append.mp hpw_cs
              have h2 := List.pairwise_cons.mp h1.2.1
              intro c hc
              rcases List.mem_append.mp hc with hc1 | hc2
              · exact h1.2.2 c hc1 cStar (List.mem_cons_self ..)
              · exact (h2.1 c hc2).symm
            have hother_subY : ∀ c ∈ L₁ ++ L₂, C.scopeNode ⟨c.1, lt_trans c.2 hk⟩ ⊆ Y := by
              intro c hc v hv
              have hd1 := hother_disj c hc
              have hnot_cStar : v ∉ C.scopeNode cStarNode := Finset.disjoint_left.mp hd1 hv
              have hnot_X : v ∉ X := fun hvX => hnot_cStar (hS_sub_cStar (hXsub hvX))
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot_X⟩
            have hotherP : ∀ x, P (otherProd x) := by
              intro x
              have hlistP : ∀ L : List (Fin u.1),
                  P ((L.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 hk⟩)).prod) := by
                intro L
                induction L with
                | nil => simpa using hP1
                | cons c rest ihL =>
                  simp only [List.map_cons, List.prod_cons]
                  exact hPmul _ _ (hP_eval _ _) ihL
              exact hPmul _ _ (hlistP L₁) (hlistP L₂)
            have hotherCongr : ∀ x₁ x₂, (∀ v ∈ Y, x₁ v = x₂ v) → otherProd x₁ = otherProd x₂ := by
              intro x₁ x₂ hy
              dsimp only [otherProd]
              congr 1
              · congr 1
                apply List.map_congr_left
                intro c hc
                exact C.evalNode_congr ⟨c.1, lt_trans c.2 hk⟩
                  (fun v hv => hy v (hother_subY c (List.mem_append_left _ hc) hv))
              · congr 1
                apply List.map_congr_left
                intro c hc
                exact C.evalNode_congr ⟨c.1, lt_trans c.2 hk⟩
                  (fun v hv => hy v (hother_subY c (List.mem_append_right _ hc) hv))
            let Hu : Fin C.numNodes → (∀ v : V, Dom v) → R :=
              fun p x => Hc p x * otherProd x
            refine ⟨Hu, ?_, ?_, ?_⟩
            · intro p hp x
              exact hPmul _ _ (hHcP p hp x) (hotherP x)
            · intro p hp x₁ x₂ hy
              simp only [Hu, hHcCongr p hp x₁ x₂ hy, hotherCongr x₁ x₂ hy]
            · intro x
              rw [C.evalNode_prod x u cs hnu, hcs_eq]
              simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
              have hmul :
                  (L₁.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 hk⟩)).prod *
                    (C.evalNode x cStarNode *
                      (L₂.map (fun c => C.evalNode x ⟨c.1, lt_trans c.2 hk⟩)).prod) =
                  C.evalNode x cStarNode * otherProd x := by
                dsimp only [otherProd]; ring
              rw [hmul, hHcEq x, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro p _
              simp only [Hu]; ring
  -- Step 6: Specialize to `u = C.root` and reindex `UStar` by `Fin UStar.card`.
  have hroot_reach : C.IsReachable C.root := C.isReachable_root
  have hroot_sub : SStar ⊆ C.scopeNode C.root := by
    rw [← C.scope_eq_scopeNode_root, hscope]; exact Finset.subset_univ _
  obtain ⟨Hroot, hHrootP, hHrootCongr, hHrootEq⟩ :=
    hdecomp C.root.1 C.root.2 hroot_reach hroot_sub
  let eU : Fin UStar.card ≃ UStar := (Fintype.equivFinOfCardEq (Fintype.card_coe UStar)).symm
  let G : Fin UStar.card → (∀ v : X, Dom v.1) → R :=
    fun i x => Gp (eU i).1 (extendAssignment d₀ x)
  let H : Fin UStar.card → (∀ v : Y, Dom v.1) → R :=
    fun i y => Hroot (eU i).1 (extendAssignment d₀ y)
  refine ⟨X, Y, hunion, hdisj, hX1, hX2, hY1, hY2, UStar.card, hN_lt, G, H, ?_, ?_, ?_⟩
  · intro i x; exact hGp_P (eU i).1 _
  · intro i y; exact hHrootP (eU i).1 (eU i).2 _
  · intro x y
    rw [C.eval_eq_evalNode_root, hHrootEq (mergePartition hunion x y)]
    rw [← Finset.sum_coe_sort UStar (fun p =>
      Gp p (mergePartition hunion x y) * Hroot p (mergePartition hunion x y))]
    rw [← Fintype.sum_equiv eU
      (fun i : Fin UStar.card => G i x * H i y)
      (fun p : UStar => Gp p.1 (mergePartition hunion x y) * Hroot p.1 (mergePartition hunion x y))]
    intro i
    dsimp only [G, H]
    congr 1
    · apply hGp_congr
      intro v hv
      rw [extendAssignment_of_mem d₀ x hv, mergePartition_of_mem hunion x y hv]
    · apply hHrootCongr (eU i).1 (eU i).2
      intro v hv
      rw [extendAssignment_of_mem d₀ y hv, mergePartition_of_mem_right hdisj hunion x y hv]

/-- Appendix A Lemma 1 (`main.tex:489-495`, Martens & Medabalimi 2014): Every smooth,
structured-decomposable probabilistic circuit `C` over `V` (`|V| ≥ 2`) with small (`≤ 1`) input
scopes admits a balanced variable partition `(X, Y)` with `|V|/3 ≤ |X|, |Y| ≤ 2|V|/3` and
`N < |C|` such that `f_C(X, Y) = ∑_{i=1}^N G_i(X) H_i(Y)`. -/
theorem exists_balanced_factorization (C : ProbabilisticCircuit R Dom)
    (hstruct : C.IsStructuredDecomposable)
    (hsmall : C.HasSmallInputScopes 1)
    (hscope : C.scope = Finset.univ)
    (hd : 2 ≤ Fintype.card V)
    (d₀ : ∀ v : V, Dom v) :
    ∃ (X Y : Finset V) (hunion : X ∪ Y = Finset.univ),
      Disjoint X Y ∧
      Fintype.card V ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card V ∧
      Fintype.card V ≤ 3 * Y.card ∧ 3 * Y.card ≤ 2 * Fintype.card V ∧
      ∃ (N : ℕ), N < C.size ∧
      ∃ (G : Fin N → (∀ v : X, Dom v.1) → R) (H : Fin N → (∀ v : Y, Dom v.1) → R),
        ∀ x y, C.eval (mergePartition hunion x y) = ∑ i : Fin N, G i x * H i y := by
  obtain ⟨X, Y, hunion, hdisj, hX1, hX2, hY1, hY2, N, hN, G, H, _, _, hEq⟩ :=
    exists_balanced_factorization_of_pred C hstruct hsmall hscope hd d₀
      (fun _ => True) trivial trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  exact ⟨X, Y, hunion, hdisj, hX1, hX2, hY1, hY2, N, hN, G, H, hEq⟩

/-- Monotone refinement of Appendix A Lemma 1: if `C` is a monotone structured-decomposable
probabilistic circuit over `ℝ`, then all factors `G_i` and `H_i` in the balanced factorization
are non-negative. -/
theorem exists_balanced_nonneg_factorization (C : ProbabilisticCircuit ℝ Dom)
    (hstruct : C.IsStructuredDecomposable)
    (hmono : C.IsMonotone)
    (hsmall : C.HasSmallInputScopes 1)
    (hscope : C.scope = Finset.univ)
    (hd : 2 ≤ Fintype.card V)
    (d₀ : ∀ v : V, Dom v) :
    ∃ (X Y : Finset V) (hunion : X ∪ Y = Finset.univ),
      Disjoint X Y ∧
      Fintype.card V ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card V ∧
      Fintype.card V ≤ 3 * Y.card ∧ 3 * Y.card ≤ 2 * Fintype.card V ∧
      ∃ (N : ℕ), N < C.size ∧
      ∃ (G : Fin N → (∀ v : X, Dom v.1) → ℝ) (H : Fin N → (∀ v : Y, Dom v.1) → ℝ),
        (∀ i x, 0 ≤ G i x) ∧ (∀ i y, 0 ≤ H i y) ∧
        ∀ x y, C.eval (mergePartition hunion x y) = ∑ i : Fin N, G i x * H i y :=
  exists_balanced_factorization_of_pred C hstruct hsmall hscope hd d₀
    (fun r : ℝ => 0 ≤ r) le_rfl zero_le_one
    (fun _ _ ha hb => add_nonneg ha hb)
    (fun _ _ ha hb => mul_nonneg ha hb)
    (fun u x => C.evalNode_nonneg_of_isMonotone hmono x u)
    (fun _ _ hn _ hc => hmono.sum_nonneg hn hc)

end BalancedFactorization

section RankBounds

variable {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]

/-- Appendix A Lemma 2 (`main.tex:503-505`, de Colnet & Mengel 2021): If `F(X, Y)` admits an
`N`-term factorization `∑_{i=1}^N G_i(X) H_i(Y)`, then `rank(M_{F(X, Y)}) ≤ N`. -/
theorem rank_valueMatrix_le_of_factorization (F : (V → Bool) → K)
    {X Y : Finset V} (hunion : X ∪ Y = Finset.univ) {N : ℕ}
    (G : Fin N → (X → Bool) → K) (H : Fin N → (Y → Bool) → K)
    (hF : ∀ x y, F (mergePartition hunion x y) = ∑ i : Fin N, G i x * H i y) :
    (valueMatrix F hunion).rank ≤ N := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of (fun x i => G i x), Matrix.of (fun i y => H i y), ?_⟩
  ext x y
  rw [valueMatrix_apply, Matrix.mul_apply]
  exact hF x y

/-- Binary-indexed version of Appendix A Lemma 2 (`main.tex:503-505`). -/
theorem rank_binaryValueMatrix_le_of_factorization (F : (V → Bool) → K)
    {X Y : Finset V} (hunion : X ∪ Y = Finset.univ) {N : ℕ}
    (G : Fin N → (X → Bool) → K) (H : Fin N → (Y → Bool) → K)
    (hF : ∀ x y, F (mergePartition hunion x y) = ∑ i : Fin N, G i x * H i y) :
    (binaryValueMatrix F hunion).rank ≤ N := by
  rw [rank_binaryValueMatrix_eq]
  exact rank_valueMatrix_le_of_factorization F hunion G H hF

/-- Non-negative rank upper bound from a non-negative `N`-term factorization, using
`CslibFrontier`'s `Matrix.nonnegRank`. -/
theorem nonnegRank_valueMatrix_le_of_nonneg_factorization (F : (V → Bool) → ℝ)
    {X Y : Finset V} (hunion : X ∪ Y = Finset.univ) {N : ℕ}
    (G : Fin N → (X → Bool) → ℝ) (H : Fin N → (Y → Bool) → ℝ)
    (hG : ∀ i x, 0 ≤ G i x) (hH : ∀ i y, 0 ≤ H i y)
    (hF : ∀ x y, F (mergePartition hunion x y) = ∑ i : Fin N, G i x * H i y) :
    (valueMatrix F hunion).nonnegRank ≤ N := by
  have hfac : (valueMatrix F hunion).HasNonnegFactorization (Fin N) := by
    refine ⟨Matrix.of (fun x i => G i x), Matrix.of (fun i y => H i y), ?_, ?_, ?_⟩
    · intro x i; exact hG i x
    · intro i y; exact hH i y
    · ext x y
      rw [Matrix.mul_apply, valueMatrix_apply]
      exact (hF x y).symm
  simpa using hfac.nonnegRank_le

end RankBounds

end Papers.arxiv_2408_00876

end
