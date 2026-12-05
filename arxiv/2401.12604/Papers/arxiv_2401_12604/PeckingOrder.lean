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

public import Papers.arxiv_2401_12604.MatchingPseudo
public import Papers.arxiv_2401_12604.Robustness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating the Pecking Order

This module formalizes the main separation results of Section 4 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604): Theorem `thm:lb`,
Corollary `cor:pih-sep`, Theorem `thm:general_lb`, and Theorem `thm:posep`.

## Main results

* `exists_extension_not_collision`: adversary lower bound for `a-Pigeon^M_N` under bounded-load
  partial pigeon assignments.
* `no_holePigeonReduction_pigeon_of_lt`, `no_dtReduction_pigeon_of_lt`: Theorems `thm:lb` and
  `thm:general_lb` (`main.tex:1131`, `main.tex:1159`).
* `exists_poly_dom_of_polyLogRed_tightPigeon`: polynomial domination criterion for `PolyLogRed`.
* `not_polyLogRed_tightPigeon_succ`, `tPPPdt_ssubset_succ`: Corollary `cor:pih-sep`
  (`main.tex:1155`, strictness of the Pigeon Hierarchy `PiH^{dt}`).
* `tPPPdt_eq_iff_polynomiallyClose`: Theorem `thm:posep` (`main.tex:1167`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-! ### Adversary query lower bound on restricted `a-Pigeon^M_N` -/

/-- Adversary lemma: if a partial assignment `σ : PigeonAssign M N` places at most `k` pigeons
into every hole (`k < a`, `2 ≤ a`, `2 ≤ N`) and `σ.deg + d ≤ k * N`, then no depth-`≤ d` binary
decision tree `T` can find an `a`-collision on all total extensions of `σ`. -/
theorem exists_extension_not_collision {M N a k d : ℕ} (hN : 0 < N) (hN2 : 2 ≤ N)
    (ha2 : 2 ≤ a) (hka : k < a) :
    ∀ (σ : PigeonAssign M N),
      (∀ h : Fin N, (Finset.univ.filter fun p => σ p = some h).card ≤ k) →
      σ.deg + d ≤ k * N →
      ∀ (T : DecisionTree (Fin (M * bitWidth N)) (Finset (Fin M))),
        T.depth ≤ d →
        ∃ f : Fin M → Fin N, σ.Satisfies f ∧ ¬ IsTCollision a f (T.eval (encodeMap f)) := by
  induction d with
  | zero =>
    intro σ hload _ T hTd
    have hT0 : T.depth = 0 := Nat.eq_zero_of_le_zero hTd
    cases T with
    | leaf S =>
      by_cases hScard : S.card = a
      · by_cases hall : ∀ p ∈ S, p ∈ σ.dom
        · let f : Fin M → Fin N := fun p => (σ p).getD ⟨0, hN⟩
          refine ⟨f, fun p v hp => by simp [f, hp], fun hcol => ?_⟩
          obtain ⟨_, h₀, hh₀⟩ := hcol
          have hsub : S ⊆ Finset.univ.filter fun p => σ p = some h₀ := by
            intro p hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨v, hv⟩ := (σ.mem_dom_iff p).mp (hall p hp)
            have hfv : f p = v := by simp [f, hv]
            have hfh : f p = h₀ := hh₀ p hp
            rw [hv, ← hfv, hfh]
          have hle := (Finset.card_le_card hsub).trans (hload h₀)
          omega
        · push Not at hall
          obtain ⟨pStar, hpStarS, hpStarDom⟩ := hall
          have hpStarNone : σ pStar = none := by
            cases h : σ pStar with
            | none => rfl
            | some v => exact False.elim (hpStarDom ((σ.mem_dom_iff pStar).mpr ⟨v, h⟩))
          have hgt1 : 1 < S.card := by omega
          obtain ⟨p₂, hp₂S, hp₂ne⟩ := Finset.exists_mem_ne hgt1 pStar
          let base : Fin M → Fin N := fun p => (σ p).getD ⟨0, hN⟩
          let h₂ : Fin N := base p₂
          let h₁ : Fin N := if h₂.val = 0 then ⟨1, by omega⟩ else ⟨0, hN⟩
          have hhne : h₁ ≠ h₂ := by
            dsimp only [h₁]
            split_ifs with hz
            · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
            · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
          let f : Fin M → Fin N := Function.update base pStar h₁
          refine ⟨f, fun p v hp => ?_, fun hcol => ?_⟩
          · have hpne : p ≠ pStar := fun heq => by subst heq; simp [hpStarNone] at hp
            simp [f, Function.update_of_ne hpne, base, hp]
          · obtain ⟨_, y, hy⟩ := hcol
            have hy1 : h₁ = y := by simpa [f] using hy pStar hpStarS
            have hy2 : h₂ = y := by
              simpa [f, Function.update_of_ne hp₂ne, h₂] using hy p₂ hp₂S
            exact hhne (hy1.trans hy2.symm)
      · let f : Fin M → Fin N := fun p => (σ p).getD ⟨0, hN⟩
        exact ⟨f, fun p v hp => by simp [f, hp], fun hcol => hScard hcol.1⟩
    | node _ _ _ => simp [DecisionTree.depth_node] at hT0
  | succ d ih =>
    intro σ hload hcap T hTd
    cases T with
    | leaf S =>
      -- Delegate to the depth-0 case with `σ` unchanged.
      have hcap0 : σ.deg + d ≤ k * N := by omega
      exact ih σ hload hcap0 (.leaf S) (Nat.zero_le d)
    | node idx t₀ t₁ =>
      set q := finProdFinEquiv.symm idx
      have hd0 : t₀.depth ≤ d := by simp [DecisionTree.depth_node] at hTd; omega
      have hd1 : t₁.depth ≤ d := by simp [DecisionTree.depth_node] at hTd; omega
      cases hq : σ q.1 with
      | some v =>
        -- Pigeon `q.1` is already assigned hole `v`; follow the corresponding branch.
        cases hb : encodeFin v q.2
        · obtain ⟨f, hsat, hnot⟩ := ih σ hload (by omega) t₀ hd0
          refine ⟨f, hsat, ?_⟩
          have hfq : f q.1 = v := hsat q.1 v hq
          have hev : (DecisionTree.node idx t₀ t₁).eval (encodeMap f) = t₀.eval (encodeMap f) := by
            simp only [DecisionTree.eval_node, encodeMap_apply]
            have hbit : encodeFin (f (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
                false := by change encodeFin (f q.1) q.2 = false; rw [hfq, hb]
            rw [hbit, Bool.cond_false]
          rwa [hev]
        · obtain ⟨f, hsat, hnot⟩ := ih σ hload (by omega) t₁ hd1
          refine ⟨f, hsat, ?_⟩
          have hfq : f q.1 = v := hsat q.1 v hq
          have hev : (DecisionTree.node idx t₀ t₁).eval (encodeMap f) = t₁.eval (encodeMap f) := by
            simp only [DecisionTree.eval_node, encodeMap_apply]
            have hbit : encodeFin (f (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
                true := by change encodeFin (f q.1) q.2 = true; rw [hfq, hb]
            rw [hbit, Bool.cond_true]
          rwa [hev]
      | none =>
        -- Find a hole `v : Fin N` currently holding strictly fewer than `k` pigeons!
        have hsum_deg : ∑ h : Fin N, (Finset.univ.filter fun p : Fin M => σ p = some h).card =
            σ.deg := by
          rw [PigeonAssign.deg_eq_card_dom, PigeonAssign.dom_eq_filter]
          rw [← Finset.card_biUnion]
          · congr 1; ext p
            simp [Option.isSome_iff_exists]
          · intro h₁ _ h₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            have e1 := (Finset.mem_filter.mp hp1).2
            have e2 := (Finset.mem_filter.mp hp2).2
            exact hne (Option.some.inj (e1.symm.trans e2))
        have hsum_lt : ∑ h : Fin N, (Finset.univ.filter fun p : Fin M => σ p = some h).card <
            ∑ _h : Fin N, k := by
          rw [hsum_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Nat.mul_comm]
          omega
        obtain ⟨v, _, hv_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
        let σ' := σ.extend q.1 v
        have hload' : ∀ h : Fin N, (Finset.univ.filter fun p => σ' p = some h).card ≤ k := by
          intro h
          by_cases hhv : h = v
          · subst hhv
            have hsub : (Finset.univ.filter fun p => σ' p = some h) ⊆
                insert q.1 (Finset.univ.filter fun p => σ p = some h) := by
              intro p hp
              by_cases hpq : p = q.1
              · subst hpq; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
                simpa [σ', PigeonAssign.extend_of_ne _ _ hpq] using
                  (Finset.mem_filter.mp hp).2
            calc (Finset.univ.filter fun p => σ' p = some h).card
                ≤ (insert q.1 (Finset.univ.filter fun p => σ p = some h)).card :=
                  Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter fun p => σ p = some h).card + 1 := Finset.card_insert_le _ _
              _ ≤ k := by omega
          · have hsub : (Finset.univ.filter fun p => σ' p = some h) ⊆
                Finset.univ.filter fun p => σ p = some h := by
              intro p hp
              have hp' := (Finset.mem_filter.mp hp).2
              by_cases hpq : p = q.1
              · subst hpq
                simp only [σ', PigeonAssign.extend_self, Option.some.injEq] at hp'
                exact False.elim (hhv hp'.symm)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [σ', PigeonAssign.extend_of_ne _ _ hpq] using hp'⟩
            exact (Finset.card_le_card hsub).trans (hload h)
        have hcap' : σ'.deg + d ≤ k * N := by
          rw [σ.deg_extend q.1 v hq]; omega
        cases hb : encodeFin v q.2
        · obtain ⟨f, hsat', hnot⟩ := ih σ' hload' hcap' t₀ hd0
          have hsat : σ.Satisfies f := fun p w hpw => by
            have hpq : p ≠ q.1 := fun heq => by subst heq; simp [hq] at hpw
            exact hsat' p w (by simp [σ', PigeonAssign.extend_of_ne _ _ hpq, hpw])
          have hfq : f q.1 = v := hsat' q.1 v (by simp [σ', PigeonAssign.extend_self])
          refine ⟨f, hsat, ?_⟩
          have hev : (DecisionTree.node idx t₀ t₁).eval (encodeMap f) = t₀.eval (encodeMap f) := by
            simp only [DecisionTree.eval_node, encodeMap_apply]
            have hbit : encodeFin (f (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
                false := by change encodeFin (f q.1) q.2 = false; rw [hfq, hb]
            rw [hbit, Bool.cond_false]
          rwa [hev]
        · obtain ⟨f, hsat', hnot⟩ := ih σ' hload' hcap' t₁ hd1
          have hsat : σ.Satisfies f := fun p w hpw => by
            have hpq : p ≠ q.1 := fun heq => by subst heq; simp [hq] at hpw
            exact hsat' p w (by simp [σ', PigeonAssign.extend_of_ne _ _ hpq, hpw])
          have hfq : f q.1 = v := hsat' q.1 v (by simp [σ', PigeonAssign.extend_self])
          refine ⟨f, hsat, ?_⟩
          have hev : (DecisionTree.node idx t₀ t₁).eval (encodeMap f) = t₁.eval (encodeMap f) := by
            simp only [DecisionTree.eval_node, encodeMap_apply]
            have hbit : encodeFin (f (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 =
                true := by change encodeFin (f q.1) q.2 = true; rw [hfq, hb]
            rw [hbit, Bool.cond_true]
          rwa [hev]

/-! ### Main Lower Bound (Theorems `thm:lb` and `thm:general_lb`) -/

/-- **Theorems `thm:lb` and `thm:general_lb`** (`main.tex:1131`, `main.tex:1159`):
whenever `2 ≤ b < a`, `1 ≤ d`, `(b - 1) * d ^ 2 ≤ N / 2`, and `M' > (b - 1) * N'`, there is no
depth-`d` hole-valued decision-tree reduction from `a-Pigeon^M_N` to `b-Pigeon^{M'}_{N'}`. -/
theorem no_holePigeonReduction_pigeon_of_lt {a b M N M' N' d : ℕ}
    (hb : 2 ≤ b) (hba : b < a) (hN : 0 < N) (hd : 1 ≤ d)
    (hbound : (b - 1) * d ^ 2 ≤ N / 2) (hM' : (b - 1) * N' < M') :
    IsEmpty (HolePigeonReduction (pigeonRel a M N hN) b M' N' d) := by
  classical
  have hN2 : 2 ≤ N := by
    have h1 : 1 ≤ (b - 1) * d ^ 2 := Nat.mul_pos (by omega) (by positivity)
    omega
  have hNd : (b - 1) * d ^ 2 ≤ N := by omega
  have hdN : d ≤ N := by
    have h1 : d ≤ (b - 1) * d ^ 2 := by
      calc d = 1 * d := (one_mul d).symm
        _ ≤ (b - 1) * d := Nat.mul_le_mul_right d (by omega)
        _ ≤ (b - 1) * (d * d) := Nat.mul_le_mul_left _ (Nat.le_mul_self d)
        _ = (b - 1) * d ^ 2 := by ring
    exact h1.trans hNd
  refine ⟨fun red => ?_⟩
  let taggedLeaves : List (Fin M' × PigeonAssign M N × Fin N') :=
    (List.finRange M').flatMap fun p' =>
      (pigeonLeaves (red.pigeonTree p')).map fun pair => (p', pair)
  -- For each hole `h' : Fin N'`, keep only partial-injection leaves mapping to `h'`.
  let itemsOf (h' : Fin N') : List (Fin M' × PigeonAssign M N × Fin N') :=
    taggedLeaves.filter fun item => decide (item.2.2 = h' ∧ item.2.1.IsPartialInj)
  let Fh (h' : Fin N') : List (PigeonAssign M N) :=
    (itemsOf h').map fun item => item.2.1
  -- Pairwise inconsistency among leaves from the same pigeon `p'`.
  have hpw_tagged :
      taggedLeaves.Pairwise (fun x y => x.1 = y.1 → ¬ x.2.1.Consistent y.2.1) := by
    unfold taggedLeaves
    rw [List.pairwise_flatMap]
    refine ⟨fun p' _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (pigeonLeavesAux_pairwise_inconsistent PigeonAssign.empty (red.pigeonTree p')).imp
        fun {a b} h (_ : (p', a).1 = (p', b).1) => h
    · have hnd := List.nodup_finRange M'
      rw [List.Nodup, List.pairwise_iff_getElem] at hnd
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx y hy heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact False.elim (hnd i j hi hj hij heq)
  -- Each `Fh h'` has degree `≤ d` and no `b` pairwise-consistent entries!
  have hFh_bound : ∀ h' : Fin N',
      ((Fh h').map (matchingEval M N)).sum ≤ ((b - 1 : ℕ) : ℝ) := by
    intro h'
    refine sum_matchingEval_le_of_tInconsistent hb hNd (Fh h') ?_ ?_
    · intro σ hσ
      obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hσ
      have hm : item ∈ taggedLeaves := List.mem_of_mem_filter hitem
      obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp hm
      obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp'
      have hσeq : item.2.1 = pair.1 := by rw [← heq]
      rw [hσeq]
      exact (pigeonLeaves_deg_le (red.pigeonTree p') pair hpair).trans (red.depth_pigeon p')
    · intro idx hcard
      by_contra hcons_all
      push Not at hcons_all
      have hlen : (Fh h').length = (itemsOf h').length := List.length_map _
      let getItem (i : Fin (Fh h').length) : Fin M' × PigeonAssign M N × Fin N' :=
        (itemsOf h').get (i.cast hlen)
      have hgetσ : ∀ i, (Fh h').get i = (getItem i).2.1 := fun i => by
        simp [Fh, getItem]
      have hgetH : ∀ i, (getItem i).2.2 = h' ∧ (getItem i).2.1.IsPartialInj := fun i => by
        have hm := List.get_mem (itemsOf h') (i.cast hlen)
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hgetLeaf : ∀ i, (getItem i).2 ∈ pigeonLeaves (red.pigeonTree (getItem i).1) :=
        fun i => by
        have hm : getItem i ∈ taggedLeaves :=
          List.mem_of_mem_filter (List.get_mem (itemsOf h') (i.cast hlen))
        obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp hm
        obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp'
        have hp1 : (getItem i).1 = p' := by rw [← heq]
        have hp2 : (getItem i).2 = pair := by rw [← heq]
        rw [hp1, hp2]; exact hpair
      have hpw_filt :
          (itemsOf h').Pairwise (fun x y => x.1 = y.1 → ¬ x.2.1.Consistent y.2.1) :=
        hpw_tagged.filter _
      have hpig_inj : Set.InjOn (fun i => (getItem i).1) (idx : Set (Fin (Fh h').length)) := by
        intro i hi j hj hpig_eq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hinc := (List.pairwise_iff_getElem.mp hpw_filt) i.val j.val
            (by omega) (by omega) hlt hpig_eq
          have hc := hcons_all i hi j hj
          rw [hgetσ i, hgetσ j] at hc
          exact hinc hc
        · have hinc := (List.pairwise_iff_getElem.mp hpw_filt) j.val i.val
            (by omega) (by omega) hlt hpig_eq.symm
          have hc := hcons_all j hj i hi
          rw [hgetσ j, hgetσ i] at hc
          exact hinc hc
      let S' : Finset (Fin M') := idx.image fun i => (getItem i).1
      have hS'card : S'.card = b := by rw [Finset.card_image_of_injOn hpig_inj, hcard]
      let σmerge := PigeonAssign.mergeFamily idx (fun i => (Fh h').get i)
      have hload : ∀ h : Fin N, (Finset.univ.filter fun p => σmerge p = some h).card ≤ b := by
        intro h
        -- Every `p` with `σmerge p = some h` comes from some `i ∈ idx`, and each `i` maps at most
        -- one pigeon to `h` because `(Fh h').get i` is a partial injection!
        let fib := Finset.univ.filter fun p : Fin M => σmerge p = some h
        have hfib_sub : fib ⊆ idx.biUnion fun i =>
            Finset.univ.filter fun p : Fin M => (Fh h').get i p = some h := by
          intro p hp
          have hm := (Finset.mem_filter.mp hp).2
          obtain ⟨i, hi, hiv⟩ :=
            (PigeonAssign.mergeFamily_eq_some_iff idx _ hcons_all p h).mp hm
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv⟩⟩
        have hle1 : ∀ i ∈ idx,
            (Finset.univ.filter fun p : Fin M => (Fh h').get i p = some h).card ≤ 1 := by
          intro i _
          rw [Finset.card_le_one]
          intro p₁ hp₁ p₂ hp₂
          have hinj : ((Fh h').get i).IsPartialInj := by rw [hgetσ i]; exact (hgetH i).2
          exact hinj p₁ p₂ h (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
        calc fib.card ≤ (idx.biUnion fun i =>
                Finset.univ.filter fun p : Fin M => (Fh h').get i p = some h).card :=
              Finset.card_le_card hfib_sub
          _ ≤ ∑ i ∈ idx, (Finset.univ.filter fun p : Fin M => (Fh h').get i p = some h).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ idx, 1 := Finset.sum_le_sum hle1
          _ = idx.card := by simp
          _ = b := hcard
      have hdeg_merge : σmerge.deg ≤ b * d := by
        calc σmerge.deg ≤ ∑ i ∈ idx, ((Fh h').get i).deg :=
              PigeonAssign.deg_mergeFamily_le idx _ hcons_all
          _ ≤ ∑ _i ∈ idx, d := Finset.sum_le_sum fun i _ => by
              have hmem : (Fh h').get i ∈ Fh h' := List.get_mem _ _
              obtain ⟨item, hitem, heq⟩ := List.mem_map.mp hmem
              have hm : item ∈ taggedLeaves := List.mem_of_mem_filter hitem
              obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp hm
              obtain ⟨pair, hpair, heq2⟩ := List.mem_map.mp hp'
              have hσeq : (Fh h').get i = pair.1 := by rw [← heq, ← heq2]
              rw [hσeq]
              exact (pigeonLeaves_deg_le (red.pigeonTree p') pair hpair).trans (red.depth_pigeon p')
          _ = b * d := by simp [hcard]
      have hcap : σmerge.deg + d ≤ b * N := by
        have h1 : 2 * (b - 1) * d ^ 2 ≤ N := by rw [mul_assoc]; omega
        have h2 : (b + 1) * d ≤ 2 * b * (b - 1) * d ^ 2 := by
          have hd_sq : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
          have hb1 : 1 ≤ b - 1 := by omega
          have hstep1 : b + 1 ≤ 2 * b := by omega
          have hstep2 : 2 * b ≤ 2 * b * (b - 1) := Nat.le_mul_of_pos_right _ hb1
          calc (b + 1) * d ≤ (2 * b) * d := Nat.mul_le_mul_right d hstep1
            _ ≤ (2 * b * (b - 1)) * d := Nat.mul_le_mul_right d hstep2
            _ ≤ (2 * b * (b - 1)) * d ^ 2 := Nat.mul_le_mul_left _ hd_sq
        have h3 : 2 * b * (b - 1) * d ^ 2 ≤ b * N := by
          calc 2 * b * (b - 1) * d ^ 2 = b * (2 * (b - 1) * d ^ 2) := by ring
            _ ≤ b * N := Nat.mul_le_mul_left b h1
        have hbd : σmerge.deg + d ≤ (b + 1) * d := by
          calc σmerge.deg + d ≤ b * d + d := Nat.add_le_add_right hdeg_merge d
            _ = (b + 1) * d := by ring
        exact hbd.trans (h2.trans h3)
      obtain ⟨f, hsat, hnot_col⟩ :=
        exists_extension_not_collision hN hN2 (by omega : 2 ≤ a) hba σmerge hload hcap
          (red.decodeTree S') (red.depth_decode S')
      have hcol_out : IsTCollision a f ((red.decodeTree S').eval (encodeMap f)) := by
        have hres := red.correct (encodeMap f) S' ⟨hS'card, h', fun p' hp' => ?_⟩
        · simpa [pigeonRel_iff, decodeMap_encodeMap] using hres
        · obtain ⟨i, hiIdx, rfl⟩ := Finset.mem_image.mp hp'
          have hsat_i : ((Fh h').get i).Satisfies f :=
            (PigeonAssign.satisfies_mergeFamily_iff idx _ hcons_all f).mp hsat i hiIdx
          rw [hgetσ i] at hsat_i
          have hev := pigeonLeavesAux_eval PigeonAssign.empty (red.pigeonTree (getItem i).1)
            (getItem i).2 (hgetLeaf i) f hsat_i
          dsimp only
          rw [hev, (hgetH i).1]
      exact hnot_col hcol_out
  -- Sum `Fh h'` over all `h' : Fin N'`: equals sum over `taggedLeaves` = `M'`, contradiction!
  have hsum_holes :
      ∑ h' : Fin N', ((Fh h').map (matchingEval M N)).sum ≤ ((b - 1 : ℕ) : ℝ) * (N' : ℝ) := by
    calc ∑ h' : Fin N', ((Fh h').map (matchingEval M N)).sum
        ≤ ∑ _h' : Fin N', ((b - 1 : ℕ) : ℝ) := Finset.sum_le_sum fun h' _ => hFh_bound h'
      _ = (N' : ℝ) * ((b - 1 : ℕ) : ℝ) := by simp
      _ = ((b - 1 : ℕ) : ℝ) * (N' : ℝ) := by ring
  have hsum_part :
      ∑ h' : Fin N', ((Fh h').map (matchingEval M N)).sum =
        (taggedLeaves.map fun item => matchingEval M N item.2.1).sum := by
    suffices hgen : ∀ (L : List (Fin M' × PigeonAssign M N × Fin N')),
        ∑ h' : Fin N',
          (((L.filter fun item => decide (item.2.2 = h' ∧ item.2.1.IsPartialInj)).map
            fun item => item.2.1).map (matchingEval M N)).sum =
        (L.map fun item => matchingEval M N item.2.1).sum from hgen taggedLeaves
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      have hterm : ∀ h' : Fin N',
          ((((a :: L).filter fun item => decide (item.2.2 = h' ∧ item.2.1.IsPartialInj)).map
            fun item => item.2.1).map (matchingEval M N)).sum =
          (if a.2.2 = h' then matchingEval M N a.2.1 else 0) +
          (((L.filter fun item => decide (item.2.2 = h' ∧ item.2.1.IsPartialInj)).map
            fun item => item.2.1).map (matchingEval M N)).sum := by
        intro h'
        by_cases h1 : a.2.2 = h'
        · by_cases h2 : a.2.1.IsPartialInj
          · simp [h1, h2]
          · simp [h1, h2, matchingEval_eq_zero_of_not_isPartialInj M N h2]
        · simp [h1]
      rw [Finset.sum_congr rfl fun h' _ => hterm h', Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq Finset.univ a.2.2]
      simp
  have hsum_pigeons :
      (taggedLeaves.map fun item => matchingEval M N item.2.1).sum = (M' : ℝ) := by
    have hflat : ∀ (ps : List (Fin M')),
        ((ps.flatMap fun p' =>
          (pigeonLeaves (red.pigeonTree p')).map fun pair => (p', pair)).map
            fun item => matchingEval M N item.2.1).sum = (ps.length : ℝ) := by
      intro ps
      induction ps with
      | nil => simp
      | cons p' ps ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map]
        have h1 : (pigeonLeaves (red.pigeonTree p')).map
            ((fun item : Fin M' × PigeonAssign M N × Fin N' => matchingEval M N item.2.1) ∘
              fun pair => (p', pair)) =
            (pigeonLeaves (red.pigeonTree p')).map fun pair => matchingEval M N pair.1 := by
          congr 1
        rw [h1, sum_pigeonLeaves_matchingEval (red.pigeonTree p') ((red.depth_pigeon p').trans hdN)]
        simp [add_comm]
    have h := hflat (List.finRange M')
    simpa [taggedLeaves] using h
  have hM'_lt : ((b - 1 : ℕ) : ℝ) * (N' : ℝ) < (M' : ℝ) := by exact_mod_cast hM'
  linarith

/-- Binary decision-tree reduction version of Theorems `thm:lb` and `thm:general_lb`. -/
theorem no_dtReduction_pigeon_of_lt {a b M N M' N' d : ℕ}
    (hb : 2 ≤ b) (hba : b < a) (hN : 0 < N) (hN' : 0 < N') (hd : 1 ≤ d)
    (hbound : (b - 1) * (d * bitWidth N') ^ 2 ≤ N / 2) (hM' : (b - 1) * N' < M')
    (red : DTReduction (pigeonRel a M N hN) (pigeonRel b M' N' hN'))
    (hred : red.IsDepthBounded d) : False := by
  have hd' : 1 ≤ d * bitWidth N' := Nat.mul_pos hd (one_le_bitWidth N')
  exact (no_holePigeonReduction_pigeon_of_lt hb hba hN hd' hbound hM').false
    (red.toHolePigeonReduction hred)

/-! ### Exponential beats Polynomial & Pecking Order Separations (`cor:pih-sep`, `thm:posep`) -/

/-- Any polynomial `A * n ^ k + A` is eventually dominated by `2 ^ n / 2`. -/
theorem exists_poly_le_two_pow_div_two (A k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, A * n ^ k + A ≤ 2 ^ n / 2 := by
  -- Prove by induction on `k` that for every `B`, eventually `B * n ^ k ≤ 2 ^ n`.
  suffices hgen : ∀ (k B : ℕ), ∃ n₀ : ℕ, ∀ n ≥ n₀, B * n ^ k ≤ 2 ^ n by
    obtain ⟨n₀, hn₀⟩ := hgen k (4 * A + 2)
    refine ⟨max n₀ 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hpow : 1 ≤ n ^ k := one_le_pow₀ hn1
    have hbig := hn₀ n (le_trans (le_max_left _ _) hn)
    have : 2 * (A * n ^ k + A) + 1 ≤ (4 * A + 2) * n ^ k := by nlinarith
    omega
  intro k
  induction k with
  | zero =>
    intro B
    refine ⟨B, fun n hn => ?_⟩
    simpa using hn.trans (Nat.lt_two_pow_self.le)
  | succ k ih =>
    intro B
    -- Split `2 ^ n = 2 ^ (n / 2) * 2 ^ (n - n / 2)`! Wait: even simpler, `n ≤ 2 ^ (n / 2)` for `n ≥
    -- 4`,
    -- OR use `n + 1 ≤ 2 ^ (k + 1)`? Easiest: prove `∀ c, ∃ m, ∀ n ≥ m, (n + 1) ^ (k + 1) ≤ 2 * n ^
    -- (k + 1)`
    -- and step by induction on `n`!
    -- Wait: `(n + 1) ^ (k + 1) ≤ 2 * n ^ (k + 1)` whenever `n ≥ 2 * (k + 1)`!
    -- Check: by Bernoulli / binomial, even simpler: for `n ≥ 2 ^ (k + 1)`, `(2 * m) ^ (k + 1) =
    -- 2^(k+1) * m^(k+1)`,
    -- so prove `2 * (n + 1) ^ (k + 1) ≤ ...` NO: prove `∀ n ≥ m₀, (n + 1) ^ (k + 1) ≤ 2 * n ^ (k +
    -- 1)`
    -- by `n ≥ 2 ^ (k + 1)`? Wait: if `n ≥ 2 * (k + 1)`, `(n + 1) / n = 1 + 1/n`, `(1 + 1/n)^(k+1) ≤
    -- e^{1/2} < 2`!
    -- Even easier in `ℕ` with ZERO `Real`: induction on `k` using `n = 2 * q + r`:
    -- If `n ≥ 2 * m₀`, then `q = n / 2 ≥ m₀`, `n ≤ 3 * q`, so `B * n ^ (k + 1) ≤ (B * 3^(k+1)) *
    -- q^k * q`
    -- and `2 ^ n ≥ 2 ^ q * 2 ^ q`! Apply `ih (B * 3 ^ (k + 1))` to `2 ^ q` AND `q ≤ 2 ^ q` to the
    -- other `2 ^ q`!!
    obtain ⟨m₀, hm₀⟩ := ih (B * 3 ^ (k + 1))
    refine ⟨2 * max m₀ 1, fun n hn => ?_⟩
    let q := n / 2
    have hq_ge : m₀ ≤ q := by omega
    have hq1 : 1 ≤ q := by omega
    have hn_le : n ≤ 3 * q := by omega
    have h2q_le : 2 * q ≤ n := by omega
    have hpow_n : n ^ (k + 1) ≤ 3 ^ (k + 1) * q ^ (k + 1) := by
      calc n ^ (k + 1) ≤ (3 * q) ^ (k + 1) := Nat.pow_le_pow_left hn_le _
        _ = 3 ^ (k + 1) * q ^ (k + 1) := Nat.mul_pow 3 q (k + 1)
    have hih_q : (B * 3 ^ (k + 1)) * q ^ k ≤ 2 ^ q := hm₀ q hq_ge
    have hq_exp : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
    calc B * n ^ (k + 1)
        ≤ B * (3 ^ (k + 1) * q ^ (k + 1)) := Nat.mul_le_mul_left B hpow_n
      _ = ((B * 3 ^ (k + 1)) * q ^ k) * q := by rw [pow_succ]; ring
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hih_q hq_exp
      _ = 2 ^ (q + q) := (pow_add 2 q q).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Theorem `thm:general_lb`** (functional form): if `a, b : ℕ → ℕ` are polynomially bounded
with `2 ≤ a n`, `2 ≤ b n`, `Monotone a`, `Monotone b`, and `tightPigeonFamily a ha` has a
`PolyLogRed` reduction to `tightPigeonFamily b hb`, then there exist `C d : ℕ` such that
`∀ n, a n ≤ b (C * n ^ d + C)`. -/
theorem exists_poly_dom_of_polyLogRed_tightPigeon {a b : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (hb : ∀ n, 2 ≤ b n)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha_poly : ∃ Ca ca : ℕ, ∀ n, a n ≤ Ca * n ^ ca + Ca)
    (hb_poly : ∃ Cb cb : ℕ, ∀ n, b n ≤ Cb * n ^ cb + Cb)
    (hred : PolyLogRed (tightPigeonFamily a ha) (tightPigeonFamily b hb)) :
    ∃ C d : ℕ, ∀ n, a n ≤ b (C * n ^ d + C) := by
  obtain ⟨K, c, hKc⟩ := hred
  obtain ⟨Ca, ca, hap⟩ := ha_poly
  obtain ⟨Cb, cb, hbp⟩ := hb_poly
  obtain ⟨P₀, p₀, hP₀⟩ := poly_comp_bound (Ca + 6) (ca + 1) K c
  let P₁ : ℕ := P₀ * 2 ^ p₀ + P₀ + 1
  have hmd_bound : ∀ n,
      K * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ c + K ≤ P₁ * n ^ p₀ + P₁ := by
    intro n
    have hL := logSize_tightPigeon_le hap n
    have hL2 : logSize ((tightPigeonFamily a ha).inputLen n) ≤
        (Ca + 6) * (n + 1) ^ (ca + 1) + (Ca + 6) := by
      rw [tightPigeonFamily_inputLen]
      have hmul : (Ca + 2) * (n + 1) ^ (ca + 1) ≤ (Ca + 6) * (n + 1) ^ (ca + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hcomp := (hP₀ (n + 1) (Nat.succ_pos n)).1
    have h1 : K * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ c + K ≤
        K * ((Ca + 6) * (n + 1) ^ (ca + 1) + (Ca + 6)) ^ c + K := by
      have := Nat.pow_le_pow_left hL2 c; nlinarith
    have h2 : (n + 1) ^ p₀ ≤ 2 ^ p₀ * n ^ p₀ + 2 ^ p₀ := by
      by_cases hn : n = 0
      · subst hn; have := Nat.one_le_two_pow (n := p₀); simp; omega
      · have hn2 : n + 1 ≤ 2 * n := by omega
        have hpow := Nat.pow_le_pow_left hn2 p₀
        rw [Nat.mul_pow] at hpow
        exact hpow.trans (Nat.le_add_right _ _)
    calc K * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ c + K
        ≤ K * ((Ca + 6) * (n + 1) ^ (ca + 1) + (Ca + 6)) ^ c + K := h1
      _ ≤ P₀ * (n + 1) ^ p₀ + P₀ := hcomp
      _ ≤ P₀ * (2 ^ p₀ * n ^ p₀ + 2 ^ p₀) + P₀ := by nlinarith
      _ = (P₀ * 2 ^ p₀) * n ^ p₀ + (P₀ * 2 ^ p₀ + P₀) := by ring
      _ ≤ P₁ * n ^ p₀ + P₁ := by
          have hP1 : P₀ * 2 ^ p₀ ≤ P₁ := by dsimp [P₁]; omega
          have hP2 : P₀ * 2 ^ p₀ + P₀ ≤ P₁ := by dsimp [P₁]; omega
          exact Nat.add_le_add (Nat.mul_le_mul_right _ hP1) hP2
  -- Bound `(b (m n) - 1) * (d_bin * bitWidth (2^(m n)))^2` by a polynomial `Q * n^q + Q`.
  obtain ⟨Q₀, q₀, hQ₀⟩ := poly_comp_bound P₁ p₀ Cb cb
  let Q : ℕ := (2 * Q₀ + 1) * (2 * P₁ + 2) ^ 4 + (2 * Q₀ + 1)
  let q : ℕ := q₀ + 4 * p₀
  have hQ_bound : ∀ n, 1 ≤ n →
      ∀ m d_bin : ℕ, m ≤ P₁ * n ^ p₀ + P₁ → d_bin ≤ P₁ * n ^ p₀ + P₁ →
      (b m - 1) * (max 1 d_bin * bitWidth (2 ^ m)) ^ 2 ≤ Q * n ^ q + Q := by
    intro n hn m d_bin hm hd_bin
    have hn_pow_p0 : 1 ≤ n ^ p₀ := one_le_pow₀ hn
    have hP_le : P₁ * n ^ p₀ + P₁ ≤ 2 * P₁ * n ^ p₀ := by nlinarith
    have hbm : b m ≤ Q₀ * n ^ q₀ + Q₀ := by
      have h1 : b m ≤ Cb * m ^ cb + Cb := hbp m
      have h2 : Cb * m ^ cb + Cb ≤ Cb * (P₁ * n ^ p₀ + P₁) ^ cb + Cb := by
        have := Nat.pow_le_pow_left hm cb; nlinarith
      exact h1.trans (h2.trans (hQ₀ n hn).1)
    have hbm2 : b m - 1 ≤ (2 * Q₀ + 1) * n ^ q₀ := by
      have hpow_q : 1 ≤ n ^ q₀ := one_le_pow₀ hn
      calc b m - 1 ≤ b m := Nat.sub_le _ _
        _ ≤ Q₀ * n ^ q₀ + Q₀ := hbm
        _ ≤ Q₀ * n ^ q₀ + Q₀ * n ^ q₀ := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hpow_q) _
        _ = (2 * Q₀) * n ^ q₀ := by ring
        _ ≤ (2 * Q₀ + 1) * n ^ q₀ := Nat.mul_le_mul_right _ (by omega)
    have hbw : bitWidth (2 ^ m) ≤ (2 * P₁ + 1) * n ^ p₀ := by
      rw [bitWidth_two_pow]
      have h1 : 1 ≤ (2 * P₁ + 1) * n ^ p₀ := by nlinarith
      have h2 : m ≤ (2 * P₁ + 1) * n ^ p₀ :=
        (hm.trans hP_le).trans (Nat.mul_le_mul_right _ (by omega))
      exact max_le h1 h2
    have hd_max : max 1 d_bin ≤ (2 * P₁ + 1) * n ^ p₀ := by
      have h1 : 1 ≤ (2 * P₁ + 1) * n ^ p₀ := by nlinarith
      have h2 : d_bin ≤ (2 * P₁ + 1) * n ^ p₀ :=
        (hd_bin.trans hP_le).trans (Nat.mul_le_mul_right _ (by omega))
      exact max_le h1 h2
    have hprod : max 1 d_bin * bitWidth (2 ^ m) ≤ (2 * P₁ + 1) ^ 2 * n ^ (2 * p₀) := by
      calc max 1 d_bin * bitWidth (2 ^ m)
          ≤ ((2 * P₁ + 1) * n ^ p₀) * ((2 * P₁ + 1) * n ^ p₀) := Nat.mul_le_mul hd_max hbw
        _ = (2 * P₁ + 1) ^ 2 * (n ^ p₀ * n ^ p₀) := by ring
        _ = (2 * P₁ + 1) ^ 2 * n ^ (2 * p₀) := by rw [← pow_add, show p₀ + p₀ = 2 * p₀ by ring]
    have hsq : (max 1 d_bin * bitWidth (2 ^ m)) ^ 2 ≤ (2 * P₁ + 1) ^ 4 * n ^ (4 * p₀) := by
      calc (max 1 d_bin * bitWidth (2 ^ m)) ^ 2
          ≤ ((2 * P₁ + 1) ^ 2 * n ^ (2 * p₀)) ^ 2 := Nat.pow_le_pow_left hprod 2
        _ = (2 * P₁ + 1) ^ 4 * n ^ (4 * p₀) := by
            rw [Nat.mul_pow, ← pow_mul, ← pow_mul]
            ring
    have hle_Q : (2 * Q₀ + 1) * (2 * P₁ + 1) ^ 4 ≤ Q := by
      dsimp only [Q]
      have : (2 * P₁ + 1) ^ 4 ≤ (2 * P₁ + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      nlinarith
    calc (b m - 1) * (max 1 d_bin * bitWidth (2 ^ m)) ^ 2
        ≤ ((2 * Q₀ + 1) * n ^ q₀) * ((2 * P₁ + 1) ^ 4 * n ^ (4 * p₀)) := Nat.mul_le_mul hbm2 hsq
      _ = ((2 * Q₀ + 1) * (2 * P₁ + 1) ^ 4) * (n ^ q₀ * n ^ (4 * p₀)) := by ring
      _ = ((2 * Q₀ + 1) * (2 * P₁ + 1) ^ 4) * n ^ q := by rw [← pow_add]
      _ ≤ Q * n ^ q := Nat.mul_le_mul_right _ hle_Q
      _ ≤ Q * n ^ q + Q := Nat.le_add_right _ _
  obtain ⟨n₀, hn₀⟩ := exists_poly_le_two_pow_div_two Q q
  let N₀ := max n₀ 1
  -- For all `n ≥ N₀`, `a n ≤ b (P₁ * n ^ p₀ + P₁)`.
  have hlarge : ∀ n ≥ N₀, a n ≤ b (P₁ * n ^ p₀ + P₁) := by
    intro n hn
    obtain ⟨m, hmlen, red, hred⟩ := hKc n
    have hm_le : m ≤ P₁ * n ^ p₀ + P₁ :=
      (le_logSize_tightPigeon hb m).trans (hmlen.trans (hmd_bound n))
    let d_bin := K * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ c + K
    have hd_le : d_bin ≤ P₁ * n ^ p₀ + P₁ := hmd_bound n
    have hred' : red.IsDepthBounded (max 1 d_bin) :=
      ⟨fun j => (hred.1 j).trans (le_max_right 1 d_bin),
       fun o => (hred.2 o).trans (le_max_right 1 d_bin)⟩
    have hbound : (b m - 1) * (max 1 d_bin * bitWidth (2 ^ m)) ^ 2 ≤ 2 ^ n / 2 :=
      (hQ_bound n (le_trans (le_max_right _ _) hn) m d_bin hm_le hd_le).trans
        (hn₀ n (le_trans (le_max_left _ _) hn))
    have hab_m : a n ≤ b m := by
      by_contra hgt
      push Not at hgt
      exact no_dtReduction_pigeon_of_lt (hb m) hgt (Nat.two_pow_pos n) (Nat.two_pow_pos m)
        (le_max_left 1 d_bin) hbound (Nat.lt_succ_self _) red hred'
    exact hab_m.trans (hb_mono hm_le)
  -- Extend from `n ≥ N₀` to all `n : ℕ` using monotonicity of `a` and `b`.
  let C' : ℕ := P₁ * N₀ ^ p₀ + P₁
  refine ⟨C', p₀, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · have hP1_le : P₁ ≤ C' := by dsimp [C']; omega
    have harg : P₁ * n ^ p₀ + P₁ ≤ C' * n ^ p₀ + C' :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hP1_le) hP1_le
    exact (hlarge n hn).trans (hb_mono harg)
  · have hleN0 : n ≤ N₀ := by omega
    calc a n ≤ a N₀ := ha_mono hleN0
      _ ≤ b C' := hlarge N₀ le_rfl
      _ ≤ b (C' * n ^ p₀ + C') := hb_mono (Nat.le_add_left C' _)

/-- **Corollary `cor:pih-sep`** (`main.tex:1155`): for every `t ≥ 2`, `(t+1)-Pigeon` does not
`PolyLogRed`-reduce to `t-Pigeon`, so `t-PPP^{dt} ⊊ (t+1)-PPP^{dt}`. -/
theorem not_polyLogRed_tightPigeon_succ (t : ℕ) (ht : 2 ≤ t) :
    ¬ PolyLogRed
        (tightPigeonFamily (fun _ => t + 1) (fun _ => by omega))
        (tightPigeonFamily (fun _ => t) (fun _ => ht)) := by
  intro hred
  obtain ⟨C, d, hCd⟩ := exists_poly_dom_of_polyLogRed_tightPigeon
    (fun _ => by omega) (fun _ => ht) monotone_const monotone_const
    ⟨t + 1, 0, fun _ => by simp⟩ ⟨t, 0, fun _ => by simp⟩ hred
  have := hCd 0
  omega

/-- Strict inclusion `t-PPP^{dt} ⊊ (t+1)-PPP^{dt}` for all `t ≥ 2` (Corollary `cor:pih-sep`). -/
theorem tPPPdt_ssubset_succ (t : ℕ) (ht : 2 ≤ t) :
    tPPPdt (fun _ => t) (fun _ => ht) ⊂ tPPPdt (fun _ => t + 1) (fun _ => by omega) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨tPPPdt_subset_succ t ht, fun heq => ?_⟩
  have hmem : tightPigeonFamily (fun _ => t + 1) (fun _ => by omega) ∈
      tPPPdt (fun _ => t + 1) (fun _ => by omega) :=
    polyLogRed_refl _
  rw [← heq] at hmem
  exact not_polyLogRed_tightPigeon_succ t ht hmem

/-- **Theorem `thm:posep`** (`main.tex:1167`): for monotone, polynomially bounded parameter
functions `a, b : ℕ → ℕ` with `a n, b n ≥ 2`, `a-PPP^{dt} = b-PPP^{dt}` if and only if `a` and `b`
are polynomially close. -/
theorem tPPPdt_eq_iff_polynomiallyClose {a b : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (hb : ∀ n, 2 ≤ b n)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (ha_poly : ∃ Ca ca : ℕ, ∀ n, a n ≤ Ca * n ^ ca + Ca)
    (hb_poly : ∃ Cb cb : ℕ, ∀ n, b n ≤ Cb * n ^ cb + Cb) :
    tPPPdt a ha = tPPPdt b hb ↔ PolynomiallyClose a b := by
  constructor
  · intro heq
    have hab : PolyLogRed (tightPigeonFamily a ha) (tightPigeonFamily b hb) := by
      have h : tightPigeonFamily a ha ∈ tPPPdt a ha := polyLogRed_refl _
      rwa [heq] at h
    have hba : PolyLogRed (tightPigeonFamily b hb) (tightPigeonFamily a ha) := by
      have h : tightPigeonFamily b hb ∈ tPPPdt b hb := polyLogRed_refl _
      rwa [← heq] at h
    obtain ⟨C₁, d₁, h1⟩ :=
      exists_poly_dom_of_polyLogRed_tightPigeon ha hb ha_mono hb_mono ha_poly hb_poly hab
    obtain ⟨C₂, d₂, h2⟩ :=
      exists_poly_dom_of_polyLogRed_tightPigeon hb ha hb_mono ha_mono hb_poly ha_poly hba
    let C := 2 * max C₁ C₂ + 1
    let d := max d₁ d₂
    refine ⟨C, d, fun n => ⟨?_, ?_⟩⟩
    · have harg : C₂ * n ^ d₂ + C₂ ≤ C * n ^ d + C := by
        by_cases hn : n = 0
        · subst hn
          have h0 : 0 ^ d₂ ≤ 1 := by cases d₂ <;> simp
          have hC : 2 * C₂ ≤ C := by dsimp [C]; omega
          calc C₂ * 0 ^ d₂ + C₂ ≤ C₂ * 1 + C₂ :=
                Nat.add_le_add_right (Nat.mul_le_mul_left C₂ h0) C₂
            _ = 2 * C₂ := by ring
            _ ≤ C := hC
            _ ≤ C * 0 ^ d + C := Nat.le_add_left C _
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          have hp : n ^ d₂ ≤ n ^ d := Nat.pow_le_pow_right hn1 (le_max_right d₁ d₂)
          have hC : C₂ ≤ C := by dsimp [C]; omega
          exact Nat.add_le_add (Nat.mul_le_mul hC hp) hC
      exact (h2 n).trans (ha_mono harg)
    · have harg : C₁ * n ^ d₁ + C₁ ≤ C * n ^ d + C := by
        by_cases hn : n = 0
        · subst hn
          have h0 : 0 ^ d₁ ≤ 1 := by cases d₁ <;> simp
          have hC : 2 * C₁ ≤ C := by dsimp [C]; omega
          calc C₁ * 0 ^ d₁ + C₁ ≤ C₁ * 1 + C₁ :=
                Nat.add_le_add_right (Nat.mul_le_mul_left C₁ h0) C₁
            _ = 2 * C₁ := by ring
            _ ≤ C := hC
            _ ≤ C * 0 ^ d + C := Nat.le_add_left C _
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          have hp : n ^ d₁ ≤ n ^ d := Nat.pow_le_pow_right hn1 (le_max_left d₁ d₂)
          have hC : C₁ ≤ C := by dsimp [C]; omega
          exact Nat.add_le_add (Nat.mul_le_mul hC hp) hC
      exact (h1 n).trans (hb_mono harg)
  · exact tPPPdt_eq_of_polynomiallyClose ha hb ha_mono hb_mono ha_poly hb_poly

end Papers.arxiv_2401_12604
