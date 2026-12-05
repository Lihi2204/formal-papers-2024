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

public import Papers.arxiv_2401_12604.Pseudoexpectation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision-Tree Bound for `t`-Inconsistent Conjunction Families

This module proves Lemma `lem:decision-tree-bound` (`main.tex:1058`) from
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604, Section 4):
any list `F` of degree-`≤ d` conjunctions with no `t` mutually consistent conjunctions satisfies
`∑_{C ∈ F} E[C] ≤ t - 1` under every degree-`D` pseudoexpectation `E` with
`D ≥ (t - 1) * d ^ 2`.

## Main results

* `sum_evalConj_le_of_tInconsistent`: Lemma `lem:decision-tree-bound` (`main.tex:1058`).
* `isCollisionFree_of_tInconsistent`: immediate criterion for `(d, t, t - 1)`-collision-freedom
  when every `t`-consistent subset of a `(d, t)`-witnessing family is ruled out.
-/

public section

namespace Papers.arxiv_2401_12604

section DecisionTreeBound

variable {ι : Type*}

/-- Exact arithmetic budget for the recursive decision-tree construction in Lemma
`lem:decision-tree-bound`: at round `k` (`1 ≤ k ≤ d`) with `(t - 1) * (d*(d+1)/2 - k*(k+1)/2)`
previously queried variables and up to `(t - 1) * k` newly queried variables, the intermediate
merged degree is bounded by `(t - 1) * d * (d + 1) / 2 ≤ (t - 1) * d ^ 2`. -/
private theorem round_budget_le (t d k : ℕ) (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) + (t - 1) * k + k - 1 ≤ (t - 1) * d ^ 2 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk1
  have h1 : (1 + k') * (1 + k' + 1) ≤ d * (d + 1) :=
    Nat.mul_le_mul hkd (Nat.add_le_add_right hkd 1)
  have h2 : (1 + k') * (1 + k' + 1) / 2 ≤ d * (d + 1) / 2 := Nat.div_le_div_right h1
  have h2d : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have h2k : 2 * ((1 + k') * (1 + k' + 1) / 2) = (1 + k') * (1 + k' + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (1 + k')).two_dvd
  have hsq : d * (d + 1) ≤ 2 * d ^ 2 := by
    have hd1 : 1 ≤ d := by omega
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd1
    nlinarith
  have hgk : 2 * ((2 + t' - 1) * (1 + k') + (1 + k') - 1) ≤
      (2 + t' - 1) * ((1 + k') * (1 + k' + 1)) := by
    have hge1 : 1 ≤ (1 + t') * (1 + k') + (1 + k') := by nlinarith
    have hmul : 2 * ((1 + t') * (1 + k') + (1 + k') - 1) =
        2 * (1 + t') * (1 + k') + 2 * (1 + k') - 2 := by
      have h1' : 2 * ((1 + t') * (1 + k') + (1 + k') - 1) =
          2 * ((1 + t') * (1 + k') + (1 + k')) - 2 := by omega
      have h2' : 2 * ((1 + t') * (1 + k') + (1 + k')) =
          2 * (1 + t') * (1 + k') + 2 * (1 + k') := by ring
      omega
    have hcore : 2 * (1 + t') * (1 + k') + 2 * (1 + k') ≤
        (1 + t') * ((1 + k') * (1 + k' + 1)) + 2 := by
      have hk_sq : k' ≤ k' * k' := Nat.le_mul_self k'
      nlinarith
    have hsimp : 2 + t' - 1 = 1 + t' := by omega
    rw [hsimp, hmul]
    omega
  have hstep : 2 * ((2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
      (2 + t' - 1) * (1 + k') + (1 + k') - 1) ≤ (2 + t' - 1) * (d * (d + 1)) := by
    have hge : 1 ≤ (2 + t' - 1) * (1 + k') + (1 + k') := by omega
    have hlhs : 2 * ((2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
        (2 + t' - 1) * (1 + k') + (1 + k') - 1) =
        (2 + t' - 1) * (2 * (d * (d + 1) / 2) - 2 * ((1 + k') * (1 + k' + 1) / 2)) +
        2 * ((2 + t' - 1) * (1 + k') + (1 + k') - 1) := by
      have : (2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
          (2 + t' - 1) * (1 + k') + (1 + k') - 1 =
          (2 + t' - 1) * (d * (d + 1) / 2 - (1 + k') * (1 + k' + 1) / 2) +
          ((2 + t' - 1) * (1 + k') + (1 + k') - 1) := by omega
      rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 + t' - 1), Nat.mul_assoc,
        Nat.mul_sub]
    rw [hlhs, h2d, h2k]
    have hsub : (2 + t' - 1) * (d * (d + 1) - (1 + k') * (1 + k' + 1)) +
        (2 + t' - 1) * ((1 + k') * (1 + k' + 1)) = (2 + t' - 1) * (d * (d + 1)) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel h1]
    omega
  have hfinal : (2 + t' - 1) * (d * (d + 1)) ≤ 2 * ((2 + t' - 1) * d ^ 2) := by
    calc (2 + t' - 1) * (d * (d + 1)) ≤ (2 + t' - 1) * (2 * d ^ 2) :=
          Nat.mul_le_mul_left _ hsq
      _ = 2 * ((2 + t' - 1) * d ^ 2) := by ring
  omega

/-- Triangular-number step identity: `(k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1)`. -/
private theorem tri_succ (k : ℕ) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
  have h3 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

/-- Within any finite set `A` of indices into `F`, there exists a maximal pairwise-consistent
subset `M ⊆ A`. -/
private theorem exists_maximal_pairwise_consistent (F : List (Conjunction ι))
    (A : Finset (Fin F.length)) :
    ∃ M ⊆ A,
      (∀ i ∈ M, ∀ j ∈ M, (F.get i).Consistent (F.get j)) ∧
      (∀ j ∈ A, j ∉ M → ∃ i ∈ M, ¬ (F.get i).Consistent (F.get j)) := by
  classical
  let P : Finset (Fin F.length) → Prop :=
    fun M => M ⊆ A ∧ ∀ i ∈ M, ∀ j ∈ M, (F.get i).Consistent (F.get j)
  let cands : Finset (Finset (Fin F.length)) := A.powerset.filter P
  have hne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A),
      Finset.empty_subset A, fun _ h => nomatch h⟩⟩
  obtain ⟨M, hMcands, hMmax⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨_, hMA, hMcons⟩ := Finset.mem_filter.mp hMcands
  refine ⟨M, hMA, hMcons, fun j hjA hjM => ?_⟩
  by_contra hno
  push Not at hno
  let M' := insert j M
  have hM'sub : M' ⊆ A := Finset.insert_subset hjA hMA
  have hM'cons : ∀ a ∈ M', ∀ b ∈ M', (F.get a).Consistent (F.get b) := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haM <;>
    rcases Finset.mem_insert.mp hb with rfl | hbM
    · exact ⟨(F.get _).disj, (F.get _).disj.symm⟩
    · exact ⟨(hno b hbM).2.symm, (hno b hbM).1.symm⟩
    · exact hno a haM
    · exact hMcons a haM b hbM
  have hM'mem : M' ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'sub, hM'sub, hM'cons⟩
  have hle := hMmax M' hM'mem
  rw [Finset.card_insert_of_notMem hjM] at hle
  omega

/-- Expanding a base conjunction `W` over a disjoint variable set `S` preserves any linear upper
bound `∑ i, E[W · F_i] ≤ B * E[W]` that holds at all complete extensions `U'` of `W` on `S`,
provided every `F_i` consistent with `W` has remaining width `≤ k'` outside `W` and `≤ k' - 1`
outside `W ∪ S`. -/
private theorem expand_vars_bound [DecidableEq ι] {D : ℕ}
    (E : PseudoExpectation ι D) (F : List (Conjunction ι)) (B : ℝ)
    (k' : ℕ) (hk' : 1 ≤ k') :
    ∀ (S : Finset ι) (W : Conjunction ι)
      (_hdisj : Disjoint S W.vars)
      (_hdeg : W.deg + S.card + k' - 1 ≤ D)
      (_hwidth : ∀ i : Fin F.length, W.Consistent (F.get i) →
        ((F.get i).vars \ W.vars).card ≤ k')
      (_hshrink : ∀ i : Fin F.length, W.Consistent (F.get i) →
        ((F.get i).vars \ (W.vars ∪ S)).card ≤ k' - 1)
      (_hprodW : ∀ i : Fin F.length, (hc : W.Consistent (F.get i)) →
        (W.merge (F.get i) hc).deg ≤ D)
      (_hW : W.deg ≤ D),
      (∀ (U' : Conjunction ι),
        W.pos ⊆ U'.pos → W.neg ⊆ U'.neg → U'.vars = W.vars ∪ S →
        ∀ (hU' : U'.deg ≤ D)
          (hprodU' : ∀ i : Fin F.length, (hc : U'.Consistent (F.get i)) →
            (U'.merge (F.get i) hc).deg ≤ D),
          ∑ i : Fin F.length, E.evalProd U' (F.get i) (hprodU' i) ≤ B * E.evalConj U' hU') →
      ∑ i : Fin F.length, E.evalProd W (F.get i) (_hprodW i) ≤ B * E.evalConj W _hW := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro W _ _ _ _ hprodW hW hbase
    exact hbase W (Finset.Subset.refl _) (Finset.Subset.refl _) (by simp) hW hprodW
  | @insert v S' hvS' ih =>
    intro W hdisj hdeg hwidth hshrink hprodW hW hbase
    have hvW : v ∉ W.vars := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v S')
    have hdisj' : Disjoint S' W.vars :=
      Finset.disjoint_of_subset_left (Finset.subset_insert v S') hdisj
    let W₀ : Conjunction ι := W.extend v false hvW
    let W₁ : Conjunction ι := W.extend v true hvW
    have hvars0 : W₀.vars = insert v W.vars := Conjunction.vars_extend W v false hvW
    have hvars1 : W₁.vars = insert v W.vars := Conjunction.vars_extend W v true hvW
    have hdisj0 : Disjoint S' W₀.vars := by
      rw [hvars0, Finset.disjoint_insert_right]
      exact ⟨hvS', hdisj'⟩
    have hdisj1 : Disjoint S' W₁.vars := by
      rw [hvars1, Finset.disjoint_insert_right]
      exact ⟨hvS', hdisj'⟩
    have hunion0 : W₀.vars ∪ S' = W.vars ∪ insert v S' := by
      rw [hvars0]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hunion1 : W₁.vars ∪ S' = W.vars ∪ insert v S' := by
      rw [hvars1]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hdeg0 : W₀.deg + S'.card + k' - 1 ≤ D := by
      rw [Conjunction.deg_extend]
      rw [Finset.card_insert_of_notMem hvS'] at hdeg
      omega
    have hdeg1 : W₁.deg + S'.card + k' - 1 ≤ D := by
      rw [Conjunction.deg_extend]
      rw [Finset.card_insert_of_notMem hvS'] at hdeg
      omega
    have hcons_of_0 : ∀ i : Fin F.length, W₀.Consistent (F.get i) → W.Consistent (F.get i) := by
      intro i hc
      exact ⟨hc.1, Finset.disjoint_of_subset_left
        (by simp [W₀, Conjunction.neg_extend_false]) hc.2⟩
    have hcons_of_1 : ∀ i : Fin F.length, W₁.Consistent (F.get i) → W.Consistent (F.get i) := by
      intro i hc
      exact ⟨Finset.disjoint_of_subset_left
        (by simp [W₁, Conjunction.pos_extend_true]) hc.1, hc.2⟩
    have hwidth0 : ∀ i : Fin F.length, W₀.Consistent (F.get i) →
        ((F.get i).vars \ W₀.vars).card ≤ k' := by
      intro i hc
      have hsub : (F.get i).vars \ W₀.vars ⊆ (F.get i).vars \ W.vars := by
        rw [hvars0]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert v W.vars)
      exact (Finset.card_le_card hsub).trans (hwidth i (hcons_of_0 i hc))
    have hwidth1 : ∀ i : Fin F.length, W₁.Consistent (F.get i) →
        ((F.get i).vars \ W₁.vars).card ≤ k' := by
      intro i hc
      have hsub : (F.get i).vars \ W₁.vars ⊆ (F.get i).vars \ W.vars := by
        rw [hvars1]
        exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert v W.vars)
      exact (Finset.card_le_card hsub).trans (hwidth i (hcons_of_1 i hc))
    have hshrink0 : ∀ i : Fin F.length, W₀.Consistent (F.get i) →
        ((F.get i).vars \ (W₀.vars ∪ S')).card ≤ k' - 1 := by
      intro i hc; rw [hunion0]; exact hshrink i (hcons_of_0 i hc)
    have hshrink1 : ∀ i : Fin F.length, W₁.Consistent (F.get i) →
        ((F.get i).vars \ (W₁.vars ∪ S')).card ≤ k' - 1 := by
      intro i hc; rw [hunion1]; exact hshrink i (hcons_of_1 i hc)
    have hmerge_deg : ∀ (Wb : Conjunction ι) (hWb_deg : Wb.deg = W.deg + 1)
        (hWb_vars : Wb.vars = insert v W.vars)
        (hWb_w : ∀ i, Wb.Consistent (F.get i) → ((F.get i).vars \ Wb.vars).card ≤ k')
        (hWb_s : ∀ i, Wb.Consistent (F.get i) → ((F.get i).vars \ (Wb.vars ∪ S')).card ≤ k' - 1),
        ∀ i : Fin F.length, (hc : Wb.Consistent (F.get i)) →
          (Wb.merge (F.get i) hc).deg ≤ D := by
      intro Wb hWb_deg hWb_vars hWb_w hWb_s i hc
      have hvars_merge : (Wb.merge (F.get i) hc).vars = Wb.vars ∪ (F.get i).vars := by
        ext x
        simp only [Conjunction.mem_vars_iff, Conjunction.pos_merge, Conjunction.neg_merge,
          Finset.mem_union]
        tauto
      rw [← Conjunction.card_vars, hvars_merge, ← Finset.union_sdiff_self_eq_union,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff, Conjunction.card_vars, hWb_deg]
      rw [Finset.card_insert_of_notMem hvS'] at hdeg
      by_cases hS' : S' = ∅
      · subst hS'
        have hs := hWb_s i hc
        simp only [Finset.union_empty] at hs
        simp only [Finset.card_empty] at hdeg
        omega
      · have hpos : 1 ≤ S'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS')
        have hw := hWb_w i hc
        omega
    have hprod0 := hmerge_deg W₀ (Conjunction.deg_extend W v false hvW) hvars0 hwidth0 hshrink0
    have hprod1 := hmerge_deg W₁ (Conjunction.deg_extend W v true hvW) hvars1 hwidth1 hshrink1
    have hW0 : W₀.deg ≤ D := by
      rw [Conjunction.deg_extend]
      rw [Finset.card_insert_of_notMem hvS'] at hdeg
      omega
    have hW1 : W₁.deg ≤ D := by
      rw [Conjunction.deg_extend]
      rw [Finset.card_insert_of_notMem hvS'] at hdeg
      omega
    have hbase0 : ∀ (U' : Conjunction ι),
        W₀.pos ⊆ U'.pos → W₀.neg ⊆ U'.neg → U'.vars = W₀.vars ∪ S' →
        ∀ (hU' : U'.deg ≤ D)
          (hprodU' : ∀ i : Fin F.length, (hc : U'.Consistent (F.get i)) →
            (U'.merge (F.get i) hc).deg ≤ D),
          ∑ i : Fin F.length, E.evalProd U' (F.get i) (hprodU' i) ≤ B * E.evalConj U' hU' := by
      intro U' hp hn hv hU' hprodU'
      exact hbase U' hp (Finset.Subset.trans (by simp [W₀, Conjunction.neg_extend_false]) hn)
        (by rw [hv, hunion0]) hU' hprodU'
    have hbase1 : ∀ (U' : Conjunction ι),
        W₁.pos ⊆ U'.pos → W₁.neg ⊆ U'.neg → U'.vars = W₁.vars ∪ S' →
        ∀ (hU' : U'.deg ≤ D)
          (hprodU' : ∀ i : Fin F.length, (hc : U'.Consistent (F.get i)) →
            (U'.merge (F.get i) hc).deg ≤ D),
          ∑ i : Fin F.length, E.evalProd U' (F.get i) (hprodU' i) ≤ B * E.evalConj U' hU' := by
      intro U' hp hn hv hU' hprodU'
      exact hbase U' (Finset.Subset.trans (by simp [W₁, Conjunction.pos_extend_true]) hp) hn
        (by rw [hv, hunion1]) hU' hprodU'
    have hbound0 := ih W₀ hdisj0 hdeg0 hwidth0 hshrink0 hprod0 hW0 hbase0
    have hbound1 := ih W₁ hdisj1 hdeg1 hwidth1 hshrink1 hprod1 hW1 hbase1
    have hsplit : ∀ i : Fin F.length,
        E.evalProd W (F.get i) (hprodW i) =
          E.evalProd W₀ (F.get i) (hprod0 i) + E.evalProd W₁ (F.get i) (hprod1 i) := by
      intro i
      exact (E.evalProd_extend_add W (F.get i) v hvW (hprod0 i) (hprod1 i) (hprodW i)).symm
    have hW_add : E.evalConj W₀ hW0 + E.evalConj W₁ hW1 = E.evalConj W hW :=
      E.evalConj_extend_add W v hvW (by
        rw [Finset.card_insert_of_notMem hvS'] at hdeg
        omega)
    calc ∑ i : Fin F.length, E.evalProd W (F.get i) (hprodW i)
        = ∑ i : Fin F.length,
            (E.evalProd W₀ (F.get i) (hprod0 i) + E.evalProd W₁ (F.get i) (hprod1 i)) :=
          Finset.sum_congr rfl fun i _ => hsplit i
      _ = (∑ i : Fin F.length, E.evalProd W₀ (F.get i) (hprod0 i)) +
            (∑ i : Fin F.length, E.evalProd W₁ (F.get i) (hprod1 i)) :=
          Finset.sum_add_distrib
      _ ≤ B * E.evalConj W₀ hW0 + B * E.evalConj W₁ hW1 := add_le_add hbound0 hbound1
      _ = B * (E.evalConj W₀ hW0 + E.evalConj W₁ hW1) := by ring
      _ = B * E.evalConj W hW := by rw [hW_add]

/-- **Lemma `lem:decision-tree-bound`** (`main.tex:1058`): if `F` is a list of conjunctions of
degree at most `d` such that no `t` entries of `F` are pairwise consistent, then for every
degree-`D` pseudoexpectation `E` with `D ≥ (t - 1) * d ^ 2`, `∑_{C ∈ F} E[C] ≤ t - 1`. -/
theorem sum_evalConj_le_of_tInconsistent {D : ℕ}
    (E : PseudoExpectation ι D) {d t : ℕ} (ht : 1 ≤ t) (hD : (t - 1) * d ^ 2 ≤ D)
    (F : List (Conjunction ι)) (hF_deg : ∀ C ∈ F, C.deg ≤ d)
    (hF_incons : ∀ (idx : Finset (Fin F.length)), idx.card = t →
      ∃ i ∈ idx, ∃ j ∈ idx, ¬ (F.get i).Consistent (F.get j)) :
    E.evalList F (fun C hC => by
      by_cases ht1 : t = 1
      · subst ht1
        exfalso
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
        obtain ⟨a, ha, b, hb, hinc⟩ := hF_incons {i} (Finset.card_singleton i)
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact hinc ⟨(F.get _).disj, (F.get _).disj.symm⟩
      · have hle : d ≤ (t - 1) * d ^ 2 := by
          have ht2 : 1 ≤ t - 1 := by omega
          calc d = 1 * d := (one_mul d).symm
            _ ≤ (t - 1) * d := Nat.mul_le_mul_right d ht2
            _ ≤ (t - 1) * (d * d) := Nat.mul_le_mul_left _ (Nat.le_mul_self d)
            _ = (t - 1) * d ^ 2 := by ring
        exact (hF_deg C hC).trans (hle.trans hD)) ≤ ((t - 1 : ℕ) : ℝ) := by
  classical
  -- Handle `t = 1` directly: `F` must be empty because every conjunction is self-consistent.
  by_cases ht1 : t = 1
  · subst ht1
    have hF_nil : F = [] := by
      cases F with
      | nil => rfl
      | cons C rest =>
        exfalso
        let idx : Finset (Fin (C :: rest).length) := {⟨0, by simp⟩}
        obtain ⟨a, ha, b, hb, hinc⟩ := hF_incons idx (Finset.card_singleton _)
        simp only [idx, Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact hinc ⟨((C :: rest).get ⟨0, by simp⟩).disj, ((C :: rest).get ⟨0, by simp⟩).disj.symm⟩
    subst hF_nil
    simp [PseudoExpectation.evalList_nil]
  have ht2 : 2 ≤ t := by omega
  -- Main induction on `k` (maximum remaining width outside `U.vars` for active conjunctions).
  have hmain : ∀ k : ℕ, k ≤ d →
      ∀ (U : Conjunction ι),
        U.deg ≤ (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) →
        (∀ i : Fin F.length, U.Consistent (F.get i) → ((F.get i).vars \ U.vars).card ≤ k) →
        ∀ (hU : U.deg ≤ D)
          (hprodU : ∀ i : Fin F.length, (hc : U.Consistent (F.get i)) →
            (U.merge (F.get i) hc).deg ≤ D),
          ∑ i : Fin F.length, E.evalProd U (F.get i) (hprodU i) ≤
            ((t - 1 : ℕ) : ℝ) * E.evalConj U hU := by
    intro k
    induction k with
    | zero =>
      intro _ U _ hwidth hU hprodU
      let A : Finset (Fin F.length) := Finset.univ.filter fun i => U.Consistent (F.get i)
      -- Every `i ∈ A` has `(F.get i).vars ⊆ U.vars`, hence `U.merge (F.get i) = U`.
      have hsub_pos_neg : ∀ i ∈ A, (F.get i).pos ⊆ U.pos ∧ (F.get i).neg ⊆ U.neg := by
        intro i hi
        have hc : U.Consistent (F.get i) := (Finset.mem_filter.mp hi).2
        have hzero : ((F.get i).vars \ U.vars).card = 0 := Nat.eq_zero_of_le_zero (hwidth i hc)
        have hvars_sub : (F.get i).vars ⊆ U.vars :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩
        · have hvU : v ∈ U.vars := hvars_sub (Finset.mem_union_left _ hv)
          rcases Finset.mem_union.mp hvU with hp | hn
          · exact hp
          · exact False.elim (Finset.disjoint_left.mp hc.2 hn hv)
        · have hvU : v ∈ U.vars := hvars_sub (Finset.mem_union_right _ hv)
          rcases Finset.mem_union.mp hvU with hp | hn
          · exact False.elim (Finset.disjoint_left.mp hc.1 hp hv)
          · exact hn
      have hA_card : A.card ≤ t - 1 := by
        by_contra hgt
        push Not at hgt
        have hge : t ≤ A.card := by omega
        obtain ⟨idx, hidx_sub, hidx_card⟩ := Finset.exists_subset_card_eq hge
        obtain ⟨i, hi, j, hj, hinc⟩ := hF_incons idx hidx_card
        have hiA := hsub_pos_neg i (hidx_sub hi)
        have hjA := hsub_pos_neg j (hidx_sub hj)
        exact hinc ⟨Disjoint.mono hiA.1 hjA.2 U.disj,
          Disjoint.mono hiA.2 hjA.1 U.disj.symm⟩
      have hterm : ∀ i : Fin F.length,
          E.evalProd U (F.get i) (hprodU i) = if i ∈ A then E.evalConj U hU else 0 := by
        intro i
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte]
          have hc : U.Consistent (F.get i) := (Finset.mem_filter.mp hi).2
          have hmerge : U.merge (F.get i) hc = U := by
            obtain ⟨hp, hn⟩ := hsub_pos_neg i hi
            ext v
            · simp only [Conjunction.pos_merge, Finset.mem_union]
              exact ⟨fun h => h.elim id (fun hv => hp hv), Or.inl⟩
            · simp only [Conjunction.neg_merge, Finset.mem_union]
              exact ⟨fun h => h.elim id (fun hv => hn hv), Or.inl⟩
          rw [PseudoExpectation.evalProd_of_consistent _ _ _ _ hc]
          exact E.evalConj_congr hmerge _ _
        · simp only [hi, ↓reduceIte]
          have hnc : ¬ U.Consistent (F.get i) := fun hc => hi (Finset.mem_filter.mpr ⟨by simp, hc⟩)
          rw [PseudoExpectation.evalProd_of_not_consistent _ _ _ _ hnc]
      calc ∑ i : Fin F.length, E.evalProd U (F.get i) (hprodU i)
          = ∑ i : Fin F.length, if i ∈ A then E.evalConj U hU else 0 :=
            Finset.sum_congr rfl fun i _ => hterm i
        _ = (A.card : ℝ) * E.evalConj U hU := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t - 1 : ℕ) : ℝ) * E.evalConj U hU :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA_card) (E.evalConj_nonneg U hU)
    | succ k ih =>
      intro hkd U hUdeg hwidth hU hprodU
      let A : Finset (Fin F.length) := Finset.univ.filter fun i => U.Consistent (F.get i)
      obtain ⟨M, hMA, hMcons, hMmax⟩ := exists_maximal_pairwise_consistent F A
      have hMcard : M.card ≤ t - 1 := by
        by_contra hgt
        push Not at hgt
        have hge : t ≤ M.card := by omega
        obtain ⟨idx, hidx_sub, hidx_card⟩ := Finset.exists_subset_card_eq hge
        obtain ⟨i, hi, j, hj, hinc⟩ := hF_incons idx hidx_card
        exact hinc (hMcons i (hidx_sub hi) j (hidx_sub hj))
      let S : Finset ι := M.biUnion fun i => (F.get i).vars \ U.vars
      have hdisj : Disjoint S U.vars := by
        rw [Finset.disjoint_left]
        intro v hv
        obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_sdiff.mp hvi).2
      have hScard : S.card ≤ (t - 1) * (k + 1) := by
        calc S.card ≤ ∑ i ∈ M, ((F.get i).vars \ U.vars).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ M, (k + 1) := Finset.sum_le_sum fun i hi =>
                hwidth i (Finset.mem_filter.mp (hMA hi)).2
          _ = M.card * (k + 1) := by simp
          _ ≤ (t - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hMcard
      have hdeg_step : U.deg + S.card + (k + 1) - 1 ≤ D := by
        have hbud := round_budget_le t d (k + 1) ht2 (by omega) hkd
        have hcomb : U.deg + S.card + (k + 1) - 1 ≤
            (t - 1) * (d * (d + 1) / 2 - (k + 1) * (k + 1 + 1) / 2) +
              (t - 1) * (k + 1) + (k + 1) - 1 := by omega
        exact hcomb.trans (hbud.trans hD)
      have hshrink : ∀ i : Fin F.length, U.Consistent (F.get i) →
          ((F.get i).vars \ (U.vars ∪ S)).card ≤ k := by
        intro i hci
        have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        by_cases hemp : (F.get i).vars \ U.vars = ∅
        · have hsub : (F.get i).vars \ (U.vars ∪ S) ⊆ (F.get i).vars \ U.vars :=
            Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
          rw [hemp, Finset.subset_empty] at hsub
          rw [hsub, Finset.card_empty]
          exact Nat.zero_le k
        · -- Show `((F.get i).vars \ U.vars) ∩ S` is nonempty.
          have hinter : ∃ v, v ∈ (F.get i).vars \ U.vars ∧ v ∈ S := by
            by_cases hiM : i ∈ M
            · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              exact ⟨v, hv, Finset.mem_biUnion.mpr ⟨i, hiM, hv⟩⟩
            · obtain ⟨j, hjM, hinc⟩ := hMmax i hiA hiM
              have hcj : U.Consistent (F.get j) := (Finset.mem_filter.mp (hMA hjM)).2
              -- Since `F.get j` and `F.get i` are inconsistent, some variable `v` has opposite
              -- signs in `F.get j` and `F.get i`; consistency with `U` forces `v ∉ U.vars`.
              rw [Conjunction.consistent_iff] at hinc
              rw [not_and_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at hinc
              rcases hinc with ⟨v, hvjp, hvin⟩ | ⟨v, hvjn, hvip⟩
              · have hvU : v ∉ U.vars := by
                  intro hvU
                  rcases Finset.mem_union.mp hvU with hvUp | hvUn
                  · exact Finset.disjoint_left.mp hci.1 hvUp hvin
                  · exact Finset.disjoint_left.mp hcj.2 hvUn hvjp
                refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvin, hvU⟩,
                  Finset.mem_biUnion.mpr ⟨j, hjM,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvjp, hvU⟩⟩⟩
              · have hvU : v ∉ U.vars := by
                  intro hvU
                  rcases Finset.mem_union.mp hvU with hvUp | hvUn
                  · exact Finset.disjoint_left.mp hcj.1 hvUp hvjn
                  · exact Finset.disjoint_left.mp hci.2 hvUn hvip
                refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvip, hvU⟩,
                  Finset.mem_biUnion.mpr ⟨j, hjM,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvjn, hvU⟩⟩⟩
          obtain ⟨v, hv1, hvS⟩ := hinter
          have hsub : (F.get i).vars \ (U.vars ∪ S) ⊆ ((F.get i).vars \ U.vars).erase v := by
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_union] at hx
            rw [Finset.mem_erase, Finset.mem_sdiff]
            refine ⟨fun hxv => hx.2 (Or.inr (hxv ▸ hvS)), hx.1, fun hxU => hx.2 (Or.inl hxU)⟩
          have hcard_lt : ((F.get i).vars \ (U.vars ∪ S)).card ≤
              ((F.get i).vars \ U.vars).card - 1 := by
            calc ((F.get i).vars \ (U.vars ∪ S)).card
                ≤ (((F.get i).vars \ U.vars).erase v).card := Finset.card_le_card hsub
              _ = ((F.get i).vars \ U.vars).card - 1 := Finset.card_erase_of_mem hv1
          have hw := hwidth i hci
          omega
      refine expand_vars_bound E F ((t - 1 : ℕ) : ℝ) (k + 1) (by omega) S U hdisj hdeg_step
        hwidth (by simpa using hshrink) hprodU hU ?_
      intro U' hpos hneg hvars hU' hprodU'
      have hU'_deg : U'.deg ≤ (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) := by
        rw [← Conjunction.card_vars, hvars, Finset.card_union_of_disjoint hdisj.symm,
          Conjunction.card_vars]
        have htri := tri_succ k
        have hle_tri : (k + 1) * (k + 2) / 2 ≤ d * (d + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hkd (Nat.add_le_add_right hkd 1))
        have hdiff_eq : (d * (d + 1) / 2 - (k + 1) * (k + 2) / 2) + (k + 1) =
            d * (d + 1) / 2 - k * (k + 1) / 2 := by omega
        calc U.deg + S.card
            ≤ (t - 1) * (d * (d + 1) / 2 - (k + 1) * (k + 2) / 2) + (t - 1) * (k + 1) :=
              Nat.add_le_add hUdeg hScard
          _ = (t - 1) * ((d * (d + 1) / 2 - (k + 1) * (k + 2) / 2) + (k + 1)) := by
              rw [← Nat.mul_add]
          _ = (t - 1) * (d * (d + 1) / 2 - k * (k + 1) / 2) := by rw [hdiff_eq]
      have hU'_width : ∀ i : Fin F.length, U'.Consistent (F.get i) →
          ((F.get i).vars \ U'.vars).card ≤ k := by
        intro i hci'
        have hci : U.Consistent (F.get i) :=
          ⟨Finset.disjoint_of_subset_left hpos hci'.1,
           Finset.disjoint_of_subset_left hneg hci'.2⟩
        rw [hvars]
        exact hshrink i hci
      exact ih (by omega) U' hU'_deg hU'_width hU' hprodU'
  -- Instantiate `hmain` at `k = d`, `U = Conjunction.one`.
  have hdeg_le_D : ∀ C ∈ F, C.deg ≤ D := by
    intro C hC
    have hle : d ≤ (t - 1) * d ^ 2 := by
      have ht2' : 1 ≤ t - 1 := by omega
      calc d = 1 * d := (one_mul d).symm
        _ ≤ (t - 1) * d := Nat.mul_le_mul_right d ht2'
        _ ≤ (t - 1) * (d * d) := Nat.mul_le_mul_left _ (Nat.le_mul_self d)
        _ = (t - 1) * d ^ 2 := by ring
    exact (hF_deg C hC).trans (hle.trans hD)
  have hprod1 : ∀ i : Fin F.length, (hc : Conjunction.one.Consistent (F.get i)) →
      (Conjunction.one.merge (F.get i) hc).deg ≤ D := by
    intro i hc
    rw [Conjunction.merge_one_left _ hc]
    exact hdeg_le_D _ (List.get_mem F i)
  have hres := hmain d le_rfl Conjunction.one
    (by simp [Conjunction.deg_one])
    (fun i _ => by
      have : (F.get i).vars \ (Conjunction.one : Conjunction ι).vars = (F.get i).vars := by
        simp [Conjunction.vars_one]
      rw [this, Conjunction.card_vars]
      exact hF_deg _ (List.get_mem F i))
    (by simp [Conjunction.deg_one]) hprod1
  rw [E.evalConj_one, mul_one] at hres
  rw [PseudoExpectation.evalList_eq_sum_fin]
  have hsum_eq : ∑ i : Fin F.length, E.evalConj (F.get i) (hdeg_le_D _ (List.get_mem F i)) =
      ∑ i : Fin F.length, E.evalProd Conjunction.one (F.get i) (hprod1 i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : Conjunction.one.Consistent (F.get i) := Conjunction.consistent_one_left _
    rw [PseudoExpectation.evalProd_of_consistent _ _ _ _ hc]
    exact (E.evalConj_congr (Conjunction.merge_one_left _ hc) _ _).symm
  rw [hsum_eq]
  exact hres

/-- Corollary: if `E` is a degree-`D` pseudoexpectation (`D ≥ (t - 1) * d ^ 2`) for `R` such that
every `t`-consistent merged conjunction `C` of degree `≤ t * d` leaves `R ↾ C` with query
complexity strictly greater than `d`, then `E` is `(d, t, t - 1)`-collision-free for `R`. -/
theorem isCollisionFree_of_queryComplexityGt [DecidableEq ι] {O : Type*} {D : ℕ}
    {R : QueryRel ι O} {d t : ℕ} (ht : 1 ≤ t) (hdD : d ≤ D) (hD : (t - 1) * d ^ 2 ≤ D)
    (E : PseudoExpectation ι D)
    (hhard : ∀ (C : Conjunction ι), C.deg ≤ t * d →
      QueryComplexityGt (restrictRel R C.toPartialAssignment) d) :
    IsCollisionFree R d t ((t - 1 : ℕ) : ℝ) E := by
  refine ⟨hdD, fun F hF _ => ?_⟩
  refine sum_evalConj_le_of_tInconsistent E ht hD F hF.1 fun idx hcard => ?_
  rcases hF.2 idx hcard with hinc | hle
  · exact hinc
  · by_contra hnot
    push Not at hnot
    have hcons : Conjunction.JointlyConsistent (idx.image fun i => F.get i) := by
      intro C₁ hC₁ C₂ hC₂
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hC₂
      exact hnot i hi j hj
    let Cmerge := Conjunction.mergeFinset (idx.image fun i => F.get i) hcons
    have hdeg_merge : Cmerge.deg ≤ t * d := by
      have h1 : Cmerge.deg ≤ ∑ C ∈ idx.image (fun i => F.get i), C.deg := by
        dsimp only [Cmerge]
        rw [Conjunction.deg_eq_add, Conjunction.pos_mergeFinset, Conjunction.neg_mergeFinset]
        calc ((idx.image fun i => F.get i).biUnion Conjunction.pos).card +
              ((idx.image fun i => F.get i).biUnion Conjunction.neg).card
            ≤ (∑ C ∈ idx.image (fun i => F.get i), C.pos.card) +
              (∑ C ∈ idx.image (fun i => F.get i), C.neg.card) :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
          _ = ∑ C ∈ idx.image (fun i => F.get i), (C.pos.card + C.neg.card) :=
              (Finset.sum_add_distrib).symm
      calc Cmerge.deg ≤ ∑ C ∈ idx.image (fun i => F.get i), C.deg := h1
        _ ≤ ∑ _C ∈ idx.image (fun i => F.get i), d :=
            Finset.sum_le_sum fun C hC => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              exact hF.1 _ (List.get_mem F i)
        _ = (idx.image (fun i => F.get i)).card * d := by simp
        _ ≤ idx.card * d := Nat.mul_le_mul_right d Finset.card_image_le
        _ = t * d := by rw [hcard]
    obtain ⟨T, hTdeg, hTsol⟩ := hle hcons
    exact hhard Cmerge hdeg_merge T hTdeg hTsol

end DecisionTreeBound

end Papers.arxiv_2401_12604
