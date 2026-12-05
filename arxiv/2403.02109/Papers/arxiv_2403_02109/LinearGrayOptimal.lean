module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02109.LinearGray

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality of `GRAY_n` on the Linear Topology

This module formalizes the lower bound theorem of Section 4.2 of arXiv:2403.02109
(`main.tex:565-613`): any linear-topology `CX` circuit on `n ≥ 2` wires that never uses the
middle wire `m = ⌊n/2⌋` as a control wire and enumerates all signatures `v ∈ 𝔽₂ⁿ` with
`⟨v, e_m⟩ = 1` on wire `m` requires at least
`(5 · 2ⁿ + (-1)ⁿ - 6 n - 3) / 6 = len(GRAY_n)` `CX` gates.
-/

public section

namespace Papers.arxiv_2403_02109

private theorem wireSignature_mid_coord_of_never_ctrl {n : ℕ} {Q : CXCircuit n} {m : Fin n}
    (hCtrl : ∀ g ∈ Q, g.ctrl ≠ m) (t : ℕ) (k : Fin n) :
    wireSignature Q t k m = if k = m then 1 else 0 := by
  induction t generalizing k with
  | zero =>
    rw [wireSignature_zero, stdBasis_apply]
    by_cases h : k = m
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ t ih =>
    rw [wireSignature_succ]
    by_cases h1 : t < Q.length
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : k = Q[t].targ
      · subst h2
        have hne : Q[t].ctrl ≠ m := hCtrl Q[t] (List.getElem_mem h1)
        simp only [↓reduceIte, Pi.add_apply, ih Q[t].targ, ih Q[t].ctrl, hne, add_zero]
      · simp only [h2, ↓reduceIte, ih k]
    · simp only [h1, ↓reduceDIte, ih k]

/-- Span of wire signatures indexed by a finset `I ⊆ Fin n` at time `t`, intersected with
`T = {v : v m = 1}`. -/
private noncomputable def intervalSpanT {n : ℕ} (Q : CXCircuit n) (m : Fin n)
    (I : Finset (Fin n)) (t : ℕ) : Finset (Fin n → ZMod 2) :=
  @Finset.filter _
    (fun v => v ∈ Submodule.span (ZMod 2) ((I : Set (Fin n)).image (wireSignature Q t)))
    (Classical.decPred _)
    (Finset.univ.filter fun v : Fin n → ZMod 2 => v m = 1)

private theorem card_intervalSpanT {n : ℕ} {Q : CXCircuit n} {m : Fin n}
    (hCtrl : ∀ g ∈ Q, g.ctrl ≠ m) {I : Finset (Fin n)} (hmI : m ∈ I) (t : ℕ) :
    (intervalSpanT Q m I t).card = 2 ^ (I.card - 1) := by
  classical
  let f : (I.erase m → ZMod 2) → (Fin n → ZMod 2) :=
    fun c => wireSignature Q t m + ∑ j : I.erase m, c j • wireSignature Q t j.1
  have hImg : Finset.univ.image f = intervalSpanT Q m I t := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, intervalSpanT, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [f, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          wireSignature_mid_coord_of_never_ctrl hCtrl, ↓reduceIte]
        have hzero : ∑ j : I.erase m, c j * (if j.1 = m then (1 : ZMod 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          simp [(Finset.mem_erase.mp j.2).1]
        rw [hzero, add_zero]
      · apply Submodule.add_mem
        · exact Submodule.subset_span ⟨m, hmI, rfl⟩
        · exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _
              (Submodule.subset_span ⟨j.1, Finset.mem_of_mem_erase j.2, rfl⟩)
    · rintro ⟨hvm, hspan⟩
      have hset : ((I : Set (Fin n)).image (wireSignature Q t)) =
          Set.range (fun j : I => wireSignature Q t j.1) := by
        ext x; simp
      rw [hset, Submodule.mem_span_range_iff_exists_fun] at hspan
      rcases hspan with ⟨d, rfl⟩
      have hdm : d ⟨m, hmI⟩ = 1 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          wireSignature_mid_coord_of_never_ctrl hCtrl] at hvm
        have hterm : ∀ j : I, d j * (if j.1 = m then (1 : ZMod 2) else 0) =
            if j = ⟨m, hmI⟩ then d ⟨m, hmI⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨m, hmI⟩
          · subst hj; simp
          · have hne : j.1 ≠ m := fun h => hj (Subtype.ext h)
            simp [hj, hne]
        simp_rw [hterm] at hvm
        simpa using hvm
      refine ⟨fun j => d ⟨j.1, Finset.mem_of_mem_erase j.2⟩, ?_⟩
      dsimp only [f]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hmI⟩ : I)), hdm, one_smul]
      congr 1
      refine Finset.sum_bij (fun j _ => ⟨j.1, Finset.mem_of_mem_erase j.2⟩) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext (congrArg (fun x : I => x.1) h)
      · intro b hb
        have hne : b.1 ≠ m := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
        exact ⟨⟨b.1, Finset.mem_erase.mpr ⟨hne, b.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro _ _; rfl
  have hInj : Function.Injective f := by
    intro c₁ c₂ hEq
    have hli := Fintype.linearIndependent_iff.mp (wireSignature_linearIndependent Q t)
    let coeff : Fin n → ZMod 2 := fun k =>
      if hk : k ∈ I.erase m then c₁ ⟨k, hk⟩ + c₂ ⟨k, hk⟩ else 0
    have hsum : ∑ k : Fin n, coeff k • wireSignature Q t k = 0 := by
      have hsub : ∑ j : I.erase m, (c₁ j + c₂ j) • wireSignature Q t j.1 = 0 := by
        have hdiff : f c₁ + f c₂ = 0 := by
          rw [hEq]; funext x; exact zmod2_add_self _
        have h1 : f c₁ + f c₂ =
            (wireSignature Q t m + wireSignature Q t m) +
            ∑ j : I.erase m, (c₁ j + c₂ j) • wireSignature Q t j.1 := by
          dsimp only [f]
          simp_rw [add_smul, Finset.sum_add_distrib]
          abel
        rw [h1] at hdiff
        have hm0 : wireSignature Q t m + wireSignature Q t m = 0 := by
          funext x; exact zmod2_add_self _
        rwa [hm0, zero_add] at hdiff
      have hfilt : ∑ k : Fin n, coeff k • wireSignature Q t k =
          ∑ k ∈ I.erase m, coeff k • wireSignature Q t k := by
        rw [← Finset.sum_subset (Finset.subset_univ (I.erase m))]
        intro k _ hnot
        simp only [coeff, hnot, ↓reduceDIte, zero_smul]
      rw [hfilt, ← Finset.sum_coe_sort (I.erase m) (fun k => coeff k • wireSignature Q t k), ← hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [coeff, j.2, ↓reduceDIte]
    funext j
    have hj0 := hli coeff hsum j.1
    simp only [coeff, j.2, ↓reduceDIte] at hj0
    rcases zmod2_eq_zero_or_one (c₁ j) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (c₂ j) with h2 | h2 <;> simp_all
  rw [← hImg, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_erase_of_mem hmI]

private theorem intervalSpanT_step_eq {n : ℕ} {Q : CXCircuit n} {m : Fin n}
    {I : Finset (Fin n)} {t : ℕ} (ht : t < Q.length)
    (hno : Q[t].targ ∉ I ∨ Q[t].ctrl ∈ I) :
    intervalSpanT Q m I (t + 1) = intervalSpanT Q m I t := by
  classical
  have hspanEq : Submodule.span (ZMod 2) ((I : Set (Fin n)).image (wireSignature Q (t + 1))) =
      Submodule.span (ZMod 2) ((I : Set (Fin n)).image (wireSignature Q t)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, hkI, rfl⟩
      rw [wireSignature_succ]
      simp only [ht, ↓reduceDIte]
      by_cases hkt : k = Q[t].targ
      · subst hkt
        simp only [↓reduceIte]
        have hcI : Q[t].ctrl ∈ I := hno.resolve_left (not_not.mpr hkI)
        exact Submodule.add_mem _ (Submodule.subset_span ⟨Q[t].targ, hkI, rfl⟩)
          (Submodule.subset_span ⟨Q[t].ctrl, hcI, rfl⟩)
      · simp only [hkt, ↓reduceIte]
        exact Submodule.subset_span ⟨k, hkI, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, hkI, rfl⟩
      by_cases hkt : k = Q[t].targ
      · subst hkt
        have hcI : Q[t].ctrl ∈ I := hno.resolve_left (not_not.mpr hkI)
        have hstep1 : wireSignature Q (t + 1) Q[t].targ =
            wireSignature Q t Q[t].targ + wireSignature Q t Q[t].ctrl := by
          rw [wireSignature_succ]; simp [ht]
        have hstep2 : wireSignature Q (t + 1) Q[t].ctrl = wireSignature Q t Q[t].ctrl := by
          rw [wireSignature_succ]; simp [ht, Q[t].ne]
        have hrec : wireSignature Q t Q[t].targ =
            wireSignature Q (t + 1) Q[t].targ + wireSignature Q (t + 1) Q[t].ctrl := by
          rw [hstep1, hstep2]; funext x; simp [add_assoc, zmod2_add_self]
        rw [hrec]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨Q[t].targ, hkI, rfl⟩)
          (Submodule.subset_span ⟨Q[t].ctrl, hcI, rfl⟩)
      · have hstep : wireSignature Q (t + 1) k = wireSignature Q t k := by
          rw [wireSignature_succ]; simp [ht, hkt]
        rw [← hstep]
        exact Submodule.subset_span ⟨k, hkI, rfl⟩
  ext v
  simp only [intervalSpanT, Finset.mem_filter, hspanEq]

private theorem intervalSpanT_step_sdiff_le {n : ℕ} {Q : CXCircuit n} {m : Fin n}
    (hCtrl : ∀ g ∈ Q, g.ctrl ≠ m) {I : Finset (Fin n)} (hmI : m ∈ I) {t : ℕ} (ht : t < Q.length)
    (htargNe : Q[t].targ ≠ m) :
    (intervalSpanT Q m I (t + 1) \ intervalSpanT Q m I t).card ≤ 2 ^ (I.card - 2) := by
  classical
  by_cases htargI : Q[t].targ ∈ I
  · let J := I.erase Q[t].targ
    have hmJ : m ∈ J := Finset.mem_erase.mpr ⟨htargNe.symm, hmI⟩
    have hJsub1 : intervalSpanT Q m J t ⊆ intervalSpanT Q m I t := by
      intro v hv
      simp only [intervalSpanT, Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, Submodule.span_mono ?_ hv.2⟩
      exact Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    have hJeq : intervalSpanT Q m J (t + 1) = intervalSpanT Q m J t :=
      intervalSpanT_step_eq ht (Or.inl (Finset.notMem_erase _ _))
    have hJsub2 : intervalSpanT Q m J t ⊆ intervalSpanT Q m I (t + 1) := by
      rw [← hJeq]
      intro v hv
      simp only [intervalSpanT, Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, Submodule.span_mono ?_ hv.2⟩
      exact Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    have hJsubInter : intervalSpanT Q m J t ⊆
        intervalSpanT Q m I t ∩ intervalSpanT Q m I (t + 1) :=
      Finset.subset_inter hJsub1 hJsub2
    have hCardJ : (intervalSpanT Q m J t).card = 2 ^ (I.card - 2) := by
      rw [card_intervalSpanT hCtrl hmJ t, Finset.card_erase_of_mem htargI, Nat.sub_sub]
    have hCard1 := card_intervalSpanT hCtrl hmI (t + 1)
    have hInter : 2 ^ (I.card - 2) ≤
        (intervalSpanT Q m I t ∩ intervalSpanT Q m I (t + 1)).card :=
      hCardJ ▸ Finset.card_le_card hJsubInter
    have hIge2 : 2 ≤ I.card := by
      have hsub : ({m, Q[t].targ} : Finset (Fin n)) ⊆ I := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair htargNe.symm] at h2
      exact h2
    have hpow : 2 ^ (I.card - 1) = 2 * 2 ^ (I.card - 2) := by
      have hsub : I.card - 1 = (I.card - 2) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    rw [Finset.card_sdiff, hCard1, hpow]
    omega
  · rw [intervalSpanT_step_eq ht (Or.inl htargI), Finset.sdiff_self, Finset.card_empty]
    exact Nat.zero_le _

/-- General interval gate-count lower bound (Equations (1) & (2) of `main.tex:579, 609`). -/
private theorem interval_entering_gate_bound {n : ℕ} {Q : CXCircuit n} {m : Fin n}
    (hCtrl : ∀ g ∈ Q, g.ctrl ≠ m)
    (hEnum : ∀ v : Fin n → ZMod 2, v m = 1 → ∃ t ≤ Q.length, wireSignature Q t m = v)
    {I : Finset (Fin n)} (hmI : m ∈ I)
    (hNoEnterMid : ∀ g ∈ Q, g.ctrl ∉ I → g.targ ∈ I → g.targ ≠ m) :
    2 ^ (n - 1) ≤ 2 ^ (I.card - 1) +
      2 ^ (I.card - 2) * (Finset.univ.filter fun idx : Fin Q.length =>
        Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I).card := by
  classical
  let T : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v => v m = 1
  have hTcard : T.card = 2 ^ (n - 1) := by
    let e : (Finset.univ.erase m → ZMod 2) → (Fin n → ZMod 2) := fun c k =>
      if hk : k = m then 1 else c ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    have hImg : Finset.univ.image e = T := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_filter]
      constructor
      · rintro ⟨c, rfl⟩; simp [e]
      · intro hvm
        refine ⟨fun j => v j.1, ?_⟩
        funext k
        by_cases hk : k = m
        · subst hk; simp [e, hvm]
        · simp [e, hk]
    have hInj : Function.Injective e := by
      intro c₁ c₂ hEq
      funext j
      have h := congrFun hEq j.1
      have hne : j.1 ≠ m := (Finset.mem_erase.mp j.2).1
      simpa [e, hne] using h
    rw [← hImg, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  have hUnionBound : ∀ t ≤ Q.length,
      ((Finset.range (t + 1)).biUnion (intervalSpanT Q m I)).card ≤
        2 ^ (I.card - 1) + 2 ^ (I.card - 2) *
          (Finset.univ.filter fun idx : Fin Q.length =>
            idx.1 < t ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I).card := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Nat.zero_add, Finset.range_one, Finset.singleton_biUnion, Nat.not_lt_zero,
        false_and, Finset.filter_false, Finset.card_empty, mul_zero, add_zero]
      exact le_of_eq (card_intervalSpanT hCtrl hmI 0)
    | succ t ih =>
      intro ht
      have htlt : t < Q.length := Nat.lt_of_succ_le ht
      have ih' := ih (Nat.le_of_succ_le ht)
      have hbi : (Finset.range (t + 2)).biUnion (intervalSpanT Q m I) =
          (Finset.range (t + 1)).biUnion (intervalSpanT Q m I) ∪
            intervalSpanT Q m I (t + 1) := by
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hsub : (Finset.range (t + 1)).biUnion (intervalSpanT Q m I) ∪
            intervalSpanT Q m I (t + 1) ⊆
          (Finset.range (t + 1)).biUnion (intervalSpanT Q m I) ∪
            (intervalSpanT Q m I (t + 1) \ intervalSpanT Q m I t) := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact Finset.mem_union_left _ h1
        · by_cases hmem : v ∈ intervalSpanT Q m I t
          · exact Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), hmem⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, hmem⟩)
      by_cases henter : Q[t].ctrl ∉ I ∧ Q[t].targ ∈ I
      · have hfilt : (Finset.univ.filter fun idx : Fin Q.length =>
            idx.1 < t + 1 ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I) =
            insert ⟨t, htlt⟩ (Finset.univ.filter fun idx : Fin Q.length =>
              idx.1 < t ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I) := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · intro ⟨h1, h2, h3⟩
            by_cases heq : idx.1 = t
            · exact Or.inl heq
            · exact Or.inr ⟨by omega, h2, h3⟩
          · rintro (heq | ⟨h1, h2, h3⟩)
            · refine ⟨by omega, ?_, ?_⟩
              · simpa [heq] using henter.1
              · simpa [heq] using henter.2
            · exact ⟨by omega, h2, h3⟩
        have hnotMem : (⟨t, htlt⟩ : Fin Q.length) ∉
            Finset.univ.filter fun idx : Fin Q.length =>
              idx.1 < t ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I := by
          simp
        rw [hbi, hfilt, Finset.card_insert_of_notMem hnotMem]
        have hstep := intervalSpanT_step_sdiff_le hCtrl hmI htlt
          (hNoEnterMid Q[t] (List.getElem_mem htlt) henter.1 henter.2)
        have hcardLe : ((Finset.range (t + 1)).biUnion (intervalSpanT Q m I) ∪
            intervalSpanT Q m I (t + 1)).card ≤
            ((Finset.range (t + 1)).biUnion (intervalSpanT Q m I)).card +
            (intervalSpanT Q m I (t + 1) \ intervalSpanT Q m I t).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        nlinarith
      · have hno : Q[t].targ ∉ I ∨ Q[t].ctrl ∈ I := by
          by_cases hc : Q[t].ctrl ∈ I
          · exact Or.inr hc
          · exact Or.inl fun ht' => henter ⟨hc, ht'⟩
        have heqStep := intervalSpanT_step_eq (m := m) htlt hno
        have hfilt : (Finset.univ.filter fun idx : Fin Q.length =>
            idx.1 < t + 1 ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I) =
            Finset.univ.filter fun idx : Fin Q.length =>
              idx.1 < t ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨h1, h2, h3⟩
            by_cases heq : idx.1 = t
            · exfalso
              apply henter
              exact ⟨by simpa [heq] using h2, by simpa [heq] using h3⟩
            · exact ⟨by omega, h2, h3⟩
          · intro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        rw [hbi, heqStep, hfilt]
        have hcardLe : ((Finset.range (t + 1)).biUnion (intervalSpanT Q m I) ∪
            intervalSpanT Q m I t).card =
            ((Finset.range (t + 1)).biUnion (intervalSpanT Q m I)).card := by
          congr 1
          exact Finset.union_eq_left.mpr (Finset.subset_biUnion_of_mem _
            (Finset.mem_range.mpr (Nat.lt_succ_self t)))
        rw [hcardLe]
        exact ih'
  have hTsub : T ⊆ (Finset.range (Q.length + 1)).biUnion (intervalSpanT Q m I) := by
    intro v hv
    have hvm : v m = 1 := (Finset.mem_filter.mp hv).2
    rcases hEnum v hvm with ⟨t, ht, hwt⟩
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_le ht), ?_⟩
    simp only [intervalSpanT, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hvm, ?_⟩
    rw [← hwt]
    exact Submodule.subset_span ⟨m, hmI, rfl⟩
  have hfinal := hUnionBound Q.length le_rfl
  have hfiltEq : (Finset.univ.filter fun idx : Fin Q.length =>
      idx.1 < Q.length ∧ Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I) =
      Finset.univ.filter fun idx : Fin Q.length => Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I := by
    ext idx; simp
  rw [hfiltEq] at hfinal
  calc 2 ^ (n - 1) = T.card := hTcard.symm
    _ ≤ ((Finset.range (Q.length + 1)).biUnion (intervalSpanT Q m I)).card :=
        Finset.card_le_card hTsub
    _ ≤ _ := hfinal

/-- **Theorem (`main.tex:565-613`)**:
For `n ≥ 2`, any linear-topology `CX` circuit `Q` such that:
(i) the middle wire `m = ⌊n/2⌋` is never a control wire, and
(ii) every wire signature `v ∈ 𝔽₂ⁿ` with `⟨v, e_m⟩ = 1` appears on wire `m`,
contains at least `(5 · 2ⁿ + (-1)ⁿ - 6 n - 3) / 6 = len(GRAY_n)` `CX` gates. -/
theorem grayCircuit_optimal {n : ℕ} (hn : 2 ≤ n) {Q : CXCircuit n}
    (hLin : RespectsTopology (linearGraph n) Q)
    (hCtrl : ∀ g ∈ Q, g.ctrl ≠ ⟨n / 2, by omega⟩)
    (hEnum : ∀ v : Fin n → ZMod 2, v ⟨n / 2, by omega⟩ = 1 →
      ∃ t ≤ Q.length, wireSignature Q t ⟨n / 2, by omega⟩ = v) :
    (grayCircuit n (by omega)).length ≤ Q.length ∧
    (5 * (2 : ℤ) ^ n + (-1 : ℤ) ^ n - 6 * n - 3) ≤ 6 * (Q.length : ℤ) := by
  classical
  let m : Fin n := ⟨n / 2, by omega⟩
  let G0 : Finset (Fin Q.length) := Finset.univ.filter fun idx => Q[idx.1].targ = m
  have hG0 : 2 ^ (n - 1) - 1 ≤ G0.card := by
    let T : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v => v m = 1
    have hTcard : T.card = 2 ^ (n - 1) := by
      let e : (Finset.univ.erase m → ZMod 2) → (Fin n → ZMod 2) := fun c k =>
        if hk : k = m then 1 else c ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      have hImg : Finset.univ.image e = T := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_filter]
        constructor
        · rintro ⟨c, rfl⟩; simp [e]
        · intro hvm; refine ⟨fun j => v j.1, ?_⟩; funext k
          by_cases hk : k = m
          · subst hk; simp [e, hvm]
          · simp [e, hk]
      have hInj : Function.Injective e := by
        intro c₁ c₂ hEq; funext j; have h := congrFun hEq j.1
        simpa [e, (Finset.mem_erase.mp j.2).1] using h
      rw [← hImg, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_pi]
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    let vis : Fin Q.length → (Fin n → ZMod 2) := fun idx => wireSignature Q (idx.1 + 1) m
    have hsub : T ⊆ insert (stdBasis n m) (G0.image vis) := by
      intro v hv
      have hvm : v m = 1 := (Finset.mem_filter.mp hv).2
      have hex : ∃ t : ℕ, t ≤ Q.length ∧ wireSignature Q t m = v := hEnum v hvm
      let tMin := Nat.find hex
      have hspec : tMin ≤ Q.length ∧ wireSignature Q tMin m = v := Nat.find_spec hex
      by_cases ht0 : tMin = 0
      · rw [ht0, wireSignature_zero] at hspec
        rw [← hspec.2]
        exact Finset.mem_insert_self _ _
      · have htPos : 0 < tMin := Nat.pos_of_ne_zero ht0
        have hlt : tMin - 1 < Q.length := by omega
        have hprev : wireSignature Q (tMin - 1) m ≠ v := by
          intro heq
          exact Nat.find_min hex (Nat.sub_lt htPos Nat.one_pos) ⟨by omega, heq⟩
        have hsucc : tMin - 1 + 1 = tMin := Nat.sub_add_cancel htPos
        have hk := hspec.2
        rw [← hsucc, wireSignature_succ] at hk
        simp only [hlt, ↓reduceDIte] at hk
        by_cases hmt : m = Q[tMin - 1].targ
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨tMin - 1, hlt⟩, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt.symm⟩
          · dsimp only [vis]; rw [hsucc]; exact hspec.2
        · simp only [hmt, ↓reduceIte] at hk
          exact absurd hk hprev
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (stdBasis n m) (G0.image vis)
    have h3 : (G0.image vis).card ≤ G0.card := Finset.card_image_le
    rw [hTcard] at h1
    omega
  let Gk : ℕ → Finset (Fin Q.length) := fun k =>
    Finset.univ.filter fun idx =>
      (Q[idx.1].ctrl.1 + 1 = Q[idx.1].targ.1 ∧ Q[idx.1].targ.1 + k = m.1 + 1) ∨
      (Q[idx.1].targ.1 + 1 = Q[idx.1].ctrl.1 ∧ Q[idx.1].targ.1 = m.1 + k - 1)
  have hGk : ∀ k : ℕ, 2 ≤ k → k ≤ (n - 1) / 2 → 2 ^ (n - 2 * k + 2) - 2 ≤ (Gk k).card := by
    intro k hk2 hkle
    let I : Finset (Fin n) :=
      Finset.univ.filter fun j => m.1 + 1 ≤ j.1 + k ∧ j.1 ≤ m.1 + k - 1
    have hmI : m ∈ I := by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hIcard : I.card = 2 * k - 1 := by
      let f : Fin (2 * k - 1) → Fin n := fun r => ⟨m.1 + 1 - k + r.1, by dsimp [m]; omega⟩
      have hImg : Finset.univ.image f = I := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, I, Finset.mem_filter, f,
          Fin.ext_iff]
        constructor
        · rintro ⟨r, hr⟩; dsimp [m] at hr ⊢; omega
        · intro hj
          refine ⟨⟨j.1 + k - (m.1 + 1), by dsimp [m] at hj ⊢; omega⟩, ?_⟩
          dsimp [m] at hj ⊢; omega
      have hInj : Function.Injective f := by
        intro a b hab; apply Fin.ext
        have := congrArg Fin.val hab; dsimp [f] at this; omega
      rw [← hImg, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    have hNoMid : ∀ g ∈ Q, g.ctrl ∉ I → g.targ ∈ I → g.targ ≠ m := by
      intro g hg hcI _ heq
      have hadj := linearGraph_adj_iff.mp (respectsTopology_iff.mp hLin g hg)
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hcI
      rw [heq] at hadj
      omega
    have hFiltEq : (Finset.univ.filter fun idx : Fin Q.length =>
        Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I) = Gk k := by
      ext idx
      have hadj := linearGraph_adj_iff.mp
        (respectsTopology_iff.mp hLin Q[idx.1] (List.getElem_mem idx.2))
      simp only [Gk, I, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hB := interval_entering_gate_bound hCtrl hEnum hmI hNoMid
    rw [hIcard, hFiltEq] at hB
    have hexp1 : 2 ^ (n - 1) = 2 ^ (2 * k - 3) * 2 ^ (n - 2 * k + 2) := by
      rw [← pow_add]; congr 1; omega
    have hexp2 : 2 ^ (2 * k - 1 - 1) = 2 ^ (2 * k - 3) * 2 := by
      have : 2 * k - 1 - 1 = (2 * k - 3) + 1 := by omega
      rw [this, pow_succ]
    have hexp3 : 2 ^ (2 * k - 1 - 2) = 2 ^ (2 * k - 3) := by congr 1
    rw [hexp1, hexp2, hexp3] at hB
    have hpos : 0 < 2 ^ (2 * k - 3) := pow_pos (by decide) _
    have hmul : 2 ^ (2 * k - 3) * 2 ^ (n - 2 * k + 2) ≤
        2 ^ (2 * k - 3) * (2 + (Gk k).card) := by linarith
    have hdiv := Nat.le_of_mul_le_mul_left hmul hpos
    omega
  suffices hlen : (grayCircuit n (by omega)).length ≤ Q.length by
    have hg := grayCircuit_length_int n (by omega)
    refine ⟨hlen, ?_⟩
    have hle : ((grayCircuit n (by omega)).length : ℤ) ≤ Q.length := by exact_mod_cast hlen
    linarith
  have hGrayInt := grayCircuit_length_int n (by omega)
  by_cases hn2 : n = 2
  · subst hn2
    have h1 : (grayCircuit 2 (by omega)).length = 1 := by omega
    have h2 : 1 ≤ G0.card := by simpa using hG0
    have h3 : G0.card ≤ Q.length := by
      calc G0.card ≤ (Finset.univ : Finset (Fin Q.length)).card := Finset.card_le_univ _
        _ = Q.length := by simp
    omega
  let S : Finset ℕ := Finset.Icc 2 ((n - 1) / 2)
  have hDisjGk : Set.PairwiseDisjoint (S : Set ℕ) Gk := by
    intro a ha b hb hab
    change Disjoint (Gk a) (Gk b)
    rw [Finset.disjoint_left]
    intro idx hia hib
    simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hia hib
    simp only [S, Finset.mem_coe, Finset.mem_Icc] at ha hb
    omega
  have hDisj0 : Disjoint G0 (S.biUnion Gk) := by
    rw [Finset.disjoint_left]
    intro idx hi0 hiS
    simp only [G0, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
    rcases Finset.mem_biUnion.mp hiS with ⟨k, hkS, hik⟩
    simp only [S, Finset.mem_Icc] at hkS
    simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hik
    have hval := congrArg Fin.val hi0
    omega
  by_cases heven : n % 2 = 0
  · have hn4 : 4 ≤ n := by omega
    let Gext : Finset (Fin Q.length) := Finset.univ.filter fun idx =>
      Q[idx.1].ctrl.1 = 0 ∧ Q[idx.1].targ.1 = 1
    have hGext : 2 ≤ Gext.card := by
      let I : Finset (Fin n) := Finset.univ.filter fun j => 1 ≤ j.1
      have hmI : m ∈ I := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, m]; omega
      have hIcard : I.card = n - 1 := by
        have hEq : I = Finset.univ.erase ⟨0, by omega⟩ := by
          ext j
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · intro hj heq; have hval : j.1 = 0 := congrArg Fin.val heq; omega
          · intro hne
            have : j.1 ≠ 0 := fun h => hne (Fin.ext h)
            omega
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hNoMid : ∀ g ∈ Q, g.ctrl ∉ I → g.targ ∈ I → g.targ ≠ m := by
        intro g hg hcI _ heq
        have hadj := linearGraph_adj_iff.mp (respectsTopology_iff.mp hLin g hg)
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hcI
        rw [heq] at hadj; dsimp [m] at hadj; omega
      have hFiltEq : (Finset.univ.filter fun idx : Fin Q.length =>
          Q[idx.1].ctrl ∉ I ∧ Q[idx.1].targ ∈ I) = Gext := by
        ext idx
        have hadj := linearGraph_adj_iff.mp
          (respectsTopology_iff.mp hLin Q[idx.1] (List.getElem_mem idx.2))
        simp only [Gext, I, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hB := interval_entering_gate_bound hCtrl hEnum hmI hNoMid
      rw [hIcard, hFiltEq] at hB
      have hexp1 : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
        have : n - 1 = (n - 3) + 2 := by omega
        rw [this, pow_add]; ring
      have hexp2 : 2 ^ (n - 1 - 1) = 2 * 2 ^ (n - 3) := by
        have : n - 1 - 1 = (n - 3) + 1 := by omega
        rw [this, pow_succ]; ring
      have hexp3 : 2 ^ (n - 1 - 2) = 2 ^ (n - 3) := by congr 1
      rw [hexp1, hexp2, hexp3] at hB
      have hpos : 0 < 2 ^ (n - 3) := pow_pos (by decide) _
      have hmul : 2 ^ (n - 3) * 2 ≤ 2 ^ (n - 3) * Gext.card := by linarith
      exact Nat.le_of_mul_le_mul_left hmul hpos
    have hDisjExt : Disjoint Gext (G0 ∪ S.biUnion Gk) := by
      rw [Finset.disjoint_left]
      intro idx hiE hiU
      simp only [Gext, Finset.mem_filter, Finset.mem_univ, true_and] at hiE
      rcases Finset.mem_union.mp hiU with hi0 | hiS
      · simp only [G0, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
        have := congrArg Fin.val hi0; dsimp [m] at this; omega
      · rcases Finset.mem_biUnion.mp hiS with ⟨k, hkS, hik⟩
        simp only [S, Finset.mem_Icc] at hkS
        simp only [Gk, Finset.mem_filter, Finset.mem_univ, true_and] at hik
        dsimp [m] at hik; omega
    have hCardSum : Gext.card + G0.card + ∑ k ∈ S, (Gk k).card ≤ Q.length := by
      have h1 : (Gext ∪ (G0 ∪ S.biUnion Gk)).card ≤ Q.length := by
        calc (Gext ∪ (G0 ∪ S.biUnion Gk)).card
            ≤ (Finset.univ : Finset (Fin Q.length)).card := Finset.card_le_univ _
          _ = Q.length := by simp
      rw [Finset.card_union_of_disjoint hDisjExt, Finset.card_union_of_disjoint hDisj0,
        Finset.card_biUnion hDisjGk] at h1
      omega
    have hSumEval : ∀ r : ℕ, 2 ≤ r →
        3 * (∑ k ∈ Finset.Icc 2 (r - 1), ((2 ^ (2 * r - 2 * k + 2) - 2 : ℕ) : ℤ)) =
          (2 : ℤ) ^ (2 * r) - 16 - 6 * (r - 2) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        have hIcc : Finset.Icc 2 r = insert r (Finset.Icc 2 (r - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : r ∉ Finset.Icc 2 (r - 1) := by simp; omega
        have hshift : ∑ k ∈ Finset.Icc 2 (r - 1),
            ((2 ^ (2 * (r + 1) - 2 * k + 2) - 2 : ℕ) : ℤ) =
            4 * (∑ k ∈ Finset.Icc 2 (r - 1), ((2 ^ (2 * r - 2 * k + 2) - 2 : ℕ) : ℤ)) +
            6 * (r - 2 : ℤ) := by
          have hterm : ∀ k ∈ Finset.Icc 2 (r - 1),
              ((2 ^ (2 * (r + 1) - 2 * k + 2) - 2 : ℕ) : ℤ) =
                4 * ((2 ^ (2 * r - 2 * k + 2) - 2 : ℕ) : ℤ) + 6 := by
            intro k hk
            simp only [Finset.mem_Icc] at hk
            have hge1 : 2 ≤ 2 ^ (2 * r - 2 * k + 2) := by
              have : 1 ≤ 2 * r - 2 * k + 2 := by omega
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (2 * r - 2 * k + 2) := Nat.pow_le_pow_right (by decide) this
            have hge2 : 2 ≤ 2 ^ (2 * (r + 1) - 2 * k + 2) := by
              have : 1 ≤ 2 * (r + 1) - 2 * k + 2 := by omega
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (2 * (r + 1) - 2 * k + 2) := Nat.pow_le_pow_right (by decide) this
            have hexp : 2 * (r + 1) - 2 * k + 2 = (2 * r - 2 * k + 2) + 2 := by omega
            rw [Nat.cast_sub hge1, Nat.cast_sub hge2, hexp, pow_add]
            push_cast
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Nat.card_Icc]
          have hc : (r - 1 + 1 - 2 : ℕ) = r - 2 := by omega
          rw [hc, nsmul_eq_mul]
          have hrc : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
          rw [hrc]
          ring
        rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, hshift]
        have hlast : 2 * (r + 1) - 2 * r + 2 = 4 := by omega
        rw [hlast]
        have hpow : (2 : ℤ) ^ (2 * (r + 1)) = 4 * (2 : ℤ) ^ (2 * r) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
        rw [hpow]
        push_cast
        linarith
    have hr : n = 2 * (n / 2) := by omega
    have hS : S = Finset.Icc 2 (n / 2 - 1) := by
      dsimp only [S]; congr 1; omega
    have hsumLe :
        ∑ k ∈ S, ((2 ^ (n - 2 * k + 2) - 2 : ℕ) : ℤ) ≤ ∑ k ∈ S, ((Gk k).card : ℤ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [S, Finset.mem_Icc] at hk
      exact_mod_cast hGk k hk.1 hk.2
    have heval := hSumEval (n / 2) (by omega)
    rw [← hr] at heval
    have hevPow : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
    rw [hevPow] at hGrayInt
    have hG0z : (2 : ℤ) ^ (n - 1) - 1 ≤ G0.card := by
      have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      have h2 : ((2 ^ (n - 1) - 1 : ℕ) : ℤ) ≤ (G0.card : ℤ) := by exact_mod_cast hG0
      rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h2
    have hGextz : (2 : ℤ) ≤ Gext.card := by exact_mod_cast hGext
    have hCardZ : (Gext.card : ℤ) + G0.card + ∑ k ∈ S, ((Gk k).card : ℤ) ≤ Q.length := by
      exact_mod_cast hCardSum
    have hpow2 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    have hncast : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = n := by exact_mod_cast hr.symm
    rw [← hS] at heval
    have hfinal : ((grayCircuit n (by omega)).length : ℤ) ≤ Q.length := by linarith
    exact_mod_cast hfinal
  · have hCardSum : G0.card + ∑ k ∈ S, (Gk k).card ≤ Q.length := by
      have h1 : (G0 ∪ S.biUnion Gk).card ≤ Q.length := by
        calc (G0 ∪ S.biUnion Gk).card
            ≤ (Finset.univ : Finset (Fin Q.length)).card := Finset.card_le_univ _
          _ = Q.length := by simp
      rw [Finset.card_union_of_disjoint hDisj0, Finset.card_biUnion hDisjGk] at h1
      omega
    have hSumEval : ∀ r : ℕ, 1 ≤ r →
        3 * (∑ k ∈ Finset.Icc 2 r, ((2 ^ (2 * r + 1 - 2 * k + 2) - 2 : ℕ) : ℤ)) =
          (2 : ℤ) ^ (2 * r + 1) - 8 - 6 * (r - 1) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : r + 1 ∉ Finset.Icc 2 r := by simp
        have hshift : ∑ k ∈ Finset.Icc 2 r,
            ((2 ^ (2 * (r + 1) + 1 - 2 * k + 2) - 2 : ℕ) : ℤ) =
            4 * (∑ k ∈ Finset.Icc 2 r, ((2 ^ (2 * r + 1 - 2 * k + 2) - 2 : ℕ) : ℤ)) +
            6 * (r - 1 : ℤ) := by
          have hterm : ∀ k ∈ Finset.Icc 2 r,
              ((2 ^ (2 * (r + 1) + 1 - 2 * k + 2) - 2 : ℕ) : ℤ) =
                4 * ((2 ^ (2 * r + 1 - 2 * k + 2) - 2 : ℕ) : ℤ) + 6 := by
            intro k hk
            simp only [Finset.mem_Icc] at hk
            have hge1 : 2 ≤ 2 ^ (2 * r + 1 - 2 * k + 2) := by
              have : 1 ≤ 2 * r + 1 - 2 * k + 2 := by omega
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (2 * r + 1 - 2 * k + 2) := Nat.pow_le_pow_right (by decide) this
            have hge2 : 2 ≤ 2 ^ (2 * (r + 1) + 1 - 2 * k + 2) := by
              have : 1 ≤ 2 * (r + 1) + 1 - 2 * k + 2 := by omega
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (2 * (r + 1) + 1 - 2 * k + 2) := Nat.pow_le_pow_right (by decide) this
            have hexp : 2 * (r + 1) + 1 - 2 * k + 2 = (2 * r + 1 - 2 * k + 2) + 2 := by omega
            rw [Nat.cast_sub hge1, Nat.cast_sub hge2, hexp, pow_add]
            push_cast
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Nat.card_Icc]
          have hc : (r + 1 - 2 : ℕ) = r - 1 := by omega
          rw [hc, nsmul_eq_mul]
          have hrc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          rw [hrc]
          ring
        rw [hIcc, Finset.sum_insert hnot, hshift]
        have hlast : 2 * (r + 1) + 1 - 2 * (r + 1) + 2 = 3 := by omega
        rw [hlast]
        have hpow : (2 : ℤ) ^ (2 * (r + 1) + 1) = 4 * (2 : ℤ) ^ (2 * r + 1) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]; ring
        rw [hpow]
        push_cast
        linarith
    have hr : n = 2 * ((n - 1) / 2) + 1 := by omega
    have hsumLe :
        ∑ k ∈ S, ((2 ^ (n - 2 * k + 2) - 2 : ℕ) : ℤ) ≤ ∑ k ∈ S, ((Gk k).card : ℤ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [S, Finset.mem_Icc] at hk
      exact_mod_cast hGk k hk.1 hk.2
    have heval := hSumEval ((n - 1) / 2) (by omega)
    rw [← hr] at heval
    have hoddPow : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rw [hoddPow] at hGrayInt
    have hG0z : (2 : ℤ) ^ (n - 1) - 1 ≤ G0.card := by
      have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      have h2 : ((2 ^ (n - 1) - 1 : ℕ) : ℤ) ≤ (G0.card : ℤ) := by exact_mod_cast hG0
      rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h2
    have hCardZ : (G0.card : ℤ) + ∑ k ∈ S, ((Gk k).card : ℤ) ≤ Q.length := by
      exact_mod_cast hCardSum
    have hpow2 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    have hncast : (2 : ℤ) * (((n - 1) / 2 : ℕ) : ℤ) + 1 = n := by exact_mod_cast hr.symm
    have hfinal : ((grayCircuit n (by omega)).length : ℤ) ≤ Q.length := by linarith
    exact_mod_cast hfinal

end Papers.arxiv_2403_02109
