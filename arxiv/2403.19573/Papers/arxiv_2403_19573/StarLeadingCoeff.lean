module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.ChromaticSymmAndDeletion
public import Papers.arxiv_2403_19573.QBinomialAndChromaticNumber
public import Papers.arxiv_2403_19573.LeadingCoeff

import Mathlib.Tactic.Ring
import Papers.arxiv_2403_19573.MobiusAndUniqueness

/-!
# Star Maximality of the Leading Coefficient on Trees

This module formalizes Remark `rem:starleadingcoeff` of Bajo–Beck–Vindas-Meléndez:

1. Sharp upper bound $\mathrm{maj}(\sigma) \le \binom{d}{2} - 1$ for every linear extension
   $\sigma$ of any acyclic orientation of a tree on $d \ge 2$ vertices.
2. Complete characterization of equality $\mathrm{maj}(\sigma) = \binom{d}{2} - 1$: $T$ must be a
   star centered at $c = \omega^{-1}(0)$, $\rho$ must orient all edges outward from $c$, and
   $\sigma = [1, d, d-1, \dots, 2]$.
3. Strict degree separation $\deg([d]_q! \, q^{-d} c_{T_2}^{\mathbf{1}}(q)) <
   \deg([d]_q! \, q^{-d} c_{T_1}^{\mathbf{1}}(q))$ for any star $T_1$ and non-star tree $T_2$.
4. Corollary that Stanley's chromatic symmetric function distinguishes stars among trees, plus
   explicit $d = 4$ non-vacuity and separation witnesses (`examplePath4`, `exampleStar4`).

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`): Section 4,
  `rem:starleadingcoeff` (lines 1037–1044).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section StarMaximality

private lemma exists_adj_of_isTree_of_two_le {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V) :
    ∃ a b : V, T.Adj a b := by
  have h1 : 1 < (Finset.univ : Finset V).card := by
    simpa using Nat.lt_of_lt_of_le (by decide : 1 < 2) hd
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp h1
  obtain ⟨p⟩ := hT.connected a b
  cases p with
  | nil => exact False.elim (hab rfl)
  | @cons _ w _ hadj _ => exact ⟨a, w, hadj⟩

private lemma strictAnti_of_step {d : ℕ} (σ : Equiv.Perm (Fin d)) (m : ℕ)
    (hstep : ∀ k (_hk1 : m ≤ k) (hk2 : k + 1 < d),
      σ ⟨k + 1, hk2⟩ < σ ⟨k, Nat.lt_of_succ_lt hk2⟩) :
    ∀ a b : Fin d, m ≤ (a : ℕ) → a < b → σ b < σ a := by
  intro a b ha hab
  obtain ⟨k, hk⟩ : ∃ k, (b : ℕ) = (a : ℕ) + (k + 1) :=
    ⟨(b : ℕ) - (a : ℕ) - 1, by have := Fin.lt_def.mp hab; omega⟩
  have hwalk : ∀ r (hr : (a : ℕ) + (r + 1) < d), σ ⟨(a : ℕ) + (r + 1), hr⟩ < σ a := by
    intro r; induction r with
    | zero => intro hr; simpa using hstep (a : ℕ) ha hr
    | succ r ih => intro hr; exact (hstep ((a : ℕ) + (r + 1)) (by omega) hr).trans (ih (by omega))
  exact (Fin.ext hk.symm : (⟨(a : ℕ) + (k + 1), by rw [← hk]; exact b.isLt⟩ : Fin d) = b) ▸
    hwalk k (by rw [← hk]; exact b.isLt)

private lemma strictAnti_of_ascentSet_eq_empty {d : ℕ} {σ : Equiv.Perm (Fin d)}
    (hemp : σ.ascentSet = ∅) : StrictAnti (σ : Fin d → Fin d) :=
  fun _ _ hab ↦ strictAnti_of_step σ 0 (fun k _ hk ↦ by
    have hnot : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d) ∉ σ.ascentSet :=
      hemp ▸ Finset.notMem_empty _
    have hdesc := ((Equiv.Perm.mem_descentSet_or_ascentSet_iff σ _).mpr hk).resolve_right hnot
    exact ((Equiv.Perm.isDescentAt_iff σ _).mp
      ((Equiv.Perm.mem_descentSet_iff σ _).mp hdesc)).2)
    _ _ (Nat.zero_le _) hab

private lemma exists_lt_of_isTree_of_two_le {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V)
    (ρ : T.AcyclicOrientation) : ∃ x y : ρ.InducedPoset, x < y := by
  obtain ⟨a, b, hab⟩ := exists_adj_of_isTree_of_two_le T hT hd
  rcases ρ.adj_iff_or_rev.mp hab with h | h
  · exact ⟨⟨a⟩, ⟨b⟩, SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj h⟩
  · exact ⟨⟨b⟩, ⟨a⟩, SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj h⟩

/-- On any tree with $2 \le d$ vertices, no linear extension of any acyclic orientation equals
`Fin.revPerm`. -/
theorem ne_revPerm_of_mem_jordanHolderSet_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V)
    (ρ : T.AcyclicOrientation) (ω : ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : Order.IsNaturalLabeling ω) {σ : Equiv.Perm (Fin (Fintype.card V))}
    (hσ : σ ∈ Order.jordanHolderSet ρ.InducedPoset ω) :
    σ ≠ Fin.revPerm := by
  obtain ⟨x, y, hxy⟩ := exists_lt_of_isTree_of_two_le T hT hd ρ
  intro hrev; subst hrev
  have h := Order.mem_jordanHolderSet.mp hσ hxy
  simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_lt_rev] at h
  exact lt_asymm (hω hxy) h

/-- On any tree with $2 \le d$ vertices, every linear extension of any acyclic orientation has
positive ascent-index sum (`rem:starleadingcoeff`). -/
theorem ascentIndexSum_pos_of_mem_jordanHolderSet_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V)
    (ρ : T.AcyclicOrientation) (ω : ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : Order.IsNaturalLabeling ω) {σ : Equiv.Perm (Fin (Fintype.card V))}
    (hσ : σ ∈ Order.jordanHolderSet ρ.InducedPoset ω) :
    0 < σ.ascentIndexSum := by
  obtain ⟨x, y, hxy⟩ := exists_lt_of_isTree_of_two_le T hT hd ρ
  have hne : σ.ascentSet.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hlt := strictAnti_of_ascentSet_eq_empty hemp (Order.mem_jordanHolderSet.mp hσ hxy)
    simp only [Equiv.apply_symm_apply] at hlt
    exact lt_asymm (hω hxy) hlt
  obtain ⟨i, hi⟩ := hne
  have hle : (i : ℕ) + 1 ≤ σ.ascentIndexSum := by
    rw [Equiv.Perm.ascentIndexSum_def]
    exact Finset.single_le_sum (f := fun j : Fin (Fintype.card V) ↦ (j : ℕ) + 1)
      (fun _ _ ↦ Nat.zero_le _) hi
  omega

/-- Sharp upper bound $\mathrm{maj}(\sigma) \le \binom{d}{2} - 1$ for any linear extension
$\sigma$ of any acyclic orientation of a tree on $d \ge 2$ vertices (`rem:starleadingcoeff`). -/
theorem majorIndex_le_choose_two_sub_one_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V)
    (ρ : T.AcyclicOrientation) (ω : ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : Order.IsNaturalLabeling ω) {σ : Equiv.Perm (Fin (Fintype.card V))}
    (hσ : σ ∈ Order.jordanHolderSet ρ.InducedPoset ω) :
    σ.majorIndex ≤ (Fintype.card V).choose 2 - 1 := by
  have hsum := Equiv.Perm.majorIndex_add_ascentIndexSum σ
  have hpos := ascentIndexSum_pos_of_mem_jordanHolderSet_of_isTree T hT hd ρ ω hω hσ
  omega

/-- Complete structural characterization of equality $\mathrm{maj}(\sigma) = \binom{d}{2} - 1$ on
a tree: $T$ must be a star with center $c = \omega^{-1}(0)$, $\rho$ must orient all edges outward
from $c$, and $\sigma$ must be the permutation $[1, d, d-1, \dots, 2]$ (`rem:starleadingcoeff`). -/
theorem eq_starGraph_and_outward_of_majorIndex_eq {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V)
    (ρ : T.AcyclicOrientation) (ω : ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : Order.IsNaturalLabeling ω) {σ : Equiv.Perm (Fin (Fintype.card V))}
    (hσ : σ ∈ Order.jordanHolderSet ρ.InducedPoset ω)
    (hmaj : σ.majorIndex = (Fintype.card V).choose 2 - 1) :
    let d := Fintype.card V
    let _ : NeZero d := ⟨by omega⟩
    let c : V := (ω.symm 0).toVertex
    T = SimpleGraph.starGraph c ∧
      (∀ v : V, v ≠ c → ρ.toDigraph.Adj c v) ∧
      σ 0 = 0 ∧
      (∀ j : Fin d, j ≠ 0 → (σ j : ℕ) = d - (j : ℕ)) := by
  intro d _
  have hd_le : 2 ≤ d := hd
  have hch_pos : 0 < d.choose 2 := Nat.choose_pos hd_le
  have hasc_sum : σ.ascentIndexSum = 1 := by
    have hsum : σ.majorIndex + σ.ascentIndexSum = d.choose 2 :=
      Equiv.Perm.majorIndex_add_ascentIndexSum σ
    have hmaj' : σ.majorIndex = d.choose 2 - 1 := hmaj
    omega
  have hasc_set : σ.ascentSet = {0} := by
    have hsub : σ.ascentSet ⊆ {0} := fun i hi ↦ by
      have hle : (i : ℕ) + 1 ≤ ∑ j ∈ σ.ascentSet, ((j : ℕ) + 1) :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (j : ℕ) + 1)
          (fun _ _ ↦ Nat.zero_le _) hi
      rw [← Equiv.Perm.ascentIndexSum_def, hasc_sum] at hle
      rw [Finset.mem_singleton]
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    have hne : σ.ascentSet.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [Equiv.Perm.ascentIndexSum_def, hemp] at hasc_sum
    exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne, fun i hi ↦ Finset.mem_singleton.mp (hsub hi)⟩
  have hdesc_tail : ∀ a b : Fin d, 1 ≤ (a : ℕ) → a < b → σ b < σ a :=
    strictAnti_of_step σ 1 fun k _hk1 hk2 ↦ by
      have hnot : (⟨k, Nat.lt_of_succ_lt hk2⟩ : Fin d) ∉ σ.ascentSet := by
        rw [hasc_set, Finset.mem_singleton]; intro h
        have hv := congrArg Fin.val h; rw [Fin.val_zero] at hv; dsimp at hv; omega
      have hdesc := ((Equiv.Perm.mem_descentSet_or_ascentSet_iff σ _).mpr hk2).resolve_right hnot
      exact ((Equiv.Perm.isDescentAt_iff σ _).mp
        ((Equiv.Perm.mem_descentSet_iff σ _).mp hdesc)).2
  have hadj_dir : ∀ {i j : Fin d}, i < j →
      T.Adj (ω.symm (σ i)).toVertex (ω.symm (σ j)).toVertex →
        ρ.toDigraph.Adj (ω.symm (σ i)).toVertex (ω.symm (σ j)).toVertex ∧ σ i < σ j := by
    intro i j hij hadj
    have hdir : ρ.toDigraph.Adj (ω.symm (σ i)).toVertex (ω.symm (σ j)).toVertex := by
      rcases ρ.adj_iff_or_rev.mp hadj with h | h
      · exact h
      · exfalso
        have hord := Order.mem_jordanHolderSet.mp hσ
          (SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj h)
        change σ.symm (ω (ω.symm (σ j))) < σ.symm (ω (ω.symm (σ i))) at hord
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hord
        exact lt_asymm hij hord
    have hval := hω (SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj hdir)
    change ω (ω.symm (σ i)) < ω (ω.symm (σ j)) at hval
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hval
    exact ⟨hdir, hval⟩
  have hno_tail_adj : ∀ {i j : Fin d}, 1 ≤ (i : ℕ) → 1 ≤ (j : ℕ) →
      ¬ T.Adj (ω.symm (σ i)).toVertex (ω.symm (σ j)).toVertex := fun {i j} hi hj hadj ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact lt_asymm (hadj_dir hij hadj).2 (hdesc_tail i j hi hij)
    · exact T.loopless.irrefl _ hadj
    · exact lt_asymm (hadj_dir hji hadj.symm).2 (hdesc_tail j i hj hji)
  let c₀ : V := (ω.symm (σ 0)).toVertex
  have hidx_ne : ∀ {x : V}, x ≠ c₀ → σ.symm (ω ⟨x⟩) ≠ 0 := fun hx h0 ↦ hx (by
    have := congrArg (fun idx ↦ (ω.symm (σ idx)).toVertex) h0; simpa [c₀] using this)
  have hstar_adj : ∀ v : V, v ≠ c₀ → T.Adj c₀ v ∧ ρ.toDigraph.Adj c₀ v := fun v hv ↦ by
    have hex : ∃ w : V, T.Adj v w := by
      obtain ⟨p⟩ := hT.connected v c₀
      cases p with
      | nil => exact False.elim (hv rfl)
      | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
    obtain ⟨w, hvw⟩ := hex
    let j := σ.symm (ω ⟨v⟩); let k := σ.symm (ω ⟨w⟩)
    have hj0 := hidx_ne hv
    have hj1 : 1 ≤ (j : ℕ) :=
      Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext (by rw [Fin.val_zero]; exact h))
    have hwc : w = c₀ := by
      by_contra hw
      have hk1 : 1 ≤ (k : ℕ) :=
        Nat.pos_of_ne_zero fun h ↦ hidx_ne hw (Fin.ext (by rw [Fin.val_zero]; exact h))
      have hv_eq : (ω.symm (σ j)).toVertex = v := by simp [j]
      have hw_eq : (ω.symm (σ k)).toVertex = w := by simp [k]
      exact hno_tail_adj hj1 hk1 (hv_eq ▸ hw_eq ▸ hvw)
    have hcv : T.Adj c₀ v := (hwc ▸ hvw).symm
    have hv_eq : (ω.symm (σ j)).toVertex = v := by simp [j]
    exact ⟨hcv, hv_eq ▸ (hadj_dir (Fin.pos_iff_ne_zero.mpr hj0) (hv_eq.symm ▸ hcv)).1⟩
  have hT_eq : T = SimpleGraph.starGraph c₀ := by
    ext a b; rw [SimpleGraph.starGraph_adj]; refine ⟨fun hab ↦ ⟨hab.ne, ?_⟩, ?_⟩
    · by_contra hnot; push Not at hnot
      have hia : 1 ≤ (σ.symm (ω ⟨a⟩) : ℕ) := Nat.pos_of_ne_zero fun h ↦
        hidx_ne hnot.1 (Fin.ext (by rw [Fin.val_zero]; exact h))
      have hib : 1 ≤ (σ.symm (ω ⟨b⟩) : ℕ) := Nat.pos_of_ne_zero fun h ↦
        hidx_ne hnot.2 (Fin.ext (by rw [Fin.val_zero]; exact h))
      have hadj' : T.Adj (ω.symm (σ (σ.symm (ω ⟨a⟩)))).toVertex
          (ω.symm (σ (σ.symm (ω ⟨b⟩)))).toVertex := by
        simpa using hab
      exact hno_tail_adj hia hib hadj'
    · rintro ⟨hne, rfl | rfl⟩
      · exact (hstar_adj b hne.symm).1
      · exact (hstar_adj a hne).1.symm
  have hσ0 : σ 0 = 0 := by
    have hlt_all : ∀ j : Fin d, j ≠ 0 → σ 0 < σ j := fun j hj ↦ by
      have hjv : (ω.symm (σ j)).toVertex ≠ c₀ := fun hEq ↦ hj (σ.injective (ω.symm.injective
        (SimpleGraph.AcyclicOrientation.InducedPoset.ext hEq)))
      exact (hadj_dir (Fin.pos_iff_ne_zero.mpr hj) (hstar_adj _ hjv).1).2
    by_contra hk
    have hsym : σ.symm 0 ≠ 0 := fun h ↦ hk (by calc σ 0 = σ (σ.symm 0) := by rw [h]
      _ = 0 := Equiv.apply_symm_apply σ 0)
    have h := hlt_all (σ.symm 0) hsym; simp only [Equiv.apply_symm_apply] at h
    exact Fin.not_lt_zero _ h
  have hσ_tail : ∀ j : Fin d, j ≠ 0 → (σ j : ℕ) = d - (j : ℕ) := by
    have hind : ∀ n (j : Fin d), 1 ≤ (j : ℕ) → (j : ℕ) + n = d - 1 → (σ j : ℕ) = n + 1 := by
      intro n; induction n with
      | zero =>
        intro j hj1 hjn
        have hpos : 1 ≤ (σ j : ℕ) := Nat.pos_of_ne_zero fun h ↦ by
          have : σ j = σ 0 := Fin.ext (by rw [hσ0, Fin.val_zero]; exact h)
          have := congrArg Fin.val (σ.injective this); rw [Fin.val_zero] at this; omega
        by_contra hne
        let k := σ.symm ⟨1, by omega⟩
        have hk0 : k ≠ 0 := fun h ↦ by
          have h1 := congrArg Fin.val (show σ k = σ 0 by rw [h])
          simp [k, hσ0] at h1
        have hkj : k < j := Fin.lt_def.mpr (by
          have hk_val : (k : ℕ) ≠ 0 := fun h ↦ hk0 (Fin.ext (by rw [Fin.val_zero]; exact h))
          have hk_ne : k ≠ j := fun h ↦ hne (by
            have := congrArg Fin.val (show σ k = σ j by rw [h])
            simp [k] at this; exact this.symm)
          have : (k : ℕ) ≤ d - 1 := by have := k.isLt; omega
          have : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk_ne (Fin.ext h)
          omega)
        have hdesc := hdesc_tail k j (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext (by
          rw [Fin.val_zero]; exact h))) hkj
        have hk1 : (σ k : ℕ) = 1 := by simp [k]
        rw [Fin.lt_def, hk1] at hdesc; omega
      | succ n ih =>
        intro j hj1 hjn
        have hj1_lt : (j : ℕ) + 1 < d := by omega
        have hnext := ih ⟨(j : ℕ) + 1, hj1_lt⟩ (by dsimp; omega) (by dsimp; omega)
        have hlt_next : n + 1 < (σ j : ℕ) := by
          have hdesc := hdesc_tail j ⟨(j : ℕ) + 1, hj1_lt⟩ hj1 (Fin.lt_def.mpr (by simp))
          rw [Fin.lt_def, hnext] at hdesc; exact hdesc
        by_contra hne
        have hgt : n + 2 < (σ j : ℕ) := by omega
        have hn2_lt : n + 2 < d := by have := (σ j).isLt; omega
        let k := σ.symm ⟨n + 2, hn2_lt⟩
        have hk_val : (σ k : ℕ) = n + 2 := by simp [k]
        have hk0 : k ≠ 0 := fun h ↦ by
          have h1 := congrArg Fin.val (show σ k = σ 0 by rw [h])
          rw [hk_val, hσ0, Fin.val_zero] at h1; omega
        have hk1 : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext (by
          rw [Fin.val_zero]; exact h))
        rcases lt_trichotomy k j with hkj | rfl | hjk
        · have hdesc := hdesc_tail k j hk1 hkj; rw [Fin.lt_def, hk_val] at hdesc; omega
        · omega
        · have hle : (⟨(j : ℕ) + 1, hj1_lt⟩ : Fin d) ≤ k :=
            Fin.le_def.mpr (by dsimp; rw [Fin.lt_def] at hjk; omega)
          rcases eq_or_lt_of_le hle with h | hlt'
          · rw [h, hk_val] at hnext; omega
          · have hdesc := hdesc_tail ⟨(j : ℕ) + 1, hj1_lt⟩ k (by dsimp; omega) hlt'
            rw [Fin.lt_def, hnext, hk_val] at hdesc; omega
    intro j hj
    have hj1 : 1 ≤ (j : ℕ) :=
      Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext (by rw [Fin.val_zero]; exact h))
    have heq := hind (d - 1 - (j : ℕ)) j hj1 (by have := j.isLt; omega)
    omega
  have hc₀ : c₀ = (ω.symm 0).toVertex := by simp [c₀, hσ0]
  rw [← hc₀]; exact ⟨hT_eq, fun v hv ↦ (hstar_adj v hv).2, hσ0, hσ_tail⟩

private lemma iso_starGraph_zero_iff_exists_eq_starGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hpos : 0 < Fintype.card V) :
    Nonempty (G ≃g SimpleGraph.starGraph (⟨0, hpos⟩ : Fin (Fintype.card V))) ↔
      ∃ c : V, G = SimpleGraph.starGraph c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ⟩; refine ⟨φ.symm ⟨0, hpos⟩, ?_⟩
    ext a b
    rw [← φ.map_rel_iff, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have h1 : φ a = ⟨0, hpos⟩ ↔ a = φ.symm ⟨0, hpos⟩ :=
      ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
    have h2 : φ b = ⟨0, hpos⟩ ↔ b = φ.symm ⟨0, hpos⟩ :=
      ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
    rw [h1, h2]
  · rintro ⟨c, rfl⟩
    let _ : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
    let e : V ≃ Fin (Fintype.card V) :=
      (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V c) ⟨0, hpos⟩)
    have hec : e c = ⟨0, hpos⟩ := by simp [e]
    refine ⟨⟨e, fun {a b} ↦ ?_⟩⟩
    rw [SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj, ← hec]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- If a linear extension $\sigma$ of an acyclic orientation of a tree $T$ on $d \ge 2$ vertices
attains $\mathrm{maj}(\sigma) = \binom{d}{2} - 1$, then $T$ is isomorphic to the star graph
`SimpleGraph.starGraph 0` on `Fin d` (`rem:starleadingcoeff`). -/
theorem eq_starGraph_of_majorIndex_eq_choose_two_sub_one {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V)
    (ρ : T.AcyclicOrientation) (ω : ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : Order.IsNaturalLabeling ω) {σ : Equiv.Perm (Fin (Fintype.card V))}
    (hσ : σ ∈ Order.jordanHolderSet ρ.InducedPoset ω)
    (hmaj : σ.majorIndex = (Fintype.card V).choose 2 - 1) :
    Nonempty (T ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ : Fin (Fintype.card V))) := by
  have hchar := eq_starGraph_and_outward_of_majorIndex_eq T hT hd ρ ω hω hσ hmaj
  exact (iso_starGraph_zero_iff_exists_eq_starGraph T _).mpr ⟨_, hchar.1⟩

private lemma exists_perm_jordanHolderSet_finCard {V : Type*} [Fintype V]
    {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    {σ : Equiv.Perm (Fin (Fintype.card ρ.InducedPoset))}
    (hσ : σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset)) :
    ∃ (ω : ρ.InducedPoset ≃ Fin (Fintype.card V)) (σ' : Equiv.Perm (Fin (Fintype.card V))),
      Order.IsNaturalLabeling ω ∧ σ' ∈ Order.jordanHolderSet ρ.InducedPoset ω ∧
      σ'.majorIndex = σ.majorIndex := by
  have hc := Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)
  let fc := finCongr hc
  have hfc_val (a : Fin (Fintype.card ρ.InducedPoset)) : (fc a : ℕ) = (a : ℕ) := Fin.val_cast hc a
  have hfc_sval (b : Fin (Fintype.card V)) : (fc.symm b : ℕ) = (b : ℕ) :=
    Fin.val_cast hc.symm b
  have hfc_lt {a b : Fin (Fintype.card ρ.InducedPoset)} : fc a < fc b ↔ a < b := by
    rw [Fin.lt_def, Fin.lt_def, hfc_val, hfc_val]
  let ω := (Order.naturalLabeling ρ.InducedPoset).trans fc
  let σ' := Equiv.permCongr fc σ
  refine ⟨ω, σ', fun _ _ hxy ↦
    hfc_lt.mpr (Order.isNaturalLabeling_naturalLabeling ρ.InducedPoset hxy), ?_, ?_⟩
  · rw [Order.mem_jordanHolderSet] at hσ ⊢
    intro i j hij
    have hsymm : ∀ x, σ'.symm (ω x) = fc (σ.symm (Order.naturalLabeling ρ.InducedPoset x)) :=
      fun x ↦ by rw [Equiv.symm_apply_eq]; simp [σ', ω, Equiv.permCongr_apply]
    rw [hsymm, hsymm, hfc_lt]; exact hσ hij
  · rw [Equiv.Perm.majorIndex_def, Equiv.Perm.majorIndex_def]; symm
    refine Finset.sum_bij (fun i _ ↦ fc i) ?_ (fun _ _ _ _ h ↦ fc.injective h) ?_
      fun i _ ↦ by rw [hfc_val]
    · intro i hi; rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hi ⊢
      obtain ⟨hlt, hdesc⟩ := hi
      have hlt' : (fc i : ℕ) + 1 < Fintype.card V := by rw [hfc_val, ← hc]; exact hlt
      have hsucc : (⟨(fc i : ℕ) + 1, hlt'⟩ : Fin (Fintype.card V)) =
          fc ⟨(i : ℕ) + 1, hlt⟩ := Fin.ext (by simp [hfc_val])
      refine ⟨hlt', ?_⟩; rw [hsucc]; simpa [σ', Equiv.permCongr_apply, hfc_lt] using hdesc
    · intro j hj; rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hj
      obtain ⟨hlt, hdesc⟩ := hj
      refine ⟨fc.symm j, ?_, fc.apply_symm_apply j⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      have hlt' : (fc.symm j : ℕ) + 1 < Fintype.card ρ.InducedPoset := by
        rw [hfc_sval, hc]; exact hlt
      have hsucc : fc ⟨(fc.symm j : ℕ) + 1, hlt'⟩ = ⟨(j : ℕ) + 1, hlt⟩ :=
        Fin.ext (by simp [hfc_val, hfc_sval])
      refine ⟨hlt', hfc_lt.mp ?_⟩
      have h1 : fc (σ (fc.symm j)) = σ' j := by simp [σ', Equiv.permCongr_apply]
      have h2 : fc (σ ⟨(fc.symm j : ℕ) + 1, hlt'⟩) = σ' ⟨(j : ℕ) + 1, hlt⟩ := by
        simpa [σ', Equiv.permCongr_apply] using congrArg σ' hsucc
      rw [h1, h2]; exact hdesc

/-- Degree upper bound $\deg(\mathrm{leadCoeffPoly}(T)) \le \binom{d}{2} - 1$ for every tree $T$
on $d \ge 2$ vertices. -/
theorem natDegree_leadCoeffPoly_le_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V) :
    (leadCoeffPoly T).natDegree ≤ (Fintype.card V).choose 2 - 1 := by
  rw [leadCoeffPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ρ _ ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ hσ ↦ ?_
  obtain ⟨ω, σ', hω, hσ', hmaj⟩ := exists_perm_jordanHolderSet_finCard ρ hσ
  exact (Polynomial.natDegree_X_pow_le _).trans
    (hmaj ▸ majorIndex_le_choose_two_sub_one_of_isTree T hT hd ρ ω hω hσ')

/-- For any star graph `SimpleGraph.starGraph c` on $d \ge 2$ vertices,
$\deg(\mathrm{leadCoeffPoly}(\mathrm{starGraph}\, c)) = \binom{d}{2} - 1$ (`rem:starleadingcoeff`).
-/
theorem natDegree_leadCoeffPoly_starGraph {V : Type*} [Fintype V] (c : V)
    (hd : 2 ≤ Fintype.card V) :
    (leadCoeffPoly (SimpleGraph.starGraph c)).natDegree = (Fintype.card V).choose 2 - 1 := by
  classical
  refine le_antisymm
    (natDegree_leadCoeffPoly_le_of_isTree _ (SimpleGraph.isTree_starGraph c) hd) ?_
  let d := Fintype.card V
  have hd_le : 2 ≤ d := hd
  let _ : NeZero d := ⟨by omega⟩
  let e : V ≃ Fin d := (Fintype.equivFin V).trans (Equiv.swap (Fintype.equivFin V c) 0)
  have hec : e c = 0 := by simp [e]
  let ρ₀ : (SimpleGraph.starGraph c).AcyclicOrientation :=
    SimpleGraph.AcyclicOrientation.ofHeight (SimpleGraph.starGraph c)
      (fun v ↦ if v = c then (0 : ℕ) else 1) fun u v huv ↦ by
      rw [SimpleGraph.starGraph_adj] at huv
      rcases huv.2 with rfl | rfl
      · exact Or.inl (by simp [huv.1.symm])
      · exact Or.inr (by simp [huv.1])
  have hρ₀_adj : ∀ u v : V, ρ₀.toDigraph.Adj u v ↔ u = c ∧ v ≠ c := fun u v ↦ by
    rw [SimpleGraph.AcyclicOrientation.ofHeight_adj_iff, SimpleGraph.starGraph_adj]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ h2.symm, Or.inl h1⟩, by simp [h1, h2]⟩⟩
    rintro ⟨⟨hne, rfl | rfl⟩, hlt⟩
    · exact ⟨rfl, hne.symm⟩
    · simp [hne] at hlt
  let ω₀ : ρ₀.InducedPoset ≃ Fin d :=
    (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ₀).trans e
  have hreach : ∀ {a b : V}, Relation.TransGen ρ₀.toDigraph.Adj a b → a = c ∧ b ≠ c := by
    intro a b hab; induction hab with
    | single h => exact (hρ₀_adj _ _).mp h
    | tail _ h ih => exact ⟨ih.1, ((hρ₀_adj _ _).mp h).2⟩
  have hω₀ : Order.IsNaturalLabeling ω₀ := fun x y hxy ↦ by
    obtain ⟨hx, hy⟩ := hreach ((SimpleGraph.AcyclicOrientation.InducedPoset.lt_iff).mp hxy)
    have hx0 : ω₀ x = 0 := by simp [ω₀, hx, hec]
    have hy0 : ω₀ y ≠ 0 := fun h ↦ hy (e.injective (by simpa [ω₀, hec] using h))
    rw [hx0]; exact Fin.pos_iff_ne_zero.mpr hy0
  let ω : ∀ ρ : (SimpleGraph.starGraph c).AcyclicOrientation, ρ.InducedPoset ≃ Fin d := fun ρ ↦
    if h : ρ = ρ₀ then h ▸ ω₀
    else (Order.naturalLabeling ρ.InducedPoset).trans
      (finCongr (Fintype.card_congr (SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex ρ)))
  have hω : ∀ ρ : (SimpleGraph.starGraph c).AcyclicOrientation, Order.IsNaturalLabeling (ω ρ) := by
    intro ρ; by_cases h : ρ = ρ₀
    · subst h; simpa [ω] using hω₀
    · dsimp only [ω]; rw [dite_eq_right h]; intro x y hxy
      rw [Equiv.trans_apply, Equiv.trans_apply, finCongr_apply, finCongr_apply, Fin.lt_def,
        Fin.val_cast, Fin.val_cast, ← Fin.lt_def]
      exact Order.isNaturalLabeling_naturalLabeling ρ.InducedPoset hxy
  let f : Fin d → Fin d := fun j ↦ if h : j = 0 then 0 else
    ⟨d - (j : ℕ), by have := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h); omega⟩
  have hf_inv : Function.Involutive f := fun j ↦ by
    by_cases h : j = 0
    · subst h; simp [f]
    · have hj : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h)
      have hne : (⟨d - (j : ℕ), by omega⟩ : Fin d) ≠ 0 := fun h0 ↦ by
        have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp at hv
        have := j.isLt; omega
      dsimp only [f]; rw [dite_eq_right h, dite_eq_right hne]
      exact Fin.ext (by dsimp; have := j.isLt; omega)
  let σ₀ : Equiv.Perm (Fin d) := ⟨f, f, hf_inv, hf_inv⟩
  have hσ₀_mem : σ₀ ∈ Order.jordanHolderSet ρ₀.InducedPoset (ω ρ₀) := by
    dsimp only [ω]; rw [dite_eq_left rfl, Order.mem_jordanHolderSet]
    intro x y hxy
    obtain ⟨hx, hy⟩ := hreach ((SimpleGraph.AcyclicOrientation.InducedPoset.lt_iff).mp hxy)
    have hx0 : ω₀ x = 0 := by simp [ω₀, hx, hec]
    have hy0 : ω₀ y ≠ 0 := fun h ↦ hy (e.injective (by simpa [ω₀, hec] using h))
    change f (ω₀ x) < f (ω₀ y)
    have hfy : f (ω₀ y) ≠ 0 := by
      dsimp only [f]; rw [dite_eq_right hy0]; intro h; have hv := congrArg Fin.val h
      rw [Fin.val_zero] at hv; dsimp at hv; have := (ω₀ y).isLt; omega
    dsimp only [f]; rw [hx0, dite_eq_left rfl]; exact Fin.pos_iff_ne_zero.mpr hfy
  have hσ₀_asc : σ₀.ascentSet = {0} := by
    ext i; rw [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨hi, hlt⟩; by_contra hi0
      have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
      have hsucc : (⟨(i : ℕ) + 1, hi⟩ : Fin d) ≠ 0 := fun h0 ↦ by
        have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp at hv; omega
      change f i < f ⟨(i : ℕ) + 1, hi⟩ at hlt
      dsimp only [f] at hlt; rw [dite_eq_right hi0, dite_eq_right hsucc, Fin.lt_def] at hlt
      dsimp at hlt; omega
    · subst h
      refine ⟨by rw [Fin.val_zero]; omega, ?_⟩
      have hne1 : (⟨1, by omega⟩ : Fin d) ≠ 0 := fun h0 ↦ by
        have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp at hv; omega
      change f 0 < f ⟨1, by omega⟩
      dsimp only [f]; rw [dite_eq_left rfl, dite_eq_right hne1, Fin.lt_def, Fin.val_zero]; dsimp
      omega
  have hσ₀_maj : σ₀.majorIndex = d.choose 2 - 1 := by
    have hsum := Equiv.Perm.majorIndex_add_ascentIndexSum σ₀
    have hasc : σ₀.ascentIndexSum = 1 := by
      simp [Equiv.Perm.ascentIndexSum_def, hσ₀_asc]
    omega
  have hcoeff_ne : (leadCoeffPoly (SimpleGraph.starGraph c)).coeff (d.choose 2 - 1) ≠ 0 := by
    rw [leadCoeffPoly_eq_sum_of_isNaturalLabeling (SimpleGraph.starGraph c) ω hω]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    have hterm : 1 ≤ ∑ σ ∈ Order.jordanHolderSet ρ₀.InducedPoset (ω ρ₀),
        if d.choose 2 - 1 = σ.majorIndex then (1 : ℕ) else 0 := by
      simpa [hσ₀_maj] using Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin d) ↦
        if d.choose 2 - 1 = σ.majorIndex then (1 : ℕ) else 0) (fun _ _ ↦ Nat.zero_le _) hσ₀_mem
    have hsum := Finset.single_le_sum (f := fun ρ : (SimpleGraph.starGraph c).AcyclicOrientation ↦
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ),
          if d.choose 2 - 1 = σ.majorIndex then (1 : ℕ) else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ₀)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (hterm.trans hsum))
  exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

/-- A finite tree $T$ on $d \ge 2$ vertices satisfies $\deg(\mathrm{leadCoeffPoly}(T)) =
\binom{d}{2} - 1$ if and only if $T$ is isomorphic to the star graph
`SimpleGraph.starGraph 0` on `Fin d` (`rem:starleadingcoeff`). -/
theorem natDegree_leadCoeffPoly_eq_iff_iso_star {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (hd : 2 ≤ Fintype.card V) :
    (leadCoeffPoly T).natDegree = (Fintype.card V).choose 2 - 1 ↔
      Nonempty (T ≃g SimpleGraph.starGraph
        (⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ : Fin (Fintype.card V))) := by
  rw [iso_starGraph_zero_iff_exists_eq_starGraph]
  constructor
  · intro hdeg
    have hcoeff : (leadCoeffPoly T).coeff ((Fintype.card V).choose 2 - 1) ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr (leadCoeffPoly_ne_zero T)
    rw [leadCoeffPoly_def] at hcoeff
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoeff
    by_contra hnot; apply hcoeff
    refine Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [ite_eq_right_iff]; intro hmaj; exfalso; apply hnot
    obtain ⟨ω, σ', hω, hσ', hmaj_eq⟩ := exists_perm_jordanHolderSet_finCard ρ hσ
    exact ⟨_, (eq_starGraph_and_outward_of_majorIndex_eq T hT hd ρ ω hω hσ'
      (hmaj_eq.trans hmaj.symm)).1⟩
  · rintro ⟨c, rfl⟩; exact natDegree_leadCoeffPoly_starGraph c hd

/-- Strict degree separation: if $T_1$ is a star tree and $T_2$ is a non-star tree on the same
number $d \ge 2$ of vertices, then $\deg(\mathrm{leadCoeffPoly}(T_2)) <
\deg(\mathrm{leadCoeffPoly}(T_1))$ (`rem:starleadingcoeff`). -/
theorem natDegree_leadCoeffPoly_lt_of_isTree_of_not_iso_star {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hd : 2 ≤ Fintype.card V₁)
    (hstar : Nonempty (T₁ ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ : Fin (Fintype.card V₁))))
    (hnot : IsEmpty (T₂ ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) (hcard ▸ hd)⟩ : Fin (Fintype.card V₂)))) :
    (leadCoeffPoly T₂).natDegree < (leadCoeffPoly T₁).natDegree := by
  have hdeg₁ := (natDegree_leadCoeffPoly_eq_iff_iso_star T₁ hT₁ hd).mpr hstar
  have hle₂ := natDegree_leadCoeffPoly_le_of_isTree T₂ hT₂ (hcard ▸ hd)
  have hne₂ : (leadCoeffPoly T₂).natDegree ≠ (Fintype.card V₂).choose 2 - 1 := fun heq ↦ by
    obtain ⟨φ⟩ := (natDegree_leadCoeffPoly_eq_iff_iso_star T₂ hT₂ (hcard ▸ hd)).mp heq
    exact hnot.false φ
  rw [hcard] at hdeg₁
  omega

/-- Strict degree separation for the full polynomial numerator of $[d]_q! \, c_T^{\mathbf{1}}(q)$
(`rem:starleadingcoeff`). -/
theorem natDegree_qFactorialMulLeadCoeffPoly_lt_of_isTree_of_not_iso_star {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hd : 2 ≤ Fintype.card V₁)
    (hstar : Nonempty (T₁ ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) hd⟩ : Fin (Fintype.card V₁))))
    (hnot : IsEmpty (T₂ ≃g SimpleGraph.starGraph
      (⟨0, Nat.lt_of_lt_of_le (by decide) (hcard ▸ hd)⟩ : Fin (Fintype.card V₂)))) :
    (Polynomial.X ^ Fintype.card V₂ * (leadCoeffPoly T₂).map (Nat.castRingHom ℚ)).natDegree <
      (Polynomial.X ^ Fintype.card V₁ * (leadCoeffPoly T₁).map (Nat.castRingHom ℚ)).natDegree := by
  have hne₁ : (leadCoeffPoly T₁).map (Nat.castRingHom ℚ) ≠ 0 := fun h ↦ leadCoeffPoly_ne_zero T₁
    (Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective (by simpa using h))
  have hne₂ : (leadCoeffPoly T₂).map (Nat.castRingHom ℚ) ≠ 0 := fun h ↦ leadCoeffPoly_ne_zero T₂
    (Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective (by simpa using h))
  rw [Polynomial.natDegree_X_pow_mul _ hne₁, Polynomial.natDegree_X_pow_mul _ hne₂,
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective,
    Polynomial.natDegree_map_eq_of_injective Nat.cast_injective, hcard]
  have hlt := natDegree_leadCoeffPoly_lt_of_isTree_of_not_iso_star T₁ T₂ hT₁ hT₂ hcard hd hstar hnot
  omega

private lemma eval_const_chromaticMvPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℚ) (n : ℕ) :
    MvPolynomial.eval (fun _ : Fin n ↦ q) (chromaticMvPoly G ℚ n) =
      (Fintype.card (G.Coloring (Fin n)) : ℚ) * q ^ Fintype.card V := by
  rw [chromaticMvPoly_def, map_sum]
  simp only [map_prod, MvPolynomial.eval_X, Finset.prod_const, Finset.card_univ, Finset.sum_const,
    nsmul_eq_mul]

/-- Two graphs with equal chromatic symmetric function $X_{G_1} = X_{G_2}$ over $\mathbb{Q}$ have
the same number of vertices. -/
theorem card_eq_of_chromaticSymm_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hcs : chromaticSymm ℚ G₁ = chromaticSymm ℚ G₂) :
    Fintype.card V₁ = Fintype.card V₂ := by
  let n : ℕ := Fintype.card V₁ + Fintype.card V₂
  have hspec : chromaticMvPoly G₁ ℚ n = chromaticMvPoly G₂ ℚ n := by
    simpa [specialization_chromaticSymm] using
      congrArg (TauCeti.SymmetricFunction.specialization ℚ n) hcs
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℚ))) hspec
  have h2 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ (2 : ℚ))) hspec
  rw [eval_const_chromaticMvPoly, eval_const_chromaticMvPoly,
    one_pow, one_pow, mul_one, mul_one] at h1
  rw [eval_const_chromaticMvPoly, eval_const_chromaticMvPoly, h1] at h2
  have hcol1 : 0 < Fintype.card (G₁.Coloring (Fin n)) := Fintype.card_pos_iff.mpr ⟨by
    let f : V₁ ↪ Fin n := (Fintype.equivFin V₁).toEmbedding.trans
      ⟨Fin.castAdd (Fintype.card V₂), Fin.castAdd_injective _ _⟩
    exact SimpleGraph.Coloring.mk f fun hadj ↦ f.injective.ne hadj.ne⟩
  have hne : (Fintype.card (G₂.Coloring (Fin n)) : ℚ) ≠ 0 := by
    rw [← h1]; exact Nat.cast_ne_zero.mpr hcol1.ne'
  have hpowN : (2 : ℕ) ^ Fintype.card V₁ = (2 : ℕ) ^ Fintype.card V₂ := by
    exact_mod_cast mul_left_cancel₀ hne h2
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpowN

private lemma map_chromaticMvPoly_rat {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    MvPolynomial.map (algebraMap ℚ (RatFunc ℚ)) (chromaticMvPoly G ℚ n) =
      chromaticMvPoly G (RatFunc ℚ) n := by
  rw [chromaticMvPoly_def, chromaticMvPoly_def, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

private lemma qChromaticCount_one_eq_eval_chromaticMvPoly {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) :
    qChromaticCount G (fun _ ↦ 1) ratFuncQ n =
      MvPolynomial.eval (fun i : Fin n ↦ ratFuncQ ^ ((i : ℕ) + 1))
        (chromaticMvPoly G (RatFunc ℚ) n) := by
  rw [← specialization_chromaticSymm (RatFunc ℚ) G n,
    eval_principal_chromaticSymm G ratFuncQ n, qChromaticOneCount_def, qChromaticCount_def]
  simp

/-- Two graphs with equal chromatic symmetric function $X_{G_1} = X_{G_2}$ over $\mathbb{Q}$ have
equal unweighted $q$-chromatic polynomials and equal leading coefficients. -/
theorem qChromaticLeadCoeff_one_eq_of_chromaticSymm_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hcs : chromaticSymm ℚ G₁ = chromaticSymm ℚ G₂) :
    qChromaticLeadCoeff G₁ (fun _ ↦ 1) = qChromaticLeadCoeff G₂ (fun _ ↦ 1) := by
  have heval : ∀ n : ℕ,
      (qChromaticPoly G₁ (fun _ ↦ 1)).eval (ratFuncQInt n) =
        (qChromaticPoly G₂ (fun _ ↦ 1)).eval (ratFuncQInt n) := fun n ↦ by
    rw [qChromaticPoly_eval_ratFuncQInt G₁ fun _ ↦ Nat.one_pos,
      qChromaticPoly_eval_ratFuncQInt G₂ fun _ ↦ Nat.one_pos]
    have hspec : chromaticMvPoly G₁ (RatFunc ℚ) n = chromaticMvPoly G₂ (RatFunc ℚ) n := by
      rw [← map_chromaticMvPoly_rat G₁ n, ← map_chromaticMvPoly_rat G₂ n]
      have h := congrArg (TauCeti.SymmetricFunction.specialization ℚ n) hcs
      simp only [specialization_chromaticSymm] at h; rw [h]
    rw [qChromaticCount_one_eq_eval_chromaticMvPoly G₁ n,
      qChromaticCount_one_eq_eval_chromaticMvPoly G₂ n, hspec]
  rw [qChromaticLeadCoeff_def, qChromaticLeadCoeff_def, eq_of_eval_ratFuncQInt_eq_nat heval]
  simp [card_eq_of_chromaticSymm_eq G₁ G₂ hcs]

/-- Two graphs with equal chromatic symmetric function $X_{G_1} = X_{G_2}$ over $\mathbb{Q}$ have
equal `leadCoeffPoly` polynomials. -/
theorem leadCoeffPoly_eq_of_chromaticSymm_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (hcs : chromaticSymm ℚ G₁ = chromaticSymm ℚ G₂) :
    leadCoeffPoly G₁ = leadCoeffPoly G₂ := by
  have hcard := card_eq_of_chromaticSymm_eq G₁ G₂ hcs
  have h1 := ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G₁
  have h2 := ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G₂
  rw [← hcard, ← qChromaticLeadCoeff_one_eq_of_chromaticSymm_eq G₁ G₂ hcs, h1] at h2
  exact Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    (RatFunc.algebraMap_injective ℚ (mul_left_cancel₀ (pow_ne_zero _ ratFuncQ_ne_zero) h2))

/-- Stanley's chromatic symmetric function distinguishes stars among trees (`rem:starleadingcoeff`):
if $T_1$ and $T_2$ are trees with $X_{T_1} = X_{T_2}$ and $T_1$ is a star, then $T_2$ is also a
star on the same number of vertices. -/
theorem chromaticSymm_distinguishes_stars {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hstar : Nonempty (T₁ ≃g SimpleGraph.starGraph
      (⟨0, Fintype.card_pos_iff.mpr hT₁.nonempty⟩ : Fin (Fintype.card V₁))))
    (hcs : chromaticSymm ℚ T₁ = chromaticSymm ℚ T₂) :
    Fintype.card V₁ = Fintype.card V₂ ∧
      Nonempty (T₂ ≃g SimpleGraph.starGraph
        (⟨0, Fintype.card_pos_iff.mpr hT₂.nonempty⟩ : Fin (Fintype.card V₂))) := by
  have hcard := card_eq_of_chromaticSymm_eq T₁ T₂ hcs
  refine ⟨hcard, ?_⟩
  have hpos : 1 ≤ Fintype.card V₂ := @Fintype.card_pos _ _ hT₂.nonempty
  rcases Nat.eq_or_lt_of_le hpos with hd1 | hd2
  · have hsub : ∀ a b : V₂, a = b := Fintype.card_le_one_iff.mp hd1.symm.le
    refine ⟨⟨Fintype.equivFin V₂, fun {a b} ↦ ?_⟩⟩
    obtain rfl : a = b := hsub a b
    simp
  · have hd2' : 2 ≤ Fintype.card V₁ := by omega
    have hdeg1 := (natDegree_leadCoeffPoly_eq_iff_iso_star T₁ hT₁ hd2').mpr hstar
    have hdeg2 : (leadCoeffPoly T₂).natDegree = (Fintype.card V₂).choose 2 - 1 := by
      rw [← leadCoeffPoly_eq_of_chromaticSymm_eq T₁ T₂ hcs, hdeg1, hcard]
    exact (natDegree_leadCoeffPoly_eq_iff_iso_star T₂ hT₂ (hcard ▸ hd2')).mp hdeg2

/-- Non-vacuity witness on `Fin 4`: $P_4$ is not isomorphic to the $4$-vertex star $K_{1,3}$. -/
theorem isEmpty_iso_examplePath4_starGraph4 :
    IsEmpty (examplePath4 ≃g SimpleGraph.starGraph (0 : Fin 4)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hadj : ∀ k : Fin 4, k ≠ 0 → (SimpleGraph.pathGraph 4).Adj (φ.symm 0) (φ.symm k) := by
    intro k hk; rw [← examplePath4_def, φ.symm.map_adj_iff, SimpleGraph.starGraph_adj]
    exact ⟨hk.symm, Or.inl rfl⟩
  have hnod : ∀ u a b c : Fin 4, ¬ ((SimpleGraph.pathGraph 4).Adj u a ∧
      (SimpleGraph.pathGraph 4).Adj u b ∧ (SimpleGraph.pathGraph 4).Adj u c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) := by decide
  exact hnod (φ.symm 0) (φ.symm 1) (φ.symm 2) (φ.symm 3)
    ⟨hadj 1 (by decide), hadj 2 (by decide), hadj 3 (by decide),
      φ.symm.injective.ne (by decide), φ.symm.injective.ne (by decide),
      φ.symm.injective.ne (by decide)⟩

/-- Concrete $d = 4$ degree separation witness (`rem:starleadingcoeff`):
$\deg(\mathrm{leadCoeffPoly}(P_4)) < \deg(\mathrm{leadCoeffPoly}(K_{1,3}))$. -/
theorem natDegree_leadCoeffPoly_examplePath4_lt_exampleStar4 :
    (leadCoeffPoly examplePath4).natDegree < (leadCoeffPoly exampleStar4).natDegree := by
  have hstar : Nonempty (exampleStar4 ≃g SimpleGraph.starGraph
      (⟨0, by decide⟩ : Fin (Fintype.card (Fin 4)))) :=
    ⟨⟨finCongr (Fintype.card_fin 4).symm, fun {a b} ↦ by
      simp only [exampleStar4_def, SimpleGraph.starGraph_adj, finCongr_apply, Fin.ext_iff,
        Fin.val_cast, Fin.val_zero]; rfl⟩⟩
  exact natDegree_leadCoeffPoly_lt_of_isTree_of_not_iso_star exampleStar4 examplePath4
    isTree_exampleStar4 isTree_examplePath4 rfl (by decide)
    hstar isEmpty_iso_examplePath4_starGraph4

/-- Concrete $d = 4$ chromatic symmetric distinction witness:
$X_{P_4} \ne X_{K_{1,3}}$ over $\mathbb{Q}$. -/
theorem chromaticSymm_examplePath4_ne_exampleStar4 :
    chromaticSymm ℚ examplePath4 ≠ chromaticSymm ℚ exampleStar4 := by
  intro h
  have hstar : Nonempty (exampleStar4 ≃g SimpleGraph.starGraph
      (⟨0, by decide⟩ : Fin (Fintype.card (Fin 4)))) :=
    ⟨⟨finCongr (Fintype.card_fin 4).symm, fun {a b} ↦ by
      simp only [exampleStar4_def, SimpleGraph.starGraph_adj, finCongr_apply, Fin.ext_iff,
        Fin.val_cast, Fin.val_zero]; rfl⟩⟩
  obtain ⟨_, ⟨φ⟩⟩ := chromaticSymm_distinguishes_stars exampleStar4 examplePath4
    isTree_exampleStar4 isTree_examplePath4 hstar h.symm
  exact isEmpty_iso_examplePath4_starGraph4.false φ

end StarMaximality

end Papers.arxiv_2403_19573
