module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01468.SpectralMapping

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Arc Decomposition and Component Formula on $A^{\mathrm{inv}}$

Formalizes the $(3k + 2)$-dimensional invariant arc partition $A^{\mathrm{inv}}$, its orthonormal
basis $\{\ket{\mathcal{W}}\}_{\mathcal{W} \in A^{\mathrm{inv}}}$, the expansion of the initial
state $\ket{\psi_0}$, and the component formula on $A^{\mathrm{inv}}$ (Lemma 1)
from Section 4 (lines 519–701 and 988–997) of Taisuke Hosaka and Etsuo
Segawa, *Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `Papers.arxiv_2411_01468.InvArcClass`, `Papers.arxiv_2411_01468.card_invArcClass`,
  `Papers.arxiv_2411_01468.invArcClassOfDart`, `Papers.arxiv_2411_01468.invArcSet`,
  `Papers.arxiv_2411_01468.card_invArcSet`, `Papers.arxiv_2411_01468.invArcBasisVec`,
  `Papers.arxiv_2411_01468.invArcBasisVec_orthonormal`,
  `Papers.arxiv_2411_01468.initialState_eq_sum_invArcBasisVec`
- `Papers.arxiv_2411_01468.invArcOriginIdx`, `Papers.arxiv_2411_01468.invArcTermIdx`,
  `Papers.arxiv_2411_01468.invArcNormWeight`,
  `Papers.arxiv_2411_01468.smtDartState_inner_invArcBasisVec`

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 519–701 and 988–997):
- Invariant arc partition $A^{\mathrm{inv}}$ of cardinality $3k + 2$, orthonormal basis, and
  expansion of $\ket{\psi_0}$: `InvArcClass`, `card_invArcClass`, `invArcClassOfDart`,
  `invArcSet`, `card_invArcSet`, `invArcBasisVec`, `invArcBasisVec_orthonormal`,
  `initialState_eq_sum_invArcBasisVec`.
- Component formula $\psi_{\pm \theta}(\mathcal{W})$ (Lemma 1): `invArcOriginIdx`,
  `invArcTermIdx`, `invArcNormWeight`, `smtDartState_inner_invArcBasisVec`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2411_01468

/-! ### 1. Invariant Arc Partition $A^{\mathrm{inv}}$ and Orthonormal Basis -/

/-- The $3k + 2$ invariant arc classes partitioning $A(J(n, k) \wedge_{v^*} S_m)$:
- `loop j` ($\mathcal{A}_{j+1}$): arcs inside shell $X_{j+1}$ ($0 \le j < k$),
- `forward j` ($\mathcal{B}_j$): arcs from shell $X_j$ to $X_{j+1}$ ($0 \le j < k$),
- `backward j` ($\mathcal{C}_{j+1}$): arcs from shell $X_{j+1}$ to $X_j$ ($0 \le j < k$),
- `starIn` ($S_+$): arcs from star leaves $V_S$ to $v^*$,
- `starOut` ($S_-$): arcs from $v^*$ to star leaves $V_S$. -/
inductive InvArcClass (k : ℕ)
  | loop (j : Fin k)
  | forward (j : Fin k)
  | backward (j : Fin k)
  | starIn
  | starOut
  deriving DecidableEq

/-- Equivalence between `InvArcClass k` and `(Fin k ⊕ Fin k) ⊕ (Fin k ⊕ (Unit ⊕ Unit))`. -/
def invArcClassEquiv (k : ℕ) : InvArcClass k ≃ (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ (Unit ⊕ Unit)) where
  toFun
    | .loop j => .inl (.inl j)
    | .forward j => .inl (.inr j)
    | .backward j => .inr (.inl j)
    | .starIn => .inr (.inr (.inl ()))
    | .starOut => .inr (.inr (.inr ()))
  invFun
    | .inl (.inl j) => .loop j
    | .inl (.inr j) => .forward j
    | .inr (.inl j) => .backward j
    | .inr (.inr (.inl ())) => .starIn
    | .inr (.inr (.inr ())) => .starOut
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (j | j) | (j | (u | u)) <;> rfl

instance instFintypeInvArcClass (k : ℕ) : Fintype (InvArcClass k) :=
  Fintype.ofEquiv _ (invArcClassEquiv k).symm

/-- The invariant arc partition $A^{\mathrm{inv}}$ has cardinality $3k + 2$. -/
theorem card_invArcClass (k : ℕ) : Fintype.card (InvArcClass k) = 3 * k + 2 := by
  rw [Fintype.card_congr (invArcClassEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Classification map assigning each dart of $J(n, k) \wedge_{v^*} S_m$ to its unique
invariant arc class in $A^{\mathrm{inv}}$. -/
def invArcClassOfDart (n k m : ℕ) (vStar : JohnsonVertex n k) (hk : 1 ≤ k)
    (a : (johnsonStarGraph n k m vStar).Dart) : InvArcClass k :=
  match a.fst, a.snd with
  | .inl u, .inl w =>
      let ju := k - (u.1 ∩ vStar.1).card
      let jw := k - (w.1 ∩ vStar.1).card
      if h1 : ju = jw ∧ 1 ≤ ju then .loop ⟨ju - 1, by omega⟩
      else if h2 : jw = ju + 1 ∧ ju < k then .forward ⟨ju, h2.2⟩
      else if h3 : ju = jw + 1 ∧ jw < k then .backward ⟨jw, h3.2⟩
      else .loop ⟨0, hk⟩
  | .inr _, .inl _ => .starIn
  | .inl _, .inr _ => .starOut
  | .inr _, .inr _ => .starIn

/-- The subset of darts in a given invariant arc class $\mathcal{W} \in A^{\mathrm{inv}}$. -/
def invArcSet (n k m : ℕ) (vStar : JohnsonVertex n k) (w : InvArcClass k) :
    Finset (johnsonStarGraph n k m vStar).Dart :=
  match w with
  | .loop j => Finset.univ.filter fun a ↦
      ∃ u v, a.fst = .inl u ∧ a.snd = .inl v ∧
        u ∈ shellJ n k vStar (j.1 + 1) ∧ v ∈ shellJ n k vStar (j.1 + 1)
  | .forward j => Finset.univ.filter fun a ↦
      ∃ u v, a.fst = .inl u ∧ a.snd = .inl v ∧
        u ∈ shellJ n k vStar j.1 ∧ v ∈ shellJ n k vStar (j.1 + 1)
  | .backward j => Finset.univ.filter fun a ↦
      ∃ u v, a.fst = .inl u ∧ a.snd = .inl v ∧
        u ∈ shellJ n k vStar (j.1 + 1) ∧ v ∈ shellJ n k vStar j.1
  | .starIn => Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar))
  | .starOut => Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar))

private lemma johnson_adj_shell_cases {n k : ℕ} (vStar u w : JohnsonVertex n k)
    (hadj : (SimpleGraph.johnsonGraph (Fin n) k).Adj u w) :
    let ju := k - (u.1 ∩ vStar.1).card
    let jw := k - (w.1 ∩ vStar.1).card
    (ju = jw ∧ 1 ≤ ju ∧ ju ≤ k) ∨ (jw = ju + 1 ∧ ju < k) ∨ (ju = jw + 1 ∧ jw < k) := by
  dsimp only
  rw [SimpleGraph.johnsonGraph_adj] at hadj
  have h1 := Finset.card_sdiff_add_card_inter u.1 w.1
  have h2 := Finset.card_sdiff_add_card_inter w.1 u.1
  rw [u.2] at h1
  rw [w.2, Finset.inter_comm w.1 u.1] at h2
  have hsub1 : u.1 ∩ vStar.1 ⊆ (w.1 ∩ vStar.1) ∪ (u.1 \ w.1) := by
    intro x hx; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    by_cases hxw : x ∈ w.1
    · exact Or.inl ⟨hxw, hx.2⟩
    · exact Or.inr ⟨hx.1, hxw⟩
  have hsub2 : w.1 ∩ vStar.1 ⊆ (u.1 ∩ vStar.1) ∪ (w.1 \ u.1) := by
    intro x hx; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    by_cases hxu : x ∈ u.1
    · exact Or.inl ⟨hxu, hx.2⟩
    · exact Or.inr ⟨hx.1, hxu⟩
  have hc1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have hc2 := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  have hle_u : (u.1 ∩ vStar.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
  have hle_w : (w.1 ∩ vStar.1).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq w.2
  by_cases h0 : k - (u.1 ∩ vStar.1).card = 0 ∧ k - (w.1 ∩ vStar.1).card = 0
  · have hu_eq : u = vStar := by
      have : u ∈ shellJ n k vStar 0 := mem_shellJ_iff.mpr (by omega)
      rwa [shellJ_zero, Finset.mem_singleton] at this
    have hw_eq : w = vStar := by
      have : w ∈ shellJ n k vStar 0 := mem_shellJ_iff.mpr (by omega)
      rwa [shellJ_zero, Finset.mem_singleton] at this
    rw [hu_eq, hw_eq, Finset.inter_self, vStar.2] at hadj
    omega
  omega

/-- Membership in `invArcSet` is equivalent to `invArcClassOfDart` taking value `w`. -/
theorem mem_invArcSet_iff_invArcClassOfDart_eq {n k m : ℕ} (hk : 1 ≤ k)
    (vStar : JohnsonVertex n k) (a : (johnsonStarGraph n k m vStar).Dart)
    (w : InvArcClass k) :
    a ∈ invArcSet n k m vStar w ↔ invArcClassOfDart n k m vStar hk a = w := by
  have hadj := a.adj
  cases hf : a.fst with
  | inr i =>
      cases hs : a.snd with
      | inr j => rw [hf, hs] at hadj; cases hadj
      | inl u =>
          rw [hf, hs] at hadj
          have hu : u = vStar := hadj
          cases w <;> simp [invArcSet, invArcClassOfDart, hf, hs, hu]
  | inl u =>
      cases hs : a.snd with
      | inr i =>
          rw [hf, hs] at hadj
          have hu : u = vStar := hadj
          cases w <;> simp [invArcSet, invArcClassOfDart, hf, hs, hu]
      | inl v =>
          rw [hf, hs] at hadj
          have hf' : a.toProd.1 = Sum.inl u := hf
          have hs' : a.toProd.2 = Sum.inl v := hs
          have hcases := johnson_adj_shell_cases vStar u v hadj
          have hle_u : (u.1 ∩ vStar.1).card ≤ k :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
          have hle_v : (v.1 ∩ vStar.1).card ≤ k :=
            (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
          rcases hcases with ⟨heq, h1, h2⟩ | ⟨heq, h1⟩ | ⟨heq, h1⟩
          · have hcls : invArcClassOfDart n k m vStar hk a =
                .loop ⟨k - (u.1 ∩ vStar.1).card - 1, by omega⟩ := by
              simp only [invArcClassOfDart, hf', hs']
              split_ifs <;> first | rfl | omega
            rw [hcls]
            cases w with
            | loop j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  InvArcClass.loop.injEq, Fin.ext_iff]
                omega
            | forward j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  reduceCtorEq, iff_false]
                omega
            | backward j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  reduceCtorEq, iff_false]
                omega
            | starIn => simp [invArcSet, hf']
            | starOut => simp [invArcSet, hs']
          · have hcls : invArcClassOfDart n k m vStar hk a =
                .forward ⟨k - (u.1 ∩ vStar.1).card, h1⟩ := by
              simp only [invArcClassOfDart, hf', hs']
              split_ifs <;> first | rfl | omega
            rw [hcls]
            cases w with
            | loop j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  reduceCtorEq, iff_false]
                omega
            | forward j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  InvArcClass.forward.injEq, Fin.ext_iff]
                omega
            | backward j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  reduceCtorEq, iff_false]
                omega
            | starIn => simp [invArcSet, hf']
            | starOut => simp [invArcSet, hs']
          · have hcls : invArcClassOfDart n k m vStar hk a =
                .backward ⟨k - (v.1 ∩ vStar.1).card, h1⟩ := by
              simp only [invArcClassOfDart, hf', hs']
              split_ifs <;> first | rfl | omega
            rw [hcls]
            cases w with
            | loop j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  reduceCtorEq, iff_false]
                omega
            | forward j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  reduceCtorEq, iff_false]
                omega
            | backward j =>
                simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and, hf', hs',
                  Sum.inl.injEq, exists_and_left, exists_eq_left', mem_shellJ_iff,
                  InvArcClass.backward.injEq, Fin.ext_iff]
                omega
            | starIn => simp [invArcSet, hf']
            | starOut => simp [invArcSet, hs']

/-- Distinct invariant arc classes are pairwise disjoint. -/
theorem invArcSet_pairwiseDisjoint {n k m : ℕ} (hk : 1 ≤ k) (vStar : JohnsonVertex n k)
    {w₁ w₂ : InvArcClass k} (hne : w₁ ≠ w₂) :
    Disjoint (invArcSet n k m vStar w₁) (invArcSet n k m vStar w₂) := by
  refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
  rw [mem_invArcSet_iff_invArcClassOfDart_eq hk] at ha₁ ha₂
  exact ha₁.symm.trans ha₂

/-- The $3k + 2$ invariant arc classes cover all darts of $J(n, k) \wedge_{v^*} S_m$. -/
theorem biUnion_invArcSet_eq_univ {n k m : ℕ} (hk : 1 ≤ k) (vStar : JohnsonVertex n k) :
    (Finset.univ : Finset (InvArcClass k)).biUnion (invArcSet n k m vStar) = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨invArcClassOfDart n k m vStar hk a,
    (mem_invArcSet_iff_invArcClassOfDart_eq hk vStar a _).mpr rfl⟩

private lemma card_shell_darts_eq {n k m : ℕ} (vStar : JohnsonVertex n k) (j₁ j₂ : ℕ)
    [DecidablePred fun a : (johnsonStarGraph n k m vStar).Dart ↦
      ∃ u v, a.fst = Sum.inl u ∧ a.snd = Sum.inl v ∧
        u ∈ shellJ n k vStar j₁ ∧ v ∈ shellJ n k vStar j₂] :
    (Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦
      ∃ u v, a.fst = Sum.inl u ∧ a.snd = Sum.inl v ∧
        u ∈ shellJ n k vStar j₁ ∧ v ∈ shellJ n k vStar j₂).card =
    ∑ u ∈ shellJ n k vStar j₁,
      (Finset.univ.filter fun v ↦
        (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧ v ∈ shellJ n k vStar j₂).card := by
  classical
  let F : Finset ((u : JohnsonVertex n k) × JohnsonVertex n k) :=
    (shellJ n k vStar j₁).sigma fun u ↦
      Finset.univ.filter fun v ↦
        (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧ v ∈ shellJ n k vStar j₂
  have hF : F.card = ∑ u ∈ shellJ n k vStar j₁,
      (Finset.univ.filter fun v ↦
        (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧ v ∈ shellJ n k vStar j₂).card :=
    Finset.card_sigma _ _
  rw [← hF]
  refine Finset.card_bij
    (fun (a : (johnsonStarGraph n k m vStar).Dart) _ ↦
      (⟨match a.fst with | Sum.inl u => u | Sum.inr _ => vStar,
        match a.snd with | Sum.inl v => v | Sum.inr _ => vStar⟩ :
          (u : JohnsonVertex n k) × JohnsonVertex n k))
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨_, u, v, hf, hs, hu, hv⟩ := Finset.mem_filter.mp ha
    have hadj := a.adj; rw [hf, hs] at hadj
    simp only [F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, hf, hs]
    exact ⟨hu, hadj, hv⟩
  · obtain ⟨_, u₁, v₁, hf₁, hs₁, _, _⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨_, u₂, v₂, hf₂, hs₂, _, _⟩ := Finset.mem_filter.mp ha₂
    simp only [hf₁, hs₁, hf₂, hs₂, Sigma.mk.inj_iff, heq_eq_eq] at h
    have h1 : a₁.toProd.1 = a₂.toProd.1 := hf₁.trans ((congrArg Sum.inl h.1).trans hf₂.symm)
    have h2 : a₁.toProd.2 = a₂.toProd.2 := hs₁.trans ((congrArg Sum.inl h.2).trans hs₂.symm)
    exact SimpleGraph.Dart.ext a₁ a₂ (Prod.ext h1 h2)
  · simp only [F, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨⟨((Sum.inl p.1 : JohnsonStarVertex n k m), (Sum.inl p.2 : JohnsonStarVertex n k m)),
      hp.2.1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, p.1, p.2, rfl, rfl, hp.1, hp.2.2⟩, rfl⟩

/-- Exact cardinality of every invariant arc class $\mathcal{W} \in A^{\mathrm{inv}}$. -/
theorem card_invArcSet {n k m : ℕ}
    (vStar : JohnsonVertex n k) (w : InvArcClass k) :
    (invArcSet n k m vStar w).card = match w with
      | .loop j => johnsonA n (j.1 + 1) * (shellJ n k vStar (j.1 + 1)).card
      | .forward j => johnsonB n k j.1 * (shellJ n k vStar j.1).card
      | .backward j => johnsonC (j.1 + 1) * (shellJ n k vStar (j.1 + 1)).card
      | .starIn => m
      | .starOut => m := by
  classical
  cases w with
  | loop j =>
      dsimp only [invArcSet]
      have hcongr : ∀ u ∈ shellJ n k vStar (j.1 + 1),
          (Finset.univ.filter fun v ↦
            (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧
              v ∈ shellJ n k vStar (j.1 + 1)).card = johnsonA n (j.1 + 1) :=
        fun u hu ↦ card_neighbors_in_same_shell vStar u (by omega) hu
      calc (Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦
            ∃ u v, a.fst = .inl u ∧ a.snd = .inl v ∧
              u ∈ shellJ n k vStar (j.1 + 1) ∧ v ∈ shellJ n k vStar (j.1 + 1)).card
          = ∑ u ∈ shellJ n k vStar (j.1 + 1),
              (Finset.univ.filter fun v ↦
                (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧
                  v ∈ shellJ n k vStar (j.1 + 1)).card := by
            convert card_shell_darts_eq vStar (j.1 + 1) (j.1 + 1)
        _ = johnsonA n (j.1 + 1) * (shellJ n k vStar (j.1 + 1)).card := by
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  | forward j =>
      dsimp only [invArcSet]
      have hcongr : ∀ u ∈ shellJ n k vStar j.1,
          (Finset.univ.filter fun v ↦
            (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧
              v ∈ shellJ n k vStar (j.1 + 1)).card = johnsonB n k j.1 :=
        fun u hu ↦ card_neighbors_in_next_shell vStar u (by omega) hu
      calc (Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦
            ∃ u v, a.fst = .inl u ∧ a.snd = .inl v ∧
              u ∈ shellJ n k vStar j.1 ∧ v ∈ shellJ n k vStar (j.1 + 1)).card
          = ∑ u ∈ shellJ n k vStar j.1,
              (Finset.univ.filter fun v ↦
                (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧
                  v ∈ shellJ n k vStar (j.1 + 1)).card := by
            convert card_shell_darts_eq vStar j.1 (j.1 + 1)
        _ = johnsonB n k j.1 * (shellJ n k vStar j.1).card := by
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  | backward j =>
      dsimp only [invArcSet]
      have hcongr : ∀ u ∈ shellJ n k vStar (j.1 + 1),
          (Finset.univ.filter fun v ↦
            (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧
              v ∈ shellJ n k vStar j.1).card = johnsonC (j.1 + 1) := fun u hu ↦ by
        have h := card_neighbors_in_prev_shell vStar u (by omega : 1 ≤ j.1 + 1) (by omega) hu
        simpa only [Nat.add_sub_cancel] using h
      calc (Finset.univ.filter fun a : (johnsonStarGraph n k m vStar).Dart ↦
            ∃ u v, a.fst = .inl u ∧ a.snd = .inl v ∧
              u ∈ shellJ n k vStar (j.1 + 1) ∧ v ∈ shellJ n k vStar j.1).card
          = ∑ u ∈ shellJ n k vStar (j.1 + 1),
              (Finset.univ.filter fun v ↦
                (SimpleGraph.johnsonGraph (Fin n) k).Adj u v ∧
                  v ∈ shellJ n k vStar j.1).card := by
            convert card_shell_darts_eq vStar (j.1 + 1) j.1
        _ = johnsonC (j.1 + 1) * (shellJ n k vStar (j.1 + 1)).card := by
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  | starIn => exact card_starInDarts n k m vStar
  | starOut => exact card_starOutDarts n k m vStar

private lemma card_shellJ_pos_of_le {n k j : ℕ} (h2k : 2 * k + 1 ≤ n) (hj : j ≤ k)
    (vStar : JohnsonVertex n k) :
    0 < (shellJ n k vStar j).card := by
  rw [card_shellJ vStar hj]
  exact Nat.mul_pos (Nat.choose_pos hj) (Nat.choose_pos (by omega))

/-- Every invariant arc class is nonempty when $1 \le k$, $2k + 1 \le n$, and $1 \le m$. -/
theorem card_invArcSet_pos {n k m : ℕ} (h2k : 2 * k + 1 ≤ n) (hm : 1 ≤ m)
    (vStar : JohnsonVertex n k) (w : InvArcClass k) :
    0 < (invArcSet n k m vStar w).card := by
  rw [card_invArcSet vStar w]
  cases w with
  | loop j =>
      have ha : 0 < johnsonA n (j.1 + 1) :=
        Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos ha (card_shellJ_pos_of_le h2k (by omega) vStar)
  | forward j =>
      have hb : 0 < johnsonB n k j.1 :=
        Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos hb (card_shellJ_pos_of_le h2k (by omega) vStar)
  | backward j =>
      have hc : 0 < johnsonC (j.1 + 1) := Nat.pow_pos (by omega)
      exact Nat.mul_pos hc (card_shellJ_pos_of_le h2k (by omega) vStar)
  | starIn => exact hm
  | starOut => exact hm

/-- Orthonormal basis vector
$\ket{\mathcal{W}} = |\mathcal{W}|^{-1/2} \sum_{a \in \mathcal{W}} \ket{a}$ of
$\mathcal{H}_A^{\mathrm{inv}}$ for $\mathcal{W} \in A^{\mathrm{inv}}$. -/
noncomputable def invArcBasisVec (n k m : ℕ) (vStar : JohnsonVertex n k) (w : InvArcClass k) :
    (johnsonStarGraph n k m vStar).Dart → ℂ := fun a ↦
  if a ∈ invArcSet n k m vStar w then
    (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ)⁻¹
  else 0

/-- The $3k + 2$ invariant arc basis states
$\{\ket{\mathcal{W}}\}_{\mathcal{W} \in A^{\mathrm{inv}}}$ are orthonormal in $\mathcal{H}_A$. -/
theorem invArcBasisVec_orthonormal {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (hm : 1 ≤ m)
    (vStar : JohnsonVertex n k) (w₁ w₂ : InvArcClass k) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar w₁ a) * invArcBasisVec n k m vStar w₂ a =
      if w₁ = w₂ then 1 else 0 := by
  by_cases hne : w₁ = w₂
  · subst hne
    simp only [↓reduceIte, invArcBasisVec]
    have hsum : (∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (if a ∈ invArcSet n k m vStar w₁ then
            (Real.sqrt ((invArcSet n k m vStar w₁).card : ℝ) : ℂ)⁻¹ else 0) *
          (if a ∈ invArcSet n k m vStar w₁ then
            (Real.sqrt ((invArcSet n k m vStar w₁).card : ℝ) : ℂ)⁻¹ else 0)) =
        ∑ _a ∈ invArcSet n k m vStar w₁,
          (((invArcSet n k m vStar w₁).card : ℝ) : ℂ)⁻¹ := by
      have hite : ∀ a : (johnsonStarGraph n k m vStar).Dart,
          star (if a ∈ invArcSet n k m vStar w₁ then
              (Real.sqrt ((invArcSet n k m vStar w₁).card : ℝ) : ℂ)⁻¹ else 0) *
            (if a ∈ invArcSet n k m vStar w₁ then
              (Real.sqrt ((invArcSet n k m vStar w₁).card : ℝ) : ℂ)⁻¹ else 0) =
          if a ∈ invArcSet n k m vStar w₁ then
            (((invArcSet n k m vStar w₁).card : ℝ) : ℂ)⁻¹ else 0 := fun a ↦ by
        by_cases ha : a ∈ invArcSet n k m vStar w₁
        · simp only [ha, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        · simp [ha]
      simp_rw [hite]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hc : (((invArcSet n k m vStar w₁).card : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr (card_invArcSet_pos h2k hm vStar w₁)).ne'
    exact mul_inv_cancel₀ hc
  · simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hdisj := invArcSet_pairwiseDisjoint (m := m) hk vStar hne
    by_cases ha₁ : a ∈ invArcSet n k m vStar w₁
    · have ha₂ : a ∉ invArcSet n k m vStar w₂ := Finset.disjoint_left.mp hdisj ha₁
      simp [invArcBasisVec, ha₁, ha₂]
    · simp [invArcBasisVec, ha₁]

/-- Expansion of the initial state $\ket{\psi_0}$ in the orthonormal basis of
$\mathcal{H}_A^{\mathrm{inv}}$. -/
theorem initialState_eq_sum_invArcBasisVec {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar : JohnsonVertex n k) :
    initialState n k m vStar = ∑ w : InvArcClass k,
      (if w = .starIn ∨ w = .starOut then 0
        else (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) /
          (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)) •
        invArcBasisVec n k m vStar w := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let w0 := invArcClassOfDart n k m vStar hk a
  have ha_w0 : a ∈ invArcSet n k m vStar w0 :=
    (mem_invArcSet_iff_invArcClassOfDart_eq hk vStar a w0).mpr rfl
  rw [Finset.sum_eq_single w0
    (fun w _ hw ↦ by
      have ha_not : a ∉ invArcSet n k m vStar w := fun h ↦
        hw ((mem_invArcSet_iff_invArcClassOfDart_eq hk vStar a w).mp h).symm
      simp [invArcBasisVec, ha_not])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  cases hf : a.fst with
  | inr i =>
      have hw0 : w0 = .starIn := by
        cases hs : a.snd with
        | inr j => have hadj := a.adj; rw [hf, hs] at hadj; cases hadj
        | inl u => simp [w0, invArcClassOfDart, hf, hs]
      simp [initialState_apply, hw0, hf]
  | inl u =>
      cases hs : a.snd with
      | inr i =>
          have hw0 : w0 = .starOut := by simp [w0, invArcClassOfDart, hf, hs]
          simp [initialState_apply, hw0, hs]
      | inl v =>
          have hJ : isJohnsonDart a := ⟨u, v, hf, hs⟩
          have hw0_ne : ¬ (w0 = .starIn ∨ w0 = .starOut) := by
            simp only [w0, invArcClassOfDart, hf, hs]
            split_ifs <;> simp
          have hc_pos : 0 < (invArcSet n k m vStar w0).card := by
            cases hw : w0 with
            | starIn => simp [hw] at hw0_ne
            | starOut => simp [hw] at hw0_ne
            | loop j =>
                rw [card_invArcSet]
                exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
                  (card_shellJ_pos_of_le h2k (by omega) vStar)
            | forward j =>
                rw [card_invArcSet]
                exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
                  (card_shellJ_pos_of_le h2k (by omega) vStar)
            | backward j =>
                rw [card_invArcSet]
                exact Nat.mul_pos (Nat.pow_pos (by omega))
                  (card_shellJ_pos_of_le h2k (by omega) vStar)
          have hsc : (Real.sqrt ((invArcSet n k m vStar w0).card : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc_pos)).ne'
          simp only [initialState_apply, hJ, ↓reduceIte, hw0_ne, invArcBasisVec, ha_w0]
          field_simp [hsc]

/-! ### 2. Component Formula on $A^{\mathrm{inv}}$ -/

/-- Origin shell index $o(\mathcal{W}) \in \{-1, 0, \dots, k\}$ of an invariant arc class
(`none` denotes $-1$, i.e., the star leaves $V_S$). -/
def invArcOriginIdx {k : ℕ} : InvArcClass k → Option (Fin (k + 1))
  | .loop j => some ⟨j.1 + 1, by omega⟩
  | .forward j => some ⟨j.1, by omega⟩
  | .backward j => some ⟨j.1 + 1, by omega⟩
  | .starIn => none
  | .starOut => some 0

/-- Terminus shell index $t(\mathcal{W}) \in \{-1, 0, \dots, k\}$ of an invariant arc class
(`none` denotes $-1$, i.e., the star leaves $V_S$). -/
def invArcTermIdx {k : ℕ} : InvArcClass k → Option (Fin (k + 1))
  | .loop j => some ⟨j.1 + 1, by omega⟩
  | .forward j => some ⟨j.1 + 1, by omega⟩
  | .backward j => some ⟨j.1, by omega⟩
  | .starIn => some 0
  | .starOut => none

/-- Stationary arc weight $M(\mathcal{W}) = \pi_{o(\mathcal{W})} p(\mathcal{W})$ for
$\mathcal{W} \in A^{\mathrm{inv}}$. -/
noncomputable def invArcNormWeight (n k m : ℕ) : InvArcClass k → ℝ
  | .loop j =>
      normPiWeight n k m ⟨j.1 + 1, by omega⟩ *
        ((johnsonA n (j.1 + 1) : ℝ) / (k * (n - k) : ℝ))
  | .forward j =>
      normPiWeight n k m ⟨j.1, by omega⟩ *
        projWalkMatrix n k m ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
  | .backward j =>
      normPiWeight n k m ⟨j.1 + 1, by omega⟩ *
        ((johnsonC (j.1 + 1) : ℝ) / (k * (n - k) : ℝ))
  | .starIn => piStarLeafWeight n k m
  | .starOut => piStarLeafWeight n k m

/-- Identity $M(\mathcal{W}) = |\mathcal{W}| / (2m + |A_J|)$ connecting the stationary arc weight
to the class cardinality. -/
theorem invArcNormWeight_eq_card_div {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (vStar : JohnsonVertex n k) (w : InvArcClass k) :
    invArcNormWeight n k m w =
      ((invArcSet n k m vStar w).card : ℝ) /
        ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (k * (n - k) : ℝ) := by
    rw [← Nat.cast_sub (by omega), ← Nat.cast_mul]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hnk_ne : ((n : ℝ) - (k : ℝ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
  rw [card_invArcSet vStar w]
  cases w with
  | loop j =>
      have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
      simp only [invArcNormWeight, normPiWeight_def, unnormPiWeight_def, hne0, ↓reduceIte,
        card_shellJ vStar (by omega : j.1 + 1 ≤ k), Nat.cast_mul]
      field_simp [hd_pos.ne', hnk_ne]
  | forward j =>
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
      · have hdm_pos : (0 : ℝ) < ((k * (n - k) + m : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by have := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n - k); omega)
        simp only [invArcNormWeight, normPiWeight_def, unnormPiWeight_def, projWalkMatrix_apply,
          hj0, true_and, ↓reduceIte, johnsonB_def, Nat.sub_zero, shellJ_zero,
          Finset.card_singleton, mul_one]
        rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), div_mul_div_comm,
          mul_comm ((k * (n - k) + m : ℕ) : ℝ), mul_div_mul_right _ _ hdm_pos.ne']
      · have hj0' : j.1 ≠ 0 := by omega
        have hT : projWalkMatrix n k m ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
            (johnsonB n k j.1 : ℝ) / (k * (n - k) : ℝ) := by
          simp only [projWalkMatrix_apply, hj0', false_and, ↓reduceIte]
          split_ifs with c1 c2 c3
          · omega
          · simp only [Fin.mk.injEq] at c2; omega
          · rfl
          · exact absurd ⟨hj1, trivial⟩ c3
        simp only [invArcNormWeight, normPiWeight_def, unnormPiWeight_def, hj0', ↓reduceIte, hT,
          card_shellJ vStar (by omega : j.1 ≤ k), Nat.cast_mul]
        field_simp [hd_pos.ne', hnk_ne]
  | backward j =>
      have hne0 : j.1 + 1 ≠ 0 := Nat.succ_ne_zero j.1
      simp only [invArcNormWeight, normPiWeight_def, unnormPiWeight_def, hne0, ↓reduceIte,
        card_shellJ vStar (by omega : j.1 + 1 ≤ k), Nat.cast_mul]
      field_simp [hd_pos.ne', hnk_ne]
  | starIn => simp [invArcNormWeight, piStarLeafWeight_def]
  | starOut => simp [invArcNormWeight, piStarLeafWeight_def]

private lemma smtDartState_apply_of_mem_invArcSet {n k m : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k + 1 ≤ n) (hm : 1 ≤ m) (vStar : JohnsonVertex n k)
    {sign θ : ℝ} (f : Fin (k + 1) → ℂ) {w : InvArcClass k}
    {a : (johnsonStarGraph n k m vStar).Dart} (ha : a ∈ invArcSet n k m vStar w) :
    smtDartState n k m vStar sign θ
      (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a =
      (((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ /
        (Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) : ℂ)) *
        (Option.elim (invArcTermIdx w) 0 f -
          Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) *
            Option.elim (invArcOriginIdx w) 0 f) := by
  let Z : ℕ := 2 * m + k * (n - k) * Nat.choose n k
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (by dsimp only [Z]; omega)
  have hsZ : (Real.sqrt (Z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hZ_pos).ne'
  let g : Fin (k + 1) → ℂ := fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j
  have hratio : ∀ l : Fin (k + 1),
      g l / (Real.sqrt (unnormPiWeight n k m l) : ℂ) = f l / (Real.sqrt (Z : ℝ) : ℂ) := by
    intro l
    have hpi_pos := unnormPiWeight_pos m hk h2k l
    have hsp : (Real.sqrt (unnormPiWeight n k m l) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
    dsimp only [g, Z]
    rw [normPiWeight_def, Real.sqrt_div hpi_pos.le, Complex.ofReal_div]
    field_simp [hsp, hsZ]
  have hK_eval : ∀ (d : (johnsonStarGraph n k m vStar).Dart) (idx : Option (Fin (k + 1))),
      (match d.snd with
        | .inl u => u ∈ shellJ n k vStar (Option.getD idx 0).1 ∧ idx.isSome
        | .inr _ => idx = none) →
      ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) d =
        Option.elim idx 0 f / (Real.sqrt (Z : ℝ) : ℂ) := by
    intro d idx hcond
    have hKv : ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) d =
        match d.snd with
        | .inl u => (Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl u)) : ℂ)⁻¹ *
            liftShellVec n k m vStar g (.inl u)
        | .inr _ => 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.sum_eq_single d.snd
        (fun v _ hv ↦ by simp [Matrix.conjTranspose_apply, Ne.symm hv])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      cases h : d.snd <;> simp [Matrix.conjTranspose_apply, boundaryOp_apply, h]
    rw [hKv]
    cases hsnd : d.snd with
    | inr i => rw [hsnd] at hcond; subst hcond; simp
    | inl u =>
        rw [hsnd] at hcond
        rcases idx with _ | l
        · simp at hcond
        · dsimp only at hcond
          have hu_mem : u ∈ shellJ n k vStar l.1 := hcond.1
          have hl : (⟨k - (u.1 ∩ vStar.1).card,
              Nat.lt_succ_of_le (Nat.sub_le k _)⟩ : Fin (k + 1)) = l :=
            Fin.ext (by
              dsimp only
              have hmem := mem_shellJ_iff.mp hu_mem
              have hle : (u.1 ∩ vStar.1).card ≤ k :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq u.2
              omega)
          have hdeg_card :
              (((johnsonStarGraph n k m vStar).degree (.inl u) *
                (shellJ n k vStar l.1).card : ℕ) : ℝ) = unnormPiWeight n k m l := by
            rcases Nat.eq_zero_or_pos l.1 with hl0 | hl1
            · have hlz : l = 0 := Fin.ext hl0
              subst hlz
              have hu0 : u = vStar := by
                have h0 : u ∈ shellJ n k vStar 0 := hu_mem
                rw [shellJ_zero, Finset.mem_singleton] at h0; exact h0
              rw [hu0, johnsonStarGraph_degree_inl_vStar, show (0 : Fin (k + 1)).1 = 0 from rfl,
                shellJ_zero, Finset.card_singleton, mul_one]
              simp [unnormPiWeight_def]
            · have hu_ne : u ≠ vStar := by
                intro h; rw [h, mem_shellJ_iff, Finset.inter_self, vStar.2] at hu_mem; omega
              rw [johnsonStarGraph_degree_inl_of_ne m hu_ne, card_shellJ vStar (by omega)]
              have hl0' : l.1 ≠ 0 := by omega
              simp only [unnormPiWeight_def, hl0', ↓reduceIte, Nat.cast_mul,
                Nat.cast_sub (by omega : k ≤ n)]
          have hd_pos : 0 < (johnsonStarGraph n k m vStar).degree (.inl u) := by
            by_cases hu_eq : u = vStar
            · subst hu_eq; rw [johnsonStarGraph_degree_inl_vStar]
              have hd : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega); omega
            · rw [johnsonStarGraph_degree_inl_of_ne m hu_eq];
              exact Nat.mul_pos (by omega) (by omega)
          have hc_pos : 0 < (shellJ n k vStar l.1).card :=
            card_shellJ_pos_of_le h2k (by omega) vStar
          have hs1 : (Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl u)) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)).ne'
          have hs2 : (Real.sqrt ((shellJ n k vStar l.1).card : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hc_pos)).ne'
          have hsqrt_prod :
              Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl u)) *
                Real.sqrt ((shellJ n k vStar l.1).card : ℝ) =
              Real.sqrt (unnormPiWeight n k m l) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, hdeg_card]
          dsimp only [Option.elim]
          rw [liftShellVec_inl_of_mem_shellJ hu_mem, ← hratio l]
          change ((Real.sqrt ((johnsonStarGraph n k m vStar).degree (.inl u)) : ℂ)⁻¹) *
            (g l / (Real.sqrt ((shellJ n k vStar l.1).card : ℝ) : ℂ)) =
            g l / (Real.sqrt (unnormPiWeight n k m l) : ℂ)
          rw [← hsqrt_prod, Complex.ofReal_mul]
          field_simp [hs1, hs2]
  have hshift : (shiftOp n k m vStar *ᵥ
      ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g)) a =
      ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) a.symm := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single a.symm (fun b _ hb ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
    have hne : a ≠ b.symm := fun h ↦ hb (by simp [h])
    simp [hne]
  have hterm_cond : match a.snd with
      | .inl u => u ∈ shellJ n k vStar (Option.getD (invArcTermIdx w) 0).1 ∧
          (invArcTermIdx w).isSome
      | .inr _ => invArcTermIdx w = none := by
    cases w <;> simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and,
      isStarInDart_def, isStarOutDart_def] at ha
    · obtain ⟨u, v, _, hs, _, hv⟩ := ha; simp [hs, invArcTermIdx, hv]
    · obtain ⟨u, v, _, hs, _, hv⟩ := ha; simp [hs, invArcTermIdx, hv]
    · obtain ⟨u, v, _, hs, _, hv⟩ := ha; simp [hs, invArcTermIdx, hv]
    · obtain ⟨i, _, hs⟩ := ha; simp [hs, invArcTermIdx, shellJ_zero]
    · obtain ⟨i, _, hs⟩ := ha; simp [hs, invArcTermIdx]
  have horig_cond : match a.symm.snd with
      | .inl u => u ∈ shellJ n k vStar (Option.getD (invArcOriginIdx w) 0).1 ∧
          (invArcOriginIdx w).isSome
      | .inr _ => invArcOriginIdx w = none := by
    have hsymm : a.symm.snd = a.fst := rfl
    rw [hsymm]
    cases w <;> simp only [invArcSet, Finset.mem_filter, Finset.mem_univ, true_and,
      isStarInDart_def, isStarOutDart_def] at ha
    · obtain ⟨u, v, hf, _, hu, _⟩ := ha; simp [hf, invArcOriginIdx, hu]
    · obtain ⟨u, v, hf, _, hu, _⟩ := ha; simp [hf, invArcOriginIdx, hu]
    · obtain ⟨u, v, hf, _, hu, _⟩ := ha; simp [hf, invArcOriginIdx, hu]
    · obtain ⟨i, hf, _⟩ := ha; simp [hf, invArcOriginIdx]
    · obtain ⟨i, hf, _⟩ := ha; simp [hf, invArcOriginIdx, shellJ_zero]
  rw [smtDartState_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hshift]
  change ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ *
      (((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) a -
        Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) *
          ((boundaryOp n k m vStar)ᴴ *ᵥ liftShellVec n k m vStar g) a.symm) = _
  rw [hK_eval a (invArcTermIdx w) hterm_cond, hK_eval a.symm (invArcOriginIdx w) horig_cond]
  ring

/-- Component formula on $A^{\mathrm{inv}}$ (Lemma 1): for
$g_j = \sqrt{\pi_j} f_j$, the inner product of $\ket{\psi_{\pm\theta}}$ with the invariant arc
basis state $\ket{\mathcal{W}}$ is
$\psi_{\pm\theta}(\mathcal{W}) = \frac{\sqrt{M(\mathcal{W})}}{\sqrt{2}|\sin\theta|}
(f_{t(\mathcal{W})} - e^{\pm i\theta} f_{o(\mathcal{W})})$, with $f_{-1} = 0$. -/
theorem smtDartState_inner_invArcBasisVec {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (hm : 1 ≤ m) (vStar : JohnsonVertex n k) {sign θ : ℝ} (f : Fin (k + 1) → ℂ)
    (w : InvArcClass k) :
    ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar w a) *
        smtDartState n k m vStar sign θ
          (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a =
      ((Real.sqrt (invArcNormWeight n k m w) : ℂ) /
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
        (Option.elim (invArcTermIdx w) 0 f -
          Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) *
            Option.elim (invArcOriginIdx w) 0 f) := by
  let Z : ℕ := 2 * m + k * (n - k) * Nat.choose n k
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (by dsimp only [Z]; omega)
  have hc_pos : (0 : ℝ) < (invArcSet n k m vStar w).card :=
    Nat.cast_pos.mpr (card_invArcSet_pos h2k hm vStar w)
  have hsc : (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
  have hsZ : (Real.sqrt (Z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hZ_pos).ne'
  rw [invArcNormWeight_eq_card_div hk h2k vStar w,
    Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div]
  let val := (((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)⁻¹ / (Real.sqrt (Z : ℝ) : ℂ)) *
    (Option.elim (invArcTermIdx w) 0 f -
      Complex.exp ((sign : ℂ) * Complex.I * (θ : ℂ)) * Option.elim (invArcOriginIdx w) 0 f)
  have hsum : (∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar w a) *
        smtDartState n k m vStar sign θ
          (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a) =
      ∑ _a ∈ invArcSet n k m vStar w,
        (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ)⁻¹ * val := by
    have hite : ∀ a : (johnsonStarGraph n k m vStar).Dart,
        star (invArcBasisVec n k m vStar w a) *
          smtDartState n k m vStar sign θ
            (fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * f j) a =
        if a ∈ invArcSet n k m vStar w then
          (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ)⁻¹ * val else 0 := fun a ↦ by
      by_cases ha : a ∈ invArcSet n k m vStar w
      · simp only [invArcBasisVec, ha, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [smtDartState_apply_of_mem_invArcSet hk h2k hm vStar f ha]
      · simp [invArcBasisVec, ha]
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hsq : ((invArcSet n k m vStar w).card : ℂ) =
      (Real.sqrt ((invArcSet n k m vStar w).card : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Real.sq_sqrt hc_pos.le]
  dsimp only [val, Z]
  rw [hsq]
  field_simp [hsc, hsZ]

end Papers.arxiv_2411_01468
