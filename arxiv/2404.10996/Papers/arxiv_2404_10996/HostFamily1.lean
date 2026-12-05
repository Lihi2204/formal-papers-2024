module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.HostFamily1Base
public import Papers.arxiv_2404_10996.Trees
public import Papers.arxiv_2404_10996.AuxTrees

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Two-Hub Subtree Classification and Exclusion in $H^{(1)}_s$

This module completes the classification of non-caterpillar induced subtrees of maximum degree at
most $3$ in the host graph family $H^{(1)}_s$ (`hostH1`) for Egawa and Furuya, *Forbidden subgraphs
generating a finite set of graphs with minimum degree three and large girth* (`arXiv:2404.10996`),
on `SimpleGraph` carriers under standard Lean axioms:

- **Two-hub structural classification (`hostH1_two_hub_classify`)**: any finite tree `T` with
  `T.maxDegree ≤ 3` embedded in `hostH1 s` whose image contains hubs `0` and `1` and avoids hub `2`
  satisfies either `T ⊑ treeT9Star` (and `T ⊑ treeS8_0001` whenever `T.diam ≤ 7`) when the unique
  path between hubs `0` and `1` has length `4`, or `T ⊑ treeS81 ∧ T.diam ≤ 7` when that path has
  length `3`.
- **Diameter-$8$ and diameter-$7$ classification (`lem_nec_H1_1`)**: for every finite
  non-caterpillar induced subtree `T` of `hostH1 s` with `T.maxDegree ≤ 3`, `hostH1 s` is
  $P_{10}$-free, `T.diam ≤ 8`, `T.diam = 8` implies `T ⊑ treeT9Star` (`T ⊴ treeT9Star`), and
  `T.diam = 7` implies `T ⊑ treeS8_0001 ∨ T ⊑ treeS81` (`T ⊴ treeS8_0001 ∨ T ⊴ treeS81`).

## Main declarations

- `hostH1_two_hub_classify`
- `isContained_treeT9Star_of_diam_eq_eight_hostH1`,
  `isIndContained_treeT9Star_of_diam_eq_eight_hostH1`
- `isContained_treeS8_of_diam_eq_seven_hostH1`,
  `isIndContained_treeS8_of_diam_eq_seven_hostH1`
- `lem_nec_H1_1`, `lem_nec_H1_1_ind`

## Source correspondence

- Section 2: Lemma 2.2 classifying non-caterpillar induced subtrees of
  $H^{(1)}_s$ of maximum degree at most $3$ and diameter $7$ or $8$.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

section HostH1Classify

private lemma zmod6_adj_cast_ne_local :
    ∀ a b : ZMod 6, (b = a + 1 ∨ a = b + 1) → (ZMod.cast a : ZMod 3) ≠ ZMod.cast b := by decide

private lemma zmod3_cases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

private lemma treeT9Star_dist_ge_eight {a b : (Fin 9 ⊕ Fin 2) ⊕ Fin 2}
    (ha : a = .inl (.inl 0) ∨ a = .inl (.inr 1))
    (hb : b = .inl (.inl 8) ∨ b = .inr 1) :
    8 ≤ treeT9Star.dist a b := by
  let coord : (Fin 9 ⊕ Fin 2) ⊕ Fin 2 → ℕ
    | .inl (.inl i) => i.1
    | .inl (.inr x) => 1 - x.1
    | .inr y => 7 + y.1
  have hstep : ∀ u v : (Fin 9 ⊕ Fin 2) ⊕ Fin 2, treeT9Star.Adj u v →
      Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1 := by decide
  obtain ⟨p, hp⟩ := isTree_treeT9Star.connected.exists_walk_length_eq_dist a b
  have hnat : Int.natAbs ((coord a : ℤ) - (coord b : ℤ)) ≤ p.length := by
    clear ha hb hp
    induction p with
    | nil => simp
    | cons huv _ ih => rw [Walk.length_cons]; have := hstep _ _ huv; omega
  have hca : coord a = 0 := by rcases ha with rfl | rfl <;> rfl
  have hcb : coord b = 8 := by rcases hb with rfl | rfl <;> rfl
  rw [hca, hcb, hp] at hnat; omega

private def treeT9StarToS8Right :
    (Fin 9 ⊕ Fin 2) ⊕ Fin 2 → TreeSnVert 8 (fun k ↦ decide (k.1 = 6))
  | .inl (.inl i) => if h : i.1 < 8 then .inl (.inl ⟨i.1, h⟩) else .inr ⟨6, by decide⟩
  | .inl (.inr a) => .inl (.inr a)
  | .inr _ => .inr ⟨6, by decide⟩

private lemma treeT9StarToS8Right_inj :
    ∀ a b : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      a ≠ .inl (.inl 8) → a ≠ .inr 1 → b ≠ .inl (.inl 8) → b ≠ .inr 1 →
      treeT9StarToS8Right a = treeT9StarToS8Right b → a = b := by decide

private lemma treeT9StarToS8Right_adj :
    ∀ a b : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      a ≠ .inl (.inl 8) → a ≠ .inr 1 → b ≠ .inl (.inl 8) → b ≠ .inr 1 →
      treeT9Star.Adj a b →
      treeS8_0001.Adj (treeT9StarToS8Right a) (treeT9StarToS8Right b) := by
  rintro ((i | a) | a) ((j | b) | b) ha1 ha2 hb1 hb2 hab
  · have hi : i.1 < 8 := by
      by_contra!; exact ha1 (congrArg Sum.inl (congrArg Sum.inl (Fin.ext (by omega))))
    have hj : j.1 < 8 := by
      by_contra!; exact hb1 (congrArg Sum.inl (congrArg Sum.inl (Fin.ext (by omega))))
    simp only [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj] at hab
    simp only [treeT9StarToS8Right, hi, hj, ↓reduceDIte, treeSn_adj_inl_inl, treeTn_adj_inl_inl,
      pathGraph_adj]
    omega
  · have hi : i.1 < 8 := by
      by_contra!; exact ha1 (congrArg Sum.inl (congrArg Sum.inl (Fin.ext (by omega))))
    simp only [treeTnStar_adj_inl_inl, treeTn_adj_inl_inr] at hab
    simp only [treeT9StarToS8Right, hi, ↓reduceDIte, treeSn_adj_inl_inl, treeTn_adj_inl_inr]
    exact ⟨by decide, hab.2.1, hab.2.2⟩
  · simp only [treeTnStar_adj_inl_inl_inr] at hab
    have hi : i.1 < 8 := by omega
    simp only [treeT9StarToS8Right, hi, ↓reduceDIte, treeSn_adj_inl_inr, Sum.inl.injEq]
    exact Fin.ext (by dsimp; omega)
  · have hj : j.1 < 8 := by
      by_contra!; exact hb1 (congrArg Sum.inl (congrArg Sum.inl (Fin.ext (by omega))))
    simp only [treeTnStar_adj_inl_inl, treeTn_adj_inr_inl] at hab
    simp only [treeT9StarToS8Right, hj, ↓reduceDIte, treeSn_adj_inl_inl, treeTn_adj_inr_inl]
    exact ⟨by decide, hab.2.1, hab.2.2⟩
  · simpa [treeT9StarToS8Right] using hab
  · exact False.elim hab
  · simp only [treeTnStar_adj_inr_inl_inl] at hab
    have hj : j.1 < 8 := by omega
    simp only [treeT9StarToS8Right, hj, ↓reduceDIte, treeSn_adj_inr_inl, Sum.inl.injEq]
    exact Fin.ext (by dsimp; omega)
  · exact False.elim hab
  · simp only [treeTnStar_adj_inr_inr] at hab
    have ha0 : a = 0 := by fin_cases a <;> simp_all
    have hb0 : b = 0 := by fin_cases b <;> simp_all
    exact False.elim (hab (ha0.trans hb0.symm))

private def treeT9StarToS8Left :
    (Fin 9 ⊕ Fin 2) ⊕ Fin 2 → TreeSnVert 8 (fun k ↦ decide (k.1 = 6))
  | .inl (.inl i) => if h : 8 - i.1 < 8 then .inl (.inl ⟨8 - i.1, h⟩) else .inr ⟨6, by decide⟩
  | .inl (.inr _) => .inr ⟨6, by decide⟩
  | .inr b => .inl (.inr b)

private lemma treeT9StarToS8Left_inj :
    ∀ a b : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      a ≠ .inl (.inl 0) → a ≠ .inl (.inr 1) → b ≠ .inl (.inl 0) → b ≠ .inl (.inr 1) →
      treeT9StarToS8Left a = treeT9StarToS8Left b → a = b := by decide

private lemma treeT9StarToS8Left_adj :
    ∀ a b : (Fin 9 ⊕ Fin 2) ⊕ Fin 2,
      a ≠ .inl (.inl 0) → a ≠ .inl (.inr 1) → b ≠ .inl (.inl 0) → b ≠ .inl (.inr 1) →
      treeT9Star.Adj a b →
      treeS8_0001.Adj (treeT9StarToS8Left a) (treeT9StarToS8Left b) := by
  rintro ((i | a) | a) ((j | b) | b) ha1 ha2 hb1 hb2 hab
  · have hi0 : 1 ≤ i.1 := by
      by_contra!; exact ha1 (congrArg Sum.inl (congrArg Sum.inl (Fin.ext (by omega))))
    have hj0 : 1 ≤ j.1 := by
      by_contra!; exact hb1 (congrArg Sum.inl (congrArg Sum.inl (Fin.ext (by omega))))
    have hi : 8 - i.1 < 8 := by omega
    have hj : 8 - j.1 < 8 := by omega
    simp only [treeTnStar_adj_inl_inl, treeTn_adj_inl_inl, pathGraph_adj] at hab
    simp only [treeT9StarToS8Left, hi, hj, ↓reduceDIte, treeSn_adj_inl_inl, treeTn_adj_inl_inl,
      pathGraph_adj]
    omega
  · simp only [treeTnStar_adj_inl_inl, treeTn_adj_inl_inr] at hab
    have hi : 8 - i.1 < 8 := by omega
    simp only [treeT9StarToS8Left, hi, ↓reduceDIte, treeSn_adj_inl_inr, Sum.inl.injEq]
    exact Fin.ext (by dsimp; omega)
  · simp only [treeTnStar_adj_inl_inl_inr] at hab
    have hi : 8 - i.1 < 8 := by omega
    simp only [treeT9StarToS8Left, hi, ↓reduceDIte, treeSn_adj_inl_inl, treeTn_adj_inl_inr]
    exact ⟨by decide, by omega, hab.2.2⟩
  · simp only [treeTnStar_adj_inl_inl, treeTn_adj_inr_inl] at hab
    have hj : 8 - j.1 < 8 := by omega
    simp only [treeT9StarToS8Left, hj, ↓reduceDIte, treeSn_adj_inr_inl, Sum.inl.injEq]
    exact Fin.ext (by dsimp; omega)
  · simp only [treeTnStar_adj_inl_inl, treeTn_adj_inr_inr] at hab
    have ha0 : a = 0 := by fin_cases a <;> simp_all
    have hb0 : b = 0 := by fin_cases b <;> simp_all
    exact False.elim (hab (ha0.trans hb0.symm))
  · exact False.elim hab
  · simp only [treeTnStar_adj_inr_inl_inl] at hab
    have hj : 8 - j.1 < 8 := by omega
    simp only [treeT9StarToS8Left, hj, ↓reduceDIte, treeSn_adj_inl_inl, treeTn_adj_inr_inl]
    exact ⟨by decide, by omega, hab.2.2⟩
  · exact False.elim hab
  · simpa [treeT9StarToS8Left] using hab

/-- Core structural classification of a finite tree `T` with `T.maxDegree ≤ 3` embedded in
`hostH1 s` whose image contains hubs `0` and `1` and avoids hub `2`:
- if the path in `T` between `v₀` and `v₁` has length `4`, then `T ⊑ treeT9Star`, and if
  `T.diam ≤ 7` then `T ⊑ treeS8_0001`;
- if the path in `T` between `v₀` and `v₁` has length `3`, then `T ⊑ treeS81` and `T.diam ≤ 7`. -/
lemma hostH1_two_hub_classify {s : ℕ} {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3) (f : T ↪g hostH1 s)
    {v₀ v₁ : W} (hv₀ : f v₀ = .inr 0) (hv₁ : f v₁ = .inr 1)
    (hno2 : ∀ w : W, f w ≠ .inr 2) :
    (T ⊑ treeT9Star ∧ (T.diam ≤ 7 → T ⊑ treeS8_0001)) ∨
    (T ⊑ treeS81 ∧ T.diam ≤ 7) := by
  classical
  have hne01 : v₀ ≠ v₁ := fun e ↦ by have := congrArg f e; rw [hv₀, hv₁] at this; simp at this
  have hno_hub_other : ∀ w : W, w ≠ v₀ → w ≠ v₁ → ∃ p : Fin s × ZMod 6, f w = .inl p := by
    intro w hw0 hw1
    rcases hw : f w with p | h
    · exact ⟨p, rfl⟩
    · fin_cases h
      · exact False.elim (hw0 (f.injective (hw.trans hv₀.symm)))
      · exact False.elim (hw1 (f.injective (hw.trans hv₁.symm)))
      · exact False.elim (hno2 w hw)
  have hadj_v0 : ∀ {w : W} {i : Fin s} {j : ZMod 6},
      f w = .inl (i, j) → (ZMod.cast j : ZMod 3) = 0 → T.Adj w v₀ := fun hfw hcast ↦
    f.map_rel_iff.mp (by rw [hfw, hv₀, hostH1_adj_inl_inr]; exact hcast)
  have hadj_v1 : ∀ {w : W} {i : Fin s} {j : ZMod 6},
      f w = .inl (i, j) → (ZMod.cast j : ZMod 3) = 1 → T.Adj w v₁ := fun hfw hcast ↦
    f.map_rel_iff.mp (by rw [hfw, hv₁, hostH1_adj_inl_inr]; exact hcast)
  obtain ⟨P, hP, hP_len_eq⟩ := hT.connected.exists_path_of_dist v₀ v₁
  have hPseqT := isInducedPathSeq_getVert_of_length_eq_dist hP_len_eq
  have hPseqH : IsInducedPathSeq (hostH1 s) (fun t : Fin (P.length + 1) ↦ f (P.getVert t.1)) :=
    ⟨f.injective.comp hPseqT.injective, fun a b ↦ by rw [f.map_rel_iff]; exact hPseqT.adj_iff a b⟩
  have hP_no_int : ∀ (r : ℕ) (_ : 0 < r) (_ : r < P.length),
      ∀ h : ZMod 3, f (P.getVert r) ≠ .inr h := by
    intro r hr1 hr2 h hfr
    have hrne0 : P.getVert r ≠ v₀ := fun e ↦ by
      have : (⟨r, by omega⟩ : Fin (P.length + 1)) = ⟨0, by omega⟩ :=
        hPseqT.injective (e.trans P.getVert_zero.symm)
      have := congrArg Fin.val this; dsimp at this; omega
    have hrne1 : P.getVert r ≠ v₁ := fun e ↦ by
      have : (⟨r, by omega⟩ : Fin (P.length + 1)) = ⟨P.length, by omega⟩ :=
        hPseqT.injective (e.trans P.getVert_length.symm)
      have := congrArg Fin.val this; dsimp at this; omega
    obtain ⟨p, hp⟩ := hno_hub_other _ hrne0 hrne1
    rw [hp] at hfr; simp at hfr
  have hP_le4 : P.length ≤ 4 := by
    have hpos : 0 < P.length := by
      by_contra! h0
      have hz : P.length = 0 := by omega
      have h00 : v₀ = v₁ := P.getVert_zero.symm.trans (by simpa [hz] using P.getVert_length)
      exact hne01 h00
    exact (hostH1_gap_between_hubs hPseqH (a := 0) (b := P.length) hpos (by omega)
      (by simpa using hv₀) (by simpa [P.getVert_length] using hv₁) hP_no_int).1
  have hP_ge3 : 3 ≤ P.length := by
    by_contra! hlt
    have h01 : P.length = 0 ∨ P.length = 1 ∨ P.length = 2 := by omega
    rcases h01 with h0 | h1 | h2
    · have h00 : v₀ = v₁ := P.getVert_zero.symm.trans (by simpa [h0] using P.getVert_length)
      exact hne01 h00
    · have hstep := hPseqH.adj_succ (i := 0) (by omega)
      have hend : P.getVert 1 = v₁ := by rw [← h1, P.getVert_length]
      simp [hv₀, hv₁, P.getVert_zero, hend] at hstep
    · have h0' := hPseqH.adj_succ (i := 0) (by omega)
      have h1' := hPseqH.adj_succ (i := 1) (by omega)
      have hne0' : P.getVert 1 ≠ v₀ := fun e ↦ by
        have : (⟨1, by omega⟩ : Fin (P.length + 1)) = ⟨0, by omega⟩ :=
          hPseqT.injective (e.trans P.getVert_zero.symm)
        have := congrArg Fin.val this; dsimp at this; omega
      have hne1' : P.getVert 1 ≠ v₁ := fun e ↦ by
        have : (⟨1, by omega⟩ : Fin (P.length + 1)) = ⟨P.length, by omega⟩ :=
          hPseqT.injective (e.trans P.getVert_length.symm)
        have := congrArg Fin.val this; dsimp at this; omega
      obtain ⟨⟨i, j⟩, hij⟩ := hno_hub_other _ hne0' hne1'
      simp only [P.getVert_zero, hv₀, hij, hostH1_adj_inr_inl] at h0'
      have hlen2 : P.getVert 2 = v₁ := by rw [← h2, P.getVert_length]
      simp only [hlen2, hv₁, hij, hostH1_adj_inl_inr] at h1'
      have : (0 : ZMod 3) = 1 := h0'.symm.trans h1'
      exact (by decide : (0 : ZMod 3) ≠ 1) this
  have hP_len_34 : P.length = 3 ∨ P.length = 4 := by omega
  -- Partition `W` into `{v₀}`, `{v₁}`, and cycle residue classes `isC0`, `isC1`, `isC2`.
  let isC0 : W → Prop := fun w ↦ ∃ i j, f w = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 0
  let isC1 : W → Prop := fun w ↦ ∃ i j, f w = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 1
  let isC2 : W → Prop := fun w ↦ ∃ i j, f w = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 2
  have hpart : ∀ w : W, w = v₀ ∨ w = v₁ ∨ isC0 w ∨ isC1 w ∨ isC2 w := by
    intro w
    by_cases h0 : w = v₀
    · exact Or.inl h0
    by_cases h1 : w = v₁
    · exact Or.inr (Or.inl h1)
    obtain ⟨⟨i, j⟩, hij⟩ := hno_hub_other w h0 h1
    rcases zmod3_cases (ZMod.cast j) with hc0 | hc1 | hc2
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, hc0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, hc1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hc2⟩)))
  have hC0_adj_v0 : ∀ {w : W}, isC0 w → T.Adj w v₀ := fun ⟨_, _, hfw, hc⟩ ↦ hadj_v0 hfw hc
  have hC1_adj_v1 : ∀ {w : W}, isC1 w → T.Adj w v₁ := fun ⟨_, _, hfw, hc⟩ ↦ hadj_v1 hfw hc
  have h_adj_v0_iff : ∀ {w : W}, T.Adj v₀ w ↔ isC0 w := fun {w} ↦ by
    constructor
    · intro h
      have h' := f.map_rel_iff.mpr h
      rcases hfw : f w with ⟨i, j⟩ | c
      · rw [hv₀, hfw, hostH1_adj_inr_inl] at h'; exact ⟨i, j, hfw, h'⟩
      · rw [hv₀, hfw, hostH1_adj_inr_inr] at h'; exact False.elim h'
    · exact fun h ↦ (hC0_adj_v0 h).symm
  have h_adj_v1_iff : ∀ {w : W}, T.Adj v₁ w ↔ isC1 w := fun {w} ↦ by
    constructor
    · intro h
      have h' := f.map_rel_iff.mpr h
      rcases hfw : f w with ⟨i, j⟩ | c
      · rw [hv₁, hfw, hostH1_adj_inr_inl] at h'; exact ⟨i, j, hfw, h'⟩
      · rw [hv₁, hfw, hostH1_adj_inr_inr] at h'; exact False.elim h'
    · exact fun h ↦ (hC1_adj_v1 h).symm
  have hC0_not_adj_C0 : ∀ {x y : W}, isC0 x → isC0 y → ¬ T.Adj x y := by
    rintro x y ⟨ix, jx, hfx, hcx⟩ ⟨iy, jy, hfy, hcy⟩ hxy
    have hadj := f.map_rel_iff.mpr hxy; rw [hfx, hfy, hostH1_adj_inl_inl] at hadj
    exact zmod6_adj_cast_ne_local jx jy hadj.2 (hcx.trans hcy.symm)
  have hC1_not_adj_C1 : ∀ {x y : W}, isC1 x → isC1 y → ¬ T.Adj x y := by
    rintro x y ⟨ix, jx, hfx, hcx⟩ ⟨iy, jy, hfy, hcy⟩ hxy
    have hadj := f.map_rel_iff.mpr hxy; rw [hfx, hfy, hostH1_adj_inl_inl] at hadj
    exact zmod6_adj_cast_ne_local jx jy hadj.2 (hcx.trans hcy.symm)
  have hC2_not_adj_C2 : ∀ {x y : W}, isC2 x → isC2 y → ¬ T.Adj x y := by
    rintro x y ⟨ix, jx, hfx, hcx⟩ ⟨iy, jy, hfy, hcy⟩ hxy
    have hadj := f.map_rel_iff.mpr hxy; rw [hfx, hfy, hostH1_adj_inl_inl] at hadj
    exact zmod6_adj_cast_ne_local jx jy hadj.2 (hcx.trans hcy.symm)
  have hC2_not_adj_v0 : ∀ {z : W}, isC2 z → ¬ T.Adj z v₀ := by
    rintro z ⟨i, j, hfz, hcz⟩ hzv
    have := f.map_rel_iff.mpr hzv; rw [hfz, hv₀, hostH1_adj_inl_inr] at this
    exact (by decide : (2 : ZMod 3) ≠ 0) (hcz.symm.trans this)
  have hC2_not_adj_v1 : ∀ {z : W}, isC2 z → ¬ T.Adj z v₁ := by
    rintro z ⟨i, j, hfz, hcz⟩ hzv
    have := f.map_rel_iff.mpr hzv; rw [hfz, hv₁, hostH1_adj_inl_inr] at this
    exact (by decide : (2 : ZMod 3) ≠ 1) (hcz.symm.trans this)
  have hC0_uniq_C2 : ∀ {x z₁ z₂ : W}, isC0 x → isC2 z₁ → isC2 z₂ →
      T.Adj x z₁ → T.Adj x z₂ → z₁ = z₂ := by
    rintro x z₁ z₂ ⟨ix, jx, hfx, hcx⟩ ⟨i₁, j₁, hf1, hc1⟩ ⟨i₂, j₂, hf2, hc2⟩ h1 h2
    have ha1 := f.map_rel_iff.mpr h1; rw [hfx, hf1, hostH1_adj_inl_inl] at ha1
    have ha2 := f.map_rel_iff.mpr h2; rw [hfx, hf2, hostH1_adj_inl_inl] at ha2
    have hj : j₁ = j₂ := by
      have aux : ∀ a b c : ZMod 6, (ZMod.cast a : ZMod 3) = 0 → (ZMod.cast b : ZMod 3) = 2 →
          (ZMod.cast c : ZMod 3) = 2 → (b = a + 1 ∨ a = b + 1) → (c = a + 1 ∨ a = c + 1) →
          b = c := by decide
      exact aux jx j₁ j₂ hcx hc1 hc2 ha1.2 ha2.2
    exact f.injective (by rw [hf1, hf2, ← ha1.1, ← ha2.1, hj])
  have hC1_uniq_C2 : ∀ {y z₁ z₂ : W}, isC1 y → isC2 z₁ → isC2 z₂ →
      T.Adj y z₁ → T.Adj y z₂ → z₁ = z₂ := by
    rintro y z₁ z₂ ⟨iy, jy, hfy, hcy⟩ ⟨i₁, j₁, hf1, hc1⟩ ⟨i₂, j₂, hf2, hc2⟩ h1 h2
    have ha1 := f.map_rel_iff.mpr h1; rw [hfy, hf1, hostH1_adj_inl_inl] at ha1
    have ha2 := f.map_rel_iff.mpr h2; rw [hfy, hf2, hostH1_adj_inl_inl] at ha2
    have hj : j₁ = j₂ := by
      have aux : ∀ a b c : ZMod 6, (ZMod.cast a : ZMod 3) = 1 → (ZMod.cast b : ZMod 3) = 2 →
          (ZMod.cast c : ZMod 3) = 2 → (b = a + 1 ∨ a = b + 1) → (c = a + 1 ∨ a = c + 1) →
          b = c := by decide
      exact aux jy j₁ j₂ hcy hc1 hc2 ha1.2 ha2.2
    exact f.injective (by rw [hf1, hf2, ← ha1.1, ← ha2.1, hj])
  have hC2_uniq_C0 : ∀ {z x₁ x₂ : W}, isC2 z → isC0 x₁ → isC0 x₂ →
      T.Adj z x₁ → T.Adj z x₂ → x₁ = x₂ := by
    rintro z x₁ x₂ ⟨iz, jz, hfz, hcz⟩ ⟨i₁, j₁, hf1, hc1⟩ ⟨i₂, j₂, hf2, hc2⟩ h1 h2
    have ha1 := f.map_rel_iff.mpr h1; rw [hfz, hf1, hostH1_adj_inl_inl] at ha1
    have ha2 := f.map_rel_iff.mpr h2; rw [hfz, hf2, hostH1_adj_inl_inl] at ha2
    have hj : j₁ = j₂ := by
      have aux : ∀ a b c : ZMod 6, (ZMod.cast a : ZMod 3) = 2 → (ZMod.cast b : ZMod 3) = 0 →
          (ZMod.cast c : ZMod 3) = 0 → (b = a + 1 ∨ a = b + 1) → (c = a + 1 ∨ a = c + 1) →
          b = c := by decide
      exact aux jz j₁ j₂ hcz hc1 hc2 ha1.2 ha2.2
    exact f.injective (by rw [hf1, hf2, ← ha1.1, ← ha2.1, hj])
  have hC2_uniq_C1 : ∀ {z y₁ y₂ : W}, isC2 z → isC1 y₁ → isC1 y₂ →
      T.Adj z y₁ → T.Adj z y₂ → y₁ = y₂ := by
    rintro z y₁ y₂ ⟨iz, jz, hfz, hcz⟩ ⟨i₁, j₁, hf1, hc1⟩ ⟨i₂, j₂, hf2, hc2⟩ h1 h2
    have ha1 := f.map_rel_iff.mpr h1; rw [hfz, hf1, hostH1_adj_inl_inl] at ha1
    have ha2 := f.map_rel_iff.mpr h2; rw [hfz, hf2, hostH1_adj_inl_inl] at ha2
    have hj : j₁ = j₂ := by
      have aux : ∀ a b c : ZMod 6, (ZMod.cast a : ZMod 3) = 2 → (ZMod.cast b : ZMod 3) = 1 →
          (ZMod.cast c : ZMod 3) = 1 → (b = a + 1 ∨ a = b + 1) → (c = a + 1 ∨ a = c + 1) →
          b = c := by decide
      exact aux jz j₁ j₂ hcz hc1 hc2 ha1.2 ha2.2
    exact f.injective (by rw [hf1, hf2, ← ha1.1, ← ha2.1, hj])
  have hC2_has_nbr : ∀ {z : W}, isC2 z → ∃ x : W, T.Adj z x ∧ (isC0 x ∨ isC1 x) := by
    intro z hz
    have hzne : z ≠ v₀ := fun e ↦ by
      obtain ⟨i, j, hfz, _⟩ := hz; rw [e, hv₀] at hfz; simp at hfz
    obtain ⟨w⟩ := hT.connected z v₀
    cases w with
    | nil => exact absurd rfl hzne
    | @cons _ b _ hzb _ =>
      refine ⟨b, hzb, ?_⟩
      rcases hpart b with rfl | rfl | hb0 | hb1 | hb2
      · exact False.elim (hC2_not_adj_v0 hz hzb)
      · exact False.elim (hC2_not_adj_v1 hz hzb)
      · exact Or.inl hb0
      · exact Or.inr hb1
      · exact False.elim (hC2_not_adj_C2 hz hb2 hzb)
  have hpath3_uniq : ∀ {x y : W} (hx : isC0 x) (hy : isC1 y) (hxy : T.Adj x y),
      P = .cons (hC0_adj_v0 hx).symm (.cons hxy (.cons (hC1_adj_v1 hy) .nil)) := by
    intro x y hx hy hxy
    have hne_v0x : v₀ ≠ x := (hC0_adj_v0 hx).symm.ne
    have hne_v0y : v₀ ≠ y := fun e ↦ by
      obtain ⟨_, _, hfy, _⟩ := hy; rw [← e, hv₀] at hfy; simp at hfy
    have hne_xv1 : x ≠ v₁ := fun e ↦ by
      obtain ⟨_, _, hfx, _⟩ := hx; rw [e, hv₁] at hfx; simp at hfx
    have hne_yv1 : y ≠ v₁ := (hC1_adj_v1 hy).ne
    let q : T.Walk v₀ v₁ := .cons (hC0_adj_v0 hx).symm (.cons hxy (.cons (hC1_adj_v1 hy) .nil))
    have hq : q.IsPath := by
      rw [Walk.isPath_def]; simp [q, hne_v0x, hne_v0y, hne01, hxy.ne, hne_xv1, hne_yv1]
    exact Subtype.ext_iff.mp (hT.isAcyclic.subsingleton_path v₀ v₁ |>.elim ⟨P, hP⟩ ⟨q, hq⟩)
  have hpath4_uniq : ∀ {x z y : W} (hx : isC0 x) (hz : isC2 z) (hy : isC1 y)
      (hxz : T.Adj x z) (hzy : T.Adj z y),
      P = .cons (hC0_adj_v0 hx).symm (.cons hxz (.cons hzy (.cons (hC1_adj_v1 hy) .nil))) := by
    intro x z y hx hz hy hxz hzy
    have hne_v0x : v₀ ≠ x := (hC0_adj_v0 hx).symm.ne
    have hne_v0z : v₀ ≠ z := fun e ↦ by
      obtain ⟨_, _, hfz, _⟩ := hz; rw [← e, hv₀] at hfz; simp at hfz
    have hne_v0y : v₀ ≠ y := fun e ↦ by
      obtain ⟨_, _, hfy, _⟩ := hy; rw [← e, hv₀] at hfy; simp at hfy
    have hne_xy : x ≠ y := fun e ↦ by
      obtain ⟨_, jx, hfx, hcx⟩ := hx; obtain ⟨_, jy, hfy, hcy⟩ := hy
      rw [e, hfy] at hfx; injection hfx with hp; injection hp with _ hj
      rw [← hj] at hcx; exact (by decide : (0 : ZMod 3) ≠ 1) (hcx.symm.trans hcy)
    have hne_xv1 : x ≠ v₁ := fun e ↦ by
      obtain ⟨_, _, hfx, _⟩ := hx; rw [e, hv₁] at hfx; simp at hfx
    have hne_zv1 : z ≠ v₁ := fun e ↦ by
      obtain ⟨_, _, hfz, _⟩ := hz; rw [e, hv₁] at hfz; simp at hfz
    have hne_yv1 : y ≠ v₁ := (hC1_adj_v1 hy).ne
    let q : T.Walk v₀ v₁ :=
      .cons (hC0_adj_v0 hx).symm (.cons hxz (.cons hzy (.cons (hC1_adj_v1 hy) .nil)))
    have hq : q.IsPath := by
      rw [Walk.isPath_def]
      simp [q, hne_v0x, hne_v0z, hne_v0y, hne01, hxz.ne, hne_xy, hne_xv1, hzy.ne, hne_zv1, hne_yv1]
    exact Subtype.ext_iff.mp (hT.isAcyclic.subsingleton_path v₀ v₁ |>.elim ⟨P, hP⟩ ⟨q, hq⟩)
  have htwo_other : ∀ (u a : W), T.Adj u a →
      ∃ (b₁ b₂ : Option W),
        (∀ x : W, T.Adj u x → x ≠ a → b₁ = some x ∨ b₂ = some x) ∧
        (∀ x : W, b₁ = some x → T.Adj u x ∧ x ≠ a) ∧
        (∀ x : W, b₂ = some x → T.Adj u x ∧ x ≠ a) ∧
        (∀ x : W, b₁ = some x → b₂ ≠ some x) := by
    intro u a hua
    let S : Finset W := (T.neighborFinset u).erase a
    have hcard : S.card ≤ 2 := by
      have ha_mem : a ∈ T.neighborFinset u := (T.mem_neighborFinset u a).mpr hua
      have hdeg : (T.neighborFinset u).card ≤ 3 := by
        rw [card_neighborFinset_eq_degree]; exact (T.degree_le_maxDegree u).trans hΔ
      rw [Finset.card_erase_of_mem ha_mem]
      omega
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · refine ⟨none, none, fun x hux hxa ↦ ?_, by simp, by simp, by simp⟩
      have : x ∈ S := Finset.mem_erase.mpr ⟨hxa, (T.mem_neighborFinset u x).mpr hux⟩
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    · obtain ⟨b₁, hb₁⟩ := Finset.card_eq_one.mp h1
      have hmem1 : b₁ ∈ S := by rw [hb₁]; simp
      obtain ⟨hne1, hadj1⟩ := Finset.mem_erase.mp hmem1
      refine ⟨some b₁, none, fun x hux hxa ↦ ?_, fun x hx ↦ ?_, by simp, by simp⟩
      · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxa, (T.mem_neighborFinset u x).mpr hux⟩
        rw [hb₁, Finset.mem_singleton] at hxS; exact Or.inl (congrArg some hxS.symm)
      · obtain rfl := Option.some.inj hx; exact ⟨(T.mem_neighborFinset u b₁).mp hadj1, hne1⟩
    · obtain ⟨b₁, b₂, hb12, hS⟩ := Finset.card_eq_two.mp h2
      have hmem1 : b₁ ∈ S := by rw [hS]; simp
      have hmem2 : b₂ ∈ S := by rw [hS]; simp
      obtain ⟨hne1, hadj1⟩ := Finset.mem_erase.mp hmem1
      obtain ⟨hne2, hadj2⟩ := Finset.mem_erase.mp hmem2
      refine ⟨some b₁, some b₂, fun x hux hxa ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
        fun x hx heq ↦ ?_⟩
      · have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hxa, (T.mem_neighborFinset u x).mpr hux⟩
        rw [hS, Finset.mem_insert, Finset.mem_singleton] at hxS
        exact hxS.imp (fun e ↦ congrArg some e.symm) (fun e ↦ congrArg some e.symm)
      · obtain rfl := Option.some.inj hx; exact ⟨(T.mem_neighborFinset u b₁).mp hadj1, hne1⟩
      · obtain rfl := Option.some.inj hx; exact ⟨(T.mem_neighborFinset u b₂).mp hadj2, hne2⟩
      · exact hb12 ((Option.some.inj hx).trans (Option.some.inj heq).symm)
  have hC0_ne_v0 : ∀ {x}, isC0 x → x ≠ v₀ := fun h ↦ (hC0_adj_v0 h).ne
  have hC0_ne_v1 : ∀ {x}, isC0 x → x ≠ v₁ := fun ⟨_, _, hfx, _⟩ e ↦ by
    rw [e, hv₁] at hfx; simp at hfx
  have hC1_ne_v0 : ∀ {y}, isC1 y → y ≠ v₀ := fun ⟨_, _, hfy, _⟩ e ↦ by
    rw [e, hv₀] at hfy; simp at hfy
  have hC1_ne_v1 : ∀ {y}, isC1 y → y ≠ v₁ := fun h ↦ (hC1_adj_v1 h).ne
  have hC2_ne_v0 : ∀ {z}, isC2 z → z ≠ v₀ := fun ⟨_, _, hfz, _⟩ e ↦ by
    rw [e, hv₀] at hfz; simp at hfz
  have hC2_ne_v1 : ∀ {z}, isC2 z → z ≠ v₁ := fun ⟨_, _, hfz, _⟩ e ↦ by
    rw [e, hv₁] at hfz; simp at hfz
  have hC0_ne_C1 : ∀ {x y}, isC0 x → isC1 y → x ≠ y :=
    fun ⟨_, jx, hfx, hcx⟩ ⟨_, jy, hfy, hcy⟩ e ↦ by
      rw [e, hfy] at hfx; injection hfx with hp; injection hp with _ hj
      rw [← hj] at hcx; exact (by decide : (0 : ZMod 3) ≠ 1) (hcx.symm.trans hcy)
  have hC0_ne_C2 : ∀ {x z}, isC0 x → isC2 z → x ≠ z :=
    fun ⟨_, jx, hfx, hcx⟩ ⟨_, jz, hfz, hcz⟩ e ↦ by
      rw [e, hfz] at hfx; injection hfx with hp; injection hp with _ hj
      rw [← hj] at hcx; exact (by decide : (0 : ZMod 3) ≠ 2) (hcx.symm.trans hcz)
  have hC1_ne_C2 : ∀ {y z}, isC1 y → isC2 z → y ≠ z :=
    fun ⟨_, jy, hfy, hcy⟩ ⟨_, jz, hfz, hcz⟩ e ↦ by
      rw [e, hfz] at hfy; injection hfy with hp; injection hp with _ hj
      rw [← hj] at hcy; exact (by decide : (1 : ZMod 3) ≠ 2) (hcy.symm.trans hcz)
  rcases hP_len_34 with hlen3 | hlen4
  · -- Bridge of length 3 (`v₀ — a₀ — a₁ — v₁`): embed `T` into `treeS81` and bound `diam ≤ 7`.
    right
    let a₀ : W := P.getVert 1
    let a₁ : W := P.getVert 2
    have hva0 : T.Adj v₀ a₀ := by
      simpa [a₀, P.getVert_zero] using hPseqT.adj_succ (i := 0) (by omega)
    have ha01 : T.Adj a₀ a₁ := by simpa [a₀, a₁] using hPseqT.adj_succ (i := 1) (by omega)
    have ha1v : T.Adj a₁ v₁ := by
      have := hPseqT.adj_succ (i := 2) (by omega)
      have hend : P.getVert 3 = v₁ := by rw [← hlen3, P.getVert_length]
      simpa [a₁, hend] using this
    have ha₀C0 : isC0 a₀ := h_adj_v0_iff.mp hva0
    have ha₁C1 : isC1 a₁ := h_adj_v1_iff.mp ha1v.symm
    have hP_eq : P = .cons hva0 (.cons ha01 (.cons ha1v .nil)) := hpath3_uniq ha₀C0 ha₁C1 ha01
    have hno_other_01 : ∀ {x y : W}, isC0 x → isC1 y → T.Adj x y → x = a₀ ∧ y = a₁ := by
      intro x y hx hy hxy
      have hq := (hpath3_uniq hx hy hxy).symm.trans hP_eq
      have h1 := congrArg (fun w : T.Walk v₀ v₁ ↦ w.getVert 1) hq
      have h2 := congrArg (fun w : T.Walk v₀ v₁ ↦ w.getVert 2) hq
      exact ⟨h1, h2⟩
    have hno_C2_both : ∀ {z x y : W}, isC2 z → isC0 x → isC1 y → T.Adj z x → ¬ T.Adj z y := by
      intro z x y hz hx hy hzx hzy
      have hq := (hpath4_uniq hx hz hy hzx.symm hzy).symm.trans hP_eq
      have := congrArg Walk.length hq
      simp at this
    obtain ⟨b₁, b₂, hb_cov, hb1_spec, hb2_spec, hb12⟩ := htwo_other v₀ a₀ hva0
    obtain ⟨c₁, c₂, hc_cov, hc1_spec, hc2_spec, hc12⟩ := htwo_other v₁ a₁ ha1v.symm
    let φ : W → Fin 8 ⊕ Fin 6 := fun w ↦
      if w = v₀ then .inl 2
      else if w = v₁ then .inl 5
      else if w = a₀ then .inl 3
      else if w = a₁ then .inl 4
      else if b₁ = some w then .inl 1
      else if b₂ = some w then .inr 0
      else if c₁ = some w then .inl 6
      else if c₂ = some w then .inr 4
      else if T.Adj w a₀ then .inr 2
      else if T.Adj w a₁ then .inr 3
      else if ∃ x, b₁ = some x ∧ T.Adj w x then .inl 0
      else if ∃ x, b₂ = some x ∧ T.Adj w x then .inr 1
      else if ∃ y, c₁ = some y ∧ T.Adj w y then .inl 7
      else .inr 5
    have hφ_v0 : φ v₀ = .inl 2 := by simp [φ]
    have hφ_v1 : φ v₁ = .inl 5 := by simp [φ, hne01.symm]
    have hφ_a0 : φ a₀ = .inl 3 := by simp [φ, hC0_ne_v0 ha₀C0, hC0_ne_v1 ha₀C0]
    have hφ_a1 : φ a₁ = .inl 4 := by
      simp [φ, hC1_ne_v0 ha₁C1, hC1_ne_v1 ha₁C1, (hC0_ne_C1 ha₀C0 ha₁C1).symm]
    have hφ_b1 : ∀ {x}, b₁ = some x → φ x = .inl 1 := fun {x} hx ↦ by
      obtain ⟨hvx, hxa⟩ := hb1_spec x hx
      have hxC0 : isC0 x := h_adj_v0_iff.mp hvx
      simp [φ, hC0_ne_v0 hxC0, hC0_ne_v1 hxC0, hxa, hC0_ne_C1 hxC0 ha₁C1, hx]
    have hφ_b2 : ∀ {x}, b₂ = some x → φ x = .inr 0 := fun {x} hx ↦ by
      obtain ⟨hvx, hxa⟩ := hb2_spec x hx
      have hxC0 : isC0 x := h_adj_v0_iff.mp hvx
      have hnb1 : b₁ ≠ some x := fun e ↦ hb12 x e hx
      simp [φ, hC0_ne_v0 hxC0, hC0_ne_v1 hxC0, hxa, hC0_ne_C1 hxC0 ha₁C1, hnb1, hx]
    have hφ_c1 : ∀ {y}, c₁ = some y → φ y = .inl 6 := fun {y} hy ↦ by
      obtain ⟨hvy, hya⟩ := hc1_spec y hy
      have hyC1 : isC1 y := h_adj_v1_iff.mp hvy
      have hnb1 : b₁ ≠ some y := fun e ↦
        hC0_ne_C1 (h_adj_v0_iff.mp (hb1_spec y e).1) hyC1 rfl
      have hnb2 : b₂ ≠ some y := fun e ↦
        hC0_ne_C1 (h_adj_v0_iff.mp (hb2_spec y e).1) hyC1 rfl
      simp [φ, hC1_ne_v0 hyC1, hC1_ne_v1 hyC1, (hC0_ne_C1 ha₀C0 hyC1).symm, hya, hnb1, hnb2, hy]
    have hφ_c2 : ∀ {y}, c₂ = some y → φ y = .inr 4 := fun {y} hy ↦ by
      obtain ⟨hvy, hya⟩ := hc2_spec y hy
      have hyC1 : isC1 y := h_adj_v1_iff.mp hvy
      have hnb1 : b₁ ≠ some y := fun e ↦
        hC0_ne_C1 (h_adj_v0_iff.mp (hb1_spec y e).1) hyC1 rfl
      have hnb2 : b₂ ≠ some y := fun e ↦
        hC0_ne_C1 (h_adj_v0_iff.mp (hb2_spec y e).1) hyC1 rfl
      have hnc1 : c₁ ≠ some y := fun e ↦ hc12 y e hy
      simp [φ, hC1_ne_v0 hyC1, hC1_ne_v1 hyC1, (hC0_ne_C1 ha₀C0 hyC1).symm, hya,
        hnb1, hnb2, hnc1, hy]
    have hφ_C2 : ∀ {z}, isC2 z →
        (T.Adj z a₀ ∧ φ z = .inr 2) ∨
        (T.Adj z a₁ ∧ φ z = .inr 3) ∨
        (∃ x, b₁ = some x ∧ T.Adj z x ∧ φ z = .inl 0) ∨
        (∃ x, b₂ = some x ∧ T.Adj z x ∧ φ z = .inr 1) ∨
        (∃ y, c₁ = some y ∧ T.Adj z y ∧ φ z = .inl 7) ∨
        (∃ y, c₂ = some y ∧ T.Adj z y ∧ φ z = .inr 5) := by
      intro z hz
      have hnz0 : z ≠ v₀ := hC2_ne_v0 hz
      have hnz1 : z ≠ v₁ := hC2_ne_v1 hz
      have hnza0 : z ≠ a₀ := (hC0_ne_C2 ha₀C0 hz).symm
      have hnza1 : z ≠ a₁ := (hC1_ne_C2 ha₁C1 hz).symm
      have hnb1 : b₁ ≠ some z := fun e ↦ hC0_ne_C2 (h_adj_v0_iff.mp (hb1_spec z e).1) hz rfl
      have hnb2 : b₂ ≠ some z := fun e ↦ hC0_ne_C2 (h_adj_v0_iff.mp (hb2_spec z e).1) hz rfl
      have hnc1 : c₁ ≠ some z := fun e ↦ hC1_ne_C2 (h_adj_v1_iff.mp (hc1_spec z e).1) hz rfl
      have hnc2 : c₂ ≠ some z := fun e ↦ hC1_ne_C2 (h_adj_v1_iff.mp (hc2_spec z e).1) hz rfl
      obtain ⟨u, hzu, hu0 | hu1⟩ := hC2_has_nbr hz
      · have hnot_C1 : ∀ y, isC1 y → ¬ T.Adj z y := fun y hy ↦ hno_C2_both hz hu0 hy hzu
        have hnot_a1 : ¬ T.Adj z a₁ := hnot_C1 a₁ ha₁C1
        by_cases hua0 : u = a₀
        · subst hua0
          exact Or.inl ⟨hzu, by simp [φ, hnz0, hnz1, hnza0, hnza1, hnb1, hnb2, hnc1, hnc2, hzu]⟩
        · have hnot_a0 : ¬ T.Adj z a₀ := fun h ↦ hua0 (hC2_uniq_C0 hz hu0 ha₀C0 hzu h)
          rcases hb_cov u (hC0_adj_v0 hu0).symm hua0 with hu_b1 | hu_b2
          · have hyes : ∃ x, b₁ = some x ∧ T.Adj z x := ⟨u, hu_b1, hzu⟩
            refine Or.inr (Or.inr (Or.inl ⟨u, hu_b1, hzu, ?_⟩))
            simp [φ, hnz0, hnz1, hnza0, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_a0, hnot_a1, hyes]
          · have hnot_b1 : ¬ ∃ x, b₁ = some x ∧ T.Adj z x := by
              rintro ⟨x, hxb1, hzx⟩
              have hux : u = x := hC2_uniq_C0 hz hu0 (h_adj_v0_iff.mp (hb1_spec x hxb1).1) hzu hzx
              subst hux; exact hb12 u hxb1 hu_b2
            have hyes : ∃ x, b₂ = some x ∧ T.Adj z x := ⟨u, hu_b2, hzu⟩
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu_b2, hzu, ?_⟩)))
            simp [φ, hnz0, hnz1, hnza0, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_a0, hnot_a1,
              hnot_b1, hyes]
      · have hnot_C0 : ∀ x, isC0 x → ¬ T.Adj z x := fun x hx hzx ↦ hno_C2_both hz hx hu1 hzx hzu
        have hnot_a0 : ¬ T.Adj z a₀ := hnot_C0 a₀ ha₀C0
        have hnot_b1 : ¬ ∃ x, b₁ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦
          hnot_C0 x (h_adj_v0_iff.mp (hb1_spec x hx).1) hzx
        have hnot_b2 : ¬ ∃ x, b₂ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦
          hnot_C0 x (h_adj_v0_iff.mp (hb2_spec x hx).1) hzx
        by_cases hua1 : u = a₁
        · subst hua1
          exact Or.inr (Or.inl ⟨hzu, by
            simp [φ, hnz0, hnz1, hnza0, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_a0, hzu]⟩)
        · have hnot_a1 : ¬ T.Adj z a₁ := fun h ↦ hua1 (hC2_uniq_C1 hz hu1 ha₁C1 hzu h)
          rcases hc_cov u (hC1_adj_v1 hu1).symm hua1 with hu_c1 | hu_c2
          · have hyes : ∃ y, c₁ = some y ∧ T.Adj z y := ⟨u, hu_c1, hzu⟩
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu_c1, hzu, ?_⟩))))
            simp [φ, hnz0, hnz1, hnza0, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_a0, hnot_a1,
              hnot_b1, hnot_b2, hyes]
          · have hnot_c1 : ¬ ∃ y, c₁ = some y ∧ T.Adj z y := by
              rintro ⟨y, hyc1, hzy⟩
              have huy : u = y := hC2_uniq_C1 hz hu1 (h_adj_v1_iff.mp (hc1_spec y hyc1).1) hzu hzy
              subst huy; exact hc12 u hyc1 hu_c2
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu_c2, hzu, ?_⟩))))
            simp [φ, hnz0, hnz1, hnza0, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_a0, hnot_a1,
              hnot_b1, hnot_b2, hnot_c1]
    have hφ_cases : ∀ w : W,
        (w = v₀ ∧ φ w = .inl 2) ∨ (w = v₁ ∧ φ w = .inl 5) ∨
        (w = a₀ ∧ φ w = .inl 3) ∨ (w = a₁ ∧ φ w = .inl 4) ∨
        (b₁ = some w ∧ φ w = .inl 1) ∨ (b₂ = some w ∧ φ w = .inr 0) ∨
        (c₁ = some w ∧ φ w = .inl 6) ∨ (c₂ = some w ∧ φ w = .inr 4) ∨
        (isC2 w ∧ T.Adj w a₀ ∧ φ w = .inr 2) ∨
        (isC2 w ∧ T.Adj w a₁ ∧ φ w = .inr 3) ∨
        (isC2 w ∧ ∃ x, b₁ = some x ∧ T.Adj w x ∧ φ w = .inl 0) ∨
        (isC2 w ∧ ∃ x, b₂ = some x ∧ T.Adj w x ∧ φ w = .inr 1) ∨
        (isC2 w ∧ ∃ y, c₁ = some y ∧ T.Adj w y ∧ φ w = .inl 7) ∨
        (isC2 w ∧ ∃ y, c₂ = some y ∧ T.Adj w y ∧ φ w = .inr 5) := by
      intro w
      rcases hpart w with rfl | rfl | hw0 | hw1 | hw2
      · exact Or.inl ⟨rfl, hφ_v0⟩
      · exact Or.inr (Or.inl ⟨rfl, hφ_v1⟩)
      · by_cases h : w = a₀
        · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, hφ_a0⟩))
        · rcases hb_cov w (hC0_adj_v0 hw0).symm h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hφ_b1 h1⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hφ_b2 h2⟩)))))
      · by_cases h : w = a₁
        · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hφ_a1⟩)))
        · rcases hc_cov w (hC1_adj_v1 hw1).symm h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hφ_c1 h1⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨h2, hφ_c2 h2⟩)))))))
      · rcases hφ_C2 hw2 with h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hw2, h1⟩))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hw2, h2⟩)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hw2, h3⟩))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨hw2, h4⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨hw2, h5⟩))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr ⟨hw2, h6⟩))))))))))))
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      rcases hφ_cases x with ⟨hx0, hx⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ | ⟨hx1, hx⟩ |
        ⟨hx1, hx⟩ | ⟨hx1, hx⟩ | ⟨hx1, hx⟩ | ⟨hxC, hxA, hx⟩ | ⟨hxC, hxA, hx⟩ |
        ⟨hxC, u, hu, hxA, hx⟩ | ⟨hxC, u, hu, hxA, hx⟩ | ⟨hxC, u, hu, hxA, hx⟩ |
        ⟨hxC, u, hu, hxA, hx⟩ <;>
      rcases hφ_cases y with ⟨hy0, hy⟩ | ⟨hy0, hy⟩ | ⟨hy0, hy⟩ | ⟨hy0, hy⟩ | ⟨hy1, hy⟩ |
        ⟨hy1, hy⟩ | ⟨hy1, hy⟩ | ⟨hy1, hy⟩ | ⟨hyC, hyA, hy⟩ | ⟨hyC, hyA, hy⟩ |
        ⟨hyC, u', hu', hyA, hy⟩ | ⟨hyC, u', hu', hyA, hy⟩ | ⟨hyC, u', hu', hyA, hy⟩ |
        ⟨hyC, u', hu', hyA, hy⟩ <;>
      rw [hx, hy] at hxy <;> simp at hxy
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact hC0_uniq_C2 ha₀C0 hxC hyC hxA.symm hyA.symm
      · exact hC1_uniq_C2 ha₁C1 hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC0_uniq_C2 (h_adj_v0_iff.mp (hb1_spec u hu).1) hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC0_uniq_C2 (h_adj_v0_iff.mp (hb2_spec u hu).1) hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC1_uniq_C2 (h_adj_v1_iff.mp (hc1_spec u hu).1) hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC1_uniq_C2 (h_adj_v1_iff.mp (hc2_spec u hu).1) hxC hyC hxA.symm hyA.symm
    have hφ_adj : ∀ {x y : W}, T.Adj x y → treeS81.Adj (φ x) (φ y) := by
      have hdir : ∀ {x y : W}, T.Adj x y → (x = v₀ ∨ x = v₁ ∨ isC0 x ∨ isC1 x) →
          treeS81.Adj (φ x) (φ y) := by
        intro x y hxy hxkind
        rcases hxkind with rfl | rfl | hx0 | hx1
        · rw [hφ_v0]
          by_cases hya : y = a₀
          · subst hya; rw [hφ_a0]; decide
          · rcases hb_cov y hxy hya with hyb1 | hyb2
            · rw [hφ_b1 hyb1]; decide
            · rw [hφ_b2 hyb2]; decide
        · rw [hφ_v1]
          by_cases hya : y = a₁
          · subst hya; rw [hφ_a1]; decide
          · rcases hc_cov y hxy hya with hyc1 | hyc2
            · rw [hφ_c1 hyc1]; decide
            · rw [hφ_c2 hyc2]; decide
        · rcases hpart y with rfl | rfl | hy0 | hy1 | hy2
          · rw [hφ_v0]
            by_cases hxa : x = a₀
            · subst hxa; rw [hφ_a0]; decide
            · rcases hb_cov x hxy.symm hxa with hxb1 | hxb2
              · rw [hφ_b1 hxb1]; decide
              · rw [hφ_b2 hxb2]; decide
          · exact False.elim (hC0_ne_C1 hx0 (h_adj_v1_iff.mp hxy.symm) rfl)
          · exact False.elim (hC0_not_adj_C0 hx0 hy0 hxy)
          · obtain ⟨rfl, rfl⟩ := hno_other_01 hx0 hy1 hxy
            rw [hφ_a0, hφ_a1]; decide
          · rcases hφ_C2 hy2 with ⟨hya0, hφy⟩ | ⟨hya1, _⟩ | ⟨u, hub1, hyu, hφy⟩ |
              ⟨u, hub2, hyu, hφy⟩ | ⟨u, huc1, hyu, _⟩ | ⟨u, huc2, hyu, _⟩
            · have heq := hC2_uniq_C0 hy2 hx0 ha₀C0 hxy.symm hya0
              rw [heq, hφ_a0, hφy]; decide
            · exact False.elim (hno_C2_both hy2 hx0 ha₁C1 hxy.symm hya1)
            · have heq := hC2_uniq_C0 hy2 hx0 (h_adj_v0_iff.mp (hb1_spec u hub1).1) hxy.symm hyu
              rw [heq, hφ_b1 hub1, hφy]; decide
            · have heq := hC2_uniq_C0 hy2 hx0 (h_adj_v0_iff.mp (hb2_spec u hub2).1) hxy.symm hyu
              rw [heq, hφ_b2 hub2, hφy]; decide
            · exact False.elim (hno_C2_both hy2 hx0 (h_adj_v1_iff.mp (hc1_spec u huc1).1)
                hxy.symm hyu)
            · exact False.elim (hno_C2_both hy2 hx0 (h_adj_v1_iff.mp (hc2_spec u huc2).1)
                hxy.symm hyu)
        · rcases hpart y with rfl | rfl | hy0 | hy1 | hy2
          · exact False.elim (hC0_ne_C1 (h_adj_v0_iff.mp hxy.symm) hx1 rfl)
          · rw [hφ_v1]
            by_cases hxa : x = a₁
            · subst hxa; rw [hφ_a1]; decide
            · rcases hc_cov x hxy.symm hxa with hxc1 | hxc2
              · rw [hφ_c1 hxc1]; decide
              · rw [hφ_c2 hxc2]; decide
          · obtain ⟨rfl, rfl⟩ := hno_other_01 hy0 hx1 hxy.symm
            rw [hφ_a0, hφ_a1]; decide
          · exact False.elim (hC1_not_adj_C1 hx1 hy1 hxy)
          · rcases hφ_C2 hy2 with ⟨hya0, _⟩ | ⟨hya1, hφy⟩ | ⟨u, hub1, hyu, _⟩ |
              ⟨u, hub2, hyu, _⟩ | ⟨u, huc1, hyu, hφy⟩ | ⟨u, huc2, hyu, hφy⟩
            · exact False.elim (hno_C2_both hy2 ha₀C0 hx1 hya0 hxy.symm)
            · have heq := hC2_uniq_C1 hy2 hx1 ha₁C1 hxy.symm hya1
              rw [heq, hφ_a1, hφy]; decide
            · exact False.elim (hno_C2_both hy2 (h_adj_v0_iff.mp (hb1_spec u hub1).1) hx1
                hyu hxy.symm)
            · exact False.elim (hno_C2_both hy2 (h_adj_v0_iff.mp (hb2_spec u hub2).1) hx1
                hyu hxy.symm)
            · have heq := hC2_uniq_C1 hy2 hx1 (h_adj_v1_iff.mp (hc1_spec u huc1).1) hxy.symm hyu
              rw [heq, hφ_c1 huc1, hφy]; decide
            · have heq := hC2_uniq_C1 hy2 hx1 (h_adj_v1_iff.mp (hc2_spec u huc2).1) hxy.symm hyu
              rw [heq, hφ_c2 huc2, hφy]; decide
      intro x y hxy
      rcases hpart x with rfl | rfl | hx0 | hx1 | hx2
      · exact hdir hxy (Or.inl rfl)
      · exact hdir hxy (Or.inr (Or.inl rfl))
      · exact hdir hxy (Or.inr (Or.inr (Or.inl hx0)))
      · exact hdir hxy (Or.inr (Or.inr (Or.inr hx1)))
      · rcases hpart y with rfl | rfl | hy0 | hy1 | hy2
        · exact False.elim (hC2_not_adj_v0 hx2 hxy)
        · exact False.elim (hC2_not_adj_v1 hx2 hxy)
        · exact (hdir hxy.symm (Or.inr (Or.inr (Or.inl hy0)))).symm
        · exact (hdir hxy.symm (Or.inr (Or.inr (Or.inr hy1)))).symm
        · exact False.elim (hC2_not_adj_C2 hx2 hy2 hxy)
    have hsubS81 : T ⊑ treeS81 := ⟨{ toHom := ⟨φ, hφ_adj⟩, injective' := hφ_inj }⟩
    have hdiam7 : T.diam ≤ 7 := by
      have hed : ∀ u v : Fin 8 ⊕ Fin 6, treeS81.edist u v ≤ 7 := by
        have hside : ∀ u : Fin 8 ⊕ Fin 6,
            treeS81.edist u (.inl 3) ≤ 3 ∨ treeS81.edist u (.inl 4) ≤ 3 := by
          have hadj : ∀ a b : Fin 8 ⊕ Fin 6, treeS81.Adj a b → treeS81.edist a b = 1 :=
            fun _ _ h ↦ edist_eq_one_iff_adj.mpr h
          have hstep2 : ∀ a b c : Fin 8 ⊕ Fin 6, treeS81.Adj a b → treeS81.Adj b c →
              treeS81.edist a c ≤ 2 := fun a b c h1 h2 ↦
            SimpleGraph.edist_triangle.trans (by rw [hadj _ _ h1, hadj _ _ h2]; rfl)
          have hstep3 : ∀ a b c d : Fin 8 ⊕ Fin 6, treeS81.Adj a b → treeS81.Adj b c →
              treeS81.Adj c d → treeS81.edist a d ≤ 3 := fun a b c d h1 h2 h3 ↦
            SimpleGraph.edist_triangle.trans
              ((add_le_add (hstep2 a b c h1 h2) (hadj _ _ h3).le).trans (by decide))
          rintro (i | a)
          · fin_cases i
            · exact Or.inl (hstep3 (.inl 0) (.inl 1) (.inl 2) (.inl 3)
                (by decide) (by decide) (by decide))
            · exact Or.inl ((hstep2 (.inl 1) (.inl 2) (.inl 3)
                (by decide) (by decide)).trans (by decide))
            · exact Or.inl ((hadj (.inl 2) (.inl 3) (by decide)).le.trans (by decide))
            · exact Or.inl (by simp)
            · exact Or.inr (by simp)
            · exact Or.inr ((hadj (.inl 5) (.inl 4) (by decide)).le.trans (by decide))
            · exact Or.inr ((hstep2 (.inl 6) (.inl 5) (.inl 4)
                (by decide) (by decide)).trans (by decide))
            · exact Or.inr (hstep3 (.inl 7) (.inl 6) (.inl 5) (.inl 4)
                (by decide) (by decide) (by decide))
          · fin_cases a
            · exact Or.inl ((hstep2 (.inr 0) (.inl 2) (.inl 3)
                (by decide) (by decide)).trans (by decide))
            · exact Or.inl (hstep3 (.inr 1) (.inr 0) (.inl 2) (.inl 3)
                (by decide) (by decide) (by decide))
            · exact Or.inl ((hadj (.inr 2) (.inl 3) (by decide)).le.trans (by decide))
            · exact Or.inr ((hadj (.inr 3) (.inl 4) (by decide)).le.trans (by decide))
            · exact Or.inr ((hstep2 (.inr 4) (.inl 5) (.inl 4)
                (by decide) (by decide)).trans (by decide))
            · exact Or.inr (hstep3 (.inr 5) (.inr 4) (.inl 5) (.inl 4)
                (by decide) (by decide) (by decide))
        intro u v
        have hcomm : ∀ a b : Fin 8 ⊕ Fin 6, treeS81.edist a b = treeS81.edist b a :=
          fun _ _ ↦ SimpleGraph.edist_comm
        have h34 : treeS81.edist (.inl 3) (.inl 4) = 1 := edist_eq_one_iff_adj.mpr (by decide)
        have h43 : treeS81.edist (.inl 4) (.inl 3) = 1 := edist_eq_one_iff_adj.mpr (by decide)
        rcases hside u with hu | hu <;> rcases hside v with hv | hv
        · calc treeS81.edist u v
              ≤ treeS81.edist u (.inl 3) + treeS81.edist (.inl 3) v := SimpleGraph.edist_triangle
            _ = treeS81.edist u (.inl 3) + treeS81.edist v (.inl 3) := by rw [hcomm (.inl 3) v]
            _ ≤ 3 + 3 := add_le_add hu hv
            _ ≤ 7 := by decide
        · calc treeS81.edist u v
              ≤ treeS81.edist u (.inl 3) + treeS81.edist (.inl 3) v := SimpleGraph.edist_triangle
            _ ≤ treeS81.edist u (.inl 3) +
                (treeS81.edist (.inl 3) (.inl 4) + treeS81.edist (.inl 4) v) :=
                add_le_add rfl.le SimpleGraph.edist_triangle
            _ = treeS81.edist u (.inl 3) + (1 + treeS81.edist v (.inl 4)) := by
                rw [h34, hcomm (.inl 4) v]
            _ ≤ 3 + (1 + 3) := add_le_add hu (add_le_add rfl.le hv)
            _ = 7 := rfl
        · calc treeS81.edist u v
              ≤ treeS81.edist u (.inl 4) + treeS81.edist (.inl 4) v := SimpleGraph.edist_triangle
            _ ≤ treeS81.edist u (.inl 4) +
                (treeS81.edist (.inl 4) (.inl 3) + treeS81.edist (.inl 3) v) :=
                add_le_add rfl.le SimpleGraph.edist_triangle
            _ = treeS81.edist u (.inl 4) + (1 + treeS81.edist v (.inl 3)) := by
                rw [h43, hcomm (.inl 3) v]
            _ ≤ 3 + (1 + 3) := add_le_add hu (add_le_add rfl.le hv)
            _ = 7 := rfl
        · calc treeS81.edist u v
              ≤ treeS81.edist u (.inl 4) + treeS81.edist (.inl 4) v := SimpleGraph.edist_triangle
            _ = treeS81.edist u (.inl 4) + treeS81.edist v (.inl 4) := by rw [hcomm (.inl 4) v]
            _ ≤ 3 + 3 := add_le_add hu hv
            _ ≤ 7 := by decide
      have : Nonempty W := hT.connected.nonempty
      obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
      obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist x y
      let emb : T →g treeS81 := ⟨φ, hφ_adj⟩
      have hqmap : (q.map emb).IsPath := hq.map hφ_inj
      obtain ⟨r, hr, hrlen⟩ := isTree_treeS81.connected.exists_path_of_dist (φ x) (φ y)
      have heq : q.map emb = r := Subtype.ext_iff.mp
        (isTree_treeS81.isAcyclic.subsingleton_path (φ x) (φ y) |>.elim ⟨_, hqmap⟩ ⟨r, hr⟩)
      have hdist_eq : T.dist x y = treeS81.dist (φ x) (φ y) := by
        rw [← hqlen, ← Walk.length_map emb q, heq, hrlen]
      have hle7 : (treeS81.dist (φ x) (φ y) : ℕ∞) ≤ 7 := by
        rw [(isTree_treeS81.connected (φ x) (φ y)).coe_dist_eq_edist]
        exact hed (φ x) (φ y)
      have : treeS81.dist (φ x) (φ y) ≤ 7 := by exact_mod_cast hle7
      omega
    exact ⟨hsubS81, hdiam7⟩
  · -- Bridge of length 4 (`v₀ — a₀ — z₀ — a₁ — v₁`): embed `T` into `treeT9Star`, and into
    -- `treeS8_0001` whenever `T.diam ≤ 7`.
    left
    let a₀ : W := P.getVert 1
    let z₀ : W := P.getVert 2
    let a₁ : W := P.getVert 3
    have hva0 : T.Adj v₀ a₀ := by
      simpa [a₀, P.getVert_zero] using hPseqT.adj_succ (i := 0) (by omega)
    have ha0z : T.Adj a₀ z₀ := by simpa [a₀, z₀] using hPseqT.adj_succ (i := 1) (by omega)
    have hza1 : T.Adj z₀ a₁ := by simpa [z₀, a₁] using hPseqT.adj_succ (i := 2) (by omega)
    have ha1v : T.Adj a₁ v₁ := by
      have := hPseqT.adj_succ (i := 3) (by omega)
      have hend : P.getVert 4 = v₁ := by rw [← hlen4, P.getVert_length]
      simpa [a₁, hend] using this
    have ha₀C0 : isC0 a₀ := h_adj_v0_iff.mp hva0
    have ha₁C1 : isC1 a₁ := h_adj_v1_iff.mp ha1v.symm
    have hz₀C2 : isC2 z₀ := by
      rcases hpart z₀ with h | h | h0 | h1 | h2
      · exact False.elim (ha0z.ne (by
          have : (⟨2, by omega⟩ : Fin (P.length + 1)) = ⟨0, by omega⟩ :=
            hPseqT.injective (h.trans P.getVert_zero.symm)
          have := congrArg Fin.val this; dsimp at this; omega))
      · exact False.elim (hza1.ne (by
          have : (⟨2, by omega⟩ : Fin (P.length + 1)) = ⟨P.length, by omega⟩ :=
            hPseqT.injective (h.trans P.getVert_length.symm)
          have := congrArg Fin.val this; dsimp at this; omega))
      · exact False.elim (hC0_not_adj_C0 ha₀C0 h0 ha0z)
      · exact False.elim (hC1_not_adj_C1 h1 ha₁C1 hza1)
      · exact h2
    have hP_eq : P = .cons hva0 (.cons ha0z (.cons hza1 (.cons ha1v .nil))) :=
      hpath4_uniq ha₀C0 hz₀C2 ha₁C1 ha0z hza1
    have hno_01 : ∀ {x y : W}, isC0 x → isC1 y → ¬ T.Adj x y := by
      intro x y hx hy hxy
      have hq := (hpath3_uniq hx hy hxy).symm.trans hP_eq
      have := congrArg Walk.length hq; simp at this
    have hC2_both_eq : ∀ {z x y : W}, isC2 z → isC0 x → isC1 y →
        T.Adj z x → T.Adj z y → z = z₀ ∧ x = a₀ ∧ y = a₁ := by
      intro z x y hz hx hy hzx hzy
      have hq := (hpath4_uniq hx hz hy hzx.symm hzy).symm.trans hP_eq
      have h1 := congrArg (fun w : T.Walk v₀ v₁ ↦ w.getVert 1) hq
      have h2 := congrArg (fun w : T.Walk v₀ v₁ ↦ w.getVert 2) hq
      have h3 := congrArg (fun w : T.Walk v₀ v₁ ↦ w.getVert 3) hq
      exact ⟨h2, h1, h3⟩
    have ha0_uniq : ∀ {z : W}, isC2 z → T.Adj a₀ z → z = z₀ := fun hz h ↦
      hC0_uniq_C2 ha₀C0 hz hz₀C2 h ha0z
    have ha1_uniq : ∀ {z : W}, isC2 z → T.Adj a₁ z → z = z₀ := fun hz h ↦
      hC1_uniq_C2 ha₁C1 hz hz₀C2 h hza1.symm
    obtain ⟨b₁, b₂, hb_cov, hb1_spec, hb2_spec, hb12⟩ := htwo_other v₀ a₀ hva0
    obtain ⟨c₁, c₂, hc_cov, hc1_spec, hc2_spec, hc12⟩ := htwo_other v₁ a₁ ha1v.symm
    have hC2_classify : ∀ {z : W}, isC2 z → z ≠ z₀ →
        (∃ x, b₁ = some x ∧ T.Adj z x) ∨
        (∃ x, b₂ = some x ∧ T.Adj z x) ∨
        (∃ y, c₁ = some y ∧ T.Adj z y) ∨
        (∃ y, c₂ = some y ∧ T.Adj z y) := by
      intro z hz hzne
      obtain ⟨u, hzu, hu0 | hu1⟩ := hC2_has_nbr hz
      · have hua0 : u ≠ a₀ := fun e ↦ hzne (ha0_uniq hz (e ▸ hzu.symm))
        rcases hb_cov u (hC0_adj_v0 hu0).symm hua0 with h1 | h2
        · exact Or.inl ⟨u, h1, hzu⟩
        · exact Or.inr (Or.inl ⟨u, h2, hzu⟩)
      · have hua1 : u ≠ a₁ := fun e ↦ hzne (ha1_uniq hz (e ▸ hzu.symm))
        rcases hc_cov u (hC1_adj_v1 hu1).symm hua1 with h1 | h2
        · exact Or.inr (Or.inr (Or.inl ⟨u, h1, hzu⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, h2, hzu⟩))
    have hC2_excl : ∀ {z x y : W}, isC2 z → z ≠ z₀ → isC0 x → isC1 y → T.Adj z x → ¬ T.Adj z y :=
      fun hz hzne hx hy hzx hzy ↦ hzne (hC2_both_eq hz hx hy hzx hzy).1
    let ψ : W → (Fin 9 ⊕ Fin 2) ⊕ Fin 2 := fun w ↦
      if w = v₀ then .inl (.inl 2)
      else if w = v₁ then .inl (.inl 6)
      else if w = a₀ then .inl (.inl 3)
      else if w = z₀ then .inl (.inl 4)
      else if w = a₁ then .inl (.inl 5)
      else if b₁ = some w then .inl (.inl 1)
      else if b₂ = some w then .inl (.inr 0)
      else if c₁ = some w then .inl (.inl 7)
      else if c₂ = some w then .inr 0
      else if ∃ x, b₁ = some x ∧ T.Adj w x then .inl (.inl 0)
      else if ∃ x, b₂ = some x ∧ T.Adj w x then .inl (.inr 1)
      else if ∃ y, c₁ = some y ∧ T.Adj w y then .inl (.inl 8)
      else .inr 1
    have hψ_v0 : ψ v₀ = .inl (.inl 2) := by simp [ψ]
    have hψ_v1 : ψ v₁ = .inl (.inl 6) := by simp [ψ, hne01.symm]
    have hψ_a0 : ψ a₀ = .inl (.inl 3) := by simp [ψ, hC0_ne_v0 ha₀C0, hC0_ne_v1 ha₀C0]
    have hψ_z0 : ψ z₀ = .inl (.inl 4) := by
      simp [ψ, hC2_ne_v0 hz₀C2, hC2_ne_v1 hz₀C2, (hC0_ne_C2 ha₀C0 hz₀C2).symm]
    have hψ_a1 : ψ a₁ = .inl (.inl 5) := by
      simp [ψ, hC1_ne_v0 ha₁C1, hC1_ne_v1 ha₁C1, (hC0_ne_C1 ha₀C0 ha₁C1).symm,
        hC1_ne_C2 ha₁C1 hz₀C2]
    have hψ_b1 : ∀ {x}, b₁ = some x → ψ x = .inl (.inl 1) := fun {x} hx ↦ by
      obtain ⟨hvx, hxa⟩ := hb1_spec x hx
      have hxC0 : isC0 x := h_adj_v0_iff.mp hvx
      simp [ψ, hC0_ne_v0 hxC0, hC0_ne_v1 hxC0, hxa, hC0_ne_C2 hxC0 hz₀C2,
        hC0_ne_C1 hxC0 ha₁C1, hx]
    have hψ_b2 : ∀ {x}, b₂ = some x → ψ x = .inl (.inr 0) := fun {x} hx ↦ by
      obtain ⟨hvx, hxa⟩ := hb2_spec x hx
      have hxC0 : isC0 x := h_adj_v0_iff.mp hvx
      have hnb1 : b₁ ≠ some x := fun e ↦ hb12 x e hx
      simp [ψ, hC0_ne_v0 hxC0, hC0_ne_v1 hxC0, hxa, hC0_ne_C2 hxC0 hz₀C2,
        hC0_ne_C1 hxC0 ha₁C1, hnb1, hx]
    have hψ_c1 : ∀ {y}, c₁ = some y → ψ y = .inl (.inl 7) := fun {y} hy ↦ by
      obtain ⟨hvy, hya⟩ := hc1_spec y hy
      have hyC1 : isC1 y := h_adj_v1_iff.mp hvy
      have hnb1 : b₁ ≠ some y := fun e ↦ hC0_ne_C1 (h_adj_v0_iff.mp (hb1_spec y e).1) hyC1 rfl
      have hnb2 : b₂ ≠ some y := fun e ↦ hC0_ne_C1 (h_adj_v0_iff.mp (hb2_spec y e).1) hyC1 rfl
      simp [ψ, hC1_ne_v0 hyC1, hC1_ne_v1 hyC1, (hC0_ne_C1 ha₀C0 hyC1).symm,
        hC1_ne_C2 hyC1 hz₀C2, hya, hnb1, hnb2, hy]
    have hψ_c2 : ∀ {y}, c₂ = some y → ψ y = .inr 0 := fun {y} hy ↦ by
      obtain ⟨hvy, hya⟩ := hc2_spec y hy
      have hyC1 : isC1 y := h_adj_v1_iff.mp hvy
      have hnb1 : b₁ ≠ some y := fun e ↦ hC0_ne_C1 (h_adj_v0_iff.mp (hb1_spec y e).1) hyC1 rfl
      have hnb2 : b₂ ≠ some y := fun e ↦ hC0_ne_C1 (h_adj_v0_iff.mp (hb2_spec y e).1) hyC1 rfl
      have hnc1 : c₁ ≠ some y := fun e ↦ hc12 y e hy
      simp [ψ, hC1_ne_v0 hyC1, hC1_ne_v1 hyC1, (hC0_ne_C1 ha₀C0 hyC1).symm,
        hC1_ne_C2 hyC1 hz₀C2, hya, hnb1, hnb2, hnc1, hy]
    have hψ_C2 : ∀ {z}, isC2 z → z ≠ z₀ →
        (∃ x, b₁ = some x ∧ T.Adj z x ∧ ψ z = .inl (.inl 0)) ∨
        (∃ x, b₂ = some x ∧ T.Adj z x ∧ ψ z = .inl (.inr 1)) ∨
        (∃ y, c₁ = some y ∧ T.Adj z y ∧ ψ z = .inl (.inl 8)) ∨
        (∃ y, c₂ = some y ∧ T.Adj z y ∧ ψ z = .inr 1) := by
      intro z hz hzne
      have hnz0 := hC2_ne_v0 hz; have hnz1 := hC2_ne_v1 hz
      have hnza0 := (hC0_ne_C2 ha₀C0 hz).symm; have hnza1 := (hC1_ne_C2 ha₁C1 hz).symm
      have hnb1 : b₁ ≠ some z := fun e ↦ hC0_ne_C2 (h_adj_v0_iff.mp (hb1_spec z e).1) hz rfl
      have hnb2 : b₂ ≠ some z := fun e ↦ hC0_ne_C2 (h_adj_v0_iff.mp (hb2_spec z e).1) hz rfl
      have hnc1 : c₁ ≠ some z := fun e ↦ hC1_ne_C2 (h_adj_v1_iff.mp (hc1_spec z e).1) hz rfl
      have hnc2 : c₂ ≠ some z := fun e ↦ hC1_ne_C2 (h_adj_v1_iff.mp (hc2_spec z e).1) hz rfl
      rcases hC2_classify hz hzne with ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩ | ⟨u, hu, hzu⟩
      · have hyes : ∃ x, b₁ = some x ∧ T.Adj z x := ⟨u, hu, hzu⟩
        refine Or.inl ⟨u, hu, hzu, ?_⟩
        simp [ψ, hnz0, hnz1, hnza0, hzne, hnza1, hnb1, hnb2, hnc1, hnc2, hyes]
      · have hnot_b1 : ¬ ∃ x, b₁ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦ by
          have heq := hC2_uniq_C0 hz (h_adj_v0_iff.mp (hb2_spec u hu).1)
            (h_adj_v0_iff.mp (hb1_spec x hx).1) hzu hzx
          rw [← heq] at hx; exact hb12 u hx hu
        have hyes : ∃ x, b₂ = some x ∧ T.Adj z x := ⟨u, hu, hzu⟩
        refine Or.inr (Or.inl ⟨u, hu, hzu, ?_⟩)
        simp [ψ, hnz0, hnz1, hnza0, hzne, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_b1, hyes]
      · have hnot_b1 : ¬ ∃ x, b₁ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦
          hC2_excl hz hzne (h_adj_v0_iff.mp (hb1_spec x hx).1)
            (h_adj_v1_iff.mp (hc1_spec u hu).1) hzx hzu
        have hnot_b2 : ¬ ∃ x, b₂ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦
          hC2_excl hz hzne (h_adj_v0_iff.mp (hb2_spec x hx).1)
            (h_adj_v1_iff.mp (hc1_spec u hu).1) hzx hzu
        have hyes : ∃ y, c₁ = some y ∧ T.Adj z y := ⟨u, hu, hzu⟩
        refine Or.inr (Or.inr (Or.inl ⟨u, hu, hzu, ?_⟩))
        simp [ψ, hnz0, hnz1, hnza0, hzne, hnza1, hnb1, hnb2, hnc1, hnc2, hnot_b1, hnot_b2, hyes]
      · have hnot_b1 : ¬ ∃ x, b₁ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦
          hC2_excl hz hzne (h_adj_v0_iff.mp (hb1_spec x hx).1)
            (h_adj_v1_iff.mp (hc2_spec u hu).1) hzx hzu
        have hnot_b2 : ¬ ∃ x, b₂ = some x ∧ T.Adj z x := fun ⟨x, hx, hzx⟩ ↦
          hC2_excl hz hzne (h_adj_v0_iff.mp (hb2_spec x hx).1)
            (h_adj_v1_iff.mp (hc2_spec u hu).1) hzx hzu
        have hnot_c1 : ¬ ∃ y, c₁ = some y ∧ T.Adj z y := fun ⟨y, hy, hzy⟩ ↦ by
          have heq := hC2_uniq_C1 hz (h_adj_v1_iff.mp (hc2_spec u hu).1)
            (h_adj_v1_iff.mp (hc1_spec y hy).1) hzu hzy
          rw [← heq] at hy; exact hc12 u hy hu
        refine Or.inr (Or.inr (Or.inr ⟨u, hu, hzu, ?_⟩))
        simp [ψ, hnz0, hnz1, hnza0, hzne, hnza1, hnb1, hnb2, hnc1, hnc2,
          hnot_b1, hnot_b2, hnot_c1]
    have hψ_cases : ∀ w : W,
        (w = v₀ ∧ ψ w = .inl (.inl 2)) ∨ (w = v₁ ∧ ψ w = .inl (.inl 6)) ∨
        (w = a₀ ∧ ψ w = .inl (.inl 3)) ∨ (w = z₀ ∧ ψ w = .inl (.inl 4)) ∨
        (w = a₁ ∧ ψ w = .inl (.inl 5)) ∨
        (b₁ = some w ∧ ψ w = .inl (.inl 1)) ∨ (b₂ = some w ∧ ψ w = .inl (.inr 0)) ∨
        (c₁ = some w ∧ ψ w = .inl (.inl 7)) ∨ (c₂ = some w ∧ ψ w = .inr 0) ∨
        (isC2 w ∧ w ≠ z₀ ∧ ∃ x, b₁ = some x ∧ T.Adj w x ∧ ψ w = .inl (.inl 0)) ∨
        (isC2 w ∧ w ≠ z₀ ∧ ∃ x, b₂ = some x ∧ T.Adj w x ∧ ψ w = .inl (.inr 1)) ∨
        (isC2 w ∧ w ≠ z₀ ∧ ∃ y, c₁ = some y ∧ T.Adj w y ∧ ψ w = .inl (.inl 8)) ∨
        (isC2 w ∧ w ≠ z₀ ∧ ∃ y, c₂ = some y ∧ T.Adj w y ∧ ψ w = .inr 1) := by
      intro w
      rcases hpart w with rfl | rfl | hw0 | hw1 | hw2
      · exact Or.inl ⟨rfl, hψ_v0⟩
      · exact Or.inr (Or.inl ⟨rfl, hψ_v1⟩)
      · by_cases h : w = a₀
        · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, hψ_a0⟩))
        · rcases hb_cov w (hC0_adj_v0 hw0).symm h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hψ_b1 h1⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hψ_b2 h2⟩))))))
      · by_cases h : w = a₁
        · subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hψ_a1⟩))))
        · rcases hc_cov w (hC1_adj_v1 hw1).symm h with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨h1, hψ_c1 h1⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨h2, hψ_c2 h2⟩))))))))
      · by_cases h : w = z₀
        · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hψ_z0⟩)))
        · rcases hψ_C2 hw2 h with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hw2, h, h1⟩)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hw2, h, h2⟩))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inl ⟨hw2, h, h3⟩)))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr ⟨hw2, h, h4⟩)))))))))))
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      rcases hψ_cases x with ⟨hx0, hx⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ | ⟨hx0, hx⟩ |
        ⟨hx1, hx⟩ | ⟨hx1, hx⟩ | ⟨hx1, hx⟩ | ⟨hx1, hx⟩ |
        ⟨hxC, _, u, hu, hxA, hx⟩ | ⟨hxC, _, u, hu, hxA, hx⟩ |
        ⟨hxC, _, u, hu, hxA, hx⟩ | ⟨hxC, _, u, hu, hxA, hx⟩ <;>
      rcases hψ_cases y with ⟨hy0, hy⟩ | ⟨hy0, hy⟩ | ⟨hy0, hy⟩ | ⟨hy0, hy⟩ | ⟨hy0, hy⟩ |
        ⟨hy1, hy⟩ | ⟨hy1, hy⟩ | ⟨hy1, hy⟩ | ⟨hy1, hy⟩ |
        ⟨hyC, _, u', hu', hyA, hy⟩ | ⟨hyC, _, u', hu', hyA, hy⟩ |
        ⟨hyC, _, u', hu', hyA, hy⟩ | ⟨hyC, _, u', hu', hyA, hy⟩ <;>
      rw [hx, hy] at hxy <;> simp at hxy
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact hx0.trans hy0.symm
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact Option.some.inj (hx1.symm.trans hy1)
      · exact Option.some.inj (hx1.symm.trans hy1)
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC0_uniq_C2 (h_adj_v0_iff.mp (hb1_spec u hu).1) hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC0_uniq_C2 (h_adj_v0_iff.mp (hb2_spec u hu).1) hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC1_uniq_C2 (h_adj_v1_iff.mp (hc1_spec u hu).1) hxC hyC hxA.symm hyA.symm
      · obtain rfl := Option.some.inj (hu.symm.trans hu')
        exact hC1_uniq_C2 (h_adj_v1_iff.mp (hc2_spec u hu).1) hxC hyC hxA.symm hyA.symm
    have hψ_adj_nonC2 : ∀ {x y : W}, T.Adj x y → (x = v₀ ∨ x = v₁ ∨ isC0 x ∨ isC1 x) →
        treeT9Star.Adj (ψ x) (ψ y) := by
      intro x y hxy hxkind
      rcases hxkind with rfl | rfl | hx0 | hx1
      · rw [hψ_v0]
        by_cases hya : y = a₀
        · subst hya; rw [hψ_a0]; decide
        · rcases hb_cov y hxy hya with h1 | h2
          · rw [hψ_b1 h1]; decide
          · rw [hψ_b2 h2]; decide
      · rw [hψ_v1]
        by_cases hya : y = a₁
        · subst hya; rw [hψ_a1]; decide
        · rcases hc_cov y hxy hya with h1 | h2
          · rw [hψ_c1 h1]; decide
          · rw [hψ_c2 h2]; decide
      · rcases hpart y with rfl | rfl | hy0 | hy1 | hy2
        · rw [hψ_v0]
          by_cases hxa : x = a₀
          · subst hxa; rw [hψ_a0]; decide
          · rcases hb_cov x hxy.symm hxa with h1 | h2
            · rw [hψ_b1 h1]; decide
            · rw [hψ_b2 h2]; decide
        · exact False.elim (hC0_ne_C1 hx0 (h_adj_v1_iff.mp hxy.symm) rfl)
        · exact False.elim (hC0_not_adj_C0 hx0 hy0 hxy)
        · exact False.elim (hno_01 hx0 hy1 hxy)
        · by_cases hyz : y = z₀
          · subst hyz
            have heq := hC2_uniq_C0 hz₀C2 hx0 ha₀C0 hxy.symm ha0z.symm
            rw [heq, hψ_a0, hψ_z0]; decide
          · rcases hψ_C2 hy2 hyz with ⟨u, hu, hyu, hψy⟩ | ⟨u, hu, hyu, hψy⟩ |
              ⟨u, hu, hyu, _⟩ | ⟨u, hu, hyu, _⟩
            · have heq := hC2_uniq_C0 hy2 hx0 (h_adj_v0_iff.mp (hb1_spec u hu).1) hxy.symm hyu
              rw [heq, hψ_b1 hu, hψy]; decide
            · have heq := hC2_uniq_C0 hy2 hx0 (h_adj_v0_iff.mp (hb2_spec u hu).1) hxy.symm hyu
              rw [heq, hψ_b2 hu, hψy]; decide
            · exact False.elim (hC2_excl hy2 hyz hx0 (h_adj_v1_iff.mp (hc1_spec u hu).1)
                hxy.symm hyu)
            · exact False.elim (hC2_excl hy2 hyz hx0 (h_adj_v1_iff.mp (hc2_spec u hu).1)
                hxy.symm hyu)
      · rcases hpart y with rfl | rfl | hy0 | hy1 | hy2
        · exact False.elim (hC0_ne_C1 (h_adj_v0_iff.mp hxy.symm) hx1 rfl)
        · rw [hψ_v1]
          by_cases hxa : x = a₁
          · subst hxa; rw [hψ_a1]; decide
          · rcases hc_cov x hxy.symm hxa with h1 | h2
            · rw [hψ_c1 h1]; decide
            · rw [hψ_c2 h2]; decide
        · exact False.elim (hno_01 hy0 hx1 hxy.symm)
        · exact False.elim (hC1_not_adj_C1 hx1 hy1 hxy)
        · by_cases hyz : y = z₀
          · subst hyz
            have heq := hC2_uniq_C1 hz₀C2 hx1 ha₁C1 hxy.symm hza1
            rw [heq, hψ_a1, hψ_z0]; decide
          · rcases hψ_C2 hy2 hyz with ⟨u, hu, hyu, _⟩ | ⟨u, hu, hyu, _⟩ |
              ⟨u, hu, hyu, hψy⟩ | ⟨u, hu, hyu, hψy⟩
            · exact False.elim (hC2_excl hy2 hyz (h_adj_v0_iff.mp (hb1_spec u hu).1) hx1
                hyu hxy.symm)
            · exact False.elim (hC2_excl hy2 hyz (h_adj_v0_iff.mp (hb2_spec u hu).1) hx1
                hyu hxy.symm)
            · have heq := hC2_uniq_C1 hy2 hx1 (h_adj_v1_iff.mp (hc1_spec u hu).1) hxy.symm hyu
              rw [heq, hψ_c1 hu, hψy]; decide
            · have heq := hC2_uniq_C1 hy2 hx1 (h_adj_v1_iff.mp (hc2_spec u hu).1) hxy.symm hyu
              rw [heq, hψ_c2 hu, hψy]; decide
    have hψ_adj : ∀ {x y : W}, T.Adj x y → treeT9Star.Adj (ψ x) (ψ y) := by
      intro x y hxy
      rcases hpart x with rfl | rfl | hx0 | hx1 | hx2
      · exact hψ_adj_nonC2 hxy (Or.inl rfl)
      · exact hψ_adj_nonC2 hxy (Or.inr (Or.inl rfl))
      · exact hψ_adj_nonC2 hxy (Or.inr (Or.inr (Or.inl hx0)))
      · exact hψ_adj_nonC2 hxy (Or.inr (Or.inr (Or.inr hx1)))
      · rcases hpart y with rfl | rfl | hy0 | hy1 | hy2
        · exact False.elim (hC2_not_adj_v0 hx2 hxy)
        · exact False.elim (hC2_not_adj_v1 hx2 hxy)
        · exact (hψ_adj_nonC2 hxy.symm (Or.inr (Or.inr (Or.inl hy0)))).symm
        · exact (hψ_adj_nonC2 hxy.symm (Or.inr (Or.inr (Or.inr hy1)))).symm
        · exact False.elim (hC2_not_adj_C2 hx2 hy2 hxy)
    have hsubT9 : T ⊑ treeT9Star := ⟨{ toHom := ⟨ψ, hψ_adj⟩, injective' := hψ_inj }⟩
    refine ⟨hsubT9, fun hdiam7 ↦ ?_⟩
    have : Nonempty W := hT.connected.nonempty
    have hdist_ψ : ∀ x y : W, treeT9Star.dist (ψ x) (ψ y) ≤ 7 := by
      intro x y
      obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist x y
      let emb : T →g treeT9Star := ⟨ψ, hψ_adj⟩
      have hqmap : (q.map emb).IsPath := hq.map hψ_inj
      obtain ⟨r, hr, hrlen⟩ := isTree_treeT9Star.connected.exists_path_of_dist (ψ x) (ψ y)
      have heq : q.map emb = r := Subtype.ext_iff.mp
        (isTree_treeT9Star.isAcyclic.subsingleton_path (ψ x) (ψ y) |>.elim ⟨_, hqmap⟩ ⟨r, hr⟩)
      have hdeq : treeT9Star.dist (ψ x) (ψ y) = T.dist x y := by
        rw [← hrlen, ← heq, Walk.length_map, hqlen]
      rw [hdeq]
      exact (dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected)).trans hdiam7
    have hside_avoid :
        (∀ w : W, ψ w ≠ .inl (.inl 8) ∧ ψ w ≠ .inr 1) ∨
        (∀ w : W, ψ w ≠ .inl (.inl 0) ∧ ψ w ≠ .inl (.inr 1)) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨w₂, hw₂⟩, ⟨w₁, hw₁⟩⟩ := hboth
      have h1 : ψ w₁ = .inl (.inl 0) ∨ ψ w₁ = .inl (.inr 1) := by tauto
      have h2 : ψ w₂ = .inl (.inl 8) ∨ ψ w₂ = .inr 1 := by tauto
      have := treeT9Star_dist_ge_eight h1 h2
      have := hdist_ψ w₁ w₂
      omega
    rcases hside_avoid with havoidR | havoidL
    · exact ⟨Copy.mk ⟨treeT9StarToS8Right ∘ ψ, fun {x y} hxy ↦
        treeT9StarToS8Right_adj (ψ x) (ψ y) (havoidR x).1 (havoidR x).2
          (havoidR y).1 (havoidR y).2 (hψ_adj hxy)⟩
        (fun x y hxy ↦ hψ_inj (treeT9StarToS8Right_inj (ψ x) (ψ y)
          (havoidR x).1 (havoidR x).2 (havoidR y).1 (havoidR y).2 hxy))⟩
    · exact ⟨Copy.mk ⟨treeT9StarToS8Left ∘ ψ, fun {x y} hxy ↦
        treeT9StarToS8Left_adj (ψ x) (ψ y) (havoidL x).1 (havoidL x).2
          (havoidL y).1 (havoidL y).2 (hψ_adj hxy)⟩
        (fun x y hxy ↦ hψ_inj (treeT9StarToS8Left_inj (ψ x) (ψ y)
          (havoidL x).1 (havoidL x).2 (havoidL y).1 (havoidL y).2 hxy))⟩

/-- Every finite non-caterpillar induced subtree `T` of `hostH1 s` with `T.maxDegree ≤ 3` and
`T.diam = 8` is contained in `treeT9Star` ($T_9^*$). -/
theorem isContained_treeT9Star_of_diam_eq_eight_hostH1 {s : ℕ} {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3)
    (hncat : ¬ T.IsCaterpillar) (hsub : T ⊴ hostH1 s) (hdiam : T.diam = 8) :
    T ⊑ treeT9Star := by
  obtain ⟨f⟩ := hsub
  obtain ⟨e, v₀, v₁, hv₀, hv₁, hno2⟩ :=
    exists_two_hubs_normalized_of_noncat_diam_ge_seven_hostH1 hT hncat (by omega) f
  rcases hostH1_two_hub_classify hT hΔ (e.toEmbedding.comp f) hv₀ hv₁ hno2 with
    ⟨hT9, _⟩ | ⟨_, hle7⟩
  · exact hT9
  · omega

/-- Every finite non-caterpillar induced subtree `T` of `hostH1 s` with `T.maxDegree ≤ 3` and
`T.diam = 8` embeds as an induced subgraph of `treeT9Star` ($T_9^*$). -/
theorem isIndContained_treeT9Star_of_diam_eq_eight_hostH1 {s : ℕ} {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3)
    (hncat : ¬ T.IsCaterpillar) (hsub : T ⊴ hostH1 s) (hdiam : T.diam = 8) :
    T ⊴ treeT9Star :=
  isIndContained_of_isContained_of_isAcyclic hT.connected isTree_treeT9Star.isAcyclic
    (isContained_treeT9Star_of_diam_eq_eight_hostH1 hT hΔ hncat hsub hdiam)

/-- Every finite non-caterpillar induced subtree `T` of `hostH1 s` with `T.maxDegree ≤ 3` and
`T.diam = 7` is contained in `treeS8_0001` ($S_8(0,0,0,1)$) or `treeS81` ($S_8^{(1)}$). -/
theorem isContained_treeS8_of_diam_eq_seven_hostH1 {s : ℕ} {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3)
    (hncat : ¬ T.IsCaterpillar) (hsub : T ⊴ hostH1 s) (hdiam : T.diam = 7) :
    T ⊑ treeS8_0001 ∨ T ⊑ treeS81 := by
  obtain ⟨f⟩ := hsub
  obtain ⟨e, v₀, v₁, hv₀, hv₁, hno2⟩ :=
    exists_two_hubs_normalized_of_noncat_diam_ge_seven_hostH1 hT hncat (by omega) f
  rcases hostH1_two_hub_classify hT hΔ (e.toEmbedding.comp f) hv₀ hv₁ hno2 with
    ⟨_, hS8⟩ | ⟨hS81, _⟩
  · exact Or.inl (hS8 hdiam.le)
  · exact Or.inr hS81

/-- Every finite non-caterpillar induced subtree `T` of `hostH1 s` with `T.maxDegree ≤ 3` and
`T.diam = 7` embeds as an induced subgraph of `treeS8_0001` ($S_8(0,0,0,1)$) or `treeS81`
($S_8^{(1)}$). -/
theorem isIndContained_treeS8_of_diam_eq_seven_hostH1 {s : ℕ} {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3)
    (hncat : ¬ T.IsCaterpillar) (hsub : T ⊴ hostH1 s) (hdiam : T.diam = 7) :
    T ⊴ treeS8_0001 ∨ T ⊴ treeS81 := by
  rcases isContained_treeS8_of_diam_eq_seven_hostH1 hT hΔ hncat hsub hdiam with h1 | h2
  · exact Or.inl (isIndContained_of_isContained_of_isAcyclic hT.connected
      (isTree_treeSn (by decide) _).isAcyclic h1)
  · exact Or.inr (isIndContained_of_isContained_of_isAcyclic hT.connected
      isTree_treeS81.isAcyclic h2)

/-- Complete induced-subtree classification for `hostH1 s`: for every `s : ℕ` and every finite
non-caterpillar induced subtree `T` of `hostH1 s` with `T.maxDegree ≤ 3`:
(i) `hostH1 s` is $P_{10}$-free and `T.diam ≤ 8`;
(ii) if `T.diam = 8`, then `T ⊑ treeT9Star`;
(iii) if `T.diam = 7`, then `T ⊑ treeS8_0001 ∨ T ⊑ treeS81`. -/
theorem lem_nec_H1_1 {s : ℕ} {W : Type*} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3) (hncat : ¬ T.IsCaterpillar) (hsub : T ⊴ hostH1 s) :
    (¬ (pathGraph 10 ⊴ hostH1 s) ∧ T.diam ≤ 8) ∧
      (T.diam = 8 → T ⊑ treeT9Star) ∧
      (T.diam = 7 → T ⊑ treeS8_0001 ∨ T ⊑ treeS81) :=
  ⟨⟨not_isIndContained_pathGraph_ten_hostH1 s,
    diam_le_eight_of_isTree_of_isIndContained_hostH1 hT hsub⟩,
   isContained_treeT9Star_of_diam_eq_eight_hostH1 hT hΔ hncat hsub,
   isContained_treeS8_of_diam_eq_seven_hostH1 hT hΔ hncat hsub⟩

/-- Induced-subgraph containment form of `lem_nec_H1_1`. -/
theorem lem_nec_H1_1_ind {s : ℕ} {W : Type*} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) (hΔ : T.maxDegree ≤ 3) (hncat : ¬ T.IsCaterpillar) (hsub : T ⊴ hostH1 s) :
    (¬ (pathGraph 10 ⊴ hostH1 s) ∧ T.diam ≤ 8) ∧
      (T.diam = 8 → T ⊴ treeT9Star) ∧
      (T.diam = 7 → T ⊴ treeS8_0001 ∨ T ⊴ treeS81) :=
  ⟨⟨not_isIndContained_pathGraph_ten_hostH1 s,
    diam_le_eight_of_isTree_of_isIndContained_hostH1 hT hsub⟩,
   isIndContained_treeT9Star_of_diam_eq_eight_hostH1 hT hΔ hncat hsub,
   isIndContained_treeS8_of_diam_eq_seven_hostH1 hT hΔ hncat hsub⟩

end HostH1Classify

end Papers.arxiv_2404_10996
