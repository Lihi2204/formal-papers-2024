module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19312.OrderFourLemmas
public import PaperLib.Combinatorics.Digraph.AntiTraceable

import Papers.arxiv_2403_19312.OrderFourCase1
import Mathlib.Tactic.FinCases

/-!
# Exact Anti-Traceability Threshold $f(4) = 8$

This module formalizes Case 2 and the main theorem `f(4) = 8` from Subsection 2.2 of Bin Chen,
Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and Yacong Zhou,
*On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`):

1. `case2_w_adj_endpoints`: in Case 2 (`vₛ → v₁`), `w → v₁` and `vₛ → w`.
2. `case2_eight_arcs`: the eight forced arcs among `{w, v₁, v₂, v₃, vₛ₋₂, vₛ₋₁, vₛ}` in Case 2.
3. `case2_skip_arcs`: inductive step `u_{s - 2(t+1)} → u_{s - 2t}` for `0 ≤ t ≤ s/2 - 2`.
4. `isAntiTraceable_of_isKAntiTraceable_four` and `antiTraceableThreshold_four`: every `4`-AT
   oriented graph on at least `8` vertices is anti-traceable, yielding `f(4) = 8`.

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.case2_w_adj_endpoints`
- `Papers.arxiv_2403_19312.case2_eight_arcs`
- `Papers.arxiv_2403_19312.case2_skip_arcs`
- `Papers.arxiv_2403_19312.isAntiTraceable_of_isKAntiTraceable_four`
- `Papers.arxiv_2403_19312.antiTraceableThreshold_four`

## Source correspondence

- `main.tex:254–266` (`Claim wv1vs`): `case2_w_adj_endpoints`.
- `main.tex:268–279` (`Claim cl:vstov1`): `case2_eight_arcs`.
- `main.tex:284–289` (`Claim cl:end`): `case2_skip_arcs`.
- `main.tex:237–294` (`Theorem main4`): `isAntiTraceable_of_isKAntiTraceable_four`,
  `antiTraceableThreshold_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Private Helpers for 4-Vertex Checks and List Segments -/

private def fin4Pick {V : Type*} (a b c d : V) : Fin 4 → V
  | 0 => a | 1 => b | 2 => c | 3 => d

private def hasAtPath4 (adj : Fin 4 → Fin 4 → Bool) : Bool :=
  (List.finRange 4).any fun v₀ ↦ (List.finRange 4).any fun v₁ ↦
    (List.finRange 4).any fun v₂ ↦ (List.finRange 4).any fun v₃ ↦
      decide (v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) &&
      ((adj v₀ v₁ && adj v₂ v₁ && adj v₂ v₃) || (adj v₁ v₀ && adj v₁ v₂ && adj v₃ v₂))

private lemma not_isKAntiTraceable_four_of_adj_le {V : Type*} [Fintype V] {D : Digraph V}
    (h4 : D.IsKAntiTraceable 4) {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (adj : Fin 4 → Fin 4 → Bool) (hdec : hasAtPath4 adj = false)
    (hle : ∀ i j : Fin 4, D.Adj (fin4Pick a b c d i) (fin4Pick a b c d j) → adj i j = true) :
    False := by
  classical
  have hf_inj : Function.Injective (fin4Pick a b c d) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hij <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij had |
        exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hcd |
        exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm had |
        exact absurd hij.symm hbc | exact absurd hij.symm hbd | exact absurd hij.symm hcd
  let S : Finset V := Finset.univ.image (fin4Pick a b c d)
  have hS : #S = 4 := by rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  obtain ⟨P, hP, hlen⟩ := hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h4.2 S hS)
  have hlen4 : P.length = 4 := by simpa [hS] using hlen
  let g : S → Fin 4 := fun x ↦ Classical.choose (mem_image.mp x.2)
  have hg_spec : ∀ x : S, fin4Pick a b c d (g x) = x.1 :=
    fun x ↦ (Classical.choose_spec (mem_image.mp x.2)).2
  have hg_inj : Function.Injective g :=
    fun x y hxy ↦ Subtype.ext (by rw [← hg_spec x, ← hg_spec y, hxy])
  rcases hPeq : P with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | r⟩⟩⟩⟩ <;>
    simp only [hPeq, List.length_nil, List.length_cons, Nat.reduceEqDiff] at hlen4
  rw [hPeq] at hP
  have hQnd : [g x₀, g x₁, g x₂, g x₃].Nodup := by simpa using hP.nodup.map hg_inj
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hQnd
  have hne : g x₀ ≠ g x₁ ∧ g x₀ ≠ g x₂ ∧ g x₀ ≠ g x₃ ∧
      g x₁ ≠ g x₂ ∧ g x₁ ≠ g x₃ ∧ g x₂ ≠ g x₃ :=
    ⟨hQnd.1.1, hQnd.1.2.1, hQnd.1.2.2, hQnd.2.1.1, hQnd.2.1.2, hQnd.2.2.1⟩
  have hmem : ∀ u v : S, (D.induce (S : Set V)).Adj u v → adj (g u) (g v) = true :=
    fun u v huv ↦ hle (g u) (g v) (by simpa [induce_adj, hg_spec] using huv)
  obtain ⟨bt, hbt⟩ := hP.2.2
  have hadj_or : (adj (g x₀) (g x₁) && adj (g x₂) (g x₁) && adj (g x₂) (g x₃)) ||
      (adj (g x₁) (g x₀) && adj (g x₁) (g x₂) && adj (g x₃) (g x₂)) = true := by
    cases bt <;> simp only [isAlternatingDirs_cons_cons, isAlternatingDirs_singleton,
      and_true] at hbt <;> simp [hmem _ _ hbt.1, hmem _ _ hbt.2.1, hmem _ _ hbt.2.2]
  have htrue : hasAtPath4 adj = true := by
    simp only [hasAtPath4, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨g x₀, List.mem_finRange _, g x₁, List.mem_finRange _, g x₂, List.mem_finRange _,
      g x₃, List.mem_finRange _, hne, hadj_or⟩
  rw [hdec] at htrue; exact Bool.false_ne_true htrue

private lemma exists_notMem_of_length_lt_card {V : Type*} [Fintype V] {P : List V}
    (hnd : P.Nodup) (hlt : P.length < Fintype.card V) : ∃ w : V, w ∉ P := by
  classical
  by_contra hall; push Not at hall
  have hle := card_le_card (fun x _ ↦ List.mem_toFinset.mpr (hall x) : (univ : Finset V) ⊆ _)
  rw [card_univ, List.toFinset_card_of_nodup hnd] at hle; omega

private lemma notMem_take_drop {V : Type*} {P : List V} (hnd : P.Nodup) {k a b : ℕ}
    (hk : k < P.length) (hlo : k < a ∨ a + b ≤ k) : P[k] ∉ (P.drop a).take b := fun hm ↦ by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm
  simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop] at hi heq
  have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega

private lemma isAlternatingDirs_cons_getElem {V : Type*} {D : Digraph V} {b : Bool}
    {x : V} {L : List V} (hL : L ≠ []) (hL_alt : D.IsAlternatingDirs (!b) L)
    (hx : if b then D.Adj x (L[0]'(List.length_pos_iff.mpr hL))
      else D.Adj (L[0]'(List.length_pos_iff.mpr hL)) x) :
    D.IsAlternatingDirs b (x :: L) := by
  rcases L with _ | ⟨y, ys⟩
  · exact (hL rfl).elim
  · rw [isAlternatingDirs_cons_cons]; exact ⟨hx, hL_alt⟩

private lemma extend_at_path_end {V : Type*} {D : Digraph V} {b : Bool} {M : List V} {z : V}
    (hM : D.IsAntiDirectedPath M) (hM_dir : D.IsAlternatingDirs b M) (hM_len : 1 ≤ M.length)
    (hz_not : z ∉ M)
    (hz : if (b ^^ decide ((M.length - 1) % 2 = 1)) then D.Adj (M[M.length - 1]'(by omega)) z
      else D.Adj z (M[M.length - 1]'(by omega))) :
    D.IsAntiDirectedPath (M ++ [z]) ∧ D.IsAlternatingDirs b (M ++ [z]) ∧
      (M ++ [z]).length = M.length + 1 := by
  have hnd : (M ++ [z]).Nodup := List.nodup_append.mpr
    ⟨hM.nodup, List.nodup_singleton z, fun x hx y hy heq ↦ by
      simp only [List.mem_singleton] at hy; subst hy; subst heq; exact hz_not hx⟩
  have halt : D.IsAlternatingDirs b (M ++ [z]) := by
    rw [isAlternatingDirs_iff_forall_getElem] at hM_dir ⊢
    intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge (i + 1) M.length with hil | hig
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
      exact hM_dir i hil
    · have hieq : i = M.length - 1 := by omega
      subst hieq
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : M.length - 1 + 1 - M.length = 0 := by omega
      simpa [h0] using hz
  exact ⟨⟨by simp, hnd, b, halt⟩, halt, by simp⟩

private lemma alt_step_even {V : Type*} {D : Digraph V} {P : List V}
    (hdir : D.IsAlternatingDirs true P) {i : ℕ} (hi : i + 1 < P.length) (he : i % 2 = 0) :
    D.Adj P[i] P[i + 1] := by
  have hs := (isAlternatingDirs_iff_forall_getElem.mp hdir) i hi
  simpa [he] using hs

private lemma alt_step_odd {V : Type*} {D : Digraph V} {P : List V}
    (hdir : D.IsAlternatingDirs true P) {i : ℕ} (hi : i + 1 < P.length) (ho : i % 2 = 1) :
    D.Adj P[i + 1] P[i] := by
  have hs := (isAlternatingDirs_iff_forall_getElem.mp hdir) i hi
  simpa [ho] using hs

private lemma alt_last_adj_even {V : Type*} {D : Digraph V} {P : List V} (h : 2 ≤ P.length)
    (hdir : D.IsAlternatingDirs true P) (he : P.length % 2 = 0) :
    D.Adj P[P.length - 2] P[P.length - 1] := by
  have hs := alt_step_even hdir (i := P.length - 2) (by omega) (by omega)
  convert hs using 2; omega

/-! ### Section 2: Case 2 (`vₛ → v₁`) Claims -/

private lemma case2_not_s2_to_0 {V : Type*} {D : Digraph V} {P : List V} (hs8 : 8 ≤ P.length)
    (heven : Even P.length) (hP : D.IsAntiDirectedPath P) (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (hs0 : D.Adj P[P.length - 1] P[0]) (hsw : D.Adj P[P.length - 1] w)
    (hs20 : D.Adj P[P.length - 2] P[0]) : False := by
  let s := P.length
  have h2s := Nat.even_iff.mp heven
  let M : List V := (P.drop 1).take (s - 2)
  have hM_len : M.length = s - 2 := by simp only [M, List.length_take, List.length_drop]; omega
  have hMrev_ne : M.reverse ≠ [] := by
    rw [← List.length_pos_iff, List.length_reverse, hM_len]; omega
  have hM_fwd : D.IsAlternatingDirs false M := by convert (hdir.drop 1).take (s - 2); decide
  have hMrev_alt : D.IsAlternatingDirs true M.reverse := by
    have hr := hM_fwd.reverse_list
    rwa [hM_len, show (s - 2) % 2 = 0 by omega] at hr
  have hMrev_head : M.reverse[0]'(List.length_pos_iff.mpr hMrev_ne) = P[s - 2] := by
    rw [List.getElem_reverse]; simp only [hM_len, M, List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hQ_alt : D.IsAlternatingDirs false (w :: P[s - 1] :: P[0] :: M.reverse) :=
    isAlternatingDirs_cons_getElem (by simp)
      (isAlternatingDirs_cons_getElem (by simp)
        (isAlternatingDirs_cons_getElem hMrev_ne (by simpa using hMrev_alt)
          (by simpa [hMrev_head] using hs20))
        (by simpa using hs0))
      (by simpa using hsw)
  have h0_not_M : P[0] ∉ M := notMem_take_drop hP.nodup (by omega) (.inl (by omega))
  have hs1_not_M : P[s - 1] ∉ M := notMem_take_drop hP.nodup (by omega) (.inr (by omega))
  have h0s1 : P[0] ≠ P[s - 1] := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hQ_nd : (w :: P[s - 1] :: P[0] :: M.reverse).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ by
      simp only [List.mem_cons, List.mem_reverse] at h
      rcases h with rfl | rfl | hM
      · exact hw (List.getElem_mem _)
      · exact hw (List.getElem_mem _)
      · exact hw (List.mem_of_mem_drop (List.mem_of_mem_take hM)),
      List.nodup_cons.mpr ⟨by simp [h0s1.symm, hs1_not_M],
        List.nodup_cons.mpr ⟨by simp [h0_not_M], List.nodup_reverse.mpr hP.nodup.drop.take⟩⟩⟩
  have hle := hmax _ ⟨by simp, hQ_nd, false, hQ_alt⟩
  simp only [List.length_cons, List.length_reverse, hM_len] at hle; omega

private lemma case2_not_s1_to_1 {V : Type*} {D : Digraph V} {P : List V} (hs8 : 8 ≤ P.length)
    (hP : D.IsAntiDirectedPath P) (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (hs0 : D.Adj P[P.length - 1] P[0]) (hw0 : D.Adj w P[0])
    (hs1 : D.Adj P[P.length - 1] P[1]) : False := by
  let s := P.length
  let M : List V := (P.drop 1).take (s - 2)
  have hM_len : M.length = s - 2 := by simp only [M, List.length_take, List.length_drop]; omega
  have hM_ne : M ≠ [] := by rw [← List.length_pos_iff, hM_len]; omega
  have hM_alt : D.IsAlternatingDirs false M := by convert (hdir.drop 1).take (s - 2); decide
  have hM_head : M[0]'(List.length_pos_iff.mpr hM_ne) = P[1] := by simp [M]
  have hQ_alt : D.IsAlternatingDirs true (w :: P[0] :: P[s - 1] :: M) :=
    isAlternatingDirs_cons_getElem (by simp)
      (isAlternatingDirs_cons_getElem (by simp)
        (isAlternatingDirs_cons_getElem hM_ne (by simpa using hM_alt)
          (by simpa [hM_head] using hs1))
        (by simpa using hs0))
      (by simpa using hw0)
  have h0_not_M : P[0] ∉ M := notMem_take_drop hP.nodup (by omega) (.inl (by omega))
  have hs1_not_M : P[s - 1] ∉ M := notMem_take_drop hP.nodup (by omega) (.inr (by omega))
  have h0s1 : P[0] ≠ P[s - 1] := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
  have hQ_nd : (w :: P[0] :: P[s - 1] :: M).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | hM
      · exact hw (List.getElem_mem _)
      · exact hw (List.getElem_mem _)
      · exact hw (List.mem_of_mem_drop (List.mem_of_mem_take hM)),
      List.nodup_cons.mpr ⟨by simp [h0s1, h0_not_M],
        List.nodup_cons.mpr ⟨hs1_not_M, hP.nodup.drop.take⟩⟩⟩
  have hle := hmax _ ⟨by simp, hQ_nd, true, hQ_alt⟩
  simp only [List.length_cons, hM_len] at hle; omega

private lemma getElem_ne_of_nodup {V : Type*} {P : List V} (hnd : P.Nodup) (i j : ℕ)
    (_ : i < P.length) (_ : j < P.length) (hij : i ≠ j) : P[i] ≠ P[j] :=
  (List.Nodup.getElem_inj_iff hnd).ne.mpr hij

private lemma notMem_ne_getElem {V : Type*} {P : List V} {w : V} (hw : w ∉ P) (i : ℕ)
    (_ : i < P.length) : w ≠ P[i] :=
  fun h ↦ hw (h ▸ List.getElem_mem _)

/-- For a longest anti-directed path `P` of even length `s ≥ 8` in a `4`-AT oriented graph on
`s + 1` vertices with `P[0] → P[1]` and `P[s - 1] → P[0]`, the outside vertex `w ∉ P` satisfies
`w → P[0]` and `P[s - 1] → w`. -/
theorem case2_w_adj_endpoints {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {P : List V} (hs8 : 8 ≤ P.length) (heven : Even P.length)
    (hcard : Fintype.card V = P.length + 1) (hP : D.IsAntiDirectedPath P)
    (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (hs0 : D.Adj P[P.length - 1] P[0]) :
    D.Adj w P[0] ∧ D.Adj P[P.length - 1] w := by
  let s := P.length
  have h2s := Nat.even_iff.mp heven
  let hne_idx := getElem_ne_of_nodup hP.nodup
  let hwP := notMem_ne_getElem hw
  have h01 : D.Adj P[0] P[1] := alt_step_even hdir (i := 0) (by omega) rfl
  have hs21 : D.Adj P[s - 2] P[s - 1] := alt_last_adj_even (by omega) hdir h2s
  have hobs2 := obser2_endpoints_not_same_dir hO hP hmax (by omega) hw
  have hn0w : ¬ D.Adj P[0] w := fun h ↦ hobs2.1 ⟨h, h01⟩
  have hnws : ¬ D.Adj w P[s - 1] := fun h ↦ hobs2.2.2.2 ⟨h, hs21⟩
  have hw0 : D.Adj w P[0] := by
    by_contra hnw0
    have hsw : D.Adj P[s - 1] w := by
      by_cases hw1 : D.Adj w P[1]
      · have hM_ne : P.drop 1 ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
        have hM_alt : D.IsAlternatingDirs false (P.drop 1) := by simpa using hdir.drop 1
        have hM_head : (P.drop 1)[0]'(List.length_pos_iff.mpr hM_ne) = P[1] := by simp
        have hQ_alt : D.IsAlternatingDirs true (w :: P.drop 1) :=
          isAlternatingDirs_cons_getElem hM_ne (by simpa using hM_alt)
            (by simpa [hM_head] using hw1)
        have hQ_nd : (w :: P.drop 1).Nodup :=
          List.nodup_cons.mpr ⟨fun h ↦ hw (List.mem_of_mem_drop h), hP.nodup.drop⟩
        have hQ : D.IsAntiDirectedPath (w :: P.drop 1) := ⟨by simp, hQ_nd, true, hQ_alt⟩
        have hQ_len : (w :: P.drop 1).length = s := by simp [s]; omega
        have hQ_max : ∀ R : List V, D.IsAntiDirectedPath R → R.length ≤ (w :: P.drop 1).length := by
          rw [hQ_len]; exact hmax
        have hadj := (longest_antiDirectedPath_endpoints_adj hO h4 hQ hQ_max
          (by rw [hQ_len, hcard]; omega)).2
        have hQ0 : (w :: P.drop 1)[0] = w := rfl
        have hQs : (w :: P.drop 1)[(w :: P.drop 1).length - 1]'(by rw [hQ_len]; omega) =
            P[s - 1] := by
          have hidx : (w :: P.drop 1).length - 1 = (P.drop 1).length - 1 + 1 := by simp; omega
          simp_rw [hidx, List.getElem_cons_succ]; rw [List.getElem_drop]; congr 1; omega
        rw [hQ0, hQs] at hadj; exact hadj.resolve_left hnws
      · by_contra hnsw
        refine not_isKAntiTraceable_four_of_adj_le h4
          (hne_idx 0 1 (by omega) (by omega) (by omega))
          (hwP 0 (by omega)).symm (hne_idx 0 (s - 1) (by omega) (by omega) (by omega))
          (hwP 1 (by omega)).symm (hne_idx 1 (s - 1) (by omega) (by omega) (by omega))
          (hwP (s - 1) (by omega))
          (fun i j ↦ decide ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
            (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) (by decide) fun i j hadj ↦ ?_
        fin_cases i <;> fin_cases j <;> simp only [fin4Pick] at hadj ⊢ <;>
          first | decide | exact absurd hadj (hO.isLoopless.not_adj_self _) |
            exact absurd hadj (hO h01) | exact absurd hadj hn0w | exact absurd hadj hnw0 |
            exact absurd hadj (hO hs0) | exact absurd hadj hw1 |
            exact absurd hadj hnws | exact absurd hadj hnsw
    have htri : ∀ x y, x ∈ ({P[s - 1], P[s - 2], w} : Set V) →
        y ∈ ({P[s - 1], P[s - 2], w} : Set V) → D.Adj x y →
        (x = P[s - 2] ∧ y = P[s - 1]) ∨ (x = w ∧ y = P[s - 2]) ∨
          (x = P[s - 1] ∧ y = w) := by
      rcases obser2_last_triangle hO hP hmax (by omega) hw (.inr hsw) with h | h
      · exfalso
        rcases h P[s - 2] P[s - 1] (by simp [s]) (by simp [s]) hs21 with
          ⟨he, _⟩ | ⟨_, he⟩ | ⟨he, _⟩
        · exact hne_idx (s - 2) (s - 1) (by omega) (by omega) (by omega) he
        · exact hwP (s - 1) (by omega) he.symm
        · exact hwP (s - 2) (by omega) he.symm
      · exact h
    have hs20 : D.Adj P[s - 2] P[0] := by
      have htri_w : ∀ x y, x ∈ ({w, P[s - 2], P[s - 1]} : Set V) →
          y ∈ ({w, P[s - 2], P[s - 1]} : Set V) → D.Adj x y →
          (x = w ∧ y = P[s - 2]) ∨ (x = P[s - 2] ∧ y = P[s - 1]) ∨
            (x = P[s - 1] ∧ y = w) := by
        intro x y hx hy hxy
        rcases htri x y (by simpa [or_comm, or_left_comm, or_assoc] using hx)
          (by simpa [or_comm, or_left_comm, or_assoc] using hy) hxy with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      rcases obser_two hO h4 (hwP (s - 2) (by omega)) (hwP (s - 1) (by omega)) (hwP 0 (by omega))
          (hne_idx (s - 2) (s - 1) (by omega) (by omega) (by omega))
          (hne_idx (s - 2) 0 (by omega) (by omega) (by omega))
          (hne_idx (s - 1) 0 (by omega) (by omega) (by omega))
          (.inl htri_w) ⟨hnw0, hn0w⟩ with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hO hs0 h).elim
    exact case2_not_s2_to_0 hs8 heven hP hdir hmax hw hs0 hsw hs20
  have hsw : D.Adj P[s - 1] w := by
    by_contra hnsw
    have htri : ∀ x y, x ∈ ({P[0], P[1], w} : Set V) →
        y ∈ ({P[0], P[1], w} : Set V) → D.Adj x y →
        (x = P[0] ∧ y = P[1]) ∨ (x = P[1] ∧ y = w) ∨ (x = w ∧ y = P[0]) := by
      rcases obser2_head_triangle hO hP hmax (by omega) hw (.inl hw0) with h | h
      · exact h
      · exfalso
        rcases h P[0] P[1] (by simp) (by simp) h01 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, he⟩
        · exact hne_idx 0 1 (by omega) (by omega) (by omega) he
        · exact hwP 0 (by omega) he.symm
        · exact hwP 1 (by omega) he.symm
    have hs1 : D.Adj P[s - 1] P[1] := by
      have htri_w : ∀ x y, x ∈ ({w, P[0], P[1]} : Set V) →
          y ∈ ({w, P[0], P[1]} : Set V) → D.Adj x y →
          (x = w ∧ y = P[0]) ∨ (x = P[0] ∧ y = P[1]) ∨ (x = P[1] ∧ y = w) := by
        intro x y hx hy hxy
        rcases htri x y (by simpa [or_comm, or_left_comm, or_assoc] using hx)
          (by simpa [or_comm, or_left_comm, or_assoc] using hy) hxy with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl h
      rcases obser_two hO h4 (hwP 0 (by omega)) (hwP 1 (by omega)) (hwP (s - 1) (by omega))
          (hne_idx 0 1 (by omega) (by omega) (by omega))
          (hne_idx 0 (s - 1) (by omega) (by omega) (by omega))
          (hne_idx 1 (s - 1) (by omega) (by omega) (by omega))
          (.inl htri_w) ⟨hnws, hnsw⟩ with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hO hs0 h).elim
      · exact h
    exact case2_not_s1_to_1 hs8 hP hdir hmax hw hs0 hw0 hs1
  exact ⟨hw0, hsw⟩

private lemma case2_shift_path {V : Type*} {D : Digraph V} {P : List V} (hs8 : 8 ≤ P.length)
    (hP : D.IsAntiDirectedPath P) (hdir : D.IsAlternatingDirs true P) {w : V} (hw : w ∉ P)
    (hws2 : D.Adj w P[P.length - 2]) (h0s2 : D.Adj P[0] P[P.length - 2]) :
    ∃ Q : List V,
      D.IsAntiDirectedPath Q ∧ D.IsAlternatingDirs true Q ∧ ∃ hlen : Q.length = P.length,
      P[P.length - 1] ∉ Q ∧
      (∀ (i : ℕ) (hi : i < P.length),
        Q[i]'(hlen ▸ hi) = if i = 0 then w else if i = 1 then P[P.length - 2] else P[i - 2]) := by
  let s := P.length
  let M : List V := P.take (s - 2)
  have hM_len : M.length = s - 2 := by simp only [M, List.length_take]; omega
  have hM_ne : M ≠ [] := by rw [← List.length_pos_iff, hM_len]; omega
  have hM_alt : D.IsAlternatingDirs true M := hdir.take (s - 2)
  have hM_head : M[0]'(List.length_pos_iff.mpr hM_ne) = P[0] := by simp [M]
  have hQ_alt : D.IsAlternatingDirs true (w :: P[s - 2] :: M) :=
    isAlternatingDirs_cons_getElem (by simp)
      (isAlternatingDirs_cons_getElem hM_ne (by simpa using hM_alt) (by simpa [hM_head] using h0s2))
      (by simpa using hws2)
  have hs2_not_M : P[s - 2] ∉ M := by
    simpa [M] using notMem_take_drop hP.nodup (k := s - 2) (a := 0) (b := s - 2) (by omega)
      (.inr (by omega))
  have hs1_not_M : P[s - 1] ∉ M := by
    simpa [M] using notMem_take_drop hP.nodup (k := s - 1) (a := 0) (b := s - 2) (by omega)
      (.inr (by omega))
  have hQ_nd : (w :: P[s - 2] :: M).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ by
      simp only [List.mem_cons] at h
      rcases h with rfl | hM
      · exact hw (List.getElem_mem _)
      · exact hw (List.mem_of_mem_take hM),
      List.nodup_cons.mpr ⟨hs2_not_M, hP.nodup.take⟩⟩
  refine ⟨w :: P[s - 2] :: M, ⟨by simp, hQ_nd, true, hQ_alt⟩, hQ_alt, ?_, ?_, ?_⟩
  · simp [hM_len, s]; omega
  · simp only [List.mem_cons, not_or]
    exact ⟨fun h ↦ hw (h ▸ List.getElem_mem _),
      (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega), hs1_not_M⟩
  · intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · rfl
    rcases eq_or_ne i 1 with rfl | hi1
    · rfl
    · simp only [hi0, ↓reduceIte, hi1]
      rcases i with _ | _ | k
      · omega
      · omega
      · simp [M]

private lemma case2_first_four_arcs {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {P : List V} (hs8 : 8 ≤ P.length) (heven : Even P.length)
    (hcard : Fintype.card V = P.length + 1) (hP : D.IsAntiDirectedPath P)
    (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (hs0 : D.Adj P[P.length - 1] P[0]) :
    D.Adj P[1] w ∧ D.Adj w P[P.length - 2] ∧
      D.Adj P[0] P[P.length - 2] ∧ D.Adj P[1] P[P.length - 1] := by
  let s := P.length
  have h2s := Nat.even_iff.mp heven
  let hne_idx := getElem_ne_of_nodup hP.nodup
  let hwP := notMem_ne_getElem hw
  obtain ⟨hw0, hsw⟩ := case2_w_adj_endpoints hO h4 hs8 heven hcard hP hdir hmax hw hs0
  have h01 : D.Adj P[0] P[1] := alt_step_even hdir (i := 0) (by omega) rfl
  have hs21 : D.Adj P[s - 2] P[s - 1] := alt_last_adj_even (by omega) hdir h2s
  have htri01w : ∀ x y, x ∈ ({P[0], P[1], w} : Set V) →
      y ∈ ({P[0], P[1], w} : Set V) → D.Adj x y →
      (x = P[0] ∧ y = P[1]) ∨ (x = P[1] ∧ y = w) ∨ (x = w ∧ y = P[0]) := by
    rcases obser2_head_triangle hO hP hmax (by omega) hw (.inl hw0) with h | h
    · exact h
    · exfalso; rcases h P[0] P[1] (by simp) (by simp) h01 with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, he⟩
      · exact hne_idx 0 1 (by omega) (by omega) (by omega) he
      · exact hwP 0 (by omega) he.symm
      · exact hwP 1 (by omega) he.symm
  have hnw1 : ¬ D.Adj w P[1] := fun h ↦ by
    rcases htri01w w P[1] (by simp) (by simp) h with ⟨he, _⟩ | ⟨he, _⟩ | ⟨_, he⟩
    · exact hwP 0 (by omega) he
    · exact hwP 1 (by omega) he
    · exact hne_idx 1 0 (by omega) (by omega) (by omega) he
  have htriss1w : ∀ x y, x ∈ ({P[s - 1], P[s - 2], w} : Set V) →
      y ∈ ({P[s - 1], P[s - 2], w} : Set V) → D.Adj x y →
      (x = P[s - 2] ∧ y = P[s - 1]) ∨ (x = w ∧ y = P[s - 2]) ∨
        (x = P[s - 1] ∧ y = w) := by
    rcases obser2_last_triangle hO hP hmax (by omega) hw (.inr hsw) with h | h
    · exfalso
      rcases h P[s - 2] P[s - 1] (by simp [s]) (by simp [s]) hs21 with
        ⟨he, _⟩ | ⟨_, he⟩ | ⟨he, _⟩
      · exact hne_idx (s - 2) (s - 1) (by omega) (by omega) (by omega) he
      · exact hwP (s - 1) (by omega) he.symm
      · exact hwP (s - 2) (by omega) he.symm
    · exact h
  have hns2w : ¬ D.Adj P[s - 2] w := fun h ↦ by
    rcases htriss1w P[s - 2] w (by simp [s]) (by simp) h with ⟨_, he⟩ | ⟨he, _⟩ | ⟨he, _⟩
    · exact hwP (s - 1) (by omega) he
    · exact hwP (s - 2) (by omega) he.symm
    · exact hne_idx (s - 2) (s - 1) (by omega) (by omega) (by omega) he
  have hns11 : ¬ D.Adj P[s - 1] P[1] := fun h ↦ case2_not_s1_to_1 hs8 hP hdir hmax hw hs0 hw0 h
  have hns20 : ¬ D.Adj P[s - 2] P[0] := fun h ↦
    case2_not_s2_to_0 hs8 heven hP hdir hmax hw hs0 hsw h
  have h1w : D.Adj P[1] w := by
    by_contra hn1w
    rcases obser_two hO h4 (hne_idx 1 (s - 1) (by omega) (by omega) (by omega))
        (hne_idx 1 0 (by omega) (by omega) (by omega)) (hwP 1 (by omega)).symm
        (hne_idx (s - 1) 0 (by omega) (by omega) (by omega)) (hwP (s - 1) (by omega)).symm
        (hwP 0 (by omega)).symm
        (.inl fun x y hx hy hxy ↦ by
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
              exact (hns11 hxy).elim | exact (hO hs0 hxy).elim | exact (hO h01 hxy).elim)
        ⟨hn1w, hnw1⟩ with ⟨_, h⟩ | ⟨h, _⟩
    · exact hO hw0 h
    · exact hO hsw h
  have hws2 : D.Adj w P[s - 2] := by
    by_contra hnws2
    rcases obser_two hO h4 (hne_idx (s - 2) (s - 1) (by omega) (by omega) (by omega))
        (hne_idx (s - 2) 0 (by omega) (by omega) (by omega)) (hwP (s - 2) (by omega)).symm
        (hne_idx (s - 1) 0 (by omega) (by omega) (by omega)) (hwP (s - 1) (by omega)).symm
        (hwP 0 (by omega)).symm
        (.inl fun x y hx hy hxy ↦ by
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
              exact (hO hs21 hxy).elim | exact (hO hs0 hxy).elim | exact (hns20 hxy).elim)
        ⟨hns2w, hnws2⟩ with ⟨_, h⟩ | ⟨h, _⟩
    · exact hO hw0 h
    · exact hO hsw h
  have h0s2_1s1 : D.Adj P[0] P[s - 2] ∧ D.Adj P[1] P[s - 1] := by
    by_cases hs21_adj : D.Adj P[s - 2] P[1]
    · have h0s2 : D.Adj P[0] P[s - 2] := by
        by_contra hn0s2
        rcases obser_two hO h4 (hne_idx 0 1 (by omega) (by omega) (by omega))
            (hwP 0 (by omega)).symm (hne_idx 0 (s - 2) (by omega) (by omega) (by omega))
            (hwP 1 (by omega)).symm (hne_idx 1 (s - 2) (by omega) (by omega) (by omega))
            (hwP (s - 2) (by omega)) (.inl htri01w) ⟨hn0s2, hns20⟩ with ⟨h, _⟩ | ⟨_, h⟩
        · exact hO hs21_adj h
        · exact hO hws2 h
      have h1s1 : D.Adj P[1] P[s - 1] := by
        by_contra hn1s1
        rcases obser_two hO h4 (hne_idx (s - 1) (s - 2) (by omega) (by omega) (by omega))
            (hwP (s - 1) (by omega)).symm (hne_idx (s - 1) 1 (by omega) (by omega) (by omega))
            (hwP (s - 2) (by omega)).symm (hne_idx (s - 2) 1 (by omega) (by omega) (by omega))
            (hwP 1 (by omega)) (.inr htriss1w) ⟨hns11, hn1s1⟩ with ⟨_, h⟩ | ⟨h, _⟩
        · exact hO h1w h
        · exact hO hs21_adj h
      exact ⟨h0s2, h1s1⟩
    · have hobs := obser_three hO h4
        (hne_idx 0 1 (by omega) (by omega) (by omega))
        (hne_idx 0 (s - 2) (by omega) (by omega) (by omega))
        (hne_idx 0 (s - 1) (by omega) (by omega) (by omega))
        (hne_idx 1 (s - 2) (by omega) (by omega) (by omega))
        (hne_idx 1 (s - 1) (by omega) (by omega) (by omega))
        (hne_idx (s - 2) (s - 1) (by omega) (by omega) (by omega))
        (.inl fun x y hx hy hxy ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
              exact (hO h01 hxy).elim | exact (hs21_adj hxy).elim |
              exact (hO hs21 hxy).elim | exact (hO hs0 hxy).elim)
      exact ⟨hobs.1.resolve_right hns20, hobs.2.resolve_right hns11⟩
  exact ⟨h1w, hws2, h0s2_1s1.1, h0s2_1s1.2⟩

private lemma case2_arcs_2 {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {P : List V} (hs8 : 8 ≤ P.length) (heven : Even P.length)
    (hcard : Fintype.card V = P.length + 1) (hP : D.IsAntiDirectedPath P)
    (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (hw0 : D.Adj w P[0]) (h1w : D.Adj P[1] w) (h1s1 : D.Adj P[1] P[P.length - 1]) :
    D.Adj w P[2] ∧ D.Adj P[0] P[2] := by
  let s := P.length
  have h2s := Nat.even_iff.mp heven
  let hne_idx := getElem_ne_of_nodup hP.nodup
  let hwP := notMem_ne_getElem hw
  have h01 : D.Adj P[0] P[1] := alt_step_even hdir (i := 0) (by omega) rfl
  have h21 : D.Adj P[2] P[1] := alt_step_odd hdir (i := 1) (by omega) rfl
  let M₁ : List V := (P.drop 2).reverse
  have hM₁_len : M₁.length = s - 2 := by simp [M₁, s]
  have hM₁_ne : M₁ ≠ [] := by rw [← List.length_pos_iff, hM₁_len]; omega
  have hM₁_fwd : D.IsAlternatingDirs true (P.drop 2) := by convert hdir.drop 2; decide
  have hM₁_alt : D.IsAlternatingDirs false M₁ := by
    have hr := hM₁_fwd.reverse_list
    rwa [List.length_drop, show (P.length - 2) % 2 = 0 by omega] at hr
  have hM₁_head : M₁[0]'(List.length_pos_iff.mpr hM₁_ne) = P[s - 1] := by
    rw [List.getElem_reverse]; simp [s]; congr 1; omega
  have hM₁_last : M₁[M₁.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hM₁_ne) one_pos) =
      P[2] := by
    rw [List.getElem_reverse]; simp [M₁, hM₁_len, s]
  let Q₁ : List V := w :: P[1] :: M₁
  have hQ₁_dir : D.IsAlternatingDirs false Q₁ :=
    isAlternatingDirs_cons_getElem (by simp)
      (isAlternatingDirs_cons_getElem hM₁_ne (by simpa using hM₁_alt)
        (by simpa [hM₁_head] using h1s1))
      (by simpa using h1w)
  have h0_not_M₁ : P[0] ∉ M₁ := by
    simpa [M₁, List.take_of_length_le (by simp; omega : (P.drop 2).length ≤ s)] using
      notMem_take_drop hP.nodup (k := 0) (a := 2) (b := s) (by omega) (.inl (by omega))
  have h1_not_M₁ : P[1] ∉ M₁ := by
    simpa [M₁, List.take_of_length_le (by simp; omega : (P.drop 2).length ≤ s)] using
      notMem_take_drop hP.nodup (k := 1) (a := 2) (b := s) (by omega) (.inl (by omega))
  have hQ₁_nd : Q₁.Nodup := List.nodup_cons.mpr ⟨fun h ↦ by
    simp only [M₁, List.mem_cons, List.mem_reverse] at h
    rcases h with rfl | hM
    · exact hw (List.getElem_mem _)
    · exact hw (List.mem_of_mem_drop hM),
    List.nodup_cons.mpr ⟨h1_not_M₁, List.nodup_reverse.mpr hP.nodup.drop⟩⟩
  have hQ₁ : D.IsAntiDirectedPath Q₁ := ⟨by simp [Q₁], hQ₁_nd, false, hQ₁_dir⟩
  have hQ₁_len : Q₁.length = s := by simp [Q₁, hM₁_len]; omega
  have hQ₁_max : ∀ R : List V, D.IsAntiDirectedPath R → R.length ≤ Q₁.length := by
    rw [hQ₁_len]; exact hmax
  have hP0_not_Q₁ : P[0] ∉ Q₁ := by
    simp only [Q₁, List.mem_cons, not_or]
    exact ⟨(hwP 0 (by omega)).symm, hne_idx 0 1 (by omega) (by omega) (by omega), h0_not_M₁⟩
  have hQ₁_0 : Q₁[0]'(by rw [hQ₁_len]; omega) = w := rfl
  have hQ₁_s : Q₁[Q₁.length - 1]'(by rw [hQ₁_len]; omega) = P[2] := by
    have hidx : Q₁.length - 1 = (M₁.length - 1) + 1 + 1 := by simp [Q₁, hM₁_len]; omega
    simp_rw [hidx]; dsimp only [Q₁]; exact hM₁_last
  have hw2 : D.Adj w P[2] := by
    have hadj := (longest_antiDirectedPath_endpoints_adj hO h4 hQ₁ hQ₁_max
      (by rw [hQ₁_len, hcard]; omega)).2
    rw [hQ₁_0, hQ₁_s] at hadj
    rcases hadj with hw2 | h2w
    · exact hw2
    · exfalso
      refine case1_contradiction (isOriented_reverse_iff.mpr hO)
        ((isKAntiTraceable_reverse_iff D 4).mpr h4) (by omega) (by rw [hQ₁_len]; exact heven)
        (by rw [hQ₁_len]; exact hcard) ((isAntiDirectedPath_reverse_digraph_iff D _).mpr hQ₁)
        ((isAlternatingDirs_reverse_digraph D true _).mpr hQ₁_dir)
        (fun R hR ↦ hQ₁_max R ((isAntiDirectedPath_reverse_digraph_iff D R).mp hR))
        hP0_not_Q₁ ?_
      rw [hQ₁_0, hQ₁_s]; exact h2w
  have h02 : D.Adj P[0] P[2] := by
    have h02_or : D.Adj P[0] P[2] ∨ D.Adj P[2] P[0] :=
      obser_one hO h4 (hne_idx 0 1 (by omega) (by omega) (by omega)) (hwP 0 (by omega)).symm
        (hne_idx 0 2 (by omega) (by omega) (by omega)) (hwP 1 (by omega)).symm
        (hne_idx 1 2 (by omega) (by omega) (by omega)) (hwP 2 (by omega))
        fun x y hx hy hxy ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
              exact (hO h01 hxy).elim | exact (hO h1w hxy).elim |
              exact (hO hw0 hxy).elim | exact (hO hw2 hxy).elim | exact (hO h21 hxy).elim
    rcases h02_or with h02 | h20
    · exact h02
    · exfalso
      have hpar : (false ^^ decide ((Q₁.length - 1) % 2 = 1)) = true := by
        have hmod : decide ((s - 1) % 2 = 1) = true := by simp [show (s - 1) % 2 = 1 by omega]
        rw [hQ₁_len, hmod]; rfl
      have hz : if (false ^^ decide ((Q₁.length - 1) % 2 = 1)) then
          D.Adj (Q₁[Q₁.length - 1]'(by rw [hQ₁_len]; omega)) P[0]
        else D.Adj P[0] (Q₁[Q₁.length - 1]'(by rw [hQ₁_len]; omega)) := by
        rw [hpar, hQ₁_s]; exact h20
      obtain ⟨hQ₁', _, hQ₁'_len⟩ :=
        extend_at_path_end hQ₁ hQ₁_dir (by rw [hQ₁_len]; omega) hP0_not_Q₁ hz
      have hle := hmax _ hQ₁'; omega
  exact ⟨hw2, h02⟩

/-- For a longest anti-directed path `P` of even length `s ≥ 8` in a `4`-AT oriented graph on
`s + 1` vertices with `P[0] → P[1]` and `P[s - 1] → P[0]` and `w ∉ P`, the eight forced arcs hold
among `w, P[0], P[1], P[2], P[s - 3], P[s - 2], P[s - 1]`. -/
theorem case2_eight_arcs {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {P : List V} (hs8 : 8 ≤ P.length) (heven : Even P.length)
    (hcard : Fintype.card V = P.length + 1) (hP : D.IsAntiDirectedPath P)
    (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) {w : V} (hw : w ∉ P)
    (hs0 : D.Adj P[P.length - 1] P[0]) :
    D.Adj P[1] w ∧ D.Adj w P[P.length - 2] ∧ D.Adj P[0] P[P.length - 2] ∧
      D.Adj P[1] P[P.length - 1] ∧ D.Adj w P[2] ∧ D.Adj P[P.length - 3] w ∧
      D.Adj P[0] P[2] ∧ D.Adj P[P.length - 3] P[P.length - 1] := by
  obtain ⟨hw0, hsw⟩ := case2_w_adj_endpoints hO h4 hs8 heven hcard hP hdir hmax hw hs0
  obtain ⟨h1w, hws2, h0s2, h1s1⟩ :=
    case2_first_four_arcs hO h4 hs8 heven hcard hP hdir hmax hw hs0
  obtain ⟨hw2, h02⟩ := case2_arcs_2 hO h4 hs8 heven hcard hP hdir hmax hw hw0 h1w h1s1
  let s := P.length
  have h2s := Nat.even_iff.mp heven
  let hne_idx := getElem_ne_of_nodup hP.nodup
  let hwP := notMem_ne_getElem hw
  have hs21 : D.Adj P[s - 2] P[s - 1] := alt_last_adj_even (by omega) hdir h2s
  have hs2s3 : D.Adj P[s - 2] P[s - 3] := by
    have hs := alt_step_odd hdir (i := s - 3) (by omega) (by omega)
    convert hs using 2; omega
  obtain ⟨Q₂, hQ₂, hQ₂_dir, hQ₂_len, hPs_not_Q₂, hQ₂_get⟩ :=
    case2_shift_path hs8 hP hdir hw hws2 h0s2
  have hQ₂_max : ∀ R : List V, D.IsAntiDirectedPath R → R.length ≤ Q₂.length := by
    rw [hQ₂_len]; exact hmax
  have hQ₂_0 : Q₂[0]'(by rw [hQ₂_len]; omega) = w := by
    simpa using hQ₂_get 0 (by omega)
  have hQ₂_s : Q₂[Q₂.length - 1]'(by rw [hQ₂_len]; omega) = P[s - 3] := by
    have h := hQ₂_get (s - 1) (by omega)
    simp only [show s - 1 ≠ 0 by omega, ↓reduceIte, show s - 1 ≠ 1 by omega] at h
    have hidx : Q₂.length - 1 = s - 1 := by rw [hQ₂_len]
    simp_rw [hidx]; rw [h]; congr 1
  have hs3w : D.Adj P[s - 3] w := by
    have hadj := (longest_antiDirectedPath_endpoints_adj hO h4 hQ₂ hQ₂_max
      (by rw [hQ₂_len, hcard]; omega)).2
    rw [hQ₂_0, hQ₂_s] at hadj
    rcases hadj with hws3 | hs3w
    · exfalso
      refine case1_contradiction hO h4 (by omega) (by rw [hQ₂_len]; exact heven)
        (by rw [hQ₂_len]; exact hcard) hQ₂ hQ₂_dir hQ₂_max hPs_not_Q₂ ?_
      rw [hQ₂_0, hQ₂_s]; exact hws3
    · exact hs3w
  have hs3s1 : D.Adj P[s - 3] P[s - 1] := by
    have hs3s1_or : D.Adj P[s - 3] P[s - 1] ∨ D.Adj P[s - 1] P[s - 3] := by
      have hrev := obser_one (isOriented_reverse_iff.mpr hO)
        ((isKAntiTraceable_reverse_iff D 4).mpr h4)
        (hne_idx (s - 1) (s - 2) (by omega) (by omega) (by omega)) (hwP (s - 1) (by omega)).symm
        (hne_idx (s - 1) (s - 3) (by omega) (by omega) (by omega)) (hwP (s - 2) (by omega)).symm
        (hne_idx (s - 2) (s - 3) (by omega) (by omega) (by omega)) (hwP (s - 3) (by omega))
        fun x y hx hy hxy ↦ by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            first | (simp; done) | exact (hO.isLoopless.not_adj_self _ hxy).elim |
              exact (hO hs21 hxy).elim | exact (hO hws2 hxy).elim |
              exact (hO hsw hxy).elim | exact (hO hs3w hxy).elim | exact (hO hs2s3 hxy).elim
      simpa [reverse_adj, or_comm] using hrev
    rcases hs3s1_or with hs3s1 | hs1s3
    · exact hs3s1
    · exfalso
      have hpar : (true ^^ decide ((Q₂.length - 1) % 2 = 1)) = false := by
        have hmod : decide ((s - 1) % 2 = 1) = true := by simp [show (s - 1) % 2 = 1 by omega]
        rw [hQ₂_len, hmod]; rfl
      have hz : if (true ^^ decide ((Q₂.length - 1) % 2 = 1)) then
          D.Adj (Q₂[Q₂.length - 1]'(by rw [hQ₂_len]; omega)) P[s - 1]
        else D.Adj P[s - 1] (Q₂[Q₂.length - 1]'(by rw [hQ₂_len]; omega)) := by
        rw [hpar, hQ₂_s]; exact hs1s3
      obtain ⟨hQ₂', _, hQ₂'_len⟩ :=
        extend_at_path_end hQ₂ hQ₂_dir (by rw [hQ₂_len]; omega) hPs_not_Q₂ hz
      have hle := hmax _ hQ₂'; omega
  exact ⟨h1w, hws2, h0s2, h1s1, hw2, hs3w, h02, hs3s1⟩

/-- For a longest anti-directed path `u` of even length `s ≥ 8` in a `4`-AT oriented graph on
`s + 1` vertices with `u[0] → u[1]` and `u[s - 1] → u[0]`, every `0 ≤ t ≤ s / 2 - 2` satisfies
`u[s - 3 - 2 * t] → u[s - 1 - 2 * t]`. -/
theorem case2_skip_arcs {V : Type*} [Fintype V] {D : Digraph V} (hO : D.IsOriented)
    (h4 : D.IsKAntiTraceable 4) {s : ℕ} (hs8 : 8 ≤ s) (heven : Even s)
    (hcard : Fintype.card V = s + 1)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ s)
    {u : List V} (hu : D.IsAntiDirectedPath u) (hu_len : u.length = s)
    (hu_dir : D.IsAlternatingDirs true u) (hu_s0 : D.Adj u[s - 1] u[0])
    {t : ℕ} (ht : t ≤ s / 2 - 2) :
    D.Adj u[s - 3 - 2 * t] u[s - 1 - 2 * t] := by
  induction t generalizing u with
  | zero =>
    subst hu_len
    obtain ⟨v, hv⟩ := exists_notMem_of_length_lt_card hu.nodup (by rw [hcard]; omega)
    have h8 := case2_eight_arcs hO h4 hs8 heven hcard hu hu_dir hmax hv hu_s0
    simpa using h8.2.2.2.2.2.2.2
  | succ t ih =>
    subst hu_len
    obtain ⟨v, hv⟩ := exists_notMem_of_length_lt_card hu.nodup (by rw [hcard]; omega)
    have h8 := case2_eight_arcs hO h4 hs8 heven hcard hu hu_dir hmax hv hu_s0
    obtain ⟨u', hu', hu'_dir, hu'_len, _, hu'_get⟩ :=
      case2_shift_path hs8 hu hu_dir hv h8.2.1 h8.2.2.1
    have hu'_s0 : D.Adj u'[u.length - 1] u'[0] := by
      have h0 := hu'_get 0 (by omega)
      have hs1 := hu'_get (u.length - 1) (by omega)
      have hs1' : u'[u.length - 1] = u[u.length - 3] := by
        rw [hs1]
        simp only [show u.length - 1 ≠ 0 by omega, ↓reduceIte, show u.length - 1 ≠ 1 by omega]
        congr 1
      have h0' : u'[0] = v := by simpa using h0
      rw [hs1', h0']; exact h8.2.2.2.2.2.1
    have hrec := ih hu' hu'_len hu'_dir hu'_s0 (by omega)
    have h2s := Nat.even_iff.mp heven
    have hi1_ge : 2 ≤ u.length - 3 - 2 * t := by omega
    have hi2_ge : 2 ≤ u.length - 1 - 2 * t := by omega
    have hg1 := hu'_get (u.length - 3 - 2 * t) (by omega)
    have hg2 := hu'_get (u.length - 1 - 2 * t) (by omega)
    have hg1' : u'[u.length - 3 - 2 * t] = u[u.length - 3 - 2 * (t + 1)] := by
      rw [hg1]; simp only [show u.length - 3 - 2 * t ≠ 0 by omega, ↓reduceIte,
        show u.length - 3 - 2 * t ≠ 1 by omega]
      congr 1
    have hg2' : u'[u.length - 1 - 2 * t] = u[u.length - 1 - 2 * (t + 1)] := by
      rw [hg2]; simp only [show u.length - 1 - 2 * t ≠ 0 by omega, ↓reduceIte,
        show u.length - 1 - 2 * t ≠ 1 by omega]
      congr 1
    rwa [hg1', hg2'] at hrec

/-! ### Section 3: Main Theorem ($f(4) = 8$) -/

private lemma odd_case_contradiction_dir_true {V : Type*} [Fintype V] {D : Digraph V}
    (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) {P : List V} (hs8 : 8 ≤ P.length)
    (heven : Even P.length) (hcard : Fintype.card V = P.length + 1)
    (hP : D.IsAntiDirectedPath P) (hdir : D.IsAlternatingDirs true P)
    (hmax : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length) : False := by
  let s := P.length
  have h2s := Nat.even_iff.mp heven
  have hs_half : 2 * (s / 2) = s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2s)
  obtain ⟨w, hw⟩ := exists_notMem_of_length_lt_card hP.nodup (by rw [hcard]; omega)
  have hadj := (longest_antiDirectedPath_endpoints_adj hO h4 hP hmax (by rw [hcard]; omega)).2
  rcases hadj with h0s | hs0
  · exact case1_contradiction hO h4 hs8 heven hcard hP hdir hmax hw h0s
  · obtain ⟨_, hws2, h0s2, _, hw2, hs3w, h02, _⟩ :=
      case2_eight_arcs hO h4 hs8 heven hcard hP hdir hmax hw hs0
    obtain ⟨P', hP', hP'_dir, hP'_len, _, hP'_get⟩ :=
      case2_shift_path hs8 hP hdir hw hws2 h0s2
    have hP'_s0 : D.Adj P'[s - 1] P'[0] := by
      have h0 := hP'_get 0 (by omega)
      have hs1 := hP'_get (s - 1) (by omega)
      have hs1' : P'[s - 1] = P[s - 3] := by
        rw [hs1]; simp only [show s - 1 ≠ 0 by omega, ↓reduceIte, show s - 1 ≠ 1 by omega]
        congr 1
      have h0' : P'[0] = w := by simpa using h0
      rw [hs1', h0']; exact hs3w
    have hs2_to_1 : D.Adj P[s - 2] P[1] := by
      have hskip := case2_skip_arcs hO h4 hs8 heven hcard hmax hP' hP'_len hP'_dir hP'_s0
        (t := s / 2 - 2) (le_refl _)
      have hi1 : P.length - 3 - 2 * (s / 2 - 2) = 1 := by omega
      have hi2 : P.length - 1 - 2 * (s / 2 - 2) = 3 := by omega
      have hg1 : P'[1] = P[P.length - 2] := by simpa using hP'_get 1 (by omega)
      have hg2 : P'[3] = P[1] := by simpa using hP'_get 3 (by omega)
      simp only [hi1, hi2] at hskip
      rwa [hg1, hg2] at hskip
    have h3_to_5 : D.Adj P[3] P[5] := by
      have hskip := case2_skip_arcs hO h4 hs8 heven hcard hmax hP' hP'_len hP'_dir hP'_s0
        (t := s / 2 - 4) (by omega)
      have hi1 : P.length - 3 - 2 * (s / 2 - 4) = 5 := by omega
      have hi2 : P.length - 1 - 2 * (s / 2 - 4) = 7 := by omega
      have hg1 : P'[5] = P[3] := by simpa using hP'_get 5 (by omega)
      have hg2 : P'[7] = P[5] := by simpa using hP'_get 7 (by omega)
      simp only [hi1, hi2] at hskip
      rwa [hg1, hg2] at hskip
    let M : List V := (P.drop 3).take (s - 4)
    have hM_len : M.length = s - 4 := by simp only [M, List.length_take, List.length_drop]; omega
    have hMrev_ne : M.reverse ≠ [] := by
      rw [← List.length_pos_iff, List.length_reverse, hM_len]; omega
    have hM_fwd : D.IsAlternatingDirs false M := by convert (hdir.drop 3).take (s - 4); decide
    have hMrev_alt : D.IsAlternatingDirs true M.reverse := by
      have hr := hM_fwd.reverse_list
      rwa [hM_len, show (s - 4) % 2 = 0 by omega] at hr
    have hMrev_head : M.reverse[0]'(List.length_pos_iff.mpr hMrev_ne) = P[s - 2] := by
      rw [List.getElem_reverse]; simp only [hM_len, M, List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hMrev_s3 : M.reverse[M.reverse.length - 3]'(by rw [List.length_reverse, hM_len]; omega) =
        P[5] := by
      rw [List.getElem_reverse]; simp only [List.length_reverse, hM_len, M, List.getElem_take,
        List.getElem_drop]; congr 1; omega
    have hMrev_s1 : M.reverse[M.reverse.length - 1]'(by rw [List.length_reverse, hM_len]; omega) =
        P[3] := by
      rw [List.getElem_reverse]; simp only [List.length_reverse, hM_len, M, List.getElem_take,
        List.getElem_drop]; congr 1; omega
    have h01 : D.Adj P[0] P[1] := alt_step_even hdir (i := 0) (by omega) rfl
    let P'' : List V := w :: P[2] :: P[0] :: P[1] :: M.reverse
    have hP''_dir : D.IsAlternatingDirs true P'' :=
      isAlternatingDirs_cons_getElem (by simp)
        (isAlternatingDirs_cons_getElem (by simp)
          (isAlternatingDirs_cons_getElem (by simp)
            (isAlternatingDirs_cons_getElem hMrev_ne (by simpa using hMrev_alt)
              (by simpa [hMrev_head] using hs2_to_1))
            (by simpa using h01))
          (by simpa using h02))
        (by simpa using hw2)
    have h2_not_M : P[2] ∉ M := notMem_take_drop hP.nodup (by omega) (.inl (by omega))
    have h0_not_M : P[0] ∉ M := notMem_take_drop hP.nodup (by omega) (.inl (by omega))
    have h1_not_M : P[1] ∉ M := notMem_take_drop hP.nodup (by omega) (.inl (by omega))
    have hs1_not_M : P[s - 1] ∉ M := notMem_take_drop hP.nodup (by omega) (.inr (by omega))
    have hne20 : P[2] ≠ P[0] := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
    have hne21 : P[2] ≠ P[1] := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
    have hne01 : P[0] ≠ P[1] := (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega)
    have hP''_nd : P''.Nodup :=
      List.nodup_cons.mpr ⟨fun h ↦ by
        simp only [List.mem_cons, List.mem_reverse] at h
        rcases h with rfl | rfl | rfl | hM
        · exact hw (List.getElem_mem _)
        · exact hw (List.getElem_mem _)
        · exact hw (List.getElem_mem _)
        · exact hw (List.mem_of_mem_drop (List.mem_of_mem_take hM)),
        List.nodup_cons.mpr ⟨by simp [hne20, hne21, h2_not_M],
          List.nodup_cons.mpr ⟨by simp [hne01, h0_not_M],
            List.nodup_cons.mpr ⟨by simp [h1_not_M], List.nodup_reverse.mpr hP.nodup.drop.take⟩⟩⟩⟩
    have hP'' : D.IsAntiDirectedPath P'' := ⟨by simp [P''], hP''_nd, true, hP''_dir⟩
    have hP''_len : P''.length = s := by simp [P'', List.length_reverse, hM_len]; omega
    have hPs_not_P'' : P[s - 1] ∉ P'' := by
      simp only [P'', List.mem_cons, List.mem_reverse, not_or]
      exact ⟨fun h ↦ hw (h ▸ List.getElem_mem _),
        (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega),
        (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega),
        (List.Nodup.getElem_inj_iff hP.nodup).ne.mpr (by omega), hs1_not_M⟩
    have hP''_max : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P''.length := by
      rw [hP''_len]; exact hmax
    have hadj'' := (longest_antiDirectedPath_endpoints_adj hO h4 hP'' hP''_max
      (by rw [hP''_len, hcard]; omega)).2
    rcases hadj'' with h0s'' | hs0''
    · exact case1_contradiction hO h4 (by rw [hP''_len]; exact hs8)
        (by rw [hP''_len]; exact heven) (by rw [hP''_len]; exact hcard)
        hP'' hP''_dir hP''_max hPs_not_P'' h0s''
    · have h8'' := case2_eight_arcs hO h4 (by rw [hP''_len]; exact hs8)
        (by rw [hP''_len]; exact heven) (by rw [hP''_len]; exact hcard)
        hP'' hP''_dir hP''_max hPs_not_P'' hs0''
      have h5_to_3 : D.Adj P[5] P[3] := by
        have hs3 : P''[P''.length - 3]'(by rw [hP''_len]; omega) = P[5] := by
          have hi : P''.length - 3 = (M.reverse.length - 3) + 1 + 1 + 1 + 1 := by
            simp [P'', List.length_reverse, hM_len]; omega
          simp_rw [hi]; dsimp only [P'']; exact hMrev_s3
        have hs1 : P''[P''.length - 1]'(by rw [hP''_len]; omega) = P[3] := by
          have hi : P''.length - 1 = (M.reverse.length - 1) + 1 + 1 + 1 + 1 := by
            simp [P'', List.length_reverse, hM_len]; omega
          simp_rw [hi]; dsimp only [P'']; exact hMrev_s1
        rw [← hs3, ← hs1]; exact h8''.2.2.2.2.2.2.2
      exact hO h3_to_5 h5_to_3

/-- Every `4`-anti-traceable oriented graph on at least `8` vertices is anti-traceable. -/
theorem isAntiTraceable_of_isKAntiTraceable_four {V : Type*} [Fintype V] {D : Digraph V}
    (h8 : 8 ≤ Fintype.card V) (hO : D.IsOriented) (h4 : D.IsKAntiTraceable 4) :
    D.IsAntiTraceable := by
  classical
  let n := Fintype.card V
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : D.IsKAntiTraceable (2 * k) :=
      isKAntiTraceable_two_mul_of_isKAntiTraceable_four hO h4 (by omega) (by omega)
    have hcard_univ : #(univ : Finset V) = 2 * k := by rw [card_univ]; omega
    have hat_univ := h2k.2 univ hcard_univ
    let φ : (D.induce ((univ : Finset V) : Set V)).Iso D :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by simp⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by intro _ _; simp [induce_adj] }
    exact φ.isAntiTraceable_iff.mp hat_univ
  · have h2k : D.IsKAntiTraceable (2 * k) :=
      isKAntiTraceable_two_mul_of_isKAntiTraceable_four hO h4 (by omega) (by omega)
    have hpos : 0 < n := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    let Lset : Finset ℕ := (Finset.range (n + 1)).filter
      fun m ↦ ∃ Q : List V, D.IsAntiDirectedPath Q ∧ Q.length = m
    obtain ⟨m_max, hm_mem, hm_max⟩ := exists_max_image Lset id
      ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), [v₀], isAntiDirectedPath_singleton D v₀, rfl⟩⟩
    obtain ⟨_, P, hP, hP_len⟩ := mem_filter.mp hm_mem
    have hP_max : ∀ Q : List V, D.IsAntiDirectedPath Q → Q.length ≤ P.length := fun Q hQ ↦
      hP_len ▸ hm_max Q.length (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hQ.nodup.length_le_card), Q, hQ, rfl⟩)
    rcases Nat.lt_or_ge P.length n with hP_lt | hP_ge
    · exfalso
      obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V))
        (by rw [card_univ]; omega : 2 * k ≤ #univ)
      obtain ⟨Q₀, hQ₀, hQ₀_len⟩ :=
        hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath.mp (h2k.2 S hS)
      have hle := hP_max (Q₀.map Subtype.val) hQ₀.induce_map
      rw [List.length_map, hQ₀_len] at hle
      have hP_eq : P.length = 2 * k := by
        have hSc : Fintype.card ↥(S : Set V) = 2 * k := by simpa using hS
        omega
      have hs8 : 8 ≤ P.length := by omega
      have heven : Even P.length := ⟨k, by omega⟩
      have hcard : Fintype.card V = P.length + 1 := by omega
      obtain ⟨b, hb⟩ := hP.2.2
      cases b
      · exact odd_case_contradiction_dir_true (isOriented_reverse_iff.mpr hO)
          ((isKAntiTraceable_reverse_iff D 4).mpr h4) hs8 heven hcard
          ((isAntiDirectedPath_reverse_digraph_iff D P).mpr hP)
          ((isAlternatingDirs_reverse_digraph D true P).mpr (by simpa using hb))
          (fun Q hQ ↦ hP_max Q ((isAntiDirectedPath_reverse_digraph_iff D Q).mp hQ))
      · exact odd_case_contradiction_dir_true hO h4 hs8 heven hcard hP hb hP_max
    · rw [isAntiTraceable_iff, hasAntiDirectedHamiltonPath_iff_exists_isAntiDirectedPath]
      exact ⟨P, hP, le_antisymm hP.nodup.length_le_card hP_ge⟩

/-- The `4`-anti-traceability threshold is `f(4) = 8`. -/
theorem antiTraceableThreshold_four : Digraph.antiTraceableThreshold 4 = 8 :=
  le_antisymm
    (antiTraceableThreshold_le (by decide) fun hN D hO h4 ↦
      isAntiTraceable_of_isKAntiTraceable_four (by simpa using hN) hO h4)
    eight_le_antiTraceableThreshold_four

end Papers.arxiv_2403_19312
