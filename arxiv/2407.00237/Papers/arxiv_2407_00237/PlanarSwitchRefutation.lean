module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Appendix A.1: Sound Switch Direction, OLSF Extraction, and Refutation of `lem:3dpp_olsf`

This module formalizes the sound parts of Appendix A.1 of `arXiv:2407.00237` (`main.tex:1224-1635`)
and provides unconditional, zero-`sorry` refutations (on standard Lean axioms) of the forward
implication of `Lemma lem:3dpp_olsf` (`main.tex:1345-1362`) in both Case 2 (`P₂` vs `P'₂`) and
Case 3 (`P₃` vs `P'₃`).

## Main results

* `Papers.arxiv_2407_00237.exists_same_others_of_olsfSwitch` and
  `Papers.arxiv_2407_00237.exists_diff_parity_threeDPTP_of_olsfSwitch`: the sound reverse
  direction of `lem:3dpp_olsf` (`main.tex:1372-1375`).
* `Papers.arxiv_2407_00237.exists_odd_listSuperface_of_orderCompatible`: the sound combinatorial
  core of `lem:Nedev_ext` (`main.tex:1479-1486`) — two order-compatible opposite-parity `s → t`
  dipaths always yield an odd list superface embedded along the first path.
* `Papers.arxiv_2407_00237.counterexampleCase2`, `Papers.arxiv_2407_00237.counterexampleCase3`:
  9-vertex, loopless, antiparallel-free, 2-connected straight-line plane digraphs with
  `TerminalsOnCommonFace` on `(v₁, v₂, v₃) = (0, 1, 2)` and `v₄ = 3`.
* `Papers.arxiv_2407_00237.refute_lem_3dpp_olsf_case2` and
  `Papers.arxiv_2407_00237.refute_lem_3dpp_olsf_case3`: unconditional Case-2 refutations showing
  that both opposite-parity `3-DPTP` solutions exist (differing in parity only on `P₂` for Case 2,
  and only on `P₃` for Case 3), yet NO single-slot OLSF switch exists on ANY slot `0, 1, 2` (even
  without requiring simplicity of the odd list superface).
* `Papers.arxiv_2407_00237.olsfPositiveWitness_valid`: joint non-vacuity witness showing that
  all standing hypotheses plus `HasOLSFSwitch` are simultaneously satisfiable on a 2-connected
  planar digraph.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

/-! ### 1. Sound reverse direction of `lem:3dpp_olsf` (`main.tex:1372-1375`) -/

section ReverseDirection

variable {V : Type*}

private lemma concat_switch_path {G : Digraph V} {s t : V} {F : ListSuperface G}
    {Qb Qe : List V}
    (hQb : G.IsDipath s F.startVert Qb) (hQe : G.IsDipath F.endVert t Qe)
    (hQbF : ∀ x ∈ Qb, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.startVert)
    (hQeF : ∀ x ∈ Qe, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.endVert)
    (hQbQe : ∀ x ∈ Qb, x ∈ Qe → x = F.startVert ∧ F.startVert = F.endVert) :
    ∃ P₁ P₂ : List V,
      G.IsDipath s t P₁ ∧ G.IsDipath s t P₂ ∧
      pathParity P₁ = pathParity Qb + pathParity F.path₁ + pathParity Qe ∧
      pathParity P₂ = pathParity Qb + pathParity F.path₂ + pathParity Qe ∧
      (∀ x ∈ P₁, x ∈ Qb ∨ x ∈ F.path₁ ∨ x ∈ Qe) ∧
      (∀ x ∈ P₂, x ∈ Qb ∨ x ∈ F.path₂ ∨ x ∈ Qe) := by
  have h1a := isDipath_append_of_inter_eq hQb F.isDipath₁
    (fun x hx1 hx2 ↦ hQbF x hx1 (Or.inl hx2))
  have h1b := isDipath_append_of_inter_eq h1a.1 hQe (fun x hx1 hx2 ↦ by
    simp only [List.mem_append] at hx1
    rcases hx1 with hxQb | hxF1
    · have ⟨hxs, hse⟩ := hQbQe x hxQb hx2
      exact hxs.trans hse
    · exact hQeF x hx2 (Or.inl (List.mem_of_mem_tail hxF1)))
  have h2a := isDipath_append_of_inter_eq hQb F.isDipath₂
    (fun x hx1 hx2 ↦ hQbF x hx1 (Or.inr hx2))
  have h2b := isDipath_append_of_inter_eq h2a.1 hQe (fun x hx1 hx2 ↦ by
    simp only [List.mem_append] at hx1
    rcases hx1 with hxQb | hxF2
    · have ⟨hxs, hse⟩ := hQbQe x hxQb hx2
      exact hxs.trans hse
    · exact hQeF x hx2 (Or.inr (List.mem_of_mem_tail hxF2)))
  refine ⟨(Qb ++ F.path₁.tail) ++ Qe.tail, (Qb ++ F.path₂.tail) ++ Qe.tail, h1b.1, h2b.1, ?_, ?_,
    ?_, ?_⟩
  · rw [h1b.2, h1a.2]
  · rw [h2b.2, h2a.2]
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (List.mem_of_mem_tail hx))
    · exact Or.inr (Or.inr (List.mem_of_mem_tail hx))
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (List.mem_of_mem_tail hx))
    · exact Or.inr (Or.inr (List.mem_of_mem_tail hx))

/-- Any single-slot OLSF switch yields two `3-DPTP` solutions sharing the two untouched paths and
having opposite parities on the switched slot. -/
theorem exists_same_others_of_olsfSwitch {G : Digraph V} {v₁ v₂ v₃ v₄ : V} {slot : Fin 3}
    (h : HasOLSFSwitch G v₁ v₂ v₃ v₄ slot) :
    match slot with
    | 0 =>
      ∃ P₁ P₁' Q₂ Q₃,
        IsThreeDPTP G v₁ v₂ v₃ v₄ (pathParity P₁ + pathParity Q₂ + pathParity Q₃) P₁ Q₂ Q₃ ∧
        IsThreeDPTP G v₁ v₂ v₃ v₄ (pathParity P₁' + pathParity Q₂ + pathParity Q₃) P₁' Q₂ Q₃ ∧
        pathParity P₁ ≠ pathParity P₁'
    | 1 =>
      ∃ Q₁ P₂ P₂' Q₃,
        IsThreeDPTP G v₁ v₂ v₃ v₄ (pathParity Q₁ + pathParity P₂ + pathParity Q₃) Q₁ P₂ Q₃ ∧
        IsThreeDPTP G v₁ v₂ v₃ v₄ (pathParity Q₁ + pathParity P₂' + pathParity Q₃) Q₁ P₂' Q₃ ∧
        pathParity P₂ ≠ pathParity P₂'
    | 2 =>
      ∃ Q₁ Q₂ P₃ P₃',
        IsThreeDPTP G v₁ v₂ v₃ v₄ (pathParity Q₁ + pathParity Q₂ + pathParity P₃) Q₁ Q₂ P₃ ∧
        IsThreeDPTP G v₁ v₂ v₃ v₄ (pathParity Q₁ + pathParity Q₂ + pathParity P₃') Q₁ Q₂ P₃' ∧
        pathParity P₃ ≠ pathParity P₃' := by
  fin_cases slot
  · rcases h with ⟨F, Qb, Qe, Q₂, Q₃, hodd, hQb, hQe, hQ₂, hQ₃, hQbF, hQeF, hQbQe, h12, h13, h23⟩
    obtain ⟨P₁, P₁', hP₁, hP₁', hp1, hp1', hsub1, hsub1'⟩ :=
      concat_switch_path hQb hQe hQbF hQeF hQbQe
    refine ⟨P₁, P₁', Q₂, Q₃, ?_, ?_, ?_⟩
    · refine ⟨hP₁, hQ₂, hQ₃, ?_, h23, ?_, rfl⟩
      · intro x hx1 hx2
        rcases hsub1 x hx1 with h' | h' | h'
        · exact h12 x (Or.inl h') hx2
        · exact h12 x (Or.inr (Or.inl h')) hx2
        · exact h12 x (Or.inr (Or.inr (Or.inr h'))) hx2
      · intro x hx1 hx3
        rcases hsub1 x hx1 with h' | h' | h'
        · exact h13 x (Or.inl h') hx3
        · exact h13 x (Or.inr (Or.inl h')) hx3
        · exact h13 x (Or.inr (Or.inr (Or.inr h'))) hx3
    · refine ⟨hP₁', hQ₂, hQ₃, ?_, h23, ?_, rfl⟩
      · intro x hx1 hx2
        rcases hsub1' x hx1 with h' | h' | h'
        · exact h12 x (Or.inl h') hx2
        · exact h12 x (Or.inr (Or.inr (Or.inl h'))) hx2
        · exact h12 x (Or.inr (Or.inr (Or.inr h'))) hx2
      · intro x hx1 hx3
        rcases hsub1' x hx1 with h' | h' | h'
        · exact h13 x (Or.inl h') hx3
        · exact h13 x (Or.inr (Or.inr (Or.inl h'))) hx3
        · exact h13 x (Or.inr (Or.inr (Or.inr h'))) hx3
    · intro heq
      rw [hp1, hp1'] at heq
      exact hodd (add_left_cancel (add_right_cancel heq))
  · rcases h with ⟨F, Q₁, Qb, Qe, Q₃, hodd, hQ₁, hQb, hQe, hQ₃, hQbF, hQeF, hQbQe, h12, h23, h13⟩
    obtain ⟨P₂, P₂', hP₂, hP₂', hp2, hp2', hsub2, hsub2'⟩ :=
      concat_switch_path hQb hQe hQbF hQeF hQbQe
    refine ⟨Q₁, P₂, P₂', Q₃, ?_, ?_, ?_⟩
    · refine ⟨hQ₁, hP₂, hQ₃, ?_, ?_, h13, rfl⟩
      · intro x hx1 hx2
        rcases hsub2 x hx2 with h' | h' | h'
        · exact h12 x hx1 (Or.inl h')
        · exact h12 x hx1 (Or.inr (Or.inl h'))
        · exact h12 x hx1 (Or.inr (Or.inr (Or.inr h')))
      · intro x hx2 hx3
        rcases hsub2 x hx2 with h' | h' | h'
        · exact h23 x (Or.inl h') hx3
        · exact h23 x (Or.inr (Or.inl h')) hx3
        · exact h23 x (Or.inr (Or.inr (Or.inr h'))) hx3
    · refine ⟨hQ₁, hP₂', hQ₃, ?_, ?_, h13, rfl⟩
      · intro x hx1 hx2
        rcases hsub2' x hx2 with h' | h' | h'
        · exact h12 x hx1 (Or.inl h')
        · exact h12 x hx1 (Or.inr (Or.inr (Or.inl h')))
        · exact h12 x hx1 (Or.inr (Or.inr (Or.inr h')))
      · intro x hx2 hx3
        rcases hsub2' x hx2 with h' | h' | h'
        · exact h23 x (Or.inl h') hx3
        · exact h23 x (Or.inr (Or.inr (Or.inl h'))) hx3
        · exact h23 x (Or.inr (Or.inr (Or.inr h'))) hx3
    · intro heq
      rw [hp2, hp2'] at heq
      exact hodd (add_left_cancel (add_right_cancel heq))
  · rcases h with ⟨F, Q₁, Q₂, Qb, Qe, hodd, hQ₁, hQ₂, hQb, hQe, hQbF, hQeF, hQbQe, h12, h13, h23⟩
    obtain ⟨P₃, P₃', hP₃, hP₃', hp3, hp3', hsub3, hsub3'⟩ :=
      concat_switch_path hQb hQe hQbF hQeF hQbQe
    refine ⟨Q₁, Q₂, P₃, P₃', ?_, ?_, ?_⟩
    · refine ⟨hQ₁, hQ₂, hP₃, h12, ?_, ?_, rfl⟩
      · intro x hx2 hx3
        rcases hsub3 x hx3 with h' | h' | h'
        · exact h23 x hx2 (Or.inl h')
        · exact h23 x hx2 (Or.inr (Or.inl h'))
        · exact h23 x hx2 (Or.inr (Or.inr (Or.inr h')))
      · intro x hx1 hx3
        rcases hsub3 x hx3 with h' | h' | h'
        · exact h13 x hx1 (Or.inl h')
        · exact h13 x hx1 (Or.inr (Or.inl h'))
        · exact h13 x hx1 (Or.inr (Or.inr (Or.inr h')))
    · refine ⟨hQ₁, hQ₂, hP₃', h12, ?_, ?_, rfl⟩
      · intro x hx2 hx3
        rcases hsub3' x hx3 with h' | h' | h'
        · exact h23 x hx2 (Or.inl h')
        · exact h23 x hx2 (Or.inr (Or.inr (Or.inl h')))
        · exact h23 x hx2 (Or.inr (Or.inr (Or.inr h')))
      · intro x hx1 hx3
        rcases hsub3' x hx3 with h' | h' | h'
        · exact h13 x hx1 (Or.inl h')
        · exact h13 x hx1 (Or.inr (Or.inr (Or.inl h')))
        · exact h13 x hx1 (Or.inr (Or.inr (Or.inr h')))
    · intro heq
      rw [hp3, hp3'] at heq
      exact hodd (add_left_cancel (add_right_cancel heq))

private lemma zmod2_pair_cover {a b : ZMod 2} (hne : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- Sound reverse direction of `lem:3dpp_olsf` (`main.tex:1372-1375`): an OLSF switch on any slot
implies the existence of both even (`0`) and odd (`1`) total-parity `3-DPTP` solutions. -/
theorem exists_diff_parity_threeDPTP_of_olsfSwitch {G : Digraph V} {v₁ v₂ v₃ v₄ : V}
    {slot : Fin 3} (h : HasOLSFSwitch G v₁ v₂ v₃ v₄ slot) :
    HasThreeDPTP G v₁ v₂ v₃ v₄ 0 ∧ HasThreeDPTP G v₁ v₂ v₃ v₄ 1 := by
  have hsame := exists_same_others_of_olsfSwitch h
  fin_cases slot
  · rcases hsame with ⟨P₁, P₁', Q₂, Q₃, h1, h2, hne⟩
    have hne' : pathParity P₁ + pathParity Q₂ + pathParity Q₃ ≠
        pathParity P₁' + pathParity Q₂ + pathParity Q₃ := by
      intro heq
      exact hne (add_right_cancel (add_right_cancel heq))
    rcases zmod2_pair_cover hne' with ⟨h0, h1'⟩ | ⟨h1', h0⟩
    · exact ⟨⟨P₁, Q₂, Q₃, h0 ▸ h1⟩, ⟨P₁', Q₂, Q₃, h1' ▸ h2⟩⟩
    · exact ⟨⟨P₁', Q₂, Q₃, h0 ▸ h2⟩, ⟨P₁, Q₂, Q₃, h1' ▸ h1⟩⟩
  · rcases hsame with ⟨Q₁, P₂, P₂', Q₃, h1, h2, hne⟩
    have hne' : pathParity Q₁ + pathParity P₂ + pathParity Q₃ ≠
        pathParity Q₁ + pathParity P₂' + pathParity Q₃ := by
      intro heq
      exact hne (add_left_cancel (add_right_cancel heq))
    rcases zmod2_pair_cover hne' with ⟨h0, h1'⟩ | ⟨h1', h0⟩
    · exact ⟨⟨Q₁, P₂, Q₃, h0 ▸ h1⟩, ⟨Q₁, P₂', Q₃, h1' ▸ h2⟩⟩
    · exact ⟨⟨Q₁, P₂', Q₃, h0 ▸ h2⟩, ⟨Q₁, P₂, Q₃, h1' ▸ h1⟩⟩
  · rcases hsame with ⟨Q₁, Q₂, P₃, P₃', h1, h2, hne⟩
    have hne' : pathParity Q₁ + pathParity Q₂ + pathParity P₃ ≠
        pathParity Q₁ + pathParity Q₂ + pathParity P₃' := by
      intro heq
      exact hne (add_left_cancel heq)
    rcases zmod2_pair_cover hne' with ⟨h0, h1'⟩ | ⟨h1', h0⟩
    · exact ⟨⟨Q₁, Q₂, P₃, h0 ▸ h1⟩, ⟨Q₁, Q₂, P₃', h1' ▸ h2⟩⟩
    · exact ⟨⟨Q₁, Q₂, P₃', h0 ▸ h2⟩, ⟨Q₁, Q₂, P₃, h1' ▸ h1⟩⟩

end ReverseDirection

/-! ### 2. Sound combinatorial core of `lem:Nedev_ext` (`main.tex:1479-1486`) -/

section OrderCompatibleOLSF

variable {V : Type*}

/-- Two vertex lists `P` and `Q` are **order-compatible** if all vertices common to both appear in
the same relative order along `P` and `Q`. -/
@[expose] def AreOrderCompatible (P Q : List V) : Prop :=
  ∀ (i₁ i₂ : Fin P.length) (j₁ j₂ : Fin Q.length),
    i₁ < i₂ → P[i₁] = Q[j₁] → P[i₂] = Q[j₂] → j₁ < j₂

/-- Sound combinatorial core of `lem:Nedev_ext` (`main.tex:1479-1486`): any two order-compatible
simple directed paths `P, Q` from `s` to `t` of opposite parities yield an odd list superface `F`
whose first boundary path is a subpath of `P` and second is a subpath of `Q`, together with prefix
and suffix subpaths `Qb`, `Qe` of `P` that are internally disjoint from `F`. -/
theorem exists_odd_listSuperface_of_orderCompatible {G : Digraph V} {s t : V} :
    ∀ {P Q : List V}, G.IsDipath s t P → G.IsDipath s t Q →
      pathParity P ≠ pathParity Q → AreOrderCompatible P Q →
      ∃ (F : ListSuperface G) (Qb Qe : List V),
        F.IsOdd ∧
        G.IsDipath s F.startVert Qb ∧ G.IsDipath F.endVert t Qe ∧
        (∀ x ∈ Qb, x ∈ P) ∧ (∀ x ∈ F.path₁, x ∈ P) ∧
        (∀ x ∈ F.path₂, x ∈ Q) ∧ (∀ x ∈ Qe, x ∈ P) ∧
        (∀ x ∈ Qb, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.startVert) ∧
        (∀ x ∈ Qe, x ∈ F.path₁ ∨ x ∈ F.path₂ → x = F.endVert) ∧
        (∀ x ∈ Qb, x ∈ Qe → x = F.startVert ∧ F.startVert = F.endVert) := by
  intro P
  induction hlen : P.length using Nat.strong_induction_on generalizing P s with
  | ind n ih =>
    intro Q hP hQ hpar hord
    classical
    have hP_cons : ∃ rest, P = s :: rest := by
      cases P with
      | nil => exact absurd rfl (isDipath_ne_nil hP)
      | cons a rest =>
        have has : a = s := Option.some.inj hP.2.1
        exact ⟨rest, by rw [has]⟩
    obtain ⟨rest, hP_eq⟩ := hP_cons
    cases rest with
    | nil =>
      have hst : s = t := Option.some.inj (by simpa [hP_eq] using hP.2.2.1)
      subst hst
      cases hQ_eq : Q with
      | nil => exact absurd hQ_eq (isDipath_ne_nil hQ)
      | cons b qrest =>
        have hbs : b = s := Option.some.inj (by simpa [hQ_eq] using hQ.2.1)
        subst b
        cases qrest with
        | nil => exact absurd (by simp [hP_eq, hQ_eq]) hpar
        | cons c qrest' =>
          have hnd := hQ.1
          rw [hQ_eq, List.nodup_cons] at hnd
          have hlast : s ∈ c :: qrest' := by
            have hl := hQ.2.2.1
            rw [hQ_eq] at hl
            exact List.mem_of_getLast? (by simpa using hl)
          exact absurd hlast hnd.1
    | cons b rest' =>
      have hPlen : P.length = (b :: rest').length + 1 := by rw [hP_eq]; simp
      have ht_mem : t ∈ b :: rest' := by
        have hl := hP.2.2.1
        rw [hP_eq] at hl
        exact List.mem_of_getLast? (by simpa using hl)
      have hex : ∃ k : ℕ, ∃ hk : k < (b :: rest').length, (b :: rest')[k] ∈ Q := by
        obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem ht_mem
        exact ⟨k, hk, hkt ▸ isDipath_end_mem hQ⟩
      let k := Nat.find hex
      have hk_spec : ∃ hk : k < (b :: rest').length, (b :: rest')[k] ∈ Q := Nat.find_spec hex
      obtain ⟨hk_lt, huQ⟩ := hk_spec
      set u := (b :: rest')[k]
      have hk_min : ∀ m < k, ∀ hm : m < (b :: rest').length, (b :: rest')[m] ∉ Q := by
        intro m hm hmlt hmem
        exact Nat.find_min hex hm ⟨hmlt, hmem⟩
      have huP : u ∈ P := by
        rw [hP_eq]
        exact List.mem_cons_of_mem s (List.getElem_mem hk_lt)
      obtain ⟨P₁, P₂, hP₁, hP₂, hP_cat, hP_disj, hP_mem, hP_par⟩ := isDipath_split_at hP huP
      obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ_cat, hQ_disj, hQ_mem, hQ_par⟩ := isDipath_split_at hQ huQ
      have hP_len_sum : P.length = P₁.length + P₂.tail.length := by
        rw [← hP_cat, List.length_append]
      have hQ_len_sum : Q.length = Q₁.length + Q₂.tail.length := by
        rw [← hQ_cat, List.length_append]
      have hP₁_idx : ∀ (i : Fin P₁.length), P[i.val]'(by omega) = P₁[i.val] := fun i ↦ by
        have h : P[i.val]? = P₁[i.val]? := by rw [← hP_cat, List.getElem?_append_left i.isLt]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem i.isLt] at h
        exact Option.some.inj h
      have hP₁_last_idx : P[P₁.length - 1]'(by
          have := isDipath_one_le_length hP₁; omega) = u := by
        have h1 := isDipath_one_le_length hP₁
        rw [hP₁_idx ⟨P₁.length - 1, by omega⟩]
        have hlast := hP₁.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        exact Option.some.inj hlast
      have hP_u_eq : P₁.length - 1 = k + 1 := by
        have h1 := isDipath_one_le_length hP₁
        have hidx_u : P[k + 1]'(by omega) = u := by
          have h : P[k + 1]? = (b :: rest')[k]? := by rw [hP_eq]; rfl
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk_lt] at h
          exact Option.some.inj h
        have hnd := List.nodup_iff_injective_getElem.mp hP.1
        have hfin : (⟨P₁.length - 1, by omega⟩ : Fin P.length) = ⟨k + 1, by omega⟩ :=
          hnd (hP₁_last_idx.trans hidx_u.symm)
        exact congrArg Fin.val hfin
      have hP₁_no_Q : ∀ x ∈ P₁, x ∈ Q → x = s ∨ x = u := by
        intro x hxP₁ hxQ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP₁
        by_cases hi0 : i = 0
        · subst hi0
          left
          have hhead := hP₁.2.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
          exact Option.some.inj hhead
        · by_cases hil : i = P₁.length - 1
          · right
            have hlast := hP₁.2.2.1
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
            subst hil
            exact Option.some.inj hlast
          · exfalso
            have hm_lt : i - 1 < k := by omega
            have hm_bd : i - 1 < (b :: rest').length := by omega
            have hget : P₁[i] = (b :: rest')[i - 1] := by
              have hPi := hP₁_idx ⟨i, hi⟩
              have hopt : P[i]? = (b :: rest')[i - 1]? := by
                have hi_succ : i = (i - 1) + 1 := by omega
                rw [hP_eq, hi_succ]
                rfl
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hm_bd] at hopt
              exact hPi.symm.trans (Option.some.inj hopt)
            exact hk_min (i - 1) hm_lt hm_bd (hget ▸ hxQ)
      have hQ₁_idx : ∀ (j : Fin Q₁.length), Q[j.val]'(by omega) = Q₁[j.val] := fun j ↦ by
        have h : Q[j.val]? = Q₁[j.val]? := by rw [← hQ_cat, List.getElem?_append_left j.isLt]
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem j.isLt] at h
        exact Option.some.inj h
      have hQ₁_last : Q[Q₁.length - 1]'(by
          have := isDipath_one_le_length hQ₁; omega) = u := by
        have h1 := isDipath_one_le_length hQ₁
        rw [hQ₁_idx ⟨Q₁.length - 1, by omega⟩]
        have hlast := hQ₁.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        exact Option.some.inj hlast
      have hP₂_idx : ∀ (i : Fin P₂.length), P[P₁.length - 1 + i.val]'(by
          have h1 := isDipath_one_le_length hP₁
          have h2 := isDipath_one_le_length hP₂
          have : P₂.tail.length = P₂.length - 1 := List.length_tail
          omega) = P₂[i.val] := by
        rintro ⟨iv, hiv⟩
        have h1 := isDipath_one_le_length hP₁
        have h2 := isDipath_one_le_length hP₂
        have hPt : P₂.tail.length = P₂.length - 1 := List.length_tail
        cases iv with
        | zero =>
          have hhead := hP₂.2.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hiv] at hhead
          simpa using hP₁_last_idx.trans (Option.some.inj hhead).symm
        | succ m =>
          have hopt : P[P₁.length - 1 + (m + 1)]? = P₂[m + 1]? := by
            have hidx : P₁.length - 1 + (m + 1) = P₁.length + m := by omega
            rw [hidx, ← hP_cat, List.getElem?_append_right (Nat.le_add_right P₁.length m),
              Nat.add_sub_cancel_left, List.getElem?_tail]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hiv] at hopt
          exact Option.some.inj hopt
      have hQ₂_idx : ∀ (j : Fin Q₂.length), Q[Q₁.length - 1 + j.val]'(by
          have h1 := isDipath_one_le_length hQ₁
          have h2 := isDipath_one_le_length hQ₂
          have : Q₂.tail.length = Q₂.length - 1 := List.length_tail
          omega) = Q₂[j.val] := by
        rintro ⟨jv, hjv⟩
        have h1 := isDipath_one_le_length hQ₁
        have h2 := isDipath_one_le_length hQ₂
        have hQt : Q₂.tail.length = Q₂.length - 1 := List.length_tail
        cases jv with
        | zero =>
          have hhead := hQ₂.2.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hjv] at hhead
          simpa using hQ₁_last.trans (Option.some.inj hhead).symm
        | succ m =>
          have hopt : Q[Q₁.length - 1 + (m + 1)]? = Q₂[m + 1]? := by
            have hidx : Q₁.length - 1 + (m + 1) = Q₁.length + m := by omega
            rw [hidx, ← hQ_cat, List.getElem?_append_right (Nat.le_add_right Q₁.length m),
              Nat.add_sub_cancel_left, List.getElem?_tail]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hjv] at hopt
          exact Option.some.inj hopt
      have hP₂Q₁_disj : ∀ x ∈ P₂, x ∈ Q₁ → x = u := by
        intro x hxP₂ hxQ₁
        by_contra hxu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP₂
        obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hxQ₁
        have h1P := isDipath_one_le_length hP₁
        have h1Q := isDipath_one_le_length hQ₁
        have hPt : P₂.tail.length = P₂.length - 1 := List.length_tail
        have hi_pos : 0 < i := by
          by_contra hi0
          have hi0' : i = 0 := by omega
          subst hi0'
          have hhead := hP₂.2.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
          exact hxu (Option.some.inj hhead)
        have hj_lt : j < Q₁.length - 1 := by
          by_contra hge
          have hjeq : j = Q₁.length - 1 := by omega
          subst hjeq
          have hlast := hQ₁.2.2.1
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj] at hlast
          exact hxu (hxj.symm.trans (Option.some.inj hlast))
        have hltP : (⟨P₁.length - 1, by omega⟩ : Fin P.length) <
            ⟨P₁.length - 1 + i, by omega⟩ := by
          rw [Fin.lt_def]; dsimp; omega
        have hltQ := hord ⟨P₁.length - 1, by omega⟩ ⟨P₁.length - 1 + i, by omega⟩
          ⟨Q₁.length - 1, by omega⟩ ⟨j, by omega⟩
          hltP (hP₁_last_idx.trans hQ₁_last.symm)
          ((hP₂_idx ⟨i, hi⟩).trans (hxj.symm.trans (hQ₁_idx ⟨j, hj⟩).symm))
        rw [Fin.lt_def] at hltQ
        dsimp at hltQ
        omega
      by_cases hpar1 : pathParity P₁ ≠ pathParity Q₁
      · let F : ListSuperface G :=
          { startVert := s
            endVert := u
            path₁ := P₁
            path₂ := Q₁
            isDipath₁ := hP₁
            isDipath₂ := hQ₁
            internallyDisjoint := fun x hx1 hx2 ↦
              hP₁_no_Q x hx1 ((hQ_mem x).mpr (Or.inl hx2)) }
        refine ⟨F, [s], P₂, hpar1, isDipath_singleton G s, hP₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_singleton] at hx
          rw [hx]; exact isDipath_start_mem hP
        · intro x hx; exact (hP_mem x).mpr (Or.inl hx)
        · intro x hx; exact (hQ_mem x).mpr (Or.inl hx)
        · intro x hx; exact (hP_mem x).mpr (Or.inr hx)
        · intro x hx _; simpa using hx
        · intro x hxP₂ hxF
          rcases hxF with hxP₁ | hxQ₁
          · exact hP_disj x hxP₁ hxP₂
          · exact hP₂Q₁_disj x hxP₂ hxQ₁
        · intro x hx1 hx2
          simp only [List.mem_singleton] at hx1
          rw [hx1] at hx2 ⊢
          exact ⟨rfl, hP_disj s (isDipath_start_mem hP₁) hx2⟩
      · push Not at hpar1
        have hpar2 : pathParity P₂ ≠ pathParity Q₂ := by
          intro heq
          exact hpar (by rw [hP_par, hQ_par, hpar1, heq])
        have hP₂_lt : P₂.length < n := by
          have h1 := isDipath_one_le_length hP₁
          have h2 := isDipath_one_le_length hP₂
          have : P₂.tail.length = P₂.length - 1 := List.length_tail
          omega
        have hord2 : AreOrderCompatible P₂ Q₂ := by
          intro i₁ i₂ j₁ j₂ hlt h1 h2
          have h1P := isDipath_one_le_length hP₁
          have h2P := isDipath_one_le_length hP₂
          have h1Q := isDipath_one_le_length hQ₁
          have h2Q := isDipath_one_le_length hQ₂
          have hPt : P₂.tail.length = P₂.length - 1 := List.length_tail
          have hQt : Q₂.tail.length = Q₂.length - 1 := List.length_tail
          rw [Fin.lt_def] at hlt ⊢
          have hlt' : (⟨P₁.length - 1 + i₁.val, by omega⟩ : Fin P.length) <
              ⟨P₁.length - 1 + i₂.val, by omega⟩ := by
            rw [Fin.lt_def]; dsimp; omega
          have hres := hord
            ⟨P₁.length - 1 + i₁.val, by omega⟩ ⟨P₁.length - 1 + i₂.val, by omega⟩
            ⟨Q₁.length - 1 + j₁.val, by omega⟩ ⟨Q₁.length - 1 + j₂.val, by omega⟩
            hlt'
            ((hP₂_idx i₁).trans (h1.trans (hQ₂_idx j₁).symm))
            ((hP₂_idx i₂).trans (h2.trans (hQ₂_idx j₂).symm))
          rw [Fin.lt_def] at hres
          dsimp at hres
          omega
        obtain ⟨F, Qb₂, Qe, hodd, hQb₂, hQe, hQb₂P₂, hF₁P₂, hF₂Q₂, hQeP₂,
          hQb₂F, hQeF, hQb₂Qe⟩ := ih P₂.length hP₂_lt rfl hP₂ hQ₂ hpar2 hord2
        have hP₁Qb₂_disj : ∀ x, x ∈ P₁ → x ∈ Qb₂ → x = u :=
          fun x hx1 hx2 ↦ hP_disj x hx1 (hQb₂P₂ x hx2)
        have hQb := isDipath_append_of_inter_eq hP₁ hQb₂ hP₁Qb₂_disj
        have hP₁Q₂_disj : ∀ x ∈ P₁, x ∈ Q₂ → x = u := by
          intro x hxP₁ hxQ₂
          rcases hP₁_no_Q x hxP₁ ((hQ_mem x).mpr (Or.inr hxQ₂)) with hxs | hxu
          · rw [hxs] at hxQ₂ ⊢
            exact hQ_disj s (isDipath_start_mem hQ₁) hxQ₂
          · exact hxu
        refine ⟨F, P₁ ++ Qb₂.tail, Qe, hodd, hQb.1, hQe, ?_, ?_, ?_, ?_, ?_, hQeF, ?_⟩
        · intro x hx
          simp only [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · exact (hP_mem x).mpr (Or.inl hx1)
          · exact (hP_mem x).mpr (Or.inr (hQb₂P₂ x (List.mem_of_mem_tail hx2)))
        · intro x hx; exact (hP_mem x).mpr (Or.inr (hF₁P₂ x hx))
        · intro x hx; exact (hQ_mem x).mpr (Or.inr (hF₂Q₂ x hx))
        · intro x hx; exact (hP_mem x).mpr (Or.inr (hQeP₂ x hx))
        · intro x hxQb hxF
          simp only [List.mem_append] at hxQb
          rcases hxQb with hxP₁ | hx2
          · have hxu : x = u := by
              rcases hxF with hxF1 | hxF2
              · exact hP_disj x hxP₁ (hF₁P₂ x hxF1)
              · exact hP₁Q₂_disj x hxP₁ (hF₂Q₂ x hxF2)
            rw [hxu] at hxF ⊢
            exact hQb₂F u (isDipath_start_mem hQb₂) hxF
          · exact hQb₂F x (List.mem_of_mem_tail hx2) hxF
        · intro x hxQb hxQe
          simp only [List.mem_append] at hxQb
          rcases hxQb with hxP₁ | hx2
          · have hxu : x = u := hP_disj x hxP₁ (hQeP₂ x hxQe)
            rw [hxu] at hxQe ⊢
            exact hQb₂Qe u (isDipath_start_mem hQb₂) hxQe
          · exact hQb₂Qe x (List.mem_of_mem_tail hx2) hxQe

end OrderCompatibleOLSF

/-! ### 3. Unconditional Case-2 refutation of `lem:3dpp_olsf` (`main.tex:1345-1362`) -/

section Counterexamples

/-- `k`-step BFS reachability set in `G - del` starting from `vis`. -/
@[expose] def reachableAfterDeleteStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (del : Fin n) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, vis => vis
  | k + 1, vis =>
    let nxt := Finset.univ.filter (fun v ↦ v ≠ del ∧ (v ∈ vis ∨ ∃ u ∈ vis, G.Adj u v))
    reachableAfterDeleteStep G del k nxt

/-- Decidable check whether `t` is reachable from `s` in `G - del` within `n` steps. -/
@[expose] def reachableAfterDelete {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (del : Fin n) (s t : Fin n) : Bool :=
  t ∈ reachableAfterDeleteStep G del n {s}

private lemma reachable_of_mem_step {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {del : Fin n} :
    ∀ (k : ℕ) (vis : Finset (Fin n)) {s : Fin n} (hs : s ≠ del),
      (∀ u ∈ vis, ∃ hu : u ≠ del, (G.induce {x | x ≠ del}).Reachable ⟨s, hs⟩ ⟨u, hu⟩) →
      ∀ v ∈ reachableAfterDeleteStep G del k vis,
        ∃ hv : v ≠ del, (G.induce {x | x ≠ del}).Reachable ⟨s, hs⟩ ⟨v, hv⟩
  | 0, vis, _, _, hvis, v, hv => hvis v hv
  | k + 1, vis, s, hs, hvis, v, hv => by
    apply reachable_of_mem_step k _ hs _ v hv
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with hmem | ⟨u, hu, hadj⟩
    · exact (hvis w hmem).2
    · obtain ⟨hu', hreach⟩ := hvis u hu
      exact hreach.trans (SimpleGraph.Adj.reachable hadj)

/-- Decidable certificate for 2-vertex-connectivity of a simple graph on `Fin n` (`n ≥ 2`). -/
@[expose] def isTwoConnectedCheck {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Bool :=
  (List.finRange n).all (fun del ↦
    (List.finRange n).all (fun s ↦
      if s = del then true
      else (List.finRange n).all (fun t ↦
        if t = del then true else reachableAfterDelete G del s t)))

/-- Soundness of `isTwoConnectedCheck`: every single-vertex deletion is connected. -/
theorem twoConnected_of_check {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hc : isTwoConnectedCheck G = true) :
    ∀ del : Fin n, (G.induce {x : Fin n | x ≠ del}).Connected := by
  simp only [isTwoConnectedCheck, List.all_eq_true, List.mem_finRange, true_implies] at hc
  intro del
  have hne : Nonempty {x : Fin n | x ≠ del} := by
    by_cases h0 : del.val = 0
    · refine ⟨⟨⟨1, by omega⟩, fun h ↦ ?_⟩⟩
      have hv : (1 : ℕ) = del.val := congrArg Fin.val h
      omega
    · refine ⟨⟨⟨0, by omega⟩, fun h ↦ ?_⟩⟩
      have hv : (0 : ℕ) = del.val := congrArg Fin.val h
      omega
  refine SimpleGraph.Connected.mk ?_
  rintro ⟨s, hs⟩ ⟨t, ht⟩
  have h1 := hc del s
  simp only [eq_false hs, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h1
  have h2 := h1 t
  simp only [eq_false ht, ↓reduceIte, reachableAfterDelete, decide_eq_true_eq] at h2
  have hinit : ∀ u ∈ ({s} : Finset (Fin n)),
      ∃ hu : u ≠ del, (G.induce {x | x ≠ del}).Reachable ⟨s, hs⟩ ⟨u, hu⟩ := by
    intro u hu
    simp only [Finset.mem_singleton] at hu
    subst hu
    exact ⟨hs, SimpleGraph.Reachable.refl _⟩
  exact (reachable_of_mem_step n {s} hs hinit t h2).2

/-! #### Counterexample 1 (Case 2: `P₂` and `P'₂` have opposite parities) -/

/-- The 9-vertex simple 2-connected plane digraph refuting `lem:3dpp_olsf` (`main.tex:1345-1362`)
in Case 2 (`P₂` vs `P'₂`). Vertices are `0=v₁, 1=v₂, 2=v₃, 3=v₄, 4=a, 5=b₁, 6=b₂, 7=x, 8=y`. -/
@[expose] def counterexampleCase2 : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
    (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 2 ∧ v = 0)

instance : DecidableRel counterexampleCase2.Adj := by
  intro u v; dsimp [counterexampleCase2]; infer_instance

instance : DecidableRel (underlyingGraph counterexampleCase2).Adj := by
  exact fun _ _ ↦ decidable_of_iff _ underlyingGraph_adj.symm

private def c2X : Fin 10 → ℤ := ![0, -12, 12, 0, 0, -4, 4, 0, 3, 0]
private def c2Y : Fin 10 → ℤ := ![10, -8, -8, -2, 0, -4, -4, -6, 2, 20]

/-- `counterexampleCase2` is loopless and has no antiparallel arcs. -/
theorem counterexampleCase2_simple :
    (∀ u, ¬ counterexampleCase2.Adj u u) ∧
    (∀ u v, counterexampleCase2.Adj u v → ¬ counterexampleCase2.Adj v u) := by
  decide

/-- The underlying undirected graph of `counterexampleCase2` is 2-vertex-connected. -/
theorem counterexampleCase2_twoConnected :
    ∀ del : Fin 9, ((underlyingGraph counterexampleCase2).induce {x | x ≠ del}).Connected :=
  twoConnected_of_check (by omega) (by decide)

/-- The terminals `(v₁, v₂, v₃) = (0, 1, 2)` lie on a common face of a straight-line planar
embedding of `counterexampleCase2`. -/
theorem counterexampleCase2_commonFace :
    TerminalsOnCommonFace (underlyingGraph counterexampleCase2) 0 1 2 :=
  terminalsOnCommonFace_of_intStraightDrawingValid (px := c2X) (py := c2Y) (by decide)

private lemma c2_adj_cases {u v : Fin 9} (h : counterexampleCase2.Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
    (u = 2 ∧ v = 8) ∨ (u = 8 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 2 ∧ v = 0) := h

private lemma c2_path_0_1 {P : List (Fin 9)} (hP : counterexampleCase2.IsDipath 0 1 P) :
    P = [0, 1] := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have ha : a = 0 := Option.some.inj hP.2.1
  subst ha
  rcases rest with _ | ⟨b, rest'⟩
  · have : (0 : Fin 9) = 1 := Option.some.inj hP.2.2.1
    exact absurd this (by decide)
  have hab := (List.isChain_cons_cons.mp hP.2.2.2).1
  have hb : b = 1 := by rcases c2_adj_cases hab with ⟨_, rfl⟩ | h <;> simp_all
  subst hb
  rcases rest' with _ | ⟨c, rest''⟩
  · rfl
  · exfalso
    have hnd := List.nodup_cons.mp (List.nodup_cons.mp hP.1).2
    have h1_mem : (1 : Fin 9) ∈ c :: rest'' := by
      have hl := hP.2.2.1
      exact List.mem_of_getLast? (by simpa using hl)
    exact hnd.1 h1_mem

private lemma c2_path_1_2 {P : List (Fin 9)} (hP : counterexampleCase2.IsDipath 1 2 P)
    (hno3 : (3 : Fin 9) ∉ P) : P = [1, 4, 2] ∨ P = [1, 5, 6, 2] := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have ha : a = 1 := Option.some.inj hP.2.1
  subst ha
  rcases rest with _ | ⟨b, rest'⟩
  · exact absurd (Option.some.inj hP.2.2.1) (by decide)
  have hch1 := List.isChain_cons_cons.mp hP.2.2.2
  have hb_cases : b = 4 ∨ b = 5 := by
    rcases c2_adj_cases hch1.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp_all
  rcases hb_cases with rfl | rfl
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (4 : Fin 9) = 2) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc_cases : c = 2 ∨ c = 3 := by
      rcases c2_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hc_cases with rfl | rfl
    · rcases rest'' with _ | ⟨d, rest'''⟩
      · exact Or.inl rfl
      · exfalso
        have hnd := List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hP.1).2).2
        exact hnd.1 (List.mem_of_getLast? (by simpa using hP.2.2.1))
    · exact absurd (by simp) hno3
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (5 : Fin 9) = 2) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc_cases : c = 6 ∨ c = 3 := by
      rcases c2_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hc_cases with rfl | rfl
    · rcases rest'' with _ | ⟨d, rest'''⟩
      · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (6 : Fin 9) = 2) (by decide)
      have hch3 := List.isChain_cons_cons.mp hch2.2
      have hd : d = 2 := by
        rcases c2_adj_cases hch3.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp_all
      subst hd
      rcases rest''' with _ | ⟨e, rest''''⟩
      · exact Or.inr rfl
      · exfalso
        have hnd := List.nodup_cons.mp
          (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hP.1).2).2).2
        exact hnd.1 (List.mem_of_getLast? (by simpa using hP.2.2.1))
    · exact absurd (by simp) hno3

private lemma c2_path_2_3 {P : List (Fin 9)} (hP : counterexampleCase2.IsDipath 2 3 P)
    (hno0 : (0 : Fin 9) ∉ P) : P = [2, 8, 4, 3] ∨ P = [2, 7, 5, 3] := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have ha : a = 2 := Option.some.inj hP.2.1
  subst ha
  rcases rest with _ | ⟨b, rest'⟩
  · exact absurd (Option.some.inj hP.2.2.1) (by decide)
  have hch1 := List.isChain_cons_cons.mp hP.2.2.2
  have hb_cases : b = 8 ∨ b = 7 ∨ b = 0 := by
    rcases c2_adj_cases hch1.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp_all
  rcases hb_cases with rfl | rfl | rfl
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (8 : Fin 9) = 3) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc : c = 4 := by
      rcases c2_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    subst hc
    rcases rest'' with _ | ⟨d, rest'''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (4 : Fin 9) = 3) (by decide)
    have hch3 := List.isChain_cons_cons.mp hch2.2
    have hd_cases : d = 2 ∨ d = 3 := by
      rcases c2_adj_cases hch3.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hd_cases with rfl | rfl
    · exact absurd (by simp : (2 : Fin 9) ∈ (8 :: 4 :: 2 :: rest'''))
        (List.nodup_cons.mp hP.1).1
    · rcases rest''' with _ | ⟨e, rest''''⟩
      · exact Or.inl rfl
      · exfalso
        have hch4 := List.isChain_cons_cons.mp hch3.2
        rcases c2_adj_cases hch4.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp_all
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (7 : Fin 9) = 3) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc : c = 5 := by
      rcases c2_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    subst hc
    rcases rest'' with _ | ⟨d, rest'''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (5 : Fin 9) = 3) (by decide)
    have hch3 := List.isChain_cons_cons.mp hch2.2
    have hd_cases : d = 6 ∨ d = 3 := by
      rcases c2_adj_cases hch3.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hd_cases with rfl | rfl
    · rcases rest''' with _ | ⟨e, rest''''⟩
      · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (6 : Fin 9) = 3) (by decide)
      have hch4 := List.isChain_cons_cons.mp hch3.2
      have he : e = 2 := by
        rcases c2_adj_cases hch4.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp_all
      subst he
      exact absurd (by simp : (2 : Fin 9) ∈ (7 :: 5 :: 6 :: 2 :: rest''''))
        (List.nodup_cons.mp hP.1).1
    · rcases rest''' with _ | ⟨e, rest''''⟩
      · exact Or.inr rfl
      · exfalso
        have hch4 := List.isChain_cons_cons.mp hch3.2
        rcases c2_adj_cases hch4.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp_all
  · exact absurd (by simp) hno0

/-- Exact classification of all `3-DPTP` solutions of `counterexampleCase2` for `(0, 1, 2, 3)`. -/
theorem counterexampleCase2_threeDPTP_iff {p : ZMod 2} {P₁ P₂ P₃ : List (Fin 9)} :
    IsThreeDPTP counterexampleCase2 0 1 2 3 p P₁ P₂ P₃ ↔
      (P₁ = [0, 1] ∧ P₂ = [1, 4, 2] ∧ P₃ = [2, 7, 5, 3] ∧ p = 0) ∨
      (P₁ = [0, 1] ∧ P₂ = [1, 5, 6, 2] ∧ P₃ = [2, 8, 4, 3] ∧ p = 1) := by
  constructor
  · rintro ⟨h1, h2, h3, h12, h23, h13, hpar⟩
    have hP1 := c2_path_0_1 h1
    have hno3 : (3 : Fin 9) ∉ P₂ := fun h32 ↦ by
      have := h23 3 h32 (isDipath_end_mem h3)
      exact absurd this (by decide)
    have hno0 : (0 : Fin 9) ∉ P₃ := fun h03 ↦ h13 0 (isDipath_start_mem h1) h03
    have hP2 := c2_path_1_2 h2 hno3
    have hP3 := c2_path_2_3 h3 hno0
    subst hP1
    rcases hP2 with rfl | rfl <;> rcases hP3 with rfl | rfl
    · exfalso
      have := h23 4 (by simp) (by simp)
      exact absurd this (by decide)
    · left
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [← hpar]; decide
    · right
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [← hpar]; decide
    · exfalso
      have := h23 5 (by simp) (by simp)
      exact absurd this (by decide)
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
      · intro x hx1 hx2; fin_cases x <;> simp_all
      · intro x hx2 hx3; fin_cases x <;> simp_all
      · intro x hx1 hx3; fin_cases x <;> simp_all
    · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
      · intro x hx1 hx2; fin_cases x <;> simp_all
      · intro x hx2 hx3; fin_cases x <;> simp_all
      · intro x hx1 hx3; fin_cases x <;> simp_all

/-- **Case-2 Refutation of `lem:3dpp_olsf` (`main.tex:1345-1362`, Case 2: `P₂` vs `P'₂`)**:
`counterexampleCase2` is a loopless, antiparallel-free, 2-connected planar digraph with
`v₁, v₂, v₃` on a common face (`TerminalsOnCommonFace`) possessing opposite-parity `3-DPTP`
solutions whose parities differ ONLY on `P₂` vs `P'₂`, yet NO single-slot OLSF switch exists on
ANY slot `0, 1, 2` (even without requiring simplicity of `F`). -/
theorem refute_lem_3dpp_olsf_case2 :
    (∀ u, ¬ counterexampleCase2.Adj u u) ∧
    (∀ u v, counterexampleCase2.Adj u v → ¬ counterexampleCase2.Adj v u) ∧
    (∀ del : Fin 9, ((underlyingGraph counterexampleCase2).induce {x | x ≠ del}).Connected) ∧
    TerminalsOnCommonFace (underlyingGraph counterexampleCase2) 0 1 2 ∧
    HasThreeDPTP counterexampleCase2 0 1 2 3 0 ∧
    HasThreeDPTP counterexampleCase2 0 1 2 3 1 ∧
    ∀ slot : Fin 3, ¬ HasOLSFSwitch counterexampleCase2 0 1 2 3 slot := by
  refine ⟨counterexampleCase2_simple.1, counterexampleCase2_simple.2,
    counterexampleCase2_twoConnected, counterexampleCase2_commonFace, ?_, ?_, ?_⟩
  · exact ⟨[0, 1], [1, 4, 2], [2, 7, 5, 3],
      counterexampleCase2_threeDPTP_iff.mpr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨[0, 1], [1, 5, 6, 2], [2, 8, 4, 3],
      counterexampleCase2_threeDPTP_iff.mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · intro slot hsw
    have hsame := exists_same_others_of_olsfSwitch hsw
    fin_cases slot
    · rcases hsame with ⟨P₁, P₁', Q₂, Q₃, h1, h2, hne⟩
      rw [counterexampleCase2_threeDPTP_iff] at h1 h2
      rcases h1 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
        rcases h2 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> exact hne rfl
    · rcases hsame with ⟨Q₁, P₂, P₂', Q₃, h1, h2, hne⟩
      rw [counterexampleCase2_threeDPTP_iff] at h1 h2
      rcases h1 with ⟨_, rfl, hq1, _⟩ | ⟨_, rfl, hq1, _⟩ <;>
        rcases h2 with ⟨_, rfl, hq2, _⟩ | ⟨_, rfl, hq2, _⟩
      · exact hne rfl
      · exact absurd (hq1.symm.trans hq2) (by decide)
      · exact absurd (hq1.symm.trans hq2) (by decide)
      · exact hne rfl
    · rcases hsame with ⟨Q₁, Q₂, P₃, P₃', h1, h2, hne⟩
      rw [counterexampleCase2_threeDPTP_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        rcases h2 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact hne (by decide)

/-! #### Counterexample 2 (Case 3: `P₃` and `P'₃` have opposite parities) -/

/-- The 9-vertex simple 2-connected plane digraph refuting `lem:3dpp_olsf` (`main.tex:1345-1362`)
in Case 3 (`P₃` vs `P'₃`). Vertices are `0=v₁, 1=v₂, 2=v₃, 3=v₄, 4=a, 5=b, 6=x, 7=y₁, 8=y₂`. -/
@[expose] def counterexampleCase3 : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 2 ∧ v = 0)

instance : DecidableRel counterexampleCase3.Adj := by
  intro u v; dsimp [counterexampleCase3]; infer_instance

instance : DecidableRel (underlyingGraph counterexampleCase3).Adj := by
  exact fun _ _ ↦ decidable_of_iff _ underlyingGraph_adj.symm

private def c3X : Fin 10 → ℤ := ![0, -12, 12, 0, 0, 0, 4, 5, 2, 0]
private def c3Y : Fin 10 → ℤ := ![10, -8, -8, -2, 0, -4, -6, 0, 3, 20]

/-- `counterexampleCase3` is loopless and has no antiparallel arcs. -/
theorem counterexampleCase3_simple :
    (∀ u, ¬ counterexampleCase3.Adj u u) ∧
    (∀ u v, counterexampleCase3.Adj u v → ¬ counterexampleCase3.Adj v u) := by
  decide

/-- The underlying undirected graph of `counterexampleCase3` is 2-vertex-connected. -/
theorem counterexampleCase3_twoConnected :
    ∀ del : Fin 9, ((underlyingGraph counterexampleCase3).induce {x | x ≠ del}).Connected :=
  twoConnected_of_check (by omega) (by decide)

/-- The terminals `(v₁, v₂, v₃) = (0, 1, 2)` lie on a common face of a straight-line planar
embedding of `counterexampleCase3`. -/
theorem counterexampleCase3_commonFace :
    TerminalsOnCommonFace (underlyingGraph counterexampleCase3) 0 1 2 :=
  terminalsOnCommonFace_of_intStraightDrawingValid (px := c3X) (py := c3Y) (by decide)

private lemma c3_adj_cases {u v : Fin 9} (h : counterexampleCase3.Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 2 ∧ v = 7) ∨ (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
    (u = 2 ∧ v = 0) := h

private lemma c3_path_0_1 {P : List (Fin 9)} (hP : counterexampleCase3.IsDipath 0 1 P) :
    P = [0, 1] := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have ha : a = 0 := Option.some.inj hP.2.1
  subst ha
  rcases rest with _ | ⟨b, rest'⟩
  · exact absurd (Option.some.inj hP.2.2.1) (by decide)
  have hab := (List.isChain_cons_cons.mp hP.2.2.2).1
  have hb : b = 1 := by rcases c3_adj_cases hab with ⟨_, rfl⟩ | h <;> simp_all
  subst hb
  rcases rest' with _ | ⟨c, rest''⟩
  · rfl
  · exfalso
    have hnd := List.nodup_cons.mp (List.nodup_cons.mp hP.1).2
    exact hnd.1 (List.mem_of_getLast? (by simpa using hP.2.2.1))

private lemma c3_path_1_2 {P : List (Fin 9)} (hP : counterexampleCase3.IsDipath 1 2 P)
    (hno3 : (3 : Fin 9) ∉ P) : P = [1, 4, 2] ∨ P = [1, 5, 2] := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have ha : a = 1 := Option.some.inj hP.2.1
  subst ha
  rcases rest with _ | ⟨b, rest'⟩
  · exact absurd (Option.some.inj hP.2.2.1) (by decide)
  have hch1 := List.isChain_cons_cons.mp hP.2.2.2
  have hb_cases : b = 4 ∨ b = 5 := by
    rcases c3_adj_cases hch1.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp_all
  rcases hb_cases with rfl | rfl
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (4 : Fin 9) = 2) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc_cases : c = 2 ∨ c = 3 := by
      rcases c3_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hc_cases with rfl | rfl
    · rcases rest'' with _ | ⟨d, rest'''⟩
      · exact Or.inl rfl
      · exfalso
        have hnd := List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hP.1).2).2
        exact hnd.1 (List.mem_of_getLast? (by simpa using hP.2.2.1))
    · exact absurd (by simp) hno3
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (5 : Fin 9) = 2) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc_cases : c = 2 ∨ c = 3 := by
      rcases c3_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hc_cases with rfl | rfl
    · rcases rest'' with _ | ⟨d, rest'''⟩
      · exact Or.inr rfl
      · exfalso
        have hnd := List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hP.1).2).2
        exact hnd.1 (List.mem_of_getLast? (by simpa using hP.2.2.1))
    · exact absurd (by simp) hno3

private lemma c3_path_2_3 {P : List (Fin 9)} (hP : counterexampleCase3.IsDipath 2 3 P)
    (hno0 : (0 : Fin 9) ∉ P) : P = [2, 6, 5, 3] ∨ P = [2, 7, 8, 4, 3] := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl (isDipath_ne_nil hP)
  have ha : a = 2 := Option.some.inj hP.2.1
  subst ha
  rcases rest with _ | ⟨b, rest'⟩
  · exact absurd (Option.some.inj hP.2.2.1) (by decide)
  have hch1 := List.isChain_cons_cons.mp hP.2.2.2
  have hb_cases : b = 7 ∨ b = 6 ∨ b = 0 := by
    rcases c3_adj_cases hch1.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp_all
  rcases hb_cases with rfl | rfl | rfl
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (7 : Fin 9) = 3) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc : c = 8 := by
      rcases c3_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    subst hc
    rcases rest'' with _ | ⟨d, rest'''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (8 : Fin 9) = 3) (by decide)
    have hch3 := List.isChain_cons_cons.mp hch2.2
    have hd : d = 4 := by
      rcases c3_adj_cases hch3.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    subst hd
    rcases rest''' with _ | ⟨e, rest''''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (4 : Fin 9) = 3) (by decide)
    have hch4 := List.isChain_cons_cons.mp hch3.2
    have he_cases : e = 2 ∨ e = 3 := by
      rcases c3_adj_cases hch4.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases he_cases with rfl | rfl
    · exact absurd (by simp : (2 : Fin 9) ∈ (7 :: 8 :: 4 :: 2 :: rest''''))
        (List.nodup_cons.mp hP.1).1
    · rcases rest'''' with _ | ⟨f, _⟩
      · exact Or.inr rfl
      · exfalso
        have hch5 := List.isChain_cons_cons.mp hch4.2
        rcases c3_adj_cases hch5.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp_all
  · rcases rest' with _ | ⟨c, rest''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (6 : Fin 9) = 3) (by decide)
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have hc : c = 5 := by
      rcases c3_adj_cases hch2.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    subst hc
    rcases rest'' with _ | ⟨d, rest'''⟩
    · exact absurd (Option.some.inj (by simpa using hP.2.2.1) : (5 : Fin 9) = 3) (by decide)
    have hch3 := List.isChain_cons_cons.mp hch2.2
    have hd_cases : d = 2 ∨ d = 3 := by
      rcases c3_adj_cases hch3.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        simp_all
    rcases hd_cases with rfl | rfl
    · exact absurd (by simp : (2 : Fin 9) ∈ (6 :: 5 :: 2 :: rest'''))
        (List.nodup_cons.mp hP.1).1
    · rcases rest''' with _ | ⟨e, _⟩
      · exact Or.inl rfl
      · exfalso
        have hch4 := List.isChain_cons_cons.mp hch3.2
        rcases c3_adj_cases hch4.1 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp_all
  · exact absurd (by simp) hno0

/-- Exact classification of all `3-DPTP` solutions of `counterexampleCase3` for `(0, 1, 2, 3)`. -/
theorem counterexampleCase3_threeDPTP_iff {p : ZMod 2} {P₁ P₂ P₃ : List (Fin 9)} :
    IsThreeDPTP counterexampleCase3 0 1 2 3 p P₁ P₂ P₃ ↔
      (P₁ = [0, 1] ∧ P₂ = [1, 4, 2] ∧ P₃ = [2, 6, 5, 3] ∧ p = 0) ∨
      (P₁ = [0, 1] ∧ P₂ = [1, 5, 2] ∧ P₃ = [2, 7, 8, 4, 3] ∧ p = 1) := by
  constructor
  · rintro ⟨h1, h2, h3, h12, h23, h13, hpar⟩
    have hP1 := c3_path_0_1 h1
    have hno3 : (3 : Fin 9) ∉ P₂ := fun h32 ↦ by
      have := h23 3 h32 (isDipath_end_mem h3)
      exact absurd this (by decide)
    have hno0 : (0 : Fin 9) ∉ P₃ := fun h03 ↦ h13 0 (isDipath_start_mem h1) h03
    have hP2 := c3_path_1_2 h2 hno3
    have hP3 := c3_path_2_3 h3 hno0
    subst hP1
    rcases hP2 with rfl | rfl <;> rcases hP3 with rfl | rfl
    · left
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [← hpar]; decide
    · exfalso
      have := h23 4 (by simp) (by simp)
      exact absurd this (by decide)
    · exfalso
      have := h23 5 (by simp) (by simp)
      exact absurd this (by decide)
    · right
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [← hpar]; decide
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
      · intro x hx1 hx2; fin_cases x <;> simp_all
      · intro x hx2 hx3; fin_cases x <;> simp_all
      · intro x hx1 hx3; fin_cases x <;> simp_all
    · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
      · intro x hx1 hx2; fin_cases x <;> simp_all
      · intro x hx2 hx3; fin_cases x <;> simp_all
      · intro x hx1 hx3; fin_cases x <;> simp_all

/-- **Case-2 Refutation of `lem:3dpp_olsf` (`main.tex:1345-1362`, Case 3: `P₃` vs `P'₃`)**:
`counterexampleCase3` satisfies all standing hypotheses of `lem:3dpp_olsf` and has opposite-parity
`3-DPTP` solutions differing in parity ONLY on `P₃` vs `P'₃`, yet NO single-slot OLSF switch
exists on ANY slot `0, 1, 2`. -/
theorem refute_lem_3dpp_olsf_case3 :
    (∀ u, ¬ counterexampleCase3.Adj u u) ∧
    (∀ u v, counterexampleCase3.Adj u v → ¬ counterexampleCase3.Adj v u) ∧
    (∀ del : Fin 9, ((underlyingGraph counterexampleCase3).induce {x | x ≠ del}).Connected) ∧
    TerminalsOnCommonFace (underlyingGraph counterexampleCase3) 0 1 2 ∧
    HasThreeDPTP counterexampleCase3 0 1 2 3 0 ∧
    HasThreeDPTP counterexampleCase3 0 1 2 3 1 ∧
    ∀ slot : Fin 3, ¬ HasOLSFSwitch counterexampleCase3 0 1 2 3 slot := by
  refine ⟨counterexampleCase3_simple.1, counterexampleCase3_simple.2,
    counterexampleCase3_twoConnected, counterexampleCase3_commonFace, ?_, ?_, ?_⟩
  · exact ⟨[0, 1], [1, 4, 2], [2, 6, 5, 3],
      counterexampleCase3_threeDPTP_iff.mpr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨[0, 1], [1, 5, 2], [2, 7, 8, 4, 3],
      counterexampleCase3_threeDPTP_iff.mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · intro slot hsw
    have hsame := exists_same_others_of_olsfSwitch hsw
    fin_cases slot
    · rcases hsame with ⟨P₁, P₁', Q₂, Q₃, h1, h2, hne⟩
      rw [counterexampleCase3_threeDPTP_iff] at h1 h2
      rcases h1 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;>
        rcases h2 with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> exact hne rfl
    · rcases hsame with ⟨Q₁, P₂, P₂', Q₃, h1, h2, hne⟩
      rw [counterexampleCase3_threeDPTP_iff] at h1 h2
      rcases h1 with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;>
        rcases h2 with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> exact hne (by decide)
    · rcases hsame with ⟨Q₁, Q₂, P₃, P₃', h1, h2, hne⟩
      rw [counterexampleCase3_threeDPTP_iff] at h1 h2
      rcases h1 with ⟨_, hq1, rfl, _⟩ | ⟨_, hq1, rfl, _⟩ <;>
        rcases h2 with ⟨_, hq2, rfl, _⟩ | ⟨_, hq2, rfl, _⟩
      · exact hne rfl
      · exact absurd (hq1.symm.trans hq2) (by decide)
      · exact absurd (hq1.symm.trans hq2) (by decide)
      · exact hne rfl

/-! ### 4. Joint non-vacuity witness for `lem:3dpp_olsf` hypotheses and `HasOLSFSwitch` -/

/-- A 5-vertex loopless, antiparallel-free, 2-connected planar digraph where `(0, 1, 2)` lie on a
common face AND an OLSF switch DOES exist on slot `1`. -/
@[expose] def olsfPositiveWitness : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
    (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

instance : DecidableRel olsfPositiveWitness.Adj := by
  intro u v; dsimp [olsfPositiveWitness]; infer_instance

instance : DecidableRel (underlyingGraph olsfPositiveWitness).Adj := by
  exact fun _ _ ↦ decidable_of_iff _ underlyingGraph_adj.symm

private def posX : Fin 6 → ℤ := ![0, -12, 12, 0, 0, 0]
private def posY : Fin 6 → ℤ := ![10, -8, -8, -2, -5, 20]

/-- Joint non-vacuity witness for all standing hypotheses of `lem:3dpp_olsf` together with a
genuine positive `HasOLSFSwitch` on slot `1`. -/
theorem olsfPositiveWitness_valid :
    (∀ u, ¬ olsfPositiveWitness.Adj u u) ∧
    (∀ u v, olsfPositiveWitness.Adj u v → ¬ olsfPositiveWitness.Adj v u) ∧
    (∀ del : Fin 5, ((underlyingGraph olsfPositiveWitness).induce {x | x ≠ del}).Connected) ∧
    TerminalsOnCommonFace (underlyingGraph olsfPositiveWitness) 0 1 2 ∧
    HasOLSFSwitch olsfPositiveWitness 0 1 2 3 1 := by
  refine ⟨by decide, by decide, twoConnected_of_check (by omega) (by decide),
    terminalsOnCommonFace_of_intStraightDrawingValid (px := posX) (py := posY) (by decide), ?_⟩
  let F : ListSuperface olsfPositiveWitness :=
    { startVert := 1
      endVert := 2
      path₁ := [1, 2]
      path₂ := [1, 4, 2]
      isDipath₁ := by decide
      isDipath₂ := by decide
      internallyDisjoint := by intro x hx1 hx2; fin_cases x <;> simp_all }
  refine ⟨F, [0, 1], [1], [2], [2, 3], show pathParity [1, 2] ≠ pathParity [1, 4, 2] by decide,
    by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx _; simpa using hx
  · intro x hx _; simpa using hx
  · intro x hx1 hx2; fin_cases x <;> simp_all
  · intro x hx1 hx2; fin_cases x <;> simp_all [F]
  · intro x hx1 hx2; fin_cases x <;> simp_all [F]
  · intro x hx1 hx2; fin_cases x <;> simp_all

end Counterexamples

end Papers.arxiv_2407_00237
