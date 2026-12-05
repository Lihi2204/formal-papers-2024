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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.Trees
public import Papers.arxiv_2404_10996.AuxTrees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Host Graph Family $H^{(2)}_s$ and Exclusion of $S_8(0,0,0,1)$ and $T_8^*$

This module formalizes the $15$-vertex double-$5$-cycle gadget $A$ (`hostA`), the second infinite
host graph family $H^{(2)}_s$ (`hostH2`), its structural properties and symmetry automorphisms, and
the exclusion of $S_8(0,0,0,1)$ (`treeS8_0001`) and $T_8^*$ (`treeT8Star0`) as induced subgraphs of
$H^{(2)}_s$ for Egawa and Furuya, *Forbidden subgraphs generating a finite set of graphs with
minimum degree three and large girth* (`arXiv:2404.10996`), on `SimpleGraph` carriers under
standard Lean axioms:

- **Gadget $A$ (`hostA`) and host graph family $H^{(2)}_s$ (`hostH2`)**: `s` vertex-disjoint copies
  of the $15$-vertex gadget $A$ joined to a single apex vertex `.inr ()`, together with vertex
  cardinalities, connectedness, $\{C_3, C_4\}$-freeness, minimum degree at least $3$, membership in
  $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$, and gadget-permutation, $u$/$v$-swap, and per-gadget
  dihedral automorphisms.
- **Exclusion of $S_8(0,0,0,1)$ and $T_8^*$ (`lem_nec_H2_1`)**: proof that every induced copy of
  $T_8$ (`treeTn 8`) in $H^{(2)}_s$ normalizes by symmetry so its unique degree-$3$ vertex $u_3$
  maps either into a cycle vertex $u^{(i_0)}_1$, a bridge vertex $w^{(i_1)}_1$, or the apex $z$,
  and in all three cases admits no induced extension in $H^{(2)}_s$ to $S_8(0,0,0,1)$ or $T_8^*$.

## Main declarations

- `HostAVert`, `hostA`, `card_hostAVert`, `HostH2Vert`, `hostH2`, `card_hostH2Vert`.
- `connected_hostH2`, `isC3C4Free_hostH2`, `three_le_minDegree_hostH2`,
  `isInG3Tilde_hostH2_of_not_isIndContained`.
- `hostH2PermIso`, `hostH2SwapUVIso`, `hostH2DihedralIso`.
- `not_isIndContained_treeS8_0001_hostH2`, `not_isIndContained_treeT8Star0_hostH2`,
  `lem_nec_H2_1`.

## Source correspondence

- Section 2: construction of $A$ and $H^{(2)}_s$, and
  Lemma 2.3 proving $\{S_8(0,0,0,1), T_8^*\}$-freeness of $H^{(2)}_s$.
- Section 2 (`main.tex` lines 3404–3419): membership of $H^{(2)}_s$ in the connected
  $\{C_3, C_4\}$-free minimum-degree-three class.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. The Gadget $A$, the Host Graph Family $H^{(2)}_s$, and Symmetries -/

section HostH2

/-- Vertex carrier `ZMod 5 ⊕ ZMod 5 ⊕ ZMod 5` of the $15$-vertex gadget $A$: five vertices `u_j`
(`.inl j`), five vertices `v_j` (`.inr (.inl j)`), and five vertices `w_j` (`.inr (.inr j)`). -/
abbrev HostAVert : Type := ZMod 5 ⊕ ZMod 5 ⊕ ZMod 5

/-- The $15$-vertex gadget graph $A$ consisting of two disjoint $5$-cycles on `u_j` and `v_j`
together with five bridging vertices `w_j` adjacent to `u_j` and `v_j`. -/
@[expose] def hostA : SimpleGraph HostAVert where
  Adj
    | .inl j, .inl j' => j' = j + 1 ∨ j = j' + 1
    | .inr (.inl j), .inr (.inl j') => j' = j + 1 ∨ j = j' + 1
    | .inl j, .inr (.inr j') | .inr (.inr j'), .inl j => j = j'
    | .inr (.inl j), .inr (.inr j') | .inr (.inr j'), .inr (.inl j) => j = j'
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ | .inr (.inr _), .inr (.inr _) => False
  symm.symm
    | .inl _, .inl _ | .inr (.inl _), .inr (.inl _) => Or.symm
    | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => id
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => id
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ | .inr (.inr _), .inr (.inr _) => id
  loopless.irrefl
    | .inl j | .inr (.inl j) => fun hj ↦ by revert j hj; decide
    | .inr (.inr _) => id

/-- Unapplied adjacency specification of `hostA`. -/
theorem hostA_def :
    hostA.Adj = fun x y ↦ match x, y with
      | .inl j, .inl j' => j' = j + 1 ∨ j = j' + 1
      | .inr (.inl j), .inr (.inl j') => j' = j + 1 ∨ j = j' + 1
      | .inl j, .inr (.inr j') | .inr (.inr j'), .inl j => j = j'
      | .inr (.inl j), .inr (.inr j') | .inr (.inr j'), .inr (.inl j) => j = j'
      | .inl _, .inr (.inl _) | .inr (.inl _), .inl _
      | .inr (.inr _), .inr (.inr _) => False := rfl

/-- Adjacency between `u`-cycle vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_u_u {j j' : ZMod 5} :
    hostA.Adj (.inl j) (.inl j') ↔ j' = j + 1 ∨ j = j' + 1 := Iff.rfl

/-- Adjacency between `v`-cycle vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_v_v {j j' : ZMod 5} :
    hostA.Adj (.inr (.inl j)) (.inr (.inl j')) ↔ j' = j + 1 ∨ j = j' + 1 := Iff.rfl

/-- Non-adjacency between `u`-cycle and `v`-cycle vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_u_v {j j' : ZMod 5} :
    hostA.Adj (.inl j) (.inr (.inl j')) ↔ False := Iff.rfl

/-- Non-adjacency between `v`-cycle and `u`-cycle vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_v_u {j j' : ZMod 5} :
    hostA.Adj (.inr (.inl j)) (.inl j') ↔ False := Iff.rfl

/-- Adjacency between `u`-cycle and `w` vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_u_w {j j' : ZMod 5} :
    hostA.Adj (.inl j) (.inr (.inr j')) ↔ j = j' := Iff.rfl

/-- Adjacency between `w` and `u`-cycle vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_w_u {j j' : ZMod 5} :
    hostA.Adj (.inr (.inr j)) (.inl j') ↔ j' = j := Iff.rfl

/-- Adjacency between `v`-cycle and `w` vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_v_w {j j' : ZMod 5} :
    hostA.Adj (.inr (.inl j)) (.inr (.inr j')) ↔ j = j' := Iff.rfl

/-- Adjacency between `w` and `v`-cycle vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_w_v {j j' : ZMod 5} :
    hostA.Adj (.inr (.inr j)) (.inr (.inl j')) ↔ j' = j := Iff.rfl

/-- Non-adjacency among `w` vertices in `hostA`. -/
@[simp, grind =] theorem hostA_adj_w_w {j j' : ZMod 5} :
    hostA.Adj (.inr (.inr j)) (.inr (.inr j')) ↔ False := Iff.rfl

/-- Adjacency in `hostA` is decidable. -/
instance instDecidableRelHostAAdj : DecidableRel hostA.Adj
  | .inl j, .inl j' | .inr (.inl j), .inr (.inl j') =>
    inferInstanceAs <| Decidable (j' = j + 1 ∨ j = j' + 1)
  | .inl j, .inr (.inr j') | .inr (.inr j'), .inl j => inferInstanceAs <| Decidable (j = j')
  | .inr (.inl j), .inr (.inr j') | .inr (.inr j'), .inr (.inl j) =>
    inferInstanceAs <| Decidable (j = j')
  | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ | .inr (.inr _), .inr (.inr _) => isFalse id

/-- The vertex set `HostAVert` has cardinality `15`. -/
theorem card_hostAVert : Fintype.card HostAVert = 15 := by
  simp only [Fintype.card_sum, ZMod.card]

/-- Vertex carrier `(Fin s × HostAVert) ⊕ Unit` of $H^{(2)}_s$: `s` copies of `HostAVert` plus a
single apex vertex `.inr ()`. -/
abbrev HostH2Vert (s : ℕ) : Type := (Fin s × HostAVert) ⊕ Unit

/-- The host graph $H^{(2)}_s$ on `(Fin s × HostAVert) ⊕ Unit`, consisting of `s` disjoint copies
of `hostA` together with an apex vertex `.inr ()` adjacent to `(i, .inr (.inr j))` for all
`i : Fin s` and `j : ZMod 5`. -/
@[expose] def hostH2 (s : ℕ) : SimpleGraph (HostH2Vert s) where
  Adj
    | .inl (i, a), .inl (i', b) => i = i' ∧ hostA.Adj a b
    | .inl (_, .inr (.inr _)), .inr () | .inr (), .inl (_, .inr (.inr _)) => True
    | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) => False
    | .inl (_, .inr (.inl _)), .inr () | .inr (), .inl (_, .inr (.inl _)) => False
    | .inr (), .inr () => False
  symm.symm
    | .inl _, .inl _ => fun ⟨hi, hab⟩ ↦ ⟨hi.symm, hab.symm⟩
    | .inl (_, .inr (.inr _)), .inr () | .inr (), .inl (_, .inr (.inr _)) => id
    | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) => id
    | .inl (_, .inr (.inl _)), .inr () | .inr (), .inl (_, .inr (.inl _)) => id
    | .inr (), .inr () => id
  loopless.irrefl
    | .inl (_, a) => fun ⟨_, ha⟩ ↦ hostA.loopless.irrefl a ha
    | .inr () => id

/-- Unapplied adjacency specification of `hostH2 s`. -/
theorem hostH2_def (s : ℕ) :
    (hostH2 s).Adj = fun x y ↦ match x, y with
      | .inl (i, a), .inl (i', b) => i = i' ∧ hostA.Adj a b
      | .inl (_, .inr (.inr _)), .inr () | .inr (), .inl (_, .inr (.inr _)) => True
      | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) => False
      | .inl (_, .inr (.inl _)), .inr () | .inr (), .inl (_, .inr (.inl _)) => False
      | .inr (), .inr () => False := rfl

/-- Gadget-to-gadget adjacency in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_inl_inl {s : ℕ} {i i' : Fin s} {a b : HostAVert} :
    (hostH2 s).Adj (.inl (i, a)) (.inl (i', b)) ↔ i = i' ∧ hostA.Adj a b := Iff.rfl

/-- Non-adjacency between `u`-vertices and the apex in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_inl_u_apex {s : ℕ} {i : Fin s} {j : ZMod 5} :
    (hostH2 s).Adj (.inl (i, .inl j)) (.inr ()) ↔ False := Iff.rfl

/-- Non-adjacency between the apex and `u`-vertices in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_apex_inl_u {s : ℕ} {i : Fin s} {j : ZMod 5} :
    (hostH2 s).Adj (.inr ()) (.inl (i, .inl j)) ↔ False := Iff.rfl

/-- Non-adjacency between `v`-vertices and the apex in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_inl_v_apex {s : ℕ} {i : Fin s} {j : ZMod 5} :
    (hostH2 s).Adj (.inl (i, .inr (.inl j))) (.inr ()) ↔ False := Iff.rfl

/-- Non-adjacency between the apex and `v`-vertices in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_apex_inl_v {s : ℕ} {i : Fin s} {j : ZMod 5} :
    (hostH2 s).Adj (.inr ()) (.inl (i, .inr (.inl j))) ↔ False := Iff.rfl

/-- Adjacency between `w`-vertices and the apex in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_inl_w_apex {s : ℕ} {i : Fin s} {j : ZMod 5} :
    (hostH2 s).Adj (.inl (i, .inr (.inr j))) (.inr ()) ↔ True := Iff.rfl

/-- Adjacency between the apex and `w`-vertices in `hostH2 s`. -/
@[simp, grind =] theorem hostH2_adj_apex_inl_w {s : ℕ} {i : Fin s} {j : ZMod 5} :
    (hostH2 s).Adj (.inr ()) (.inl (i, .inr (.inr j))) ↔ True := Iff.rfl

/-- Irreflexivity on the apex in `hostH2 s`. -/
@[grind =] theorem hostH2_adj_apex_apex {s : ℕ} :
    (hostH2 s).Adj (.inr ()) (.inr ()) ↔ False := Iff.rfl

/-- Adjacency in `hostH2 s` is decidable. -/
instance instDecidableRelHostH2Adj (s : ℕ) : DecidableRel (hostH2 s).Adj
  | .inl (i, a), .inl (i', b) => inferInstanceAs <| Decidable (i = i' ∧ hostA.Adj a b)
  | .inl (_, .inr (.inr _)), .inr () | .inr (), .inl (_, .inr (.inr _)) => isTrue trivial
  | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) => isFalse id
  | .inl (_, .inr (.inl _)), .inr () | .inr (), .inl (_, .inr (.inl _)) => isFalse id
  | .inr (), .inr () => isFalse id

/-- The vertex set `HostH2Vert s` has cardinality `15 * s + 1`. -/
theorem card_hostH2Vert (s : ℕ) : Fintype.card (HostH2Vert s) = 15 * s + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card,
    Fintype.card_unique]
  omega

/-- For every `s : ℕ`, `hostH2 s` is connected. -/
theorem connected_hostH2 (s : ℕ) : (hostH2 s).Connected := by
  have hreach : ∀ x : HostH2Vert s, (hostH2 s).Reachable (.inr ()) x := by
    rintro (⟨i, j | j | j⟩ | ⟨⟩)
    · exact (Adj.reachable ((hostH2_adj_apex_inl_w (j := j)).mpr trivial)).trans
        (Adj.reachable (hostH2_adj_inl_inl.mpr ⟨rfl, hostA_adj_w_u.mpr rfl⟩))
    · exact (Adj.reachable ((hostH2_adj_apex_inl_w (j := j)).mpr trivial)).trans
        (Adj.reachable (hostH2_adj_inl_inl.mpr ⟨rfl, hostA_adj_w_v.mpr rfl⟩))
    · exact Adj.reachable (hostH2_adj_apex_inl_w.mpr trivial)
    · exact .refl _
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private def hostAIsW : HostAVert → Bool
  | .inr (.inr _) => true
  | _ => false

private lemma hostH2_adj_inl_apex_iff {s : ℕ} {i : Fin s} {a : HostAVert} :
    (hostH2 s).Adj (.inl (i, a)) (.inr ()) ↔ hostAIsW a = true := by
  rcases a with j | j | j <;> simp [hostAIsW]

private lemma hostH2_adj_apex_inl_iff {s : ℕ} {i : Fin s} {a : HostAVert} :
    (hostH2 s).Adj (.inr ()) (.inl (i, a)) ↔ hostAIsW a = true := by
  rcases a with j | j | j <;> simp [hostAIsW]

private lemma zmod5_adj_cases {a b : ZMod 5} (h : b = a + 1 ∨ a = b + 1) :
    b = a + 1 ∨ b = a - 1 := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by ring)

private lemma zmod5_no_c3 :
    ∀ a b c : ZMod 5, (b = a + 1 ∨ a = b + 1) → (c = b + 1 ∨ b = c + 1) →
      ¬ (c = a + 1 ∨ a = c + 1) := by decide

private lemma zmod5_no_c4 :
    ∀ a b x y : ZMod 5, a ≠ b → x ≠ y →
      (x = a + 1 ∨ a = x + 1) → (y = a + 1 ∨ a = y + 1) →
      (x = b + 1 ∨ b = x + 1) → ¬ (y = b + 1 ∨ b = y + 1) := by
  intro a b x y hab hxy hax hay hbx hby
  rcases zmod5_adj_cases hax with rfl | rfl <;> rcases zmod5_adj_cases hay with rfl | rfl
  · exact hxy rfl
  · revert a b hab hbx hby; decide
  · revert a b hab hbx hby; decide
  · exact hxy rfl

private lemma hostA_no_c3 :
    ∀ a b c : HostAVert, hostA.Adj a b → hostA.Adj b c → ¬ hostA.Adj a c := by
  rintro (a | a | a) (b | b | b) (c | c | c) hab hbc hac <;>
    try (first | exact hab | exact hbc | exact hac)
  · exact zmod5_no_c3 a b c hab hbc hac
  · subst hbc; subst hac; exact hostA.loopless.irrefl _ hab
  · subst hab; subst hbc; exact hostA.loopless.irrefl _ hac
  · exact zmod5_no_c3 a b c hab hbc hac
  · subst hbc; subst hac; exact hostA.loopless.irrefl _ hab
  · subst hab; subst hbc; exact hostA.loopless.irrefl _ hac
  · subst hab; subst hac; exact hostA.loopless.irrefl _ hbc
  · subst hab; subst hac; exact hostA.loopless.irrefl _ hbc

private lemma hostA_adj_not_both_w :
    ∀ a b : HostAVert, hostA.Adj a b → ¬ (hostAIsW a = true ∧ hostAIsW b = true) := by
  rintro (a | a | a) (b | b | b) hab ⟨hwa, hwb⟩ <;> simp [hostAIsW] at hwa hwb hab

private lemma hostA_no_c4 :
    ∀ a b x y : HostAVert, a ≠ b → x ≠ y →
      hostA.Adj a x → hostA.Adj a y → hostA.Adj b x → ¬ hostA.Adj b y := by
  rintro (a | a | a) (b | b | b) (x | x | x) (y | y | y) hab hxy hax hay hbx hby <;>
    simp only [hostA_adj_u_u, hostA_adj_v_v, hostA_adj_u_v, hostA_adj_v_u, hostA_adj_u_w,
      hostA_adj_w_u, hostA_adj_v_w, hostA_adj_w_v, hostA_adj_w_w] at hax hay hbx hby <;>
    try (subst_vars; first | exact hab rfl | exact hxy rfl)
  · exact zmod5_no_c4 a b x y (fun h ↦ hab (congrArg Sum.inl h))
      (fun h ↦ hxy (congrArg Sum.inl h)) hax hay hbx hby
  · exact zmod5_no_c4 a b x y (fun h ↦ hab (by simp [h]))
      (fun h ↦ hxy (by simp [h])) hax hay hbx hby

private lemma hostA_no_apex_c4 :
    ∀ a x y : HostAVert, x ≠ y → hostA.Adj a x → hostA.Adj a y →
      ¬ (hostAIsW x = true ∧ hostAIsW y = true) := by
  rintro (a | a | a) (x | x | x) (y | y | y) hxy hax hay ⟨hwx, hwy⟩ <;>
    simp only [hostAIsW, Bool.false_eq_true] at hwx hwy
  · subst hax; subst hay; exact hxy rfl
  · subst hax; subst hay; exact hxy rfl
  · exact hax

/-- For every `s : ℕ`, `hostH2 s` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_hostH2 (s : ℕ) : IsC3C4Free (hostH2 s) := by
  rw [isC3C4Free_iff_forall_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨i₁, a⟩ | ⟨⟩) (⟨i₂, b⟩ | ⟨⟩) (⟨i₃, c⟩ | ⟨⟩) hab hbc hac <;>
      try (first | exact hab | exact hbc | exact hac)
    · exact hostA_no_c3 a b c (hostH2_adj_inl_inl.mp hab).2
        (hostH2_adj_inl_inl.mp hbc).2 (hostH2_adj_inl_inl.mp hac).2
    · exact hostA_adj_not_both_w a b (hostH2_adj_inl_inl.mp hab).2
        ⟨hostH2_adj_inl_apex_iff.mp hac, hostH2_adj_inl_apex_iff.mp hbc⟩
    · exact hostA_adj_not_both_w a c (hostH2_adj_inl_inl.mp hac).2
        ⟨hostH2_adj_inl_apex_iff.mp hab, hostH2_adj_apex_inl_iff.mp hbc⟩
    · exact hostA_adj_not_both_w b c (hostH2_adj_inl_inl.mp hbc).2
        ⟨hostH2_adj_apex_inl_iff.mp hab, hostH2_adj_apex_inl_iff.mp hac⟩
  · rintro (⟨iu, a⟩ | ⟨⟩) (⟨iv, b⟩ | ⟨⟩) (⟨ix, x⟩ | ⟨⟩) (⟨iy, y⟩ | ⟨⟩) huv hxy hux huy hvx hvy <;>
      try (first | exact hux | exact huy | exact hvx | exact hvy | exact huv rfl | exact hxy rfl)
    · obtain ⟨rfl, hx1⟩ := hostH2_adj_inl_inl.mp hux
      obtain ⟨rfl, hy1⟩ := hostH2_adj_inl_inl.mp huy
      obtain ⟨rfl, hx2⟩ := hostH2_adj_inl_inl.mp hvx
      exact hostA_no_c4 a b x y (fun h ↦ huv (by simp [h])) (fun h ↦ hxy (by simp [h]))
        hx1 hy1 hx2 (hostH2_adj_inl_inl.mp hvy).2
    · obtain ⟨rfl, hx1⟩ := hostH2_adj_inl_inl.mp hux
      obtain ⟨rfl, hx2⟩ := hostH2_adj_inl_inl.mp hvx
      exact hostA_no_apex_c4 x a b (fun h ↦ huv (by simp [h])) hx1.symm hx2.symm
        ⟨hostH2_adj_inl_apex_iff.mp huy, hostH2_adj_inl_apex_iff.mp hvy⟩
    · obtain ⟨rfl, hy1⟩ := hostH2_adj_inl_inl.mp huy
      obtain ⟨rfl, hy2⟩ := hostH2_adj_inl_inl.mp hvy
      exact hostA_no_apex_c4 y a b (fun h ↦ huv (by simp [h])) hy1.symm hy2.symm
        ⟨hostH2_adj_inl_apex_iff.mp hux, hostH2_adj_inl_apex_iff.mp hvx⟩
    · obtain ⟨rfl, hx1⟩ := hostH2_adj_inl_inl.mp hux
      obtain ⟨rfl, hy1⟩ := hostH2_adj_inl_inl.mp huy
      exact hostA_no_apex_c4 a x y (fun h ↦ hxy (by simp [h])) hx1 hy1
        ⟨hostH2_adj_apex_inl_iff.mp hvx, hostH2_adj_apex_inl_iff.mp hvy⟩
    · obtain ⟨rfl, hx2⟩ := hostH2_adj_inl_inl.mp hvx
      obtain ⟨rfl, hy2⟩ := hostH2_adj_inl_inl.mp hvy
      exact hostA_no_apex_c4 b x y (fun h ↦ hxy (by simp [h])) hx2 hy2
        ⟨hostH2_adj_apex_inl_iff.mp hux, hostH2_adj_apex_inl_iff.mp huy⟩

private lemma three_le_ncard_neighborSet_of_three_adj_h2 {V : Type*} {G : SimpleGraph V}
    {v a b c : V} [Finite (G.neighborSet v)] (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ (G.neighborSet v).ncard := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- For every `s ≥ 1`, `hostH2 s` has minimum degree at least `3`. -/
theorem three_le_minDegree_hostH2 {s : ℕ} (hs : 1 ≤ s) : 3 ≤ (hostH2 s).minDegree := by
  rw [three_le_minDegree_iff_ncard_neighborSet]
  let i₀ : Fin s := ⟨0, by omega⟩
  rintro (⟨i, j | j | j⟩ | ⟨⟩)
  · refine three_le_ncard_neighborSet_of_three_adj_h2
      (a := .inl (i, .inl (j + 1))) (b := .inl (i, .inl (j - 1))) (c := .inl (i, .inr (.inr j)))
      (hostH2_adj_inl_inl.mpr ⟨rfl, Or.inl rfl⟩) (hostH2_adj_inl_inl.mpr ⟨rfl, Or.inr (by ring)⟩)
      (hostH2_adj_inl_inl.mpr ⟨rfl, rfl⟩) ?_ (by simp) (by simp)
    simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]; revert j; decide
  · refine three_le_ncard_neighborSet_of_three_adj_h2
      (a := .inl (i, .inr (.inl (j + 1)))) (b := .inl (i, .inr (.inl (j - 1))))
      (c := .inl (i, .inr (.inr j)))
      (hostH2_adj_inl_inl.mpr ⟨rfl, Or.inl rfl⟩) (hostH2_adj_inl_inl.mpr ⟨rfl, Or.inr (by ring)⟩)
      (hostH2_adj_inl_inl.mpr ⟨rfl, rfl⟩) ?_ (by simp) (by simp)
    simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, true_and]; revert j; decide
  · exact three_le_ncard_neighborSet_of_three_adj_h2
      (a := .inl (i, .inl j)) (b := .inl (i, .inr (.inl j))) (c := .inr ())
      (hostH2_adj_inl_inl.mpr ⟨rfl, rfl⟩) (hostH2_adj_inl_inl.mpr ⟨rfl, rfl⟩)
      (hostH2_adj_inl_w_apex.mpr trivial) (by simp) (by simp) (by simp)
  · exact three_le_ncard_neighborSet_of_three_adj_h2
      (a := .inl (i₀, .inr (.inr 0))) (b := .inl (i₀, .inr (.inr 1)))
      (c := .inl (i₀, .inr (.inr 2)))
      (hostH2_adj_apex_inl_w.mpr trivial) (hostH2_adj_apex_inl_w.mpr trivial)
      (hostH2_adj_apex_inl_w.mpr trivial)
      (by simp [show (0 : ZMod 5) ≠ 1 by decide])
      (by simp [show (0 : ZMod 5) ≠ 2 by decide])
      (by simp [show (1 : ZMod 5) ≠ 2 by decide])

/-- If `1 ≤ s` and `¬ (H ⊴ hostH2 s)`, then `hostH2 s` belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
theorem isInG3Tilde_hostH2_of_not_isIndContained {W : Type*} {H : SimpleGraph W} {s : ℕ}
    (hs : 1 ≤ s) (hfree : ¬ (H ⊴ hostH2 s)) : IsInG3Tilde (hostH2 s) H :=
  isInG3Tilde_iff_minDegree.mpr
    ⟨connected_hostH2 s, isC3C4Free_hostH2 s, hfree, three_le_minDegree_hostH2 hs⟩

/-- Permuting the `s` copies of `hostA` via `σ : Equiv.Perm (Fin s)` induces a graph automorphism
of `hostH2 s`. -/
def hostH2PermIso {s : ℕ} (σ : Equiv.Perm (Fin s)) : hostH2 s ≃g hostH2 s where
  toEquiv := Equiv.sumCongr (Equiv.prodCongrLeft fun _ ↦ σ) (Equiv.refl Unit)
  map_rel_iff' := by
    rintro (⟨i, j | j | j⟩ | ⟨⟩) (⟨i', j' | j' | j'⟩ | ⟨⟩) <;>
      simp [hostH2_def, σ.injective.eq_iff]

/-- Evaluation of `hostH2PermIso` on a gadget vertex. -/
@[simp] theorem hostH2PermIso_apply_inl {s : ℕ} (σ : Equiv.Perm (Fin s)) (i : Fin s)
    (a : HostAVert) : hostH2PermIso σ (.inl (i, a)) = .inl (σ i, a) := by rfl

/-- Evaluation of `hostH2PermIso` on the apex vertex. -/
@[simp] theorem hostH2PermIso_apply_inr {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    hostH2PermIso σ (.inr ()) = .inr () := by rfl

/-- Swapping `u_j ↔ v_j` while fixing `w_j` inside gadget `i₀` is an automorphism of `hostH2 s`. -/
def hostH2SwapUVIso {s : ℕ} (i₀ : Fin s) : hostH2 s ≃g hostH2 s where
  toFun
    | .inl (i, a) => .inl (i, if i = i₀ then match a with
        | .inl j => .inr (.inl j) | .inr (.inl j) => .inl j | .inr (.inr j) => .inr (.inr j)
      else a)
    | .inr () => .inr ()
  invFun
    | .inl (i, a) => .inl (i, if i = i₀ then match a with
        | .inl j => .inr (.inl j) | .inr (.inl j) => .inl j | .inr (.inr j) => .inr (.inr j)
      else a)
    | .inr () => .inr ()
  left_inv
    | .inl (i, a) => by
      rcases a with j | j | j <;> simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] <;>
        split_ifs <;> rfl
    | .inr () => rfl
  right_inv
    | .inl (i, a) => by
      rcases a with j | j | j <;> simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] <;>
        split_ifs <;> rfl
    | .inr () => rfl
  map_rel_iff' := by
    rintro (⟨i, j | j | j⟩ | ⟨⟩) (⟨i', j' | j' | j'⟩ | ⟨⟩) <;> dsimp only [Equiv.coe_fn_mk]
    all_goals first
      | rfl
      | (rw [hostH2_adj_inl_inl, hostH2_adj_inl_inl]; refine and_congr_right fun h ↦ ?_;
         subst h; split_ifs <;> rfl)
      | (split_ifs <;> simp [hostH2_def])

/-- Evaluation of `hostH2SwapUVIso` on a gadget vertex. -/
@[simp] theorem hostH2SwapUVIso_apply_inl {s : ℕ} (i₀ i : Fin s) (a : HostAVert) :
    hostH2SwapUVIso i₀ (.inl (i, a)) = .inl (i, if i = i₀ then match a with
      | .inl j => .inr (.inl j) | .inr (.inl j) => .inl j | .inr (.inr j) => .inr (.inr j)
      else a) := by rfl

/-- Evaluation of `hostH2SwapUVIso` on the apex vertex. -/
@[simp] theorem hostH2SwapUVIso_apply_inr {s : ℕ} (i₀ : Fin s) :
    hostH2SwapUVIso i₀ (.inr ()) = .inr () := by rfl

/-- Applying the dihedral map `j ↦ (if neg then -j else j) + c` inside a single gadget `i₀` while
fixing all other gadgets and the apex is a graph automorphism of `hostH2 s`. -/
def hostH2DihedralIso {s : ℕ} (i₀ : Fin s) (neg : Bool) (c : ZMod 5) :
    hostH2 s ≃g hostH2 s where
  toFun
    | .inl (i, a) => .inl (i, if i = i₀ then
        let f : ZMod 5 → ZMod 5 := fun j ↦ (if neg then -j else j) + c
        Sum.map f (Sum.map f f) a else a)
    | .inr () => .inr ()
  invFun
    | .inl (i, a) => .inl (i, if i = i₀ then
        let g : ZMod 5 → ZMod 5 := fun j ↦ if neg then -(j - c) else j - c
        Sum.map g (Sum.map g g) a else a)
    | .inr () => .inr ()
  left_inv
    | .inl (i, a) => by
      rcases a with j | j | j <;> simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] <;>
        split_ifs <;> cases neg <;> simp
    | .inr () => rfl
  right_inv
    | .inl (i, a) => by
      rcases a with j | j | j <;> simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] <;>
        split_ifs <;> cases neg <;> simp
    | .inr () => rfl
  map_rel_iff' := by
    let f : ZMod 5 → ZMod 5 := fun j ↦ (if neg then -j else j) + c
    have hstep0 : ∀ (b : Bool) (j j' : ZMod 5),
        (((if b then -j' else j') = (if b then -j else j) + 1 ∨
          (if b then -j else j) = (if b then -j' else j') + 1) ↔
          (j' = j + 1 ∨ j = j' + 1)) := by decide
    have heq0 : ∀ (b : Bool) (j j' : ZMod 5),
        ((if b then -j else j) = (if b then -j' else j') ↔ j = j') := by decide
    have hstep : ∀ j j' : ZMod 5,
        ((f j' = f j + 1 ∨ f j = f j' + 1) ↔ (j' = j + 1 ∨ j = j' + 1)) := fun j j' ↦ by
      have cancel : ∀ x y : ZMod 5, (x + c = (y + c) + 1 ↔ x = y + 1) := fun x y ↦ by
        rw [add_right_comm y c 1, add_left_inj]
      dsimp only [f]; rw [cancel, cancel]; exact hstep0 neg j j'
    have heq : ∀ j j' : ZMod 5, (f j = f j' ↔ j = j') := fun j j' ↦ by
      dsimp only [f]; rw [add_left_inj]; exact heq0 neg j j'
    have hadj : ∀ a b : HostAVert,
        hostA.Adj (Sum.map f (Sum.map f f) a) (Sum.map f (Sum.map f f) b) ↔ hostA.Adj a b := by
      rintro (ja | ja | ja) (jb | jb | jb)
      · exact hstep ja jb
      · exact Iff.rfl
      · exact heq ja jb
      · exact Iff.rfl
      · exact hstep ja jb
      · exact heq ja jb
      · exact heq jb ja
      · exact heq jb ja
      · exact Iff.rfl
    rintro (⟨i, a⟩ | u) (⟨i', b⟩ | v)
    · dsimp only [Equiv.coe_fn_mk]; rw [hostH2_adj_inl_inl, hostH2_adj_inl_inl]
      refine and_congr_right fun hii' ↦ ?_; subst hii'
      by_cases h : i = i₀ <;> simp only [h, ↓reduceIte]; exact hadj a b
    · cases v; dsimp only [Equiv.coe_fn_mk]; by_cases h : i = i₀ <;> simp only [h, ↓reduceIte]
      rcases a with j | j | j <;> simp
    · cases u; dsimp only [Equiv.coe_fn_mk]; by_cases h : i' = i₀ <;> simp only [h, ↓reduceIte]
      rcases b with j | j | j <;> simp
    · cases u; cases v; exact Iff.rfl

/-- Evaluation of `hostH2DihedralIso` on a gadget vertex. -/
@[simp] theorem hostH2DihedralIso_apply_inl {s : ℕ} (i₀ i : Fin s) (neg : Bool) (c : ZMod 5)
    (a : HostAVert) : hostH2DihedralIso i₀ neg c (.inl (i, a)) = .inl (i, if i = i₀ then
      let f : ZMod 5 → ZMod 5 := fun j ↦ (if neg then -j else j) + c
      Sum.map f (Sum.map f f) a else a) := by rfl

/-- Evaluation of `hostH2DihedralIso` on the apex vertex. -/
@[simp] theorem hostH2DihedralIso_apply_inr {s : ℕ} (i₀ : Fin s) (neg : Bool) (c : ZMod 5) :
    hostH2DihedralIso i₀ neg c (.inr ()) = .inr () := by rfl

end HostH2

/-! ### 2. Exclusion of $S_8(0,0,0,1)$ and $T_8^*$ in $H^{(2)}_s$ -/

section HostH2Exclusions

/-- Existence of a one-vertex extension of `f : treeTn 8 ↪g hostH2 s` matching the pendant vertex
`w_7` adjacent solely to `u_7` (`.inl 6`) in `treeS8_0001`. -/
private def HasS8Ext {s : ℕ} (f : treeTn 8 ↪g hostH2 s) : Prop :=
  ∃ q : HostH2Vert s,
    (∀ v : Fin 8 ⊕ Fin 2, f v ≠ q) ∧
    (∀ v : Fin 8 ⊕ Fin 2, (hostH2 s).Adj (f v) q ↔ v = .inl 6)

/-- Existence of a two-vertex extension `q₀ — q₁` of `f : treeTn 8 ↪g hostH2 s` matching the
length-$2$ branch `w_6 — w'_6` attached at `u_6` (`.inl 5`) in `treeT8Star0`. -/
private def HasT8StarExt {s : ℕ} (f : treeTn 8 ↪g hostH2 s) : Prop :=
  ∃ q₀ q₁ : HostH2Vert s,
    q₀ ≠ q₁ ∧
    (∀ v : Fin 8 ⊕ Fin 2, f v ≠ q₀) ∧
    (∀ v : Fin 8 ⊕ Fin 2, f v ≠ q₁) ∧
    (hostH2 s).Adj q₀ q₁ ∧
    (∀ v : Fin 8 ⊕ Fin 2, (hostH2 s).Adj (f v) q₀ ↔ v = .inl 5) ∧
    (∀ v : Fin 8 ⊕ Fin 2, ¬ (hostH2 s).Adj (f v) q₁)

private lemma hasS8Ext_map {s : ℕ} {f : treeTn 8 ↪g hostH2 s} (e : hostH2 s ≃g hostH2 s)
    (h : HasS8Ext f) : HasS8Ext (e.toEmbedding.comp f) := by
  obtain ⟨q, hne, hadj⟩ := h
  refine ⟨e q, fun v hv ↦ hne v (e.injective hv), fun v ↦ ?_⟩
  change (hostH2 s).Adj (e (f v)) (e q) ↔ _; rw [e.map_rel_iff]; exact hadj v

private lemma hasT8StarExt_map {s : ℕ} {f : treeTn 8 ↪g hostH2 s} (e : hostH2 s ≃g hostH2 s)
    (h : HasT8StarExt f) : HasT8StarExt (e.toEmbedding.comp f) := by
  obtain ⟨q₀, q₁, h01, hne0, hne1, hadj01, hadj0, hadj1⟩ := h
  refine ⟨e q₀, e q₁, e.injective.ne h01,
    fun v hv ↦ hne0 v (e.injective hv), fun v hv ↦ hne1 v (e.injective hv),
    e.map_rel_iff.mpr hadj01, fun v ↦ ?_, fun v ↦ ?_⟩
  · change (hostH2 s).Adj (e (f v)) (e q₀) ↔ _; rw [e.map_rel_iff]; exact hadj0 v
  · change ¬ (hostH2 s).Adj (e (f v)) (e q₁); rw [e.map_rel_iff]; exact hadj1 v

/-- Dihedral automorphism of `hostA` sending `j ↦ -j` on `u_j`, `v_j`, and `w_j` (fixing `0`). -/
private def hostAReflectIso : hostA ≃g hostA where
  toFun a := Sum.map (fun j : ZMod 5 ↦ -j)
    (Sum.map (fun j : ZMod 5 ↦ -j) (fun j : ZMod 5 ↦ -j)) a
  invFun a := Sum.map (fun j : ZMod 5 ↦ -j)
    (Sum.map (fun j : ZMod 5 ↦ -j) (fun j : ZMod 5 ↦ -j)) a
  left_inv a := by rcases a with j | j | j <;> simp
  right_inv a := by rcases a with j | j | j <;> simp
  map_rel_iff' := by
    have hstep : ∀ j j' : ZMod 5, ((-j' = -j + 1 ∨ -j = -j' + 1) ↔ (j' = j + 1 ∨ j = j' + 1)) :=
      by decide
    rintro (ja | ja | ja) (jb | jb | jb) <;> dsimp only [Equiv.coe_fn_mk, Sum.map]
    · exact hstep ja jb
    · exact Iff.rfl
    · exact neg_inj
    · exact Iff.rfl
    · exact hstep ja jb
    · exact neg_inj
    · exact neg_inj
    · exact neg_inj
    · exact Iff.rfl

/-- All neighbors of `.inl j` in `hostA` are `.inl (j + 1)`, `.inl (j - 1)`, and `.inr (.inr j)`. -/
private lemma hostA_adj_u_iff {j : ZMod 5} {x : HostAVert} :
    hostA.Adj (.inl j) x ↔ x = .inl (j + 1) ∨ x = .inl (j - 1) ∨ x = .inr (.inr j) := by
  rcases x with j' | j' | j'
  · simp only [hostA_adj_u_u, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · exact zmod5_adj_cases
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by ring)
  · simp
  · simp [eq_comm]

/-- All neighbors of `.inr (.inl j)` in `hostA` are `.inr (.inl (j + 1))`, `.inr (.inl (j - 1))`,
and `.inr (.inr j)`. -/
private lemma hostA_adj_v_iff {j : ZMod 5} {x : HostAVert} :
    hostA.Adj (.inr (.inl j)) x ↔
      x = .inr (.inl (j + 1)) ∨ x = .inr (.inl (j - 1)) ∨ x = .inr (.inr j) := by
  rcases x with j' | j' | j'
  · simp
  · simp only [hostA_adj_v_v, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · exact zmod5_adj_cases
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by ring)
  · simp [eq_comm]

/-- All neighbors of `.inr (.inr j)` in `hostA` are `.inl j` and `.inr (.inl j)`. -/
private lemma hostA_adj_w_iff {j : ZMod 5} {x : HostAVert} :
    hostA.Adj (.inr (.inr j)) x ↔ x = .inl j ∨ x = .inr (.inl j) := by
  rcases x with j' | j' | j' <;> simp

/-- All neighbors of `.inl (i, .inl j)` in `hostH2 s` are `(i, .inl (j + 1))`, `(i, .inl (j - 1))`,
and `(i, .inr (.inr j))`. -/
private lemma hostH2_adj_u_iff {s : ℕ} {i : Fin s} {j : ZMod 5} {x : HostH2Vert s} :
    (hostH2 s).Adj (.inl (i, .inl j)) x ↔
      x = .inl (i, .inl (j + 1)) ∨ x = .inl (i, .inl (j - 1)) ∨
        x = .inl (i, .inr (.inr j)) := by
  rcases x with ⟨i', a⟩ | u
  · rw [hostH2_adj_inl_inl, hostA_adj_u_iff]; simp only [Sum.inl.injEq, Prod.mk.injEq]; tauto
  · cases u; simp

/-- All neighbors of `.inl (i, .inr (.inr j))` in `hostH2 s` are `(i, .inl j)`,
`(i, .inr (.inl j))`, and `.inr ()`. -/
private lemma hostH2_adj_w_iff {s : ℕ} {i : Fin s} {j : ZMod 5} {x : HostH2Vert s} :
    (hostH2 s).Adj (.inl (i, .inr (.inr j))) x ↔
      x = .inl (i, .inl j) ∨ x = .inl (i, .inr (.inl j)) ∨ x = .inr () := by
  rcases x with ⟨i', a⟩ | u
  · rw [hostH2_adj_inl_inl, hostA_adj_w_iff]
    simp only [Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, or_false]; tauto
  · cases u; simp

/-- If `{x, y, z} ⊆ {a, b, c}` and `x, y, z` are pairwise distinct, then every element of
`{a, b, c}` lies in `{x, y, z}`. -/
private lemma triple_surj_of_subset {α : Type*} {x y z a b c : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ (c = x ∨ c = y ∨ c = z) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

private lemma zmod5_no_induced_five :
    ∀ g : Fin 5 → ZMod 5, Function.Injective g →
      (∀ t : Fin 4, g t.succ = g t.castSucc + 1 ∨ g t.castSucc = g t.succ + 1) →
      g 4 = g 0 + 1 ∨ g 0 = g 4 + 1 := by
  intro g hinj hadj
  have h01 := zmod5_adj_cases (hadj 0)
  have h12 := zmod5_adj_cases (hadj 1)
  have h23 := zmod5_adj_cases (hadj 2)
  have h34 := zmod5_adj_cases (hadj 3)
  have hne02 : g 0 ≠ g 2 := hinj.ne (by decide)
  have hne13 : g 1 ≠ g 3 := hinj.ne (by decide)
  have hne24 : g 2 ≠ g 4 := hinj.ne (by decide)
  have aux : ∀ a b c d e : ZMod 5,
      (b = a + 1 ∨ b = a - 1) → (c = b + 1 ∨ c = b - 1) →
      (d = c + 1 ∨ d = c - 1) → (e = d + 1 ∨ e = d - 1) →
      a ≠ c → b ≠ d → c ≠ e → (e = a + 1 ∨ a = e + 1) := by
    intro a b c d e h1 h2 h3 h4 hac hbd hce
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;>
      (revert a hac hbd hce; decide)
  exact aux (g 0) (g 1) (g 2) (g 3) (g 4) h01 h12 h23 h34 hne02 hne13 hne24

/-- Combined non-extension predicate inside `hostA` for `S_8(0,0,0,1)` and `T_8^*`. -/
private def NoHostAExt (g : treeTn 8 ↪g hostA) : Prop :=
  (¬ ∃ q : HostAVert, (∀ v : Fin 8 ⊕ Fin 2, g v ≠ q) ∧
      (∀ v : Fin 8 ⊕ Fin 2, hostA.Adj (g v) q ↔ v = .inl 6)) ∧
  (¬ ∃ q₀ : HostAVert, (∀ v : Fin 8 ⊕ Fin 2, g v ≠ q₀) ∧
      (∀ v : Fin 8 ⊕ Fin 2, hostA.Adj (g v) q₀ ↔ v = .inl 5))

private lemma noHostAExt_of_reflect {g : treeTn 8 ↪g hostA}
    (h : NoHostAExt (hostAReflectIso.toEmbedding.comp g)) : NoHostAExt g :=
  ⟨fun ⟨q, hne, hadj⟩ ↦ h.1 ⟨hostAReflectIso q,
      fun v hv ↦ hne v (hostAReflectIso.injective hv),
      fun v ↦ by change hostA.Adj (hostAReflectIso (g v)) (hostAReflectIso q) ↔ _
                 rw [hostAReflectIso.map_rel_iff]; exact hadj v⟩,
   fun ⟨q₀, hne, hadj⟩ ↦ h.2 ⟨hostAReflectIso q₀,
      fun v hv ↦ hne v (hostAReflectIso.injective hv),
      fun v ↦ by change hostA.Adj (hostAReflectIso (g v)) (hostAReflectIso q₀) ↔ _
                 rw [hostAReflectIso.map_rel_iff]; exact hadj v⟩⟩

/-- Case 1 inside the 15-vertex gadget `hostA`: if `g : treeTn 8 ↪g hostA` satisfies
`g (.inl 2) = .inl 0`, then neither `S_8(0,0,0,1)` nor `T_8^*` extends `g` inside `hostA`. -/
private lemma hostA_no_ext_of_u0 (g₀ : treeTn 8 ↪g hostA) (hg₀ : g₀ (.inl 2) = .inl 0) :
    NoHostAExt g₀ := by
  have hcore : ∀ (g : treeTn 8 ↪g hostA), g (.inl 2) = .inl 0 →
      (g (.inl 3) = .inr (.inr 0) → g (.inl 5) = .inr (.inl 4) → NoHostAExt g) ∧
      (g (.inl 3) = .inl 4 → NoHostAExt g) := by
    intro g hg2
    have hadj1 : hostA.Adj (.inl 0) (g (.inl 1)) :=
      hg2 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 1))
    have hadjr0 : hostA.Adj (.inl 0) (g (.inr 0)) :=
      hg2 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inr 0))
    have hadj3 : hostA.Adj (.inl 0) (g (.inl 3)) :=
      hg2 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 3))
    rw [hostA_adj_u_iff] at hadj1 hadjr0 hadj3
    change g (.inl 1) = .inl 1 ∨ g (.inl 1) = .inl 4 ∨ g (.inl 1) = .inr (.inr 0) at hadj1
    change g (.inr 0) = .inl 1 ∨ g (.inr 0) = .inl 4 ∨ g (.inr 0) = .inr (.inr 0) at hadjr0
    change g (.inl 3) = .inl 1 ∨ g (.inl 3) = .inl 4 ∨ g (.inl 3) = .inr (.inr 0) at hadj3
    have hsurj := triple_surj_of_subset
      (g.injective.ne (by decide : (.inl 1 : Fin 8 ⊕ Fin 2) ≠ .inr 0))
      (g.injective.ne (by decide : (.inl 1 : Fin 8 ⊕ Fin 2) ≠ .inl 3))
      (g.injective.ne (by decide : (.inr 0 : Fin 8 ⊕ Fin 2) ≠ .inl 3))
      hadj1 hadjr0 hadj3
    refine ⟨fun hg3 hg5 ↦ ?_, fun hg3 ↦ ?_⟩
    · have h34 : hostA.Adj (.inr (.inr 0)) (g (.inl 4)) :=
        hg3 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 3) (.inl 4))
      have hg4 : g (.inl 4) = .inr (.inl 0) := (hostA_adj_w_iff.mp h34).resolve_left fun e ↦
        g.injective.ne (by decide : (.inl 4 : Fin 8 ⊕ Fin 2) ≠ .inl 2) (e.trans hg2.symm)
      have hu5_mem : .inl 4 = g (.inl 1) ∨ .inl 4 = g (.inr 0) :=
        hsurj.2.1.elim Or.inl fun h ↦ h.elim Or.inr fun h3 ↦ by rw [hg3] at h3; simp at h3
      have htip_u4 : ∃ b t : Fin 8 ⊕ Fin 2,
          ((b = .inl 1 ∧ t = .inl 0) ∨ (b = .inr 0 ∧ t = .inr 1)) ∧
          g b = .inl 4 ∧ g t = .inl 3 := by
        have hstep_b : ∀ b t : Fin 8 ⊕ Fin 2,
            (treeTn 8).Adj b t → t ≠ .inl 2 → ¬ (treeTn 8).Adj t (.inl 5) →
            g b = .inl 4 → g t = .inl 3 := fun b t hbt ht2 ht5 hgb ↦ by
          have hadjt : hostA.Adj (.inl 4) (g t) := hgb ▸ g.map_rel_iff.mpr hbt
          rw [hostA_adj_u_iff] at hadjt
          change g t = .inl 0 ∨ g t = .inl 3 ∨ g t = .inr (.inr 4) at hadjt
          rcases hadjt with h0 | h3 | hw4
          · exact False.elim (ht2 (g.injective (h0.trans hg2.symm)))
          · exact h3
          · exact False.elim (ht5 (g.map_rel_iff.mp (by rw [hw4, hg5]; decide)))
        rcases hu5_mem with h1 | hr0
        · exact ⟨.inl 1, .inl 0, Or.inl ⟨rfl, rfl⟩, h1.symm,
            hstep_b _ _ (by decide) (by decide) (by decide) h1.symm⟩
        · exact ⟨.inr 0, .inr 1, Or.inr ⟨rfl, rfl⟩, hr0.symm,
            hstep_b _ _ (by decide) (by decide) (by decide) hr0.symm⟩
      obtain ⟨b, t, hbt_cases, hgb, hgt⟩ := htip_u4
      have hb_ne5 : b ≠ .inl 5 := by rcases hbt_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      have ht_ne6 : t ≠ .inl 6 := by rcases hbt_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      have h56 : hostA.Adj (.inr (.inl 4)) (g (.inl 6)) :=
        hg5 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 5) (.inl 6))
      rw [hostA_adj_v_iff] at h56
      change g (.inl 6) = .inr (.inl 0) ∨ g (.inl 6) = .inr (.inl 3) ∨
        g (.inl 6) = .inr (.inr 4) at h56
      have hg6 : g (.inl 6) = .inr (.inl 3) := by
        rcases h56 with h0 | h3 | hw4
        · exact False.elim (g.injective.ne (by decide : (.inl 6 : Fin 8 ⊕ Fin 2) ≠ .inl 4)
            (h0.trans hg4.symm))
        · exact h3
        · have hadjb6 : (treeTn 8).Adj b (.inl 6) := g.map_rel_iff.mp (by rw [hgb, hw4]; decide)
          rcases hbt_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd hadjb6 (by decide)
      have h67 : hostA.Adj (.inr (.inl 3)) (g (.inl 7)) :=
        hg6 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 6) (.inl 7))
      rw [hostA_adj_v_iff] at h67
      change g (.inl 7) = .inr (.inl 4) ∨ g (.inl 7) = .inr (.inl 2) ∨
        g (.inl 7) = .inr (.inr 3) at h67
      have hg7 : g (.inl 7) = .inr (.inl 2) := by
        rcases h67 with h4 | h2 | hw3
        · exact False.elim (g.injective.ne (by decide : (.inl 7 : Fin 8 ⊕ Fin 2) ≠ .inl 5)
            (h4.trans hg5.symm))
        · exact h2
        · have hadjt7 : (treeTn 8).Adj t (.inl 7) := g.map_rel_iff.mp (by rw [hgt, hw3]; decide)
          rcases hbt_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hadjt7 (by decide)
      refine ⟨fun ⟨q, hne, hadj⟩ ↦ ?_, fun ⟨q₀, hne, hadj⟩ ↦ ?_⟩
      · have hq6 : hostA.Adj (.inr (.inl 3)) q := hg6 ▸ (hadj (.inl 6)).mpr rfl
        rw [hostA_adj_v_iff] at hq6
        change q = .inr (.inl 4) ∨ q = .inr (.inl 2) ∨ q = .inr (.inr 3) at hq6
        rcases hq6 with rfl | rfl | rfl
        · exact hne (.inl 5) hg5
        · exact hne (.inl 7) hg7
        · exact ht_ne6 ((hadj t).mp (by rw [hgt]; decide))
      · have hq5 : hostA.Adj (.inr (.inl 4)) q₀ := hg5 ▸ (hadj (.inl 5)).mpr rfl
        rw [hostA_adj_v_iff] at hq5
        change q₀ = .inr (.inl 0) ∨ q₀ = .inr (.inl 3) ∨ q₀ = .inr (.inr 4) at hq5
        rcases hq5 with rfl | rfl | rfl
        · exact hne (.inl 4) hg4
        · exact hne (.inl 6) hg6
        · exact hb_ne5 ((hadj b).mp (by rw [hgb]; decide))
    · have hw0_mem : .inr (.inr 0) = g (.inl 1) ∨ .inr (.inr 0) = g (.inr 0) :=
        hsurj.2.2.elim Or.inl fun h ↦ h.elim Or.inr fun h3 ↦ by rw [hg3] at h3; simp at h3
      have hu1_mem : .inl 1 = g (.inl 1) ∨ .inl 1 = g (.inr 0) :=
        hsurj.1.elim Or.inl fun h ↦ h.elim Or.inr fun h3 ↦ by
          rw [hg3] at h3; exact absurd (Sum.inl.inj h3) (by decide)
      have htip_v0 : ∃ bw tw : Fin 8 ⊕ Fin 2,
          ((bw = .inl 1 ∧ tw = .inl 0) ∨ (bw = .inr 0 ∧ tw = .inr 1)) ∧
          g bw = .inr (.inr 0) ∧ g tw = .inr (.inl 0) := by
        have hstep_w : ∀ bw tw : Fin 8 ⊕ Fin 2,
            (treeTn 8).Adj bw tw → tw ≠ .inl 2 → g bw = .inr (.inr 0) →
            g tw = .inr (.inl 0) := fun bw tw hbt htw2 hgb ↦
          (hostA_adj_w_iff.mp (hgb ▸ g.map_rel_iff.mpr hbt)).resolve_left fun e ↦
            htw2 (g.injective (e.trans hg2.symm))
        rcases hw0_mem with h1 | hr0
        · exact ⟨.inl 1, .inl 0, Or.inl ⟨rfl, rfl⟩, h1.symm,
            hstep_w _ _ (by decide) (by decide) h1.symm⟩
        · exact ⟨.inr 0, .inr 1, Or.inr ⟨rfl, rfl⟩, hr0.symm,
            hstep_w _ _ (by decide) (by decide) hr0.symm⟩
      obtain ⟨bw, tw, hbtw, _, hgtw⟩ := htip_v0
      have htw_ne6 : tw ≠ .inl 6 := by rcases hbtw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      have h34 : hostA.Adj (.inl 4) (g (.inl 4)) :=
        hg3 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 3) (.inl 4))
      rw [hostA_adj_u_iff] at h34
      change g (.inl 4) = .inl 0 ∨ g (.inl 4) = .inl 3 ∨ g (.inl 4) = .inr (.inr 4) at h34
      have hg4 : g (.inl 4) = .inl 3 := by
        rcases h34 with h0 | h3 | hw4
        · exact False.elim (g.injective.ne (by decide : (.inl 4 : Fin 8 ⊕ Fin 2) ≠ .inl 2)
            (h0.trans hg2.symm))
        · exact h3
        · have h45 : hostA.Adj (.inr (.inr 4)) (g (.inl 5)) :=
            hw4 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 4) (.inl 5))
          have hg5' : g (.inl 5) = .inr (.inl 4) := (hostA_adj_w_iff.mp h45).resolve_left fun e ↦
            g.injective.ne (by decide : (.inl 5 : Fin 8 ⊕ Fin 2) ≠ .inl 3) (e.trans hg3.symm)
          have hadj_tw5 : (treeTn 8).Adj tw (.inl 5) :=
            g.map_rel_iff.mp (by rw [hgtw, hg5']; decide)
          rcases hbtw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hadj_tw5 (by decide)
      have h45 : hostA.Adj (.inl 3) (g (.inl 5)) :=
        hg4 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 4) (.inl 5))
      rw [hostA_adj_u_iff] at h45
      change g (.inl 5) = .inl 4 ∨ g (.inl 5) = .inl 2 ∨ g (.inl 5) = .inr (.inr 3) at h45
      have hg5 : g (.inl 5) = .inr (.inr 3) := by
        rcases h45 with h4 | h2 | hw3
        · exact False.elim (g.injective.ne (by decide : (.inl 5 : Fin 8 ⊕ Fin 2) ≠ .inl 3)
            (h4.trans hg3.symm))
        · rcases hu1_mem with hu1 | hu1
          · exact absurd (g.map_rel_iff.mp (by rw [← hu1, h2]; decide) :
              (treeTn 8).Adj (.inl 1) (.inl 5)) (by decide)
          · exact absurd (g.map_rel_iff.mp (by rw [← hu1, h2]; decide) :
              (treeTn 8).Adj (.inr 0) (.inl 5)) (by decide)
        · exact hw3
      have h56 : hostA.Adj (.inr (.inr 3)) (g (.inl 6)) :=
        hg5 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 5) (.inl 6))
      have hg6 : g (.inl 6) = .inr (.inl 3) := (hostA_adj_w_iff.mp h56).resolve_left fun e ↦
        g.injective.ne (by decide : (.inl 6 : Fin 8 ⊕ Fin 2) ≠ .inl 4) (e.trans hg4.symm)
      have h67 : hostA.Adj (.inr (.inl 3)) (g (.inl 7)) :=
        hg6 ▸ g.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 6) (.inl 7))
      rw [hostA_adj_v_iff] at h67
      change g (.inl 7) = .inr (.inl 4) ∨ g (.inl 7) = .inr (.inl 2) ∨
        g (.inl 7) = .inr (.inr 3) at h67
      have hg7 : g (.inl 7) = .inr (.inl 2) := by
        rcases h67 with h4 | h2 | hw3
        · have hadj_tw7 : (treeTn 8).Adj tw (.inl 7) :=
            g.map_rel_iff.mp (by rw [hgtw, h4]; decide)
          rcases hbtw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd hadj_tw7 (by decide)
        · exact h2
        · exact False.elim (g.injective.ne (by decide : (.inl 7 : Fin 8 ⊕ Fin 2) ≠ .inl 5)
            (hw3.trans hg5.symm))
      refine ⟨fun ⟨q, hne, hadj⟩ ↦ ?_, fun ⟨q₀, hne, hadj⟩ ↦ ?_⟩
      · have hq6 : hostA.Adj (.inr (.inl 3)) q := hg6 ▸ (hadj (.inl 6)).mpr rfl
        rw [hostA_adj_v_iff] at hq6
        change q = .inr (.inl 4) ∨ q = .inr (.inl 2) ∨ q = .inr (.inr 3) at hq6
        rcases hq6 with rfl | rfl | rfl
        · exact htw_ne6 ((hadj tw).mp (by rw [hgtw]; decide))
        · exact hne (.inl 7) hg7
        · exact hne (.inl 5) hg5
      · rcases hostA_adj_w_iff.mp (hg5 ▸ (hadj (.inl 5)).mpr rfl) with rfl | rfl
        · exact hne (.inl 4) hg4
        · exact hne (.inl 6) hg6
  have hadj3 : hostA.Adj (.inl 0) (g₀ (.inl 3)) :=
    hg₀ ▸ g₀.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 3))
  rw [hostA_adj_u_iff] at hadj3
  change g₀ (.inl 3) = .inl 1 ∨ g₀ (.inl 3) = .inl 4 ∨ g₀ (.inl 3) = .inr (.inr 0) at hadj3
  rcases hadj3 with h1 | h4 | hw0
  · refine noHostAExt_of_reflect ((hcore (hostAReflectIso.toEmbedding.comp g₀)
      (by simp [hg₀, hostAReflectIso])).2 ?_)
    change hostAReflectIso (g₀ (.inl 3)) = .inl 4; rw [h1]; decide
  · exact (hcore g₀ hg₀).2 h4
  · have h34 : hostA.Adj (.inr (.inr 0)) (g₀ (.inl 4)) :=
      hw0 ▸ g₀.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 3) (.inl 4))
    have hg₀4 : g₀ (.inl 4) = .inr (.inl 0) := (hostA_adj_w_iff.mp h34).resolve_left fun e ↦
      g₀.injective.ne (by decide : (.inl 4 : Fin 8 ⊕ Fin 2) ≠ .inl 2) (e.trans hg₀.symm)
    have h45 : hostA.Adj (.inr (.inl 0)) (g₀ (.inl 5)) :=
      hg₀4 ▸ g₀.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 4) (.inl 5))
    rw [hostA_adj_v_iff] at h45
    change g₀ (.inl 5) = .inr (.inl 1) ∨ g₀ (.inl 5) = .inr (.inl 4) ∨
      g₀ (.inl 5) = .inr (.inr 0) at h45
    rcases h45 with hv1 | hv4 | hw0'
    · refine noHostAExt_of_reflect ((hcore (hostAReflectIso.toEmbedding.comp g₀)
        (by simp [hg₀, hostAReflectIso])).1 (by simp [hw0, hostAReflectIso]) ?_)
      change hostAReflectIso (g₀ (.inl 5)) = .inr (.inl 4); rw [hv1]; decide
    · exact (hcore g₀ hg₀).1 hw0 hv4
    · exact False.elim (g₀.injective.ne (by decide : (.inl 5 : Fin 8 ⊕ Fin 2) ≠ .inl 3)
        (hw0'.trans hw0.symm))

/-- Helper normalizing a non-apex, non-`w` step from `(i₀, .inr (.inr j₀))` along a path of four
vertices `v₀ — v₁ — v₂ — v₃` in `treeTn 8` that are neither equal nor adjacent to `v_z` (`z`). -/
private lemma normalize_four_step_from_w {s : ℕ} {f : treeTn 8 ↪g hostH2 s}
    {v_z v₀ v₁ v₂ v₃ : Fin 8 ⊕ Fin 2} {i₀ : Fin s} {j₀ : ZMod 5}
    (hfz : f v_z = .inr ()) (hf0 : f v₀ = .inl (i₀, .inr (.inr j₀)))
    (h01 : (treeTn 8).Adj v₀ v₁) (h12 : (treeTn 8).Adj v₁ v₂) (h23 : (treeTn 8).Adj v₂ v₃)
    (hne13 : v₁ ≠ v₃) (hno1 : v₁ ≠ v_z ∧ ¬ (treeTn 8).Adj v₁ v_z)
    (hno2 : v₂ ≠ v_z ∧ ¬ (treeTn 8).Adj v₂ v_z) (hno3 : v₃ ≠ v_z ∧ ¬ (treeTn 8).Adj v₃ v_z) :
    ∃ e : hostH2 s ≃g hostH2 s, e (.inr ()) = .inr () ∧
      e (f v₀) = .inl (i₀, .inr (.inr 0)) ∧ e (f v₁) = .inl (i₀, .inl 0) ∧
      e (f v₂) = .inl (i₀, .inl 1) ∧ e (f v₃) = .inl (i₀, .inl 2) := by
  have hn1z : f v₁ ≠ .inr () := fun hv ↦ hno1.1 (f.injective (hv.trans hfz.symm))
  have hadj01 := hostH2_adj_w_iff.mp (hf0 ▸ f.map_rel_iff.mpr h01)
  have hv1_uv : f v₁ = .inl (i₀, .inl j₀) ∨ f v₁ = .inl (i₀, .inr (.inl j₀)) :=
    hadj01.elim Or.inl fun h ↦ h.elim Or.inr fun hz ↦ False.elim (hn1z hz)
  let e₁ : hostH2 s ≃g hostH2 s :=
    if f v₁ = .inl (i₀, .inl j₀) then RelIso.refl _ else hostH2SwapUVIso i₀
  have he₁_z : e₁ (.inr ()) = .inr () := by dsimp only [e₁]; split_ifs <;> rfl
  have he₁_0 : e₁ (f v₀) = .inl (i₀, .inr (.inr j₀)) := by
    rw [hf0]; dsimp only [e₁]; split_ifs <;> simp
  have he₁_1 : e₁ (f v₁) = .inl (i₀, .inl j₀) := by rcases hv1_uv with h | h <;> simp [e₁, h]
  have hadj12 := hostH2_adj_u_iff.mp (he₁_1 ▸ e₁.map_rel_iff.mpr (f.map_rel_iff.mpr h12))
  have hv2_cases : e₁ (f v₂) = .inl (i₀, .inl (j₀ + 1)) ∨
      e₁ (f v₂) = .inl (i₀, .inl (j₀ - 1)) :=
    hadj12.elim Or.inl fun h ↦ h.elim Or.inr fun hw ↦ False.elim <| hno2.2 <|
      f.map_rel_iff.mp <| e₁.map_rel_iff.mp <| by rw [hw, hfz, he₁_z]; trivial
  let neg : Bool := if e₁ (f v₂) = .inl (i₀, .inl (j₀ + 1)) then false else true
  let c : ZMod 5 := if e₁ (f v₂) = .inl (i₀, .inl (j₀ + 1)) then -j₀ else j₀
  let e₂ : hostH2 s ≃g hostH2 s := hostH2DihedralIso i₀ neg c
  let e : hostH2 s ≃g hostH2 s := e₁.trans e₂
  have hnot_of_neg : e₁ (f v₂) = .inl (i₀, .inl (j₀ - 1)) →
      e₁ (f v₂) ≠ .inl (i₀, .inl (j₀ + 1)) := fun hneg ↦ by
    rw [hneg]; simp [(by decide : ∀ j : ZMod 5, j - 1 ≠ j + 1) j₀]
  have he_z : e (.inr ()) = .inr () := by change e₂ (e₁ (.inr ())) = .inr (); rw [he₁_z]; rfl
  have he_0 : e (f v₀) = .inl (i₀, .inr (.inr 0)) := by
    change e₂ (e₁ (f v₀)) = _; rw [he₁_0]; rcases hv2_cases with h | h
    · simp [e₂, neg, c, h]
    · simp [e₂, neg, c, hnot_of_neg h]
  have he_1 : e (f v₁) = .inl (i₀, .inl 0) := by
    change e₂ (e₁ (f v₁)) = _; rw [he₁_1]; rcases hv2_cases with h | h
    · simp [e₂, neg, c, h]
    · simp [e₂, neg, c, hnot_of_neg h]
  have he_2 : e (f v₂) = .inl (i₀, .inl 1) := by
    change e₂ (e₁ (f v₂)) = _; rcases hv2_cases with hpos | hneg
    · simp [e₂, neg, c, hpos]
    · simp only [e₂, neg, c, hnot_of_neg hneg, ↓reduceIte]; rw [hneg]; simp
  have hadj23 : (hostH2 s).Adj (.inl (i₀, .inl 1)) (e (f v₃)) :=
    he_2 ▸ e.map_rel_iff.mpr (f.map_rel_iff.mpr h23)
  rw [hostH2_adj_u_iff] at hadj23
  change e (f v₃) = .inl (i₀, .inl 2) ∨ e (f v₃) = .inl (i₀, .inl 0) ∨
    e (f v₃) = .inl (i₀, .inr (.inr 1)) at hadj23
  have he_3 : e (f v₃) = .inl (i₀, .inl 2) := by
    rcases hadj23 with h2 | h0 | hw1
    · exact h2
    · exact False.elim (hne13 (f.injective (e.injective (he_1.trans h0.symm))))
    · exact False.elim <| hno3.2 <| f.map_rel_iff.mp <| e.map_rel_iff.mp <| by
        rw [hw1, hfz, he_z]; trivial
  exact ⟨e, he_z, he_0, he_1, he_2, he_3⟩

/-- Normalized Case 1 exclusion in `hostH2 s` when `f' (.inl 2) = .inl (i₀, .inl 0)`. -/
private lemma no_ext_of_u0_h2 {s : ℕ} {f' : treeTn 8 ↪g hostH2 s} {i₀ : Fin s}
    (hf'2 : f' (.inl 2) = .inl (i₀, .inl 0)) : ¬ HasS8Ext f' ∧ ¬ HasT8StarExt f' := by
  have hadj1 : (hostH2 s).Adj (.inl (i₀, .inl 0)) (f' (.inl 1)) :=
    hf'2 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 1))
  have hadjr0 : (hostH2 s).Adj (.inl (i₀, .inl 0)) (f' (.inr 0)) :=
    hf'2 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inr 0))
  have hadj3 : (hostH2 s).Adj (.inl (i₀, .inl 0)) (f' (.inl 3)) :=
    hf'2 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 3))
  rw [hostH2_adj_u_iff] at hadj1 hadjr0 hadj3
  change f' (.inl 1) = .inl (i₀, .inl 1) ∨ f' (.inl 1) = .inl (i₀, .inl 4) ∨
    f' (.inl 1) = .inl (i₀, .inr (.inr 0)) at hadj1
  change f' (.inr 0) = .inl (i₀, .inl 1) ∨ f' (.inr 0) = .inl (i₀, .inl 4) ∨
    f' (.inr 0) = .inl (i₀, .inr (.inr 0)) at hadjr0
  change f' (.inl 3) = .inl (i₀, .inl 1) ∨ f' (.inl 3) = .inl (i₀, .inl 4) ∨
    f' (.inl 3) = .inl (i₀, .inr (.inr 0)) at hadj3
  have hsurj := triple_surj_of_subset
    (f'.injective.ne (by decide : (.inl 1 : Fin 8 ⊕ Fin 2) ≠ .inr 0))
    (f'.injective.ne (by decide : (.inl 1 : Fin 8 ⊕ Fin 2) ≠ .inl 3))
    (f'.injective.ne (by decide : (.inr 0 : Fin 8 ⊕ Fin 2) ≠ .inl 3))
    hadj1 hadjr0 hadj3
  have pick_nbr : ∀ y : HostH2Vert s,
      (y = f' (.inl 1) ∨ y = f' (.inr 0) ∨ y = f' (.inl 3)) →
      ∃ b : Fin 8 ⊕ Fin 2, (b = .inl 1 ∨ b = .inr 0 ∨ b = .inl 3) ∧ f' b = y := by
    rintro y (h | h | h)
    · exact ⟨.inl 1, Or.inl rfl, h.symm⟩
    · exact ⟨.inr 0, Or.inr (Or.inl rfl), h.symm⟩
    · exact ⟨.inl 3, Or.inr (Or.inr rfl), h.symm⟩
  obtain ⟨d₁, hd₁_mem, hfd₁⟩ := pick_nbr _ hsurj.2.2
  have hd₁_z : (hostH2 s).Adj (f' d₁) (.inr ()) := by rw [hfd₁]; trivial
  obtain ⟨b₁, hb₁_mem, hfb₁⟩ := pick_nbr _ hsurj.1
  obtain ⟨b₂, hb₂_mem, hfb₂⟩ := pick_nbr _ hsurj.2.1
  have get_tip : ∀ b : Fin 8 ⊕ Fin 2, (b = .inl 1 ∨ b = .inr 0 ∨ b = .inl 3) →
      ∃ t : Fin 8 ⊕ Fin 2, (t = .inl 0 ∨ t = .inr 1 ∨ t = .inl 4) ∧
        (treeTn 8).Adj b t ∧ t ≠ .inl 2 := by
    rintro b (rfl | rfl | rfl)
    · exact ⟨.inl 0, Or.inl rfl, by decide, by decide⟩
    · exact ⟨.inr 1, Or.inr (Or.inl rfl), by decide, by decide⟩
    · exact ⟨.inl 4, Or.inr (Or.inr rfl), by decide, by decide⟩
  obtain ⟨t₁, ht₁_mem, hbt₁, ht₁2⟩ := get_tip b₁ hb₁_mem
  obtain ⟨t₂, ht₂_mem, hbt₂, ht₂2⟩ := get_tip b₂ hb₂_mem
  have hex_d2 : ∃ d₂ : Fin 8 ⊕ Fin 2,
      (d₂ = .inl 0 ∨ d₂ = .inr 1 ∨ d₂ = .inl 4) ∧ (hostH2 s).Adj (f' d₂) (.inr ()) := by
    have hadjt1 : (hostH2 s).Adj (.inl (i₀, .inl 1)) (f' t₁) := hfb₁ ▸ f'.map_rel_iff.mpr hbt₁
    have hadjt2 : (hostH2 s).Adj (.inl (i₀, .inl 4)) (f' t₂) := hfb₂ ▸ f'.map_rel_iff.mpr hbt₂
    rw [hostH2_adj_u_iff] at hadjt1 hadjt2
    change f' t₁ = .inl (i₀, .inl 2) ∨ f' t₁ = .inl (i₀, .inl 0) ∨
      f' t₁ = .inl (i₀, .inr (.inr 1)) at hadjt1
    change f' t₂ = .inl (i₀, .inl 0) ∨ f' t₂ = .inl (i₀, .inl 3) ∨
      f' t₂ = .inl (i₀, .inr (.inr 4)) at hadjt2
    rcases hadjt1 with hu2 | hu0 | hw1
    · rcases hadjt2 with hu0' | hu3 | hw4
      · exact False.elim (ht₂2 (f'.injective (hu0'.trans hf'2.symm)))
      · have hadj_12 : (treeTn 8).Adj t₁ t₂ :=
          f'.map_rel_iff.mp (by rw [hu2, hu3]; exact ⟨rfl, Or.inl rfl⟩)
        rcases ht₁_mem with rfl | rfl | rfl <;> rcases ht₂_mem with rfl | rfl | rfl <;>
          exact absurd hadj_12 (by decide)
      · exact ⟨t₂, ht₂_mem, by rw [hw4]; trivial⟩
    · exact False.elim (ht₁2 (f'.injective (hu0.trans hf'2.symm)))
    · exact ⟨t₁, ht₁_mem, by rw [hw1]; trivial⟩
  obtain ⟨d₂, hd₂_mem, hd₂_z⟩ := hex_d2
  have hz_not_in_T : ∀ v : Fin 8 ⊕ Fin 2, f' v ≠ .inr () := fun v hv ↦ by
    have hno : ∀ v : Fin 8 ⊕ Fin 2,
        ¬ ((d₁ = .inl 1 ∨ d₁ = .inr 0 ∨ d₁ = .inl 3) ∧
           (d₂ = .inl 0 ∨ d₂ = .inr 1 ∨ d₂ = .inl 4) ∧
           (treeTn 8).Adj d₁ v ∧ (treeTn 8).Adj d₂ v) := by
      rcases hd₁_mem with rfl | rfl | rfl <;> rcases hd₂_mem with rfl | rfl | rfl <;> decide
    exact hno v ⟨hd₁_mem, hd₂_mem,
      f'.map_rel_iff.mp (hv ▸ hd₁_z), f'.map_rel_iff.mp (hv ▸ hd₂_z)⟩
  have hin_i0 : ∀ v : Fin 8 ⊕ Fin 2, ∃ a : HostAVert, f' v = .inl (i₀, a) := by
    have hwalk : ∀ {u v : Fin 8 ⊕ Fin 2} (w : (treeTn 8).Walk u v),
        (∃ a : HostAVert, f' u = .inl (i₀, a)) → ∃ b : HostAVert, f' v = .inl (i₀, b) := by
      intro u v w; induction w with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        rintro ⟨ax, hfx⟩; rcases hfy : f' y with ⟨iy, ay⟩ | ⟨⟩
        · exact ih ⟨ay, (hostH2_adj_inl_inl.mp (hfx ▸ hfy ▸ f'.map_rel_iff.mpr hxy)).1 ▸ hfy⟩
        · exact False.elim (hz_not_in_T y hfy)
    intro v
    obtain ⟨w⟩ := (isTree_treeTn (by decide : 3 ≤ 8)).connected (.inl 2) v
    exact hwalk w ⟨.inl 0, hf'2⟩
  choose g hg using hin_i0
  let gEmb : treeTn 8 ↪g hostA :=
    { toFun := g
      inj' := fun u v huv ↦ f'.injective (by rw [hg u, hg v, huv])
      map_rel_iff' := fun {u v} ↦ by
        change hostA.Adj (g u) (g v) ↔ _; rw [← f'.map_rel_iff, hg u, hg v]; simp }
  have hgEmb_apply : ∀ v, gEmb v = g v := fun _ ↦ rfl
  obtain ⟨hnoS8, hnoT8⟩ := hostA_no_ext_of_u0 gEmb
    (Prod.mk.inj (Sum.inl.inj ((hg (.inl 2)).symm.trans hf'2))).2
  have hd₁_ne6 : d₁ ≠ .inl 6 := by rcases hd₁_mem with rfl | rfl | rfl <;> decide
  have hd₁_ne5 : d₁ ≠ .inl 5 := by rcases hd₁_mem with rfl | rfl | rfl <;> decide
  refine ⟨fun ⟨q, hne, hadj⟩ ↦ ?_, fun ⟨q₀, _, _, hne0, _, _, hadj0, _⟩ ↦ ?_⟩
  · rcases q with ⟨iq, aq⟩ | ⟨⟩
    · obtain ⟨rfl, _⟩ := hostH2_adj_inl_inl.mp (hg (.inl 6) ▸ (hadj (.inl 6)).mpr rfl)
      exact hnoS8 ⟨aq, fun v hv ↦ hne v (by rw [hg v, ← hgEmb_apply v, hv]),
        fun v ↦ by rw [hgEmb_apply]; simpa [hg v] using hadj v⟩
    · exact hd₁_ne6 ((hadj d₁).mp hd₁_z)
  · rcases q₀ with ⟨iq, aq₀⟩ | ⟨⟩
    · obtain ⟨rfl, _⟩ := hostH2_adj_inl_inl.mp (hg (.inl 5) ▸ (hadj0 (.inl 5)).mpr rfl)
      exact hnoT8 ⟨aq₀, fun v hv ↦ hne0 v (by rw [hg v, ← hgEmb_apply v, hv]),
        fun v ↦ by rw [hgEmb_apply]; simpa [hg v] using hadj0 v⟩
    · exact hd₁_ne5 ((hadj0 d₁).mp hd₁_z)

private lemma adj_apex_eq_w {s : ℕ} {x : HostH2Vert s} (h : (hostH2 s).Adj (.inr ()) x) :
    ∃ (i : Fin s) (j : ZMod 5), x = .inl (i, .inr (.inr j)) := by
  rcases x with ⟨i, j | j | j⟩ | ⟨⟩
  · exact False.elim (hostH2_adj_apex_inl_u.mp h)
  · exact False.elim (hostH2_adj_apex_inl_v.mp h)
  · exact ⟨i, j, rfl⟩
  · exact False.elim (hostH2_adj_apex_apex.mp h)

/-- Core exclusion lemma: no induced copy `f : treeTn 8 ↪g hostH2 s` of $T_8$ in `hostH2 s`
extends to `treeS8_0001` or `treeT8Star0`. -/
private lemma no_ext_of_treeTn8_embedding (s : ℕ) (f : treeTn 8 ↪g hostH2 s) :
    ¬ HasS8Ext f ∧ ¬ HasT8StarExt f := by
  rcases hx : f (.inl 2) with ⟨i₀, j₀ | j₀ | j₀⟩ | ⟨⟩
  · let e₀ := hostH2DihedralIso i₀ false (-j₀)
    have h := no_ext_of_u0_h2 (f' := e₀.toEmbedding.comp f) (i₀ := i₀) (by simp [e₀, hx])
    exact ⟨fun hs8 ↦ h.1 (hasS8Ext_map e₀ hs8), fun ht8 ↦ h.2 (hasT8StarExt_map e₀ ht8)⟩
  · let e₀ : hostH2 s ≃g hostH2 s := (hostH2SwapUVIso i₀).trans (hostH2DihedralIso i₀ false (-j₀))
    have h := no_ext_of_u0_h2 (f' := e₀.toEmbedding.comp f) (i₀ := i₀) (by
      change hostH2DihedralIso i₀ false (-j₀) (hostH2SwapUVIso i₀ (f (.inl 2))) = _; simp [hx])
    exact ⟨fun hs8 ↦ h.1 (hasS8Ext_map e₀ hs8), fun ht8 ↦ h.2 (hasT8StarExt_map e₀ ht8)⟩
  · let e₀ := hostH2DihedralIso i₀ false (-j₀)
    suffices ¬ HasS8Ext (e₀.toEmbedding.comp f) ∧ ¬ HasT8StarExt (e₀.toEmbedding.comp f) from
      ⟨fun h ↦ this.1 (hasS8Ext_map e₀ h), fun h ↦ this.2 (hasT8StarExt_map e₀ h)⟩
    let f₁ : treeTn 8 ↪g hostH2 s := e₀.toEmbedding.comp f
    have hf₁2 : f₁ (.inl 2) = .inl (i₀, .inr (.inr 0)) := by simp [f₁, e₀, hx]
    have no_u0 : ∀ f' : treeTn 8 ↪g hostH2 s,
        f' (.inl 2) = .inl (i₀, .inr (.inr 0)) → f' (.inl 3) ≠ .inl (i₀, .inl 0) := by
      intro f' hf'2 hu0
      have hadj1 := hostH2_adj_w_iff.mp
        (hf'2 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 1)))
      have hadjr0 := hostH2_adj_w_iff.mp
        (hf'2 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inr 0)))
      have hadj3 := hostH2_adj_w_iff.mp
        (hf'2 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 3)))
      have hsurj := triple_surj_of_subset
        (f'.injective.ne (by decide : (.inl 1 : Fin 8 ⊕ Fin 2) ≠ .inr 0))
        (f'.injective.ne (by decide : (.inl 1 : Fin 8 ⊕ Fin 2) ≠ .inl 3))
        (f'.injective.ne (by decide : (.inr 0 : Fin 8 ⊕ Fin 2) ≠ .inl 3))
        hadj1 hadjr0 hadj3
      have hbz : ∃ b : Fin 8 ⊕ Fin 2, (b = .inl 1 ∨ b = .inr 0) ∧ f' b = .inr () :=
        hsurj.2.2.elim (fun h ↦ ⟨.inl 1, Or.inl rfl, h.symm⟩) fun h ↦
          h.elim (fun h ↦ ⟨.inr 0, Or.inr rfl, h.symm⟩) fun h ↦ by rw [hu0] at h; simp at h
      obtain ⟨bz, hbz_mem, hfbz⟩ := hbz
      have hstay : ∀ (m : Fin 5), ∃ j : ZMod 5,
          f' (.inl ⟨m.1 + 3, by omega⟩) = .inl (i₀, .inl j) := by
        intro ⟨m, hm⟩; induction m with
        | zero => exact ⟨0, hu0⟩
        | succ m ih =>
          obtain ⟨jm, hjm⟩ := ih (by omega)
          have hstep : (hostH2 s).Adj (.inl (i₀, .inl jm)) (f' (.inl ⟨m + 4, by omega⟩)) :=
            hjm ▸ f'.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
          rcases hostH2_adj_u_iff.mp hstep with h1 | h2 | hw
          · exact ⟨jm + 1, h1⟩
          · exact ⟨jm - 1, h2⟩
          · exfalso
            have hadjz : (treeTn 8).Adj (.inl ⟨m + 4, by omega⟩) bz :=
              f'.map_rel_iff.mp (by rw [hw, hfbz]; trivial)
            rcases hbz_mem with rfl | rfl
            · simp only [treeTn_adj_inl_inl, pathGraph_adj] at hadjz
              dsimp at hadjz; omega
            · simp only [treeTn_adj_inl_inr] at hadjz; omega
      choose g hg using hstay
      have hginj : Function.Injective g := fun a b hab ↦ by
        have := f'.injective ((hg a).trans (hab ▸ (hg b).symm))
        simp only [Sum.inl.injEq, Fin.mk.injEq] at this; exact Fin.ext (by omega)
      have h5 := zmod5_no_induced_five g hginj fun t ↦ by
        have hstep : (hostH2 s).Adj (f' (.inl ⟨(t.castSucc).1 + 3, by omega⟩))
            (f' (.inl ⟨(t.succ).1 + 3, by omega⟩)) :=
          f'.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
        rw [hg t.castSucc, hg t.succ, hostH2_adj_inl_inl, hostA_adj_u_u] at hstep
        exact hstep.2
      exact absurd (f'.map_rel_iff.mp (by
        change (hostH2 s).Adj (f' (.inl ⟨(0 : Fin 5).1 + 3, by omega⟩))
          (f' (.inl ⟨(4 : Fin 5).1 + 3, by omega⟩))
        rw [hg 0, hg 4, hostH2_adj_inl_inl, hostA_adj_u_u]; exact ⟨rfl, h5⟩) :
        (treeTn 8).Adj (.inl 3) (.inl 7)) (by decide)
    have hf₁3 : f₁ (.inl 3) = .inr () := by
      rcases hostH2_adj_w_iff.mp
          (hf₁2 ▸ f₁.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 3))) with
        hu0 | hv0 | hz
      · exact False.elim (no_u0 f₁ hf₁2 hu0)
      · exact False.elim (no_u0 ((hostH2SwapUVIso i₀).toEmbedding.comp f₁)
          (by simp [hf₁2]) (by simp [hv0]))
      · exact hz
    obtain ⟨i₂, j₂, hf₁4⟩ := adj_apex_eq_w
      (hf₁3 ▸ f₁.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 3) (.inl 4)))
    obtain ⟨e₂, he₂z, he₂4, he₂5, he₂6, he₂7⟩ :=
      normalize_four_step_from_w (f := f₁) (v_z := .inl 3) (v₀ := .inl 4) (v₁ := .inl 5)
        (v₂ := .inl 6) (v₃ := .inl 7) hf₁3 hf₁4
        (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    suffices ¬ HasS8Ext (e₂.toEmbedding.comp f₁) ∧ ¬ HasT8StarExt (e₂.toEmbedding.comp f₁) from
      ⟨fun h ↦ this.1 (hasS8Ext_map e₂ h), fun h ↦ this.2 (hasT8StarExt_map e₂ h)⟩
    have hf₂3 : (e₂.toEmbedding.comp f₁) (.inl 3) = .inr () := by simp [hf₁3, he₂z]
    refine ⟨fun ⟨q, hne, hadj⟩ ↦ ?_, fun ⟨q₀, q₁, _, hne0, hne1, hadj01, hadj0, hadj1⟩ ↦ ?_⟩
    · have hq6 : (hostH2 s).Adj (.inl (i₂, .inl 1)) q := he₂6 ▸ (hadj (.inl 6)).mpr rfl
      rw [hostH2_adj_u_iff] at hq6
      change q = .inl (i₂, .inl 2) ∨ q = .inl (i₂, .inl 0) ∨
        q = .inl (i₂, .inr (.inr 1)) at hq6
      rcases hq6 with rfl | rfl | rfl
      · exact hne (.inl 7) he₂7
      · exact hne (.inl 5) he₂5
      · exact (by decide : (.inl 3 : Fin 8 ⊕ Fin 2) ≠ .inl 6)
          ((hadj (.inl 3)).mp (by rw [hf₂3]; trivial))
    · have hq5 : (hostH2 s).Adj (.inl (i₂, .inl 0)) q₀ := he₂5 ▸ (hadj0 (.inl 5)).mpr rfl
      rw [hostH2_adj_u_iff] at hq5
      change q₀ = .inl (i₂, .inl 1) ∨ q₀ = .inl (i₂, .inl 4) ∨
        q₀ = .inl (i₂, .inr (.inr 0)) at hq5
      rcases hq5 with rfl | rfl | rfl
      · exact hne0 (.inl 6) he₂6
      · rw [hostH2_adj_u_iff] at hadj01
        change q₁ = .inl (i₂, .inl 0) ∨ q₁ = .inl (i₂, .inl 3) ∨
          q₁ = .inl (i₂, .inr (.inr 4)) at hadj01
        rcases hadj01 with rfl | rfl | rfl
        · exact hne1 (.inl 5) he₂5
        · exact hadj1 (.inl 7) (by
            change (hostH2 s).Adj (e₂ (f₁ (.inl 7))) _; rw [he₂7]; exact ⟨rfl, Or.inl rfl⟩)
        · exact hadj1 (.inl 3) (by rw [hf₂3]; trivial)
      · exact hne0 (.inl 4) he₂4
  · obtain ⟨i₁, j₁, hf3⟩ := adj_apex_eq_w
      (hx ▸ f.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 2) (.inl 3)))
    obtain ⟨e, hez, _, he4, he5, he6⟩ :=
      normalize_four_step_from_w (f := f) (v_z := .inl 2) (v₀ := .inl 3) (v₁ := .inl 4)
        (v₂ := .inl 5) (v₃ := .inl 6) hx hf3
        (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    suffices ¬ HasS8Ext (e.toEmbedding.comp f) ∧ ¬ HasT8StarExt (e.toEmbedding.comp f) from
      ⟨fun h ↦ this.1 (hasS8Ext_map e h), fun h ↦ this.2 (hasT8StarExt_map e h)⟩
    let f' : treeTn 8 ↪g hostH2 s := e.toEmbedding.comp f
    have hf'2 : f' (.inl 2) = .inr () := by simp [f', hx, hez]
    have hadj67 : (hostH2 s).Adj (.inl (i₁, .inl 2)) (f' (.inl 7)) :=
      he6 ▸ f'.map_rel_iff.mpr (by decide : (treeTn 8).Adj (.inl 6) (.inl 7))
    rw [hostH2_adj_u_iff] at hadj67
    change f' (.inl 7) = .inl (i₁, .inl 3) ∨ f' (.inl 7) = .inl (i₁, .inl 1) ∨
      f' (.inl 7) = .inl (i₁, .inr (.inr 2)) at hadj67
    have hf'7 : f' (.inl 7) = .inl (i₁, .inl 3) := by
      rcases hadj67 with h3 | h1 | hw2
      · exact h3
      · exact False.elim (f'.injective.ne (by decide : (.inl 7 : Fin 8 ⊕ Fin 2) ≠ .inl 5)
          (h1.trans he5.symm))
      · exact absurd (f'.map_rel_iff.mp (by rw [hf'2, hw2]; trivial) :
          (treeTn 8).Adj (.inl 2) (.inl 7)) (by decide)
    refine ⟨fun ⟨q, hne, hadj⟩ ↦ ?_, fun ⟨q₀, _, _, hne0, _, _, hadj0, _⟩ ↦ ?_⟩
    · have hq6 : (hostH2 s).Adj (.inl (i₁, .inl 2)) q := he6 ▸ (hadj (.inl 6)).mpr rfl
      rw [hostH2_adj_u_iff] at hq6
      change q = .inl (i₁, .inl 3) ∨ q = .inl (i₁, .inl 1) ∨
        q = .inl (i₁, .inr (.inr 2)) at hq6
      rcases hq6 with rfl | rfl | rfl
      · exact hne (.inl 7) hf'7
      · exact hne (.inl 5) he5
      · exact (by decide : (.inl 2 : Fin 8 ⊕ Fin 2) ≠ .inl 6)
          ((hadj (.inl 2)).mp (by rw [hf'2]; trivial))
    · have hq5 : (hostH2 s).Adj (.inl (i₁, .inl 1)) q₀ := he5 ▸ (hadj0 (.inl 5)).mpr rfl
      rw [hostH2_adj_u_iff] at hq5
      change q₀ = .inl (i₁, .inl 2) ∨ q₀ = .inl (i₁, .inl 0) ∨
        q₀ = .inl (i₁, .inr (.inr 1)) at hq5
      rcases hq5 with rfl | rfl | rfl
      · exact hne0 (.inl 6) he6
      · exact hne0 (.inl 4) he4
      · exact (by decide : (.inl 2 : Fin 8 ⊕ Fin 2) ≠ .inl 5)
          ((hadj0 (.inl 2)).mp (by rw [hf'2]; trivial))

/-- For every `s : ℕ`, the host graph `hostH2 s` is $S_8(0,0,0,1)$-free. -/
theorem not_isIndContained_treeS8_0001_hostH2 (s : ℕ) : ¬ (treeS8_0001 ⊴ hostH2 s) := by
  rintro ⟨F⟩
  let embT8 : treeTn 8 ↪g treeS8_0001 := ⟨⟨Sum.inl, Sum.inl_injective⟩, treeSn_adj_inl_inl⟩
  let p8 : TreeSnPendant 8 (fun k ↦ decide (k.1 = 6)) := ⟨6, by decide⟩
  refine (no_ext_of_treeTn8_embedding s (F.comp embT8)).1
    ⟨F (.inr p8), fun v hv ↦ Sum.inl_ne_inr (F.injective hv), fun v ↦ ?_⟩
  change (hostH2 s).Adj (F (.inl v)) (F (.inr p8)) ↔ v = .inl 6
  rw [F.map_rel_iff, treeSn_adj_inl_inr]

/-- For every `s : ℕ`, the host graph `hostH2 s` is $T_8^*$-free. -/
theorem not_isIndContained_treeT8Star0_hostH2 (s : ℕ) : ¬ (treeT8Star0 ⊴ hostH2 s) := by
  rintro ⟨F⟩
  let embT8 : treeTn 8 ↪g treeT8Star0 := ⟨⟨Sum.inl, Sum.inl_injective⟩, treeTnStar_adj_inl_inl⟩
  refine (no_ext_of_treeTn8_embedding s (F.comp embT8)).2
    ⟨F (.inr 0), F (.inr 1), F.injective.ne (by decide),
     fun v hv ↦ Sum.inl_ne_inr (F.injective hv),
     fun v hv ↦ Sum.inl_ne_inr (F.injective hv),
     F.map_rel_iff.mpr (by decide), fun v ↦ ?_, fun v ↦ ?_⟩
  · change (hostH2 s).Adj (F (.inl v)) (F (.inr 0)) ↔ v = .inl 5
    rw [F.map_rel_iff]; rcases v with i | a
    · rw [treeTnStar_adj_inl_inl_inr, Sum.inl.injEq]
      exact ⟨fun ⟨_, hi, _⟩ ↦ Fin.ext (by dsimp; omega), fun h ↦ h ▸ ⟨by decide, rfl, rfl⟩⟩
    · simp
  · change ¬ (hostH2 s).Adj (F (.inl v)) (F (.inr 1))
    rw [F.map_rel_iff]; rcases v with i | a <;> simp

/-- Combined exclusion theorem for `hostH2 s`: for every `s : ℕ`, `hostH2 s` is
$\{S_8(0,0,0,1), T_8^*\}$-free. -/
theorem lem_nec_H2_1 (s : ℕ) :
    ¬ (treeS8_0001 ⊴ hostH2 s) ∧ ¬ (treeT8Star0 ⊴ hostH2 s) :=
  ⟨not_isIndContained_treeS8_0001_hostH2 s, not_isIndContained_treeT8Star0_hostH2 s⟩

end HostH2Exclusions

end Papers.arxiv_2404_10996
