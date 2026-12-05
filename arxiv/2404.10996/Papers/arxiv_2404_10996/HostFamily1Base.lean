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
public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.MooreAndPaths
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Host Graph Family $H^{(1)}_s$, Symmetries, Path Bounds, and Two-Hub Normalization

This module defines the first infinite host graph family $H^{(1)}_s$ (`hostH1`) for Egawa and
Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree three and large
girth* (`arXiv:2404.10996`), on `SimpleGraph` carriers under standard Lean axioms, and establishes
its structural properties, automorphism group actions, induced-path length bounds, and two-hub
normalization for non-caterpillar induced subtrees:

- **Host graph family $H^{(1)}_s$ (`hostH1`)**: `s` vertex-disjoint $6$-cycles joined to three hub
  vertices according to residue modulo $3$, together with cardinality, connectedness,
  $\{C_3, C_4\}$-freeness, minimum degree at least $3$, and cycle-permutation, dihedral, and
  per-cycle antipodal automorphisms.
- **Induced path bounds**: $P_{10}$-freeness (`not_isIndContained_pathGraph_ten_hostH1`) and the
  subtree diameter bound $\mathrm{diam}(T) \le 8$
  (`diam_le_eight_of_isTree_of_isIndContained_hostH1`).
- **Caterpillar criterion and two-hub normalization**: proof that any induced subtree containing a
  path through all three hubs is a caterpillar
  (`isCaterpillar_of_path_contains_all_hubs_hostH1`), and that any non-caterpillar induced subtree
  of diameter at least $7$ normalizes under a dihedral automorphism to contain hubs `0` and `1`
  while avoiding hub `2` (`exists_two_hubs_normalized_of_noncat_diam_ge_seven_hostH1`).

## Main declarations

- `HostH1Vert`, `hostH1`, `card_hostH1Vert`, `connected_hostH1`, `isC3C4Free_hostH1`,
  `three_le_minDegree_hostH1`, `isInG3Tilde_hostH1_of_not_isIndContained`.
- `hostH1PermIso`, `hostH1DihedralIso`, `hostH1AntipodalIso`.
- `hostH1_gap_between_hubs`, `not_isIndContained_pathGraph_ten_hostH1`,
  `diam_le_eight_of_isTree_of_isIndContained_hostH1`.
- `isCaterpillar_of_path_contains_all_hubs_hostH1`,
  `exists_two_hubs_normalized_of_noncat_diam_ge_seven_hostH1`.

## Source correspondence

- Section 2: construction of $H^{(1)}_s$, $P_{10}$-freeness
  and diameter bound, and three-hub caterpillar / two-hub normalization steps of Lemma 2.2.
- Section 2 (`main.tex` lines 3404–3419): membership of $H^{(1)}_s$ in the connected
  $\{C_3, C_4\}$-free minimum-degree-three class.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. The Host Graph Family $H^{(1)}_s$ and Its Symmetries -/

section HostH1

/-- Vertex carrier `(Fin s × ZMod 6) ⊕ ZMod 3` of $H^{(1)}_s$: `s` pairwise disjoint $6$-cycles
indexed by `Fin s × ZMod 6` together with three hub vertices indexed by `ZMod 3`. -/
abbrev HostH1Vert (s : ℕ) : Type := (Fin s × ZMod 6) ⊕ ZMod 3

/-- The host graph $H^{(1)}_s$ on `(Fin s × ZMod 6) ⊕ ZMod 3`, consisting of `s` disjoint
$6$-cycles `D_i` on `Fin s × ZMod 6` and three independent hub vertices `ZMod 3`, where `(i, j)`
is adjacent to hub `h` if and only if `(j : ZMod 3) = h`. -/
@[expose] def hostH1 (s : ℕ) : SimpleGraph (HostH1Vert s) where
  Adj
    | .inl (i, j), .inl (i', j') => i = i' ∧ (j' = j + 1 ∨ j = j' + 1)
    | .inl (_, j), .inr h | .inr h, .inl (_, j) => ZMod.cast j = h
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun ⟨hi, hj⟩ ↦ ⟨hi.symm, hj.symm⟩
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl
    | .inl (_, j) => fun ⟨_, hj⟩ ↦
      (by decide : ∀ x : ZMod 6, ¬ (x = x + 1 ∨ x = x + 1)) j hj
    | .inr _ => id

/-- Unapplied adjacency specification of `hostH1 s`. -/
theorem hostH1_def (s : ℕ) :
    (hostH1 s).Adj = fun x y ↦ match x, y with
      | .inl (i, j), .inl (i', j') => i = i' ∧ (j' = j + 1 ∨ j = j' + 1)
      | .inl (_, j), .inr h | .inr h, .inl (_, j) => ZMod.cast j = h
      | .inr _, .inr _ => False := rfl

/-- Cycle-to-cycle adjacency in `hostH1 s`. -/
@[simp, grind =]
theorem hostH1_adj_inl_inl {s : ℕ} {i i' : Fin s} {j j' : ZMod 6} :
    (hostH1 s).Adj (.inl (i, j)) (.inl (i', j')) ↔ i = i' ∧ (j' = j + 1 ∨ j = j' + 1) := Iff.rfl

/-- Cycle-to-hub adjacency in `hostH1 s`. -/
@[simp, grind =]
theorem hostH1_adj_inl_inr {s : ℕ} {i : Fin s} {j : ZMod 6} {h : ZMod 3} :
    (hostH1 s).Adj (.inl (i, j)) (.inr h) ↔ ZMod.cast j = h := Iff.rfl

/-- Hub-to-cycle adjacency in `hostH1 s`. -/
@[simp, grind =]
theorem hostH1_adj_inr_inl {s : ℕ} {h : ZMod 3} {i : Fin s} {j : ZMod 6} :
    (hostH1 s).Adj (.inr h) (.inl (i, j)) ↔ ZMod.cast j = h := Iff.rfl

/-- Hub vertices form an independent set in `hostH1 s`. -/
@[simp, grind =]
theorem hostH1_adj_inr_inr {s : ℕ} {h h' : ZMod 3} :
    (hostH1 s).Adj (.inr h) (.inr h') ↔ False := Iff.rfl

/-- Adjacency in `hostH1 s` is decidable. -/
instance instDecidableRelHostH1Adj (s : ℕ) : DecidableRel (hostH1 s).Adj
  | .inl (i, j), .inl (i', j') =>
    inferInstanceAs <| Decidable (i = i' ∧ (j' = j + 1 ∨ j = j' + 1))
  | .inl (_, j), .inr h | .inr h, .inl (_, j) =>
    inferInstanceAs <| Decidable (ZMod.cast j = h)
  | .inr _, .inr _ => isFalse id

/-- The vertex set `HostH1Vert s` has cardinality `6 * s + 3`. -/
theorem card_hostH1Vert (s : ℕ) : Fintype.card (HostH1Vert s) = 6 * s + 3 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]; omega

private lemma zmod6_cast_zero : (ZMod.cast (0 : ZMod 6) : ZMod 3) = 0 := by decide
private lemma zmod6_cast_one : (ZMod.cast (1 : ZMod 6) : ZMod 3) = 1 := by decide
private lemma zmod6_cast_two : (ZMod.cast (2 : ZMod 6) : ZMod 3) = 2 := by decide

/-- For every `s ≥ 1`, `hostH1 s` is connected. -/
theorem connected_hostH1 {s : ℕ} (hs : 1 ≤ s) : (hostH1 s).Connected := by
  let i₀ : Fin s := ⟨0, by omega⟩
  have hstep : ∀ (i : Fin s) (j : ZMod 6),
      (hostH1 s).Adj (.inl (i, j)) (.inl (i, j + 1)) := fun _ _ ↦ ⟨rfl, Or.inl rfl⟩
  have hreach_cycle : ∀ (i : Fin s) (j : ZMod 6),
      (hostH1 s).Reachable (.inl (i, 0)) (.inl (i, j)) := by
    intro i j
    fin_cases j
    · exact .refl _
    · exact (hstep i 0).reachable
    · exact (hstep i 0).reachable.trans (hstep i 1).reachable
    · exact (hstep i 0).reachable.trans ((hstep i 1).reachable.trans (hstep i 2).reachable)
    · exact ((hstep i 5).symm.reachable).trans ((hstep i 4).symm.reachable)
    · exact (hstep i 5).symm.reachable
  have hub0 : ∀ i : Fin s, (hostH1 s).Adj (.inr 0) (.inl (i, 0)) :=
    fun _ ↦ hostH1_adj_inr_inl.mpr zmod6_cast_zero
  have hub1 : (hostH1 s).Adj (.inl (i₀, 1)) (.inr 1) :=
    hostH1_adj_inl_inr.mpr zmod6_cast_one
  have hub2 : (hostH1 s).Adj (.inl (i₀, 2)) (.inr 2) :=
    hostH1_adj_inl_inr.mpr zmod6_cast_two
  have hreach_base : ∀ x : HostH1Vert s, (hostH1 s).Reachable (.inr 0) x := by
    rintro (⟨i, j⟩ | h)
    · exact (hub0 i).reachable.trans (hreach_cycle i j)
    · fin_cases h
      · exact .refl _
      · exact (hub0 i₀).reachable.trans ((hreach_cycle i₀ 1).trans hub1.reachable)
      · exact (hub0 i₀).reachable.trans ((hreach_cycle i₀ 2).trans hub2.reachable)
  exact ⟨fun x y ↦ (hreach_base x).symm.trans (hreach_base y)⟩

private def zmod6CycleAdj (j j' : ZMod 6) : Prop := j' = j + 1 ∨ j = j' + 1

private instance : DecidableRel zmod6CycleAdj :=
  fun j j' ↦ inferInstanceAs <| Decidable (j' = j + 1 ∨ j = j' + 1)

private lemma zmod6_adj_cases {a b : ZMod 6} (h : b = a + 1 ∨ a = b + 1) :
    b = a + 1 ∨ b = a - 1 := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by ring)

private lemma zmod6_no_c3 :
    ∀ a b c : ZMod 6, zmod6CycleAdj a b → zmod6CycleAdj b c → ¬ zmod6CycleAdj a c := by decide

private lemma zmod6_adj_cast_ne :
    ∀ a b : ZMod 6, zmod6CycleAdj a b → (ZMod.cast a : ZMod 3) ≠ ZMod.cast b := by decide

private lemma zmod6_no_c4 :
    ∀ a b x y : ZMod 6, a ≠ b → x ≠ y →
      zmod6CycleAdj a x → zmod6CycleAdj a y → zmod6CycleAdj b x → ¬ zmod6CycleAdj b y := by
  intro a b x y hab hxy hax hay hbx hby
  rcases zmod6_adj_cases hax with rfl | rfl <;> rcases zmod6_adj_cases hay with rfl | rfl
  · exact hxy rfl
  · revert a b hab hbx hby; decide
  · revert a b hab hbx hby; decide
  · exact hxy rfl

private lemma zmod6_no_hub_c4 :
    ∀ a b x : ZMod 6, a ≠ b → zmod6CycleAdj a x → zmod6CycleAdj b x →
      (ZMod.cast a : ZMod 3) ≠ ZMod.cast b := by decide

/-- For every `s : ℕ`, `hostH1 s` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_hostH1 (s : ℕ) : IsC3C4Free (hostH1 s) := by
  rw [isC3C4Free_iff_forall_adj]
  refine ⟨?_, ?_⟩
  · rintro (⟨i₁, j₁⟩ | h₁) (⟨i₂, j₂⟩ | h₂) (⟨i₃, j₃⟩ | h₃) hab hbc hac
    · exact zmod6_no_c3 j₁ j₂ j₃ (hostH1_adj_inl_inl.mp hab).2
        (hostH1_adj_inl_inl.mp hbc).2 (hostH1_adj_inl_inl.mp hac).2
    · exact zmod6_adj_cast_ne j₁ j₂ (hostH1_adj_inl_inl.mp hab).2
        ((hostH1_adj_inl_inr.mp hac).trans (hostH1_adj_inl_inr.mp hbc).symm)
    · exact zmod6_adj_cast_ne j₁ j₃ (hostH1_adj_inl_inl.mp hac).2
        ((hostH1_adj_inl_inr.mp hab).trans (hostH1_adj_inr_inl.mp hbc).symm)
    · exact hostH1_adj_inr_inr.mp hbc
    · exact zmod6_adj_cast_ne j₂ j₃ (hostH1_adj_inl_inl.mp hbc).2
        ((hostH1_adj_inr_inl.mp hab).trans (hostH1_adj_inr_inl.mp hac).symm)
    · exact hostH1_adj_inr_inr.mp hac
    · exact hostH1_adj_inr_inr.mp hab
    · exact hostH1_adj_inr_inr.mp hab
  · rintro (⟨iu, ju⟩ | hu) (⟨iv, jv⟩ | hv) (⟨ix, jx⟩ | hx) (⟨iy, jy⟩ | hy) huv hxy hux huy hvx hvy
    · obtain ⟨rfl, hx1⟩ := hostH1_adj_inl_inl.mp hux
      obtain ⟨rfl, hy1⟩ := hostH1_adj_inl_inl.mp huy
      obtain ⟨rfl, hx2⟩ := hostH1_adj_inl_inl.mp hvx
      exact zmod6_no_c4 ju jv jx jy (fun h ↦ huv (by simp [h])) (fun h ↦ hxy (by simp [h]))
        hx1 hy1 hx2 (hostH1_adj_inl_inl.mp hvy).2
    · obtain ⟨rfl, hx1⟩ := hostH1_adj_inl_inl.mp hux
      obtain ⟨rfl, hx2⟩ := hostH1_adj_inl_inl.mp hvx
      exact zmod6_no_hub_c4 ju jv jx (fun h ↦ huv (by simp [h])) hx1 hx2
        ((hostH1_adj_inl_inr.mp huy).trans (hostH1_adj_inl_inr.mp hvy).symm)
    · obtain ⟨rfl, hy1⟩ := hostH1_adj_inl_inl.mp huy
      obtain ⟨rfl, hy2⟩ := hostH1_adj_inl_inl.mp hvy
      exact zmod6_no_hub_c4 ju jv jy (fun h ↦ huv (by simp [h])) hy1 hy2
        ((hostH1_adj_inl_inr.mp hux).trans (hostH1_adj_inl_inr.mp hvx).symm)
    · exact hxy (congrArg Sum.inr
        ((hostH1_adj_inl_inr.mp hux).symm.trans (hostH1_adj_inl_inr.mp huy)))
    · obtain ⟨rfl, hx1⟩ := hostH1_adj_inl_inl.mp hux
      obtain ⟨rfl, hy1⟩ := hostH1_adj_inl_inl.mp huy
      exact zmod6_no_hub_c4 jx jy ju (fun h ↦ hxy (by simp [h])) hx1.symm hy1.symm
        ((hostH1_adj_inr_inl.mp hvx).trans (hostH1_adj_inr_inl.mp hvy).symm)
    · exact hostH1_adj_inr_inr.mp hvy
    · exact hostH1_adj_inr_inr.mp hvx
    · exact hostH1_adj_inr_inr.mp hvx
    · obtain ⟨rfl, hx2⟩ := hostH1_adj_inl_inl.mp hvx
      obtain ⟨rfl, hy2⟩ := hostH1_adj_inl_inl.mp hvy
      exact zmod6_no_hub_c4 jx jy jv (fun h ↦ hxy (by simp [h])) hx2.symm hy2.symm
        ((hostH1_adj_inr_inl.mp hux).trans (hostH1_adj_inr_inl.mp huy).symm)
    · exact hostH1_adj_inr_inr.mp huy
    · exact hostH1_adj_inr_inr.mp hux
    · exact hostH1_adj_inr_inr.mp hux
    · exact huv (congrArg Sum.inr
        ((hostH1_adj_inr_inl.mp hux).symm.trans (hostH1_adj_inr_inl.mp hvx)))
    · exact huv (congrArg Sum.inr
        ((hostH1_adj_inr_inl.mp hux).symm.trans (hostH1_adj_inr_inl.mp hvx)))
    · exact hostH1_adj_inr_inr.mp hux
    · exact hostH1_adj_inr_inr.mp hux

private lemma three_le_ncard_neighborSet_of_three_adj {V : Type*} {G : SimpleGraph V}
    {v a b c : V} [Finite (G.neighborSet v)] (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ (G.neighborSet v).ncard := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma exists_zmod6_antipodal_cast (h : ZMod 3) :
    ∃ j₀ : ZMod 6, ZMod.cast j₀ = h ∧ ZMod.cast (j₀ + 3) = h ∧ j₀ ≠ j₀ + 3 := by
  revert h; decide

/-- For every `s ≥ 2`, `hostH1 s` has minimum degree at least `3`. -/
theorem three_le_minDegree_hostH1 {s : ℕ} (hs : 2 ≤ s) : 3 ≤ (hostH1 s).minDegree := by
  rw [three_le_minDegree_iff_ncard_neighborSet]
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  rintro (⟨i, j⟩ | h)
  · refine three_le_ncard_neighborSet_of_three_adj
      (a := .inl (i, j + 1)) (b := .inl (i, j - 1)) (c := .inr (ZMod.cast j))
      (hostH1_adj_inl_inl.mpr ⟨rfl, Or.inl rfl⟩)
      (hostH1_adj_inl_inl.mpr ⟨rfl, Or.inr (by ring)⟩)
      (hostH1_adj_inl_inr.mpr rfl) ?_ (by simp) (by simp)
    simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    revert j; decide
  · obtain ⟨j₀, hj₀, hj3, hne3⟩ := exists_zmod6_antipodal_cast h
    exact three_le_ncard_neighborSet_of_three_adj
      (a := .inl (i₀, j₀)) (b := .inl (i₀, j₀ + 3)) (c := .inl (i₁, j₀))
      (hostH1_adj_inr_inl.mpr hj₀) (hostH1_adj_inr_inl.mpr hj3) (hostH1_adj_inr_inl.mpr hj₀)
      (by simp [hne3]) (by simp [hi01]) (by simp [hi01])

/-- If `2 ≤ s` and `¬ (H ⊴ hostH1 s)`, then `hostH1 s` belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
theorem isInG3Tilde_hostH1_of_not_isIndContained {W : Type*} {H : SimpleGraph W} {s : ℕ}
    (hs : 2 ≤ s) (hfree : ¬ (H ⊴ hostH1 s)) : IsInG3Tilde (hostH1 s) H :=
  isInG3Tilde_iff_minDegree.mpr
    ⟨connected_hostH1 (by omega), isC3C4Free_hostH1 s, hfree, three_le_minDegree_hostH1 hs⟩

/-- Permuting the `s` $6$-cycles via `σ : Equiv.Perm (Fin s)` induces a graph automorphism of
`hostH1 s`. -/
def hostH1PermIso {s : ℕ} (σ : Equiv.Perm (Fin s)) : hostH1 s ≃g hostH1 s where
  toEquiv := Equiv.sumCongr (Equiv.prodCongrLeft fun _ ↦ σ) (Equiv.refl (ZMod 3))
  map_rel_iff' := by
    rintro (⟨i, j⟩ | h) (⟨i', j'⟩ | h') <;> simp [σ.injective.eq_iff]

/-- Evaluation of `hostH1PermIso` on a cycle vertex. -/
@[simp]
theorem hostH1PermIso_apply_inl {s : ℕ} (σ : Equiv.Perm (Fin s)) (i : Fin s) (j : ZMod 6) :
    hostH1PermIso σ (.inl (i, j)) = .inl (σ i, j) := by rfl

/-- Evaluation of `hostH1PermIso` on a hub vertex. -/
@[simp]
theorem hostH1PermIso_apply_inr {s : ℕ} (σ : Equiv.Perm (Fin s)) (h : ZMod 3) :
    hostH1PermIso σ (.inr h) = .inr h := by rfl

/-- Simultaneous dihedral action `j ↦ (if neg then -j else j) + c` on all $6$-cycles and
`h ↦ (if neg then -h else h) + cast c` on the three hubs is a graph automorphism of `hostH1 s`. -/
def hostH1DihedralIso (s : ℕ) (neg : Bool) (c : ZMod 6) : hostH1 s ≃g hostH1 s where
  toFun
    | .inl (i, j) => .inl (i, (if neg then -j else j) + c)
    | .inr h => .inr ((if neg then -h else h) + ZMod.cast c)
  invFun
    | .inl (i, j) => .inl (i, if neg then -(j - c) else j - c)
    | .inr h => .inr (if neg then -(h - ZMod.cast c) else h - ZMod.cast c)
  left_inv
    | .inl (_, j) => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      cases neg <;> dsimp <;> ring
    | .inr h => by
      simp only [Sum.inr.injEq]
      cases neg <;> dsimp <;> ring
  right_inv
    | .inl (_, j) => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      cases neg <;> dsimp <;> ring
    | .inr h => by
      simp only [Sum.inr.injEq]
      cases neg <;> dsimp <;> ring
  map_rel_iff' := by
    have hstep0 : ∀ (b : Bool) (j j' : ZMod 6),
        (((if b then -j' else j') = (if b then -j else j) + 1 ∨
          (if b then -j else j) = (if b then -j' else j') + 1) ↔
          (j' = j + 1 ∨ j = j' + 1)) := by decide
    have hstep : ∀ j j' : ZMod 6,
        (((if neg then -j' else j') + c = ((if neg then -j else j) + c) + 1 ∨
          (if neg then -j else j) + c = ((if neg then -j' else j') + c) + 1) ↔
          (j' = j + 1 ∨ j = j' + 1)) := fun j j' ↦ by
      have cancel : ∀ x y : ZMod 6, (x + c = (y + c) + 1 ↔ x = y + 1) := fun x y ↦ by
        rw [add_right_comm y c 1, add_left_inj]
      rw [cancel, cancel]
      exact hstep0 neg j j'
    have hcast : ∀ (j : ZMod 6) (h : ZMod 3),
        (ZMod.cast ((if neg then -j else j) + c) = (if neg then -h else h) + ZMod.cast c ↔
          ZMod.cast j = h) := by
      revert neg c; decide
    rintro (⟨i, j⟩ | h) (⟨i', j'⟩ | h') <;> dsimp only [Equiv.coe_fn_mk]
    · rw [hostH1_adj_inl_inl, hostH1_adj_inl_inl]
      exact and_congr_right fun _ ↦ hstep j j'
    · rw [hostH1_adj_inl_inr, hostH1_adj_inl_inr]
      exact hcast j h'
    · rw [hostH1_adj_inr_inl, hostH1_adj_inr_inl]
      exact hcast j' h
    · exact Iff.rfl

/-- Evaluation of `hostH1DihedralIso` on a cycle vertex. -/
@[simp]
theorem hostH1DihedralIso_apply_inl (s : ℕ) (neg : Bool) (c : ZMod 6) (i : Fin s) (j : ZMod 6) :
    hostH1DihedralIso s neg c (.inl (i, j)) = .inl (i, (if neg then -j else j) + c) := by rfl

/-- Evaluation of `hostH1DihedralIso` on a hub vertex. -/
@[simp]
theorem hostH1DihedralIso_apply_inr (s : ℕ) (neg : Bool) (c : ZMod 6) (h : ZMod 3) :
    hostH1DihedralIso s neg c (.inr h) = .inr ((if neg then -h else h) + ZMod.cast c) := by rfl

/-- Swapping antipodal vertices `(i₀, j) ↔ (i₀, j + 3)` within a single cycle `i₀` while fixing
all other cycles and hubs is a graph automorphism of `hostH1 s`. -/
def hostH1AntipodalIso {s : ℕ} (i₀ : Fin s) : hostH1 s ≃g hostH1 s where
  toFun
    | .inl (i, j) => .inl (i, if i = i₀ then j + 3 else j)
    | .inr h => .inr h
  invFun
    | .inl (i, j) => .inl (i, if i = i₀ then j + 3 else j)
    | .inr h => .inr h
  left_inv
    | .inl (i, j) => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      split_ifs
      · revert j; decide
      · rfl
    | .inr _ => rfl
  right_inv
    | .inl (i, j) => by
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      split_ifs
      · revert j; decide
      · rfl
    | .inr _ => rfl
  map_rel_iff' := by
    have hadd3_adj : ∀ j j' : ZMod 6,
        ((j' + 3 = (j + 3) + 1 ∨ j + 3 = (j' + 3) + 1) ↔ (j' = j + 1 ∨ j = j' + 1)) := by decide
    have hadd3_cast : ∀ j : ZMod 6, (ZMod.cast (j + 3) : ZMod 3) = ZMod.cast j := by decide
    rintro (⟨i, j⟩ | h) (⟨i', j'⟩ | h')
    · dsimp only [Equiv.coe_fn_mk]
      rw [hostH1_adj_inl_inl, hostH1_adj_inl_inl]
      refine and_congr_right fun hii' ↦ ?_
      subst hii'
      split_ifs
      · exact hadd3_adj j j'
      · exact Iff.rfl
    · dsimp only [Equiv.coe_fn_mk]
      rw [hostH1_adj_inl_inr, hostH1_adj_inl_inr]
      split_ifs
      · rw [hadd3_cast]
      · exact Iff.rfl
    · dsimp only [Equiv.coe_fn_mk]
      rw [hostH1_adj_inr_inl, hostH1_adj_inr_inl]
      split_ifs
      · rw [hadd3_cast]
      · exact Iff.rfl
    · exact Iff.rfl

/-- Evaluation of `hostH1AntipodalIso` on a cycle vertex. -/
@[simp]
theorem hostH1AntipodalIso_apply_inl {s : ℕ} (i₀ i : Fin s) (j : ZMod 6) :
    hostH1AntipodalIso i₀ (.inl (i, j)) = .inl (i, if i = i₀ then j + 3 else j) := by rfl

/-- Evaluation of `hostH1AntipodalIso` on a hub vertex. -/
@[simp]
theorem hostH1AntipodalIso_apply_inr {s : ℕ} (i₀ : Fin s) (h : ZMod 3) :
    hostH1AntipodalIso i₀ (.inr h) = .inr h := by rfl

end HostH1

/-! ### 2. Induced Path Bounds and Two-Hub Normalization in $H^{(1)}_s$ -/

section HostH1PathBounds

private lemma zmod6_no_induced_six :
    ∀ g : Fin 6 → ZMod 6, Function.Injective g →
      (∀ i : Fin 5, g i.succ = g i.castSucc + 1 ∨ g i.castSucc = g i.succ + 1) →
      g 5 = g 0 + 1 ∨ g 0 = g 5 + 1 := by
  intro g hinj hadj
  have h01 := zmod6_adj_cases (hadj 0)
  have h12 := zmod6_adj_cases (hadj 1)
  have h23 := zmod6_adj_cases (hadj 2)
  have h34 := zmod6_adj_cases (hadj 3)
  have h45 := zmod6_adj_cases (hadj 4)
  have hne02 : g 0 ≠ g 2 := hinj.ne (by decide)
  have hne13 : g 1 ≠ g 3 := hinj.ne (by decide)
  have hne24 : g 2 ≠ g 4 := hinj.ne (by decide)
  have hne35 : g 3 ≠ g 5 := hinj.ne (by decide)
  have hcheck : ∀ a b c d e f : ZMod 6,
      (b = a + 1 ∨ b = a - 1) → (c = b + 1 ∨ c = b - 1) →
      (d = c + 1 ∨ d = c - 1) → (e = d + 1 ∨ e = d - 1) →
      (f = e + 1 ∨ f = e - 1) →
      a ≠ c → b ≠ d → c ≠ e → d ≠ f →
      f = a + 1 ∨ a = f + 1 := by
    intro a b c d e f h1 h2 h3 h4 h5 hac hbd hce hdf
    rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rcases h3 with rfl | rfl
        · rcases h4 with rfl | rfl
          · rcases h5 with rfl | rfl
            · right; clear hac hbd hce hdf; revert a; decide
            · exact False.elim (hdf (by ring))
          · exact False.elim (hce (by ring))
        · exact False.elim (hbd (by ring))
      · exact False.elim (hac (by ring))
    · rcases h2 with rfl | rfl
      · exact False.elim (hac (by ring))
      · rcases h3 with rfl | rfl
        · exact False.elim (hbd (by ring))
        · rcases h4 with rfl | rfl
          · exact False.elim (hce (by ring))
          · rcases h5 with rfl | rfl
            · exact False.elim (hdf (by ring))
            · left; clear hac hbd hce hdf; revert a; decide
  exact hcheck (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) h01 h12 h23 h34 h45 hne02 hne13 hne24 hne35

/-- Any induced path in `hostH1 s` that avoids all three hub vertices has order at most `5`. -/
private lemma induced_path_no_hub_le_five {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) (hno : ∀ t : Fin k, ∀ h : ZMod 3, u t ≠ .inr h) :
    k ≤ 5 := by
  by_contra! hk
  have getCycle : ∀ t : Fin k, ∃ p : Fin s × ZMod 6, u t = .inl p := fun t ↦ by
    rcases ht : u t with p | h
    · exact ⟨p, rfl⟩
    · exact False.elim (hno t h ht)
  choose p hp using getCycle
  have hsame : ∀ t : Fin k, (p t).1 = (p ⟨0, by omega⟩).1 := fun ⟨m, hm⟩ ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hadj : (hostH1 s).Adj (u ⟨m, by omega⟩) (u ⟨m + 1, hm⟩) := hu.adj_succ hm
      rw [hp, hp, hostH1_adj_inl_inl] at hadj
      exact hadj.1.symm.trans (ih (by omega))
  let g : Fin 6 → ZMod 6 := fun t ↦ (p ⟨t.1, by omega⟩).2
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hpeq : p ⟨a.1, by omega⟩ = p ⟨b.1, by omega⟩ :=
      Prod.ext ((hsame _).trans (hsame _).symm) hab
    have hueq : u ⟨a.1, by omega⟩ = u ⟨b.1, by omega⟩ := by rw [hp, hp, hpeq]
    have hinj := hu.injective hueq
    simp only [Fin.mk.injEq] at hinj
    exact Fin.ext hinj
  have h05 : g 5 = g 0 + 1 ∨ g 0 = g 5 + 1 := by
    refine zmod6_no_induced_six g hg_inj fun i ↦ ?_
    have hadj := hu.adj_succ (i := i.1) (by omega)
    rw [hp, hp, hostH1_adj_inl_inl] at hadj
    exact hadj.2
  have hadj05 : (hostH1 s).Adj (u ⟨0, by omega⟩) (u ⟨5, by omega⟩) := by
    rw [hp, hp, hostH1_adj_inl_inl]
    exact ⟨(hsame ⟨5, by omega⟩).symm, h05⟩
  exact hu.not_adj_of_add_two_le (i := ⟨0, by omega⟩) (j := ⟨5, by omega⟩) (by dsimp; omega) hadj05

private lemma hostH1_induced_path_from_hub_le_four {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) (hk : 1 ≤ k) {h₀ : ZMod 3}
    (h0 : u ⟨0, by omega⟩ = .inr h₀)
    (hno : ∀ t : Fin k, 0 < t.1 → ∀ h : ZMod 3, u t ≠ .inr h) : k ≤ 4 := by
  by_contra! h5
  have getCycle : ∀ t : Fin 4, ∃ p : Fin s × ZMod 6, u ⟨t.1 + 1, by omega⟩ = .inl p := fun t ↦ by
    rcases ht : u ⟨t.1 + 1, by omega⟩ with p | h
    · exact ⟨p, rfl⟩
    · exact False.elim (hno ⟨t.1 + 1, by omega⟩ (by dsimp; omega) h ht)
  choose p hp using getCycle
  have hp0 : u ⟨1, by omega⟩ = .inl (p 0) := by simpa using hp 0
  have hp1 : u ⟨2, by omega⟩ = .inl (p 1) := by simpa using hp 1
  have hp2 : u ⟨3, by omega⟩ = .inl (p 2) := by simpa using hp 2
  have hp3 : u ⟨4, by omega⟩ = .inl (p 3) := by simpa using hp 3
  have hcast0 : (ZMod.cast (p 0).2 : ZMod 3) = h₀ := by
    have hadj := hu.adj_succ (i := 0) (by omega)
    rw [h0, hp0, hostH1_adj_inr_inl] at hadj; exact hadj
  have h01 := hu.adj_succ (i := 1) (by omega)
  rw [hp0, hp1, hostH1_adj_inl_inl] at h01
  have h12 := hu.adj_succ (i := 2) (by omega)
  rw [hp1, hp2, hostH1_adj_inl_inl] at h12
  have h23 := hu.adj_succ (i := 3) (by omega)
  rw [hp2, hp3, hostH1_adj_inl_inl] at h23
  have hne02 : (p 0).2 ≠ (p 2).2 := fun heq ↦ by
    have hpeq : p 0 = p 2 := Prod.ext (h01.1.trans h12.1) heq
    have := hu.injective (by rw [hp0, hp2, hpeq] : u ⟨1, by omega⟩ = u ⟨3, by omega⟩)
    simp at this
  have hne13 : (p 1).2 ≠ (p 3).2 := fun heq ↦ by
    have hpeq : p 1 = p 3 := Prod.ext (h12.1.trans h23.1) heq
    have := hu.injective (by rw [hp1, hp3, hpeq] : u ⟨2, by omega⟩ = u ⟨4, by omega⟩)
    simp at this
  have hcast3 : (ZMod.cast (p 3).2 : ZMod 3) = h₀ := by
    have h3 : (p 3).2 = (p 0).2 + 3 := by
      have aux : ∀ a b c d : ZMod 6, (b = a + 1 ∨ b = a - 1) → (c = b + 1 ∨ c = b - 1) →
          (d = c + 1 ∨ d = c - 1) → a ≠ c → b ≠ d → d = a + 3 := by
        intro a b c d h1 h2 h3 hac hbd
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
          (revert a hac hbd; decide)
      exact aux (p 0).2 (p 1).2 (p 2).2 (p 3).2
        (zmod6_adj_cases h01.2) (zmod6_adj_cases h12.2) (zmod6_adj_cases h23.2) hne02 hne13
    rw [h3, ← hcast0]
    generalize (p 0).2 = j₀
    revert j₀; decide
  have hadj04 : (hostH1 s).Adj (u ⟨0, by omega⟩) (u ⟨4, by omega⟩) := by
    rw [h0, hp3, hostH1_adj_inr_inl]; exact hcast3
  exact hu.not_adj_of_add_two_le (i := ⟨0, by omega⟩) (j := ⟨4, by omega⟩) (by dsimp; omega) hadj04

/-- Starting at a hub `h₀` when another hub `h₁ ≠ h₀` also occurs earlier in the induced path, a
hub-free tail beyond `h₀` has at most `2` cycle vertices (i.e. `m ≤ 3` including `h₀`). -/
private lemma hostH1_tail_two_hubs_le_three {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) {a m : ℕ} (ham : a + m ≤ k) (hm1 : 1 ≤ m)
    {h₀ h₁ : ZMod 3} (hh : h₀ ≠ h₁) (ha : u ⟨a, by omega⟩ = .inr h₀)
    (hb : ∃ t : Fin k, t.1 < a ∧ u t = .inr h₁)
    (hno : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r < m), ∀ h : ZMod 3, u ⟨a + r, by omega⟩ ≠ .inr h) :
    m ≤ 3 := by
  by_contra! hm
  obtain ⟨t, htlt, ht⟩ := hb
  have getC : ∀ r : Fin 3, ∃ p : Fin s × ZMod 6, u ⟨a + (r.1 + 1), by omega⟩ = .inl p := fun r ↦ by
    rcases hr : u ⟨a + (r.1 + 1), by omega⟩ with p | h
    · exact ⟨p, rfl⟩
    · exact False.elim (hno (r.1 + 1) (by omega) (by omega) h hr)
  choose p hp using getC
  have hp0 : u ⟨a + 1, by omega⟩ = .inl (p 0) := by simpa using hp 0
  have hp1 : u ⟨a + 2, by omega⟩ = .inl (p 1) := by convert hp 1 using 2
  have hp2 : u ⟨a + 3, by omega⟩ = .inl (p 2) := by convert hp 2 using 2
  have hcast0 : (ZMod.cast (p 0).2 : ZMod 3) = h₀ := by
    have hadj := hu.adj_succ (i := a) (by omega)
    rw [ha, hp0, hostH1_adj_inr_inl] at hadj; exact hadj
  have h01 : (hostH1 s).Adj (.inl (p 0)) (.inl (p 1)) := by
    have h := hu.adj_succ (i := a + 1) (by omega)
    have h2 : u ⟨a + 1 + 1, by omega⟩ = .inl (p 1) := by convert hp1 using 2
    rwa [hp0, h2] at h
  rw [hostH1_adj_inl_inl] at h01
  have h12 : (hostH1 s).Adj (.inl (p 1)) (.inl (p 2)) := by
    have h := hu.adj_succ (i := a + 2) (by omega)
    have h3 : u ⟨a + 2 + 1, by omega⟩ = .inl (p 2) := by convert hp2 using 2
    rwa [hp1, h3] at h
  rw [hostH1_adj_inl_inl] at h12
  have hne02 : (p 0).2 ≠ (p 2).2 := fun heq ↦ by
    have hpeq : p 0 = p 2 := Prod.ext (h01.1.trans h12.1) heq
    have := hu.injective (by rw [hp0, hp2, hpeq] :
      u ⟨a + 1, by omega⟩ = u ⟨a + 3, by omega⟩)
    simp at this
  have hhit : (ZMod.cast (p 1).2 : ZMod 3) = h₁ ∨ (ZMod.cast (p 2).2 : ZMod 3) = h₁ := by
    have aux : ∀ a b c : ZMod 6, ∀ x y : ZMod 3, x ≠ y → (ZMod.cast a : ZMod 3) = x →
        (b = a + 1 ∨ b = a - 1) → (c = b + 1 ∨ c = b - 1) → a ≠ c →
        (ZMod.cast b : ZMod 3) = y ∨ (ZMod.cast c : ZMod 3) = y := by
      intro a b c x y hxy hx hba hcb hac
      subst hx
      rcases hba with rfl | rfl <;> rcases hcb with rfl | rfl <;>
        (revert a y hxy hac; decide)
    exact aux (p 0).2 (p 1).2 (p 2).2 h₀ h₁ hh hcast0
      (zmod6_adj_cases h01.2) (zmod6_adj_cases h12.2) hne02
  rcases hhit with hc1 | hc2
  · have hadj : (hostH1 s).Adj (u t) (u ⟨a + 2, by omega⟩) := by
      rw [ht, hp1, hostH1_adj_inr_inl]; exact hc1
    exact hu.not_adj_of_add_two_le (i := t) (j := ⟨a + 2, by omega⟩) (by dsimp; omega) hadj
  · have hadj : (hostH1 s).Adj (u t) (u ⟨a + 3, by omega⟩) := by
      rw [ht, hp2, hostH1_adj_inr_inl]; exact hc2
    exact hu.not_adj_of_add_two_le (i := t) (j := ⟨a + 3, by omega⟩) (by dsimp; omega) hadj

/-- Between two hubs `h₁` and `h₂` appearing at indices `a < b` of an induced path sequence in
`hostH1 s` with no hub strictly between them, `b - a ≤ 4`, and if the third hub `h₃` also occurs
anywhere in the path, then `b - a ≤ 3`. -/
lemma hostH1_gap_between_hubs {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) {a b : ℕ} (hab : a < b) (hbk : b < k)
    {h₁ h₂ : ZMod 3} (ha : u ⟨a, by omega⟩ = .inr h₁) (hb : u ⟨b, hbk⟩ = .inr h₂)
    (hno : ∀ (r : ℕ) (_ : a < r) (_ : r < b), ∀ h : ZMod 3, u ⟨r, by omega⟩ ≠ .inr h) :
    b - a ≤ 4 ∧ ((∃ t : Fin k, ∃ h₃ : ZMod 3, h₃ ≠ h₁ ∧ h₃ ≠ h₂ ∧ u t = .inr h₃) →
      b - a ≤ 3) := by
  have h12 : h₁ ≠ h₂ := fun heq ↦ by
    have := hu.injective (ha.trans (heq ▸ hb.symm))
    simp at this; omega
  have hle4 : b - a ≤ 4 := by
    have hsub := hu.subseq (a := a) (m := b - a) (by omega)
    have h4 := hostH1_induced_path_from_hub_le_four hsub (by omega) (h₀ := h₁)
      (by simpa using ha) (fun t ht h ↦ hno (a + t.1) (by omega) (by omega) h)
    omega
  refine ⟨hle4, fun ⟨t, h₃, h31, h32, ht⟩ ↦ ?_⟩
  by_contra! hge4
  have hba : b = a + 4 := by omega
  have getC : ∀ r : Fin 3, ∃ p : Fin s × ZMod 6, u ⟨a + (r.1 + 1), by omega⟩ = .inl p := fun r ↦ by
    rcases hr : u ⟨a + (r.1 + 1), by omega⟩ with p | h
    · exact ⟨p, rfl⟩
    · exact False.elim (hno (a + (r.1 + 1)) (by omega) (by omega) h hr)
  choose p hp using getC
  have hp0 : u ⟨a + 1, by omega⟩ = .inl (p 0) := by simpa using hp 0
  have hp1 : u ⟨a + 2, by omega⟩ = .inl (p 1) := by convert hp 1 using 2
  have hp2 : u ⟨a + 3, by omega⟩ = .inl (p 2) := by convert hp 2 using 2
  have hc0 : (ZMod.cast (p 0).2 : ZMod 3) = h₁ := by
    have h := hu.adj_succ (i := a) (by omega)
    rw [ha, hp0, hostH1_adj_inr_inl] at h; exact h
  have hc2 : (ZMod.cast (p 2).2 : ZMod 3) = h₂ := by
    have h := hu.adj_succ (i := a + 3) (by omega)
    have hb' : u ⟨a + 3 + 1, by omega⟩ = .inr h₂ := by
      convert hb using 2; ext; dsimp; omega
    rw [hp2, hb', hostH1_adj_inl_inr] at h; exact h
  have h01 : (hostH1 s).Adj (.inl (p 0)) (.inl (p 1)) := by
    have h := hu.adj_succ (i := a + 1) (by omega)
    have h2 : u ⟨a + 1 + 1, by omega⟩ = .inl (p 1) := by convert hp1 using 2
    rwa [hp0, h2] at h
  rw [hostH1_adj_inl_inl] at h01
  have h12' : (hostH1 s).Adj (.inl (p 1)) (.inl (p 2)) := by
    have h := hu.adj_succ (i := a + 2) (by omega)
    have h3 : u ⟨a + 2 + 1, by omega⟩ = .inl (p 2) := by convert hp2 using 2
    rwa [hp1, h3] at h
  rw [hostH1_adj_inl_inl] at h12'
  have hc1 : (ZMod.cast (p 1).2 : ZMod 3) = h₃ := by
    have aux : ∀ x y z : ZMod 6, ∀ u₁ u₂ u₃ : ZMod 3, u₁ ≠ u₂ → u₃ ≠ u₁ → u₃ ≠ u₂ →
        (ZMod.cast x : ZMod 3) = u₁ → (ZMod.cast z : ZMod 3) = u₂ →
        (y = x + 1 ∨ y = x - 1) → (z = y + 1 ∨ z = y - 1) →
        (ZMod.cast y : ZMod 3) = u₃ := by
      intro x y z u₁ u₂ u₃ hu12 hu31 hu32 hcx hcz hyx hzy
      subst hcx; subst hcz
      rcases hyx with rfl | rfl <;> rcases hzy with rfl | rfl <;>
        (revert x u₃ hu12 hu31 hu32; decide)
    exact aux (p 0).2 (p 1).2 (p 2).2 h₁ h₂ h₃ h12 h31 h32 hc0 hc2
      (zmod6_adj_cases h01.2) (zmod6_adj_cases h12'.2)
  have hadj : (hostH1 s).Adj (u t) (u ⟨a + 2, by omega⟩) := by
    rw [ht, hp1, hostH1_adj_inr_inl]; exact hc1
  have hdist : t.1 + 1 = a + 2 ∨ a + 2 + 1 = t.1 := (hu.adj_iff t ⟨a + 2, by omega⟩).mp hadj
  have ht_not : t.1 ≠ a + 1 ∧ t.1 ≠ a + 3 :=
    ⟨fun heq ↦ hno (a + 1) (by omega) (by omega) h₃ (by convert ht using 2; ext; dsimp; omega),
     fun heq ↦ hno (a + 3) (by omega) (by omega) h₃ (by convert ht using 2; ext; dsimp; omega)⟩
  omega

/-- If all three hubs appear in `u`, then a hub-free tail after the last hub has at most `1` cycle
vertex (i.e. `m ≤ 2` including the last hub). -/
private lemma hostH1_tail_three_hubs_le_two {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) {a m : ℕ} (ham : a + m ≤ k) (hm1 : 1 ≤ m)
    {h₀ h₁ h₂ : ZMod 3} (h01 : h₀ ≠ h₁) (h02 : h₀ ≠ h₂) (h12 : h₁ ≠ h₂)
    (ha : u ⟨a, by omega⟩ = .inr h₀)
    (hb₁ : ∃ t : Fin k, t.1 < a ∧ u t = .inr h₁)
    (hb₂ : ∃ t : Fin k, t.1 < a ∧ u t = .inr h₂)
    (hno : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r < m), ∀ h : ZMod 3, u ⟨a + r, by omega⟩ ≠ .inr h) :
    m ≤ 2 := by
  by_contra! hm
  obtain ⟨t₁, ht₁lt, ht₁⟩ := hb₁
  obtain ⟨t₂, ht₂lt, ht₂⟩ := hb₂
  have getC : ∀ r : Fin 2, ∃ p : Fin s × ZMod 6, u ⟨a + (r.1 + 1), by omega⟩ = .inl p := fun r ↦ by
    rcases hr : u ⟨a + (r.1 + 1), by omega⟩ with p | h
    · exact ⟨p, rfl⟩
    · exact False.elim (hno (r.1 + 1) (by omega) (by omega) h hr)
  choose p hp using getC
  have hp0 : u ⟨a + 1, by omega⟩ = .inl (p 0) := by simpa using hp 0
  have hp1 : u ⟨a + 2, by omega⟩ = .inl (p 1) := by convert hp 1 using 2
  have hc0 : (ZMod.cast (p 0).2 : ZMod 3) = h₀ := by
    have h := hu.adj_succ (i := a) (by omega)
    rw [ha, hp0, hostH1_adj_inr_inl] at h; exact h
  have hstep : (hostH1 s).Adj (.inl (p 0)) (.inl (p 1)) := by
    have h := hu.adj_succ (i := a + 1) (by omega)
    have h2 : u ⟨a + 1 + 1, by omega⟩ = .inl (p 1) := by convert hp1 using 2
    rwa [hp0, h2] at h
  rw [hostH1_adj_inl_inl] at hstep
  have hhit : (ZMod.cast (p 1).2 : ZMod 3) = h₁ ∨ (ZMod.cast (p 1).2 : ZMod 3) = h₂ := by
    have aux : ∀ x y : ZMod 6, ∀ u₀ u₁ u₂ : ZMod 3, u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ →
        (ZMod.cast x : ZMod 3) = u₀ → (y = x + 1 ∨ y = x - 1) →
        (ZMod.cast y : ZMod 3) = u₁ ∨ (ZMod.cast y : ZMod 3) = u₂ := by
      intro x y u₀ u₁ u₂ hu01 hu02 hu12 hcx hyx
      subst hcx
      rcases hyx with rfl | rfl <;> (revert x u₁ u₂ hu01 hu02 hu12; decide)
    exact aux (p 0).2 (p 1).2 h₀ h₁ h₂ h01 h02 h12 hc0 (zmod6_adj_cases hstep.2)
  rcases hhit with hc1 | hc2
  · have hadj : (hostH1 s).Adj (u t₁) (u ⟨a + 2, by omega⟩) := by
      rw [ht₁, hp1, hostH1_adj_inr_inl]; exact hc1
    exact hu.not_adj_of_add_two_le (i := t₁) (j := ⟨a + 2, by omega⟩) (by dsimp; omega) hadj
  · have hadj : (hostH1 s).Adj (u t₂) (u ⟨a + 2, by omega⟩) := by
      rw [ht₂, hp1, hostH1_adj_inr_inl]; exact hc2
    exact hu.not_adj_of_add_two_le (i := t₂) (j := ⟨a + 2, by omega⟩) (by dsimp; omega) hadj

/-- Every induced path sequence in `hostH1 s` has order at most `9`. -/
private lemma induced_path_le_nine_hostH1 {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) : k ≤ 9 := by
  classical
  let H : Finset (Fin k) := Finset.univ.filter (fun t ↦ ∃ h : ZMod 3, u t = .inr h)
  have hH_card : H.card ≤ 3 := by
    let f : Fin k → Option (ZMod 3) := fun t ↦ match u t with | .inl _ => none | .inr h => some h
    have hinj : Set.InjOn f H := by
      intro a ha b hb hab
      obtain ⟨h₁, ha₁⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨h₂, hb₂⟩ := (Finset.mem_filter.mp hb).2
      simp only [f, ha₁, hb₂, Option.some.injEq] at hab
      exact hu.injective (ha₁.trans (hab ▸ hb₂.symm))
    have hsub : H.image f ⊆ (Finset.univ : Finset (ZMod 3)).image some := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h, hh⟩ := (Finset.mem_filter.mp ht).2
      exact Finset.mem_image.mpr ⟨h, Finset.mem_univ h, by simp [f, hh]⟩
    calc H.card = (H.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (ZMod 3)).image some).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (ZMod 3)).card := Finset.card_image_le
      _ = 3 := by decide
  have hmemH : ∀ t : Fin k, t ∈ H ↔ ∃ h : ZMod 3, u t = .inr h := fun t ↦ by simp [H]
  have hno_of_notMem : ∀ {t : Fin k}, t ∉ H → ∀ h : ZMod 3, u t ≠ .inr h := fun {t} ht h hh ↦
    ht ((hmemH t).mpr ⟨h, hh⟩)
  have hcard_cases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 := by omega
  rcases hcard_cases with h0 | h1 | h2 | h3
  · have hno : ∀ t : Fin k, ∀ h : ZMod 3, u t ≠ .inr h := fun t ↦
      hno_of_notMem (by rw [Finset.card_eq_zero.mp h0]; simp)
    exact (induced_path_no_hub_le_five hu hno).trans (by decide)
  · obtain ⟨a, haH⟩ := Finset.card_eq_one.mp h1
    obtain ⟨h₀, ha₀⟩ := (hmemH a).mp (by rw [haH]; simp)
    have hno_ne : ∀ t : Fin k, t ≠ a → ∀ h : ZMod 3, u t ≠ .inr h := fun t ht ↦
      hno_of_notMem (by rw [haH]; simpa using ht)
    have hka : a.1 < k := a.2
    have hR := hostH1_induced_path_from_hub_le_four (hu.subseq (a := a.1) (m := k - a.1) (by omega))
      (by omega) (h₀ := h₀) (by simpa using ha₀)
      (fun t ht h ↦ by
        have htlt : t.1 < k - a.1 := t.2
        exact hno_ne ⟨a.1 + t.1, by omega⟩
          (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) h)
    have hL := hostH1_induced_path_from_hub_le_four
      (hu.comp_rev.subseq (a := k - 1 - a.1) (m := a.1 + 1) (by omega)) (by omega) (h₀ := h₀)
      (by
        simp only [Function.comp_apply, Fin.rev]
        convert ha₀ using 2; ext; dsimp; omega)
      (fun t ht h ↦ by
        simp only [Function.comp_apply, Fin.rev]
        exact hno_ne _ (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) h)
    omega
  · obtain ⟨a, b, hab, hH⟩ := Finset.card_eq_two.mp h2
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm (by rw [Finset.pair_comm]; exact hH)
        (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hab (Fin.ext h.symm)))
    obtain ⟨h₁, ha₁⟩ := (hmemH a).mp (by rw [hH]; simp)
    obtain ⟨h₂, hb₂⟩ := (hmemH b).mp (by rw [hH]; simp)
    have hh12 : h₁ ≠ h₂ := fun heq ↦ hab (hu.injective (ha₁.trans (heq ▸ hb₂.symm)))
    have hno_ne : ∀ t : Fin k, t ≠ a → t ≠ b → ∀ h : ZMod 3, u t ≠ .inr h := fun t hta htb ↦
      hno_of_notMem (by rw [hH]; simp [hta, htb])
    have hbk : b.1 < k := b.2
    have hgap := (hostH1_gap_between_hubs hu hlt hbk ha₁ hb₂
      (fun r hr1 hr2 h ↦ hno_ne ⟨r, by omega⟩
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)).1
    have hR := hostH1_tail_two_hubs_le_three hu (a := b.1) (m := k - b.1) (by omega) (by omega)
      hh12.symm hb₂ ⟨a, hlt, ha₁⟩
      (fun r hr1 hr2 h ↦ hno_ne ⟨b.1 + r, by omega⟩
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)
    have hL := hostH1_tail_two_hubs_le_three hu.comp_rev
      (a := k - 1 - a.1) (m := a.1 + 1) (by omega) (by omega) hh12
      (by simp only [Function.comp_apply, Fin.rev]; convert ha₁ using 2; ext; dsimp; omega)
      ⟨Fin.rev b, by simp only [Fin.val_rev]; omega, by simp [hb₂]⟩
      (fun r hr1 hr2 h ↦ by
        simp only [Function.comp_apply, Fin.rev]
        exact hno_ne _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)
    omega
  · obtain ⟨a, b, c, hab, hac, hbc, hH⟩ := Finset.card_eq_three.mp h3
    have hsort : ∃ x y z : Fin k, x.1 < y.1 ∧ y.1 < z.1 ∧ H = {x, y, z} := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h1 | h1
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with h2 | h2
        · exact ⟨a, b, c, h1, h2, hH⟩
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h3 | h3
          · refine ⟨a, c, b, h3, h2, ?_⟩
            rw [hH]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine ⟨c, a, b, h3, h1, ?_⟩
            rw [hH]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hac) with h2 | h2
        · refine ⟨b, a, c, h1, h2, ?_⟩
          rw [hH]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbc) with h3 | h3
          · refine ⟨b, c, a, h3, h2, ?_⟩
            rw [hH]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine ⟨c, b, a, h3, h1, ?_⟩
            rw [hH]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨x, y, z, hxy, hyz, hH'⟩ := hsort
    obtain ⟨h₁, hx₁⟩ := (hmemH x).mp (by rw [hH']; simp)
    obtain ⟨h₂, hy₂⟩ := (hmemH y).mp (by rw [hH']; simp)
    obtain ⟨h₃, hz₃⟩ := (hmemH z).mp (by rw [hH']; simp)
    have h12 : h₁ ≠ h₂ := fun e ↦ by
      have := congrArg Fin.val (hu.injective (hx₁.trans (e ▸ hy₂.symm))); omega
    have h13 : h₁ ≠ h₃ := fun e ↦ by
      have := congrArg Fin.val (hu.injective (hx₁.trans (e ▸ hz₃.symm))); omega
    have h23 : h₂ ≠ h₃ := fun e ↦ by
      have := congrArg Fin.val (hu.injective (hy₂.trans (e ▸ hz₃.symm))); omega
    have hno_ne : ∀ t : Fin k, t ≠ x → t ≠ y → t ≠ z → ∀ h : ZMod 3, u t ≠ .inr h :=
      fun t htx hty htz ↦ hno_of_notMem (by rw [hH']; simp [htx, hty, htz])
    have hyk : y.1 < k := y.2
    have hzk : z.1 < k := z.2
    have hgap1 := (hostH1_gap_between_hubs hu hxy hyk hx₁ hy₂
      (fun r hr1 hr2 h ↦ hno_ne ⟨r, by omega⟩
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)).2
      ⟨z, h₃, h13.symm, h23.symm, hz₃⟩
    have hgap2 := (hostH1_gap_between_hubs hu hyz hzk hy₂ hz₃
      (fun r hr1 hr2 h ↦ hno_ne ⟨r, by omega⟩
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)).2
      ⟨x, h₁, h12, h13, hx₁⟩
    have hR := hostH1_tail_three_hubs_le_two hu (a := z.1) (m := k - z.1) (by omega) (by omega)
      h13.symm h23.symm h12 hz₃ ⟨x, by omega, hx₁⟩ ⟨y, hyz, hy₂⟩
      (fun r hr1 hr2 h ↦ hno_ne ⟨z.1 + r, by omega⟩
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)
    have hL := hostH1_tail_three_hubs_le_two hu.comp_rev (a := k - 1 - x.1) (m := x.1 + 1)
      (by omega) (by omega) h12 h13 h23
      (by simp only [Function.comp_apply, Fin.rev]; convert hx₁ using 2; ext; dsimp; omega)
      ⟨Fin.rev y, by simp only [Fin.val_rev]; omega, by simp [hy₂]⟩
      ⟨Fin.rev z, by simp only [Fin.val_rev]; omega, by simp [hz₃]⟩
      (fun r hr1 hr2 h ↦ by
        simp only [Function.comp_apply, Fin.rev]
        exact hno_ne _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)
    omega

/-- For every `s : ℕ`, the host graph `hostH1 s` contains no induced $10$-vertex path $P_{10}$. -/
theorem not_isIndContained_pathGraph_ten_hostH1 (s : ℕ) : ¬ (pathGraph 10 ⊴ hostH1 s) := by
  rw [← exists_isInducedPathSeq_iff_isIndContained]
  rintro ⟨u, hu⟩
  have := induced_path_le_nine_hostH1 hu
  omega

/-- Every tree `T` induced in `hostH1 s` has diameter at most `8`. -/
theorem diam_le_eight_of_isTree_of_isIndContained_hostH1 {s : ℕ} {W : Type*}
    {T : SimpleGraph W} (hT : T.IsTree) (hsub : T ⊴ hostH1 s) : T.diam ≤ 8 := by
  by_contra! hgt
  obtain ⟨f⟩ := hsub
  have : Nonempty W := hT.connected.nonempty
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  have hseqT := isInducedPathSeq_getVert_of_length_eq_dist hp
  have hseqH : IsInducedPathSeq (hostH1 s) (fun i : Fin (p.length + 1) ↦ f (p.getVert i.1)) :=
    ⟨f.injective.comp hseqT.injective, fun i j ↦ by
      rw [f.map_rel_iff]; exact hseqT.adj_iff i j⟩
  have hle := induced_path_le_nine_hostH1 hseqH
  omega

/-- If a finite induced subtree `T` of `hostH1 s` has a path `P` whose image contains all three
hub vertices, then `T` is a caterpillar (every vertex outside `P` is adjacent only to hubs on `P`,
so the complement of `P` is edgeless). -/
lemma isCaterpillar_of_path_contains_all_hubs_hostH1 {s : ℕ} {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (f : T ↪g hostH1 s) {a b : W} (P : T.Walk a b)
    (hP : P.IsPath) (hhubs : ∀ h : ZMod 3, ∃ v ∈ P.support, f v = .inr h) : T.IsCaterpillar := by
  classical
  rw [isCaterpillar_iff_exists_isPath_induce_compl_eq_bot hT]
  refine ⟨a, b, P, hP, ?_⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
  intro hxy
  have hx_not_hub : ∀ h : ZMod 3, f x ≠ .inr h := fun h hfx ↦ by
    obtain ⟨v, hvP, hfv⟩ := hhubs h
    exact hx (f.injective (hfx.trans hfv.symm) ▸ hvP)
  have hy_not_hub : ∀ h : ZMod 3, f y ≠ .inr h := fun h hfy ↦ by
    obtain ⟨v, hvP, hfv⟩ := hhubs h
    exact hy (f.injective (hfy.trans hfv.symm) ▸ hvP)
  rcases hfx : f x with ⟨ix, jx⟩ | hx'
  · rcases hfy : f y with ⟨iy, jy⟩ | hy'
    · have hadj := f.map_rel_iff.mpr hxy
      rw [hfx, hfy, hostH1_adj_inl_inl] at hadj
      have hcast_ne : (ZMod.cast jx : ZMod 3) ≠ ZMod.cast jy :=
        zmod6_adj_cast_ne jx jy hadj.2
      obtain ⟨vx, hvxP, hfvx⟩ := hhubs (ZMod.cast jx)
      obtain ⟨vy, hvyP, hfvy⟩ := hhubs (ZMod.cast jy)
      have hax : T.Adj vx x := f.map_rel_iff.mp (by rw [hfvx, hfx, hostH1_adj_inr_inl])
      have hby : T.Adj y vy := f.map_rel_iff.mp (by rw [hfy, hfvy, hostH1_adj_inl_inr])
      have hvxy : vx ≠ vy := fun e ↦ hcast_ne (Sum.inr.inj (by rw [← hfvx, ← hfvy, e]))
      have hvx_ne_y : vx ≠ y := fun e ↦ hy (e ▸ hvxP)
      have hvy_ne_x : x ≠ vy := fun e ↦ hx (e.symm ▸ hvyP)
      let Q : T.Walk vx vy := .cons hax (.cons hxy (.cons hby .nil))
      have hQ : Q.IsPath := by
        rw [Walk.isPath_def]
        simp [Q, hax.ne, hvx_ne_y, hvxy, hxy.ne, hvy_ne_x, hby.ne]
      obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hP.mem_support_iff_exists_append.mp hvxP
      have hvy12 : vy ∈ p₁.support ∨ vy ∈ p₂.support := by
        have h' : vy ∈ (p₁.append p₂).support := happ ▸ hvyP
        rw [Walk.support_append] at h'
        exact List.mem_append.mp h' |> Or.imp id List.mem_of_mem_tail
      have hmem_app : ∀ {u₁ u₂ u₃ : W} (w₁ : T.Walk u₁ u₂) (w₂ : T.Walk u₂ u₃) {t : W},
          (t ∈ w₁.support ∨ t ∈ w₂.support) → t ∈ (w₁.append w₂).support := by
        intro u₁ u₂ u₃ w₁ w₂ t ht
        rw [Walk.support_append, List.mem_append]
        rcases ht with h1 | h2
        · exact Or.inl h1
        · cases w₂ with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at h2
            subst h2; exact Or.inl w₁.end_mem_support
          | cons _ q =>
            simp only [Walk.support_cons, List.tail_cons] at h2 ⊢
            rcases List.mem_cons.mp h2 with rfl | hq
            · exact Or.inl w₁.end_mem_support
            · exact Or.inr hq
      obtain ⟨R, hR, hRsub⟩ : ∃ R : T.Walk vx vy, R.IsPath ∧ ∀ z ∈ R.support, z ∈ P.support := by
        rcases hvy12 with h1 | h2
        · obtain ⟨q₁, q₂, _, hq₂, hqapp⟩ := hp₁.mem_support_iff_exists_append.mp h1
          refine ⟨q₂.reverse, hq₂.reverse, fun z hz ↦ ?_⟩
          rw [Walk.support_reverse, List.mem_reverse] at hz
          exact happ ▸ hmem_app p₁ p₂ (Or.inl (hqapp ▸ hmem_app q₁ q₂ (Or.inr hz)))
        · obtain ⟨q₁, q₂, hq₁, _, hqapp⟩ := hp₂.mem_support_iff_exists_append.mp h2
          refine ⟨q₁, hq₁, fun z hz ↦ ?_⟩
          exact happ ▸ hmem_app p₁ p₂ (Or.inr (hqapp ▸ hmem_app q₁ q₂ (Or.inl hz)))
      have hRQ : R = Q := Subtype.ext_iff.mp (hT.isAcyclic.subsingleton_path vx vy |>.elim
        ⟨R, hR⟩ ⟨Q, hQ⟩)
      exact hx (hRsub x (hRQ ▸ by simp [Q]))
    · exact hy_not_hub hy' hfy
  · exact hx_not_hub hx' hfx

/-- In `hostH1 s`, a 1-hub induced path has at most `7` vertices, so any induced path of order at
least `8` visits at least `2` hubs. -/
private lemma two_hubs_of_induced_path_ge_eight {s k : ℕ} {u : Fin k → HostH1Vert s}
    (hu : IsInducedPathSeq (hostH1 s) u) (hk : 8 ≤ k) :
    ∃ a b : Fin k, a.1 < b.1 ∧ (∃ h₁ : ZMod 3, u a = .inr h₁) ∧
      (∃ h₂ : ZMod 3, u b = .inr h₂) := by
  classical
  let H : Finset (Fin k) := Finset.univ.filter (fun t ↦ ∃ h : ZMod 3, u t = .inr h)
  have hmemH : ∀ t : Fin k, t ∈ H ↔ ∃ h : ZMod 3, u t = .inr h := fun t ↦ by simp [H]
  have hno_of_notMem : ∀ {t : Fin k}, t ∉ H → ∀ h : ZMod 3, u t ≠ .inr h := fun {t} ht h hh ↦
    ht ((hmemH t).mpr ⟨h, hh⟩)
  by_contra hlt2
  have hcard_le1 : H.card ≤ 1 := by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact hlt2 ⟨a, b, hlt, (hmemH a).mp ha, (hmemH b).mp hb⟩
    · exact hlt2 ⟨b, a, hlt, (hmemH b).mp hb, (hmemH a).mp ha⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
  · have hno : ∀ t : Fin k, ∀ h : ZMod 3, u t ≠ .inr h := fun t ↦
      hno_of_notMem (by rw [Finset.card_eq_zero.mp h0]; simp)
    have := induced_path_no_hub_le_five hu hno
    omega
  · obtain ⟨a, haH⟩ := Finset.card_eq_one.mp h1
    obtain ⟨h₀, ha₀⟩ := (hmemH a).mp (by rw [haH]; simp)
    have hno_ne : ∀ t : Fin k, t ≠ a → ∀ h : ZMod 3, u t ≠ .inr h := fun t ht ↦
      hno_of_notMem (by rw [haH]; simpa using ht)
    have hka : a.1 < k := a.2
    have hR := hostH1_induced_path_from_hub_le_four (hu.subseq (a := a.1) (m := k - a.1) (by omega))
      (by omega) (h₀ := h₀) (by simpa using ha₀)
      (fun t ht h ↦ by
        have htlt : t.1 < k - a.1 := t.2
        exact hno_ne ⟨a.1 + t.1, by omega⟩
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)
    have hL := hostH1_induced_path_from_hub_le_four
      (hu.comp_rev.subseq (a := k - 1 - a.1) (m := a.1 + 1) (by omega)) (by omega) (h₀ := h₀)
      (by simp only [Function.comp_apply, Fin.rev]; convert ha₀ using 2; ext; dsimp; omega)
      (fun t ht h ↦ by
        simp only [Function.comp_apply, Fin.rev]
        exact hno_ne _ (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega) h)
    omega

private lemma hostH1_two_hubs_normalize {s : ℕ} {W : Type*} {T : SimpleGraph W}
    (f : T ↪g hostH1 s) {v₁ v₂ : W} {h₁ h₂ : ZMod 3} (hh : h₁ ≠ h₂)
    (hv₁ : f v₁ = .inr h₁) (hv₂ : f v₂ = .inr h₂) :
    ∃ e : hostH1 s ≃g hostH1 s, e (f v₁) = .inr 0 ∧ e (f v₂) = .inr 1 := by
  have hex : ∃ (neg : Bool) (c : ZMod 6),
      (if neg then -h₁ else h₁) + ZMod.cast c = (0 : ZMod 3) ∧
      (if neg then -h₂ else h₂) + ZMod.cast c = (1 : ZMod 3) := by
    clear hv₁ hv₂; revert h₁ h₂ hh; decide
  obtain ⟨neg, c, hc1, hc2⟩ := hex
  refine ⟨hostH1DihedralIso s neg c, ?_, ?_⟩
  · simp [hv₁, hc1]
  · simp [hv₂, hc2]

/-- Any non-caterpillar finite tree `T` with `7 ≤ T.diam` induced in `hostH1 s` normalizes under an
automorphism of `hostH1 s` so that hubs `0` and `1` belong to the image while hub `2` is omitted. -/
lemma exists_two_hubs_normalized_of_noncat_diam_ge_seven_hostH1 {s : ℕ} {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hncat : ¬ T.IsCaterpillar) (hdiam : 7 ≤ T.diam)
    (f : T ↪g hostH1 s) :
    ∃ (e : hostH1 s ≃g hostH1 s) (v₀ v₁ : W),
      e (f v₀) = .inr 0 ∧ e (f v₁) = .inr 1 ∧ ∀ w : W, e (f w) ≠ .inr 2 := by
  have : Nonempty W := hT.connected.nonempty
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x y
  have hplen_dist : p.length = T.dist x y := hplen
  have hseqT := isInducedPathSeq_getVert_of_length_eq_dist hplen_dist
  have hseqH : IsInducedPathSeq (hostH1 s) (fun t : Fin (p.length + 1) ↦ f (p.getVert t.1)) :=
    ⟨f.injective.comp hseqT.injective, fun i j ↦ by rw [f.map_rel_iff]; exact hseqT.adj_iff i j⟩
  obtain ⟨a, b, hab, ⟨h₁, ha₁⟩, ⟨h₂, hb₂⟩⟩ :=
    two_hubs_of_induced_path_ge_eight hseqH (by omega)
  have hh12 : h₁ ≠ h₂ := fun heq ↦ by
    have := hseqH.injective (ha₁.trans (heq ▸ hb₂.symm)); have := congrArg Fin.val this; omega
  obtain ⟨e, he0, he1⟩ := hostH1_two_hubs_normalize f hh12 ha₁ hb₂
  refine ⟨e, p.getVert a.1, p.getVert b.1, he0, he1, fun w hfw ↦ ?_⟩
  by_cases hwp : w ∈ p.support
  · refine hncat (isCaterpillar_of_path_contains_all_hubs_hostH1 hT (e.toEmbedding.comp f) p hp ?_)
    intro h
    fin_cases h
    · exact ⟨p.getVert a.1, Walk.getVert_mem_support p a.1, he0⟩
    · exact ⟨p.getVert b.1, Walk.getVert_mem_support p b.1, he1⟩
    · exact ⟨w, hwp, hfw⟩
  · let u : Fin (p.length + 1) → HostH1Vert s := fun t ↦ e (f (p.getVert t.1))
    have hu : IsInducedPathSeq (hostH1 s) u :=
      ⟨e.injective.comp hseqH.injective, fun i j ↦ by
        simp only [u, e.map_rel_iff]; exact hseqH.adj_iff i j⟩
    have hu_no : ∀ t : Fin (p.length + 1), t ≠ a → t ≠ b → ∀ h : ZMod 3, u t ≠ .inr h := by
      intro t hta htb h htu
      fin_cases h
      · exact hta (hu.injective (htu.trans he0.symm))
      · exact htb (hu.injective (htu.trans he1.symm))
      · have hwt : p.getVert t.1 = w := f.injective (e.injective (htu.trans hfw.symm))
        exact hwp (hwt ▸ Walk.getVert_mem_support p t.1)
    have hbp : b.1 < p.length + 1 := b.2
    have hgap_le4 : b.1 - a.1 ≤ 4 := (hostH1_gap_between_hubs hu hab hbp he0 he1
      (fun r hr1 hr2 h ↦ hu_no ⟨r, by omega⟩
        (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
        (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h)).1
    have hR_le2 : p.length - b.1 ≤ 2 := by
      have h3 := hostH1_tail_two_hubs_le_three hu (a := b.1) (m := p.length + 1 - b.1)
        (by omega) (by omega) (by decide : (1 : ZMod 3) ≠ 0) he1 ⟨a, hab, he0⟩
        (fun r hr1 hr2 h ↦ hu_no ⟨b.1 + r, by omega⟩
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h)
      omega
    have hL_le2 : a.1 ≤ 2 := by
      have h3 := hostH1_tail_two_hubs_le_three hu.comp_rev
        (a := p.length - a.1) (m := a.1 + 1) (by omega) (by omega) (by decide : (0 : ZMod 3) ≠ 1)
        (by simp only [Function.comp_apply, Fin.rev]; convert he0 using 2; ext; dsimp; omega)
        ⟨Fin.rev b, by simp only [Fin.val_rev]; omega, by
          simp only [Function.comp_apply, Fin.rev]
          convert he1 using 2; ext; dsimp; omega⟩
        (fun r hr1 hr2 h ↦ by
          simp only [Function.comp_apply, Fin.rev]
          exact hu_no _ (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h)
      omega
    have hadj_w_of_cast2 : ∀ t : Fin (p.length + 1),
        (∃ i j, u t = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 2) → T.Adj (p.getVert t.1) w := by
      rintro t ⟨i, j, hut, hcj⟩
      have hadjH : (hostH1 s).Adj (u t) (e (f w)) := by
        rw [hut, hfw, hostH1_adj_inl_inr]; exact hcj
      exact f.map_rel_iff.mp (e.map_rel_iff.mp hadjH)
    have hno_two_adj_w : ∀ {t₁ t₂ : Fin (p.length + 1)}, t₁.1 < t₂.1 →
        T.Adj (p.getVert t₁.1) w → T.Adj (p.getVert t₂.1) w → False := by
      intro t₁ t₂ hlt h1 h2
      have hne12 : p.getVert t₁.1 ≠ p.getVert t₂.1 := hseqT.injective.ne (Fin.ne_of_lt hlt)
      let Q : T.Walk (p.getVert t₁.1) (p.getVert t₂.1) := .cons h1 (.cons h2.symm .nil)
      have hQ : Q.IsPath := by
        rw [Walk.isPath_def]; simp [Q, h1.ne, hne12, h2.symm.ne]
      have hmem1 : p.getVert t₁.1 ∈ p.support := Walk.getVert_mem_support p t₁.1
      have hmem2 : p.getVert t₂.1 ∈ p.support := Walk.getVert_mem_support p t₂.1
      obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hp.mem_support_iff_exists_append.mp hmem1
      have hmem_app : ∀ {u₁ u₂ u₃ : W} (w₁ : T.Walk u₁ u₂) (w₂ : T.Walk u₂ u₃) {t : W},
          (t ∈ w₁.support ∨ t ∈ w₂.support) → t ∈ (w₁.append w₂).support := by
        intro u₁ u₂ u₃ w₁ w₂ t ht
        rw [Walk.support_append, List.mem_append]
        rcases ht with h1' | h2'
        · exact Or.inl h1'
        · cases w₂ with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at h2'
            subst h2'; exact Or.inl w₁.end_mem_support
          | cons _ q =>
            simp only [Walk.support_cons, List.tail_cons] at h2' ⊢
            rcases List.mem_cons.mp h2' with rfl | hq
            · exact Or.inl w₁.end_mem_support
            · exact Or.inr hq
      have h2_12 : p.getVert t₂.1 ∈ p₁.support ∨ p.getVert t₂.1 ∈ p₂.support := by
        have h' : p.getVert t₂.1 ∈ (p₁.append p₂).support := happ ▸ hmem2
        rw [Walk.support_append] at h'
        exact List.mem_append.mp h' |> Or.imp id List.mem_of_mem_tail
      obtain ⟨R, hR, hRsub⟩ : ∃ R : T.Walk (p.getVert t₁.1) (p.getVert t₂.1),
          R.IsPath ∧ ∀ z ∈ R.support, z ∈ p.support := by
        rcases h2_12 with h' | h'
        · obtain ⟨q₁, q₂, _, hq₂, hqapp⟩ := hp₁.mem_support_iff_exists_append.mp h'
          refine ⟨q₂.reverse, hq₂.reverse, fun z hz ↦ ?_⟩
          rw [Walk.support_reverse, List.mem_reverse] at hz
          exact happ ▸ hmem_app p₁ p₂ (Or.inl (hqapp ▸ hmem_app q₁ q₂ (Or.inr hz)))
        · obtain ⟨q₁, q₂, hq₁, _, hqapp⟩ := hp₂.mem_support_iff_exists_append.mp h'
          refine ⟨q₁, hq₁, fun z hz ↦ ?_⟩
          exact happ ▸ hmem_app p₁ p₂ (Or.inr (hqapp ▸ hmem_app q₁ q₂ (Or.inl hz)))
      have hRQ : R = Q := Subtype.ext_iff.mp
        (hT.isAcyclic.subsingleton_path _ _ |>.elim ⟨R, hR⟩ ⟨Q, hQ⟩)
      exact hwp (hRsub w (hRQ ▸ by simp [Q]))
    have hcast2_L : a.1 = 2 →
        ∃ i j, u ⟨0, by omega⟩ = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 2 := by
      intro ha2
      rcases h0 : u ⟨0, by omega⟩ with ⟨i₀, j₀⟩ | h
      · rcases h1 : u ⟨1, by omega⟩ with ⟨i₁, j₁⟩ | h
        · have hadj12 : (hostH1 s).Adj (u ⟨1, by omega⟩) (u a) := by
            have := hu.adj_succ (i := 1) (by omega)
            convert this using 2; ext; exact ha2
          rw [h1, show u a = .inr 0 from he0, hostH1_adj_inl_inr] at hadj12
          have hadj01 := hu.adj_succ (i := 0) (by omega)
          rw [h0, h1, hostH1_adj_inl_inl] at hadj01
          have hnot1 : (ZMod.cast j₀ : ZMod 3) ≠ 1 := fun hc1 ↦ by
            have hadj0b : (hostH1 s).Adj (u ⟨0, by omega⟩) (u b) := by
              rw [h0, show u b = .inr 1 from he1, hostH1_adj_inl_inr]; exact hc1
            exact hu.not_adj_of_add_two_le (i := ⟨0, by omega⟩) (j := b) (by dsimp; omega) hadj0b
          have hnot0 : (ZMod.cast j₀ : ZMod 3) ≠ 0 := fun hc0 ↦
            zmod6_adj_cast_ne j₀ j₁ hadj01.2 (hc0.trans hadj12.symm)
          refine ⟨i₀, j₀, rfl, ?_⟩
          generalize (ZMod.cast j₀ : ZMod 3) = c at hnot0 hnot1 ⊢
          fin_cases c
          · exact absurd rfl hnot0
          · exact absurd rfl hnot1
          · rfl
        · exact False.elim (hu_no ⟨1, by omega⟩
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h1)
      · exact False.elim (hu_no ⟨0, by omega⟩
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h0)
    have hcast2_R : b.1 + 2 = p.length →
        ∃ i j, u ⟨p.length, by omega⟩ = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 2 := by
      intro hb2'
      rcases h2' : u ⟨p.length, by omega⟩ with ⟨i₂, j₂⟩ | h
      · rcases h1' : u ⟨b.1 + 1, by omega⟩ with ⟨i₁, j₁⟩ | h
        · have hadj01 : (hostH1 s).Adj (u b) (u ⟨b.1 + 1, by omega⟩) :=
            hu.adj_succ (i := b.1) (by omega)
          rw [show u b = .inr 1 from he1, h1', hostH1_adj_inr_inl] at hadj01
          have hadj12 : (hostH1 s).Adj (u ⟨b.1 + 1, by omega⟩) (u ⟨p.length, by omega⟩) := by
            have := hu.adj_succ (i := b.1 + 1) (by omega)
            convert this using 2; ext; dsimp; omega
          rw [h1', h2', hostH1_adj_inl_inl] at hadj12
          have hnot0 : (ZMod.cast j₂ : ZMod 3) ≠ 0 := fun hc0 ↦ by
            have hadj : (hostH1 s).Adj (u a) (u ⟨p.length, by omega⟩) := by
              rw [show u a = .inr 0 from he0, h2', hostH1_adj_inr_inl]; exact hc0
            exact hu.not_adj_of_add_two_le (i := a) (j := ⟨p.length, by omega⟩)
              (by dsimp; omega) hadj
          have hnot1 : (ZMod.cast j₂ : ZMod 3) ≠ 1 := fun hc1 ↦
            zmod6_adj_cast_ne j₁ j₂ hadj12.2 (hadj01.trans hc1.symm)
          refine ⟨i₂, j₂, rfl, ?_⟩
          generalize (ZMod.cast j₂ : ZMod 3) = c at hnot0 hnot1 ⊢
          fin_cases c
          · exact absurd rfl hnot0
          · exact absurd rfl hnot1
          · rfl
        · exact False.elim (hu_no ⟨b.1 + 1, by omega⟩
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h1')
      · exact False.elim (hu_no ⟨p.length, by omega⟩
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h2')
    have hcast2_M : b.1 = a.1 + 4 →
        ∃ i j, u ⟨a.1 + 2, by omega⟩ = .inl (i, j) ∧ (ZMod.cast j : ZMod 3) = 2 := by
      intro hba
      rcases h1' : u ⟨a.1 + 1, by omega⟩ with ⟨i₁, j₁⟩ | h
      · rcases h2' : u ⟨a.1 + 2, by omega⟩ with ⟨i₂, j₂⟩ | h
        · rcases h3' : u ⟨a.1 + 3, by omega⟩ with ⟨i₃, j₃⟩ | h
          · have hadj01 : (hostH1 s).Adj (u a) (u ⟨a.1 + 1, by omega⟩) :=
              hu.adj_succ (i := a.1) (by omega)
            rw [show u a = .inr 0 from he0, h1', hostH1_adj_inr_inl] at hadj01
            have hadj12 : (hostH1 s).Adj (u ⟨a.1 + 1, by omega⟩) (u ⟨a.1 + 2, by omega⟩) := by
              have := hu.adj_succ (i := a.1 + 1) (by omega)
              convert this using 2
            rw [h1', h2', hostH1_adj_inl_inl] at hadj12
            have hadj23 : (hostH1 s).Adj (u ⟨a.1 + 2, by omega⟩) (u ⟨a.1 + 3, by omega⟩) := by
              have := hu.adj_succ (i := a.1 + 2) (by omega)
              convert this using 2
            rw [h2', h3', hostH1_adj_inl_inl] at hadj23
            have hadj34 : (hostH1 s).Adj (u ⟨a.1 + 3, by omega⟩) (u b) := by
              have := hu.adj_succ (i := a.1 + 3) (by omega)
              convert this using 2; ext; dsimp; omega
            rw [h3', show u b = .inr 1 from he1, hostH1_adj_inl_inr] at hadj34
            have hc2 : (ZMod.cast j₂ : ZMod 3) = 2 := by
              have aux : ∀ x y z : ZMod 6, (ZMod.cast x : ZMod 3) = 0 →
                  (ZMod.cast z : ZMod 3) = 1 → (y = x + 1 ∨ x = y + 1) →
                  (z = y + 1 ∨ y = z + 1) → (ZMod.cast y : ZMod 3) = 2 := by decide
              exact aux j₁ j₂ j₃ hadj01 hadj34 hadj12.2 hadj23.2
            exact ⟨i₂, j₂, rfl, hc2⟩
          · exact False.elim (hu_no ⟨a.1 + 3, by omega⟩
              (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
              (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h3')
        · exact False.elim (hu_no ⟨a.1 + 2, by omega⟩
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
            (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h2')
      · exact False.elim (hu_no ⟨a.1 + 1, by omega⟩
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega)
          (fun e' ↦ by have := congrArg Fin.val e'; dsimp at this; omega) h h1')
    have hdisj : (a.1 = 2 ∧ b.1 = a.1 + 4) ∨ (a.1 = 2 ∧ b.1 + 2 = p.length) ∨
        (b.1 = a.1 + 4 ∧ b.1 + 2 = p.length) := by omega
    rcases hdisj with ⟨hL, hM⟩ | ⟨hL, hR⟩ | ⟨hM, hR⟩
    · exact hno_two_adj_w (t₁ := ⟨0, by omega⟩) (t₂ := ⟨a.1 + 2, by omega⟩) (by dsimp; omega)
        (hadj_w_of_cast2 _ (hcast2_L hL)) (hadj_w_of_cast2 _ (hcast2_M hM))
    · exact hno_two_adj_w (t₁ := ⟨0, by omega⟩) (t₂ := ⟨p.length, by omega⟩) (by dsimp; omega)
        (hadj_w_of_cast2 _ (hcast2_L hL)) (hadj_w_of_cast2 _ (hcast2_R hR))
    · exact hno_two_adj_w (t₁ := ⟨a.1 + 2, by omega⟩) (t₂ := ⟨p.length, by omega⟩)
        (by dsimp; omega) (hadj_w_of_cast2 _ (hcast2_M hM)) (hadj_w_of_cast2 _ (hcast2_R hR))

end HostH1PathBounds

end Papers.arxiv_2404_10996
