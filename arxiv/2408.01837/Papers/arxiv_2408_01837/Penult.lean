module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness

/-!
# Ults, Penults, and Positional / Dual Positional Game Digraphs

This module formalizes the foundational concepts from Section 1 of Alexeev–Ellis–Richter–
Thanatipanonda (`arXiv:2408.01837v1`):

1. **Impartial ults and penults (`Digraph V`)**:
   - `IsUlt` and `IsPenult` on Mathlib's `Digraph V` carrier, together with digraph isomorphism
     invariance (`isUlt_iso_iff`, `isPenult_iso_iff`);
   - P/N-position, height, and Smith remoteness characterizations (`IsUlt.isNPosition`,
     `IsPenult.isPPosition`, `remoteness_eq_one_iff_isUlt`, `remoteness_eq_two_iff_isPenult`,
     `isUlt_of_height_eq_one`, `one_le_height_of_isUlt`, `two_le_height_of_isPenult`);
   - 2-ply reachability of a penult from every non-terminal P-position
     (`exists_twoStep_isPenult_of_isPPosition`).
2. **Positional and dual token-removal game digraphs (`Finset α`)**:
   - `positionalDigraph` and `dualPositionalDigraph`, with well-foundedness, out-local
     finiteness, sink/ult/penult characterizations, board permutation automorphisms
     (`positionalPermIso`), complement duality (`positionalDualIso`), and parity-of-penults
     empty-board outcome criteria (`isNPosition_empty_of_forall_isPenult_odd`,
     `isPPosition_empty_of_forall_isPenult_even`).

## Main declarations

- `Papers.arxiv_2408_01837.IsUlt`, `Papers.arxiv_2408_01837.IsPenult`
- `Papers.arxiv_2408_01837.remoteness_eq_one_iff_isUlt`,
  `Papers.arxiv_2408_01837.remoteness_eq_two_iff_isPenult`,
  `Papers.arxiv_2408_01837.exists_twoStep_isPenult_of_isPPosition`
- `Papers.arxiv_2408_01837.positionalDigraph`,
  `Papers.arxiv_2408_01837.positionalPermIso`,
  `Papers.arxiv_2408_01837.isNPosition_empty_of_forall_isPenult_odd`,
  `Papers.arxiv_2408_01837.isPPosition_empty_of_forall_isPenult_even`
- `Papers.arxiv_2408_01837.dualPositionalDigraph`,
  `Papers.arxiv_2408_01837.positionalDualIso`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`):
  - Section 1 (`\label{definition of penult}`, lines 78–114): terminal positions
    (`Digraph.IsSink`), ults (`IsUlt`), penults (`IsPenult`), P/N and remoteness
    characterizations, 2-ply penult reachability, and penult-parity outcome criteria.
  - Section 1 & Section 2 (`\label{section - impartial tic}`, lines 93–165): positional game
    digraphs (`positionalDigraph`) and dual token-removal game digraphs
    (`dualPositionalDigraph`, `positionalDualIso`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Function Relation

section UltAndPenult
variable {V : Type*}

/-- A position `s` in a game digraph `G` is an **ult** if it is non-terminal (`¬ G.IsSink s`) and
admits at least one terminal option (`G.IsSink t` with `G.Adj s t`). -/
def IsUlt (G : Digraph V) (s : V) : Prop := ¬ G.IsSink s ∧ ∃ t : V, G.Adj s t ∧ G.IsSink t

/-- Definitional unfolding of `IsUlt`. -/
lemma isUlt_def (G : Digraph V) (s : V) :
    IsUlt G s = (¬ G.IsSink s ∧ ∃ t : V, G.Adj s t ∧ G.IsSink t) := by rfl

/-- Characterization of `IsUlt`. -/
@[simp, grind =] theorem isUlt_iff {G : Digraph V} {s : V} :
    IsUlt G s ↔ ¬ G.IsSink s ∧ ∃ t : V, G.Adj s t ∧ G.IsSink t := .rfl

/-- A position is an ult if and only if it has a sink option. -/
theorem isUlt_iff_exists_adj_isSink {G : Digraph V} {s : V} :
    IsUlt G s ↔ ∃ t : V, G.Adj s t ∧ G.IsSink t :=
  ⟨fun h ↦ h.2, fun ⟨t, hst, ht⟩ ↦ ⟨fun hs ↦ Digraph.isSink_iff.mp hs t hst, t, hst, ht⟩⟩

/-- Every ult is non-terminal. -/
theorem IsUlt.not_isSink {G : Digraph V} {s : V} (hs : IsUlt G s) : ¬ G.IsSink s := hs.1

/-- Digraph isomorphisms preserve and reflect ults. -/
theorem isUlt_iso_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) {s : V} :
    IsUlt H (φ s) ↔ IsUlt G s := by
  rw [isUlt_iff_exists_adj_isSink, isUlt_iff_exists_adj_isSink]
  refine ⟨fun ⟨u, hsu, hu⟩ ↦ ?_, fun ⟨t, hst, ht⟩ ↦ ⟨φ t, φ.map_rel_iff.mpr hst,
    φ.isSink_iff.mpr ht⟩⟩
  obtain ⟨t, rfl⟩ := φ.surjective u
  exact ⟨t, φ.map_rel_iff.mp hsu, φ.isSink_iff.mp hu⟩

/-- A position `s` in a game digraph `G` is a **penult** if it is non-terminal (`¬ G.IsSink s`)
and every option of `s` is an ult. -/
def IsPenult (G : Digraph V) (s : V) : Prop := ¬ G.IsSink s ∧ ∀ t : V, G.Adj s t → IsUlt G t

/-- Definitional unfolding of `IsPenult`. -/
lemma isPenult_def (G : Digraph V) (s : V) :
    IsPenult G s = (¬ G.IsSink s ∧ ∀ t : V, G.Adj s t → IsUlt G t) := by rfl

/-- Characterization of `IsPenult`. -/
@[simp, grind =] theorem isPenult_iff {G : Digraph V} {s : V} :
    IsPenult G s ↔ ¬ G.IsSink s ∧ ∀ t : V, G.Adj s t → IsUlt G t := .rfl

/-- Every penult is non-terminal. -/
theorem IsPenult.not_isSink {G : Digraph V} {s : V} (hs : IsPenult G s) : ¬ G.IsSink s := hs.1

/-- No penult is an ult: every option of a penult is an ult and hence non-terminal. -/
theorem IsPenult.not_isUlt {G : Digraph V} {s : V} (hs : IsPenult G s) : ¬ IsUlt G s :=
  fun ⟨_, t, hst, ht⟩ ↦ (hs.2 t hst).not_isSink ht

/-- Digraph isomorphisms preserve and reflect penults. -/
theorem isPenult_iso_iff {W : Type*} {G : Digraph V} {H : Digraph W} (φ : G.Iso H) {s : V} :
    IsPenult H (φ s) ↔ IsPenult G s := by
  rw [isPenult_iff, isPenult_iff, φ.isSink_iff]
  refine ⟨fun ⟨hns, hall⟩ ↦ ⟨hns, fun t hst ↦
      (isUlt_iso_iff φ).mp (hall (φ t) (φ.map_rel_iff.mpr hst))⟩,
    fun ⟨hns, hall⟩ ↦ ⟨hns, fun u hsu ↦ ?_⟩⟩
  obtain ⟨t, rfl⟩ := φ.surjective u
  exact (isUlt_iso_iff φ).mpr (hall t (φ.map_rel_iff.mp hsu))

/-- Every ult is an N-position (winning for the player to move). -/
theorem IsUlt.isNPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : IsUlt G s) : G.IsNPosition hwf s := by
  obtain ⟨t, hst, ht⟩ := hs.2
  exact Digraph.isNPosition_iff.mpr ⟨t, hst, Digraph.isPPosition_of_isSink ht⟩

/-- Every penult is a P-position (losing for the player to move). -/
theorem IsPenult.isPPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {s : V}
    (hs : IsPenult G s) : G.IsPPosition hwf s :=
  Digraph.isPPosition_iff_forall_isNPosition.mpr fun t hst ↦ (hs.2 t hst).isNPosition

/-- Smith's remoteness of a position equals `1` if and only if the position is an ult. -/
theorem remoteness_eq_one_iff_isUlt {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} : G.remoteness hwf hfin s = 1 ↔ IsUlt G s := by
  constructor
  · intro h
    have hN : G.IsNPosition hwf s := Digraph.isNPosition_iff_odd_remoteness.mpr (h ▸ odd_one)
    obtain ⟨t, hst, -, ht_eq⟩ := Digraph.exists_adj_even_remoteness_add_one (hfin := hfin) hN
    have ht0 : G.remoteness hwf hfin t = 0 := by omega
    exact isUlt_iff_exists_adj_isSink.mpr ⟨t, hst, Digraph.remoteness_eq_zero_iff_isSink.mp ht0⟩
  · rintro ⟨hns, t, hst, ht⟩
    have ht0 : G.remoteness hwf hfin t = 0 := Digraph.remoteness_eq_zero_of_isSink ht
    have hle : G.remoteness hwf hfin s ≤ 1 := by
      simpa only [ht0, zero_add] using
        Digraph.remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) hst (ht0 ▸ Even.zero)
    have hne0 : G.remoteness hwf hfin s ≠ 0 :=
      fun h0 ↦ hns (Digraph.remoteness_eq_zero_iff_isSink.mp h0)
    omega

/-- Smith's remoteness of a position equals `2` if and only if the position is a penult. -/
theorem remoteness_eq_two_iff_isPenult {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} :
    G.remoteness hwf hfin s = 2 ↔ IsPenult G s := by
  constructor
  · intro h
    have hns : ¬ G.IsSink s := fun hs ↦ by
      have := Digraph.remoteness_eq_zero_of_isSink (hwf := hwf) (hfin := hfin) hs; omega
    have hP : G.IsPPosition hwf s :=
      Digraph.isPPosition_iff_even_remoteness (hfin := hfin).mpr (h ▸ ⟨1, rfl⟩)
    refine ⟨hns, fun t hst ↦ (remoteness_eq_one_iff_isUlt (hwf := hwf) (hfin := hfin)).mp ?_⟩
    have hle := Digraph.succ_remoteness_le_of_isPPosition (hfin := hfin) hP hst
    have hNt : G.IsNPosition hwf t := Digraph.isPPosition_iff_forall_isNPosition.mp hP t hst
    have hne0 : G.remoteness hwf hfin t ≠ 0 :=
      fun h0 ↦ hNt.not_isSink (Digraph.remoteness_eq_zero_iff_isSink.mp h0)
    omega
  · rintro ⟨hns, hall⟩
    have hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u) := fun u hsu ↦
      (remoteness_eq_one_iff_isUlt.mpr (hall u hsu)) ▸ odd_one
    obtain ⟨t, hst, ht_eq⟩ :=
      Digraph.exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hns hodd
    have ht1 : G.remoteness hwf hfin t = 1 := remoteness_eq_one_iff_isUlt.mpr (hall t hst)
    omega

/-- Every position of height `1` in a well-founded out-locally finite digraph is an ult. -/
theorem isUlt_of_height_eq_one {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (h : G.height hwf hfin s = 1) : IsUlt G s := by
  have hns : ¬ G.IsSink s := fun hs ↦ by
    have := Digraph.height_eq_zero_of_isSink (hwf := hwf) (hfin := hfin) hs; omega
  obtain ⟨t, hst, ht⟩ := Digraph.exists_adj_height_add_one (hwf := hwf) (hfin := hfin) hns
  have ht0 : G.height hwf hfin t = 0 := by omega
  exact isUlt_iff_exists_adj_isSink.mpr ⟨t, hst, Digraph.height_eq_zero_iff_isSink.mp ht0⟩

/-- Every ult in a well-founded out-locally finite digraph has height at least `1`. -/
theorem one_le_height_of_isUlt {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : IsUlt G s) : 1 ≤ G.height hwf hfin s := by
  have hr : G.remoteness hwf hfin s = 1 := remoteness_eq_one_iff_isUlt.mpr hs
  have hle := Digraph.remoteness_le_height (hwf := hwf) (hfin := hfin) s
  omega

/-- Every penult in a well-founded out-locally finite digraph has height at least `2`. -/
theorem two_le_height_of_isPenult {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {s : V} (hs : IsPenult G s) : 2 ≤ G.height hwf hfin s := by
  have hr : G.remoteness hwf hfin s = 2 := remoteness_eq_two_iff_isPenult.mpr hs
  have hle := Digraph.remoteness_le_height (hwf := hwf) (hfin := hfin) s
  omega

/-- From any non-terminal P-position `s₀` in a well-founded impartial game digraph `G`, some
penult `p` is reachable via a finite sequence of 2-ply move pairs (`s → t → u`). -/
theorem exists_twoStep_isPenult_of_isPPosition {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {s₀ : V} (hs₀ : G.IsPPosition hwf s₀) (hns₀ : ¬ G.IsSink s₀) :
    ∃ p : V, ReflTransGen (fun a b ↦ ∃ t : V, G.Adj a t ∧ G.Adj t b) s₀ p ∧ IsPenult G p := by
  induction s₀ using hwf.transGen.induction with
  | h s ih =>
    by_cases hpen : IsPenult G s
    · exact ⟨s, .refl, hpen⟩
    · rw [isPenult_iff, not_and, not_forall] at hpen
      obtain ⟨t, ht⟩ := hpen hns₀
      rw [not_imp] at ht
      obtain ⟨hst, ht_nult⟩ := ht
      obtain ⟨u, htu, huP⟩ := Digraph.isNPosition_iff.mp
        (Digraph.isPPosition_iff_forall_isNPosition.mp hs₀ t hst)
      have hu_nsink : ¬ G.IsSink u :=
        fun hu_sink ↦ ht_nult (isUlt_iff_exists_adj_isSink.mpr ⟨u, htu, hu_sink⟩)
      have htrans : TransGen (flip G.Adj) u s :=
        TransGen.tail (r := flip G.Adj) (TransGen.single htu) hst
      obtain ⟨p, hup, hp⟩ := ih u htrans huP hu_nsink
      exact ⟨p, .head ⟨t, hst, htu⟩ hup, hp⟩

end UltAndPenult

section PositionalDigraph
variable {α : Type*}

/-- The impartial normal-play game digraph of a positional token-placement game on board `α` with
winning predicate `W : Finset α → Prop`: from a non-winning configuration `S`, a legal move places
a token on an unoccupied cell `x ∉ S`. -/
def positionalDigraph (W : Finset α → Prop) : Digraph (Finset α) where
  Adj S T := ¬ W S ∧ ∃ (x : α) (hx : x ∉ S), T = S.cons x hx

/-- Definitional unfolding of `positionalDigraph`. -/
lemma positionalDigraph_def (W : Finset α → Prop) :
    positionalDigraph W = ⟨fun S T ↦ ¬ W S ∧ ∃ (x : α) (hx : x ∉ S), T = S.cons x hx⟩ := by rfl

/-- Adjacency characterization for `positionalDigraph`. -/
@[simp, grind =] theorem positionalDigraph_adj_iff [DecidableEq α] {W : Finset α → Prop}
    {S T : Finset α} :
    (positionalDigraph W).Adj S T ↔ ¬ W S ∧ ∃ x ∉ S, T = insert x S := by
  simp only [positionalDigraph_def, Finset.cons_eq_insert, exists_prop]

/-- Every legal move in `positionalDigraph` increases the token count by `1`. -/
theorem card_eq_succ_of_positionalDigraph_adj {W : Finset α → Prop} {S T : Finset α}
    (h : (positionalDigraph W).Adj S T) : T.card = S.card + 1 := by
  rcases h with ⟨-, x, hx, rfl⟩
  exact Finset.card_cons hx

/-- On a finite board `α`, reverse adjacency in `positionalDigraph` is well-founded, since the
number of unoccupied cells strictly decreases along every legal move. -/
theorem wellFounded_flip_positionalDigraph [Finite α] (W : Finset α → Prop) :
    WellFounded (flip (positionalDigraph W).Adj) := by
  cases nonempty_fintype α
  exact Digraph.wellFounded_flip_of_measure (f := fun S : Finset α ↦ Fintype.card α - S.card)
    fun {S T} hST ↦ by
      have hcard := card_eq_succ_of_positionalDigraph_adj hST
      have hle : T.card ≤ Fintype.card α := T.card_le_univ
      omega

/-- On a finite board `α`, `positionalDigraph` is out-locally finite. -/
theorem isOutLocallyFinite_positionalDigraph [Finite α] (W : Finset α → Prop) :
    (positionalDigraph W).IsOutLocallyFinite :=
  Digraph.IsOutLocallyFinite.of_finite (positionalDigraph W)

/-- On a finite board `α`, a configuration `S` is a sink of `positionalDigraph` if and only if
`W S` holds or the board is completely full (`S = Finset.univ`). -/
theorem isSink_positionalDigraph_iff [Fintype α] {W : Finset α → Prop} {S : Finset α} :
    (positionalDigraph W).IsSink S ↔ W S ∨ S = Finset.univ := by
  rw [Digraph.isSink_iff, Finset.eq_univ_iff_forall]
  refine ⟨fun h ↦ ?_, fun h T ⟨hnotW, x, hx, _⟩ ↦ h.elim hnotW fun hall ↦ hx (hall x)⟩
  by_cases hW : W S
  · exact .inl hW
  · exact .inr fun x ↦ by_contra fun hx ↦ h (S.cons x hx) ⟨hW, x, hx, rfl⟩

/-- When `W Finset.univ` holds, sinks of `positionalDigraph` coincide with winning
configurations. -/
theorem isSink_positionalDigraph_iff_of_univ [Fintype α] {W : Finset α → Prop}
    (hUniv : W Finset.univ) {S : Finset α} :
    (positionalDigraph W).IsSink S ↔ W S := by
  rw [isSink_positionalDigraph_iff]
  exact ⟨fun h ↦ h.elim id fun heq ↦ heq ▸ hUniv, .inl⟩

/-- When `W Finset.univ` holds, `S` is an ult of `positionalDigraph` if and only if `¬ W S` and
some single token placement `x ∉ S` wins immediately. -/
theorem isUlt_positionalDigraph_iff_of_univ [DecidableEq α] [Fintype α] {W : Finset α → Prop}
    (hUniv : W Finset.univ) {S : Finset α} :
    IsUlt (positionalDigraph W) S ↔ ¬ W S ∧ ∃ x ∉ S, W (insert x S) := by
  rw [isUlt_iff_exists_adj_isSink]
  simp only [positionalDigraph_adj_iff, isSink_positionalDigraph_iff_of_univ hUniv]
  exact ⟨fun ⟨_, ⟨hns, x, hx, rfl⟩, hW⟩ ↦ ⟨hns, x, hx, hW⟩,
    fun ⟨hns, x, hx, hW⟩ ↦ ⟨insert x S, ⟨hns, x, hx, rfl⟩, hW⟩⟩

/-- When `W Finset.univ` holds, `S` is a penult of `positionalDigraph` if and only if `¬ W S` and
every single token placement `x ∉ S` fails to win while admitting an immediate winning reply
`y ∉ insert x S`. -/
theorem isPenult_positionalDigraph_iff_of_univ [DecidableEq α] [Fintype α] {W : Finset α → Prop}
    (hUniv : W Finset.univ) {S : Finset α} :
    IsPenult (positionalDigraph W) S ↔
      ¬ W S ∧ ∀ x ∉ S, ¬ W (insert x S) ∧ ∃ y ∉ insert x S, W (insert y (insert x S)) := by
  rw [isPenult_iff, isSink_positionalDigraph_iff_of_univ hUniv]
  refine and_congr_right fun hns ↦ ⟨fun hall x hx ↦
    (isUlt_positionalDigraph_iff_of_univ hUniv).mp
      (hall (insert x S) (positionalDigraph_adj_iff.mpr ⟨hns, x, hx, rfl⟩)), fun hall T hST ↦ ?_⟩
  obtain ⟨-, x, hx, rfl⟩ := positionalDigraph_adj_iff.mp hST
  exact (isUlt_positionalDigraph_iff_of_univ hUniv).mpr (hall x hx)

/-- Any permutation `e : α ≃ α` preserving `W` under `Finset.map` induces a digraph automorphism
of `positionalDigraph W`. -/
def positionalPermIso {W : Finset α → Prop} (e : α ≃ α)
    (he : ∀ S : Finset α, W (S.map e.toEmbedding) ↔ W S) :
    (positionalDigraph W).Iso (positionalDigraph W) where
  toFun S := S.map e.toEmbedding
  invFun S := S.map e.symm.toEmbedding
  left_inv S := by
    dsimp only; rw [Finset.map_map]
    convert Finset.map_refl (s := S); ext x; exact e.symm_apply_apply x
  right_inv S := by
    dsimp only; rw [Finset.map_map]
    convert Finset.map_refl (s := S); ext x; exact e.apply_symm_apply x
  map_rel_iff' {S T} := by
    simp only [Equiv.coe_fn_mk, positionalDigraph_def, he S]
    refine and_congr_right fun _ ↦ ⟨?_, fun ⟨x, hx, hT⟩ ↦
      ⟨e x, by simpa using hx, hT ▸ Finset.map_cons e.toEmbedding x S hx⟩⟩
    rintro ⟨y, hy, hT⟩
    refine ⟨e.symm y, fun hx ↦ hy (Finset.mem_map.mpr ⟨e.symm y, hx, e.apply_symm_apply y⟩), ?_⟩
    apply Finset.map_injective e.toEmbedding
    rw [hT, Finset.map_cons]
    ext z
    simp only [Finset.mem_cons, Equiv.coe_toEmbedding, e.apply_symm_apply]

/-- Definitional unfolding of `positionalPermIso`. -/
lemma positionalPermIso_def {W : Finset α → Prop} (e : α ≃ α)
    (he : ∀ S : Finset α, W (S.map e.toEmbedding) ↔ W S) (S : Finset α) :
    positionalPermIso e he S = S.map e.toEmbedding := by rfl

/-- Forward application of `positionalPermIso`. -/
@[simp, grind =] theorem positionalPermIso_apply {W : Finset α → Prop} (e : α ≃ α)
    (he : ∀ S : Finset α, W (S.map e.toEmbedding) ↔ W S) (S : Finset α) :
    positionalPermIso e he S = S.map e.toEmbedding := by rfl

/-- Inverse application of `positionalPermIso`. -/
@[simp, grind =] theorem positionalPermIso_symm_apply {W : Finset α → Prop} (e : α ≃ α)
    (he : ∀ S : Finset α, W (S.map e.toEmbedding) ↔ W S) (S : Finset α) :
    (positionalPermIso e he).symm S = S.map e.symm.toEmbedding := by rfl

/-- A board permutation preserving `W` preserves and reflects penults of
`positionalDigraph W`. -/
theorem isPenult_positionalDigraph_map_iff {W : Finset α → Prop} (e : α ≃ α)
    (he : ∀ S : Finset α, W (S.map e.toEmbedding) ↔ W S) (S : Finset α) :
    IsPenult (positionalDigraph W) (S.map e.toEmbedding) ↔ IsPenult (positionalDigraph W) S :=
  isPenult_iso_iff (positionalPermIso e he)

private lemma even_card_iff_of_twoStep_positionalDigraph {W : Finset α → Prop} {S P : Finset α}
    (hSP : ReflTransGen
      (fun A B ↦ ∃ T, (positionalDigraph W).Adj A T ∧ (positionalDigraph W).Adj T B) S P) :
    Even S.card ↔ Even P.card := by
  induction hSP with
  | refl => rfl
  | @tail A B _ hAB ih =>
    obtain ⟨T, hAT, hTB⟩ := hAB
    have h1 := card_eq_succ_of_positionalDigraph_adj hAT
    have h2 := card_eq_succ_of_positionalDigraph_adj hTB
    have hB : B.card = A.card + 2 := by omega
    have hev2 : Even 2 := ⟨1, rfl⟩
    simp only [ih, hB, Nat.even_add, hev2, iff_true]

/-- **Odd-Penult First-Player Win Criterion**: in a finite positional game with `W Finset.univ`
and `¬ W ∅`, if every penult has odd cardinality, then the empty board `∅` is an N-position
(first-player win). -/
theorem isNPosition_empty_of_forall_isPenult_odd [Fintype α] {W : Finset α → Prop}
    (hUniv : W Finset.univ) (hEmpty : ¬ W ∅)
    (hOdd : ∀ S : Finset α, IsPenult (positionalDigraph W) S → Odd S.card) :
    (positionalDigraph W).IsNPosition (wellFounded_flip_positionalDigraph W) ∅ := by
  rw [Digraph.isNPosition_iff_not_isPPosition]
  intro hP
  have hns : ¬ (positionalDigraph W).IsSink ∅ :=
    fun hs ↦ hEmpty ((isSink_positionalDigraph_iff_of_univ hUniv).mp hs)
  obtain ⟨P, h0P, hPenP⟩ := exists_twoStep_isPenult_of_isPPosition hP hns
  have hEvenP : Even P.card := (even_card_iff_of_twoStep_positionalDigraph h0P).mp (by simp)
  exact Nat.not_even_iff_odd.mpr (hOdd P hPenP) hEvenP

/-- **Even-Penult Second-Player Win Criterion**: in a finite positional game with `W Finset.univ`
and no single-token win (`∀ x, ¬ W {x}`), if every penult has even cardinality, then the empty
board `∅` is a P-position (second-player win). -/
theorem isPPosition_empty_of_forall_isPenult_even [Fintype α] {W : Finset α → Prop}
    (hUniv : W Finset.univ) (hSingle : ∀ x : α, ¬ W {x})
    (hEven : ∀ S : Finset α, IsPenult (positionalDigraph W) S → Even S.card) :
    (positionalDigraph W).IsPPosition (wellFounded_flip_positionalDigraph W) ∅ := by
  rw [← not_not (a := (positionalDigraph W).IsPPosition _ ∅),
    ← Digraph.isNPosition_iff_not_isPPosition]
  intro hN
  obtain ⟨T, ⟨-, x, hx, rfl⟩, hPT⟩ := Digraph.isNPosition_iff.mp hN
  have hTx : (∅ : Finset α).cons x hx = {x} := rfl
  have hnsT : ¬ (positionalDigraph W).IsSink ((∅ : Finset α).cons x hx) :=
    fun hs ↦ hSingle x (hTx ▸ (isSink_positionalDigraph_iff_of_univ hUniv).mp hs)
  obtain ⟨P, hTP, hPenP⟩ := exists_twoStep_isPenult_of_isPPosition hPT hnsT
  have hNotEvenP : ¬ Even P.card := by
    rw [← even_card_iff_of_twoStep_positionalDigraph hTP, hTx, Finset.card_singleton]
    exact Nat.not_even_one
  exact hNotEvenP (hEven P hPenP)

end PositionalDigraph

section DualPositionalDigraph
variable {α : Type*}

/-- The impartial normal-play game digraph of a dual token-removal game on board `α` with terminal
predicate `E : Finset α → Prop`: from a non-terminal configuration `S`, a legal move removes a
single token `x ∈ S`. -/
def dualPositionalDigraph (E : Finset α → Prop) : Digraph (Finset α) where
  Adj S T := ¬ E S ∧ ∃ (x : α) (hx : x ∉ T), S = T.cons x hx

/-- Definitional unfolding of `dualPositionalDigraph`. -/
lemma dualPositionalDigraph_def (E : Finset α → Prop) :
    dualPositionalDigraph E =
      ⟨fun S T ↦ ¬ E S ∧ ∃ (x : α) (hx : x ∉ T), S = T.cons x hx⟩ := by rfl

/-- Adjacency characterization for `dualPositionalDigraph`. -/
@[simp, grind =] theorem dualPositionalDigraph_adj_iff [DecidableEq α] {E : Finset α → Prop}
    {S T : Finset α} :
    (dualPositionalDigraph E).Adj S T ↔ ¬ E S ∧ ∃ x ∈ S, T = S.erase x := by
  rw [dualPositionalDigraph_def]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨x, hx, hT⟩ ↦
    ⟨x, hT ▸ Finset.notMem_erase x S, by rw [Finset.cons_eq_insert, hT, Finset.insert_erase hx]⟩⟩
  rintro ⟨x, hx, rfl⟩
  rw [Finset.cons_eq_insert]
  exact ⟨x, Finset.mem_insert_self x T, (Finset.erase_insert hx).symm⟩

/-- Reverse adjacency in `dualPositionalDigraph` is well-founded on any board `α`, since
`S.card` strictly decreases along every token removal. -/
theorem wellFounded_flip_dualPositionalDigraph (E : Finset α → Prop) :
    WellFounded (flip (dualPositionalDigraph E).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := Finset.card) fun {S T} hST ↦ by
    rcases hST with ⟨-, x, hx, rfl⟩; rw [Finset.card_cons]; omega

/-- `dualPositionalDigraph` is out-locally finite on any board `α`. -/
theorem isOutLocallyFinite_dualPositionalDigraph (E : Finset α → Prop) :
    (dualPositionalDigraph E).IsOutLocallyFinite := fun S ↦
  (Finset.finite_toSet S.powerset).subset fun T ⟨_, _, _, hS⟩ ↦ by
    rw [Finset.mem_coe, Finset.mem_powerset, hS]; exact fun _ hy ↦ Finset.mem_cons.mpr (.inr hy)

/-- A configuration `S` is a sink of `dualPositionalDigraph` if and only if `E S` holds or `S` is
empty. -/
theorem isSink_dualPositionalDigraph_iff {E : Finset α → Prop} {S : Finset α} :
    (dualPositionalDigraph E).IsSink S ↔ E S ∨ S = ∅ := by
  classical
  rw [Digraph.isSink_iff, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun h T hST ↦ h.elim hST.1 fun he ↦ ?_⟩
  · by_cases hE : E S
    · exact .inl hE
    · exact .inr fun x hx ↦ h (S.erase x) (dualPositionalDigraph_adj_iff.mpr ⟨hE, x, hx, rfl⟩)
  · obtain ⟨-, x, hx, -⟩ := dualPositionalDigraph_adj_iff.mp hST; exact he x hx

/-- When `E ∅` holds, sinks of `dualPositionalDigraph` coincide with configurations satisfying
`E`. -/
theorem isSink_dualPositionalDigraph_iff_of_empty {E : Finset α → Prop} (hEmpty : E ∅)
    {S : Finset α} : (dualPositionalDigraph E).IsSink S ↔ E S := by
  rw [isSink_dualPositionalDigraph_iff]
  exact ⟨fun h ↦ h.elim id fun heq ↦ heq ▸ hEmpty, .inl⟩

/-- When `E ∅` holds, `S` is an ult of `dualPositionalDigraph` if and only if `¬ E S` and
removing some token `x ∈ S` reaches a terminal configuration. -/
theorem isUlt_dualPositionalDigraph_iff_of_empty [DecidableEq α] {E : Finset α → Prop}
    (hEmpty : E ∅) {S : Finset α} :
    IsUlt (dualPositionalDigraph E) S ↔ ¬ E S ∧ ∃ x ∈ S, E (S.erase x) := by
  rw [isUlt_iff_exists_adj_isSink]
  simp only [dualPositionalDigraph_adj_iff, isSink_dualPositionalDigraph_iff_of_empty hEmpty]
  exact ⟨fun ⟨_, ⟨hns, x, hx, rfl⟩, hE⟩ ↦ ⟨hns, x, hx, hE⟩,
    fun ⟨hns, x, hx, hE⟩ ↦ ⟨S.erase x, ⟨hns, x, hx, rfl⟩, hE⟩⟩

/-- When `E ∅` holds, `S` is a penult of `dualPositionalDigraph` if and only if `¬ E S` and
removing any token `x ∈ S` yields a non-terminal configuration from which some further removal
`y ∈ S.erase x` terminates the game. -/
theorem isPenult_dualPositionalDigraph_iff_of_empty [DecidableEq α] {E : Finset α → Prop}
    (hEmpty : E ∅) {S : Finset α} :
    IsPenult (dualPositionalDigraph E) S ↔
      ¬ E S ∧ ∀ x ∈ S, ¬ E (S.erase x) ∧ ∃ y ∈ S.erase x, E ((S.erase x).erase y) := by
  rw [isPenult_iff, isSink_dualPositionalDigraph_iff_of_empty hEmpty]
  refine and_congr_right fun hns ↦ ⟨fun hall x hx ↦
    (isUlt_dualPositionalDigraph_iff_of_empty hEmpty).mp
      (hall (S.erase x) (dualPositionalDigraph_adj_iff.mpr ⟨hns, x, hx, rfl⟩)), fun hall T hST ↦ ?_⟩
  obtain ⟨-, x, hx, rfl⟩ := dualPositionalDigraph_adj_iff.mp hST
  exact (isUlt_dualPositionalDigraph_iff_of_empty hEmpty).mpr (hall x hx)

/-- Complement isomorphism `S ↦ Finset.univ \ S` from `positionalDigraph W` onto
`dualPositionalDigraph E` whenever `E S ↔ W (Finset.univ \ S)`. -/
def positionalDualIso [DecidableEq α] [Fintype α] {W E : Finset α → Prop}
    (hWE : ∀ S : Finset α, E S ↔ W (Finset.univ \ S)) :
    (positionalDigraph W).Iso (dualPositionalDigraph E) where
  toFun S := Finset.univ \ S
  invFun S := Finset.univ \ S
  left_inv S := Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  right_inv S := Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  map_rel_iff' {S T} := by
    simp only [Equiv.coe_fn_mk, dualPositionalDigraph_adj_iff, positionalDigraph_adj_iff,
      hWE (Finset.univ \ S), Finset.sdiff_sdiff_eq_self (Finset.subset_univ S), Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun hx ↦ ⟨fun h ↦ ?_, ?_⟩
    · have hT := congrArg (Finset.univ \ ·) h
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)] at hT
      rw [hT]; ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      tauto
    · rintro rfl; ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      tauto

/-- Definitional unfolding of `positionalDualIso`. -/
lemma positionalDualIso_def [DecidableEq α] [Fintype α] {W E : Finset α → Prop}
    (hWE : ∀ S : Finset α, E S ↔ W (Finset.univ \ S)) (S : Finset α) :
    positionalDualIso hWE S = Finset.univ \ S := by rfl

/-- Forward application of `positionalDualIso`. -/
@[simp, grind =] theorem positionalDualIso_apply [DecidableEq α] [Fintype α]
    {W E : Finset α → Prop} (hWE : ∀ S : Finset α, E S ↔ W (Finset.univ \ S)) (S : Finset α) :
    positionalDualIso hWE S = Finset.univ \ S := by rfl

/-- Inverse application of `positionalDualIso`. -/
@[simp, grind =] theorem positionalDualIso_symm_apply [DecidableEq α] [Fintype α]
    {W E : Finset α → Prop} (hWE : ∀ S : Finset α, E S ↔ W (Finset.univ \ S)) (S : Finset α) :
    (positionalDualIso hWE).symm S = Finset.univ \ S := by rfl

/-- Under complement duality `E S ↔ W (Finset.univ \ S)`, `S` is a penult of
`dualPositionalDigraph E` if and only if `Finset.univ \ S` is a penult of
`positionalDigraph W`. -/
theorem isPenult_dualPositionalDigraph_iff [DecidableEq α] [Fintype α] {W E : Finset α → Prop}
    (hWE : ∀ S : Finset α, E S ↔ W (Finset.univ \ S)) (S : Finset α) :
    IsPenult (dualPositionalDigraph E) S ↔
      IsPenult (positionalDigraph W) (Finset.univ \ S) := by
  simpa only [positionalDualIso_apply, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using
    (isPenult_iso_iff (positionalDualIso hWE) (s := Finset.univ \ S))

end DualPositionalDigraph

end Papers.arxiv_2408_01837
