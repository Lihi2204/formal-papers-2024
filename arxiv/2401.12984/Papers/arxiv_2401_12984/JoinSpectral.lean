module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12984.Preliminaries

/-!
# Join-Union Spectral Carriers, Perron Ordering, and Majorization

This module builds on `Papers.arxiv-2401.12984.Preliminaries` to provide the canonical join-union
graph carriers, Perron-vector inner-copy ordering (`Lemma 2.4`), and majorization
edge-rotation reductions used in `MatchingSpectral.lean` and `StarFactorSpectral.lean`, under
standard Lean axioms.

## Main declarations

- **Canonical carriers & isomorphisms**: `cliqueUnion`, `joinCliqueUnion`, `joinIndepUnion`,
  `cliqueJoinIso`, `indepJoinIso`, `card_joinCliqueUnion_verts`, `card_cliqueJoinIso_verts`,
  `joinCliqueUnionSnocIso`, `joinIndepUnionSnocIso`.
- **Perron symmetry & ordering (`Lemma 2.4`)**: `perron_joinCliqueUnion_inl_eq`,
  `perron_joinCliqueUnion_inr_eq`, `perron_joinCliqueUnion_inr_le_of_le`,
  `perron_joinCliqueUnion_inr_mono`, `perron_joinIndepUnion_inr_le_of_le`,
  `perron_joinIndepUnion_inr_mono`.
- **Majorization reductions**: `alphaSpectralRadius_joinCliqueUnion_le_cliqueJoinIso`,
  `alphaSpectralRadius_joinCliqueUnion_eq_cliqueJoinIso_iff_of_monotone`,
  `alphaSpectralRadius_joinIndepUnion_le_indepJoinIso`,
  `alphaSpectralRadius_joinIndepUnion_eq_indepJoinIso_iff_of_monotone`,
  `alphaSpectralRadius_cliqueJoinIso_one_lt_two`, `alphaSpectralRadius_joinIndepUnion_zero_le`.

## Source correspondence

Corresponds to Lemma 2.4 in Section 2 and the join-graph majorization reductions
of Sections 3–4 of `arXiv:2401.12984v1` (`main.tex`);
spanning-subgraph embeddings and three-block equitable quotients live in `ThreeBlockQuotients.lean`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2401_12984

/-! ### 1. Canonical Join-Union Graph Carriers, Connectedness, and Isomorphisms -/

section JoinConstructions

/-- Disjoint union `K_{m_0} ∪ ⋯ ∪ K_{m_{t-1}}` of `t` cliques on `Σ i : Fin t, Fin (m i)`. -/
def cliqueUnion (t : ℕ) (m : Fin t → ℕ) : SimpleGraph (Σ i : Fin t, Fin (m i)) where
  Adj x y := x.1 = y.1 ∧ x ≠ y
  symm := ⟨by intro _ _ ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by intro _ ⟨_, h2⟩; exact h2 rfl⟩

/-- Definitional unfolding of `cliqueUnion`. -/
theorem cliqueUnion_def (t : ℕ) (m : Fin t → ℕ) :
    (cliqueUnion t m).Adj = fun x y ↦ x.1 = y.1 ∧ x ≠ y := rfl

@[simp, grind =] theorem cliqueUnion_adj (t : ℕ) (m : Fin t → ℕ) (x y : Σ i : Fin t, Fin (m i)) :
    (cliqueUnion t m).Adj x y ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl

/-- Decidable adjacency relation on `cliqueUnion t m`. -/
@[instance_reducible]
instance instDecidableRelCliqueUnionAdj (t : ℕ) (m : Fin t → ℕ) :
    DecidableRel (cliqueUnion t m).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.1 = y.1 ∧ x ≠ y))

/-- Complete join `K_s ∨ (K_{m_0} ∪ ⋯ ∪ K_{m_{t-1}})` on `Fin s ⊕ Σ i : Fin t, Fin (m i)`. -/
def joinCliqueUnion (s t : ℕ) (m : Fin t → ℕ) : SimpleGraph (Fin s ⊕ Σ i : Fin t, Fin (m i)) :=
  SimpleGraph.join (⊤ : SimpleGraph (Fin s)) (cliqueUnion t m)

/-- Definitional unfolding of `joinCliqueUnion`. -/
theorem joinCliqueUnion_def (s t : ℕ) (m : Fin t → ℕ) :
    joinCliqueUnion s t m = SimpleGraph.join (⊤ : SimpleGraph (Fin s)) (cliqueUnion t m) := rfl

/-- Decidable adjacency relation on `joinCliqueUnion s t m`. -/
@[instance_reducible]
instance instDecidableRelJoinCliqueUnionAdj (s t : ℕ) (m : Fin t → ℕ) :
    DecidableRel (joinCliqueUnion s t m).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.join (⊤ : SimpleGraph (Fin s)) (cliqueUnion t m)).Adj)

@[simp] theorem joinCliqueUnion_adj_inl_inl {s t : ℕ} {m : Fin t → ℕ} (p q : Fin s) :
    (joinCliqueUnion s t m).Adj (.inl p) (.inl q) ↔ p ≠ q := by simp [joinCliqueUnion]

@[simp] theorem joinCliqueUnion_adj_inl_inr {s t : ℕ} {m : Fin t → ℕ} (p : Fin s)
    (w : Σ i : Fin t, Fin (m i)) : (joinCliqueUnion s t m).Adj (.inl p) (.inr w) := trivial

@[simp] theorem joinCliqueUnion_adj_inr_inl {s t : ℕ} {m : Fin t → ℕ}
    (w : Σ i : Fin t, Fin (m i)) (p : Fin s) :
    (joinCliqueUnion s t m).Adj (.inr w) (.inl p) := trivial

@[simp] theorem joinCliqueUnion_adj_inr_inr {s t : ℕ} {m : Fin t → ℕ}
    (x y : Σ i : Fin t, Fin (m i)) :
    (joinCliqueUnion s t m).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl

/-- Join `s K_1 ∨ (K_{m_0} ∪ ⋯ ∪ K_{m_{t-1}})` on `Fin s ⊕ Σ i : Fin t, Fin (m i)`. -/
def joinIndepUnion (s t : ℕ) (m : Fin t → ℕ) : SimpleGraph (Fin s ⊕ Σ i : Fin t, Fin (m i)) :=
  SimpleGraph.join (⊥ : SimpleGraph (Fin s)) (cliqueUnion t m)

/-- Definitional unfolding of `joinIndepUnion`. -/
theorem joinIndepUnion_def (s t : ℕ) (m : Fin t → ℕ) :
    joinIndepUnion s t m = SimpleGraph.join (⊥ : SimpleGraph (Fin s)) (cliqueUnion t m) := rfl

/-- Decidable adjacency relation on `joinIndepUnion s t m`. -/
@[instance_reducible]
instance instDecidableRelJoinIndepUnionAdj (s t : ℕ) (m : Fin t → ℕ) :
    DecidableRel (joinIndepUnion s t m).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.join (⊥ : SimpleGraph (Fin s)) (cliqueUnion t m)).Adj)

@[simp] theorem joinIndepUnion_adj_inl_inl {s t : ℕ} {m : Fin t → ℕ} (p q : Fin s) :
    ¬ (joinIndepUnion s t m).Adj (.inl p) (.inl q) := by simp [joinIndepUnion]

@[simp] theorem joinIndepUnion_adj_inl_inr {s t : ℕ} {m : Fin t → ℕ} (p : Fin s)
    (w : Σ i : Fin t, Fin (m i)) : (joinIndepUnion s t m).Adj (.inl p) (.inr w) := trivial

@[simp] theorem joinIndepUnion_adj_inr_inl {s t : ℕ} {m : Fin t → ℕ}
    (w : Σ i : Fin t, Fin (m i)) (p : Fin s) :
    (joinIndepUnion s t m).Adj (.inr w) (.inl p) := trivial

@[simp] theorem joinIndepUnion_adj_inr_inr {s t : ℕ} {m : Fin t → ℕ}
    (x y : Σ i : Fin t, Fin (m i)) :
    (joinIndepUnion s t m).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl

/-- Canonical carrier for `K_s ∨ (a K_1 ∪ K_b)` on `Fin s ⊕ (Fin a ⊕ Fin b)`. -/
def cliqueJoinIso (s a b : ℕ) : SimpleGraph (Fin s ⊕ (Fin a ⊕ Fin b)) :=
  SimpleGraph.join (⊤ : SimpleGraph (Fin s))
    ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))

/-- Definitional unfolding of `cliqueJoinIso`. -/
theorem cliqueJoinIso_def (s a b : ℕ) : cliqueJoinIso s a b =
    SimpleGraph.join (⊤ : SimpleGraph (Fin s))
      ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))) := rfl

@[simp] theorem cliqueJoinIso_adj_inl_inl {s a b : ℕ} (p q : Fin s) :
    (cliqueJoinIso s a b).Adj (.inl p) (.inl q) ↔ p ≠ q := by simp [cliqueJoinIso]

@[simp] theorem cliqueJoinIso_adj_inl_inr {s a b : ℕ} (p : Fin s) (w : Fin a ⊕ Fin b) :
    (cliqueJoinIso s a b).Adj (.inl p) (.inr w) := trivial

@[simp] theorem cliqueJoinIso_adj_inr_inl {s a b : ℕ} (w : Fin a ⊕ Fin b) (p : Fin s) :
    (cliqueJoinIso s a b).Adj (.inr w) (.inl p) := trivial

@[simp] theorem cliqueJoinIso_adj_inr_inr_inl_inl {s a b : ℕ} (j k : Fin a) :
    ¬ (cliqueJoinIso s a b).Adj (.inr (.inl j)) (.inr (.inl k)) := by simp [cliqueJoinIso]

@[simp] theorem cliqueJoinIso_adj_inr_inr_inl_inr {s a b : ℕ} (j : Fin a) (w : Fin b) :
    ¬ (cliqueJoinIso s a b).Adj (.inr (.inl j)) (.inr (.inr w)) := by simp [cliqueJoinIso]

@[simp] theorem cliqueJoinIso_adj_inr_inr_inr_inl {s a b : ℕ} (w : Fin b) (j : Fin a) :
    ¬ (cliqueJoinIso s a b).Adj (.inr (.inr w)) (.inr (.inl j)) := by simp [cliqueJoinIso]

@[simp] theorem cliqueJoinIso_adj_inr_inr_inr_inr {s a b : ℕ} (w z : Fin b) :
    (cliqueJoinIso s a b).Adj (.inr (.inr w)) (.inr (.inr z)) ↔ w ≠ z := by simp [cliqueJoinIso]

/-- Canonical carrier for `s K_1 ∨ (a K_1 ∪ K_b)` on `Fin s ⊕ (Fin a ⊕ Fin b)`. -/
def indepJoinIso (s a b : ℕ) : SimpleGraph (Fin s ⊕ (Fin a ⊕ Fin b)) :=
  SimpleGraph.join (⊥ : SimpleGraph (Fin s))
    ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))

/-- Definitional unfolding of `indepJoinIso`. -/
theorem indepJoinIso_def (s a b : ℕ) : indepJoinIso s a b =
    SimpleGraph.join (⊥ : SimpleGraph (Fin s))
      ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))) := rfl

@[simp] theorem indepJoinIso_adj_inl_inl {s a b : ℕ} (p q : Fin s) :
    ¬ (indepJoinIso s a b).Adj (.inl p) (.inl q) := by simp [indepJoinIso]

@[simp] theorem indepJoinIso_adj_inl_inr {s a b : ℕ} (p : Fin s) (w : Fin a ⊕ Fin b) :
    (indepJoinIso s a b).Adj (.inl p) (.inr w) := trivial

@[simp] theorem indepJoinIso_adj_inr_inl {s a b : ℕ} (w : Fin a ⊕ Fin b) (p : Fin s) :
    (indepJoinIso s a b).Adj (.inr w) (.inl p) := trivial

@[simp] theorem indepJoinIso_adj_inr_inr_inl_inl {s a b : ℕ} (j k : Fin a) :
    ¬ (indepJoinIso s a b).Adj (.inr (.inl j)) (.inr (.inl k)) := by simp [indepJoinIso]

@[simp] theorem indepJoinIso_adj_inr_inr_inl_inr {s a b : ℕ} (j : Fin a) (w : Fin b) :
    ¬ (indepJoinIso s a b).Adj (.inr (.inl j)) (.inr (.inr w)) := by simp [indepJoinIso]

@[simp] theorem indepJoinIso_adj_inr_inr_inr_inl {s a b : ℕ} (w : Fin b) (j : Fin a) :
    ¬ (indepJoinIso s a b).Adj (.inr (.inr w)) (.inr (.inl j)) := by simp [indepJoinIso]

@[simp] theorem indepJoinIso_adj_inr_inr_inr_inr {s a b : ℕ} (w z : Fin b) :
    (indepJoinIso s a b).Adj (.inr (.inr w)) (.inr (.inr z)) ↔ w ≠ z := by simp [indepJoinIso]

@[instance_reducible]
private instance instDecidableRelBotSumTopAdj (a b : ℕ) :
    DecidableRel (((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b)))).Adj
  | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)
  | .inr u, .inr v => inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin b)).Adj u v))

/-- Decidable adjacency relation on `cliqueJoinIso s a b`. -/
@[instance_reducible]
instance instDecidableRelCliqueJoinIsoAdj (s a b : ℕ) : DecidableRel (cliqueJoinIso s a b).Adj :=
  fun x y ↦ match x, y with
  | .inl p, .inl q => inferInstanceAs (Decidable (p ≠ q))
  | .inl _, .inr _ | .inr _, .inl _ => isTrue True.intro
  | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr _) |
      .inr (.inr _), .inr (.inl _) => isFalse (by simp)
  | .inr (.inr u), .inr (.inr v) => inferInstanceAs (Decidable (u ≠ v))

/-- Decidable adjacency relation on `indepJoinIso s a b`. -/
@[instance_reducible]
instance instDecidableRelIndepJoinIsoAdj (s a b : ℕ) : DecidableRel (indepJoinIso s a b).Adj :=
  fun x y ↦ match x, y with
  | .inl _, .inl _ => isFalse id
  | .inl _, .inr _ | .inr _, .inl _ => isTrue True.intro
  | .inr (.inl _), .inr (.inl _) | .inr (.inl _), .inr (.inr _) |
      .inr (.inr _), .inr (.inl _) => isFalse (by simp)
  | .inr (.inr u), .inr (.inr v) => inferInstanceAs (Decidable (u ≠ v))

/-- Vertex cardinality of `joinCliqueUnion s t m` (and `joinIndepUnion s t m`). -/
theorem card_joinCliqueUnion_verts (s t : ℕ) (m : Fin t → ℕ) :
    Fintype.card (Fin s ⊕ Σ i : Fin t, Fin (m i)) = s + ∑ i, m i := by
  simp [Fintype.card_sum, Fintype.card_sigma]

/-- Vertex cardinality of `cliqueJoinIso s a b` (and `indepJoinIso s a b`). -/
theorem card_cliqueJoinIso_verts (s a b : ℕ) :
    Fintype.card (Fin s ⊕ (Fin a ⊕ Fin b)) = s + a + b := by simp [Fintype.card_sum, add_assoc]

/-- `joinIndepUnion s t m` is a spanning subgraph of `joinCliqueUnion s t m`. -/
theorem joinIndepUnion_le_joinCliqueUnion (s t : ℕ) (m : Fin t → ℕ) :
    joinIndepUnion s t m ≤ joinCliqueUnion s t m := by
  rintro (u | _) (v | _) <;> simp [joinIndepUnion, joinCliqueUnion]

/-- For `2 ≤ s`, `joinIndepUnion s t m` is a strict spanning subgraph of `joinCliqueUnion s t m`. -/
theorem joinIndepUnion_lt_joinCliqueUnion {s t : ℕ} (hs : 2 ≤ s) (m : Fin t → ℕ) :
    joinIndepUnion s t m < joinCliqueUnion s t m := by
  refine lt_of_le_of_ne (joinIndepUnion_le_joinCliqueUnion s t m) fun heq ↦ ?_
  have hadj : (joinCliqueUnion s t m).Adj (.inl ⟨0, by omega⟩) (.inl ⟨1, hs⟩) := by simp
  rw [← heq] at hadj; exact joinIndepUnion_adj_inl_inl _ _ hadj

@[simp] theorem joinIndepUnion_zero_eq_joinCliqueUnion (t : ℕ) (m : Fin t → ℕ) :
    joinIndepUnion 0 t m = joinCliqueUnion 0 t m := by
  ext (u | _) (v | _); · exact u.elim0
  · exact u.elim0
  · exact v.elim0
  · rfl

@[simp] theorem joinIndepUnion_one_eq_joinCliqueUnion (t : ℕ) (m : Fin t → ℕ) :
    joinIndepUnion 1 t m = joinCliqueUnion 1 t m := by
  ext (u | _) (v | _); · simp [Subsingleton.elim u v]
  · rfl
  · rfl
  · rfl

/-- `indepJoinIso s a b` is a spanning subgraph of `cliqueJoinIso s a b`. -/
theorem indepJoinIso_le_cliqueJoinIso (s a b : ℕ) : indepJoinIso s a b ≤ cliqueJoinIso s a b := by
  rintro (u | _) (v | _) <;> simp [indepJoinIso, cliqueJoinIso]

/-- For `2 ≤ s`, `indepJoinIso s a b` is a strict spanning subgraph of `cliqueJoinIso s a b`. -/
theorem indepJoinIso_lt_cliqueJoinIso {s a b : ℕ} (hs : 2 ≤ s) :
    indepJoinIso s a b < cliqueJoinIso s a b := by
  refine lt_of_le_of_ne (indepJoinIso_le_cliqueJoinIso s a b) fun heq ↦ ?_
  have hadj : (cliqueJoinIso s a b).Adj (.inl ⟨0, by omega⟩) (.inl ⟨1, hs⟩) := by
    simp [cliqueJoinIso]
  rw [← heq] at hadj; simp [indepJoinIso] at hadj

@[simp] theorem indepJoinIso_one_eq_cliqueJoinIso (a b : ℕ) :
    indepJoinIso 1 a b = cliqueJoinIso 1 a b := by
  ext (u | _) (v | _); · simp [indepJoinIso, cliqueJoinIso, Subsingleton.elim u v]
  · rfl
  · rfl
  · rfl

/-- Connectedness of `joinCliqueUnion s t m` whenever `1 ≤ s`. -/
theorem connected_joinCliqueUnion {s t : ℕ} (hs : 1 ≤ s) (m : Fin t → ℕ) :
    (joinCliqueUnion s t m).Connected := by
  let p₀ : Fin s := ⟨0, hs⟩; have : Nonempty (Fin s ⊕ Σ i : Fin t, Fin (m i)) := ⟨.inl p₀⟩
  have hreach : ∀ x, (joinCliqueUnion s t m).Reachable (.inl p₀) x := by
    rintro (p | _)
    · by_cases hp : p₀ = p
      · subst hp; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [hp])
    · exact SimpleGraph.Adj.reachable trivial
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Connectedness of `joinIndepUnion s t m` whenever `1 ≤ s`, `1 ≤ t`, and `∀ i, 1 ≤ m i`. -/
theorem connected_joinIndepUnion {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {m : Fin t → ℕ}
    (hm : ∀ i, 1 ≤ m i) : (joinIndepUnion s t m).Connected := by
  let p₀ : Fin s := ⟨0, hs⟩; let w₀ : Σ i : Fin t, Fin (m i) := ⟨⟨0, ht⟩, ⟨0, hm _⟩⟩
  have : Nonempty (Fin s ⊕ Σ i : Fin t, Fin (m i)) := ⟨.inl p₀⟩
  have hreach : ∀ x, (joinIndepUnion s t m).Reachable (.inl p₀) x := by
    rintro (p | _)
    · exact (SimpleGraph.Adj.reachable
        (show (joinIndepUnion s t m).Adj (.inl p₀) (.inr w₀) from trivial)).trans
          (SimpleGraph.Adj.reachable
            (show (joinIndepUnion s t m).Adj (.inr w₀) (.inl p) from trivial))
    · exact SimpleGraph.Adj.reachable trivial
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Connectedness of `cliqueJoinIso s a b` whenever `1 ≤ s`. -/
theorem connected_cliqueJoinIso {s a b : ℕ} (hs : 1 ≤ s) : (cliqueJoinIso s a b).Connected := by
  let p₀ : Fin s := ⟨0, hs⟩; have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨.inl p₀⟩
  have hreach : ∀ x, (cliqueJoinIso s a b).Reachable (.inl p₀) x := by
    rintro (p | _)
    · by_cases hp : p₀ = p
      · subst hp; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp [cliqueJoinIso, hp])
    · exact SimpleGraph.Adj.reachable trivial
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Connectedness of `indepJoinIso s a b` whenever `1 ≤ s` and `1 ≤ a + b`. -/
theorem connected_indepJoinIso {s a b : ℕ} (hs : 1 ≤ s) (hab : 1 ≤ a + b) :
    (indepJoinIso s a b).Connected := by
  let p₀ : Fin s := ⟨0, hs⟩; have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := ⟨.inl p₀⟩
  obtain ⟨w₀⟩ : Nonempty (Fin a ⊕ Fin b) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl ⟨0, ha⟩⟩
  have hreach : ∀ x, (indepJoinIso s a b).Reachable (.inl p₀) x := by
    rintro (p | _)
    · exact (SimpleGraph.Adj.reachable
        (show (indepJoinIso s a b).Adj (.inl p₀) (.inr w₀) from trivial)).trans
          (SimpleGraph.Adj.reachable
            (show (indepJoinIso s a b).Adj (.inr w₀) (.inl p) from trivial))
    · exact SimpleGraph.Adj.reachable trivial
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Canonical vertex equivalence `(Σ i : Fin (a + 1), Fin (snoc (fun _ ↦ 1) b i)) ≃ Fin a ⊕ Fin b`.
-/
def snocEquiv (a b : ℕ) :
    (Σ i : Fin (a + 1), Fin (@Fin.snoc a (fun _ ↦ ℕ) (fun _ ↦ 1) b i)) ≃ (Fin a ⊕ Fin b) where
  toFun x :=
    if h : x.1.1 < a then .inl ⟨x.1.1, h⟩
    else .inr ⟨x.2.1, by
      have hi : x.1 = Fin.last a := Fin.ext (by have := x.1.2; simp; omega)
      have hlen : @Fin.snoc a (fun _ ↦ ℕ) (fun _ ↦ 1) b x.1 = b := by rw [hi, Fin.snoc_last]
      exact x.2.2.trans_eq hlen⟩
  invFun
    | .inl j => ⟨j.castSucc, ⟨0, by simp [Fin.snoc_castSucc]⟩⟩
    | .inr v => ⟨Fin.last a, ⟨v.1, by simp [Fin.snoc_last, v.2]⟩⟩
  left_inv := by
    rintro ⟨i, u⟩; by_cases h : i.1 < a
    · simp only [h, ↓reduceDIte]
      have hi : (⟨i.1, h⟩ : Fin a).castSucc = i := Fin.ext rfl
      have hu1 : @Fin.snoc a (fun _ ↦ ℕ) (fun _ ↦ 1) b i = 1 := by rw [← hi, Fin.snoc_castSucc]
      have hu0 : u.1 = 0 := by have := u.2; omega
      refine Sigma.ext hi (heq_of_eq (Fin.ext ?_)); cases hi; exact hu0.symm
    · simp only [h, ↓reduceDIte]
      have hi : i = Fin.last a := Fin.ext (by have := i.2; simp; omega)
      subst hi; rfl
  right_inv := by
    rintro (j | v); · simp [Fin.val_castSucc, j.2]
    · have h : ¬ (Fin.last a).1 < a := by simp
      simp

/-- Canonical isomorphism `(K_1 ∪ ⋯ ∪ K_1 ∪ K_b) ≃g (a K_1 ∪ K_b)` along `Fin.snoc`. -/
def cliqueUnionSnocIso (a b : ℕ) :
    cliqueUnion (a + 1) (Fin.snoc (fun _ : Fin a ↦ 1) b) ≃g
      ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))) where
  toEquiv := snocEquiv a b
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    change ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))).Adj
      (snocEquiv a b ⟨i, u⟩) (snocEquiv a b ⟨j, v⟩) ↔ _
    by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
    · simp only [snocEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, SimpleGraph.sum_adj_inl,
        SimpleGraph.bot_adj, cliqueUnion_adj, false_iff, not_and]
      intro hij; subst hij
      have hi_eq : (⟨i.1, hi⟩ : Fin a).castSucc = i := Fin.ext rfl
      have hu1 : @Fin.snoc a (fun _ ↦ ℕ) (fun _ ↦ 1) b i = 1 := by
        rw [← hi_eq, Fin.snoc_castSucc]
      intro hne; apply hne; congr 1; apply Fin.ext; have := u.2; have := v.2; omega
    · simp only [snocEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, SimpleGraph.not_adj_sum_inl_inr,
        cliqueUnion_adj, false_iff, not_and]
      intro hij; subst hij; exact absurd hi hj
    · simp only [snocEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, cliqueUnion_adj]
      have hu_lt : u.1 < b := by
        have hi' : i = Fin.last a := Fin.ext (by have := i.2; simp; omega)
        have hlen : @Fin.snoc a (fun _ ↦ ℕ) (fun _ ↦ 1) b i = b := by rw [hi', Fin.snoc_last]
        exact u.2.trans_eq hlen
      have hnot : ¬ ((⊥ : SimpleGraph (Fin a)) ⊕g (⊤ : SimpleGraph (Fin b))).Adj
          (.inr ⟨u.1, hu_lt⟩) (.inl ⟨j.1, hj⟩) := by simp
      simp only [hnot, false_iff, not_and]; intro hij; subst hij; exact absurd hj hi
    · have hi' : i = Fin.last a := Fin.ext (by have := i.2; simp; omega)
      have hj' : j = Fin.last a := Fin.ext (by have := j.2; simp; omega)
      subst hi' hj'
      simp only [snocEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte, SimpleGraph.sum_adj_inr,
        SimpleGraph.top_adj, cliqueUnion_adj, true_and, ne_eq, Sigma.mk.injEq, heq_eq_eq,
        Fin.ext_iff]

/-- Canonical isomorphism `joinCliqueUnion s (a + 1) (Fin.snoc (fun _ ↦ 1) b) ≃g
cliqueJoinIso s a b`. -/
def joinCliqueUnionSnocIso (s a b : ℕ) :
    joinCliqueUnion s (a + 1) (Fin.snoc (fun _ : Fin a ↦ 1) b) ≃g cliqueJoinIso s a b :=
  SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl (cliqueUnionSnocIso a b)

/-- Canonical isomorphism `joinIndepUnion s (a + 1) (Fin.snoc (fun _ ↦ 1) b) ≃g
indepJoinIso s a b`. -/
def joinIndepUnionSnocIso (s a b : ℕ) :
    joinIndepUnion s (a + 1) (Fin.snoc (fun _ ↦ 1) b) ≃g indepJoinIso s a b :=
  SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl (cliqueUnionSnocIso a b)

end JoinConstructions

/-! ### 2. Perron Vector Symmetry and Inner-Copy Ordering (`Lemma 2.4`) -/

section PerronOrdering

private def innerSwapFiberEquiv {t : ℕ} (m : Fin t → ℕ) (i : Fin t) (u v : Fin (m i))
    (j : Fin t) : Fin (m j) ≃ Fin (m j) :=
  if h : j = i then
    (finCongr (congrArg m h)).trans ((Equiv.swap u v).trans (finCongr (congrArg m h.symm)))
  else Equiv.refl _

private def cliqueUnionInnerSwapIso {t : ℕ} (m : Fin t → ℕ) (i : Fin t) (u v : Fin (m i)) :
    cliqueUnion t m ≃g cliqueUnion t m :=
  { Equiv.sigmaCongrRight (innerSwapFiberEquiv m i u v) with
    map_rel_iff' := fun {x y} ↦ by
      change (cliqueUnion t m).Adj
        (Equiv.sigmaCongrRight (innerSwapFiberEquiv m i u v) x)
        (Equiv.sigmaCongrRight (innerSwapFiberEquiv m i u v) y) ↔ _
      simp only [cliqueUnion_adj, ne_eq,
        (Equiv.sigmaCongrRight (innerSwapFiberEquiv m i u v)).injective.eq_iff]; rfl }

/-- Degree and neighbor-sum formula at an inner-clique vertex `.inr ⟨i, u⟩` of
`SimpleGraph.join H (cliqueUnion t m)` when `x` is constant on the outer block and on the `i`-th
inner clique. -/
lemma join_inr_degree_and_sum {s t : ℕ} {m : Fin t → ℕ} (H : SimpleGraph (Fin s))
    [DecidableRel H.Adj] {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {c₀ : ℝ}
    (h_inl : ∀ p : Fin s, x (.inl p) = c₀) (i : Fin t) (u : Fin (m i))
    (h_inr : ∀ w : Fin (m i), x (.inr ⟨i, w⟩) = x (.inr ⟨i, u⟩)) :
    (SimpleGraph.join H (cliqueUnion t m)).degree (.inr ⟨i, u⟩) = s + (m i - 1) ∧
      ∑ z ∈ (SimpleGraph.join H (cliqueUnion t m)).neighborFinset (.inr ⟨i, u⟩), x z =
        (s : ℝ) * c₀ + ((m i - 1 : ℕ) : ℝ) * x (.inr ⟨i, u⟩) := by
  let G := SimpleGraph.join H (cliqueUnion t m)
  let inlSet : Finset (Fin s ⊕ Σ k, Fin (m k)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let inrSet : Finset (Fin s ⊕ Σ k, Fin (m k)) := (Finset.univ.erase u).map
    ⟨fun w ↦ Sum.inr ⟨i, w⟩, fun a b h ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩
  have hnbr : G.neighborFinset (.inr ⟨i, u⟩) = inlSet ∪ inrSet := by
    ext (p | ⟨j, w⟩)
    · simp [G, inlSet, inrSet, SimpleGraph.mem_neighborFinset]
    · simp only [G, inlSet, inrSet, SimpleGraph.mem_neighborFinset, SimpleGraph.join_adj_inr,
        cliqueUnion_adj, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Finset.mem_erase,
        false_or]
      constructor
      · rintro ⟨rfl, hne⟩; exact ⟨w, ⟨fun hwu ↦ hne (congrArg _ hwu.symm), trivial⟩, rfl⟩
      · rintro ⟨w', ⟨hw', _⟩, heq⟩; injection heq with heq'; cases heq'
        exact ⟨rfl, fun h ↦ hw' (eq_of_heq (Sigma.mk.inj h).2).symm⟩
  have hdisj : Disjoint inlSet inrSet := Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨_, -, rfl⟩ := Finset.mem_map.mp hz₁; obtain ⟨_, -, hw⟩ := Finset.mem_map.mp hz₂
    cases hw
  refine ⟨?_, ?_⟩
  · rw [← G.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj]
    simp [inlSet, inrSet]
  · rw [hnbr, Finset.sum_union hdisj]
    have hsum1 : ∑ z ∈ inlSet, x z = (s : ℝ) * c₀ := by simp [inlSet, h_inl]
    have hsum2 : ∑ z ∈ inrSet, x z = ((m i - 1 : ℕ) : ℝ) * x (.inr ⟨i, u⟩) := by
      rw [Finset.sum_map]
      calc ∑ w ∈ Finset.univ.erase u, x (.inr ⟨i, w⟩)
          = ∑ _w ∈ Finset.univ.erase u, x (.inr ⟨i, u⟩) :=
            Finset.sum_congr rfl fun w _ ↦ h_inr w
        _ = ((m i - 1 : ℕ) : ℝ) * x (.inr ⟨i, u⟩) := by simp
    rw [hsum1, hsum2]

/-- Outer-clique symmetry of the unit positive Perron vector on `joinCliqueUnion`. -/
theorem perron_joinCliqueUnion_inl_eq {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    {m : Fin t → ℕ} {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinCliqueUnion s t m) *ᵥ x = r • x) (p q : Fin s) :
    x (.inl p) = x (.inl q) := by
  let φ : joinCliqueUnion s t m ≃g joinCliqueUnion s t m :=
    SimpleGraph.Iso.joinCongr ⟨Equiv.swap p q, by simp [(Equiv.swap p q).injective.eq_iff]⟩
      SimpleGraph.Iso.refl
  have h := aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix hα
    (connected_joinCliqueUnion hs m) φ hx_pos hx1 hx_eig (.inl p)
  change x (.inl (Equiv.swap p q p)) = x (.inl p) at h; simpa using h.symm

/-- Inner-clique symmetry of the unit positive Perron vector on `joinCliqueUnion`. -/
theorem perron_joinCliqueUnion_inr_eq {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    {m : Fin t → ℕ} {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinCliqueUnion s t m) *ᵥ x = r • x)
    (i : Fin t) (u v : Fin (m i)) : x (.inr ⟨i, u⟩) = x (.inr ⟨i, v⟩) := by
  let φ : joinCliqueUnion s t m ≃g joinCliqueUnion s t m :=
    SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl (cliqueUnionInnerSwapIso m i u v)
  have h := aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix hα
    (connected_joinCliqueUnion hs m) φ hx_pos hx1 hx_eig (.inr ⟨i, u⟩)
  change x (.inr ⟨i, innerSwapFiberEquiv m i u v i u⟩) = x (.inr ⟨i, u⟩) at h
  simpa [innerSwapFiberEquiv] using h.symm

/-- Outer-independent-set symmetry of the unit positive Perron vector on `joinIndepUnion`. -/
theorem perron_joinIndepUnion_inl_eq {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinIndepUnion s t m) *ᵥ x = r • x) (p q : Fin s) :
    x (.inl p) = x (.inl q) := by
  let φ : joinIndepUnion s t m ≃g joinIndepUnion s t m :=
    SimpleGraph.Iso.joinCongr ⟨Equiv.swap p q, by simp⟩ SimpleGraph.Iso.refl
  have h := aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix hα
    (connected_joinIndepUnion hs ht hm) φ hx_pos hx1 hx_eig (.inl p)
  change x (.inl (Equiv.swap p q p)) = x (.inl p) at h; simpa using h.symm

/-- Inner-clique symmetry of the unit positive Perron vector on `joinIndepUnion`. -/
theorem perron_joinIndepUnion_inr_eq {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinIndepUnion s t m) *ᵥ x = r • x)
    (i : Fin t) (u v : Fin (m i)) : x (.inr ⟨i, u⟩) = x (.inr ⟨i, v⟩) := by
  let φ : joinIndepUnion s t m ≃g joinIndepUnion s t m :=
    SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl (cliqueUnionInnerSwapIso m i u v)
  have h := aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix hα
    (connected_joinIndepUnion hs ht hm) φ hx_pos hx1 hx_eig (.inr ⟨i, u⟩)
  change x (.inr ⟨i, innerSwapFiberEquiv m i u v i u⟩) = x (.inr ⟨i, u⟩) at h
  simpa [innerSwapFiberEquiv] using h.symm

private lemma perron_join_inr_le_aux {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    {m : Fin t → ℕ} (H : SimpleGraph (Fin s)) [DecidableRel H.Adj]
    {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ} (hx_pos : ∀ z, 0 < x z)
    (hx_eig : alphaMatrix α (SimpleGraph.join H (cliqueUnion t m)) *ᵥ x = r • x)
    (h_inl : ∀ p q : Fin s, x (.inl p) = x (.inl q))
    (h_inr : ∀ (k : Fin t) (a b : Fin (m k)), x (.inr ⟨k, a⟩) = x (.inr ⟨k, b⟩))
    {i j : Fin t} (hij : m i ≤ m j) (u : Fin (m i)) (v : Fin (m j)) :
    x (.inr ⟨i, u⟩) ≤ x (.inr ⟨j, v⟩) := by
  let p₀ : Fin s := ⟨0, hs⟩
  obtain ⟨hdeg_i, hsum_i⟩ := join_inr_degree_and_sum H (fun p ↦ h_inl p p₀) i u
    (fun w ↦ h_inr i w u)
  obtain ⟨hdeg_j, hsum_j⟩ := join_inr_degree_and_sum H (fun p ↦ h_inl p p₀) j v
    (fun w ↦ h_inr j w v)
  have hrow_i := congrFun hx_eig (.inr ⟨i, u⟩); have hrow_j := congrFun hx_eig (.inr ⟨j, v⟩)
  rw [alphaMatrix_mulVec_apply, hdeg_i, hsum_i, Pi.smul_apply, smul_eq_mul, Nat.cast_add] at hrow_i
  rw [alphaMatrix_mulVec_apply, hdeg_j, hsum_j, Pi.smul_apply, smul_eq_mul, Nat.cast_add] at hrow_j
  let Ci : ℝ := r - α * ((s : ℝ) + ((m i - 1 : ℕ) : ℝ)) - ((m i - 1 : ℕ) : ℝ)
  let Cj : ℝ := r - α * ((s : ℝ) + ((m j - 1 : ℕ) : ℝ)) - ((m j - 1 : ℕ) : ℝ)
  have heq_i : Ci * x (.inr ⟨i, u⟩) = (s : ℝ) * x (.inl p₀) := by dsimp [Ci]; linarith
  have heq_j : Cj * x (.inr ⟨j, v⟩) = (s : ℝ) * x (.inl p₀) := by dsimp [Cj]; linarith
  have rhs_pos : 0 < (s : ℝ) * x (.inl p₀) := mul_pos (Nat.cast_pos.mpr hs) (hx_pos (.inl p₀))
  have hCj_pos : 0 < Cj := pos_of_mul_pos_left (heq_j.trans_gt rhs_pos) (hx_pos (.inr ⟨j, v⟩)).le
  have hsub_le : ((m i - 1 : ℕ) : ℝ) ≤ ((m j - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right hij 1)
  have hCj_le_Ci : Cj ≤ Ci := by dsimp [Ci, Cj]; nlinarith
  have hmul : Cj * x (.inr ⟨i, u⟩) ≤ Cj * x (.inr ⟨j, v⟩) :=
    (mul_le_mul_of_nonneg_right hCj_le_Ci (hx_pos (.inr ⟨i, u⟩)).le).trans_eq (heq_i.trans
      heq_j.symm)
  exact le_of_mul_le_mul_left hmul hCj_pos

/-- Pointwise inner-copy Perron ordering on `joinCliqueUnion`. -/
theorem perron_joinCliqueUnion_inr_le_of_le {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    {m : Fin t → ℕ} {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinCliqueUnion s t m) *ᵥ x = r • x)
    {i j : Fin t} (hij : m i ≤ m j) (u : Fin (m i)) (v : Fin (m j)) :
    x (.inr ⟨i, u⟩) ≤ x (.inr ⟨j, v⟩) :=
  perron_join_inr_le_aux hα hs (⊤ : SimpleGraph (Fin s)) hx_pos hx_eig
    (perron_joinCliqueUnion_inl_eq hα hs hx_pos hx1 hx_eig)
    (perron_joinCliqueUnion_inr_eq hα hs hx_pos hx1 hx_eig) hij u v

/-- Monotone inner-copy Perron ordering on `joinCliqueUnion`. -/
theorem perron_joinCliqueUnion_inr_mono {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    {m : Fin t → ℕ} (hm_mono : Monotone m) {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinCliqueUnion s t m) *ᵥ x = r • x)
    {i j : Fin t} (hij : i ≤ j) (u : Fin (m i)) (v : Fin (m j)) :
    x (.inr ⟨i, u⟩) ≤ x (.inr ⟨j, v⟩) :=
  perron_joinCliqueUnion_inr_le_of_le hα hs hx_pos hx1 hx_eig (hm_mono hij) u v

/-- Pointwise inner-copy Perron ordering on `joinIndepUnion`. -/
theorem perron_joinIndepUnion_inr_le_of_le {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) {m : Fin t → ℕ} (hm : ∀ k, 1 ≤ m k)
    {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinIndepUnion s t m) *ᵥ x = r • x)
    {i j : Fin t} (hij : m i ≤ m j) (u : Fin (m i)) (v : Fin (m j)) :
    x (.inr ⟨i, u⟩) ≤ x (.inr ⟨j, v⟩) :=
  perron_join_inr_le_aux hα hs (⊥ : SimpleGraph (Fin s)) hx_pos hx_eig
    (perron_joinIndepUnion_inl_eq hα hs ht hm hx_pos hx1 hx_eig)
    (perron_joinIndepUnion_inr_eq hα hs ht hm hx_pos hx1 hx_eig) hij u v

/-- Monotone inner-copy Perron ordering on `joinIndepUnion`. -/
theorem perron_joinIndepUnion_inr_mono {α : ℝ} (hα : 0 ≤ α) {s t : ℕ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) {m : Fin t → ℕ} (hm : ∀ k, 1 ≤ m k) (hm_mono : Monotone m)
    {x : Fin s ⊕ (Σ i : Fin t, Fin (m i)) → ℝ} {r : ℝ}
    (hx_pos : ∀ z, 0 < x z) (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : alphaMatrix α (joinIndepUnion s t m) *ᵥ x = r • x)
    {i j : Fin t} (hij : i ≤ j) (u : Fin (m i)) (v : Fin (m j)) :
    x (.inr ⟨i, u⟩) ≤ x (.inr ⟨j, v⟩) :=
  perron_joinIndepUnion_inr_le_of_le hα hs ht hm hx_pos hx1 hx_eig (hm_mono hij) u v

end PerronOrdering

/-! ### 3. Majorization Edge-Rotation Reduction for `joinCliqueUnion` and `joinIndepUnion` -/

section MajorizationReduction

private def bigCount {t : ℕ} (m : Fin t → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin t ↦ 2 ≤ m i).card

private lemma cliqueUnion_iso_of_bigCount_le_one {t M : ℕ} (ht : 2 ≤ t) {m : Fin t → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hM : ∑ i, m i = M) (hbc : bigCount m ≤ 1) :
    Nonempty (cliqueUnion t m ≃g
      ((⊥ : SimpleGraph (Fin (t - 1))) ⊕g (⊤ : SimpleGraph (Fin (M - (t - 1)))))) := by
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ m hne
  have h_one : ∀ i : Fin t, i ≠ imax → m i = 1 := fun i hne_i ↦ by
    by_contra hne1
    have h2i : 2 ≤ m i := by have := hm i; omega
    have h2m : 2 ≤ m imax := h2i.trans (himax i (Finset.mem_univ i))
    have hgt : 1 < bigCount m := Finset.one_lt_card.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2i⟩,
       imax, Finset.mem_filter.mpr ⟨Finset.mem_univ imax, h2m⟩, hne_i⟩
    omega
  have hM_eq : m imax = M - (t - 1) := by
    have hsum := (Finset.add_sum_erase Finset.univ m (Finset.mem_univ imax)).symm
    have herase : ∑ i ∈ Finset.univ.erase imax, m i = t - 1 := by
      calc ∑ i ∈ Finset.univ.erase imax, m i
          = ∑ _i ∈ Finset.univ.erase imax, 1 :=
            Finset.sum_congr rfl fun i hi ↦ h_one i (Finset.mem_erase.mp hi).1
        _ = t - 1 := by simp [Finset.card_erase_of_mem]
    omega
  let e_cast : Fin t ≃ Fin ((t - 1) + 1) := finCongr (by omega)
  let σ : Fin ((t - 1) + 1) ≃ Fin t :=
    (Equiv.swap (Fin.last (t - 1)) (e_cast imax)).trans e_cast.symm
  have hmσ : ∀ k : Fin ((t - 1) + 1),
      m (σ k) = @Fin.snoc (t - 1) (fun _ ↦ ℕ) (fun _ ↦ 1) (M - (t - 1)) k := fun k ↦ by
    by_cases hk : k = Fin.last (t - 1)
    · subst hk; simp [σ, hM_eq]
    · have hklt : k.1 < t - 1 := by have := k.2; simp [Fin.ext_iff] at hk; omega
      have hkne : σ k ≠ imax := fun h ↦ hk (σ.injective (by simp [σ, h]))
      have hcast : (⟨k.1, hklt⟩ : Fin (t - 1)).castSucc = k := Fin.ext rfl
      rw [h_one (σ k) hkne, ← hcast, Fin.snoc_castSucc]
  let e_sig : (Σ k : Fin ((t - 1) + 1),
      Fin (@Fin.snoc (t - 1) (fun _ ↦ ℕ) (fun _ ↦ 1) (M - (t - 1)) k)) ≃
      (Σ i : Fin t, Fin (m i)) :=
    { toFun := fun ⟨k, u⟩ ↦ ⟨σ k, finCongr (hmσ k).symm u⟩
      invFun := fun ⟨i, u⟩ ↦ ⟨σ.symm i, finCongr (by rw [← hmσ (σ.symm i), σ.apply_symm_apply]) u⟩
      left_inv := fun ⟨k, u⟩ ↦ Sigma.ext (σ.symm_apply_apply k) (by
        simp [finCongr, Fin.heq_ext_iff])
      right_inv := fun ⟨i, u⟩ ↦ Sigma.ext (σ.apply_symm_apply i) (by
        simp [finCongr, Fin.heq_ext_iff]) }
  have hiso : cliqueUnion ((t - 1) + 1) (Fin.snoc (fun _ : Fin (t - 1) ↦ 1) (M - (t - 1))) ≃g
      cliqueUnion t m :=
    { toEquiv := e_sig
      map_rel_iff' := fun {x y} ↦ by
        change (cliqueUnion t m).Adj (e_sig x) (e_sig y) ↔ _
        simp only [cliqueUnion_adj, ne_eq, e_sig.injective.eq_iff]
        simp [e_sig, σ.injective.eq_iff] }
  exact ⟨hiso.symm.trans (cliqueUnionSnocIso (t - 1) (M - (t - 1)))⟩

private def mergeStepSizes {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) : Fin t → ℕ :=
  fun j ↦ if j = i₀ then 1 else if j = imax then m imax + (m i₀ - 1) else m j

private lemma sigma_ext_val {t : ℕ} {f : Fin t → ℕ} {x y : Σ j : Fin t, Fin (f j)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨xf, ⟨xv, hx⟩⟩; rcases y with ⟨yf, ⟨yv, hy⟩⟩
  dsimp only at h1 h2; subst h1 h2; rfl

private def mergeStepToFun {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax) :
    (Σ j : Fin t, Fin (m j)) → Σ j : Fin t, Fin (mergeStepSizes m i₀ imax j)
  | ⟨j, w⟩ =>
    if hj0 : j = i₀ then
      if hw0 : w.1 = 0 then ⟨i₀, ⟨0, by simp [mergeStepSizes]⟩⟩
      else ⟨imax, ⟨m imax + (w.1 - 1), by
        have := w.2; subst hj0; simp [mergeStepSizes, hne.symm]; omega⟩⟩
    else if hjm : j = imax then
      ⟨imax, ⟨w.1, by have := w.2; subst hjm; simp [mergeStepSizes, hne.symm]; omega⟩⟩
    else ⟨j, ⟨w.1, by simp [mergeStepSizes, hj0, hjm]⟩⟩

private def mergeStepInvFun {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) :
    (Σ j : Fin t, Fin (mergeStepSizes m i₀ imax j)) → Σ j : Fin t, Fin (m j)
  | ⟨j, w⟩ =>
    if hj0 : j = i₀ then ⟨i₀, ⟨0, by have := hm i₀; omega⟩⟩
    else if hjm : j = imax then
      if hlt : w.1 < m imax then ⟨imax, ⟨w.1, hlt⟩⟩
      else ⟨i₀, ⟨w.1 - m imax + 1, by
        subst hjm; have hy := w.2; simp only [mergeStepSizes, hne.symm, ↓reduceIte] at hy; omega⟩⟩
    else ⟨j, ⟨w.1, by
      have hy := w.2; simp only [mergeStepSizes, hj0, hjm, ↓reduceIte] at hy; exact hy⟩⟩

private lemma mergeStepToFun_i₀_zero {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    {w : Fin (m i₀)} (hw0 : w.1 = 0) :
    mergeStepToFun m i₀ imax hne ⟨i₀, w⟩ = ⟨i₀, ⟨0, by simp [mergeStepSizes]⟩⟩ := by
  simp [mergeStepToFun, hw0]

private lemma mergeStepToFun_i₀_pos {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    {w : Fin (m i₀)} (hw0 : w.1 ≠ 0) :
    mergeStepToFun m i₀ imax hne ⟨i₀, w⟩ =
      ⟨imax, ⟨m imax + (w.1 - 1), by have := w.2; simp [mergeStepSizes, hne.symm]; omega⟩⟩ := by
  simp [mergeStepToFun, hw0]

private lemma mergeStepToFun_imax {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    (w : Fin (m imax)) :
    mergeStepToFun m i₀ imax hne ⟨imax, w⟩ =
      ⟨imax, ⟨w.1, by have := w.2; simp [mergeStepSizes, hne.symm]; omega⟩⟩ := by
  simp [mergeStepToFun, hne.symm]

private lemma mergeStepToFun_other {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    {j : Fin t} (hj0 : j ≠ i₀) (hjm : j ≠ imax) (w : Fin (m j)) :
    mergeStepToFun m i₀ imax hne ⟨j, w⟩ =
      ⟨j, ⟨w.1, by simp [mergeStepSizes, hj0, hjm]⟩⟩ := by
  simp [mergeStepToFun, hj0, hjm]

private lemma mergeStepInvFun_i₀ {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) (w : Fin (mergeStepSizes m i₀ imax i₀)) :
    mergeStepInvFun m i₀ imax hne hm ⟨i₀, w⟩ = ⟨i₀, ⟨0, by have := hm i₀; omega⟩⟩ := by
  simp [mergeStepInvFun]

private lemma mergeStepInvFun_imax_lt {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) {w : Fin (mergeStepSizes m i₀ imax imax)} (hlt : w.1 < m imax) :
    mergeStepInvFun m i₀ imax hne hm ⟨imax, w⟩ = ⟨imax, ⟨w.1, hlt⟩⟩ := by
  simp [mergeStepInvFun, hne.symm, hlt]

private lemma mergeStepInvFun_imax_ge {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) {w : Fin (mergeStepSizes m i₀ imax imax)} (hlt : ¬ w.1 < m imax) :
    mergeStepInvFun m i₀ imax hne hm ⟨imax, w⟩ =
      ⟨i₀, ⟨w.1 - m imax + 1, by
        have hy := w.2; simp only [mergeStepSizes, hne.symm, ↓reduceIte] at hy; omega⟩⟩ := by
  simp [mergeStepInvFun, hne.symm, hlt]

private lemma mergeStepInvFun_other {t : ℕ} (m : Fin t → ℕ) (i₀ imax : Fin t) (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) {j : Fin t} (hj0 : j ≠ i₀) (hjm : j ≠ imax)
    (w : Fin (mergeStepSizes m i₀ imax j)) :
    mergeStepInvFun m i₀ imax hne hm ⟨j, w⟩ =
      ⟨j, ⟨w.1, by
        have hy := w.2; simp only [mergeStepSizes, hj0, hjm, ↓reduceIte] at hy; exact hy⟩⟩ := by
  simp [mergeStepInvFun, hj0, hjm]

private lemma mergeStep_left_inv {t : ℕ} {m : Fin t → ℕ} {i₀ imax : Fin t} (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) (x : Σ j : Fin t, Fin (m j)) :
    mergeStepInvFun m i₀ imax hne hm (mergeStepToFun m i₀ imax hne x) = x := by
  rcases x with ⟨j, w⟩
  by_cases hj0 : j = i₀
  · subst hj0; by_cases hw0 : w.1 = 0
    · rw [mergeStepToFun_i₀_zero m _ _ hne hw0, mergeStepInvFun_i₀]
      exact sigma_ext_val rfl hw0.symm
    · have hnotlt : ¬ m imax + (w.1 - 1) < m imax := by omega
      rw [mergeStepToFun_i₀_pos m _ _ hne hw0, mergeStepInvFun_imax_ge m _ _ hne hm hnotlt]
      exact sigma_ext_val rfl (by dsimp; omega)
  · by_cases hjm : j = imax
    · subst hjm; rw [mergeStepToFun_imax m _ _ hne, mergeStepInvFun_imax_lt m _ _ hne hm w.2]
    · rw [mergeStepToFun_other m _ _ hne hj0 hjm, mergeStepInvFun_other m _ _ hne hm hj0 hjm]

private lemma mergeStep_right_inv {t : ℕ} {m : Fin t → ℕ} {i₀ imax : Fin t} (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) (y : Σ j : Fin t, Fin (mergeStepSizes m i₀ imax j)) :
    mergeStepToFun m i₀ imax hne (mergeStepInvFun m i₀ imax hne hm y) = y := by
  rcases y with ⟨j, w⟩
  by_cases hj0 : j = i₀
  · subst hj0; rw [mergeStepInvFun_i₀ m _ _ hne hm, mergeStepToFun_i₀_zero m _ _ hne rfl]
    have hw1 : mergeStepSizes m j imax j = 1 := by simp [mergeStepSizes]
    exact sigma_ext_val rfl (by have := w.2; dsimp; omega)
  · by_cases hjm : j = imax
    · subst hjm; by_cases hlt : w.1 < m j
      · rw [mergeStepInvFun_imax_lt m _ _ hne hm hlt, mergeStepToFun_imax]
      · have hne0 : w.1 - m j + 1 ≠ 0 := by omega
        rw [mergeStepInvFun_imax_ge m _ _ hne hm hlt, mergeStepToFun_i₀_pos m _ _ hne hne0]
        exact sigma_ext_val rfl (by dsimp; omega)
    · rw [mergeStepInvFun_other m _ _ hne hm hj0 hjm, mergeStepToFun_other m _ _ hne hj0 hjm]

private def mergeStepEquiv {t : ℕ} {m : Fin t → ℕ} {i₀ imax : Fin t} (hne : i₀ ≠ imax)
    (hm : ∀ j, 1 ≤ m j) :
    (Σ j : Fin t, Fin (m j)) ≃ (Σ j : Fin t, Fin (mergeStepSizes m i₀ imax j)) where
  toFun := mergeStepToFun m i₀ imax hne
  invFun := mergeStepInvFun m i₀ imax hne hm
  left_inv := mergeStep_left_inv hne hm
  right_inv := mergeStep_right_inv hne hm

private lemma majorization_join_aux {α : ℝ} (hα : 0 ≤ α) {s t M : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t)
    (H₀ : SimpleGraph (Fin s)) [DecidableRel H₀.Adj] (hH₀ : H₀ = ⊤ ∨ H₀ = ⊥) :
    ∀ K : ℕ, ∀ {m : Fin t → ℕ}, (∀ i, 1 ≤ m i) → ∑ i, m i = M → bigCount m = K →
      (K ≤ 1 → Nonempty (SimpleGraph.join H₀ (cliqueUnion t m) ≃g
        SimpleGraph.join H₀
          ((⊥ : SimpleGraph (Fin (t - 1))) ⊕g (⊤ : SimpleGraph (Fin (M - (t - 1))))))) ∧
      (2 ≤ K → alphaSpectralRadius α (SimpleGraph.join H₀ (cliqueUnion t m)) <
        alphaSpectralRadius α (SimpleGraph.join H₀
          ((⊥ : SimpleGraph (Fin (t - 1))) ⊕g (⊤ : SimpleGraph (Fin (M - (t - 1))))))) := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro m hm hM hK
    refine ⟨fun hle ↦ ?_, fun hge2 ↦ ?_⟩
    · obtain ⟨e⟩ := cliqueUnion_iso_of_bigCount_le_one ht hm hM (hK ▸ hle)
      exact ⟨SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl e⟩
    · classical
      let S_big := Finset.univ.filter fun i : Fin t ↦ 2 ≤ m i
      obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ m
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have herase_pos : 0 < (S_big.erase imax).card := by
        have hcard : S_big.card = K := hK
        have hle := Finset.card_erase_le (s := S_big) (a := imax)
        by_cases hmem : imax ∈ S_big
        · rw [Finset.card_erase_of_mem hmem]; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp herase_pos
      have hi₀_ne : i₀ ≠ imax := (Finset.mem_erase.mp hi₀_mem).1
      have hi₀_2 : 2 ≤ m i₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hi₀_mem).2).2
      have himax_2 : 2 ≤ m imax := hi₀_2.trans (himax i₀ (Finset.mem_univ i₀))
      let m' := mergeStepSizes m i₀ imax
      have hm' : ∀ j, 1 ≤ m' j := fun j ↦ by
        dsimp [m', mergeStepSizes]; split_ifs <;> [omega; omega; exact hm j]
      have hM' : ∑ j, m' j = M := by
        have h1 := (Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i₀)).symm
        have h2 := (Finset.add_sum_erase (Finset.univ.erase i₀) m'
          (Finset.mem_erase.mpr ⟨hi₀_ne.symm, Finset.mem_univ imax⟩)).symm
        have h3 := (Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)).symm
        have h4 := (Finset.add_sum_erase (Finset.univ.erase i₀) m
          (Finset.mem_erase.mpr ⟨hi₀_ne.symm, Finset.mem_univ imax⟩)).symm
        have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase imax, m' j =
            ∑ j ∈ (Finset.univ.erase i₀).erase imax, m j := Finset.sum_congr rfl fun j hj ↦ by
          have hj1 := (Finset.mem_erase.mp hj).1
          have hj0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [m', mergeStepSizes, hj0, hj1]
        have v0 : m' i₀ = 1 := by simp [m', mergeStepSizes]
        have vm : m' imax = m imax + (m i₀ - 1) := by simp [m', mergeStepSizes, hi₀_ne.symm]
        omega
      have hS_eq : (Finset.univ.filter fun j : Fin t ↦ 2 ≤ m' j) = S_big.erase i₀ := by
        ext j; simp only [S_big, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hj0 : j = i₀
        · subst hj0; simp [m', mergeStepSizes]
        · by_cases hjm : j = imax
          · subst hjm; simp [m', mergeStepSizes, hi₀_ne.symm, himax_2]; omega
          · simp [m', mergeStepSizes, hj0, hjm]
      have hK' : bigCount m' < K := by
        have hS_card : S_big.card = K := hK
        have hi₀_in : i₀ ∈ S_big := (Finset.mem_erase.mp hi₀_mem).2
        rw [bigCount, hS_eq, Finset.card_erase_of_mem hi₀_in, hS_card]
        omega
      let G := SimpleGraph.join H₀ (cliqueUnion t m)
      let G' := SimpleGraph.join H₀ (cliqueUnion t m')
      have hG_conn : G.Connected := by
        rcases hH₀ with rfl | rfl
        · exact connected_joinCliqueUnion hs m
        · exact connected_joinIndepUnion hs (by omega) hm
      obtain ⟨x, ⟨hx_pos, hx1, hx_eig⟩, -⟩ :=
        existsUnique_pos_unit_eigenvector_alphaSpectralRadius hα hG_conn
      let v₀ : Fin s ⊕ Σ j, Fin (m j) := .inr ⟨i₀, ⟨0, by omega⟩⟩
      let u₀ : Fin s ⊕ Σ j, Fin (m j) := .inr ⟨imax, ⟨0, by omega⟩⟩
      have hvu : x v₀ ≤ x u₀ := by
        have heq_inl : ∀ p q : Fin s, x (.inl p) = x (.inl q) := fun p q ↦ by
          let φ : G ≃g G := SimpleGraph.Iso.joinCongr
            ⟨Equiv.swap p q, fun {a b} ↦ by
              rcases hH₀ with rfl | rfl <;> simp [(Equiv.swap p q).injective.eq_iff]⟩
            SimpleGraph.Iso.refl
          have h := aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix hα hG_conn φ hx_pos hx1
            hx_eig (.inl p)
          change x (.inl (Equiv.swap p q p)) = x (.inl p) at h; simpa using h.symm
        have heq_inr : ∀ (k : Fin t) (a b : Fin (m k)), x (.inr ⟨k, a⟩) = x (.inr ⟨k, b⟩) :=
          fun k a b ↦ by
            let φ : G ≃g G :=
              SimpleGraph.Iso.joinCongr SimpleGraph.Iso.refl (cliqueUnionInnerSwapIso m k a b)
            have h := aut_apply_eq_of_pos_unit_eigenvector_alphaMatrix hα hG_conn φ hx_pos hx1
              hx_eig (.inr ⟨k, a⟩)
            change x (.inr ⟨k, innerSwapFiberEquiv m k a b k a⟩) = x (.inr ⟨k, a⟩) at h
            simpa [innerSwapFiberEquiv] using h.symm
        exact perron_join_inr_le_aux hα hs H₀ hx_pos hx_eig heq_inl heq_inr
          (himax i₀ (Finset.mem_univ i₀)) _ _
      let W : Set (Fin s ⊕ Σ j, Fin (m j)) :=
        {z | ∃ w : Fin (m i₀), w.1 ≠ 0 ∧ z = .inr ⟨i₀, w⟩}
      have hW_ne : W.Nonempty := ⟨.inr ⟨i₀, ⟨1, by omega⟩⟩, ⟨1, by omega⟩, by simp⟩
      have hW_sub : W ⊆ G.neighborSet v₀ \ insert u₀ (G.neighborSet u₀) := by
        rintro _ ⟨w, hw0, rfl⟩
        simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_insert_iff, not_or]
        refine ⟨⟨rfl, fun h ↦ hw0 ?_⟩, fun h ↦ hi₀_ne ?_, fun h ↦ hi₀_ne.symm h.1⟩
        · exact (congrArg (fun z : Σ k, Fin (m k) ↦ z.2.1) h).symm
        · exact (Sigma.mk.inj (Sum.inr.inj h)).1
      have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
      have hrot_lt : alphaSpectralRadius α G < alphaSpectralRadius α (G.rotateEdges u₀ v₀ W) :=
        alphaSpectralRadius_lt_rotateEdges hα hG_conn (fun z ↦ (hx_pos z).le) hx_ne
          (by rw [alphaMatrix_congr_decEq α (Classical.decEq _) _]; exact hx_eig) hvu hW_sub hW_ne
      let esig := mergeStepEquiv hi₀_ne hm
      let etot := (Equiv.refl (Fin s)).sumCongr esig
      have hrot_le : G.rotateEdges u₀ v₀ W ≤ G'.comap etot := by
        rintro (p | a) (q | b) hadj
        · rw [SimpleGraph.rotateEdges_adj] at hadj
          rcases hadj with ⟨hadjG, -⟩ | ⟨hpu, -⟩ | ⟨hqu, -⟩
          · exact hadjG
          · exact False.elim (Sum.inl_ne_inr hpu)
          · exact False.elim (Sum.inl_ne_inr hqu)
        · trivial
        · trivial
        · have hne_ab : a ≠ b := fun h ↦ (G.rotateEdges u₀ v₀ W).loopless.irrefl (.inr a) (h ▸ hadj)
          refine ⟨?_, esig.injective.ne hne_ab⟩
          rw [SimpleGraph.rotateEdges_adj] at hadj
          rcases hadj with ⟨⟨hab1, _⟩, hnot⟩ | ⟨hua, hwb, -⟩ | ⟨hub, hwa, -⟩
          · by_cases ha0 : a.1 = i₀
            · have hb0 : b.1 = i₀ := ha0 ▸ hab1.symm
              have h_nz_of_eq : ∀ {x y : Σ k : Fin t, Fin (m k)},
                  x ≠ y → x.1 = i₀ → y.1 = i₀ → x.2.1 = 0 →
                  Sum.inr x = v₀ ∧ Sum.inr y ∈ W ∧ G.Adj v₀ (Sum.inr y) ∧
                    Sum.inr y ≠ u₀ ∧ ¬ G.Adj u₀ (Sum.inr y) := fun {x y} hne hx1 hy1 hx0 ↦ by
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · exact congrArg Sum.inr (sigma_ext_val hx1 hx0)
                · exact ⟨y.2.cast (congrArg m hy1),
                    fun hy0 ↦ hne (sigma_ext_val (hx1.trans hy1.symm)
                      (by dsimp at hx0 hy0 ⊢; omega)),
                    congrArg Sum.inr (sigma_ext_val hy1 rfl)⟩
                · exact ⟨hy1.symm, fun h ↦ hne (sigma_ext_val (hx1.trans hy1.symm) (by
                    have hval := congrArg (fun z : Σ k, Fin (m k) ↦ z.2.1) h
                    dsimp at hx0 hval; omega))⟩
                · intro h; exact hi₀_ne (hy1.symm.trans (congrArg Sigma.fst (Sum.inr.inj h)))
                · intro h; exact hi₀_ne (hy1.symm.trans h.1.symm)
              have ha_nz : a.2.1 ≠ 0 := fun h0 ↦ hnot (Or.inl (h_nz_of_eq hne_ab ha0 hb0 h0))
              have hb_nz : b.2.1 ≠ 0 := fun h0 ↦ hnot (Or.inr (h_nz_of_eq hne_ab.symm hb0 ha0 h0))
              simp [esig, mergeStepEquiv, mergeStepToFun, ha0, hb0, ha_nz, hb_nz]
            · by_cases ham : a.1 = imax
              · have hbm : b.1 = imax := ham ▸ hab1.symm
                have hb0 : ¬ b.1 = i₀ := hab1 ▸ ha0
                simp [esig, mergeStepEquiv, mergeStepToFun, hi₀_ne.symm, ham, hbm]
              · have hb0 : ¬ b.1 = i₀ := hab1 ▸ ha0
                have hbm : ¬ b.1 = imax := hab1 ▸ ham
                simp [esig, mergeStepEquiv, mergeStepToFun, hb0, hbm, hab1]
          · obtain ⟨w, hw0, hbw⟩ := hwb
            have ha : a = ⟨imax, ⟨0, by omega⟩⟩ := Sum.inr.inj hua
            have hb : b = ⟨i₀, w⟩ := Sum.inr.inj hbw
            subst ha hb; simp [esig, mergeStepEquiv, mergeStepToFun, hi₀_ne.symm, hw0]
          · obtain ⟨w, hw0, haw⟩ := hwa
            have hb : b = ⟨imax, ⟨0, by omega⟩⟩ := Sum.inr.inj hub
            have ha : a = ⟨i₀, w⟩ := Sum.inr.inj haw
            subst ha hb; simp [esig, mergeStepEquiv, mergeStepToFun, hi₀_ne.symm, hw0]
      have hiso_G' : G'.comap etot ≃g G' := { etot with map_rel_iff' := Iff.rfl }
      have hle_G' : alphaSpectralRadius α (G.rotateEdges u₀ v₀ W) ≤ alphaSpectralRadius α G' :=
        (alphaSpectralRadius_mono hα hrot_le).trans_eq (Iso.alphaSpectralRadius_eq α hiso_G')
      obtain ⟨ih_le, ih_lt⟩ := ih (bigCount m') hK' hm' hM' rfl
      have hG'_le : alphaSpectralRadius α G' ≤ alphaSpectralRadius α (SimpleGraph.join H₀
          ((⊥ : SimpleGraph (Fin (t - 1))) ⊕g (⊤ : SimpleGraph (Fin (M - (t - 1)))))) := by
        by_cases hc : bigCount m' ≤ 1
        · obtain ⟨e⟩ := ih_le hc; exact (Iso.alphaSpectralRadius_eq α e).le
        · exact (ih_lt (by omega)).le
      exact hrot_lt.trans_le (hle_G'.trans hG'_le)

private lemma bigCount_le_one_iff_forall_eq_one_of_monotone {t : ℕ} (ht : 2 ≤ t) {m : Fin t → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hmono : Monotone m) :
    bigCount m ≤ 1 ↔ ∀ i : Fin t, i.1 < t - 1 → m i = 1 := by
  refine ⟨fun hbc i hilt ↦ ?_, fun hall ↦ ?_⟩
  · by_contra hne1
    have h2i : 2 ≤ m i := by have := hm i; omega
    let ilast : Fin t := ⟨t - 1, by omega⟩
    have h2l : 2 ≤ m ilast := h2i.trans (hmono (Fin.le_def.mpr (by dsimp [ilast]; omega)))
    have hne : i ≠ ilast := fun h ↦ by have := congrArg Fin.val h; dsimp [ilast] at this; omega
    have hgt : 1 < bigCount m := Finset.one_lt_card.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2i⟩,
       ilast, Finset.mem_filter.mpr ⟨Finset.mem_univ ilast, h2l⟩, hne⟩
    omega
  · have hsub : (Finset.univ.filter fun i : Fin t ↦ 2 ≤ m i) ⊆ {⟨t - 1, by omega⟩} := by
      intro i hi
      have h2i := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_singleton]
      by_contra hne
      have hilt : i.1 < t - 1 := by have := i.2; simp [Fin.ext_iff] at hne; omega
      have := hall i hilt; omega
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma joinCliqueUnion_majorization_core {α : ℝ} (hα : 0 ≤ α) {s t M : ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) (hM : ∑ i, m i = M) :
    (bigCount m ≤ 1 → Nonempty (joinCliqueUnion s t m ≃g cliqueJoinIso s (t - 1) (M - (t - 1)))) ∧
    (2 ≤ bigCount m → alphaSpectralRadius α (joinCliqueUnion s t m) <
      alphaSpectralRadius α (cliqueJoinIso s (t - 1) (M - (t - 1)))) := by
  obtain ⟨h1, h2⟩ := majorization_join_aux hα hs ht (⊤ : SimpleGraph (Fin s)) (Or.inl rfl)
    (bigCount m) hm hM rfl
  have hiso1 : joinCliqueUnion s t m ≃g SimpleGraph.join (⊤ : SimpleGraph (Fin s))
      (cliqueUnion t m) := SimpleGraph.Iso.refl
  have hiso2 : SimpleGraph.join (⊤ : SimpleGraph (Fin s))
      ((⊥ : SimpleGraph (Fin (t - 1))) ⊕g (⊤ : SimpleGraph (Fin (M - (t - 1))))) ≃g
      cliqueJoinIso s (t - 1) (M - (t - 1)) := SimpleGraph.Iso.refl
  exact ⟨fun hc ↦ let ⟨e⟩ := h1 hc; ⟨hiso1.trans (e.trans hiso2)⟩,
    fun hc ↦ (Iso.alphaSpectralRadius_eq α hiso1).symm ▸
      (Iso.alphaSpectralRadius_eq α hiso2) ▸ h2 hc⟩

private lemma joinIndepUnion_majorization_core {α : ℝ} (hα : 0 ≤ α) {s t M : ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) (hM : ∑ i, m i = M) :
    (bigCount m ≤ 1 → Nonempty (joinIndepUnion s t m ≃g indepJoinIso s (t - 1) (M - (t - 1)))) ∧
    (2 ≤ bigCount m → alphaSpectralRadius α (joinIndepUnion s t m) <
      alphaSpectralRadius α (indepJoinIso s (t - 1) (M - (t - 1)))) := by
  obtain ⟨h1, h2⟩ := majorization_join_aux hα hs ht (⊥ : SimpleGraph (Fin s)) (Or.inr rfl)
    (bigCount m) hm hM rfl
  have hiso1 : joinIndepUnion s t m ≃g SimpleGraph.join (⊥ : SimpleGraph (Fin s))
      (cliqueUnion t m) := SimpleGraph.Iso.refl
  have hiso2 : SimpleGraph.join (⊥ : SimpleGraph (Fin s))
      ((⊥ : SimpleGraph (Fin (t - 1))) ⊕g (⊤ : SimpleGraph (Fin (M - (t - 1))))) ≃g
      indepJoinIso s (t - 1) (M - (t - 1)) := SimpleGraph.Iso.refl
  exact ⟨fun hc ↦ let ⟨e⟩ := h1 hc; ⟨hiso1.trans (e.trans hiso2)⟩,
    fun hc ↦ (Iso.alphaSpectralRadius_eq α hiso1).symm ▸
      (Iso.alphaSpectralRadius_eq α hiso2) ▸ h2 hc⟩

/-- Majorization upper bound for `joinCliqueUnion`: `λ_α(joinCliqueUnion s t m) ≤
λ_α(cliqueJoinIso s (t - 1) (M - (t - 1)))`. -/
theorem alphaSpectralRadius_joinCliqueUnion_le_cliqueJoinIso {α : ℝ} (hα : 0 ≤ α) {s t M : ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) (hM : ∑ i, m i = M) :
    alphaSpectralRadius α (joinCliqueUnion s t m) ≤
      alphaSpectralRadius α (cliqueJoinIso s (t - 1) (M - (t - 1))) := by
  obtain ⟨h1, h2⟩ := joinCliqueUnion_majorization_core hα hs ht hm hM
  by_cases hc : bigCount m ≤ 1
  · obtain ⟨e⟩ := h1 hc; exact (Iso.alphaSpectralRadius_eq α e).le
  · exact (h2 (by omega)).le

/-- Equality characterization for `joinCliqueUnion` vs `cliqueJoinIso` via graph isomorphism. -/
theorem alphaSpectralRadius_joinCliqueUnion_eq_cliqueJoinIso_iff_iso {α : ℝ} (hα : 0 ≤ α)
    {s t M : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hM : ∑ i, m i = M) :
    alphaSpectralRadius α (joinCliqueUnion s t m) =
        alphaSpectralRadius α (cliqueJoinIso s (t - 1) (M - (t - 1))) ↔
      Nonempty (joinCliqueUnion s t m ≃g cliqueJoinIso s (t - 1) (M - (t - 1))) := by
  obtain ⟨h1, h2⟩ := joinCliqueUnion_majorization_core hα hs ht hm hM
  refine ⟨fun heq ↦ h1 ?_, fun ⟨e⟩ ↦ Iso.alphaSpectralRadius_eq α e⟩
  by_contra hc; exact (h2 (by omega)).ne heq

/-- Equality characterization for `joinCliqueUnion` under `Monotone m`. -/
theorem alphaSpectralRadius_joinCliqueUnion_eq_cliqueJoinIso_iff_of_monotone {α : ℝ} (hα : 0 ≤ α)
    {s t M : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hmono : Monotone m) (hM : ∑ i, m i = M) :
    alphaSpectralRadius α (joinCliqueUnion s t m) =
        alphaSpectralRadius α (cliqueJoinIso s (t - 1) (M - (t - 1))) ↔
      ∀ i : Fin t, i.1 < t - 1 → m i = 1 := by
  rw [← bigCount_le_one_iff_forall_eq_one_of_monotone ht hm hmono]
  obtain ⟨h1, h2⟩ := joinCliqueUnion_majorization_core hα hs ht hm hM
  refine ⟨fun heq ↦ ?_, fun hc ↦ let ⟨e⟩ := h1 hc; Iso.alphaSpectralRadius_eq α e⟩
  by_contra hc; exact (h2 (by omega)).ne heq

/-- Majorization upper bound for `joinIndepUnion`: `λ_α(joinIndepUnion s t m) ≤
λ_α(indepJoinIso s (t - 1) (M - (t - 1)))`. -/
theorem alphaSpectralRadius_joinIndepUnion_le_indepJoinIso {α : ℝ} (hα : 0 ≤ α) {s t M : ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) (hM : ∑ i, m i = M) :
    alphaSpectralRadius α (joinIndepUnion s t m) ≤
      alphaSpectralRadius α (indepJoinIso s (t - 1) (M - (t - 1))) := by
  obtain ⟨h1, h2⟩ := joinIndepUnion_majorization_core hα hs ht hm hM
  by_cases hc : bigCount m ≤ 1
  · obtain ⟨e⟩ := h1 hc; exact (Iso.alphaSpectralRadius_eq α e).le
  · exact (h2 (by omega)).le

/-- Equality characterization for `joinIndepUnion` vs `indepJoinIso` via graph isomorphism. -/
theorem alphaSpectralRadius_joinIndepUnion_eq_indepJoinIso_iff_iso {α : ℝ} (hα : 0 ≤ α)
    {s t M : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hM : ∑ i, m i = M) :
    alphaSpectralRadius α (joinIndepUnion s t m) =
        alphaSpectralRadius α (indepJoinIso s (t - 1) (M - (t - 1))) ↔
      Nonempty (joinIndepUnion s t m ≃g indepJoinIso s (t - 1) (M - (t - 1))) := by
  obtain ⟨h1, h2⟩ := joinIndepUnion_majorization_core hα hs ht hm hM
  refine ⟨fun heq ↦ h1 ?_, fun ⟨e⟩ ↦ Iso.alphaSpectralRadius_eq α e⟩
  by_contra hc; exact (h2 (by omega)).ne heq

/-- Equality characterization for `joinIndepUnion` under `Monotone m`. -/
theorem alphaSpectralRadius_joinIndepUnion_eq_indepJoinIso_iff_of_monotone {α : ℝ} (hα : 0 ≤ α)
    {s t M : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hmono : Monotone m) (hM : ∑ i, m i = M) :
    alphaSpectralRadius α (joinIndepUnion s t m) =
        alphaSpectralRadius α (indepJoinIso s (t - 1) (M - (t - 1))) ↔
      ∀ i : Fin t, i.1 < t - 1 → m i = 1 := by
  rw [← bigCount_le_one_iff_forall_eq_one_of_monotone ht hm hmono]
  obtain ⟨h1, h2⟩ := joinIndepUnion_majorization_core hα hs ht hm hM
  refine ⟨fun heq ↦ ?_, fun hc ↦ let ⟨e⟩ := h1 hc; Iso.alphaSpectralRadius_eq α e⟩
  by_contra hc; exact (h2 (by omega)).ne heq

/-- Strict inequality for `joinIndepUnion` when `Monotone m` and some `i.1 < t - 1` has
`2 ≤ m i`. -/
theorem alphaSpectralRadius_joinIndepUnion_lt_indepJoinIso {α : ℝ} (hα : 0 ≤ α) {s t M : ℕ}
    (hs : 1 ≤ s) (ht : 2 ≤ t) {m : Fin t → ℕ} (hm : ∀ i, 1 ≤ m i) (hmono : Monotone m)
    (hM : ∑ i, m i = M) (hex : ∃ i : Fin t, i.1 < t - 1 ∧ 2 ≤ m i) :
    alphaSpectralRadius α (joinIndepUnion s t m) <
      alphaSpectralRadius α (indepJoinIso s (t - 1) (M - (t - 1))) := by
  refine (alphaSpectralRadius_joinIndepUnion_le_indepJoinIso hα hs ht hm hM).lt_of_ne fun heq ↦ ?_
  obtain ⟨i, hilt, h2⟩ := hex
  have h1 := (alphaSpectralRadius_joinIndepUnion_eq_indepJoinIso_iff_of_monotone hα hs ht hm
    hmono hM).mp heq i hilt
  omega

/-- Moving one isolated vertex into `K_1` strictly increases `λ_α` (`1 ≤ a + b`, `0 ≤ α`). -/
theorem alphaSpectralRadius_cliqueJoinIso_one_lt_two {α : ℝ} (hα : 0 ≤ α) {a b : ℕ}
    (hab : 1 ≤ a + b) :
    alphaSpectralRadius α (cliqueJoinIso 1 (a + 1) b) <
      alphaSpectralRadius α (cliqueJoinIso 2 a b) := by
  classical
  let e : (Fin 1 ⊕ (Fin (a + 1) ⊕ Fin b)) ≃ (Fin 2 ⊕ (Fin a ⊕ Fin b)) :=
    { toFun := fun
        | .inl _ => .inl 0
        | .inr (.inl j) => if h : j.1 = 0 then .inl 1 else .inr (.inl ⟨j.1 - 1, by omega⟩)
        | .inr (.inr w) => .inr (.inr w)
      invFun := fun
        | .inl ⟨0, _⟩ => .inl 0
        | .inl ⟨1, _⟩ => .inr (.inl ⟨0, by omega⟩)
        | .inr (.inl j) => .inr (.inl ⟨j.1 + 1, by omega⟩)
        | .inr (.inr w) => .inr (.inr w)
      left_inv := by
        rintro (⟨u, hu⟩ | (⟨j, hj⟩ | w))
        · have hu0 : u = 0 := by omega
          subst hu0; rfl
        · by_cases h0 : j = 0
          · subst h0; rfl
          · simp only [h0, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
        · rfl
      right_inv := by
        rintro (⟨u, hu⟩ | (j | w))
        · interval_cases u <;> rfl
        · simp
        · rfl }
  let Hsup := (cliqueJoinIso 2 a b).comap e
  have hiso : Hsup ≃g cliqueJoinIso 2 a b := { e with map_rel_iff' := Iff.rfl }
  have hle : cliqueJoinIso 1 (a + 1) b ≤ Hsup := by
    rintro (p | (j | w)) (q | (k | z)) hadj
    · exact False.elim ((cliqueJoinIso 1 (a + 1) b).loopless.irrefl (.inl p)
        (Subsingleton.elim p q ▸ hadj))
    · change (cliqueJoinIso 2 a b).Adj (.inl 0) (if h : k.1 = 0 then .inl 1 else .inr _)
      split_ifs; · simp
      · trivial
    · trivial
    · change (cliqueJoinIso 2 a b).Adj (if h : j.1 = 0 then .inl 1 else .inr _) (.inl 0)
      split_ifs; · simp
      · trivial
    · simp at hadj
    · simp at hadj
    · trivial
    · simp at hadj
    · exact hadj
  have hlt : cliqueJoinIso 1 (a + 1) b < Hsup := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : 0 < b := by omega
      have h1 : Hsup.Adj (.inr (.inl ⟨0, by omega⟩)) (.inr (.inr ⟨0, hb⟩)) := trivial
      rw [← heq] at h1; simp at h1
    · have h1 : Hsup.Adj (.inr (.inl ⟨0, by omega⟩)) (.inr (.inl ⟨1, by omega⟩)) := trivial
      rw [← heq] at h1; simp at h1
  have hconn : Hsup.Connected := hiso.symm.connected_iff.mp (connected_cliqueJoinIso (by decide))
  exact (alphaSpectralRadius_lt_of_lt_right hα hconn hlt).trans_eq
    (Iso.alphaSpectralRadius_eq α hiso)

/-- Degree-based upper bound at `s = 0` for `joinIndepUnion 0 t m`. -/
theorem alphaSpectralRadius_joinIndepUnion_zero_le {α : ℝ} (hα : 0 ≤ α) {t K : ℕ}
    {m : Fin t → ℕ} (hK : ∀ i, m i ≤ K) :
    alphaSpectralRadius α (joinIndepUnion 0 t m) ≤ (α + 1) * ((K - 1 : ℕ) : ℝ) := by
  refine alphaSpectralRadius_le_of_forall_degree_le hα _ ?_
  rintro (p | ⟨i, u⟩); · exact p.elim0
  · obtain ⟨hdeg, -⟩ := join_inr_degree_and_sum (⊥ : SimpleGraph (Fin 0)) (x := fun _ ↦ 0)
      (c₀ := 0) (fun p ↦ p.elim0) i u (fun _ ↦ rfl)
    have hdeg' : (joinIndepUnion 0 t m).degree (.inr ⟨i, u⟩) =
        (SimpleGraph.join (⊥ : SimpleGraph (Fin 0)) (cliqueUnion t m)).degree (.inr ⟨i, u⟩) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
    rw [hdeg', hdeg, zero_add]; exact Nat.sub_le_sub_right (hK i) 1

end MajorizationReduction

end Papers.arxiv_2401_12984
