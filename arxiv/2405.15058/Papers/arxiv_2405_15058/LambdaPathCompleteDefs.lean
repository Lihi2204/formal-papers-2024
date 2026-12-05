module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Remoteness.SeqSum

/-!
# `λ`-Edge-Connected Path-Complete Graphs: Definitions, Invariants, and Edge Addition

Formalizes Definition 4.1, exact order, size, and maximum-transmission
formulas, structural edge-connectivity and non-completeness properties, and Lemma 4.2(a) for
`λ`-edge-connected path-complete graphs with `λ ∈ {2, 3}` from Section 4 of Dankelmann, Mafunda,
and Mallu (`arXiv:2405.15058v1`).

## Main declarations

- **Definition 4.1**: `g1Blocks`, `g1Blocks_def`, `g1LambdaBlocks`, `g1LambdaBlocks_def`,
  `g1Lambda`, `g1Lambda_def`, `g2Blocks`, `g2Blocks_def`, `g2LambdaBlocks`, `g2LambdaBlocks_def`,
  `g2Lambda`, `g2Lambda_def`, `g3Blocks`, `g3Blocks_def`, `g3ThreeBlocks`, `g3ThreeBlocks_def`,
  `g3Lambda`, `g3Lambda_def`, `IsLambdaPathComplete`, `isLambdaPathComplete_def`,
  `IsLambdaPathComplete.iso`.
- **Exact invariants**: `choose_two_add`, `card_g1Blocks_verts`, `card_g2Blocks_verts`,
  `card_g3Blocks_verts`, `card_edgeFinset_g1Blocks`, `card_edgeFinset_g2Blocks`,
  `card_edgeFinset_g3Blocks`, `maxTransmission_g1Blocks`, `maxTransmission_g2Blocks`,
  `maxTransmission_g3Blocks`.
- **Structural properties**: `IsLambdaPathComplete.isEdgeConnected`,
  `IsLambdaPathComplete.ne_top`, `IsLambdaPathComplete.order_ge`.
- **Lemma 4.2(a)**: `IsLambdaPathComplete.remoteness_lt_of_lt`,
  `IsLambdaPathComplete.remoteness_addEdge_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.15058v1`):
- `\label{deflambda}` (lines 484–497): `g1Blocks`, `g1LambdaBlocks`, `g1Lambda`, `g2Blocks`,
  `g2LambdaBlocks`, `g2Lambda`, `g3Blocks`, `g3ThreeBlocks`, `g3Lambda`, `IsLambdaPathComplete`.
- `\label{la:3pc-size-vs-remoteness}`(a) (lines 512–515, 538):
  `IsLambdaPathComplete.remoteness_lt_of_lt`, `IsLambdaPathComplete.remoteness_addEdge_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

/-! ### 1. Block Constructors and Definition 4.1 -/

/-- Block-size list for the first family `[K_1 + K_lam]^k + K_a + K_b`. -/
def g1Blocks (lam k a b : ℕ) : List ℕ := repeatBlocks [1, lam] k ++ [a, b]

/-- Definitional unfolding of `g1Blocks`. -/
theorem g1Blocks_def (lam k a b : ℕ) :
    g1Blocks lam k a b = repeatBlocks [1, lam] k ++ [a, b] := by rfl

/-- Paper-indexed block-size list for `G_1^lam(n, k, b)`. -/
def g1LambdaBlocks (lam n k b : ℕ) : List ℕ := g1Blocks lam k (n - k * (lam + 1) - b) b

/-- Definitional unfolding of `g1LambdaBlocks`. -/
theorem g1LambdaBlocks_def (lam n k b : ℕ) :
    g1LambdaBlocks lam n k b = g1Blocks lam k (n - k * (lam + 1) - b) b := by rfl

/-- The graph `G_1^lam(n, k, b)` as a clique sequential sum. -/
def g1Lambda (lam n k b : ℕ) : SimpleGraph
    (Σ i : Fin (g1LambdaBlocks lam n k b).length, Fin (g1LambdaBlocks lam n k b)[i]) :=
  cliqueListSeqSum (g1LambdaBlocks lam n k b)

/-- Definitional unfolding of `g1Lambda`. -/
theorem g1Lambda_def (lam n k b : ℕ) :
    g1Lambda lam n k b = cliqueListSeqSum (g1LambdaBlocks lam n k b) := by rfl

/-- Block-size list for the second family `[K_1 + K_lam]^k + K_1 + K_a + K_b`. -/
def g2Blocks (lam k a b : ℕ) : List ℕ := repeatBlocks [1, lam] k ++ [1, a, b]

/-- Definitional unfolding of `g2Blocks`. -/
theorem g2Blocks_def (lam k a b : ℕ) :
    g2Blocks lam k a b = repeatBlocks [1, lam] k ++ [1, a, b] := by rfl

/-- Paper-indexed block-size list for `G_2^lam(n, k, b)`. -/
def g2LambdaBlocks (lam n k b : ℕ) : List ℕ := g2Blocks lam k (n - k * (lam + 1) - 1 - b) b

/-- Definitional unfolding of `g2LambdaBlocks`. -/
theorem g2LambdaBlocks_def (lam n k b : ℕ) :
    g2LambdaBlocks lam n k b = g2Blocks lam k (n - k * (lam + 1) - 1 - b) b := by rfl

/-- The graph `G_2^lam(n, k, b)` as a clique sequential sum. -/
def g2Lambda (lam n k b : ℕ) : SimpleGraph
    (Σ i : Fin (g2LambdaBlocks lam n k b).length, Fin (g2LambdaBlocks lam n k b)[i]) :=
  cliqueListSeqSum (g2LambdaBlocks lam n k b)

/-- Definitional unfolding of `g2Lambda`. -/
theorem g2Lambda_def (lam n k b : ℕ) :
    g2Lambda lam n k b = cliqueListSeqSum (g2LambdaBlocks lam n k b) := by rfl

/-- Block-size list for the third family `[K_1 + K_3]^k + K_2 + K_a + K_1`. -/
def g3Blocks (k a : ℕ) : List ℕ := repeatBlocks [1, 3] k ++ [2, a, 1]

/-- Definitional unfolding of `g3Blocks`. -/
theorem g3Blocks_def (k a : ℕ) : g3Blocks k a = repeatBlocks [1, 3] k ++ [2, a, 1] := by rfl

/-- Paper-indexed block-size list for `G_3^3(n, k)`. -/
def g3ThreeBlocks (n k : ℕ) : List ℕ := g3Blocks k (n - 4 * k - 3)

/-- Definitional unfolding of `g3ThreeBlocks`. -/
theorem g3ThreeBlocks_def (n k : ℕ) : g3ThreeBlocks n k = g3Blocks k (n - 4 * k - 3) := by rfl

/-- The graph `G_3^3(n, k)` as a clique sequential sum. -/
def g3Lambda (n k : ℕ) : SimpleGraph
    (Σ i : Fin (g3ThreeBlocks n k).length, Fin (g3ThreeBlocks n k)[i]) :=
  cliqueListSeqSum (g3ThreeBlocks n k)

/-- Definitional unfolding of `g3Lambda`. -/
theorem g3Lambda_def (n k : ℕ) : g3Lambda n k = cliqueListSeqSum (g3ThreeBlocks n k) := by rfl

/-- A graph `G` is a `lam`-edge-connected path-complete graph (Definition 4.1) if it is isomorphic
to one of the three sequential-sum families `g1Blocks`, `g2Blocks`, or (for `lam = 3`) `g3Blocks`
with valid parameters. -/
def IsLambdaPathComplete (lam : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ k a b : ℕ, 1 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ lam ≤ a * b ∧
    Nonempty (G ≃g cliqueListSeqSum (g1Blocks lam k a b))) ∨
  (∃ k a b : ℕ, lam ≤ a ∧ 1 ≤ b ∧
    Nonempty (G ≃g cliqueListSeqSum (g2Blocks lam k a b))) ∨
  (lam = 3 ∧ ∃ k a : ℕ, 1 ≤ k ∧ 3 ≤ a ∧
    Nonempty (G ≃g cliqueListSeqSum (g3Blocks k a)))

/-- Definitional unfolding of `IsLambdaPathComplete`. -/
theorem isLambdaPathComplete_def (lam : ℕ) {V : Type*} (G : SimpleGraph V) :
    IsLambdaPathComplete lam G ↔
      (∃ k a b : ℕ, 1 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ lam ≤ a * b ∧
        Nonempty (G ≃g cliqueListSeqSum (g1Blocks lam k a b))) ∨
      (∃ k a b : ℕ, lam ≤ a ∧ 1 ≤ b ∧
        Nonempty (G ≃g cliqueListSeqSum (g2Blocks lam k a b))) ∨
      (lam = 3 ∧ ∃ k a : ℕ, 1 ≤ k ∧ 3 ≤ a ∧
        Nonempty (G ≃g cliqueListSeqSum (g3Blocks k a))) := by rfl

/-- `IsLambdaPathComplete` is invariant under graph isomorphism. -/
theorem IsLambdaPathComplete.iso {lam : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsLambdaPathComplete lam G) (e : G ≃g H) : IsLambdaPathComplete lam H := by
  rcases hG with ⟨k, a, b, hk, ha, hb, hab, ⟨f⟩⟩ | ⟨k, a, b, ha, hb, ⟨f⟩⟩ |
      ⟨rfl, k, a, hk, ha, ⟨f⟩⟩
  · exact Or.inl ⟨k, a, b, hk, ha, hb, hab, ⟨e.symm.trans f⟩⟩
  · exact Or.inr (Or.inl ⟨k, a, b, ha, hb, ⟨e.symm.trans f⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl, k, a, hk, ha, ⟨e.symm.trans f⟩⟩)

/-! ### 2. Internal List-Recurrence Helpers -/

/-- Addition identity `(a + b).choose 2 = a.choose 2 + b.choose 2 + a * b` for clique joins. -/
theorem choose_two_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.choose_one_right, ih]
    ring

private lemma le_add_one_mul_sq (lam k : ℕ) : k ≤ (lam + 1) * k ^ 2 := by
  have hk : k ≤ k ^ 2 := by rw [sq]; cases k with | zero => simp | succ m => nlinarith
  exact hk.trans (Nat.le_mul_of_pos_left _ (by omega))

private lemma repeatBlocks_pair_succ (lam k : ℕ) :
    repeatBlocks [1, lam] (k + 1) = 1 :: lam :: repeatBlocks [1, lam] k := by
  simp [repeatBlocks_def, List.replicate_succ]

private lemma sum_repeatBlocks_pair (lam k : ℕ) :
    (repeatBlocks [1, lam] k).sum = k * (lam + 1) := by
  simp only [sum_repeatBlocks, List.sum_cons, List.sum_nil, add_zero]; ring

private lemma blocks_pos_append_pair {lam k : ℕ} {tail : List ℕ} (hlam : 1 ≤ lam)
    (ht : ∀ x ∈ tail, 0 < x) (i : Fin (repeatBlocks [1, lam] k ++ tail).length) :
    0 < (repeatBlocks [1, lam] k ++ tail)[i] := by
  suffices ∀ x ∈ repeatBlocks [1, lam] k ++ tail, 0 < x from this _ (List.getElem_mem i.isLt)
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · rw [repeatBlocks_def, List.mem_flatten] at h
    rcases h with ⟨l, hl, hxl⟩
    rw [(List.mem_replicate.mp hl).2] at hxl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
    rcases hxl with rfl | rfl <;> omega
  · exact ht x h

private lemma g1Blocks_pos {lam k a b : ℕ} (hlam : 1 ≤ lam) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ i : Fin (g1Blocks lam k a b).length, 0 < (g1Blocks lam k a b)[i] :=
  blocks_pos_append_pair hlam fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega

private lemma g2Blocks_pos {lam k a b : ℕ} (hlam : 1 ≤ lam) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ i : Fin (g2Blocks lam k a b).length, 0 < (g2Blocks lam k a b)[i] :=
  blocks_pos_append_pair hlam fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega

private lemma g3Blocks_pos {k a : ℕ} (ha : 1 ≤ a) :
    ∀ i : Fin (g3Blocks k a).length, 0 < (g3Blocks k a)[i] :=
  blocks_pos_append_pair (by omega) fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega

private lemma head_append_pair (lam k t : ℕ) (ts : List ℕ) :
    (repeatBlocks [1, lam] k ++ (t :: ts))[0]'(by simp) = if k = 0 then t else 1 := by
  cases k with | zero => simp [repeatBlocks_def] | succ k => simp [repeatBlocks_pair_succ]

private lemma card_edgeFinset_cliqueListSeqSum_congr {L₁ L₂ : List ℕ} (h : L₁ = L₂)
    [DecidableRel (cliqueListSeqSum L₁).Adj] [DecidableRel (cliqueListSeqSum L₂).Adj] :
    (cliqueListSeqSum L₁).edgeFinset.card = (cliqueListSeqSum L₂).edgeFinset.card := by
  subst h; simp only [card_edgeFinset_cliqueListSeqSum]

private lemma card_edgeFinset_cons_cons (x y : ℕ) (L : List ℕ)
    [DecidableRel (cliqueListSeqSum (x :: y :: L)).Adj]
    [DecidableRel (cliqueListSeqSum (y :: L)).Adj] :
    (cliqueListSeqSum (x :: y :: L)).edgeFinset.card =
      x.choose 2 + x * y + (cliqueListSeqSum (y :: L)).edgeFinset.card := by
  rw [card_edgeFinset_cliqueListSeqSum, card_edgeFinset_cliqueListSeqSum]
  have h1 : ∑ i : Fin (x :: y :: L).length, (x :: y :: L)[i].choose 2 =
      x.choose 2 + ∑ i : Fin (y :: L).length, (y :: L)[i].choose 2 := by
    simpa using Fin.sum_univ_succ (fun i : Fin (L.length + 2) ↦ (x :: y :: L)[i].choose 2)
  have h2 : ∑ i : Fin ((x :: y :: L).length - 1),
      (x :: y :: L)[i.val] * (x :: y :: L)[i.val + 1] =
      x * y + ∑ i : Fin ((y :: L).length - 1), (y :: L)[i.val] * (y :: L)[i.val + 1] := by
    simpa using Fin.sum_univ_succ (fun i : Fin (L.length + 1) ↦
      (x :: y :: L)[i.val]'(by simp) * (x :: y :: L)[i.val + 1]'(by simp; omega))
  rw [h1, h2]; ring

private lemma card_edgeFinset_append_pair (lam : ℕ) :
    ∀ (k t : ℕ) (ts : List ℕ)
      [DecidableRel (cliqueListSeqSum (repeatBlocks [1, lam] k ++ (t :: ts))).Adj]
      [DecidableRel (cliqueListSeqSum (t :: ts)).Adj],
      (cliqueListSeqSum (repeatBlocks [1, lam] k ++ (t :: ts))).edgeFinset.card =
        (if k = 0 then 0 else k * (lam.choose 2 + 2 * lam) - lam + lam * t) +
          (cliqueListSeqSum (t :: ts)).edgeFinset.card
  | 0, t, ts, _, _ => by
    rw [card_edgeFinset_cliqueListSeqSum_congr (L₂ := t :: ts) (by simp [repeatBlocks_def])]
    simp
  | k + 1, t, ts, _, _ => by
    classical
    have hcons : repeatBlocks [1, lam] (k + 1) ++ (t :: ts) =
        1 :: lam :: (repeatBlocks [1, lam] k ++ (t :: ts)) := by simp [repeatBlocks_pair_succ]
    have hrest : repeatBlocks [1, lam] k ++ (t :: ts) =
        (if k = 0 then t else 1) :: (repeatBlocks [1, lam] k ++ (t :: ts)).tail := by
      cases k with | zero => simp [repeatBlocks_def] | succ k => simp [repeatBlocks_pair_succ]
    have hstep :
        (cliqueListSeqSum (1 :: lam :: (repeatBlocks [1, lam] k ++ (t :: ts)))).edgeFinset.card =
          lam + lam.choose 2 + lam * (if k = 0 then t else 1) +
            (cliqueListSeqSum (repeatBlocks [1, lam] k ++ (t :: ts))).edgeFinset.card := by
      rw [card_edgeFinset_cons_cons, show (1 : ℕ).choose 2 = 0 by decide, zero_add, one_mul]
      rw [card_edgeFinset_cliqueListSeqSum_congr (congrArg (lam :: ·) hrest),
        card_edgeFinset_cons_cons, card_edgeFinset_cliqueListSeqSum_congr hrest.symm]; ring
    rw [card_edgeFinset_cliqueListSeqSum_congr hcons, hstep, card_edgeFinset_append_pair lam k t ts]
    have hle1 : lam ≤ lam.choose 2 + 2 * lam := by omega
    cases k with
    | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, one_mul]
      zify [hle1]; ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one]
      have h1 : lam ≤ (k + 1) * (lam.choose 2 + 2 * lam) :=
        hle1.trans (Nat.le_mul_of_pos_left _ (by omega))
      have h2 : lam ≤ (k + 1 + 1) * (lam.choose 2 + 2 * lam) :=
        hle1.trans (Nat.le_mul_of_pos_left _ (by omega))
      zify [h1, h2]; ring

private lemma weighted_sum_congr {L₁ L₂ : List ℕ} (h : L₁ = L₂) :
    ∑ j : Fin L₁.length, j.val * L₁[j] = ∑ j : Fin L₂.length, j.val * L₂[j] := by
  subst h; rfl

private lemma weighted_sum_cons (x : ℕ) (L : List ℕ) :
    ∑ j : Fin (x :: L).length, j.val * (x :: L)[j] =
      L.sum + ∑ j : Fin L.length, j.val * L[j] := by
  have hstep : ∑ j : Fin (x :: L).length, j.val * (x :: L)[j] =
      ∑ j : Fin L.length, (j.val + 1) * L[j] := by
    simpa using Fin.sum_univ_succ (fun j : Fin (L.length + 1) ↦ j.val * (x :: L)[j])
  rw [hstep]
  have hsplit : ∀ j : Fin L.length, (j.val + 1) * L[j] = L[j] + j.val * L[j] := fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  exact Fin.sum_univ_getElem L

private lemma weighted_sum_append_pair (lam : ℕ) :
    ∀ (k : ℕ) (tail : List ℕ),
      ∑ j : Fin (repeatBlocks [1, lam] k ++ tail).length,
          j.val * (repeatBlocks [1, lam] k ++ tail)[j] =
        (lam + 1) * k ^ 2 - k + 2 * k * tail.sum + ∑ j : Fin tail.length, j.val * tail[j]
  | 0, tail => by rw [weighted_sum_congr (L₂ := tail) (by simp [repeatBlocks_def])]; simp
  | k + 1, tail => by
    have hcons : repeatBlocks [1, lam] (k + 1) ++ tail =
        1 :: lam :: (repeatBlocks [1, lam] k ++ tail) := by simp [repeatBlocks_pair_succ]
    rw [weighted_sum_congr hcons, weighted_sum_cons, weighted_sum_cons, List.sum_cons,
      weighted_sum_append_pair lam k tail, List.sum_append, sum_repeatBlocks_pair]
    zify [le_add_one_mul_sq lam k, le_add_one_mul_sq lam (k + 1)]; ring

private lemma tr0_add_trEnd {L : List ℕ} (hlen : 1 ≤ L.length)
    (hpos : ∀ i : Fin L.length, 0 < L[i]) :
    (cliqueListSeqSum L).transmission ⟨⟨0, hlen⟩, ⟨0, hpos _⟩⟩ +
      (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ =
      (L[0] - 1) + (L[L.length - 1] - 1) + (L.length - 1) * L.sum := by
  rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos, transmission_cliqueSeqSum hpos]
  have h1 : ∑ j : Fin L.length, Int.natAbs ((j.val : ℤ) - ((0 : ℕ) : ℤ)) * L[j] =
      ∑ j : Fin L.length, j.val * L[j] := Finset.sum_congr rfl fun j _ ↦ by simp
  have h2 : ∑ j : Fin L.length, Int.natAbs ((j.val : ℤ) - ((L.length - 1 : ℕ) : ℤ)) * L[j] =
      ∑ j : Fin L.length, (L.length - 1 - j.val) * L[j] :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; have := j.isLt; omega
  have hsum : (∑ j : Fin L.length, j.val * L[j]) +
      (∑ j : Fin L.length, (L.length - 1 - j.val) * L[j]) = (L.length - 1) * L.sum := by
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_getElem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, Nat.add_sub_cancel' (by have := j.isLt; omega)]; rfl
  dsimp only
  change (L[0] - 1 + _) + (L[L.length - 1] - 1 + _) = _
  rw [h1, h2]; omega

private lemma tr0_eq_weighted {L : List ℕ} (hlen : 1 ≤ L.length)
    (hpos : ∀ i : Fin L.length, 0 < L[i]) (h0 : L[0] = 1) :
    (cliqueListSeqSum L).transmission ⟨⟨0, hlen⟩, ⟨0, hpos _⟩⟩ =
      ∑ j : Fin L.length, j.val * L[j] := by
  rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos]
  have h0' : L[(⟨0, hlen⟩ : Fin L.length)] = 1 := h0
  rw [h0', Nat.sub_self, zero_add]; exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma adj_prod_congr {L₁ L₂ : List ℕ} (h : L₁ = L₂) {lam : ℕ}
    (h₂ : ∀ j : Fin (L₂.length - 1), lam ≤ L₂[j.val] * L₂[j.val + 1]) :
    ∀ i : Fin (L₁.length - 1), lam ≤ L₁[i.val] * L₁[i.val + 1] := by
  subst h; exact h₂

private lemma adj_prod_ge_append_pair {lam : ℕ} (hlam : 1 ≤ lam) :
    ∀ (k t : ℕ) (ts : List ℕ), 1 ≤ t →
      (∀ i : Fin ((t :: ts).length - 1), lam ≤ (t :: ts)[i.val] * (t :: ts)[i.val + 1]) →
      ∀ i : Fin ((repeatBlocks [1, lam] k ++ (t :: ts)).length - 1),
        lam ≤ (repeatBlocks [1, lam] k ++ (t :: ts))[i.val] *
          (repeatBlocks [1, lam] k ++ (t :: ts))[i.val + 1]
  | 0, t, ts, _, ht, i => adj_prod_congr (L₂ := t :: ts) (by simp [repeatBlocks_def]) ht i
  | k + 1, t, ts, ht1, ht, i => by
    refine adj_prod_congr (L₂ := 1 :: lam :: (repeatBlocks [1, lam] k ++ (t :: ts)))
      (by simp [repeatBlocks_pair_succ]) (fun j ↦ ?_) i
    rcases j with ⟨_ | _ | m, hm⟩
    · simp
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, head_append_pair]
      split_ifs <;> nlinarith
    · exact adj_prod_ge_append_pair hlam k t ts ht1 ht ⟨m, by simp at hm ⊢; omega⟩

/-! ### 3. Order, Size, Connectivity, and Exact Transmissions -/

/-- Exact vertex count of `cliqueListSeqSum (g1Blocks lam k a b)`. -/
theorem card_g1Blocks_verts (lam k a b : ℕ) :
    Fintype.card (Σ i : Fin (g1Blocks lam k a b).length, Fin (g1Blocks lam k a b)[i]) =
      (lam + 1) * k + a + b := by
  rw [card_cliqueListSeqSum_verts, g1Blocks_def, List.sum_append, sum_repeatBlocks_pair]
  simp; ring

/-- Exact vertex count of `cliqueListSeqSum (g2Blocks lam k a b)`. -/
theorem card_g2Blocks_verts (lam k a b : ℕ) :
    Fintype.card (Σ i : Fin (g2Blocks lam k a b).length, Fin (g2Blocks lam k a b)[i]) =
      (lam + 1) * k + 1 + a + b := by
  rw [card_cliqueListSeqSum_verts, g2Blocks_def, List.sum_append, sum_repeatBlocks_pair]
  simp; ring

/-- Exact vertex count of `cliqueListSeqSum (g3Blocks k a)`. -/
theorem card_g3Blocks_verts (k a : ℕ) :
    Fintype.card (Σ i : Fin (g3Blocks k a).length, Fin (g3Blocks k a)[i]) =
      4 * k + 3 + a := by
  rw [card_cliqueListSeqSum_verts, g3Blocks_def, List.sum_append, sum_repeatBlocks_pair]
  simp; ring

/-- Exact edge count of `cliqueListSeqSum (g1Blocks lam k a b)` for `1 ≤ k`. -/
theorem card_edgeFinset_g1Blocks (lam k a b : ℕ) (hk : 1 ≤ k)
    [DecidableRel (cliqueListSeqSum (g1Blocks lam k a b)).Adj] :
    (cliqueListSeqSum (g1Blocks lam k a b)).edgeFinset.card =
      k * (lam.choose 2 + 2 * lam) - lam + (a + b).choose 2 + lam * a := by
  classical
  have htail : (cliqueListSeqSum [a, b]).edgeFinset.card = (a + b).choose 2 := by
    rw [card_edgeFinset_cliqueListSeqSum]; simp [Fin.sum_univ_two, choose_two_add]
  have hk0 : k ≠ 0 := by omega
  rw [card_edgeFinset_cliqueListSeqSum_congr (g1Blocks_def lam k a b),
    card_edgeFinset_append_pair lam k a [b], htail]
  simp only [hk0, ↓reduceIte]; ring

/-- Exact edge count of `cliqueListSeqSum (g2Blocks lam k a b)`. -/
theorem card_edgeFinset_g2Blocks (lam k a b : ℕ)
    [DecidableRel (cliqueListSeqSum (g2Blocks lam k a b)).Adj] :
    (cliqueListSeqSum (g2Blocks lam k a b)).edgeFinset.card =
      k * (lam.choose 2 + 2 * lam) + (a + b).choose 2 + a := by
  classical
  have htail : (cliqueListSeqSum [1, a, b]).edgeFinset.card = (a + b).choose 2 + a := by
    rw [card_edgeFinset_cliqueListSeqSum]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, choose_two_add]; ring
  rw [card_edgeFinset_cliqueListSeqSum_congr (g2Blocks_def lam k a b),
    card_edgeFinset_append_pair lam k 1 [a, b], htail]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, mul_one]
    have hle : lam ≤ k * (lam.choose 2 + 2 * lam) :=
      (by omega : lam ≤ lam.choose 2 + 2 * lam).trans (Nat.le_mul_of_pos_left _ (by omega))
    zify [hle]; ring

/-- Exact edge count of `cliqueListSeqSum (g3Blocks k a)` for `1 ≤ k`. -/
theorem card_edgeFinset_g3Blocks (k a : ℕ) (hk : 1 ≤ k)
    [DecidableRel (cliqueListSeqSum (g3Blocks k a)).Adj] :
    (cliqueListSeqSum (g3Blocks k a)).edgeFinset.card =
      9 * k + 4 + 3 * a + a.choose 2 := by
  classical
  have htail : (cliqueListSeqSum [2, a, 1]).edgeFinset.card = 1 + 3 * a + a.choose 2 := by
    rw [card_edgeFinset_cliqueListSeqSum]
    simp [Fin.sum_univ_three, Fin.sum_univ_two]; ring
  have hk0 : k ≠ 0 := by omega
  rw [card_edgeFinset_cliqueListSeqSum_congr (g3Blocks_def k a),
    card_edgeFinset_append_pair 3 k 2 [a, 1], htail]
  simp only [hk0, ↓reduceIte, show (3 : ℕ).choose 2 = 3 by decide]
  zify [show 3 ≤ k * (3 + 2 * 3) by omega]; ring

private lemma maxTransmission_eq_tr0_of_ge {L : List ℕ} (hlen : 3 ≤ L.length)
    (hpos : ∀ i : Fin L.length, 0 < L[i])
    (hge : (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ ≤
      (cliqueListSeqSum L).transmission ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩) :
    (cliqueListSeqSum L).maxTransmission =
      (cliqueListSeqSum L).transmission ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ := by
  apply le_antisymm
  · rw [maxTransmission_def]; refine Finset.sup_le fun w _ ↦ ?_
    by_cases h0 : w.1.val = 0
    · have hw1 : w.1 = ⟨0, by omega⟩ := Fin.ext h0
      rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos, transmission_cliqueSeqSum hpos]
      simp [hw1]
    · by_cases hk : w.1.val = L.length - 1
      · have hw1 : w.1 = ⟨L.length - 1, by omega⟩ := Fin.ext hk
        have heq : (cliqueListSeqSum L).transmission w =
            (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ := by
          rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos, transmission_cliqueSeqSum hpos]
          simp [hw1]
        exact heq ▸ hge
      · have hlt := transmission_cliqueSeqSum_lt_endpoint_max hlen hpos (Nat.pos_of_ne_zero h0)
          (by have := w.1.isLt; omega) w.2
        rw [← cliqueListSeqSum_def] at hlt; exact hlt.le.trans (max_le le_rfl hge)
  · exact (cliqueListSeqSum L).transmission_le_maxTransmission _

private lemma g1_tr_arith {lam k a b tEnd : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : lam ≤ a * b)
    (hpair : (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b + tEnd =
      b - 1 + (2 * k + 1) * ((lam + 1) * k + a + b)) :
    tEnd ≤ (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b ∧
      (tEnd = (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b → b = 1) := by
  have hk2 : k ≤ (lam + 1) * k ^ 2 := le_add_one_mul_sq lam k
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  rcases hlam with rfl | rfl
  · have hsum_ab : 3 ≤ a + b := by rcases eq_or_lt_of_le ha with rfl | _ <;> omega
    zify [hk2, hb] at hpair hk hsum_ab
    exact ⟨by zify [hk2]; nlinarith, fun heq ↦ by zify [hk2] at heq ⊢; nlinarith⟩
  · have hsum_ab : 4 ≤ a + b := by
      rcases eq_or_lt_of_le ha with rfl | _
      · omega
      · rcases eq_or_lt_of_le (show 2 ≤ a by omega) with rfl | _ <;> omega
    zify [hk2, hb] at hpair hk hsum_ab
    exact ⟨by zify [hk2]; nlinarith, fun heq ↦ by zify [hk2] at heq ⊢; nlinarith⟩

private lemma g1_tr_summary {lam k a b : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : lam ≤ a * b)
    (hpos : ∀ i : Fin (g1Blocks lam k a b).length, 0 < (g1Blocks lam k a b)[i]) :
    (cliqueListSeqSum (g1Blocks lam k a b)).transmission
        ⟨⟨0, by simp [g1Blocks_def]⟩, ⟨0, hpos _⟩⟩ =
      (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b ∧
    (cliqueListSeqSum (g1Blocks lam k a b)).transmission
        ⟨⟨(g1Blocks lam k a b).length - 1, by simp [g1Blocks_def]⟩, ⟨0, hpos _⟩⟩ ≤
      (cliqueListSeqSum (g1Blocks lam k a b)).transmission
        ⟨⟨0, by simp [g1Blocks_def]⟩, ⟨0, hpos _⟩⟩ ∧
    ((cliqueListSeqSum (g1Blocks lam k a b)).transmission
        ⟨⟨(g1Blocks lam k a b).length - 1, by simp [g1Blocks_def]⟩, ⟨0, hpos _⟩⟩ =
      (cliqueListSeqSum (g1Blocks lam k a b)).transmission
        ⟨⟨0, by simp [g1Blocks_def]⟩, ⟨0, hpos _⟩⟩ → b = 1) := by
  have hlen : (g1Blocks lam k a b).length = 2 * k + 2 := by simp [g1Blocks_def]; omega
  have hk0 : k ≠ 0 := by omega
  have h0 : (g1Blocks lam k a b)[0]'(by omega) = 1 := by
    simpa [g1Blocks_def, hk0] using head_append_pair lam k a [b]
  have hend : (g1Blocks lam k a b)[(g1Blocks lam k a b).length - 1]'(by omega) = b := by
    simp [g1Blocks_def]
  have ht0 : (cliqueListSeqSum (g1Blocks lam k a b)).transmission
      ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ = (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b := by
    rw [tr0_eq_weighted _ _ h0, weighted_sum_congr (g1Blocks_def lam k a b),
      weighted_sum_append_pair]; simp [Fin.sum_univ_two]
  have hsum : (g1Blocks lam k a b).sum = (lam + 1) * k + a + b := by
    rw [← card_cliqueListSeqSum_verts, card_g1Blocks_verts]
  have hpair := tr0_add_trEnd (L := g1Blocks lam k a b) (by omega) hpos
  generalize (cliqueListSeqSum (g1Blocks lam k a b)).transmission
      ⟨⟨(g1Blocks lam k a b).length - 1, by omega⟩, ⟨0, hpos _⟩⟩ = tEnd at hpair ⊢
  rw [h0, hend, ht0, hlen, hsum, Nat.sub_self, zero_add,
    show 2 * k + 2 - 1 = 2 * k + 1 by omega] at hpair
  rw [ht0]
  exact ⟨rfl, g1_tr_arith hlam hk ha hb hab hpair⟩

private lemma g2_tr_summary {lam a b : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ)) (k : ℕ)
    (ha : lam ≤ a) (hb : 1 ≤ b)
    (hpos : ∀ i : Fin (g2Blocks lam k a b).length, 0 < (g2Blocks lam k a b)[i]) :
    (cliqueListSeqSum (g2Blocks lam k a b)).transmission
        ⟨⟨0, by simp [g2Blocks_def]⟩, ⟨0, hpos _⟩⟩ =
      (lam + 1) * k ^ 2 + k + (2 * k + 1) * (a + b) + b ∧
    (cliqueListSeqSum (g2Blocks lam k a b)).transmission
        ⟨⟨(g2Blocks lam k a b).length - 1, by simp [g2Blocks_def]⟩, ⟨0, hpos _⟩⟩ ≤
      (cliqueListSeqSum (g2Blocks lam k a b)).transmission
        ⟨⟨0, by simp [g2Blocks_def]⟩, ⟨0, hpos _⟩⟩ ∧
    ((cliqueListSeqSum (g2Blocks lam k a b)).transmission
        ⟨⟨(g2Blocks lam k a b).length - 1, by simp [g2Blocks_def]⟩, ⟨0, hpos _⟩⟩ =
      (cliqueListSeqSum (g2Blocks lam k a b)).transmission
        ⟨⟨0, by simp [g2Blocks_def]⟩, ⟨0, hpos _⟩⟩ → b = 1) := by
  have hlen : (g2Blocks lam k a b).length = 2 * k + 3 := by simp [g2Blocks_def]; omega
  have h0 : (g2Blocks lam k a b)[0]'(by omega) = 1 := by
    simpa [g2Blocks_def] using head_append_pair lam k 1 [a, b]
  have hend : (g2Blocks lam k a b)[(g2Blocks lam k a b).length - 1]'(by omega) = b := by
    simp [g2Blocks_def]
  have ht0 : (cliqueListSeqSum (g2Blocks lam k a b)).transmission
      ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ = (lam + 1) * k ^ 2 + k + (2 * k + 1) * (a + b) + b := by
    rw [tr0_eq_weighted _ _ h0, weighted_sum_congr (g2Blocks_def lam k a b),
      weighted_sum_append_pair]
    have htail : ∑ j : Fin [1, a, b].length, j.val * [1, a, b][j] = a + 2 * b := by
      simp [Fin.sum_univ_three]
    rw [htail]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    zify [le_add_one_mul_sq lam k]; ring
  have hsum : (g2Blocks lam k a b).sum = (lam + 1) * k + 1 + a + b := by
    rw [← card_cliqueListSeqSum_verts, card_g2Blocks_verts]
  have hpair := tr0_add_trEnd (L := g2Blocks lam k a b) (by omega) hpos
  set tEnd := (cliqueListSeqSum (g2Blocks lam k a b)).transmission
    ⟨⟨(g2Blocks lam k a b).length - 1, by omega⟩, ⟨0, hpos _⟩⟩
  rw [h0, hend, ht0, hlen, hsum, Nat.sub_self, zero_add,
    show 2 * k + 3 - 1 = 2 * k + 2 by omega] at hpair
  have hpairZ : ((lam : ℤ) + 1) * (k : ℤ) ^ 2 + k + (2 * k + 1) * (a + b) + b + (tEnd : ℤ) =
      (b : ℤ) - 1 + (2 * k + 2) * (((lam : ℤ) + 1) * k + 1 + a + b) := by
    have := congrArg (Nat.cast (R := ℤ)) hpair; push_cast [hb] at this; linarith
  refine ⟨ht0, ?_, fun heq ↦ ?_⟩
  · rw [ht0]; zify at ha ⊢; rcases hlam with rfl | rfl <;> nlinarith
  · rw [ht0] at heq
    have heqZ : (tEnd : ℤ) = ((lam : ℤ) + 1) * (k : ℤ) ^ 2 + k + (2 * k + 1) * (a + b) + b := by
      have := congrArg (Nat.cast (R := ℤ)) heq; push_cast at this; linarith
    zify at ha ⊢; rcases hlam with rfl | rfl <;> nlinarith

/-- Exact maximum transmission of `cliqueListSeqSum (g1Blocks lam k a b)` for `lam ∈ {2, 3}`. -/
theorem maxTransmission_g1Blocks {lam k a b : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : lam ≤ a * b) :
    (cliqueListSeqSum (g1Blocks lam k a b)).maxTransmission =
      (lam + 1) * k ^ 2 - k + 2 * k * (a + b) + b := by
  have hpos := g1Blocks_pos (lam := lam) (k := k) (a := a) (b := b)
    (by rcases hlam with rfl | rfl <;> omega) ha hb
  have ⟨ht0, hge, _⟩ := g1_tr_summary hlam hk ha hb hab hpos
  rw [maxTransmission_eq_tr0_of_ge (by simp [g1Blocks_def]; omega) hpos hge, ht0]

/-- Exact maximum transmission of `cliqueListSeqSum (g2Blocks lam k a b)` for `lam ∈ {2, 3}`. -/
theorem maxTransmission_g2Blocks {lam k a b : ℕ} (hlam : lam ∈ ({2, 3} : Set ℕ))
    (ha : lam ≤ a) (hb : 1 ≤ b) :
    (cliqueListSeqSum (g2Blocks lam k a b)).maxTransmission =
      (lam + 1) * k ^ 2 + k + (2 * k + 1) * (a + b) + b := by
  have hpos := g2Blocks_pos (lam := lam) (k := k) (a := a) (b := b)
    (by rcases hlam with rfl | rfl <;> omega) (by rcases hlam with rfl | rfl <;> omega) hb
  have ⟨ht0, hge, _⟩ := g2_tr_summary hlam k ha hb hpos
  rw [maxTransmission_eq_tr0_of_ge (by simp [g2Blocks_def]) hpos hge, ht0]

/-- Exact maximum transmission of `cliqueListSeqSum (g3Blocks k a)`. -/
theorem maxTransmission_g3Blocks {k a : ℕ} (hk : 1 ≤ k) (ha : 3 ≤ a) :
    (cliqueListSeqSum (g3Blocks k a)).maxTransmission =
      4 * k ^ 2 + 5 * k + (2 * k + 1) * a + 2 := by
  have hpos := g3Blocks_pos (k := k) (by omega : 1 ≤ a)
  have hlen : (g3Blocks k a).length = 2 * k + 3 := by simp [g3Blocks_def]; omega
  have hk0 : k ≠ 0 := by omega
  have h0 : (g3Blocks k a)[0]'(by omega) = 1 := by
    simpa [g3Blocks_def, hk0] using head_append_pair 3 k 2 [a, 1]
  have hend : (g3Blocks k a)[(g3Blocks k a).length - 1]'(by omega) = 1 := by
    simp [g3Blocks_def]
  have ht0 : (cliqueListSeqSum (g3Blocks k a)).transmission ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ =
      4 * k ^ 2 + 5 * k + (2 * k + 1) * a + 2 := by
    rw [tr0_eq_weighted _ _ h0, weighted_sum_congr (g3Blocks_def k a), weighted_sum_append_pair]
    have htail : ∑ j : Fin [2, a, 1].length, j.val * [2, a, 1][j] = a + 2 := by
      simp [Fin.sum_univ_three]
    rw [htail]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    zify [le_add_one_mul_sq 3 k]; ring
  have hsum : (g3Blocks k a).sum = 4 * k + 3 + a := by
    rw [← card_cliqueListSeqSum_verts, card_g3Blocks_verts]
  have hpair := tr0_add_trEnd (L := g3Blocks k a) (by omega) hpos
  set tEnd :=
    (cliqueListSeqSum (g3Blocks k a)).transmission ⟨⟨(g3Blocks k a).length - 1, by omega⟩,
      ⟨0, hpos _⟩⟩
  rw [h0, hend, ht0, hlen, hsum, Nat.sub_self, zero_add, zero_add,
    show 2 * k + 3 - 1 = 2 * k + 2 by omega] at hpair
  have hge :
      tEnd ≤ (cliqueListSeqSum (g3Blocks k a)).transmission ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ := by
    rw [ht0]; nlinarith
  rw [maxTransmission_eq_tr0_of_ge (by omega) hpos hge, ht0]

private lemma isEdgeConnected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ∞} (e : G ≃g H) (hH : H.IsEdgeConnected k) : G.IsEdgeConnected k := by
  rw [isEdgeConnected_iff] at hH ⊢; intro s hs u v
  obtain ⟨p⟩ := hH ((Set.encard_image_le (Sym2.map e) s).trans_lt hs) (e u) (e v)
  let hom : (H.deleteEdges (Sym2.map e '' s)) →g (G.deleteEdges s) :=
    { toFun := e.symm
      map_rel' := fun {x y} hxy ↦ by
        rw [deleteEdges_adj] at hxy ⊢
        exact ⟨e.symm.map_rel_iff.mpr hxy.1, fun hm ↦ hxy.2 ⟨s(e.symm x, e.symm y), hm, by simp⟩⟩ }
  exact ⟨(p.map hom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

/-- Every `lam`-edge-connected path-complete graph (`lam ∈ {2, 3}`) is `lam`-edge-connected. -/
theorem IsLambdaPathComplete.isEdgeConnected {lam : ℕ} {V : Type*} {H : SimpleGraph V}
    (hlam : lam ∈ ({2, 3} : Set ℕ)) (hH : IsLambdaPathComplete lam H) :
    H.IsEdgeConnected lam := by
  have hlam3 : lam ≤ 3 := by rcases hlam with rfl | rfl <;> omega
  have hlam1 : 1 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  rcases hH with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ |
      ⟨rfl, k, a, hk, ha, ⟨e⟩⟩
  · refine isEdgeConnected_of_iso e (isEdgeConnected_cliqueSeqSum hlam3
      (by simp [g1Blocks_def]) (g1Blocks_pos hlam1 ha hb)
      (adj_prod_ge_append_pair hlam1 k a [b] ha fun i ↦ ?_))
    rcases i with ⟨_ | _, hi⟩
    · exact hab
    · simp at hi
  · refine isEdgeConnected_of_iso e (isEdgeConnected_cliqueSeqSum hlam3
      (by simp [g2Blocks_def]) (g2Blocks_pos hlam1 (by omega) hb)
      (adj_prod_ge_append_pair hlam1 k 1 [a, b] le_rfl fun i ↦ ?_))
    rcases i with ⟨_ | _ | _, hi⟩
    · simpa using ha
    · dsimp; nlinarith
    · simp at hi
  · refine isEdgeConnected_of_iso e (isEdgeConnected_cliqueSeqSum (by omega)
      (by simp [g3Blocks_def]) (g3Blocks_pos (by omega))
      (adj_prod_ge_append_pair (by omega) k 2 [a, 1] (by omega) fun i ↦ ?_))
    rcases i with ⟨_ | _ | _, hi⟩
    · dsimp; omega
    · dsimp; omega
    · simp at hi

private lemma cliqueListSeqSum_ne_top {L : List ℕ} (hlen : 3 ≤ L.length)
    (hpos : ∀ i : Fin L.length, 0 < L[i]) : cliqueListSeqSum L ≠ ⊤ := fun htop ↦ by
  let u : Σ i : Fin L.length, Fin L[i] := ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩
  let v : Σ i : Fin L.length, Fin L[i] := ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩
  have hne : u ≠ v := fun h ↦ by have := congrArg (fun z ↦ z.1.val) h; dsimp [u, v] at this; omega
  have hadj : (cliqueListSeqSum L).Adj u v := by rw [htop]; exact hne
  rw [cliqueListSeqSum_def, cliqueSeqSum_adj_iff] at hadj
  rcases hadj.2 with h | h | h
  · have := congrArg Fin.val h; dsimp [u, v] at this; omega
  · dsimp [u, v] at h; omega
  · dsimp [u, v] at h; omega

private lemma ne_top_of_iso {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (e : H ≃g G) (hG : G ≠ ⊤) : H ≠ ⊤ := fun htop ↦ hG <| by
  ext x y
  set u : V := e.symm x
  set v : V := e.symm y
  have h1 : G.Adj x y ↔ H.Adj u v := e.symm.map_rel_iff.symm
  have h2 : H.Adj u v ↔ u ≠ v := by rw [htop, top_adj]
  rw [h1, h2, top_adj, e.symm.injective.ne_iff]

/-- No `lam`-edge-connected path-complete graph (`lam ∈ {2, 3}`) is complete. -/
theorem IsLambdaPathComplete.ne_top {lam : ℕ} {V : Type*} {H : SimpleGraph V}
    (hlam : lam ∈ ({2, 3} : Set ℕ)) (hH : IsLambdaPathComplete lam H) : H ≠ ⊤ := by
  have hlam1 : 1 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  rcases hH with ⟨k, a, b, hk, ha, hb, _, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ |
      ⟨rfl, k, a, hk, ha, ⟨e⟩⟩
  · exact ne_top_of_iso e
      (cliqueListSeqSum_ne_top (by simp [g1Blocks_def]; omega) (g1Blocks_pos hlam1 ha hb))
  · exact ne_top_of_iso e
      (cliqueListSeqSum_ne_top (by simp [g2Blocks_def]) (g2Blocks_pos hlam1 (by omega) hb))
  · exact ne_top_of_iso e
      (cliqueListSeqSum_ne_top (by simp [g3Blocks_def]) (g3Blocks_pos (by omega)))

/-- Every `lam`-edge-connected path-complete graph (`lam ∈ {2, 3}`) has order at least `lam + 2`. -/
theorem IsLambdaPathComplete.order_ge {lam : ℕ} {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hlam : lam ∈ ({2, 3} : Set ℕ)) (hH : IsLambdaPathComplete lam H) :
    lam + 2 ≤ Fintype.card V := by
  rcases hH with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ |
      ⟨rfl, k, a, hk, ha, ⟨e⟩⟩
  · rw [Fintype.card_congr e.toEquiv, card_g1Blocks_verts]
    rcases hlam with rfl | rfl <;> nlinarith
  · rw [Fintype.card_congr e.toEquiv, card_g2Blocks_verts]
    rcases hlam with rfl | rfl <;> nlinarith
  · rw [Fintype.card_congr e.toEquiv, card_g3Blocks_verts]; omega

/-! ### 4. Lemma 4.2(a): Strict Remoteness Drop Upon Edge Addition -/

private lemma argmax_singleton_of_tr0 {L : List ℕ} (hlen : 3 ≤ L.length)
    (hpos : ∀ i : Fin L.length, 0 < L[i]) (h0 : L[0]'(by omega) = 1)
    (hlast : (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ =
      (cliqueListSeqSum L).maxTransmission → L[L.length - 1]'(by omega) = 1)
    (w : Σ i : Fin L.length, Fin L[i])
    (hw : (cliqueListSeqSum L).transmission w = (cliqueListSeqSum L).maxTransmission) :
    L[w.1] = 1 := by
  rcases fst_eq_zero_or_eq_sub_one_of_transmission_eq_maxTransmission hpos hw with h | h
  · simp only [Fin.getElem_fin, h, h0]
  · have heq : w.1 = ⟨L.length - 1, by omega⟩ := Fin.ext h
    have htr : (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ =
        (cliqueListSeqSum L).maxTransmission := by
      rw [← hw, cliqueListSeqSum_def, transmission_cliqueSeqSum hpos,
        transmission_cliqueSeqSum hpos]; simp [heq]
    simp only [Fin.getElem_fin, h, hlast htr]

private lemma remoteness_lt_of_iso_lt {V W : Type*} [Fintype V] [Fintype W]
    {G G' : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hle : G ≤ G') (hne : G ≠ G')
    (hdrop : ∀ H' : SimpleGraph W, H ≤ H' → H ≠ H' → H'.remoteness < H.remoteness) :
    G'.remoteness < G.remoteness := by
  let H' : SimpleGraph W := G'.comap e.toEquiv.symm
  have hle' : H ≤ H' := fun _ _ hxy ↦ hle (e.symm.map_rel_iff.mpr hxy)
  have hne' : H ≠ H' := fun heq ↦ hne <| by
    ext x y
    set u : W := e x
    set v : W := e y
    have h1 : G.Adj x y ↔ H.Adj u v := e.map_rel_iff.symm
    have h2 : H.Adj u v ↔ H'.Adj u v := by rw [heq]
    have h3 : H'.Adj u v ↔ G'.Adj x y := by
      change G'.Adj (e.symm (e x)) (e.symm (e y)) ↔ G'.Adj x y
      rw [e.symm_apply_apply, e.symm_apply_apply]
    exact h1.trans (h2.trans h3)
  rw [e.remoteness_eq, ← (Iso.comap e.toEquiv.symm G').remoteness_eq]
  exact hdrop H' hle' hne'

/-- Lemma 4.2(a): strictly adding edges to a `lam`-edge-connected path-complete graph
(`lam ∈ {2, 3}`) strictly decreases its remoteness. -/
theorem IsLambdaPathComplete.remoteness_lt_of_lt {lam : ℕ} {V : Type*} [Fintype V]
    {H H' : SimpleGraph V} (hlam : lam ∈ ({2, 3} : Set ℕ)) (hH : IsLambdaPathComplete lam H)
    (hle : H ≤ H') (hne : H ≠ H') : H'.remoteness < H.remoteness := by
  have hlam1 : 1 ≤ lam := by rcases hlam with rfl | rfl <;> omega
  rcases hH with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ |
      ⟨rfl, k, a, hk, ha, ⟨e⟩⟩
  · have hpos := g1Blocks_pos (lam := lam) (k := k) (a := a) (b := b) hlam1 ha hb
    have ⟨_, hge, huniq⟩ := g1_tr_summary hlam hk ha hb hab hpos
    have hlen : 3 ≤ (g1Blocks lam k a b).length := by simp [g1Blocks_def]; omega
    have hk0 : k ≠ 0 := by omega
    have h0 : (g1Blocks lam k a b)[0]'(by omega) = 1 := by
      simpa [g1Blocks_def, hk0] using head_append_pair lam k a [b]
    have hend : (g1Blocks lam k a b)[(g1Blocks lam k a b).length - 1]'(by omega) = b := by
      simp [g1Blocks_def]
    refine remoteness_lt_of_iso_lt e hle hne fun _ ↦
      cliqueSeqSum_remoteness_lt_of_addEdge hlen hpos
        (argmax_singleton_of_tr0 hlen hpos h0 fun htr ↦ ?_)
    rw [hend]; exact huniq (htr.trans (maxTransmission_eq_tr0_of_ge hlen hpos hge))
  · have hpos := g2Blocks_pos (lam := lam) (k := k) (a := a) (b := b) hlam1 (by omega) hb
    have ⟨_, hge, huniq⟩ := g2_tr_summary hlam k ha hb hpos
    have hlen : 3 ≤ (g2Blocks lam k a b).length := by simp [g2Blocks_def]
    have h0 : (g2Blocks lam k a b)[0]'(by omega) = 1 := by
      simpa [g2Blocks_def] using head_append_pair lam k 1 [a, b]
    have hend : (g2Blocks lam k a b)[(g2Blocks lam k a b).length - 1]'(by omega) = b := by
      simp [g2Blocks_def]
    refine remoteness_lt_of_iso_lt e hle hne fun _ ↦
      cliqueSeqSum_remoteness_lt_of_addEdge hlen hpos
        (argmax_singleton_of_tr0 hlen hpos h0 fun htr ↦ ?_)
    rw [hend]; exact huniq (htr.trans (maxTransmission_eq_tr0_of_ge hlen hpos hge))
  · have hlen : 3 ≤ (g3Blocks k a).length := by simp [g3Blocks_def]
    have hpos := g3Blocks_pos (k := k) (by omega : 1 ≤ a)
    have hk0 : k ≠ 0 := by omega
    have h0 : (g3Blocks k a)[0]'(by omega) = 1 := by
      simpa [g3Blocks_def, hk0] using head_append_pair 3 k 2 [a, 1]
    have hend : (g3Blocks k a)[(g3Blocks k a).length - 1]'(by omega) = 1 := by
      simp [g3Blocks_def]
    exact remoteness_lt_of_iso_lt e hle hne fun _ ↦
      cliqueSeqSum_remoteness_lt_of_addEdge hlen hpos
        (argmax_singleton_of_tr0 hlen hpos h0 fun _ ↦ hend)

/-- Lemma 4.2(a) in single-edge form: adding any non-edge `s(u, v)` to a `lam`-edge-connected
path-complete graph (`lam ∈ {2, 3}`) strictly decreases its remoteness. -/
theorem IsLambdaPathComplete.remoteness_addEdge_lt {lam : ℕ} {V : Type*} [Fintype V]
    {H : SimpleGraph V} (hlam : lam ∈ ({2, 3} : Set ℕ)) (hH : IsLambdaPathComplete lam H)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    (H ⊔ SimpleGraph.edge u v).remoteness < H.remoteness := by
  refine hH.remoteness_lt_of_lt hlam le_sup_left fun heq ↦ hnadj ?_
  have hadj : (H ⊔ SimpleGraph.edge u v).Adj u v := Or.inr (by simp [SimpleGraph.edge, huv])
  rwa [← heq] at hadj

end Papers.arxiv_2405_15058
