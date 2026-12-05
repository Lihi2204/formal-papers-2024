module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2405_07110.HopOperator
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeRepresentation

/-!
# HOP Rearrangements as Special SPR Rearrangements

This module formalizes Proposition 1(1) (`\label{prop:HOP_properties}`(1)) and the Figure 2
example of Chauve, Colijn, and Zhang,
*A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`), under standard Lean
axioms:

1. **Decoding inverse to encoding**: `decodeTree` and `encodeVec_decodeTree`.
2. **HOP as a special SPR (`Proposition 1(1)`, `\label{prop:HOP_properties}`(1))**:
   `IsSPR`, `hop_is_spr_decodeTree`, and `hop_is_spr`.
3. **Concrete Figure 2 verification**: `fig2_hopAdj` and `fig2_isSPR`.

## Source correspondence

- `results.tex` (`\label{ssec:HOP}`, lines 186–208):
  - `\label{prop:HOP_properties}`(1): `IsSPR`, `hop_is_spr_decodeTree`, `hop_is_spr`.
  - `\label{fig:HOP}`: `fig2_hopAdj`, `fig2_isSPR`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 3. HOP as a Special Case of SPR (Proposition 1.(1)) -/

section HopIsSPR

/-- Subtree-Prune-and-Regraft (SPR) relation `IsSPR T₁ T₂` (`results.tex`, Section 3.2):
the subtree rooted at child `cPruned` of internal node `uNode` is pruned, `uNode` is suppressed
by rerouting its other child `uOther` directly to `T₁.parent uNode`, and edge `(p, w)` outside
the pruned subtree (`¬ T₁.IsAncestor cPruned w`) is subdivided by `uNode` to regraft `cPruned`. -/
def IsSPR {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : Prop :=
  ∃ (uNode cPruned uOther p w : Fin (2 * n)),
    n ≤ uNode.val ∧ uNode ≠ T₁.root ∧
    cPruned ∈ T₁.children uNode ∧
    uOther ∈ T₁.children uNode ∧
    cPruned ≠ uOther ∧
    w ≠ T₁.root ∧ T₁.parent w = p ∧
    w ≠ uNode ∧ ¬ T₁.IsAncestor cPruned w ∧
    T₂.root = T₁.root ∧
    T₂.parent uNode = p ∧
    T₂.parent w = uNode ∧
    T₂.parent uOther = T₁.parent uNode ∧
    T₂.parent cPruned = uNode ∧
    ∀ z, z ≠ uNode → z ≠ w → z ≠ uOther → z ≠ cPruned → T₂.parent z = T₁.parent z

private theorem occAt_eq_one_iff_local {v : List ℕ} {p : ℕ} (hp : p < v.length) :
    occAt v p = 1 ↔ firstIdx v (v[p]'hp) = p := by
  simp only [occAt_def, List.getElem?_eq_getElem hp]
  split_ifs with hf hs <;> simp [hf, eq_comm]

private theorem occAt_eq_two_iff_local {n : ℕ} (v : TreeRepresentation n) {p : ℕ}
    (hp : p < v.1.length) :
    occAt v.1 p = 2 ↔ secondIdx v.1 (v.1[p]'hp) = p := by
  have ho := occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha) hp
  have hflt_s := firstIdx_lt_secondIdx v.1 (v.1[p]'hp)
  simp only [occAt_def, List.getElem?_eq_getElem hp] at ho ⊢
  split_ifs at ho ⊢ with hf hs <;>
    simp only [Nat.reduceEqDiff, false_iff, true_iff] at ho ⊢ <;> omega

theorem getElem_lt_of_occAt_ne_one {n : ℕ} (v : TreeRepresentation n) {q : ℕ}
    (hq1 : q + 1 < v.1.length) (hocc : occAt v.1 q ≠ 1) :
    v.1[q]'(by omega) < n := by
  have hq : q < v.1.length := by omega
  have hn := v.pos_of_nonempty; have hlen := v.length_eq
  rcases (v.mem_iff).mp (List.getElem_mem hq) with ⟨hge1, hle_n⟩
  have ho := occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha) hq
  have hsq : secondIdx v.1 (v.1[q]'hq) = q := (occAt_eq_two_iff v hq).mp (by omega)
  by_contra hge; have heq : v.1[q]'hq = n := by omega
  have hsl := v.secondIdx_last; rw [hlen] at hq1; rw [heq] at hsq; rw [hsl] at hsq; omega

/-- Position in `v.1` associated with vertex `z : Fin (2 * n)` (`secondIdx` for leaves `z < n`,
`firstIdx` for non-leaves `n ≤ z`). -/
def decodePosOf {n : ℕ} (v : TreeRepresentation n) (z : Fin (2 * n)) : ℕ :=
  if z.val < n then secondIdx v.1 (z.val + 1) else firstIdx v.1 (z.val - n + 1)

/-- Vertex in `Fin (2 * n)` encoded at 0-based position `p < v.1.length` of `v.1`. -/
def decodeVertexAt {n : ℕ} (v : TreeRepresentation n) (p : ℕ) (hp : p < v.1.length) :
    Fin (2 * n) :=
  have hmem := (v.mem_iff).mp (List.getElem_mem hp)
  if occAt v.1 p = 1 then ⟨n + (v.1[p]'hp - 1), by omega⟩ else ⟨v.1[p]'hp - 1, by omega⟩

theorem decodePosOf_root {n : ℕ} (v : TreeRepresentation n) :
    decodePosOf v ⟨n, by have := v.pos_of_nonempty; omega⟩ = 0 := by
  dsimp only [decodePosOf]; rw [ite_eq_right_iff.mpr (by omega), Nat.sub_self]; exact v.firstIdx_one

theorem one_le_decodePosOf {n : ℕ} (v : TreeRepresentation n) {z : Fin (2 * n)}
    (hz : z.val ≠ n) : 1 ≤ decodePosOf v z := by
  have hn := v.pos_of_nonempty; dsimp only [decodePosOf]
  split_ifs with hlt
  · have := firstIdx_lt_secondIdx v.1 (z.val + 1); omega
  · by_contra h0; have hf0 : firstIdx v.1 (z.val - n + 1) = 0 := by omega
    have hg := getElem_firstIdx ((v.mem_iff (x := z.val - n + 1)).mpr ⟨by omega, by omega⟩)
    simp only [hf0, v.getElem_zero] at hg; omega

theorem decodePosOf_lt {n : ℕ} (v : TreeRepresentation n) (z : Fin (2 * n)) :
    decodePosOf v z < v.1.length := by
  have hn := v.pos_of_nonempty; rw [v.length_eq]; dsimp only [decodePosOf]
  split_ifs with hlt
  · exact v.secondIdx_lt_length' (by omega) (by omega)
  · exact v.firstIdx_lt_length' (by omega) (by omega)

theorem decodePosOf_decodeVertexAt {n : ℕ} (v : TreeRepresentation n) (p : ℕ)
    (hp : p < v.1.length) :
    decodePosOf v (decodeVertexAt v p hp) = p := by
  rcases (v.mem_iff).mp (List.getElem_mem hp) with ⟨hge1, hlen⟩
  by_cases hocc : occAt v.1 p = 1
  · have hv : decodeVertexAt v p hp = ⟨n + (v.1[p]'hp - 1), by omega⟩ := by
      dsimp only [decodeVertexAt]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hocc h)
    rw [hv]; dsimp only [decodePosOf]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr (Nat.le_add_right n _)))]
    have hadd : n + (v.1[p]'hp - 1) - n + 1 = v.1[p]'hp := by omega
    rw [hadd]; exact (occAt_eq_one_iff hp).mp hocc
  · have hv : decodeVertexAt v p hp = ⟨v.1[p]'hp - 1, by omega⟩ := by
      dsimp only [decodeVertexAt]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hocc)
    rw [hv]; dsimp only [decodePosOf]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : v.1[p]'hp - 1 < n) h)]
    have hadd : v.1[p]'hp - 1 + 1 = v.1[p]'hp := by omega
    rw [hadd]; have ho := occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha) hp
    exact (occAt_eq_two_iff v hp).mp (by omega)

theorem decodeVertexAt_decodePosOf {n : ℕ} (v : TreeRepresentation n) (z : Fin (2 * n))
    (hp : decodePosOf v z < v.1.length := decodePosOf_lt v z) :
    decodeVertexAt v (decodePosOf v z) hp = z := by
  have hn := v.pos_of_nonempty; ext; dsimp only [decodeVertexAt]
  split_ifs with hocc
  · by_cases hz : z.val < n
    · have hmem := (v.mem_iff).mp (List.getElem_mem hp)
      have hne := v.firstIdx_ne_secondIdx (i := v.1[decodePosOf v z]'hp)
        (j := z.val + 1) hmem.1 hmem.2 (by omega) (by omega)
      have hf := (occAt_eq_one_iff hp).mp hocc
      simp only [hf] at hne; dsimp only [decodePosOf] at hne
      rw [ite_eq_left_iff.mpr (by omega)] at hne; omega
    · have hpos : decodePosOf v z = firstIdx v.1 (z.val - n + 1) := by
        dsimp only [decodePosOf]; exact ite_eq_right_iff.mpr (by omega)
      have hget := getElem_firstIdx ((v.mem_iff (x := z.val - n + 1)).mpr ⟨by omega, by omega⟩)
      have hval : v.1[decodePosOf v z]'hp = z.val - n + 1 := by
        have : ∀ m (hm : m < v.1.length), m = firstIdx v.1 (z.val - n + 1) →
            v.1[m]'hm = z.val - n + 1 := by
          intro m hm hm0; subst hm0; exact hget
        exact this _ hp hpos
      dsimp only; omega
  · by_cases hz : z.val < n
    · have hpos : decodePosOf v z = secondIdx v.1 (z.val + 1) := by
        dsimp only [decodePosOf]; exact ite_eq_left_iff.mpr (by omega)
      have hget := getElem_secondIdx (v := v.1) (x := z.val + 1)
        (by rw [v.count_eq_two (by omega) (by omega)])
      have hval : v.1[decodePosOf v z]'hp = z.val + 1 := by
        have : ∀ m (hm : m < v.1.length), m = secondIdx v.1 (z.val + 1) →
            v.1[m]'hm = z.val + 1 := by
          intro m hm hm0; subst hm0; exact hget
        exact this _ hp hpos
      dsimp only; omega
    · exfalso; apply hocc
      have hpos : decodePosOf v z = firstIdx v.1 (z.val - n + 1) := by
        dsimp only [decodePosOf]; exact ite_eq_right_iff.mpr (by omega)
      have hocc1 := occAt_firstIdx ((v.mem_iff (x := z.val - n + 1)).mpr ⟨by omega, by omega⟩)
      have : ∀ m, m = firstIdx v.1 (z.val - n + 1) → occAt v.1 m = 1 := by
        intro m hm0; subst hm0; exact hocc1
      exact this _ hpos

theorem decodeVertexAt_ne_root {n : ℕ} (v : TreeRepresentation n) {p : ℕ}
    (hp1 : 1 ≤ p) (hp : p < v.1.length) :
    (decodeVertexAt v p hp).val ≠ n := by
  intro h
  have hpos := congrArg (decodePosOf v)
    (Fin.ext h : decodeVertexAt v p hp = ⟨n, by have := v.pos_of_nonempty; omega⟩)
  rw [decodePosOf_decodeVertexAt, decodePosOf_root] at hpos; omega

theorem eq_decodeVertexAt_of_decodePosOf {n : ℕ} (v : TreeRepresentation n)
    {z : Fin (2 * n)} {p : ℕ} (hp : p < v.1.length) (hpos : decodePosOf v z = p) :
    z = decodeVertexAt v p hp := by
  subst hpos; exact (decodeVertexAt_decodePosOf v z hp).symm

/-- Parent map of the decoded phylogenetic tree (`Decoding Algorithm`, `results.tex`
lines 78–90). -/
def decodeParent {n : ℕ} (v : TreeRepresentation n) (z : Fin (2 * n)) : Fin (2 * n) :=
  if hz : z.val = n then ⟨n, by have := v.pos_of_nonempty; omega⟩
  else
    let p := decodePosOf v z
    have hp1 : 1 ≤ p := one_le_decodePosOf v hz
    have hplt : p < v.1.length := decodePosOf_lt v z
    have hq : p - 1 < v.1.length := by omega
    have hmem := (v.mem_iff).mp (List.getElem_mem hq)
    if hocc : occAt v.1 (p - 1) = 1 then
      ⟨n + (v.1[p - 1]'hq - 1), by omega⟩
    else
      have hlt_n := getElem_lt_of_occAt_ne_one v (by omega : p - 1 + 1 < v.1.length) hocc
      ⟨n + v.1[p - 1]'hq, by omega⟩

theorem decodeParent_eq_of_ne_root {n : ℕ} (v : TreeRepresentation n) {z : Fin (2 * n)}
    (hz : z.val ≠ n) (hq : decodePosOf v z - 1 < v.1.length) :
    decodeParent v z =
      if hocc : occAt v.1 (decodePosOf v z - 1) = 1 then
        ⟨n + (v.1[decodePosOf v z - 1]'hq - 1), by
          have := v.pos_of_nonempty; have := (v.mem_iff).mp (List.getElem_mem hq); omega⟩
      else
        ⟨n + v.1[decodePosOf v z - 1]'hq, by
          have := v.pos_of_nonempty
          have := getElem_lt_of_occAt_ne_one v
            (by have := one_le_decodePosOf v hz; have := decodePosOf_lt v z; omega :
              decodePosOf v z - 1 + 1 < v.1.length) hocc
          omega⟩ := by
  dsimp only [decodeParent]; simp only [hz, ↓reduceDIte]

theorem decodeParent_nonleaf {n : ℕ} (v : TreeRepresentation n) (z : Fin (2 * n)) :
    n ≤ (decodeParent v z).val := by
  dsimp only [decodeParent]; split_ifs <;> dsimp only <;> omega

theorem decodePosOf_decodeParent_lt {n : ℕ} (v : TreeRepresentation n) {z : Fin (2 * n)}
    (hz : z.val ≠ n) :
    decodePosOf v (decodeParent v z) < decodePosOf v z := by
  have hn := v.pos_of_nonempty; have hlen := v.length_eq
  have hp1 : 1 ≤ decodePosOf v z := one_le_decodePosOf v hz
  have hplt : decodePosOf v z < v.1.length := decodePosOf_lt v z
  have hq : decodePosOf v z - 1 < v.1.length := by omega
  have hmem := (v.mem_iff).mp (List.getElem_mem hq)
  rw [decodeParent_eq_of_ne_root v hz hq]
  split_ifs with hocc
  · have hpos : decodePosOf v ⟨n + (v.1[decodePosOf v z - 1]'hq - 1), by omega⟩ =
        firstIdx v.1 (v.1[decodePosOf v z - 1]'hq) := by
      dsimp only [decodePosOf]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr (Nat.le_add_right n _)))]
      congr 1; rw [Nat.add_sub_cancel_left]; exact Nat.sub_add_cancel hmem.1
    have hle := firstIdx_le_of_getElem hq; omega
  · have hlt_n :=
      getElem_lt_of_occAt_ne_one v (by omega : decodePosOf v z - 1 + 1 < v.1.length) hocc
    have ho := occAt_eq_one_or_two (fun x hx ↦ v.count_eq_two_of_mem hx) hq
    have ha1 : 1 ≤ v.1[decodePosOf v z - 1]'hq := hmem.1
    set a := v.1[decodePosOf v z - 1]'hq
    have hsqa : secondIdx v.1 a = decodePosOf v z - 1 := (occAt_eq_two_iff v hq).mp (by omega)
    have hpos : decodePosOf v ⟨n + v.1[decodePosOf v z - 1]'hq, by omega⟩ =
        firstIdx v.1 (a + 1) := by
      dsimp only [decodePosOf]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr (Nat.le_add_right n _)))]
      congr 1; rw [Nat.add_sub_cancel_left]; rfl
    have hfa1 := v.firstIdx_lt_secondIdx_pred (i := a + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hfa1; omega

theorem decodeParent_decodeVertexAt_one {n : ℕ} (v : TreeRepresentation n)
    (h1lt : 1 < v.1.length) :
    decodeParent v (decodeVertexAt v 1 h1lt) = ⟨n, by have := v.pos_of_nonempty; omega⟩ := by
  have hn := v.pos_of_nonempty
  have hc1_ne : (decodeVertexAt v 1 h1lt).val ≠ n := decodeVertexAt_ne_root v le_rfl h1lt
  have hq1 : decodePosOf v (decodeVertexAt v 1 h1lt) - 1 < v.1.length := by
    have := decodePosOf_lt v (decodeVertexAt v 1 h1lt); omega
  rw [decodeParent_eq_of_ne_root v hc1_ne hq1]
  have hidx0 : decodePosOf v (decodeVertexAt v 1 h1lt) - 1 = 0 := by
    rw [decodePosOf_decodeVertexAt]
  have hocc0 : occAt v.1 (decodePosOf v (decodeVertexAt v 1 h1lt) - 1) = 1 := by
    simp only [hidx0]; have h1 := occAt_firstIdx ((v.mem_iff).mpr ⟨le_rfl, hn⟩)
    rwa [v.firstIdx_one] at h1
  have hval0 : v.1[decodePosOf v (decodeVertexAt v 1 h1lt) - 1]'hq1 = 1 := by
    have : ∀ m (hm : m < v.1.length), m = 0 → v.1[m]'hm = 1 := by
      intro m hm hm0; subst hm0; exact v.getElem_zero
    exact this _ _ hidx0
  simp only [hocc0, ↓reduceDIte]; ext; dsimp only; rw [hval0]; omega

theorem decodeParent_decodeVertexAt_succ_of_occ_one {n : ℕ} (v : TreeRepresentation n) {r : ℕ}
    (hr1 : 1 ≤ r) (hrlt : r + 1 < v.1.length) (hocc : occAt v.1 r = 1) :
    decodeParent v (decodeVertexAt v (r + 1) hrlt) = decodeVertexAt v r (by omega) := by
  have hne := decodeVertexAt_ne_root v (by omega) hrlt
  have hq : decodePosOf v (decodeVertexAt v (r + 1) hrlt) - 1 < v.1.length := by
    have := decodePosOf_lt v (decodeVertexAt v (r + 1) hrlt); omega
  rw [decodeParent_eq_of_ne_root v hne hq]
  simp only [decodePosOf_decodeVertexAt, Nat.add_sub_cancel, hocc, ↓reduceDIte]
  dsimp only [decodeVertexAt]; simp only [hocc, ↓reduceIte]

theorem decodeParent_decodeVertexAt_succ_of_occ_ne_one {n : ℕ} (v : TreeRepresentation n) {r : ℕ}
    (hr1 : 1 ≤ r) (hrlt : r + 1 < v.1.length) (hocc : occAt v.1 r ≠ 1) :
    decodeParent v (decodeVertexAt v (r + 1) hrlt) =
      ⟨n + v.1[r]'(by omega), by
        have := v.pos_of_nonempty
        have := getElem_lt_of_occAt_ne_one v hrlt hocc; omega⟩ := by
  have hne := decodeVertexAt_ne_root v (by omega) hrlt
  have hq : decodePosOf v (decodeVertexAt v (r + 1) hrlt) - 1 < v.1.length := by
    have := decodePosOf_lt v (decodeVertexAt v (r + 1) hrlt); omega
  rw [decodeParent_eq_of_ne_root v hne hq]
  simp only [decodePosOf_decodeVertexAt, Nat.add_sub_cancel, hocc, ↓reduceDIte]

/-- Decode a tree representation `v : TreeRepresentation n` into a rooted binary phylogenetic
tree (`Decoding Algorithm`, `results.tex` lines 78–90). -/
def decodeTree {n : ℕ} (v : TreeRepresentation n) : PhylogeneticTree n where
  root := ⟨n, by have := v.pos_of_nonempty; omega⟩
  parent := decodeParent v
  depth := decodePosOf v
  root_nonleaf := le_rfl
  parent_root := by dsimp only [decodeParent]; simp
  depth_root := decodePosOf_root v
  depth_lt z := by rw [← v.length_eq]; exact decodePosOf_lt v z
  depth_parent_lt u hu := decodePosOf_decodeParent_lt v (fun h ↦ hu (Fin.ext h))
  parent_nonleaf u _ := decodeParent_nonleaf v u
  root_outdeg_one := by
    have hn := v.pos_of_nonempty
    have h1lt : 1 < v.1.length := by rw [v.length_eq]; omega
    have hc1_ne : (decodeVertexAt v 1 h1lt).val ≠ n := decodeVertexAt_ne_root v le_rfl h1lt
    refine ⟨decodeVertexAt v 1 h1lt,
      ⟨fun h ↦ hc1_ne (congrArg Fin.val h), decodeParent_decodeVertexAt_one v h1lt⟩, ?_⟩
    intro y ⟨hyne, hypar⟩
    have hyn : y.val ≠ n := fun h ↦ hyne (Fin.ext h)
    have hpy1 : 1 ≤ decodePosOf v y := one_le_decodePosOf v hyn
    have hpylt : decodePosOf v y < v.1.length := decodePosOf_lt v y
    have hqy : decodePosOf v y - 1 < v.1.length := by omega
    rw [decodeParent_eq_of_ne_root v hyn hqy] at hypar
    split_ifs at hypar with hocc
    · have hval : v.1[decodePosOf v y - 1]'hqy = 1 := by
        have := congrArg Fin.val hypar; dsimp only at this
        have := (v.mem_iff).mp (List.getElem_mem hqy); omega
      have hf := (occAt_eq_one_iff hqy).mp hocc; rw [hval, v.firstIdx_one] at hf
      exact eq_decodeVertexAt_of_decodePosOf v h1lt (by omega)
    · exfalso; have hmem := (v.mem_iff).mp (List.getElem_mem hqy)
      have := congrArg Fin.val hypar; dsimp only at this; omega
  internal_outdeg_two u hu hroot := by
    have hn := v.pos_of_nonempty
    have huroot : u.val ≠ n := fun h ↦ hroot (Fin.ext h)
    set y := u.val - n + 1
    have hy2 : 2 ≤ y := by omega
    have hyn : y ≤ n := by omega
    have hfy_lt : firstIdx v.1 y < v.1.length := by
      rw [v.length_eq]; exact v.firstIdx_lt_length' (by omega) hyn
    have hsy1_lt : secondIdx v.1 (y - 1) < v.1.length := by
      rw [v.length_eq]; exact v.secondIdx_lt_length' (by omega) (by omega)
    have hp1_lt : firstIdx v.1 y + 1 < v.1.length := by
      have := v.firstIdx_lt_secondIdx_pred hy2 hyn; omega
    have hp2_lt : secondIdx v.1 (y - 1) + 1 < v.1.length := by
      rw [v.length_eq]; have := v.secondIdx_pred_lt_secondIdx hy2 hyn
      have := v.secondIdx_lt_length' (by omega) hyn; omega
    have hfy1 : 1 ≤ firstIdx v.1 y := by
      by_contra h0; have hf0 : firstIdx v.1 y = 0 := by omega
      have hg := getElem_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩)
      simp only [hf0, v.getElem_zero] at hg; omega
    have hsy1 : 1 ≤ secondIdx v.1 (y - 1) := by have := firstIdx_lt_secondIdx v.1 (y - 1); omega
    have hv_f : decodeVertexAt v (firstIdx v.1 y) hfy_lt = u := by
      have hg := getElem_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩)
      have hocc_f := occAt_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩)
      ext; dsimp only [decodeVertexAt]; simp only [hocc_f, ↓reduceIte, hg]; dsimp only [y]; omega
    have hg_sy1 := getElem_secondIdx (v := v.1) (x := y - 1)
      (by rw [v.count_eq_two (by omega) (by omega)])
    have hpar_s : (⟨n + v.1[secondIdx v.1 (y - 1)]'hsy1_lt, by
        rw [hg_sy1]; omega⟩ : Fin (2 * n)) = u := by
      ext; dsimp only [y]; rw [hg_sy1]; omega
    refine ⟨decodeVertexAt v (firstIdx v.1 y + 1) hp1_lt,
      decodeVertexAt v (secondIdx v.1 (y - 1) + 1) hp2_lt, ?_, ?_, ?_, ?_⟩
    · intro heq; have h1 := congrArg (decodePosOf v) heq
      rw [decodePosOf_decodeVertexAt, decodePosOf_decodeVertexAt] at h1
      have := v.firstIdx_lt_secondIdx_pred hy2 hyn; omega
    · intro h; exact decodeVertexAt_ne_root v (by omega) hp1_lt (congrArg Fin.val h)
    · intro h; exact decodeVertexAt_ne_root v (by omega) hp2_lt (congrArg Fin.val h)
    · intro c hcr
      have hcr' : c.val ≠ n := fun h ↦ hcr (Fin.ext h)
      have hpc1 : 1 ≤ decodePosOf v c := one_le_decodePosOf v hcr'
      have hpclt : decodePosOf v c < v.1.length := decodePosOf_lt v c
      have hqc : decodePosOf v c - 1 < v.1.length := by omega
      constructor
      · intro hpar
        rw [decodeParent_eq_of_ne_root v hcr' hqc] at hpar
        split_ifs at hpar with hocc
        · have hval : v.1[decodePosOf v c - 1]'hqc = y := by
            have := congrArg Fin.val hpar; dsimp only [y] at this
            have := (v.mem_iff).mp (List.getElem_mem hqc); omega
          have hf := (occAt_eq_one_iff hqc).mp hocc; rw [hval] at hf
          exact Or.inl (eq_decodeVertexAt_of_decodePosOf v hp1_lt (by omega))
        · have hval : v.1[decodePosOf v c - 1]'hqc = y - 1 := by
            have := congrArg Fin.val hpar; dsimp only [y] at this
            have := (v.mem_iff).mp (List.getElem_mem hqc); omega
          have ho := occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha) hqc
          have hs := (occAt_eq_two_iff v hqc).mp (by omega); rw [hval] at hs
          exact Or.inr (eq_decodeVertexAt_of_decodePosOf v hp2_lt (by omega))
      · rintro (rfl | rfl)
        · exact (decodeParent_decodeVertexAt_succ_of_occ_one v hfy1 hp1_lt
            (occAt_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩))).trans hv_f
        · exact (decodeParent_decodeVertexAt_succ_of_occ_ne_one v hsy1 hp2_lt
            (by have := occAt_secondIdx (v := v.1) (x := y - 1)
                  (by rw [v.count_eq_two (by omega) (by omega)]); omega)).trans hpar_s

@[simp]
theorem decodeTree_parent_eq {n : ℕ} (v : TreeRepresentation n) :
    (decodeTree v).parent = decodeParent v := rfl

@[simp]
theorem decodeTree_depth_eq {n : ℕ} (v : TreeRepresentation n) :
    (decodeTree v).depth = decodePosOf v := rfl

@[simp]
theorem decodeTree_root_eq {n : ℕ} (v : TreeRepresentation n) :
    (decodeTree v).root = ⟨n, by have := v.pos_of_nonempty; omega⟩ := rfl

theorem decodeTree_root_children_eq {n : ℕ} (v : TreeRepresentation n)
    (h1lt : 1 < v.1.length) :
    (decodeTree v).children (decodeTree v).root = {decodeVertexAt v 1 h1lt} := by
  obtain ⟨c₀, hc₀, huniq⟩ := (decodeTree v).root_outdeg_one
  have hc1_ne : (decodeVertexAt v 1 h1lt).val ≠ n := decodeVertexAt_ne_root v le_rfl h1lt
  have hc1_not_root : decodeVertexAt v 1 h1lt ≠ (decodeTree v).root := fun h ↦
    hc1_ne (congrArg Fin.val h)
  have hc1_par : (decodeTree v).parent (decodeVertexAt v 1 h1lt) = (decodeTree v).root :=
    decodeParent_decodeVertexAt_one v h1lt
  have hc₀_eq : c₀ = decodeVertexAt v 1 h1lt := (huniq _ ⟨hc1_not_root, hc1_par⟩).symm
  ext z; rw [PhylogeneticTree.mem_children_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ (huniq z h).trans hc₀_eq, fun h ↦ h ▸ ⟨hc1_not_root, hc1_par⟩⟩

theorem decodeTree_isAncestor_of_le {n : ℕ} (v : TreeRepresentation n) {a b : ℕ}
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hmid : ∀ r, a ≤ r → r < b → occAt v.1 r = 1)
    (hblt : b < v.1.length) :
    (decodeTree v).IsAncestor (decodeVertexAt v a (by omega)) (decodeVertexAt v b hblt) := by
  induction b, hab using Nat.le_induction with
  | base => exact PhylogeneticTree.IsAncestor.refl
  | succ k hak ih =>
    have hne : decodeVertexAt v (k + 1) hblt ≠ (decodeTree v).root := fun h ↦
      decodeVertexAt_ne_root v (by omega) hblt (congrArg Fin.val h)
    have hpar_eq : (decodeTree v).parent (decodeVertexAt v (k + 1) hblt) =
        decodeVertexAt v k (by omega) :=
      decodeParent_decodeVertexAt_succ_of_occ_one v (by omega) hblt (hmid k hak (by omega))
    have hanc1 : (decodeTree v).IsAncestor (decodeVertexAt v k (by omega))
        (decodeVertexAt v (k + 1) hblt) := by
      rw [← hpar_eq]; exact (decodeTree v).isAncestor_parent_of_ne_root hne
    exact (decodeTree v).isAncestor_trans
      (ih (fun r hr1 hr2 ↦ hmid r hr1 (by omega)) (by omega)) hanc1

/-- First index `≥ a` in `v.1` carrying a second occurrence (`occAt v.1 b = 2`). -/
def firstOccTwoFrom {n : ℕ} (v : TreeRepresentation n) (a : ℕ) : ℕ :=
  if ha : a < v.1.length then
    if occAt v.1 a = 2 then a else firstOccTwoFrom v (a + 1)
  else a
termination_by v.1.length - a

theorem firstOccTwoFrom_spec {n : ℕ} (v : TreeRepresentation n) {a b : ℕ}
    (hab : a ≤ b) (hb_occ : occAt v.1 b = 2) (hblt : b < v.1.length) :
    a ≤ firstOccTwoFrom v a ∧
    firstOccTwoFrom v a ≤ b ∧
    occAt v.1 (firstOccTwoFrom v a) = 2 ∧
    ∀ r, a ≤ r → r < firstOccTwoFrom v a → occAt v.1 r = 1 := by
  induction k : b - a generalizing a b with
  | zero =>
    obtain rfl : b = a := by omega
    rw [firstOccTwoFrom]; simp only [hblt, ↓reduceDIte, hb_occ, ↓reduceIte]
    exact ⟨le_rfl, le_rfl, trivial, fun r hr1 hr2 ↦ by omega⟩
  | succ d' ih =>
    rw [firstOccTwoFrom]; simp only [show a < v.1.length by omega, ↓reduceDIte]
    by_cases ha2 : occAt v.1 a = 2
    · simp only [ha2, ↓reduceIte]; exact ⟨le_rfl, hab, trivial, fun r hr1 hr2 ↦ by omega⟩
    · simp only [ha2, ↓reduceIte]
      have ho := occAt_eq_one_or_two (fun x hx ↦ v.count_eq_two_of_mem hx)
        (by omega : a < v.1.length)
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega : a + 1 ≤ b) hb_occ hblt (by omega)
      refine ⟨by omega, h2, h3, fun r hr1 hr2 ↦ ?_⟩
      by_cases hra : r = a
      · subst hra; omega
      · exact h4 r (by omega) hr2

theorem decodeTree_clade_ge_of_gt_secondIdx {n : ℕ} (v : TreeRepresentation n) {y : ℕ}
    (hy1 : 1 ≤ y) (hyn : y ≤ n) {u : Fin (2 * n)}
    (hu : secondIdx v.1 (y - 1) < decodePosOf v u) {i : Fin n}
    (hi : i ∈ (decodeTree v).clade u) :
    y ≤ i.val + 1 := by
  rw [PhylogeneticTree.mem_clade_iff] at hi
  have hd : decodePosOf v u ≤ decodePosOf v ⟨i.val, by omega⟩ :=
    (decodeTree v).isAncestor_depth_le hi
  have hdi : decodePosOf v ⟨i.val, by omega⟩ = secondIdx v.1 (i.val + 1) := by
    dsimp only [decodePosOf]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd i.isLt h)]
  by_contra hlt
  have hmono : secondIdx v.1 (i.val + 1) ≤ secondIdx v.1 (y - 1) := by
    by_cases heq : i.val + 1 = y - 1
    · rw [heq]
    · exact Nat.le_of_lt (v.secondIdx_mono (by omega) (by omega) (by omega))
  omega

theorem decodeTree_clade_disjoint_of_children {n : ℕ} (T : PhylogeneticTree n)
    {u c₁ c₂ : Fin (2 * n)} (hc₁ : c₁ ∈ T.children u) (hc₂ : c₂ ∈ T.children u)
    (hne : c₁ ≠ c₂) :
    Disjoint (T.clade c₁) (T.clade c₂) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rw [PhylogeneticTree.mem_clade_iff] at hi₁ hi₂
  rw [PhylogeneticTree.mem_children_iff] at hc₁ hc₂
  have hcomp : ∀ m (a b z : Fin (2 * n)),
      T.depth z ≤ m → T.IsAncestor a z → T.IsAncestor b z →
      T.IsAncestor a b ∨ T.IsAncestor b a := by
    intro m; induction m with
    | zero =>
      intro a b z hm ha hb
      have har : a = T.root := by
        by_contra h; have := T.depth_parent_lt a h; have := T.isAncestor_depth_le ha; omega
      have hbr : b = T.root := by
        by_contra h; have := T.depth_parent_lt b h; have := T.isAncestor_depth_le hb; omega
      exact Or.inl (har.trans hbr.symm ▸ PhylogeneticTree.IsAncestor.refl)
    | succ m' ih =>
      intro a b z hm ha hb; cases ha with
      | refl => exact Or.inr hb
      | parent hz' ha' =>
        cases hb with
        | refl => exact Or.inl (PhylogeneticTree.IsAncestor.parent hz' ha')
        | parent hw' hb' =>
          have := T.depth_parent_lt _ hw'; exact ih a b _ (by omega) ha' hb'
  rcases hcomp _ c₁ c₂ ⟨i.val, by omega⟩ le_rfl hi₁ hi₂ with h12 | h21
  · cases h12 with
    | refl => exact absurd rfl hne
    | parent hy h1y =>
      have := T.depth_parent_lt c₁ hc₁.1; have := T.isAncestor_depth_le h1y
      rw [hc₁.2] at *; rw [hc₂.2] at *; omega
  · cases h21 with
    | refl => exact absurd rfl hne
    | parent hy h2y =>
      have := T.depth_parent_lt c₂ hc₂.1; have := T.isAncestor_depth_le h2y
      rw [hc₂.2] at *; rw [hc₁.2] at *; omega

theorem minChild_of_children_singleton {n : ℕ} (T : PhylogeneticTree n)
    {u c : Fin (2 * n)} (hch : T.children u = {c}) :
    T.minChild u = c := by
  have hne : (T.children u).Nonempty := ⟨c, by rw [hch]; simp⟩
  dsimp only [PhylogeneticTree.minChild_def]; simp only [hne, ↓reduceDIte]
  have hmem := (Classical.choose_spec ((Finset.mem_image).mp
    (Finset.min'_mem _ (hne.image T.minTaxon)))).1
  exact Finset.mem_singleton.mp (hch ▸ hmem)

theorem decodeTree_minTaxon_nodeLabel {n : ℕ} (v : TreeRepresentation n) :
    (∀ i : Fin n, (decodeTree v).minTaxon ⟨i.val, by omega⟩ = i.val + 1) ∧
    ((decodeTree v).nodeLabel (decodeTree v).root = 1) ∧
    (∀ (y : ℕ) (hy2 : 2 ≤ y) (hyn : y ≤ n),
      (decodeTree v).nodeLabel ⟨n + (y - 1), by omega⟩ = y ∧
      (decodeTree v).minTaxon ⟨n + (y - 1), by omega⟩ ≤ y - 1 ∧
      (decodeTree v).minChild ⟨n + (y - 1), by omega⟩ =
        decodeVertexAt v (firstIdx v.1 y + 1) (by
          rw [v.length_eq]; have := v.firstIdx_lt_secondIdx_pred hy2 hyn
          have := v.secondIdx_lt_length' (i := y - 1) (by omega) (by omega); omega)) := by
  have hn := v.pos_of_nonempty
  refine ⟨fun i ↦ (decodeTree v).minTaxon_leaf i, ?_, ?_⟩
  · have h1lt : 1 < v.1.length := by rw [v.length_eq]; omega
    have hch := decodeTree_root_children_eq v h1lt
    have hs1_lt : secondIdx v.1 1 < v.1.length := by
      rw [v.length_eq]; exact v.secondIdx_lt_length' le_rfl hn
    have hs1_ge1 : 1 ≤ secondIdx v.1 1 := by have := firstIdx_lt_secondIdx v.1 1; omega
    have hmid1 : ∀ r, 1 ≤ r → r < secondIdx v.1 1 → occAt v.1 r = 1 := by
      intro r hr1 hrlt
      rcases occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha)
        (by omega : r < v.1.length) with h1 | h2
      · exact h1
      · exfalso; have hs := (occAt_eq_two_iff v (by omega : r < v.1.length)).mp h2
        have hamem := (v.mem_iff).mp (List.getElem_mem (by omega : r < v.1.length))
        by_cases ha1 : v.1[r]'(by omega) = 1
        · rw [ha1] at hs; omega
        · have := v.secondIdx_mono le_rfl (by omega : 1 < v.1[r]'(by omega)) hamem.2; omega
    have hpos0 : decodePosOf v ⟨0, by omega⟩ = secondIdx v.1 1 := by
      dsimp only [decodePosOf]; rw [ite_eq_left_iff.mpr (by omega)]
    have hanc0 : (decodeTree v).IsAncestor (decodeVertexAt v 1 h1lt) ⟨0, by omega⟩ := by
      rw [eq_decodeVertexAt_of_decodePosOf v hs1_lt hpos0]
      exact decodeTree_isAncestor_of_le v le_rfl hs1_ge1 hmid1 hs1_lt
    have hmt0 : (decodeTree v).minTaxon (decodeVertexAt v 1 h1lt) = 1 := by
      have hmem0 : (⟨0, hn⟩ : Fin n) ∈ (decodeTree v).clade (decodeVertexAt v 1 h1lt) := by
        rw [PhylogeneticTree.mem_clade_iff]; exact hanc0
      have hle0 : (((decodeTree v).clade (decodeVertexAt v 1 h1lt)).min'
          ((decodeTree v).clade_nonempty _)).val ≤ 0 :=
        Fin.le_def.mp (Finset.min'_le _ ⟨0, hn⟩ hmem0)
      dsimp only [PhylogeneticTree.minTaxon_def]; omega
    have hne_ch : ((decodeTree v).children (decodeTree v).root).Nonempty :=
      ⟨decodeVertexAt v 1 h1lt, by rw [hch]; simp⟩
    dsimp only [PhylogeneticTree.nodeLabel_def]; simp only [hne_ch, ↓reduceDIte]
    have himg : ((decodeTree v).children (decodeTree v).root).image
        (decodeTree v).minTaxon = {1} := by
      rw [hch, Finset.image_singleton, hmt0]
    simp only [himg, Finset.max'_singleton]
  · intro y hy2 hyn
    let u : Fin (2 * n) := ⟨n + (y - 1), by omega⟩
    have hunl : n ≤ u.val := by change n ≤ n + (y - 1); omega
    have huroot : u ≠ (decodeTree v).root :=
      Fin.ne_of_val_ne (by change n + (y - 1) ≠ n; omega)
    have hsy1_lt : secondIdx v.1 (y - 1) < v.1.length := by
      rw [v.length_eq]; exact v.secondIdx_lt_length' (by omega) (by omega)
    have hp1_lt : firstIdx v.1 y + 1 < v.1.length := by
      have := v.firstIdx_lt_secondIdx_pred hy2 hyn; omega
    have hp2_lt : secondIdx v.1 (y - 1) + 1 < v.1.length := by
      rw [v.length_eq]; have := v.secondIdx_pred_lt_secondIdx hy2 hyn
      have := v.secondIdx_lt_length' (by omega) hyn; omega
    obtain ⟨c₁, c₂, hne12, hc₁_r, hc₂_r, hch_iff⟩ :=
      (decodeTree v).internal_outdeg_two u hunl huroot
    have hch : (decodeTree v).children u = {c₁, c₂} := by
      ext z; rw [PhylogeneticTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (hch_iff z h.1).mp h.2, fun h ↦ by
        rcases h with h | h
        · rw [h]; exact ⟨hc₁_r, (hch_iff c₁ hc₁_r).mpr (Or.inl rfl)⟩
        · rw [h]; exact ⟨hc₂_r, (hch_iff c₂ hc₂_r).mpr (Or.inr rfl)⟩⟩
    have hmem_ch1 :
        decodeVertexAt v (firstIdx v.1 y + 1) hp1_lt ∈ ({c₁, c₂} : Finset (Fin (2 * n))) := by
      rw [← hch, PhylogeneticTree.mem_children_iff]
      refine ⟨fun h ↦ decodeVertexAt_ne_root v (by omega) hp1_lt (congrArg Fin.val h), ?_⟩
      have hfy1 : 1 ≤ firstIdx v.1 y := by
        by_contra h0; have hf0 : firstIdx v.1 y = 0 := by omega
        have hg := getElem_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩)
        simp only [hf0, v.getElem_zero] at hg; omega
      simp only [decodeTree_parent_eq]
      rw [decodeParent_decodeVertexAt_succ_of_occ_one v hfy1 hp1_lt
        (occAt_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩))]
      have hg := getElem_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩)
      ext; dsimp only [decodeVertexAt]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd
        (occAt_firstIdx ((v.mem_iff (x := y)).mpr ⟨by omega, hyn⟩)) h)]
      simp only [hg]; change n + (y - 1) = n + (y - 1); rfl
    have hmem_ch2 :
        decodeVertexAt v (secondIdx v.1 (y - 1) + 1) hp2_lt ∈
          ({c₁, c₂} : Finset (Fin (2 * n))) := by
      rw [← hch, PhylogeneticTree.mem_children_iff]
      refine ⟨fun h ↦ decodeVertexAt_ne_root v (by omega) hp2_lt (congrArg Fin.val h), ?_⟩
      have hsy1 : 1 ≤ secondIdx v.1 (y - 1) := by have := firstIdx_lt_secondIdx v.1 (y - 1); omega
      have hocc2 := occAt_secondIdx (v := v.1) (x := y - 1)
        (by rw [v.count_eq_two (by omega) (by omega)])
      simp only [decodeTree_parent_eq]
      rw [decodeParent_decodeVertexAt_succ_of_occ_ne_one v hsy1 hp2_lt (by omega)]
      have hg := getElem_secondIdx (v := v.1) (x := y - 1)
        (by rw [v.count_eq_two (by omega) (by omega)])
      ext; dsimp only [u]; rw [hg]
    have hflt_s : firstIdx v.1 y + 1 ≠ secondIdx v.1 (y - 1) + 1 := by
      have := v.firstIdx_lt_secondIdx_pred hy2 hyn; omega
    have hne_d : decodeVertexAt v (firstIdx v.1 y + 1) hp1_lt ≠
        decodeVertexAt v (secondIdx v.1 (y - 1) + 1) hp2_lt := fun heq ↦ by
      have hp := congrArg (decodePosOf v) heq
      rw [decodePosOf_decodeVertexAt, decodePosOf_decodeVertexAt] at hp; exact hflt_s hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_ch1 hmem_ch2
    have hch_exact : (decodeTree v).children u =
        {decodeVertexAt v (firstIdx v.1 y + 1) hp1_lt,
         decodeVertexAt v (secondIdx v.1 (y - 1) + 1) hp2_lt} := by
      rw [hch]; rcases hmem_ch1 with h1 | h1 <;> rcases hmem_ch2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_d
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, Finset.pair_comm]
      · exact absurd (h1.trans h2.symm) hne_d
    set d₁ := decodeVertexAt v (firstIdx v.1 y + 1) hp1_lt
    set d₂ := decodeVertexAt v (secondIdx v.1 (y - 1) + 1) hp2_lt
    have hmt1_le : (decodeTree v).minTaxon d₁ ≤ y - 1 := by
      have hflt := v.firstIdx_lt_secondIdx_pred hy2 hyn
      have hocc_s := occAt_secondIdx (v := v.1) (x := y - 1)
        (by rw [v.count_eq_two (by omega) (by omega)])
      obtain ⟨hb_ge, hb_le, hb_occ, hb_mid⟩ :=
        firstOccTwoFrom_spec v
          (by omega : firstIdx v.1 y + 1 ≤ secondIdx v.1 (y - 1)) hocc_s hsy1_lt
      let b := firstOccTwoFrom v (firstIdx v.1 y + 1)
      have hblt : b < v.1.length := by omega
      have hbmem := (v.mem_iff).mp (List.getElem_mem hblt)
      have hsb : secondIdx v.1 (v.1[b]'hblt) = b := (occAt_eq_two_iff v hblt).mp hb_occ
      have hvble : v.1[b]'hblt ≤ y - 1 := by
        by_contra hgt
        have := v.secondIdx_mono (by omega : 1 ≤ y - 1) (by omega : y - 1 < v.1[b]'hblt) hbmem.2
        omega
      have hanc := decodeTree_isAncestor_of_le v (by omega) hb_ge hb_mid hblt
      have hdb_eq : decodeVertexAt v b hblt = ⟨v.1[b]'hblt - 1, by omega⟩ := by
        dsimp only [decodeVertexAt]
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hb_occ] at h; contradiction)]
      rw [hdb_eq] at hanc
      have hmem : (⟨v.1[b]'hblt - 1, by omega⟩ : Fin n) ∈ (decodeTree v).clade d₁ := by
        rw [PhylogeneticTree.mem_clade_iff]; exact hanc
      dsimp only [PhylogeneticTree.minTaxon_def]
      have hle' : (((decodeTree v).clade d₁).min' ((decodeTree v).clade_nonempty d₁)).val ≤
          v.1[b]'hblt - 1 :=
        Fin.le_def.mp (Finset.min'_le ((decodeTree v).clade d₁) ⟨v.1[b]'hblt - 1, by omega⟩ hmem)
      omega
    have hmt2_eq : (decodeTree v).minTaxon d₂ = y := by
      have hsy_lt : secondIdx v.1 y < v.1.length := by
        rw [v.length_eq]; exact v.secondIdx_lt_length' (by omega) hyn
      have hslt := v.secondIdx_pred_lt_secondIdx hy2 hyn
      have hmid2 : ∀ r, secondIdx v.1 (y - 1) + 1 ≤ r → r < secondIdx v.1 y → occAt v.1 r = 1 := by
        intro r hr1 hrlt
        rcases occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha)
          (by omega : r < v.1.length) with h1 | h2
        · exact h1
        · exfalso; have hs := (occAt_eq_two_iff v (by omega : r < v.1.length)).mp h2
          have hamem := (v.mem_iff).mp (List.getElem_mem (by omega : r < v.1.length))
          by_cases ha_le : v.1[r]'(by omega) ≤ y - 1
          · by_cases ha_eq : v.1[r]'(by omega) = y - 1
            · rw [ha_eq] at hs; omega
            · have := v.secondIdx_mono hamem.1 (by omega : v.1[r]'(by omega) < y - 1) (by omega)
              omega
          · by_cases ha_eq : v.1[r]'(by omega) = y
            · rw [ha_eq] at hs; omega
            · have := v.secondIdx_mono (by omega : 1 ≤ y) (by omega : y < v.1[r]'(by omega)) hamem.2
              omega
      have hpos : decodePosOf v ⟨y - 1, by omega⟩ = secondIdx v.1 y := by
        dsimp only [decodePosOf]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1; omega
      have hanc := decodeTree_isAncestor_of_le v (by omega)
        (by omega : secondIdx v.1 (y - 1) + 1 ≤ secondIdx v.1 y) hmid2 hsy_lt
      rw [← eq_decodeVertexAt_of_decodePosOf v hsy_lt hpos] at hanc
      have hmem : (⟨y - 1, by omega⟩ : Fin n) ∈ (decodeTree v).clade d₂ := by
        rw [PhylogeneticTree.mem_clade_iff]; exact hanc
      have hle : (decodeTree v).minTaxon d₂ ≤ y := by
        dsimp only [PhylogeneticTree.minTaxon_def]
        have hle' : (((decodeTree v).clade d₂).min' ((decodeTree v).clade_nonempty d₂)).val ≤
            y - 1 :=
          Fin.le_def.mp (Finset.min'_le ((decodeTree v).clade d₂) ⟨y - 1, by omega⟩ hmem)
        omega
      have hge : y ≤ (decodeTree v).minTaxon d₂ := by
        dsimp only [PhylogeneticTree.minTaxon_def]
        have hmin_mem :=
          Finset.min'_mem ((decodeTree v).clade d₂) ((decodeTree v).clade_nonempty d₂)
        have hpos_d₂ : secondIdx v.1 (y - 1) < decodePosOf v d₂ := by
          dsimp only [d₂]; rw [decodePosOf_decodeVertexAt]; omega
        exact decodeTree_clade_ge_of_gt_secondIdx v (by omega) hyn hpos_d₂ hmin_mem
      omega
    have hne_ch : ((decodeTree v).children u).Nonempty := ⟨d₁, by rw [hch_exact]; simp⟩
    have hnl_eq : (decodeTree v).nodeLabel u = y := by
      dsimp only [PhylogeneticTree.nodeLabel_def]; simp only [hne_ch, ↓reduceDIte]
      have himg : ((decodeTree v).children u).image (decodeTree v).minTaxon =
          {(decodeTree v).minTaxon d₁, y} := by
        rw [hch_exact, Finset.image_insert, Finset.image_singleton, hmt2_eq]
      simp [himg, Nat.max_eq_right (by omega : (decodeTree v).minTaxon d₁ ≤ y)]
    have hmtu_le : (decodeTree v).minTaxon u ≤ y - 1 := by
      have hsub : (decodeTree v).clade d₁ ⊆ (decodeTree v).clade u := by
        apply (decodeTree v).clade_subset_of_isAncestor
        have hmem_ch : d₁ ∈ (decodeTree v).children u := by rw [hch_exact]; simp
        rw [PhylogeneticTree.mem_children_iff] at hmem_ch; rw [← hmem_ch.2]
        exact (decodeTree v).isAncestor_parent_of_ne_root hmem_ch.1
      dsimp only [PhylogeneticTree.minTaxon_def] at hmt1_le ⊢
      have hmin_mem :=
        hsub (Finset.min'_mem ((decodeTree v).clade d₁) ((decodeTree v).clade_nonempty d₁))
      have hle' : (((decodeTree v).clade u).min' ((decodeTree v).clade_nonempty u)).val ≤
          (((decodeTree v).clade d₁).min' ((decodeTree v).clade_nonempty d₁)).val :=
        Fin.le_def.mp (Finset.min'_le ((decodeTree v).clade u) _ hmin_mem)
      omega
    have hmc_eq : (decodeTree v).minChild u = d₁ := by
      dsimp only [PhylogeneticTree.minChild_def]; simp only [hne_ch, ↓reduceDIte]
      let s := ((decodeTree v).children u).image (decodeTree v).minTaxon
      have hsne : s.Nonempty := hne_ch.image (decodeTree v).minTaxon
      rcases Classical.choose_spec (Finset.mem_image.mp (Finset.min'_mem s hsne)) with
        ⟨hmem_c, hmin_c⟩
      have hmem_c' :
          Classical.choose (Finset.mem_image.mp (Finset.min'_mem s hsne)) ∈
            ({d₁, d₂} : Finset (Fin (2 * n))) := by
        simp only [hch_exact, Finset.mem_insert, Finset.mem_singleton] at hmem_c ⊢
        exact hmem_c
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_c'
      rcases hmem_c' with h1 | h2
      · exact h1
      · exfalso
        have hmin_le : s.min' hsne ≤ (decodeTree v).minTaxon d₁ :=
          Finset.min'_le s _ (Finset.mem_image_of_mem _ (by rw [hch_exact]; simp))
        rw [← hmin_c, h2, hmt2_eq] at hmin_le; omega
    exact ⟨hnl_eq, hmtu_le, hmc_eq⟩

theorem decodeTree_minChild_pos_eq_succ {n : ℕ} (v : TreeRepresentation n) {r : ℕ}
    (hrlt : r + 1 < v.1.length) (hocc : occAt v.1 r = 1) :
    (decodeTree v).minChild (decodeVertexAt v r (by omega)) =
      decodeVertexAt v (r + 1) hrlt := by
  have hn := v.pos_of_nonempty
  obtain ⟨_, _, hnl_int⟩ := decodeTree_minTaxon_nodeLabel v
  by_cases hr0 : r = 0
  · subst hr0
    have hv0 : decodeVertexAt v 0 (by omega) = (decodeTree v).root := by
      ext; dsimp only [decodeVertexAt, decodeTree_root_eq]
      simp only [hocc, ↓reduceIte, v.getElem_zero]; omega
    rw [hv0]
    exact minChild_of_children_singleton (decodeTree v) (decodeTree_root_children_eq v hrlt)
  · have hmem := (v.mem_iff).mp (List.getElem_mem (by omega : r < v.1.length))
    let y := v.1[r]'(by omega)
    have hfr : firstIdx v.1 y = r := (occAt_eq_one_iff (by omega : r < v.1.length)).mp hocc
    have hy2 : 2 ≤ y := by
      by_contra hlt; have hy1 : y = 1 := by omega
      rw [hy1, v.firstIdx_one] at hfr; omega
    have hvr : decodeVertexAt v r (by omega) = ⟨n + (y - 1), by omega⟩ := by
      dsimp only [decodeVertexAt]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hocc h)]
    rw [hvr, (hnl_int y hy2 hmem.2).2.2]; congr 1; omega

theorem decodeTree_minDescPath {n : ℕ} (v : TreeRepresentation n) (a b : ℕ)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb_occ : occAt v.1 b = 2)
    (hmid : ∀ r, a ≤ r → r < b → occAt v.1 r = 1)
    (hblt : b < v.1.length) :
    (decodeTree v).minDescPath (decodeVertexAt v a (by omega)) =
      (List.range' a (b - a + 1)).map (fun r ↦
        if hr : r < v.1.length then decodeVertexAt v r hr else (decodeTree v).root) := by
  induction d : b - a generalizing a b with
  | zero =>
    obtain rfl : b = a := by omega
    have hmem := (v.mem_iff).mp (List.getElem_mem hblt)
    have hleaf : (decodeVertexAt v b hblt).val < n := by
      dsimp only [decodeVertexAt]
      rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hb_occ] at h; contradiction)]; dsimp only; omega
    have hno_ch : ¬ ((decodeTree v).children (decodeVertexAt v b hblt)).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]
      exact (decodeTree v).children_leaf_eq_empty hleaf
    rw [PhylogeneticTree.minDescPath_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hno_ch)]
    simp [hblt]
  | succ d' ih =>
    have hmem := (v.mem_iff).mp (List.getElem_mem (by omega : a < v.1.length))
    have hocc_a : occAt v.1 a = 1 := hmid a le_rfl (by omega)
    have hv_a_nl : n ≤ (decodeVertexAt v a (by omega)).val := by
      dsimp only [decodeVertexAt]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hocc_a h)]; dsimp only; omega
    have hne_ch : ((decodeTree v).children (decodeVertexAt v a (by omega))).Nonempty :=
      (decodeTree v).children_nonempty_of_nonleaf hv_a_nl
    have hmc := decodeTree_minChild_pos_eq_succ v (by omega : a + 1 < v.1.length) hocc_a
    rw [PhylogeneticTree.minDescPath_def]; simp only [hne_ch, ↓reduceDIte]
    rw [hmc, ih (a + 1) b (by omega) (by omega) hb_occ
        (fun r hr1 hr2 ↦ hmid r (by omega) hr2) hblt (by omega),
      Nat.add_comm d' 1, List.range'_succ, List.map_cons]
    simp only [show a < v.1.length by omega, ↓reduceDIte]

theorem decodeTree_range_lts_eq {n : ℕ} (v : TreeRepresentation n) (a b : ℕ)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hb_occ : occAt v.1 b = 2)
    (hmid : ∀ r, a ≤ r → r < b → occAt v.1 r = 1) (hblt : b < v.1.length) :
    ((decodeTree v).minDescPath (decodeVertexAt v a (by omega))).dropLast.map
        (decodeTree v).nodeLabel =
      (List.range' a (b - a)).map (fun r ↦ v.1[r]?.getD 0) := by
  obtain ⟨_, _, hnl_int⟩ := decodeTree_minTaxon_nodeLabel v
  rw [decodeTree_minDescPath v a b ha1 hab hb_occ hmid hblt]
  have hrange_split : List.range' a (b - a + 1) = List.range' a (b - a) ++ [b] := by
    rw [List.range'_concat]; congr 2; omega
  rw [hrange_split, List.map_append, List.map_singleton]
  simp only [List.dropLast_append_of_ne_nil (by simp :
      [if hr : b < v.1.length then decodeVertexAt v b hr else (decodeTree v).root] ≠ []),
    List.dropLast_singleton, List.append_nil, List.map_map]
  apply List.map_congr_left; intro r hr; rw [List.mem_range'_1] at hr
  have hrlt : r < v.1.length := by omega
  have hocc_r : occAt v.1 r = 1 := hmid r hr.1 (by omega)
  dsimp only [Function.comp_apply]; simp only [hrlt, ↓reduceDIte]
  have hmem_r := (v.mem_iff).mp (List.getElem_mem hrlt)
  let x := v.1[r]'hrlt
  have hfr : firstIdx v.1 x = r := (occAt_eq_one_iff hrlt).mp hocc_r
  have hx2 : 2 ≤ x := by
    by_contra hlt; have hx1 : x = 1 := by omega
    rw [hx1, v.firstIdx_one] at hfr; omega
  have hv_r : decodeVertexAt v r hrlt = ⟨n + (x - 1), by omega⟩ := by
    dsimp only [decodeVertexAt]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hocc_r h)]
  rw [hv_r, (hnl_int x hx2 hmem_r.2).1, List.getElem?_eq_getElem hrlt]; rfl

theorem encodeVec_decodeTree {n : ℕ} (v : TreeRepresentation n) :
    (decodeTree v).encodeVec = v.1 := by
  have hn := v.pos_of_nonempty
  obtain ⟨_, hnl_root, hnl_int⟩ := decodeTree_minTaxon_nodeLabel v
  have hnodeOf : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n),
      (decodeTree v).nodeOfLabel i =
        if i = 1 then (decodeTree v).root else ⟨n + (i - 1), by omega⟩ := by
    intro i hi1 hin
    have huniq_nl : ∀ u : Fin (2 * n), n ≤ u.val → (decodeTree v).nodeLabel u = i →
        u = if i = 1 then (decodeTree v).root else ⟨n + (i - 1), by omega⟩ := by
      intro u hunl hnl_u
      have hu_lt : u.val < 2 * n := u.isLt
      by_cases hur : u = (decodeTree v).root
      · subst hur; rw [hnl_root] at hnl_u; subst hnl_u; simp
      · have hur' : u.val ≠ n := fun h ↦ hur (Fin.ext h)
        let y := u.val - n + 1
        have hy2 : 2 ≤ y := by dsimp only [y]; omega
        have hyn : y ≤ n := by dsimp only [y]; omega
        have hu_eq : u = ⟨n + (y - 1), by omega⟩ := Fin.ext (by dsimp only [y]; omega)
        have hnl_y : (decodeTree v).nodeLabel ⟨n + (y - 1), by omega⟩ = i := hu_eq ▸ hnl_u
        have heq_y : y = i := ((hnl_int y hy2 hyn).1).symm.trans hnl_y
        rw [ite_eq_right_iff.mpr (by omega)]
        exact hu_eq.trans (Fin.ext (by dsimp only [y] at heq_y ⊢; omega))
    have hex : ∃ u : Fin (2 * n), n ≤ u.val ∧ (decodeTree v).nodeLabel u = i := by
      by_cases hi1' : i = 1
      · subst hi1'; exact ⟨(decodeTree v).root, le_rfl, hnl_root⟩
      · exact ⟨⟨n + (i - 1), by omega⟩, by dsimp only; omega, (hnl_int i (by omega) hin).1⟩
    dsimp only [PhylogeneticTree.nodeOfLabel_def]; simp only [hex, ↓reduceDIte]
    exact huniq_nl _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  have hlts_eq : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n),
      let start := if i = 1 then 1 else secondIdx v.1 (i - 1) + 1
      (decodeTree v).lts i ++ [i] =
        (List.range' start (secondIdx v.1 i - start + 1)).map (fun r ↦ v.1[r]?.getD 0) := by
    intro i hi1 hin
    have hsi_lt : secondIdx v.1 i < v.1.length := by
      rw [v.length_eq]; exact v.secondIdx_lt_length' hi1 hin
    by_cases hi1' : i = 1
    · subst hi1'
      have hnd1 : (decodeTree v).nodeOfLabel 1 = (decodeTree v).root := by
        simpa using hnodeOf 1 le_rfl hn
      dsimp only [PhylogeneticTree.lts_def, PhylogeneticTree.ltsPath_def]
      generalize hnd : (decodeTree v).nodeOfLabel 1 = nd at hnd1 ⊢; subst hnd1
      simp only [↓reduceIte]
      have h1lt : 1 < v.1.length := by rw [v.length_eq]; omega
      have hch := decodeTree_root_children_eq v h1lt
      have hne_ch : ((decodeTree v).children (decodeTree v).root).Nonempty :=
        ⟨decodeVertexAt v 1 h1lt, by rw [hch]; simp⟩
      simp only [hne_ch, ↓reduceDIte]
      have hpick_eq : (if hi : ∃ w ∈ (decodeTree v).children (decodeTree v).root,
            1 ∈ ((decodeTree v).clade w).image (fun x : Fin n ↦ x.val + 1) then
            Classical.choose hi else (decodeTree v).minChild (decodeTree v).root) =
            decodeVertexAt v 1 h1lt := by
        split_ifs with hpick
        · have hmem1 : Classical.choose hpick ∈
              ({decodeVertexAt v 1 h1lt} : Finset (Fin (2 * n))) :=
            hch ▸ (Classical.choose_spec hpick).1
          exact Finset.mem_singleton.mp hmem1
        · exact minChild_of_children_singleton (decodeTree v) hch
      rw [hpick_eq]
      have hs1_ge1 : 1 ≤ secondIdx v.1 1 := by have := firstIdx_lt_secondIdx v.1 1; omega
      have hmid1 : ∀ r, 1 ≤ r → r < secondIdx v.1 1 → occAt v.1 r = 1 := by
        intro r hr1 hrlt
        rcases occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha)
          (by omega : r < v.1.length) with h1 | h2
        · exact h1
        · exfalso; have hs := (occAt_eq_two_iff v (by omega : r < v.1.length)).mp h2
          have hamem := (v.mem_iff).mp (List.getElem_mem (by omega : r < v.1.length))
          by_cases ha1 : v.1[r]'(by omega) = 1
          · rw [ha1] at hs; omega
          · have := v.secondIdx_mono le_rfl (by omega : 1 < v.1[r]'(by omega)) hamem.2; omega
      simp only [List.tail_cons]
      rw [decodeTree_range_lts_eq v 1 (secondIdx v.1 1) le_rfl hs1_ge1
        (occAt_secondIdx (by rw [v.count_eq_two le_rfl hn])) hmid1 hsi_lt]
      have hrange_split : List.range' 1 (secondIdx v.1 1 - 1 + 1) =
          List.range' 1 (secondIdx v.1 1 - 1) ++ [secondIdx v.1 1] := by
        rw [List.range'_concat]; congr 2; omega
      rw [hrange_split, List.map_append, List.map_singleton]; congr 2
      rw [List.getElem?_eq_getElem hsi_lt,
        getElem_secondIdx (by rw [v.count_eq_two le_rfl hn])]; rfl
    · have hi2 : 2 ≤ i := by omega
      let u : Fin (2 * n) := ⟨n + (i - 1), by omega⟩
      have hnd_u : (decodeTree v).nodeOfLabel i = u := by
        have h := hnodeOf i hi1 hin; rwa [ite_eq_right_iff.mpr (by omega)] at h
      dsimp only [PhylogeneticTree.lts_def, PhylogeneticTree.ltsPath_def]
      generalize hnd : (decodeTree v).nodeOfLabel i = nd at hnd_u ⊢; subst hnd_u
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi1')]
      have hne_ch : ((decodeTree v).children u).Nonempty :=
        (decodeTree v).children_nonempty_of_nonleaf (by change n ≤ n + (i - 1); omega)
      let start := secondIdx v.1 (i - 1) + 1
      have hstart_le : start ≤ secondIdx v.1 i := by
        have := v.secondIdx_pred_lt_secondIdx hi2 hin; dsimp only [start]; omega
      have hp2_lt : start < v.1.length := by omega
      let c₂ := decodeVertexAt v start hp2_lt
      have hc₂_mem : c₂ ∈ (decodeTree v).children u := by
        rw [PhylogeneticTree.mem_children_iff]
        refine ⟨fun h ↦
          decodeVertexAt_ne_root v (by dsimp only [start]; omega) hp2_lt (congrArg Fin.val h), ?_⟩
        have hsy1 : 1 ≤ secondIdx v.1 (i - 1) := by have := firstIdx_lt_secondIdx v.1 (i - 1); omega
        have hocc2 := occAt_secondIdx (v := v.1) (x := i - 1)
          (by rw [v.count_eq_two (by omega) (by omega)])
        simp only [decodeTree_parent_eq]
        rw [decodeParent_decodeVertexAt_succ_of_occ_ne_one v hsy1 hp2_lt (by omega)]
        have hg := getElem_secondIdx (v := v.1) (x := i - 1)
          (by rw [v.count_eq_two (by omega) (by omega)])
        ext; dsimp only [u]; rw [hg]
      have hmid_i : ∀ r, start ≤ r → r < secondIdx v.1 i → occAt v.1 r = 1 := by
        intro r hr1 hrlt
        rcases occAt_eq_one_or_two (fun a ha ↦ v.count_eq_two_of_mem ha)
          (by omega : r < v.1.length) with h1 | h2
        · exact h1
        · exfalso; have hs := (occAt_eq_two_iff v (by omega : r < v.1.length)).mp h2
          have hamem := (v.mem_iff).mp (List.getElem_mem (by omega : r < v.1.length))
          by_cases ha_le : v.1[r]'(by omega) ≤ i - 1
          · by_cases ha_eq : v.1[r]'(by omega) = i - 1
            · rw [ha_eq] at hs; dsimp only [start] at hr1; omega
            · have := v.secondIdx_mono hamem.1 (by omega : v.1[r]'(by omega) < i - 1) (by omega)
              dsimp only [start] at hr1; omega
          · by_cases ha_eq : v.1[r]'(by omega) = i
            · rw [ha_eq] at hs; omega
            · have := v.secondIdx_mono hi1 (by omega : i < v.1[r]'(by omega)) hamem.2; omega
      have hpos_i : decodePosOf v ⟨i - 1, by omega⟩ = secondIdx v.1 i := by
        dsimp only [decodePosOf]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1; omega
      have hanc_i : (decodeTree v).IsAncestor c₂ ⟨i - 1, by omega⟩ := by
        rw [eq_decodeVertexAt_of_decodePosOf v hsi_lt hpos_i]
        exact decodeTree_isAncestor_of_le v (by dsimp only [start]; omega) hstart_le hmid_i hsi_lt
      have hi_mem_c₂ : (⟨i - 1, by omega⟩ : Fin n) ∈ (decodeTree v).clade c₂ := by
        rw [PhylogeneticTree.mem_clade_iff]; exact hanc_i
      have hex_pick : ∃ w ∈ (decodeTree v).children u,
          i ∈ ((decodeTree v).clade w).image (fun x : Fin n ↦ x.val + 1) :=
        ⟨c₂, hc₂_mem, Finset.mem_image.mpr ⟨⟨i - 1, by omega⟩, hi_mem_c₂, by dsimp only; omega⟩⟩
      simp only [hne_ch, hex_pick, ↓reduceDIte]
      have hpick_eq : Classical.choose hex_pick = c₂ := by
        by_contra hne_w
        obtain ⟨w', hw'_cl, hw'_val⟩ := Finset.mem_image.mp (Classical.choose_spec hex_pick).2
        change w'.val + 1 = i at hw'_val
        have hw'_eq : w' = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hw'_eq] at hw'_cl
        exact Finset.disjoint_left.mp
          (decodeTree_clade_disjoint_of_children (decodeTree v)
            (Classical.choose_spec hex_pick).1 hc₂_mem hne_w) hw'_cl hi_mem_c₂
      rw [hpick_eq]; simp only [List.tail_cons]
      rw [decodeTree_range_lts_eq v start (secondIdx v.1 i) (by dsimp only [start]; omega)
        hstart_le (occAt_secondIdx (by rw [v.count_eq_two hi1 hin])) hmid_i hsi_lt]
      have hrange_split : List.range' start (secondIdx v.1 i - start + 1) =
          List.range' start (secondIdx v.1 i - start) ++ [secondIdx v.1 i] := by
        rw [List.range'_concat]; congr 2; omega
      rw [hrange_split, List.map_append, List.map_singleton]; congr 2
      rw [List.getElem?_eq_getElem hsi_lt, getElem_secondIdx (by rw [v.count_eq_two hi1 hin])]; rfl
  have htel : ∀ k, 1 ≤ k → k ≤ n →
      1 :: (List.range' 1 k).flatMap (fun i ↦ (decodeTree v).lts i ++ [i]) =
        (List.range' 0 (secondIdx v.1 k + 1)).map (fun r ↦ v.1[r]?.getD 0) := by
    intro k hk1 hkn
    induction k, hk1 using Nat.le_induction with
    | base =>
      have h1_eq := hlts_eq 1 le_rfl hn; simp only [↓reduceIte] at h1_eq
      rw [List.range'_one, List.flatMap_singleton, h1_eq]
      have h0 : v.1[0]?.getD 0 = 1 := by
        rw [List.getElem?_eq_getElem (by rw [v.length_eq]; omega), v.getElem_zero]; rfl
      have hs1_ge1 : 1 ≤ secondIdx v.1 1 := by have := firstIdx_lt_secondIdx v.1 1; omega
      have hrange0 : List.range' 0 (secondIdx v.1 1 + 1) =
          0 :: List.range' 1 (secondIdx v.1 1 - 1 + 1) := by
        have hlen : secondIdx v.1 1 + 1 = (secondIdx v.1 1 - 1 + 1) + 1 := by omega
        rw [hlen, List.range'_succ]
      rw [hrange0, List.map_cons, h0]
    | succ m hm ih =>
      rw [List.range'_concat, Nat.one_mul, Nat.add_comm 1 m,
        List.flatMap_append, List.flatMap_singleton, ← List.cons_append, ih (by omega)]
      have hm1_eq := hlts_eq (m + 1) (by omega) hkn
      rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel] at hm1_eq
      rw [hm1_eq, ← List.map_append]; congr 1
      have hslt := v.secondIdx_pred_lt_secondIdx (i := m + 1) (by omega) hkn
      simp only [Nat.add_sub_cancel] at hslt
      have hlen : secondIdx v.1 (m + 1) + 1 =
          (secondIdx v.1 m + 1) + (secondIdx v.1 (m + 1) - (secondIdx v.1 m + 1) + 1) := by omega
      simp only [hlen, ← List.range'_append, Nat.zero_add, Nat.one_mul]
  dsimp only [PhylogeneticTree.encodeVec_def]; rw [htel n hn le_rfl, v.secondIdx_last]
  have hlen_eq : 2 * n - 1 + 1 = v.1.length := by rw [v.length_eq]; omega
  rw [hlen_eq]; apply List.ext_getElem
  · simp
  · intro r _ hr2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
      List.getElem?_eq_getElem hr2]; rfl

theorem decodeParent_hopMove_eq_of_shift {n : ℕ} (u v : TreeRepresentation n) {j k : ℕ}
    (hval : IsValidHop u.1 j k) (hmove : v.1 = hopMove u.1 j k)
    {z w' : Fin (2 * n)} (hzr : z.val ≠ n) (hw'r : w'.val ≠ n)
    (hidx : decodePosOf v z - 1 = shiftIdx j (hopTargetPos j k) (decodePosOf u w' - 1))
    (hne_j : decodePosOf u w' - 1 ≠ j) :
    decodeParent v z = decodeParent u w' := by
  obtain ⟨hjlt, hj1, hocc_j, hk1, hk_le⟩ := isValidHop_iff.mp hval
  obtain ⟨hx1, hxn⟩ := (u.mem_iff).mp (List.getElem_mem hjlt)
  have hk : k ≤ u.1.length := by
    have hfj := (occAt_eq_one_iff hjlt).mp hocc_j
    have hx2 : 2 ≤ u.1[j]'hjlt := by
      by_contra hlt; have hx1' : u.1[j]'hjlt = 1 := by omega
      have := u.firstIdx_one; rw [← hx1', hfj] at this; omega
    have := u.secondIdx_lt_length' (i := u.1[j]'hjlt - 1) (by omega) (by omega)
    rw [u.length_eq]; omega
  have hqz : decodePosOf v z - 1 < v.1.length := by
    have := one_le_decodePosOf v hzr; have := decodePosOf_lt v z; omega
  have hqw : decodePosOf u w' - 1 < u.1.length := by
    have := one_le_decodePosOf u hw'r; have := decodePosOf_lt u w'; omega
  have hval_eq : v.1[decodePosOf v z - 1]'hqz = u.1[decodePosOf u w' - 1]'hqw := by
    have h1 : v.1[decodePosOf v z - 1]'hqz =
        (hopMove u.1 j k)[shiftIdx j (hopTargetPos j k) (decodePosOf u w' - 1)]'(by
          rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hjlt hk hqw) := by
      simp only [hmove, hidx]
    exact h1.trans (getElem_hopMove_shiftIdx hjlt hk hqw hne_j)
  have hocc_eq : occAt v.1 (decodePosOf v z - 1) = occAt u.1 (decodePosOf u w' - 1) := by
    rw [hidx, hmove]; exact occAt_hopMove_shiftIdx u hval hqw hne_j
  rw [decodeParent_eq_of_ne_root v hzr hqz, decodeParent_eq_of_ne_root u hw'r hqw]
  split_ifs with hv_occ hu_occ
  · ext; dsimp only; omega
  · omega
  · omega
  · ext; dsimp only; omega

theorem hop_is_spr_decodeTree {n : ℕ} {u v : TreeRepresentation n}
    (h : (hopGraph n).Adj u v) :
    IsSPR (decodeTree u) (decodeTree v) := by
  obtain ⟨hne, j, k, hval, hhop_eq⟩ := h
  have hmove : v.1 = hopMove u.1 j k := congrArg Subtype.val hhop_eq.symm
  obtain ⟨hjlt, hj1, hocc_j, hk1, hk_le⟩ := isValidHop_iff.mp hval
  have hn := u.pos_of_nonempty
  have hvlen : v.1.length = u.1.length := by rw [hmove, hopMove_length]
  have hne_list : v.1 ≠ u.1 := fun heq ↦ hne (TreeRepresentation.ext heq.symm)
  have hkj : k ≠ j := fun heq ↦ hne_list (hmove.trans (heq ▸ hopMove_self u.1 j))
  have hkj1 : k ≠ j + 1 := fun heq ↦ hne_list (hmove.trans (heq ▸ hopMove_succ u.1 j))
  let x := u.1[j]'hjlt
  have hx_eq : x = u.1[j]'hjlt := rfl
  have hx_mem := (u.mem_iff).mp (List.getElem_mem hjlt)
  have hfj : firstIdx u.1 x = j := (occAt_eq_one_iff hjlt).mp hocc_j
  have hx2 : 2 ≤ x := by
    by_contra hlt; have hx1 : x = 1 := by omega
    have := u.firstIdx_one; rw [← hx1, hfj] at this; omega
  have hsx1_lt : secondIdx u.1 (x - 1) < u.1.length := by
    rw [u.length_eq]; exact u.secondIdx_lt_length' (by omega) (by omega)
  have hfj_lt_sx1 : j < secondIdx u.1 (x - 1) := by
    rw [← hfj]; exact u.firstIdx_lt_secondIdx_pred hx2 hx_mem.2
  have hk_lt_len : k < u.1.length := by have : k ≤ secondIdx u.1 (x - 1) := hk_le; omega
  have hj1_lt_len : j + 1 < u.1.length := by omega
  have hp2_lt_len : secondIdx u.1 (x - 1) + 1 < u.1.length := by
    rw [u.length_eq]; have := u.secondIdx_pred_lt_secondIdx hx2 hx_mem.2
    have := u.secondIdx_lt_length' (i := x) (by omega) hx_mem.2; omega
  let uNode : Fin (2 * n) := ⟨n + (x - 1), by omega⟩
  let cPruned := decodeVertexAt u (secondIdx u.1 (x - 1) + 1) hp2_lt_len
  let uOther := decodeVertexAt u (j + 1) hj1_lt_len
  let w := decodeVertexAt u k hk_lt_len
  let p := (decodeTree u).parent w
  have hunl : n ≤ uNode.val := by change n ≤ n + (x - 1); omega
  have huroot : uNode ≠ (decodeTree u).root :=
    Fin.ne_of_val_ne (by change n + (x - 1) ≠ n; omega)
  have hcP_ch : cPruned ∈ (decodeTree u).children uNode := by
    rw [PhylogeneticTree.mem_children_iff]
    refine ⟨fun h ↦ decodeVertexAt_ne_root u (by omega) hp2_lt_len (congrArg Fin.val h), ?_⟩
    have hsy1 : 1 ≤ secondIdx u.1 (x - 1) := by have := firstIdx_lt_secondIdx u.1 (x - 1); omega
    have hocc2 := occAt_secondIdx (v := u.1) (x := x - 1)
      (by rw [u.count_eq_two (by omega) (by omega)])
    simp only [decodeTree_parent_eq]
    rw [decodeParent_decodeVertexAt_succ_of_occ_ne_one u hsy1 hp2_lt_len (by omega)]
    ext; dsimp only [uNode]; rw [getElem_secondIdx (by rw [u.count_eq_two (by omega) (by omega)])]
  have hcO_ch : uOther ∈ (decodeTree u).children uNode := by
    rw [PhylogeneticTree.mem_children_iff]
    refine ⟨fun h ↦ decodeVertexAt_ne_root u (by omega) hj1_lt_len (congrArg Fin.val h), ?_⟩
    simp only [decodeTree_parent_eq]
    rw [decodeParent_decodeVertexAt_succ_of_occ_one u hj1 hj1_lt_len hocc_j]
    ext; dsimp only [decodeVertexAt]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hocc_j h)]
  have hnePO : cPruned ≠ uOther := fun heq ↦ by
    have hpos := congrArg (decodePosOf u) heq
    change decodePosOf u (decodeVertexAt u (secondIdx u.1 (x - 1) + 1) hp2_lt_len) =
      decodePosOf u (decodeVertexAt u (j + 1) hj1_lt_len) at hpos
    rw [decodePosOf_decodeVertexAt, decodePosOf_decodeVertexAt] at hpos; omega
  have hw_ne : w.val ≠ n := decodeVertexAt_ne_root u hk1 hk_lt_len
  have hwroot : w ≠ (decodeTree u).root := fun h ↦ hw_ne (congrArg Fin.val h)
  have hwu : w ≠ uNode := fun h ↦ by
    have hpos := congrArg (decodePosOf u) h
    change decodePosOf u (decodeVertexAt u k hk_lt_len) = decodePosOf u ⟨n + (x - 1), _⟩ at hpos
    rw [decodePosOf_decodeVertexAt] at hpos; dsimp only [decodePosOf] at hpos
    rw [ite_eq_right_iff.mpr (by omega)] at hpos
    have hadd : n + (x - 1) - n + 1 = x := by omega
    rw [hadd, hfj] at hpos; exact hkj hpos
  have hanc : ¬ (decodeTree u).IsAncestor cPruned w := fun ha ↦ by
    have hd := (decodeTree u).isAncestor_depth_le ha
    change decodePosOf u (decodeVertexAt u (secondIdx u.1 (x - 1) + 1) hp2_lt_len) ≤
      decodePosOf u (decodeVertexAt u k hk_lt_len) at hd
    rw [decodePosOf_decodeVertexAt, decodePosOf_decodeVertexAt] at hd
    have : k ≤ secondIdx u.1 (x - 1) := hk_le; omega
  have huNode_pos_u : decodePosOf u uNode = j := by
    change decodePosOf u ⟨n + (x - 1), _⟩ = j
    dsimp only [decodePosOf]; rw [ite_eq_right_iff.mpr (by omega)]
    have hadd : n + (x - 1) - n + 1 = x := by omega
    rw [hadd, hfj]
  have hpos_map : ∀ z : Fin (2 * n), z.val ≠ n → z ≠ uNode →
      decodePosOf v z = shiftIdx j (hopTargetPos j k) (decodePosOf u z) := by
    intro z hzr hzu
    have hpzlt : decodePosOf u z < u.1.length := decodePosOf_lt u z
    have hpzne : decodePosOf u z ≠ j := fun heq ↦
      hzu ((eq_decodeVertexAt_of_decodePosOf u hjlt heq).trans
        (eq_decodeVertexAt_of_decodePosOf u hjlt huNode_pos_u).symm)
    have h_eq : decodeVertexAt v (shiftIdx j (hopTargetPos j k) (decodePosOf u z))
        (by rw [hmove, hopMove_length]; exact shiftIdx_hopTargetPos_lt hjlt (by omega) hpzlt) =
        decodeVertexAt u (decodePosOf u z) hpzlt := by
      ext; dsimp only [decodeVertexAt]
      have hget_v : v.1[shiftIdx j (hopTargetPos j k) (decodePosOf u z)]'(by
          rw [hmove, hopMove_length]; exact shiftIdx_hopTargetPos_lt hjlt (by omega) hpzlt) =
          u.1[decodePosOf u z]'hpzlt := by
        have h1 : v.1[shiftIdx j (hopTargetPos j k) (decodePosOf u z)]'(by
            rw [hmove, hopMove_length]; exact shiftIdx_hopTargetPos_lt hjlt (by omega) hpzlt) =
            (hopMove u.1 j k)[shiftIdx j (hopTargetPos j k) (decodePosOf u z)]'(by
              rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hjlt (by omega) hpzlt) := by
          simp only [hmove]
        exact h1.trans (getElem_hopMove_shiftIdx hjlt (by omega) hpzlt hpzne)
      have hocc_v : occAt v.1 (shiftIdx j (hopTargetPos j k) (decodePosOf u z)) =
          occAt u.1 (decodePosOf u z) := by
        rw [hmove]; exact occAt_hopMove_shiftIdx u hval hpzlt hpzne
      simp only [hget_v, hocc_v]
    have hpos := congrArg (decodePosOf v) (h_eq.trans (decodeVertexAt_decodePosOf u z hpzlt))
    rw [decodePosOf_decodeVertexAt] at hpos; exact hpos.symm
  have huNode_pos_v : decodePosOf v uNode = hopTargetPos j k := by
    have htp_lt : hopTargetPos j k < v.1.length := by
      rw [hmove, hopMove_length]
      by_cases hkj' : k ≤ j <;> simp only [hopTargetPos_def, hkj', ↓reduceIte] <;> omega
    have hget_tp : v.1[hopTargetPos j k]'htp_lt = x := by
      have h1 : v.1[hopTargetPos j k]'htp_lt =
          (hopMove u.1 j k)[hopTargetPos j k]'(by rw [hopMove_length, ← hvlen]; exact htp_lt) := by
        simp only [hmove]
      exact h1.trans (getElem_hopMove_pos (v := u.1) hjlt (by omega))
    have hocc_tp : occAt v.1 (hopTargetPos j k) = 1 := by
      have h1 := (firstIdx_hopMove_targetPos u hval).2
      simpa only [← hmove] using h1
    have h_eq : decodeVertexAt v (hopTargetPos j k) htp_lt = uNode := by
      ext; dsimp only [decodeVertexAt, uNode]; simp only [hocc_tp, ↓reduceIte, hget_tp]
    have hpos := congrArg (decodePosOf v) h_eq
    rw [decodePosOf_decodeVertexAt] at hpos; exact hpos.symm
  have hpos_w : decodePosOf u w = k := decodePosOf_decodeVertexAt u k hk_lt_len
  have hw_pos_v : decodePosOf v w = hopTargetPos j k + 1 := by
    rw [hpos_map w hw_ne hwu, hpos_w]
    by_cases hkj' : k ≤ j <;> simp only [hopTargetPos_def, hkj', ↓reduceIte,
        shiftIdx_def] <;> split_ifs <;>
      (have : 1 ≤ k := hk1; omega)
  have huOther_ne_uNode : uOther ≠ uNode := fun heq ↦ by
    have hp := congrArg (decodePosOf u) heq
    change decodePosOf u (decodeVertexAt u (j + 1) hj1_lt_len) = decodePosOf u uNode at hp
    rw [decodePosOf_decodeVertexAt, huNode_pos_u] at hp; omega
  have huOther_pos_v : decodePosOf v uOther = shiftIdx j (hopTargetPos j k) (j + 1) := by
    rw [hpos_map uOther (decodeVertexAt_ne_root u (by omega) hj1_lt_len) huOther_ne_uNode]
    change shiftIdx j (hopTargetPos j k) (decodePosOf u (decodeVertexAt u (j + 1) hj1_lt_len)) = _
    rw [decodePosOf_decodeVertexAt]
  have hcPruned_ne_uNode : cPruned ≠ uNode := fun heq ↦ by
    have hp := congrArg (decodePosOf u) heq
    change decodePosOf u (decodeVertexAt u (secondIdx u.1 (x - 1) + 1) hp2_lt_len) =
      decodePosOf u uNode at hp
    rw [decodePosOf_decodeVertexAt, huNode_pos_u] at hp; omega
  have hcPruned_pos_v : decodePosOf v cPruned = secondIdx u.1 (x - 1) + 1 := by
    rw [hpos_map cPruned (decodeVertexAt_ne_root u (by omega) hp2_lt_len) hcPruned_ne_uNode]
    change shiftIdx j (hopTargetPos j k)
      (decodePosOf u (decodeVertexAt u (secondIdx u.1 (x - 1) + 1) hp2_lt_len)) = _
    rw [decodePosOf_decodeVertexAt]
    have hj_lt : j < secondIdx u.1 (x - 1) := hfj_lt_sx1
    have hk_le' : k ≤ secondIdx u.1 (x - 1) := hk_le
    by_cases hkj' : k ≤ j <;>
      simp only [hopTargetPos_def, hkj', ↓reduceIte, shiftIdx_def] <;> split_ifs <;> omega
  refine ⟨uNode, cPruned, uOther, p, w,
    hunl, huroot, hcP_ch, hcO_ch, hnePO, hwroot, rfl, hwu, hanc, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [decodeTree_parent_eq]
    refine decodeParent_hopMove_eq_of_shift u v hval hmove
      (by change n + (x - 1) ≠ n; omega) hw_ne ?_ (by omega)
    rw [huNode_pos_v, hpos_w]
    by_cases hkj' : k ≤ j <;>
      simp only [hopTargetPos_def, hkj', ↓reduceIte, shiftIdx_def] <;> split_ifs <;> omega
  · simp only [decodeTree_parent_eq]
    rw [decodeParent_eq_of_ne_root v hw_ne (by have := decodePosOf_lt v w; omega)]
    have hidx : decodePosOf v w - 1 = hopTargetPos j k := by
      simp only [hw_pos_v, Nat.add_sub_cancel]
    have hget_pos : v.1[decodePosOf v w - 1]'(by have := decodePosOf_lt v w; omega) = x := by
      have h1 : v.1[decodePosOf v w - 1]'(by have := decodePosOf_lt v w; omega) =
          (hopMove u.1 j k)[hopTargetPos j k]'(by
            rw [hopMove_length]
            by_cases hkj' : k ≤ j <;>
              simp only [hopTargetPos_def, hkj', ↓reduceIte] <;> omega) := by
        simp only [hmove, hidx]
      exact h1.trans (getElem_hopMove_pos (v := u.1) hjlt (by omega))
    have hocc_pos : occAt v.1 (decodePosOf v w - 1) = 1 := by
      have h1 := (firstIdx_hopMove_targetPos u hval).2
      rw [hidx, hmove]; exact h1
    simp only [hocc_pos, ↓reduceDIte]; ext; dsimp only; rw [hget_pos]
  · simp only [decodeTree_parent_eq]
    refine decodeParent_hopMove_eq_of_shift u v hval hmove
      (decodeVertexAt_ne_root u (by omega) hj1_lt_len)
      (by change n + (x - 1) ≠ n; omega) ?_ (by omega)
    rw [huOther_pos_v, huNode_pos_u]
    by_cases hkj' : k ≤ j <;>
      simp only [hopTargetPos_def, hkj', ↓reduceIte, shiftIdx_def] <;> split_ifs <;> omega
  · have hcP_ne : cPruned.val ≠ n := decodeVertexAt_ne_root u (by omega) hp2_lt_len
    simp only [decodeTree_parent_eq]
    rw [decodeParent_eq_of_ne_root v hcP_ne (by have := decodePosOf_lt v cPruned; omega)]
    have hsh : shiftIdx j (hopTargetPos j k) (secondIdx u.1 (x - 1)) =
        secondIdx u.1 (x - 1) := by
      have hj_lt : j < secondIdx u.1 (x - 1) := hfj_lt_sx1
      have hk_le' : k ≤ secondIdx u.1 (x - 1) := hk_le
      by_cases hkj' : k ≤ j <;>
        simp only [hopTargetPos_def, hkj', ↓reduceIte, shiftIdx_def] <;> split_ifs <;> omega
    have hidx : decodePosOf v cPruned - 1 =
        shiftIdx j (hopTargetPos j k) (secondIdx u.1 (x - 1)) := by
      rw [hcPruned_pos_v, hsh, Nat.add_sub_cancel]
    have hget_s : v.1[decodePosOf v cPruned - 1]'(by have := decodePosOf_lt v cPruned; omega) =
        x - 1 := by
      have h1 : v.1[decodePosOf v cPruned - 1]'(by have := decodePosOf_lt v cPruned; omega) =
          (hopMove u.1 j k)[shiftIdx j (hopTargetPos j k) (secondIdx u.1 (x - 1))]'(by
            rw [hopMove_length]; exact shiftIdx_hopTargetPos_lt hjlt (by omega) hsx1_lt) := by
        simp only [hmove, hidx]
      rw [h1, getElem_hopMove_shiftIdx hjlt (by omega) hsx1_lt (by omega)]
      exact getElem_secondIdx (by rw [u.count_eq_two (by omega) (by omega)])
    have hocc_s : occAt v.1 (decodePosOf v cPruned - 1) ≠ 1 := by
      rw [hidx, hmove, occAt_hopMove_shiftIdx u hval hsx1_lt (by omega),
        occAt_secondIdx (by rw [u.count_eq_two (by omega) (by omega)])]
      decide
    simp only [hocc_s, ↓reduceDIte]; ext; dsimp only; rw [hget_s]
  · intro z hzu hzw hzO hzP
    by_cases hzr : z.val = n
    · have hz_eq : z = ⟨n, by have := v.pos_of_nonempty; omega⟩ := Fin.ext hzr
      rw [hz_eq]; exact (decodeTree v).parent_root.trans (decodeTree u).parent_root.symm
    · have hne_j : decodePosOf u z ≠ j := fun heq ↦
        hzu ((eq_decodeVertexAt_of_decodePosOf u hjlt heq).trans
          (eq_decodeVertexAt_of_decodePosOf u hjlt huNode_pos_u).symm)
      have hne_k : decodePosOf u z ≠ k := fun heq ↦
        hzw (eq_decodeVertexAt_of_decodePosOf u hk_lt_len heq)
      have hne_j1 : decodePosOf u z ≠ j + 1 := fun heq ↦
        hzO (eq_decodeVertexAt_of_decodePosOf u hj1_lt_len heq)
      have hne_p2 : decodePosOf u z ≠ secondIdx u.1 (x - 1) + 1 :=
        fun heq ↦ hzP (eq_decodeVertexAt_of_decodePosOf u hp2_lt_len heq)
      have hqu1 : 1 ≤ decodePosOf u z := one_le_decodePosOf u hzr
      have hqu_lt : decodePosOf u z < u.1.length := decodePosOf_lt u z
      have hsh : shiftIdx j (hopTargetPos j k) (decodePosOf u z) - 1 =
          shiftIdx j (hopTargetPos j k) (decodePosOf u z - 1) := by
        dsimp only [shiftIdx_def, hopTargetPos_def]; split_ifs <;> omega
      simp only [decodeTree_parent_eq]
      refine decodeParent_hopMove_eq_of_shift u v hval hmove hzr hzr ?_ (by omega)
      rw [hpos_map z hzr hzu, hsh]

/-- **Proposition 1.(1)** (`\label{prop:HOP_properties}`, `results.tex` lines 196 & 203–207):
every HOP adjacency `u ~ v` in `hopGraph n` corresponds to an SPR rearrangement between trees
`T₁, T₂` encoding `u` and `v`. -/
theorem hop_is_spr {n : ℕ} {u v : TreeRepresentation n} (h : (hopGraph n).Adj u v) :
    ∃ T₁ T₂ : PhylogeneticTree n,
      T₁.encodeVec = u.1 ∧ T₂.encodeVec = v.1 ∧ IsSPR T₁ T₂ :=
  ⟨decodeTree u, decodeTree v, encodeVec_decodeTree u, encodeVec_decodeTree v,
    hop_is_spr_decodeTree h⟩

theorem isTreeRepresentation_iff_range (n : ℕ) (v : List ℕ) :
    IsTreeRepresentation n v ↔
      v.length = 2 * n ∧
      (∀ i ∈ List.range' 1 n, v.count i = 2) ∧
      v[0]? = some 1 ∧
      (∀ i ∈ List.range' 2 (n - 1), firstIdx v i < secondIdx v (i - 1)) ∧
      (∀ i ∈ List.range' 2 (n - 1), secondIdx v (i - 1) < secondIdx v i) := by
  simp only [isTreeRepresentation_def, List.mem_range'_1]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun i hi ↦ h2 i hi.1 (by omega), h3,
      fun i hi ↦ h4 i hi.1 (by omega), fun i hi ↦ h5 i hi.1 (by omega)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun i hi1 hin ↦ h2 i ⟨hi1, by omega⟩, h3,
      fun i hi2 hin ↦ h4 i ⟨hi2, by omega⟩, fun i hi2 hin ↦ h5 i ⟨hi2, by omega⟩⟩

/-- Concrete `Figure 2` (`\label{fig:HOP}`, `results.tex` lines 186–191) initial vector
`1321254345` on `n = 5` taxa. -/
def fig2BeforeVec : List ℕ := [1, 3, 2, 1, 2, 5, 4, 3, 4, 5]

/-- Concrete `Figure 2` (`\label{fig:HOP}`, `results.tex` lines 186–191) target vector
`1213254345` obtained by moving `3` (0-based index `1`) immediately before the second occurrence
of `2` (0-based index `4`). -/
def fig2AfterVec : List ℕ := [1, 2, 1, 3, 2, 5, 4, 3, 4, 5]

theorem fig2_isTreeRep_before : IsTreeRepresentation 5 fig2BeforeVec :=
  (isTreeRepresentation_iff_range 5 fig2BeforeVec).mpr (by decide)

theorem fig2_isTreeRep_after : IsTreeRepresentation 5 fig2AfterVec :=
  (isTreeRepresentation_iff_range 5 fig2AfterVec).mpr (by decide)

theorem fig2_hop_eq :
    IsValidHop fig2BeforeVec 1 4 ∧ hopMove fig2BeforeVec 1 4 = fig2AfterVec := by
  rw [isValidHop_iff]; decide

theorem fig2_hopAdj :
    (hopGraph 5).Adj ⟨fig2BeforeVec, fig2_isTreeRep_before⟩
      ⟨fig2AfterVec, fig2_isTreeRep_after⟩ := by
  refine ⟨fun h ↦ by injection h with h'; contradiction, 1, 4, fig2_hop_eq.1, ?_⟩
  ext1; exact fig2_hop_eq.2

theorem fig2_isSPR :
    IsSPR (decodeTree ⟨fig2BeforeVec, fig2_isTreeRep_before⟩)
      (decodeTree ⟨fig2AfterVec, fig2_isTreeRep_after⟩) :=
  hop_is_spr_decodeTree fig2_hopAdj

end HopIsSPR

end Papers.arxiv_2405_07110
