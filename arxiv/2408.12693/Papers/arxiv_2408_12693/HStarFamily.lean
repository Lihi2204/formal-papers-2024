module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12693.HStar

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Infinite Family `ℋ` of `H^*`-Glued Graphs

Formalization of the iterative `K₄`-pair gluing construction defining the infinite family `ℋ` in
Section 5 of Rachel Galindo and Jessica McDonald, *"On graphs with chromatic number and maximum
degree both equal to nine"* (`arXiv:2408.12693`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `HStarGluing`, `HStarGluing.linear`: tree-gluing schemes attaching `n + 1` copies of `H^*` along
  pairwise disjoint free `K₄`-matching ports (`Fin 4`), inhabited for every `n : ℕ`.
- `HStarGluing.freePorts`, `HStarGluing.mem_freePorts_iff`, `HStarGluing.card_freePorts`,
  `HStarGluing.card_freePorts_one`: unused port finset and exact free-port count `2 * n + 4`
  (`6` when `n = 1`).
- `portVertex`, `portOfVertex?`, `portMatchIndex`, `gluedPortMap`: vertex-to-port coordinates and
  the unique involutive partner-port lookup on `HStarGluing`.
- `GluedH`, `InInfiniteFamilyH`: the glued graph on `Fin (n + 1) × Fin 97` and isomorphism
  membership in `ℋ`.
- `GluedH.degree_eq`, `GluedH.maxDegree_eq`, `GluedH.card_edgeFinset`, `GluedH.averageDegree_eq`,
  `GluedH.averageDegree_gt`, `GluedH.chromaticNumber_eq`, `GluedH.not_isVertexCritical`,
  `GluedH.chromaticNumber_induce_compl_cut_of_pos`, `GluedH.not_connected_compl_cut`: degree
  preservation, `Δ = 9`, `429 * (n + 1)` edges, average degree `858 / 97 > 8.75`, `χ = 9`,
  non-vertex-criticality, and cut-vertex disconnection / retention of `χ = 9` when `0 < n`.
- `hstar_not_connected_compl_eight`, `hstar_compl_eight_components`: disconnection of `H^* - 8`
  into two pieces (`< 8` and `≥ 9`), each containing `K₈` and having chromatic number `8`.
- `InInfiniteFamilyH.not_iso_hstar_iff_card_gt`,
  `InInfiniteFamilyH.exists_cutVertex_compl_chromaticNumber_eq_nine`: characterization of
  multi-copy members of `ℋ` by `97 < |V|` and existence of a cut vertex whose deletion keeps
  `χ = 9`.
- `gluedH_adj_same_block_iff`, `gluedH_adj_diff_block_iff`, `gluedH_adj_same_block_of_adj`,
  `gluedH_adj_same_block_of_lt33`, `gluedH_cross_nbr_unique`, `gluedH_blockParity_ne_of_adj`:
  cross-module adjacency, uniqueness, and bipartite parity API for `GluedH`.

## Source correspondence

Corresponds to `main.tex`, Section 5 (lines 730–762), including
the free-port count `2 * n + 4` (`6` for `n = 1`), the cut-vertex decomposition of `H^* - 8`, and
the cut-vertex retention of `χ = 9` for multi-copy members (`97 < |V|`) of `ℋ`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2408_12693

public section

open scoped Finset

/-! ### 1. Tree-Gluing Schemes `HStarGluing` and Port Coordinates -/

section GluingScheme

/-- Iterative gluing scheme for joining `n + 1` copies of `HStar` (`0..n`), where each step
`k : Fin n` attaches block `k.val + 1` at its port `childPort k` to a free port `parentPort k`
of an earlier block `parent k : Fin (k.val + 1)`. -/
@[ext]
structure HStarGluing (n : ℕ) where
  /-- Earlier block index `< k + 1` to which block `k + 1` attaches. -/
  parent : (k : Fin n) → Fin (k.val + 1)
  /-- Port `0..3` on `parent k` used by attachment `k`. -/
  parentPort : Fin n → Fin 4
  /-- Port `0..3` on the newly attached block `k + 1` used by attachment `k`. -/
  childPort : Fin n → Fin 4
  /-- Distinct attachment steps cannot reuse the same parent port on the same block. -/
  free_parent : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ →
    (parent k₁).val = (parent k₂).val → parentPort k₁ ≠ parentPort k₂
  /-- A parent port on block `k₂ + 1` cannot reuse the port `childPort k₂` used to attach `k₂`.
  -/
  free_child : ∀ k₁ k₂ : Fin n,
    (parent k₁).val = k₂.val + 1 → parentPort k₁ ≠ childPort k₂

/-- Linear chain gluing of `n + 1` copies of `HStar`, attaching block `k + 1` (port `1`) to
block `k` (port `0`) at every step `k : Fin n`. -/
def HStarGluing.linear (n : ℕ) : HStarGluing n where
  parent k := ⟨k.val, Nat.lt_succ_self k.val⟩
  parentPort _ := 0
  childPort _ := 1
  free_parent k₁ k₂ hne hpar := by
    exfalso
    exact hne (Fin.ext (by simpa using hpar))
  free_child _ _ _ := by decide

instance instNonemptyHStarGluing (n : ℕ) : Nonempty (HStarGluing n) :=
  ⟨HStarGluing.linear n⟩

private lemma hstarPortOffset_val (i : Fin 4) : hstarPortOffset i = 33 + 16 * i.val := rfl

/-- The `m`-th vertex (`m : Fin 8`) in port `i : Fin 4` of `HStar`. -/
@[expose] def portVertex (i : Fin 4) (m : Fin 8) : Fin 97 :=
  ⟨33 + 16 * i.val + m.val, by have := i.isLt; have := m.isLt; omega⟩

/-- Value formula for `portVertex i m`. -/
@[simp] theorem portVertex_val (i : Fin 4) (m : Fin 8) :
    (portVertex i m).val = 33 + 16 * i.val + m.val := rfl

/-- Injectivity of `portVertex i` on `Fin 8`. -/
theorem portVertex_injective (i : Fin 4) : Function.Injective (portVertex i) := by
  intro m₁ m₂ h
  have hv := congrArg Fin.val h
  simp only [portVertex_val] at hv
  exact Fin.ext (by omega)

/-- Injectivity of `(i, m) ↦ portVertex i m` on `Fin 4 × Fin 8`. -/
theorem portVertex_prod_injective {i₁ i₂ : Fin 4} {m₁ m₂ : Fin 8}
    (h : portVertex i₁ m₁ = portVertex i₂ m₂) : i₁ = i₂ ∧ m₁ = m₂ := by
  have hv := congrArg Fin.val h
  simp only [portVertex_val] at hv
  have hm1 := m₁.isLt
  have hm2 := m₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Involution `m ↦ (m + 4) % 8` pairing the two `K₄`s across the four matching edges of a port.
-/
@[expose] def portMatchIndex (m : Fin 8) : Fin 8 :=
  ⟨(m.val + 4) % 8, Nat.mod_lt _ (by decide)⟩

/-- Value formula for `portMatchIndex m`. -/
@[simp] theorem portMatchIndex_val (m : Fin 8) :
    (portMatchIndex m).val = (m.val + 4) % 8 := rfl

/-- `portMatchIndex` is an involution on `Fin 8`. -/
@[simp] theorem portMatchIndex_involutive : Function.Involutive portMatchIndex := by
  intro m
  have hm := m.isLt
  exact Fin.ext (by simp only [portMatchIndex_val]; omega)

/-- `portMatchIndex m` is always distinct from `m`. -/
theorem portMatchIndex_ne (m : Fin 8) : portMatchIndex m ≠ m := by
  intro h
  have hv := congrArg Fin.val h
  have hm := m.isLt
  simp only [portMatchIndex_val] at hv
  omega

/-- Each vertex `portVertex i m` is adjacent in `HStar` to `portVertex i (portMatchIndex m)`. -/
theorem hstar_adj_portVertex_match (i : Fin 4) (m : Fin 8) :
    HStar.Adj (portVertex i m) (portVertex i (portMatchIndex m)) := by
  have hlt := i.isLt
  have hm := m.isLt
  by_cases hm4 : m.val < 4
  · have h1 : portVertex i m = ⟨hstarPortOffset i + m.val, by
        rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [portVertex_val, hstarPortOffset_val]
    have h2 : portVertex i (portMatchIndex m) = ⟨hstarPortOffset i + m.val + 4, by
        rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [portVertex_val, portMatchIndex_val, hstarPortOffset_val]
      omega
    rw [h1, h2]
    exact hstar_adj_port_match i ⟨m.val, hm4⟩
  · have h1 : portVertex i (portMatchIndex m) = ⟨hstarPortOffset i + (m.val - 4), by
        rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [portVertex_val, portMatchIndex_val, hstarPortOffset_val]
      omega
    have h2 : portVertex i m = ⟨hstarPortOffset i + (m.val - 4) + 4, by
        rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [portVertex_val, hstarPortOffset_val]
      omega
    rw [HStar.adj_comm, h1, h2]
    exact hstar_adj_port_match i ⟨m.val - 4, by omega⟩

/-- Recover the port `(i, m)` of a vertex `u : Fin 97` if `u` lies in one of the four `K₄`-pairs
`33 + 16*i + m` (`m < 8`). -/
def portOfVertex? (u : Fin 97) : Option (Fin 4 × Fin 8) :=
  if h : 33 ≤ u.val ∧ (u.val - 33) % 16 < 8 then
    some (⟨(u.val - 33) / 16, by have := u.isLt; omega⟩, ⟨(u.val - 33) % 16, h.2⟩)
  else none

/-- Exact characterization of `portOfVertex? u = some (i, m)`. -/
theorem portOfVertex?_eq_some_iff {u : Fin 97} {i : Fin 4} {m : Fin 8} :
    portOfVertex? u = some (i, m) ↔ u = portVertex i m := by
  constructor
  · intro h
    dsimp [portOfVertex?] at h
    split_ifs at h with hu
    cases h
    have hult := u.isLt
    exact Fin.ext (by simp only [portVertex_val]; omega)
  · rintro rfl
    have hi := i.isLt
    have hm := m.isLt
    have h33 : 33 ≤ (portVertex i m).val := by simp; omega
    have hmod : ((portVertex i m).val - 33) % 16 < 8 := by simp; omega
    dsimp only [portOfVertex?]
    split_ifs with hc
    · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, portVertex_val]
      exact ⟨by omega, by omega⟩
    · exact absurd ⟨h33, hmod⟩ hc

/-- `portOfVertex?` evaluated at `portVertex i m`. -/
@[simp] theorem portOfVertex?_portVertex (i : Fin 4) (m : Fin 8) :
    portOfVertex? (portVertex i m) = some (i, m) :=
  portOfVertex?_eq_some_iff.mpr rfl

/-- Any vertex `< 33` has `portOfVertex? u = none`. -/
theorem portOfVertex?_eq_none_of_lt33 {u : Fin 97} (hu : u.val < 33) :
    portOfVertex? u = none := by
  dsimp [portOfVertex?]
  split_ifs with h
  · omega
  · rfl

private def stepPartner? {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1)) (i : Fin 4)
    (k : Fin n) : Option (Fin (n + 1) × Fin 4) :=
  if b.val = (cfg.parent k).val ∧ i = cfg.parentPort k then
    some (⟨k.val + 1, by omega⟩, cfg.childPort k)
  else if b.val = k.val + 1 ∧ i = cfg.childPort k then
    some (⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩, cfg.parentPort k)
  else none

/-- Partner `(b', i')` glued to port `(b, i)` under `cfg`, if `(b, i)` is used for attachment. -/
def gluedPortMap {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1)) (i : Fin 4) :
    Option (Fin (n + 1) × Fin 4) :=
  (List.finRange n).findSome? (stepPartner? cfg b i)

private lemma stepPartner?_isSome_cases {n : ℕ} (cfg : HStarGluing n) {b : Fin (n + 1)}
    {i : Fin 4} {k : Fin n} (h : (stepPartner? cfg b i k).isSome) :
    (b.val = (cfg.parent k).val ∧ i = cfg.parentPort k) ∨
      (b.val = k.val + 1 ∧ i = cfg.childPort k) := by
  dsimp [stepPartner?] at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at h

private lemma stepPartner?_unique {n : ℕ} (cfg : HStarGluing n) {b : Fin (n + 1)} {i : Fin 4}
    {k₁ k₂ : Fin n} (h₁ : (stepPartner? cfg b i k₁).isSome)
    (h₂ : (stepPartner? cfg b i k₂).isSome) : k₁ = k₂ := by
  rcases stepPartner?_isSome_cases cfg h₁ with ⟨hb1, hi1⟩ | ⟨hb1, hi1⟩ <;>
    rcases stepPartner?_isSome_cases cfg h₂ with ⟨hb2, hi2⟩ | ⟨hb2, hi2⟩
  · by_contra hne
    exact cfg.free_parent k₁ k₂ hne (hb1.symm.trans hb2) (hi1.symm.trans hi2)
  · exact absurd (hi1.symm.trans hi2) (cfg.free_child k₁ k₂ (hb1.symm.trans hb2))
  · exact absurd (hi2.symm.trans hi1) (cfg.free_child k₂ k₁ (hb2.symm.trans hb1))
  · exact Fin.ext (by omega)

private lemma stepPartner?_symm {n : ℕ} (cfg : HStarGluing n) {b b' : Fin (n + 1)}
    {i i' : Fin 4} {k : Fin n} :
    stepPartner? cfg b i k = some (b', i') ↔ stepPartner? cfg b' i' k = some (b, i) := by
  have hk_lt := (cfg.parent k).isLt
  have aux : ∀ a a' : Fin (n + 1), ∀ c c' : Fin 4,
      stepPartner? cfg a c k = some (a', c') → stepPartner? cfg a' c' k = some (a, c) := by
    intro a a' c c' h
    dsimp [stepPartner?] at h ⊢
    split_ifs at h with h1 h2
    · cases h
      have hne : ¬ (k.val + 1 = (cfg.parent k).val ∧ cfg.childPort k = cfg.parentPort k) := by
        rintro ⟨heq, _⟩; omega
      have ha_eq : ⟨(cfg.parent k).val, by omega⟩ = a := Fin.ext h1.1.symm
      simp [hne, ha_eq, h1.2]
    · cases h
      have ha_eq : ⟨k.val + 1, by omega⟩ = a := Fin.ext h2.1.symm
      simp [ha_eq, h2.2]
  exact ⟨aux b b' i i', aux b' b i' i⟩

private lemma gluedPortMap_eq_some_iff_step {n : ℕ} (cfg : HStarGluing n)
    {b b' : Fin (n + 1)} {i i' : Fin 4} :
    gluedPortMap cfg b i = some (b', i') ↔ ∃ k : Fin n, stepPartner? cfg b i k = some (b', i') := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    cases hmap : gluedPortMap cfg b i with
    | none =>
      rw [gluedPortMap, List.findSome?_eq_none_iff] at hmap
      have hnone := hmap k (List.mem_finRange k)
      rw [hk] at hnone
      cases hnone
    | some p =>
      obtain ⟨k', _, hk'⟩ := List.exists_of_findSome?_eq_some hmap
      have heq := stepPartner?_unique cfg (by rw [hk]; simp) (by rw [hk']; simp)
      subst heq
      rw [hk] at hk'
      cases hk'
      rfl

/-- Symmetry of `gluedPortMap`: `b` port `i` glues to `(b', i')` iff `b'` port `i'` glues to
`(b, i)`. -/
theorem gluedPortMap_symm {n : ℕ} (cfg : HStarGluing n) {b b' : Fin (n + 1)} {i i' : Fin 4} :
    gluedPortMap cfg b i = some (b', i') ↔ gluedPortMap cfg b' i' = some (b, i) := by
  simp only [gluedPortMap_eq_some_iff_step cfg, stepPartner?_symm cfg]

/-- Any glued partner port lies in a strictly distinct copy `b' ≠ b`. -/
theorem gluedPortMap_ne_self {n : ℕ} (cfg : HStarGluing n) {b b' : Fin (n + 1)} {i i' : Fin 4}
    (h : gluedPortMap cfg b i = some (b', i')) : b ≠ b' := by
  obtain ⟨k, hk⟩ := (gluedPortMap_eq_some_iff_step cfg).mp h
  have hk_lt := (cfg.parent k).isLt
  dsimp [stepPartner?] at hk
  split_ifs at hk with h1 h2
  · cases hk; intro heq; have := congrArg Fin.val heq; simp only at this; omega
  · cases hk; intro heq; have := congrArg Fin.val heq; simp only at this; omega

/-- If `gluedPortMap cfg b i = some (b', i')`, then `(b, i)` witnesses attachment step `k`
linking `(cfg.parent k, cfg.parentPort k)` and `(⟨k.val + 1, _⟩, cfg.childPort k)`. -/
theorem gluedPortMap_eq_some_iff {n : ℕ} (cfg : HStarGluing n) {b b' : Fin (n + 1)}
    {i i' : Fin 4} :
    gluedPortMap cfg b i = some (b', i') ↔
      ∃ k : Fin n,
        (b.val = (cfg.parent k).val ∧ i = cfg.parentPort k ∧
          b' = ⟨k.val + 1, by omega⟩ ∧ i' = cfg.childPort k) ∨
        (b.val = k.val + 1 ∧ i = cfg.childPort k ∧
          b' = ⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩ ∧
          i' = cfg.parentPort k) := by
  rw [gluedPortMap_eq_some_iff_step]
  constructor
  · rintro ⟨k, hk⟩
    dsimp [stepPartner?] at hk
    split_ifs at hk with h1 h2
    · cases hk; exact ⟨k, Or.inl ⟨h1.1, h1.2, rfl, rfl⟩⟩
    · cases hk; exact ⟨k, Or.inr ⟨h2.1, h2.2, rfl, rfl⟩⟩
  · rintro ⟨k, ⟨hb, hi, hb', hi'⟩ | ⟨hb, hi, hb', hi'⟩⟩
    · refine ⟨k, ?_⟩
      dsimp [stepPartner?]
      simp [hb, hi, hb', hi']
    · refine ⟨k, ?_⟩
      dsimp [stepPartner?]
      simp [hb, hi, hb', hi']

/-- Finset of unused ports `(b, i)` in `HStarGluing n` that are not glued to any partner. -/
def HStarGluing.freePorts {n : ℕ} (cfg : HStarGluing n) : Finset (Fin (n + 1) × Fin 4) :=
  Finset.univ.filter fun p ↦ gluedPortMap cfg p.1 p.2 = none

/-- Membership characterization for `HStarGluing.freePorts`. -/
@[simp]
theorem HStarGluing.mem_freePorts_iff {n : ℕ} (cfg : HStarGluing n)
    {b : Fin (n + 1)} {i : Fin 4} :
    (b, i) ∈ cfg.freePorts ↔ gluedPortMap cfg b i = none := by
  change (b, i) ∈ Finset.univ.filter (fun p ↦ gluedPortMap cfg p.1 p.2 = none) ↔ _
  simp

/-- Any gluing scheme on `n + 1` copies of `HStar` leaves exactly `2 * n + 4` free ports. -/
theorem HStarGluing.card_freePorts {n : ℕ} (cfg : HStarGluing n) :
    #cfg.freePorts = 2 * n + 4 := by
  let usedLeft (k : Fin n) : Fin (n + 1) × Fin 4 :=
    (⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩, cfg.parentPort k)
  let usedRight (k : Fin n) : Fin (n + 1) × Fin 4 :=
    (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, cfg.childPort k)
  have hLeft_inj : Function.Injective usedLeft := by
    intro k₁ k₂ h
    by_contra hne
    have hp := Prod.ext_iff.mp h
    have hpar : (cfg.parent k₁).val = (cfg.parent k₂).val := congrArg Fin.val hp.1
    exact cfg.free_parent k₁ k₂ hne hpar hp.2
  have hRight_inj : Function.Injective usedRight := by
    intro k₁ k₂ h
    have hval := congrArg (fun p : Fin (n + 1) × Fin 4 ↦ p.1.val) h
    simp only [usedRight] at hval
    exact Fin.ext (by omega)
  have hdisj : Disjoint (Finset.univ.image usedLeft) (Finset.univ.image usedRight) := by
    rw [Finset.disjoint_left]
    rintro p hpL hpR
    rcases Finset.mem_image.mp hpL with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hpR with ⟨k₂, _, heq⟩
    have hp := Prod.ext_iff.mp heq
    have hpar : (cfg.parent k₁).val = k₂.val + 1 := congrArg Fin.val hp.1.symm
    exact cfg.free_child k₁ k₂ hpar hp.2.symm
  have hsdiff :
      Finset.univ \ cfg.freePorts =
        Finset.univ.image usedLeft ∪ Finset.univ.image usedRight := by
    ext ⟨b, i⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, HStarGluing.mem_freePorts_iff,
      Finset.mem_union, Finset.mem_image, Option.ne_none_iff_exists']
    constructor
    · rintro ⟨⟨b', i'⟩, hmap⟩
      obtain ⟨k, ⟨hb, hi, _, _⟩ | ⟨hb, hi, _, _⟩⟩ := (gluedPortMap_eq_some_iff cfg).mp hmap
      · left
        exact ⟨k, Prod.ext (Fin.ext hb.symm) hi.symm⟩
      · right
        exact ⟨k, Prod.ext (Fin.ext hb.symm) hi.symm⟩
    · rintro (⟨k, heq⟩ | ⟨k, heq⟩)
      · have hp := Prod.ext_iff.mp heq
        have hb : b.val = (cfg.parent k).val := congrArg Fin.val hp.1.symm
        have hi : i = cfg.parentPort k := hp.2.symm
        exact ⟨(⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, cfg.childPort k),
          (gluedPortMap_eq_some_iff cfg).mpr ⟨k, Or.inl ⟨hb, hi, rfl, rfl⟩⟩⟩
      · have hp := Prod.ext_iff.mp heq
        have hb : b.val = k.val + 1 := congrArg Fin.val hp.1.symm
        have hi : i = cfg.childPort k := hp.2.symm
        exact ⟨(⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩, cfg.parentPort k),
          (gluedPortMap_eq_some_iff cfg).mpr ⟨k, Or.inr ⟨hb, hi, rfl, rfl⟩⟩⟩
  have hcard_sdiff : #(Finset.univ \ cfg.freePorts) = 2 * n := by
    rw [hsdiff, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hLeft_inj,
      Finset.card_image_of_injective _ hRight_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hcard_all : #(Finset.univ : Finset (Fin (n + 1) × Fin 4)) = 4 * (n + 1) := by
    simp [Fintype.card_prod, Nat.mul_comm]
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cfg.freePorts)
  omega

/-- Any `1`-step gluing (`n = 1`, two copies of `HStar`) leaves `6` free ports. -/
theorem HStarGluing.card_freePorts_one (cfg : HStarGluing 1) : #cfg.freePorts = 6 := by
  rw [cfg.card_freePorts]

end GluingScheme

/-! ### 2. The Graph `GluedH cfg`, Neighbor Finsets, Degrees, and Average Degree -/

section GluedGraph

/-- Boolean adjacency predicate for `GluedH cfg`. -/
def gluedAdjBool {n : ℕ} (cfg : HStarGluing n)
    (x y : Fin (n + 1) × Fin 97) : Bool :=
  if x.1 == y.1 then
    decide (HStar.Adj x.2 y.2) &&
      !(match portOfVertex? x.2, portOfVertex? y.2 with
        | some (i₁, m₁), some (i₂, m₂) =>
            (i₁ == i₂) && (m₂ == portMatchIndex m₁) && (gluedPortMap cfg x.1 i₁).isSome
        | _, _ => false)
  else
    match portOfVertex? x.2, portOfVertex? y.2 with
    | some (i₁, m₁), some (i₂, m₂) =>
        (m₁ == m₂) && (gluedPortMap cfg x.1 i₁ == some (y.1, i₂))
    | _, _ => false

private lemma gluedAdjBool_symm {n : ℕ} (cfg : HStarGluing n)
    (x y : Fin (n + 1) × Fin 97) : gluedAdjBool cfg x y = gluedAdjBool cfg y x := by
  rcases x with ⟨bx, ux⟩
  rcases y with ⟨by_, uy⟩
  by_cases hxy : bx = by_
  · subst hxy
    simp only [gluedAdjBool, beq_self_eq_true, ↓reduceIte, HStar.adj_comm]
    congr 2
    rcases hx : portOfVertex? ux with _ | ⟨i₁, m₁⟩ <;>
      rcases hy : portOfVertex? uy with _ | ⟨i₂, m₂⟩
    all_goals try rfl
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [beq_self_eq_true, Bool.true_and]
      congr 1
      refine Bool.eq_iff_iff.mpr ?_
      simp only [beq_iff_eq]
      exact ⟨fun h ↦ by rw [h, portMatchIndex_involutive],
        fun h ↦ by rw [h, portMatchIndex_involutive]⟩
    · simp only [beq_false_of_ne hi, beq_false_of_ne (Ne.symm hi), Bool.false_and]
  · have hyx : by_ ≠ bx := Ne.symm hxy
    simp only [gluedAdjBool, beq_false_of_ne hxy, beq_false_of_ne hyx, Bool.false_eq_true,
      ↓reduceIte]
    rcases hx : portOfVertex? ux with _ | ⟨i₁, m₁⟩ <;>
      rcases hy : portOfVertex? uy with _ | ⟨i₂, m₂⟩
    all_goals try rfl
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, (gluedPortMap_symm cfg).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.symm, (gluedPortMap_symm cfg).mp h2⟩⟩

/-- The graph `GluedH cfg` obtained by gluing `n + 1` copies of `HStar` according to `cfg`. -/
def GluedH {n : ℕ} (cfg : HStarGluing n) : SimpleGraph (Fin (n + 1) × Fin 97) where
  Adj x y := gluedAdjBool cfg x y = true
  symm := ⟨fun x y h ↦ by rw [gluedAdjBool_symm]; exact h⟩
  loopless := ⟨fun x h ↦ by simp [gluedAdjBool] at h⟩

/-- Decidable adjacency instance for `GluedH cfg`. -/
instance instDecidableRelGluedH {n : ℕ} (cfg : HStarGluing n) :
    DecidableRel (GluedH cfg).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (gluedAdjBool cfg x y = true))

/-- Exact intra-block adjacency characterization in `GluedH cfg`. -/
theorem gluedH_adj_same_block_iff {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1))
    (u v : Fin 97) :
    (GluedH cfg).Adj (b, u) (b, v) ↔
      HStar.Adj u v ∧
        ¬ (∃ i m, u = portVertex i m ∧ v = portVertex i (portMatchIndex m) ∧
          (gluedPortMap cfg b i).isSome) := by
  change gluedAdjBool cfg (b, u) (b, v) = true ↔ _
  simp only [gluedAdjBool, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', and_congr_right_iff]
  intro _
  rw [← Bool.not_eq_true, not_iff_not]
  constructor
  · intro h
    rcases hu : portOfVertex? u with _ | ⟨i₁, m₁⟩ <;>
      rcases hv : portOfVertex? v with _ | ⟨i₂, m₂⟩
    · simp only [hu, hv] at h; cases h
    · simp only [hu, hv] at h; cases h
    · simp only [hu, hv] at h; cases h
    · simp only [hu, hv, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨i₁, m₁, portOfVertex?_eq_some_iff.mp hu,
        h.1.2 ▸ h.1.1 ▸ portOfVertex?_eq_some_iff.mp hv, h.2⟩
  · rintro ⟨i, m, rfl, rfl, hsome⟩
    simp [hsome]

/-- Exact cross-block adjacency characterization in `GluedH cfg`. -/
theorem gluedH_adj_diff_block_iff {n : ℕ} (cfg : HStarGluing n) {b₁ b₂ : Fin (n + 1)}
    (hne : b₁ ≠ b₂) (u v : Fin 97) :
    (GluedH cfg).Adj (b₁, u) (b₂, v) ↔
      ∃ i₁ i₂ m, u = portVertex i₁ m ∧ v = portVertex i₂ m ∧
        gluedPortMap cfg b₁ i₁ = some (b₂, i₂) := by
  change gluedAdjBool cfg (b₁, u) (b₂, v) = true ↔ _
  simp only [gluedAdjBool, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    rcases hu : portOfVertex? u with _ | ⟨i₁, m₁⟩ <;>
      rcases hv : portOfVertex? v with _ | ⟨i₂, m₂⟩
    · simp only [hu, hv] at h; cases h
    · simp only [hu, hv] at h; cases h
    · simp only [hu, hv] at h; cases h
    · simp only [hu, hv, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨i₁, i₂, m₁, portOfVertex?_eq_some_iff.mp hu,
        h.1 ▸ portOfVertex?_eq_some_iff.mp hv, h.2⟩
  · rintro ⟨i₁, i₂, m, rfl, rfl, hmap⟩
    simp [hmap]

/-- Any intra-block edge in `GluedH cfg` is already an edge of `HStar`. -/
theorem gluedH_adj_same_block_of_adj {n : ℕ} (cfg : HStarGluing n) {b : Fin (n + 1)}
    {u v : Fin 97} (h : (GluedH cfg).Adj (b, u) (b, v)) : HStar.Adj u v :=
  ((gluedH_adj_same_block_iff cfg b u v).mp h).1

/-- Intra-block adjacency in `GluedH cfg` agrees with `HStar` whenever `u.val < 33`. -/
theorem gluedH_adj_same_block_of_lt33 {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1))
    {u v : Fin 97} (hu : u.val < 33) :
    (GluedH cfg).Adj (b, u) (b, v) ↔ HStar.Adj u v := by
  rw [gluedH_adj_same_block_iff]
  refine ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, ?_⟩⟩
  rintro ⟨i, m, rfl, _, _⟩
  simp at hu
  omega

/-- Every cross-block edge `(GluedH cfg).Adj x y` (`x.1 ≠ y.1`) specifies the unique partner of `x`
across all other blocks. -/
theorem gluedH_cross_adj_spec {n : ℕ} (cfg : HStarGluing n)
    {x y : Fin (n + 1) × Fin 97} (hxy : (GluedH cfg).Adj x y) (hne : x.1 ≠ y.1) :
    ∃ i₁ i₂ m, x.2 = portVertex i₁ m ∧ y.2 = portVertex i₂ m ∧
      gluedPortMap cfg x.1 i₁ = some (y.1, i₂) :=
  (gluedH_adj_diff_block_iff cfg hne x.2 y.2).mp hxy

/-- Every vertex `x` in `GluedH cfg` has at most one neighbor outside its own block `x.1`. -/
theorem gluedH_cross_nbr_unique {n : ℕ} (cfg : HStarGluing n)
    {x y z : Fin (n + 1) × Fin 97} (hxy : (GluedH cfg).Adj x y) (hxz : (GluedH cfg).Adj x z)
    (hy : y.1 ≠ x.1) (hz : z.1 ≠ x.1) : y = z := by
  obtain ⟨i₁, i₂, m, hx1, hy2, hmap1⟩ := gluedH_cross_adj_spec cfg hxy hy.symm
  obtain ⟨j₁, j₂, m', hx2, hz2, hmap2⟩ := gluedH_cross_adj_spec cfg hxz hz.symm
  obtain ⟨rfl, rfl⟩ := portVertex_prod_injective (hx1.symm.trans hx2)
  rw [hmap1] at hmap2
  have hpair := Prod.mk.inj (Option.some.inj hmap2)
  exact Prod.ext hpair.1 (hy2.trans (by rw [hpair.2, hz2]))

/-- Internal branch twin edges `(o_i + 2*q, o_i + 2*q + 1)` are never removed by gluing. -/
theorem gluedH_adj_same_block_of_twin {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1))
    (i q : Fin 4) :
    (GluedH cfg).Adj (b, portVertex i ⟨2 * q.val, by have := q.isLt; omega⟩)
      (b, portVertex i ⟨2 * q.val + 1, by have := q.isLt; omega⟩) := by
  rw [gluedH_adj_same_block_iff]
  refine ⟨?_, ?_⟩
  · have hlt := i.isLt
    have hq := q.isLt
    have h1 : portVertex i ⟨2 * q.val, by omega⟩ =
        ⟨hstarPortOffset i + 2 * q.val, by rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [portVertex_val, hstarPortOffset_val]
    have h2 : portVertex i ⟨2 * q.val + 1, by omega⟩ =
        ⟨hstarPortOffset i + 2 * q.val + 1, by rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [portVertex_val, hstarPortOffset_val]
      omega
    rw [h1, h2]
    exact hstar_adj_port_twin i q
  · rintro ⟨i', m', h1, h2, _⟩
    obtain ⟨rfl, rfl⟩ := portVertex_prod_injective h1
    obtain ⟨_, hmeq⟩ := portVertex_prod_injective h2
    have hv := congrArg Fin.val hmeq
    have hq := q.isLt
    simp only [portMatchIndex_val] at hv
    omega

/-- Internal matching edges in a free port exist in `GluedH cfg`. -/
theorem gluedH_adj_port_match_of_free {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1))
    (i : Fin 4) (m : Fin 8) (hfree : gluedPortMap cfg b i = none) :
    (GluedH cfg).Adj (b, portVertex i m) (b, portVertex i (portMatchIndex m)) := by
  rw [gluedH_adj_same_block_iff]
  refine ⟨hstar_adj_portVertex_match i m, ?_⟩
  rintro ⟨i', _, h1, _, hsome⟩
  obtain ⟨rfl, _⟩ := portVertex_prod_injective h1
  rw [hfree] at hsome
  simp at hsome

/-- Every vertex `(b, u)` in `GluedH cfg` has the exact same degree as `u` in `HStar`. -/
theorem GluedH.degree_eq {n : ℕ} (cfg : HStarGluing n) (x : Fin (n + 1) × Fin 97) :
    (GluedH cfg).degree x = HStar.degree x.2 := by
  rcases x with ⟨b, u⟩
  dsimp only
  let lift : Fin 97 ↪ Fin (n + 1) × Fin 97 := ⟨fun w ↦ (b, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  by_cases hport : ∃ i m, u = portVertex i m ∧ (gluedPortMap cfg b i).isSome
  · rcases hport with ⟨i, m, rfl, hsome⟩
    cases hmap : gluedPortMap cfg b i with
    | none => rw [hmap] at hsome; simp at hsome
    | some partner =>
      rcases partner with ⟨b', i'⟩
      have hne_b : b ≠ b' := gluedPortMap_ne_self cfg hmap
      let u_match : Fin 97 := portVertex i (portMatchIndex m)
      let u_glue : Fin (n + 1) × Fin 97 := (b', portVertex i' m)
      have hmatch_mem : u_match ∈ HStar.neighborFinset (portVertex i m) := by
        rw [SimpleGraph.mem_neighborFinset]
        exact hstar_adj_portVertex_match i m
      have hglue_notMem :
          u_glue ∉ ((HStar.neighborFinset (portVertex i m)).erase u_match).map lift := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨w, _, hw⟩
        exact hne_b (Prod.ext_iff.mp hw).1
      have hnbr : (GluedH cfg).neighborFinset (b, portVertex i m) =
          insert u_glue (((HStar.neighborFinset (portVertex i m)).erase u_match).map lift) := by
        ext ⟨by_, uy⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
          Finset.mem_erase, lift, u_glue]
        by_cases hbb : b = by_
        · subst hbb
          rw [gluedH_adj_same_block_iff]
          constructor
          · rintro ⟨hadj, hnot⟩
            right
            refine ⟨uy, ⟨fun heq ↦ hnot ⟨i, m, rfl, heq, hsome⟩, hadj⟩, rfl⟩
          · rintro (hgl | ⟨w, ⟨hne_w, hadj⟩, hweq⟩)
            · exact absurd (Prod.ext_iff.mp hgl).1 hne_b
            · rcases Prod.ext_iff.mp hweq with ⟨_, rfl⟩
              refine ⟨hadj, ?_⟩
              rintro ⟨i₁, m₁, h1, rfl, _⟩
              obtain ⟨rfl, rfl⟩ := portVertex_prod_injective h1
              exact hne_w rfl
        · rw [gluedH_adj_diff_block_iff cfg hbb]
          constructor
          · rintro ⟨i₁, i₂, m₁, h1, rfl, hmap'⟩
            obtain ⟨rfl, rfl⟩ := portVertex_prod_injective h1
            rw [hmap] at hmap'
            cases hmap'
            left; rfl
          · rintro (hgl | ⟨_, _, hweq⟩)
            · rcases Prod.ext_iff.mp hgl with ⟨hb_eq, hu_eq⟩
              dsimp only at hb_eq hu_eq
              exact ⟨i, i', m, rfl, hu_eq, hb_eq ▸ hmap⟩
            · exact absurd (Prod.ext_iff.mp hweq).1 hbb
      change #((GluedH cfg).neighborFinset (b, portVertex i m)) = _
      rw [hnbr, Finset.card_insert_of_notMem hglue_notMem, Finset.card_map,
        Finset.card_erase_of_mem hmatch_mem]
      change #(HStar.neighborFinset (portVertex i m)) - 1 + 1 =
        #(HStar.neighborFinset (portVertex i m))
      have hpos : 0 < #(HStar.neighborFinset (portVertex i m)) :=
        Finset.card_pos.mpr ⟨u_match, hmatch_mem⟩
      omega
  · have hnbr : (GluedH cfg).neighborFinset (b, u) = (HStar.neighborFinset u).map lift := by
      ext ⟨by_, uy⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, lift]
      by_cases hbb : b = by_
      · subst hbb
        rw [gluedH_adj_same_block_iff]
        constructor
        · rintro ⟨hadj, _⟩; exact ⟨uy, hadj, rfl⟩
        · rintro ⟨w, hadj, hweq⟩
          rcases Prod.ext_iff.mp hweq with ⟨_, rfl⟩
          exact ⟨hadj, fun ⟨i, m, hu_eq, _, hsome⟩ ↦ hport ⟨i, m, hu_eq, hsome⟩⟩
      · rw [gluedH_adj_diff_block_iff cfg hbb]
        constructor
        · rintro ⟨i₁, i₂, m, hu_eq, _, hmap⟩
          exact absurd ⟨i₁, m, hu_eq, by rw [hmap]; simp⟩ hport
        · rintro ⟨_, _, hweq⟩
          exact absurd (Prod.ext_iff.mp hweq).1 hbb
    change #((GluedH cfg).neighborFinset (b, u)) = #(HStar.neighborFinset u)
    rw [hnbr, Finset.card_map]

/-- Every member `GluedH cfg` has maximum degree `9`. -/
theorem GluedH.maxDegree_eq {n : ℕ} (cfg : HStarGluing n) :
    (GluedH cfg).maxDegree = 9 := by
  apply le_antisymm
  · refine (GluedH cfg).maxDegree_le_of_forall_degree_le 9 fun x ↦ ?_
    rw [GluedH.degree_eq cfg x, hstar_degree_eq]
    split_ifs <;> omega
  · have hd : (GluedH cfg).degree (0, 8) = 9 := by
      rw [GluedH.degree_eq cfg, hstar_degree_eq]; simp
    exact hd ▸ (GluedH cfg).degree_le_maxDegree (0, 8)

/-- `GluedH cfg` has `429 * (n + 1)` edges. -/
theorem GluedH.card_edgeFinset {n : ℕ} (cfg : HStarGluing n) :
    #(GluedH cfg).edgeFinset = 429 * (n + 1) := by
  have hsum := (GluedH cfg).sum_degrees_eq_twice_card_edges
  have hstar_sum : ∑ v : Fin 97, HStar.degree v = 858 := by
    have hs := HStar.sum_degrees_eq_twice_card_edges
    rw [hstar_card_edgeFinset] at hs
    omega
  have hdeg : ∑ x : Fin (n + 1) × Fin 97, (GluedH cfg).degree x = 858 * (n + 1) := by
    rw [Finset.sum_congr rfl (fun x _ ↦ GluedH.degree_eq cfg x), Fintype.sum_prod_type]
    simp [hstar_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Every member `GluedH cfg` has average degree `858 / 97`. -/
theorem GluedH.averageDegree_eq {n : ℕ} (cfg : HStarGluing n) :
    (GluedH cfg).averageDegree = 858 / 97 := by
  rw [SimpleGraph.averageDegree_def, GluedH.card_edgeFinset cfg, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Every member `GluedH cfg` has average degree strictly greater than `8.75 = 35 / 4`. -/
theorem GluedH.averageDegree_gt {n : ℕ} (cfg : HStarGluing n) :
    (35 : ℝ) / 4 < (GluedH cfg).averageDegree := by
  rw [GluedH.averageDegree_eq cfg]
  norm_num

end GluedGraph

/-! ### 3. Block Parity, Chromatic Number, Non-Criticality, and Family Membership -/

section ChromaticAndFamily

/-- Tree-bipartition `2`-coloring of the `n + 1` copies of `HStar` under `cfg`. -/
def blockParity {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1)) : Bool :=
  if hb : b.val = 0 then false
  else
    let k : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
    !(blockParity cfg ⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩)
termination_by b.val
decreasing_by
  have hpar := (cfg.parent ⟨b.val - 1, by have := b.isLt; omega⟩).isLt
  dsimp only at hpar
  omega

/-- Each gluing step `k` flips `blockParity` between `parent k` and child `k + 1`. -/
theorem blockParity_step {n : ℕ} (cfg : HStarGluing n) (k : Fin n) :
    blockParity cfg ⟨k.val + 1, by omega⟩ =
      !(blockParity cfg ⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩) := by
  conv_lhs => unfold blockParity
  have hne : ¬ (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val = 0 := by simp
  simp only [hne, ↓reduceDIte]
  congr 2

/-- Every cross-block edge in `GluedH cfg` connects blocks of opposite `blockParity`. -/
theorem gluedH_blockParity_ne_of_adj {n : ℕ} (cfg : HStarGluing n)
    {x y : Fin (n + 1) × Fin 97} (hadj : (GluedH cfg).Adj x y) (hne : x.1 ≠ y.1) :
    blockParity cfg x.1 ≠ blockParity cfg y.1 := by
  obtain ⟨i₁, i₂, _, _, _, hmap⟩ := gluedH_cross_adj_spec cfg hadj hne
  obtain ⟨k, ⟨hb1, _, hb2, _⟩ | ⟨hb1, _, hb2, _⟩⟩ := (gluedPortMap_eq_some_iff cfg).mp hmap
  · have hxe : x.1 = ⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩ := Fin.ext hb1
    rw [hxe, hb2, blockParity_step]
    cases blockParity cfg ⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩ <;> decide
  · have hxe : x.1 = ⟨k.val + 1, by omega⟩ := Fin.ext hb1
    rw [hxe, hb2, blockParity_step]
    cases blockParity cfg ⟨(cfg.parent k).val, by have := (cfg.parent k).isLt; omega⟩ <;> decide

/-- Explicit proper `9`-coloring of `GluedH cfg`, using `hstarColor9` on even blocks and
`swap2345 ∘ hstarColor9` on odd blocks. -/
def gluedColor9 {n : ℕ} (cfg : HStarGluing n) (x : Fin (n + 1) × Fin 97) : Fin 9 :=
  if blockParity cfg x.1 then swap2345 (hstarColor9 x.2) else hstarColor9 x.2

private lemma gluedColor9_valid {n : ℕ} (cfg : HStarGluing n)
    {x y : Fin (n + 1) × Fin 97} (hadj : (GluedH cfg).Adj x y) :
    gluedColor9 cfg x ≠ gluedColor9 cfg y := by
  by_cases hxy : x.1 = y.1
  · rcases x with ⟨b, ux⟩
    rcases y with ⟨by_, uy⟩
    dsimp only at hxy
    subst hxy
    have hadj' := gluedH_adj_same_block_of_adj cfg hadj
    have hne9 := hstarColor9_valid hadj'
    dsimp [gluedColor9]
    split_ifs
    · exact fun h ↦ hne9 (swap2345_injective h)
    · exact hne9
  · have hpar := gluedH_blockParity_ne_of_adj cfg hadj hxy
    obtain ⟨i₁, i₂, m, hx2, hy2, _⟩ := gluedH_cross_adj_spec cfg hadj hxy
    have hx_eq : x.2 = ⟨hstarPortOffset i₁ + m.val, by
        have := i₁.isLt; have := m.isLt; rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [hx2, portVertex_val, hstarPortOffset_val]
    have hy_eq : y.2 = ⟨hstarPortOffset i₂ + m.val, by
        have := i₂.isLt; have := m.isLt; rw [hstarPortOffset_val]; omega⟩ := by
      apply Fin.ext
      simp only [hy2, portVertex_val, hstarPortOffset_val]
    dsimp [gluedColor9]
    cases hpx : blockParity cfg x.1 <;> cases hpy : blockParity cfg y.1
    · exact absurd (hpx.trans hpy.symm) hpar
    · rw [hx_eq, hy_eq]
      exact (hstarColor9_swap2345_ne_port i₂ i₁ m).symm
    · rw [hx_eq, hy_eq]
      exact hstarColor9_swap2345_ne_port i₁ i₂ m
    · exact absurd (hpx.trans hpy.symm) hpar

private def gluedK9Emb {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1)) :
    (⊤ : SimpleGraph (Fin 9)) ↪g GluedH cfg where
  toFun i := (b, ⟨i.val, by omega⟩)
  inj' _ _ h := Fin.ext (by
    have hv := congrArg (fun p : Fin (n + 1) × Fin 97 ↦ p.2.val) h
    simp only at hv; omega)
  map_rel_iff' {i j} := by
    change (GluedH cfg).Adj (b, ⟨i.val, by omega⟩) (b, ⟨j.val, by omega⟩) ↔ i ≠ j
    rw [gluedH_adj_same_block_of_lt33 cfg b (by simp; omega),
      hstar_adj_le8_iff (by simp; omega)]
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.ext_iff, ne_eq]
    omega

private lemma nine_le_gluedH_induce_chromaticNumber {n : ℕ} (cfg : HStarGluing n)
    (b : Fin (n + 1)) (S : Set (Fin (n + 1) × Fin 97))
    (hS : ∀ i : Fin 9, (b, ⟨i.val, by omega⟩) ∈ S) :
    (9 : ℕ∞) ≤ ((GluedH cfg).induce S).chromaticNumber := by
  let emb : (⊤ : SimpleGraph (Fin 9)) ↪g (GluedH cfg).induce S :=
    { toFun := fun i ↦ ⟨(b, ⟨i.val, by omega⟩), hS i⟩
      inj' := fun _ _ h ↦ (gluedK9Emb cfg b).injective (congrArg Subtype.val h)
      map_rel_iff' := fun {i j} ↦ (gluedK9Emb cfg b).map_rel_iff }
  have hle := SimpleGraph.chromaticNumber_mono_of_hom emb.toHom
  rwa [SimpleGraph.chromaticNumber_top] at hle

private lemma nine_le_gluedH_chromaticNumber {n : ℕ} (cfg : HStarGluing n) :
    (9 : ℕ∞) ≤ (GluedH cfg).chromaticNumber := by
  have hle := SimpleGraph.chromaticNumber_mono_of_hom (gluedK9Emb cfg 0).toHom
  rwa [SimpleGraph.chromaticNumber_top] at hle

/-- Every graph `GluedH cfg` has chromatic number `9`. -/
theorem GluedH.chromaticNumber_eq {n : ℕ} (cfg : HStarGluing n) :
    (GluedH cfg).chromaticNumber = 9 := by
  refine le_antisymm ?_ (nine_le_gluedH_chromaticNumber cfg)
  exact SimpleGraph.Colorable.chromaticNumber_le
    ⟨SimpleGraph.Coloring.mk (gluedColor9 cfg) (fun hadj ↦ gluedColor9_valid cfg hadj)⟩

/-- No member `GluedH cfg` is `9`-vertex-critical (`(0, 17)` can be deleted while retaining the
`K₉` on `{0} × {0..8}`). -/
theorem GluedH.not_isVertexCritical {n : ℕ} (cfg : HStarGluing n) :
    ¬ (GluedH cfg).IsVertexCritical 9 := by
  intro hcrit
  have hle := nine_le_gluedH_induce_chromaticNumber cfg 0
    {((0 : Fin (n + 1)), (17 : Fin 97))}ᶜ fun i h ↦ by
      have hv := congrArg (fun p : Fin (n + 1) × Fin 97 ↦ p.2.val) h
      simp only at hv; omega
  exact (hcrit.2 (0, 17)).not_ge hle

/-- In any multi-copy graph `GluedH cfg` (`0 < n`), deleting any block's cut vertex `(b, 8)`
leaves a `K₉` in another block, so the resulting graph still has chromatic number `9`. -/
theorem GluedH.chromaticNumber_induce_compl_cut_of_pos {n : ℕ} (cfg : HStarGluing n)
    (hn : 0 < n) (b : Fin (n + 1)) :
    ((GluedH cfg).induce ({(b, (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97))).chromaticNumber =
      9 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk (fun x ↦ gluedColor9 cfg x.1)
        (fun hadj ↦ gluedColor9_valid cfg hadj)⟩
  · let b' : Fin (n + 1) := if b.val = 0 then ⟨1, by omega⟩ else 0
    have hbne : b' ≠ b := by
      dsimp [b']; split_ifs with h0
      · intro h; have := congrArg Fin.val h; simp only at this; omega
      · intro h; exact h0 (congrArg Fin.val h.symm)
    exact nine_le_gluedH_induce_chromaticNumber cfg b' {(b, (8 : Fin 97))}ᶜ
      fun _ h ↦ hbne (congrArg Prod.fst h)

/-- Membership in the infinite family `ℋ`: graphs isomorphic to `GluedH cfg` for some `n : ℕ`
and gluing scheme `cfg : HStarGluing n`. -/
@[expose] def InInfiniteFamilyH {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (cfg : HStarGluing n), Nonempty (G ≃g GluedH cfg)

/-- Definitional expansion of `InInfiniteFamilyH`. -/
theorem inInfiniteFamilyH_def {V : Type*} (G : SimpleGraph V) :
    InInfiniteFamilyH G = ∃ (n : ℕ) (cfg : HStarGluing n), Nonempty (G ≃g GluedH cfg) := rfl

/-- Logical characterization of `InInfiniteFamilyH`. -/
@[simp, grind =]
theorem inInfiniteFamilyH_iff {V : Type*} (G : SimpleGraph V) :
    InInfiniteFamilyH G ↔ ∃ (n : ℕ) (cfg : HStarGluing n), Nonempty (G ≃g GluedH cfg) := by rfl

/-- `HStar` itself belongs to `InInfiniteFamilyH` (the `n = 0` one-block member). -/
theorem hstar_inInfiniteFamilyH : InInfiniteFamilyH HStar := by
  let cfg : HStarGluing 0 := HStarGluing.linear 0
  have hmap_none : ∀ (b : Fin 1) (i : Fin 4), gluedPortMap cfg b i = none := by
    intro b i
    rw [gluedPortMap, List.finRange_zero, List.findSome?_nil]
  let e : HStar ≃g GluedH cfg :=
    { toFun := fun u ↦ (0, u)
      invFun := fun x ↦ x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext (Fin.eq_zero x.1).symm rfl
      map_rel_iff' := fun {u v} ↦ by
        change (GluedH cfg).Adj (0, u) (0, v) ↔ HStar.Adj u v
        rw [gluedH_adj_same_block_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun ⟨i, _, _, _, hs⟩ ↦ by
          rw [hmap_none 0 i] at hs; simp at hs⟩⟩ }
  exact ⟨0, cfg, ⟨e⟩⟩

private lemma hstar_compl_eight_walk_lt8
    {u v : ({(8 : Fin 97)}ᶜ : Set (Fin 97))}
    (w : (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).Walk u v) :
    u.1.val < 8 → v.1.val < 8 := by
  induction w with
  | nil => exact id
  | @cons a b _ hab _ ih =>
    intro ha
    apply ih
    have hadj : HStar.Adj a.1 b.1 := hab
    rw [hstar_adj_le8_iff (by omega)] at hadj
    rcases hadj with ⟨hb8, _⟩ | ⟨_, _⟩
    · have hbne : b.1.val ≠ 8 := fun h ↦ b.2 (Fin.ext h)
      omega
    · omega

/-- Deleting the cut vertex `8` disconnects `HStar` (`0` cannot reach `9`). -/
theorem hstar_not_connected_compl_eight :
    ¬ (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).Connected := by
  intro hconn
  let u0 : ({(8 : Fin 97)}ᶜ : Set (Fin 97)) := ⟨0, by decide⟩
  let u9 : ({(8 : Fin 97)}ᶜ : Set (Fin 97)) := ⟨9, by decide⟩
  obtain ⟨w⟩ := hconn u0 u9
  have hlt := hstar_compl_eight_walk_lt8 w (by decide)
  have hu9 : u9.1.val = 9 := rfl
  omega

private lemma hstar_k8_nine_sixteen_adj (i j : Fin 8) :
    HStar.Adj ⟨i.val + 9, by omega⟩ ⟨j.val + 9, by omega⟩ ↔ i ≠ j := by
  by_cases hi0 : i.val = 0
  · have hieq : (⟨i.val + 9, by omega⟩ : Fin 97) = 9 := Fin.ext (by simp [hi0])
    rw [hieq, hstar_adj_nine_iff]
    simp only [Fin.ext_iff, ne_eq]
    omega
  · by_cases hi7 : i.val = 7
    · have hieq : (⟨i.val + 9, by omega⟩ : Fin 97) = 16 := Fin.ext (by simp [hi7])
      rw [hieq, hstar_adj_16_iff]
      simp only [Fin.ext_iff, ne_eq]
      omega
    · have h10 : 10 ≤ (⟨i.val + 9, by omega⟩ : Fin 97).val := by simp; omega
      have h15 : (⟨i.val + 9, by omega⟩ : Fin 97).val ≤ 15 := by simp; omega
      rw [hstar_adj_ten_fifteen_iff h10 h15]
      simp only [Fin.ext_iff, ne_eq]
      omega

/-- In `HStar - 8`, the `8`-clique `{0..7}` and the remaining vertices `{9..96}` have no edges
between them, and each induced piece has chromatic number `8` and contains a `K₈`. -/
theorem hstar_compl_eight_components :
    (∀ u v : ({(8 : Fin 97)}ᶜ : Set (Fin 97)),
      u.1.val < 8 → 9 ≤ v.1.val →
        ¬ (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).Adj u v) ∧
    ((HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce
      {u | u.1.val < 8}).chromaticNumber = 8 ∧
    ((HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce
      {u | 9 ≤ u.1.val}).chromaticNumber = 8 ∧
    Nonempty ((⊤ : SimpleGraph (Fin 8)) ↪g
      (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce {u | u.1.val < 8}) ∧
    Nonempty ((⊤ : SimpleGraph (Fin 8)) ↪g
      (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce {u | 9 ≤ u.1.val}) := by
  let emb1 : (⊤ : SimpleGraph (Fin 8)) ↪g
      (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce {u | u.1.val < 8} :=
    { toFun := fun i ↦ ⟨⟨⟨i.val, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega⟩, i.isLt⟩
      inj' := fun _ _ h ↦ Fin.ext (by
        have h3 := congrArg Fin.val (congrArg Subtype.val (congrArg Subtype.val h))
        simp only at h3; exact h3)
      map_rel_iff' := fun {i j} ↦ by
        change HStar.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ i ≠ j
        rw [hstar_adj_le8_iff (by simp)]
        have hi := i.isLt; have hj := j.isLt
        simp only [Fin.ext_iff, ne_eq]
        omega }
  let emb2 : (⊤ : SimpleGraph (Fin 8)) ↪g
      (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce {u | 9 ≤ u.1.val} :=
    { toFun := fun i ↦ ⟨⟨⟨i.val + 9, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp at this⟩, by simp⟩
      inj' := fun _ _ h ↦ Fin.ext (by
        have h3 := congrArg Fin.val (congrArg Subtype.val (congrArg Subtype.val h))
        simp only at h3; omega)
      map_rel_iff' := fun {i j} ↦ hstar_k8_nine_sixteen_adj i j }
  have hdisj : ∀ u v : ({(8 : Fin 97)}ᶜ : Set (Fin 97)),
      u.1.val < 8 → 9 ≤ v.1.val →
        ¬ (HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).Adj u v := by
    intro u v hu hv hadj
    have hadj' : HStar.Adj u.1 v.1 := hadj
    rw [hstar_adj_le8_iff (by omega)] at hadj'
    omega
  have hchi1 : ((HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce
      {u | u.1.val < 8}).chromaticNumber = 8 := by
    refine le_antisymm ?_ ?_
    · exact SimpleGraph.Colorable.chromaticNumber_le
        ⟨SimpleGraph.Coloring.mk (fun x ↦ hstarColor8 x.1.1)
          (fun {x y} hadj ↦ hstarColor8_valid x.1.2 y.1.2 hadj)⟩
    · have hle := SimpleGraph.chromaticNumber_mono_of_hom emb1.toHom
      rwa [SimpleGraph.chromaticNumber_top] at hle
  have hchi2 : ((HStar.induce ({(8 : Fin 97)}ᶜ : Set (Fin 97))).induce
      {u | 9 ≤ u.1.val}).chromaticNumber = 8 := by
    refine le_antisymm ?_ ?_
    · exact SimpleGraph.Colorable.chromaticNumber_le
        ⟨SimpleGraph.Coloring.mk (fun x ↦ hstarColor8 x.1.1)
          (fun {x y} hadj ↦ hstarColor8_valid x.1.2 y.1.2 hadj)⟩
    · have hle := SimpleGraph.chromaticNumber_mono_of_hom emb2.toHom
      rwa [SimpleGraph.chromaticNumber_top] at hle
  exact ⟨hdisj, hchi1, hchi2, ⟨emb1⟩, ⟨emb2⟩⟩

private lemma gluedH_compl_cut_walk_lt8 {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1))
    {x y : ({(b, (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97))}
    (w : ((GluedH cfg).induce ({(b, (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97))).Walk x y) :
    x.1.1 = b ∧ x.1.2.val < 8 → y.1.1 = b ∧ y.1.2.val < 8 := by
  induction w with
  | nil => exact id
  | @cons a c _ hac _ ih =>
    intro ha
    apply ih
    have hadj : (GluedH cfg).Adj a.1 c.1 := hac
    by_cases hblock : a.1.1 = c.1.1
    · have hcb : c.1.1 = b := hblock.symm.trans ha.1
      have ha_eq : a.1 = (b, a.1.2) := Prod.ext ha.1 rfl
      have hc_eq : c.1 = (b, c.1.2) := Prod.ext hcb rfl
      have hadj' : (GluedH cfg).Adj (b, a.1.2) (b, c.1.2) := ha_eq ▸ hc_eq ▸ hadj
      have hh := gluedH_adj_same_block_of_adj cfg hadj'
      rw [hstar_adj_le8_iff (by omega)] at hh
      rcases hh with ⟨hc8, _⟩ | ⟨_, _⟩
      · have hcne : c.1.2.val ≠ 8 := fun h ↦ c.2 (Prod.ext hcb (Fin.ext h))
        exact ⟨hcb, by omega⟩
      · omega
    · obtain ⟨i₁, _, m, ha2, _, _⟩ := gluedH_cross_adj_spec cfg hadj hblock
      have h33 : a.1.2.val = 33 + 16 * i₁.val + m.val := by rw [ha2, portVertex_val]
      omega

/-- Deleting the cut vertex `(b, 8)` disconnects `GluedH cfg` (`(b, 0)` cannot reach `(b, 9)`).
-/
theorem GluedH.not_connected_compl_cut {n : ℕ} (cfg : HStarGluing n) (b : Fin (n + 1)) :
    ¬ ((GluedH cfg).induce
      ({(b, (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97))).Connected := by
  intro hconn
  let x0 : ({(b, (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97)) :=
    ⟨(b, 0), fun h ↦ by
      have hv := congrArg (fun p : Fin (n + 1) × Fin 97 ↦ p.2.val) h
      simp at hv⟩
  let x9 : ({(b, (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97)) :=
    ⟨(b, 9), fun h ↦ by
      have hv := congrArg (fun p : Fin (n + 1) × Fin 97 ↦ p.2.val) h
      simp at hv⟩
  obtain ⟨w⟩ := hconn x0 x9
  have hres := gluedH_compl_cut_walk_lt8 cfg b w ⟨rfl, by simp [x0]⟩
  have hx9 : x9.1.2.val = 9 := rfl
  omega

private def gluedHZeroIsoHStar (cfg : HStarGluing 0) : GluedH cfg ≃g HStar :=
  have hmap_none : ∀ (b : Fin 1) (i : Fin 4), gluedPortMap cfg b i = none := by
    intro b i
    rw [gluedPortMap, List.finRange_zero, List.findSome?_nil]
  { toFun := fun x ↦ x.2
    invFun := fun u ↦ (0, u)
    left_inv := fun x ↦ Prod.ext (Fin.eq_zero x.1).symm rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨bx, ux⟩
      rcases y with ⟨by_, uy⟩
      change HStar.Adj ux uy ↔ (GluedH cfg).Adj (bx, ux) (by_, uy)
      rw [Fin.eq_zero bx, Fin.eq_zero by_, gluedH_adj_same_block_iff]
      exact ⟨fun h ↦ ⟨h, fun ⟨i, _, _, _, hs⟩ ↦ by rw [hmap_none 0 i] at hs; simp at hs⟩,
        fun ⟨h, _⟩ ↦ h⟩ }

/-- A member of `InInfiniteFamilyH` is non-isomorphic to `HStar` iff it has strictly more than
`97` vertices. -/
theorem InInfiniteFamilyH.not_iso_hstar_iff_card_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InInfiniteFamilyH G) : ¬ Nonempty (G ≃g HStar) ↔ 97 < Fintype.card V := by
  obtain ⟨n, cfg, ⟨φ⟩⟩ := hG
  have hcard : Fintype.card V = (n + 1) * 97 := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  constructor
  · intro hnot
    by_contra hle
    have hn : n = 0 := by omega
    subst hn
    exact hnot ⟨φ.trans (gluedHZeroIsoHStar cfg)⟩
  · rintro hgt ⟨ψ⟩
    have h97 : Fintype.card V = 97 := by
      rw [Fintype.card_congr ψ.toEquiv, Fintype.card_fin]
    omega

/-- Every multi-copy member of `InInfiniteFamilyH` (`97 < |V|`) has a cut vertex whose deletion
leaves chromatic number `9`. -/
theorem InInfiniteFamilyH.exists_cutVertex_compl_chromaticNumber_eq_nine {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : InInfiniteFamilyH G) (hcard : 97 < Fintype.card V) :
    ∃ v : V, ¬ (G.induce ({v}ᶜ : Set V)).Connected ∧
      (G.induce ({v}ᶜ : Set V)).chromaticNumber = 9 := by
  obtain ⟨n, cfg, ⟨φ⟩⟩ := hG
  have hvc : Fintype.card V = (n + 1) * 97 := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hn : 0 < n := by omega
  let v : V := φ.symm (0, 8)
  have hv_eq : φ v = (0, 8) := φ.apply_symm_apply (0, 8)
  have hbij : Set.BijOn φ ({v}ᶜ : Set V)
      ({((0 : Fin (n + 1)), (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97)) := by
    refine ⟨fun x hx hfx ↦ hx (φ.injective (hfx.trans hv_eq.symm)), φ.injective.injOn, ?_⟩
    intro y hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    intro hxv
    exact hy (by rw [Set.mem_singleton_iff, ← φ.apply_symm_apply y, Set.mem_singleton_iff.mp hxv,
      hv_eq])
  let ψ : G.induce ({v}ᶜ : Set V) ≃g
      (GluedH cfg).induce
        ({((0 : Fin (n + 1)), (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97)) :=
    φ.induce hbij
  refine ⟨v, ?_, ?_⟩
  · rw [ψ.connected_iff]
    exact GluedH.not_connected_compl_cut cfg 0
  · have hchi : (G.induce ({v}ᶜ : Set V)).chromaticNumber =
        ((GluedH cfg).induce
          ({((0 : Fin (n + 1)), (8 : Fin 97))}ᶜ : Set (Fin (n + 1) × Fin 97))).chromaticNumber :=
      le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom ψ.toHom)
        (SimpleGraph.chromaticNumber_mono_of_hom ψ.symm.toHom)
    rw [hchi]
    exact GluedH.chromaticNumber_induce_compl_cut_of_pos cfg hn 0

end ChromaticAndFamily

end

end Papers.arxiv_2408_12693
