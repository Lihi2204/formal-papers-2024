module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, Vojtěch Rödl, and William J. Wesley, "A lower bound on the Ramsey number
R_k(k+1,k+1)", arXiv:2412.16637v4, https://arxiv.org/abs/2412.16637 (also published in Advances in
Combinatorics 2026:3, DOI: 10.19086/aic.2026.3). Original paper copyright (c) 2024–2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.ShiftGraph
public import Papers.arxiv_2412_16637.Bridges

/-!
# Lower Bound on Diagonal Hypergraph Ramsey Numbers via Shift Graphs and Bridges

This module formalizes the main lower bound of Pudlák, Rödl, and Wesley (`arXiv:2412.16637v4`,
Abstract and Sections 2–4) on the diagonal hypergraph Ramsey number `R_k(k + 1, k + 1)`.

Given a `q`-coloring `φ` of the shift graph `shiftGraph N l`, partitioning each `(n * l)`-subset
`X` of `Fin N` into `n` consecutive `l`-element blocks produces a color vector
`blockColorVec φ X : Fin n → Fin q`. For any `(n * l + 1)`-subset `Y`, deleting every `l`-th
element yields `n + 1` special `(n * l)`-subsets `specialSubset Y i` whose images under
`blockColorVec φ` form an `n`-bridge whenever `1 ≤ l`. Composing with any proper `2`-coloring
`ψ` of `bridgeHypergraph q n` avoids monochromatic `(n * l + 1)`-subsets, establishing
`shiftColorMax q (k / n) < hypergraphRamsey₂ k (k + 1) (k + 1)` whenever `bridgeHypergraph q n`
is `2`-colorable (`1 ≤ n ≤ k`). Specializing to `q = 3, n = 4` via `wesleyColoring` yields
`shiftColorMax 3 (k / 4) < hypergraphRamsey₂ k (k + 1) (k + 1)` and the iterated exponential
tower lower bound `4 * tower (k / 4 - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 1)` for `4 ≤ k`.

## Main declarations

- `Finset.RamseyLowerBound.blockSegment`, `Finset.RamseyLowerBound.blockColorVec`: partition of
  an `(n * l)`-subset of `Fin N` into `n` consecutive `l`-element windows and the resulting
  `q`-color vector map `λ`.
- `Finset.RamseyLowerBound.specialSubset`: the `n + 1` special `(n * l)`-subsets `Z_0, ..., Z_n`
  of an `(n * l + 1)`-subset `Y` obtained by removing `y_{i * l}`.
- `Finset.RamseyLowerBound.blockColorVec_specialSubset_eq_bridgeVertex`,
  `Finset.RamseyLowerBound.isBridge_range_blockColorVec_specialSubset`,
  `Finset.RamseyLowerBound.isBridge_range_blockColorVec_specialSubset_four`: identification of
  `blockColorVec φ (specialSubset Y i)` with `Hypergraph.Bridge.bridgeVertex` and proof that
  these vectors form an `n`-bridge (`4`-bridge for `q = 3, n = 4`).
- `Finset.RamseyLowerBound.exists_not_mono_specialSubset_of_isProperColoring`,
  `Finset.RamseyLowerBound.exists_not_mono_specialSubset_wesley`,
  `Finset.RamseyLowerBound.not_isHypergraphRamsey₂_mul_of_isTwoColorable`: non-monochromaticity
  on the special subsets of every `(n * l + 1)`-subset and the induced Ramsey lower bound.
- `Finset.RamseyLowerBound.shiftColorMax_lt_hypergraphRamsey₂_of_isTwoColorable`,
  `Finset.RamseyLowerBound.shiftColorMax_le_hypergraphRamsey₂_of_isTwoColorable`: general claim
  lifting `2`-colorability of `\mathcal{B}_n^q` to `s_q(\lfloor k / n \rfloor) < R_k(k+1,k+1)`.
- `Finset.RamseyLowerBound.shiftColorMax_three_lt_hypergraphRamsey₂`,
  `Finset.RamseyLowerBound.shiftColorMax_three_le_hypergraphRamsey₂`: main shift-graph lower
  bound `s(\lfloor k / 4 \rfloor) < R_k(k + 1, k + 1)` for `4 ≤ k`.
- `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_diag`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_diag_all`: tower lower bound
  `4 * tower (k / 4 - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 1)` for `16 ≤ k` and all `4 ≤ k`.
- `Finset.RamseyLowerBound.exists_intended_domain_witness_sixteen`: concrete intended-domain
  witness at `k = 16`.

## Source correspondence

- Section 3 (`on_ramsey4.tex`, lines 171–175): `Finset.RamseyLowerBound.blockSegment`,
  `Finset.RamseyLowerBound.blockColorVec`.
- Section 3, equation (4) (`on_ramsey4.tex`, lines 182–184):
  `Finset.RamseyLowerBound.specialSubset`.
- Section 3, Lemma 3.1 (`on_ramsey4.tex`, lines 195–204):
  `Finset.RamseyLowerBound.blockColorVec_specialSubset_eq_bridgeVertex`,
  `Finset.RamseyLowerBound.isBridge_range_blockColorVec_specialSubset`,
  `Finset.RamseyLowerBound.isBridge_range_blockColorVec_specialSubset_four`.
- Section 3 (`on_ramsey4.tex`, lines 178–180):
  `Finset.RamseyLowerBound.exists_not_mono_specialSubset_of_isProperColoring`,
  `Finset.RamseyLowerBound.exists_not_mono_specialSubset_wesley`,
  `Finset.RamseyLowerBound.not_isHypergraphRamsey₂_mul_of_isTwoColorable`.
- Section 4, Claim 4.1 (`on_ramsey4.tex`, lines 267–269):
  `Finset.RamseyLowerBound.shiftColorMax_lt_hypergraphRamsey₂_of_isTwoColorable`,
  `Finset.RamseyLowerBound.shiftColorMax_le_hypergraphRamsey₂_of_isTwoColorable`.
- Section 2, Theorem 2.1 (`on_ramsey4.tex`, lines 155–158):
  `Finset.RamseyLowerBound.shiftColorMax_three_lt_hypergraphRamsey₂`,
  `Finset.RamseyLowerBound.shiftColorMax_three_le_hypergraphRamsey₂`.
- Abstract (`on_ramsey4.tex`, line 96):
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_diag`,
  `Finset.RamseyLowerBound.four_mul_tower_le_hypergraphRamsey₂_diag_all`.
-/

public section

namespace Papers.«arxiv_2412_16637»

open _root_.Finset

namespace Finset.RamseyLowerBound

section BlockPartition

/-- The `j`-th consecutive `l`-element block of an `(n * l)`-element subset `X ⊆ Fin N`. -/
def blockSegment {N n l : ℕ} (X : {e : Finset (Fin N) // e.card = n * l}) (j : Fin n) :
    {e : Finset (Fin N) // e.card = l} :=
  consecWindow (X.1.orderEmbOfFin X.2) l (j.1 * l)
    (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right l j.2)

/-- Definitional equality for `Finset.RamseyLowerBound.blockSegment`. -/
lemma blockSegment_def {N n l : ℕ} (X : {e : Finset (Fin N) // e.card = n * l}) (j : Fin n) :
    blockSegment X j = consecWindow (X.1.orderEmbOfFin X.2) l (j.1 * l)
      (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right l j.2) := by rfl

/-- Every block segment `blockSegment X j` is a subset of `X.1`. -/
theorem blockSegment_subset {N n l : ℕ} (X : {e : Finset (Fin N) // e.card = n * l})
    (j : Fin n) : (blockSegment X j).1 ⊆ X.1 :=
  (consecWindow_subset _ _ _ _).trans (by rw [map_orderEmbOfFin_univ])

@[simp]
theorem orderEmbOfFin_blockSegment {N n l : ℕ} (X : {e : Finset (Fin N) // e.card = n * l})
    (j : Fin n) (r : Fin l) :
    (blockSegment X j).1.orderEmbOfFin (blockSegment X j).2 r =
      X.1.orderEmbOfFin X.2 ⟨j.1 * l + r.1, by
        have h := Nat.mul_le_mul_right l j.2
        rw [Nat.succ_mul] at h
        omega⟩ :=
  orderEmbOfFin_consecWindow _ _ _ _ r

/-- Color vector `λ(X) : Fin n → Fin q` obtained by applying a `q`-coloring `φ` of
`shiftGraph N l` to each of the `n` consecutive `l`-element blocks of `X`. -/
def blockColorVec {N q n l : ℕ} (φ : (shiftGraph N l).Coloring (Fin q))
    (X : {e : Finset (Fin N) // e.card = n * l}) : Fin n → Fin q :=
  fun j ↦ φ (blockSegment X j)

/-- Definitional equality for `Finset.RamseyLowerBound.blockColorVec`. -/
lemma blockColorVec_def {N q n l : ℕ} (φ : (shiftGraph N l).Coloring (Fin q))
    (X : {e : Finset (Fin N) // e.card = n * l}) :
    blockColorVec φ X = fun j ↦ φ (blockSegment X j) := by rfl

@[simp, grind =]
theorem blockColorVec_apply {N q n l : ℕ} (φ : (shiftGraph N l).Coloring (Fin q))
    (X : {e : Finset (Fin N) // e.card = n * l}) (j : Fin n) :
    blockColorVec φ X j = φ (blockSegment X j) := by rfl

end BlockPartition

section SpecialSubsetsAndBridges

/-- The `i`-th special `(n * l)`-subset `Z_i` of an `(n * l + 1)`-subset `Y ⊆ Fin N`, obtained
by erasing the `(i * l)`-th sorted element of `Y`. -/
def specialSubset {N n l : ℕ} (Y : {e : Finset (Fin N) // e.card = n * l + 1})
    (i : Fin (n + 1)) : {e : Finset (Fin N) // e.card = n * l} :=
  have hi : i.1 * l < n * l + 1 :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))
  ⟨Y.1.erase (Y.1.orderEmbOfFin Y.2 ⟨i.1 * l, hi⟩), by
    have hcard := card_erase_add_one (orderEmbOfFin_mem Y.1 Y.2 ⟨i.1 * l, hi⟩)
    omega⟩

/-- Definitional equality for `Finset.RamseyLowerBound.specialSubset`. -/
lemma specialSubset_def {N n l : ℕ} (Y : {e : Finset (Fin N) // e.card = n * l + 1})
    (i : Fin (n + 1)) :
    specialSubset Y i =
      ⟨Y.1.erase (Y.1.orderEmbOfFin Y.2 ⟨i.1 * l,
          Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))⟩), by
        have hi := Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))
        have hcard := card_erase_add_one (orderEmbOfFin_mem Y.1 Y.2 ⟨i.1 * l, hi⟩)
        omega⟩ := by rfl

/-- Every special subset `specialSubset Y i` is contained in `Y.1`. -/
theorem specialSubset_subset {N n l : ℕ} (Y : {e : Finset (Fin N) // e.card = n * l + 1})
    (i : Fin (n + 1)) : (specialSubset Y i).1 ⊆ Y.1 :=
  erase_subset _ _

private lemma orderEmbOfFin_specialSubset {N n l : ℕ}
    (Y : {e : Finset (Fin N) // e.card = n * l + 1}) (i : Fin (n + 1)) (t : Fin (n * l)) :
    (specialSubset Y i).1.orderEmbOfFin (specialSubset Y i).2 t =
      Y.1.orderEmbOfFin Y.2
        ((Fin.succAboveOrderEmb
          ⟨i.1 * l, Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))⟩) t) := by
  let p : Fin (n * l + 1) :=
    ⟨i.1 * l, Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))⟩
  have heq : (fun s : Fin (n * l) ↦ Y.1.orderEmbOfFin Y.2 ((Fin.succAboveOrderEmb p) s)) =
      (specialSubset Y i).1.orderEmbOfFin (specialSubset Y i).2 := by
    refine orderEmbOfFin_unique (specialSubset Y i).2 (fun s ↦ ?_)
      ((Y.1.orderEmbOfFin Y.2).strictMono.comp (Fin.succAboveOrderEmb p).strictMono)
    refine mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne p s ?_, orderEmbOfFin_mem Y.1 Y.2 _⟩
    exact (Y.1.orderEmbOfFin Y.2).injective h
  exact (congrFun heq t).symm

private lemma blockSegment_specialSubset_of_lt {N n l : ℕ}
    (Y : {e : Finset (Fin N) // e.card = n * l + 1}) {i : Fin (n + 1)} {j : Fin n}
    (hji : j.1 < i.1) :
    blockSegment (specialSubset Y i) j =
      consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l)
        (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega) := by
  let w₁ := blockSegment (specialSubset Y i) j
  let w₂ := consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l)
    (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega)
  apply Subtype.ext
  rw [← map_orderEmbOfFin_univ w₁.1 w₁.2, ← map_orderEmbOfFin_univ w₂.1 w₂.2]
  have hfun : w₁.1.orderEmbOfFin w₁.2 = w₂.1.orderEmbOfFin w₂.2 := by
    refine DFunLike.ext _ _ fun r ↦ ?_
    simp only [w₁, w₂, orderEmbOfFin_blockSegment, orderEmbOfFin_specialSubset,
      orderEmbOfFin_consecWindow, Fin.succAboveOrderEmb_apply]
    have hlt_mul : (j.1 + 1) * l ≤ i.1 * l := Nat.mul_le_mul_right l hji
    rw [Nat.succ_mul] at hlt_mul
    have hlt_fin : Fin.castSucc ⟨j.1 * l + r.1, by
        have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega⟩ <
        ⟨i.1 * l, Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))⟩ := by
      rw [Fin.lt_def, Fin.val_castSucc]
      have hr := r.2
      dsimp
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt_fin]
    rfl
  rw [hfun]

private lemma blockSegment_specialSubset_of_le {N n l : ℕ}
    (Y : {e : Finset (Fin N) // e.card = n * l + 1}) {i : Fin (n + 1)} {j : Fin n}
    (hij : i.1 ≤ j.1) :
    blockSegment (specialSubset Y i) j =
      consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l + 1)
        (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega) := by
  let w₁ := blockSegment (specialSubset Y i) j
  let w₂ := consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l + 1)
    (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega)
  apply Subtype.ext
  rw [← map_orderEmbOfFin_univ w₁.1 w₁.2, ← map_orderEmbOfFin_univ w₂.1 w₂.2]
  have hfun : w₁.1.orderEmbOfFin w₁.2 = w₂.1.orderEmbOfFin w₂.2 := by
    refine DFunLike.ext _ _ fun r ↦ ?_
    simp only [w₁, w₂, orderEmbOfFin_blockSegment, orderEmbOfFin_specialSubset,
      orderEmbOfFin_consecWindow, Fin.succAboveOrderEmb_apply]
    have hle_mul : i.1 * l ≤ j.1 * l := Nat.mul_le_mul_right l hij
    have hle_fin : ⟨i.1 * l,
          Nat.lt_succ_of_le (Nat.mul_le_mul_right l (Nat.le_of_lt_succ i.2))⟩ ≤
        Fin.castSucc ⟨j.1 * l + r.1, by
          have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega⟩ := by
      rw [Fin.le_def, Fin.val_castSucc]
      dsimp
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle_fin]
    exact congrArg (Y.1.orderEmbOfFin Y.2) (Fin.ext (by dsimp; omega))
  rw [hfun]

/-- Exact vertex-by-vertex identification between `blockColorVec φ (specialSubset Y i)` and
`Hypergraph.Bridge.bridgeVertex` between the `B_j` (`j * l`) and `A_j` (`j * l + 1`) windows
of `Y`, reversed at index `⟨n - i.1, _⟩`. -/
theorem blockColorVec_specialSubset_eq_bridgeVertex {N q n l : ℕ}
    (φ : (shiftGraph N l).Coloring (Fin q))
    (Y : {e : Finset (Fin N) // e.card = n * l + 1}) (i : Fin (n + 1)) :
    blockColorVec φ (specialSubset Y i) =
      Hypergraph.Bridge.bridgeVertex
        (fun j : Fin n ↦ φ (consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l)
          (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega)))
        (fun j : Fin n ↦ φ (consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l + 1)
          (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega)))
        ⟨n - i.1, by omega⟩ := by
  funext j
  rw [blockColorVec_apply, Hypergraph.Bridge.bridgeVertex_apply]
  dsimp only
  split_ifs with hji
  · rw [blockSegment_specialSubset_of_lt Y (by omega)]
  · rw [blockSegment_specialSubset_of_le Y (by omega)]

/-- For `1 ≤ l`, any `q`-coloring `φ` of `shiftGraph N l`, and every `(n * l + 1)`-subset `Y` of
`Fin N`, the color vectors `blockColorVec φ (specialSubset Y i)` (`i : Fin (n + 1)`) form an
`n`-bridge in `Fin n → Fin q`. -/
theorem isBridge_range_blockColorVec_specialSubset {N q n l : ℕ} (hl : 1 ≤ l)
    (φ : (shiftGraph N l).Coloring (Fin q))
    (Y : {e : Finset (Fin N) // e.card = n * l + 1}) :
    Hypergraph.Bridge.IsBridge
      (Set.range (fun i : Fin (n + 1) ↦ blockColorVec φ (specialSubset Y i))) := by
  let a : Fin n → Fin q := fun j ↦ φ (consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l)
    (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega))
  let b : Fin n → Fin q := fun j ↦ φ (consecWindow (Y.1.orderEmbOfFin Y.2) l (j.1 * l + 1)
    (by have h := Nat.mul_le_mul_right l j.2; rw [Nat.succ_mul] at h; omega))
  have hab : ∀ j : Fin n, a j ≠ b j := fun j ↦ by
    have hlt : j.1 * l + l < n * l + 1 := by
      have h := Nat.mul_le_mul_right l j.2
      rw [Nat.succ_mul] at h
      omega
    exact φ.valid (shiftGraph_adj.mpr (Or.inl (shiftDir_consecWindow _ hl hlt)))
  have hrange : Set.range (fun i : Fin (n + 1) ↦ blockColorVec φ (specialSubset Y i)) =
      Hypergraph.Bridge.bridgeSet a b := by
    rw [Hypergraph.Bridge.bridgeSet_def]
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨n - i.1, by omega⟩, (blockColorVec_specialSubset_eq_bridgeVertex φ Y i).symm⟩
    · rintro ⟨m, rfl⟩
      refine ⟨⟨n - m.1, by omega⟩, ?_⟩
      rw [blockColorVec_specialSubset_eq_bridgeVertex]
      congr 1
      exact Fin.ext (by dsimp; omega)
  exact hrange ▸ Hypergraph.Bridge.isBridge_bridgeSet hab

/-- For `1 ≤ l`, any `3`-coloring `φ` of `shiftGraph N l`, and every `(4 * l + 1)`-subset `Y` of
`Fin N`, the five color vectors `blockColorVec φ (specialSubset Y i)` (`i : Fin 5`) form a
`4`-bridge in `Fin 4 → Fin 3`. -/
theorem isBridge_range_blockColorVec_specialSubset_four {N l : ℕ} (hl : 1 ≤ l)
    (φ : (shiftGraph N l).Coloring (Fin 3))
    (Y : {e : Finset (Fin N) // e.card = 4 * l + 1}) :
    Hypergraph.Bridge.IsBridge
      (Set.range (fun i : Fin 5 ↦ blockColorVec φ (specialSubset Y i))) :=
  isBridge_range_blockColorVec_specialSubset hl φ Y

end SpecialSubsetsAndBridges

section MainLowerBounds

/-- For `1 ≤ l`, a `q`-coloring `φ` of `shiftGraph N l`, and a proper `2`-coloring `ψ` of
`bridgeHypergraph q n`, the composite coloring `ψ ∘ blockColorVec φ` is non-monochromatic on the
special `(n * l)`-subsets `specialSubset Y i` (`i : Fin (n + 1)`) of every `(n * l + 1)`-subset
`Y ⊆ Fin N`. -/
theorem exists_not_mono_specialSubset_of_isProperColoring {N q n l : ℕ} (hl : 1 ≤ l)
    (φ : (shiftGraph N l).Coloring (Fin q)) {ψ : (Fin n → Fin q) → Fin 2}
    (hψ : (Hypergraph.Bridge.bridgeHypergraph q n).IsProperColoring ψ)
    (Y : {e : Finset (Fin N) // e.card = n * l + 1}) :
    ∃ i₁ i₂ : Fin (n + 1),
      (ψ ∘ blockColorVec φ) (specialSubset Y i₁) ≠
        (ψ ∘ blockColorVec φ) (specialSubset Y i₂) := by
  have hedge : Set.range (fun i : Fin (n + 1) ↦ blockColorVec φ (specialSubset Y i)) ∈
      (Hypergraph.Bridge.bridgeHypergraph q n).edgeSet :=
    Hypergraph.Bridge.mem_bridgeHypergraph_edgeSet_iff.mpr
      (isBridge_range_blockColorVec_specialSubset hl φ Y)
  obtain ⟨u, ⟨i₁, rfl⟩, v, ⟨i₂, rfl⟩, hne⟩ :=
    (_root_.Hypergraph.isProperColoring_def _ ψ).mp hψ _ hedge
  exact ⟨i₁, i₂, hne⟩

/-- Concrete `n = 4, q = 3` non-monochromaticity on the five special `(4 * l)`-subsets of every
`(4 * l + 1)`-subset `Y ⊆ Fin N` under `wesleyColoring ∘ blockColorVec φ`. -/
theorem exists_not_mono_specialSubset_wesley {N l : ℕ} (hl : 1 ≤ l)
    (φ : (shiftGraph N l).Coloring (Fin 3)) (Y : {e : Finset (Fin N) // e.card = 4 * l + 1}) :
    ∃ i₁ i₂ : Fin 5,
      (Hypergraph.Bridge.wesleyColoring ∘ blockColorVec φ) (specialSubset Y i₁) ≠
        (Hypergraph.Bridge.wesleyColoring ∘ blockColorVec φ) (specialSubset Y i₂) :=
  exists_not_mono_specialSubset_of_isProperColoring hl φ
    Hypergraph.Bridge.isProperColoring_wesleyColoring Y

/-- If `1 ≤ l`, `shiftGraph N l` is `q`-colorable, and `bridgeHypergraph q n` is `2`-colorable,
then `Fin N` does not arrow `(n * l + 1, n * l + 1)` in arity `n * l`. -/
theorem not_isHypergraphRamsey₂_mul_of_isTwoColorable {N q n l : ℕ} (hl : 1 ≤ l)
    (hcol : (shiftGraph N l).Colorable q) (hB : Hypergraph.Bridge.IsTwoColorable q n) :
    ¬ IsHypergraphRamsey₂ (n * l) (Fin N) (n * l + 1) (n * l + 1) := by
  obtain ⟨φ⟩ := hcol
  obtain ⟨ψ, hψ⟩ := (Hypergraph.Bridge.isTwoColorable_def q n).mp hB
  intro hR
  have hcheck : ∀ {c₀ : Fin 2} {Y : Finset (Fin N)},
      Y.card = n * l + 1 → IsUniformMono (n * l) (ψ ∘ blockColorVec φ) c₀ Y → False := by
    intro c₀ Y hYcard hYmono
    let Y' : {e : Finset (Fin N) // e.card = n * l + 1} := ⟨Y, hYcard⟩
    obtain ⟨i₁, i₂, hne⟩ := exists_not_mono_specialSubset_of_isProperColoring hl φ hψ Y'
    have h1 := isUniformMono_iff.mp hYmono (specialSubset Y' i₁).1 (specialSubset Y' i₁).2
      (specialSubset_subset Y' i₁)
    have h2 := isUniformMono_iff.mp hYmono (specialSubset Y' i₂).1 (specialSubset Y' i₂).2
      (specialSubset_subset Y' i₂)
    exact hne (h1.trans h2.symm)
  rcases isHypergraphRamsey₂_iff.mp hR (ψ ∘ blockColorVec φ) with
    ⟨Y, hYcard, hYmono⟩ | ⟨Y, hYcard, hYmono⟩
  · exact hcheck hYcard hYmono
  · exact hcheck hYcard hYmono

/-- **General Bridge Claim (strict form).** Whenever `bridgeHypergraph q n` is `2`-colorable and
`1 ≤ n ≤ k`, `shiftColorMax q (k / n) < hypergraphRamsey₂ k (k + 1) (k + 1)`. -/
theorem shiftColorMax_lt_hypergraphRamsey₂_of_isTwoColorable {q n k : ℕ}
    (hn : 1 ≤ n) (hk : n ≤ k) (hB : Hypergraph.Bridge.IsTwoColorable q n) :
    shiftColorMax q (k / n) < hypergraphRamsey₂ k (k + 1) (k + 1) := by
  have hl : 1 ≤ k / n := Nat.div_pos hk hn
  have hnot : ¬ hypergraphRamsey₂ (n * (k / n)) (n * (k / n) + 1) (n * (k / n) + 1) ≤
      shiftColorMax q (k / n) := by
    rw [hypergraphRamsey₂_le_iff]
    exact not_isHypergraphRamsey₂_mul_of_isTwoColorable hl
      (colorable_shiftGraph_shiftColorMax hl) hB
  exact (not_le.mp hnot).trans_le (hypergraphRamsey₂_diag_mono (Nat.mul_div_le k n))

/-- **General Bridge Claim.** Whenever `bridgeHypergraph q n` is `2`-colorable and `1 ≤ n ≤ k`,
`shiftColorMax q (k / n) ≤ hypergraphRamsey₂ k (k + 1) (k + 1)`. -/
theorem shiftColorMax_le_hypergraphRamsey₂_of_isTwoColorable {q n k : ℕ}
    (hn : 1 ≤ n) (hk : n ≤ k) (hB : Hypergraph.Bridge.IsTwoColorable q n) :
    shiftColorMax q (k / n) ≤ hypergraphRamsey₂ k (k + 1) (k + 1) :=
  (shiftColorMax_lt_hypergraphRamsey₂_of_isTwoColorable hn hk hB).le

/-- **Main Shift-Graph Lower Bound (strict form).** For every `k ≥ 4`,
`shiftColorMax 3 (k / 4) < hypergraphRamsey₂ k (k + 1) (k + 1)`. -/
theorem shiftColorMax_three_lt_hypergraphRamsey₂ {k : ℕ} (hk : 4 ≤ k) :
    shiftColorMax 3 (k / 4) < hypergraphRamsey₂ k (k + 1) (k + 1) :=
  shiftColorMax_lt_hypergraphRamsey₂_of_isTwoColorable (by omega) hk
    Hypergraph.Bridge.isTwoColorable_three_four

/-- **Main Shift-Graph Lower Bound.** For every `k ≥ 4`,
`shiftColorMax 3 (k / 4) ≤ hypergraphRamsey₂ k (k + 1) (k + 1)`. -/
theorem shiftColorMax_three_le_hypergraphRamsey₂ {k : ℕ} (hk : 4 ≤ k) :
    shiftColorMax 3 (k / 4) ≤ hypergraphRamsey₂ k (k + 1) (k + 1) :=
  (shiftColorMax_three_lt_hypergraphRamsey₂ hk).le

/-- **Main Tower Lower Bound.** For every `k ≥ 16`,
`4 * tower (k / 4 - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 1)`. -/
theorem four_mul_tower_le_hypergraphRamsey₂_diag {k : ℕ} (hk : 16 ≤ k) :
    4 * tower (k / 4 - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 1) :=
  (four_mul_tower_le_shiftColorMax_three (by omega)).trans
    (shiftColorMax_three_le_hypergraphRamsey₂ (by omega))

/-- **Main Tower Lower Bound (all `k ≥ 4`).** For every `k ≥ 4`,
`4 * tower (k / 4 - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 1)`. -/
theorem four_mul_tower_le_hypergraphRamsey₂_diag_all {k : ℕ} (hk : 4 ≤ k) :
    4 * tower (k / 4 - 3) 2 ≤ hypergraphRamsey₂ k (k + 1) (k + 1) := by
  rcases le_or_gt 16 k with hk16 | hk16
  · exact four_mul_tower_le_hypergraphRamsey₂_diag hk16
  · have h0 : k / 4 - 3 = 0 := by omega
    have hlt := shiftColorMax_three_lt_hypergraphRamsey₂ hk
    have h3 : 3 ≤ shiftColorMax 3 (k / 4) := by
      simpa [shiftColorMax_one] using shiftColorMax_mono_right (q := 3) le_rfl (by omega)
    rw [h0, tower_zero, mul_one]
    omega

/-- Concrete intended-domain inhabitation witness at `k = 16` (`l = 4`, `n = 4`, `q = 3`):
`(shiftGraph 16 4).Colorable 3` and `IsTwoColorable 3 4` jointly hold, yielding
`¬ IsHypergraphRamsey₂ 16 (Fin 16) 17 17`, `16 ≤ shiftColorMax 3 4 < hypergraphRamsey₂ 16 17 17`,
and `8 ≤ hypergraphRamsey₂ 16 17 17`. -/
theorem exists_intended_domain_witness_sixteen :
    (shiftGraph 16 4).Colorable 3 ∧
      Hypergraph.Bridge.IsTwoColorable 3 4 ∧
      ¬ IsHypergraphRamsey₂ 16 (Fin 16) 17 17 ∧
      16 ≤ shiftColorMax 3 4 ∧
      shiftColorMax 3 4 < hypergraphRamsey₂ 16 17 17 ∧
      8 ≤ hypergraphRamsey₂ 16 17 17 := by
  have h16 : 16 ≤ shiftColorMax 3 4 := by
    simpa [tower_two_two] using four_mul_tower_sub_two_le_shiftColorMax_three (k := 4) le_rfl
  have hcol : (shiftGraph 16 4).Colorable 3 := (le_shiftColorMax_iff (by omega)).mp h16
  have hlt : shiftColorMax 3 4 < hypergraphRamsey₂ 16 17 17 :=
    shiftColorMax_three_lt_hypergraphRamsey₂ (k := 16) (by omega)
  have h8 : 8 ≤ hypergraphRamsey₂ 16 17 17 := by
    simpa [tower_one] using four_mul_tower_le_hypergraphRamsey₂_diag (k := 16) le_rfl
  refine ⟨hcol, Hypergraph.Bridge.isTwoColorable_three_four, ?_, h16, hlt, h8⟩
  exact not_isHypergraphRamsey₂_mul_of_isTwoColorable (by omega) hcol
    Hypergraph.Bridge.isTwoColorable_three_four

end MainLowerBounds

end Finset.RamseyLowerBound

end Papers.«arxiv_2412_16637»
