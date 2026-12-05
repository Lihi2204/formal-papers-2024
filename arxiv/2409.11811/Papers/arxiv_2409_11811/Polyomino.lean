module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import Papers.arxiv_2409_11811.DeterministicRecurrence

/-!
# Parallelogram Polyominoes and the Dukes–Le Borgne Bijection

Lattice paths with North and East steps, parallelogram polyominoes $\mathrm{ParaPoly}_{M, N}$,
the Dukes–Le Borgne bijection
$\Phi : \mathrm{DetSortedRec}_{m, n} \simeq \mathrm{ParaPoly}_{m + 1, n}$, the level-area
identity $\mathrm{level}(c) = \mathrm{Area}(\Phi(c)) - m - n$, and concrete polyomino
verification on $K_{4, 3}^0$.

## Main declarations

- `NEStep`, `NEPath`, `NEPath.coords`, `NEPath.eastHeights`, `NEPath.northAbscissas`,
  `NEPath.lt_eastHeights_iff_northAbscissas_le`, `NEPath.sum_eastHeights_add_sum_northAbscissas`:
  $\{N, E\}$ lattice paths from $(0, 0)$ to $(M, N)$, East-step heights, North-step abscissas,
  Galois duality, and the area double-counting identity.
- `ParallelogramPolyomino`, `ParallelogramPolyomino.area`, `strict_above_iff_le_and_coords_ne`,
  `strict_above_iff_boundary_and_sep`: parallelogram polyominoes $\mathrm{ParaPoly}_{M, N}$,
  enclosed area, and exact interior non-intersection criteria.
- `dukesLeBorgneEquiv`, `level_eq_area_dukesLeBorgneEquiv`: Dukes–Le Borgne bijection
  $\Phi : \mathrm{DetSortedRec}_{m, n} \simeq \mathrm{ParaPoly}_{m + 1, n}$ and the level-area
  identity $\mathrm{level}(c) = \mathrm{Area}(\Phi(c)) - m - n$.
- `fig5Polyomino`, `fig5DetSortedRec`, `fig5_dukesLeBorgne_properties`: concrete verification on
  $K_{4, 3}^0$ and $\mathrm{ParaPoly}_{5, 3}$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  - `\label{subsec:para_poly}`,
    `\label{ex:config_to_poly}`: `NEStep`, `NEPath`, `ParallelogramPolyomino`,
    `dukesLeBorgneEquiv`, `level_eq_area_dukesLeBorgneEquiv`, `fig5Polyomino`, `fig5DetSortedRec`,
    `fig5_dukesLeBorgne_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Lattice paths with North and East steps -/

section LatticePaths

/-- Elementary lattice steps $N = (0, 1)$ and $E = (1, 0)$ in $\mathbb{N} \times \mathbb{N}$. -/
inductive NEStep : Type
  /-- North step $N = (0, 1)$. -/
  | north : NEStep
  /-- East step $E = (1, 0)$. -/
  | east : NEStep
  deriving DecidableEq, Repr

/-- `Fintype` instance on `NEStep`. -/
instance instFintypeNEStep : Fintype NEStep where
  elems := ⟨[NEStep.north, NEStep.east], by decide⟩
  complete s := by cases s <;> simp

/-- Coordinate displacement `(dx, dy)` of an `NEStep`. -/
def NEStep.delta : NEStep → ℕ × ℕ
  | .north => (0, 1)
  | .east => (1, 0)

@[simp, grind =] theorem NEStep.delta_north : NEStep.north.delta = (0, 1) := rfl
@[simp, grind =] theorem NEStep.delta_east : NEStep.east.delta = (1, 0) := rfl

/-- An $\{N, E\}$ lattice path from $(0, 0)$ to $(M, N)$, represented by its step sequence of
length $M + N$ containing exactly $M$ East steps (and hence $N$ North steps). -/
@[ext] structure NEPath (M N : ℕ) : Type where
  /-- Sequence of $M + N$ steps in `{.north, .east}`. -/
  steps : Fin (M + N) → NEStep
  /-- Total number of East steps equals $M$. -/
  card_east : (Finset.univ.filter fun t : Fin (M + N) ↦ steps t = .east).card = M
  deriving DecidableEq

/-- Computable `Fintype` instance on `NEPath M N`. -/
instance instFintypeNEPath (M N : ℕ) : Fintype (NEPath M N) :=
  Fintype.ofEquiv
    {s : Fin (M + N) → NEStep //
      (Finset.univ.filter fun t : Fin (M + N) ↦ s t = .east).card = M}
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun P ↦ ⟨P.steps, P.card_east⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every `P : NEPath M N` contains exactly `N` North steps. -/
theorem NEPath.card_north {M N : ℕ} (P : NEPath M N) :
    (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .north).card = N := by
  have hdisj : Disjoint (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .east)
      (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .north) :=
    Finset.disjoint_left.mpr fun t h₁ h₂ ↦ by
      have he := (Finset.mem_filter.mp h₁).2
      have hn := (Finset.mem_filter.mp h₂).2
      rw [he] at hn
      cases hn
  have hpart : (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .east).card +
      (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .north).card = M + N := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .east) ∪
        (Finset.univ.filter fun t : Fin (M + N) ↦ P.steps t = .north) = Finset.univ := by
      ext t
      cases h : P.steps t <;> simp [h]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have he := P.card_east
  omega

/-- Lattice point `(x_t, y_t)` visited by `P : NEPath M N` after `t : Fin (M + N + 1)` steps. -/
def NEPath.coords {M N : ℕ} (P : NEPath M N) (t : Fin (M + N + 1)) : ℕ × ℕ :=
  ((Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .east).card,
   (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .north).card)

theorem NEPath.coords_def {M N : ℕ} (P : NEPath M N) (t : Fin (M + N + 1)) :
    P.coords t =
      ((Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .east).card,
       (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .north).card) := rfl

/-- Every `NEPath M N` starts at `(0, 0)`. -/
@[simp, grind =] theorem NEPath.coords_zero {M N : ℕ} (P : NEPath M N) :
    P.coords 0 = (0, 0) := by simp [NEPath.coords]

/-- Every `NEPath M N` ends at `(M, N)`. -/
@[simp, grind =] theorem NEPath.coords_last {M N : ℕ} (P : NEPath M N) :
    P.coords (Fin.last (M + N)) = (M, N) := by
  have he : (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < M + N ∧ P.steps s = .east) =
      Finset.univ.filter (fun s : Fin (M + N) ↦ P.steps s = .east) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right s.2
  have hn : (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < M + N ∧ P.steps s = .north) =
      Finset.univ.filter (fun s : Fin (M + N) ↦ P.steps s = .north) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right s.2
  simp only [NEPath.coords, Fin.val_last]
  rw [he, hn, P.card_east, P.card_north]

/-- One-step coordinate transition along `P.steps t`. -/
theorem NEPath.coords_succ {M N : ℕ} (P : NEPath M N) (t : Fin (M + N)) :
    P.coords t.succ =
      ((P.coords t.castSucc).1 + (P.steps t).delta.1,
       (P.coords t.castSucc).2 + (P.steps t).delta.2) := by
  have hsplit : ∀ st : NEStep,
      (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 + 1 ∧ P.steps s = st) =
        if P.steps t = st then
          insert t (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = st)
        else Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = st := by
    intro st
    split_ifs with hst
    · ext s
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, heq⟩ ↦ if h : s.1 = t.1 then Or.inl (Fin.ext h) else Or.inr ⟨by omega, heq⟩,
        ?_⟩
      rintro (rfl | ⟨hlt, heq⟩)
      · exact ⟨Nat.lt_succ_self _, hst⟩
      · exact ⟨by omega, heq⟩
    · ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hlt, heq⟩ ↦ ⟨by
          have hne : s.1 ≠ t.1 := fun h ↦ hst (Fin.ext h ▸ heq)
          omega, heq⟩, fun ⟨hlt, heq⟩ ↦ ⟨by omega, heq⟩⟩
  ext <;> simp only [NEPath.coords, Fin.val_succ, Fin.val_castSucc]
  · rw [hsplit .east]
    cases h : P.steps t <;> simp [h, Finset.card_insert_of_notMem]
  · rw [hsplit .north]
    cases h : P.steps t <;> simp [h, Finset.card_insert_of_notMem]

/-- At step `t`, the coordinates `(x_t, y_t)` of `P : NEPath M N` satisfy `x_t + y_t = t`. -/
@[simp, grind =] theorem NEPath.fst_add_snd_coords {M N : ℕ} (P : NEPath M N)
    (t : Fin (M + N + 1)) : (P.coords t).1 + (P.coords t).2 = t.1 := by
  have hdisj : Disjoint
      (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .east)
      (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .north) :=
    Finset.disjoint_left.mpr fun s h₁ h₂ ↦ by
      have he := (Finset.mem_filter.mp h₁).2.2
      have hn := (Finset.mem_filter.mp h₂).2.2
      rw [he] at hn
      cases hn
  simp only [NEPath.coords]
  rw [← Finset.card_union_of_disjoint hdisj]
  have hun : (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .east) ∪
      (Finset.univ.filter fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .north) =
        Finset.univ.filter (fun s : Fin (M + N) ↦ s.1 < t.1) := by
    ext s
    cases h : P.steps s <;> simp [h]
  rw [hun, card_fin_filter_lt (Nat.le_of_lt_succ t.2)]

/-- Both coordinates of `P.coords` are monotone along the path. -/
theorem NEPath.coords_mono {M N : ℕ} (P : NEPath M N) {t₁ t₂ : Fin (M + N + 1)}
    (ht : t₁ ≤ t₂) : (P.coords t₁).1 ≤ (P.coords t₂).1 ∧ (P.coords t₁).2 ≤ (P.coords t₂).2 := by
  have ht_val : t₁.1 ≤ t₂.1 := ht
  refine ⟨?_, ?_⟩
  · simp only [NEPath.coords]
    exact Finset.card_le_card fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.1.trans_le ht_val, hs.2⟩
  · simp only [NEPath.coords]
    exact Finset.card_le_card fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.1.trans_le ht_val, hs.2⟩

/-- Order-preserving index of the `(x + 1)`-th East step of `P : NEPath M N`. -/
def NEPath.eastStepIndex {M N : ℕ} (P : NEPath M N) : Fin M ↪o Fin (M + N) :=
  (Finset.univ.filter fun s : Fin (M + N) ↦ P.steps s = .east).orderEmbOfFin P.card_east

theorem NEPath.eastStepIndex_def {M N : ℕ} (P : NEPath M N) :
    P.eastStepIndex =
      (Finset.univ.filter fun s : Fin (M + N) ↦ P.steps s = .east).orderEmbOfFin P.card_east := rfl

/-- Height ($y$-coordinate) of the `(x + 1)`-th East step of `P : NEPath M N`. -/
def NEPath.eastHeights {M N : ℕ} (P : NEPath M N) (x : Fin M) : ℕ :=
  (P.coords (P.eastStepIndex x).castSucc).2

theorem NEPath.eastHeights_def {M N : ℕ} (P : NEPath M N) (x : Fin M) :
    P.eastHeights x = (P.coords (P.eastStepIndex x).castSucc).2 := rfl

/-- Order-preserving index of the `(y + 1)`-th North step of `P : NEPath M N`. -/
def NEPath.northStepIndex {M N : ℕ} (P : NEPath M N) : Fin N ↪o Fin (M + N) :=
  (Finset.univ.filter fun s : Fin (M + N) ↦ P.steps s = .north).orderEmbOfFin P.card_north

theorem NEPath.northStepIndex_def {M N : ℕ} (P : NEPath M N) :
    P.northStepIndex =
      (Finset.univ.filter fun s : Fin (M + N) ↦ P.steps s = .north).orderEmbOfFin
        P.card_north := rfl

/-- Abscissa ($x$-coordinate) of the `(y + 1)`-th North step of `P : NEPath M N`. -/
def NEPath.northAbscissas {M N : ℕ} (P : NEPath M N) (y : Fin N) : ℕ :=
  (P.coords (P.northStepIndex y).castSucc).1

theorem NEPath.northAbscissas_def {M N : ℕ} (P : NEPath M N) (y : Fin N) :
    P.northAbscissas y = (P.coords (P.northStepIndex y).castSucc).1 := rfl

private theorem card_filter_lt_orderEmbOfFin {k L : ℕ} {S : Finset (Fin L)} (hS : S.card = k)
    (x : Fin k) : (S.filter fun s ↦ s < S.orderEmbOfFin hS x).card = x.1 := by
  have hmap : (Finset.univ.filter fun r : Fin k ↦ r < x).map (S.orderEmbOfFin hS).toEmbedding =
      S.filter (fun s ↦ s < S.orderEmbOfFin hS x) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨r, hrx, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS r, (S.orderEmbOfFin hS).strictMono hrx⟩
    · rintro ⟨hsS, hslt⟩
      have hmem : s ∈ Finset.map (S.orderEmbOfFin hS).toEmbedding Finset.univ := by simpa using hsS
      rcases Finset.mem_map.mp hmem with ⟨r, -, rfl⟩
      exact ⟨r, (S.orderEmbOfFin hS).lt_iff_lt.mp hslt, rfl⟩
  rw [← hmap, Finset.card_map, card_fin_filter_lt_fin]

/-- At the `(x + 1)`-th East step of `P`, its $x$-coordinate is `x.1` and hence its step index is
`x.1 + P.eastHeights x`. -/
theorem NEPath.eastStepIndex_val {M N : ℕ} (P : NEPath M N) (x : Fin M) :
    (P.eastStepIndex x).1 = x.1 + P.eastHeights x := by
  have hx : (P.coords (P.eastStepIndex x).castSucc).1 = x.1 := by
    simp only [NEPath.coords, Fin.val_castSucc]
    have hfilt : (Finset.univ.filter fun s : Fin (M + N) ↦
        s.1 < (P.eastStepIndex x).1 ∧ P.steps s = .east) =
          (Finset.univ.filter fun s : Fin (M + N) ↦ P.steps s = .east).filter
            (fun s ↦ s < P.eastStepIndex x) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      tauto
    rw [hfilt]
    exact card_filter_lt_orderEmbOfFin P.card_east x
  have hsum := P.fst_add_snd_coords (P.eastStepIndex x).castSucc
  rw [hx, Fin.val_castSucc] at hsum
  exact hsum.symm

/-- Symmetrically, at the `(y + 1)`-th North step of `P`, its $y$-coordinate is `y.1` and its step
index is `P.northAbscissas y + y.1`. -/
theorem NEPath.northStepIndex_val {M N : ℕ} (P : NEPath M N) (y : Fin N) :
    (P.northStepIndex y).1 = P.northAbscissas y + y.1 := by
  have hy : (P.coords (P.northStepIndex y).castSucc).2 = y.1 := by
    simp only [NEPath.coords, Fin.val_castSucc]
    have hfilt : (Finset.univ.filter fun s : Fin (M + N) ↦
        s.1 < (P.northStepIndex y).1 ∧ P.steps s = .north) =
          (Finset.univ.filter fun s : Fin (M + N) ↦ P.steps s = .north).filter
            (fun s ↦ s < P.northStepIndex y) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      tauto
    rw [hfilt]
    exact card_filter_lt_orderEmbOfFin P.card_north y
  have hsum := P.fst_add_snd_coords (P.northStepIndex y).castSucc
  rw [hy, Fin.val_castSucc] at hsum
  exact hsum.symm

/-- `P.eastHeights` is weakly increasing (`Monotone`) and bounded above by `N`. -/
theorem NEPath.eastHeights_monotone_and_le {M N : ℕ} (P : NEPath M N) :
    Monotone P.eastHeights ∧ ∀ x : Fin M, P.eastHeights x ≤ N := by
  refine ⟨fun x₁ x₂ hx ↦ (P.coords_mono (Fin.castSucc_le_castSucc_iff.mpr
      (P.eastStepIndex.monotone hx))).2, fun x ↦ ?_⟩
  simpa [NEPath.eastHeights] using (P.coords_mono (Fin.le_last (P.eastStepIndex x).castSucc)).2

/-- `P.northAbscissas` is weakly increasing (`Monotone`) and bounded above by `M`. -/
theorem NEPath.northAbscissas_monotone_and_le {M N : ℕ} (P : NEPath M N) :
    Monotone P.northAbscissas ∧ ∀ y : Fin N, P.northAbscissas y ≤ M := by
  refine ⟨fun y₁ y₂ hy ↦ (P.coords_mono (Fin.castSucc_le_castSucc_iff.mpr
      (P.northStepIndex.monotone hy))).1, fun y ↦ ?_⟩
  simpa [NEPath.northAbscissas] using (P.coords_mono (Fin.le_last (P.northStepIndex y).castSucc)).1

/-- Exact coordinate formula for `(P.coords t).1` in terms of `P.eastHeights`. -/
theorem NEPath.coords_fst_eq_card_eastHeights {M N : ℕ} (P : NEPath M N)
    (t : Fin (M + N + 1)) :
    (P.coords t).1 =
      (Finset.univ.filter fun x : Fin M ↦ x.1 + P.eastHeights x < t.1).card := by
  simp only [NEPath.coords]
  have hmap : (Finset.univ.filter fun x : Fin M ↦ x.1 + P.eastHeights x < t.1).map
      P.eastStepIndex.toEmbedding =
        Finset.univ.filter (fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .east) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨P.eastStepIndex_val x ▸ hx,
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.card_east x)).2⟩
    · rintro ⟨hst, hse⟩
      have hmem : s ∈ Finset.map P.eastStepIndex.toEmbedding Finset.univ := by
        simpa [NEPath.eastStepIndex] using hse
      rcases Finset.mem_map.mp hmem with ⟨x, -, rfl⟩
      exact ⟨x, P.eastStepIndex_val x ▸ hst, rfl⟩
  rw [← hmap, Finset.card_map]

/-- Exact coordinate formula for `(P.coords t).2` in terms of `P.northAbscissas`. -/
theorem NEPath.coords_snd_eq_card_northAbscissas {M N : ℕ} (P : NEPath M N)
    (t : Fin (M + N + 1)) :
    (P.coords t).2 =
      (Finset.univ.filter fun y : Fin N ↦ P.northAbscissas y + y.1 < t.1).card := by
  simp only [NEPath.coords]
  have hmap : (Finset.univ.filter fun y : Fin N ↦ P.northAbscissas y + y.1 < t.1).map
      P.northStepIndex.toEmbedding =
        Finset.univ.filter (fun s : Fin (M + N) ↦ s.1 < t.1 ∧ P.steps s = .north) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨P.northStepIndex_val y ▸ hy,
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.card_north y)).2⟩
    · rintro ⟨hst, hsn⟩
      have hmem : s ∈ Finset.map P.northStepIndex.toEmbedding Finset.univ := by
        simpa [NEPath.northStepIndex] using hsn
      rcases Finset.mem_map.mp hmem with ⟨y, -, rfl⟩
      exact ⟨y, P.northStepIndex_val y ▸ hst, rfl⟩
  rw [← hmap, Finset.card_map]

/-- Construct an `NEPath M N` from any monotone height profile `h : Fin M → ℕ` bounded by `N`. -/
def NEPath.ofEastHeights {M N : ℕ} (h : Fin M → ℕ) (hmono : Monotone h)
    (hle : ∀ x : Fin M, h x ≤ N) : NEPath M N where
  steps t := if ∃ x : Fin M, x.1 + h x = t.1 then .east else .north
  card_east := by
    let emb : Fin M ↪ Fin (M + N) :=
      { toFun := fun x ↦ ⟨x.1 + h x, by
          have := hle x
          omega⟩
        inj' := fun x₁ x₂ heq ↦ by
          have hv : x₁.1 + h x₁ = x₂.1 + h x₂ := Fin.mk.inj heq
          rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
          · have := hmono hlt.le
            have : x₁.1 < x₂.1 := hlt
            omega
          · rfl
          · have := hmono hgt.le
            have : x₂.1 < x₁.1 := hgt
            omega }
    have hfilt : (Finset.univ.filter fun t : Fin (M + N) ↦
        (if ∃ x : Fin M, x.1 + h x = t.1 then NEStep.east else .north) = .east) =
          Finset.univ.map emb := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      split_ifs with hex
      · rcases hex with ⟨x, hx⟩
        exact ⟨fun _ ↦ ⟨x, Fin.ext hx⟩, fun _ ↦ rfl⟩
      · constructor
        · intro h
          cases h
        · rintro ⟨x, hx⟩
          exact False.elim (hex ⟨x, congrArg Fin.val hx⟩)
    rw [hfilt, Finset.card_map, Finset.card_fin]

/-- Construct an `NEPath M N` from any monotone North-step abscissa profile `a : Fin N → ℕ` bounded
by `M`. -/
def NEPath.ofNorthAbscissas {M N : ℕ} (a : Fin N → ℕ) (hmono : Monotone a)
    (hle : ∀ y : Fin N, a y ≤ M) : NEPath M N where
  steps t := if ∃ y : Fin N, a y + y.1 = t.1 then .north else .east
  card_east := by
    let emb : Fin N ↪ Fin (M + N) :=
      { toFun := fun y ↦ ⟨a y + y.1, by
          have := hle y
          omega⟩
        inj' := fun y₁ y₂ heq ↦ by
          have hv : a y₁ + y₁.1 = a y₂ + y₂.1 := Fin.mk.inj heq
          rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
          · have := hmono hlt.le
            have : y₁.1 < y₂.1 := hlt
            omega
          · rfl
          · have := hmono hgt.le
            have : y₂.1 < y₁.1 := hgt
            omega }
    have hnorth : (Finset.univ.filter fun t : Fin (M + N) ↦
        (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .north) =
          Finset.univ.map emb := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      split_ifs with hex
      · rcases hex with ⟨y, hy⟩
        exact ⟨fun _ ↦ ⟨y, Fin.ext hy⟩, fun _ ↦ rfl⟩
      · constructor
        · intro h
          cases h
        · rintro ⟨y, hy⟩
          exact False.elim (hex ⟨y, congrArg Fin.val hy⟩)
    have hdisj : Disjoint
        (Finset.univ.filter fun t : Fin (M + N) ↦
          (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .east)
        (Finset.univ.filter fun t : Fin (M + N) ↦
          (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .north) :=
      Finset.disjoint_left.mpr fun t h₁ h₂ ↦ by
        have he := (Finset.mem_filter.mp h₁).2
        have hn := (Finset.mem_filter.mp h₂).2
        rw [he] at hn
        cases hn
    have hcompl : (Finset.univ.filter fun t : Fin (M + N) ↦
        (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .east).card +
        (Finset.univ.filter fun t : Fin (M + N) ↦
          (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .north).card =
        M + N := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : (Finset.univ.filter fun t : Fin (M + N) ↦
          (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .east) ∪
          (Finset.univ.filter fun t : Fin (M + N) ↦
            (if ∃ y : Fin N, a y + y.1 = t.1 then NEStep.north else .east) = .north) =
          Finset.univ := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        split_ifs <;> simp
      rw [hun, Finset.card_univ, Fintype.card_fin]
    rw [hnorth, Finset.card_map, Finset.card_fin] at hcompl
    omega

@[simp] theorem NEPath.eastHeights_ofEastHeights {M N : ℕ} (h : Fin M → ℕ) (hmono : Monotone h)
    (hle : ∀ x : Fin M, h x ≤ N) :
    (NEPath.ofEastHeights h hmono hle).eastHeights = h := by
  let P := NEPath.ofEastHeights h hmono hle
  let e : Fin M ↪o Fin (M + N) :=
    OrderEmbedding.ofStrictMono (fun x ↦ ⟨x.1 + h x, by
        have := hle x
        omega⟩)
      (fun x₁ x₂ hlt ↦ by
        have h1 := hmono hlt.le
        have h2 : x₁.1 < x₂.1 := hlt
        exact Fin.mk_lt_of_lt_val (by
          dsimp
          omega))
  have hrange : ∀ x : Fin M,
      e x ∈ Finset.univ.filter (fun s : Fin (M + N) ↦ P.steps s = .east) := fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, NEPath.ofEastHeights, e]
    split_ifs with h_ex
    · rfl
    · exact False.elim (h_ex ⟨x, rfl⟩)
  have hemb : ⇑P.eastStepIndex = ⇑e :=
    (Finset.orderEmbOfFin_unique P.card_east hrange e.strictMono).symm
  funext x
  have hval := P.eastStepIndex_val x
  have hex : (P.eastStepIndex x).1 = (e x).1 := congrArg Fin.val (congrFun hemb x)
  have he_val : (e x).1 = x.1 + h x := rfl
  change P.eastHeights x = h x
  omega

@[simp] theorem NEPath.ofEastHeights_eastHeights {M N : ℕ} (P : NEPath M N) :
    NEPath.ofEastHeights P.eastHeights P.eastHeights_monotone_and_le.1
      P.eastHeights_monotone_and_le.2 = P := by
  ext t
  simp only [NEPath.ofEastHeights]
  split_ifs with hex
  · rcases hex with ⟨x, hx⟩
    rw [show t = P.eastStepIndex x from Fin.ext (hx.symm.trans (P.eastStepIndex_val x).symm)]
    exact ((Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.card_east x)).2).symm
  · cases hst : P.steps t with
    | north => rfl
    | east =>
      have hmem : t ∈ Finset.map P.eastStepIndex.toEmbedding Finset.univ := by
        simpa [NEPath.eastStepIndex] using hst
      rcases Finset.mem_map.mp hmem with ⟨x, -, rfl⟩
      exact False.elim (hex ⟨x, (P.eastStepIndex_val x).symm⟩)

@[simp] theorem NEPath.northAbscissas_ofNorthAbscissas {M N : ℕ} (a : Fin N → ℕ)
    (hmono : Monotone a) (hle : ∀ y : Fin N, a y ≤ M) :
    (NEPath.ofNorthAbscissas a hmono hle).northAbscissas = a := by
  let P := NEPath.ofNorthAbscissas a hmono hle
  let e : Fin N ↪o Fin (M + N) :=
    OrderEmbedding.ofStrictMono (fun y ↦ ⟨a y + y.1, by
        have := hle y
        omega⟩)
      (fun y₁ y₂ hlt ↦ by
        have h1 := hmono hlt.le
        have h2 : y₁.1 < y₂.1 := hlt
        exact Fin.mk_lt_of_lt_val (by
          dsimp
          omega))
  have hrange : ∀ y : Fin N,
      e y ∈ Finset.univ.filter (fun s : Fin (M + N) ↦ P.steps s = .north) := fun y ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, NEPath.ofNorthAbscissas, e]
    split_ifs with h_ex
    · rfl
    · exact False.elim (h_ex ⟨y, rfl⟩)
  have hemb : ⇑P.northStepIndex = ⇑e :=
    (Finset.orderEmbOfFin_unique P.card_north hrange e.strictMono).symm
  funext y
  have hval := P.northStepIndex_val y
  have hyx : (P.northStepIndex y).1 = (e y).1 := congrArg Fin.val (congrFun hemb y)
  have he_val : (e y).1 = a y + y.1 := rfl
  change P.northAbscissas y = a y
  omega

@[simp] theorem NEPath.ofNorthAbscissas_northAbscissas {M N : ℕ} (P : NEPath M N) :
    NEPath.ofNorthAbscissas P.northAbscissas P.northAbscissas_monotone_and_le.1
      P.northAbscissas_monotone_and_le.2 = P := by
  ext t
  simp only [NEPath.ofNorthAbscissas]
  split_ifs with hex
  · rcases hex with ⟨y, hy⟩
    rw [show t = P.northStepIndex y from Fin.ext (hy.symm.trans (P.northStepIndex_val y).symm)]
    exact ((Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.card_north y)).2).symm
  · cases hst : P.steps t with
    | east => rfl
    | north =>
      have hmem : t ∈ Finset.map P.northStepIndex.toEmbedding Finset.univ := by
        simpa [NEPath.northStepIndex] using hst
      rcases Finset.mem_map.mp hmem with ⟨y, -, rfl⟩
      exact False.elim (hex ⟨y, (P.northStepIndex_val y).symm⟩)

/-- **Galois duality between `northAbscissas` and `eastHeights`** on `P : NEPath M N`:
for every `x : Fin M` and `y : Fin N`, `y.1 < P.eastHeights x ↔ P.northAbscissas y ≤ x.1`. -/
theorem NEPath.lt_eastHeights_iff_northAbscissas_le {M N : ℕ} (P : NEPath M N)
    (x : Fin M) (y : Fin N) :
    y.1 < P.eastHeights x ↔ P.northAbscissas y ≤ x.1 := by
  have he := P.eastStepIndex_val x
  have hn := P.northStepIndex_val y
  have hy_c : (P.coords (P.northStepIndex y).castSucc).2 = y.1 := by
    have hsum := P.fst_add_snd_coords (P.northStepIndex y).castSucc
    rw [Fin.val_castSucc, hn] at hsum
    change P.northAbscissas y + (P.coords (P.northStepIndex y).castSucc).2 =
      P.northAbscissas y + y.1 at hsum
    omega
  have hx_c : (P.coords (P.eastStepIndex x).castSucc).1 = x.1 := by
    have hsum := P.fst_add_snd_coords (P.eastStepIndex x).castSucc
    rw [Fin.val_castSucc, he] at hsum
    change (P.coords (P.eastStepIndex x).castSucc).1 + P.eastHeights x =
      x.1 + P.eastHeights x at hsum
    omega
  have h1_e : P.steps (P.eastStepIndex x) = .east :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.card_east x)).2
  have h2_n : P.steps (P.northStepIndex y) = .north :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.card_north y)).2
  have hdisj : P.eastStepIndex x ≠ P.northStepIndex y := fun h ↦ by
    rw [h, h2_n] at h1_e
    cases h1_e
  constructor
  · intro hlt
    rcases lt_or_gt_of_ne hdisj with hEN | hNE
    · have hcoord := (P.coords_mono (t₁ := (P.eastStepIndex x).succ)
        (t₂ := (P.northStepIndex y).castSucc) hEN).2
      have hs := congrArg Prod.snd (P.coords_succ (P.eastStepIndex x))
      rw [h1_e, NEStep.delta_east] at hs
      change (P.coords (P.eastStepIndex x).succ).2 ≤
        (P.coords (P.northStepIndex y).castSucc).2 at hcoord
      have h_eh : (P.coords (P.eastStepIndex x).castSucc).2 = P.eastHeights x := rfl
      rw [hs, h_eh, hy_c] at hcoord
      omega
    · have hcoord := (P.coords_mono (t₁ := (P.northStepIndex y).castSucc)
        (t₂ := (P.eastStepIndex x).castSucc) (Fin.castSucc_le_castSucc_iff.mpr hNE.le)).1
      rwa [hx_c] at hcoord
  · intro hle
    rcases lt_or_gt_of_ne hdisj with hEN | hNE
    · have hcoord := (P.coords_mono (t₁ := (P.eastStepIndex x).succ)
        (t₂ := (P.northStepIndex y).castSucc) hEN).1
      have hs := congrArg Prod.fst (P.coords_succ (P.eastStepIndex x))
      rw [h1_e, NEStep.delta_east, hx_c] at hs
      change (P.coords (P.eastStepIndex x).succ).1 ≤ P.northAbscissas y at hcoord
      rw [hs] at hcoord
      omega
    · have hcoord := (P.coords_mono (t₁ := (P.northStepIndex y).succ)
        (t₂ := (P.eastStepIndex x).castSucc) hNE).2
      have hs := congrArg Prod.snd (P.coords_succ (P.northStepIndex y))
      rw [h2_n, NEStep.delta_north, hy_c] at hs
      change (P.coords (P.northStepIndex y).succ).2 ≤ P.eastHeights x at hcoord
      rw [hs] at hcoord
      omega

/-- Double-counting identity for any `P : NEPath M N`: the sum of East-step heights plus the sum
of North-step abscissas equals `M * N`. -/
theorem NEPath.sum_eastHeights_add_sum_northAbscissas {M N : ℕ} (P : NEPath M N) :
    (∑ x : Fin M, P.eastHeights x) + (∑ y : Fin N, P.northAbscissas y) = M * N := by
  have he : ∀ x : Fin M, P.eastHeights x =
      ∑ y : Fin N, if y.1 < P.eastHeights x then 1 else 0 := fun x ↦ by
    rw [← Finset.card_filter]
    exact (card_fin_filter_lt (P.eastHeights_monotone_and_le.2 x)).symm
  have hn : ∀ y : Fin N, P.northAbscissas y =
      ∑ x : Fin M, if x.1 < P.northAbscissas y then 1 else 0 := fun y ↦ by
    rw [← Finset.card_filter]
    exact (card_fin_filter_lt (P.northAbscissas_monotone_and_le.2 y)).symm
  have hlhs1 : ∑ x : Fin M, P.eastHeights x =
      ∑ x : Fin M, ∑ y : Fin N, if y.1 < P.eastHeights x then 1 else 0 :=
    Finset.sum_congr rfl fun x _ ↦ he x
  have hlhs2 : ∑ y : Fin N, P.northAbscissas y =
      ∑ y : Fin N, ∑ x : Fin M, if x.1 < P.northAbscissas y then 1 else 0 :=
    Finset.sum_congr rfl fun y _ ↦ hn y
  rw [hlhs1, hlhs2]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun y : Fin N ↦ fun x : Fin M ↦ if x.1 < P.northAbscissas y then 1 else 0),
    ← Finset.sum_add_distrib]
  have hrow : ∀ x : Fin M,
      ((∑ y : Fin N, if y.1 < P.eastHeights x then 1 else 0) +
       (∑ y : Fin N, if x.1 < P.northAbscissas y then 1 else 0)) = N := fun x ↦ by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ y : Fin N,
        (if y.1 < P.eastHeights x then 1 else 0) +
          (if x.1 < P.northAbscissas y then 1 else 0) = 1 := fun y ↦ by
      by_cases h : P.northAbscissas y ≤ x.1
      · have h1 : y.1 < P.eastHeights x := (P.lt_eastHeights_iff_northAbscissas_le x y).mpr h
        have h2 : ¬ x.1 < P.northAbscissas y := not_lt.mpr h
        simp [h1, h2]
      · have h1 : ¬ y.1 < P.eastHeights x :=
          fun hc ↦ h ((P.lt_eastHeights_iff_northAbscissas_le x y).mp hc)
        have h2 : x.1 < P.northAbscissas y := not_le.mp h
        simp [h1, h2]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end LatticePaths

/-! ### 2. Parallelogram polyominoes and the Dukes–Le Borgne bijection -/

section Polyomino

/-- A **parallelogram polyomino** $P = P(\mathcal{U}, \mathcal{L}) \in \mathrm{ParaPoly}_{M, N}$
with bounding box $[0, M] \times [0, N]$ consists of an upper $\{N, E\}$ path $\mathcal{U}$ and a
lower $\{N, E\}$ path $\mathcal{L}$ from $(0, 0)$ to $(M, N)$ such that $\mathcal{U}$ lies strictly
above $\mathcal{L}$ at every interior step $1 \le t < M + N$. -/
@[ext] structure ParallelogramPolyomino (M N : ℕ) : Type where
  /-- Upper lattice path $\mathcal{U}$ from $(0, 0)$ to $(M, N)$. -/
  upper : NEPath M N
  /-- Lower lattice path $\mathcal{L}$ from $(0, 0)$ to $(M, N)$. -/
  lower : NEPath M N
  /-- At every interior step $1 \le t < M + N$, $\mathcal{L}$ has strictly smaller $y$-coordinate
  than $\mathcal{U}$. -/
  strict_above : ∀ t : Fin (M + N + 1), 0 < t.1 → t.1 < M + N →
    (lower.coords t).2 < (upper.coords t).2
  deriving DecidableEq

/-- Computable `Fintype` instance on `ParallelogramPolyomino M N`. -/
instance instFintypeParallelogramPolyomino (M N : ℕ) :
    Fintype (ParallelogramPolyomino M N) :=
  Fintype.ofEquiv
    {p : NEPath M N × NEPath M N //
      ∀ t : Fin (M + N + 1), 0 < t.1 → t.1 < M + N →
        (p.2.coords t).2 < (p.1.coords t).2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun P ↦ ⟨(P.upper, P.lower), P.strict_above⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Equivalent interior $x$-coordinate separation: `(upper.coords t).1 < (lower.coords t).1` for
all `0 < t < M + N`. -/
theorem ParallelogramPolyomino.upper_fst_lt_lower_fst {M N : ℕ}
    (P : ParallelogramPolyomino M N) {t : Fin (M + N + 1)} (ht0 : 0 < t.1)
    (ht1 : t.1 < M + N) : (P.upper.coords t).1 < (P.lower.coords t).1 := by
  have hy := P.strict_above t ht0 ht1
  have hu := P.upper.fst_add_snd_coords t
  have hl := P.lower.fst_add_snd_coords t
  omega

/-- The upper and lower paths of a parallelogram polyomino share a lattice point `(x, y)` if and
only if both are at `(0, 0)` or both are at `(M, N)`. -/
theorem ParallelogramPolyomino.coords_eq_iff {M N : ℕ} (P : ParallelogramPolyomino M N)
    (t₁ t₂ : Fin (M + N + 1)) :
    P.upper.coords t₁ = P.lower.coords t₂ ↔
      (t₁ = 0 ∧ t₂ = 0) ∨ (t₁ = Fin.last (M + N) ∧ t₂ = Fin.last (M + N)) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hsum : t₁.1 = t₂.1 := by
      rw [← P.upper.fst_add_snd_coords t₁, heq, P.lower.fst_add_snd_coords t₂]
    obtain rfl : t₁ = t₂ := Fin.ext hsum
    by_cases ht0 : t₁.1 = 0
    · exact Or.inl ⟨Fin.ext ht0, Fin.ext ht0⟩
    · by_cases ht1 : t₁.1 = M + N
      · exact Or.inr ⟨Fin.ext ht1, Fin.ext ht1⟩
      · exact False.elim
          (lt_irrefl _ (heq ▸ P.strict_above t₁ (Nat.pos_of_ne_zero ht0) (by omega)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp

/-- Equivalent geometric definition of a parallelogram polyomino: `upper` lies strictly above
`lower` at every interior step `0 < t < M + N` if and only if `upper` lies weakly above `lower` at
every step and the two paths share lattice points only at `(0, 0)` and `(M, N)`. -/
theorem strict_above_iff_le_and_coords_ne {M N : ℕ} (upper lower : NEPath M N) :
    (∀ t : Fin (M + N + 1), 0 < t.1 → t.1 < M + N →
      (lower.coords t).2 < (upper.coords t).2) ↔
      (∀ t : Fin (M + N + 1), (lower.coords t).2 ≤ (upper.coords t).2) ∧
      (∀ t₁ t₂ : Fin (M + N + 1),
        upper.coords t₁ = lower.coords t₂ →
          (t₁ = 0 ∧ t₂ = 0) ∨ (t₁ = Fin.last (M + N) ∧ t₂ = Fin.last (M + N))) := by
  constructor
  · intro hstrict
    let P : ParallelogramPolyomino M N := ⟨upper, lower, hstrict⟩
    refine ⟨fun t ↦ ?_, fun t₁ t₂ heq ↦ (P.coords_eq_iff t₁ t₂).mp heq⟩
    by_cases ht0 : t.1 = 0
    · rw [show t = 0 from Fin.ext ht0]
      simp
    · by_cases ht1 : t.1 = M + N
      · rw [show t = Fin.last (M + N) from Fin.ext ht1]
        simp
      · exact le_of_lt (hstrict t (Nat.pos_of_ne_zero ht0) (by omega))
  · rintro ⟨hle, hmeet⟩ t ht0 ht1
    refine lt_of_le_of_ne (hle t) fun heq_y ↦ ?_
    have hsum_u := upper.fst_add_snd_coords t
    have hsum_l := lower.fst_add_snd_coords t
    have heq_x : (upper.coords t).1 = (lower.coords t).1 := by omega
    have heq : upper.coords t = lower.coords t := Prod.ext heq_x heq_y.symm
    rcases hmeet t t heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Nat.lt_irrefl 0 ht0
    · exact Nat.lt_irrefl (M + N) ht1

/-- In every column `x : Fin M`, `P.lower.eastHeights x ≤ P.upper.eastHeights x`. -/
theorem ParallelogramPolyomino.lower_eastHeights_le_upper {M N : ℕ}
    (P : ParallelogramPolyomino M N) (x : Fin M) :
    P.lower.eastHeights x ≤ P.upper.eastHeights x := by
  by_contra hgt
  push Not at hgt
  let t : Fin (M + N + 1) := (P.lower.eastStepIndex x).succ
  have ht_val : t.1 = x.1 + P.lower.eastHeights x + 1 := by simp [t, P.lower.eastStepIndex_val]
  by_cases ht1 : t.1 < M + N
  · have hlt := P.upper_fst_lt_lower_fst (by omega) ht1
    have hl_fst : (P.lower.coords t).1 = x.1 + 1 := by
      have hest := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ P.lower.card_east x)).2
      have hxl : (P.lower.coords (P.lower.eastStepIndex x).castSucc).1 = x.1 := by
        have hsum := P.lower.fst_add_snd_coords (P.lower.eastStepIndex x).castSucc
        rw [Fin.val_castSucc, P.lower.eastStepIndex_val] at hsum
        change (P.lower.coords (P.lower.eastStepIndex x).castSucc).1 + P.lower.eastHeights x =
          x.1 + P.lower.eastHeights x at hsum
        omega
      have hs := congrArg Prod.fst (P.lower.coords_succ (P.lower.eastStepIndex x))
      have hest' : P.lower.steps (P.lower.eastStepIndex x) = .east := hest
      rw [hest', NEStep.delta_east, hxl] at hs
      exact hs
    have hsub : Finset.univ.filter (fun i : Fin M ↦ i ≤ x) ⊆
        Finset.univ.filter (fun i : Fin M ↦ i.1 + P.upper.eastHeights i < t.1) := fun i hi ↦ by
      have hix : i ≤ x := (Finset.mem_filter.mp hi).2
      have hhi := P.upper.eastHeights_monotone_and_le.1 hix
      have hiv : i.1 ≤ x.1 := hix
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_le : x.1 + 1 ≤ (P.upper.coords t).1 := by
      rw [P.upper.coords_fst_eq_card_eastHeights, ← card_fin_filter_le x]
      exact Finset.card_le_card hsub
    omega
  · have ht_eq : t.1 = M + N := by
      have := t.2
      omega
    have hhl := P.lower.eastHeights_monotone_and_le.2 x
    have hx_lt := x.2
    let t₀ : Fin (M + N + 1) := (P.lower.eastStepIndex x).castSucc
    have ht₀_val : t₀.1 = M + N - 1 := by
      simp only [t₀, Fin.val_castSucc, P.lower.eastStepIndex_val]
      omega
    have hy₀ := P.strict_above t₀ (by omega) (by omega)
    have hl_snd : (P.lower.coords t₀).2 = N := by
      change P.lower.eastHeights x = N
      omega
    have hu_snd : (P.upper.coords t₀).2 ≤ N := by
      simpa using (P.upper.coords_mono (Fin.le_last t₀)).2
    omega

/-- The set of unit grid cells `(x, y) ∈ Fin M × Fin N` enclosed between `P.lower` and
`P.upper`. -/
def ParallelogramPolyomino.cells {M N : ℕ} (P : ParallelogramPolyomino M N) :
    Finset (Fin M × Fin N) :=
  Finset.univ.filter fun c : Fin M × Fin N ↦
    P.lower.eastHeights c.1 ≤ c.2.1 ∧ c.2.1 < P.upper.eastHeights c.1

/-- The **area** $\mathrm{Area}(P)$ of a parallelogram polyomino $P$ is its number of enclosed unit
cells. -/
def ParallelogramPolyomino.area {M N : ℕ} (P : ParallelogramPolyomino M N) : ℕ :=
  P.cells.card

theorem ParallelogramPolyomino.area_def {M N : ℕ} (P : ParallelogramPolyomino M N) :
    P.area = P.cells.card := rfl

/-- Column-slice formula for `P.area`:
$\mathrm{Area}(P) = \sum_{x=0}^{M-1} (y_u(x) - y_\ell(x))$. -/
theorem ParallelogramPolyomino.area_eq_sum_eastHeights_sub {M N : ℕ}
    (P : ParallelogramPolyomino M N) :
    P.area = ∑ x : Fin M, (P.upper.eastHeights x - P.lower.eastHeights x) := by
  rw [ParallelogramPolyomino.area_def, ParallelogramPolyomino.cells, Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hub := P.upper.eastHeights_monotone_and_le.2 x
  rw [← Finset.card_filter]
  have hmap : (Finset.univ.filter fun y : Fin N ↦
      P.lower.eastHeights x ≤ y.1 ∧ y.1 < P.upper.eastHeights x).map Fin.valEmbedding =
        Finset.Ico (P.lower.eastHeights x) (P.upper.eastHeights x) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨y, hy, hyv⟩ ↦ hyv ▸ hy, fun hv ↦ ⟨⟨v, by omega⟩, hv, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ico]

private theorem card_eastHeights_le_eq_northAbscissas {M N : ℕ} (P : NEPath M N) (y : Fin N) :
    (Finset.univ.filter fun x : Fin M ↦ P.eastHeights x ≤ y.1).card = P.northAbscissas y := by
  have hfilt : (Finset.univ.filter fun x : Fin M ↦ P.eastHeights x ≤ y.1) =
      Finset.univ.filter (fun x : Fin M ↦ x.1 < P.northAbscissas y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hgal := P.lt_eastHeights_iff_northAbscissas_le x y
    omega
  rw [hfilt, card_fin_filter_lt (P.northAbscissas_monotone_and_le.2 y)]

/-- **Exact interior non-intersection criterion**: for `M, N ≥ 1`, an upper path `upper` lies
strictly above a lower path `lower` at every interior step `0 < t < M + N` if and only if:
1. `upper` starts with a North step (`1 ≤ upper.eastHeights 0`),
2. `upper` ends with an East step (`upper.eastHeights (M - 1) = N`),
3. `lower` starts with an East step (`1 ≤ lower.northAbscissas 0`),
4. `lower` ends with a North step (`lower.northAbscissas (N - 1) = M`), and
5. on every interior horizontal line `Y = r + 1` (`r + 1 < N`), `upper`'s exit abscissa
   `upper.northAbscissas ⟨r + 1, _⟩` is strictly less than `lower`'s entry abscissa
   `lower.northAbscissas ⟨r, _⟩`. -/
theorem strict_above_iff_boundary_and_sep {M N : ℕ} [NeZero M] [NeZero N]
    (upper lower : NEPath M N) :
    (∀ t : Fin (M + N + 1), 0 < t.1 → t.1 < M + N →
      (lower.coords t).2 < (upper.coords t).2) ↔
      1 ≤ upper.eastHeights ⟨0, NeZero.pos M⟩ ∧
      upper.eastHeights ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩ = N ∧
      1 ≤ lower.northAbscissas ⟨0, NeZero.pos N⟩ ∧
      lower.northAbscissas ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = M ∧
      (∀ (r : ℕ) (hr : r + 1 < N),
        upper.northAbscissas ⟨r + 1, hr⟩ < lower.northAbscissas ⟨r, Nat.lt_of_succ_lt hr⟩) := by
  have hM : 0 < M := NeZero.pos M
  have hN : 0 < N := NeZero.pos N
  let x₀ : Fin M := ⟨0, hM⟩
  let x_last : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  let y₀ : Fin N := ⟨0, hN⟩
  let y_last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  constructor
  · intro hstrict
    let t₁ : Fin (M + N + 1) := ⟨1, by omega⟩
    have hlt₁ := hstrict t₁ Nat.one_pos (by
      change 1 < M + N
      omega)
    have hsum_u₁ : (upper.coords t₁).1 + (upper.coords t₁).2 = 1 := upper.fst_add_snd_coords t₁
    have hsum_l₁ : (lower.coords t₁).1 + (lower.coords t₁).2 = 1 := lower.fst_add_snd_coords t₁
    have hu₁_y : (upper.coords t₁).2 = 1 := by omega
    have hl₁_y : (lower.coords t₁).2 = 0 := by omega
    let t_end : Fin (M + N + 1) := ⟨M + N - 1, by omega⟩
    have hlt_end := hstrict t_end
      (by
        change 0 < M + N - 1
        omega)
      (by
        change M + N - 1 < M + N
        omega)
    have hu_le_N : (upper.coords t_end).2 ≤ N := by
      simpa using (upper.coords_mono (Fin.le_last t_end)).2
    have hl_le_M : (lower.coords t_end).1 ≤ M := by
      simpa using (lower.coords_mono (Fin.le_last t_end)).1
    have hl_sum_end : (lower.coords t_end).1 + (lower.coords t_end).2 = M + N - 1 :=
      lower.fst_add_snd_coords t_end
    have hu_sum_end : (upper.coords t_end).1 + (upper.coords t_end).2 = M + N - 1 :=
      upper.fst_add_snd_coords t_end
    have hu_end_y : (upper.coords t_end).2 = N := by omega
    have hl_end_y : (lower.coords t_end).2 = N - 1 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hu₁_x : (upper.coords t₁).1 = 0 := by omega
      rw [upper.coords_fst_eq_card_eastHeights, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hu₁_x
      have hx := hu₁_x (Finset.mem_univ x₀)
      change ¬ (0 + upper.eastHeights ⟨0, hM⟩ < 1) at hx
      omega
    · have hu_end_x : (upper.coords t_end).1 = M - 1 := by omega
      have hle_N := upper.eastHeights_monotone_and_le.2 x_last
      by_contra hne
      have hlt_N : upper.eastHeights x_last < N := lt_of_le_of_ne hle_N hne
      have hall : (Finset.univ : Finset (Fin M)) =
          Finset.univ.filter (fun x : Fin M ↦ x.1 + upper.eastHeights x < t_end.1) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        have hx_le : x ≤ x_last := Fin.mk_le_of_le_val (by
          change x.1 ≤ M - 1
          omega)
        have hh_le := upper.eastHeights_monotone_and_le.1 hx_le
        have hxv : x.1 ≤ M - 1 := hx_le
        change x.1 + upper.eastHeights x < M + N - 1
        omega
      rw [upper.coords_fst_eq_card_eastHeights, ← hall, Finset.card_univ,
        Fintype.card_fin] at hu_end_x
      omega
    · rw [lower.coords_snd_eq_card_northAbscissas, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hl₁_y
      have hy := hl₁_y (Finset.mem_univ y₀)
      change ¬ (lower.northAbscissas ⟨0, hN⟩ + 0 < 1) at hy
      omega
    · have hle_M := lower.northAbscissas_monotone_and_le.2 y_last
      by_contra hne
      have hlt_M : lower.northAbscissas y_last < M := lt_of_le_of_ne hle_M hne
      have hall : (Finset.univ : Finset (Fin N)) =
          Finset.univ.filter (fun y : Fin N ↦ lower.northAbscissas y + y.1 < t_end.1) := by
        ext y
        simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
        have hy_le : y ≤ y_last := Fin.mk_le_of_le_val (by
          change y.1 ≤ N - 1
          omega)
        have ha_le := lower.northAbscissas_monotone_and_le.1 hy_le
        have hyv : y.1 ≤ N - 1 := hy_le
        change lower.northAbscissas y + y.1 < M + N - 1
        omega
      rw [lower.coords_snd_eq_card_northAbscissas, ← hall, Finset.card_univ,
        Fintype.card_fin] at hl_end_y
      omega
    · intro r hr
      let yr : Fin N := ⟨r, Nat.lt_of_succ_lt hr⟩
      let yr1 : Fin N := ⟨r + 1, hr⟩
      let t : Fin (M + N + 1) := (lower.northStepIndex yr).succ
      have ht_val : t.1 = lower.northAbscissas yr + r + 1 := by
        simp [t, yr, lower.northStepIndex_val, add_assoc]
      have ha_le := lower.northAbscissas_monotone_and_le.2 yr
      have hlt := hstrict t (by omega) (by omega)
      have hl_snd : (lower.coords t).2 = r + 1 := by
        have hnst := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ lower.card_north yr)).2
        have hy_c : (lower.coords (lower.northStepIndex yr).castSucc).2 = r := by
          have hsum := lower.fst_add_snd_coords (lower.northStepIndex yr).castSucc
          rw [Fin.val_castSucc, lower.northStepIndex_val] at hsum
          change lower.northAbscissas yr + (lower.coords (lower.northStepIndex yr).castSucc).2 =
            lower.northAbscissas yr + r at hsum
          omega
        have hs := congrArg Prod.snd (lower.coords_succ (lower.northStepIndex yr))
        have hnst' : lower.steps (lower.northStepIndex yr) = .north := hnst
        rw [hnst', NEStep.delta_north, hy_c] at hs
        exact hs
      rw [hl_snd, upper.coords_snd_eq_card_northAbscissas] at hlt
      by_contra hge
      push Not at hge
      have hsub : (Finset.univ.filter fun y : Fin N ↦ upper.northAbscissas y + y.1 < t.1) ⊆
          Finset.univ.filter (fun y : Fin N ↦ y < yr1) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht_val] at hy ⊢
        by_contra hy_ge
        have hyr1 : yr1 ≤ y := not_lt.mp hy_ge
        have ha : upper.northAbscissas ⟨r + 1, hr⟩ ≤ upper.northAbscissas y :=
          upper.northAbscissas_monotone_and_le.1 hyr1
        have hyv : r + 1 ≤ y.1 := hyr1
        change lower.northAbscissas yr ≤ upper.northAbscissas ⟨r + 1, hr⟩ at hge
        omega
      have hle_c := (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt_fin yr1)
      change (Finset.univ.filter fun y : Fin N ↦ upper.northAbscissas y + y.1 < t.1).card ≤
        r + 1 at hle_c
      omega
  · rintro ⟨hu0, _hu_end, _hl0, hl_end, hsep⟩ t ht0 ht1
    by_contra hnot
    push Not at hnot
    set q := (lower.coords t).2
    by_cases hq0 : q = 0
    · let t₁ : Fin (M + N + 1) := ⟨1, by omega⟩
      have h1_le : (upper.coords t₁).2 ≤ (upper.coords t).2 :=
        (upper.coords_mono (Fin.mk_le_of_le_val ht0)).2
      have hsum₁ : (upper.coords t₁).1 + (upper.coords t₁).2 = 1 := upper.fst_add_snd_coords t₁
      have hu1_x : (upper.coords t₁).1 = 1 := by omega
      rw [upper.coords_fst_eq_card_eastHeights] at hu1_x
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
        rw [hu1_x]
        exact Nat.one_pos)
      have hx_lt : x.1 + upper.eastHeights x < 1 := (Finset.mem_filter.mp hx).2
      have hh0 : 1 ≤ upper.eastHeights x :=
        hu0.trans (upper.eastHeights_monotone_and_le.1 (Fin.zero_le x))
      omega
    · have hq_le_N : q ≤ N := by simpa [q] using (lower.coords_mono (Fin.le_last t)).2
      let yq : Fin N := ⟨q - 1, by omega⟩
      have hl_lt : lower.northAbscissas yq + (q - 1) < t.1 := by
        by_contra hge
        push Not at hge
        have hsub : (Finset.univ.filter fun r : Fin N ↦ lower.northAbscissas r + r.1 < t.1) ⊆
            Finset.univ.filter (fun r : Fin N ↦ r < yq) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          by_contra hry
          have hyr : yq ≤ r := not_lt.mp hry
          have ha := lower.northAbscissas_monotone_and_le.1 hyr
          have hrv : q - 1 ≤ r.1 := hyr
          omega
        have hle_c := (Finset.card_le_card hsub).trans_eq (card_fin_filter_lt_fin yq)
        rw [← lower.coords_snd_eq_card_northAbscissas] at hle_c
        change q ≤ q - 1 at hle_c
        omega
      by_cases hqN : q = N
      · have hyq_eq : yq = y_last := Fin.ext (by
          change q - 1 = N - 1
          omega)
        rw [hyq_eq, hl_end] at hl_lt
        omega
      · have hq_lt_N : q < N := lt_of_le_of_ne hq_le_N hqN
        let yq1 : Fin N := ⟨q, hq_lt_N⟩
        have hsep_q : upper.northAbscissas yq1 < lower.northAbscissas yq := by
          have hr_lt : (q - 1) + 1 < N := by omega
          have hs := hsep (q - 1) hr_lt
          have heq1 : (⟨(q - 1) + 1, hr_lt⟩ : Fin N) = yq1 :=
            Fin.ext (by
              change (q - 1) + 1 = q
              omega)
          have heq0 : (⟨q - 1, Nat.lt_of_succ_lt hr_lt⟩ : Fin N) = yq := rfl
          rwa [heq1, heq0] at hs
        have hu_lt : upper.northAbscissas yq1 + q < t.1 := by omega
        have hsub : Finset.univ.filter (fun r : Fin N ↦ r ≤ yq1) ⊆
            Finset.univ.filter (fun r : Fin N ↦ upper.northAbscissas r + r.1 < t.1) := by
          intro r hr
          have hr_le : r ≤ yq1 := (Finset.mem_filter.mp hr).2
          have ha := upper.northAbscissas_monotone_and_le.1 hr_le
          have hrv : r.1 ≤ q := hr_le
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hle_u := (card_fin_filter_le yq1).symm.trans_le (Finset.card_le_card hsub)
        rw [← upper.coords_snd_eq_card_northAbscissas] at hle_u
        change q + 1 ≤ (upper.coords t).2 at hle_u
        omega

theorem dukesUpperPath_mono {m n : ℕ} (ct : Fin m → ℕ) (hmono : Monotone ct)
    (hlt : ∀ i : Fin m, ct i < n) : Monotone (Fin.snoc (fun i : Fin m ↦ 1 + ct i) n) := by
  intro x₁ x₂ hx
  rcases Fin.eq_castSucc_or_eq_last x₁ with ⟨i₁, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last x₂ with ⟨i₂, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact Nat.add_le_add_left (hmono (Fin.castSucc_le_castSucc_iff.mp hx)) 1
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have := hlt i₁
      omega
  · have hx2 : x₂ = Fin.last m := le_antisymm (Fin.le_last x₂) hx
    subst hx2
    exact le_rfl

theorem dukesUpperPath_le {m n : ℕ} (ct : Fin m → ℕ) (hlt : ∀ i : Fin m, ct i < n)
    (x : Fin (m + 1)) : Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin m ↦ 1 + ct i) n x ≤ n := by
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
    have := hlt i
    omega
  · simp only [Fin.snoc_last]
    exact le_rfl

/-- Upper lattice path $\mathcal{U}(c^t) \in \mathrm{NEPath}_{m + 1, n}$ associated by Dukes and
Le Borgne to a sorted stable configuration $c$, with East-step heights
$(1 + c^t_1, \dots, 1 + c^t_m, n)$. -/
def dukesUpperPath {m n : ℕ} (ct : Fin m → ℕ) (hmono : Monotone ct)
    (hlt : ∀ i : Fin m, ct i < n) : NEPath (m + 1) n :=
  NEPath.ofEastHeights (Fin.snoc (fun i : Fin m ↦ 1 + ct i) n)
    (dukesUpperPath_mono ct hmono hlt) (dukesUpperPath_le ct hlt)

/-- Lower lattice path $\mathcal{L}(c^b) \in \mathrm{NEPath}_{m + 1, n}$ associated by Dukes and
Le Borgne to a sorted stable configuration $c$, with North-step abscissas
$(1 + c^b_1, \dots, 1 + c^b_n)$. -/
def dukesLowerPath {m n : ℕ} (cb : Fin n → ℕ) (hmono : Monotone cb)
    (hlt : ∀ j : Fin n, cb j < m + 1) : NEPath (m + 1) n :=
  NEPath.ofNorthAbscissas
    (fun j : Fin n ↦ 1 + cb j)
    (fun _ _ hj ↦ Nat.add_le_add_left (hmono hj) 1)
    (fun j ↦ by
      have := hlt j
      omega)

@[simp] theorem dukesUpperPath_eastHeights_castSucc {m n : ℕ} (ct : Fin m → ℕ)
    (hmono : Monotone ct) (hlt : ∀ i : Fin m, ct i < n) (i : Fin m) :
    (dukesUpperPath ct hmono hlt).eastHeights i.castSucc = 1 + ct i := by
  have h := congrFun (NEPath.eastHeights_ofEastHeights (Fin.snoc (fun i : Fin m ↦ 1 + ct i) n)
    (dukesUpperPath_mono ct hmono hlt) (dukesUpperPath_le ct hlt)) i.castSucc
  simp [dukesUpperPath]

@[simp] theorem dukesUpperPath_eastHeights_last {m n : ℕ} (ct : Fin m → ℕ)
    (hmono : Monotone ct) (hlt : ∀ i : Fin m, ct i < n) :
    (dukesUpperPath ct hmono hlt).eastHeights (Fin.last m) = n := by
  have h := congrFun (NEPath.eastHeights_ofEastHeights (Fin.snoc (fun i : Fin m ↦ 1 + ct i) n)
    (dukesUpperPath_mono ct hmono hlt) (dukesUpperPath_le ct hlt)) (Fin.last m)
  simp [dukesUpperPath]

@[simp] theorem dukesLowerPath_northAbscissas {m n : ℕ} (cb : Fin n → ℕ)
    (hmono : Monotone cb) (hlt : ∀ j : Fin n, cb j < m + 1) (j : Fin n) :
    (dukesLowerPath cb hmono hlt).northAbscissas j = 1 + cb j :=
  congrFun (NEPath.northAbscissas_ofNorthAbscissas (fun j : Fin n ↦ 1 + cb j) _ _) j

private theorem dukesUpperPath_northAbscissas_succ {m n : ℕ} (ct : Fin m → ℕ)
    (hmono : Monotone ct) (hlt : ∀ i : Fin m, ct i < n) (r : ℕ) (hr : r + 1 < n) :
    (dukesUpperPath ct hmono hlt).northAbscissas ⟨r + 1, hr⟩ =
      thresholdCount ct n ⟨r, Nat.lt_of_succ_lt hr⟩ := by
  rw [← card_eastHeights_le_eq_northAbscissas]
  have hmap : (Finset.univ.filter fun i : Fin m ↦ ct i < r + 1).map Fin.castSuccEmb =
      Finset.univ.filter (fun x : Fin (m + 1) ↦
        (dukesUpperPath ct hmono hlt).eastHeights x ≤ r + 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSuccEmb]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · simp only [Fin.castSucc_inj, exists_eq_right, dukesUpperPath_eastHeights_castSucc]
      omega
    · simp only [dukesUpperPath_eastHeights_last]
      exact ⟨fun ⟨i, _, hlast⟩ ↦ False.elim (Fin.castSucc_ne_last i hlast), fun _ ↦ by omega⟩
  change (Finset.univ.filter fun x : Fin (m + 1) ↦
      (dukesUpperPath ct hmono hlt).eastHeights x ≤ r + 1).card = _
  rw [← hmap, Finset.card_map, thresholdCount_apply]

/-- Forward Dukes–Le Borgne map
$\Phi : \mathrm{DetSortedRec}_{m, n} \to \mathrm{ParaPoly}_{m + 1, n}$. -/
def dukesLeBorgneToPolyomino {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    ParallelogramPolyomino (m + 1) n where
  upper := dukesUpperPath c.1.1.top c.isSorted.1 c.1.top_lt
  lower := dukesLowerPath c.1.1.bot c.isSorted.2 c.1.bot_lt
  strict_above := by
    rw [strict_above_iff_boundary_and_sep]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 from rfl,
          dukesUpperPath_eastHeights_last]
        exact NeZero.pos n
      · rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl,
          dukesUpperPath_eastHeights_castSucc]
        omega
    · rw [show (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
          Fin.last m from Fin.ext (by simp), dukesUpperPath_eastHeights_last]
    · rw [dukesLowerPath_northAbscissas]
      omega
    · rw [dukesLowerPath_northAbscissas, bot_last_eq_of_detSortedRec c, add_comm]
    · intro r hr
      rw [dukesUpperPath_northAbscissas_succ, dukesLowerPath_northAbscissas]
      have hle := c.thresholdCount_le_bot ⟨r, Nat.lt_of_succ_lt hr⟩
      omega

/-- Underlying `BipartiteConfig m n` recovered from `P : ParallelogramPolyomino (m + 1) n` by
$c^t_i = y_u(i) - 1$ and $c^b_j = x_\ell(j) - 1$. -/
def configOfPolyomino {m n : ℕ} (P : ParallelogramPolyomino (m + 1) n) : BipartiteConfig m n where
  top i := P.upper.eastHeights i.castSucc - 1
  bot j := P.lower.northAbscissas j - 1

@[simp, grind =] theorem configOfPolyomino_top {m n : ℕ} (P : ParallelogramPolyomino (m + 1) n)
    (i : Fin m) : (configOfPolyomino P).top i = P.upper.eastHeights i.castSucc - 1 := rfl

@[simp, grind =] theorem configOfPolyomino_bot {m n : ℕ} (P : ParallelogramPolyomino (m + 1) n)
    (j : Fin n) : (configOfPolyomino P).bot j = P.lower.northAbscissas j - 1 := rfl

theorem isBipartiteStable_configOfPolyomino {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) : IsBipartiteStable (configOfPolyomino P) := by
  rcases (strict_above_iff_boundary_and_sep P.upper P.lower).mp P.strict_above with
    ⟨hu0, hu_end, hl0, hl_end, hsep⟩
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hge := hu0.trans (P.upper.eastHeights_monotone_and_le.1 (Fin.zero_le i.castSucc))
    have hle := P.upper.eastHeights_monotone_and_le.2 i.castSucc
    have hn : 0 < n := NeZero.pos n
    simp only [configOfPolyomino_top]
    omega
  · have hge := hl0.trans (P.lower.northAbscissas_monotone_and_le.1 (Fin.zero_le j))
    have hle := P.lower.northAbscissas_monotone_and_le.2 j
    simp only [configOfPolyomino_bot]
    omega

theorem isSorted_configOfPolyomino {m n : ℕ} (P : ParallelogramPolyomino (m + 1) n) :
    IsSorted (configOfPolyomino P) :=
  ⟨fun _ _ hi ↦ Nat.sub_le_sub_right
      (P.upper.eastHeights_monotone_and_le.1 (Fin.castSucc_le_castSucc_iff.mpr hi)) 1,
   fun _ _ hj ↦ Nat.sub_le_sub_right (P.lower.northAbscissas_monotone_and_le.1 hj) 1⟩

theorem isDetRecBipartite_configOfPolyomino {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    IsDetRecBipartite ⟨configOfPolyomino P, isBipartiteStable_configOfPolyomino P⟩ := by
  rcases (strict_above_iff_boundary_and_sep P.upper P.lower).mp P.strict_above with
    ⟨hu0, hu_end, hl0, hl_end, hsep⟩
  let s : StableBipartiteConfig m n := ⟨configOfPolyomino P, isBipartiteStable_configOfPolyomino P⟩
  have hsort := isSorted_configOfPolyomino P
  rw [show IsDetRecBipartite ⟨configOfPolyomino P, isBipartiteStable_configOfPolyomino P⟩ ↔
      IsDetRecBipartite s from Iff.rfl,
    isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted (c := s) hsort]
  have hu_eq : dukesUpperPath s.1.top hsort.1 s.top_lt = P.upper := by
    rw [← P.upper.ofEastHeights_eastHeights]
    have hfn : Fin.snoc (fun i : Fin m ↦ 1 + s.1.top i) n = P.upper.eastHeights := by
      funext x
      rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc, s, configOfPolyomino_top]
        have := hu0.trans (P.upper.eastHeights_monotone_and_le.1 (Fin.zero_le i.castSucc))
        omega
      · simp only [Fin.snoc_last]
        rw [show Fin.last m = ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ from
          Fin.ext (by simp), hu_end]
    ext t
    simp only [dukesUpperPath, NEPath.ofEastHeights, hfn]
  intro j
  by_cases hj : j.1 + 1 < n
  · have hna := dukesUpperPath_northAbscissas_succ s.1.top hsort.1 s.top_lt j.1 hj
    rw [hu_eq] at hna
    have hs := hsep j.1 hj
    have hj_eq : (⟨j.1, Nat.lt_of_succ_lt hj⟩ : Fin n) = j := Fin.ext rfl
    rw [hj_eq] at hna hs
    have hlj := hl0.trans (P.lower.northAbscissas_monotone_and_le.1 (Fin.zero_le j))
    change thresholdCount s.1.top n j ≤ P.lower.northAbscissas j - 1
    omega
  · have hj_last : j = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
      ext
      have hj_lt : j.1 < n := j.2
      change j.1 = n - 1
      omega
    rw [hj_last, thresholdCount_last_of_lt s.top_lt]
    change m ≤ P.lower.northAbscissas ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - 1
    rw [hl_end]
    omega

/-- Inverse Dukes–Le Borgne map
$\Phi^{-1} : \mathrm{ParaPoly}_{m + 1, n} \to \mathrm{DetSortedRec}_{m, n}$ recovering
$c^t_i = y_u(i) - 1$ and $c^b_j = x_\ell(j) - 1$. -/
def dukesLeBorgneOfPolyomino {m n : ℕ} [NeZero n] (P : ParallelogramPolyomino (m + 1) n) :
    DetSortedRec m n :=
  DetSortedRec.mk (configOfPolyomino P)
    (isBipartiteStable_configOfPolyomino P)
    (isSorted_configOfPolyomino P)
    (isDetRecBipartite_configOfPolyomino P)

@[simp] theorem dukesLeBorgneOfPolyomino_top {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) (i : Fin m) :
    (dukesLeBorgneOfPolyomino P).1.1.top i = P.upper.eastHeights i.castSucc - 1 := rfl

@[simp] theorem dukesLeBorgneOfPolyomino_bot {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) (j : Fin n) :
    (dukesLeBorgneOfPolyomino P).1.1.bot j = P.lower.northAbscissas j - 1 := rfl

/-- **Dukes–Le Borgne Bijection**: bundled equivalence
$\Phi : \mathrm{DetSortedRec}_{m, n} \simeq \mathrm{ParaPoly}_{m + 1, n}$ between sorted
deterministically recurrent configurations on $K_{m, n}^0$ and parallelogram polyominoes of
bounding box $[0, m + 1] \times [0, n]$. -/
def dukesLeBorgneEquiv (m n : ℕ) [NeZero n] :
    DetSortedRec m n ≃ ParallelogramPolyomino (m + 1) n where
  toFun := dukesLeBorgneToPolyomino
  invFun := dukesLeBorgneOfPolyomino
  left_inv c := by
    ext i
    · simp [dukesLeBorgneToPolyomino]
    · simp [dukesLeBorgneToPolyomino]
  right_inv P := by
    rcases (strict_above_iff_boundary_and_sep P.upper P.lower).mp P.strict_above with
      ⟨hu0, hu_end, hl0, _, _⟩
    ext t
    · have heq : (dukesLeBorgneToPolyomino (dukesLeBorgneOfPolyomino P)).upper = P.upper := by
        rw [← (dukesLeBorgneToPolyomino
              (dukesLeBorgneOfPolyomino P)).upper.ofEastHeights_eastHeights,
          ← P.upper.ofEastHeights_eastHeights]
        have hfn : (dukesLeBorgneToPolyomino (dukesLeBorgneOfPolyomino P)).upper.eastHeights =
            P.upper.eastHeights := by
          funext x
          rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
          · simp only [dukesLeBorgneToPolyomino, dukesUpperPath_eastHeights_castSucc,
              dukesLeBorgneOfPolyomino_top]
            have := hu0.trans (P.upper.eastHeights_monotone_and_le.1 (Fin.zero_le i.castSucc))
            omega
          · simp only [dukesLeBorgneToPolyomino, dukesUpperPath_eastHeights_last]
            rw [show Fin.last m = ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ from
              Fin.ext (by simp), hu_end]
        ext s
        simp only [NEPath.ofEastHeights, hfn]
      rw [heq]
    · have heq : (dukesLeBorgneToPolyomino (dukesLeBorgneOfPolyomino P)).lower = P.lower := by
        rw [← (dukesLeBorgneToPolyomino
              (dukesLeBorgneOfPolyomino P)).lower.ofNorthAbscissas_northAbscissas,
          ← P.lower.ofNorthAbscissas_northAbscissas]
        have hfn : (dukesLeBorgneToPolyomino (dukesLeBorgneOfPolyomino P)).lower.northAbscissas =
            P.lower.northAbscissas := by
          funext j
          simp only [dukesLeBorgneToPolyomino, dukesLowerPath_northAbscissas,
            dukesLeBorgneOfPolyomino_bot]
          have := hl0.trans (P.lower.northAbscissas_monotone_and_le.1 (Fin.zero_le j))
          omega
        ext s
        simp only [NEPath.ofNorthAbscissas, hfn]
      rw [heq]

@[simp, grind =] theorem dukesLeBorgneEquiv_apply {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    dukesLeBorgneEquiv m n c = dukesLeBorgneToPolyomino c := rfl

@[simp, grind =] theorem dukesLeBorgneEquiv_symm_apply {m n : ℕ} [NeZero n]
    (P : ParallelogramPolyomino (m + 1) n) :
    (dukesLeBorgneEquiv m n).symm P = dukesLeBorgneOfPolyomino P := rfl

/-- **Level-area identity for the Dukes–Le Borgne bijection**: for every sorted deterministically
recurrent configuration $c \in \mathrm{DetSortedRec}_{m, n}$,
$\mathrm{level}(c) = \mathrm{Area}(\Phi(c)) - m - n$. -/
theorem level_eq_area_dukesLeBorgneEquiv {m n : ℕ} [NeZero n] (c : DetSortedRec m n) :
    level c.1.1 = ((dukesLeBorgneEquiv m n c).area : ℤ) - (m : ℤ) - (n : ℤ) := by
  set P := dukesLeBorgneEquiv m n c
  have harea : (P.area : ℤ) =
      (∑ x : Fin (m + 1), (P.upper.eastHeights x : ℤ)) -
        (∑ x : Fin (m + 1), (P.lower.eastHeights x : ℤ)) := by
    rw [P.area_eq_sum_eastHeights_sub, Nat.cast_sum]
    have hsub : ∀ x : Fin (m + 1),
        ((P.upper.eastHeights x - P.lower.eastHeights x : ℕ) : ℤ) =
          (P.upper.eastHeights x : ℤ) - (P.lower.eastHeights x : ℤ) := fun x ↦
      Nat.cast_sub (P.lower_eastHeights_le_upper x)
    simp_rw [hsub, Finset.sum_sub_distrib]
  have hup_sum : ∑ x : Fin (m + 1), (P.upper.eastHeights x : ℤ) =
      (m : ℤ) + (∑ i : Fin m, (c.1.1.top i : ℤ)) + (n : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, (P.upper.eastHeights i.castSucc : ℤ) = 1 + (c.1.1.top i : ℤ) :=
      fun i ↦ by simp [P, dukesLeBorgneToPolyomino]
    have hlast : (P.upper.eastHeights (Fin.last m) : ℤ) = (n : ℤ) := by
      simp [P, dukesLeBorgneToPolyomino]
    simp_rw [hcast, hlast, Finset.sum_add_distrib]
    simp [add_assoc]
  have hlow_id : (∑ x : Fin (m + 1), (P.lower.eastHeights x : ℤ)) +
      (∑ j : Fin n, (P.lower.northAbscissas j : ℤ)) = ((m : ℤ) + 1) * (n : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) P.lower.sum_eastHeights_add_sum_northAbscissas
    push_cast at h
    exact h
  have hlow_na : ∑ j : Fin n, (P.lower.northAbscissas j : ℤ) =
      (n : ℤ) + ∑ j : Fin n, (c.1.1.bot j : ℤ) := by
    have hcast : ∀ j : Fin n, (P.lower.northAbscissas j : ℤ) = 1 + (c.1.1.bot j : ℤ) :=
      fun j ↦ by simp [P, dukesLeBorgneToPolyomino]
    simp_rw [hcast, Finset.sum_add_distrib]
    simp
  rw [level_def, harea, hup_sum]
  linarith

end Polyomino

/-! ### 3. Concrete polyomino benchmark on `K_{4, 3}^0` (`ParaPoly_{5, 3}`) -/

section ConcreteExample

/-- Upper path `NENENEEE` of the concrete parallelogram polyomino in $\mathrm{ParaPoly}_{5, 3}$. -/
def fig5UpperPath : NEPath 5 3 where
  steps := ![.north, .east, .north, .east, .north, .east, .east, .east]
  card_east := by decide

/-- Lower path `EEENEENN` of the concrete parallelogram polyomino in $\mathrm{ParaPoly}_{5, 3}$. -/
def fig5LowerPath : NEPath 5 3 where
  steps := ![.east, .east, .east, .north, .east, .east, .north, .north]
  card_east := by decide

/-- Concrete parallelogram polyomino $P \in \mathrm{ParaPoly}_{5, 3}$ with upper path `NENENEEE`
and lower path `EEENEENN`. -/
def fig5Polyomino : ParallelogramPolyomino 5 3 where
  upper := fig5UpperPath
  lower := fig5LowerPath
  strict_above := by decide

/-- Concrete sorted deterministically recurrent configuration $c = (0, 1, 2, 2; 2, 4, 4)$ on
$K_{4, 3}^0$. -/
def fig5DetSortedRec : DetSortedRec 4 3 :=
  let raw : BipartiteConfig 4 3 := ⟨![0, 1, 2, 2], ![2, 4, 4]⟩
  let stab : StableBipartiteConfig 4 3 := ⟨raw, by decide⟩
  DetSortedRec.mk raw (by decide) (by decide)
    ((isDetRecBipartite_iff_forall_thresholdCount_le_of_isSorted (c := stab) (by decide)).mpr
      (by decide))

/-- Verification of East-step heights `(1, 2, 3, 3, 3)`, North-step abscissas `(3, 5, 5)`,
threshold counts `(1, 2, 4)`, enclosed area `10`, configuration level `3 = 10 - 4 - 3`, and exact
agreement `dukesLeBorgneEquiv 4 3 fig5DetSortedRec = fig5Polyomino`. -/
theorem fig5_dukesLeBorgne_properties :
    fig5Polyomino.upper.eastHeights = ![1, 2, 3, 3, 3] ∧
    fig5Polyomino.lower.northAbscissas = ![3, 5, 5] ∧
    thresholdCount fig5DetSortedRec.1.1.top 3 = ![1, 2, 4] ∧
    fig5Polyomino.area = 10 ∧
    level fig5DetSortedRec.1.1 = 3 ∧
    dukesLeBorgneEquiv 4 3 fig5DetSortedRec = fig5Polyomino := by
  have hphi : dukesLeBorgneEquiv 4 3 fig5DetSortedRec = fig5Polyomino := by
    ext t
    · fin_cases t <;> decide
    · fin_cases t <;> decide
  have hu : fig5Polyomino.upper.eastHeights = ![1, 2, 3, 3, 3] := by
    rw [← hphi]
    funext x
    simp only [dukesLeBorgneEquiv_apply, dukesLeBorgneToPolyomino]
    fin_cases x
    · exact (dukesUpperPath_eastHeights_castSucc _ _ _ 0).trans (by decide)
    · exact (dukesUpperPath_eastHeights_castSucc _ _ _ 1).trans (by decide)
    · exact (dukesUpperPath_eastHeights_castSucc _ _ _ 2).trans (by decide)
    · exact (dukesUpperPath_eastHeights_castSucc _ _ _ 3).trans (by decide)
    · exact (dukesUpperPath_eastHeights_last _ _ _).trans (by decide)
  have hl : fig5Polyomino.lower.northAbscissas = ![3, 5, 5] := by
    rw [← hphi]
    funext y
    simp only [dukesLeBorgneEquiv_apply, dukesLeBorgneToPolyomino, dukesLowerPath_northAbscissas]
    fin_cases y <;> simp [fig5DetSortedRec]
  have harea : fig5Polyomino.area = 10 := by
    have hlv := level_eq_area_dukesLeBorgneEquiv fig5DetSortedRec
    rw [hphi] at hlv
    have hl_val : level fig5DetSortedRec.1.1 = 3 := by decide
    omega
  refine ⟨hu, hl, ?_, harea, by decide, hphi⟩
  funext j
  fin_cases j <;> decide

end ConcreteExample

end Papers.arxiv_2409_11811
