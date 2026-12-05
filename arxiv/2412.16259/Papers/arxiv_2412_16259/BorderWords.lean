module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Young diagrams, deformed
   Calogero-Moser systems and Cayley graphs", arXiv:2412.16259 (v1),
   https://arxiv.org/abs/2412.16259. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2412_16259.PartitionsAndWords

/-!
# Upper Border Words and Cyclic Equivalence Classes

This module formalizes Subsection 2.3 of Ian M. Musson,
*Young diagrams, deformed Calogero-Moser systems and Cayley graphs* (`arXiv:2412.16259v1`):

1. **Upper border words $\mathtt{W}$ and bijection $\mathtt{w} : X \simeq \mathtt{W}$**
   (Subsubsection 2.3.1 `\label{bsa2}`):
   words of length $n + m$ over the two-letter alphabet $\{\mathtt{r}, \mathtt{d}\}$ (`true` for
   $\mathtt{r}$, `false` for $\mathtt{d}$) with $m$ occurrences of $\mathtt{r}$ and $n$ occurrences
   of $\mathtt{d}$, and the bijection `borderWordEquiv : RectPartition n m ≃ BorderWord n m`
   recording the upper border path of a partition in $\mathbf{R}$.
2. **Cyclic shifts, rotation numbers, and equivalence classes**
   (Subsubsection 2.3.2 `\label{tgs}`):
   the cyclic left-shift `stepWord`, the rotation-number update `stepNum`, the closed formula
   `rotNum` (`\eqref{ips}`), the correspondence between first-letter shifts and column deletion /
   row insertion (Lemma `\ref{iod}`), and the explicit description of equivalence classes in
   $[\mathtt{W} \times \mathbb{Z}]$ and $[X \times \mathbb{Z}]$ (Lemma `\ref{vgs}`).

## Main declarations

- `Papers.arxiv_2412_16259.BorderWord`: words of length $n + m$ with $m$ steps $\mathtt{r}$
  (`true`) and $n$ steps $\mathtt{d}$ (`false`).
- `Papers.arxiv_2412_16259.partToWord`, `Papers.arxiv_2412_16259.wordToPart`,
  `Papers.arxiv_2412_16259.borderWordEquiv`.
- `Papers.arxiv_2412_16259.stepWord`, `Papers.arxiv_2412_16259.stepNum`,
  `Papers.arxiv_2412_16259.rotNum`.
- `Papers.arxiv_2412_16259.stepWord_partToWord_of_r`,
  `Papers.arxiv_2412_16259.stepWord_partToWord_of_d` (Lemma `\ref{iod}`).
- `Papers.arxiv_2412_16259.WordIntRel`, `Papers.arxiv_2412_16259.wordIntRel_iff`
  (Lemma `\ref{vgs}` (a)).

## Source correspondence

- `main.tex` (`arXiv:2412.16259v1`, Subsection 2.3 `\label{1bs}`,
  Subsubsection 2.3.1 `\label{bsa2}`, Subsubsection 2.3.2 `\label{tgs}`, Lemma `\ref{iod}`,
  Lemma `\ref{vgs}`, equation `\eqref{ips}`).
-/

@[expose] public section

namespace Papers.arxiv_2412_16259

section BorderWords

/-- Words of length `n + m` over `Bool` (`true` representing a rightward step $\mathtt{r}$ and
`false` a downward step $\mathtt{d}$) containing exactly `m` occurrences of `true` (and hence `n`
occurrences of `false`). -/
abbrev BorderWord (n m : ℕ) : Type :=
  { w : Fin (n + m) → Bool // (Finset.univ.filter (fun k ↦ w k = true)).card = m }

/-- The index in `Fin (n + m)` of the `(d + 1)`-st downward step $\mathtt{d}$ along the upper
border of `lam : RectPartition n m`, given by $d + \lambda_{n - d}$. -/
def partDownPos {n m : ℕ} (lam : RectPartition n m) (d : Fin n) : Fin (n + m) :=
  ⟨d.1 + lam.parts d.rev, by
    have hd := d.2
    have hle := lam.le_cols d.rev
    omega⟩

theorem partDownPos_strictMono {n m : ℕ} (lam : RectPartition n m) :
    StrictMono (partDownPos lam) := by
  intro d₁ d₂ hd
  simp only [Fin.lt_def, partDownPos] at hd ⊢
  have hrev : d₂.rev ≤ d₁.rev := by
    simp only [Fin.le_def, Fin.val_rev]
    omega
  have hanti := lam.antitone hrev
  omega

/-- The upper border word of `lam : RectPartition n m` in `BorderWord n m`, placing `false`
at the `n` positions `partDownPos lam d` and `true` elsewhere. -/
def partToWord {n m : ℕ} (lam : RectPartition n m) : BorderWord n m :=
  ⟨fun k ↦ decide (k ∉ Finset.univ.image (partDownPos lam)), by
    have hcomp : Finset.univ.filter
        (fun k : Fin (n + m) ↦ decide (k ∉ Finset.univ.image (partDownPos lam)) = true) =
        Finset.univ \ Finset.univ.image (partDownPos lam) := by
      ext k
      simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (partDownPos_strictMono lam).injective,
      Finset.card_univ, Fintype.card_fin]
    omega⟩

/-- Positions of downward steps $\mathtt{d}$ (`false`) in `w : BorderWord n m`. -/
def downSet {n m : ℕ} (w : BorderWord n m) : Finset (Fin (n + m)) :=
  Finset.univ.filter (fun k ↦ w.1 k = false)

theorem card_downSet {n m : ℕ} (w : BorderWord n m) : (downSet w).card = n := by
  have hunion : Finset.univ.filter (fun k : Fin (n + m) ↦ w.1 k = true) ∪ downSet w =
      Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, downSet, iff_true]
    cases w.1 k <;> simp
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin (n + m) ↦ w.1 k = true))
      (downSet w) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, downSet] at hk1 hk2
    rw [hk1] at hk2
    cases hk2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, w.2] at hcard
  omega

theorem strictMono_fin_add_sub_le {n : ℕ} (f : Fin n → ℕ) (hf : StrictMono f)
    (x y : Fin n) (hxy : x ≤ y) :
    f x + (y.1 - x.1) ≤ f y := by
  suffices h : ∀ (d : ℕ) (a b : Fin n), b.1 = a.1 + d → f a + d ≤ f b from
    h (y.1 - x.1) x y (Nat.add_sub_of_le hxy).symm
  intro d
  induction d with
  | zero =>
    intro a b hab
    have heq : a = b := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    intro a b hab
    let b' : Fin n := ⟨a.1 + d, by omega⟩
    have ih0 := ih a b' rfl
    have hlt : b' < b := by
      simp only [Fin.lt_def, b']
      omega
    have hstep := hf hlt
    omega

/-- Reconstruct a partition in `RectPartition n m` from its upper border word
`w : BorderWord n m`. -/
def wordToPart {n m : ℕ} (w : BorderWord n m) : RectPartition n m where
  parts i := ((downSet w).orderIsoOfFin (card_downSet w) i.rev).1.1 - i.rev.1
  antitone i₁ i₂ hi := by
    dsimp only
    have hmono : StrictMono
        (fun d : Fin n ↦ ((downSet w).orderIsoOfFin (card_downSet w) d).1.1) :=
      fun _ _ h ↦ ((downSet w).orderIsoOfFin (card_downSet w)).strictMono h
    have hrev : i₂.rev ≤ i₁.rev := by
      simp only [Fin.le_def, Fin.val_rev]
      have hi' : i₁.1 ≤ i₂.1 := hi
      omega
    have hstep := strictMono_fin_add_sub_le
      (fun d : Fin n ↦ ((downSet w).orderIsoOfFin (card_downSet w) d).1.1)
      hmono i₂.rev i₁.rev hrev
    have hrev1 : i₂.rev.1 ≤ i₁.rev.1 := hrev
    omega
  le_cols i := by
    have hmono : StrictMono
        (fun d : Fin n ↦ ((downSet w).orderIsoOfFin (card_downSet w) d).1.1) :=
      fun _ _ h ↦ ((downSet w).orderIsoOfFin (card_downSet w)).strictMono h
    have hn_pos : 0 < n := Nat.zero_lt_of_lt i.2
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
    have hle_last : i.rev ≤ last := Nat.le_sub_one_of_lt i.rev.2
    have hstep := strictMono_fin_add_sub_le
      (fun d : Fin n ↦ ((downSet w).orderIsoOfFin (card_downSet w) d).1.1)
      hmono i.rev last hle_last
    have hlast_lt : ((downSet w).orderIsoOfFin (card_downSet w) last).1.1 < n + m :=
      ((downSet w).orderIsoOfFin (card_downSet w) last).1.2
    have hrev1 : i.rev.1 < n := i.rev.2
    have hlast1 : last.1 = n - 1 := rfl
    omega

theorem downSet_partToWord {n m : ℕ} (lam : RectPartition n m) :
    downSet (partToWord lam) = Finset.univ.image (partDownPos lam) := by
  ext k
  simp [downSet, partToWord]

theorem wordToPart_partToWord {n m : ℕ} (lam : RectPartition n m) :
    wordToPart (partToWord lam) = lam := by
  have hstrict_iso : StrictMono
      (fun d : Fin n ↦ ((downSet (partToWord lam)).orderIsoOfFin
        (card_downSet (partToWord lam)) d).1) :=
    fun _ _ h ↦ ((downSet (partToWord lam)).orderIsoOfFin
      (card_downSet (partToWord lam))).strictMono h
  have hcard_lt : ∀ (f : Fin n → Fin (n + m)), StrictMono f →
      ∀ d : Fin n, ((Finset.univ.image f).filter (fun x ↦ x < f d)).card = d.1 := by
    intro f hf d
    have heq : (Finset.univ.image f).filter (fun x ↦ x < f d) =
        (Finset.univ.filter (fun k : Fin n ↦ k.1 < d.1)).image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, rfl⟩, hlt⟩
        exact ⟨k, hf.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨k, hlt, rfl⟩
        exact ⟨⟨k, rfl⟩, hf hlt⟩
    rw [heq, Finset.card_image_of_injective _ hf.injective]
    calc
      (Finset.univ.filter (fun k : Fin n ↦ k.1 < d.1)).card
        = (Finset.range d.1).card := by
            refine Finset.card_bij (fun k _ ↦ k.1) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk ⊢
              exact hk
            · intro _ _ _ _ h
              exact Fin.ext h
            · intro r hr
              rw [Finset.mem_range] at hr
              refine ⟨⟨r, lt_trans hr d.2⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hr
      _ = d.1 := Finset.card_range d.1
  ext i
  have hval : ((downSet (partToWord lam)).orderIsoOfFin (card_downSet (partToWord lam)) i.rev).1.1 =
      (partDownPos lam i.rev).1 := by
    set x := ((downSet (partToWord lam)).orderIsoOfFin (card_downSet (partToWord lam)) i.rev).1
    set y := partDownPos lam i.rev
    have hx_mem : x ∈ downSet (partToWord lam) :=
      ((downSet (partToWord lam)).orderIsoOfFin (card_downSet (partToWord lam)) i.rev).2
    have hy_mem : y ∈ downSet (partToWord lam) := by
      rw [downSet_partToWord]
      exact Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, rfl⟩
    have hc1 : ((downSet (partToWord lam)).filter (fun z ↦ z < x)).card = i.rev.1 := by
      have himg : Finset.univ.image (fun d : Fin n ↦
          ((downSet (partToWord lam)).orderIsoOfFin (card_downSet (partToWord lam)) d).1) =
          downSet (partToWord lam) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨d, rfl⟩
          exact ((downSet (partToWord lam)).orderIsoOfFin (card_downSet (partToWord lam)) d).2
        · intro hz
          refine ⟨((downSet (partToWord lam)).orderIsoOfFin
            (card_downSet (partToWord lam))).symm ⟨z, hz⟩, ?_⟩
          exact congrArg Subtype.val (((downSet (partToWord lam)).orderIsoOfFin
            (card_downSet (partToWord lam))).apply_symm_apply ⟨z, hz⟩)
      rw [← himg]
      exact hcard_lt _ hstrict_iso i.rev
    have hc2 : ((downSet (partToWord lam)).filter (fun z ↦ z < y)).card = i.rev.1 := by
      rw [downSet_partToWord]
      exact hcard_lt (partDownPos lam) (partDownPos_strictMono lam) i.rev
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : x < y := hlt
      have hsub : (downSet (partToWord lam)).filter (fun z ↦ z < x) ⊂
          (downSet (partToWord lam)).filter (fun z ↦ z < y) := by
        rw [Finset.ssubset_iff_of_subset (fun z hz ↦ by
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hlt'⟩)]
        exact ⟨x, by simp [hx_mem, hlt'], by simp⟩
      have hlt_card := Finset.card_lt_card hsub
      omega
    · have hgt' : y < x := hgt
      have hsub : (downSet (partToWord lam)).filter (fun z ↦ z < y) ⊂
          (downSet (partToWord lam)).filter (fun z ↦ z < x) := by
        rw [Finset.ssubset_iff_of_subset (fun z hz ↦ by
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 hgt'⟩)]
        exact ⟨y, by simp [hy_mem, hgt'], by simp⟩
      have hlt_card := Finset.card_lt_card hsub
      omega
  dsimp only [wordToPart]
  rw [hval]
  dsimp only [partDownPos]
  rw [Fin.rev_rev]
  omega

theorem partToWord_wordToPart {n m : ℕ} (w : BorderWord n m) :
    partToWord (wordToPart w) = w := by
  apply Subtype.ext
  ext k
  have hle_iso : ∀ (r : ℕ) (d : Fin n),
      d.1 = r → r ≤ ((downSet w).orderIsoOfFin (card_downSet w) d).1 := by
    intro r
    induction r with
    | zero =>
      intro _ _
      exact Nat.zero_le _
    | succ r ih =>
      intro d hd
      let d₀ : Fin n := ⟨r, by omega⟩
      have hlt : d₀ < d := by
        simp only [Fin.lt_def, d₀, hd]
        omega
      have hmono := ((downSet w).orderIsoOfFin (card_downSet w)).strictMono hlt
      have ih0 := ih d₀ rfl
      change ((downSet w).orderIsoOfFin (card_downSet w) d₀).1 <
        ((downSet w).orderIsoOfFin (card_downSet w) d).1 at hmono
      omega
  have himg : Finset.univ.image (partDownPos (wordToPart w)) = downSet w := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, rfl⟩
      have hd_le := hle_iso d.1 d rfl
      have heq : partDownPos (wordToPart w) d =
          ((downSet w).orderIsoOfFin (card_downSet w) d).1 := by
        apply Fin.ext
        dsimp only [partDownPos, wordToPart]
        rw [Fin.rev_rev]
        omega
      rw [heq]
      exact ((downSet w).orderIsoOfFin (card_downSet w) d).2
    · intro hx
      let idx := ((downSet w).orderIsoOfFin (card_downSet w)).symm ⟨x, hx⟩
      refine ⟨idx, ?_⟩
      have happly := ((downSet w).orderIsoOfFin (card_downSet w)).apply_symm_apply ⟨x, hx⟩
      have hd_le := hle_iso idx.1 idx rfl
      ext
      dsimp only [partDownPos, wordToPart]
      rw [Fin.rev_rev]
      have hval := congrArg Subtype.val happly
      dsimp only [idx] at hval hd_le ⊢
      omega
  simp only [partToWord, himg, downSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases w.1 k <;> simp

/-- Bijection `RectPartition n m ≃ BorderWord n m` between partitions in an `n × m` rectangle
and their upper border words. -/
def borderWordEquiv (n m : ℕ) : RectPartition n m ≃ BorderWord n m where
  toFun := partToWord
  invFun := wordToPart
  left_inv := wordToPart_partToWord
  right_inv := partToWord_wordToPart

/-- Cyclic left shift on `BorderWord n m` (requiring `0 < n + m`), sending index `k` to
`(k + 1) % (n + m)`. -/
def stepWord {n m : ℕ} (hnm : 0 < n + m) (w : BorderWord n m) : BorderWord n m :=
  ⟨fun k ↦ w.1 ⟨(k.1 + 1) % (n + m), Nat.mod_lt _ hnm⟩, by
    let e : Fin (n + m) ≃ Fin (n + m) :=
      { toFun := fun k ↦ ⟨(k.1 + 1) % (n + m), Nat.mod_lt _ hnm⟩
        invFun := fun k ↦ ⟨(k.1 + (n + m - 1)) % (n + m), Nat.mod_lt _ hnm⟩
        left_inv := fun k ↦ by
          ext
          dsimp only
          have hk := k.2
          simp only [Nat.mod_add_mod]
          have heq : k.1 + 1 + (n + m - 1) = k.1 + (n + m) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        right_inv := fun k ↦ by
          ext
          dsimp only
          have hk := k.2
          simp only [Nat.mod_add_mod]
          have heq : k.1 + (n + m - 1) + 1 = k.1 + (n + m) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk] }
    calc
      (Finset.univ.filter (fun k : Fin (n + m) ↦ w.1 (e k) = true)).card
        = ((Finset.univ.filter
            (fun k : Fin (n + m) ↦ w.1 k = true)).map e.symm.toEmbedding).card := by
            congr 1
            ext k
            simp [e]
      _ = (Finset.univ.filter (fun k : Fin (n + m) ↦ w.1 k = true)).card := Finset.card_map _
      _ = m := w.2⟩

/-- Integer step update associated with one cyclic shift of `w : BorderWord n m`: adds `n` if
the first letter `w 0` is `true` and subtracts `m` if it is `false`. -/
def stepNum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : BorderWord n m) (k : ℤ) : ℤ :=
  if w.1 ⟨0, by omega⟩ = true then k + n else k - m

/-- Combined elementary step `(w, k) ↦ (stepWord w, stepNum w k)` on `BorderWord n m × ℤ`. -/
def stepWordNum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p : BorderWord n m × ℤ) :
    BorderWord n m × ℤ :=
  (stepWord (by omega) p.1, stepNum hn hm p.1 p.2)

/-- Cumulative integer shift after `i` cyclic shifts starting from `(w, k₀)`: adds `n` for each
`j < i` with `w (j % (n + m)) = true` and subtracts `m` for each `j < i` with
`w (j % (n + m)) = false`. -/
def rotNum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : BorderWord n m) (k₀ : ℤ) (i : ℕ) : ℤ :=
  k₀ +
    (n : ℤ) * ((Finset.range i).filter
      (fun j ↦ w.1 ⟨j % (n + m), Nat.mod_lt j (by omega)⟩ = true)).card -
    (m : ℤ) * ((Finset.range i).filter
      (fun j ↦ w.1 ⟨j % (n + m), Nat.mod_lt j (by omega)⟩ = false)).card

theorem stepWord_iterate {n m : ℕ} (hnm : 0 < n + m) (w : BorderWord n m) (i : ℕ)
    (k : Fin (n + m)) :
    ((stepWord hnm)^[i] w).1 k = w.1 ⟨(k.1 + i) % (n + m), Nat.mod_lt _ hnm⟩ := by
  induction i generalizing w k with
  | zero =>
    simp [Nat.mod_eq_of_lt k.2]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [stepWord]
    rw [ih]
    refine congrArg w.1 (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_add_mod]
    congr 1
    ring

theorem stepWord_period {n m : ℕ} (hnm : 0 < n + m) (w : BorderWord n m) :
    (stepWord hnm)^[n + m] w = w := by
  apply Subtype.ext
  ext k
  rw [stepWord_iterate]
  exact congrArg w.1 (Fin.ext (by simp [Nat.mod_eq_of_lt k.2]))

theorem stepWordNum_iterate {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : BorderWord n m)
    (k₀ : ℤ) (i : ℕ) :
    (stepWordNum hn hm)^[i] (w, k₀) = ((stepWord (by omega))^[i] w, rotNum hn hm w k₀ i) := by
  induction i with
  | zero =>
    dsimp only [rotNum]
    simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stepWordNum, stepNum, Function.iterate_succ_apply']
    congr 1
    rw [stepWord_iterate]
    dsimp only [rotNum]
    simp only [zero_add, Finset.range_add_one, Finset.filter_insert]
    cases h : w.1 ⟨i % (n + m), Nat.mod_lt _ (by omega)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_range,
        lt_self_iff_false, false_and, not_false_eq_true, Finset.card_insert_of_notMem,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_range, lt_self_iff_false,
        false_and, not_false_eq_true, Finset.card_insert_of_notMem, Nat.cast_add,
        Nat.cast_one, Bool.true_eq_false]
      ring

theorem rotNum_period {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : BorderWord n m) (k₀ : ℤ) :
    rotNum hn hm w k₀ (n + m) = k₀ := by
  dsimp only [rotNum]
  have htrue : (Finset.range (n + m)).filter
      (fun j ↦ w.1 ⟨j % (n + m), Nat.mod_lt j (by omega)⟩ = true) =
      (Finset.univ.filter (fun k : Fin (n + m) ↦ w.1 k = true)).image Fin.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hw⟩
      exact ⟨⟨j, hj⟩, by simpa [Nat.mod_eq_of_lt hj] using hw, rfl⟩
    · rintro ⟨k, hw, rfl⟩
      exact ⟨k.2, by simpa [Nat.mod_eq_of_lt k.2] using hw⟩
  have hfalse : (Finset.range (n + m)).filter
      (fun j ↦ w.1 ⟨j % (n + m), Nat.mod_lt j (by omega)⟩ = false) =
      (downSet w).image Fin.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, downSet, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hj, hw⟩
      exact ⟨⟨j, hj⟩, by simpa [Nat.mod_eq_of_lt hj] using hw, rfl⟩
    · rintro ⟨k, hw, rfl⟩
      exact ⟨k.2, by simpa [Nat.mod_eq_of_lt k.2] using hw⟩
  rw [htrue, hfalse, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_image_of_injective _ Fin.val_injective, w.2, card_downSet w]
  ring

/-- When `0 < n` and `0 < m`, if the first letter of `partToWord lam` is `true`, then `lam` is
column-full (`lam.IsColFull hm`) and cyclically shifting `partToWord lam` yields
`partToWord lam.colDel`. -/
theorem stepWord_partToWord_of_r {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lam : RectPartition n m)
    (hr : (partToWord lam).1 ⟨0, by omega⟩ = true) :
    lam.IsColFull hm ∧ stepWord (by omega) (partToWord lam) = partToWord lam.colDel := by
  have hnot0 : (⟨0, by omega⟩ : Fin (n + m)) ∉ Finset.univ.image (partDownPos lam) := by
    simpa [partToWord] using hr
  have hlast_pos : 1 ≤ lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    by_contra h0
    push Not at h0
    apply hnot0
    refine Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    ext
    have hrev : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext
      simp [Fin.val_rev]
    simp only [partDownPos, hrev]
    omega
  refine ⟨(RectPartition.isColFull_iff_last_pos hn hm lam).mpr hlast_pos, ?_⟩
  apply Subtype.ext
  ext k
  simp only [stepWord, partToWord, decide_eq_decide]
  constructor
  · intro hnot mem
    apply hnot
    rcases Finset.mem_image.mp mem with ⟨d, _, hd⟩
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
    have hd_pos : 1 ≤ lam.parts d.rev :=
      le_trans hlast_pos (lam.antitone (Nat.le_sub_one_of_lt d.rev.2))
    have hd_val := congrArg Fin.val hd
    simp only [partDownPos, RectPartition.colDel_parts] at hd_val ⊢
    ext
    have hk := k.2
    have hd_lt : d.1 + lam.parts d.rev < n + m := by
      have := d.2
      have := lam.le_cols d.rev
      omega
    have hmod : (k.1 + 1) % (n + m) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    dsimp only [Fin.val_mk]
    omega
  · intro hnot mem
    apply hnot
    rcases Finset.mem_image.mp mem with ⟨d, _, hd⟩
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
    have hd_pos : 1 ≤ lam.parts d.rev :=
      le_trans hlast_pos (lam.antitone (Nat.le_sub_one_of_lt d.rev.2))
    have hd_val := congrArg Fin.val hd
    simp only [partDownPos, RectPartition.colDel_parts] at hd_val ⊢
    ext
    have hk := k.2
    have hwrap : k.1 + 1 < n + m := by
      by_contra hge
      have heq : k.1 + 1 = n + m := by omega
      rw [heq, Nat.mod_self] at hd_val
      omega
    rw [Nat.mod_eq_of_lt hwrap] at hd_val
    dsimp only [Fin.val_mk]
    omega

/-- When `0 < n` and `0 < m`, if the first letter of `partToWord lam` is `false`, then `lam` is
row-empty (`lam.IsRowEmpty hn`) and cyclically shifting `partToWord lam` yields
`partToWord lam.rowIns`. -/
theorem stepWord_partToWord_of_d {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (lam : RectPartition n m)
    (hd0 : (partToWord lam).1 ⟨0, by omega⟩ = false) :
    lam.IsRowEmpty hn ∧ stepWord (by omega) (partToWord lam) = partToWord lam.rowIns := by
  have hmem0 : (⟨0, by omega⟩ : Fin (n + m)) ∈ Finset.univ.image (partDownPos lam) := by
    simpa [partToWord] using hd0
  rcases Finset.mem_image.mp hmem0 with ⟨d₀, _, hd₀_eq⟩
  have hd₀_val := congrArg Fin.val hd₀_eq
  simp only [partDownPos] at hd₀_val
  have hd₀_zero : d₀.1 = 0 := by omega
  have hrev0 : d₀.rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext
    simp [Fin.val_rev, hd₀_zero]
  have hempty : lam.IsRowEmpty hn := by
    rw [RectPartition.isRowEmpty_iff_parts, ← hrev0]
    omega
  refine ⟨hempty, ?_⟩
  apply Subtype.ext
  ext k
  simp only [stepWord, partToWord, decide_eq_decide]
  constructor
  · intro hnot mem
    apply hnot
    rcases Finset.mem_image.mp mem with ⟨d, _, hd_eq⟩
    have hd_val := congrArg Fin.val hd_eq
    simp only [partDownPos, RectPartition.rowIns_parts] at hd_val
    by_cases hrev : d.rev.1 = 0
    · have hd_last : d.1 = n - 1 := by
        rw [Fin.val_rev] at hrev
        omega
      simp only [hrev, ↓reduceIte] at hd_val
      refine Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
      ext
      have hrev_first : (⟨0, hn⟩ : Fin n).rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext
        simp [Fin.val_rev]
      simp only [partDownPos, hrev_first]
      have hzero : lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := hempty
      have hwrap : k.1 + 1 = n + m := by omega
      rw [hwrap, Nat.mod_self]
      omega
    · simp only [hrev, ↓reduceIte] at hd_val
      have hd_lt : d.1 + 1 < n := by
        rw [Fin.val_rev] at hrev
        omega
      refine Finset.mem_image.mpr ⟨⟨d.1 + 1, hd_lt⟩, Finset.mem_univ _, ?_⟩
      ext
      have hrev_next : (⟨d.1 + 1, hd_lt⟩ : Fin n).rev = ⟨d.rev.1 - 1, by omega⟩ := by
        ext
        simp [Fin.val_rev]
        omega
      simp only [partDownPos, hrev_next]
      have hle := lam.le_cols ⟨d.rev.1 - 1, by omega⟩
      have hmod : (k.1 + 1) % (n + m) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  · intro hnot mem
    apply hnot
    rcases Finset.mem_image.mp mem with ⟨d, _, hd_eq⟩
    have hd_val := congrArg Fin.val hd_eq
    simp only [partDownPos] at hd_val
    by_cases hd_zero : d.1 = 0
    · have hrev_d : d.rev = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext
        simp [Fin.val_rev, hd_zero]
      rw [hrev_d] at hd_val
      have hzero : lam.parts ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := hempty
      have hwrap : k.1 + 1 = n + m := by
        by_contra hlt
        have hk := k.2
        have hlt' : k.1 + 1 < n + m := by omega
        rw [Nat.mod_eq_of_lt hlt'] at hd_val
        omega
      refine Finset.mem_image.mpr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, Finset.mem_univ _, ?_⟩
      ext
      have hrev_last : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      simp only [partDownPos, RectPartition.rowIns_parts, hrev_last, ↓reduceIte]
      omega
    · refine Finset.mem_image.mpr ⟨⟨d.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      have hrev_prev : (⟨d.1 - 1, by omega⟩ : Fin n).rev.1 ≠ 0 := by
        simp [Fin.val_rev]
        omega
      have hrev_eq : (⟨(⟨d.1 - 1, by omega⟩ : Fin n).rev.1 - 1, by omega⟩ : Fin n) = d.rev := by
        ext
        simp [Fin.val_rev]
        omega
      simp only [partDownPos, RectPartition.rowIns_parts, hrev_prev, ↓reduceIte, hrev_eq]
      have hwrap : k.1 + 1 < n + m := by
        by_contra hge
        have hk := k.2
        have heq : k.1 + 1 = n + m := by omega
        rw [heq, Nat.mod_self] at hd_val
        omega
      rw [Nat.mod_eq_of_lt hwrap] at hd_val
      omega

/-- One-step cyclic shift relation on `BorderWord n m × ℤ`, relating `p` to
`stepWordNum hn hm p`. -/
def WordIntStep {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p q : BorderWord n m × ℤ) : Prop :=
  q = stepWordNum hn hm p

/-- Equivalence relation on `BorderWord n m × ℤ` generated by `WordIntStep hn hm`. -/
def WordIntRel {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    BorderWord n m × ℤ → BorderWord n m × ℤ → Prop :=
  Relation.EqvGen (WordIntStep hn hm)

/-- Two pairs `p₀` and `p` in `BorderWord n m × ℤ` are equivalent under `WordIntRel hn hm` iff
`p = (stepWordNum hn hm)^[i] p₀` for some `i < n + m`. -/
theorem wordIntRel_iff {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p₀ p : BorderWord n m × ℤ) :
    WordIntRel hn hm p₀ p ↔ ∃ i < n + m, p = (stepWordNum hn hm)^[i] p₀ := by
  have hperiod : ∀ q : BorderWord n m × ℤ, (stepWordNum hn hm)^[n + m] q = q := by
    rintro ⟨w, k⟩
    rw [stepWordNum_iterate, stepWord_period, rotNum_period]
  constructor
  · intro hrel
    induction hrel with
    | rel a b hab =>
      exact ⟨1, by omega, hab⟩
    | refl a =>
      exact ⟨0, by omega, rfl⟩
    | symm a b _ ih =>
      rcases ih with ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        exact ⟨0, by omega, rfl⟩
      · refine ⟨n + m - i, by omega, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hi), hperiod]
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with ⟨i, hi, rfl⟩
      rcases ih2 with ⟨j, hj, rfl⟩
      rw [← Function.iterate_add_apply]
      by_cases hsum : j + i < n + m
      · exact ⟨j + i, hsum, rfl⟩
      · refine ⟨j + i - (n + m), by omega, ?_⟩
        have hsplit : j + i = (j + i - (n + m)) + (n + m) := by omega
        conv_lhs => rw [hsplit, Function.iterate_add_apply, hperiod]
  · rintro ⟨i, hi, rfl⟩
    clear hi
    induction i with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ rfl)

end BorderWords

section DefinitionalApi

theorem partDownPos_def {n m : ℕ} (lam : RectPartition n m) (d : Fin n) :
    partDownPos lam d = ⟨d.1 + lam.parts d.rev, (partDownPos lam d).2⟩ := rfl

theorem partToWord_def {n m : ℕ} (lam : RectPartition n m) :
    partToWord lam =
      ⟨fun k ↦ decide (k ∉ Finset.univ.image (partDownPos lam)), (partToWord lam).2⟩ := rfl

theorem downSet_def {n m : ℕ} (w : BorderWord n m) :
    downSet w = Finset.univ.filter (fun k ↦ w.1 k = false) := rfl

theorem stepNum_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : BorderWord n m) (k : ℤ) :
    stepNum hn hm w k = if w.1 ⟨0, by omega⟩ = true then k + n else k - m := rfl

theorem stepWordNum_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p : BorderWord n m × ℤ) :
    stepWordNum hn hm p = (stepWord (by omega) p.1, stepNum hn hm p.1 p.2) := rfl

theorem rotNum_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (w : BorderWord n m) (k₀ : ℤ) (i : ℕ) :
    rotNum hn hm w k₀ i =
      k₀ +
        (n : ℤ) * ((Finset.range i).filter
          (fun j ↦ w.1 ⟨j % (n + m), Nat.mod_lt j (by omega)⟩ = true)).card -
        (m : ℤ) * ((Finset.range i).filter
          (fun j ↦ w.1 ⟨j % (n + m), Nat.mod_lt j (by omega)⟩ = false)).card := rfl

theorem WordIntStep_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p q : BorderWord n m × ℤ) :
    WordIntStep hn hm p q = (q = stepWordNum hn hm p) := rfl

end DefinitionalApi

end Papers.arxiv_2412_16259
