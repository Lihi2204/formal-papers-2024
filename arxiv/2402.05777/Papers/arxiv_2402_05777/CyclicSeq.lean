module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v2, https://arxiv.org/abs/2402.05777v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.Sort
public import Papers.arxiv_2402_05777.Defs

/-!
# Cyclic, Anti-Cyclic, and Oriented Sequences on Finite Chains

This module formalizes under standard Lean axioms cyclic, anti-cyclic, and oriented sequences
on `[n] = Fin n`, together with their rotation and sortedness characterizations, from Section 1 of
Fernandes and Vernitski, *Groups of permutations preserving orientation (parity) of subsets of a
fixed size, and related monoids* (`arXiv:2402.05777v2`).

## Main declarations

* `Papers.arxiv_2402_05777.cyclicDescentCount`, `Papers.arxiv_2402_05777.cyclicAscentCount`,
  `Papers.arxiv_2402_05777.IsCyclicSeq`, `Papers.arxiv_2402_05777.IsAntiCyclicSeq`,
  `Papers.arxiv_2402_05777.IsOrientedSeq`: cyclic, anti-cyclic, and oriented sequences.
* `Papers.arxiv_2402_05777.isCyclicSeq_iff_exists_rotate_sortedLE`,
  `Papers.arxiv_2402_05777.isAntiCyclicSeq_iff_exists_rotate_sortedGE`,
  `Papers.arxiv_2402_05777.existsUnique_rotate_sortedLE_of_isCyclicSeq`,
  `Papers.arxiv_2402_05777.existsUnique_rotate_sortedGE_of_isAntiCyclicSeq`: rotation and
  uniqueness characterizations.

## Source correspondence

* Section 1 (`sec:intro`, lines 54–67): cyclic, anti-cyclic, and oriented sequences, sorted
  rotation characterization, and uniqueness of the rotating index for non-constant sequences.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-- Number of cyclic descents of a sequence `s : List (Fin n)`. -/
def cyclicDescentCount {n : ℕ} (s : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin s.length =>
    s[(i.1 + 1) % s.length]'(Nat.mod_lt _ i.pos) < s[i.1]).card

/-- Unfolding lemma for `cyclicDescentCount`. -/
theorem cyclicDescentCount_def {n : ℕ} (s : List (Fin n)) :
    cyclicDescentCount s =
      (Finset.univ.filter fun i : Fin s.length =>
        s[(i.1 + 1) % s.length]'(Nat.mod_lt _ i.pos) < s[i.1]).card := by rfl

/-- Number of cyclic ascents of a sequence `s : List (Fin n)`. -/
def cyclicAscentCount {n : ℕ} (s : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin s.length =>
    s[i.1] < s[(i.1 + 1) % s.length]'(Nat.mod_lt _ i.pos)).card

/-- Unfolding lemma for `cyclicAscentCount`. -/
theorem cyclicAscentCount_def {n : ℕ} (s : List (Fin n)) :
    cyclicAscentCount s =
      (Finset.univ.filter fun i : Fin s.length =>
        s[i.1] < s[(i.1 + 1) % s.length]'(Nat.mod_lt _ i.pos)).card := by rfl

/-- A sequence `s : List (Fin n)` is cyclic if it has at most one cyclic descent. -/
def IsCyclicSeq {n : ℕ} (s : List (Fin n)) : Prop := cyclicDescentCount s ≤ 1

/-- Unfolding lemma for `IsCyclicSeq`. -/
theorem isCyclicSeq_def {n : ℕ} (s : List (Fin n)) : IsCyclicSeq s ↔ cyclicDescentCount s ≤ 1 := by
  rfl

/-- A sequence `s : List (Fin n)` is anti-cyclic if it has at most one cyclic ascent. -/
def IsAntiCyclicSeq {n : ℕ} (s : List (Fin n)) : Prop := cyclicAscentCount s ≤ 1

/-- Unfolding lemma for `IsAntiCyclicSeq`. -/
theorem isAntiCyclicSeq_def {n : ℕ} (s : List (Fin n)) :
    IsAntiCyclicSeq s ↔ cyclicAscentCount s ≤ 1 := by rfl

/-- A sequence `s : List (Fin n)` is oriented if it is cyclic or anti-cyclic. -/
def IsOrientedSeq {n : ℕ} (s : List (Fin n)) : Prop := IsCyclicSeq s ∨ IsAntiCyclicSeq s

/-- Unfolding lemma for `IsOrientedSeq`. -/
theorem isOrientedSeq_def {n : ℕ} (s : List (Fin n)) :
    IsOrientedSeq s ↔ IsCyclicSeq s ∨ IsAntiCyclicSeq s := by rfl

/-- Rotating a sequence preserves its cyclic descent count. -/
@[simp, grind =] theorem cyclicDescentCount_rotate {n : ℕ} (s : List (Fin n)) (k : ℕ) :
    cyclicDescentCount (s.rotate k) = cyclicDescentCount s := by
  rcases eq_or_ne s [] with rfl | hs
  · simp [cyclicDescentCount_def]
  have hL : 0 < s.length := List.length_pos_of_ne_nil hs
  let r := k % s.length
  have hr : r < s.length := Nat.mod_lt _ hL
  rw [← List.rotate_mod]; change cyclicDescentCount (s.rotate r) = cyclicDescentCount s
  rw [cyclicDescentCount_def, cyclicDescentCount_def]
  let f : Fin (s.rotate r).length → Fin s.length := fun i => ⟨(i.1 + r) % s.length, Nat.mod_lt _ hL⟩
  let g : Fin s.length → Fin (s.rotate r).length := fun j =>
    ⟨(j.1 + (s.length - r)) % s.length, by rw [List.length_rotate]; exact Nat.mod_lt _ hL⟩
  have hfg : ∀ j, f (g j) = j := fun j => by
    ext; have := j.isLt; dsimp only [f, g]
    rw [Nat.mod_add_mod, show j.1 + (s.length - r) + r = j.1 + s.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt this]
  have hgf : ∀ i, g (f i) = i := fun i => by
    ext; have hi : i.1 < s.length := by simpa using i.isLt
    dsimp only [f, g]
    rw [Nat.mod_add_mod, show i.1 + r + (s.length - r) = i.1 + s.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hcond : ∀ i : Fin (s.rotate r).length,
      ((s.rotate r)[(i.1 + 1) % (s.rotate r).length]'(Nat.mod_lt _ i.pos) < (s.rotate r)[i.1]) ↔
        s[((f i).1 + 1) % s.length]'(Nat.mod_lt _ hL) < s[(f i).1] := fun i => by
    have h1 : (s.rotate r)[i.1] = s[(f i).1] := by rw [List.getElem_rotate]
    have h2 : (s.rotate r)[(i.1 + 1) % (s.rotate r).length]'(Nat.mod_lt _ i.pos) =
        s[((f i).1 + 1) % s.length]'(Nat.mod_lt _ hL) := by
      rw [List.getElem_rotate]; congr 1
      have hmod : (i.1 + 1) % (s.rotate r).length = (i.1 + 1) % s.length :=
        congrArg ((i.1 + 1) % ·) (List.length_rotate (l := s) (n := r))
      dsimp only [f]; rw [hmod, Nat.mod_add_mod]
      conv_rhs => rw [Nat.mod_add_mod]
      rw [Nat.add_right_comm]
    rw [h1, h2]
  refine Finset.card_bij (fun i _ => f i) (fun i hi => ?_) (fun i₁ _ i₂ _ h => ?_) (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hcond i).mp hi
  · have := congrArg g h; rwa [hgf, hgf] at this
  · refine ⟨g j, ?_, hfg j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hcond (g j)]; simpa only [congrArg Fin.val (hfg j)] using hj

/-- Mapping a sequence by `rhoPerm n` exchanges cyclic descents and cyclic ascents. -/
@[simp, grind =] theorem cyclicDescentCount_map_rhoPerm {n : ℕ} (s : List (Fin n)) :
    cyclicDescentCount (s.map (rhoPerm n)) = cyclicAscentCount s := by
  rw [cyclicDescentCount_def, cyclicAscentCount_def]
  let e : Fin (s.map (rhoPerm n)).length ≃ Fin s.length := finCongr (by simp)
  refine Finset.card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_map, List.getElem_map,
      (rhoPerm_strictAnti n).lt_iff_gt] at hi
    simpa [e] using hi
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simpa [e, (rhoPerm_strictAnti n).lt_iff_gt] using hj

/-- Mapping a sequence by `rhoPerm n` exchanges cyclic ascents and cyclic descents. -/
@[simp, grind =] theorem cyclicAscentCount_map_rhoPerm {n : ℕ} (s : List (Fin n)) :
    cyclicAscentCount (s.map (rhoPerm n)) = cyclicDescentCount s := by
  have hmap : (s.map (rhoPerm n)).map (rhoPerm n) = s := by
    rw [List.map_map, show rhoPerm n ∘ rhoPerm n = id by
      rw [← Equiv.Perm.coe_mul, rhoPerm_mul_self, Equiv.Perm.coe_one], List.map_id]
  rw [← cyclicDescentCount_map_rhoPerm (s.map (rhoPerm n)), hmap]

/-- Rotating a sequence preserves its cyclic ascent count. -/
@[simp, grind =] theorem cyclicAscentCount_rotate {n : ℕ} (s : List (Fin n)) (k : ℕ) :
    cyclicAscentCount (s.rotate k) = cyclicAscentCount s := by
  rw [← cyclicDescentCount_map_rhoPerm, List.map_rotate, cyclicDescentCount_rotate,
    cyclicDescentCount_map_rhoPerm]

/-- Reversing a sequence converts cyclic descents into cyclic ascents. -/
@[simp, grind =] theorem cyclicDescentCount_reverse {n : ℕ} (s : List (Fin n)) :
    cyclicDescentCount s.reverse = cyclicAscentCount s := by
  rcases eq_or_ne s [] with rfl | hs
  · simp [cyclicDescentCount_def, cyclicAscentCount_def]
  have hL : 0 < s.length := List.length_pos_of_ne_nil hs
  rw [cyclicDescentCount_def, cyclicAscentCount_def]
  let f : Fin s.reverse.length → Fin s.length := fun i =>
    ⟨if i.1 + 1 = s.length then s.length - 1 else s.length - 2 - i.1, by split_ifs <;> omega⟩
  let g : Fin s.length → Fin s.reverse.length := fun j =>
    ⟨if j.1 + 1 = s.length then s.length - 1 else s.length - 2 - j.1, by
      rw [List.length_reverse]; split_ifs <;> omega⟩
  have hgf : ∀ i, g (f i) = i := fun i => by
    have : i.1 < s.length := by simpa using i.isLt
    ext; dsimp only [f, g]; split_ifs <;> omega
  have hfg : ∀ j, f (g j) = j := fun j => by
    have := j.isLt; ext; dsimp only [f, g]; split_ifs <;> omega
  have hcond : ∀ i : Fin s.reverse.length,
      (s.reverse[(i.1 + 1) % s.reverse.length]'(Nat.mod_lt _ i.pos) < s.reverse[i.1]) ↔
        s[(f i).1] < s[((f i).1 + 1) % s.length]'(Nat.mod_lt _ hL) := fun i => by
    have hi_lt : i.1 < s.length := by simpa using i.isLt
    simp only [List.length_reverse, List.getElem_reverse]; dsimp only [f]
    split_ifs with hlast
    · have h2 : (s.length - 1 + 1) % s.length = 0 := by
        rw [show s.length - 1 + 1 = s.length by omega, Nat.mod_self]
      simp only [show i.1 = s.length - 1 by omega, h2, Nat.sub_zero, Nat.sub_self]
    · have h1 : (i.1 + 1) % s.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (s.length - 2 - i.1 + 1) % s.length = s.length - 1 - i.1 := by
        rw [show s.length - 2 - i.1 + 1 = s.length - 1 - i.1 by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [h1, show s.length - 1 - (i.1 + 1) = s.length - 2 - i.1 by omega, h2]
  refine Finset.card_bij (fun i _ => f i) (fun i hi => ?_) (fun i₁ _ i₂ _ h => ?_) (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hcond i).mp hi
  · have := congrArg g h; rwa [hgf, hgf] at this
  · refine ⟨g j, ?_, hfg j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hcond (g j)]; simpa only [congrArg Fin.val (hfg j)] using hj

/-- Reversing a sequence converts cyclic ascents into cyclic descents. -/
@[simp, grind =] theorem cyclicAscentCount_reverse {n : ℕ} (s : List (Fin n)) :
    cyclicAscentCount s.reverse = cyclicDescentCount s := by
  rw [← cyclicDescentCount_reverse s.reverse, List.reverse_reverse]

/-- Rotation invariance of `IsCyclicSeq`. -/
@[simp, grind =] theorem isCyclicSeq_rotate_iff {n : ℕ} {s : List (Fin n)} {k : ℕ} :
    IsCyclicSeq (s.rotate k) ↔ IsCyclicSeq s := by
  rw [isCyclicSeq_def, isCyclicSeq_def, cyclicDescentCount_rotate]

/-- Rotating a cyclic sequence yields a cyclic sequence. -/
theorem IsCyclicSeq.rotate {n : ℕ} {s : List (Fin n)} (hs : IsCyclicSeq s) (k : ℕ) :
    IsCyclicSeq (s.rotate k) := isCyclicSeq_rotate_iff.mpr hs

/-- Rotation invariance of `IsAntiCyclicSeq`. -/
@[simp, grind =] theorem isAntiCyclicSeq_rotate_iff {n : ℕ} {s : List (Fin n)} {k : ℕ} :
    IsAntiCyclicSeq (s.rotate k) ↔ IsAntiCyclicSeq s := by
  rw [isAntiCyclicSeq_def, isAntiCyclicSeq_def, cyclicAscentCount_rotate]

/-- Rotating an anti-cyclic sequence yields an anti-cyclic sequence. -/
theorem IsAntiCyclicSeq.rotate {n : ℕ} {s : List (Fin n)} (hs : IsAntiCyclicSeq s) (k : ℕ) :
    IsAntiCyclicSeq (s.rotate k) := isAntiCyclicSeq_rotate_iff.mpr hs

/-- Rotation invariance of `IsOrientedSeq`. -/
@[simp, grind =] theorem isOrientedSeq_rotate_iff {n : ℕ} {s : List (Fin n)} {k : ℕ} :
    IsOrientedSeq (s.rotate k) ↔ IsOrientedSeq s := by
  rw [isOrientedSeq_def, isOrientedSeq_def, isCyclicSeq_rotate_iff, isAntiCyclicSeq_rotate_iff]

/-- Rotating an oriented sequence yields an oriented sequence. -/
theorem IsOrientedSeq.rotate {n : ℕ} {s : List (Fin n)} (hs : IsOrientedSeq s) (k : ℕ) :
    IsOrientedSeq (s.rotate k) := isOrientedSeq_rotate_iff.mpr hs

/-- Mapping by `rhoPerm n` interchanges anti-cyclic and cyclic sequences. -/
@[simp, grind =] theorem isCyclicSeq_map_rhoPerm_iff {n : ℕ} {s : List (Fin n)} :
    IsCyclicSeq (s.map (rhoPerm n)) ↔ IsAntiCyclicSeq s := by
  rw [isCyclicSeq_def, isAntiCyclicSeq_def, cyclicDescentCount_map_rhoPerm]

/-- Mapping by `rhoPerm n` interchanges cyclic and anti-cyclic sequences. -/
@[simp, grind =] theorem isAntiCyclicSeq_map_rhoPerm_iff {n : ℕ} {s : List (Fin n)} :
    IsAntiCyclicSeq (s.map (rhoPerm n)) ↔ IsCyclicSeq s := by
  rw [isAntiCyclicSeq_def, isCyclicSeq_def, cyclicAscentCount_map_rhoPerm]

/-- A sequence is anti-cyclic if and only if its image under `rhoPerm n` is cyclic. -/
theorem isAntiCyclicSeq_iff_isCyclicSeq_map_rhoPerm {n : ℕ} {s : List (Fin n)} :
    IsAntiCyclicSeq s ↔ IsCyclicSeq (s.map (rhoPerm n)) := isCyclicSeq_map_rhoPerm_iff.symm

/-- A sequence is anti-cyclic if and only if its reversal is cyclic. -/
theorem isAntiCyclicSeq_iff_isCyclicSeq_reverse {n : ℕ} {s : List (Fin n)} :
    IsAntiCyclicSeq s ↔ IsCyclicSeq s.reverse := by
  rw [isAntiCyclicSeq_def, isCyclicSeq_def, cyclicDescentCount_reverse]

/-- Reversing a sequence preserves orientation. -/
@[simp, grind =] theorem isOrientedSeq_reverse_iff {n : ℕ} {s : List (Fin n)} :
    IsOrientedSeq s.reverse ↔ IsOrientedSeq s := by
  rw [isOrientedSeq_def, isOrientedSeq_def, ← isAntiCyclicSeq_iff_isCyclicSeq_reverse,
    isAntiCyclicSeq_def s.reverse, cyclicAscentCount_reverse, ← isCyclicSeq_def, or_comm]

/-- Mapping a sequence by `rhoPerm n` preserves orientation. -/
@[simp, grind =] theorem isOrientedSeq_map_rhoPerm_iff {n : ℕ} {s : List (Fin n)} :
    IsOrientedSeq (s.map (rhoPerm n)) ↔ IsOrientedSeq s := by
  rw [isOrientedSeq_def, isOrientedSeq_def, isCyclicSeq_map_rhoPerm_iff,
    isAntiCyclicSeq_map_rhoPerm_iff, or_comm]

/-- The empty sequence is cyclic. -/
@[simp] theorem isCyclicSeq_nil {n : ℕ} : IsCyclicSeq ([] : List (Fin n)) := by
  simp [isCyclicSeq_def, cyclicDescentCount_def]

/-- Every `SortedLE` sequence is cyclic. -/
theorem sortedLE_implies_isCyclicSeq {n : ℕ} {s : List (Fin n)} (hs : s.SortedLE) :
    IsCyclicSeq s := by
  rcases eq_or_ne s [] with rfl | hne
  · exact isCyclicSeq_nil
  have hL : 0 < s.length := List.length_pos_of_ne_nil hne
  rw [isCyclicSeq_def, cyclicDescentCount_def]
  have hsub : (Finset.univ.filter fun i : Fin s.length =>
      s[(i.1 + 1) % s.length]'(Nat.mod_lt _ i.pos) < s[i.1]) ⊆ {⟨s.length - 1, by omega⟩} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hne_last
    have hi_lt : i.1 + 1 < s.length := by
      have : i.1 ≠ s.length - 1 := fun h => hne_last (Fin.ext h)
      omega
    exact not_lt_of_ge (by simpa only [Nat.mod_eq_of_lt hi_lt] using
      hs.getElem_le_getElem_of_le (Nat.le_succ i.1)) hi
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem cyclicDescentCount_eq_zero_iff_replicate {n : ℕ} {s : List (Fin n)}
    (hne : s ≠ []) : cyclicDescentCount s = 0 ↔ ∃ c : Fin n, s = List.replicate s.length c := by
  have hL : 0 < s.length := List.length_pos_of_ne_nil hne
  refine ⟨fun h0 => ?_, fun ⟨c, hrep⟩ => ?_⟩
  · rw [cyclicDescentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    have hstep : ∀ i : ℕ, (hi : i < s.length) →
        s[i] ≤ s[(i + 1) % s.length]'(Nat.mod_lt _ hL) :=
      fun i hi => not_lt.mp (h0 (Finset.mem_univ ⟨i, hi⟩))
    have hmono : s.SortedLE := List.sortedLE_iff_isChain.mpr <|
      List.isChain_iff_getElem.mpr fun i hi => by
        simpa only [Nat.mod_eq_of_lt hi] using hstep i (by omega)
    have hwrap : s[s.length - 1] ≤ s[0] := by
      simpa only [show (s.length - 1 + 1) % s.length = 0 by
        rw [show s.length - 1 + 1 = s.length by omega, Nat.mod_self]] using
        hstep (s.length - 1) (by omega)
    refine ⟨s[0], List.ext_getElem (by simp) fun i hi _ => ?_⟩
    rw [List.getElem_replicate]
    exact le_antisymm
      ((hmono.getElem_le_getElem_of_le (by omega : i ≤ s.length - 1)).trans hwrap)
      (hmono.getElem_le_getElem_of_le (Nat.zero_le i))
  · have hmem : ∀ x ∈ s, x = c := (List.eq_replicate_iff.mp hrep).2
    rw [cyclicDescentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _)]; exact lt_irrefl c

/-- Sorted-rotation (`List.SortedLE`) characterization of cyclic sequences. -/
theorem isCyclicSeq_iff_exists_rotate_sortedLE {n : ℕ} {s : List (Fin n)} :
    IsCyclicSeq s ↔ s = [] ∨ ∃ i < s.length, (s.rotate i).SortedLE := by
  refine ⟨fun hs => ?_, fun h => h.elim
    (fun hs => by simp [hs, IsCyclicSeq, cyclicDescentCount_def])
    fun ⟨_, _, hrot⟩ => isCyclicSeq_rotate_iff.mp (sortedLE_implies_isCyclicSeq hrot)⟩
  rcases eq_or_ne s [] with rfl | hne
  · exact Or.inl rfl
  refine Or.inr ?_
  have hL : 0 < s.length := List.length_pos_of_ne_nil hne
  rw [isCyclicSeq_def] at hs
  rcases Nat.eq_zero_or_pos (cyclicDescentCount s) with h0 | hpos
  · obtain ⟨c, hc⟩ := (cyclicDescentCount_eq_zero_iff_replicate hne).mp h0
    exact ⟨0, hL, by rw [List.rotate_zero, hc]; exact List.sortedLE_replicate s.length⟩
  have h1 : cyclicDescentCount s = 1 := by omega
  rw [cyclicDescentCount_def, Finset.card_eq_one] at h1
  obtain ⟨d, hd⟩ := h1
  let i := (d.1 + 1) % s.length
  refine ⟨i, Nat.mod_lt _ hL, List.sortedLE_iff_isChain.mpr <|
    List.isChain_iff_getElem.mpr fun m hm => ?_⟩
  rw [List.length_rotate] at hm
  have hm1 : (s.rotate i)[m] = s[(m + i) % s.length]'(Nat.mod_lt _ hL) := by
    rw [List.getElem_rotate]
  have hm2 : (s.rotate i)[m + 1] = s[((m + i) % s.length + 1) % s.length]'(Nat.mod_lt _ hL) := by
    simp only [List.getElem_rotate]; congr 1; rw [Nat.mod_add_mod, Nat.add_right_comm]
  rw [hm1, hm2]; by_contra hlt; rw [not_le] at hlt
  have hmem : (⟨(m + i) % s.length, Nat.mod_lt _ hL⟩ : Fin s.length) ∈ ({d} : Finset _) := by
    rw [← hd]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
  have heq : (m + i) % s.length = d.1 := congrArg Fin.val (Finset.mem_singleton.mp hmem)
  have hcalc : (m + i) % s.length = (d.1 + (m + 1)) % s.length := by
    dsimp only [i]; rw [Nat.add_mod_mod, show m + (d.1 + 1) = d.1 + (m + 1) by omega]
  rw [hcalc] at heq; have := d.isLt
  by_cases hsum : d.1 + (m + 1) < s.length
  · rw [Nat.mod_eq_of_lt hsum] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

/-- Chain (`List.IsChain (· ≤ ·)`) characterization of cyclic sequences. -/
theorem isCyclicSeq_iff_exists_rotate_sorted {n : ℕ} {s : List (Fin n)} :
    IsCyclicSeq s ↔ s = [] ∨ ∃ i < s.length, (s.rotate i).IsChain (· ≤ ·) := by
  simp_rw [← List.sortedLE_iff_isChain]; exact isCyclicSeq_iff_exists_rotate_sortedLE

/-- Sorted-rotation (`List.SortedGE`) characterization of anti-cyclic sequences. -/
theorem isAntiCyclicSeq_iff_exists_rotate_sortedGE {n : ℕ} {s : List (Fin n)} :
    IsAntiCyclicSeq s ↔ s = [] ∨ ∃ i < s.length, (s.rotate i).SortedGE := by
  rw [isAntiCyclicSeq_iff_isCyclicSeq_map_rhoPerm, isCyclicSeq_iff_exists_rotate_sortedLE]
  simp only [List.map_eq_nil_iff, List.length_map, ← List.map_rotate,
    (rhoPerm_strictAnti n).sortedLE_listMap]

/-- Pairwise `(· ≥ ·)` characterization of anti-cyclic sequences. -/
theorem isAntiCyclicSeq_iff_exists_rotate_pairwise_ge {n : ℕ} {s : List (Fin n)} :
    IsAntiCyclicSeq s ↔ s = [] ∨ ∃ i < s.length, (s.rotate i).Pairwise (· ≥ ·) := by
  simp_rw [← List.sortedGE_iff_pairwise]; exact isAntiCyclicSeq_iff_exists_rotate_sortedGE

/-- Uniqueness of the sorted-rotation cut index for a non-constant non-empty cyclic sequence. -/
theorem existsUnique_rotate_sortedLE_of_isCyclicSeq {n : ℕ} {s : List (Fin n)}
    (hs : IsCyclicSeq s) (hne : s ≠ [])
    (hconst : ¬(2 ≤ s.length ∧ ∃ c : Fin n, s = List.replicate s.length c)) :
    ∃! i : ℕ, i < s.length ∧ (s.rotate i).SortedLE := by
  obtain ⟨i, hi_lt, hi_sort⟩ := (isCyclicSeq_iff_exists_rotate_sortedLE.mp hs).resolve_left hne
  refine ⟨i, ⟨hi_lt, hi_sort⟩, fun j ⟨hj_lt, hj_sort⟩ => ?_⟩
  have hL : 0 < s.length := List.length_pos_of_ne_nil hne
  rcases Nat.lt_or_ge s.length 2 with hL1 | hL2
  · omega
  have hne0 : cyclicDescentCount s ≠ 0 :=
    fun h0 => hconst ⟨hL2, (cyclicDescentCount_eq_zero_iff_replicate hne).mp h0⟩
  have h1 : cyclicDescentCount s = 1 := by have := (isCyclicSeq_def s).mp hs; omega
  rw [cyclicDescentCount_def, Finset.card_eq_one] at h1
  obtain ⟨d, hd⟩ := h1
  have hcut : ∀ k < s.length, (s.rotate k).SortedLE → k = (d.1 + 1) % s.length := by
    intro k hk_lt hk_sort
    have hd_mem : s[(d.1 + 1) % s.length]'(Nat.mod_lt _ d.pos) < s[d.1] := by
      have hmem : d ∈ Finset.univ.filter (fun m : Fin s.length =>
          s[(m.1 + 1) % s.length]'(Nat.mod_lt _ m.pos) < s[m.1]) :=
        hd ▸ Finset.mem_singleton_self d
      exact (Finset.mem_filter.mp hmem).2
    let m := (d.1 + (s.length - k)) % s.length
    have hm_lt : m < s.length := Nat.mod_lt _ hL
    have hmk : (m + k) % s.length = d.1 := by
      dsimp only [m]
      rw [Nat.mod_add_mod, show d.1 + (s.length - k) + k = d.1 + s.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt d.isLt]
    have hm_last : m = s.length - 1 := by
      by_contra hne_last
      have hm1_lt : m + 1 < s.length := by omega
      have hle := hk_sort.getElem_le_getElem_of_le (i := m) (j := m + 1)
        (hi := by simpa using hm_lt) (hj := by simpa using hm1_lt) (Nat.le_succ m)
      have hr1 : (s.rotate k)[m]'(by simpa using hm_lt) = s[d.1] := by
        simp [List.getElem_rotate, hmk]
      have hr2 : (s.rotate k)[m + 1]'(by simpa using hm1_lt) =
          s[(d.1 + 1) % s.length]'(Nat.mod_lt _ d.pos) := by
        simp only [List.getElem_rotate]; congr 1
        rw [show m + 1 + k = (m + k) + 1 by omega, ← Nat.mod_add_mod, hmk]
      exact not_lt_of_ge (hr1 ▸ hr2 ▸ hle) hd_mem
    have hk_calc : (m + 1 + k) % s.length = (d.1 + 1) % s.length := by
      rw [show m + 1 + k = (m + k) + 1 by omega, ← Nat.mod_add_mod, hmk]
    have hm1_eq : (m + 1 + k) % s.length = k := by
      rw [hm_last, show s.length - 1 + 1 + k = k + s.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
    omega
  rw [hcut j hj_lt hj_sort, hcut i hi_lt hi_sort]

/-- Uniqueness of the sorted-rotation cut index for a non-constant non-empty anti-cyclic
sequence. -/
theorem existsUnique_rotate_sortedGE_of_isAntiCyclicSeq {n : ℕ} {s : List (Fin n)}
    (hs : IsAntiCyclicSeq s) (hne : s ≠ [])
    (hconst : ¬(2 ≤ s.length ∧ ∃ c : Fin n, s = List.replicate s.length c)) :
    ∃! i : ℕ, i < s.length ∧ (s.rotate i).SortedGE := by
  have hs' : IsCyclicSeq (s.map (rhoPerm n)) := isCyclicSeq_map_rhoPerm_iff.mpr hs
  have hne' : s.map (rhoPerm n) ≠ [] := mt List.map_eq_nil_iff.mp hne
  have hconst' : ¬(2 ≤ (s.map (rhoPerm n)).length ∧
      ∃ c : Fin n, s.map (rhoPerm n) = List.replicate (s.map (rhoPerm n)).length c) := by
    rintro ⟨h2, c, hc⟩
    refine hconst ⟨by simpa using h2, rhoPerm n c, List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩⟩
    have := congrArg (rhoPerm n) ((List.eq_replicate_iff.mp hc).2 _ (List.mem_map_of_mem hx))
    simpa [← Equiv.Perm.mul_apply, rhoPerm_mul_self] using this
  obtain ⟨i, ⟨hi_lt, hi_sort⟩, huniq⟩ :=
    existsUnique_rotate_sortedLE_of_isCyclicSeq hs' hne' hconst'
  rw [List.length_map] at hi_lt
  rw [← List.map_rotate, (rhoPerm_strictAnti n).sortedLE_listMap] at hi_sort
  refine ⟨i, ⟨hi_lt, hi_sort⟩, fun j ⟨hj_lt, hj_sort⟩ => huniq j ⟨by simpa using hj_lt, ?_⟩⟩
  rwa [← List.map_rotate, (rhoPerm_strictAnti n).sortedLE_listMap]


end Papers.arxiv_2402_05777
