module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Petersen, Ibrahim Salama, "Arrival of
   information at a target set in a network", arXiv:2406.13033,
   https://arxiv.org/abs/2406.13033, DOI: https://doi.org/10.1007/s00605-025-02066-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13033.Relations

import Mathlib.Data.Finset.Card

/-!
# Relation Degree, Known Relations, and the Relation-Finding Algorithm

Section 4 results and Section 6 stabilization time bound from *Arrival of information at a target
set in a network* (`arXiv:2406.13033`, `Arrival2025_03_14.tex`): relation degree `HasDegree` and
degree sets $\mathcal{D}_n$ (Definition 4.1), the evolving relation matrix `relMatrix` $R_n$, known
relation sets $\mathcal{K}_n$, height `HasHeight`, soundness of the discovery procedure
(Proposition 4.2 forward direction and Remark 4.3), and finite termination in at most $d^2$ rounds
(Section 6, Computing time).

## Main declarations

* `Papers.arxiv_2406_13033.HasDegree`, `Papers.arxiv_2406_13033.degreeSet`,
  `Papers.arxiv_2406_13033.hasDegree_zero_iff`,
  `Papers.arxiv_2406_13033.canReplaceAt_one_iff_of_pos`,
  `Papers.arxiv_2406_13033.hasDegree_one_iff_of_pos`,
  `Papers.arxiv_2406_13033.hasDegree_one_iff_isZeroOne`,
  `Papers.arxiv_2406_13033.canReplace_iff_exists_hasDegree`.
* `Papers.arxiv_2406_13033.relMatrix`, `Papers.arxiv_2406_13033.knownRelations`,
  `Papers.arxiv_2406_13033.HasHeight`.
* `Papers.arxiv_2406_13033.relMatrix_eq_of_pos_of_le`,
  `Papers.arxiv_2406_13033.relMatrix_pos_of_le`,
  `Papers.arxiv_2406_13033.knownRelations_mono`,
  `Papers.arxiv_2406_13033.relMatrix_succ_pos_iff`,
  `Papers.arxiv_2406_13033.relMatrix_succ_pos_iff_followerFinset`,
  `Papers.arxiv_2406_13033.relMatrix_one_pos_iff`,
  `Papers.arxiv_2406_13033.relMatrix_one_pos_iff_isZeroOne`.
* `Papers.arxiv_2406_13033.canReplaceAt_of_relMatrix_pos`,
  `Papers.arxiv_2406_13033.knownRelations_succ_of_forall_follower` (Proposition 4.2 forward),
  `Papers.arxiv_2406_13033.degree_le_height` (Remark 4.3).
* `Papers.arxiv_2406_13033.relMatrix_eq_of_succ_eq`,
  `Papers.arxiv_2406_13033.relMatrix_stabilizes_card_sq` (Section 6 Computing time).

## Source correspondence

* `Arrival2025_03_14.tex`:
  - Section 4:
    * Definition 4.1: `HasDegree`, `degreeSet`, `hasDegree_zero_iff`,
      `hasDegree_one_iff_of_pos`, `hasDegree_one_iff_isZeroOne`.
    * Evolving relation matrix $R_n$, $\mathcal{K}_n$, and height: `relMatrix`, `knownRelations`,
      `HasHeight`, `relMatrix_one_pos_iff_isZeroOne`.
    * Proposition 4.2 forward direction: `knownRelations_succ_of_forall_follower`,
      `canReplaceAt_of_relMatrix_pos`. (The converse relies on Proposition 5.4 (1) and requires
      row-essentiality; both are formalized in `Papers.arxiv_2406_13033.SwitchReplace`.)
    * Remark 4.3: `degree_le_height`.
  - Section 6 (Computing time):
    * `relMatrix_eq_of_succ_eq`, `relMatrix_stabilizes_card_sq`.
-/

@[expose] public section

namespace Papers.«arxiv_2406_13033»

open Set

/-! ### Part 1: Degree of a replacement relation and degree sets -/

section Degree

variable {D R : Type*} [Zero R] [LT R]

/-- **Definition (`\label{def:degree}`)**: a relation $i \Rightarrow j$ has degree `n` if `n` is
the smallest height at which `CanReplaceAt A k n i j` holds. -/
def HasDegree (A : Matrix D D R) (k n : ℕ) (i j : D) : Prop :=
  CanReplaceAt A k n i j ∧ ∀ m < n, ¬ CanReplaceAt A k m i j

/-- Definitional expansion of `HasDegree`. -/
theorem hasDegree_def (A : Matrix D D R) (k n : ℕ) (i j : D) :
    HasDegree A k n i j = (CanReplaceAt A k n i j ∧ ∀ m < n, ¬ CanReplaceAt A k m i j) := rfl

/-- Characterization of `HasDegree A k n i j`. -/
@[simp, grind =]
theorem hasDegree_iff {A : Matrix D D R} {k n : ℕ} {i j : D} :
    HasDegree A k n i j ↔ CanReplaceAt A k n i j ∧ ∀ m < n, ¬ CanReplaceAt A k m i j := Iff.rfl

/-- The set $\mathcal{D}_n$ of relations `(i, j)` of degree `n`. -/
def degreeSet (A : Matrix D D R) (k n : ℕ) : Set (D × D) :=
  {p | HasDegree A k n p.1 p.2}

/-- Definitional expansion of `degreeSet`. -/
theorem degreeSet_def (A : Matrix D D R) (k n : ℕ) :
    degreeSet A k n = {p | HasDegree A k n p.1 p.2} := rfl

/-- Membership characterization for `degreeSet A k n`. -/
@[simp, grind =]
theorem mem_degreeSet_iff {A : Matrix D D R} {k n : ℕ} {p : D × D} :
    p ∈ degreeSet A k n ↔ HasDegree A k n p.1 p.2 := Iff.rfl

/-- Each relation has at most one degree. -/
theorem hasDegree_unique {A : Matrix D D R} {k m n : ℕ} {i j : D}
    (hm : HasDegree A k m i j) (hn : HasDegree A k n i j) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hn.2 m hlt hm.1
  · exact hm.2 n hlt hn.1

/-- Relations of degree `0` are precisely the diagonal pairs `i = j`. -/
theorem hasDegree_zero_iff {A : Matrix D D R} {k : ℕ} {i j : D} :
    HasDegree A k 0 i j ↔ i = j := by
  simp [HasDegree, canReplaceAt_zero]

/-- For $k \ge 1$, $i \Rightarrow_1 j$ holds if and only if every allowed follower of `i` is an
allowed follower of `j`. -/
theorem canReplaceAt_one_iff_of_pos {A : Matrix D D R} {k : ℕ} (hk : 1 ≤ k) {i j : D} :
    CanReplaceAt A k 1 i j ↔ ∀ c : D, 0 < A i c → 0 < A j c := by
  refine ⟨fun hrep c hc ↦ ?_, canReplaceAt_one_of_support_le⟩
  let lam : List (Fin k) → D := fun x ↦ if x = [] then i else c
  have hvalid : IsAllowedSubtree A k 1 lam := fun x hx g ↦ by
    obtain rfl : x = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hx)
    simpa [lam] using hc
  obtain ⟨lam', hlam', hroot', hagree'⟩ := hrep lam hvalid rfl
  let g0 : Fin k := ⟨0, hk⟩
  have hmem : [g0] ∈ treeLevel k 1 := mem_treeLevel_iff.mpr rfl
  have hpos := hlam' [] Nat.zero_lt_one g0
  rw [hroot', List.nil_append, hagree' [g0] hmem] at hpos
  simpa [lam] using hpos

/-- For $k \ge 1$, `HasDegree A k 1 i j` holds iff `i ≠ j` and every allowed follower of `i` is
an allowed follower of `j`. -/
theorem hasDegree_one_iff_of_pos {A : Matrix D D R} {k : ℕ} (hk : 1 ≤ k) {i j : D} :
    HasDegree A k 1 i j ↔ i ≠ j ∧ ∀ c : D, 0 < A i c → 0 < A j c := by
  rw [hasDegree_iff, canReplaceAt_one_iff_of_pos hk]
  refine ⟨fun ⟨h1, hm⟩ ↦ ⟨?_, h1⟩, fun ⟨hne, h1⟩ ↦ ⟨h1, fun m hm ↦ ?_⟩⟩
  · have h0 := hm 0 Nat.zero_lt_one
    rwa [canReplaceAt_zero] at h0
  · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
    rwa [canReplaceAt_zero]

/-- Line 392: for a `{0, 1}`-matrix `A` and $k \ge 1$, `HasDegree A k 1 i j` holds iff `i ≠ j`
and $A_i \le A_j$ entrywise. -/
theorem hasDegree_one_iff_isZeroOne {A : Matrix D D ℕ} (h01 : A.IsZeroOne) {k : ℕ} (hk : 1 ≤ k)
    {i j : D} :
    HasDegree A k 1 i j ↔ i ≠ j ∧ ∀ c : D, A i c ≤ A j c := by
  rw [hasDegree_one_iff_of_pos hk]
  refine and_congr_right fun _ ↦ forall_congr' fun c ↦ ?_
  rcases h01 i c with hi | hi <;> rcases h01 j c with hj | hj <;> simp [hi, hj]

/-- Replacement `i ⇒ j` holds if and only if `(i, j)` has a well-defined finite degree. -/
theorem canReplace_iff_exists_hasDegree {A : Matrix D D R} {k : ℕ} {i j : D} :
    CanReplace A k i j ↔ ∃ n : ℕ, HasDegree A k n i j := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n, hn.1⟩⟩
  let n := Nat.find h
  exact ⟨n, Nat.find_spec h, fun m hm ↦ Nat.find_min h hm⟩

end Degree

/-! ### Part 2: Relation matrix `R_n`, known relations `K_n`, and soundness -/

section RelMatrix

variable {D : Type*}

/-- The evolving $d \times d$ relation-discovery matrix `relMatrix A n` ($R_n$):
`R_0 = I`, and at Round `n + 1` an entry `(i, j)` previously equal to `0` becomes `n + 1` iff
every allowed follower `a` of `i` can be matched to some allowed follower `b` of `j` with
`0 < R_n a b`. -/
noncomputable def relMatrix (A : Matrix D D ℕ) : ℕ → Matrix D D ℕ
  | 0 => Matrix.of fun i j ↦ @ite ℕ (i = j) (Classical.propDecidable _) 1 0
  | n + 1 =>
      Matrix.of fun i j ↦
        if 0 < relMatrix A n i j then relMatrix A n i j
        else @ite ℕ (∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b)
          (Classical.propDecidable _) (n + 1) 0

/-- Round `0` expansion `relMatrix A 0`. -/
theorem relMatrix_zero (A : Matrix D D ℕ) :
    relMatrix A 0 =
      Matrix.of fun i j ↦ @ite ℕ (i = j) (Classical.propDecidable _) 1 0 := rfl

/-- Entrywise evaluation of `relMatrix A 0`. -/
@[grind =]
theorem relMatrix_zero_apply (A : Matrix D D ℕ) (i j : D) :
    relMatrix A 0 i j = @ite ℕ (i = j) (Classical.propDecidable _) 1 0 := rfl

/-- Diagonal entry of `relMatrix A 0`. -/
theorem relMatrix_zero_self (A : Matrix D D ℕ) (i : D) : relMatrix A 0 i i = 1 := by
  rw [relMatrix_zero_apply]
  exact ite_eq_left rfl

/-- Off-diagonal entry of `relMatrix A 0`. -/
theorem relMatrix_zero_of_ne (A : Matrix D D ℕ) {i j : D} (hne : i ≠ j) :
    relMatrix A 0 i j = 0 := by
  rw [relMatrix_zero_apply]
  exact ite_eq_right hne

/-- Successor expansion of `relMatrix A (n + 1)`. -/
theorem relMatrix_succ (A : Matrix D D ℕ) (n : ℕ) :
    relMatrix A (n + 1) =
      Matrix.of fun i j ↦
        if 0 < relMatrix A n i j then relMatrix A n i j
        else @ite ℕ (∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b)
          (Classical.propDecidable _) (n + 1) 0 := rfl

/-- Entrywise evaluation of `relMatrix A (n + 1)`. -/
theorem relMatrix_succ_apply (A : Matrix D D ℕ) (n : ℕ) (i j : D) :
    relMatrix A (n + 1) i j =
      if 0 < relMatrix A n i j then relMatrix A n i j
      else @ite ℕ (∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b)
        (Classical.propDecidable _) (n + 1) 0 := rfl

/-- When `0 < relMatrix A n i j`, Round `n + 1` preserves `relMatrix A n i j`. -/
theorem relMatrix_succ_apply_of_pos {A : Matrix D D ℕ} {n : ℕ} {i j : D}
    (hpos : 0 < relMatrix A n i j) :
    relMatrix A (n + 1) i j = relMatrix A n i j := by
  rw [relMatrix_succ_apply, ite_eq_left hpos]

/-- When `relMatrix A n i j = 0` and all allowed followers of `i` match allowed followers of `j`
under `relMatrix A n`, Round `n + 1` sets entry `(i, j)` to `n + 1`. -/
theorem relMatrix_succ_apply_of_step {A : Matrix D D ℕ} {n : ℕ} {i j : D}
    (hz : relMatrix A n i j = 0)
    (hstep : ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b) :
    relMatrix A (n + 1) i j = n + 1 := by
  rw [relMatrix_succ_apply, ite_eq_right (by omega), ite_eq_left hstep]

/-- When `relMatrix A n i j = 0` and the matching step fails, Round `n + 1` leaves entry `(i, j)`
at `0`. -/
theorem relMatrix_succ_apply_of_not_step {A : Matrix D D ℕ} {n : ℕ} {i j : D}
    (hz : relMatrix A n i j = 0)
    (hstep : ¬ ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b) :
    relMatrix A (n + 1) i j = 0 := by
  rw [relMatrix_succ_apply, ite_eq_right (by omega), ite_eq_right hstep]

/-- Replacing `A` by `supportMatrix A` yields the identical evolving matrix `relMatrix`. -/
@[simp]
theorem relMatrix_supportMatrix (A : Matrix D D ℕ) (n : ℕ) :
    relMatrix (supportMatrix A) n = relMatrix A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext i j
    by_cases hpos : 0 < relMatrix A n i j
    · rw [relMatrix_succ_apply_of_pos (ih ▸ hpos), relMatrix_succ_apply_of_pos hpos, ih]
    · have hz : relMatrix A n i j = 0 := Nat.eq_zero_of_not_pos hpos
      have hiff :
          (∀ a : D, 0 < supportMatrix A i a →
            ∃ b : D, 0 < supportMatrix A j b ∧ 0 < relMatrix (supportMatrix A) n a b) ↔
          (∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b) := by
        simp [ih]
      by_cases hstep : ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b
      · rw [relMatrix_succ_apply_of_step (ih ▸ hz) (hiff.mpr hstep),
          relMatrix_succ_apply_of_step hz hstep]
      · rw [relMatrix_succ_apply_of_not_step (ih ▸ hz) (mt hiff.mp hstep),
          relMatrix_succ_apply_of_not_step hz hstep]

/-- At Round `0`, `0 < relMatrix A 0 i j` holds iff `i = j`. -/
@[simp, grind =]
theorem relMatrix_zero_pos_iff {A : Matrix D D ℕ} {i j : D} :
    0 < relMatrix A 0 i j ↔ i = j := by
  by_cases h : i = j
  · subst h; simp [relMatrix_zero_self]
  · simp [relMatrix_zero_of_ne A h, h]

/-- Once `0 < relMatrix A n i j`, its value remains constant across all subsequent rounds. -/
theorem relMatrix_eq_of_pos_of_le {A : Matrix D D ℕ} {m n : ℕ} (hmn : m ≤ n) {i j : D}
    (hpos : 0 < relMatrix A m i j) : relMatrix A n i j = relMatrix A m i j := by
  induction hmn with
  | refl => rfl
  | @step k _ ih =>
    rw [relMatrix_succ_apply_of_pos (ih ▸ hpos), ih]

/-- Monotonicity of positive entries: `0 < relMatrix A m i j` persists for all `n ≥ m`. -/
theorem relMatrix_pos_of_le {A : Matrix D D ℕ} {m n : ℕ} (hmn : m ≤ n) {i j : D}
    (hpos : 0 < relMatrix A m i j) : 0 < relMatrix A n i j := by
  rwa [relMatrix_eq_of_pos_of_le hmn hpos]

/-- Diagonal entries of `relMatrix A n` are always `1` (`> 0`). -/
@[simp]
theorem relMatrix_diag (A : Matrix D D ℕ) (n : ℕ) (i : D) : relMatrix A n i i = 1 := by
  rw [relMatrix_eq_of_pos_of_le (Nat.zero_le n) (relMatrix_zero_pos_iff.mpr rfl),
    relMatrix_zero_self]

/-- Positivity at Round `n + 1`: `0 < relMatrix A (n + 1) i j` holds iff every allowed follower
`a` of `i` matches some allowed follower `b` of `j` with `0 < relMatrix A n a b`. -/
theorem relMatrix_succ_pos_iff {A : Matrix D D ℕ} {n : ℕ} {i j : D} :
    0 < relMatrix A (n + 1) i j ↔
      ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A n a b := by
  induction n generalizing i j with
  | zero =>
    by_cases h0 : 0 < relMatrix A 0 i j
    · rw [relMatrix_succ_apply_of_pos h0]
      obtain rfl : i = j := relMatrix_zero_pos_iff.mp h0
      exact ⟨fun _ a ha ↦ ⟨a, ha, relMatrix_zero_pos_iff.mpr rfl⟩, fun _ ↦ h0⟩
    · have hz : relMatrix A 0 i j = 0 := Nat.eq_zero_of_not_pos h0
      by_cases hc : ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A 0 a b
      · rw [relMatrix_succ_apply_of_step hz hc]
        exact ⟨fun _ ↦ hc, fun _ ↦ Nat.zero_lt_one⟩
      · rw [relMatrix_succ_apply_of_not_step hz hc]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hc⟩
  | succ n ih =>
    by_cases h0 : 0 < relMatrix A (n + 1) i j
    · rw [relMatrix_succ_apply_of_pos h0]
      refine ⟨fun _ a ha ↦ ?_, fun _ ↦ h0⟩
      obtain ⟨b, hjb, hab⟩ := (ih (i := i) (j := j)).mp h0 a ha
      exact ⟨b, hjb, relMatrix_pos_of_le (Nat.le_succ _) hab⟩
    · have hz : relMatrix A (n + 1) i j = 0 := Nat.eq_zero_of_not_pos h0
      by_cases hc : ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A (n + 1) a b
      · rw [relMatrix_succ_apply_of_step hz hc]
        exact ⟨fun _ ↦ hc, fun _ ↦ Nat.zero_lt_succ _⟩
      · rw [relMatrix_succ_apply_of_not_step hz hc]
        exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h hc⟩

/-- Positivity at Round `n + 1` expressed via `followerFinset` for `{0, 1}`-matrices. -/
theorem relMatrix_succ_pos_iff_followerFinset [Fintype D] {A : Matrix D D ℕ} (h01 : A.IsZeroOne)
    {n : ℕ} {i j : D} :
    0 < relMatrix A (n + 1) i j ↔
      ∀ a ∈ followerFinset A i, ∃ b ∈ followerFinset A j, 0 < relMatrix A n a b := by
  rw [relMatrix_succ_pos_iff]
  refine forall_congr' fun a ↦ ?_
  have hi : 0 < A i a ↔ a ∈ followerFinset A i := by
    rw [mem_followerFinset_iff]
    rcases h01 i a with h | h <;> simp [h]
  refine imp_congr hi (exists_congr fun b ↦ and_congr_left fun _ ↦ ?_)
  rw [mem_followerFinset_iff]
  rcases h01 j b with h | h <;> simp [h]

/-- Line 425: at Round `1`, `0 < relMatrix A 1 i j` iff every allowed follower of `i` is an allowed
follower of `j`. -/
theorem relMatrix_one_pos_iff {A : Matrix D D ℕ} {i j : D} :
    0 < relMatrix A 1 i j ↔ ∀ a : D, 0 < A i a → 0 < A j a := by
  rw [relMatrix_succ_pos_iff]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ⟨a, h a ha, relMatrix_zero_pos_iff.mpr rfl⟩⟩
  obtain ⟨b, hjb, hab⟩ := h a ha
  obtain rfl : a = b := relMatrix_zero_pos_iff.mp hab
  exact hjb

/-- Line 425 for `{0, 1}`-matrices: `0 < relMatrix A 1 i j` iff $A_i \le A_j$ entrywise. -/
theorem relMatrix_one_pos_iff_isZeroOne {A : Matrix D D ℕ} (h01 : A.IsZeroOne) {i j : D} :
    0 < relMatrix A 1 i j ↔ ∀ c : D, A i c ≤ A j c := by
  rw [relMatrix_one_pos_iff]
  refine forall_congr' fun c ↦ ?_
  rcases h01 i c with hi | hi <;> rcases h01 j c with hj | hj <;> simp [hi, hj]

/-- The set $\mathcal{K}_n$ of relations discovered by the algorithm after Round `n`. -/
def knownRelations (A : Matrix D D ℕ) (n : ℕ) : Set (D × D) :=
  {p | 0 < relMatrix A n p.1 p.2}

/-- Definitional expansion of `knownRelations`. -/
theorem knownRelations_def (A : Matrix D D ℕ) (n : ℕ) :
    knownRelations A n = {p | 0 < relMatrix A n p.1 p.2} := rfl

/-- Membership characterization for `knownRelations A n`. -/
@[simp, grind =]
theorem mem_knownRelations_iff {A : Matrix D D ℕ} {n : ℕ} {p : D × D} :
    p ∈ knownRelations A n ↔ 0 < relMatrix A n p.1 p.2 := Iff.rfl

/-- At Round `0`, $\mathcal{K}_0$ consists precisely of the diagonal pairs `(i, i)`. -/
@[simp]
theorem knownRelations_zero (A : Matrix D D ℕ) :
    knownRelations A 0 = {p : D × D | p.1 = p.2} := by
  ext ⟨i, j⟩
  rw [mem_knownRelations_iff, relMatrix_zero_pos_iff]
  rfl

/-- Known relation sets grow monotonically across rounds (`\mathcal{K}_m \subseteq \mathcal{K}_n`
for `m ≤ n`). -/
theorem knownRelations_mono {A : Matrix D D ℕ} {m n : ℕ} (hmn : m ≤ n) :
    knownRelations A m ⊆ knownRelations A n := fun _ hp ↦ relMatrix_pos_of_le hmn hp

/-- **Height** of a relation discovered at Round `n`: `HasHeight A n i j` means `(i, j)` becomes
positive in `relMatrix` at Round `n` (`n` is the minimal round where `0 < relMatrix A n i j`). -/
def HasHeight (A : Matrix D D ℕ) (n : ℕ) (i j : D) : Prop :=
  0 < relMatrix A n i j ∧ ∀ m < n, ¬ 0 < relMatrix A m i j

/-- Definitional expansion of `HasHeight`. -/
theorem hasHeight_def (A : Matrix D D ℕ) (n : ℕ) (i j : D) :
    HasHeight A n i j = (0 < relMatrix A n i j ∧ ∀ m < n, ¬ 0 < relMatrix A m i j) := rfl

/-- Characterization of `HasHeight A n i j`. -/
@[simp, grind =]
theorem hasHeight_iff {A : Matrix D D ℕ} {n : ℕ} {i j : D} :
    HasHeight A n i j ↔ 0 < relMatrix A n i j ∧ ∀ m < n, ¬ 0 < relMatrix A m i j := Iff.rfl

/-- Each discovered relation has a unique height. -/
theorem hasHeight_unique {A : Matrix D D ℕ} {m n : ℕ} {i j : D}
    (hm : HasHeight A m i j) (hn : HasHeight A n i j) : m = n := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hn.2 m hlt hm.1
  · exact hm.2 n hlt hn.1

/-- Relations of height `0` are precisely the diagonal pairs `i = j`. -/
theorem hasHeight_zero_iff {A : Matrix D D ℕ} {i j : D} :
    HasHeight A 0 i j ↔ i = j := by
  simp [HasHeight]

/-- **Algorithm soundness**: every relation discovered at or before Round `n` (`0 < relMatrix A n
i j`) satisfies `CanReplaceAt A k n i j`. -/
theorem canReplaceAt_of_relMatrix_pos {A : Matrix D D ℕ} {k n : ℕ} {i j : D}
    (hpos : 0 < relMatrix A n i j) : CanReplaceAt A k n i j := by
  induction n generalizing i j with
  | zero =>
    obtain rfl : i = j := relMatrix_zero_pos_iff.mp hpos
    exact canReplaceAt_refl A k 0 i
  | succ n ih =>
    rw [relMatrix_succ_pos_iff] at hpos
    refine canReplaceAt_succ_of_forall_pos fun c hc ↦ ?_
    obtain ⟨b, hjb, hcb⟩ := hpos c hc
    exact ⟨b, hjb, ih hcb⟩

/-- **Proposition (`\label{prop:sum}`, forward direction)**: if for every `a ∈ S(i)` there exists
`b ∈ S(j)` with `0 < relMatrix A n a b`, then `(i, j)` is known after Round `n + 1` and
`i ⇒_{n+1} j`. -/
theorem knownRelations_succ_of_forall_follower [Fintype D] {A : Matrix D D ℕ} (h01 : A.IsZeroOne)
    {k n : ℕ} {i j : D}
    (hstep : ∀ a ∈ followerFinset A i, ∃ b ∈ followerFinset A j, 0 < relMatrix A n a b) :
    (i, j) ∈ knownRelations A (n + 1) ∧ CanReplaceAt A k (n + 1) i j := by
  have hpos : 0 < relMatrix A (n + 1) i j :=
    (relMatrix_succ_pos_iff_followerFinset h01).mpr hstep
  exact ⟨hpos, canReplaceAt_of_relMatrix_pos hpos⟩

/-- **Remark (`\label{rem:suff}`)**: the height of any discovered relation is always greater than
or equal to its degree. -/
theorem degree_le_height {A : Matrix D D ℕ} {k h d : ℕ} {i j : D}
    (hh : HasHeight A h i j) (hd : HasDegree A k d i j) : d ≤ h := by
  by_contra hlt
  exact hd.2 h (Nat.lt_of_not_ge hlt) (canReplaceAt_of_relMatrix_pos hh.1)

end RelMatrix

/-! ### Part 3: Stabilization and Computing-Time Bound (Section 6) -/

section Stabilization

private noncomputable def discoveredPairs {D : Type*} [Fintype D] (A : Matrix D D ℕ)
    (n : ℕ) : Finset (D × D) := by
  classical exact Finset.univ.filter fun p : D × D ↦ 0 < relMatrix A n p.1 p.2

private theorem mem_discoveredPairs_iff {D : Type*} [Fintype D] {A : Matrix D D ℕ} {n : ℕ}
    {p : D × D} :
    p ∈ discoveredPairs A n ↔ 0 < relMatrix A n p.1 p.2 := by
  classical simp [discoveredPairs]

private theorem discoveredPairs_subset_succ {D : Type*} [Fintype D] (A : Matrix D D ℕ) (n : ℕ) :
    discoveredPairs A n ⊆ discoveredPairs A (n + 1) := by
  intro p hp
  rw [mem_discoveredPairs_iff] at hp ⊢
  exact relMatrix_pos_of_le (Nat.le_succ n) hp

private theorem relMatrix_eq_succ_of_discoveredPairs_eq {D : Type*} [Fintype D]
    {A : Matrix D D ℕ} {n : ℕ}
    (heq : discoveredPairs A (n + 1) = discoveredPairs A n) :
    relMatrix A (n + 1) = relMatrix A n := by
  ext i j
  by_cases h0 : 0 < relMatrix A n i j
  · exact relMatrix_eq_of_pos_of_le (Nat.le_succ n) h0
  · have hnot0 : (i, j) ∉ discoveredPairs A n := fun h ↦ h0 (mem_discoveredPairs_iff.mp h)
    have hnot1 : (i, j) ∉ discoveredPairs A (n + 1) := heq ▸ hnot0
    have h0' : ¬ 0 < relMatrix A (n + 1) i j := fun h ↦ hnot1 (mem_discoveredPairs_iff.mpr h)
    rw [Nat.eq_zero_of_not_pos h0, Nat.eq_zero_of_not_pos h0']

private theorem relMatrix_succ_succ_eq_succ_of_succ_eq {D : Type*} {A : Matrix D D ℕ} {m : ℕ}
    (hm : relMatrix A (m + 1) = relMatrix A m) :
    relMatrix A (m + 2) = relMatrix A (m + 1) := by
  ext i j
  by_cases h0 : 0 < relMatrix A m i j
  · rw [relMatrix_eq_of_pos_of_le (n := m + 2) (by omega) h0,
      relMatrix_eq_of_pos_of_le (n := m + 1) (by omega) h0]
  · have hnot1 : ¬ 0 < relMatrix A (m + 1) i j := by rwa [hm]
    have hcond0 : ¬ ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A m a b :=
      fun hc ↦ hnot1 (relMatrix_succ_pos_iff.mpr hc)
    have hcond1 : ¬ ∀ a : D, 0 < A i a → ∃ b : D, 0 < A j b ∧ 0 < relMatrix A (m + 1) a b := by
      simpa [hm] using hcond0
    have hz1 : relMatrix A (m + 1) i j = 0 := Nat.eq_zero_of_not_pos hnot1
    have hz2 : relMatrix A (m + 2) i j = 0 :=
      Nat.eq_zero_of_not_pos (mt relMatrix_succ_pos_iff.mp hcond1)
    rw [hz2, hz1]

/-- Once `relMatrix A (n + 1) = relMatrix A n`, all subsequent rounds leave `relMatrix` unchanged.
-/
theorem relMatrix_eq_of_succ_eq {D : Type*} {A : Matrix D D ℕ} {n : ℕ}
    (heq : relMatrix A (n + 1) = relMatrix A n) :
    ∀ m ≥ n, relMatrix A m = relMatrix A n := by
  have hdiff : ∀ d : ℕ, relMatrix A (n + (d + 1)) = relMatrix A (n + d) := by
    intro d
    induction d with
    | zero => exact heq
    | succ d ih =>
      rw [show n + (d + 1 + 1) = n + d + 2 by omega, show n + (d + 1) = n + d + 1 by omega]
      exact relMatrix_succ_succ_eq_succ_of_succ_eq ih
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => rfl
  | succ r ih => exact (hdiff r).trans ih

private theorem discoveredPairs_card_add_one_le_of_ne {D : Type*} [Fintype D]
    {A : Matrix D D ℕ} {n : ℕ} (hne : relMatrix A (n + 1) ≠ relMatrix A n) :
    (discoveredPairs A n).card + 1 ≤ (discoveredPairs A (n + 1)).card := by
  have hsub := discoveredPairs_subset_succ A n
  have hneq : discoveredPairs A (n + 1) ≠ discoveredPairs A n := fun heq ↦
    hne (relMatrix_eq_succ_of_discoveredPairs_eq heq)
  exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hneq h.symm⟩)

/-- **Section 6 (Computing time, lines 1010–1011)**: the $d \times d$ matrix `relMatrix A`
stabilizes after at most $d^2 = (\mathrm{card}\ D)^2$ rounds, so
`relMatrix A n = relMatrix A ((Fintype.card D) ^ 2)` for all `n ≥ (Fintype.card D) ^ 2`. -/
theorem relMatrix_stabilizes_card_sq {D : Type*} [Fintype D] (A : Matrix D D ℕ) {n : ℕ}
    (hn : (Fintype.card D) ^ 2 ≤ n) :
    relMatrix A n = relMatrix A ((Fintype.card D) ^ 2) := by
  let N := (Fintype.card D) ^ 2
  have hfix : relMatrix A (N + 1) = relMatrix A N := by
    by_contra hne
    have hstep : ∀ r ≤ N, relMatrix A (r + 1) ≠ relMatrix A r := fun r hr heq ↦
      hne (by
        rw [relMatrix_eq_of_succ_eq heq (N + 1) (by omega),
          relMatrix_eq_of_succ_eq heq N hr])
    have hcard : ∀ r ≤ N + 1, r ≤ (discoveredPairs A r).card := by
      intro r
      induction r with
      | zero => intro _; exact Nat.zero_le _
      | succ r ih =>
        intro hr
        have h1 := ih (Nat.le_of_succ_le hr)
        have h2 := discoveredPairs_card_add_one_le_of_ne (hstep r (Nat.succ_le_succ_iff.mp hr))
        omega
    have hle : (discoveredPairs A (N + 1)).card ≤ Fintype.card (D × D) := by
      classical exact Finset.card_filter_le _ _
    have hsq : Fintype.card (D × D) = N := by
      rw [Fintype.card_prod, ← Nat.pow_two]
    have hbig := hcard (N + 1) le_rfl
    omega
  exact relMatrix_eq_of_succ_eq hfix n hn

end Stabilization

end Papers.«arxiv_2406_13033»
