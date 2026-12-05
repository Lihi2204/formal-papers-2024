module
/- Source paper attribution (adapted work):
   Adapted from Ramon Códamo, Plamen Koshlukov (https://arxiv.org/abs/2402.13982); copyright (c)
   2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2402.13982/README.md. -/
public import Papers.arxiv_2402_13982.PWOS
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
/-!
# Sequence Well-Orders and Higman Subword PWOS on `V(Q_n)` and `V = V₁ ⊔ V₂`
Formalization of Section 3 of `main.tex` (lines 183–234):
trimmed sequences `TrimmedSeq n` (`ℕ →₀ (Fin n → ℕ)`), the componentwise subword partial
well-order `SubwordSeq n`, the linear well-orders `SeqOrder n` (colexicographic on `V(Q_1)`,
weight-graded colexicographic on `V(Q_2)`, tail-pair-first on `V(Q_n)` for `n ≥ 3`), the combined
space `V = V₁ ⊔ V₂` (`Vislwo`, `Vispwos`, `subwordV_pwos_tfae`), monotone shift embeddings
(`shiftSeq`, `shiftSeq1`, `shiftSeq2`, `shiftV`, `shiftV1`, `shiftV2`), and benchmark witnesses.
## Main declarations
- `OrderSeq.TrimmedSeq`, `OrderSeq.seqCoord`, `OrderSeq.TrimmedSeq.equivFun`,
  `OrderSeq.TrimmedSeq.coord_ext`, `OrderSeq.toTrimmedSeqOne`, `OrderSeq.trimmedSeqOneEquiv`,
  `OrderSeq.TrimmedSeq.equivPiOne`, `OrderSeq.seqBound`, `OrderSeq.toTrimmedList`,
  `OrderSeq.ofTrimmedList`, `OrderSeq.trimmedSeqEquivTrimmedList`, `OrderSeq.seqCoordSum`,
  `OrderSeq.seqWeight`.
- `OrderSeq.subwordSeqLE`, `OrderSeq.subwordSeqLE_iff_exists_orderEmbedding`,
  `OrderSeq.SubwordSeq`, `OrderSeq.toSubwordSeq`, `OrderSeq.ofSubwordSeq`,
  `OrderSeq.SubwordSeq.instPartialOrder`, `OrderSeq.SubwordSeq.instWellQuasiOrderedLE`.
- `OrderSeq.SeqOrder`, `OrderSeq.toSeqOrder`, `OrderSeq.ofSeqOrder`, `OrderSeq.RevCoordKey`,
  `OrderSeq.SeqOrderKey`, `OrderSeq.seqOrderKey`, `OrderSeq.SeqOrder.instLinearOrder`,
  `OrderSeq.SeqOrder.instWellFoundedLT`, `OrderSeq.SeqOrder.lt_one_iff`,
  `OrderSeq.SeqOrder.lt_two_iff`, `OrderSeq.tailPair`, `OrderSeq.SeqOrder.lt_add_three_iff`,
  `OrderSeq.SeqOrder.lt_three_iff`, `OrderSeq.SeqOrder.lt_of_three_le`.
- `OrderSeq.InV2`, `OrderSeq.V1`, `OrderSeq.V2`, `OrderSeq.V`, `OrderSeq.Vislwo`,
  `OrderSeq.subwordVLE`, `OrderSeq.SubwordV`, `OrderSeq.toSubwordV`, `OrderSeq.ofSubwordV`,
  `OrderSeq.SubwordV.instPartialOrder`, `OrderSeq.SubwordV.instWellQuasiOrderedLE`,
  `OrderSeq.Vispwos`, `OrderSeq.subwordV_pwos_tfae`.
- `OrderSeq.shiftSeq`, `OrderSeq.shiftSeq1`, `OrderSeq.shiftSeq2`,
  `OrderSeq.shiftSeq1_comp_shiftSeq2`, `OrderSeq.shiftSeq2_comp_shiftSeq1`,
  `OrderSeq.seqCoordSum_shiftSeq`, `OrderSeq.seqWeight_shiftSeq`, `OrderSeq.InV2.shiftSeq`,
  `OrderSeq.InV2.shiftSeq1`, `OrderSeq.InV2.shiftSeq2`, `OrderSeq.shiftSeq_strictMono`,
  `OrderSeq.shiftSeq1_strictMono`, `OrderSeq.shiftSeq2_strictMono`,
  `OrderSeq.subwordSeqLE_iff_exists_le_shiftSeq`, `OrderSeq.shiftV`, `OrderSeq.shiftV1`,
  `OrderSeq.shiftV2`, `OrderSeq.shiftV_strictMono`, `OrderSeq.shiftV1_strictMono`,
  `OrderSeq.shiftV2_strictMono`.

## Source correspondence

- Line 191 (`main.tex`): `OrderSeq.TrimmedSeq`,
  `OrderSeq.subwordSeqLE`, `OrderSeq.SubwordSeq`, `OrderSeq.SubwordSeq.instPartialOrder`,
  `OrderSeq.SubwordSeq.instWellQuasiOrderedLE`.
- Line 193: `OrderSeq.SeqOrder 1`, `OrderSeq.SeqOrder.lt_one_iff`.
- Line 195: `OrderSeq.seqCoord`, `OrderSeq.TrimmedSeq.equivFun`, `OrderSeq.TrimmedSeq.equivPiOne`.
- Line 197: `OrderSeq.seqCoordSum`, `OrderSeq.seqWeight`, `OrderSeq.SeqOrder 2`,
  `OrderSeq.SeqOrder.lt_two_iff`.
- Line 199: `OrderSeq.SeqOrder (m + 3)`, `OrderSeq.SeqOrder.lt_add_three_iff`,
  `OrderSeq.SeqOrder.lt_of_three_le`.
- Line 201: `OrderSeq.InV2`, `OrderSeq.V1`, `OrderSeq.V2`, `OrderSeq.V`.
- `\label{Vislwo}` (lines 203–206): `OrderSeq.Vislwo`.
- `\label{Vispwos}` (lines 212–217): `OrderSeq.subwordVLE`, `OrderSeq.SubwordV`,
  `OrderSeq.Vispwos`, `OrderSeq.subwordV_pwos_tfae`.
- Line 223: `OrderSeq.shiftSeq`, `OrderSeq.shiftSeq1`, `OrderSeq.shiftSeq2`, `OrderSeq.shiftV`,
  `OrderSeq.shiftV1`, `OrderSeq.shiftV2`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2402_13982

namespace OrderSeq

section TrimmedSequences

/-- Finite sequences in `Q_n = ℕ^n` modulo trailing-zero completion via `ℕ →₀ (Fin n → ℕ)`. -/
abbrev TrimmedSeq (n : ℕ) : Type := ℕ →₀ (Fin n → ℕ)

/-- The `j`-th coordinate sequence `{u_i^{(j)}} : ℕ →₀ ℕ` of `u : TrimmedSeq n`. -/
def seqCoord {n : ℕ} (u : TrimmedSeq n) (j : Fin n) : ℕ →₀ ℕ := u.mapRange (fun v ↦ v j) rfl

theorem seqCoord_def {n : ℕ} (u : TrimmedSeq n) (j : Fin n) :
    seqCoord u j = u.mapRange (fun v ↦ v j) rfl := rfl
@[simp, grind =] theorem seqCoord_apply {n : ℕ} (u : TrimmedSeq n) (j : Fin n) (i : ℕ) :
    seqCoord u j i = u i j := rfl
@[simp] theorem seqCoord_zero (n : ℕ) (j : Fin n) : seqCoord (0 : TrimmedSeq n) j = 0 := by
  ext i; rfl
@[simp] theorem seqCoord_add {n : ℕ} (u v : TrimmedSeq n) (j : Fin n) :
    seqCoord (u + v) j = seqCoord u j + seqCoord v j := by ext i; simp
@[simp] theorem seqCoord_single {n : ℕ} (i : ℕ) (a : Fin n → ℕ) (j : Fin n) :
    seqCoord (Finsupp.single i a) j = Finsupp.single i (a j) := by
  ext k; by_cases h : i = k <;> simp [h]
theorem seqCoord_mono {n : ℕ} {u v : TrimmedSeq n} (h : u ≤ v) (j : Fin n) :
    seqCoord u j ≤ seqCoord v j := fun i ↦ h i j

/-- Coordinate extensionality for `OrderSeq.TrimmedSeq`. -/
theorem TrimmedSeq.coord_ext {n : ℕ} {u v : TrimmedSeq n}
    (h : ∀ j : Fin n, seqCoord u j = seqCoord v j) : u = v := by
  ext i j; exact DFunLike.congr_fun (h j) i

/-- Canonical bijection between `TrimmedSeq n` and `n`-tuples `Fin n → (ℕ →₀ ℕ)`. -/
def TrimmedSeq.equivFun {n : ℕ} : TrimmedSeq n ≃ (Fin n → (ℕ →₀ ℕ)) where
  toFun u j := seqCoord u j
  invFun f := Finsupp.onFinset (Finset.univ.biUnion fun j ↦ (f j).support) (fun i j ↦ f j i) (by
    intro i hi; obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.mpr hj⟩)
  left_inv u := TrimmedSeq.coord_ext fun j ↦ by ext i; rfl
  right_inv f := by ext j i; rfl

@[simp] theorem TrimmedSeq.equivFun_apply {n : ℕ} (u : TrimmedSeq n) (j : Fin n) :
    TrimmedSeq.equivFun u j = seqCoord u j := rfl
@[simp] theorem TrimmedSeq.equivFun_symm_apply {n : ℕ} (f : Fin n → (ℕ →₀ ℕ))
    (i : ℕ) (j : Fin n) : TrimmedSeq.equivFun.symm f i j = f j i := rfl
@[simp] theorem seqCoord_equivFun_symm {n : ℕ} (f : Fin n → (ℕ →₀ ℕ)) (j : Fin n) :
    seqCoord (TrimmedSeq.equivFun.symm f) j = f j := by ext i; rfl

/-- Canonical embedding of `ℕ →₀ ℕ` into `TrimmedSeq 1`. -/
def toTrimmedSeqOne (s : ℕ →₀ ℕ) : TrimmedSeq 1 := s.mapRange (fun m _ ↦ m) rfl

@[simp] theorem toTrimmedSeqOne_apply (s : ℕ →₀ ℕ) (i : ℕ) (j : Fin 1) :
    toTrimmedSeqOne s i j = s i := rfl
@[simp] theorem seqCoord_toTrimmedSeqOne (s : ℕ →₀ ℕ) (j : Fin 1) :
    seqCoord (toTrimmedSeqOne s) j = s := by ext i; rfl
@[simp] theorem toTrimmedSeqOne_seqCoord (u : TrimmedSeq 1) :
    toTrimmedSeqOne (seqCoord u 0) = u := by ext i j; rw [Fin.eq_zero j]; rfl

/-- Canonical bijection `TrimmedSeq 1 ≃ (ℕ →₀ ℕ)`. -/
def trimmedSeqOneEquiv : TrimmedSeq 1 ≃ (ℕ →₀ ℕ) where
  toFun u := seqCoord u 0
  invFun := toTrimmedSeqOne
  left_inv := toTrimmedSeqOne_seqCoord
  right_inv s := seqCoord_toTrimmedSeqOne s 0

@[simp] theorem trimmedSeqOneEquiv_apply (u : TrimmedSeq 1) :
    trimmedSeqOneEquiv u = seqCoord u 0 := rfl
@[simp] theorem trimmedSeqOneEquiv_symm_apply (s : ℕ →₀ ℕ) :
    trimmedSeqOneEquiv.symm s = toTrimmedSeqOne s := rfl

/-- Canonical bijection `TrimmedSeq n ≃ (Fin n → TrimmedSeq 1)` identifying `V(Q_n)` with
`V(Q_1)^n`. -/
def TrimmedSeq.equivPiOne {n : ℕ} : TrimmedSeq n ≃ (Fin n → TrimmedSeq 1) :=
  TrimmedSeq.equivFun.trans (Equiv.piCongrRight fun _ ↦ trimmedSeqOneEquiv.symm)

@[simp] theorem TrimmedSeq.equivPiOne_apply {n : ℕ} (u : TrimmedSeq n) (j : Fin n) :
    TrimmedSeq.equivPiOne u j = toTrimmedSeqOne (seqCoord u j) := rfl
@[simp] theorem TrimmedSeq.equivPiOne_symm_apply {n : ℕ} (f : Fin n → TrimmedSeq 1)
    (i : ℕ) (j : Fin n) : TrimmedSeq.equivPiOne.symm f i j = f j i 0 := rfl

/-- Strict upper bound on the support of `u : TrimmedSeq n`. -/
def seqBound {n : ℕ} (u : TrimmedSeq n) : ℕ := u.support.sup Nat.succ

theorem seqBound_def {n : ℕ} (u : TrimmedSeq n) : seqBound u = u.support.sup Nat.succ := rfl
@[simp] theorem seqBound_zero (n : ℕ) : seqBound (0 : TrimmedSeq n) = 0 := by simp [seqBound]

/-- Every index `k ≥ seqBound u` evaluates to `0`. -/
theorem apply_eq_zero_of_seqBound_le {n : ℕ} {u : TrimmedSeq n} {k : ℕ}
    (hk : seqBound u ≤ k) : u k = 0 := by
  by_contra hne
  have hle : Nat.succ k ≤ seqBound u :=
    Finset.le_sup (f := Nat.succ) (Finsupp.mem_support_iff.mpr hne)
  omega

/-- Every index where `u` is nonzero lies strictly below `seqBound u`. -/
theorem lt_seqBound_of_ne_zero {n : ℕ} {u : TrimmedSeq n} {k : ℕ} (hk : u k ≠ 0) :
    k < seqBound u := by
  by_contra hle; exact hk (apply_eq_zero_of_seqBound_le (Nat.not_lt.mp hle))

theorem seqBound_le_iff {n : ℕ} {u : TrimmedSeq n} {N : ℕ} :
    seqBound u ≤ N ↔ ∀ k ≥ N, u k = 0 := by
  refine ⟨fun hN k hk ↦ apply_eq_zero_of_seqBound_le (hN.trans hk), fun h ↦ ?_⟩
  refine Finset.sup_le fun k hk ↦ ?_
  have hkne : u k ≠ 0 := Finsupp.mem_support_iff.mp hk
  by_contra hnot; exact hkne (h k (by omega))

/-- If `u ≠ 0`, then `0 < seqBound u` and `u (seqBound u - 1) ≠ 0`. -/
theorem seqBound_pos_and_last_ne_zero {n : ℕ} {u : TrimmedSeq n} (hu : u ≠ 0) :
    0 < seqBound u ∧ u (seqBound u - 1) ≠ 0 := by
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    Finset.exists_mem_eq_sup u.support (Finsupp.support_nonempty_iff.mpr hu) Nat.succ
  change seqBound u = m.succ at hm_eq
  rw [hm_eq]; exact ⟨Nat.succ_pos m, Finsupp.mem_support_iff.mp hm_mem⟩

@[simp] theorem seqBound_eq_zero_iff {n : ℕ} {u : TrimmedSeq n} : seqBound u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ apply_eq_zero_of_seqBound_le (h ▸ Nat.zero_le i), ?_⟩
  rintro rfl; exact seqBound_zero n

/-- Canonical trimmed list representation of `u : TrimmedSeq n` with no trailing `0`. -/
def toTrimmedList {n : ℕ} (u : TrimmedSeq n) :
    {l : List (Fin n → ℕ) // l.getLast? ≠ some 0} :=
  ⟨List.ofFn (fun i : Fin (seqBound u) ↦ u i.1), by
    by_cases hu : u = 0
    · simp [hu]
    · obtain ⟨hpos, hlast⟩ := seqBound_pos_and_last_ne_zero hu
      have hne : List.ofFn (fun i : Fin (seqBound u) ↦ u i.1) ≠ [] := by
        rw [← List.length_pos_iff, List.length_ofFn]; exact hpos
      rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
      simpa only [List.length_ofFn, List.getElem_ofFn, ne_eq, Option.some.injEq] using hlast⟩

theorem toTrimmedList_def {n : ℕ} (u : TrimmedSeq n) :
    (toTrimmedList u).1 = List.ofFn (fun i : Fin (seqBound u) ↦ u i.1) := rfl
@[simp] theorem toTrimmedList_length {n : ℕ} (u : TrimmedSeq n) :
    (toTrimmedList u).1.length = seqBound u := List.length_ofFn
@[simp] theorem toTrimmedList_zero (n : ℕ) : (toTrimmedList (0 : TrimmedSeq n)).1 = [] := by
  simp [toTrimmedList]
@[simp] theorem toTrimmedList_getElem {n : ℕ} (u : TrimmedSeq n) {i : ℕ}
    (hi : i < (toTrimmedList u).1.length) : (toTrimmedList u).1[i] = u i := by simp [toTrimmedList]

/-- Inverse construction from a trimmed list (without trailing `0`) to `TrimmedSeq n`. -/
def ofTrimmedList {n : ℕ} (l : {l : List (Fin n → ℕ) // l.getLast? ≠ some 0}) : TrimmedSeq n :=
  Finsupp.onFinset (Finset.range l.1.length) (fun i ↦ if h : i < l.1.length then l.1[i] else 0)
    (fun _ hi ↦ Finset.mem_range.mpr (by by_contra hnot; exact hi (dite_eq_right hnot)))

theorem ofTrimmedList_def {n : ℕ} (l : {l : List (Fin n → ℕ) // l.getLast? ≠ some 0}) (i : ℕ) :
    ofTrimmedList l i = if h : i < l.1.length then l.1[i] else 0 := rfl

private lemma seqBound_ofTrimmedList {n : ℕ}
    (l : {l : List (Fin n → ℕ) // l.getLast? ≠ some 0}) :
    seqBound (ofTrimmedList l) = l.1.length := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi ↦ ?_
    have hne : ofTrimmedList l i ≠ 0 := Finsupp.mem_support_iff.mp hi
    by_contra hnot
    exact hne (by simp [ofTrimmedList_def, show ¬ i < l.1.length by omega])
  · rcases hcases : l.1 with _ | ⟨a, t⟩
    · simp
    · have hne : a :: t ≠ [] := List.cons_ne_nil a t
      have hlast : (a :: t).getLast? = some (a :: t)[(a :: t).length - 1] := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
      have hnz : (a :: t)[(a :: t).length - 1] ≠ 0 := by
        intro hzero; apply l.2; rw [hcases, hlast, hzero]
      have hm_lt : (a :: t).length - 1 < l.1.length := by rw [hcases]; simp
      have hsup : (a :: t).length - 1 ∈ (ofTrimmedList l).support := by
        rw [Finsupp.mem_support_iff, ofTrimmedList_def, dite_eq_left hm_lt]
        simpa only [hcases] using hnz
      have hle := Finset.le_sup (f := Nat.succ) hsup
      change ((a :: t).length - 1).succ ≤ seqBound (ofTrimmedList l) at hle
      have hlen : l.1.length = (a :: t).length := congrArg List.length hcases
      omega

@[simp] theorem toTrimmedList_ofTrimmedList {n : ℕ}
    (l : {l : List (Fin n → ℕ) // l.getLast? ≠ some 0}) : toTrimmedList (ofTrimmedList l) = l := by
  apply Subtype.ext; apply List.ext_getElem
  · simp [seqBound_ofTrimmedList]
  · intro i h1 h2
    have h1' : i < seqBound (ofTrimmedList l) := by simpa only [toTrimmedList_length] using h1
    simp [toTrimmedList_def, ofTrimmedList_def, h2]

@[simp] theorem ofTrimmedList_toTrimmedList {n : ℕ} (u : TrimmedSeq n) :
    ofTrimmedList (toTrimmedList u) = u := by
  refine Finsupp.ext fun i ↦ ?_
  rw [ofTrimmedList_def]
  split_ifs with hi
  · have hi' : i < seqBound u := by simpa only [toTrimmedList_length] using hi
    simp [toTrimmedList_def]
  · exact (apply_eq_zero_of_seqBound_le ((toTrimmedList_length u).symm ▸ Nat.not_lt.mp hi)).symm

/-- Canonical equivalence between `TrimmedSeq n` and trimmed lists (no trailing `0`). -/
def trimmedSeqEquivTrimmedList (n : ℕ) :
    TrimmedSeq n ≃ {l : List (Fin n → ℕ) // l.getLast? ≠ some 0} where
  toFun := toTrimmedList
  invFun := ofTrimmedList
  left_inv := ofTrimmedList_toTrimmedList
  right_inv := toTrimmedList_ofTrimmedList

@[simp] theorem trimmedSeqEquivTrimmedList_apply {n : ℕ} (u : TrimmedSeq n) :
    trimmedSeqEquivTrimmedList n u = toTrimmedList u := rfl
@[simp] theorem trimmedSeqEquivTrimmedList_symm_apply {n : ℕ}
    (l : {l : List (Fin n → ℕ) // l.getLast? ≠ some 0}) :
    (trimmedSeqEquivTrimmedList n).symm l = ofTrimmedList l := rfl
theorem toTrimmedList_injective {n : ℕ} : Function.Injective (toTrimmedList (n := n)) :=
  (trimmedSeqEquivTrimmedList n).injective
theorem ofTrimmedList_injective {n : ℕ} : Function.Injective (ofTrimmedList (n := n)) :=
  (trimmedSeqEquivTrimmedList n).symm.injective

/-- Total sum of the `j`-th coordinate sequence `seqCoord u j`. -/
def seqCoordSum {n : ℕ} (u : TrimmedSeq n) (j : Fin n) : ℕ := (seqCoord u j).sum fun _ m ↦ m

theorem seqCoordSum_def {n : ℕ} (u : TrimmedSeq n) (j : Fin n) :
    seqCoordSum u j = (seqCoord u j).sum fun _ m ↦ m := rfl
@[simp] theorem seqCoordSum_zero (n : ℕ) (j : Fin n) : seqCoordSum (0 : TrimmedSeq n) j = 0 := by
  simp [seqCoordSum]
@[simp] theorem seqCoordSum_add {n : ℕ} (u v : TrimmedSeq n) (j : Fin n) :
    seqCoordSum (u + v) j = seqCoordSum u j + seqCoordSum v j := by
  rw [seqCoordSum, seqCoord_add]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl
@[simp] theorem seqCoordSum_single {n : ℕ} (i : ℕ) (a : Fin n → ℕ) (j : Fin n) :
    seqCoordSum (Finsupp.single i a) j = a j := by simp [seqCoordSum]
theorem seqCoordSum_mono {n : ℕ} {u v : TrimmedSeq n} (h : u ≤ v) (j : Fin n) :
    seqCoordSum u j ≤ seqCoordSum v j :=
  Finsupp.sum_le_sum_index (seqCoord_mono h j) (fun _ _ _ _ hab ↦ hab) fun _ _ ↦ rfl
@[simp] theorem seqCoordSum_eq_zero_iff {n : ℕ} {u : TrimmedSeq n} {j : Fin n} :
    seqCoordSum u j = 0 ↔ seqCoord u j = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [seqCoordSum, h]⟩
  by_contra hne; exact hne (Finset.sum_eq_zero_iff.mp h i (Finsupp.mem_support_iff.mpr hne))

/-- Total weight `∂(u) = ∑_{i, j} u_i^{(j)}` of `u : TrimmedSeq n`. -/
def seqWeight {n : ℕ} (u : TrimmedSeq n) : ℕ := ∑ j : Fin n, seqCoordSum u j

theorem seqWeight_def {n : ℕ} (u : TrimmedSeq n) :
    seqWeight u = ∑ j : Fin n, seqCoordSum u j := rfl
@[simp] theorem seqWeight_zero (n : ℕ) : seqWeight (0 : TrimmedSeq n) = 0 := by simp [seqWeight]
@[simp] theorem seqWeight_add {n : ℕ} (u v : TrimmedSeq n) :
    seqWeight (u + v) = seqWeight u + seqWeight v := by simp [seqWeight, Finset.sum_add_distrib]
@[simp] theorem seqWeight_single {n : ℕ} (i : ℕ) (a : Fin n → ℕ) :
    seqWeight (Finsupp.single i a) = ∑ j : Fin n, a j := by simp [seqWeight]
theorem seqWeight_mono {n : ℕ} {u v : TrimmedSeq n} (h : u ≤ v) : seqWeight u ≤ seqWeight v :=
  Finset.sum_le_sum fun j _ ↦ seqCoordSum_mono h j
theorem seqCoordSum_le_seqWeight {n : ℕ} (u : TrimmedSeq n) (j : Fin n) :
    seqCoordSum u j ≤ seqWeight u :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
@[simp] theorem seqWeight_eq_zero_iff {n : ℕ} {u : TrimmedSeq n} : seqWeight u = 0 ↔ u = 0 := by
  simp only [seqWeight, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    seqCoordSum_eq_zero_iff]
  exact ⟨fun h ↦ TrimmedSeq.coord_ext fun j ↦ (h j).trans (seqCoord_zero n j).symm,
    fun h j ↦ by simp [h]⟩

end TrimmedSequences

section SubwordOrder

/-- Scattered dominated-subword quasi-order `≤_s` on `TrimmedSeq n` induced by `Fin n → ℕ`. -/
def subwordSeqLE {n : ℕ} (u v : TrimmedSeq n) : Prop :=
  _root_.Order.DominatedSubword (· ≤ ·) (toTrimmedList u).1 (toTrimmedList v).1

theorem subwordSeqLE_def {n : ℕ} (u v : TrimmedSeq n) :
    subwordSeqLE u v ↔
      _root_.Order.DominatedSubword (· ≤ ·) (toTrimmedList u).1 (toTrimmedList v).1 :=
  Iff.rfl
@[simp] theorem subwordSeqLE_zero_left {n : ℕ} (v : TrimmedSeq n) : subwordSeqLE 0 v := by
  rw [subwordSeqLE_def, toTrimmedList_zero]; exact _root_.Order.dominatedSubword_nil_left _ _

/-- Equivalence between `subwordSeqLE u v` and existence of an order embedding `φ : ℕ ↪o ℕ`
satisfying `u i j ≤ v (φ i) j` for all `i : ℕ` and `j : Fin n`. -/
theorem subwordSeqLE_iff_exists_orderEmbedding {n : ℕ} {u v : TrimmedSeq n} :
    subwordSeqLE u v ↔ ∃ φ : ℕ ↪o ℕ, ∀ i : ℕ, ∀ j : Fin n, u i j ≤ v (φ i) j := by
  rw [subwordSeqLE_def, _root_.Order.dominatedSubword_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, he⟩
    let φfun : ℕ → ℕ := fun i ↦
      if hi : i < seqBound u then (e ⟨i, (toTrimmedList_length u).symm ▸ hi⟩).1
      else seqBound v + (i - seqBound u)
    have hφ : StrictMono φfun := by
      intro i₁ i₂ hij
      by_cases hi₂ : i₂ < seqBound u
      · have hi₁ : i₁ < seqBound u := hij.trans hi₂
        simp only [φfun, hi₁, hi₂, ↓reduceDIte]; exact e.strictMono hij
      · by_cases hi₁ : i₁ < seqBound u
        · simp only [φfun, hi₁, hi₂, ↓reduceDIte]
          have hlt : (e ⟨i₁, (toTrimmedList_length u).symm ▸ hi₁⟩).1 < seqBound v :=
            toTrimmedList_length v ▸ (e ⟨i₁, (toTrimmedList_length u).symm ▸ hi₁⟩).2
          omega
        · simp only [φfun, hi₁, hi₂, ↓reduceDIte]; omega
    refine ⟨OrderEmbedding.ofStrictMono φfun hφ, fun i j ↦ ?_⟩
    by_cases hi : i < seqBound u
    · have hi' : i < (toTrimmedList u).1.length := (toTrimmedList_length u).symm ▸ hi
      have hrel := he ⟨i, hi'⟩
      have hget_u : (toTrimmedList u).1.get ⟨i, hi'⟩ = u i := by
        simpa only [List.get_eq_getElem] using toTrimmedList_getElem u hi'
      have hget_v : (toTrimmedList v).1.get (e ⟨i, hi'⟩) = v (φfun i) := by
        simpa only [List.get_eq_getElem, φfun, hi, ↓reduceDIte] using
          toTrimmedList_getElem v (e ⟨i, hi'⟩).2
      rw [hget_u, hget_v] at hrel; exact hrel j
    · rw [apply_eq_zero_of_seqBound_le (Nat.not_lt.mp hi)]; exact Nat.zero_le _
  · rintro ⟨φ, hφ⟩
    by_cases hu : u = 0
    · subst hu; rw [toTrimmedList_zero]
      exact _root_.Order.dominatedSubword_iff_exists_orderEmbedding.mp
        (_root_.Order.dominatedSubword_nil_left _ _)
    · obtain ⟨hpos, hlast⟩ := seqBound_pos_and_last_ne_zero hu
      have hne_v : v (φ (seqBound u - 1)) ≠ 0 := by
        intro hv0; apply hlast; ext j
        have hle := hφ (seqBound u - 1) j; rw [hv0] at hle; exact Nat.eq_zero_of_le_zero hle
      have hlt_v : φ (seqBound u - 1) < seqBound v := lt_seqBound_of_ne_zero hne_v
      let efun : Fin (toTrimmedList u).1.length → Fin (toTrimmedList v).1.length := fun k ↦
        ⟨φ k.1, by
          have hk : k.1 < seqBound u := toTrimmedList_length u ▸ k.2
          have hle : k.1 ≤ seqBound u - 1 := by omega
          exact (toTrimmedList_length v).symm ▸ lt_of_le_of_lt (φ.monotone hle) hlt_v⟩
      refine ⟨OrderEmbedding.ofStrictMono efun (fun _ _ hij ↦ φ.strictMono hij), fun k j ↦ ?_⟩
      simp only [List.get_eq_getElem, toTrimmedList_getElem]
      exact hφ k.1 j

/-- Order type alias equipping `TrimmedSeq n` with the subword partial order `subwordSeqLE`. -/
def SubwordSeq (n : ℕ) : Type := TrimmedSeq n
/-- Canonical equivalence from `TrimmedSeq n` to `OrderSeq.SubwordSeq n`. -/
def toSubwordSeq {n : ℕ} : TrimmedSeq n ≃ SubwordSeq n := Equiv.refl _
/-- Canonical equivalence from `OrderSeq.SubwordSeq n` to `TrimmedSeq n`. -/
def ofSubwordSeq {n : ℕ} : SubwordSeq n ≃ TrimmedSeq n := Equiv.refl _

theorem toSubwordSeq_def {n : ℕ} : (toSubwordSeq : TrimmedSeq n ≃ SubwordSeq n) = Equiv.refl _ :=
  rfl
theorem ofSubwordSeq_def {n : ℕ} : (ofSubwordSeq : SubwordSeq n ≃ TrimmedSeq n) = Equiv.refl _ :=
  rfl
@[simp, grind =] theorem toSubwordSeq_symm_eq {n : ℕ} : (@toSubwordSeq n).symm = ofSubwordSeq := rfl
@[simp, grind =] theorem ofSubwordSeq_symm_eq {n : ℕ} : (@ofSubwordSeq n).symm = toSubwordSeq := rfl
@[simp, grind =] theorem toSubwordSeq_ofSubwordSeq {n : ℕ} (u : SubwordSeq n) :
    toSubwordSeq (ofSubwordSeq u) = u := rfl
@[simp, grind =] theorem ofSubwordSeq_toSubwordSeq {n : ℕ} (u : TrimmedSeq n) :
    ofSubwordSeq (toSubwordSeq u) = u := rfl
theorem toSubwordSeq_inj {n : ℕ} {u v : TrimmedSeq n} :
    toSubwordSeq u = toSubwordSeq v ↔ u = v := toSubwordSeq.injective.eq_iff
theorem ofSubwordSeq_inj {n : ℕ} {u v : SubwordSeq n} :
    ofSubwordSeq u = ofSubwordSeq v ↔ u = v := ofSubwordSeq.injective.eq_iff

namespace SubwordSeq

/-- Extensionality for `OrderSeq.SubwordSeq`. -/
@[ext] theorem ext {n : ℕ} {u v : SubwordSeq n} (h : ofSubwordSeq u = ofSubwordSeq v) : u = v := h

/-- Recursor for `OrderSeq.SubwordSeq`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {n : ℕ} {motive : SubwordSeq n → Sort*}
    (toSubwordSeq : ∀ u : TrimmedSeq n, motive (toSubwordSeq u)) :
    ∀ u : SubwordSeq n, motive u := toSubwordSeq

@[simp] protected theorem «forall» {n : ℕ} {p : SubwordSeq n → Prop} :
    (∀ u, p u) ↔ ∀ u : TrimmedSeq n, p (toSubwordSeq u) := Iff.rfl
@[simp] protected theorem «exists» {n : ℕ} {p : SubwordSeq n → Prop} :
    (∃ u, p u) ↔ ∃ u : TrimmedSeq n, p (toSubwordSeq u) := Iff.rfl

/-- `OrderSeq.SubwordSeq n` inherits `Inhabited`. -/
instance instInhabited {n : ℕ} : Inhabited (SubwordSeq n) :=
  inferInstanceAs (Inhabited (TrimmedSeq n))
/-- `OrderSeq.SubwordSeq n` inherits `DecidableEq`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (SubwordSeq n) :=
  inferInstanceAs (DecidableEq (TrimmedSeq n))

/-- Embedding of `SubwordSeq n` into `Order.SubwordWord (Fin n → ℕ)`. -/
def toSubwordWord {n : ℕ} (u : SubwordSeq n) : Order.SubwordWord (Fin n → ℕ) :=
  Order.toSubwordWord (toTrimmedList (ofSubwordSeq u)).1

theorem toSubwordWord_injective {n : ℕ} : Function.Injective (toSubwordWord (n := n)) :=
  fun _ _ h ↦ ext (toTrimmedList_injective (Subtype.ext (Order.toSubwordWord.injective h)))

/-- The subword relation `subwordSeqLE` gives `≤` on `OrderSeq.SubwordSeq n`. -/
instance instLE {n : ℕ} : LE (SubwordSeq n) where
  le u v := subwordSeqLE (ofSubwordSeq u) (ofSubwordSeq v)

theorem le_def {n : ℕ} (u v : SubwordSeq n) :
    (u ≤ v) = subwordSeqLE (ofSubwordSeq u) (ofSubwordSeq v) := rfl
@[simp, grind =] theorem le_iff {n : ℕ} {u v : SubwordSeq n} :
    u ≤ v ↔ subwordSeqLE (ofSubwordSeq u) (ofSubwordSeq v) := Iff.rfl
theorem le_iff_toSubwordWord_le {n : ℕ} {u v : SubwordSeq n} :
    u ≤ v ↔ toSubwordWord u ≤ toSubwordWord v := by
  rw [le_iff, subwordSeqLE_def, toSubwordWord, toSubwordWord, Order.toSubwordWord_le_toSubwordWord]

/-- `OrderSeq.SubwordSeq n` forms a preorder under `subwordSeqLE`. -/
instance instPreorder {n : ℕ} : Preorder (SubwordSeq n) where
  le_refl u := le_iff_toSubwordWord_le.mpr le_rfl
  le_trans _ _ _ huv hvw :=
    le_iff_toSubwordWord_le.mpr
      ((le_iff_toSubwordWord_le.mp huv).trans (le_iff_toSubwordWord_le.mp hvw))

theorem lt_iff {n : ℕ} {u v : SubwordSeq n} :
    u < v ↔ subwordSeqLE (ofSubwordSeq u) (ofSubwordSeq v) ∧
      ¬ subwordSeqLE (ofSubwordSeq v) (ofSubwordSeq u) := lt_iff_le_not_ge

/-- `OrderSeq.SubwordSeq n` forms a partial order under `subwordSeqLE`. -/
instance instPartialOrder {n : ℕ} : PartialOrder (SubwordSeq n) where
  le_antisymm _ _ hab hba :=
    toSubwordWord_injective
      (le_antisymm (le_iff_toSubwordWord_le.mp hab) (le_iff_toSubwordWord_le.mp hba))

/-- Order embedding from `SubwordSeq n` into `Order.SubwordWord (Fin n → ℕ)`. -/
def toSubwordWordEmb {n : ℕ} : SubwordSeq n ↪o Order.SubwordWord (Fin n → ℕ) where
  toFun := toSubwordWord
  inj' := toSubwordWord_injective
  map_rel_iff' := le_iff_toSubwordWord_le.symm

/-- Higman's subword PWOS instance on `OrderSeq.SubwordSeq n`. -/
instance instWellQuasiOrderedLE {n : ℕ} : WellQuasiOrderedLE (SubwordSeq n) := by
  have _ : WellQuasiOrderedLE (Fin n → ℕ) := Order.pi_wellQuasiOrderedLE_of_wellQuasiOrderedLE
  exact toSubwordWordEmb.wellQuasiOrderedLE

end SubwordSeq

theorem toSubwordSeq_le_toSubwordSeq {n : ℕ} {u v : TrimmedSeq n} :
    toSubwordSeq u ≤ toSubwordSeq v ↔ subwordSeqLE u v := Iff.rfl
theorem subwordSeqLE_refl {n : ℕ} (u : TrimmedSeq n) : subwordSeqLE u u :=
  le_rfl (a := toSubwordSeq u)
theorem subwordSeqLE_trans {n : ℕ} {u v w : TrimmedSeq n}
    (huv : subwordSeqLE u v) (hvw : subwordSeqLE v w) : subwordSeqLE u w :=
  (toSubwordSeq_le_toSubwordSeq.mpr huv).trans (toSubwordSeq_le_toSubwordSeq.mpr hvw)
theorem subwordSeqLE_antisymm {n : ℕ} {u v : TrimmedSeq n}
    (huv : subwordSeqLE u v) (hvu : subwordSeqLE v u) : u = v :=
  toSubwordSeq_inj.mp
    (le_antisymm (toSubwordSeq_le_toSubwordSeq.mpr huv) (toSubwordSeq_le_toSubwordSeq.mpr hvu))

end SubwordOrder

section SeqTotalOrder

/-- Order type alias equipping `TrimmedSeq n` with the well-ordered total order of Section 3. -/
def SeqOrder (n : ℕ) : Type := TrimmedSeq n
/-- Canonical equivalence from `TrimmedSeq n` to `OrderSeq.SeqOrder n`. -/
def toSeqOrder {n : ℕ} : TrimmedSeq n ≃ SeqOrder n := Equiv.refl _
/-- Canonical equivalence from `OrderSeq.SeqOrder n` to `TrimmedSeq n`. -/
def ofSeqOrder {n : ℕ} : SeqOrder n ≃ TrimmedSeq n := Equiv.refl _

theorem toSeqOrder_def {n : ℕ} : (toSeqOrder : TrimmedSeq n ≃ SeqOrder n) = Equiv.refl _ := rfl
theorem ofSeqOrder_def {n : ℕ} : (ofSeqOrder : SeqOrder n ≃ TrimmedSeq n) = Equiv.refl _ := rfl
@[simp, grind =] theorem toSeqOrder_symm_eq {n : ℕ} : (@toSeqOrder n).symm = ofSeqOrder := rfl
@[simp, grind =] theorem ofSeqOrder_symm_eq {n : ℕ} : (@ofSeqOrder n).symm = toSeqOrder := rfl
@[simp, grind =] theorem toSeqOrder_ofSeqOrder {n : ℕ} (u : SeqOrder n) :
    toSeqOrder (ofSeqOrder u) = u := rfl
@[simp, grind =] theorem ofSeqOrder_toSeqOrder {n : ℕ} (u : TrimmedSeq n) :
    ofSeqOrder (toSeqOrder u) = u := rfl
theorem toSeqOrder_inj {n : ℕ} {u v : TrimmedSeq n} :
    toSeqOrder u = toSeqOrder v ↔ u = v := toSeqOrder.injective.eq_iff
theorem ofSeqOrder_inj {n : ℕ} {u v : SeqOrder n} :
    ofSeqOrder u = ofSeqOrder v ↔ u = v := ofSeqOrder.injective.eq_iff

namespace SeqOrder

/-- Extensionality for `OrderSeq.SeqOrder`. -/
@[ext] theorem ext {n : ℕ} {u v : SeqOrder n} (h : ofSeqOrder u = ofSeqOrder v) : u = v := h

/-- Recursor for `OrderSeq.SeqOrder`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {n : ℕ} {motive : SeqOrder n → Sort*}
    (toSeqOrder : ∀ u : TrimmedSeq n, motive (toSeqOrder u)) :
    ∀ u : SeqOrder n, motive u := toSeqOrder

@[simp] protected theorem «forall» {n : ℕ} {p : SeqOrder n → Prop} :
    (∀ u, p u) ↔ ∀ u : TrimmedSeq n, p (toSeqOrder u) := Iff.rfl
@[simp] protected theorem «exists» {n : ℕ} {p : SeqOrder n → Prop} :
    (∃ u, p u) ↔ ∃ u : TrimmedSeq n, p (toSeqOrder u) := Iff.rfl

/-- `OrderSeq.SeqOrder n` inherits `Inhabited`. -/
instance instInhabited {n : ℕ} : Inhabited (SeqOrder n) :=
  inferInstanceAs (Inhabited (TrimmedSeq n))
/-- `OrderSeq.SeqOrder n` inherits `DecidableEq`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (SeqOrder n) :=
  inferInstanceAs (DecidableEq (TrimmedSeq n))

end SeqOrder

/-- Iterated lexicographic key storing coordinates `k - 1, ..., 0` as `Colex (ℕ →₀ ℕ)` factors. -/
def RevCoordKey : ℕ → Type
  | 0 => Unit
  | k + 1 => Colex (ℕ →₀ ℕ) ×ₗ RevCoordKey k

/-- `RevCoordKey k` is linearly ordered for every `k : ℕ`. -/
instance instLinearOrderRevCoordKey : ∀ k : ℕ, LinearOrder (RevCoordKey k)
  | 0 => inferInstanceAs (LinearOrder Unit)
  | k + 1 => @Prod.Lex.instLinearOrder _ _ _ (instLinearOrderRevCoordKey k)

/-- `RevCoordKey k` has well-founded `<` for every `k : ℕ`. -/
instance instWellFoundedLTRevCoordKey : ∀ k : ℕ, WellFoundedLT (RevCoordKey k)
  | 0 => inferInstanceAs (WellFoundedLT Unit)
  | k + 1 => @WellFounded.prod_lex _ _ _ _ wellFounded_lt
      (@wellFounded_lt (RevCoordKey k) _ (instWellFoundedLTRevCoordKey k))

/-- Evaluates the first `k` coordinates of `u : TrimmedSeq n` in descending index order. -/
def revCoordKeyOf {n : ℕ} (u : TrimmedSeq n) : ∀ k, k ≤ n → RevCoordKey k
  | 0, _ => ()
  | k + 1, hk => toLex (toColex (seqCoord u ⟨k, hk⟩), revCoordKeyOf u k (Nat.le_of_lt hk))

theorem revCoordKeyOf_eq_iff {n : ℕ} {u v : TrimmedSeq n} :
    ∀ (k : ℕ) (hk : k ≤ n),
      revCoordKeyOf u k hk = revCoordKeyOf v k hk ↔
        ∀ (t : ℕ) (ht : t < k),
          seqCoord u ⟨t, Nat.lt_of_lt_of_le ht hk⟩ = seqCoord v ⟨t, Nat.lt_of_lt_of_le ht hk⟩
  | 0, _ => by refine ⟨fun _ t ht ↦ absurd ht (Nat.not_lt_zero t), fun _ ↦ rfl⟩
  | k + 1, hk => by
    dsimp only [RevCoordKey, revCoordKeyOf]
    simp only [toLex_inj, Prod.mk.injEq, toColex_inj, revCoordKeyOf_eq_iff k (Nat.le_of_lt hk)]
    refine ⟨fun ⟨hk_eq, hlt⟩ t ht ↦ ?_,
      fun h ↦ ⟨h k (Nat.lt_succ_self k), fun t ht ↦ h t (Nat.lt_succ_of_lt ht)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · exact hlt t h
    · exact (Fin.ext h : (⟨t, Nat.lt_of_lt_of_le ht hk⟩ : Fin n) = ⟨k, hk⟩) ▸ hk_eq

theorem revCoordKeyOf_lt_iff {n : ℕ} {u v : TrimmedSeq n} :
    ∀ (k : ℕ) (hk : k ≤ n),
      revCoordKeyOf u k hk < revCoordKeyOf v k hk ↔
        ∃ (t₀ : ℕ) (ht₀ : t₀ < k),
          (∀ (t : ℕ) (ht : t < k), t₀ < t →
            seqCoord u ⟨t, Nat.lt_of_lt_of_le ht hk⟩ = seqCoord v ⟨t, Nat.lt_of_lt_of_le ht hk⟩) ∧
          toColex (seqCoord u ⟨t₀, Nat.lt_of_lt_of_le ht₀ hk⟩) <
            toColex (seqCoord v ⟨t₀, Nat.lt_of_lt_of_le ht₀ hk⟩)
  | 0, _ => by refine ⟨fun h ↦ absurd h (lt_irrefl ()), fun ⟨_, ht₀, _⟩ ↦ absurd ht₀ (by omega)⟩
  | k + 1, hk => by
    dsimp only [RevCoordKey, revCoordKeyOf]
    change (toLex (toColex (seqCoord u ⟨k, hk⟩), revCoordKeyOf u k (Nat.le_of_lt hk)) :
        Colex (ℕ →₀ ℕ) ×ₗ RevCoordKey k) <
      toLex (toColex (seqCoord v ⟨k, hk⟩), revCoordKeyOf v k (Nat.le_of_lt hk)) ↔ _
    rw [Prod.Lex.toLex_lt_toLex]
    simp only [toColex_inj, revCoordKeyOf_lt_iff k (Nat.le_of_lt hk)]
    constructor
    · rintro (hhead | ⟨hhead, t₀, ht₀, htail, hlt⟩)
      · exact ⟨k, Nat.lt_succ_self k, fun t ht hgt ↦ absurd ht (by omega), hhead⟩
      · refine ⟨t₀, Nat.lt_succ_of_lt ht₀, fun t ht hgt ↦ ?_, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
        · exact htail t h hgt
        · exact (Fin.ext h : (⟨t, Nat.lt_of_lt_of_le ht hk⟩ : Fin n) = ⟨k, hk⟩) ▸ hhead
    · rintro ⟨t₀, ht₀, htail, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht₀ with h | h
      · exact Or.inr ⟨htail k (Nat.lt_succ_self k) h, t₀, h,
          fun t ht hgt ↦ htail t (Nat.lt_succ_of_lt ht) hgt, hlt⟩
      · exact Or.inl ((Fin.ext h : (⟨t₀, Nat.lt_of_lt_of_le ht₀ hk⟩ : Fin n) = ⟨k, hk⟩) ▸ hlt)

/-- Well-ordered key type encoding the Section 3 linear order on `SeqOrder n`. -/
def SeqOrderKey : ℕ → Type
  | 0 => Unit
  | 1 => Colex (ℕ →₀ ℕ)
  | 2 => ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))
  | m + 3 => (ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) ×ₗ RevCoordKey (m + 1)

/-- `SeqOrderKey n` is linearly ordered for every `n : ℕ`. -/
instance instLinearOrderSeqOrderKey : ∀ n : ℕ, LinearOrder (SeqOrderKey n)
  | 0 => inferInstanceAs (LinearOrder Unit)
  | 1 => inferInstanceAs (LinearOrder (Colex (ℕ →₀ ℕ)))
  | 2 => inferInstanceAs (LinearOrder (ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))))
  | m + 3 =>
    inferInstanceAs (LinearOrder ((ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) ×ₗ RevCoordKey (m + 1)))

/-- `SeqOrderKey n` has well-founded `<` for every `n : ℕ`. -/
instance instWellFoundedLTSeqOrderKey : ∀ n : ℕ, WellFoundedLT (SeqOrderKey n)
  | 0 => inferInstanceAs (WellFoundedLT Unit)
  | 1 => inferInstanceAs (WellFoundedLT (Colex (ℕ →₀ ℕ)))
  | 2 => inferInstanceAs (WellFoundedLT (ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))))
  | m + 3 =>
    inferInstanceAs
      (WellFoundedLT ((ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) ×ₗ RevCoordKey (m + 1)))

/-- Canonical order-determining embedding of `SeqOrder n` into `SeqOrderKey n`. -/
def seqOrderKey : ∀ {n : ℕ}, SeqOrder n → SeqOrderKey n
  | 0, _ => ()
  | 1, u => toColex (seqCoord (ofSeqOrder u) 0)
  | 2, u => toLex (seqWeight (ofSeqOrder u),
      toLex (toColex (seqCoord (ofSeqOrder u) 1), toColex (seqCoord (ofSeqOrder u) 0)))
  | m + 3, u =>
    let w := ofSeqOrder u
    toLex (toLex (seqCoordSum w ⟨m + 1, by omega⟩ + seqCoordSum w ⟨m + 2, by omega⟩,
        toLex (toColex (seqCoord w ⟨m + 2, by omega⟩), toColex (seqCoord w ⟨m + 1, by omega⟩))),
      revCoordKeyOf w (m + 1) (by omega))

theorem seqOrderKey_injective {n : ℕ} : Function.Injective (@seqOrderKey n) := by
  match n with
  | 0 => intro u v _; exact SeqOrder.ext (TrimmedSeq.coord_ext fun j ↦ Fin.elim0 j)
  | 1 =>
    intro u v h; apply SeqOrder.ext; apply TrimmedSeq.coord_ext; intro j
    rw [Fin.eq_zero j]; exact toColex_inj.mp h
  | 2 =>
    intro u v h; apply SeqOrder.ext; apply TrimmedSeq.coord_ext; intro j
    change (toLex (seqWeight (ofSeqOrder u), toLex (toColex (seqCoord (ofSeqOrder u) 1),
        toColex (seqCoord (ofSeqOrder u) 0))) : ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) =
      toLex (seqWeight (ofSeqOrder v), toLex (toColex (seqCoord (ofSeqOrder v) 1),
        toColex (seqCoord (ofSeqOrder v) 0))) at h
    simp only [toLex_inj, Prod.mk.injEq, toColex_inj] at h
    rcases j with ⟨_ | _ | k, hj⟩
    · exact h.2.2
    · exact h.2.1
    · exact absurd hj (by omega)
  | m + 3 =>
    intro u v h; apply SeqOrder.ext; apply TrimmedSeq.coord_ext; intro j
    change (toLex (toLex (seqCoordSum (ofSeqOrder u) ⟨m + 1, by omega⟩ +
          seqCoordSum (ofSeqOrder u) ⟨m + 2, by omega⟩,
        toLex (toColex (seqCoord (ofSeqOrder u) ⟨m + 2, by omega⟩),
          toColex (seqCoord (ofSeqOrder u) ⟨m + 1, by omega⟩))),
      revCoordKeyOf (ofSeqOrder u) (m + 1) (by omega)) :
        (ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) ×ₗ RevCoordKey (m + 1)) =
      toLex (toLex (seqCoordSum (ofSeqOrder v) ⟨m + 1, by omega⟩ +
          seqCoordSum (ofSeqOrder v) ⟨m + 2, by omega⟩,
        toLex (toColex (seqCoord (ofSeqOrder v) ⟨m + 2, by omega⟩),
          toColex (seqCoord (ofSeqOrder v) ⟨m + 1, by omega⟩))),
      revCoordKeyOf (ofSeqOrder v) (m + 1) (by omega)) at h
    simp only [toLex_inj, Prod.mk.injEq, toColex_inj,
      revCoordKeyOf_eq_iff (n := m + 3) (m + 1) (by omega)] at h
    by_cases hj : j.1 < m + 1
    · exact h.2 j.1 hj
    · rcases (by omega : j.1 = m + 1 ∨ j.1 = m + 2) with hj1 | hj2
      · exact (Fin.ext hj1 : j = ⟨m + 1, by omega⟩) ▸ h.1.2.2
      · exact (Fin.ext hj2 : j = ⟨m + 2, by omega⟩) ▸ h.1.2.1

namespace SeqOrder

/-- Linear order on `SeqOrder n` lifted along `seqOrderKey`. -/
instance instLinearOrder {n : ℕ} : LinearOrder (SeqOrder n) :=
  LinearOrder.lift' seqOrderKey seqOrderKey_injective

/-- Well-foundedness of `<` on `SeqOrder n` pulled back along `seqOrderKey`. -/
instance instWellFoundedLT {n : ℕ} : WellFoundedLT (SeqOrder n) :=
  InvImage.wf seqOrderKey wellFounded_lt

theorem le_iff_key {n : ℕ} {u v : SeqOrder n} : u ≤ v ↔ seqOrderKey u ≤ seqOrderKey v := Iff.rfl
theorem lt_iff_key {n : ℕ} {u v : SeqOrder n} : u < v ↔ seqOrderKey u < seqOrderKey v := Iff.rfl
theorem lt_one_iff_colex {u v : TrimmedSeq 1} :
    toSeqOrder u < toSeqOrder v ↔ toColex (seqCoord u 0) < toColex (seqCoord v 0) := Iff.rfl

/-- Exact `<` characterization on `SeqOrder 1` (`V(Q_1)`). -/
theorem lt_one_iff {u v : TrimmedSeq 1} :
    toSeqOrder u < toSeqOrder v ↔
      ∃ k : ℕ, (∀ j : ℕ, k < j → u j 0 = v j 0) ∧ u k 0 < v k 0 := by
  rw [lt_one_iff_colex, Finsupp.Colex.lt_iff]; rfl

theorem lt_two_iff_colex {u v : TrimmedSeq 2} :
    toSeqOrder u < toSeqOrder v ↔
      seqWeight u < seqWeight v ∨
        (seqWeight u = seqWeight v ∧ toColex (seqCoord u 1) < toColex (seqCoord v 1)) ∨
        (seqWeight u = seqWeight v ∧ seqCoord u 1 = seqCoord v 1 ∧
          toColex (seqCoord u 0) < toColex (seqCoord v 0)) := by
  rw [lt_iff_key]
  change (toLex (seqWeight u, toLex (toColex (seqCoord u 1), toColex (seqCoord u 0))) :
      ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) <
    toLex (seqWeight v, toLex (toColex (seqCoord v 1), toColex (seqCoord v 0))) ↔ _
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  simp only [toColex_inj]; tauto

/-- Exact `<` characterization on `SeqOrder 2` (`V(Q_2)`). -/
theorem lt_two_iff {u v : TrimmedSeq 2} :
    toSeqOrder u < toSeqOrder v ↔
      seqWeight u < seqWeight v ∨
        (seqWeight u = seqWeight v ∧
          toSeqOrder (toTrimmedSeqOne (seqCoord u 1)) <
            toSeqOrder (toTrimmedSeqOne (seqCoord v 1))) ∨
        (seqWeight u = seqWeight v ∧ seqCoord u 1 = seqCoord v 1 ∧
          toSeqOrder (toTrimmedSeqOne (seqCoord u 0)) <
            toSeqOrder (toTrimmedSeqOne (seqCoord v 0))) := lt_two_iff_colex

end SeqOrder

/-- The final coordinate pair `(u^{(n-1)}, u^{(n)})` of `u : TrimmedSeq (m + 3)`. -/
def tailPair {m : ℕ} (u : TrimmedSeq (m + 3)) : TrimmedSeq 2 :=
  u.mapRange (fun v j ↦ if j = 0 then v ⟨m + 1, by omega⟩ else v ⟨m + 2, by omega⟩) (by
    ext j; split_ifs <;> rfl)

@[simp] theorem seqCoord_tailPair_zero {m : ℕ} (u : TrimmedSeq (m + 3)) :
    seqCoord (tailPair u) 0 = seqCoord u ⟨m + 1, by omega⟩ := by ext i; simp [tailPair]
@[simp] theorem seqCoord_tailPair_one {m : ℕ} (u : TrimmedSeq (m + 3)) :
    seqCoord (tailPair u) 1 = seqCoord u ⟨m + 2, by omega⟩ := by ext i; simp [tailPair]
@[simp] theorem seqWeight_tailPair {m : ℕ} (u : TrimmedSeq (m + 3)) :
    seqWeight (tailPair u) =
      seqCoordSum u ⟨m + 1, by omega⟩ + seqCoordSum u ⟨m + 2, by omega⟩ := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [seqWeight, huniv, Finset.sum_pair (by decide), seqCoordSum, seqCoord_tailPair_zero,
    seqCoordSum, seqCoord_tailPair_one]; rfl
@[simp] theorem tailPair_eq_tailPair_iff {m : ℕ} {u v : TrimmedSeq (m + 3)} :
    tailPair u = tailPair v ↔
      seqCoord u ⟨m + 1, by omega⟩ = seqCoord v ⟨m + 1, by omega⟩ ∧
        seqCoord u ⟨m + 2, by omega⟩ = seqCoord v ⟨m + 2, by omega⟩ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ TrimmedSeq.coord_ext fun j ↦ ?_⟩
  · simpa only [seqCoord_tailPair_zero] using congrArg (fun x ↦ seqCoord x 0) h
  · simpa only [seqCoord_tailPair_one] using congrArg (fun x ↦ seqCoord x 1) h
  · rcases j with ⟨_ | _ | k, hj⟩
    · change seqCoord (tailPair u) 0 = seqCoord (tailPair v) 0
      rw [seqCoord_tailPair_zero, seqCoord_tailPair_zero, h1]
    · change seqCoord (tailPair u) 1 = seqCoord (tailPair v) 1
      rw [seqCoord_tailPair_one, seqCoord_tailPair_one, h2]
    · exact absurd hj (by omega)

namespace SeqOrder

/-- Exact `<` characterization on `SeqOrder (m + 3)` (`V(Q_n)` for `n ≥ 3`). -/
theorem lt_add_three_iff {m : ℕ} {u v : TrimmedSeq (m + 3)} :
    toSeqOrder u < toSeqOrder v ↔
      toSeqOrder (tailPair u) < toSeqOrder (tailPair v) ∨
        (tailPair u = tailPair v ∧
          ∃ t₀ : Fin (m + 1),
            (∀ t : Fin (m + 1), t₀ < t →
              seqCoord u ⟨t.1, by omega⟩ = seqCoord v ⟨t.1, by omega⟩) ∧
            toSeqOrder (toTrimmedSeqOne (seqCoord u ⟨t₀.1, by omega⟩)) <
              toSeqOrder (toTrimmedSeqOne (seqCoord v ⟨t₀.1, by omega⟩))) := by
  rw [lt_iff_key]
  change (toLex (toLex (seqCoordSum u ⟨m + 1, by omega⟩ + seqCoordSum u ⟨m + 2, by omega⟩,
      toLex (toColex (seqCoord u ⟨m + 2, by omega⟩), toColex (seqCoord u ⟨m + 1, by omega⟩))),
    revCoordKeyOf u (m + 1) (by omega)) :
      (ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) ×ₗ RevCoordKey (m + 1)) <
    toLex (toLex (seqCoordSum v ⟨m + 1, by omega⟩ + seqCoordSum v ⟨m + 2, by omega⟩,
      toLex (toColex (seqCoord v ⟨m + 2, by omega⟩), toColex (seqCoord v ⟨m + 1, by omega⟩))),
    revCoordKeyOf v (m + 1) (by omega)) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [toLex_inj, Prod.mk.injEq, toColex_inj,
    revCoordKeyOf_lt_iff (n := m + 3) (m + 1) (by omega)]
  have htail_lt :
      (toLex (seqCoordSum u ⟨m + 1, by omega⟩ + seqCoordSum u ⟨m + 2, by omega⟩,
          toLex (toColex (seqCoord u ⟨m + 2, by omega⟩),
            toColex (seqCoord u ⟨m + 1, by omega⟩))) : ℕ ×ₗ (Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ))) <
        toLex (seqCoordSum v ⟨m + 1, by omega⟩ + seqCoordSum v ⟨m + 2, by omega⟩,
          toLex (toColex (seqCoord v ⟨m + 2, by omega⟩),
            toColex (seqCoord v ⟨m + 1, by omega⟩))) ↔
        toSeqOrder (tailPair u) < toSeqOrder (tailPair v) := by
    rw [lt_two_iff_colex]; simp only [seqWeight_tailPair, seqCoord_tailPair_zero,
      seqCoord_tailPair_one]
    rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]; tauto
  have htail_eq :
      (seqCoordSum u ⟨m + 1, by omega⟩ + seqCoordSum u ⟨m + 2, by omega⟩ =
          seqCoordSum v ⟨m + 1, by omega⟩ + seqCoordSum v ⟨m + 2, by omega⟩ ∧
        seqCoord u ⟨m + 2, by omega⟩ = seqCoord v ⟨m + 2, by omega⟩ ∧
        seqCoord u ⟨m + 1, by omega⟩ = seqCoord v ⟨m + 1, by omega⟩) ↔
        tailPair u = tailPair v := by
    rw [tailPair_eq_tailPair_iff]
    exact ⟨fun ⟨_, h2, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by simp only [seqCoordSum_def, h1, h2],
      h2, h1⟩⟩
  rw [htail_lt, htail_eq]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨heq, t₀, ht₀, htail, hlt⟩ ↦
      Or.inr ⟨heq, ⟨t₀, ht₀⟩, fun t ht ↦ htail t.1 t.2 ht, hlt⟩,
    fun h ↦ h.elim Or.inl fun ⟨heq, t₀, htail, hlt⟩ ↦
      Or.inr ⟨heq, t₀.1, t₀.2, fun t ht hgt ↦ htail ⟨t, ht⟩ hgt, hlt⟩⟩

/-- Exact `<` characterization on `SeqOrder 3` (`V(Q_3)`). -/
theorem lt_three_iff {u v : TrimmedSeq 3} :
    toSeqOrder u < toSeqOrder v ↔
      seqCoordSum u 1 + seqCoordSum u 2 < seqCoordSum v 1 + seqCoordSum v 2 ∨
      (seqCoordSum u 1 + seqCoordSum u 2 = seqCoordSum v 1 + seqCoordSum v 2 ∧
        toColex (seqCoord u 2) < toColex (seqCoord v 2)) ∨
      (seqCoordSum u 1 + seqCoordSum u 2 = seqCoordSum v 1 + seqCoordSum v 2 ∧
        seqCoord u 2 = seqCoord v 2 ∧ toColex (seqCoord u 1) < toColex (seqCoord v 1)) ∨
      (seqCoordSum u 1 + seqCoordSum u 2 = seqCoordSum v 1 + seqCoordSum v 2 ∧
        seqCoord u 2 = seqCoord v 2 ∧ seqCoord u 1 = seqCoord v 1 ∧
        toColex (seqCoord u 0) < toColex (seqCoord v 0)) := by
  rw [lt_add_three_iff (m := 0), lt_two_iff_colex, tailPair_eq_tailPair_iff]
  simp only [seqWeight_tailPair, seqCoord_tailPair_one, seqCoord_tailPair_zero, Nat.zero_add]
  constructor
  · rintro ((hsum | ⟨hsum, hlt2⟩ | ⟨hsum, heq2, hlt1⟩) | ⟨⟨h1, h2⟩, ⟨⟨t₀, ht₀⟩, _, hlt⟩⟩)
    · exact Or.inl hsum
    · exact Or.inr (Or.inl ⟨hsum, hlt2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hsum, heq2, hlt1⟩))
    · obtain rfl : t₀ = 0 := Nat.lt_one_iff.mp ht₀
      have h1' : seqCoord u 1 = seqCoord v 1 := h1
      have h2' : seqCoord u 2 = seqCoord v 2 := h2
      exact Or.inr (Or.inr (Or.inr ⟨by simp only [seqCoordSum_def, h1', h2'], h2, h1, hlt⟩))
  · rintro (hsum | ⟨hsum, hlt2⟩ | ⟨hsum, heq2, hlt1⟩ | ⟨_, heq2, heq1, hlt0⟩)
    · exact Or.inl (Or.inl hsum)
    · exact Or.inl (Or.inr (Or.inl ⟨hsum, hlt2⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hsum, heq2, hlt1⟩))
    · exact Or.inr ⟨⟨heq1, heq2⟩, 0, fun t ht ↦ absurd ht (by omega), hlt0⟩

/-- Exact `<` characterization on `SeqOrder n` for any `n ≥ 3`. -/
theorem lt_of_three_le {n : ℕ} (hn : 3 ≤ n) {u v : TrimmedSeq n} :
    toSeqOrder u < toSeqOrder v ↔
      (seqCoordSum u ⟨n - 2, by omega⟩ + seqCoordSum u ⟨n - 1, by omega⟩ <
          seqCoordSum v ⟨n - 2, by omega⟩ + seqCoordSum v ⟨n - 1, by omega⟩) ∨
      (seqCoordSum u ⟨n - 2, by omega⟩ + seqCoordSum u ⟨n - 1, by omega⟩ =
          seqCoordSum v ⟨n - 2, by omega⟩ + seqCoordSum v ⟨n - 1, by omega⟩ ∧
        toColex (seqCoord u ⟨n - 1, by omega⟩) < toColex (seqCoord v ⟨n - 1, by omega⟩)) ∨
      (seqCoordSum u ⟨n - 2, by omega⟩ + seqCoordSum u ⟨n - 1, by omega⟩ =
          seqCoordSum v ⟨n - 2, by omega⟩ + seqCoordSum v ⟨n - 1, by omega⟩ ∧
        seqCoord u ⟨n - 1, by omega⟩ = seqCoord v ⟨n - 1, by omega⟩ ∧
        toColex (seqCoord u ⟨n - 2, by omega⟩) < toColex (seqCoord v ⟨n - 2, by omega⟩)) ∨
      (seqCoord u ⟨n - 1, by omega⟩ = seqCoord v ⟨n - 1, by omega⟩ ∧
        seqCoord u ⟨n - 2, by omega⟩ = seqCoord v ⟨n - 2, by omega⟩ ∧
        ∃ t₀ : Fin n, t₀.1 < n - 2 ∧
          (∀ t : Fin n, t₀ < t → seqCoord u t = seqCoord v t) ∧
          toColex (seqCoord u t₀) < toColex (seqCoord v t₀)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [lt_add_three_iff, lt_two_iff_colex, tailPair_eq_tailPair_iff]
  simp only [seqWeight_tailPair, seqCoord_tailPair_one, seqCoord_tailPair_zero,
    show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
  constructor
  · rintro ((hsum | ⟨hsum, hlt2⟩ | ⟨hsum, heq2, hlt1⟩) | ⟨⟨h1, h2⟩, t₀, htail, hlt⟩)
    · exact Or.inl hsum
    · exact Or.inr (Or.inl ⟨hsum, hlt2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hsum, heq2, hlt1⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨h2, h1, ⟨t₀.1, by omega⟩, t₀.2, fun t hgt ↦ ?_, hlt⟩))
      by_cases htm : t.1 < m + 1
      · exact htail ⟨t.1, htm⟩ hgt
      · rcases (by omega : t.1 = m + 1 ∨ t.1 = m + 2) with ht1 | ht2
        · exact (Fin.ext ht1 : t = ⟨m + 1, by omega⟩) ▸ h1
        · exact (Fin.ext ht2 : t = ⟨m + 2, by omega⟩) ▸ h2
  · rintro (hsum | ⟨hsum, hlt2⟩ | ⟨hsum, heq2, hlt1⟩ | ⟨heq2, heq1, t₀, ht₀, htail, hlt⟩)
    · exact Or.inl (Or.inl hsum)
    · exact Or.inl (Or.inr (Or.inl ⟨hsum, hlt2⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨hsum, heq2, hlt1⟩))
    · exact Or.inr ⟨⟨heq1, heq2⟩, ⟨t₀.1, ht₀⟩, fun t ht ↦ htail ⟨t.1, by omega⟩ ht, hlt⟩

end SeqOrder

end SeqTotalOrder

section CombinedSpaceV

/-- Membership condition defining `V₂ ⊆ V(Q_3)`: `0 < ∂(v^{(2)})` and
`∂(v^{(2)}) = ∂(v^{(3)})` or `∂(v^{(2)}) = ∂(v^{(3)}) + 1`, avoiding truncated subtraction. -/
def InV2 (v : TrimmedSeq 3) : Prop :=
  0 < seqCoordSum v 1 ∧ (seqCoordSum v 1 = seqCoordSum v 2 ∨ seqCoordSum v 1 = seqCoordSum v 2 + 1)

@[simp] theorem inV2_iff {v : TrimmedSeq 3} :
    InV2 v ↔ 0 < seqCoordSum v 1 ∧
      (seqCoordSum v 1 = seqCoordSum v 2 ∨ seqCoordSum v 1 = seqCoordSum v 2 + 1) := Iff.rfl

/-- The first component `V₁ = V(Q_1)` of `V = V₁ ⊔ V₂`. -/
abbrev V1 : Type := SeqOrder 1

/-- The second component `V₂ = {v ∈ V(Q_3) | InV2 v}` equipped with `SeqOrder 3` order. -/
def V2 : Type := {v : TrimmedSeq 3 // InV2 v}
/-- Equivalence from `{v : TrimmedSeq 3 // InV2 v}` to `OrderSeq.V2`. -/
def toV2 : {v : TrimmedSeq 3 // InV2 v} ≃ V2 := Equiv.refl _
/-- Equivalence from `OrderSeq.V2` to `{v : TrimmedSeq 3 // InV2 v}`. -/
def ofV2 : V2 ≃ {v : TrimmedSeq 3 // InV2 v} := Equiv.refl _

namespace V2

/-- Constructor for elements of `OrderSeq.V2`. -/
def mk (v : TrimmedSeq 3) (hv : InV2 v) : V2 := toV2 ⟨v, hv⟩
/-- Underlying `TrimmedSeq 3` sequence of an element of `OrderSeq.V2`. -/
def val (v : V2) : TrimmedSeq 3 := (ofV2 v).1
/-- Proof that `v.val` satisfies `OrderSeq.InV2`. -/
theorem prop (v : V2) : InV2 v.val := (ofV2 v).2

@[simp] theorem val_mk (v : TrimmedSeq 3) (hv : InV2 v) : (mk v hv).val = v := rfl
@[simp] theorem mk_val (v : V2) : mk v.val v.prop = v := rfl
@[simp] theorem ofV2_toV2 (v : {v : TrimmedSeq 3 // InV2 v}) : ofV2 (toV2 v) = v := rfl
@[simp] theorem toV2_ofV2 (v : V2) : toV2 (ofV2 v) = v := rfl

/-- Extensionality for `OrderSeq.V2`. -/
@[ext] theorem ext {u v : V2} (h : u.val = v.val) : u = v := Subtype.ext h
theorem val_injective : Function.Injective V2.val := fun _ _ h ↦ ext h

/-- `OrderSeq.V2` inherits `DecidableEq`. -/
instance instDecidableEq : DecidableEq V2 :=
  inferInstanceAs (DecidableEq {v : TrimmedSeq 3 // InV2 v})
/-- `OrderSeq.V2` is nonempty, inhabited by `(0, y⁰ z¹)`. -/
instance instInhabited : Inhabited V2 :=
  ⟨mk (Finsupp.single 0 fun j : Fin 3 ↦ if j = 1 then 1 else 0) (by simp)⟩
/-- Linear order on `OrderSeq.V2` pulled back from `SeqOrder 3`. -/
instance instLinearOrder : LinearOrder V2 :=
  LinearOrder.lift' (fun v : V2 ↦ toSeqOrder v.val)
    (fun _ _ h ↦ val_injective (toSeqOrder_inj.mp h))
/-- Well-foundedness of `<` on `OrderSeq.V2` pulled back from `SeqOrder 3`. -/
instance instWellFoundedLT : WellFoundedLT V2 :=
  InvImage.wf (fun v : V2 ↦ toSeqOrder v.val) wellFounded_lt

@[simp] theorem le_iff {u v : V2} : u ≤ v ↔ toSeqOrder u.val ≤ toSeqOrder v.val := Iff.rfl
@[simp] theorem lt_iff {u v : V2} : u < v ↔ toSeqOrder u.val < toSeqOrder v.val := Iff.rfl

end V2

/-- The combined ordered set `V = V₁ ⊔ V₂` ordered with `V₁ < V₂`. -/
abbrev V : Type := V1 ⊕ₗ V2

/-- Lemma `Vislwo`: `(V, ≤)` is linearly well ordered. -/
theorem Vislwo :
    IsWellOrder V (· < ·) ∧ ∀ W : Set V, W.Nonempty → ∃ m ∈ W, ∀ x ∈ W, m ≤ x := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_minimal_of_wellFoundedLT (· ∈ W) hW
  exact ⟨m, hm.prop, fun x hx ↦ le_of_not_gt fun hlt ↦ hm.not_lt hx hlt⟩

/-- The subword partial order `≤'` on `V = V₁ ⊔ V₂`. -/
def subwordVLE (x y : V) : Prop :=
  Sum.LiftRel
    (fun u₁ v₁ : V1 ↦ subwordSeqLE (ofSeqOrder u₁) (ofSeqOrder v₁))
    (fun u₂ v₂ : V2 ↦ subwordSeqLE u₂.val v₂.val)
    (ofLex x) (ofLex y)

theorem subwordVLE_def (x y : V) :
    subwordVLE x y ↔
      Sum.LiftRel
        (fun u₁ v₁ : V1 ↦ subwordSeqLE (ofSeqOrder u₁) (ofSeqOrder v₁))
        (fun u₂ v₂ : V2 ↦ subwordSeqLE u₂.val v₂.val)
        (ofLex x) (ofLex y) := Iff.rfl
@[simp] theorem subwordVLE_inl_inl {u₁ v₁ : V1} :
    subwordVLE (Sum.inlₗ u₁) (Sum.inlₗ v₁) ↔ subwordSeqLE (ofSeqOrder u₁) (ofSeqOrder v₁) :=
  Sum.liftRel_inl_inl
@[simp] theorem subwordVLE_inr_inr {u₂ v₂ : V2} :
    subwordVLE (Sum.inrₗ u₂) (Sum.inrₗ v₂) ↔ subwordSeqLE u₂.val v₂.val := Sum.liftRel_inr_inr
@[simp] theorem not_subwordVLE_inl_inr (u₁ : V1) (u₂ : V2) :
    ¬ subwordVLE (Sum.inlₗ u₁) (Sum.inrₗ u₂) := Sum.not_liftRel_inl_inr
@[simp] theorem not_subwordVLE_inr_inl (u₂ : V2) (u₁ : V1) :
    ¬ subwordVLE (Sum.inrₗ u₂) (Sum.inlₗ u₁) := Sum.not_liftRel_inr_inl

/-- Dedicated order type alias equipping `V` with the subword partial order `subwordVLE`. -/
def SubwordV : Type := V
/-- Canonical equivalence from `V` to `OrderSeq.SubwordV`. -/
def toSubwordV : V ≃ SubwordV := Equiv.refl _
/-- Canonical equivalence from `OrderSeq.SubwordV` to `V`. -/
def ofSubwordV : SubwordV ≃ V := Equiv.refl _

theorem toSubwordV_def : (toSubwordV : V ≃ SubwordV) = Equiv.refl _ := rfl
theorem ofSubwordV_def : (ofSubwordV : SubwordV ≃ V) = Equiv.refl _ := rfl
@[simp, grind =] theorem toSubwordV_symm_eq : toSubwordV.symm = ofSubwordV := rfl
@[simp, grind =] theorem ofSubwordV_symm_eq : ofSubwordV.symm = toSubwordV := rfl
@[simp, grind =] theorem toSubwordV_ofSubwordV (x : SubwordV) : toSubwordV (ofSubwordV x) = x := rfl
@[simp, grind =] theorem ofSubwordV_toSubwordV (x : V) : ofSubwordV (toSubwordV x) = x := rfl
theorem toSubwordV_inj {x y : V} : toSubwordV x = toSubwordV y ↔ x = y :=
  toSubwordV.injective.eq_iff
theorem ofSubwordV_inj {x y : SubwordV} : ofSubwordV x = ofSubwordV y ↔ x = y :=
  ofSubwordV.injective.eq_iff

namespace SubwordV

/-- Extensionality for `OrderSeq.SubwordV`. -/
@[ext] theorem ext {x y : SubwordV} (h : ofSubwordV x = ofSubwordV y) : x = y := h

/-- Recursor for `OrderSeq.SubwordV`. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
protected def rec {motive : SubwordV → Sort*} (toSubwordV : ∀ x : V, motive (toSubwordV x)) :
    ∀ x : SubwordV, motive x := toSubwordV

@[simp] protected theorem «forall» {p : SubwordV → Prop} :
    (∀ x, p x) ↔ ∀ x : V, p (toSubwordV x) := Iff.rfl
@[simp] protected theorem «exists» {p : SubwordV → Prop} :
    (∃ x, p x) ↔ ∃ x : V, p (toSubwordV x) := Iff.rfl

/-- `OrderSeq.SubwordV` inherits `Inhabited`. -/
instance instInhabited : Inhabited SubwordV := inferInstanceAs (Inhabited V)
/-- `OrderSeq.SubwordV` inherits `DecidableEq`. -/
instance instDecidableEq : DecidableEq SubwordV := inferInstanceAs (DecidableEq V)

/-- Embedding of `SubwordV` into `SubwordSeq 1 ⊕ SubwordSeq 3`. -/
def toSumSubwordSeq (x : SubwordV) : SubwordSeq 1 ⊕ SubwordSeq 3 :=
  match ofLex (ofSubwordV x) with
  | Sum.inl u₁ => Sum.inl (toSubwordSeq (ofSeqOrder u₁))
  | Sum.inr u₂ => Sum.inr (toSubwordSeq u₂.val)

theorem toSumSubwordSeq_injective : Function.Injective toSumSubwordSeq := by
  intro x y h; apply ext; apply ofLex.injective
  cases hx : ofLex (ofSubwordV x) <;> cases hy : ofLex (ofSubwordV y)
  · simp only [toSumSubwordSeq, hx, hy, Sum.inl.injEq, toSubwordSeq_inj, ofSeqOrder_inj] at h
    rw [h]
  · simp [toSumSubwordSeq, hx, hy] at h
  · simp [toSumSubwordSeq, hx, hy] at h
  · simp only [toSumSubwordSeq, hx, hy, Sum.inr.injEq, toSubwordSeq_inj, V2.val_injective.eq_iff]
      at h
    rw [h]

/-- The relation `subwordVLE` gives `≤` on `OrderSeq.SubwordV`. -/
instance instLE : LE SubwordV where le x y := subwordVLE (ofSubwordV x) (ofSubwordV y)

theorem le_def (x y : SubwordV) : (x ≤ y) = subwordVLE (ofSubwordV x) (ofSubwordV y) := rfl
@[simp, grind =] theorem le_iff {x y : SubwordV} :
    x ≤ y ↔ subwordVLE (ofSubwordV x) (ofSubwordV y) := Iff.rfl
theorem le_iff_toSumSubwordSeq_le {x y : SubwordV} :
    x ≤ y ↔ toSumSubwordSeq x ≤ toSumSubwordSeq y := by
  rw [le_iff, subwordVLE_def]
  cases hx : ofLex (ofSubwordV x) <;> cases hy : ofLex (ofSubwordV y) <;>
    simp [toSumSubwordSeq, hx, hy]

/-- `OrderSeq.SubwordV` forms a preorder under `subwordVLE`. -/
instance instPreorder : Preorder SubwordV where
  le_refl x := le_iff_toSumSubwordSeq_le.mpr le_rfl
  le_trans _ _ _ hxy hyz :=
    le_iff_toSumSubwordSeq_le.mpr
      ((le_iff_toSumSubwordSeq_le.mp hxy).trans (le_iff_toSumSubwordSeq_le.mp hyz))

theorem lt_iff {x y : SubwordV} :
    x < y ↔ subwordVLE (ofSubwordV x) (ofSubwordV y) ∧ ¬ subwordVLE (ofSubwordV y) (ofSubwordV x) :=
  lt_iff_le_not_ge

/-- `OrderSeq.SubwordV` forms a partial order under `subwordVLE`. -/
instance instPartialOrder : PartialOrder SubwordV where
  le_antisymm _ _ hxy hyx :=
    toSumSubwordSeq_injective
      (le_antisymm (le_iff_toSumSubwordSeq_le.mp hxy) (le_iff_toSumSubwordSeq_le.mp hyx))

/-- Order embedding of `SubwordV` into `SubwordSeq 1 ⊕ SubwordSeq 3`. -/
def toSumSubwordSeqEmb : SubwordV ↪o SubwordSeq 1 ⊕ SubwordSeq 3 where
  toFun := toSumSubwordSeq
  inj' := toSumSubwordSeq_injective
  map_rel_iff' := le_iff_toSumSubwordSeq_le.symm

/-- Higman's PWOS instance on `OrderSeq.SubwordV`. -/
instance instWellQuasiOrderedLE : WellQuasiOrderedLE SubwordV :=
  toSumSubwordSeqEmb.wellQuasiOrderedLE

end SubwordV

theorem toSubwordV_le_toSubwordV {x y : V} :
    toSubwordV x ≤ toSubwordV y ↔ subwordVLE x y := Iff.rfl

/-- Lemma `Vispwos`: `(SubwordV, ≤')` is partially well ordered. -/
theorem Vispwos : WellQuasiOrderedLE SubwordV := inferInstance

/-- Connection of `(SubwordV, ≤')` to the six PWOS characterizations in `Order.higman_pwos_tfae`. -/
theorem subwordV_pwos_tfae :
    List.TFAE
      [ ∀ a : ℕ → SubwordV, ∃ φ : ℕ ↪o ℕ, Monotone (a ∘ φ)
      , WellQuasiOrderedLE SubwordV
      , ∀ S : ℕ → Set SubwordV, (∀ n, IsUpperSet (S n)) → (∀ ⦃m n⦄, m ≤ n → S m ⊆ S n) →
          ∃ N : ℕ, ∀ n ≥ N, S n = S N
      , ∀ S : Set SubwordV, S.Nonempty → IsUpperSet S →
          ∃ F : Finset SubwordV, (upperClosure (F : Set SubwordV) : Set SubwordV) = S
      , (¬ ∃ a : ℕ → SubwordV, StrictAnti a) ∧
          (¬ ∃ a : ℕ → SubwordV, Pairwise fun i j ↦ ¬ a i ≤ a j)
      , ∀ S : Set SubwordV, S.Nonempty →
          {x : SubwordV | Minimal (· ∈ S) x}.Nonempty ∧
            {x : SubwordV | Minimal (· ∈ S) x}.Finite ] :=
  Order.higman_pwos_tfae SubwordV

end CombinedSpaceV

section MonotoneShifts

/-- Action of `φ : ℕ ↪o ℕ` on `u : TrimmedSeq n` via `Finsupp.embDomain`. -/
def shiftSeq {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) : TrimmedSeq n :=
  u.embDomain φ.toEmbedding

theorem shiftSeq_def {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    shiftSeq φ u = u.embDomain φ.toEmbedding := rfl
@[simp] theorem shiftSeq_zero (n : ℕ) (φ : ℕ ↪o ℕ) : shiftSeq φ (0 : TrimmedSeq n) = 0 :=
  Finsupp.embDomain_zero φ.toEmbedding
@[simp] theorem shiftSeq_add {n : ℕ} (φ : ℕ ↪o ℕ) (u v : TrimmedSeq n) :
    shiftSeq φ (u + v) = shiftSeq φ u + shiftSeq φ v := Finsupp.embDomain_add φ.toEmbedding u v
@[simp] theorem shiftSeq_single {n : ℕ} (φ : ℕ ↪o ℕ) (i : ℕ) (a : Fin n → ℕ) :
    shiftSeq φ (Finsupp.single i a) = Finsupp.single (φ i) a :=
  Finsupp.embDomain_single φ.toEmbedding i a
@[simp] theorem shiftSeq_apply_map {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (i : ℕ) :
    shiftSeq φ u (φ i) = u i := Finsupp.embDomain_apply_self φ.toEmbedding u i
theorem shiftSeq_apply_of_notMem_range {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) {k : ℕ}
    (hk : k ∉ Set.range φ) : shiftSeq φ u k = 0 :=
  Finsupp.embDomain_of_notMem_range φ.toEmbedding u k hk

@[simp] theorem seqCoord_shiftSeq {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (j : Fin n) :
    seqCoord (shiftSeq φ u) j = (seqCoord u j).embDomain φ.toEmbedding := by
  ext k; by_cases hk : k ∈ Set.range φ
  · obtain ⟨i, rfl⟩ := hk
    rw [seqCoord_apply, shiftSeq_apply_map]
    exact (Finsupp.embDomain_apply_self φ.toEmbedding (seqCoord u j) i).symm
  · rw [seqCoord_apply, shiftSeq_apply_of_notMem_range φ u hk,
      Finsupp.embDomain_of_notMem_range φ.toEmbedding _ k hk]; rfl

@[simp] theorem seqCoordSum_shiftSeq {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (j : Fin n) :
    seqCoordSum (shiftSeq φ u) j = seqCoordSum u j := by
  simp only [seqCoordSum, seqCoord_shiftSeq]; exact Finsupp.sum_embDomain
@[simp] theorem seqWeight_shiftSeq {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    seqWeight (shiftSeq φ u) = seqWeight u := by simp [seqWeight]
@[simp] theorem shiftSeq_inj {n : ℕ} (φ : ℕ ↪o ℕ) {u v : TrimmedSeq n} :
    shiftSeq φ u = shiftSeq φ v ↔ u = v := Finsupp.embDomain_inj

theorem shiftSeq_le_iff {n : ℕ} (φ : ℕ ↪o ℕ) {u v : TrimmedSeq n} :
    shiftSeq φ u ≤ v ↔ ∀ i : ℕ, ∀ j : Fin n, u i j ≤ v (φ i) j := by
  refine ⟨fun h i j ↦ by simpa only [shiftSeq_apply_map] using h (φ i) j, fun h k j ↦ ?_⟩
  by_cases hk : k ∈ Set.range φ
  · obtain ⟨i, rfl⟩ := hk; simpa only [shiftSeq_apply_map] using h i j
  · rw [shiftSeq_apply_of_notMem_range φ u hk]; exact Nat.zero_le _

/-- Characterization of `subwordSeqLE u v` as `∃ φ : ℕ ↪o ℕ, shiftSeq φ u ≤ v`. -/
theorem subwordSeqLE_iff_exists_le_shiftSeq {n : ℕ} {u v : TrimmedSeq n} :
    subwordSeqLE u v ↔ ∃ φ : ℕ ↪o ℕ, shiftSeq φ u ≤ v := by
  simp only [subwordSeqLE_iff_exists_orderEmbedding, shiftSeq_le_iff]

/-- First-factor monotone shift `φ₁ ∈ Φ₁` on `TrimmedSeq n`. -/
def shiftSeq1 (n : ℕ) (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) : TrimmedSeq n :=
  if n ≤ 2 then shiftSeq φ u
  else TrimmedSeq.equivFun.symm fun j ↦
    if j.1 < n - 2 then (seqCoord u j).embDomain φ.toEmbedding else seqCoord u j

/-- Second-factor monotone shift `φ₂ ∈ Φ₂` on `TrimmedSeq n`. -/
def shiftSeq2 (n : ℕ) (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) : TrimmedSeq n :=
  if n ≤ 2 then u
  else TrimmedSeq.equivFun.symm fun j ↦
    if j.1 < n - 2 then seqCoord u j else (seqCoord u j).embDomain φ.toEmbedding

theorem shiftSeq1_of_le {n : ℕ} (hn : n ≤ 2) (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    shiftSeq1 n φ u = shiftSeq φ u := ite_eq_left hn
theorem shiftSeq2_of_le {n : ℕ} (hn : n ≤ 2) (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    shiftSeq2 n φ u = u := ite_eq_left hn

@[simp] theorem seqCoord_shiftSeq1 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (j : Fin n) :
    seqCoord (shiftSeq1 n φ u) j =
      if n ≤ 2 ∨ j.1 < n - 2 then (seqCoord u j).embDomain φ.toEmbedding else seqCoord u j := by
  by_cases hn : n ≤ 2
  · simp [shiftSeq1, hn]
  · by_cases hj : j.1 < n - 2 <;> simp [shiftSeq1, hn, hj]

@[simp] theorem seqCoord_shiftSeq2 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (j : Fin n) :
    seqCoord (shiftSeq2 n φ u) j =
      if n ≤ 2 ∨ j.1 < n - 2 then seqCoord u j else (seqCoord u j).embDomain φ.toEmbedding := by
  by_cases hn : n ≤ 2
  · simp [shiftSeq2, hn]
  · by_cases hj : j.1 < n - 2 <;> simp [shiftSeq2, hn, hj]

@[simp] theorem shiftSeq1_zero (n : ℕ) (φ : ℕ ↪o ℕ) : shiftSeq1 n φ 0 = 0 :=
  TrimmedSeq.coord_ext fun j ↦ by simp
@[simp] theorem shiftSeq2_zero (n : ℕ) (φ : ℕ ↪o ℕ) : shiftSeq2 n φ 0 = 0 :=
  TrimmedSeq.coord_ext fun j ↦ by simp

@[simp] theorem shiftSeq1_add {n : ℕ} (φ : ℕ ↪o ℕ) (u v : TrimmedSeq n) :
    shiftSeq1 n φ (u + v) = shiftSeq1 n φ u + shiftSeq1 n φ v :=
  TrimmedSeq.coord_ext fun j ↦ by
    simp only [seqCoord_add, seqCoord_shiftSeq1, Finsupp.embDomain_add]; split_ifs <;> rfl

@[simp] theorem shiftSeq2_add {n : ℕ} (φ : ℕ ↪o ℕ) (u v : TrimmedSeq n) :
    shiftSeq2 n φ (u + v) = shiftSeq2 n φ u + shiftSeq2 n φ v :=
  TrimmedSeq.coord_ext fun j ↦ by
    simp only [seqCoord_add, seqCoord_shiftSeq2, Finsupp.embDomain_add]; split_ifs <;> rfl

@[simp] theorem shiftSeq1_comp_shiftSeq2 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    shiftSeq1 n φ (shiftSeq2 n φ u) = shiftSeq φ u :=
  TrimmedSeq.coord_ext fun j ↦ by
    simp only [seqCoord_shiftSeq1, seqCoord_shiftSeq2, seqCoord_shiftSeq]; split_ifs <;> rfl

@[simp] theorem shiftSeq2_comp_shiftSeq1 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    shiftSeq2 n φ (shiftSeq1 n φ u) = shiftSeq φ u :=
  TrimmedSeq.coord_ext fun j ↦ by
    simp only [seqCoord_shiftSeq1, seqCoord_shiftSeq2, seqCoord_shiftSeq]; split_ifs <;> rfl

/-- `shiftSeq1` and `shiftSeq2` commute for arbitrary monotone injections. -/
theorem shiftSeq1_shiftSeq2_comm {n : ℕ} (φ₁ φ₂ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    shiftSeq1 n φ₁ (shiftSeq2 n φ₂ u) = shiftSeq2 n φ₂ (shiftSeq1 n φ₁ u) :=
  TrimmedSeq.coord_ext fun j ↦ by
    simp only [seqCoord_shiftSeq1, seqCoord_shiftSeq2]; split_ifs <;> rfl

@[simp] theorem seqCoordSum_shiftSeq1 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (j : Fin n) :
    seqCoordSum (shiftSeq1 n φ u) j = seqCoordSum u j := by
  simp only [seqCoordSum, seqCoord_shiftSeq1]; split_ifs <;> [exact Finsupp.sum_embDomain; rfl]
@[simp] theorem seqCoordSum_shiftSeq2 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) (j : Fin n) :
    seqCoordSum (shiftSeq2 n φ u) j = seqCoordSum u j := by
  simp only [seqCoordSum, seqCoord_shiftSeq2]; split_ifs <;> [rfl; exact Finsupp.sum_embDomain]
@[simp] theorem seqWeight_shiftSeq1 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    seqWeight (shiftSeq1 n φ u) = seqWeight u := by simp [seqWeight]
@[simp] theorem seqWeight_shiftSeq2 {n : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq n) :
    seqWeight (shiftSeq2 n φ u) = seqWeight u := by simp [seqWeight]

/-- `shiftSeq φ` preserves `InV2`. -/
theorem InV2.shiftSeq {v : TrimmedSeq 3} (hv : InV2 v) (φ : ℕ ↪o ℕ) : InV2 (shiftSeq φ v) := by
  simpa only [inV2_iff, seqCoordSum_shiftSeq] using hv
/-- `shiftSeq1 3 φ` preserves `InV2`. -/
theorem InV2.shiftSeq1 {v : TrimmedSeq 3} (hv : InV2 v) (φ : ℕ ↪o ℕ) :
    InV2 (shiftSeq1 3 φ v) := by simpa only [inV2_iff, seqCoordSum_shiftSeq1] using hv
/-- `shiftSeq2 3 φ` preserves `InV2`. -/
theorem InV2.shiftSeq2 {v : TrimmedSeq 3} (hv : InV2 v) (φ : ℕ ↪o ℕ) :
    InV2 (shiftSeq2 3 φ v) := by simpa only [inV2_iff, seqCoordSum_shiftSeq2] using hv

@[simp] theorem tailPair_shiftSeq1 {m : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq (m + 3)) :
    tailPair (shiftSeq1 (m + 3) φ u) = tailPair u := by
  refine TrimmedSeq.coord_ext fun j ↦ ?_
  rcases j with ⟨_ | _ | k, hj⟩
  · simp
  · simp
  · exact absurd hj (by omega)

@[simp] theorem tailPair_shiftSeq2 {m : ℕ} (φ : ℕ ↪o ℕ) (u : TrimmedSeq (m + 3)) :
    tailPair (shiftSeq2 (m + 3) φ u) = shiftSeq φ (tailPair u) := by
  refine TrimmedSeq.coord_ext fun j ↦ ?_
  rcases j with ⟨_ | _ | k, hj⟩
  · simp
  · simp
  · exact absurd hj (by omega)

private lemma colex_embDomain_lt_iff (φ : ℕ ↪o ℕ) {a b : ℕ →₀ ℕ} :
    toColex (a.embDomain φ.toEmbedding) < toColex (b.embDomain φ.toEmbedding) ↔
      toColex a < toColex b := by
  have hmono : StrictMono
      fun x : Colex (ℕ →₀ ℕ) ↦ toColex ((ofColex x).embDomain φ.toEmbedding) := by
    intro x y hxy
    rw [Finsupp.Colex.lt_iff] at hxy ⊢
    obtain ⟨k, hk_eq, hk_lt⟩ := hxy
    have hx_k : ((ofColex x).embDomain φ.toEmbedding) (φ k) = (ofColex x) k :=
      Finsupp.embDomain_apply_self φ.toEmbedding (ofColex x) k
    have hy_k : ((ofColex y).embDomain φ.toEmbedding) (φ k) = (ofColex y) k :=
      Finsupp.embDomain_apply_self φ.toEmbedding (ofColex y) k
    refine ⟨φ k, fun j hj ↦ ?_, by simpa only [ofColex_toColex, hx_k, hy_k] using hk_lt⟩
    by_cases hmem : j ∈ Set.range φ
    · obtain ⟨p, rfl⟩ := hmem
      have hx_p : ((ofColex x).embDomain φ.toEmbedding) (φ p) = (ofColex x) p :=
        Finsupp.embDomain_apply_self φ.toEmbedding (ofColex x) p
      have hy_p : ((ofColex y).embDomain φ.toEmbedding) (φ p) = (ofColex y) p :=
        Finsupp.embDomain_apply_self φ.toEmbedding (ofColex y) p
      simpa only [ofColex_toColex, hx_p, hy_p] using hk_eq p (φ.lt_iff_lt.mp hj)
    · simp only [ofColex_toColex, Finsupp.embDomain_of_notMem_range _ _ _ hmem]
  exact hmono.lt_iff_lt

/-- `shiftSeq φ` is strictly monotone on `SeqOrder n`. -/
theorem shiftSeq_strictMono {n : ℕ} (φ : ℕ ↪o ℕ) :
    StrictMono fun u : SeqOrder n ↦ toSeqOrder (shiftSeq φ (ofSeqOrder u)) := by
  intro u v huv
  induction u with | toSeqOrder u => induction v with | toSeqOrder v =>
  rcases n with _ | _ | _ | m
  · have heq : toSeqOrder u = toSeqOrder v :=
      SeqOrder.ext (TrimmedSeq.coord_ext fun j ↦ Fin.elim0 j)
    exact absurd (heq ▸ huv) (lt_irrefl _)
  · rw [SeqOrder.lt_one_iff_colex] at huv ⊢
    simpa only [ofSeqOrder_toSeqOrder, seqCoord_shiftSeq, colex_embDomain_lt_iff] using huv
  · rw [SeqOrder.lt_two_iff_colex] at huv ⊢
    simpa only [ofSeqOrder_toSeqOrder, seqWeight_shiftSeq, seqCoord_shiftSeq,
      colex_embDomain_lt_iff, Finsupp.embDomain_inj] using huv
  · rw [SeqOrder.lt_add_three_iff] at huv ⊢
    rcases huv with htail | ⟨heq, t₀, hgt, hlt⟩
    · left; rw [SeqOrder.lt_two_iff_colex] at htail ⊢
      simpa only [ofSeqOrder_toSeqOrder, seqWeight_tailPair, seqCoord_tailPair_zero,
        seqCoord_tailPair_one, seqCoord_shiftSeq, seqCoordSum_shiftSeq, colex_embDomain_lt_iff,
        Finsupp.embDomain_inj] using htail
    · right; refine ⟨?_, t₀, fun t ht ↦ ?_, ?_⟩
      · rw [tailPair_eq_tailPair_iff] at heq ⊢
        simpa only [ofSeqOrder_toSeqOrder, seqCoord_shiftSeq, Finsupp.embDomain_inj] using heq
      · simpa only [ofSeqOrder_toSeqOrder, seqCoord_shiftSeq, Finsupp.embDomain_inj] using hgt t ht
      · rw [SeqOrder.lt_one_iff_colex] at hlt ⊢
        simpa only [ofSeqOrder_toSeqOrder, seqCoord_toTrimmedSeqOne, seqCoord_shiftSeq,
          colex_embDomain_lt_iff] using hlt

/-- `shiftSeq1 n φ` is strictly monotone on `SeqOrder n`. -/
theorem shiftSeq1_strictMono (n : ℕ) (φ : ℕ ↪o ℕ) :
    StrictMono fun u : SeqOrder n ↦ toSeqOrder (shiftSeq1 n φ (ofSeqOrder u)) := by
  by_cases hn : n ≤ 2
  · simpa only [shiftSeq1_of_le hn] using shiftSeq_strictMono (n := n) φ
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    intro u v huv
    induction u with | toSeqOrder u => induction v with | toSeqOrder v =>
    rw [SeqOrder.lt_add_three_iff] at huv ⊢
    rcases huv with htail | ⟨heq, t₀, hgt, hlt⟩
    · exact Or.inl (by simpa only [ofSeqOrder_toSeqOrder, tailPair_shiftSeq1] using htail)
    · refine Or.inr ⟨by simpa only [ofSeqOrder_toSeqOrder, tailPair_shiftSeq1] using heq,
        t₀, fun t ht ↦ ?_, ?_⟩
      · simp only [ofSeqOrder_toSeqOrder, seqCoord_shiftSeq1]
        split_ifs <;> [simpa only [Finsupp.embDomain_inj] using hgt t ht; exact hgt t ht]
      · rw [SeqOrder.lt_one_iff_colex] at hlt ⊢
        simp only [ofSeqOrder_toSeqOrder, seqCoord_toTrimmedSeqOne, seqCoord_shiftSeq1,
          ite_eq_left (Or.inr t₀.2 : m + 3 ≤ 2 ∨ t₀.1 < m + 3 - 2), colex_embDomain_lt_iff]
        simpa only [seqCoord_toTrimmedSeqOne] using hlt

/-- `shiftSeq2 n φ` is strictly monotone on `SeqOrder n`. -/
theorem shiftSeq2_strictMono (n : ℕ) (φ : ℕ ↪o ℕ) :
    StrictMono fun u : SeqOrder n ↦ toSeqOrder (shiftSeq2 n φ (ofSeqOrder u)) := by
  by_cases hn : n ≤ 2
  · intro u v huv; simpa only [shiftSeq2_of_le hn, toSeqOrder_ofSeqOrder] using huv
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    intro u v huv
    induction u with | toSeqOrder u => induction v with | toSeqOrder v =>
    rw [SeqOrder.lt_add_three_iff] at huv ⊢
    rcases huv with htail | ⟨heq, t₀, hgt, hlt⟩
    · exact Or.inl (by simpa only [ofSeqOrder_toSeqOrder, tailPair_shiftSeq2] using
        shiftSeq_strictMono (n := 2) φ htail)
    · refine Or.inr ⟨by simpa only [ofSeqOrder_toSeqOrder, tailPair_shiftSeq2, shiftSeq_inj]
          using heq, t₀, fun t ht ↦ ?_, ?_⟩
      · simp only [ofSeqOrder_toSeqOrder, seqCoord_shiftSeq2,
          ite_eq_left (Or.inr t.2 : m + 3 ≤ 2 ∨ t.1 < m + 3 - 2)]
        exact hgt t ht
      · rw [SeqOrder.lt_one_iff_colex] at hlt ⊢
        simp only [ofSeqOrder_toSeqOrder, seqCoord_toTrimmedSeqOne, seqCoord_shiftSeq2,
          ite_eq_left (Or.inr t₀.2 : m + 3 ≤ 2 ∨ t₀.1 < m + 3 - 2)]
        simpa only [seqCoord_toTrimmedSeqOne] using hlt

/-- Action of a monotone injection `φ : ℕ ↪o ℕ` on `V = V₁ ⊔ V₂`. -/
def shiftV (φ : ℕ ↪o ℕ) (x : V) : V :=
  match ofLex x with
  | Sum.inl u₁ => Sum.inlₗ (toSeqOrder (shiftSeq φ (ofSeqOrder u₁)))
  | Sum.inr u₂ => Sum.inrₗ (V2.mk (shiftSeq φ u₂.val) (u₂.prop.shiftSeq φ))

/-- Action of `φ₁ ∈ Φ₁` on `V = V₁ ⊔ V₂`. -/
def shiftV1 (φ : ℕ ↪o ℕ) (x : V) : V :=
  match ofLex x with
  | Sum.inl u₁ => Sum.inlₗ (toSeqOrder (shiftSeq1 1 φ (ofSeqOrder u₁)))
  | Sum.inr u₂ => Sum.inrₗ (V2.mk (shiftSeq1 3 φ u₂.val) (u₂.prop.shiftSeq1 φ))

/-- Action of `φ₂ ∈ Φ₂` on `V = V₁ ⊔ V₂`. -/
def shiftV2 (φ : ℕ ↪o ℕ) (x : V) : V :=
  match ofLex x with
  | Sum.inl u₁ => Sum.inlₗ (toSeqOrder (shiftSeq2 1 φ (ofSeqOrder u₁)))
  | Sum.inr u₂ => Sum.inrₗ (V2.mk (shiftSeq2 3 φ u₂.val) (u₂.prop.shiftSeq2 φ))

@[simp] theorem shiftV_inl (φ : ℕ ↪o ℕ) (u₁ : V1) :
    shiftV φ (Sum.inlₗ u₁) = Sum.inlₗ (toSeqOrder (shiftSeq φ (ofSeqOrder u₁))) := rfl
@[simp] theorem shiftV_inr (φ : ℕ ↪o ℕ) (u₂ : V2) :
    shiftV φ (Sum.inrₗ u₂) = Sum.inrₗ (V2.mk (shiftSeq φ u₂.val) (u₂.prop.shiftSeq φ)) := rfl
@[simp] theorem shiftV1_inl (φ : ℕ ↪o ℕ) (u₁ : V1) :
    shiftV1 φ (Sum.inlₗ u₁) = Sum.inlₗ (toSeqOrder (shiftSeq1 1 φ (ofSeqOrder u₁))) := rfl
@[simp] theorem shiftV1_inr (φ : ℕ ↪o ℕ) (u₂ : V2) :
    shiftV1 φ (Sum.inrₗ u₂) = Sum.inrₗ (V2.mk (shiftSeq1 3 φ u₂.val) (u₂.prop.shiftSeq1 φ)) := rfl
@[simp] theorem shiftV2_inl (φ : ℕ ↪o ℕ) (u₁ : V1) :
    shiftV2 φ (Sum.inlₗ u₁) = Sum.inlₗ (toSeqOrder (shiftSeq2 1 φ (ofSeqOrder u₁))) := rfl
@[simp] theorem shiftV2_inr (φ : ℕ ↪o ℕ) (u₂ : V2) :
    shiftV2 φ (Sum.inrₗ u₂) = Sum.inrₗ (V2.mk (shiftSeq2 3 φ u₂.val) (u₂.prop.shiftSeq2 φ)) := rfl

@[simp] theorem shiftV1_comp_shiftV2 (φ : ℕ ↪o ℕ) (x : V) :
    shiftV1 φ (shiftV2 φ x) = shiftV φ x := by
  cases x using Lex.rec with | h s => cases s <;> simp

@[simp] theorem shiftV2_comp_shiftV1 (φ : ℕ ↪o ℕ) (x : V) :
    shiftV2 φ (shiftV1 φ x) = shiftV φ x := by
  cases x using Lex.rec with | h s => cases s <;> simp

private lemma strictMono_sumLex_map {f₁ : V1 → V1} {f₂ : V2 → V2}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) :
    StrictMono fun x : V ↦ match ofLex x with
      | Sum.inl u₁ => Sum.inlₗ (f₁ u₁)
      | Sum.inr u₂ => Sum.inrₗ (f₂ u₂) := by
  intro x y hxy
  cases x using Lex.rec with | h sx => cases y using Lex.rec with | h sy =>
  cases sx with
  | inl u₁ => cases sy with
    | inl v₁ =>
      dsimp only; rw [ofLex_toLex, ofLex_toLex]; dsimp only
      rw [Sum.Lex.inl_lt_inl_iff] at hxy ⊢; exact hf₁ hxy
    | inr v₂ => exact Sum.Lex.inl_lt_inr _ _
  | inr u₂ => cases sy with
    | inl v₁ => exact absurd hxy Sum.Lex.not_inr_lt_inl
    | inr v₂ =>
      dsimp only; rw [ofLex_toLex, ofLex_toLex]; dsimp only
      rw [Sum.Lex.inr_lt_inr_iff] at hxy ⊢; exact hf₂ hxy

/-- `shiftV φ` is strictly monotone on `(V, ≤)`. -/
theorem shiftV_strictMono (φ : ℕ ↪o ℕ) : StrictMono (shiftV φ) :=
  strictMono_sumLex_map (shiftSeq_strictMono φ) fun _ _ h ↦ shiftSeq_strictMono (n := 3) φ h
/-- `shiftV1 φ` is strictly monotone on `(V, ≤)`. -/
theorem shiftV1_strictMono (φ : ℕ ↪o ℕ) : StrictMono (shiftV1 φ) :=
  strictMono_sumLex_map (shiftSeq1_strictMono 1 φ) fun _ _ h ↦ shiftSeq1_strictMono 3 φ h
/-- `shiftV2 φ` is strictly monotone on `(V, ≤)`. -/
theorem shiftV2_strictMono (φ : ℕ ↪o ℕ) : StrictMono (shiftV2 φ) :=
  strictMono_sumLex_map (shiftSeq2_strictMono 1 φ) fun _ _ h ↦ shiftSeq2_strictMono 3 φ h

end MonotoneShifts

section Witnesses

/-- Negative `InV2` witness guarding against truncated `ℕ` subtraction: `1 < 2` fails `InV2`. -/
theorem not_inV2_excess_third_coord_witness :
    ¬ InV2 (Finsupp.single 0 fun j : Fin 3 ↦ j.1) := by simp

/-- Negative `InV2` witness: the zero sequence fails `InV2`. -/
theorem not_inV2_zero_witness : ¬ InV2 (0 : TrimmedSeq 3) := by simp

/-- Positive ordering witness on `V`: `V1 < V2` even when the `V1` term has higher index/degree. -/
theorem v_inl_lt_inr_witness :
    Sum.inlₗ (toSeqOrder (Finsupp.single 2 fun _ : Fin 1 ↦ 3)) <
      Sum.inrₗ (V2.mk (Finsupp.single 0 fun j : Fin 3 ↦ if j = 1 then 1 else 0) (by simp)) :=
  Sum.Lex.inl_lt_inr _ _

/-- Positive ordering witness inside `V1`: `y_2^3` strictly exceeds `y_0`. -/
theorem v1_lt_witness :
    (toSeqOrder (Finsupp.single 0 fun _ : Fin 1 ↦ 1) : V1) <
      toSeqOrder (Finsupp.single 2 fun _ : Fin 1 ↦ 3) := by
  rw [SeqOrder.lt_one_iff]
  exact ⟨2, fun j hj ↦ by simp [show (2 : ℕ) ≠ j by omega, show (0 : ℕ) ≠ j by omega], by simp⟩

/-- Positive ordering witness inside `V2`: odd `z`-weight `1` precedes even `z`-weight `2`. -/
theorem v2_lt_witness :
    V2.mk (Finsupp.single 0 fun j : Fin 3 ↦ if j = 1 then 1 else 0) (by simp) <
      V2.mk (Finsupp.single 0 fun _ : Fin 3 ↦ 1) (by simp) := by
  rw [V2.lt_iff, SeqOrder.lt_three_iff]; left; simp

/-- Positive `SubwordV` witness in `V1` along the non-identity shift `i ↦ i + 2`. -/
theorem subwordV_v1_lt_witness :
    toSubwordV (Sum.inlₗ (toSeqOrder (Finsupp.single 0 fun _ : Fin 1 ↦ 1))) <
      toSubwordV (Sum.inlₗ (toSeqOrder (Finsupp.single 2 fun _ : Fin 1 ↦ 3))) := by
  let φ : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono (fun i ↦ i + 2) fun _ _ h ↦ Nat.add_lt_add_right h 2
  have hle : subwordSeqLE (Finsupp.single 0 fun _ : Fin 1 ↦ 1)
      (Finsupp.single 2 fun _ : Fin 1 ↦ 3) := by
    rw [subwordSeqLE_iff_exists_orderEmbedding]
    refine ⟨φ, fun i j ↦ ?_⟩
    rw [Fin.eq_zero j]
    change (Finsupp.single 0 fun _ : Fin 1 ↦ 1) i 0 ≤ (Finsupp.single 2 fun _ : Fin 1 ↦ 3) (i + 2) 0
    rcases i with _ | i <;> simp
  have hnot : ¬ subwordSeqLE (Finsupp.single 2 fun _ : Fin 1 ↦ 3)
      (Finsupp.single 0 fun _ : Fin 1 ↦ 1) := by
    rw [subwordSeqLE_iff_exists_orderEmbedding]
    rintro ⟨ψ, hψ⟩
    have h2 := hψ 2 0
    have hpos : 0 < ψ 2 := lt_of_le_of_lt (Nat.zero_le (ψ 0)) (ψ.strictMono (by decide))
    simp [hpos.ne'] at h2
  rw [SubwordV.lt_iff, ofSubwordV_toSubwordV, ofSubwordV_toSubwordV]
  exact ⟨subwordVLE_inl_inl.mpr hle, fun h ↦ hnot (subwordVLE_inl_inl.mp h)⟩

/-- Positive `SubwordV` witness in `V2` between distinct elements of `V2`. -/
theorem subwordV_v2_lt_witness :
    toSubwordV (Sum.inrₗ (V2.mk (Finsupp.single 0 fun j : Fin 3 ↦ if j = 1 then 1 else 0)
        (by simp))) <
      toSubwordV (Sum.inrₗ (V2.mk (Finsupp.single 0 (fun j : Fin 3 ↦ if j = 0 then 0 else 1) +
        Finsupp.single 2 (fun j : Fin 3 ↦ if j = 0 then 2 else 0)) (by simp))) := by
  have hle : subwordSeqLE (Finsupp.single 0 fun j : Fin 3 ↦ if j = 1 then 1 else 0)
      (Finsupp.single 0 (fun j : Fin 3 ↦ if j = 0 then 0 else 1) +
        Finsupp.single 2 (fun j : Fin 3 ↦ if j = 0 then 2 else 0)) := by
    rw [subwordSeqLE_iff_exists_orderEmbedding]
    refine ⟨RelEmbedding.refl _, fun i j ↦ ?_⟩
    rw [RelEmbedding.refl_apply]
    rcases i with _ | i <;> rcases j with ⟨_ | _ | _ | k, hj⟩ <;> try exact absurd hj (by omega)
    all_goals simp
  have hnot : ¬ subwordSeqLE
      (Finsupp.single 0 (fun j : Fin 3 ↦ if j = 0 then 0 else 1) +
        Finsupp.single 2 (fun j : Fin 3 ↦ if j = 0 then 2 else 0))
      (Finsupp.single 0 fun j : Fin 3 ↦ if j = 1 then 1 else 0) := by
    rw [subwordSeqLE_iff_exists_orderEmbedding]
    rintro ⟨ψ, hψ⟩
    have h2 := hψ 2 0
    have hpos : 0 < ψ 2 := lt_of_le_of_lt (Nat.zero_le (ψ 0)) (ψ.strictMono (by decide))
    simp [hpos.ne'] at h2
  rw [SubwordV.lt_iff, ofSubwordV_toSubwordV, ofSubwordV_toSubwordV, subwordVLE_inr_inr,
    subwordVLE_inr_inr, V2.val_mk, V2.val_mk]
  exact ⟨hle, hnot⟩

/-- Negative `SubwordV` witness: `V1` and `V2` elements are incomparable under `≤'`. -/
theorem not_subwordV_inl_inr_witness :
    ¬ toSubwordV (Sum.inlₗ (toSeqOrder (Finsupp.single 0 fun _ : Fin 1 ↦ 1))) ≤
        toSubwordV (Sum.inrₗ (V2.mk (Finsupp.single 0 fun _ : Fin 3 ↦ 1) (by simp))) ∧
      ¬ toSubwordV (Sum.inrₗ (V2.mk (Finsupp.single 0 fun _ : Fin 3 ↦ 1) (by simp))) ≤
        toSubwordV (Sum.inlₗ (toSeqOrder (Finsupp.single 0 fun _ : Fin 1 ↦ 1))) := by simp

/-- Negative `SubwordV` witness in `V1`: `[1, 2]` is not dominated by `[2, 1]`. -/
theorem not_subwordV_order_reversal_witness :
    ¬ toSubwordV (Sum.inlₗ (toSeqOrder (Finsupp.single 0 (fun _ : Fin 1 ↦ 1) +
          Finsupp.single 1 (fun _ : Fin 1 ↦ 2)))) ≤
      toSubwordV (Sum.inlₗ (toSeqOrder (Finsupp.single 0 (fun _ : Fin 1 ↦ 2) +
          Finsupp.single 1 (fun _ : Fin 1 ↦ 1)))) := by
  rw [toSubwordV_le_toSubwordV, subwordVLE_inl_inl, ofSeqOrder_toSeqOrder, ofSeqOrder_toSeqOrder,
    subwordSeqLE_iff_exists_orderEmbedding]
  rintro ⟨φ, hφ⟩
  have h0 := hφ 0 0; have h1 := hφ 1 0; have hlt : φ 0 < φ 1 := φ.strictMono Nat.zero_lt_one
  simp only [Finsupp.add_apply, Pi.add_apply, Finsupp.single_apply,
    apply_ite (fun f : Fin 1 → ℕ ↦ f 0), Pi.zero_apply] at h0 h1
  split_ifs at h0 h1 <;> omega

end Witnesses

end OrderSeq

end Papers.arxiv_2402_13982
