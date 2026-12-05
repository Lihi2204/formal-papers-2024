module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Sublinear-Time String Covers (`arXiv:2409.14559`)

Core stringology definitions, cover and cover-array APIs, arithmetic-progression representations,
and bit-packed string encodings used throughout the formalization of Jakub Radoszewski and
Wiktor Zuba, *"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`, Preliminaries
and Sections 1–5).

Reuses `Cslib.Algorithms.Lean.KMP.{IsPeriod, IsProperBorderLen, maxBorderLen, minPeriod}`,
`List.lcpLen` from `CslibFrontier.Foundations.Data.List.CommonPrefix`, and `BitPackedArray`
from `CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray`.

## Main definitions

* `Papers.arxiv_2409_14559.subword`: half-open substring `T[l .. r)`.
* `Papers.arxiv_2409_14559.OccursAt`: occurrence of a pattern at a starting position in a text.
* `Papers.arxiv_2409_14559.IsBorder`, `IsCover`, `IsProperCover`, `IsSuperprimitive`: borders,
  covers (quasiperiods), proper covers, and superprimitive strings.
* `Papers.arxiv_2409_14559.IsPeriodic`, `IsAperiodic`, `IsPrimitive`,
  `IsPrimitivelyRootedSquare`: periodicity, primitivity, and primitively rooted squares.
* `Papers.arxiv_2409_14559.coverLengths`, `shortCoverLengths`, `longCoverLengths`,
  `shortestCoverLen`, `coverArray`: cover sets (`Covers(T)`, `SCovers(T)`, `LCovers(T)`) and
  shortest cover array (`Cov_T`).
* `Papers.arxiv_2409_14559.ArithProg`, `RepresentsSet`: disjoint arithmetic-progression
  representation of sets of lengths or occurrences.
* `Papers.arxiv_2409_14559.charBits`, `packText`, `IsPackedText`: bit-packed Word RAM string
  representation.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.Algorithms.Lean.KMP (IsPeriod IsProperBorderLen maxBorderLen minPeriod
  isProperBorderLen_iff_isPeriod isProperBorderLen_iff_take_eq_drop
  isPeriod_minPeriod minPeriod_pos minPeriod_le_of_isPeriod)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (readPacked writePacked packedWords
  readPacked_writePacked_self readPacked_writePacked_of_ne readPacked_zero)

variable {α : Type*}

/-! ## Substrings and Occurrences -/

/-- The half-open substring `T[l .. r)` of `T`. -/
@[expose] def subword (T : List α) (l r : ℕ) : List α :=
  (T.drop l).take (r - l)

@[simp]
theorem length_subword (T : List α) (l r : ℕ) :
    (subword T l r).length = min (r - l) (T.length - l) := by
  simp [subword]

theorem length_subword_of_le {T : List α} {l r : ℕ} (hr : r ≤ T.length) :
    (subword T l r).length = r - l := by
  rw [length_subword]
  omega

theorem getElem_subword {T : List α} {l r i : ℕ} (hi : i < (subword T l r).length) :
    (subword T l r)[i] = T[l + i]'(by rw [length_subword] at hi; omega) := by
  simp [subword]

@[simp]
theorem subword_zero (T : List α) (r : ℕ) : subword T 0 r = T.take r := by
  simp [subword]

theorem subword_self (T : List α) : subword T 0 T.length = T := by
  simp [subword]

theorem subword_eq_nil_of_le {T : List α} {l r : ℕ} (h : r ≤ l) : subword T l r = [] := by
  simp [subword, Nat.sub_eq_zero_of_le h]

theorem subword_eq_drop_take_add (T : List α) (l k : ℕ) :
    subword T l (l + k) = (T.drop l).take k := by
  simp [subword]

theorem subword_subword_zero {T : List α} {r₁ r₂ : ℕ} (h : r₂ ≤ r₁) :
    subword (subword T 0 r₁) 0 r₂ = T.take r₂ := by
  simp [subword, List.take_take, Nat.min_eq_left h]

theorem subword_eq_of_min_length (T : List α) (l r : ℕ) :
    subword T l (min r T.length) = subword T l r := by
  apply List.ext_getElem
  · simp [length_subword]; omega
  · intro i hi1 hi2
    rw [getElem_subword hi1, getElem_subword hi2]

theorem subword_ext_of_eq_on {T U : List α} {l r : ℕ} (hlen : T.length = U.length)
    (h : ∀ j, l ≤ j → ∀ hj : j < min r T.length,
      T[j]'(lt_of_lt_of_le hj (Nat.min_le_right _ _)) =
        U[j]'(by rw [← hlen]; exact lt_of_lt_of_le hj (Nat.min_le_right _ _))) :
    subword T l r = subword U l r := by
  apply List.ext_getElem
  · simp [length_subword, hlen]
  · intro i hi1 hi2
    rw [getElem_subword hi1, getElem_subword hi2]
    rw [length_subword] at hi1
    exact h (l + i) (by omega) (by omega)

/-- Pattern `P` occurs in text `T` starting at position `i` (`T[i .. i + |P|) = P`). -/
@[expose] def OccursAt (P T : List α) (i : ℕ) : Prop :=
  i + P.length ≤ T.length ∧ (T.drop i).take P.length = P

instance [DecidableEq α] (P T : List α) (i : ℕ) : Decidable (OccursAt P T i) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem occursAt_iff_subword {P T : List α} {i : ℕ} :
    OccursAt P T i ↔ i + P.length ≤ T.length ∧ subword T i (i + P.length) = P := by
  simp [OccursAt, subword]

theorem occursAt_iff_getElem {P T : List α} {i : ℕ} :
    OccursAt P T i ↔
      ∃ hle : i + P.length ≤ T.length,
      ∀ (j : ℕ) (hj : j < P.length), T[i + j]'(by omega) = P[j] := by
  constructor
  · rintro ⟨hle, hsub⟩
    refine ⟨hle, fun j hj ↦ ?_⟩
    have h1 : ((T.drop i).take P.length)[j]'(by simp; omega) = P[j] := by
      simp [hsub]
    rw [List.getElem_take, List.getElem_drop] at h1
    exact h1
  · rintro ⟨hle, hget⟩
    refine ⟨hle, List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    exact hget j hj2

theorem OccursAt.length_le {P T : List α} {i : ℕ} (h : OccursAt P T i) :
    i + P.length ≤ T.length :=
  h.1

theorem OccursAt.getElem {P T : List α} {i : ℕ} (h : OccursAt P T i) {j : ℕ}
    (hj : j < P.length) : T[i + j]'(by have := h.1; omega) = P[j] :=
  (occursAt_iff_getElem.mp h).2 j hj

theorem occursAt_zero_iff {P T : List α} : OccursAt P T 0 ↔ P <+: T := by
  rw [OccursAt, Nat.zero_add, List.drop_zero, List.prefix_iff_eq_take]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · intro h
    refine ⟨?_, h.symm⟩
    have := congrArg List.length h
    simp only [List.length_take] at this
    omega

theorem occursAt_take_zero (T : List α) (c : ℕ) :
    OccursAt (T.take c) T 0 :=
  occursAt_zero_iff.mpr (List.take_prefix c T)

theorem occursAt_sub_iff {P T : List α} (hP : P.length ≤ T.length) :
    OccursAt P T (T.length - P.length) ↔ P <:+ T := by
  rw [OccursAt, List.suffix_iff_eq_drop]
  constructor
  · rintro ⟨_, h⟩
    have hlen : (T.drop (T.length - P.length)).length = P.length := by simp; omega
    have h1 := List.take_of_length_le hlen.le
    rw [h] at h1
    exact h1
  · intro h
    refine ⟨by omega, ?_⟩
    rw [← h, List.take_length]

theorem OccursAt.take {P T : List α} {i k : ℕ} (h : OccursAt P T i) (hk : k ≤ P.length) :
    OccursAt (P.take k) T i := by
  rcases occursAt_iff_getElem.mp h with ⟨hle, hget⟩
  rw [occursAt_iff_getElem]
  refine ⟨by simp; omega, fun j hj ↦ ?_⟩
  simp only [List.length_take, Nat.min_eq_left hk] at hj
  simpa [List.getElem_take] using hget j (Nat.lt_of_lt_of_le hj hk)

theorem OccursAt.drop {P T : List α} {i k : ℕ} (h : OccursAt P T i) (hk : k ≤ P.length) :
    OccursAt (P.drop k) T (i + k) := by
  rcases occursAt_iff_getElem.mp h with ⟨hle, hget⟩
  rw [occursAt_iff_getElem]
  refine ⟨by simp; omega, fun j hj ↦ ?_⟩
  simp only [List.length_drop] at hj
  have := hget (k + j) (by omega)
  simpa [Nat.add_assoc, List.getElem_drop] using this

theorem OccursAt.of_take {P T : List α} {i m : ℕ} (h : OccursAt P (T.take m) i) :
    OccursAt P T i := by
  rcases occursAt_iff_getElem.mp h with ⟨hle, hget⟩
  rw [occursAt_iff_getElem]
  have hm : i + P.length ≤ min m T.length := by simpa using hle
  refine ⟨by omega, fun j hj ↦ ?_⟩
  have := hget j hj
  simpa [List.getElem_take] using this

theorem OccursAt.to_take {P T : List α} {i m : ℕ} (h : OccursAt P T i) (hm : i + P.length ≤ m) :
    OccursAt P (T.take m) i := by
  rcases occursAt_iff_getElem.mp h with ⟨hle, hget⟩
  rw [occursAt_iff_getElem]
  refine ⟨by simp; omega, fun j hj ↦ ?_⟩
  simpa [List.getElem_take] using hget j hj

theorem OccursAt.in_subword {P T : List α} {l r i : ℕ} (hlr : l ≤ r) (hr : r ≤ T.length)
    (h : OccursAt P (subword T l r) i) : OccursAt P T (l + i) := by
  rcases occursAt_iff_getElem.mp h with ⟨hle, hget⟩
  rw [length_subword_of_le hr] at hle
  rw [occursAt_iff_getElem]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  have h1 := hget j hj
  rw [getElem_subword (by rw [length_subword_of_le hr]; omega)] at h1
  simpa [Nat.add_assoc] using h1

theorem OccursAt.to_subword {P T : List α} {l r i : ℕ} (hr : r ≤ T.length)
    (h : OccursAt P T i) (hl : l ≤ i) (hir : i + P.length ≤ r) :
    OccursAt P (subword T l r) (i - l) := by
  rcases occursAt_iff_getElem.mp h with ⟨hle, hget⟩
  rw [occursAt_iff_getElem]
  refine ⟨by rw [length_subword_of_le hr]; omega, fun j hj ↦ ?_⟩
  rw [getElem_subword (by rw [length_subword_of_le hr]; omega)]
  have h1 := hget j hj
  simpa [show l + (i - l + j) = i + j by omega] using h1

theorem OccursAt.trans {A B C : List α} {i j : ℕ}
    (hAB : OccursAt A B i) (hBC : OccursAt B C j) : OccursAt A C (j + i) := by
  rcases occursAt_iff_getElem.mp hAB with ⟨hle1, hget1⟩
  rcases occursAt_iff_getElem.mp hBC with ⟨hle2, hget2⟩
  rw [occursAt_iff_getElem]
  refine ⟨by omega, fun t ht ↦ ?_⟩
  have h1 := hget2 (i + t) (by omega)
  have h2 := hget1 t ht
  simpa [Nat.add_assoc, h2] using h1

/-! ## Borders, Covers, and Superprimitivity -/

/-- `B` is a border of `T` if `B` is both a prefix and a suffix of `T`. -/
@[expose] def IsBorder (B T : List α) : Prop :=
  B <+: T ∧ B <:+ T

instance [DecidableEq α] (B T : List α) : Decidable (IsBorder B T) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem isBorder_self (T : List α) : IsBorder T T :=
  ⟨List.prefix_refl T, List.suffix_refl T⟩

theorem IsBorder.length_le {B T : List α} (h : IsBorder B T) : B.length ≤ T.length :=
  h.1.length_le

theorem IsBorder.trans {A B C : List α} (hAB : IsBorder A B) (hBC : IsBorder B C) :
    IsBorder A C :=
  ⟨hAB.1.trans hBC.1, hAB.2.trans hBC.2⟩

theorem isBorder_take_iff_isProperBorderLen {T : List α} {k : ℕ} (hk : k < T.length) :
    IsBorder (T.take k) T ↔ IsProperBorderLen T k := by
  simp [IsBorder, IsProperBorderLen, List.take_prefix, hk]

theorem isBorder_take_iff_isPeriod {T : List α} {k : ℕ} (hk : k ≤ T.length) :
    IsBorder (T.take k) T ↔ IsPeriod T (T.length - k) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [IsBorder, IsPeriod]
  · rw [isBorder_take_iff_isProperBorderLen hlt, isProperBorderLen_iff_isPeriod]
    exact ⟨And.right, fun hp ↦ ⟨hlt, hp⟩⟩

/-- Position `p` in `T` is covered by an occurrence of `C` in `T`. -/
@[expose] def CoversPos (C T : List α) (p : ℕ) : Prop :=
  ∃ i, OccursAt C T i ∧ i ≤ p ∧ p < i + C.length

theorem coversPos_iff_exists_le {C T : List α} {p : ℕ} :
    CoversPos C T p ↔ ∃ i ≤ p, OccursAt C T i ∧ p < i + C.length :=
  ⟨fun ⟨i, ho, h1, h2⟩ ↦ ⟨i, h1, ho, h2⟩, fun ⟨i, h1, ho, h2⟩ ↦ ⟨i, ho, h1, h2⟩⟩

instance [DecidableEq α] (C T : List α) (p : ℕ) : Decidable (CoversPos C T p) :=
  decidable_of_iff (∃ i ≤ p, OccursAt C T i ∧ p < i + C.length) coversPos_iff_exists_le.symm

/-- `C` is a cover (quasiperiod) of `T` if `C` is nonempty and every position of `T` lies inside
an occurrence of `C` in `T`. -/
@[expose] def IsCover (C T : List α) : Prop :=
  0 < C.length ∧ ∀ p < T.length, CoversPos C T p

instance [DecidableEq α] (C T : List α) : Decidable (IsCover C T) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem IsCover.pos {C T : List α} (h : IsCover C T) : 0 < C.length := h.1

theorem IsCover.covers {C T : List α} (h : IsCover C T) {p : ℕ} (hp : p < T.length) :
    CoversPos C T p :=
  h.2 p hp

theorem IsCover.length_le {C T : List α} (hT : 0 < T.length) (h : IsCover C T) :
    C.length ≤ T.length := by
  obtain ⟨i, ho, _, _⟩ := h.2 0 hT
  have := ho.1
  omega

theorem IsCover.isPrefix {C T : List α} (hT : 0 < T.length) (h : IsCover C T) : C <+: T := by
  obtain ⟨i, ho, hi0, _⟩ := h.2 0 hT
  have hi : i = 0 := Nat.le_zero.mp hi0
  subst hi
  exact occursAt_zero_iff.mp ho

theorem IsCover.isSuffix {C T : List α} (hT : 0 < T.length) (h : IsCover C T) : C <:+ T := by
  obtain ⟨i, ho, _, hlt⟩ := h.2 (T.length - 1) (by omega)
  have hlen : C.length ≤ T.length := h.length_le hT
  have hi : i = T.length - C.length := by have := ho.1; omega
  subst hi
  exact (occursAt_sub_iff hlen).mp ho

theorem IsCover.isBorder {C T : List α} (hT : 0 < T.length) (h : IsCover C T) : IsBorder C T :=
  ⟨h.isPrefix hT, h.isSuffix hT⟩

theorem IsCover.eq_take {C T : List α} (hT : 0 < T.length) (h : IsCover C T) :
    C = T.take C.length :=
  List.prefix_iff_eq_take.mp (h.isPrefix hT)

theorem isCover_self {T : List α} (hT : 0 < T.length) : IsCover T T :=
  ⟨hT, fun p hp ↦ ⟨0, occursAt_zero_iff.mpr (List.prefix_refl T), Nat.zero_le p, by simpa⟩⟩

theorem IsCover.trans {A B C : List α} (hAB : IsCover A B) (hBC : IsCover B C) : IsCover A C := by
  refine ⟨hAB.1, fun p hp ↦ ?_⟩
  obtain ⟨j, hj, hjp, hpj⟩ := hBC.2 p hp
  obtain ⟨i, hi, hip, hpi⟩ := hAB.2 (p - j) (by omega)
  exact ⟨j + i, hi.trans hj, by omega, by omega⟩

/-- `C` is a proper cover of `T` if `C` is a cover of `T` strictly shorter than `T`. -/
@[expose] def IsProperCover (C T : List α) : Prop :=
  IsCover C T ∧ C.length < T.length

/-- `T` is superprimitive if it has no proper cover. -/
@[expose] def IsSuperprimitive (T : List α) : Prop :=
  ∀ C, ¬ IsProperCover C T

theorem isSuperprimitive_iff_no_proper_take {T : List α} :
    IsSuperprimitive T ↔ ∀ c, 1 ≤ c → c < T.length → ¬ IsCover (T.take c) T := by
  constructor
  · intro hsp c _ hclt hcov
    have hlen : (T.take c).length = c := List.length_take_of_le hclt.le
    exact hsp (T.take c) ⟨hcov, by rw [hlen]; exact hclt⟩
  · intro h C ⟨hcov, hlt⟩
    have hT : 0 < T.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have heq := hcov.eq_take hT
    exact h C.length hcov.1 hlt (heq ▸ hcov)

instance [DecidableEq α] (T : List α) : Decidable (IsSuperprimitive T) :=
  decidable_of_iff (∀ c < T.length, 1 ≤ c → ¬ IsCover (T.take c) T) (by
    rw [isSuperprimitive_iff_no_proper_take]
    exact ⟨fun h c h1 h2 ↦ h c h2 h1, fun h c h2 h1 ↦ h c h1 h2⟩)

/-! ## Periodicity, Primitivity, and Squares -/

/-- A string `U` is periodic if it is nonempty and has a period `p > 0` with `2 * p ≤ |U|`. -/
@[expose] def IsPeriodic (U : List α) : Prop :=
  0 < U.length ∧ ∃ p, 0 < p ∧ 2 * p ≤ U.length ∧ IsPeriod U p

/-- A string `U` is aperiodic if it is not periodic. -/
@[expose] def IsAperiodic (U : List α) : Prop :=
  ¬ IsPeriodic U

theorem isPeriodic_iff_minPeriod [DecidableEq α] {U : List α} :
    IsPeriodic U ↔ 0 < U.length ∧ 2 * minPeriod U ≤ U.length := by
  constructor
  · rintro ⟨hU, p, hp, h2p, hper⟩
    exact ⟨hU, Nat.le_trans (Nat.mul_le_mul_left 2 (minPeriod_le_of_isPeriod hp hper)) h2p⟩
  · rintro ⟨hU, h2m⟩
    exact ⟨hU, minPeriod U, minPeriod_pos hU, h2m, isPeriod_minPeriod hU⟩

instance [DecidableEq α] (U : List α) : Decidable (IsPeriodic U) :=
  decidable_of_iff _ isPeriodic_iff_minPeriod.symm

instance [DecidableEq α] (U : List α) : Decidable (IsAperiodic U) :=
  inferInstanceAs (Decidable (¬ IsPeriodic U))

theorem isPeriod_of_isPeriodic {U : List α} (h : IsPeriodic U) :
    ∃ p, 0 < p ∧ 2 * p ≤ U.length ∧ IsPeriod U p :=
  h.2

theorem isPeriod_take {U : List α} {p k : ℕ} (h : IsPeriod U p) :
    IsPeriod (U.take k) p := by
  intro i hi
  simp only [List.length_take] at hi
  simpa [List.getElem_take] using h i (by omega)

theorem isPeriod_drop {U : List α} {p k : ℕ} (h : IsPeriod U p) :
    IsPeriod (U.drop k) p := by
  intro i hi
  simp only [List.length_drop] at hi
  simpa [List.getElem_drop, Nat.add_assoc] using h (k + i) (by omega)

theorem isPeriod_subword {U : List α} {p l r : ℕ} (h : IsPeriod U p) :
    IsPeriod (subword U l r) p :=
  isPeriod_take (isPeriod_drop h)

theorem isPeriod_mul {U : List α} {p : ℕ} (h : IsPeriod U p) (k : ℕ) :
    IsPeriod U (k * p) := by
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have h1 : i + k * p + p < U.length := by rw [Nat.succ_mul] at hi; omega
    calc U[i]'(by omega)
        = U[i + k * p]'(by omega) := ih i (by omega)
      _ = U[i + k * p + p]'h1 := h (i + k * p) h1
      _ = U[i + (k + 1) * p]'hi := by congr 1; rw [Nat.succ_mul]; omega

theorem isPeriod_getElem_mod {U : List α} {p : ℕ} (h : IsPeriod U p)
    {i j : ℕ} (hi : i < U.length) (hj : j < U.length) (hmod : i % p = j % p) :
    U[i] = U[j] := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi hmod.symm (Nat.le_of_not_ge hij)).symm
  have hdvd : p ∣ j - i := by
    have h1 : i = p * (i / p) + i % p := (Nat.div_add_mod i p).symm
    have h2 : j = p * (j / p) + j % p := (Nat.div_add_mod j p).symm
    refine ⟨j / p - i / p, ?_⟩
    rw [Nat.mul_sub]
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hj_eq : j = i + k * p := by rw [Nat.mul_comm]; omega
  have := isPeriod_mul h k i (by omega)
  simpa [hj_eq] using this

/-- Concatenation `X^k` of `k` copies of `X`. -/
@[expose] def wordPow (X : List α) (k : ℕ) : List α :=
  (List.replicate k X).flatten

@[simp]
theorem wordPow_zero (X : List α) : wordPow X 0 = [] := rfl

@[simp]
theorem wordPow_one (X : List α) : wordPow X 1 = X := by
  simp [wordPow]

theorem wordPow_two (X : List α) : wordPow X 2 = X ++ X := by
  simp [wordPow]

theorem wordPow_succ (X : List α) (k : ℕ) : wordPow X (k + 1) = X ++ wordPow X k := by
  simp [wordPow, List.replicate_succ]

@[simp]
theorem length_wordPow (X : List α) (k : ℕ) : (wordPow X k).length = k * X.length := by
  simp [wordPow, List.length_flatten]

theorem getElem_wordPow {X : List α} {k i : ℕ} (hX : 0 < X.length)
    (hi : i < (wordPow X k).length) :
    (wordPow X k)[i] = X[i % X.length]'(Nat.mod_lt i hX) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [wordPow_succ]
    by_cases hlt : i < X.length
    · rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hi' : i - X.length < (wordPow X k).length := by
        simp only [length_wordPow, Nat.succ_mul] at hi ⊢; omega
      rw [ih hi']
      congr 1
      have hge : X.length ≤ i := Nat.le_of_not_lt hlt
      conv_rhs => rw [← Nat.sub_add_cancel hge]
      rw [Nat.add_mod_right]

theorem isPeriod_wordPow (X : List α) (k : ℕ) : IsPeriod (wordPow X k) X.length := by
  intro i hi
  rcases Nat.eq_zero_or_pos X.length with hX | hX
  · simp [hX]
  · rw [getElem_wordPow hX (by omega), getElem_wordPow hX hi]
    simp

theorem wordPow_eq_of_isPeriod_of_dvd {U : List α} {p : ℕ} (hp : 0 < p)
    (hper : IsPeriod U p) (hdvd : p ∣ U.length) :
    U = wordPow (U.take p) (U.length / p) := by
  have hle : p ≤ U.length ∨ U.length = 0 := by
    rcases hdvd with ⟨k, hk⟩
    rcases k with _ | k
    · right; simpa using hk
    · left; rw [hk]; exact Nat.le_mul_of_pos_right p (Nat.succ_pos k)
  rcases hle with hle | hzero
  · have hlen : (U.take p).length = p := List.length_take_of_le hle
    have hlen' : (wordPow (U.take p) (U.length / p)).length = U.length := by
      rw [length_wordPow, hlen, Nat.div_mul_cancel hdvd]
    refine List.ext_getElem hlen'.symm fun i hi1 hi2 ↦ ?_
    rw [getElem_wordPow (by rw [hlen]; exact hp) hi2]
    simp only [hlen, List.getElem_take]
    exact isPeriod_getElem_mod hper hi1
      (Nat.lt_of_lt_of_le (Nat.mod_lt i hp) hle) (by rw [Nat.mod_mod])
  · cases U with
    | nil => simp
    | cons _ _ => simp at hzero

/-- A nonempty string `U` is primitive if `U = X^k` implies `k = 1`. -/
@[expose] def IsPrimitive (U : List α) : Prop :=
  0 < U.length ∧ ∀ X k, U = wordPow X k → k = 1

theorem isPrimitive_iff_no_proper_dvd_period {U : List α} :
    IsPrimitive U ↔
      0 < U.length ∧ ∀ p, 0 < p → p < U.length → p ∣ U.length → ¬ IsPeriod U p := by
  constructor
  · rintro ⟨hU, hprim⟩
    refine ⟨hU, fun p hp hlt hdvd hper ↦ ?_⟩
    have heq := wordPow_eq_of_isPeriod_of_dvd hp hper hdvd
    have hk1 := hprim (U.take p) (U.length / p) heq
    have hmul : U.length / p * p = U.length := Nat.div_mul_cancel hdvd
    rw [hk1, Nat.one_mul] at hmul
    omega
  · rintro ⟨hU, hno⟩
    refine ⟨hU, fun X k hEq ↦ ?_⟩
    have hlen : U.length = k * X.length := by rw [hEq, length_wordPow]
    rcases k with _ | _ | k
    · simp only [Nat.zero_mul] at hlen; omega
    · rfl
    · exfalso
      have hX : 0 < X.length := by
        by_contra h0
        have : X.length = 0 := by omega
        rw [this, Nat.mul_zero] at hlen; omega
      have hlt : X.length < U.length := by rw [hlen]; nlinarith
      have hdvd : X.length ∣ U.length := ⟨k + 2, by rw [hlen, Nat.mul_comm]⟩
      have hper : IsPeriod U X.length := hEq ▸ isPeriod_wordPow X (k + 2)
      exact hno X.length hX hlt hdvd hper

theorem isPeriod_iff_forall_lt {U : List α} {p : ℕ} :
    IsPeriod U p ↔ ∀ i, ∀ hi : i < U.length - p, U[i]'(by omega) = U[i + p]'(by omega) :=
  ⟨fun h i hi ↦ h i (by omega), fun h i hi ↦ h i (by omega)⟩

instance [DecidableEq α] (U : List α) : Decidable (IsPrimitive U) :=
  decidable_of_iff
    (0 < U.length ∧ ∀ p < U.length, 0 < p → p ∣ U.length →
      ¬ (∀ i, ∀ hi : i < U.length - p, U[i]'(by omega) = U[i + p]'(by omega)))
    (by
      rw [isPrimitive_iff_no_proper_dvd_period]
      exact and_congr_right fun _ ↦
        ⟨fun h p h1 h2 h3 hp ↦ h p h2 h1 h3 (isPeriod_iff_forall_lt.mp hp),
         fun h p h2 h1 h3 hp ↦ h p h1 h2 h3 (isPeriod_iff_forall_lt.mpr hp)⟩)

/-- A string `W` is a primitively rooted square if `W = X ++ X` for some primitive `X`. -/
@[expose] def IsPrimitivelyRootedSquare (W : List α) : Prop :=
  ∃ X, IsPrimitive X ∧ W = X ++ X

theorem isPrimitivelyRootedSquare_iff {W : List α} :
    IsPrimitivelyRootedSquare W ↔
      Even W.length ∧ IsPrimitive (W.take (W.length / 2)) ∧
      W = W.take (W.length / 2) ++ W.take (W.length / 2) := by
  constructor
  · rintro ⟨X, hprim, rfl⟩
    have hlen : (X ++ X).length / 2 = X.length := by simp; omega
    have htake : (X ++ X).take ((X ++ X).length / 2) = X := by
      rw [hlen, List.take_left]
    refine ⟨⟨X.length, by simp⟩, ?_, ?_⟩
    · rwa [htake]
    · rw [htake]
  · rintro ⟨_, hprim, hEq⟩
    exact ⟨W.take (W.length / 2), hprim, hEq⟩

/-- `j` is the half-length of a primitively rooted square prefix of `T`. -/
@[expose] def IsPrimSquarePrefixHalf (T : List α) (j : ℕ) : Prop :=
  0 < j ∧ 2 * j ≤ T.length ∧ IsPrimitive (T.take j) ∧
    T.take (2 * j) = T.take j ++ T.take j

instance [DecidableEq α] (T : List α) (j : ℕ) : Decidable (IsPrimSquarePrefixHalf T j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem isPrimSquarePrefixHalf_iff {T : List α} {j : ℕ} :
    IsPrimSquarePrefixHalf T j ↔
      2 * j ≤ T.length ∧ IsPrimitivelyRootedSquare (T.take (2 * j)) := by
  constructor
  · rintro ⟨_, h2j, hprim, hsq⟩
    exact ⟨h2j, T.take j, hprim, hsq⟩
  · rintro ⟨h2j, X, hprim, hsq⟩
    have hlen : 2 * j = 2 * X.length := by
      have := congrArg List.length hsq
      simp only [List.length_take, Nat.min_eq_left h2j, List.length_append] at this
      omega
    have hXj : X.length = j := by omega
    have hjpos : 0 < j := hXj ▸ hprim.1
    have hXeq : X = T.take j := by
      have h1 : (T.take (2 * j)).take j = (X ++ X).take j := congrArg (List.take j) hsq
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length (by omega),
        ← hXj, List.take_length] at h1
      rw [hXj] at h1
      exact h1.symm
    exact ⟨hjpos, h2j, hXeq ▸ hprim, hXeq ▸ hsq⟩

/-! ## Cover Sets and Shortest Cover Array -/

/-- The finite set `Covers(T)` of all lengths `c ∈ [1 .. |T|]` such that `T[0 .. c)` covers `T`. -/
@[expose] def coverLengths [DecidableEq α] (T : List α) : Finset ℕ :=
  (Finset.Icc 1 T.length).filter fun c ↦ IsCover (T.take c) T

theorem mem_coverLengths [DecidableEq α] {T : List α} {c : ℕ} :
    c ∈ coverLengths T ↔ 1 ≤ c ∧ c ≤ T.length ∧ IsCover (T.take c) T := by
  simp [coverLengths, and_assoc]

theorem length_mem_coverLengths [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    T.length ∈ coverLengths T := by
  rw [mem_coverLengths]
  exact ⟨hT, le_rfl, by simpa using isCover_self hT⟩

theorem coverLengths_nonempty [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    (coverLengths T).Nonempty :=
  ⟨T.length, length_mem_coverLengths hT⟩

/-- Short cover lengths `SCovers(T) = Covers(T) ∩ [1 .. c]`. -/
@[expose] def shortCoverLengths [DecidableEq α] (T : List α) (c : ℕ) : Finset ℕ :=
  (coverLengths T).filter (· ≤ c)

/-- Long cover lengths `LCovers(T) = Covers(T) ∩ [c + 1 .. |T|]`. -/
@[expose] def longCoverLengths [DecidableEq α] (T : List α) (c : ℕ) : Finset ℕ :=
  (coverLengths T).filter (c < ·)

theorem mem_shortCoverLengths [DecidableEq α] {T : List α} {c x : ℕ} :
    x ∈ shortCoverLengths T c ↔ x ∈ coverLengths T ∧ x ≤ c := by
  simp [shortCoverLengths]

theorem mem_longCoverLengths [DecidableEq α] {T : List α} {c x : ℕ} :
    x ∈ longCoverLengths T c ↔ x ∈ coverLengths T ∧ c < x := by
  simp [longCoverLengths]

theorem shortCoverLengths_union_longCoverLengths [DecidableEq α] (T : List α) (c : ℕ) :
    shortCoverLengths T c ∪ longCoverLengths T c = coverLengths T := by
  ext x
  simp only [Finset.mem_union, shortCoverLengths, longCoverLengths, Finset.mem_filter]
  by_cases hxc : x ≤ c
  · simp [hxc]
  · simp [hxc, Nat.lt_of_not_ge hxc]

theorem disjoint_shortCoverLengths_longCoverLengths [DecidableEq α] (T : List α) (c : ℕ) :
    Disjoint (shortCoverLengths T c) (longCoverLengths T c) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [shortCoverLengths, longCoverLengths, Finset.mem_filter] at hx1 hx2
  omega

/-- The length of the shortest cover of `T` (or `0` if `T` is empty). -/
@[expose] def shortestCoverLen [DecidableEq α] (T : List α) : ℕ :=
  if h : 0 < T.length then (coverLengths T).min' (coverLengths_nonempty h) else 0

theorem shortestCoverLen_nil [DecidableEq α] : shortestCoverLen ([] : List α) = 0 := by
  simp [shortestCoverLen]

theorem shortestCoverLen_mem_coverLengths [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    shortestCoverLen T ∈ coverLengths T := by
  simp only [shortestCoverLen, hT, ↓reduceDIte]
  exact Finset.min'_mem _ _

theorem shortestCoverLen_pos [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    0 < shortestCoverLen T :=
  (mem_coverLengths.mp (shortestCoverLen_mem_coverLengths hT)).1

theorem shortestCoverLen_le_length [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    shortestCoverLen T ≤ T.length :=
  (mem_coverLengths.mp (shortestCoverLen_mem_coverLengths hT)).2.1

theorem isCover_take_shortestCoverLen [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    IsCover (T.take (shortestCoverLen T)) T :=
  (mem_coverLengths.mp (shortestCoverLen_mem_coverLengths hT)).2.2

theorem shortestCoverLen_le_of_isCover [DecidableEq α] {T C : List α} (hT : 0 < T.length)
    (hC : IsCover C T) : shortestCoverLen T ≤ C.length := by
  simp only [shortestCoverLen, hT, ↓reduceDIte]
  apply Finset.min'_le
  rw [mem_coverLengths]
  exact ⟨hC.pos, hC.length_le hT, hC.eq_take hT ▸ hC⟩

theorem shortestCoverLen_eq_iff [DecidableEq α] {T : List α} {c : ℕ} (hT : 0 < T.length) :
    shortestCoverLen T = c ↔
      1 ≤ c ∧ c ≤ T.length ∧ IsCover (T.take c) T ∧
      ∀ d, 1 ≤ d → d < c → ¬ IsCover (T.take d) T := by
  constructor
  · rintro rfl
    have hm := mem_coverLengths.mp (shortestCoverLen_mem_coverLengths hT)
    refine ⟨hm.1, hm.2.1, hm.2.2, fun d hd1 hdlt hcov ↦ ?_⟩
    have hle := shortestCoverLen_le_of_isCover hT hcov
    rw [List.length_take_of_le (by omega)] at hle
    omega
  · rintro ⟨hc1, hcle, hcov, hmin⟩
    have hle1 : shortestCoverLen T ≤ c := by
      have h := shortestCoverLen_le_of_isCover hT hcov
      rwa [List.length_take_of_le hcle] at h
    have hle2 : c ≤ shortestCoverLen T := by
      by_contra hlt
      exact hmin (shortestCoverLen T) (shortestCoverLen_pos hT) (by omega)
        (isCover_take_shortestCoverLen hT)
    omega

theorem isSuperprimitive_iff_shortestCoverLen_eq [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    IsSuperprimitive T ↔ shortestCoverLen T = T.length := by
  rw [isSuperprimitive_iff_no_proper_take, shortestCoverLen_eq_iff hT]
  exact ⟨fun h ↦ ⟨hT, le_rfl, by simpa using isCover_self hT, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩

theorem shortestCover_isSuperprimitive [DecidableEq α] {T : List α} (hT : 0 < T.length) :
    IsSuperprimitive (T.take (shortestCoverLen T)) := by
  rw [isSuperprimitive_iff_no_proper_take]
  intro d hd1 hdlt hcov
  have hlen : (T.take (shortestCoverLen T)).length = shortestCoverLen T :=
    List.length_take_of_le (shortestCoverLen_le_length hT)
  rw [hlen] at hdlt
  rw [List.take_take, Nat.min_eq_left hdlt.le] at hcov
  have hcovT : IsCover (T.take d) T := hcov.trans (isCover_take_shortestCoverLen hT)
  have hle := shortestCoverLen_le_of_isCover hT hcovT
  rw [List.length_take_of_le (by have := shortestCoverLen_le_length hT; omega)] at hle
  omega

/-- The shortest cover array `Cov_T[ℓ]` storing the length of the shortest cover of `T[0 .. ℓ)`. -/
@[expose] def coverArray [DecidableEq α] (T : List α) (ℓ : ℕ) : ℕ :=
  shortestCoverLen (T.take ℓ)

theorem coverArray_eq_of_prefix [DecidableEq α] {T U : List α} {ℓ : ℕ}
    (h : T.take ℓ = U.take ℓ) : coverArray T ℓ = coverArray U ℓ := by
  simp [coverArray, h]

theorem coverArray_pos [DecidableEq α] {T : List α} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ T.length) :
    0 < coverArray T ℓ := by
  apply shortestCoverLen_pos
  simp; omega

theorem coverArray_le [DecidableEq α] {T : List α} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ T.length) :
    coverArray T ℓ ≤ ℓ := by
  have h := shortestCoverLen_le_length (T := T.take ℓ) (by simp; omega)
  rwa [List.length_take_of_le h2] at h

theorem coverArray_eq_shortestCoverLen [DecidableEq α] {T U : List α} {ℓ : ℕ}
    (h : T.take ℓ = U) : coverArray T ℓ = shortestCoverLen U := by
  simp [coverArray, h]

theorem coverArray_eq_self_iff [DecidableEq α] {T : List α} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ T.length) :
    coverArray T ℓ = ℓ ↔ IsSuperprimitive (T.take ℓ) := by
  have hlen : (T.take ℓ).length = ℓ := List.length_take_of_le h2
  rw [coverArray_eq_shortestCoverLen rfl, isSuperprimitive_iff_shortestCoverLen_eq (by omega), hlen]

/-! ## Arithmetic Progression Representations -/

/-- An arithmetic progression `{ start + i * step | i < count }`. -/
@[ext]
structure ArithProg where
  /-- First element of the arithmetic progression (when `count > 0`). -/
  start : ℕ
  /-- Common difference between consecutive elements. -/
  step : ℕ
  /-- Number of elements in the progression. -/
  count : ℕ
  deriving DecidableEq, Repr

/-- The finite set of natural numbers represented by an `ArithProg`. -/
@[expose] def ArithProg.toFinset (p : ArithProg) : Finset ℕ :=
  (Finset.range p.count).image fun i ↦ p.start + i * p.step

theorem ArithProg.mem_toFinset {p : ArithProg} {x : ℕ} :
    x ∈ p.toFinset ↔ ∃ i < p.count, x = p.start + i * p.step := by
  simp [ArithProg.toFinset, eq_comm]

theorem ArithProg.toFinset_singleton (a : ℕ) :
    (ArithProg.mk a 0 1).toFinset = {a} := by
  ext x
  simp [ArithProg.toFinset]

theorem ArithProg.toFinset_empty (a d : ℕ) :
    (ArithProg.mk a d 0).toFinset = ∅ := by
  simp [ArithProg.toFinset]

theorem ArithProg.toFinset_eq_empty_of_count_zero {p : ArithProg} (h : p.count = 0) :
    p.toFinset = ∅ := by
  simp [ArithProg.toFinset, h]

theorem ArithProg.toFinset_eq_singleton_of_count_one {p : ArithProg} (h : p.count = 1) :
    p.toFinset = {p.start} := by
  ext x
  simp [ArithProg.toFinset, h]

theorem ArithProg.card_toFinset_eq_count {p : ArithProg} (hpos : 2 ≤ p.count → 0 < p.step) :
    p.toFinset.card = p.count := by
  unfold ArithProg.toFinset
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range p.count
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at hij
    by_cases h2 : 2 ≤ p.count
    · have hs := hpos h2
      have : i * p.step = j * p.step := by omega
      exact Nat.eq_of_mul_eq_mul_right hs this
    · omega

/-- The union of the sets represented by a list of arithmetic progressions. -/
@[expose] def ArithProg.listUnion (aps : List ArithProg) : Finset ℕ :=
  aps.foldr (fun p acc ↦ p.toFinset ∪ acc) ∅

@[simp]
theorem ArithProg.listUnion_nil : ArithProg.listUnion [] = ∅ := rfl

theorem ArithProg.listUnion_cons (p : ArithProg) (ps : List ArithProg) :
    ArithProg.listUnion (p :: ps) = p.toFinset ∪ ArithProg.listUnion ps := rfl

theorem ArithProg.mem_listUnion {aps : List ArithProg} {x : ℕ} :
    x ∈ ArithProg.listUnion aps ↔ ∃ p ∈ aps, x ∈ p.toFinset := by
  induction aps with
  | nil => simp [ArithProg.listUnion]
  | cons p ps ih =>
    simp only [ArithProg.listUnion, List.foldr_cons, Finset.mem_union, List.mem_cons,
      exists_eq_or_imp]
    exact or_congr_right ih

/-- A list of arithmetic progressions faithfully represents a finite set `S` if its progressions
are pairwise disjoint and their union equals `S`. -/
@[expose] def RepresentsSet (S : Finset ℕ) (aps : List ArithProg) : Prop :=
  aps.Pairwise (fun a b ↦ Disjoint a.toFinset b.toFinset) ∧ ArithProg.listUnion aps = S

/-- Flat Word RAM encoding of a list of arithmetic progressions as triples
`[start, step, count, ...]`. -/
@[expose] def encodeArithProgs : List ArithProg → List ℕ
  | [] => []
  | p :: ps => p.start :: p.step :: p.count :: encodeArithProgs ps

/-- Decode a flat Word RAM list of triples back into a list of arithmetic progressions. -/
@[expose] def decodeArithProgs : List ℕ → List ArithProg
  | a :: d :: c :: rest => ⟨a, d, c⟩ :: decodeArithProgs rest
  | _ => []

@[simp]
theorem decodeArithProgs_encodeArithProgs (aps : List ArithProg) :
    decodeArithProgs (encodeArithProgs aps) = aps := by
  induction aps with
  | nil => rfl
  | cons p ps ih => simp [encodeArithProgs, decodeArithProgs, ih]

@[simp]
theorem length_encodeArithProgs (aps : List ArithProg) :
    (encodeArithProgs aps).length = 3 * aps.length := by
  induction aps with
  | nil => rfl
  | cons p ps ih => simp [encodeArithProgs, ih]; omega

@[simp]
theorem encodeArithProgs_nil : encodeArithProgs [] = [] := rfl

theorem encodeArithProgs_cons (p : ArithProg) (ps : List ArithProg) :
    encodeArithProgs (p :: ps) = p.start :: p.step :: p.count :: encodeArithProgs ps := rfl

theorem getElem_encodeArithProgs (L : List ArithProg) (q : ℕ) (hq : q < L.length) :
    (encodeArithProgs L)[3 * q]'(by simp; omega) = (L[q]'hq).start ∧
    (encodeArithProgs L)[3 * q + 1]'(by simp; omega) = (L[q]'hq).step ∧
    (encodeArithProgs L)[3 * q + 2]'(by simp; omega) = (L[q]'hq).count := by
  induction L generalizing q with
  | nil => simp at hq
  | cons p ps ih =>
    cases q with
    | zero => simp [encodeArithProgs]
    | succ q' =>
      have hq' : q' < ps.length := by simp at hq; omega
      obtain ⟨h1, h2, h3⟩ := ih q' hq'
      refine ⟨?_, ?_, ?_⟩
      · simpa [encodeArithProgs, show 3 * (q' + 1) = 3 * q' + 3 by omega] using h1
      · simpa [encodeArithProgs, show 3 * (q' + 1) + 1 = 3 * q' + 1 + 3 by omega] using h2
      · simpa [encodeArithProgs, show 3 * (q' + 1) + 2 = 3 * q' + 2 + 3 by omega] using h3

/-! ## Longest Common Prefix and Suffix -/

/-- Longest common prefix length `LCP(X, Y)` (reusing `List.lcpLen`). -/
abbrev lcp [DecidableEq α] (X Y : List α) : ℕ :=
  List.lcpLen X Y

/-- Longest common suffix length `LCP_R(X, Y)`. -/
@[expose] def lcpr [DecidableEq α] (X Y : List α) : ℕ :=
  List.lcpLen X.reverse Y.reverse

theorem lcp_nil_left [DecidableEq α] (Y : List α) : lcp [] Y = 0 := by
  simp [lcp]

theorem lcp_nil_right [DecidableEq α] (X : List α) : lcp X [] = 0 := by
  simp [lcp]

theorem lcp_le_length_left [DecidableEq α] (X Y : List α) : lcp X Y ≤ X.length :=
  List.lcpLen_le_length_left X Y

theorem lcp_le_length_right [DecidableEq α] (X Y : List α) : lcp X Y ≤ Y.length :=
  List.lcpLen_le_length_right X Y

theorem le_lcp_iff [DecidableEq α] {X Y : List α} {k : ℕ} :
    k ≤ lcp X Y ↔ k ≤ X.length ∧ k ≤ Y.length ∧ X.take k = Y.take k :=
  List.le_lcpLen_iff

@[simp]
theorem lcpr_nil_left [DecidableEq α] (Y : List α) : lcpr [] Y = 0 := by
  simp [lcpr]

@[simp]
theorem lcpr_nil_right [DecidableEq α] (X : List α) : lcpr X [] = 0 := by
  simp [lcpr]

theorem lcpr_le_length_left [DecidableEq α] (X Y : List α) : lcpr X Y ≤ X.length := by
  simpa [lcpr] using List.lcpLen_le_length_left X.reverse Y.reverse

theorem lcpr_le_length_right [DecidableEq α] (X Y : List α) : lcpr X Y ≤ Y.length := by
  simpa [lcpr] using List.lcpLen_le_length_right X.reverse Y.reverse

theorem getElem_eq_of_lt_lcp [DecidableEq α] {X Y : List α} {i : ℕ} (hi : i < lcp X Y) :
    X[i]'(Nat.lt_of_lt_of_le hi (List.lcpLen_le_length_left X Y)) =
      Y[i]'(Nat.lt_of_lt_of_le hi (List.lcpLen_le_length_right X Y)) := by
  have htake : X.take (lcp X Y) = Y.take (lcp X Y) := (List.le_lcpLen_iff.mp le_rfl).2.2
  have h1 : (X.take (lcp X Y))[i]'(by
      rw [List.length_take_of_le (List.lcpLen_le_length_left X Y)]; exact hi) =
      (Y.take (lcp X Y))[i]'(by
      rw [List.length_take_of_le (List.lcpLen_le_length_right X Y)]; exact hi) := by
    simp [htake]
  simpa [List.getElem_take] using h1

theorem getElem_ne_at_lcp [DecidableEq α] {X Y : List α}
    (hX : lcp X Y < X.length) (hY : lcp X Y < Y.length) :
    X[lcp X Y]'hX ≠ Y[lcp X Y]'hY := by
  intro heq
  have htake : X.take (lcp X Y) = Y.take (lcp X Y) := (List.le_lcpLen_iff.mp le_rfl).2.2
  have htake1 : X.take (lcp X Y + 1) = Y.take (lcp X Y + 1) := by
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hX,
      List.getElem?_eq_getElem hY, htake, heq]
  have hle : lcp X Y + 1 ≤ lcp X Y := List.le_lcpLen_iff.mpr ⟨hX, hY, htake1⟩
  omega

theorem lcp_eq_iff [DecidableEq α] {X Y : List α} {k : ℕ} :
    lcp X Y = k ↔
      k ≤ X.length ∧ k ≤ Y.length ∧ X.take k = Y.take k ∧
      (∀ (hX : k < X.length) (hY : k < Y.length), X[k]'hX ≠ Y[k]'hY) := by
  constructor
  · rintro rfl
    have h := List.le_lcpLen_iff.mp (le_refl (lcp X Y))
    exact ⟨h.1, h.2.1, h.2.2, fun hX hY ↦ getElem_ne_at_lcp hX hY⟩
  · rintro ⟨hkX, hkY, htake, hne⟩
    have hge : k ≤ lcp X Y := List.le_lcpLen_iff.mpr ⟨hkX, hkY, htake⟩
    have hle : lcp X Y ≤ k := by
      by_contra hgt
      have hlt : k < lcp X Y := Nat.lt_of_not_ge hgt
      have hX : k < X.length := Nat.lt_of_lt_of_le hlt (List.lcpLen_le_length_left X Y)
      have hY : k < Y.length := Nat.lt_of_lt_of_le hlt (List.lcpLen_le_length_right X Y)
      exact hne hX hY (getElem_eq_of_lt_lcp hlt)
    omega

theorem getElem_eq_of_lt_lcpr [DecidableEq α] {X Y : List α} {i : ℕ} (hi : i < lcpr X Y) :
    X[X.length - 1 - i]'(by have := lcpr_le_length_left X Y; omega) =
      Y[Y.length - 1 - i]'(by have := lcpr_le_length_right X Y; omega) := by
  have h := getElem_eq_of_lt_lcp (X := X.reverse) (Y := Y.reverse) hi
  simpa only [List.getElem_reverse] using h

theorem getElem_ne_at_lcpr [DecidableEq α] {X Y : List α}
    (hX : lcpr X Y < X.length) (hY : lcpr X Y < Y.length) :
    X[X.length - 1 - lcpr X Y]'(by omega) ≠ Y[Y.length - 1 - lcpr X Y]'(by omega) := by
  have h := getElem_ne_at_lcp (X := X.reverse) (Y := Y.reverse)
    (by simpa [lcpr] using hX) (by simpa [lcpr] using hY)
  simpa only [lcpr, List.getElem_reverse] using h

theorem lcpr_eq_iff [DecidableEq α] {X Y : List α} {k : ℕ} :
    lcpr X Y = k ↔
      ∃ (_ : k ≤ X.length), ∃ (_ : k ≤ Y.length),
      (∀ (i : ℕ) (_ : i < k),
        X[X.length - 1 - i]'(by omega) = Y[Y.length - 1 - i]'(by omega)) ∧
      (∀ (hX : k < X.length) (hY : k < Y.length),
        X[X.length - 1 - k]'(by omega) ≠ Y[Y.length - 1 - k]'(by omega)) := by
  rw [show lcpr X Y = lcp X.reverse Y.reverse from rfl, lcp_eq_iff]
  simp only [List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨hkX, hkY, htake, hne⟩
    refine ⟨hkX, hkY, fun i hi ↦ ?_, hne⟩
    have hget : (X.reverse.take k)[i]'(by simp; omega) =
        (Y.reverse.take k)[i]'(by simp; omega) := by simp [htake]
    simpa only [List.getElem_take, List.getElem_reverse] using hget
  · rintro ⟨hkX, hkY, hmatch, hne⟩
    refine ⟨hkX, hkY, ?_, hne⟩
    apply List.ext_getElem
    · simp [hkX, hkY]
    · intro i hi1 _
      simp only [List.length_take, List.length_reverse] at hi1
      simpa only [List.getElem_take, List.getElem_reverse] using hmatch i (by omega)

/-! ## Packed String Representation for Word RAM -/

/-- Number of bits per character for an integer alphabet of size `σ` (`max 1 ⌈log₂ σ⌉`). -/
@[expose] def charBits (σ : ℕ) : ℕ :=
  max 1 (Nat.clog 2 σ)

theorem charBits_pos (σ : ℕ) : 0 < charBits σ := by
  unfold charBits; omega

theorem charBits_eq_one_of_le_two {σ : ℕ} (h : σ ≤ 2) : charBits σ = 1 := by
  unfold charBits
  have : Nat.clog 2 σ ≤ 1 := by
    interval_cases σ <;> decide
  omega

theorem charBits_eq_clog_of_two_lt {σ : ℕ} (h : 2 < σ) : charBits σ = Nat.clog 2 σ := by
  unfold charBits
  have : 1 ≤ Nat.clog 2 σ := by
    have h2 : Nat.clog 2 2 ≤ Nat.clog 2 σ := Nat.clog_mono_right 2 (by omega)
    exact le_trans (by decide) h2
  omega

theorem clog_le_charBits (σ : ℕ) : Nat.clog 2 σ ≤ charBits σ :=
  Nat.le_max_right 1 _

theorem charBits_le_of_le {σ k : ℕ} (h1 : 1 ≤ k) (h2 : Nat.clog 2 σ ≤ k) :
    charBits σ ≤ k := by
  unfold charBits; omega

theorem lt_two_pow_charBits {σ a : ℕ} (ha : a < σ) : a < 2 ^ charBits σ := by
  have h1 : σ ≤ 2 ^ Nat.clog 2 σ := Nat.le_pow_clog (by decide : 1 < 2) σ
  have h2 : 2 ^ Nat.clog 2 σ ≤ 2 ^ charBits σ :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right 1 _)
  omega

/-- Write a list of symbols into a bit-packed memory array starting at `base` using `k` bits per
symbol on a `w`-bit machine. -/
@[expose] def packArrayMem (base k w : ℕ) (xs : List ℕ) : ℕ → ℕ :=
  (xs.zipIdx.foldl (fun mem p ↦ writePacked base k w mem p.2 p.1) (fun _ ↦ 0))

private theorem packArrayMem_step_read {base k w : ℕ} (hw : 0 < w) (xs : List ℕ) (start : ℕ)
    (hvals : ∀ v ∈ xs, v < 2 ^ k) (mem : ℕ → ℕ) :
    let m := (xs.zipIdx start).foldl (fun m p ↦ writePacked base k w m p.2 p.1) mem
    (∀ j, (hj : j < xs.length) → readPacked base k w m (start + j) = xs[j]) ∧
    (∀ i, i < start ∨ start + xs.length ≤ i →
      readPacked base k w m i = readPacked base k w mem i) := by
  induction xs generalizing start mem with
  | nil =>
    refine ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, fun i _ ↦ rfl⟩
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    have ha : a < 2 ^ k := hvals a (by simp)
    have hxs : ∀ v ∈ xs, v < 2 ^ k := fun v hv ↦ hvals v (by simp [hv])
    obtain ⟨ih1, ih2⟩ := ih (start + 1) hxs (writePacked base k w mem start a)
    constructor
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [ih2 start (Or.inl (by omega)),
          readPacked_writePacked_self base k w mem start ha]
        rfl
      | succ j =>
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih1 j (by simp at hj; omega)
    · intro i hi
      have hne : i ≠ start := by simp at hi; omega
      rw [ih2 i (by simp at hi; omega), readPacked_writePacked_of_ne hw mem hne a]

/-- Read back the `j`-th symbol from `packArrayMem`. -/
theorem readPacked_packArrayMem {base k w : ℕ} (hw : 0 < w) {xs : List ℕ}
    (hvals : ∀ v ∈ xs, v < 2 ^ k) {j : ℕ} (hj : j < xs.length) :
    readPacked base k w (packArrayMem base k w xs) j = xs[j] := by
  have h := (packArrayMem_step_read (base := base) (k := k) hw xs 0 hvals (fun _ ↦ 0)).1 j hj
  simpa [packArrayMem] using h

/-- Extract the finite list of `packedWords xs.length k w` machine words representing `xs`
bit-packed at `k` bits per entry on a `w`-bit machine. -/
@[expose] def packListWords (k w : ℕ) (xs : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin (packedWords xs.length k w) ↦ packArrayMem 0 k w xs i.val

@[simp]
theorem length_packListWords (k w : ℕ) (xs : List ℕ) :
    (packListWords k w xs).length = packedWords xs.length k w := by
  simp [packListWords]

theorem getElem_packListWords (k w : ℕ) (xs : List ℕ) {i : ℕ}
    (hi : i < (packListWords k w xs).length) :
    (packListWords k w xs)[i]'hi = packArrayMem 0 k w xs i := by
  simp [packListWords]

theorem mem_packListWords {k w : ℕ} {xs : List ℕ} {v : ℕ} :
    v ∈ packListWords k w xs ↔ ∃ i < packedWords xs.length k w, packArrayMem 0 k w xs i = v := by
  simp only [packListWords, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, heq⟩ ↦ ⟨⟨i, hi⟩, heq⟩⟩

/-- Packed input encoding of a text `T` of length `n` over alphabet `[0, σ)` on a `w`-bit
Word RAM: `[n, σ, w] ++ packListWords (charBits σ) w T`. -/
@[expose] def encodePackedText (σ w : ℕ) (T : List ℕ) : List ℕ :=
  [T.length, σ, w] ++ packListWords (charBits σ) w T

theorem length_encodePackedText (σ w : ℕ) (T : List ℕ) :
    (encodePackedText σ w T).length = 3 + packedWords T.length (charBits σ) w := by
  simp [encodePackedText]; omega

theorem getElem_encodePackedText_add_three (σ w : ℕ) (T : List ℕ) {idx : ℕ}
    (hidx : idx < packedWords T.length (charBits σ) w) :
    (encodePackedText σ w T)[3 + idx]'(by rw [length_encodePackedText]; omega) =
      packArrayMem 0 (charBits σ) w T idx := by
  simp only [encodePackedText]
  rw [List.getElem_append_right (by simp)]
  simpa using getElem_packListWords (charBits σ) w T (by rwa [length_packListWords])

theorem mem_encodePackedText {σ w : ℕ} {T : List ℕ} {x : ℕ} :
    x ∈ encodePackedText σ w T ↔
      x = T.length ∨ x = σ ∨ x = w ∨ x ∈ packListWords (charBits σ) w T := by
  simp [encodePackedText]

end Papers.arxiv_2409_14559

end
