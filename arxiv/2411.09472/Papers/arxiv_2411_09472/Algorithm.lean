module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "An Algorithm for the Longest
   Common Subsequence and Substring Problem for Multiple Strings", arXiv:2411.09472,
   https://arxiv.org/abs/2411.09472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2411_09472.Claims
import CslibFrontier.Foundations.Data.List.Extract

/-!
# Algorithm A, Correctness, and Step-1 Initialization Analysis

This module formalizes Section 3 of Rao Li, *An Algorithm for the Longest Common Subsequence and
Substring Problem for Multiple Strings* (`arXiv:2411.09472`, `main.tex`:381–475):

- Computable mixed-radix multi-dimensional array indexing (`finProd`, `encodeFinPi`,
  `encodeTableIdx`, `encodePosIdx`) into a flat `Vector ℕ (tableSize X Y)` of exact size
  `∏ u, (mᵤ + 1) * ∏ v, (nᵥ + 1)`.
- Exact nested-`for`-loop lexicographic traversal (`lexFinPi`, `lexPosIdx`) matching loops
  `2.1`–`2.s` and `3.1`–`3.t` of Algorithm A.
- **Algorithm A** (`algAStep`, `algARun`, `algA`) using the repaired full-boundary initialization
  (`IsOnBoundary` cells initialized to `0`), together with full correctness proofs:
  - `algARun_table_eq`: every entry `W(i₁, ..., iₛ; j₁, ..., jₜ)` equals `|Z[i; j]|`,
  - `algARun_maxLength_eq`: `maxLength` equals `lcssLength X Y ht`,
  - `algA_correct`: Step 4 (`Y₁.extract (lastIndexOnY1 - maxLength) lastIndexOnY1`) returns a
    longest common subsequence of `X₁, ..., Xₛ` and substring of `Y₁, ..., Yₜ`.
- **Step-1 initialization analysis (Formalization Note)**: the literal Step 1 in `main.tex`:415–436
  initializes only the `s + t` coordinate axes (`IsOnCoordAxis`), which equals the boundary
  (`IsOnBoundary`) for `s = t = 1` (`isOnCoordAxis_iff_isOnBoundary_one_one`) but omits boundary
  cells with `≥ 2` positive coordinates when `s + t ≥ 3`. We prove concrete counterexamples
  (`algAOptAxisInit_counterexample`, `algAAxisInitWithBg_counterexample`) on `s = 2, t = 1`,
  `X = ![[0], [1]]`, `Y = ![[1]]`, and prove that full-boundary initialization eliminates all
  uninitialized reads (`algAOptBoundaryInit_sound`) and is background-independent
  (`algABoundaryInitWithBg_eq`).
-/

public section

namespace Papers.arxiv_2411_09472

section MixedRadixAndLex

/-- Computable structural product `d 0 * d 1 * ... * d (k - 1)` equal to `∏ u : Fin k, d u`. -/
@[expose] def finProd : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | _ + 1, d => d 0 * finProd (fun u ↦ d u.succ)

/-- `finProd d` equals the Mathlib finite product `∏ u : Fin k, d u`. -/
theorem finProd_eq_prod : ∀ {k : ℕ} (d : Fin k → ℕ), finProd d = ∏ u : Fin k, d u
  | 0, _ => by simp [finProd]
  | k + 1, d => by
    rw [finProd, Fin.prod_univ_succ, @finProd_eq_prod k (fun u ↦ d u.succ)]

/-- Mixed-radix encoding of a dependent tuple `f : (u : Fin k) → Fin (d u)` into
`Fin (finProd d)`. -/
@[expose] def encodeFinPi : {k : ℕ} → {d : Fin k → ℕ} →
    ((u : Fin k) → Fin (d u)) → Fin (finProd d)
  | 0, _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 1, d, f =>
    let rest := @encodeFinPi k (fun u ↦ d u.succ) (fun u ↦ f u.succ)
    ⟨(f 0).val * finProd (fun u ↦ d u.succ) + rest.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left rest.isLt _) (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (f 0).isLt))⟩

private theorem pair_lt_of_lt {Q a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (hb₁ : b₁ < Q) : a₁ * Q + b₁ < a₂ * Q + b₂ := by
  have h1 : a₁ * Q + b₁ < (a₁ + 1) * Q := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hb₁ _
  have h2 : (a₁ + 1) * Q ≤ a₂ * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt ha)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) (Nat.le_add_right _ _)

private theorem encodePair_injective {P Q : ℕ} {a₁ a₂ : Fin P} {b₁ b₂ : Fin Q}
    (h : a₁.val * Q + b₁.val = a₂.val * Q + b₂.val) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁.val = a₂.val := by
    rcases lt_trichotomy a₁.val a₂.val with hlt | heq | hgt
    · exact absurd h (Nat.ne_of_lt (pair_lt_of_lt hlt b₁.isLt))
    · exact heq
    · exact absurd h.symm (Nat.ne_of_lt (pair_lt_of_lt hgt b₂.isLt))
  rw [ha] at h
  exact ⟨Fin.ext ha, Fin.ext (Nat.add_left_cancel h)⟩

/-- `encodeFinPi` is injective. -/
theorem encodeFinPi_injective : ∀ {k : ℕ} {d : Fin k → ℕ},
    Function.Injective (@encodeFinPi k d)
  | 0, _, f, g, _ => by
    funext u
    exact Fin.elim0 u
  | k + 1, d, f, g, h => by
    have hval : (f 0).val * finProd (fun u ↦ d u.succ) +
        (@encodeFinPi k (fun u ↦ d u.succ) (fun u ↦ f u.succ)).val =
        (g 0).val * finProd (fun u ↦ d u.succ) +
        (@encodeFinPi k (fun u ↦ d u.succ) (fun u ↦ g u.succ)).val :=
      congrArg Fin.val h
    obtain ⟨h0, hrest⟩ := encodePair_injective hval
    have htail := @encodeFinPi_injective k (fun u ↦ d u.succ) _ _ hrest
    funext u
    exact Fin.cases h0 (fun v ↦ congrFun htail v) u

/-- Strict monotonicity of `encodeFinPi` with respect to pointwise `≤` and inequality: if
`∀ u, (f u).val ≤ (g u).val` and `f ≠ g`, then `(encodeFinPi f).val < (encodeFinPi g).val`. -/
theorem encodeFinPi_lt_of_le_of_ne : ∀ {k : ℕ} {d : Fin k → ℕ}
    {f g : (u : Fin k) → Fin (d u)},
    (∀ u : Fin k, (f u).val ≤ (g u).val) → f ≠ g →
    (encodeFinPi f).val < (encodeFinPi g).val
  | 0, _, f, g, _, hne => by
    exfalso
    apply hne
    funext u
    exact Fin.elim0 u
  | k + 1, d, f, g, hle, hne => by
    change (f 0).val * finProd (fun u ↦ d u.succ) +
        (@encodeFinPi k (fun u ↦ d u.succ) (fun u ↦ f u.succ)).val <
      (g 0).val * finProd (fun u ↦ d u.succ) +
        (@encodeFinPi k (fun u ↦ d u.succ) (fun u ↦ g u.succ)).val
    rcases lt_or_eq_of_le (hle 0) with hlt | heq
    · exact pair_lt_of_lt hlt (@encodeFinPi k (fun u ↦ d u.succ) (fun u ↦ f u.succ)).isLt
    · have hne' : (fun u : Fin k ↦ f u.succ) ≠ (fun u : Fin k ↦ g u.succ) := by
        intro htail
        apply hne
        funext u
        exact Fin.cases (Fin.ext heq) (fun v ↦ congrFun htail v) u
      have hlt' := @encodeFinPi_lt_of_le_of_ne k (fun u ↦ d u.succ)
        (fun u ↦ f u.succ) (fun u ↦ g u.succ) (fun u ↦ hle u.succ) hne'
      rw [heq]
      exact Nat.add_lt_add_left hlt' _

/-- Lexicographic enumeration of all tuples `f : (u : Fin k) → Fin (d u)`, matching nested
`for`-loops from outermost coordinate `0` to innermost coordinate `k - 1`. -/
@[expose] def lexFinPi : {k : ℕ} → (d : Fin k → ℕ) → List ((u : Fin k) → Fin (d u))
  | 0, _ => [fun u ↦ Fin.elim0 u]
  | k + 1, d =>
    (List.finRange (d 0)).flatMap fun a ↦
      (@lexFinPi k (fun u ↦ d u.succ)).map fun f ↦ Fin.cons a f

private theorem flatMap_range_mul_add (m P : ℕ) :
    (List.range m).flatMap (fun a ↦ (List.range P).map fun r ↦ a * P + r) =
      List.range (m * P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul,
      List.range_add]

/-- Mapping `encodeFinPi` over `lexFinPi d` produces `List.range (finProd d)`. -/
theorem map_encodeFinPi_lexFinPi : ∀ {k : ℕ} (d : Fin k → ℕ),
    (lexFinPi d).map (fun f ↦ (encodeFinPi f).val) = List.range (finProd d)
  | 0, _ => rfl
  | k + 1, d => by
    set P := finProd (fun u : Fin k ↦ d u.succ)
    have ih := @map_encodeFinPi_lexFinPi k (fun u ↦ d u.succ)
    rw [lexFinPi, List.map_flatMap]
    dsimp only [finProd]
    have hinner : ∀ a : Fin (d 0),
        ((@lexFinPi k (fun u ↦ d u.succ)).map (fun f ↦ Fin.cons a f)).map
          (fun f ↦ (encodeFinPi f).val) = (List.range P).map (fun r ↦ a.val * P + r) := by
      intro a
      rw [List.map_map]
      have hcomp : ((fun f ↦ (encodeFinPi f).val) ∘ fun f ↦ Fin.cons a f) =
          (fun r ↦ a.val * P + r) ∘ fun f ↦ (@encodeFinPi k (fun u ↦ d u.succ) f).val := by
        funext f
        rfl
      rw [hcomp, ← List.map_map, ih]
    simp_rw [hinner]
    have hfinRange : (List.finRange (d 0)).flatMap
        (fun a ↦ (List.range P).map fun r ↦ a.val * P + r) =
        ((List.finRange (d 0)).map Fin.val).flatMap
          (fun a ↦ (List.range P).map fun r ↦ a * P + r) := by
      rw [List.flatMap_map]
    have hvalRange : (List.finRange (d 0)).map Fin.val = List.range (d 0) :=
      List.ext_getElem (by simp) (by simp)
    rw [hfinRange, hvalRange, flatMap_range_mul_add]

/-- The number of tuples in `lexFinPi d` equals `finProd d`. -/
theorem length_lexFinPi {k : ℕ} (d : Fin k → ℕ) :
    (lexFinPi d).length = finProd d := by
  have h := congrArg List.length (map_encodeFinPi_lexFinPi d)
  simpa using h

end MixedRadixAndLex

section TableAndLoop

variable {α : Type*} {s t : ℕ}

private theorem vector_get_set_self {β : Type*} {n : ℕ} (v : Vector β n) (i : Fin n) (x : β) :
    (v.set i.val x)[i] = x := by
  simp

private theorem vector_get_set_ne {β : Type*} {n : ℕ} (v : Vector β n) {i j : Fin n} (x : β)
    (h : i ≠ j) : (v.set i.val x)[j] = v[j] := by
  have hval : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
  have := Vector.getElem_set_ne (xs := v) (i := i.val) (j := j.val) (x := x) i.isLt j.isLt hval
  simpa using this

/-- Total number of cells `(m₁ + 1) * ... * (mₛ + 1) * (n₁ + 1) * ... * (nₜ + 1)` in the
dynamic-programming array `W` of Algorithm A. -/
@[expose] def tableSize (X : Fin s → List α) (Y : Fin t → List α) : ℕ :=
  finProd (fun u : Fin s ↦ (X u).length + 1) * finProd (fun v : Fin t ↦ (Y v).length + 1)

/-- `tableSize X Y` equals `(∏ u, (mᵤ + 1)) * (∏ v, (nᵥ + 1))`. -/
theorem tableSize_eq_prod (X : Fin s → List α) (Y : Fin t → List α) :
    tableSize X Y = (∏ u : Fin s, ((X u).length + 1)) * (∏ v : Fin t, ((Y v).length + 1)) := by
  rw [tableSize, finProd_eq_prod, finProd_eq_prod]

/-- Total number of interior cells `m₁ * ... * mₛ * n₁ * ... * nₜ` visited by the nested loops of
Algorithm A. -/
@[expose] def posSize (X : Fin s → List α) (Y : Fin t → List α) : ℕ :=
  finProd (fun u : Fin s ↦ (X u).length) * finProd (fun v : Fin t ↦ (Y v).length)

/-- `posSize X Y` equals `(∏ u, mᵤ) * (∏ v, nᵥ)`. -/
theorem posSize_eq_prod (X : Fin s → List α) (Y : Fin t → List α) :
    posSize X Y = (∏ u : Fin s, (X u).length) * (∏ v : Fin t, (Y v).length) := by
  rw [posSize, finProd_eq_prod, finProd_eq_prod]

/-- Embed an interior loop index `p : PosIdx X Y` into `TableIdx X Y` by shifting every
coordinate up by `1` (mapping 0-based `p` to 1-based `(p.1 u + 1, p.2 v + 1)`). -/
@[expose] def succIdx {X : Fin s → List α} {Y : Fin t → List α}
    (p : PosIdx X Y) : TableIdx X Y :=
  (fun u ↦ (p.1 u).succ, fun v ↦ (p.2 v).succ)

/-- Mixed-radix flat index for a table cell `idx : TableIdx X Y`. -/
@[expose] def encodeTableIdx {X : Fin s → List α} {Y : Fin t → List α}
    (idx : TableIdx X Y) : Fin (tableSize X Y) :=
  let a := encodeFinPi idx.1
  let b := encodeFinPi idx.2
  ⟨a.val * finProd (fun v : Fin t ↦ (Y v).length + 1) + b.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.isLt))⟩

/-- Mixed-radix flat index for an interior loop index `p : PosIdx X Y`. -/
@[expose] def encodePosIdx {X : Fin s → List α} {Y : Fin t → List α}
    (p : PosIdx X Y) : Fin (posSize X Y) :=
  let a := encodeFinPi p.1
  let b := encodeFinPi p.2
  ⟨a.val * finProd (fun v : Fin t ↦ (Y v).length) + b.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _) (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt a.isLt))⟩

/-- `encodeTableIdx` is injective. -/
theorem encodeTableIdx_injective {X : Fin s → List α} {Y : Fin t → List α} :
    Function.Injective (@encodeTableIdx α s t X Y) := by
  intro idx₁ idx₂ h
  obtain ⟨h1, h2⟩ := encodePair_injective (congrArg Fin.val h)
  exact Prod.ext (encodeFinPi_injective h1) (encodeFinPi_injective h2)

/-- `encodePosIdx` is injective. -/
theorem encodePosIdx_injective {X : Fin s → List α} {Y : Fin t → List α} :
    Function.Injective (@encodePosIdx α s t X Y) := by
  intro p₁ p₂ h
  obtain ⟨h1, h2⟩ := encodePair_injective (congrArg Fin.val h)
  exact Prod.ext (encodeFinPi_injective h1) (encodeFinPi_injective h2)

/-- If `r, p : PosIdx X Y` satisfy `r ≤ p` coordinatewise and `r ≠ p`, then
`(encodePosIdx r).val < (encodePosIdx p).val`. -/
theorem encodePosIdx_lt_of_le_of_ne {X : Fin s → List α} {Y : Fin t → List α}
    {r p : PosIdx X Y}
    (h1 : ∀ u : Fin s, (r.1 u).val ≤ (p.1 u).val)
    (h2 : ∀ v : Fin t, (r.2 v).val ≤ (p.2 v).val)
    (hne : r ≠ p) :
    (encodePosIdx r).val < (encodePosIdx p).val := by
  change (encodeFinPi r.1).val * finProd (fun v : Fin t ↦ (Y v).length) + (encodeFinPi r.2).val <
    (encodeFinPi p.1).val * finProd (fun v : Fin t ↦ (Y v).length) + (encodeFinPi p.2).val
  by_cases h1eq : r.1 = p.1
  · have h2ne : r.2 ≠ p.2 := fun h2eq ↦ hne (Prod.ext h1eq h2eq)
    rw [h1eq]
    exact Nat.add_lt_add_left (encodeFinPi_lt_of_le_of_ne h2 h2ne) _
  · exact pair_lt_of_lt (encodeFinPi_lt_of_le_of_ne h1 h1eq) (encodeFinPi r.2).isLt

/-- Exact nested-`for`-loop enumeration of `PosIdx X Y`, iterating `θ₁ = 1..m₁`, ..., `θₛ = 1..mₛ`,
`τ₁ = 1..n₁`, ..., `τₜ = 1..nₜ` in lexicographic order (`main.tex`:441–448). -/
@[expose] def lexPosIdx (X : Fin s → List α) (Y : Fin t → List α) : List (PosIdx X Y) :=
  (lexFinPi fun u : Fin s ↦ (X u).length).flatMap fun i ↦
    (lexFinPi fun v : Fin t ↦ (Y v).length).map fun j ↦ (i, j)

/-- Mapping `encodePosIdx` over `lexPosIdx X Y` produces `List.range (posSize X Y)`. -/
theorem map_encodePosIdx_lexPosIdx (X : Fin s → List α) (Y : Fin t → List α) :
    (lexPosIdx X Y).map (fun p ↦ (encodePosIdx p).val) = List.range (posSize X Y) := by
  set Q := finProd (fun v : Fin t ↦ (Y v).length)
  rw [lexPosIdx, List.map_flatMap]
  have hinner : ∀ i : (u : Fin s) → Fin (X u).length,
      ((lexFinPi fun v : Fin t ↦ (Y v).length).map fun j ↦ (i, j)).map
        (fun p ↦ (encodePosIdx p).val) =
        (List.range Q).map fun r ↦ (encodeFinPi i).val * Q + r := by
    intro i
    rw [List.map_map]
    have hcomp : ((fun p : PosIdx X Y ↦ (encodePosIdx p).val) ∘ fun j ↦ (i, j)) =
        (fun r ↦ (encodeFinPi i).val * Q + r) ∘ fun j ↦ (encodeFinPi j).val := by
      funext j
      rfl
    rw [hcomp, ← List.map_map, map_encodeFinPi_lexFinPi]
  simp_rw [hinner]
  have hflat : (lexFinPi fun u : Fin s ↦ (X u).length).flatMap
      (fun i ↦ (List.range Q).map fun r ↦ (encodeFinPi i).val * Q + r) =
      ((lexFinPi fun u : Fin s ↦ (X u).length).map fun i ↦ (encodeFinPi i).val).flatMap
        (fun a ↦ (List.range Q).map fun r ↦ a * Q + r) := by
    rw [List.flatMap_map]
  rw [hflat, map_encodeFinPi_lexFinPi, flatMap_range_mul_add]
  rfl

/-- The loop enumeration `lexPosIdx X Y` has length
`posSize X Y = m₁ * ... * mₛ * n₁ * ... * nₜ`. -/
theorem length_lexPosIdx (X : Fin s → List α) (Y : Fin t → List α) :
    (lexPosIdx X Y).length = posSize X Y := by
  have h := congrArg List.length (map_encodePosIdx_lexPosIdx X Y)
  simpa using h

/-- At position `k < posSize X Y` in `lexPosIdx X Y`, the element `p` satisfies
`(encodePosIdx p).val = k`. -/
theorem encodePosIdx_getElem_lexPosIdx (X : Fin s → List α) (Y : Fin t → List α)
    {k : ℕ} (hk : k < (lexPosIdx X Y).length) :
    (encodePosIdx ((lexPosIdx X Y)[k])).val = k := by
  have hmap := congrArg (fun l ↦ l[k]?) (map_encodePosIdx_lexPosIdx X Y)
  have hk' : k < posSize X Y := by rwa [length_lexPosIdx] at hk
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range hk',
    Option.map_some, Option.some.injEq] at hmap
  exact hmap

/-- A table cell `idx : TableIdx X Y` lies on the boundary if at least one coordinate is `0`. -/
def IsOnBoundary {X : Fin s → List α} {Y : Fin t → List α} (idx : TableIdx X Y) : Prop :=
  (∃ u : Fin s, (idx.1 u).val = 0) ∨ (∃ v : Fin t, (idx.2 v).val = 0)

/-- Computable Boolean test for `IsOnBoundary`. -/
@[expose] def isOnBoundaryBool {X : Fin s → List α} {Y : Fin t → List α}
    (idx : TableIdx X Y) : Bool :=
  (List.finRange s).any (fun u ↦ (idx.1 u).val == 0) ||
  (List.finRange t).any (fun v ↦ (idx.2 v).val == 0)

/-- `isOnBoundaryBool idx = true` if and only if `IsOnBoundary idx`. -/
theorem isOnBoundaryBool_eq_true_iff {X : Fin s → List α} {Y : Fin t → List α}
    (idx : TableIdx X Y) :
    isOnBoundaryBool idx = true ↔ IsOnBoundary idx := by
  simp [isOnBoundaryBool, IsOnBoundary]

/-- A table cell `idx : TableIdx X Y` lies on one of the `s + t` coordinate axes initialized by
literal Step 1 of Algorithm A (`main.tex`:415–436): at most one coordinate is nonzero. -/
def IsOnCoordAxis {X : Fin s → List α} {Y : Fin t → List α} (idx : TableIdx X Y) : Prop :=
  (∃ u₀ : Fin s, (∀ u : Fin s, u ≠ u₀ → (idx.1 u).val = 0) ∧ (∀ v : Fin t, (idx.2 v).val = 0)) ∨
  (∃ v₀ : Fin t, (∀ u : Fin s, (idx.1 u).val = 0) ∧ (∀ v : Fin t, v ≠ v₀ → (idx.2 v).val = 0))

/-- Computable Boolean test for `IsOnCoordAxis`. -/
@[expose] def isOnCoordAxisBool {X : Fin s → List α} {Y : Fin t → List α}
    (idx : TableIdx X Y) : Bool :=
  (List.finRange s).any (fun u₀ ↦
    (List.finRange s).all (fun u ↦ decide (u = u₀) || ((idx.1 u).val == 0)) &&
    (List.finRange t).all (fun v ↦ (idx.2 v).val == 0)) ||
  (List.finRange t).any (fun v₀ ↦
    (List.finRange s).all (fun u ↦ (idx.1 u).val == 0) &&
    (List.finRange t).all (fun v ↦ decide (v = v₀) || ((idx.2 v).val == 0)))

/-- `isOnCoordAxisBool idx = true` if and only if `IsOnCoordAxis idx`. -/
theorem isOnCoordAxisBool_eq_true_iff {X : Fin s → List α} {Y : Fin t → List α}
    (idx : TableIdx X Y) :
    isOnCoordAxisBool idx = true ↔ IsOnCoordAxis idx := by
  simp only [isOnCoordAxisBool, IsOnCoordAxis, Bool.or_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, List.all_eq_true, forall_const,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (⟨u₀, hu, hv⟩ | ⟨v₀, hu, hv⟩)
    · exact Or.inl ⟨u₀, fun u hne ↦ (hu u).resolve_left hne, hv⟩
    · exact Or.inr ⟨v₀, hu, fun v hne ↦ (hv v).resolve_left hne⟩
  · rintro (⟨u₀, hu, hv⟩ | ⟨v₀, hu, hv⟩)
    · refine Or.inl ⟨u₀, fun u ↦ ?_, hv⟩
      by_cases h : u = u₀
      · exact Or.inl h
      · exact Or.inr (hu u h)
    · refine Or.inr ⟨v₀, hu, fun v ↦ ?_⟩
      by_cases h : v = v₀
      · exact Or.inl h
      · exact Or.inr (hv v h)

/-- In the two-string case `s = 1, t = 1` (the original setting of Li, Deka, and Deka), the
coordinate axes coincide with the full boundary. -/
theorem isOnCoordAxis_iff_isOnBoundary_one_one (X : Fin 1 → List α) (Y : Fin 1 → List α)
    (idx : TableIdx X Y) :
    IsOnCoordAxis idx ↔ IsOnBoundary idx := by
  constructor
  · rintro (⟨_, _, hv⟩ | ⟨_, hu, _⟩)
    · exact Or.inr ⟨0, hv 0⟩
    · exact Or.inl ⟨0, hu 0⟩
  · rintro (⟨u, hu⟩ | ⟨v, hv⟩)
    · refine Or.inr ⟨0, fun u' ↦ ?_, fun v' hv' ↦ (hv' (Subsingleton.elim v' 0)).elim⟩
      have heq : u' = u := Subsingleton.elim u' u
      rwa [heq]
    · refine Or.inl ⟨0, fun u' hu' ↦ (hu' (Subsingleton.elim u' 0)).elim, fun v' ↦ ?_⟩
      have heq : v' = v := Subsingleton.elim v' v
      rwa [heq]

/-- Every non-boundary cell `idx : TableIdx X Y` equals `succIdx p` for a unique
`p : PosIdx X Y`. -/
theorem exists_succIdx_of_not_isOnBoundary {X : Fin s → List α} {Y : Fin t → List α}
    {idx : TableIdx X Y} (hnb : ¬ IsOnBoundary idx) :
    ∃ p : PosIdx X Y, succIdx p = idx := by
  have hi : ∀ u : Fin s, 0 < (idx.1 u).val := fun u ↦
    Nat.pos_of_ne_zero fun h0 ↦ hnb (Or.inl ⟨u, h0⟩)
  have hj : ∀ v : Fin t, 0 < (idx.2 v).val := fun v ↦
    Nat.pos_of_ne_zero fun h0 ↦ hnb (Or.inr ⟨v, h0⟩)
  refine ⟨(fun u ↦ ⟨(idx.1 u).val - 1, by have := (idx.1 u).isLt; have := hi u; omega⟩,
    fun v ↦ ⟨(idx.2 v).val - 1, by have := (idx.2 v).isLt; have := hj v; omega⟩), ?_⟩
  apply Prod.ext
  · funext u
    apply Fin.ext
    have := hi u
    simp [succIdx]
    omega
  · funext v
    apply Fin.ext
    have := hj v
    simp [succIdx]
    omega

private theorem mem_lexFinPi {k : ℕ} {d : Fin k → ℕ} (f : (u : Fin k) → Fin (d u)) :
    f ∈ lexFinPi d := by
  have hlt : (encodeFinPi f).val < (lexFinPi d).length := by
    rw [length_lexFinPi]
    exact (encodeFinPi f).isLt
  have hmap := congrArg (fun l ↦ l[(encodeFinPi f).val]?) (map_encodeFinPi_lexFinPi d)
  have hlt' : (encodeFinPi f).val < finProd d := (encodeFinPi f).isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem?_range hlt',
    Option.map_some, Option.some.injEq] at hmap
  have heq : (lexFinPi d)[(encodeFinPi f).val] = f :=
    encodeFinPi_injective (Fin.ext hmap)
  rw [← heq]
  exact List.getElem_mem hlt

private theorem foldl_init_get {X : Fin s → List α} {Y : Fin t → List α} {β : Type*}
    (L : List (TableIdx X Y)) (initBool : TableIdx X Y → Bool)
    (v0 : β) (tab : Vector β (tableSize X Y)) (idx : TableIdx X Y)
    (hmem : idx ∈ L) (hpred : initBool idx = true) :
    (L.foldl (fun tab' idx' ↦
      if initBool idx' then tab'.set (encodeTableIdx idx').val v0 else tab')
      tab)[encodeTableIdx idx] = v0 := by
  induction L generalizing tab with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hpres : ∀ (M : List (TableIdx X Y)) (t' : Vector β (tableSize X Y)),
          t'[encodeTableIdx idx] = v0 →
          (M.foldl (fun tab' idx' ↦
            if initBool idx' then tab'.set (encodeTableIdx idx').val v0 else tab')
            t')[encodeTableIdx idx] = v0 := by
        intro M
        induction M with
        | nil => intro t' ht'; exact ht'
        | cons b M' ihM =>
          intro t' ht'
          simp only [List.foldl_cons]
          apply ihM
          by_cases hb : initBool b = true
          · simp only [hb, ↓reduceIte]
            by_cases hba : encodeTableIdx b = encodeTableIdx idx
            · have hbidx : b = idx := encodeTableIdx_injective hba
              subst hbidx
              exact vector_get_set_self _ _ _
            · rw [vector_get_set_ne _ _ hba, ht']
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact ht'
      apply hpres
      simp only [hpred, ↓reduceIte, vector_get_set_self]
    · exact ih _ htl

private theorem pred_diag_lt {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    {p r : PosIdx X Y}
    (hr : succIdx r = (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).castSucc)) :
    (encodePosIdx r).val < (encodePosIdx p).val := by
  apply encodePosIdx_lt_of_le_of_ne
  · intro u
    have hu := congrArg Fin.val (congrFun (congrArg Prod.fst hr) u)
    simp only [succIdx, Fin.val_succ, Fin.val_castSucc] at hu
    omega
  · intro v
    have hv := congrArg Fin.val (congrFun (congrArg Prod.snd hr) v)
    simp only [succIdx, Fin.val_succ, Fin.val_castSucc] at hv
    omega
  · intro heq
    subst heq
    have hv0 := congrArg Fin.val (congrFun (congrArg Prod.snd hr) ⟨0, ht⟩)
    simp only [succIdx, Fin.val_succ, Fin.val_castSucc] at hv0
    omega

private theorem pred_left_lt {X : Fin s → List α} {Y : Fin t → List α}
    {p r : PosIdx X Y} {u₀ : Fin s}
    {i' : (u : Fin s) → Fin ((X u).length + 1)}
    (hi'_le : ∀ u : Fin s, (i' u).val ≤ (p.1 u).val + 1)
    (hi'_strict : (i' u₀).val = (p.1 u₀).val)
    (hr : succIdx r = (i', fun v ↦ (p.2 v).succ)) :
    (encodePosIdx r).val < (encodePosIdx p).val := by
  apply encodePosIdx_lt_of_le_of_ne
  · intro u
    have hu := congrArg Fin.val (congrFun (congrArg Prod.fst hr) u)
    have hle := hi'_le u
    simp only [succIdx, Fin.val_succ] at hu
    omega
  · intro v
    have hv := congrArg Fin.val (congrFun (congrArg Prod.snd hr) v)
    simp only [succIdx, Fin.val_succ] at hv
    omega
  · intro heq
    subst heq
    have hu0 := congrArg Fin.val (congrFun (congrArg Prod.fst hr) u₀)
    simp only [succIdx, Fin.val_succ] at hu0
    omega

private theorem suffixLcss_length_zero_of_boundary {X : Fin s → List α} {Y : Fin t → List α}
    (ht : 0 < t) {idx : TableIdx X Y} (hb : IsOnBoundary idx) :
    (suffixLcss X Y ht (fun u ↦ (idx.1 u).val) (fun v ↦ (idx.2 v).val)).length = 0 := by
  rcases hb with ⟨u, hu⟩ | ⟨v, hv⟩
  · rw [suffixLcss_eq_nil_of_zero_left (i := fun u' ↦ (idx.1 u').val) ht (u := u) hu,
      List.length_nil]
  · rw [suffixLcss_eq_nil_of_zero_right (j := fun v' ↦ (idx.2 v').val) ht (v := v) hv,
      List.length_nil]

end TableAndLoop

section AlgorithmA

variable {α : Type*} [DecidableEq α] {s t : ℕ}

/-- Runtime state of Algorithm A (`main.tex`:414–471): the flat dynamic-programming array `W`
of size `(m₁ + 1) * ... * (mₛ + 1) * (n₁ + 1) * ... * (nₜ + 1)` together with the running
best length `maxLength` and endpoint `lastIndexOnY1` on `Y₁`. -/
@[ext]
structure AlgAState (X : Fin s → List α) (Y : Fin t → List α) where
  /-- Dynamic-programming table `W` stored as a flat vector of size `tableSize X Y`. -/
  table : Vector ℕ (tableSize X Y)
  /-- Best length `maxLength` found so far. -/
  maxLength : ℕ
  /-- Ending 1-based prefix index `lastIndexOnY1` on `Y₁` achieving `maxLength`. -/
  lastIndexOnY1 : ℕ

/-- Initial state of Algorithm A with repaired full-boundary initialization (initializing all
entries of `W` to `0`, `maxLength = 0`, and `lastIndexOnY1 = n₁`). -/
@[expose] def algAInit (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    AlgAState X Y :=
  { table := Vector.replicate (tableSize X Y) 0
    maxLength := 0
    lastIndexOnY1 := (Y ⟨0, ht⟩).length }

/-- Compute the predecessor table index for the mismatch branch (Claims 3, 4, 4') when
`σ = y[1, j₁] = ... = y[t, jₜ]`: decrement every coordinate `u` where `x[u, iᵤ] ≠ σ` and keep
every coordinate `u` where `x[u, iᵤ] = σ`. -/
@[expose] def mismatchPredIdx (X : Fin s → List α) (Y : Fin t → List α)
    (p : PosIdx X Y) (σ : α) : TableIdx X Y :=
  (fun u ↦ if (X u)[p.1 u] = σ then (p.1 u).succ else (p.1 u).castSucc,
    fun v ↦ (p.2 v).succ)

/-- Compute the new DP cell value `W(p₁ + 1, ..., pₛ + 1; q₁ + 1, ..., qₜ + 1)` from the current
table `tab` according to Claims 1–4' (`main.tex`:449–465). -/
@[expose] def algACellVal (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (tab : Vector ℕ (tableSize X Y)) (p : PosIdx X Y) : ℕ :=
  let σ := (Y ⟨0, ht⟩)[p.2 ⟨0, ht⟩]
  if (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) then
    if (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] = σ)) then
      tab[encodeTableIdx (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).castSucc)] + 1
    else if (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] ≠ σ)) then
      tab[encodeTableIdx (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).succ)]
    else
      tab[encodeTableIdx (mismatchPredIdx X Y p σ)]
  else
    0

/-- Single inner-loop body of Algorithm A at cell `p : PosIdx X Y` (`main.tex`:449–468). -/
@[expose] def algAStep (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (st : AlgAState X Y) (p : PosIdx X Y) : AlgAState X Y :=
  let val := algACellVal X Y ht st.table p
  let table' := st.table.set (encodeTableIdx (succIdx p)).val val
  if val > st.maxLength then
    { table := table'
      maxLength := val
      lastIndexOnY1 := (p.2 ⟨0, ht⟩).val + 1 }
  else
    { table := table'
      maxLength := st.maxLength
      lastIndexOnY1 := st.lastIndexOnY1 }

/-- Final state of Algorithm A after running all nested loops (`main.tex`:415–468). -/
@[expose] def algARun (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) : AlgAState X Y :=
  (lexPosIdx X Y).foldl (algAStep X Y ht) (algAInit X Y ht)

/-- **Algorithm A** (`main.tex`:414–471): returns the substring of `Y₁` between
`lastIndexOnY1 - maxLength` and `lastIndexOnY1`. -/
@[expose] def algA (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) : List α :=
  let st := algARun X Y ht
  (Y ⟨0, ht⟩).extract (st.lastIndexOnY1 - st.maxLength) st.lastIndexOnY1

/-- Step 4 characterization of `algA`: it extracts the slice of `Y₁` determined by the final
`lastIndexOnY1` and `maxLength` fields of `algARun`. -/
theorem algA_eq_extract (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    algA X Y ht =
      (Y ⟨0, ht⟩).extract ((algARun X Y ht).lastIndexOnY1 - (algARun X Y ht).maxLength)
        (algARun X Y ht).lastIndexOnY1 :=
  rfl

/-- Loop invariant for Algorithm A after processing the first `k` cells of `lexPosIdx X Y`. -/
private structure AlgAInv (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (st : AlgAState X Y) (k : ℕ) : Prop where
  boundary_zero : ∀ idx : TableIdx X Y, IsOnBoundary idx →
    st.table[encodeTableIdx idx] = 0
  interior_eq : ∀ r : PosIdx X Y, (encodePosIdx r).val < k →
    st.table[encodeTableIdx (succIdx r)] =
      (suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)).length
  max_ge : ∀ r : PosIdx X Y, (encodePosIdx r).val < k →
    (suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)).length ≤ st.maxLength
  max_witness : st.maxLength = 0 ∨
    ∃ r : PosIdx X Y, (encodePosIdx r).val < k ∧
      st.lastIndexOnY1 = (r.2 ⟨0, ht⟩).val + 1 ∧
      st.maxLength =
        (suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)).length

omit [DecidableEq α] in
private theorem table_get_eq_suffixLcss_of_inv {X : Fin s → List α} {Y : Fin t → List α}
    {ht : 0 < t} {st : AlgAState X Y} {k : ℕ} (hinv : AlgAInv X Y ht st k)
    {idx : TableIdx X Y}
    (hlt : ∀ r : PosIdx X Y, succIdx r = idx → (encodePosIdx r).val < k) :
    st.table[encodeTableIdx idx] =
      (suffixLcss X Y ht (fun u ↦ (idx.1 u).val) (fun v ↦ (idx.2 v).val)).length := by
  by_cases hb : IsOnBoundary idx
  · rw [hinv.boundary_zero idx hb, suffixLcss_length_zero_of_boundary ht hb]
  · obtain ⟨r, hr⟩ := exists_succIdx_of_not_isOnBoundary hb
    have hcode := hlt r hr
    rw [← hr]
    exact hinv.interior_eq r hcode

private theorem algACellVal_eq_suffixLcss {X : Fin s → List α} {Y : Fin t → List α} {ht : 0 < t}
    {st : AlgAState X Y} {p : PosIdx X Y} (hinv : AlgAInv X Y ht st (encodePosIdx p).val) :
    algACellVal X Y ht st.table p =
      (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length := by
  unfold algACellVal
  dsimp only
  set σ := (Y ⟨0, ht⟩)[p.2 ⟨0, ht⟩]
  by_cases hy : ∀ v : Fin t, (Y v)[p.2 v] = σ
  · have hyb : (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) = true := by
      simp [hy]
    rw [hyb]
    simp only [↓reduceIte]
    by_cases hxall : ∀ u : Fin s, (X u)[p.1 u] = σ
    · have hxb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] = σ)) = true := by
        simp [hxall]
      rw [hxb]
      simp only [↓reduceIte]
      have hprev := table_get_eq_suffixLcss_of_inv hinv
        (idx := (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).castSucc)) fun _ hr ↦
          pred_diag_lt ht hr
      rw [hprev]
      simpa [Fin.val_castSucc] using (claim2 X Y ht p.1 p.2 σ hy hxall).symm
    · have hxb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] = σ)) = false := by
        simpa [Bool.eq_false_iff, List.all_eq_true] using hxall
      rw [hxb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : ∃ u : Fin s, (X u)[p.1 u] ≠ σ := by
        push Not at hxall
        exact hxall
      rcases hne with ⟨u₀, hu₀⟩
      by_cases hxnone : ∀ u : Fin s, (X u)[p.1 u] ≠ σ
      · have hxnb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] ≠ σ)) = true :=
          List.all_eq_true.mpr fun u _ ↦ decide_eq_true (hxnone u)
        rw [hxnb]
        simp only [↓reduceIte]
        have hprev := table_get_eq_suffixLcss_of_inv hinv
          (idx := (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).succ)) fun _ hr ↦
            pred_left_lt (u₀ := u₀) (fun u ↦ by simp) (by simp) hr
        rw [hprev]
        simpa [Fin.val_castSucc, Fin.val_succ] using (claim3 X Y ht p.1 p.2 σ hy hxnone).symm
      · have hxnb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] ≠ σ)) = false := by
          simpa [Bool.eq_false_iff, List.all_eq_true] using hxnone
        rw [hxnb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hprev := table_get_eq_suffixLcss_of_inv hinv
          (idx := mismatchPredIdx X Y p σ) fun _ hr ↦
            pred_left_lt (u₀ := u₀)
              (fun u ↦ by split_ifs <;> simp)
              (by
                split_ifs with h
                · exact (hu₀ h).elim
                · rfl) hr
        rw [hprev]
        have hmis := suffixLcss_eq_of_mismatch X Y ht p.1 p.2 σ hy
          (fun u ↦ ((mismatchPredIdx X Y p σ).1 u).val) fun u ↦ by
            dsimp only [mismatchPredIdx]
            split_ifs with hxu
            · exact Or.inl (Fin.val_succ _)
            · exact Or.inr ⟨Fin.val_castSucc _, hxu⟩
        simpa [mismatchPredIdx, Fin.val_succ] using (congrArg List.length hmis).symm
  · have hyb : (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) = false := by
      simpa [Bool.eq_false_iff, List.all_eq_true] using hy
    rw [hyb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hneq : ∃ v₁ v₂ : Fin t, (Y v₁)[p.2 v₁] ≠ (Y v₂)[p.2 v₂] := by
      push Not at hy
      rcases hy with ⟨v, hv⟩
      exact ⟨v, ⟨0, ht⟩, hv⟩
    exact (claim1_length X Y ht p.1 p.2 hneq).symm

private theorem algAStep_table_eq {X : Fin s → List α} {Y : Fin t → List α} (ht : 0 < t)
    (st : AlgAState X Y) (p : PosIdx X Y) :
    (algAStep X Y ht st p).table =
      st.table.set (encodeTableIdx (succIdx p)).val (algACellVal X Y ht st.table p) := by
  unfold algAStep
  dsimp only
  split_ifs <;> rfl

private theorem algAInv_step {X : Fin s → List α} {Y : Fin t → List α} {ht : 0 < t}
    {st : AlgAState X Y} {p : PosIdx X Y} {k : ℕ}
    (hinv : AlgAInv X Y ht st k) (hpk : (encodePosIdx p).val = k) :
    AlgAInv X Y ht (algAStep X Y ht st p) (k + 1) := by
  have hval : algACellVal X Y ht st.table p =
      (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length :=
    algACellVal_eq_suffixLcss (hpk.symm ▸ hinv)
  set Zp := (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length
  have htab := algAStep_table_eq ht st p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx hb
    have hne : encodeTableIdx (succIdx p) ≠ encodeTableIdx idx := by
      intro heq
      have hidx := encodeTableIdx_injective heq
      rw [← hidx] at hb
      rcases hb with ⟨u, hu⟩ | ⟨v, hv⟩
      · simp [succIdx] at hu
      · simp [succIdx] at hv
    rw [htab, vector_get_set_ne _ _ hne]
    exact hinv.boundary_zero idx hb
  · intro r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · have hne : encodeTableIdx (succIdx p) ≠ encodeTableIdx (succIdx r) := by
        intro heq'
        have hs := encodeTableIdx_injective heq'
        have hpr : p = r := by
          apply Prod.ext
          · funext u
            exact Fin.succ_injective _ (congrFun (congrArg Prod.fst hs) u)
          · funext v
            exact Fin.succ_injective _ (congrFun (congrArg Prod.snd hs) v)
        rw [← hpr, hpk] at hlt
        exact Nat.lt_irrefl k hlt
      rw [htab, vector_get_set_ne _ _ hne]
      exact hinv.interior_eq r hlt
    · have hrp : r = p := encodePosIdx_injective (Fin.ext (heq.trans hpk.symm))
      subst hrp
      rw [htab, vector_get_set_self, hval]
  · intro r hr
    have hmax : (algAStep X Y ht st p).maxLength = max st.maxLength Zp := by
      unfold algAStep
      dsimp only
      rw [hval]
      split_ifs <;> dsimp only <;> omega
    rw [hmax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact (hinv.max_ge r hlt).trans (le_max_left _ _)
    · have hrp : r = p := encodePosIdx_injective (Fin.ext (heq.trans hpk.symm))
      subst hrp
      exact le_max_right _ _
  · by_cases hgt : Zp > st.maxLength
    · right
      refine ⟨p, by omega, ?_, ?_⟩
      · unfold algAStep
        dsimp only
        rw [hval]
        simp only [hgt, ↓reduceIte]
      · unfold algAStep
        dsimp only
        rw [hval]
        simp only [hgt, ↓reduceIte]
        rfl
    · have hm : (algAStep X Y ht st p).maxLength = st.maxLength := by
        unfold algAStep
        dsimp only
        rw [hval]
        simp only [hgt, ↓reduceIte]
      have hl : (algAStep X Y ht st p).lastIndexOnY1 = st.lastIndexOnY1 := by
        unfold algAStep
        dsimp only
        rw [hval]
        simp only [hgt, ↓reduceIte]
      rcases hinv.max_witness with h0 | ⟨r, hrk, hrl, hrm⟩
      · left; exact hm.trans h0
      · right; exact ⟨r, Nat.lt_succ_of_lt hrk, hl.trans hrl, hm.trans hrm⟩

private theorem algAInv_take (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    ∀ k : ℕ, k ≤ (lexPosIdx X Y).length →
      AlgAInv X Y ht (((lexPosIdx X Y).take k).foldl (algAStep X Y ht) (algAInit X Y ht)) k
  | 0, _ => by
    refine ⟨fun idx _ ↦ by simp [algAInit], fun _ hr ↦ (Nat.not_lt_zero _ hr).elim,
      fun _ hr ↦ (Nat.not_lt_zero _ hr).elim, Or.inl rfl⟩
  | k + 1, hk => by
    have hklt : k < (lexPosIdx X Y).length := Nat.lt_of_succ_le hk
    rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    exact algAInv_step (algAInv_take X Y ht k (Nat.le_of_lt hklt))
      (encodePosIdx_getElem_lexPosIdx X Y hklt)

private theorem algAInv_run (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    AlgAInv X Y ht (algARun X Y ht) (posSize X Y) := by
  have h := algAInv_take X Y ht (lexPosIdx X Y).length le_rfl
  rw [List.take_length, length_lexPosIdx] at h
  exact h

/-- **Correctness of Algorithm A's table `W`**: after `algARun X Y ht`, every cell
`W(i₁, ..., iₛ; j₁, ..., jₜ)` equals `|Z[i₁, ..., iₛ; j₁, ..., jₜ]|`. -/
theorem algARun_table_eq (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (idx : TableIdx X Y) :
    (algARun X Y ht).table[encodeTableIdx idx] =
      (suffixLcss X Y ht (fun u ↦ (idx.1 u).val) (fun v ↦ (idx.2 v).val)).length :=
  table_get_eq_suffixLcss_of_inv (algAInv_run X Y ht) fun r _ ↦ (encodePosIdx r).isLt

/-- After `algARun X Y ht`, `maxLength` equals `lcssLength X Y ht`. -/
theorem algARun_maxLength_eq (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    (algARun X Y ht).maxLength = lcssLength X Y ht := by
  have hinv := algAInv_run X Y ht
  rw [lcssLength_eq_sup_posIdx X Y ht]
  apply le_antisymm
  · rcases hinv.max_witness with h0 | ⟨r, _, _, hrm⟩
    · simp [h0]
    · rw [hrm]
      exact Finset.le_sup (f := fun p : PosIdx X Y ↦
        (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length)
        (Finset.mem_univ r)
  · exact Finset.sup_le fun r _ ↦ hinv.max_ge r (encodePosIdx r).isLt

/-- **Correctness of Algorithm A** (`main.tex`:473): `algA X Y ht` returns a longest string that is
a subsequence of `X₁, ..., Xₛ` and a substring of `Y₁, ..., Yₜ`. -/
theorem algA_correct (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    IsLongestCommonSubseqSubstr X Y (algA X Y ht) := by
  have hinv := algAInv_run X Y ht
  have hmax := algARun_maxLength_eq X Y ht
  rcases hinv.max_witness with h0 | ⟨r, _, hrl, hrm⟩
  · have halg : algA X Y ht = [] := by
      unfold algA
      dsimp only
      rw [h0, Nat.sub_zero, List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
    rw [halg]
    refine ⟨isCommonSubseqSubstr_nil X Y, fun H' hH' ↦ ?_⟩
    have hle := length_le_lcssLength ht hH'
    rw [← hmax, h0] at hle
    exact hle
  · set Z := suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)
    have hj : (r.2 ⟨0, ht⟩).val + 1 ≤ (Y ⟨0, ht⟩).length := Nat.succ_le_of_lt (r.2 ⟨0, ht⟩).isLt
    have halg : algA X Y ht = Z := by
      unfold algA
      dsimp only
      rw [hrl, hrm]
      exact (suffixLcss_eq_extract (i := fun u ↦ (r.1 u).val + 1)
        (j := fun v ↦ (r.2 v).val + 1) ht ⟨0, ht⟩ hj).symm
    rw [halg]
    refine ⟨(suffixLcss_spec X Y ht _ _).admissible.isCommonSubseqSubstr, fun H' hH' ↦ ?_⟩
    have hle := length_le_lcssLength ht hH'
    rw [← hmax, hrm] at hle
    exact hle

/-- The string returned by Algorithm A has length equal to `lcssLength X Y ht`. -/
theorem algA_length_eq (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    (algA X Y ht).length = lcssLength X Y ht :=
  (algA_correct X Y ht).length_eq ht

end AlgorithmA

section Step1InitializationAnalysis

variable {α : Type*} {s t : ℕ}

/-- Build an initial `Option ℕ` table where cells satisfying `initBool` are written `some 0` and
all other cells remain uninitialized (`none`). -/
@[expose] def mkOptInitTable (X : Fin s → List α) (Y : Fin t → List α)
    (initBool : TableIdx X Y → Bool) :
    Vector (Option ℕ) (tableSize X Y) :=
  let allIdx : List (TableIdx X Y) :=
    (lexFinPi fun u : Fin s ↦ (X u).length + 1).flatMap fun i ↦
      (lexFinPi fun v : Fin t ↦ (Y v).length + 1).map fun j ↦ (i, j)
  allIdx.foldl (fun tab idx ↦
    if initBool idx then tab.set (encodeTableIdx idx).val (some 0) else tab)
    (Vector.replicate (tableSize X Y) none)

/-- Build an initial `ℕ` table with arbitrary background value `bg` where cells satisfying
`initBool` are set to `0`. -/
@[expose] def mkBgInitTable (X : Fin s → List α) (Y : Fin t → List α)
    (initBool : TableIdx X Y → Bool) (bg : ℕ) :
    Vector ℕ (tableSize X Y) :=
  let allIdx : List (TableIdx X Y) :=
    (lexFinPi fun u : Fin s ↦ (X u).length + 1).flatMap fun i ↦
      (lexFinPi fun v : Fin t ↦ (Y v).length + 1).map fun j ↦ (i, j)
  allIdx.foldl (fun tab idx ↦
    if initBool idx then tab.set (encodeTableIdx idx).val 0 else tab)
    (Vector.replicate (tableSize X Y) bg)

private theorem mkOptInitTable_boundary (X : Fin s → List α) (Y : Fin t → List α)
    (idx : TableIdx X Y) (hb : IsOnBoundary idx) :
    (mkOptInitTable X Y isOnBoundaryBool)[encodeTableIdx idx] = some 0 := by
  unfold mkOptInitTable
  apply foldl_init_get _ _ _ _ _ _ ((isOnBoundaryBool_eq_true_iff idx).mpr hb)
  exact List.mem_flatMap.mpr ⟨idx.1, mem_lexFinPi idx.1,
    List.mem_map.mpr ⟨idx.2, mem_lexFinPi idx.2, rfl⟩⟩

private theorem mkBgInitTable_boundary (X : Fin s → List α) (Y : Fin t → List α)
    (bg : ℕ) (idx : TableIdx X Y) (hb : IsOnBoundary idx) :
    (mkBgInitTable X Y isOnBoundaryBool bg)[encodeTableIdx idx] = 0 := by
  unfold mkBgInitTable
  apply foldl_init_get _ _ _ _ _ _ ((isOnBoundaryBool_eq_true_iff idx).mpr hb)
  exact List.mem_flatMap.mpr ⟨idx.1, mem_lexFinPi idx.1,
    List.mem_map.mpr ⟨idx.2, mem_lexFinPi idx.2, rfl⟩⟩

variable [DecidableEq α]

/-- Single inner-loop step of Algorithm A on an `Option ℕ` table tracking uninitialized reads
(`none`). -/
@[expose] def algAOptStep (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (tab : Vector (Option ℕ) (tableSize X Y)) (p : PosIdx X Y) :
    Vector (Option ℕ) (tableSize X Y) :=
  let σ := (Y ⟨0, ht⟩)[p.2 ⟨0, ht⟩]
  let val : Option ℕ :=
    if (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) then
      if (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] = σ)) then
        (tab[encodeTableIdx (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).castSucc)]).map (· + 1)
      else if (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] ≠ σ)) then
        tab[encodeTableIdx (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).succ)]
      else
        tab[encodeTableIdx (mismatchPredIdx X Y p σ)]
    else
      some 0
  tab.set (encodeTableIdx (succIdx p)).val val

/-- Run Algorithm A's table-filling loop on an `Option ℕ` table starting from `initBool` cells
initialized to `some 0` and all other cells `none`. -/
@[expose] def algAOptRun (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (initBool : TableIdx X Y → Bool) :
    Vector (Option ℕ) (tableSize X Y) :=
  (lexPosIdx X Y).foldl (algAOptStep X Y ht) (mkOptInitTable X Y initBool)

/-- Run Algorithm A with arbitrary background memory value `bg : ℕ` on cells not satisfying
`initBool` (setting only cells satisfying `initBool` to `0` in Step 1). -/
@[expose] def algARunWithBg (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (initBool : TableIdx X Y → Bool) (bg : ℕ) : AlgAState X Y :=
  let st0 : AlgAState X Y :=
    { table := mkBgInitTable X Y initBool bg
      maxLength := 0
      lastIndexOnY1 := (Y ⟨0, ht⟩).length }
  (lexPosIdx X Y).foldl (algAStep X Y ht) st0

/-- Output string of Algorithm A under custom Step-1 initialization `initBool` and uninitialized
memory value `bg`. -/
@[expose] def algAWithBg (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (initBool : TableIdx X Y → Bool) (bg : ℕ) : List α :=
  let st := algARunWithBg X Y ht initBool bg
  (Y ⟨0, ht⟩).extract (st.lastIndexOnY1 - st.maxLength) st.lastIndexOnY1

private theorem algAOptBoundary_inv_step (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    {tab : Vector (Option ℕ) (tableSize X Y)} {p : PosIdx X Y} {k : ℕ}
    (hb0 : ∀ idx : TableIdx X Y, IsOnBoundary idx → tab[encodeTableIdx idx] = some 0)
    (hint : ∀ r : PosIdx X Y, (encodePosIdx r).val < k →
      tab[encodeTableIdx (succIdx r)] =
        some (suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)).length)
    (hpk : (encodePosIdx p).val = k) :
    (∀ idx : TableIdx X Y, IsOnBoundary idx →
      (algAOptStep X Y ht tab p)[encodeTableIdx idx] = some 0) ∧
    (∀ r : PosIdx X Y, (encodePosIdx r).val < k + 1 →
      (algAOptStep X Y ht tab p)[encodeTableIdx (succIdx r)] =
        some (suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)).length) := by
  have hget : ∀ idx : TableIdx X Y,
      (∀ r : PosIdx X Y, succIdx r = idx → (encodePosIdx r).val < k) →
      tab[encodeTableIdx idx] =
        some (suffixLcss X Y ht (fun u ↦ (idx.1 u).val) (fun v ↦ (idx.2 v).val)).length := by
    intro idx hlt
    by_cases hb : IsOnBoundary idx
    · rw [hb0 idx hb, suffixLcss_length_zero_of_boundary ht hb]
    · obtain ⟨r, hr⟩ := exists_succIdx_of_not_isOnBoundary hb
      rw [← hr]
      exact hint r (hlt r hr)
  have hval : (algAOptStep X Y ht tab p)[encodeTableIdx (succIdx p)] =
      some (suffixLcss X Y ht (fun u ↦ (p.1 u).val + 1) (fun v ↦ (p.2 v).val + 1)).length := by
    unfold algAOptStep
    dsimp only
    rw [vector_get_set_self]
    set σ := (Y ⟨0, ht⟩)[p.2 ⟨0, ht⟩]
    by_cases hy : ∀ v : Fin t, (Y v)[p.2 v] = σ
    · have hyb : (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) = true := by
        simp [hy]
      rw [hyb]
      simp only [↓reduceIte]
      by_cases hxall : ∀ u : Fin s, (X u)[p.1 u] = σ
      · have hxb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] = σ)) = true := by
          simp [hxall]
        rw [hxb]
        simp only [↓reduceIte]
        have hprev := hget (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).castSucc) fun _ hr ↦
          hpk ▸ pred_diag_lt ht hr
        rw [hprev, Option.map_some]
        congr 1
        simpa [Fin.val_castSucc] using (claim2 X Y ht p.1 p.2 σ hy hxall).symm
      · have hxb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] = σ)) = false := by
          simpa [Bool.eq_false_iff, List.all_eq_true] using hxall
        rw [hxb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : ∃ u : Fin s, (X u)[p.1 u] ≠ σ := by
          push Not at hxall
          exact hxall
        rcases hne with ⟨u₀, hu₀⟩
        by_cases hxnone : ∀ u : Fin s, (X u)[p.1 u] ≠ σ
        · have hxnb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] ≠ σ)) = true :=
            List.all_eq_true.mpr fun u _ ↦ decide_eq_true (hxnone u)
          rw [hxnb]
          simp only [↓reduceIte]
          have hprev := hget (fun u ↦ (p.1 u).castSucc, fun v ↦ (p.2 v).succ) fun _ hr ↦
            hpk ▸ pred_left_lt (u₀ := u₀) (fun u ↦ by simp) (by simp) hr
          rw [hprev]
          congr 1
          simpa [Fin.val_castSucc, Fin.val_succ] using (claim3 X Y ht p.1 p.2 σ hy hxnone).symm
        · have hxnb : (List.finRange s).all (fun u ↦ decide ((X u)[p.1 u] ≠ σ)) = false := by
            simpa [Bool.eq_false_iff, List.all_eq_true] using hxnone
          rw [hxnb]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hprev := hget (mismatchPredIdx X Y p σ) fun _ hr ↦
            hpk ▸ pred_left_lt (u₀ := u₀)
              (fun u ↦ by split_ifs <;> simp)
              (by
                split_ifs with h
                · exact (hu₀ h).elim
                · rfl) hr
          rw [hprev]
          congr 1
          have hmis := suffixLcss_eq_of_mismatch X Y ht p.1 p.2 σ hy
            (fun u ↦ ((mismatchPredIdx X Y p σ).1 u).val) fun u ↦ by
              dsimp only [mismatchPredIdx]
              split_ifs with hxu
              · exact Or.inl (Fin.val_succ _)
              · exact Or.inr ⟨Fin.val_castSucc _, hxu⟩
          simpa [mismatchPredIdx, Fin.val_succ] using (congrArg List.length hmis).symm
    · have hyb : (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) = false := by
        simpa [Bool.eq_false_iff, List.all_eq_true] using hy
      rw [hyb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hneq : ∃ v₁ v₂ : Fin t, (Y v₁)[p.2 v₁] ≠ (Y v₂)[p.2 v₂] := by
        push Not at hy
        rcases hy with ⟨v, hv⟩
        exact ⟨v, ⟨0, ht⟩, hv⟩
      congr 1
      exact (claim1_length X Y ht p.1 p.2 hneq).symm
  refine ⟨fun idx hb ↦ ?_, fun r hr ↦ ?_⟩
  · have hne : encodeTableIdx (succIdx p) ≠ encodeTableIdx idx := by
      intro heq
      have hidx := encodeTableIdx_injective heq
      rw [← hidx] at hb
      rcases hb with ⟨u, hu⟩ | ⟨v, hv⟩
      · simp [succIdx] at hu
      · simp [succIdx] at hv
    unfold algAOptStep
    rw [vector_get_set_ne _ _ hne]
    exact hb0 idx hb
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · have hne : encodeTableIdx (succIdx p) ≠ encodeTableIdx (succIdx r) := by
        intro heq'
        have hs := encodeTableIdx_injective heq'
        have hpr : p = r := by
          apply Prod.ext
          · funext u
            exact Fin.succ_injective _ (congrFun (congrArg Prod.fst hs) u)
          · funext v
            exact Fin.succ_injective _ (congrFun (congrArg Prod.snd hs) v)
        rw [← hpr, hpk] at hlt
        exact Nat.lt_irrefl k hlt
      unfold algAOptStep
      rw [vector_get_set_ne _ _ hne]
      exact hint r hlt
    · have hrp : r = p := encodePosIdx_injective (Fin.ext (heq.trans hpk.symm))
      subst hrp
      exact hval

/-- **Soundness of repaired full-boundary initialization**: initializing only `IsOnBoundary` cells
to `some 0` (leaving every interior cell `none`) causes Algorithm A to never read an uninitialized
entry and to populate every cell with `some |Z[i; j]|`. -/
theorem algAOptBoundaryInit_sound (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (idx : TableIdx X Y) :
    (algAOptRun X Y ht isOnBoundaryBool)[encodeTableIdx idx] =
      some (suffixLcss X Y ht (fun u ↦ (idx.1 u).val) (fun v ↦ (idx.2 v).val)).length := by
  have htake : ∀ k : ℕ, k ≤ (lexPosIdx X Y).length →
      (∀ idx' : TableIdx X Y, IsOnBoundary idx' →
        (((lexPosIdx X Y).take k).foldl (algAOptStep X Y ht)
          (mkOptInitTable X Y isOnBoundaryBool))[encodeTableIdx idx'] = some 0) ∧
      (∀ r : PosIdx X Y, (encodePosIdx r).val < k →
        (((lexPosIdx X Y).take k).foldl (algAOptStep X Y ht)
          (mkOptInitTable X Y isOnBoundaryBool))[encodeTableIdx (succIdx r)] =
          some (suffixLcss X Y ht (fun u ↦ (r.1 u).val + 1) (fun v ↦ (r.2 v).val + 1)).length) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun idx' hb ↦ mkOptInitTable_boundary X Y idx' hb,
        fun _ hr ↦ (Nat.not_lt_zero _ hr).elim⟩
    | succ k ih =>
      intro hk
      have hklt : k < (lexPosIdx X Y).length := Nat.lt_of_succ_le hk
      obtain ⟨hb0, hint⟩ := ih (Nat.le_of_lt hklt)
      rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      exact algAOptBoundary_inv_step X Y ht hb0 hint (encodePosIdx_getElem_lexPosIdx X Y hklt)
  obtain ⟨hb0, hint⟩ := htake (lexPosIdx X Y).length le_rfl
  rw [List.take_length] at hb0 hint
  rw [length_lexPosIdx] at hint
  by_cases hb : IsOnBoundary idx
  · rw [algAOptRun, hb0 idx hb, suffixLcss_length_zero_of_boundary ht hb]
  · obtain ⟨r, hr⟩ := exists_succIdx_of_not_isOnBoundary hb
    rw [algAOptRun, ← hr]
    exact hint r (encodePosIdx r).isLt

private theorem algAStep_max_last_congr {X : Fin s → List α} {Y : Fin t → List α} {ht : 0 < t}
    {st₁ st₂ : AlgAState X Y} {p : PosIdx X Y}
    (hval : algACellVal X Y ht st₁.table p = algACellVal X Y ht st₂.table p)
    (hm : st₁.maxLength = st₂.maxLength)
    (hl : st₁.lastIndexOnY1 = st₂.lastIndexOnY1) :
    (algAStep X Y ht st₁ p).maxLength = (algAStep X Y ht st₂ p).maxLength ∧
    (algAStep X Y ht st₁ p).lastIndexOnY1 = (algAStep X Y ht st₂ p).lastIndexOnY1 := by
  unfold algAStep
  dsimp only
  rw [hval, hm, hl]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- **Background-independence of repaired full-boundary initialization**: initializing all
`IsOnBoundary` cells to `0` produces the exact same output string as `algA X Y ht` for any
initial background memory value `bg : ℕ`. -/
theorem algABoundaryInitWithBg_eq (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (bg : ℕ) :
    algAWithBg X Y ht isOnBoundaryBool bg = algA X Y ht := by
  let st0 : AlgAState X Y :=
    { table := mkBgInitTable X Y isOnBoundaryBool bg
      maxLength := 0
      lastIndexOnY1 := (Y ⟨0, ht⟩).length }
  have htake : ∀ k : ℕ, k ≤ (lexPosIdx X Y).length →
      AlgAInv X Y ht (((lexPosIdx X Y).take k).foldl (algAStep X Y ht) st0) k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun idx hb ↦ mkBgInitTable_boundary X Y bg idx hb,
        fun _ hr ↦ (Nat.not_lt_zero _ hr).elim,
        fun _ hr ↦ (Nat.not_lt_zero _ hr).elim, Or.inl rfl⟩
    | succ k ih =>
      intro hk
      have hklt : k < (lexPosIdx X Y).length := Nat.lt_of_succ_le hk
      rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      exact algAInv_step (ih (Nat.le_of_lt hklt)) (encodePosIdx_getElem_lexPosIdx X Y hklt)
  have hst : ∀ k : ℕ, k ≤ (lexPosIdx X Y).length →
      (((lexPosIdx X Y).take k).foldl (algAStep X Y ht) st0).maxLength =
        (((lexPosIdx X Y).take k).foldl (algAStep X Y ht) (algAInit X Y ht)).maxLength ∧
      (((lexPosIdx X Y).take k).foldl (algAStep X Y ht) st0).lastIndexOnY1 =
        (((lexPosIdx X Y).take k).foldl (algAStep X Y ht) (algAInit X Y ht)).lastIndexOnY1 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk
      have hklt : k < (lexPosIdx X Y).length := Nat.lt_of_succ_le hk
      obtain ⟨hm, hl⟩ := ih (Nat.le_of_lt hklt)
      have hinv1 := htake k (Nat.le_of_lt hklt)
      have hinv2 := algAInv_take X Y ht k (Nat.le_of_lt hklt)
      rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpk := encodePosIdx_getElem_lexPosIdx X Y hklt
      have hv1 := algACellVal_eq_suffixLcss (by rw [hpk]; exact hinv1)
      have hv2 := algACellVal_eq_suffixLcss (by rw [hpk]; exact hinv2)
      exact algAStep_max_last_congr (hv1.trans hv2.symm) hm hl
  obtain ⟨hm, hl⟩ := hst (lexPosIdx X Y).length le_rfl
  rw [List.take_length] at hm hl
  unfold algAWithBg algARunWithBg algA algARun
  dsimp only
  rw [hm, hl]

/-- Concrete `(2, 1)` counterexample inputs `X₁ = [0], X₂ = [1]` (both nonempty) for Step 1 of
Algorithm A (`main.tex`:415–436). -/
@[expose] def axisCounterX : Fin 2 → List ℕ := ![[0], [1]]

/-- Concrete `(2, 1)` counterexample input `Y₁ = [1]` (nonempty) for Step 1 of Algorithm A
(`main.tex`:415–436). -/
@[expose] def axisCounterY : Fin 1 → List ℕ := ![[1]]

/-- The interior table index `(1, 1; 1)` in the `(2, 1)` counterexample. -/
@[expose] def axisCounterIdx : TableIdx axisCounterX axisCounterY :=
  (fun u ↦ Fin.last (axisCounterX u).length, fun v ↦ Fin.last (axisCounterY v).length)

/-- **Counterexample to literal Step-1 axis-only initialization (`Option ℕ` uninitialized-read
model, `main.tex`:415–436)**: on the valid positive-dimension, nonempty-string instance
`s = 2, t = 1`, `X = ![[0], [1]]`, `Y = ![[1]]`, literal Step 1 leaves the boundary cell
`(0, 1; 1)` uninitialized (`none`), causing the `(1, 1; 1)` transition (Claim 4) to produce `none`
instead of `some 0`. -/
theorem algAOptAxisInit_counterexample :
    (∀ u : Fin 2, 0 < (axisCounterX u).length) ∧
    (∀ v : Fin 1, 0 < (axisCounterY v).length) ∧
    (algAOptRun axisCounterX axisCounterY (by omega) isOnCoordAxisBool)[
      encodeTableIdx axisCounterIdx] = none ∧
    (suffixLcss axisCounterX axisCounterY (by omega) ![1, 1] ![1]).length = 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hspec := suffixLcss_spec axisCounterX axisCounterY (by omega) ![1, 1] ![1]
  have hsub0 := hspec.admissible.sublist_take 0
  have hsuf0 := hspec.admissible.is_suffix_take 0
  change (suffixLcss axisCounterX axisCounterY (by omega) ![1, 1] ![1]).Sublist [0] at hsub0
  change suffixLcss axisCounterX axisCounterY (by omega) ![1, 1] ![1] <:+ [1] at hsuf0
  rcases List.sublist_singleton.mp hsub0 with hnil | heq0
  · rw [hnil, List.length_nil]
  · rw [heq0] at hsuf0
    rcases hsuf0 with ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons _ _ =>
      have := congrArg List.length hp
      simp at this

/-- **Counterexample to literal Step-1 axis-only initialization (nonzero background memory,
`main.tex`:415–436)**: on `s = 2, t = 1`, `X = ![[0], [1]]`, `Y = ![[1]]`, if uninitialized table
cells hold `1`, literal axis-only Step 1 returns `[1]`, which is not even a subsequence of
`X₁ = [0]`, whereas the repaired `algA` returns the true optimum `[]`. -/
theorem algAAxisInitWithBg_counterexample :
    algAWithBg axisCounterX axisCounterY (by omega) isOnCoordAxisBool 1 = [1] ∧
    ¬ IsCommonSubseqSubstr axisCounterX axisCounterY [1] ∧
    algA axisCounterX axisCounterY (by omega) = [] ∧
    IsLongestCommonSubseqSubstr axisCounterX axisCounterY [] := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro h
    have hsub := h.sublist 0
    change ([1] : List ℕ).Sublist [0] at hsub
    rcases List.sublist_singleton.mp hsub with h1 | h2
    · exact List.cons_ne_nil _ _ h1
    · exact absurd (List.singleton_injective h2) (by decide)
  · simpa [show algA axisCounterX axisCounterY (by omega) = [] by decide] using
      algA_correct axisCounterX axisCounterY (by omega)

end Step1InitializationAnalysis

end Papers.arxiv_2411_09472
