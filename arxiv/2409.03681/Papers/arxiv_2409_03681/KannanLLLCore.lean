module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.IntEqAffineHull
public import Papers.arxiv_2409_03681.EllipsoidPoly
public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Algorithms.LatticeReduction.NearestPlane
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# List-Level Exact Gram–Schmidt, Bit-Guarded LLL, Babai Nearest Plane, and Sublattice Normalization

Executable list-level lattice basis reduction primitives built on top of
`Cslib.Algorithms.LatticeReduction` (`IsReduced`, `IsSizeStep`, `IsSwapStep`, `potential`,
`IsNearestPlane`) and `Cslib.LinearAlgebra.ratSolve`:

* `gsList`: exact rational Gram–Schmidt vectors computed per row via `ratSolve` on the prefix
  Gram matrix.
* `lllListFrom`: suffix `3/4`-LLL basis reduction on rows `start, …, n - 1` (leaving rows
  `0, …, start - 1` fixed while size-reducing all suffix rows against `0, …, k - 1`), equipped
  with polynomial bit-length guards that never trigger on linearly independent inputs.
* `babaiResidualList`: exact Babai nearest-plane residual `r = t - y` with `y ∈ span_ℤ(B)` and
  all Gram–Schmidt coordinates of `r` in `[-1/2, 1/2]`.
* `normalizeSubLattice`: LLL-reduces a sublattice basis `B ⊆ ℤ^n`, Babai-reduces the shift `x₀`,
  drops trailing basis vectors whose Gram–Schmidt norm exceeds `2 √n B_box`, and prunes if
  `‖x₀'‖² > 2^n n B_box²`, guaranteeing depth-independent polynomial entry bounds across every
  recursive call of Kannan's IP algorithm.

## Main definitions

* `Papers.arxiv_2409_03681.intRowsOfList`, `Papers.arxiv_2409_03681.realRowsOfList`
* `Papers.arxiv_2409_03681.ratRound`
* `Papers.arxiv_2409_03681.gsList`
* `Papers.arxiv_2409_03681.lllListFrom`
* `Papers.arxiv_2409_03681.babaiResidualList`
* `Papers.arxiv_2409_03681.normalizeSubLattice`

## Main results

* `Papers.arxiv_2409_03681.abs_sub_ratRound_le`
* `Papers.arxiv_2409_03681.gsList_spec`
* `Papers.arxiv_2409_03681.lllListFrom_spec`
* `Papers.arxiv_2409_03681.getD_map_range_kl`,
  `Papers.arxiv_2409_03681.inner_intToEuclidean_eq`,
  `Papers.arxiv_2409_03681.norm_sq_intToEuclidean`: shared list/Euclidean lemmas.
-/

public section

namespace Papers.arxiv_2409_03681

open InnerProductSpace Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra
open scoped BigOperators Matrix

/-! ### List-level lattice carriers, dot products, and rounding -/

section BasicDefs

/-- Extract an `n × m` integer row family from `List (List ℤ)`, padding with `0`. -/
@[expose] def intRowsOfList (n m : ℕ) (B : List (List ℤ)) : Fin n → Fin m → ℤ :=
  fun i k ↦ (B.getD i.val []).getD k.val 0

/-- Entrywise evaluation of `intRowsOfList n m B`. -/
theorem intRowsOfList_apply (n m : ℕ) (B : List (List ℤ)) (i : Fin n) (k : Fin m) :
    intRowsOfList n m B i k = (B.getD i.val []).getD k.val 0 := rfl

/-- Embed the `n` rows of `B` into `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def realRowsOfList (n m : ℕ) (B : List (List ℤ)) :
    Fin n → EuclideanSpace ℝ (Fin m) :=
  intToEuclidean ∘ intRowsOfList n m B

/-- Entrywise evaluation of `realRowsOfList n m B`. -/
theorem realRowsOfList_apply (n m : ℕ) (B : List (List ℤ)) (i : Fin n) :
    realRowsOfList n m B i = intToEuclidean (intRowsOfList n m B i) := rfl

/-- Composition characterization of `realRowsOfList n m B`. -/
theorem realRowsOfList_eq_comp (n m : ℕ) (B : List (List ℤ)) :
    realRowsOfList n m B = intToEuclidean ∘ intRowsOfList n m B := rfl

/-- Exact rational dot product of two length-`m` lists. -/
@[expose] def ratDotList (m : ℕ) (u v : List ℚ) : ℚ :=
  ratListSum ((List.range m).map fun k ↦ u.getD k 0 * v.getD k 0)

/-- Nearest-integer rounding `⌊q + 1/2⌋` using Euclidean division (`|q - ratRound q| ≤ 1/2`). -/
@[expose] def ratRound (q : ℚ) : ℤ :=
  (2 * q.num + (q.den : ℤ)).ediv (2 * (q.den : ℤ))

/-- Normalize an integer matrix `B` to exact dimensions `n × m`. -/
@[expose] def normIntMat (n m : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun i ↦ (List.range m).map fun k ↦ (B.getD i []).getD k 0

/-- In-bounds entry evaluation of `normIntMat n m B`. -/
theorem normIntMat_getD (n m : ℕ) (B : List (List ℤ)) {i k : ℕ} (hi : i < n) (hk : k < m) :
    ((normIntMat n m B).getD i []).getD k 0 = (B.getD i []).getD k 0 := by
  simp [normIntMat, List.getD_eq_getElem?_getD, hi, hk]

/-- Every entry of `normIntMat n m B` is either `0` or an existing entry of `B`. -/
theorem normIntMat_mem_entry (n m : ℕ) (B : List (List ℤ)) {r : List ℤ} {z : ℤ}
    (hr : r ∈ normIntMat n m B) (hz : z ∈ r) : z = 0 ∨ ∃ row ∈ B, z ∈ row := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
  by_cases hi : i < B.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_cases hk : k < B[i].length
    · rw [List.getD_eq_getElem _ _ hk]
      exact Or.inr ⟨B[i], List.getElem_mem hi, List.getElem_mem hk⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact Or.inl rfl
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Or.inl rfl

/-- Maximum bit-size (at least `1`) among all integer entries of `B`. -/
@[expose] def listMaxEntryBits (B : List (List ℤ)) : ℕ :=
  (B.flatten.map fun z : ℤ ↦ z.natAbs.size).foldl max 1

/-- Upper bound on `listMaxEntryBits B` from a uniform entry bit-size bound `M ≥ 1`. -/
theorem listMaxEntryBits_le_of_forall {B : List (List ℤ)} {M : ℕ} (hM : 1 ≤ M)
    (hall : ∀ r ∈ B, ∀ z ∈ r, z.natAbs.size ≤ M) : listMaxEntryBits B ≤ M := by
  have hfold : ∀ (ls : List ℕ) (init : ℕ), init ≤ M → (∀ x ∈ ls, x ≤ M) →
      ls.foldl max init ≤ M := by
    intro ls; induction ls with
    | nil => exact fun _ hi _ ↦ hi
    | cons hd tl ih =>
      intro init hi hl
      exact ih _ (max_le hi (hl _ List.mem_cons_self)) fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
  refine hfold _ 1 hM fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; obtain ⟨r, hr, hzr⟩ := List.mem_flatten.mp hz
  exact hall r hr z hzr

/-- Test whether every integer in row `v` has binary size at most `cap`. -/
@[expose] def rowWithinBits (cap : ℕ) (v : List ℤ) : Bool :=
  v.all fun z ↦ decide (z.natAbs.size ≤ cap)

/-- Characterization of `rowWithinBits cap v = true`. -/
theorem rowWithinBits_iff (cap : ℕ) (v : List ℤ) :
    rowWithinBits cap v = true ↔ ∀ z ∈ v, z.natAbs.size ≤ cap := by
  simp [rowWithinBits]

/-- Test whether every entry of matrix `B` has binary size at most `cap`. -/
@[expose] def matWithinBits (cap : ℕ) (B : List (List ℤ)) : Bool :=
  B.all (rowWithinBits cap)

/-- Compute the `j`-th Gram–Schmidt vector of integer rows `B` by solving the `j × j` prefix
Gram system via `ratSolve`. -/
@[expose] def gsRowList (m : ℕ) (B : List (List ℤ)) (j : ℕ) : List ℚ :=
  let G : RatTable :=
    ⟨j, j, (List.range j).map fun a ↦
      (List.range j).map fun b ↦ (intDotList m (B.getD a []) (B.getD b []) : ℚ)⟩
  let r : List ℚ := (List.range j).map fun a ↦ (intDotList m (B.getD a []) (B.getD j []) : ℚ)
  let c : List ℚ := (ratSolve ⟨G, r⟩).solution.getD (List.replicate j 0)
  (List.range m).map fun k ↦
    ((B.getD j []).getD k 0 : ℚ) -
      ratListSum ((List.range j).map fun a ↦ c.getD a 0 * ((B.getD a []).getD k 0 : ℚ))

/-- Compute all `n` exact rational Gram–Schmidt vectors of `B`. -/
@[expose] def gsList (n m : ℕ) (B : List (List ℤ)) : List (List ℚ) :=
  (List.range n).map (gsRowList m B)

/-- One guarded size-reduction step on row `k` against row `j` using Gram–Schmidt rows `G`. -/
@[expose] def reduceRowStep (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (k j : ℕ) : List (List ℤ) :=
  let gj := G.getD j []
  let bk := B.getD k []
  let bj := B.getD j []
  let denom := ratDotList m gj gj
  let μ : ℚ := if decide (denom = 0) then 0 else ratDotList m gj (bk.map (Int.cast : ℤ → ℚ)) / denom
  let r := ratRound μ
  let bk' := (List.range m).map fun c ↦ bk.getD c 0 - r * bj.getD c 0
  if rowWithinBits cap bk' then B.set k bk' else B

/-- Guarded full size-reduction of row `k` against rows `k - 1, …, 0`. -/
@[expose] def reduceRowList (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (k : ℕ) : List (List ℤ) :=
  (List.range k).foldl (fun acc t ↦ reduceRowStep m cap G acc k (k - 1 - t)) B

/-- One guarded step of suffix `3/4`-LLL starting from `start`. -/
@[expose] def lllStepFrom (n m start outCap inCap : ℕ) (st : List (List ℤ) × ℕ) :
    List (List ℤ) × ℕ :=
  let B := st.1
  let k := st.2
  if decide (k < n) then
    let G := gsList n m B
    let B₁ := reduceRowList m inCap G B k
    let cand : List (List ℤ) × ℕ :=
      if decide (start < k) then
        let gkm1 := G.getD (k - 1) []
        let gk := G.getD k []
        let nkm1 := ratDotList m gkm1 gkm1
        let nk := ratDotList m gk gk
        let μ : ℚ := if decide (nkm1 = 0) then 0
          else ratDotList m gkm1 ((B₁.getD k []).map (Int.cast : ℤ → ℚ)) / nkm1
        if decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μ * μ * nkm1) then
          (B₁, k + 1)
        else
          let B₂ := (B₁.set (k - 1) (B₁.getD k [])).set k (B₁.getD (k - 1) [])
          (B₂, k - 1)
      else
        (B₁, k + 1)
    if matWithinBits outCap cand.1 then cand else st
  else
    st

/-- Outer bit-size invariant cap for `lllListFrom`. -/
@[expose] def lllOutCap (n m : ℕ) (B : List (List ℤ)) : ℕ :=
  n + 1 + (n * n + n) * (m + 2 * listMaxEntryBits B + 1) + 2

/-- Inner size-reduction bit-size cap for `lllListFrom`. -/
@[expose] def lllInCap (n m : ℕ) (B : List (List ℤ)) : ℕ :=
  (2 * n + 2) * (lllOutCap n m B + 2) + 2

/-- Polynomial unary round budget for `lllListFrom`. -/
@[expose] def lllBudget (n m : ℕ) (B : List (List ℤ)) : ℕ :=
  let logM := m + 2 * listMaxEntryBits B + 1
  n + 2 * (3 * logM * n * n + 2)

/-- Suffix `3/4`-LLL basis reduction on rows `start, …, n - 1` of `B` (leaving rows
`0, …, start - 1` unchanged and size-reducing all rows `≥ start` against all earlier rows). -/
@[expose] def lllListFrom (n m : ℕ) (B : List (List ℤ)) (start : ℕ) : List (List ℤ) :=
  let B₀ := normIntMat n m B
  let outCap := lllOutCap n m B₀
  let inCap := lllInCap n m B₀
  let fuel := lllBudget n m B₀
  ((List.range fuel).foldl (fun st _ ↦ lllStepFrom n m start outCap inCap st) (B₀, start)).1

/-- Guarded Babai nearest-plane residual step against row `j`. -/
@[expose] def babaiStep (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (r : List ℤ) (j : ℕ) : List ℤ :=
  let gj := G.getD j []
  let bj := B.getD j []
  let denom := ratDotList m gj gj
  let μ : ℚ := if decide (denom = 0) then 0 else ratDotList m gj (r.map (Int.cast : ℤ → ℚ)) / denom
  let c := ratRound μ
  let r' := (List.range m).map fun k ↦ r.getD k 0 - c * bj.getD k 0
  if rowWithinBits cap r' then r' else r

/-- Babai bit-size cap for `babaiResidualList`. -/
@[expose] def babaiCap (n m : ℕ) (B : List (List ℤ)) (t : List ℤ) : ℕ :=
  let B₀ := normIntMat n m B
  let t₀ := (List.range m).map fun k ↦ t.getD k 0
  let E := max (lllOutCap n m B₀) (listMaxEntryBits [t₀] + m + 2)
  (2 * n + 2) * (E + 2) + 2

/-- Babai nearest-plane residual `r = t - y` with `y ∈ span_ℤ(B)` and all Gram–Schmidt coordinates
of `r` in `[-1/2, 1/2]`. -/
@[expose] def babaiResidualList (n m : ℕ) (B : List (List ℤ)) (t : List ℤ) : List ℤ :=
  let B₀ := normIntMat n m B
  let t₀ := (List.range m).map fun k ↦ t.getD k 0
  let G := gsList n m B₀
  let cap := babaiCap n m B t
  (List.range n).foldl (fun acc s ↦ babaiStep m cap G B₀ acc (n - 1 - s)) t₀

/-- Normalize an integer affine lattice `x₀ + span_ℤ(B) ⊆ ℤ^n` relative to `[-B_box, B_box]^n`:
LLL-reduce `B`, Babai-reduce `x₀`, drop trailing basis vectors with `‖b*_s‖² > 4 n B_box²`, and
prune when `‖x₀'‖² > 2^n n B_box²`. Guarantees depth-independent polynomial entry bounds. -/
@[expose] def normalizeSubLattice (n B_box : ℕ) (x₀ : List ℤ) (B : List (List ℤ)) :
    Option (List ℤ × List (List ℤ)) :=
  let d := B.length
  let B₁ := lllListFrom d n B 0
  let G₁ := gsList d n B₁
  let x₀' := babaiResidualList d n B₁ x₀
  let thresh : ℚ := ((4 * n * B_box * B_box : ℕ) : ℚ)
  let kept : ℕ := (List.range d).foldl
    (fun k t ↦
      let idx := d - 1 - t
      if decide (k = idx + 1) && decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))
      then idx else k)
    d
  let B₂ := B₁.take kept
  let xBound : ℤ := ((twoPowUnary n * (n * B_box * B_box) : ℕ) : ℤ)
  if decide (intDotList n x₀' x₀' ≤ xBound) then some (x₀', B₂) else none

end BasicDefs

/-! ### Correctness proofs for `ratRound`, `gsList`, `lllListFrom`, `babaiResidualList`, and
`normalizeSubLattice` -/

section CorrectnessProofs

/-- Indexing `(List.range n).map f` with `getD` returns `f k` when `k < n`. -/
theorem getD_map_range_kl {α : Type*} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]

private lemma mem_of_mem_set_kl {α : Type*} {l : List α} {k : ℕ} {a x : α}
    (hx : x ∈ l.set k a) : x ∈ l ∨ x = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hik : i = k
  · subst hik; right; simp [List.getElem_set_self]
  · left; rw [List.getElem_set_ne (Ne.symm hik)]
    exact List.getElem_mem (by rw [List.length_set] at hi; exact hi)

private lemma sum_map_range_rat_kl (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ t : Fin n, f t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- `reduceRowStep` preserves row count and either keeps each row from `B` or replaces it with a
length-`m` row satisfying `rowWithinBits cap`. -/
theorem reduceRowStep_shape_and_guard (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (k j : ℕ) :
    (reduceRowStep m cap G B k j).length = B.length ∧
    ∀ r ∈ reduceRowStep m cap G B k j, r ∈ B ∨ (r.length = m ∧ rowWithinBits cap r = true) := by
  unfold reduceRowStep; dsimp only
  generalize hbk : (List.range m).map _ = bk'
  by_cases hguard : rowWithinBits cap bk' = true
  · simp only [hguard, ↓reduceIte]
    exact ⟨List.length_set, fun r hr ↦
      (mem_of_mem_set_kl hr).elim Or.inl fun h ↦ Or.inr ⟨by rw [h, ← hbk]; simp, h ▸ hguard⟩⟩
  · simp only [hguard]; exact ⟨rfl, fun r hr ↦ Or.inl hr⟩

/-- `lllStepFrom` preserves `n × m` shape, keeps `k ≤ max start n`, and either returns `st`
unchanged or a matrix satisfying `matWithinBits outCap`. -/
theorem lllStepFrom_shape_and_guard (n m start outCap inCap : ℕ) (st : List (List ℤ) × ℕ)
    (hlen : st.1.length = n) (hrlen : ∀ r ∈ st.1, r.length = m) (hk : st.2 ≤ max start n) :
    let st' := lllStepFrom n m start outCap inCap st
    st'.1.length = n ∧ (∀ r ∈ st'.1, r.length = m) ∧
    (st' = st ∨ matWithinBits outCap st'.1 = true) ∧ st'.2 ≤ max start n := by
  have hred : ∀ t G B k, (∀ r ∈ B, r.length = m) →
      ((List.range t).foldl (fun acc s ↦ reduceRowStep m inCap G acc k (k - 1 - s)) B).length =
        B.length ∧ ∀ r ∈ (List.range t).foldl (fun acc s ↦
          reduceRowStep m inCap G acc k (k - 1 - s)) B, r.length = m := fun t G B k hr ↦ by
    induction t with
    | zero => exact ⟨rfl, hr⟩
    | succ u ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h3, h4⟩ := reduceRowStep_shape_and_guard m inCap G _ k (k - 1 - u)
      exact ⟨h3.trans ih.1, fun r hmem ↦ (h4 r hmem).elim (ih.2 r) And.left⟩
  unfold lllStepFrom; dsimp only
  by_cases hkn : st.2 < n
  · simp only [hkn, decide_true, ↓reduceIte]
    obtain ⟨h1l, h1r⟩ := hred st.2 (gsList n m st.1) st.1 st.2 hrlen
    have h1l' : (reduceRowList m inCap (gsList n m st.1) st.1 st.2).length = n := h1l.trans hlen
    generalize hcand : (if decide (start < st.2) then _ else _) = cand
    by_cases hguard : matWithinBits outCap cand.1 = true
    · simp only [hguard, ↓reduceIte]
      have hdims : cand.1.length = n ∧ (∀ r ∈ cand.1, r.length = m) ∧ cand.2 ≤ max start n := by
        rw [← hcand]; by_cases hsk : start < st.2
        · simp only [hsk, decide_true, ↓reduceIte]
          generalize hlov : decide ((3 : ℚ) / 4 * _ ≤ _) = b
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp [h1l'], fun r hr ↦ ?_, by omega⟩
            rcases mem_of_mem_set_kl hr with h1 | rfl
            · rcases mem_of_mem_set_kl h1 with h2 | rfl
              · exact h1r r h2
              · rw [List.getD_eq_getElem _ _ (by omega)]; exact h1r _ (List.getElem_mem (by omega))
            · rw [List.getD_eq_getElem _ _ (by omega)]; exact h1r _ (List.getElem_mem (by omega))
          · simp only [↓reduceIte]; exact ⟨h1l', h1r, by omega⟩
        · simp only [hsk, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1l', h1r, by omega⟩
      exact ⟨hdims.1, hdims.2.1, Or.inr trivial, hdims.2.2⟩
    · simp only [hguard]; exact ⟨hlen, hrlen, Or.inl rfl, hk⟩
  · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hlen, hrlen, Or.inl trivial, hk⟩

/-- Closed-form expression for `lllOutCap`. -/
theorem lllOutCap_eq (n m : ℕ) (B : List (List ℤ)) :
    lllOutCap n m B = n + 1 + (n * n + n) * (m + 2 * listMaxEntryBits B + 1) + 2 := rfl

/-- Closed-form expression for `babaiCap`. -/
theorem babaiCap_eq (n m : ℕ) (B : List (List ℤ)) (t : List ℤ) :
    babaiCap n m B t = (2 * n + 2) * (max (lllOutCap n m (normIntMat n m B))
      (listMaxEntryBits [(List.range m).map fun k ↦ t.getD k 0] + m + 2) + 2) + 2 := rfl

/-- When the Gram–Schmidt denominator is nonzero and the guard holds, `babaiStep` updates `r`. -/
theorem babaiStep_of_denom_ne_zero {m cap : ℕ} {G : List (List ℚ)} {B : List (List ℤ)}
    {r : List ℤ} {j : ℕ} (hdenom : ratDotList m (G.getD j []) (G.getD j []) ≠ 0)
    (hguard : rowWithinBits cap ((List.range m).map fun k ↦
      r.getD k 0 - ratRound (ratDotList m (G.getD j []) (r.map (Int.cast : ℤ → ℚ)) /
        ratDotList m (G.getD j []) (G.getD j [])) * (B.getD j []).getD k 0) = true) :
    babaiStep m cap G B r j = (List.range m).map fun k ↦
      r.getD k 0 - ratRound (ratDotList m (G.getD j []) (r.map (Int.cast : ℤ → ℚ)) /
        ratDotList m (G.getD j []) (G.getD j [])) * (B.getD j []).getD k 0 := by
  unfold babaiStep; dsimp only; simp only [hdenom, decide_false, Bool.false_eq_true, ↓reduceIte,
    hguard]

/-- `babaiStep` either leaves `r` unchanged or produces a length-`m` row passing `rowWithinBits`. -/
theorem babaiStep_eq_or_guard (m cap : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (r : List ℤ) (j : ℕ) :
    babaiStep m cap G B r j = r ∨
      ((babaiStep m cap G B r j).length = m ∧
        rowWithinBits cap (babaiStep m cap G B r j) = true) := by
  unfold babaiStep; dsimp only
  generalize hr' : (List.range m).map _ = r'
  by_cases hguard : rowWithinBits cap r' = true
  · simp only [hguard, ↓reduceIte]; exact Or.inr ⟨by rw [← hr']; simp, trivial⟩
  · simp only [hguard]; exact Or.inl rfl

/-- Exact rational dot product of two length-`m` lists agrees with `dotProduct`. -/
theorem intDotList_eq_dotProduct (m : ℕ) (u v : List ℤ) :
    intDotList m u v =
      dotProduct (fun k : Fin m ↦ u.getD k.val 0) (fun k : Fin m ↦ v.getD k.val 0) :=
  intDotList_eq u v

/-- `ratDotList` agrees with `dotProduct` on padded `Fin m → ℚ` vectors. -/
theorem ratDotList_eq_dotProduct (m : ℕ) (u v : List ℚ) :
    ratDotList m u v =
      dotProduct (fun k : Fin m ↦ u.getD k.val 0) (fun k : Fin m ↦ v.getD k.val 0) := by
  unfold ratDotList
  rw [ratListSum_eq_sum, sum_map_range_rat_kl]; rfl

/-- Inner product of embedded integer vectors equals the real cast of their integer dot product. -/
theorem inner_intToEuclidean_eq (m : ℕ) (u v : Fin m → ℤ) :
    inner ℝ (intToEuclidean u) (intToEuclidean v) = ((dotProduct u v : ℤ) : ℝ) := by
  simp [intToEuclidean_eq_ratToEuclidean, inner_ratToEuclidean, dotProduct]

/-- Squared Euclidean norm of an embedded integer vector equals its integer self-dot-product. -/
theorem norm_sq_intToEuclidean {m : ℕ} (u : Fin m → ℤ) :
    ‖intToEuclidean u‖ ^ 2 = ((dotProduct u u : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_intToEuclidean_eq]

/-- `ratRound q` lies within `1/2` of `(q : ℝ)`. -/
theorem abs_sub_ratRound_le (q : ℚ) : |(q : ℝ) - (ratRound q : ℝ)| ≤ 1 / 2 := by
  unfold ratRound
  set d : ℤ := (q.den : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr q.den_pos
  have h2d_pos : 0 < 2 * d := by omega
  set a : ℤ := 2 * q.num + d
  set z : ℤ := a.ediv (2 * d)
  set r : ℤ := a.emod (2 * d)
  have hdiv : 2 * d * z + r = a := Int.mul_ediv_add_emod a (2 * d)
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hrlt : r < 2 * d := Int.emod_lt_of_pos a h2d_pos
  have hZ : |2 * q.num - 2 * d * z| ≤ d := by
    rw [abs_le]; constructor <;> omega
  have hR : |(2 * (q.num : ℝ) - 2 * (d : ℝ) * (z : ℝ))| ≤ (d : ℝ) := by exact_mod_cast hZ
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hqR : (q : ℝ) = (q.num : ℝ) / (d : ℝ) := by
    dsimp only [d]
    rw [Int.cast_natCast, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hqR]
  have hsub : (q.num : ℝ) / (d : ℝ) - (z : ℝ) =
      (2 * (q.num : ℝ) - 2 * (d : ℝ) * (z : ℝ)) / (2 * (d : ℝ)) := by
    field_simp [hdR.ne']
  rw [hsub, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (d : ℝ)),
    div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (d : ℝ))]
  linarith

private lemma foldl_max_ge_init_kl (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons hd tl ih => exact (le_max_left init hd).trans (ih (max init hd))

private lemma mem_le_foldl_max_kl {l : List ℕ} {x : ℕ} (hx : x ∈ l) (init : ℕ) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (le_max_right init x).trans (foldl_max_ge_init_kl tl (max init x))
    · exact ih htl _

/-- Every integer entry of `B` has bit-size at most `listMaxEntryBits B`. -/
theorem size_le_listMaxEntryBits {B : List (List ℤ)} {r : List ℤ} {z : ℤ}
    (hr : r ∈ B) (hz : z ∈ r) : z.natAbs.size ≤ listMaxEntryBits B := by
  unfold listMaxEntryBits
  exact mem_le_foldl_max_kl
    ((List.mem_map (f := fun z : ℤ ↦ z.natAbs.size)).mpr
      ⟨z, List.mem_flatten.mpr ⟨r, hr, hz⟩, rfl⟩) 1

/-- Dimensions of `normIntMat n m B` are exactly `n` rows of length `m`. -/
theorem normIntMat_dims (n m : ℕ) (B : List (List ℤ)) :
    (normIntMat n m B).length = n ∧ ∀ r ∈ normIntMat n m B, r.length = m := by
  refine ⟨by simp [normIntMat], fun r hr ↦ ?_⟩
  unfold normIntMat at hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  simp

/-- `normIntMat` preserves `intRowsOfList`. -/
theorem intRowsOfList_normIntMat (n m : ℕ) (B : List (List ℤ)) :
    intRowsOfList n m (normIntMat n m B) = intRowsOfList n m B := by
  funext i k
  unfold intRowsOfList normIntMat
  rw [getD_map_range_kl n _ i.val [] i.isLt, getD_map_range_kl m _ k.val 0 k.isLt]

/-- `normIntMat` preserves `realRowsOfList`. -/
theorem realRowsOfList_normIntMat (n m : ℕ) (B : List (List ℤ)) :
    realRowsOfList n m (normIntMat n m B) = realRowsOfList n m B := by
  unfold realRowsOfList; rw [intRowsOfList_normIntMat]

/-- If `‖v‖² < 2^(2*cap)`, then `rowWithinBits cap v = true`. -/
theorem rowWithinBits_of_norm_sq_lt {m cap : ℕ} {v : List ℤ} (hvlen : v.length = m)
    (hnorm : ‖intToEuclidean fun k : Fin m ↦ v.getD k.val 0‖ ^ 2 < (2 : ℝ) ^ (2 * cap)) :
    rowWithinBits cap v = true := by
  unfold rowWithinBits
  rw [List.all_eq_true]
  intro z hz
  rw [decide_eq_true_eq]
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have hlt : k < m := by omega
  have hget : v.getD k 0 = v[k] := List.getD_eq_getElem _ _ hk
  have hsq : ((v[k] : ℝ)) ^ 2 ≤ ‖intToEuclidean fun j : Fin m ↦ v.getD j.val 0‖ ^ 2 := by
    rw [norm_sq_intToEuclidean, dotProduct]
    have hle : (v.getD k 0) * (v.getD k 0) ≤
        ∑ j : Fin m, (v.getD j.val 0) * (v.getD j.val 0) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ v.getD j.val 0 * v.getD j.val 0)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ (⟨k, hlt⟩ : Fin m))
    have hleR : ((v.getD k 0 : ℝ)) * ((v.getD k 0 : ℝ)) ≤
        ((∑ j : Fin m, v.getD j.val 0 * v.getD j.val 0 : ℤ) : ℝ) := by exact_mod_cast hle
    rw [← hget, sq]; exact hleR
  have hlt_sq : ((v[k].natAbs : ℕ) : ℝ) ^ 2 < ((2 ^ cap : ℕ) : ℝ) ^ 2 := by
    have habs : ((v[k].natAbs : ℕ) : ℝ) ^ 2 = ((v[k] : ℝ)) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
    have hpow : ((2 ^ cap : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * cap) := by
      push_cast; rw [← pow_mul, mul_comm cap 2]
    linarith
  have hnat_sq : v[k].natAbs ^ 2 < (2 ^ cap) ^ 2 := by exact_mod_cast hlt_sq
  have hnat : v[k].natAbs < 2 ^ cap := by
    by_contra h
    push Not at h
    exact absurd (Nat.pow_le_pow_left h 2) (not_le.mpr hnat_sq)
  exact Nat.size_le.mpr hnat

/-- Integer rows have integral Gram matrix. -/
theorem hasIntegralGram_realRowsOfList (n m : ℕ) (B : List (List ℤ)) :
    HasIntegralGram (realRowsOfList n m B) := fun i j ↦
  ⟨dotProduct (intRowsOfList n m B i) (intRowsOfList n m B j),
    inner_intToEuclidean_eq m _ _⟩

/-- Every row of an `n × m` integer matrix has squared norm at most `2^(m + 2 L + 1)`. -/
theorem norm_sq_le_two_pow_of_listMaxEntryBits {n m : ℕ} {B : List (List ℤ)}
    (hlen : B.length = n) (hrlen : ∀ r ∈ B, r.length = m) (i : Fin n) :
    ‖realRowsOfList n m B i‖ ^ 2 ≤ (2 : ℝ) ^ (m + 2 * listMaxEntryBits B + 1) := by
  rw [realRowsOfList, Function.comp_apply, norm_sq_intToEuclidean]
  set L := listMaxEntryBits B
  have hentry : ∀ k : Fin m, (intRowsOfList n m B i k).natAbs < 2 ^ L := by
    intro k
    have hi : i.val < B.length := by omega
    have hk : k.val < B[i.val].length := by rw [hrlen _ (List.getElem_mem hi)]; exact k.isLt
    have heq : intRowsOfList n m B i k = B[i.val][k.val] := by
      unfold intRowsOfList; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
    rw [heq]
    have hmem : B[i.val][k.val] ∈ B.flatten :=
      List.mem_flatten.mpr ⟨B[i.val], List.getElem_mem hi, List.getElem_mem hk⟩
    have hs : B[i.val][k.val].natAbs.size ≤ L :=
      mem_le_foldl_max_kl
        ((List.mem_map (f := fun z : ℤ ↦ z.natAbs.size)).mpr ⟨_, hmem, rfl⟩) 1
    exact Nat.size_le.mp hs
  have hsumZ : dotProduct (intRowsOfList n m B i) (intRowsOfList n m B i) ≤
      ((m * (2 ^ L) ^ 2 : ℕ) : ℤ) := by
    calc ∑ k : Fin m, intRowsOfList n m B i k * intRowsOfList n m B i k
        ≤ ∑ _k : Fin m, (((2 ^ L) ^ 2 : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk := (hentry k).le
          have h1 : (intRowsOfList n m B i k) * (intRowsOfList n m B i k) =
              ((intRowsOfList n m B i k).natAbs ^ 2 : ℕ) := by
            rw [Nat.cast_pow, Int.natAbs_sq, sq]
          rw [h1]; exact_mod_cast Nat.pow_le_pow_left hk 2
      _ = ((m * (2 ^ L) ^ 2 : ℕ) : ℤ) := by simp
  have hm_pow : m * (2 ^ L) ^ 2 ≤ 2 ^ (m + 2 * L + 1) := by
    have hm2 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    calc m * (2 ^ L) ^ 2
        ≤ 2 ^ m * 2 ^ (2 * L) := by
          rw [← pow_mul, mul_comm L 2]; exact Nat.mul_le_mul_right _ hm2
      _ = 2 ^ (m + 2 * L) := (pow_add 2 m (2 * L)).symm
      _ ≤ 2 ^ (m + 2 * L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hZ2 : dotProduct (intRowsOfList n m B i) (intRowsOfList n m B i) ≤
      ((2 ^ (m + 2 * L + 1) : ℕ) : ℤ) := hsumZ.trans (by exact_mod_cast hm_pow)
  exact_mod_cast hZ2

/-! ### Exactness of `gsList` -/

/-- When the rows of `B` are linearly independent over `ℝ`, `gsList n m B` computes the exact
Gram–Schmidt orthogonalization of `realRowsOfList n m B`. -/
theorem gsList_spec {n m : ℕ} {B : List (List ℤ)}
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) (j : Fin n) :
    ratToEuclidean (fun k : Fin m ↦ ((gsList n m B).getD j.val []).getD k.val 0) =
      gramSchmidt ℝ (realRowsOfList n m B) j := by
  set b := realRowsOfList n m B
  have hgs_j : (gsList n m B).getD j.val [] = gsRowList m B j.val :=
    getD_map_range_kl n (gsRowList m B) j.val [] j.isLt
  rw [hgs_j]
  set G : RatTable :=
    ⟨j.val, j.val, (List.range j.val).map fun a ↦
      (List.range j.val).map fun c ↦ (intDotList m (B.getD a []) (B.getD c []) : ℚ)⟩
  set r : List ℚ :=
    (List.range j.val).map fun a ↦ (intDotList m (B.getD a []) (B.getD j.val []) : ℚ)
  have hG_entry : ∀ a c : Fin j.val,
      G.toMatrix a c = ((dotProduct (intRowsOfList n m B (Fin.castLE j.isLt.le a))
        (intRowsOfList n m B (Fin.castLE j.isLt.le c)) : ℤ) : ℚ) := fun a c ↦ by
    change ((G.rows.getD a.val []).getD c.val 0) = _
    dsimp only [G]
    rw [getD_map_range_kl j.val _ a.val [] a.isLt, getD_map_range_kl j.val _ c.val 0 c.isLt,
      intDotList_eq_dotProduct]; rfl
  have hr_entry : ∀ a : Fin j.val,
      r.getD a.val 0 = ((dotProduct (intRowsOfList n m B (Fin.castLE j.isLt.le a))
        (intRowsOfList n m B j) : ℤ) : ℚ) := fun a ↦ by
    dsimp only [r]
    rw [getD_map_range_kl j.val _ a.val 0 a.isLt, intDotList_eq_dotProduct]; rfl
  have hG_map : G.toMatrix.map (Rat.cast : ℚ → ℝ) = Matrix.gram ℝ (b ∘ Fin.castLE j.isLt.le) := by
    ext a c
    simp only [Matrix.map_apply, Matrix.gram_apply, Function.comp_apply, hG_entry, Rat.cast_intCast]
    exact (inner_intToEuclidean_eq m _ _).symm
  have hdet_pos : 0 < (G.toMatrix.map (Rat.cast : ℚ → ℝ)).det := by
    rw [hG_map, ← gramPrefixDet_eq_det b j.isLt.le]
    exact gramPrefixDet_pos hli j.val
  have hdetQ_ne : G.toMatrix.det ≠ 0 := by
    intro h0
    have hR : (G.toMatrix.map (Rat.cast : ℚ → ℝ)).det = 0 := by
      change ((Rat.castHom ℝ).mapMatrix G.toMatrix).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    linarith
  have hex : ∃ x : Fin j.val → ℚ, G.toMatrix *ᵥ x = fun a ↦ r.getD a.val 0 := by
    refine ⟨G.toMatrix⁻¹ *ᵥ fun a ↦ r.getD a.val 0, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G.toMatrix (isUnit_iff_ne_zero.mpr hdetQ_ne),
      Matrix.one_mulVec]
  have hrat := ratSolve_spec ⟨G, r⟩
  rcases hsol : (ratSolve ⟨G, r⟩).solution with _ | cList
  · exact absurd hex (hrat.2.mp hsol)
  · obtain ⟨_, hc_eq⟩ := hrat.1 cList hsol
    set c : Fin j.val → ℚ := fun a ↦ cList.getD a.val 0
    have hvec : ratToEuclidean (fun k : Fin m ↦ (gsRowList m B j.val).getD k.val 0) =
        b j - ∑ a : Fin j.val, (c a : ℝ) • b (Fin.castLE j.isLt.le a) := by
      have hcoord : (fun k : Fin m ↦ (gsRowList m B j.val).getD k.val 0) =
          fun k : Fin m ↦ (intRowsOfList n m B j k : ℚ) -
            ∑ a : Fin j.val, c a * (intRowsOfList n m B (Fin.castLE j.isLt.le a) k : ℚ) := by
        funext k
        unfold gsRowList
        dsimp only
        rw [getD_map_range_kl m _ k.val 0 k.isLt]
        change ((B.getD j.val []).getD k.val 0 : ℚ) -
          ratListSum ((List.range j.val).map fun a ↦
            ((ratSolve ⟨G, r⟩).solution.getD (List.replicate j.val 0)).getD a 0 *
              ((B.getD a []).getD k.val 0 : ℚ)) = _
        rw [hsol, Option.getD_some, ratListSum_eq_sum, sum_map_range_rat_kl]
        rfl
      rw [hcoord, ratToEuclidean_sub_sum]
      congr 1
      · exact (intToEuclidean_eq_ratToEuclidean _).symm
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        exact (intToEuclidean_eq_ratToEuclidean _).symm
    rw [hvec]
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · rw [sub_sub_cancel_left]
      refine neg_mem (Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨Fin.castLE j.isLt.le a, Fin.mk_lt_mk.mpr a.isLt, rfl⟩
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction ?_ (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun s x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
      rintro _ ⟨i, hi, rfl⟩
      rw [real_inner_comm]
      have hilt : i.val < j.val := hi
      set a : Fin j.val := ⟨i.val, hilt⟩
      have hai : Fin.castLE j.isLt.le a = i := Fin.ext rfl
      rw [inner_sub_right, inner_sum]
      have hterm : ∀ t : Fin j.val,
          inner ℝ (b i) ((c t : ℝ) • b (Fin.castLE j.isLt.le t)) =
            (G.toMatrix a t : ℝ) * (c t : ℝ) := fun t ↦ by
        rw [inner_smul_right, ← hai, hG_entry a t, Rat.cast_intCast]
        dsimp only [b, realRowsOfList, Function.comp_apply]
        rw [inner_intToEuclidean_eq, mul_comm]
      simp_rw [hterm]
      have hbi : inner ℝ (b i) (b j) = (r.getD a.val 0 : ℝ) := by
        rw [← hai, hr_entry a, Rat.cast_intCast]
        dsimp only [b, realRowsOfList, Function.comp_apply]
        rw [inner_intToEuclidean_eq]
      rw [hbi]
      have ha_eq : ∑ t : Fin j.val, G.toMatrix a t * c t = r.getD a.val 0 := congrFun hc_eq a
      have ha_eqR : ∑ t : Fin j.val, (G.toMatrix a t : ℝ) * (c t : ℝ) = (r.getD a.val 0 : ℝ) := by
        exact_mod_cast ha_eq
      linarith

/-! ### Correctness of `reduceRowList` and `lllListFrom` -/

/-- Suffix-prefix `3/4`-LLL invariant on rows `start, …, k - 1`. -/
private def SuffixPrefixReduced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (start k : ℕ) (b : Fin n → E) : Prop :=
  (∀ i j : Fin n, start ≤ i.val → i.val < k → j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2) ∧
  (∀ i j : Fin n, start ≤ i.val → j.val < k → j.val = i.val + 1 → ExchangeCondAt (3 / 4) b i j)

private lemma intRowsOfList_set {n m : ℕ} {B : List (List ℤ)} (hlen : B.length = n)
    (k : Fin n) (v : List ℤ) :
    intRowsOfList n m (B.set k.val v) =
      Function.update (intRowsOfList n m B) k (fun c : Fin m ↦ v.getD c.val 0) := by
  funext i c; unfold intRowsOfList
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self, List.getD_eq_getElem _ [] (by simp [hlen, i.isLt]),
      List.getElem_set_self]
  · rw [Function.update_of_ne hik, List.getD_eq_getElem _ [] (by simp [hlen, i.isLt]),
      List.getElem_set_ne (fun h ↦ hik (Fin.ext h.symm)),
      List.getD_eq_getElem B [] (by omega)]

private lemma realRowsOfList_set {n m : ℕ} {B : List (List ℤ)} (hlen : B.length = n)
    (k : Fin n) (v : List ℤ) :
    realRowsOfList n m (B.set k.val v) =
      Function.update (realRowsOfList n m B) k
        (intToEuclidean fun c : Fin m ↦ v.getD c.val 0) := by
  funext i; unfold realRowsOfList; rw [Function.comp_apply, intRowsOfList_set hlen k v]
  by_cases hik : i = k <;> simp [hik]

/-- Two-sided Gram–Schmidt norm bounds from `potential b ≤ M^(n*n)` and `d_n ≤ M^n`. -/
theorem norm_sq_gramSchmidt_bounds {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (hint : HasIntegralGram b) {M : ℝ} (hM1 : 1 ≤ M)
    (hpot : potential b ≤ M ^ (n * n)) (hdn : gramPrefixDet b n ≤ M ^ n) (j : Fin n) :
    (1 : ℝ) / M ^ (n * n) ≤ ‖gramSchmidt ℝ b j‖ ^ 2 ∧
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ M ^ (n * n + n) := by
  have hd_ge1 : ∀ r ≤ n, 1 ≤ gramPrefixDet b r := fun r hr ↦ one_le_gramPrefixDet hli hint hr
  have hd_le_pot : ∀ r < n, gramPrefixDet b r ≤ potential b := fun r hr ↦ by
    unfold potential
    have hmem : r ∈ Finset.range n := Finset.mem_range.mpr hr
    rw [← Finset.mul_prod_erase _ _ hmem]
    refine le_mul_of_one_le_right (gramPrefixDet_pos hli r).le ?_
    exact Finset.one_le_prod₀ fun s hs ↦
      hd_ge1 s (Finset.mem_range.mp (Finset.mem_of_mem_erase hs)).le
  have hdj_ge1 : 1 ≤ gramPrefixDet b j.val := hd_ge1 j.val j.isLt.le
  have hdj_le : gramPrefixDet b j.val ≤ M ^ (n * n) := (hd_le_pot j.val j.isLt).trans hpot
  have hdsucc := gramPrefixDet_succ b j
  have hdsucc_le : gramPrefixDet b (j.val + 1) ≤ M ^ (n * n + n) := by
    rcases (show j.val + 1 < n ∨ j.val + 1 = n by omega) with hlt | heq
    · exact ((hd_le_pot (j.val + 1) hlt).trans hpot).trans (pow_le_pow_right₀ hM1 (by omega))
    · rw [heq]; exact hdn.trans (pow_le_pow_right₀ hM1 (by omega))
  constructor
  · rw [div_le_iff₀ (pow_pos (by linarith) _)]
    calc (1 : ℝ) ≤ gramPrefixDet b (j.val + 1) := hd_ge1 (j.val + 1) j.isLt
      _ = gramPrefixDet b j.val * ‖gramSchmidt ℝ b j‖ ^ 2 := hdsucc
      _ ≤ ‖gramSchmidt ℝ b j‖ ^ 2 * M ^ (n * n) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdj_le (sq_nonneg _)
  · exact (le_mul_of_one_le_left (sq_nonneg _) hdj_ge1).trans (hdsucc.symm.trans_le hdsucc_le)

/-- Pythagorean expansion of `‖b i‖²` in the Gram–Schmidt basis. -/
theorem norm_sq_eq_sum_gramSchmidtCoeff {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : Fin n → E) (i : Fin n) :
    ‖b i‖ ^ 2 = ‖gramSchmidt ℝ b i‖ ^ 2 +
      ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
  have hrep := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b i
  rw [← real_inner_self_eq_norm_sq, hrep, inner_add_left, inner_add_right, inner_add_right,
    sum_inner, inner_sum, inner_sum]
  have h01 : ∑ j ∈ Finset.Iio i, inner ℝ (gramSchmidt ℝ b i)
      (gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
  have h02 : ∑ j ∈ Finset.Iio i, inner ℝ (gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j)
      (gramSchmidt ℝ b i) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [real_inner_smul_left, gramSchmidt_orthogonal ℝ b (ne_of_lt (Finset.mem_Iio.mp hj)),
        mul_zero]
  have hdiag : ∑ j ∈ Finset.Iio i, ∑ l ∈ Finset.Iio i,
      inner ℝ (gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j)
        (gramSchmidtCoeff ℝ b i l • gramSchmidt ℝ b l) =
      ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · intro l _ hlj
      rw [real_inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b hlj.symm, mul_zero,
        mul_zero]
  simp only [h01, h02, add_zero, zero_add, real_inner_self_eq_norm_sq]
  simp_rw [sum_inner]
  rw [Finset.sum_comm]
  exact congrArg (‖gramSchmidt ℝ b i‖ ^ 2 + ·) hdiag

private lemma reduceRowStep_spec {n m cap : ℕ} {G : List (List ℚ)} {B : List (List ℤ)}
    (hlen : B.length = n) (hrlen : ∀ r ∈ B, r.length = m)
    (hli : LinearIndependent ℝ (realRowsOfList n m B))
    (hG : ∀ j : Fin n,
      ratToEuclidean (fun c : Fin m ↦ (G.getD j.val []).getD c.val 0) =
        gramSchmidt ℝ (realRowsOfList n m B) j)
    {k j : Fin n} (hjk : j < k)
    {M_gs M_j R_k : ℝ} (hMgs_ge1 : 1 ≤ M_gs) (hRk_ge1 : 1 ≤ R_k)
    (hgj_low : 1 / M_gs ≤ ‖gramSchmidt ℝ (realRowsOfList n m B) j‖ ^ 2)
    (hbj_le : ‖realRowsOfList n m B j‖ ≤ M_j)
    (hbk_le : ‖realRowsOfList n m B k‖ ≤ R_k)
    (hcap : (R_k + (R_k * M_gs + 1) * M_j) < (2 : ℝ) ^ cap) :
    let B' := reduceRowStep m cap G B k.val j.val
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    IsSizeStep (realRowsOfList n m B) (realRowsOfList n m B') ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    (∀ i : Fin n, i ≠ k → intRowsOfList n m B' i = intRowsOfList n m B i) ∧
    |gramSchmidtCoeff ℝ (realRowsOfList n m B') k j| ≤ 1 / 2 ∧
    (∀ l : Fin n, j < l → gramSchmidtCoeff ℝ (realRowsOfList n m B') k l =
      gramSchmidtCoeff ℝ (realRowsOfList n m B) k l) ∧
    ‖realRowsOfList n m B' k‖ ≤ R_k + (R_k * M_gs + 1) * M_j := by
  set b := realRowsOfList n m B
  set gj := G.getD j.val []
  set bk := B.getD k.val []
  set bj := B.getD j.val []
  set denom := ratDotList m gj gj
  have hgj_eq : ratToEuclidean (fun c : Fin m ↦ gj.getD c.val 0) = gramSchmidt ℝ b j := hG j
  have hgj_ne0 : gramSchmidt ℝ b j ≠ 0 := gramSchmidt_ne_zero j hli
  have hdenomR : (denom : ℝ) = ‖gramSchmidt ℝ b j‖ ^ 2 := by
    dsimp only [denom]; rw [ratDotList_eq_dotProduct, ← norm_sq_ratToEuclidean, hgj_eq]
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    have h0R : ‖gramSchmidt ℝ b j‖ ^ 2 = 0 := by rw [← hdenomR, h0, Rat.cast_zero]
    exact hgj_ne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0R))
  set μQ : ℚ := ratDotList m gj (bk.map (Int.cast : ℤ → ℚ)) / denom
  have hbk_len : bk.length = m := by
    dsimp only [bk]; rw [List.getD_eq_getElem _ _ (by omega)]
    exact hrlen _ (List.getElem_mem (by omega))
  have hbk_map : ∀ c : Fin m, (bk.map (Int.cast : ℤ → ℚ)).getD c.val 0 =
      (intRowsOfList n m B k c : ℚ) := fun c ↦ by
    have hc : c.val < bk.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_map, ← List.getD_eq_getElem _ _ hc]
    rfl
  have hμR : (μQ : ℝ) = gramSchmidtCoeff ℝ b k j := by
    dsimp only [μQ, gramSchmidtCoeff]
    rw [Rat.cast_div, hdenomR, ratDotList_eq_dotProduct]
    congr 1
    have hdot : dotProduct (fun c : Fin m ↦ gj.getD c.val 0)
        (fun c : Fin m ↦ (bk.map (Int.cast : ℤ → ℚ)).getD c.val 0) =
        dotProduct (fun c : Fin m ↦ gj.getD c.val 0)
          (fun c : Fin m ↦ (intRowsOfList n m B k c : ℚ)) :=
      Finset.sum_congr rfl fun c _ ↦ by dsimp only; rw [hbk_map c]
    rw [hdot, ← inner_ratToEuclidean, hgj_eq, ← intToEuclidean_eq_ratToEuclidean]; rfl
  set r : ℤ := ratRound μQ
  set bk' : List ℤ := (List.range m).map fun c ↦ bk.getD c 0 - r * bj.getD c 0
  have hbk'_len : bk'.length = m := by simp [bk']
  have hbk'_vec : intToEuclidean (fun c : Fin m ↦ bk'.getD c.val 0) = b k - r • b j := by
    change intToEuclidean (fun c : Fin m ↦ bk'.getD c.val 0) =
      intToEuclidean (intRowsOfList n m B k) - r • intToEuclidean (intRowsOfList n m B j)
    rw [← map_zsmul, ← map_sub]
    congr 1; funext c
    dsimp only [bk']
    rw [getD_map_range_kl m _ c.val 0 c.isLt]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rfl
  have hr_abs : |(r : ℝ)| ≤ R_k * M_gs + 1 := by
    have hround := abs_sub_ratRound_le μQ
    have hμ_abs : |(μQ : ℝ)| ≤ R_k * M_gs := by
      rw [hμR, gramSchmidtCoeff, abs_div]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ b j‖)]
      have hcs := abs_real_inner_le_norm (gramSchmidt ℝ b j) (b k)
      have hnorm_pos : 0 < ‖gramSchmidt ℝ b j‖ := norm_pos_iff.mpr hgj_ne0
      have hdiv_le : |inner ℝ (gramSchmidt ℝ b j) (b k)| / ‖gramSchmidt ℝ b j‖ ^ 2 ≤
          ‖b k‖ / ‖gramSchmidt ℝ b j‖ := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) hnorm_pos]
        nlinarith
      have hinv : 1 / ‖gramSchmidt ℝ b j‖ ≤ M_gs := by
        have hMgs_pos : 0 < M_gs := by linarith
        have h1 : 1 ≤ M_gs * ‖gramSchmidt ℝ b j‖ ^ 2 := by
          linarith [(div_le_iff₀ hMgs_pos).mp hgj_low]
        have h2 : 1 ≤ (M_gs * ‖gramSchmidt ℝ b j‖) ^ 2 := by
          have : (M_gs * ‖gramSchmidt ℝ b j‖) ^ 2 =
              M_gs * (M_gs * ‖gramSchmidt ℝ b j‖ ^ 2) := by ring
          nlinarith
        have h3 : 1 ≤ M_gs * ‖gramSchmidt ℝ b j‖ := by
          nlinarith [mul_nonneg hMgs_pos.le hnorm_pos.le]
        exact (div_le_iff₀ hnorm_pos).mpr (by linarith)
      calc |inner ℝ (gramSchmidt ℝ b j) (b k)| / ‖gramSchmidt ℝ b j‖ ^ 2
          ≤ ‖b k‖ / ‖gramSchmidt ℝ b j‖ := hdiv_le
        _ = ‖b k‖ * (1 / ‖gramSchmidt ℝ b j‖) := by ring
        _ ≤ R_k * M_gs := mul_le_mul hbk_le hinv (by positivity) (by linarith)
    have htri : |(r : ℝ)| ≤ |(μQ : ℝ)| + |(μQ : ℝ) - (r : ℝ)| := by
      have := abs_sub_le (r : ℝ) (μQ : ℝ) 0
      rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at this; exact this
    linarith
  have hbk'_norm : ‖intToEuclidean (fun c : Fin m ↦ bk'.getD c.val 0)‖ ≤
      R_k + (R_k * M_gs + 1) * M_j := by
    rw [hbk'_vec]
    calc ‖b k - r • b j‖
        ≤ ‖b k‖ + ‖r • b j‖ := norm_sub_le _ _
      _ = ‖b k‖ + |(r : ℝ)| * ‖b j‖ := by
          rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
      _ ≤ R_k + (R_k * M_gs + 1) * M_j :=
          add_le_add hbk_le (mul_le_mul hr_abs hbj_le (norm_nonneg _) (by positivity))
  have hguard : rowWithinBits cap bk' = true := by
    refine rowWithinBits_of_norm_sq_lt hbk'_len ?_
    have hpow : (2 : ℝ) ^ (2 * cap) = ((2 : ℝ) ^ cap) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hpow]
    exact pow_lt_pow_left₀ (hbk'_norm.trans_lt hcap) (norm_nonneg _) two_ne_zero
  have hstep_eq : reduceRowStep m cap G B k.val j.val = B.set k.val bk' := by
    unfold reduceRowStep
    dsimp only
    have hne' : ratDotList m (G.getD j.val []) (G.getD j.val []) ≠ 0 := hdenom_ne
    simp only [hne', decide_false, Bool.false_eq_true, ↓reduceIte]
    change (if rowWithinBits cap bk' = true then B.set k.val bk' else B) = B.set k.val bk'
    rw [hguard]; rfl
  rw [hstep_eq]
  have hb'_eq : realRowsOfList n m (B.set k.val bk') = Function.update b k (b k - r • b j) := by
    rw [realRowsOfList_set hlen k bk', hbk'_vec]
  have his : IsSizeStep b (realRowsOfList n m (B.set k.val bk')) := ⟨k, j, hjk, r, hb'_eq⟩
  have hrows_upd : intRowsOfList n m (B.set k.val bk') =
      Function.update (intRowsOfList n m B) k
        (intRowsOfList n m B k - r • intRowsOfList n m B j) := by
    rw [intRowsOfList_set hlen k bk']
    congr 1; funext c
    dsimp only [bk']
    rw [getD_map_range_kl m _ c.val 0 c.isLt]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rfl
  refine ⟨by rw [List.length_set, hlen], fun row hrow ↦ ?_, his, ?_, fun i hi ↦ ?_, ?_,
    fun l hl ↦ ?_, ?_⟩
  · rcases mem_of_mem_set_kl hrow with h1 | rfl
    · exact hrlen row h1
    · exact hbk'_len
  · rw [hrows_upd, Submodule.span_range_update_sub_smul (ne_of_lt hjk)]
  · rw [hrows_upd, Function.update_of_ne hi]
  · rw [hb'_eq, gramSchmidtCoeff_update_sub_smul b hjk,
      gramSchmidtCoeff_self ℝ (gramSchmidt_ne_zero j hli), mul_one, ← hμR]
    exact abs_sub_ratRound_le μQ
  · rw [hb'_eq, gramSchmidtCoeff_update_sub_smul b hjk,
      gramSchmidtCoeff_eq_zero_of_lt ℝ b hl, mul_zero, sub_zero]
  · rw [hb'_eq, Function.update_self, ← hbk'_vec]; exact hbk'_norm

private lemma reduceRowList_spec {n m inCap : ℕ} {G : List (List ℚ)} {B : List (List ℤ)}
    (hlen : B.length = n) (hrlen : ∀ r ∈ B, r.length = m)
    (hli : LinearIndependent ℝ (realRowsOfList n m B))
    (hG : ∀ j : Fin n,
      ratToEuclidean (fun c : Fin m ↦ (G.getD j.val []).getD c.val 0) =
        gramSchmidt ℝ (realRowsOfList n m B) j)
    (k : Fin n) {E : ℕ}
    (hgs_low : ∀ j : Fin n, 1 / (2 : ℝ) ^ E ≤ ‖gramSchmidt ℝ (realRowsOfList n m B) j‖ ^ 2)
    (hnorm_le : ∀ i : Fin n, ‖realRowsOfList n m B i‖ ≤ (2 : ℝ) ^ E)
    (hinCap : (2 * n + 2) * (E + 2) ≤ inCap) :
    let B' := reduceRowList m inCap G B k.val
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    Relation.ReflTransGen IsSizeStep (realRowsOfList n m B) (realRowsOfList n m B') ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    (∀ i : Fin n, i ≠ k → intRowsOfList n m B' i = intRowsOfList n m B i) ∧
    (∀ j : Fin n, j < k → |gramSchmidtCoeff ℝ (realRowsOfList n m B') k j| ≤ 1 / 2) := by
  have hind : ∀ t ≤ k.val,
      let Bt := (List.range t).foldl (fun acc s ↦ reduceRowStep m inCap G acc k.val (k.val - 1 -
        s)) B
      Bt.length = n ∧ (∀ r ∈ Bt, r.length = m) ∧
      Relation.ReflTransGen IsSizeStep (realRowsOfList n m B) (realRowsOfList n m Bt) ∧
      Submodule.span ℤ (Set.range (intRowsOfList n m Bt)) =
        Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
      (∀ i : Fin n, i ≠ k → intRowsOfList n m Bt i = intRowsOfList n m B i) ∧
      (∀ j : Fin n, k.val - t ≤ j.val → j < k →
        |gramSchmidtCoeff ℝ (realRowsOfList n m Bt) k j| ≤ 1 / 2) ∧
      ‖realRowsOfList n m Bt k‖ ≤ (2 : ℝ) ^ (E + t * (2 * E + 2)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨hlen, hrlen, .refl, rfl, fun _ _ ↦ rfl, fun j hj1 hj2 ↦ by
        have := Fin.lt_def.mp hj2; omega, by simpa using hnorm_le k⟩
    | succ s ih =>
      intro hs_le
      obtain ⟨hblen, hbrlen, hsteps, hspan, hother, hred, hnorm⟩ := ih (Nat.le_of_succ_le hs_le)
      set Bs := (List.range s).foldl (fun acc t' ↦ reduceRowStep m inCap G acc k.val (k.val - 1 -
        t')) B
      have hfold : (List.range (s + 1)).foldl
          (fun acc t' ↦ reduceRowStep m inCap G acc k.val (k.val - 1 - t')) B =
          reduceRowStep m inCap G Bs k.val (k.val - 1 - s) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      obtain ⟨hgs_eq, _, hli_s', _⟩ := reflTransGen_isSizeStep hsteps
      have hli_s : LinearIndependent ℝ (realRowsOfList n m Bs) := hli_s' hli
      have hGs : ∀ j : Fin n,
          ratToEuclidean (fun c : Fin m ↦ (G.getD j.val []).getD c.val 0) =
            gramSchmidt ℝ (realRowsOfList n m Bs) j := fun j ↦ by
        rw [hgs_eq]; exact hG j
      set jFin : Fin n := ⟨k.val - 1 - s, by omega⟩
      have hjk : jFin < k := Fin.mk_lt_mk.mpr (by omega)
      have hbj_eq : realRowsOfList n m Bs jFin = realRowsOfList n m B jFin := by
        unfold realRowsOfList; simp only [Function.comp_apply, hother jFin (ne_of_lt hjk)]
      have hcap_lt : (2 : ℝ) ^ (E + s * (2 * E + 2)) +
          ((2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ E + 1) * (2 : ℝ) ^ E <
          (2 : ℝ) ^ inCap := by
        have hstep_le : (2 : ℝ) ^ (E + s * (2 * E + 2)) +
            ((2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ E + 1) * (2 : ℝ) ^ E ≤
            (2 : ℝ) ^ (E + (s + 1) * (2 * E + 2)) := by
          have h1 : (2 : ℝ) ^ (E + s * (2 * E + 2)) ≤
              (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
          have h2 : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by
            have ha : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + s * (2 * E + 2)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact ha.trans h1
          have hmul : (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ E * (2 : ℝ) ^ E =
              (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by
            rw [mul_assoc, ← pow_add, show E + E = 2 * E by omega]
          have hpow : (2 : ℝ) ^ (E + (s + 1) * (2 * E + 2)) =
              4 * ((2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E)) := by
            have hexp : E + (s + 1) * (2 * E + 2) = 2 + ((E + s * (2 * E + 2)) + 2 * E) := by ring
            rw [hexp, pow_add, pow_add]; norm_num
          have hexp2 : ((2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ E + 1) * (2 : ℝ) ^ E =
              (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) + (2 : ℝ) ^ E := by
            rw [add_mul, one_mul, hmul]
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by positivity
          linarith
        have hlt_exp : E + (s + 1) * (2 * E + 2) < inCap := by
          have hs_lt : s + 1 ≤ n := by omega
          have hmul := Nat.mul_le_mul_right (2 * E + 2) hs_lt
          nlinarith
        exact hstep_le.trans_lt (pow_lt_pow_right₀ (by norm_num) hlt_exp)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := reduceRowStep_spec hblen hbrlen hli_s hGs hjk
        (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by norm_num))
        (by rw [hgs_eq]; exact hgs_low jFin)
        (by rw [hbj_eq]; exact hnorm_le jFin)
        hnorm hcap_lt
      refine ⟨h1, h2, hsteps.tail h3, h4.trans hspan, fun i hi ↦ (h5 i hi).trans (hother i hi),
        fun l hl1 hl2 ↦ ?_, ?_⟩
      · rcases (show jFin.val = l.val ∨ jFin.val < l.val by dsimp only [jFin]; omega) with heq | hlt
        · have : l = jFin := Fin.ext heq.symm; subst this; exact h6
        · rw [h7 l (Fin.mk_lt_mk.mpr hlt)]
          exact hred l (by dsimp only [jFin] at hlt; omega) hl2
      · refine h8.trans ?_
        have h1' : (2 : ℝ) ^ (E + s * (2 * E + 2)) ≤
            (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        have h2' : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) :=
          (pow_le_pow_right₀ (by norm_num) (by omega)).trans h1'
        have hmul' : (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ E * (2 : ℝ) ^ E =
            (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by
          rw [mul_assoc, ← pow_add, show E + E = 2 * E by omega]
        have hpow' : (2 : ℝ) ^ (E + (s + 1) * (2 * E + 2)) =
            4 * ((2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E)) := by
          have hexp : E + (s + 1) * (2 * E + 2) = 2 + ((E + s * (2 * E + 2)) + 2 * E) := by ring
          rw [hexp, pow_add, pow_add]; norm_num
        have hexp2 : ((2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ E + 1) * (2 : ℝ) ^ E =
            (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) + (2 : ℝ) ^ E := by
          rw [add_mul, one_mul, hmul']
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (E + s * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by positivity
        linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hind k.val le_rfl
  exact ⟨h1, h2, h3, h4, h5, fun j hj ↦ h6 j (by omega) hj⟩

private lemma realRowsOfList_swap_rows {n m : ℕ} {B : List (List ℤ)} (hlen : B.length = n)
    (i j : Fin n) (hij : i ≠ j) :
    realRowsOfList n m ((B.set i.val (B.getD j.val [])).set j.val (B.getD i.val [])) =
      realRowsOfList n m B ∘ Equiv.swap i j := by
  have hlen1 : (B.set i.val (B.getD j.val [])).length = n := by rw [List.length_set, hlen]
  funext l
  rw [realRowsOfList_set hlen1 j, realRowsOfList_set hlen i]
  by_cases hlj : l = j
  · subst hlj
    rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_right]
    rfl
  · rw [Function.update_of_ne hlj]
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_left]
      rfl
    · rw [Function.update_of_ne hli, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]

private lemma intRowsOfList_swap_rows {n m : ℕ} {B : List (List ℤ)} (hlen : B.length = n)
    (i j : Fin n) (hij : i ≠ j) :
    intRowsOfList n m ((B.set i.val (B.getD j.val [])).set j.val (B.getD i.val [])) =
      intRowsOfList n m B ∘ Equiv.swap i j := by
  have hlen1 : (B.set i.val (B.getD j.val [])).length = n := by rw [List.length_set, hlen]
  funext l c
  rw [intRowsOfList_set hlen1 j, intRowsOfList_set hlen i]
  by_cases hlj : l = j
  · subst hlj; rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_right]; rfl
  · rw [Function.update_of_ne hlj]
    by_cases hli : l = i
    · subst hli; rw [Function.update_self, Function.comp_apply, Equiv.swap_apply_left]; rfl
    · rw [Function.update_of_ne hli, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- Correctness of `lllListFrom n m B start`: preserves rows `< start`, preserves the integer
lattice and linear independence, size-reduces all rows `≥ start` against all earlier rows, and
achieves the `3/4` Lovász exchange condition on consecutive rows `≥ start`. -/
theorem lllListFrom_spec {n m : ℕ} (B : List (List ℤ)) (start : ℕ)
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) :
    let B' := lllListFrom n m B start
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    LinearIndependent ℝ (realRowsOfList n m B') ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    (∀ i : Fin n, i.val < start → intRowsOfList n m B' i = intRowsOfList n m B i) ∧
    (∀ i j : Fin n, start ≤ i.val → j < i →
      |gramSchmidtCoeff ℝ (realRowsOfList n m B') i j| ≤ 1 / 2) ∧
    (∀ i j : Fin n, start ≤ i.val → j.val = i.val + 1 →
      ExchangeCondAt (3 / 4) (realRowsOfList n m B') i j) := by
  set B₀ := normIntMat n m B
  obtain ⟨h0len, h0rlen⟩ := normIntMat_dims n m B
  have h0li : LinearIndependent ℝ (realRowsOfList n m B₀) := by
    rw [realRowsOfList_normIntMat]; exact hli
  set outCap := lllOutCap n m B₀
  set inCap := lllInCap n m B₀
  set logM := m + 2 * listMaxEntryBits B₀ + 1
  set M : ℝ := (2 : ℝ) ^ logM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have h0norm : ∀ i : Fin n, ‖realRowsOfList n m B₀ i‖ ^ 2 ≤ M :=
    norm_sq_le_two_pow_of_listMaxEntryBits h0len h0rlen
  have h0pot : potential (realRowsOfList n m B₀) ≤ M ^ (n * n) :=
    (potential_le h0norm).trans (pow_le_pow_right₀ hM1 (Nat.div_le_self _ _ |>.trans
      (Nat.mul_le_mul_left n (Nat.sub_le n 1))))
  have h0dn : gramPrefixDet (realRowsOfList n m B₀) n ≤ M ^ n := gramPrefixDet_le h0norm le_rfl
  set M_out : ℝ := ((n + 1 : ℕ) : ℝ) * M ^ (n * n + n)
  have hMout_lt : M_out < (2 : ℝ) ^ outCap := by
    have hn1 : ((n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ (n + 1) * M ^ (n * n + n) =
        (2 : ℝ) ^ (n + 1 + (n * n + n) * logM) := by
      dsimp only [M]; rw [← pow_mul, ← pow_add, mul_comm logM]
    calc M_out = ((n + 1 : ℕ) : ℝ) * M ^ (n * n + n) := rfl
      _ < (2 : ℝ) ^ (n + 1) * M ^ (n * n + n) :=
          mul_lt_mul_of_pos_right hn1 (pow_pos (by linarith) _)
      _ = (2 : ℝ) ^ (n + 1 + (n * n + n) * logM) := hpow
      _ ≤ (2 : ℝ) ^ outCap :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [outCap, lllOutCap, logM]; omega)
  have hMout_le_sq : M_out ≤ ((2 : ℝ) ^ outCap) ^ 2 := by
    have h1 : (2 : ℝ) ^ outCap ≤ ((2 : ℝ) ^ outCap) ^ 2 :=
      le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero
    linarith
  have h0norm_out : ∀ i : Fin n, ‖realRowsOfList n m B₀ i‖ ^ 2 ≤ M_out := fun i ↦ by
    have h1 : M ≤ M ^ (n * n + n) := by
      rcases eq_or_ne n 0 with rfl | hn
      · exact absurd i.isLt (Nat.not_lt_zero _)
      · exact le_self_pow₀ hM1 (by positivity)
    have h2 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc ‖realRowsOfList n m B₀ i‖ ^ 2 ≤ M := h0norm i
      _ ≤ M ^ (n * n + n) := h1
      _ ≤ ((n + 1 : ℕ) : ℝ) * M ^ (n * n + n) := le_mul_of_one_le_left (by positivity) h2
  -- Inductive loop invariant over `fuel` steps, matching `lllLoop_spec` plus uniform `M_out` bound.
  have hloop : ∀ (fuel : ℕ) (Bcur : List (List ℤ)) (k s : ℕ),
      start ≤ k →
      Bcur.length = n → (∀ r ∈ Bcur, r.length = m) →
      LinearIndependent ℝ (realRowsOfList n m Bcur) →
      Submodule.span ℤ (Set.range (intRowsOfList n m Bcur)) =
        Submodule.span ℤ (Set.range (intRowsOfList n m B₀)) →
      (∀ i : Fin n, i.val < start → intRowsOfList n m Bcur i = intRowsOfList n m B₀ i) →
      SuffixPrefixReduced start k (realRowsOfList n m Bcur) →
      potential (realRowsOfList n m Bcur) ≤ M ^ (n * n) →
      gramPrefixDet (realRowsOfList n m Bcur) n = gramPrefixDet (realRowsOfList n m B₀) n →
      (∀ i : Fin n, ‖realRowsOfList n m Bcur i‖ ^ 2 ≤ M_out) →
      potential (realRowsOfList n m Bcur) < ((4 : ℝ) / 3) ^ s →
      (n - k) + 2 * s ≤ fuel →
      let res := ((List.range fuel).foldl
        (fun st _ ↦ lllStepFrom n m start outCap inCap st) (Bcur, k)).1
      res.length = n ∧ (∀ r ∈ res, r.length = m) ∧
      LinearIndependent ℝ (realRowsOfList n m res) ∧
      Submodule.span ℤ (Set.range (intRowsOfList n m res)) =
        Submodule.span ℤ (Set.range (intRowsOfList n m B₀)) ∧
      (∀ i : Fin n, i.val < start → intRowsOfList n m res i = intRowsOfList n m B₀ i) ∧
      SuffixPrefixReduced start n (realRowsOfList n m res) := by
    intro fuel
    induction fuel with
    | zero =>
      intro Bcur k s _ hbl hbr hli_c hspan hpref hspr _ _ _ _ hfuel
      have hk_ge : n ≤ k := by omega
      refine ⟨hbl, hbr, hli_c, hspan, hpref, fun i j hi _ hji ↦ hspr.1 i j hi (by omega) hji,
        fun i j hi _ hij ↦ hspr.2 i j hi (by omega) hij⟩
    | succ f ih =>
      intro Bcur k s hsk_ge hbl hbr hli_c hspan hpref hspr hpot_le hdn_eq hnorm_c hpot_s hfuel
      have hfold_step : (List.range (f + 1)).foldl
          (fun st _ ↦ lllStepFrom n m start outCap inCap st) (Bcur, k) =
          (List.range f).foldl (fun st _ ↦ lllStepFrom n m start outCap inCap st)
            (lllStepFrom n m start outCap inCap (Bcur, k)) := by
        have hr : List.range (f + 1) = 0 :: (List.range f).map Nat.succ :=
          List.range_succ_eq_map (n := f)
        rw [hr, List.foldl_cons, List.foldl_map]
      rw [hfold_step]
      by_cases hkn : k < n
      · -- Active round at `k < n`.
        set kFin : Fin n := ⟨k, hkn⟩
        set G := gsList n m Bcur
        have hG : ∀ j : Fin n,
            ratToEuclidean (fun c : Fin m ↦ (G.getD j.val []).getD c.val 0) =
              gramSchmidt ℝ (realRowsOfList n m Bcur) j := gsList_spec hli_c
        have hgs_bds : ∀ j : Fin n,
            1 / M ^ (n * n) ≤ ‖gramSchmidt ℝ (realRowsOfList n m Bcur) j‖ ^ 2 ∧
            ‖gramSchmidt ℝ (realRowsOfList n m Bcur) j‖ ^ 2 ≤ M ^ (n * n + n) :=
          norm_sq_gramSchmidt_bounds hli_c (hasIntegralGram_realRowsOfList n m Bcur) hM1
            hpot_le (hdn_eq ▸ h0dn)
        have hgs_lowE : ∀ j : Fin n,
            1 / (2 : ℝ) ^ outCap ≤ ‖gramSchmidt ℝ (realRowsOfList n m Bcur) j‖ ^ 2 := fun j ↦ by
          have hpow_le : M ^ (n * n) ≤ (2 : ℝ) ^ outCap := by
            dsimp only [M, outCap, lllOutCap, logM]
            rw [← pow_mul, mul_comm (m + 2 * listMaxEntryBits B₀ + 1)]
            have hle_exp : n * n * (m + 2 * listMaxEntryBits B₀ + 1) ≤
                (n * n + n) * (m + 2 * listMaxEntryBits B₀ + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow_le).trans (hgs_bds j).1
        have hnormE : ∀ i : Fin n, ‖realRowsOfList n m Bcur i‖ ≤ (2 : ℝ) ^ outCap := fun i ↦ by
          have hsq := (hnorm_c i).trans hMout_le_sq
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        set B₁ := reduceRowList m inCap G Bcur k
        have hspec1 :=
          reduceRowList_spec (inCap := inCap) (E := outCap) hbl hbr hli_c hG kFin hgs_lowE hnormE
            (by dsimp only [inCap, lllInCap, outCap]; omega)
        change B₁.length = n ∧ (∀ r ∈ B₁, r.length = m) ∧
          Relation.ReflTransGen IsSizeStep (realRowsOfList n m Bcur) (realRowsOfList n m B₁) ∧
          Submodule.span ℤ (Set.range (intRowsOfList n m B₁)) =
            Submodule.span ℤ (Set.range (intRowsOfList n m Bcur)) ∧
          (∀ i : Fin n, i ≠ kFin → intRowsOfList n m B₁ i = intRowsOfList n m Bcur i) ∧
          (∀ j : Fin n, j < kFin →
            |gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin j| ≤ 1 / 2) at hspec1
        obtain ⟨h1len, h1rlen, h1steps, h1span, h1other, h1red⟩ := hspec1
        obtain ⟨h1gs_eq, h1pot_eq, h1li', _⟩ := reflTransGen_isSizeStep h1steps
        have h1li : LinearIndependent ℝ (realRowsOfList n m B₁) := h1li' hli_c
        have h1dn_eq : gramPrefixDet (realRowsOfList n m B₁) n =
            gramPrefixDet (realRowsOfList n m B₀) n := by
          rw [← hdn_eq]; unfold gramPrefixDet; simp only [h1gs_eq]
        -- Row `k` now has `|μ_{k,j}| ≤ 1/2` for all `j < k`, so `‖b₁ k‖² ≤ M_out`!
        have h1norm : ∀ i : Fin n, ‖realRowsOfList n m B₁ i‖ ^ 2 ≤ M_out := by
          intro i
          by_cases hik : i = kFin
          · subst hik
            rw [norm_sq_eq_sum_gramSchmidtCoeff]
            have hsum_le : ∑ j ∈ Finset.Iio kFin,
                gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin j ^ 2 *
                  ‖gramSchmidt ℝ (realRowsOfList n m B₁) j‖ ^ 2 ≤
                ∑ j ∈ Finset.Iio kFin, M ^ (n * n + n) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hμ2 : gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin j ^ 2 ≤ 1 := by
                have := h1red j (Finset.mem_Iio.mp hj)
                nlinarith [sq_abs (gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin j),
                  abs_nonneg (gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin j)]
              have hgj : ‖gramSchmidt ℝ (realRowsOfList n m B₁) j‖ ^ 2 ≤ M ^ (n * n + n) := by
                rw [h1gs_eq]; exact (hgs_bds j).2
              calc gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin j ^ 2 *
                    ‖gramSchmidt ℝ (realRowsOfList n m B₁) j‖ ^ 2
                  ≤ 1 * ‖gramSchmidt ℝ (realRowsOfList n m B₁) j‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right hμ2 (sq_nonneg _)
                _ = ‖gramSchmidt ℝ (realRowsOfList n m B₁) j‖ ^ 2 := one_mul _
                _ ≤ M ^ (n * n + n) := hgj
            have hcard : (Finset.Iio kFin).card ≤ n :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
            have hgk : ‖gramSchmidt ℝ (realRowsOfList n m B₁) kFin‖ ^ 2 ≤ M ^ (n * n + n) := by
              rw [h1gs_eq]; exact (hgs_bds kFin).2
            have hsum2 : ∑ _j ∈ Finset.Iio kFin, M ^ (n * n + n) ≤ (n : ℝ) * M ^ (n * n + n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            dsimp only [M_out]; push_cast; linarith
          · have heq : realRowsOfList n m B₁ i = realRowsOfList n m Bcur i := by
              unfold realRowsOfList; simp only [Function.comp_apply, h1other i hik]
            rw [heq]; exact hnorm_c i
        have h1guard : matWithinBits outCap B₁ = true := by
          unfold matWithinBits; rw [List.all_eq_true]
          intro row hrow
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
          have hilt : i < n := by omega
          refine rowWithinBits_of_norm_sq_lt (h1rlen _ hrow) ?_
          have hvec : (fun c : Fin m ↦ B₁[i].getD c.val 0) = intRowsOfList n m B₁ ⟨i, hilt⟩ := by
            funext c; unfold intRowsOfList; rw [List.getD_eq_getElem _ _ hi]
          rw [hvec]
          exact (h1norm ⟨i, hilt⟩).trans_lt (hMout_lt.trans_le
            (pow_le_pow_right₀ (by norm_num) (by omega)))
        -- For rows `i < k`, `B₁` agrees with `Bcur` and has the same Gram–Schmidt vectors.
        have h1coeff_lt : ∀ i j : Fin n, i.val < k →
            gramSchmidtCoeff ℝ (realRowsOfList n m B₁) i j =
              gramSchmidtCoeff ℝ (realRowsOfList n m Bcur) i j := fun i j hi ↦ by
          have hne : i ≠ kFin := fun h ↦ by subst h; dsimp only [kFin] at hi; omega
          have hbi : realRowsOfList n m B₁ i = realRowsOfList n m Bcur i := by
            unfold realRowsOfList; simp only [Function.comp_apply, h1other i hne]
          simp only [gramSchmidtCoeff, h1gs_eq, hbi]
        have h1spr_k : SuffixPrefixReduced start k (realRowsOfList n m B₁) := by
          refine ⟨fun i j hi1 hi2 hji ↦ ?_, fun i j hi1 hj2 hij ↦ ?_⟩
          · rw [h1coeff_lt i j hi2]; exact hspr.1 i j hi1 hi2 hji
          · unfold ExchangeCondAt
            rw [h1gs_eq, h1coeff_lt j i hj2]
            exact hspr.2 i j hi1 hj2 hij
        by_cases hsk : start < k
        · -- Test Lovász condition at `(k - 1, k)`.
          set km1 : Fin n := ⟨k - 1, by omega⟩
          set gkm1 := G.getD (k - 1) []
          set gk := G.getD k []
          set nkm1 := ratDotList m gkm1 gkm1
          set nk := ratDotList m gk gk
          have hnkm1R : (nkm1 : ℝ) = ‖gramSchmidt ℝ (realRowsOfList n m B₁) km1‖ ^ 2 := by
            dsimp only [nkm1]; rw [ratDotList_eq_dotProduct, ← norm_sq_ratToEuclidean, hG km1,
              h1gs_eq]
          have hnkR : (nk : ℝ) = ‖gramSchmidt ℝ (realRowsOfList n m B₁) kFin‖ ^ 2 := by
            dsimp only [nk]; rw [ratDotList_eq_dotProduct, ← norm_sq_ratToEuclidean, hG kFin,
              h1gs_eq]
          have hnkm1_ne : nkm1 ≠ 0 := by
            intro h0
            have h0R : ‖gramSchmidt ℝ (realRowsOfList n m B₁) km1‖ ^ 2 = 0 := by
              rw [← hnkm1R, h0, Rat.cast_zero]
            exact gramSchmidt_ne_zero km1 h1li (norm_eq_zero.mp (sq_eq_zero_iff.mp h0R))
          set μQ : ℚ := ratDotList m gkm1 ((B₁.getD k []).map (Int.cast : ℤ → ℚ)) / nkm1
          have hμR : (μQ : ℝ) = gramSchmidtCoeff ℝ (realRowsOfList n m B₁) kFin km1 := by
            dsimp only [μQ, gramSchmidtCoeff]
            rw [Rat.cast_div, hnkm1R, ratDotList_eq_dotProduct]
            congr 1
            have hb1k_len : (B₁.getD k []).length = m := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact h1rlen _ (List.getElem_mem (by omega))
            have hdot : dotProduct (fun c : Fin m ↦ gkm1.getD c.val 0)
                (fun c : Fin m ↦ ((B₁.getD k []).map (Int.cast : ℤ → ℚ)).getD c.val 0) =
                dotProduct (fun c : Fin m ↦ gkm1.getD c.val 0)
                  (fun c : Fin m ↦ (intRowsOfList n m B₁ kFin c : ℚ)) :=
              Finset.sum_congr rfl fun c _ ↦ by
                have hc : c.val < (B₁.getD k []).length := by omega
                dsimp only
                rw [List.getD_eq_getElem ((B₁.getD k []).map (Int.cast : ℤ → ℚ)) 0
                    (by rw [List.length_map]; exact hc),
                  List.getElem_map, ← List.getD_eq_getElem (B₁.getD k []) 0 hc]; rfl
            rw [hdot, ← inner_ratToEuclidean, hG km1, h1gs_eq, ← intToEuclidean_eq_ratToEuclidean]
            rfl
          have hex_iff : (3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1 ↔
              ExchangeCondAt (3 / 4) (realRowsOfList n m B₁) km1 kFin := by
            unfold ExchangeCondAt
            rw [norm_sq_gramSchmidt_add_smul _ (Fin.mk_lt_mk.mpr (by omega)), ← hnkm1R, ← hnkR,
              ← hμR, sq]
            constructor <;> intro h
            · have hR : ((3 / 4 * nkm1 : ℚ) : ℝ) ≤ ((nk + μQ * μQ * nkm1 : ℚ) : ℝ) :=
                Rat.cast_le.mpr h
              simpa using hR
            · have hR : ((3 / 4 * nkm1 : ℚ) : ℝ) ≤ ((nk + μQ * μQ * nkm1 : ℚ) : ℝ) := by
                simpa using h
              exact Rat.cast_le.mp hR
          by_cases hex : (3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1
          · -- Lovász holds: advance `k → k + 1`.
            have hstep_val : lllStepFrom n m start outCap inCap (Bcur, k) = (B₁, k + 1) := by
              unfold lllStepFrom
              dsimp only
              simp only [hkn, hsk, decide_true, ↓reduceIte]
              have hne' : ratDotList m ((gsList n m Bcur).getD (k - 1) [])
                  ((gsList n m Bcur).getD (k - 1) []) ≠ 0 := hnkm1_ne
              simp only [hne', decide_false, Bool.false_eq_true, ↓reduceIte]
              have hhex : decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1) = true :=
                decide_eq_true hex
              change (if matWithinBits outCap
                  (if decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1)
                    then (B₁, k + 1)
                    else ((B₁.set (k - 1) (B₁.getD k [])).set k (B₁.getD (k - 1) []), k - 1)).1
                  = true
                then (if decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1)
                    then (B₁, k + 1)
                    else ((B₁.set (k - 1) (B₁.getD k [])).set k (B₁.getD (k - 1) []), k - 1))
                else (Bcur, k)) = (B₁, k + 1)
              simp only [hhex, ↓reduceIte, h1guard]
            rw [hstep_val]
            refine ih B₁ (k + 1) s (by omega) h1len h1rlen h1li (h1span.trans hspan)
              (fun i hi ↦
                (h1other i (fun h ↦ by subst h; dsimp only [kFin] at hi; omega)).trans (hpref i hi))
              ⟨fun i j hi1 hi2 hji ↦ ?_, fun i j hi1 hj2 hij ↦ ?_⟩
              (h1pot_eq ▸ hpot_le) h1dn_eq h1norm (h1pot_eq ▸ hpot_s) (by omega)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | heq
              · exact h1spr_k.1 i j hi1 hlt hji
              · have : i = kFin := Fin.ext heq; subst this; exact h1red j hji
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | heq
              · exact h1spr_k.2 i j hi1 hlt hij
              · have hj' : j = kFin := Fin.ext heq
                have hi' : i = km1 := Fin.ext (by dsimp only [km1]; omega)
                subst hj'; subst hi'; exact hex_iff.mp hex
          · -- Lovász fails: swap `k - 1` and `k`, step back `k → k - 1`, potential drops `< 3/4`.
            set B₂ := (B₁.set (k - 1) (B₁.getD k [])).set k (B₁.getD (k - 1) [])
            have h2len : B₂.length = n := by simp [B₂, h1len]
            have h2rlen : ∀ r ∈ B₂, r.length = m := fun r hr ↦ by
              rcases mem_of_mem_set_kl hr with h1 | rfl
              · rcases mem_of_mem_set_kl h1 with h2 | rfl
                · exact h1rlen r h2
                · rw [List.getD_eq_getElem _ _ (by omega)]
                  exact h1rlen _ (List.getElem_mem (by omega))
              · rw [List.getD_eq_getElem _ _ (by omega)]
                exact h1rlen _ (List.getElem_mem (by omega))
            have h2guard : matWithinBits outCap B₂ = true := by
              unfold matWithinBits; rw [List.all_eq_true]
              intro r hr
              have h1all : ∀ row ∈ B₁, rowWithinBits outCap row = true :=
                List.all_eq_true.mp h1guard
              rcases mem_of_mem_set_kl hr with h1 | rfl
              · rcases mem_of_mem_set_kl h1 with h2 | rfl
                · exact h1all r h2
                · rw [List.getD_eq_getElem _ _ (by omega)]
                  exact h1all _ (List.getElem_mem (by omega))
              · rw [List.getD_eq_getElem _ _ (by omega)]
                exact h1all _ (List.getElem_mem (by omega))
            have hstep_val : lllStepFrom n m start outCap inCap (Bcur, k) = (B₂, k - 1) := by
              unfold lllStepFrom
              dsimp only
              simp only [hkn, hsk, decide_true, ↓reduceIte]
              have hne' : ratDotList m ((gsList n m Bcur).getD (k - 1) [])
                  ((gsList n m Bcur).getD (k - 1) []) ≠ 0 := hnkm1_ne
              simp only [hne', decide_false, Bool.false_eq_true, ↓reduceIte]
              have hhex : decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1) = false :=
                decide_eq_false hex
              change (if matWithinBits outCap
                  (if decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1)
                    then (B₁, k + 1) else (B₂, k - 1)).1 = true
                then (if decide ((3 : ℚ) / 4 * nkm1 ≤ nk + μQ * μQ * nkm1)
                    then (B₁, k + 1) else (B₂, k - 1))
                else (Bcur, k)) = (B₂, k - 1)
              simp only [hhex, Bool.false_eq_true, ↓reduceIte, h2guard]
            rw [hstep_val]
            have hne_km1 : km1 ≠ kFin := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
            have h2real : realRowsOfList n m B₂ = realRowsOfList n m B₁ ∘ Equiv.swap km1 kFin :=
              realRowsOfList_swap_rows h1len km1 kFin hne_km1
            have h2int : intRowsOfList n m B₂ = intRowsOfList n m B₁ ∘ Equiv.swap km1 kFin :=
              intRowsOfList_swap_rows h1len km1 kFin hne_km1
            have hswap : IsSwapStep (3 / 4) (realRowsOfList n m B₁) (realRowsOfList n m B₂) :=
              ⟨km1, kFin, by dsimp only [km1, kFin]; omega, mt hex_iff.mpr hex, h2real⟩
            have hpot_drop : potential (realRowsOfList n m B₂) <
                (3 / 4 : ℝ) * potential (realRowsOfList n m B₁) := hswap.potential_lt h1li
            have hpot_ge1 : 1 ≤ potential (realRowsOfList n m B₁) :=
              one_le_potential h1li (hasIntegralGram_realRowsOfList n m B₁)
            obtain _ | s' := s
            · rw [pow_zero, ← h1pot_eq] at hpot_s; linarith
            have hpot_s' : potential (realRowsOfList n m B₂) < ((4 : ℝ) / 3) ^ s' := by
              calc potential (realRowsOfList n m B₂)
                  < (3 / 4 : ℝ) * potential (realRowsOfList n m B₁) := hpot_drop
                _ = (3 / 4 : ℝ) * potential (realRowsOfList n m Bcur) := by rw [h1pot_eq]
                _ < (3 / 4 : ℝ) * ((4 : ℝ) / 3) ^ (s' + 1) :=
                    mul_lt_mul_of_pos_left hpot_s (by norm_num)
                _ = ((4 : ℝ) / 3) ^ s' := by rw [pow_succ]; ring
            have h2dn : gramPrefixDet (realRowsOfList n m B₂) n =
                gramPrefixDet (realRowsOfList n m B₀) n := by
              rw [← h1dn_eq, h2real]
              exact gramPrefixDet_swap_of_lt (by dsimp only [km1, kFin]; omega) hkn le_rfl
            have h2span : Submodule.span ℤ (Set.range (intRowsOfList n m B₂)) =
                Submodule.span ℤ (Set.range (intRowsOfList n m B₀)) := by
              rw [h2int, Set.range_comp, (Equiv.swap km1 kFin).range_eq_univ, Set.image_univ,
                h1span, hspan]
            have h2spr : SuffixPrefixReduced start (k - 1) (realRowsOfList n m B₂) := by
              have hgs_lt : ∀ i : Fin n, i.val < k - 1 →
                  gramSchmidt ℝ (realRowsOfList n m B₂) i =
                    gramSchmidt ℝ (realRowsOfList n m B₁) i := fun i hi ↦ by
                rw [h2real]
                exact gramSchmidt_swap_of_lt (by dsimp only [km1, kFin]; omega)
                  (Fin.mk_lt_mk.mpr hi)
              have hrow_lt : ∀ i : Fin n, i.val < k - 1 →
                  realRowsOfList n m B₂ i = realRowsOfList n m B₁ i := fun i hi ↦ by
                rw [h2real, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
                  (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hi))
                  (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)))]
              refine ⟨fun i j hi1 hi2 hji ↦ ?_, fun i j hi1 hj2 hij ↦ ?_⟩
              · have hj2 : j.val < k - 1 := by have := Fin.lt_def.mp hji; omega
                have hc : gramSchmidtCoeff ℝ (realRowsOfList n m B₂) i j =
                    gramSchmidtCoeff ℝ (realRowsOfList n m B₁) i j := by
                  simp only [gramSchmidtCoeff, hgs_lt j hj2, hrow_lt i hi2]
                rw [hc]; exact h1spr_k.1 i j hi1 (by omega) hji
              · have hi2 : i.val < k - 1 := by omega
                have hc : gramSchmidtCoeff ℝ (realRowsOfList n m B₂) j i =
                    gramSchmidtCoeff ℝ (realRowsOfList n m B₁) j i := by
                  simp only [gramSchmidtCoeff, hgs_lt i hi2, hrow_lt j hj2]
                unfold ExchangeCondAt
                rw [hgs_lt i hi2, hgs_lt j hj2, hc]
                exact h1spr_k.2 i j hi1 (by omega) hij
            refine ih B₂ (k - 1) s' (by omega) h2len h2rlen (hswap.linearIndependent h1li) h2span
              (fun i hi ↦ ?_) h2spr (by linarith [h1pot_eq ▸ hpot_le]) h2dn
              (fun i ↦ by rw [h2real, Function.comp_apply]; exact h1norm _) hpot_s' (by omega)
            rw [h2int, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
              (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp only [km1]; omega)))
              (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp only [kFin]; omega)))]
            exact (h1other i (fun h ↦ by subst h; dsimp only [kFin] at hi; omega)).trans
              (hpref i hi)
        · -- `k = start`: size-reduce row `start` against rows `< start`, advance to `start + 1`.
          have hstep_val : lllStepFrom n m start outCap inCap (Bcur, k) = (B₁, k + 1) := by
            unfold lllStepFrom
            dsimp only
            simp only [hkn, hsk, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
            change (if matWithinBits outCap B₁ = true then (B₁, k + 1) else (Bcur, k)) = (B₁, k + 1)
            rw [h1guard]; rfl
          rw [hstep_val]
          have hks_eq : ∀ i : Fin n, i.val < start →
              intRowsOfList n m B₁ i = intRowsOfList n m B₀ i := fun i hi ↦
            (h1other i (fun h ↦ by subst h; dsimp only [kFin] at hi; omega)).trans (hpref i hi)
          refine ih B₁ (k + 1) s (by omega) h1len h1rlen h1li (h1span.trans hspan) hks_eq
            ⟨fun i j hi1 hi2 hji ↦ ?_, fun i j hi1 hj2 hij ↦ ?_⟩
            (h1pot_eq ▸ hpot_le) h1dn_eq h1norm (h1pot_eq ▸ hpot_s) (by omega)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hlt | heq
            · exact h1spr_k.1 i j hi1 hlt hji
            · have : i = kFin := Fin.ext heq; subst this; exact h1red j hji
          · omega
      · -- `k ≥ n`: fixed point, already fully reduced!
        have hstep_fix : lllStepFrom n m start outCap inCap (Bcur, k) = (Bcur, k) := by
          unfold lllStepFrom; dsimp only; simp [hkn]
        have hfixed : ∀ t : ℕ, (List.range t).foldl
            (fun st _ ↦ lllStepFrom n m start outCap inCap st) (Bcur, k) = (Bcur, k) := by
          intro t
          induction t with
          | zero => rfl
          | succ u ihu =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihu, hstep_fix]
        rw [hstep_fix, hfixed f]
        refine ⟨hbl, hbr, hli_c, hspan, hpref, fun i j hi _ hji ↦ hspr.1 i j hi (by omega) hji,
          fun i j hi _ hij ↦ hspr.2 i j hi (by omega) hij⟩
  -- Apply `hloop` starting from `(B₀, start)` with `s = 3 * logM * n * n + 1`.
  set s0 := 3 * logM * n * n + 1
  have hpot_lt_s0 : potential (realRowsOfList n m B₀) < ((4 : ℝ) / 3) ^ s0 := by
    have h43_cube : (2 : ℝ) ≤ ((4 : ℝ) / 3) ^ 3 := by norm_num
    calc potential (realRowsOfList n m B₀)
        ≤ M ^ (n * n) := h0pot
      _ = (2 : ℝ) ^ (logM * (n * n)) := by dsimp only [M]; rw [← pow_mul]
      _ ≤ (((4 : ℝ) / 3) ^ 3) ^ (logM * (n * n)) := pow_le_pow_left₀ zero_le_two h43_cube _
      _ = ((4 : ℝ) / 3) ^ (3 * logM * n * n) := by rw [← pow_mul]; ring_nf
      _ < ((4 : ℝ) / 3) ^ s0 := pow_lt_pow_right₀ (by norm_num) (by dsimp only [s0]; omega)
  have hspr0 : SuffixPrefixReduced start start (realRowsOfList n m B₀) :=
    ⟨fun _ _ h1 h2 _ ↦ by omega, fun _ _ h1 h2 h3 ↦ by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hloop (lllBudget n m B₀) B₀ start s0 le_rfl h0len h0rlen
    h0li rfl (fun _ _ ↦ rfl) hspr0 h0pot rfl h0norm_out hpot_lt_s0
    (by dsimp only [lllBudget, s0, logM]; omega)
  refine ⟨h1, h2, h3, ?_, fun i hi ↦ ?_, fun i j hi hji ↦ h6 i j hi i.isLt hji,
    fun i j hi hij ↦ h7 i j hi j.isLt hij⟩
  · unfold lllListFrom; dsimp only; rw [h4, intRowsOfList_normIntMat]
  · unfold lllListFrom; dsimp only; rw [h5 i hi, intRowsOfList_normIntMat]

end CorrectnessProofs

end Papers.arxiv_2409_03681
