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

public import Papers.arxiv_2409_03681.KannanHKZInsert
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-Radix Sphere Enumeration for Kannan HKZ and Lenstra–Kannan Branching

This module implements the streaming mixed-radix Gram–Schmidt enumeration shared by:

1. **Kannan's `SelectBasis` (`hkzSelect`)**: enumerates all integer suffix combinations
   `z[start .. n - 1]` with `‖π_start(∑ z_s b_s)‖² ≤ ‖b*_start‖²` via `Cslib.GenericRAM.IndexFold`
   in polynomial space and inserts the shortest nonzero projected vector at row `start` via
   `insertPrimitiveVec`.
2. **Lenstra–Kannan branching (Theorem 4)**: reuses `decodeMixedRadix` to enumerate all integer
   coordinates `z[j₀ .. d - 1]` of the rounded polytope around target center `tCoord` in
   `≤ (16 * d ^ 4) ^ (d - j₀)` children.

## Main definitions

* `Papers.arxiv_2409_03681.gsNormSqList`, `Papers.arxiv_2409_03681.gsMuList`:
  rational Gram–Schmidt squared norms and upper-triangular coefficients.
* `Papers.arxiv_2409_03681.sphereRadList`, `Papers.arxiv_2409_03681.sphereBoxCount`:
  mixed-radix coordinate half-widths and total box cardinality.
* `Papers.arxiv_2409_03681.decodeMixedRadix`: top-down mixed-radix integer-coordinate decoder.
* `Papers.arxiv_2409_03681.projNormSqList`, `Papers.arxiv_2409_03681.isSuffixNonzero`,
  `Papers.arxiv_2409_03681.sphereEnumShortest`, `Papers.arxiv_2409_03681.sphereEnumInsert`:
  streaming shortest projected vector enumeration and unimodular insertion.

## Main results

* `Papers.arxiv_2409_03681.decodeMixedRadix_surj`: every integer vector inside the projected
  ellipsoid of squared radius `Rsq` around `tCoord` is hit by some index `< sphereBoxCount`.
* `Papers.arxiv_2409_03681.sphereEnumShortest_spec`: exact optimality of `sphereEnumShortest`.
* `Papers.arxiv_2409_03681.sphereEnumInsert_spec`: `sphereEnumInsert` produces a unimodularly
  equivalent basis fixing rows `< start` whose `b'*_start` is shortest in `π_start(L)`.
* `Papers.arxiv_2409_03681.sphereBoxCount_hkz_step_le`: enumeration cardinality bound
  `≤ (16 * n) ^ (n - start)` under the Kannan Lovász exit condition.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix Cslib.Algorithms.LatticeReduction InnerProductSpace Cslib.GenericRAM

private lemma sum_map_range_rat_ke (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ t : Fin n, f t.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

section RationalGSTables

/-- Rational Gram–Schmidt squared norms `‖b*_r‖²` for `r = 0, …, n - 1`. -/
@[expose] def gsNormSqList (n m : ℕ) (G : List (List ℚ)) : List ℚ :=
  (List.range n).map fun r ↦ ratDotList m (G.getD r []) (G.getD r [])

/-- Length of `gsNormSqList n m G` is `n`. -/
theorem gsNormSqList_length (n m : ℕ) (G : List (List ℚ)) :
    (gsNormSqList n m G).length = n := by
  simp [gsNormSqList]

/-- Rational Gram–Schmidt coefficient matrix `μ_{s, r} = ⟨b_s, b*_r⟩ / ‖b*_r‖²`. -/
@[expose] def gsMuList (n m : ℕ) (B : List (List ℤ)) (G : List (List ℚ)) : List (List ℚ) :=
  (List.range n).map fun s ↦
    (List.range n).map fun r ↦
      let gr := G.getD r []
      let d := ratDotList m gr gr
      if decide (d = 0) then 0
      else ratDotList m ((B.getD s []).map (Int.cast : ℤ → ℚ)) gr / d

/-- `gsNormSqList` matches `‖gramSchmidt ℝ b r‖ ^ 2`. -/
theorem gsNormSqList_spec {n m : ℕ} {B : List (List ℤ)}
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) (r : Fin n) :
    (((gsNormSqList n m (gsList n m B)).getD r.val 0 : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (realRowsOfList n m B) r‖ ^ 2 := by
  unfold gsNormSqList
  rw [getD_map_range_kl n _ r.val 0 r.isLt, ratDotList_eq_dotProduct]
  have hgs := gsList_spec hli r
  rw [← real_inner_self_eq_norm_sq, ← hgs, inner_ratToEuclidean]

/-- `gsMuList` matches `gramSchmidtCoeff ℝ b s r`. -/
theorem gsMuList_spec {n m : ℕ} {B : List (List ℤ)}
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) (s r : Fin n) :
    ((((gsMuList n m B (gsList n m B)).getD s.val []).getD r.val 0 : ℚ) : ℝ) =
      gramSchmidtCoeff ℝ (realRowsOfList n m B) s r := by
  unfold gsMuList
  rw [getD_map_range_kl n _ s.val [] s.isLt, getD_map_range_kl n _ r.val 0 r.isLt]
  set G := gsList n m B
  set gr := G.getD r.val []
  set d := ratDotList m gr gr
  have hd_eq : (d : ℝ) = ‖gramSchmidt ℝ (realRowsOfList n m B) r‖ ^ 2 := by
    have := gsNormSqList_spec hli r
    unfold gsNormSqList at this
    rwa [getD_map_range_kl n _ r.val 0 r.isLt] at this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    rw [hd_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero] at hd_pos; exact lt_irrefl 0 hd_pos
  change ((if decide (d = 0) then 0
      else ratDotList m ((B.getD s.val []).map (Int.cast : ℤ → ℚ)) gr / d : ℚ) : ℝ) = _
  simp only [hd_ne, decide_false, Bool.false_eq_true, ↓reduceIte, Rat.cast_div]
  have hnum_eq :
      ((ratDotList m ((B.getD s.val []).map (Int.cast : ℤ → ℚ)) gr : ℚ) : ℝ) =
        inner ℝ (gramSchmidt ℝ (realRowsOfList n m B) r) (realRowsOfList n m B s) := by
    rw [ratDotList_eq_dotProduct]
    have hgs := gsList_spec hli r
    have hbs : realRowsOfList n m B s =
        ratToEuclidean (fun k : Fin m ↦
          (((B.getD s.val []).map (Int.cast : ℤ → ℚ)).getD k.val 0)) := by
      rw [realRowsOfList_apply, intToEuclidean_eq_ratToEuclidean]
      congr 1; ext k; rw [intRowsOfList_apply]
      by_cases hk : k.val < (B.getD s.val []).length
      · rw [List.getD_eq_getElem (B.getD s.val []) 0 hk,
          List.getD_eq_getElem ((B.getD s.val []).map (Int.cast : ℤ → ℚ)) 0
            (by rw [List.length_map]; exact hk),
          List.getElem_map]
      · rw [List.getD_eq_default (B.getD s.val []) 0 (Nat.le_of_not_lt hk),
          List.getD_eq_default ((B.getD s.val []).map (Int.cast : ℤ → ℚ)) 0
            (by rw [List.length_map]; exact Nat.le_of_not_lt hk)]
        simp
    rw [← hgs, hbs, inner_ratToEuclidean, dotProduct_comm]
  rw [hnum_eq, hd_eq, gramSchmidtCoeff]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

end RationalGSTables

section MixedRadixDecoder

/-- Mixed-radix half-widths `r_j = sphereRadius Rsq lamSq[start + j]` for
`j = 0, …, n - start - 1`. -/
@[expose] def sphereRadList (n start : ℕ) (lamSq : List ℚ) (Rsq : ℚ) : List ℕ :=
  (List.range (n - start)).map fun j ↦ sphereRadius Rsq (lamSq.getD (start + j) 0)

/-- Length of `sphereRadList n start lamSq Rsq` is `n - start`. -/
theorem sphereRadList_length (n start : ℕ) (lamSq : List ℚ) (Rsq : ℚ) :
    (sphereRadList n start lamSq Rsq).length = n - start := by
  simp [sphereRadList]

/-- Total mixed-radix box cardinality `∏ r ∈ rad, (2 * r + 1)`. -/
@[expose] def sphereBoxCount (rad : List ℕ) : ℕ :=
  rad.foldl (fun acc r ↦ acc * (2 * r + 1)) 1

private lemma foldl_mul_init (rad : List ℕ) (init : ℕ) :
    rad.foldl (fun acc r ↦ acc * (2 * r + 1)) init =
      init * rad.foldl (fun acc r ↦ acc * (2 * r + 1)) 1 := by
  induction rad generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * (2 * hd + 1)), ih (2 * hd + 1), mul_assoc]

/-- `sphereBoxCount rad` equals the finite product `∏ j : Fin rad.length, (2 * rad[j] + 1)`. -/
theorem sphereBoxCount_eq_prod (rad : List ℕ) :
    sphereBoxCount rad = ∏ j : Fin rad.length, (2 * rad[j] + 1) := by
  unfold sphereBoxCount
  induction rad with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, one_mul, List.length_cons, Fin.prod_univ_succ]
    rw [foldl_mul_init, ih]; rfl

/-- `sphereBoxCount rad` is always at least `1`. -/
theorem sphereBoxCount_pos (rad : List ℕ) : 1 ≤ sphereBoxCount rad := by
  rw [sphereBoxCount_eq_prod]
  exact Finset.one_le_prod fun j _ ↦ by omega

/-- Single top-down mixed-radix decoding step setting coordinate `s = n - 1 - step`. -/
@[expose] def decodeMixedRadixStep (n start : ℕ) (mu : List (List ℚ)) (tCoord : List ℚ)
    (rad : List ℕ) (st : ℕ × List ℤ) (step : ℕ) : ℕ × List ℤ :=
  let s := n - 1 - step
  let j := s - start
  let rj := rad.getD j 0
  let base := 2 * rj + 1
  let digit := st.1 % base
  let rem' := st.1 / base
  let shift : ℚ := ratListSum ((List.range n).map fun u ↦
    if decide (s < u) then ((mu.getD u []).getD s 0) * ((st.2.getD u 0 : ℤ) : ℚ) else 0)
  let center : ℚ := tCoord.getD s 0 - shift
  let zs : ℤ := ratRound center + (digit : ℤ) - (rj : ℤ)
  (rem', st.2.set s zs)

/-- Explicit state update formula for `decodeMixedRadixStep`. -/
theorem decodeMixedRadixStep_eq (n start : ℕ) (mu : List (List ℚ)) (tCoord : List ℚ)
    (rad : List ℕ) (st : ℕ × List ℤ) (step : ℕ) :
    let s := n - 1 - step
    let rj := rad.getD (s - start) 0
    let base := 2 * rj + 1
    let shift : ℚ := ratListSum ((List.range n).map fun u ↦
      if decide (s < u) then ((mu.getD u []).getD s 0) * ((st.2.getD u 0 : ℤ) : ℚ) else 0)
    decodeMixedRadixStep n start mu tCoord rad st step =
      (st.1 / base, st.2.set s (ratRound (tCoord.getD s 0 - shift) + (st.1 % base : ℤ) -
        (rj : ℤ))) := rfl

/-- Top-down mixed-radix decoder mapping an index `idx : ℕ` into an integer suffix vector of
length `n` (with zeros at indices `< start`). -/
@[expose] def decodeMixedRadix (n start : ℕ) (mu : List (List ℚ)) (tCoord : List ℚ)
    (rad : List ℕ) (idx : ℕ) : List ℤ :=
  ((List.range (n - start)).foldl
    (decodeMixedRadixStep n start mu tCoord rad) (idx, List.replicate n 0)).2

/-- Fold characterization of `decodeMixedRadix`. -/
theorem decodeMixedRadix_eq (n start : ℕ) (mu : List (List ℚ)) (tCoord : List ℚ)
    (rad : List ℕ) (idx : ℕ) :
    decodeMixedRadix n start mu tCoord rad idx =
      ((List.range (n - start)).foldl
        (decodeMixedRadixStep n start mu tCoord rad) (idx, List.replicate n 0)).2 := rfl

/-- `decodeMixedRadix` always returns a list of length `n` that is zero on indices `< start`. -/
theorem decodeMixedRadix_length_and_prefix (n start : ℕ) (mu : List (List ℚ)) (tCoord : List ℚ)
    (rad : List ℕ) (idx : ℕ) :
    (decodeMixedRadix n start mu tCoord rad idx).length = n ∧
    ∀ i : ℕ, i < start → (decodeMixedRadix n start mu tCoord rad idx).getD i 0 = 0 := by
  unfold decodeMixedRadix
  have hfold : ∀ k : ℕ, k ≤ n - start →
      let z := ((List.range k).foldl
        (decodeMixedRadixStep n start mu tCoord rad) (idx, List.replicate n 0)).2
      z.length = n ∧ ∀ i : ℕ, i < start → z.getD i 0 = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, List.length_replicate, true_and]
      intro i _
      by_cases hi : i < n
      · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hpref⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl
        (decodeMixedRadixStep n start mu tCoord rad) (idx, List.replicate n 0)
      unfold decodeMixedRadixStep; dsimp only
      refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
      have hne : n - 1 - k ≠ i := by omega
      by_cases hin : i < n
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hin]), List.getElem_set_ne hne,
          ← List.getD_eq_getElem st.2 0 (by omega)]
        exact hpref i hi
      · rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]
  exact hfold (n - start) le_rfl

/-- **Completeness of mixed-radix sphere decoding (`decodeMixedRadix_surj`)**: every integer vector
`z : Fin n → ℤ` lying inside the projected ellipsoid of squared radius `Rsq` around `tCoord`
is recovered identically on `start .. n - 1` by some index `idx < sphereBoxCount`. -/
theorem decodeMixedRadix_surj {n m start : ℕ} (hstart : start ≤ n)
    {b : Fin n → EuclideanSpace ℝ (Fin m)} (hli : LinearIndependent ℝ b)
    {lamSq : List ℚ} {mu : List (List ℚ)} {tCoord : List ℚ} {Rsq : ℚ}
    (hR : 0 ≤ Rsq)
    (hlam : ∀ r : Fin n, ((lamSq.getD r.val 0 : ℚ) : ℝ) = ‖gramSchmidt ℝ b r‖ ^ 2)
    (hmu : ∀ s r : Fin n, (((mu.getD s.val []).getD r.val 0 : ℚ) : ℝ) = gramSchmidtCoeff ℝ b s r)
    (z : Fin n → ℤ)
    (hball : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ start ≤ r.val),
      (projCoordR b (fun s ↦ (z s : ℝ)) r - (tCoord.getD r.val 0 : ℝ)) ^ 2 *
        ‖gramSchmidt ℝ b r‖ ^ 2 ≤ (Rsq : ℝ)) :
    let rad := sphereRadList n start lamSq Rsq
    ∃ idx : ℕ, idx < sphereBoxCount rad ∧
      (∀ s : Fin n, start ≤ s.val →
        (decodeMixedRadix n start mu tCoord rad idx).getD s.val 0 = z s) ∧
      (∀ s : Fin n, s.val < start →
        (decodeMixedRadix n start mu tCoord rad idx).getD s.val 0 = 0) := by
  set rad := sphereRadList n start lamSq Rsq
  set k := n - start
  have hrad_len : rad.length = k := by simp [rad, sphereRadList, k]
  have hrad_get : ∀ j : ℕ, j < k →
      rad.getD j 0 = sphereRadius Rsq (lamSq.getD (start + j) 0) := fun j hj ↦
    getD_map_range_kl k _ j 0 hj
  let zPad : ℕ → ℤ := fun u ↦ if h : u < n then z ⟨u, h⟩ else 0
  let cQ : ℕ → ℚ := fun s ↦
    tCoord.getD s 0 - ratListSum ((List.range n).map fun u ↦
      if decide (s < u) then ((mu.getD u []).getD s 0) * ((zPad u : ℤ) : ℚ) else 0)
  -- For every `r ≥ start`, `|z r - ratRound (cQ r)| ≤ rad[r - start]`.
  have hdist : ∀ r : Fin n, start ≤ r.val →
      |z r - ratRound (cQ r.val)| ≤ (rad.getD (r.val - start) 0 : ℤ) := by
    intro r hr
    have hrk : r.val - start < k := by omega
    rw [hrad_get (r.val - start) hrk, show start + (r.val - start) = r.val by omega]
    have hlam_pos : (0 : ℚ) < lamSq.getD r.val 0 := by
      have hposR : (0 : ℝ) < ((lamSq.getD r.val 0 : ℚ) : ℝ) := by
        rw [hlam r]; exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))
      exact_mod_cast hposR
    have hcQ_real : (cQ r.val : ℝ) = (tCoord.getD r.val 0 : ℝ) -
        ∑ u ∈ Finset.Ioi r, gramSchmidtCoeff ℝ b u r * (z u : ℝ) := by
      dsimp only [cQ]
      rw [Rat.cast_sub, ratListSum_eq_sum, sum_map_range_rat_ke, Rat.cast_sum]
      congr 1
      have hfilt : ∑ u : Fin n,
          ((if decide (r.val < u.val) then
              (mu.getD u.val []).getD r.val 0 * (zPad u.val : ℚ)
            else 0 : ℚ) : ℝ) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ r.val < u.val),
            gramSchmidtCoeff ℝ b u r * (z u : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hru : r.val < u.val
        · simp only [hru, decide_true, ↓reduceIte, Rat.cast_mul, hmu u r, zPad, u.isLt,
            ↓reduceDIte, Rat.cast_intCast]
        · simp [hru]
      rw [hfilt]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
    have hsingle := Finset.single_le_sum
      (s := Finset.univ.filter (fun t : Fin n ↦ start ≤ t.val))
      (f := fun t : Fin n ↦
        (projCoordR b (fun s ↦ (z s : ℝ)) t - (tCoord.getD t.val 0 : ℝ)) ^ 2 *
          ‖gramSchmidt ℝ b t‖ ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
    have hdiff_eq : (z r : ℝ) - (cQ r.val : ℝ) =
        projCoordR b (fun s ↦ (z s : ℝ)) r - (tCoord.getD r.val 0 : ℝ) := by
      rw [hcQ_real, projCoordR_eq_add_sum]; ring
    have hineq : ((z r : ℝ) - (cQ r.val : ℝ)) ^ 2 * ((lamSq.getD r.val 0 : ℚ) : ℝ) ≤ (Rsq : ℝ) := by
      rw [hdiff_eq, hlam r]; exact hsingle.trans hball
    exact sphereRadius_sound hR hlam_pos hineq
  -- Define digits `dig step < base step` for `step = 0 .. k - 1` (corresponding to `s = n - 1 -
  -- step`).
  let base : ℕ → ℕ := fun step ↦ 2 * rad.getD (n - 1 - step - start) 0 + 1
  let dig : ℕ → ℕ := fun step ↦
    (zPad (n - 1 - step) - ratRound (cQ (n - 1 - step)) +
      (rad.getD (n - 1 - step - start) 0 : ℤ)).toNat
  have hdig_lt : ∀ step : ℕ, step < k → dig step < base step ∧
      ratRound (cQ (n - 1 - step)) + (dig step : ℤ) -
        (rad.getD (n - 1 - step - start) 0 : ℤ) = zPad (n - 1 - step) := by
    intro step hstep
    have hs_lt : n - 1 - step < n := by omega
    have hs_ge : start ≤ n - 1 - step := by omega
    have hbd := hdist ⟨n - 1 - step, hs_lt⟩ hs_ge
    have hzpad : zPad (n - 1 - step) = z ⟨n - 1 - step, hs_lt⟩ := by simp [zPad, hs_lt]
    have habs := abs_le.mp hbd
    have hnn : 0 ≤ zPad (n - 1 - step) - ratRound (cQ (n - 1 - step)) +
        (rad.getD (n - 1 - step - start) 0 : ℤ) := by rw [hzpad]; linarith
    have htoNat : ((dig step : ℕ) : ℤ) = zPad (n - 1 - step) - ratRound (cQ (n - 1 - step)) +
        (rad.getD (n - 1 - step - start) 0 : ℤ) := Int.toNat_of_nonneg hnn
    constructor
    · dsimp only [base]
      have hltZ : ((dig step : ℕ) : ℤ) < ((2 * rad.getD (n - 1 - step - start) 0 + 1 : ℕ) : ℤ) := by
        rw [htoNat, hzpad]; push_cast; linarith
      exact_mod_cast hltZ
    · linarith
  -- Construct mixed-radix remainders `remAt t` for `t = 0 .. k` by recursion on `k - t`.
  let remFromEnd : ℕ → ℕ := fun m ↦
    Nat.rec 0 (fun t prev ↦ dig (k - 1 - t) + base (k - 1 - t) * prev) m
  have hrem_succ : ∀ t : ℕ, t < k →
      remFromEnd (k - t) = dig t + base t * remFromEnd (k - (t + 1)) := by
    intro t ht
    have heq : k - t = (k - (t + 1)) + 1 := by omega
    rw [heq]
    change dig (k - 1 - (k - (t + 1))) + base (k - 1 - (k - (t + 1))) * remFromEnd (k - (t + 1)) = _
    have hidx : k - 1 - (k - (t + 1)) = t := by omega
    rw [hidx]
  -- Bound `remFromEnd m < ∏ j : Fin m, (2 * rad[j] + 1)` by induction on `m ≤ k`.
  have hrem_lt_prod : ∀ m : ℕ, m ≤ k →
      remFromEnd m < ∏ j : Fin m, (2 * rad.getD j.val 0 + 1) := by
    intro m
    induction m with
    | zero => intro _; simp [remFromEnd]
    | succ m ih =>
      intro hm
      change dig (k - 1 - m) + base (k - 1 - m) * remFromEnd m < _
      have hstep_lt : k - 1 - m < k := by omega
      have hdig := (hdig_lt (k - 1 - m) hstep_lt).1
      have hih := ih (by omega)
      have hbase_eq : base (k - 1 - m) = 2 * rad.getD m 0 + 1 := by
        dsimp only [base]
        have hidx : n - 1 - (k - 1 - m) - start = m := by dsimp only [k]; omega
        rw [hidx]
      rw [Fin.prod_univ_castSucc, hbase_eq]
      have hprod_pos : 1 ≤ ∏ j : Fin m, (2 * rad.getD j.val 0 + 1) :=
        Finset.one_le_prod fun _ _ ↦ by omega
      have hdig' : dig (k - 1 - m) < 2 * rad.getD m 0 + 1 := by rwa [← hbase_eq]
      have hmul : (2 * rad.getD m 0 + 1) * remFromEnd m + dig (k - 1 - m) <
          (2 * rad.getD m 0 + 1) * (remFromEnd m + 1) := by nlinarith
      have hle : (2 * rad.getD m 0 + 1) * (remFromEnd m + 1) ≤
          (2 * rad.getD m 0 + 1) * ∏ j : Fin m, (2 * rad.getD j.val 0 + 1) :=
        Nat.mul_le_mul_left _ hih
      have hcast_eq : (∏ j : Fin m, (2 * rad.getD (Fin.castSucc j).val 0 + 1)) *
          (2 * rad.getD (Fin.last m).val 0 + 1) =
          (2 * rad.getD m 0 + 1) * ∏ j : Fin m, (2 * rad.getD j.val 0 + 1) := by
        rw [mul_comm]; rfl
      rw [hcast_eq]; omega
  set idx := remFromEnd k
  have hidx_lt : idx < sphereBoxCount rad := by
    rw [sphereBoxCount_eq_prod]
    have h1 := hrem_lt_prod k le_rfl
    have hprod_eq : ∏ j : Fin rad.length, (2 * rad[j] + 1) =
        ∏ j : Fin k, (2 * rad.getD j.val 0 + 1) := by
      refine Finset.prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun j _ ↦ by
        rw [List.getD_eq_getElem rad 0 j.isLt]; rfl
    rw [hprod_eq]; exact h1
  -- Fold invariant: after `t ≤ k` steps, `st.1 = remFromEnd (k - t)`, `st.2.length = n`,
  -- and `st.2[u] = zPad u` for every `n - t ≤ u < n`.
  have hfold : ∀ t : ℕ, t ≤ k →
      let st := (List.range t).foldl
        (decodeMixedRadixStep n start mu tCoord rad) (idx, List.replicate n 0)
      st.1 = remFromEnd (k - t) ∧ st.2.length = n ∧
      ∀ u : ℕ, n - t ≤ u → u < n → st.2.getD u 0 = zPad u := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Nat.sub_zero, List.length_replicate, true_and]
      exact ⟨rfl, fun u hu1 hu2 ↦ by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨hrem, hlen, hagree⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range t).foldl
        (decodeMixedRadixStep n start mu tCoord rad) (idx, List.replicate n 0)
      unfold decodeMixedRadixStep; dsimp only
      have hbase_pos : 0 < base t := by dsimp only [base]; omega
      have hst1 : st.1 = dig t + base t * remFromEnd (k - (t + 1)) := by
        rw [hrem, hrem_succ t (by omega)]
      have hdig_lt_t := (hdig_lt t (by omega)).1
      have hmod : st.1 % base t = dig t := by
        rw [hst1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdig_lt_t]
      have hdiv : st.1 / base t = remFromEnd (k - (t + 1)) := by
        rw [hst1, Nat.add_mul_div_left _ _ hbase_pos, Nat.div_eq_of_lt hdig_lt_t, zero_add]
      have hshift_eq : ratListSum ((List.range n).map fun u ↦
            if decide (n - 1 - t < u) then
              ((mu.getD u []).getD (n - 1 - t) 0) * ((st.2.getD u 0 : ℤ) : ℚ)
            else 0) =
          ratListSum ((List.range n).map fun u ↦
            if decide (n - 1 - t < u) then
              ((mu.getD u []).getD (n - 1 - t) 0) * ((zPad u : ℤ) : ℚ)
            else 0) := by
        congr 1
        refine List.map_congr_left fun u hu ↦ ?_
        have hun : u < n := List.mem_range.mp hu
        by_cases hlt : n - 1 - t < u
        · simp only [hlt, decide_true, ↓reduceIte]
          rw [hagree u (by omega) hun]
        · simp [hlt]
      have hzs_eq : ratRound (tCoord.getD (n - 1 - t) 0 -
            ratListSum ((List.range n).map fun u ↦
              if decide (n - 1 - t < u) then
                ((mu.getD u []).getD (n - 1 - t) 0) * ((st.2.getD u 0 : ℤ) : ℚ)
              else 0)) + ((st.1 % base t : ℕ) : ℤ) -
            (rad.getD (n - 1 - t - start) 0 : ℤ) = zPad (n - 1 - t) := by
        rw [hshift_eq, hmod]
        exact (hdig_lt t (by omega)).2
      refine ⟨hdiv, by simp [hlen], fun u hu1 hu2 ↦ ?_⟩
      by_cases hueq : u = n - 1 - t
      · subst hueq
        rw [List.getD_eq_getElem _ _ (by simp [hlen, hu2]),
          List.getElem_set_self (by simp [hlen, hu2])]
        exact hzs_eq
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hu2]),
          List.getElem_set_ne (Ne.symm hueq),
          ← List.getD_eq_getElem st.2 0 (by omega)]
        exact hagree u (by omega) hu2
  obtain ⟨_, _, hagree⟩ := hfold k le_rfl
  refine ⟨idx, hidx_lt, fun s hs ↦ ?_, fun s hs ↦
    (decodeMixedRadix_length_and_prefix n start mu tCoord rad idx).2 s.val hs⟩
  have h1 := hagree s.val (by omega) s.isLt
  simpa [decodeMixedRadix, zPad, s.isLt] using h1

end MixedRadixDecoder

section ShortestVectorEnumeration

/-- Rational projected squared norm `projNormSq b start z` evaluated from precomputed `lamSq` and
`mu`. -/
@[expose] def projNormSqList (n start : ℕ) (lamSq : List ℚ) (mu : List (List ℚ))
    (z : List ℤ) : ℚ :=
  ratListSum ((List.range (n - start)).map fun j ↦
    let r := start + j
    let c : ℚ := ((z.getD r 0 : ℤ) : ℚ) + ratListSum ((List.range n).map fun u ↦
      if decide (r < u) then ((mu.getD u []).getD r 0) * ((z.getD u 0 : ℤ) : ℚ) else 0)
    c * c * lamSq.getD r 0)

/-- `projNormSqList` agrees with `projNormSq b start z`. -/
theorem projNormSqList_spec {n m start : ℕ} (hstart : start ≤ n)
    {b : Fin n → EuclideanSpace ℝ (Fin m)}
    {lamSq : List ℚ} {mu : List (List ℚ)}
    (hlam : ∀ r : Fin n, ((lamSq.getD r.val 0 : ℚ) : ℝ) = ‖gramSchmidt ℝ b r‖ ^ 2)
    (hmu : ∀ s r : Fin n, (((mu.getD s.val []).getD r.val 0 : ℚ) : ℝ) = gramSchmidtCoeff ℝ b s r)
    (z : List ℤ) :
    ((projNormSqList n start lamSq mu z : ℚ) : ℝ) =
      projNormSq b start (fun s ↦ z.getD s.val 0) := by
  unfold projNormSqList
  rw [projNormSq_eq_projNormSqR, projNormSqR_eq_sum]
  rw [ratListSum_eq_sum, sum_map_range_rat_ke, Rat.cast_sum]
  refine Finset.sum_bij (fun j _ ↦ ⟨start + j.val, by omega⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; ext; omega)
    (fun r hr ↦ ⟨⟨r.val - start, by have := (Finset.mem_filter.mp hr).2; omega⟩,
      Finset.mem_univ _, by have := (Finset.mem_filter.mp hr).2; ext; dsimp only; omega⟩)
    fun j _ ↦ ?_
  set r : Fin n := ⟨start + j.val, by omega⟩
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_intCast]
  have hc_eq : ((z.getD r.val 0 : ℤ) : ℝ) +
      ((ratListSum ((List.range n).map fun u ↦
        if decide (r.val < u) then ((mu.getD u []).getD r.val 0) * ((z.getD u 0 : ℤ) : ℚ)
        else 0) : ℚ) : ℝ) =
      projCoordR b (fun s ↦ (z.getD s.val 0 : ℝ)) r := by
    rw [ratListSum_eq_sum, sum_map_range_rat_ke, Rat.cast_sum, projCoordR_eq_add_sum]
    congr 1
    rw [show Finset.Ioi r = Finset.univ.filter (fun u : Fin n ↦ r.val < u.val) by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def],
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hru : r.val < u.val
    · simp only [hru, decide_true, ↓reduceIte, Rat.cast_mul, hmu u r, Rat.cast_intCast]
    · simp [hru]
  rw [show start + j.val = r.val from rfl, hc_eq, hlam r]; ring

/-- Boolean test checking whether `z` has a nonzero entry at some index `start ≤ s < n`. -/
@[expose] def isSuffixNonzero (n start : ℕ) (z : List ℤ) : Bool :=
  (List.range (n - start)).any fun j ↦ decide (z.getD (start + j) 0 ≠ 0)

/-- `isSuffixNonzero` is equivalent to `∃ s : Fin n, start ≤ s.val ∧ z.getD s.val 0 ≠ 0`. -/
theorem isSuffixNonzero_eq_true_iff {n start : ℕ} (hstart : start ≤ n) (z : List ℤ) :
    isSuffixNonzero n start z = true ↔ ∃ s : Fin n, start ≤ s.val ∧ z.getD s.val 0 ≠ 0 := by
  unfold isSuffixNonzero
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hne⟩
    have hjlt : j < n - start := List.mem_range.mp hj
    exact ⟨⟨start + j, by omega⟩, by dsimp only; omega, of_decide_eq_true hne⟩
  · rintro ⟨s, hs, hne⟩
    refine ⟨s.val - start, List.mem_range.mpr (by omega), decide_eq_true ?_⟩
    rwa [show start + (s.val - start) = s.val by omega]

/-- Unit vector `e_start` of length `n` (with `1` at `start` and `0` elsewhere). -/
@[expose] def singleOneList (n start : ℕ) : List ℤ :=
  (List.range n).map fun i ↦ if decide (i = start) then 1 else 0

/-- Single `IndexFold` step for shortest projected vector enumeration on suffix `start .. n - 1`. -/
@[expose] def sphereEnumStep (n start : ℕ) (lamSq : List ℚ) (mu : List (List ℚ))
    (rad : List ℕ) (p : ℕ × (ℚ × List ℤ)) : ℚ × List ℤ :=
  let z := decodeMixedRadix n start mu (List.replicate n 0) rad p.1
  if isSuffixNonzero n start z then
    let v := projNormSqList n start lamSq mu z
    if decide (v < p.2.1) then (v, z) else p.2
  else p.2

/-- `sphereEnumStep` either keeps `p.2` or replaces it with `(projNormSqList ... z, z)` for
`z = decodeMixedRadix ... p.1`. -/
theorem sphereEnumStep_eq_or_cand (n start : ℕ) (lamSq : List ℚ) (mu : List (List ℚ))
    (rad : List ℕ) (p : ℕ × (ℚ × List ℤ)) :
    let z := decodeMixedRadix n start mu (List.replicate n 0) rad p.1
    sphereEnumStep n start lamSq mu rad p = p.2 ∨
    sphereEnumStep n start lamSq mu rad p = (projNormSqList n start lamSq mu z, z) := by
  unfold sphereEnumStep; dsimp only; split_ifs <;> simp

/-- Streaming `IndexFold` enumeration finding a shortest nonzero projected integer combination on
rows `start .. n - 1` of `B`. -/
@[expose] def sphereEnumShortest (n m start : ℕ) (B : List (List ℤ)) : List ℤ :=
  let B₀ := normIntMat n m B
  let G := gsList n m B₀
  let lamSq := gsNormSqList n m G
  let mu := gsMuList n m B₀ G
  let Rsq := lamSq.getD start 0
  let rad := sphereRadList n start lamSq Rsq
  let cnt := sphereBoxCount rad
  let init : ℚ × List ℤ := (Rsq, singleOneList n start)
  (IndexFold.run (sphereEnumStep n start lamSq mu rad) cnt init).2.2

/-- Expansion of `sphereEnumShortest` as an `IndexFold.run` projection. -/
theorem sphereEnumShortest_eq (n m start : ℕ) (B : List (List ℤ)) :
    let B₀ := normIntMat n m B
    let G := gsList n m B₀
    let lamSq := gsNormSqList n m G
    let mu := gsMuList n m B₀ G
    let Rsq := lamSq.getD start 0
    let rad := sphereRadList n start lamSq Rsq
    sphereEnumShortest n m start B =
      (IndexFold.run (sphereEnumStep n start lamSq mu rad) (sphereBoxCount rad)
        (Rsq, singleOneList n start)).2.2 := rfl

/-- Leaf operation of Kannan's `SelectBasis`: enumerate a shortest nonzero vector in `π_start(L)`
and unimodularly insert its primitive generator at row `start`. -/
@[expose] def sphereEnumInsert (n m start : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  insertPrimitiveVec n m start B (sphereEnumShortest n m start B)

/-- Exact optimality specification of `sphereEnumShortest`. -/
theorem sphereEnumShortest_spec {n m start : ℕ} (hstart : start < n) (B : List (List ℤ))
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) :
    let α := sphereEnumShortest n m start B
    α.length = n ∧
    (∃ s : Fin n, start ≤ s.val ∧ α.getD s.val 0 ≠ 0) ∧
    (∀ z : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z s ≠ 0) →
      projNormSq (realRowsOfList n m B) start (fun s ↦ α.getD s.val 0) ≤
        projNormSq (realRowsOfList n m B) start z) := by
  unfold sphereEnumShortest; dsimp only
  set B₀ := normIntMat n m B
  set G := gsList n m B₀
  set lamSq := gsNormSqList n m G
  set mu := gsMuList n m B₀ G
  set Rsq := lamSq.getD start 0
  set rad := sphereRadList n start lamSq Rsq
  set cnt := sphereBoxCount rad
  set init : ℚ × List ℤ := (Rsq, singleOneList n start)
  have hB₀R : realRowsOfList n m B₀ = realRowsOfList n m B := realRowsOfList_normIntMat n m B
  have hli0 : LinearIndependent ℝ (realRowsOfList n m B₀) := by rwa [hB₀R]
  have hlam : ∀ r : Fin n, ((lamSq.getD r.val 0 : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (realRowsOfList n m B) r‖ ^ 2 := fun r ↦ by
    simpa [hB₀R] using gsNormSqList_spec hli0 r
  have hmu : ∀ s r : Fin n, (((mu.getD s.val []).getD r.val 0 : ℚ) : ℝ) =
      gramSchmidtCoeff ℝ (realRowsOfList n m B) s r := fun s r ↦ by
    simpa [hB₀R] using gsMuList_spec hli0 s r
  have hR_nn : 0 ≤ Rsq := by
    have hR_real : (0 : ℝ) ≤ (Rsq : ℝ) := by
      have := hlam ⟨start, hstart⟩
      dsimp only [Rsq]; rw [this]; positivity
    exact_mod_cast hR_real
  -- Invariant over `IndexFold.run` steps `0 .. cnt`: accumulator holds a valid nonzero vector
  -- with exact norm `acc.1` beating every decoded nonzero index `< j`.
  let body := sphereEnumStep n start lamSq mu rad
  let Inv (j : ℕ) (acc : ℚ × List ℤ) : Prop :=
    acc.2.length = n ∧
    (∃ s : Fin n, start ≤ s.val ∧ acc.2.getD s.val 0 ≠ 0) ∧
    (acc.1 : ℝ) = projNormSq (realRowsOfList n m B) start (fun s ↦ acc.2.getD s.val 0) ∧
    acc.1 ≤ Rsq ∧
    (∀ idx : ℕ, idx < j →
      let z := decodeMixedRadix n start mu (List.replicate n 0) rad idx
      isSuffixNonzero n start z = true → acc.1 ≤ projNormSqList n start lamSq mu z)
  have hinit_inv : Inv 0 init := by
    have hsingle_eq : (fun s : Fin n ↦ (singleOneList n start).getD s.val 0) =
        Pi.single (⟨start, hstart⟩ : Fin n) (1 : ℤ) := by
      ext s
      unfold singleOneList
      rw [getD_map_range_kl n _ s.val 0 s.isLt]
      by_cases hs : s = ⟨start, hstart⟩
      · subst hs; simp
      · have hne : s.val ≠ start := fun h ↦ hs (Fin.ext h)
        simp [hne, Pi.single_eq_of_ne hs]
    have hsingle_start : (singleOneList n start).getD start 0 = 1 := by
      have := congr_fun hsingle_eq ⟨start, hstart⟩
      simpa using this
    refine ⟨by simp [init, singleOneList],
      ⟨⟨start, hstart⟩, le_rfl, by
        change (singleOneList n start).getD start 0 ≠ 0
        rw [hsingle_start]; decide⟩, ?_, le_rfl,
      fun _ h ↦ by omega⟩
    dsimp only [init]
    rw [hsingle_eq]
    exact (hlam ⟨start, hstart⟩).trans
      (projNormSq_single (realRowsOfList n m B) ⟨start, hstart⟩).symm
  have hstep_inv : ∀ j : ℕ, ∀ acc : ℚ × List ℤ, Inv j acc → Inv (j + 1) (body (j, acc)) := by
    intro j acc ⟨hlen, hnz, hnorm, hleR, hbeat⟩
    unfold body sphereEnumStep; dsimp only
    set z := decodeMixedRadix n start mu (List.replicate n 0) rad j
    by_cases hz : isSuffixNonzero n start z = true
    · simp only [hz, ↓reduceIte]
      set v := projNormSqList n start lamSq mu z
      by_cases hlt : v < acc.1
      · simp only [hlt, decide_true, ↓reduceIte]
        refine ⟨(decodeMixedRadix_length_and_prefix n start mu (List.replicate n 0) rad j).1,
          (isSuffixNonzero_eq_true_iff (le_of_lt hstart) z).mp hz,
          projNormSqList_spec (le_of_lt hstart) hlam hmu z,
          le_trans (le_of_lt hlt) hleR,
          fun idx hidx hidx_nz ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt' | rfl
        · exact le_trans (le_of_lt hlt) (hbeat idx hlt' hidx_nz)
        · exact le_rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hlen, hnz, hnorm, hleR, fun idx hidx hidx_nz ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt' | rfl
        · exact hbeat idx hlt' hidx_nz
        · exact not_lt.mp hlt
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hlen, hnz, hnorm, hleR, fun idx hidx hidx_nz ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt' | rfl
      · exact hbeat idx hlt' hidx_nz
      · exact absurd hidx_nz hz
  have hrun_inv : ∀ j : ℕ, Inv j (IndexFold.run body j init).2 := by
    intro j
    induction j with
    | zero => rw [IndexFold.run_zero]; exact hinit_inv
    | succ j ih =>
      rw [IndexFold.run_succ]
      change Inv (j + 1) (body ((IndexFold.run body j init).1, (IndexFold.run body j init).2))
      rw [IndexFold.run_index]
      exact hstep_inv j _ ih
  obtain ⟨hlen, hnz, hnorm, hleR, hbeat⟩ := hrun_inv cnt
  refine ⟨hlen, hnz, fun z hz ↦ ?_⟩
  by_cases hbig : (Rsq : ℝ) < projNormSq (realRowsOfList n m B) start z
  · have hleR' : ((IndexFold.run body cnt init).2.1 : ℝ) ≤ (Rsq : ℝ) := by exact_mod_cast hleR
    rw [← hnorm]; linarith
  · push Not at hbig
    -- `z` lies in the sphere of squared radius `Rsq` around `0`; invoke `decodeMixedRadix_surj`.
    have hball : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ start ≤ r.val),
        (projCoordR (realRowsOfList n m B) (fun s ↦ (z s : ℝ)) r -
          (((List.replicate n (0 : ℚ)).getD r.val 0 : ℚ) : ℝ)) ^ 2 *
          ‖gramSchmidt ℝ (realRowsOfList n m B) r‖ ^ 2 ≤ (Rsq : ℝ) := by
      convert hbig using 1
      rw [projNormSq_eq_projNormSqR, projNormSqR_eq_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hrep0 : (List.replicate n (0 : ℚ)).getD r.val 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [r.isLt]), List.getElem_replicate]
      rw [hrep0]; simp
    obtain ⟨idx, hidx_lt, hidx_suf, _⟩ :=
      decodeMixedRadix_surj (le_of_lt hstart) hli hR_nn hlam hmu z hball
    set zdec := decodeMixedRadix n start mu (List.replicate n 0) rad idx
    have hzdec_nz : isSuffixNonzero n start zdec = true := by
      rw [isSuffixNonzero_eq_true_iff (le_of_lt hstart)]
      obtain ⟨s, hs1, hs2⟩ := hz
      exact ⟨s, hs1, by rw [hidx_suf s hs1]; exact hs2⟩
    have hbeat_idx : ((IndexFold.run body cnt init).2.1 : ℝ) ≤
        ((projNormSqList n start lamSq mu zdec : ℚ) : ℝ) := by
      exact_mod_cast hbeat idx hidx_lt hzdec_nz
    rw [projNormSqList_spec (le_of_lt hstart) hlam hmu zdec] at hbeat_idx
    have hproj_eq : projNormSq (realRowsOfList n m B) start (fun s ↦ zdec.getD s.val 0) =
        projNormSq (realRowsOfList n m B) start z := by
      rw [projNormSq_eq_projNormSqR, projNormSq_eq_projNormSqR, projNormSqR_eq_sum,
        projNormSqR_eq_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrge : start ≤ r.val := (Finset.mem_filter.mp hr).2
      congr 2; rw [projCoordR_eq_add_sum, projCoordR_eq_add_sum]
      rw [hidx_suf r hrge]
      congr 1
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huge : start ≤ u.val := le_trans hrge (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hu)))
      rw [hidx_suf u huge]
    rw [← hnorm, ← hproj_eq]; exact hbeat_idx

/-- Complete specification of `sphereEnumInsert`: returns a unimodularly equivalent basis fixing
rows `< start` whose `b'*_start` is a shortest nonzero vector in `π_start(span_ℤ(B))`. -/
theorem sphereEnumInsert_spec {n m start : ℕ} (hstart : start < n) (B : List (List ℤ))
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) :
    let B' := sphereEnumInsert n m start B
    B'.length = n ∧ (∀ r ∈ B', r.length = m) ∧
    (∀ j : Fin n, j.val < start → intRowsOfList n m B' j = intRowsOfList n m B j) ∧
    (∀ j : Fin n, j.val < start → realRowsOfList n m B' j = realRowsOfList n m B j) ∧
    Submodule.span ℤ (Set.range (intRowsOfList n m B')) =
      Submodule.span ℤ (Set.range (intRowsOfList n m B)) ∧
    LinearIndependent ℝ (realRowsOfList n m B') ∧
    (∀ z' : Fin n → ℤ, (∃ s : Fin n, start ≤ s.val ∧ z' s ≠ 0) →
      ‖gramSchmidt ℝ (realRowsOfList n m B') ⟨start, hstart⟩‖ ^ 2 ≤
        projNormSq (realRowsOfList n m B') start z') := by
  obtain ⟨_, hα_nz, hα_opt⟩ := sphereEnumShortest_spec hstart B hli
  obtain ⟨hlen, hrlen, hpref, hprefR, hspan, hli', _, _, _, hnorm_le⟩ :=
    insertPrimitiveVec_spec hstart B (sphereEnumShortest n m start B) hli hα_nz
  refine ⟨hlen, hrlen, hpref, hprefR, hspan, hli', ?_⟩
  have hiff := projected_shortest_iff_of_span_eq hstart hli hli' hpref hspan
  exact hiff.mpr fun z hz ↦ hnorm_le.trans (hα_opt z hz)

/-- Enumeration cardinality bound under Kannan's exit condition: when `B` is HKZ-reduced from
`start + 1` and `‖b*_start‖² ≤ 4 ‖b*_{start+1}‖²` (or `start + 1 = n`), the mixed-radix box size
satisfies `sphereBoxCount rad ≤ (16 * n) ^ (n - start)`. -/
theorem sphereBoxCount_hkz_step_le {n m start : ℕ} (hstart : start < n) (B : List (List ℤ))
    (hhkz_next : IsHKZFrom (realRowsOfList n m B) (start + 1))
    (hcond : ∀ h1 : start + 1 < n,
      ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start, hstart⟩‖ ^ 2 ≤
        4 * ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start + 1, h1⟩‖ ^ 2) :
    let B₀ := normIntMat n m B
    let lamSq := gsNormSqList n m (gsList n m B₀)
    sphereBoxCount (sphereRadList n start lamSq (lamSq.getD start 0)) ≤
      (16 * n) ^ (n - start) := by
  dsimp only
  set B₀ := normIntMat n m B
  set lamSq := gsNormSqList n m (gsList n m B₀)
  set Rsq := lamSq.getD start 0
  set rad := sphereRadList n start lamSq Rsq
  have hB₀R : realRowsOfList n m B₀ = realRowsOfList n m B := realRowsOfList_normIntMat n m B
  have hli : LinearIndependent ℝ (realRowsOfList n m B) := hhkz_next.1
  have hli0 : LinearIndependent ℝ (realRowsOfList n m B₀) := by rwa [hB₀R]
  have hlam : ∀ r : Fin n, ((lamSq.getD r.val 0 : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (realRowsOfList n m B) r‖ ^ 2 := fun r ↦ by
    simpa [hB₀R] using gsNormSqList_spec hli0 r
  have hlam_pos : ∀ r : Fin n, 0 < lamSq.getD r.val 0 := fun r ↦ by
    have hposR : (0 : ℝ) < ((lamSq.getD r.val 0 : ℚ) : ℝ) := by
      rw [hlam r]; exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero r hli))
    exact_mod_cast hposR
  have hR_pos : 0 < Rsq := hlam_pos ⟨start, hstart⟩
  -- First factor (`j = 0`): `sphereRadius Rsq Rsq = 2`, so `2 * r_0 + 1 = 5`.
  have hr0 : sphereRadius Rsq Rsq = 2 := sphereRadius_self hR_pos
  rw [sphereBoxCount_eq_prod]
  have hrad_len : rad.length = n - start := by simp [rad, sphereRadList]
  have hprod_eq : ∏ j : Fin rad.length, (2 * rad[j] + 1) =
      ∏ j : Fin (n - start), (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1) := by
    refine Finset.prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun j _ ↦ by
      have hget : rad[j] = sphereRadius Rsq (lamSq.getD (start + j.val) 0) := by
        have h1 : rad.getD j.val 0 = rad[j] := List.getD_eq_getElem rad 0 j.isLt
        rw [← h1]
        exact getD_map_range_kl (n - start)
          (fun t ↦ sphereRadius Rsq (lamSq.getD (start + t) 0)) j.val 0 (by omega)
      rw [hget]
  rw [hprod_eq]
  set k := n - start
  by_cases hk1 : k = 1
  · have h1 : (∏ j : Fin k, (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1)) = 5 := by
      have hcast : ∀ m : ℕ, m = 1 →
          (∏ j : Fin m, (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1)) =
            2 * sphereRadius Rsq (lamSq.getD start 0) + 1 := by
        rintro _ rfl; simp
      rw [hcast k hk1]; change 2 * sphereRadius Rsq Rsq + 1 = 5; rw [hr0]
    rw [h1, hk1, pow_one]
    have hn1 : 1 ≤ n := by omega
    omega
  · have hk_ge2 : 2 ≤ k := by omega
    have hstart1 : start + 1 < n := by omega
    -- Split off `j = 0` (`5`) and apply `hkz_box_prod_le_nat (C := 2)` on `k - 1 ≥ 1` suffix!
    let k' := k - 1
    have hk'_pos : 0 < k' := by omega
    have hsplit : (∏ j : Fin k, (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1)) =
        5 * ∏ j : Fin k', (2 * sphereRadius Rsq (lamSq.getD (start + 1 + j.val) 0) + 1) := by
      have hk_eq : k = k' + 1 := by omega
      have hprod_succ : ∀ m : ℕ, (∏ j : Fin (m + 1),
            (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1)) =
          (2 * sphereRadius Rsq (lamSq.getD start 0) + 1) *
            ∏ j : Fin m, (2 * sphereRadius Rsq (lamSq.getD (start + 1 + j.val) 0) + 1) := by
        intro m
        rw [Fin.prod_univ_succ]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hidx : start + j.succ.val = start + 1 + j.val := by
          simp only [Fin.val_succ]; omega
        rw [hidx]
      have hreindex : (∏ j : Fin k, (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1)) =
          ∏ j : Fin (k' + 1), (2 * sphereRadius Rsq (lamSq.getD (start + j.val) 0) + 1) := by
        refine Finset.prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun _ _ ↦ rfl
      rw [hreindex, hprod_succ k']
      change (2 * sphereRadius Rsq Rsq + 1) * _ = _
      rw [hr0]
    have hbox := hkz_box_prod_le_nat (k := k') (C := 2) hk'_pos (by omega)
      (fun j : Fin k' ↦ lamSq.getD (start + 1 + j.val) 0)
      (fun j ↦ hlam_pos ⟨start + 1 + j.val, by omega⟩)
      (fun a b hab hb ↦ by
        have hm := hkz_minkowski_subinterval hhkz_next (i := start + 1 + a) (j := start + 1 + b)
          (by omega) (by omega) (by omega)
        have hsub : start + 1 + b - (start + 1 + a) = b - a := by omega
        have hlhs : ((lamSq.getD (start + 1 + a) 0 : ℚ) : ℝ) ^ (b - a) =
            ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start + 1 + a, by omega⟩‖ ^ (2 * (b - a)) := by
          rw [hlam ⟨start + 1 + a, by omega⟩, pow_mul]
        have hrhs : ∏ r : Fin (b - a), ((lamSq.getD (start + 1 + (a + r.val)) 0 : ℚ) : ℝ) =
            ∏ r : Fin (b - a),
              ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start + 1 + a + r.val, by omega⟩‖ ^ 2 := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [show start + 1 + (a + r.val) = start + 1 + a + r.val by omega,
            hlam ⟨start + 1 + a + r.val, by omega⟩]
        rw [hlhs, hrhs]
        have hm_eq : ∏ r : Fin (start + 1 + b - (start + 1 + a)),
            ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start + 1 + a + r.val, by omega⟩‖ ^ 2 =
            ∏ r : Fin (b - a),
              ‖gramSchmidt ℝ (realRowsOfList n m B) ⟨start + 1 + a + r.val, by omega⟩‖ ^ 2 :=
          Finset.prod_bij (fun r _ ↦ ⟨r.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun r1 _ r2 _ h ↦ by simp only [Fin.mk.injEq] at h; exact Fin.ext h)
            (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun _ _ ↦ rfl
        rw [← hm_eq]
        simpa only [hsub] using hm)
      (le_of_lt hR_pos)
      (by
        have hcondR := hcond hstart1
        have h1 : (Rsq : ℝ) ≤ (4 : ℝ) * ((lamSq.getD (start + 1 + 0) 0 : ℚ) : ℝ) := by
          rw [Nat.add_zero, hlam ⟨start + 1, hstart1⟩]
          dsimp only [Rsq]; rwa [hlam ⟨start, hstart⟩]
        have h2 : Rsq ≤ 4 * lamSq.getD (start + 1 + 0) 0 := by exact_mod_cast h1
        have h3 : ((2 : ℕ) : ℚ) ^ 2 = 4 := by norm_num
        rw [h3]; exact h2)
    rw [hsplit]
    have hbase_le : 8 * 2 * k' ≤ 16 * n := by omega
    have h5_le : 5 ≤ 16 * n := by omega
    calc 5 * ∏ j : Fin k', (2 * sphereRadius Rsq (lamSq.getD (start + 1 + j.val) 0) + 1)
        ≤ (16 * n) * (8 * 2 * k') ^ k' := Nat.mul_le_mul h5_le hbox
      _ ≤ (16 * n) * (16 * n) ^ k' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_le k')
      _ = (16 * n) ^ (k' + 1) := (pow_succ' (16 * n) k').symm
      _ = (16 * n) ^ k := by congr 1; omega

end ShortestVectorEnumeration

end Papers.arxiv_2409_03681
