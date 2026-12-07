module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.ComputableMCoords

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable $\mathcal{M}_T \to \mathcal{M}$ Conversion, $\mathrm{SL}(2, \mathbb{Z})$, and Shift

This module implements computable $\mathcal{M}_T \to \mathcal{M}$ basis conversion `compMTToM`
with precomputed Chebyshev, Pascal, and $\alpha$-power tables and $O(1)$-bucket `dedupMBox`
compression in $O(I^5)$ executed operations and space, together with computable `compSL2M` and
`compShiftPeripheral` for Siki Wang and Helen Wong, *Fast Algorithm for Multiplication on the
Skein Algebra of One-hole Torus* (`arXiv:2405.20159v2`).
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

/-! ### 1. Computable `compMTToM`, `compSL2M`, and `compShiftPeripheral` -/

section CompMTToM

variable {R : Type*} [CommRing R]

private def lookupBinom (binomArr : Array (Array ℕ)) (k i : ℕ) : ℕ :=
  if hk : k < binomArr.size then
    let row := binomArr[k]'hk
    if hi : i < row.size then row[i]'hi else k.choose i
  else k.choose i

private lemma lookupBinom_eq {K : ℕ} {binomArr : Array (Array ℕ)}
    (hbinom_sz : binomArr.size = K + 1)
    (hbinom : ∀ m, m ≤ K → ∃ h : m < binomArr.size, (binomArr[m]'h).size = m + 1 ∧
      ∀ j (hj : j < (binomArr[m]'h).size), (binomArr[m]'h)[j]'hj = m.choose j)
    (k i : ℕ) :
    lookupBinom binomArr k i = k.choose i := by
  dsimp [lookupBinom]
  split_ifs with hk hi
  · obtain ⟨_, _, hch⟩ := hbinom k (by omega)
    exact hch i hi
  · rfl
  · rfl

private def lookupPow (αArr : Array R) (α : R) (m : ℕ) : R :=
  if hm : m < αArr.size then αArr[m]'hm else α ^ m

private lemma lookupPow_eq {K : ℕ} {αArr : Array R} {α : R}
    (hpow : ∀ m, m ≤ K → ∃ h : m < αArr.size, αArr[m]'h = α ^ m)
    (hsz : αArr.size = K + 1) (m : ℕ) :
    lookupPow αArr α m = α ^ m := by
  dsimp [lookupPow]
  split_ifs with hm
  · exact (hpow m (by omega)).2
  · rfl

private def lookupCheb [DecidableEq R] (chebArr : Array (List R)) (g : ℕ) : List R :=
  if hg : g < chebArr.size then chebArr[g]'hg else compChebyshevPoly R g

private lemma lookupCheb_spec [DecidableEq R] {G : ℕ} {chebArr : Array (List R)}
    (hsz : chebArr.size = G + 1)
    (hcheb : ∀ g (hg : g ≤ G),
      compPolyToPoly (chebArr[g]'(by omega)) = Polynomial.Chebyshev.C R (g : ℤ) ∧
        (chebArr[g]'(by omega)).length ≤ g + 1)
    (g : ℕ) :
    compPolyToPoly (lookupCheb chebArr g) = Polynomial.Chebyshev.C R (g : ℤ) ∧
      (lookupCheb chebArr g).length ≤ g + 1 := by
  dsimp [lookupCheb]
  split_ifs with hg
  · exact hcheb g (by omega)
  · exact ⟨compPolyToPoly_chebyshevPoly g, compChebyshevPoly_length_le g⟩

private def expandChebCoeffs [DecidableEq R] (p₀ q₀ : ℤ) (coeffBase : R) (i : ℕ) :
    ℕ → List R → CompM R
  | _, [] => []
  | m, cm :: cs =>
    let rest := expandChebCoeffs p₀ q₀ coeffBase i (m + 1) cs
    if cm = 0 then rest
    else ((i, HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀)), coeffBase * cm) :: rest

private lemma expandChebCoeffs_length_le [DecidableEq R] (p₀ q₀ : ℤ) (coeffBase : R) (i m : ℕ)
    (cs : List R) :
    (expandChebCoeffs p₀ q₀ coeffBase i m cs).length ≤ cs.length := by
  induction cs generalizing m with
  | nil => simp [expandChebCoeffs]
  | cons cm cs ih =>
    dsimp [expandChebCoeffs]
    split_ifs
    · exact (ih (m + 1)).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih (m + 1))

private lemma expandChebCoeffs_mem [DecidableEq R] {p₀ q₀ : ℤ} {coeffBase : R} {i m₀ : ℕ}
    {cs : List R} {x : (ℕ × HalfPlane) × R}
    (hx : x ∈ expandChebCoeffs p₀ q₀ coeffBase i m₀ cs) :
    ∃ j < cs.length,
      x.1 = (i, HalfPlane.toHalfPlane (((m₀ + j : ℕ) : ℤ) * p₀) (((m₀ + j : ℕ) : ℤ) * q₀)) := by
  induction cs generalizing m₀ with
  | nil => simp [expandChebCoeffs] at hx
  | cons cm cs ih =>
    dsimp [expandChebCoeffs] at hx
    split_ifs at hx with hcm
    · obtain ⟨j, hj, h1⟩ := ih hx
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [show ((m₀ + (j + 1) : ℕ) : ℤ) = ((m₀ + 1 + j : ℕ) : ℤ) by omega]
      exact h1
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · obtain ⟨j, hj, h1⟩ := ih hx
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rw [show ((m₀ + (j + 1) : ℕ) : ℤ) = ((m₀ + 1 + j : ℕ) : ℤ) by omega]
        exact h1

private lemma compMToCoords_expandChebCoeffs [DecidableEq R] (p₀ q₀ : ℤ) (coeffBase : R)
    (i m₀ : ℕ) (cs : List R) :
    compMToCoords (expandChebCoeffs p₀ q₀ coeffBase i m₀ cs) =
      ∑ j ∈ Finset.range cs.length,
        Finsupp.single
          (i, HalfPlane.toHalfPlane (((m₀ + j : ℕ) : ℤ) * p₀) (((m₀ + j : ℕ) : ℤ) * q₀))
          (coeffBase * (compPolyToPoly cs).coeff j) := by
  induction cs generalizing m₀ with
  | nil => simp [expandChebCoeffs]
  | cons cm cs ih =>
    dsimp [expandChebCoeffs]
    have hcoeff0 : (compPolyToPoly (cm :: cs)).coeff 0 = cm := by
      rw [compPolyToPoly_coeff]; simp
    have hcoeffS : ∀ j, (compPolyToPoly (cm :: cs)).coeff (j + 1) =
        (compPolyToPoly cs).coeff j := by
      intro j; rw [compPolyToPoly_coeff, compPolyToPoly_coeff]; simp
    have hrhs :
        (∑ j ∈ Finset.range (cs.length + 1),
          Finsupp.single
            (i, HalfPlane.toHalfPlane (((m₀ : ℤ) + (j : ℤ)) * p₀) (((m₀ : ℤ) + (j : ℤ)) * q₀))
            (coeffBase * (compPolyToPoly (cm :: cs)).coeff j)) =
        Finsupp.single (i, HalfPlane.toHalfPlane ((m₀ : ℤ) * p₀) ((m₀ : ℤ) * q₀))
            (coeffBase * cm) +
          ∑ j ∈ Finset.range cs.length,
            Finsupp.single
              (i, HalfPlane.toHalfPlane (((m₀ + 1 + j : ℕ) : ℤ) * p₀)
                (((m₀ + 1 + j : ℕ) : ℤ) * q₀))
              (coeffBase * (compPolyToPoly cs).coeff j) := by
      rw [Finset.sum_range_succ', hcoeff0]
      simp only [Nat.cast_zero, add_zero, hcoeffS]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (m₀ : ℤ) + ((j + 1 : ℕ) : ℤ) = ((m₀ + 1 + j : ℕ) : ℤ) by omega]
    split_ifs with hcm
    · rw [hrhs, ih (m₀ + 1), hcm, mul_zero, Finsupp.single_zero, zero_add]
    · rw [hrhs, compMToCoords_cons, ih (m₀ + 1)]

private lemma compMToCoords_expandChebCoeffs_full [DecidableEq R] (p₀ q₀ : ℤ) (coeffBase : R)
    (i g : ℕ) (cs : List R) (hlen : cs.length ≤ g + 1)
    (hpoly : compPolyToPoly cs = Polynomial.Chebyshev.C R (g : ℤ)) :
    compMToCoords (expandChebCoeffs p₀ q₀ coeffBase i 0 cs) =
      ∑ m ∈ Finset.range (g + 1),
        Finsupp.single (i, HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀))
          (coeffBase * (Polynomial.Chebyshev.C R (g : ℤ)).coeff m) := by
  rw [compMToCoords_expandChebCoeffs, hpoly]
  simp only [Nat.zero_add]
  refine Finset.sum_subset (Finset.range_mono hlen) fun m hm hnot ↦ ?_
  have hm_ge : cs.length ≤ m := not_lt.mp (mt Finset.mem_range.mpr hnot)
  have hcm0 : (Polynomial.Chebyshev.C R (g : ℤ)).coeff m = 0 := by
    rw [← hpoly, compPolyToPoly_coeff]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hm_ge]
  rw [hcm0, mul_zero, Finsupp.single_zero]

private def expandZeroRows [DecidableEq R] (r α : R) (binomArr : Array (Array ℕ))
    (αArr : Array R) (k : ℕ) : ℕ → CompM R
  | 0 => []
  | rem + 1 =>
    let i := k - rem
    let c : R := r * ((lookupBinom binomArr k i : R) * lookupPow αArr α (k - i))
    let rest := expandZeroRows r α binomArr αArr k rem
    if c = 0 then rest else ((i, HalfPlane.zero), c) :: rest

private lemma expandZeroRows_length_le [DecidableEq R] (r α : R) (binomArr : Array (Array ℕ))
    (αArr : Array R) (k rem : ℕ) :
    (expandZeroRows r α binomArr αArr k rem).length ≤ rem := by
  induction rem with
  | zero => simp [expandZeroRows]
  | succ rem ih =>
    dsimp [expandZeroRows]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ ih

private lemma expandZeroRows_mem [DecidableEq R] {r α : R} {binomArr : Array (Array ℕ)}
    {αArr : Array R} {k rem : ℕ} (hrem : rem ≤ k + 1) {x : (ℕ × HalfPlane) × R}
    (hx : x ∈ expandZeroRows r α binomArr αArr k rem) :
    x.1.1 ≤ k ∧ x.1.2 = HalfPlane.zero := by
  induction rem with
  | zero => simp [expandZeroRows] at hx
  | succ rem ih =>
    dsimp [expandZeroRows] at hx
    split_ifs at hx
    · exact ih (by omega) hx
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Nat.sub_le k rem, rfl⟩
      · exact ih (by omega) hx

private lemma compMToCoords_expandZeroRows_prefix [DecidableEq R] (r α : R)
    (binomArr : Array (Array ℕ)) (αArr : Array R) (k rem : ℕ) (hrem : rem ≤ k + 1)
    (hb : ∀ i, lookupBinom binomArr k i = k.choose i)
    (hp : ∀ m, lookupPow αArr α m = α ^ m) :
    compMToCoords (expandZeroRows r α binomArr αArr k rem) =
      ∑ j ∈ Finset.range rem,
        let i := (k + 1 - rem) + j
        Finsupp.single (i, HalfPlane.zero) (r * ((k.choose i : R) * α ^ (k - i))) := by
  induction rem with
  | zero => simp [expandZeroRows]
  | succ rem ih =>
    dsimp [expandZeroRows]
    have hsum :
        (∑ j ∈ Finset.range (rem + 1),
          Finsupp.single (k + 1 - (rem + 1) + j, HalfPlane.zero)
            (r * ((k.choose (k + 1 - (rem + 1) + j) : R) *
              α ^ (k - (k + 1 - (rem + 1) + j))))) =
        Finsupp.single (k - rem, HalfPlane.zero)
            (r * ((k.choose (k - rem) : R) * α ^ (k - (k - rem)))) +
          ∑ j ∈ Finset.range rem,
            Finsupp.single (k + 1 - rem + j, HalfPlane.zero)
              (r * ((k.choose (k + 1 - rem + j) : R) * α ^ (k - (k + 1 - rem + j)))) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero, show k + 1 - (rem + 1) = k - rem by omega]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k - rem + (j + 1) = k + 1 - rem + j by omega]
    have hcoeff : r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))) =
        r * ((k.choose (k - rem) : R) * α ^ (k - (k - rem))) := by
      rw [hb, hp]
    split_ifs with hc0
    · rw [ih (by omega), hsum, ← hcoeff, hc0, Finsupp.single_zero, zero_add]
    · rw [compMToCoords_cons, ih (by omega), hsum, hcoeff]

private def expandChebRows [DecidableEq R] (p₀ q₀ : ℤ) (r α : R) (binomArr : Array (Array ℕ))
    (αArr : Array R) (cs : List R) (k : ℕ) : ℕ → CompM R
  | 0 => []
  | rem + 1 =>
    let i := k - rem
    let coeffBase : R := r * ((lookupBinom binomArr k i : R) * lookupPow αArr α (k - i))
    let row := if coeffBase = 0 then [] else expandChebCoeffs p₀ q₀ coeffBase i 0 cs
    row ++ expandChebRows p₀ q₀ r α binomArr αArr cs k rem

private lemma expandChebRows_length_le [DecidableEq R] (p₀ q₀ : ℤ) (r α : R)
    (binomArr : Array (Array ℕ)) (αArr : Array R) (cs : List R) (k rem : ℕ) :
    (expandChebRows p₀ q₀ r α binomArr αArr cs k rem).length ≤ rem * cs.length := by
  induction rem with
  | zero => simp [expandChebRows]
  | succ rem ih =>
    dsimp [expandChebRows]
    rw [List.length_append, Nat.succ_mul]
    have h1 :
        (if r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))) = 0
          then [] else expandChebCoeffs p₀ q₀
            (r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))))
            (k - rem) 0 cs).length ≤ cs.length := by
      split_ifs
      · simp
      · exact expandChebCoeffs_length_le _ _ _ _ _ _
    omega

private lemma expandChebRows_mem [DecidableEq R] {p₀ q₀ : ℤ} {r α : R}
    {binomArr : Array (Array ℕ)} {αArr : Array R} {cs : List R} {k rem : ℕ}
    (hrem : rem ≤ k + 1) {x : (ℕ × HalfPlane) × R}
    (hx : x ∈ expandChebRows p₀ q₀ r α binomArr αArr cs k rem) :
    ∃ m < cs.length, x.1.1 ≤ k ∧
      x.1.2 = HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀) := by
  induction rem with
  | zero => simp [expandChebRows] at hx
  | succ rem ih =>
    dsimp [expandChebRows] at hx
    rw [List.mem_append] at hx
    rcases hx with hx1 | hx2
    · split_ifs at hx1
      · simp at hx1
      · obtain ⟨m, hm, h1⟩ := expandChebCoeffs_mem hx1
        exact ⟨m, hm,
          by rw [congrArg Prod.fst h1]; exact Nat.sub_le k rem,
          by rw [congrArg Prod.snd h1, Nat.zero_add]⟩
    · exact ih (by omega) hx2

private lemma compMToCoords_expandChebRows_prefix [DecidableEq R] (p₀ q₀ : ℤ) (r α : R)
    (binomArr : Array (Array ℕ)) (αArr : Array R) (cs : List R) (k g rem : ℕ)
    (hrem : rem ≤ k + 1) (hlen : cs.length ≤ g + 1)
    (hpoly : compPolyToPoly cs = Polynomial.Chebyshev.C R (g : ℤ))
    (hb : ∀ i, lookupBinom binomArr k i = k.choose i)
    (hp : ∀ m, lookupPow αArr α m = α ^ m) :
    compMToCoords (expandChebRows p₀ q₀ r α binomArr αArr cs k rem) =
      ∑ j ∈ Finset.range rem, ∑ m ∈ Finset.range (g + 1),
        let i := (k + 1 - rem) + j
        Finsupp.single (i, HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀))
          (r * (((k.choose i : R) * α ^ (k - i)) *
            (Polynomial.Chebyshev.C R (g : ℤ)).coeff m)) := by
  induction rem with
  | zero => simp [expandChebRows]
  | succ rem ih =>
    dsimp [expandChebRows]
    rw [compMToCoords_append, ih (by omega)]
    have hrow :
        compMToCoords
          (if r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))) = 0
            then []
            else expandChebCoeffs p₀ q₀
              (r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))))
              (k - rem) 0 cs) =
        ∑ m ∈ Finset.range (g + 1),
          Finsupp.single (k - rem, HalfPlane.toHalfPlane ((m : ℤ) * p₀) ((m : ℤ) * q₀))
            (r * (((k.choose (k - rem) : R) * α ^ (k - (k - rem))) *
              (Polynomial.Chebyshev.C R (g : ℤ)).coeff m)) := by
      have hcb : r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))) =
          r * ((k.choose (k - rem) : R) * α ^ (k - (k - rem))) := by
        rw [hb, hp]
      split_ifs with h0
      · have hc0 : r * ((k.choose (k - rem) : R) * α ^ (k - (k - rem))) = 0 := hcb.symm.trans h0
        rw [compMToCoords_nil]
        refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
        rw [← mul_assoc, hc0, zero_mul, Finsupp.single_zero]
      · rw [compMToCoords_expandChebCoeffs_full p₀ q₀
          (r * ((lookupBinom binomArr k (k - rem) : R) * lookupPow αArr α (k - (k - rem))))
          (k - rem) g cs hlen hpoly, hcb]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_assoc]
    rw [hrow]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [show k + 1 - (rem + 1) + 0 = k - rem by omega]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only
      rw [show k + 1 - (rem + 1) + (j + 1) = k + 1 - rem + j by omega]

/-- Expand a single entry `(idx, r)` in `CompMT R` into `CompM R` using precomputed tables
`chebArr`, `binomArr`, and `αArr`. -/
def singleMTToCompM [DecidableEq R] (α : R) (chebArr : Array (List R))
    (binomArr : Array (Array ℕ)) (αArr : Array R) (idx : ℕ × HalfPlane) (r : R) :
    ExecM (CompM R) := do
  if r = 0 then
    tickOps 1
    pure []
  else
    let k := idx.1
    let s := idx.2
    if s = HalfPlane.zero then
      let out := expandZeroRows r α binomArr αArr k (k + 1)
      tickOps (k + 1)
      pure out
    else
      let gcdRes := posEuclidGCDWithSteps s.p.toNat s.q.natAbs
      let g := gcdRes.1
      let p₀ : ℤ := s.p / (g : ℤ)
      let q₀ : ℤ := s.q / (g : ℤ)
      let cs := lookupCheb chebArr g
      let out := expandChebRows p₀ q₀ r α binomArr αArr cs k (k + 1)
      tickOps (gcdRes.2 + (k + 1) * (cs.length + 1) + 1)
      pure out

private lemma eta_pow_eq_m (A : Rˣ) (k : ℕ) :
    eta (R := R) A ^ k =
      ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : R) *
          ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) ^ (k - i)) •
          boundaryLoop A ^ i := by
  set α : R := (A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  rw [eta_def, ← Algebra.algebraMap_eq_smul_one]
  change (boundaryLoop A + algebraMap R _ α) ^ k = _
  rw [(Algebra.commute_algebraMap_left α (boundaryLoop A)).symm.add_pow k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_pow (algebraMap R _), Algebra.smul_def, map_mul, map_natCast,
    ← nsmul_eq_mul', nsmul_eq_mul, mul_assoc,
    (Algebra.commute_algebraMap_left (α ^ (k - i)) (boundaryLoop A ^ i)).eq, ← mul_assoc]

theorem compMToCoords_singleMTToCompM [DecidableEq R] (A : Rˣ) (G K : ℕ)
    (chebArr : Array (List R)) (binomArr : Array (Array ℕ)) (αArr : Array R)
    (hcheb_sz : chebArr.size = G + 1)
    (hcheb : ∀ g (hg : g ≤ G),
      compPolyToPoly (chebArr[g]'(by omega)) = Polynomial.Chebyshev.C R (g : ℤ) ∧
        (chebArr[g]'(by omega)).length ≤ g + 1)
    (hbinom_sz : binomArr.size = K + 1)
    (hbinom : ∀ m (_hm : m ≤ K), ∃ h : m < binomArr.size, (binomArr[m]'h).size = m + 1 ∧
      ∀ j (hj : j < (binomArr[m]'h).size), (binomArr[m]'h)[j]'hj = m.choose j)
    (hpow_sz : αArr.size = K + 1)
    (hpow : ∀ m (_hm : m ≤ K), ∃ h : m < αArr.size, αArr[m]'h =
      ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) ^ m)
    (idx : ℕ × HalfPlane) (r : R) :
    compMToCoords
      (singleMTToCompM ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val)
        chebArr binomArr αArr idx r).1 =
      mtToMCoords A (Finsupp.single idx r) := by
  apply evalM_injective A
  rw [evalM_mtToMCoords, evalMT_single]
  set α : R := (A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  have hb := fun i ↦ lookupBinom_eq hbinom_sz hbinom idx.1 i
  have hp := fun m ↦ lookupPow_eq hpow hpow_sz m
  rw [singleMTToCompM]
  dsimp only
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0, execBind_fst, execPure_fst]
    simp [hr0]
  · rw [ite_eq_right hr0]
    by_cases hs0 : idx.2 = HalfPlane.zero
    · rw [ite_eq_left hs0, execBind_fst, execPure_fst,
        compMToCoords_expandZeroRows_prefix r α binomArr αArr idx.1 (idx.1 + 1) (le_refl _) hb hp]
      rw [evalM_finset_sum]
      have hid : idx = (idx.1, HalfPlane.zero) := Prod.ext rfl hs0
      rw [hid, mtBasisElem_zero_slope, eta_pow_eq_m, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalM_single, mBasisElem_def, HalfPlane.zero_p, HalfPlane.zero_q,
        torusLink_zero_zero, mul_one, ← smul_smul, Nat.sub_self, Nat.zero_add]
    · rw [ite_eq_right hs0, execBind_fst, execPure_fst]
      have hsp0 : 0 ≤ idx.2.p := by
        rcases (isHalfPlane_iff idx.2.p idx.2.q).mp idx.2.hpq with hp' | ⟨hp', _⟩ <;> omega
      have hgcd_eq : (posEuclidGCDWithSteps idx.2.p.toNat idx.2.q.natAbs).1 =
          Int.gcd idx.2.p idx.2.q := by
        rw [posEuclidGCDWithSteps_fst, Int.gcd, show idx.2.p.toNat = idx.2.p.natAbs by omega]
      set g := (posEuclidGCDWithSteps idx.2.p.toNat idx.2.q.natAbs).1
      obtain ⟨hpoly, hlen⟩ := lookupCheb_spec hcheb_sz hcheb g
      rw [compMToCoords_expandChebRows_prefix (idx.2.p / (g : ℤ)) (idx.2.q / (g : ℤ)) r α
        binomArr αArr (lookupCheb chebArr g) idx.1 g (idx.1 + 1) (le_refl _) hlen hpoly hb hp]
      rw [evalM_finset_sum]
      have hne : idx.2.p ≠ 0 ∨ idx.2.q ≠ 0 := by
        by_contra hc; push Not at hc
        exact hs0 (HalfPlane.ext (by simp [hc.1]) (by simp [hc.2]))
      rw [mtBasisElem_of_ne_zero A idx.1 hs0, eta_pow_eq_m, torusCurve_eq_sum_torusLink A hne,
        Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalM_finset_sum, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr (by rw [hgcd_eq]) fun m _ ↦ ?_
      rw [evalM_single, mBasisElem_def, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
        hgcd_eq]
      simp only [Nat.sub_self, Nat.zero_add]
      congr 1
      · dsimp only [α]; ring
      · congr 1
        rcases halfPlane_toHalfPlane_cases_cc
            ((m : ℤ) * (idx.2.p / (Int.gcd idx.2.p idx.2.q : ℤ)))
            ((m : ℤ) * (idx.2.q / (Int.gcd idx.2.p idx.2.q : ℤ))) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, torusLink_neg]

private def flatMapSingleMT [DecidableEq R] (α : R) (chebArr : Array (List R))
    (binomArr : Array (Array ℕ)) (αArr : Array R) : CompMT R → ExecM (CompM R)
  | [] => pure []
  | x :: xs => do
    let p ← singleMTToCompM α chebArr binomArr αArr x.1 x.2
    let rest ← flatMapSingleMT α chebArr binomArr αArr xs
    pure (p ++ rest)

/-- Computable $\mathcal{M}_T \to \mathcal{M}$ conversion (`CompMT R → CompM R`) with
precomputed Chebyshev, Pascal, and $\alpha$-power tables and $O(1)$-bucket `dedupMBox`
compression. -/
def compMTToM [DecidableEq R] (A : Rˣ) (G K P Q : ℕ) (c : CompMT R) : ExecM (CompM R) := do
  let α : R := (A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  let chebArr ← compChebyshevTable R G
  let binRes := compPascalTable K
  tickCost binRes.2.ops binRes.2.space
  let binomArr := binRes.1
  let αArr ← compPowArray α K
  let flat ← flatMapSingleMT α chebArr binomArr αArr c
  tickSpace (flat.length + 1)
  dedupMBox K P Q flat

private lemma compMToCoords_flatMapSingleMT [DecidableEq R] (A : Rˣ) (G K : ℕ)
    (chebArr : Array (List R)) (binomArr : Array (Array ℕ)) (αArr : Array R)
    (hcheb_sz : chebArr.size = G + 1)
    (hcheb : ∀ g (hg : g ≤ G),
      compPolyToPoly (chebArr[g]'(by omega)) = Polynomial.Chebyshev.C R (g : ℤ) ∧
        (chebArr[g]'(by omega)).length ≤ g + 1)
    (hbinom_sz : binomArr.size = K + 1)
    (hbinom : ∀ m (_hm : m ≤ K), ∃ h : m < binomArr.size, (binomArr[m]'h).size = m + 1 ∧
      ∀ j (hj : j < (binomArr[m]'h).size), (binomArr[m]'h)[j]'hj = m.choose j)
    (hpow_sz : αArr.size = K + 1)
    (hpow : ∀ m (_hm : m ≤ K), ∃ h : m < αArr.size, αArr[m]'h =
      ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) ^ m)
    (c : CompMT R) :
    compMToCoords
      (flatMapSingleMT ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val)
        chebArr binomArr αArr c).1 =
      mtToMCoords A (compMTToCoords c) := by
  apply evalM_injective A
  rw [evalM_mtToMCoords]
  induction c with
  | nil => simp [flatMapSingleMT]
  | cons x c ih =>
    rw [flatMapSingleMT]
    simp only [execBind_fst, execPure_fst, compMToCoords_append, evalM_add, ih,
      compMTToCoords_cons, evalMT_add]
    congr 1
    rw [compMToCoords_singleMTToCompM A G K chebArr binomArr αArr hcheb_sz hcheb hbinom_sz
      hbinom hpow_sz hpow, evalM_mtToMCoords]

theorem compMTToM_correct [DecidableEq R] (A : Rˣ) (G K P Q : ℕ) (c : CompMT R) :
    compMToCoords (compMTToM A G K P Q c).1 = mtToMCoords A (compMTToCoords c) := by
  rw [compMTToM]
  dsimp only
  simp only [execBind_fst]
  obtain ⟨hcheb_sz, hcheb, _, _⟩ := compChebyshevTable_spec (R := R) G
  obtain ⟨hbin_sz, hbin, _, _⟩ := compPascalTable_spec K
  obtain ⟨hpow_sz, hpow, _, _⟩ := compPowArray_spec
    ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) K
  have hbinom : ∀ m (hm : m ≤ K), ∃ h : m < (compPascalTable K).1.size,
      ((compPascalTable K).1[m]'h).size = m + 1 ∧
        ∀ j (hj : j < ((compPascalTable K).1[m]'h).size),
          ((compPascalTable K).1[m]'h)[j]'hj = m.choose j := by
    intro m hm
    refine ⟨by omega, (hbin m hm).1, fun j hj ↦ (hbin m hm).2 j hj⟩
  have hpow' : ∀ m (hm : m ≤ K), ∃ h : m < (compPowArray _ K).1.size,
      (compPowArray ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) K).1[m]'h =
        ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) ^ m := by
    intro m hm
    refine ⟨by omega, hpow m hm⟩
  rw [compMToCoords_dedupMBox]
  exact compMToCoords_flatMapSingleMT A G K _ _ _ hcheb_sz hcheb hbin_sz hbinom hpow_sz hpow' c

private lemma int_gcd_le_add_natAbs_m (a b : ℤ) : Int.gcd a b ≤ a.natAbs + b.natAbs := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
    have hdvd : Int.gcd a b ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left a b)
    exact (Nat.le_of_dvd hpos hdvd).trans (Nat.le_add_right _ _)

theorem compMTToM_bounded_spec [DecidableEq R] (A : Rˣ) {I : ℕ} (hI : 1 ≤ I) {c : CompMT R}
    (hc_len : c.length ≤ 20 * I ^ 3)
    (hc_bd : ∀ x ∈ c, 2 * x.1.1 + x.1.2.p.natAbs ≤ I ∧ 2 * x.1.1 + x.1.2.q.natAbs ≤ 2 * I) :
    let res := compMTToM A (3 * I) I I (2 * I) c
    res.1.length ≤ 20 * I ^ 3 ∧
      res.2.ops ≤ 800 * I ^ 5 ∧
      res.2.space ≤ 300 * I ^ 5 := by
  obtain ⟨hcheb_sz, hcheb, hcheb_ops, hcheb_sp⟩ := compChebyshevTable_spec (R := R) (3 * I)
  obtain ⟨hbin_sz, hbin, hbin_ops, hbin_sp⟩ := compPascalTable_spec I
  obtain ⟨hpow_sz, hpow, hpow_ops, hpow_sp⟩ := compPowArray_spec
    ((A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val) I
  set α : R := (A ^ (2 : ℤ) : Rˣ).val + (A ^ (-2 : ℤ) : Rˣ).val
  set chebArr := (compChebyshevTable R (3 * I)).1
  set binomArr := (compPascalTable I).1
  set αArr := (compPowArray α I).1
  have h1_sq : 1 ≤ I ^ 2 := Nat.one_le_pow 2 I hI
  have hsingle : ∀ x ∈ c,
      let r := singleMTToCompM α chebArr binomArr αArr x.1 x.2
      r.1.length ≤ 8 * I ^ 2 ∧
        r.2.ops ≤ 20 * I ^ 2 ∧
        r.2.space = 0 ∧
        ∀ y ∈ r.1, inMBox I I (2 * I) y.1 = true := by
    intro x hx
    obtain ⟨hxP, hxQ⟩ := hc_bd x hx
    have hsp0 : 0 ≤ x.1.2.p := by
      rcases (isHalfPlane_iff x.1.2.p x.1.2.q).mp x.1.2.hpq with hp' | ⟨hp', _⟩ <;> omega
    have hk_le : x.1.1 ≤ I := by omega
    have hk1_le : x.1.1 + 1 ≤ 2 * I := by omega
    rw [singleMTToCompM]
    dsimp only
    by_cases hr0 : x.2 = 0
    · rw [ite_eq_left hr0]
      simp only [execBind_fst, execPure_fst, execBind_ops, tickOps_ops, execPure_ops, add_zero,
        execBind_space, tickOps_space, execPure_space]
      exact ⟨by simp, by omega, trivial, by simp⟩
    · rw [ite_eq_right hr0]
      by_cases hs0 : x.1.2 = HalfPlane.zero
      · rw [ite_eq_left hs0]
        simp only [execBind_fst, execPure_fst, execBind_ops, tickOps_ops, execPure_ops, add_zero,
          execBind_space, tickOps_space, execPure_space]
        refine ⟨?_, ?_, trivial, ?_⟩
        · exact (expandZeroRows_length_le _ _ _ _ _ _).trans (by
            have hI2 : I ≤ I ^ 2 := Nat.le_self_pow (by omega) I
            nlinarith)
        · have hI2 : I ≤ I ^ 2 := Nat.le_self_pow (by omega) I
          nlinarith
        · intro y hy
          obtain ⟨hyk, hys⟩ := expandZeroRows_mem (le_refl _) hy
          rw [inMBox_iff, hys]
          simp only [HalfPlane.zero_p, HalfPlane.zero_q, le_refl, Nat.cast_nonneg,
            and_true, true_and]
          omega
      · rw [ite_eq_right hs0]
        simp only [execBind_fst, execPure_fst, execBind_ops, tickOps_ops, execPure_ops, add_zero,
          execBind_space, tickOps_space, execPure_space]
        set gcdRes := posEuclidGCDWithSteps x.1.2.p.toNat x.1.2.q.natAbs
        set g := gcdRes.1
        have hg_eq : g = Int.gcd x.1.2.p x.1.2.q := by
          dsimp [g, gcdRes]
          rw [posEuclidGCDWithSteps_fst, Int.gcd, show x.1.2.p.toNat = x.1.2.p.natAbs by omega]
        have hg_le : g ≤ 3 * I := by
          rw [hg_eq]
          exact (int_gcd_le_add_natAbs_m _ _).trans (by omega)
        obtain ⟨_, hcs_len⟩ := lookupCheb_spec hcheb_sz hcheb g
        have hg1_le : g + 1 ≤ 4 * I := by omega
        have hgcd_ops : gcdRes.2 ≤ 8 * I := by
          have hlog : Nat.log 2 (min x.1.2.p.toNat x.1.2.q.natAbs + 1) ≤
              min x.1.2.p.toNat x.1.2.q.natAbs + 1 := by
            rcases eq_or_ne (min x.1.2.p.toNat x.1.2.q.natAbs + 1) 0 with h0 | hne
            · omega
            · exact (Nat.log_lt_self 2 hne).le
          have hstep : gcdRes.2 ≤ 2 * Nat.log 2 (min x.1.2.p.toNat x.1.2.q.natAbs + 1) + 2 :=
            posEuclidGCDWithSteps_snd_le x.1.2.p.toNat x.1.2.q.natAbs
          have hmin : min x.1.2.p.toNat x.1.2.q.natAbs ≤ I :=
            le_trans (Nat.min_le_left _ _) (by omega)
          omega
        have hI_sq : I ≤ I ^ 2 := Nat.le_self_pow (by omega) I
        refine ⟨?_, ?_, trivial, ?_⟩
        · calc (expandChebRows (x.1.2.p / (g : ℤ)) (x.1.2.q / (g : ℤ)) x.2 α binomArr αArr
                  (lookupCheb chebArr g) x.1.1 (x.1.1 + 1)).length
              ≤ (x.1.1 + 1) * (lookupCheb chebArr g).length :=
                expandChebRows_length_le _ _ _ _ _ _ _ _ _
            _ ≤ (2 * I) * (4 * I) := Nat.mul_le_mul hk1_le (by omega)
            _ = 8 * I ^ 2 := by ring
        · have hcs1 : (lookupCheb chebArr g).length + 1 ≤ 5 * I := by omega
          have hprod : (x.1.1 + 1) * ((lookupCheb chebArr g).length + 1) ≤ 10 * I ^ 2 :=
            (Nat.mul_le_mul hk1_le hcs1).trans (by ring_nf; rfl)
          nlinarith
        · intro y hy
          obtain ⟨m, hm, hyk, hys⟩ := expandChebRows_mem (le_refl _) hy
          have hm_le : m ≤ g := by omega
          rw [inMBox_iff]
          have hg_pos : 0 < g := by
            by_contra h0
            have hg0 : g = 0 := by omega
            rw [hg_eq, Int.gcd_eq_zero_iff] at hg0
            exact hs0 (HalfPlane.ext (by simp [hg0.1]) (by simp [hg0.2]))
          have hdivp : (g : ℤ) ∣ x.1.2.p := hg_eq ▸ Int.gcd_dvd_left x.1.2.p x.1.2.q
          have hdivq : (g : ℤ) ∣ x.1.2.q := hg_eq ▸ Int.gcd_dvd_right x.1.2.p x.1.2.q
          have hp0_nn : 0 ≤ x.1.2.p / (g : ℤ) := Int.ediv_nonneg hsp0 (by omega)
          have hmp0_nn : 0 ≤ (m : ℤ) * (x.1.2.p / (g : ℤ)) := mul_nonneg (by omega) hp0_nn
          have hp_eq : (g : ℤ) * (x.1.2.p / (g : ℤ)) = x.1.2.p := Int.mul_ediv_cancel' hdivp
          have hq_eq : (g : ℤ) * (x.1.2.q / (g : ℤ)) = x.1.2.q := Int.mul_ediv_cancel' hdivq
          have hmp_le : ((m : ℤ) * (x.1.2.p / (g : ℤ))).natAbs ≤ I := by
            have h1 : (m : ℤ) * (x.1.2.p / (g : ℤ)) ≤ (g : ℤ) * (x.1.2.p / (g : ℤ)) :=
              mul_le_mul_of_nonneg_right (by omega) hp0_nn
            omega
          have hmq_le : ((m : ℤ) * (x.1.2.q / (g : ℤ))).natAbs ≤ 2 * I := by
            have h1 : ((m : ℤ) * (x.1.2.q / (g : ℤ))).natAbs = m * (x.1.2.q / (g : ℤ)).natAbs :=
              Int.natAbs_mul _ _
            have h2 : g * (x.1.2.q / (g : ℤ)).natAbs = x.1.2.q.natAbs := by
              calc g * (x.1.2.q / (g : ℤ)).natAbs
                  = (g : ℤ).natAbs * (x.1.2.q / (g : ℤ)).natAbs := by rw [Int.natAbs_natCast]
                _ = ((g : ℤ) * (x.1.2.q / (g : ℤ))).natAbs := (Int.natAbs_mul _ _).symm
                _ = x.1.2.q.natAbs := by rw [hq_eq]
            have h3 : m * (x.1.2.q / (g : ℤ)).natAbs ≤ g * (x.1.2.q / (g : ℤ)).natAbs :=
              Nat.mul_le_mul_right _ hm_le
            omega
          rw [hys]
          rcases halfPlane_toHalfPlane_cases_cc ((m : ℤ) * (x.1.2.p / (g : ℤ)))
              ((m : ℤ) * (x.1.2.q / (g : ℤ))) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
            refine ⟨by omega, hmp0_nn, by omega, by omega, by omega⟩
          · have hmp0 : (m : ℤ) * (x.1.2.p / (g : ℤ)) = 0 := by
              have := (isHalfPlane_iff _ _).mp
                (HalfPlane.toHalfPlane ((m : ℤ) * (x.1.2.p / (g : ℤ)))
                  ((m : ℤ) * (x.1.2.q / (g : ℤ)))).hpq
              rcases this with hp' | ⟨hp', _⟩ <;> omega
            rw [h1, h2, hmp0, neg_zero]
            refine ⟨by omega, le_refl 0, by omega, by omega, by omega⟩
  have hflat_props :
      ∀ (l : CompMT R)
        (hl : ∀ x ∈ l,
          let r := singleMTToCompM α chebArr binomArr αArr x.1 x.2
          r.1.length ≤ 8 * I ^ 2 ∧ r.2.ops ≤ 20 * I ^ 2 ∧ r.2.space = 0 ∧
            ∀ y ∈ r.1, inMBox I I (2 * I) y.1 = true),
      let res := flatMapSingleMT α chebArr binomArr αArr l
      res.1.length ≤ l.length * (8 * I ^ 2) ∧
        res.2.ops ≤ l.length * (20 * I ^ 2) ∧
        res.2.space = 0 ∧
        ∀ y ∈ res.1, inMBox I I (2 * I) y.1 = true := by
    intro l
    induction l with
    | nil =>
      intro _
      simp [flatMapSingleMT]
    | cons x l ih =>
      intro hl
      obtain ⟨hx_len, hx_ops, hx_sp, hx_box⟩ := hl x (by simp)
      obtain ⟨ih_len, ih_ops, ih_sp, ih_box⟩ := ih (fun y hy ↦ hl y (by simp [hy]))
      rw [flatMapSingleMT]
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
        execPure_space, add_zero, List.length_append, List.mem_append, List.length_cons]
      refine ⟨by nlinarith, by nlinarith, by omega, fun y hy ↦ hy.elim (hx_box y) (ih_box y)⟩
  obtain ⟨hflat_len, hmap_ops, hmap_sp, hflat_box⟩ := hflat_props c hsingle
  rw [compMTToM]
  dsimp only
  simp only [execBind_fst, execBind_ops, execBind_space, tickCost_ops, tickCost_space,
    tickSpace_ops, tickSpace_space, zero_add]
  have hbox_size : (I + 1) * ((I + 1) * (2 * (2 * I) + 1)) ≤ 20 * I ^ 3 := by
    have h1 : I + 1 ≤ 2 * I := by omega
    have h2 : 2 * (2 * I) + 1 ≤ 5 * I := by omega
    calc (I + 1) * ((I + 1) * (2 * (2 * I) + 1))
        ≤ (2 * I) * ((2 * I) * (5 * I)) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
      _ = 20 * I ^ 3 := by ring
  have hI3_le : I ^ 3 ≤ I ^ 5 := Nat.pow_le_pow_right hI (by omega)
  have hI2_le : I ^ 2 ≤ I ^ 5 := Nat.pow_le_pow_right hI (by omega)
  have h1_le : 1 ≤ I ^ 5 := Nat.one_le_pow 5 I hI
  have hflat_le_I5 : (flatMapSingleMT α chebArr binomArr αArr c).1.length ≤ 160 * I ^ 5 := by
    calc _ ≤ c.length * (8 * I ^ 2) := hflat_len
      _ ≤ (20 * I ^ 3) * (8 * I ^ 2) := Nat.mul_le_mul_right _ hc_len
      _ = 160 * I ^ 5 := by ring
  refine ⟨(dedupMBox_length_le hflat_box).trans hbox_size, ?_, ?_⟩
  · rw [dedupMBox_ops]
    have hcheb_le : (compChebyshevTable R (3 * I)).2.ops ≤ 128 * I ^ 2 := by
      have : 3 * I + 1 ≤ 4 * I := by omega
      calc (compChebyshevTable R (3 * I)).2.ops ≤ 8 * (3 * I + 1) ^ 2 := hcheb_ops
        _ ≤ 8 * (4 * I) ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left this 2)
        _ = 128 * I ^ 2 := by ring
    have hbin_le : (compPascalTable I).2.ops ≤ 6 * I ^ 2 := by
      have h1 : I + 1 ≤ 2 * I := by omega
      have h2 : I + 2 ≤ 3 * I := by omega
      exact hbin_ops.trans ((Nat.mul_le_mul h1 h2).trans (by ring_nf; rfl))
    have hpow_le : (compPowArray α I).2.ops ≤ 2 * I ^ 2 := by
      have h1 : I + 1 ≤ 2 * I := by omega
      have h2 : I ≤ I ^ 2 := Nat.le_self_pow (by omega) I
      exact hpow_ops.trans (by omega)
    have hmap_le : (flatMapSingleMT α chebArr binomArr αArr c).2.ops ≤ 400 * I ^ 5 := by
      calc _ ≤ c.length * (20 * I ^ 2) := hmap_ops
        _ ≤ (20 * I ^ 3) * (20 * I ^ 2) := Nat.mul_le_mul_right _ hc_len
        _ = 400 * I ^ 5 := by ring
    simp only [add_assoc]
    calc (compChebyshevTable R (3 * I)).2.ops +
          ((compPascalTable I).2.ops +
            ((compPowArray α I).2.ops +
              ((flatMapSingleMT α chebArr binomArr αArr c).2.ops +
                ((flatMapSingleMT α chebArr binomArr αArr c).1.length +
                  ((I + 1) * ((I + 1) * (2 * (2 * I) + 1)) + 1)))))
        ≤ 128 * I ^ 2 + (6 * I ^ 2 + (2 * I ^ 2 + (400 * I ^ 5 +
            (160 * I ^ 5 + (20 * I ^ 3 + 1))))) := by
          refine Nat.add_le_add hcheb_le (Nat.add_le_add hbin_le (Nat.add_le_add hpow_le
            (Nat.add_le_add hmap_le (Nat.add_le_add hflat_le_I5
              (Nat.add_le_add hbox_size le_rfl)))))
      _ ≤ 128 * I ^ 5 + (6 * I ^ 5 + (2 * I ^ 5 + (400 * I ^ 5 +
            (160 * I ^ 5 + (20 * I ^ 5 + I ^ 5))))) := by
          gcongr
      _ ≤ 800 * I ^ 5 := by ring_nf; omega
  · rw [dedupMBox_space]
    have hcheb_sp_le : (compChebyshevTable R (3 * I)).2.space ≤ 48 * I ^ 2 := by
      have : 3 * I + 1 ≤ 4 * I := by omega
      calc (compChebyshevTable R (3 * I)).2.space ≤ 3 * (3 * I + 1) ^ 2 := hcheb_sp
        _ ≤ 3 * (4 * I) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left this 2)
        _ = 48 * I ^ 2 := by ring
    have hbin_sp_le : (compPascalTable I).2.space ≤ 6 * I ^ 2 := by
      have h1 : I + 1 ≤ 2 * I := by omega
      have h2 : I + 2 ≤ 3 * I := by omega
      exact hbin_sp.trans ((Nat.mul_le_mul h1 h2).trans (by ring_nf; rfl))
    have hpow_sp_le : (compPowArray α I).2.space ≤ 2 * I ^ 2 := by
      have h1 : I + 1 ≤ 2 * I := by omega
      have h2 : I ≤ I ^ 2 := Nat.le_self_pow (by omega) I
      exact hpow_sp.trans (by omega)
    rw [hmap_sp]
    simp only [zero_add, add_assoc]
    calc (compChebyshevTable R (3 * I)).2.space +
          ((compPascalTable I).2.space +
            ((compPowArray α I).2.space +
              ((flatMapSingleMT α chebArr binomArr αArr c).1.length +
                (1 + ((I + 1) * ((I + 1) * (2 * (2 * I) + 1)) + 1)))))
        ≤ 48 * I ^ 2 + (6 * I ^ 2 + (2 * I ^ 2 + (160 * I ^ 5 + (1 + (20 * I ^ 3 + 1))))) := by
          refine Nat.add_le_add hcheb_sp_le (Nat.add_le_add hbin_sp_le
            (Nat.add_le_add hpow_sp_le (Nat.add_le_add hflat_le_I5
              (Nat.add_le_add le_rfl (Nat.add_le_add hbox_size le_rfl)))))
      _ ≤ 48 * I ^ 5 + (6 * I ^ 5 + (2 * I ^ 5 + (160 * I ^ 5 +
            (I ^ 5 + (20 * I ^ 5 + I ^ 5))))) := by
          gcongr
      _ ≤ 300 * I ^ 5 := by ring_nf; omega

/-- Computable $\mathrm{SL}(2, \mathbb{Z})$ action on `CompM R`. -/
def compSL2M (γ : SL(2, ℤ)) (c : CompM R) : ExecM (CompM R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ ((x.1.1, actHalfPlane γ x.1.2), x.2))

@[simp]
theorem compMToCoords_SL2M (γ : SL(2, ℤ)) (c : CompM R) :
    compMToCoords (compSL2M γ c).1 = coordSL2M γ (compMToCoords c) := by
  have : Nonempty Rˣ := ⟨1⟩
  let A : Rˣ := 1
  apply evalM_injective (R := R) A
  rw [evalM_coordSL2M, compSL2M]
  simp only [execBind_fst, execPure_fst]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compMToCoords_cons, evalM_add, ih, map_add]
    congr 1
    rw [evalM_single, evalM_single, map_smul, mBasisElem_def, mBasisElem_def, map_mul, map_pow,
      sl2Act_boundaryLoop, sl2Act_torusLink, actHalfPlane_def]
    congr 2
    rcases halfPlane_toHalfPlane_cases_cc _ _ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, torusLink_neg]

omit [CommRing R] in
theorem compSL2M_length (γ : SL(2, ℤ)) (c : CompM R) : (compSL2M γ c).1.length = c.length := by
  rw [compSL2M, execBind_fst, execPure_fst, List.length_map]

omit [CommRing R] in
theorem compSL2M_ops (γ : SL(2, ℤ)) (c : CompM R) : (compSL2M γ c).2.ops = c.length + 1 := by
  rw [compSL2M, execBind_ops, tickOps_ops, execPure_ops, add_zero]

omit [CommRing R] in
theorem compSL2M_space (γ : SL(2, ℤ)) (c : CompM R) : (compSL2M γ c).2.space = 0 := by
  rw [compSL2M, execBind_space, tickOps_space, execPure_space]

/-- Computable boundary-loop shift $\partial^d$ on `CompM R`. -/
def compShiftPeripheral (d : ℕ) (c : CompM R) : ExecM (CompM R) := do
  tickOps (c.length + 1)
  pure (c.map fun x ↦ ((x.1.1 + d, x.1.2), x.2))

@[simp]
theorem compMToCoords_shiftPeripheral (d : ℕ) (c : CompM R) :
    compMToCoords (compShiftPeripheral d c).1 = coordShiftPeripheral d (compMToCoords c) := by
  have : Nonempty Rˣ := ⟨1⟩
  let A : Rˣ := 1
  apply evalM_injective (R := R) A
  rw [evalM_coordShiftPeripheral, compShiftPeripheral]
  simp only [execBind_fst, execPure_fst]
  induction c with
  | nil => simp
  | cons x c ih =>
    simp only [List.map_cons, compMToCoords_cons, evalM_add, ih, mul_add]
    congr 1
    rw [evalM_single, evalM_single, mul_smul_comm, mBasisElem_def, mBasisElem_def, ← mul_assoc,
      ← pow_add, add_comm d x.1.1]

omit [CommRing R] in
theorem compShiftPeripheral_length (d : ℕ) (c : CompM R) :
    (compShiftPeripheral d c).1.length = c.length := by
  rw [compShiftPeripheral, execBind_fst, execPure_fst, List.length_map]

omit [CommRing R] in
theorem compShiftPeripheral_ops (d : ℕ) (c : CompM R) :
    (compShiftPeripheral d c).2.ops = c.length + 1 := by
  rw [compShiftPeripheral, execBind_ops, tickOps_ops, execPure_ops, add_zero]

omit [CommRing R] in
theorem compShiftPeripheral_space (d : ℕ) (c : CompM R) :
    (compShiftPeripheral d c).2.space = 0 := by
  rw [compShiftPeripheral, execBind_space, tickOps_space, execPure_space]

end CompMTToM

end Papers.arxiv_2405_20159
