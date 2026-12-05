module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.List.GetD

/-!
# Definitions and Primitives for Miller's Finite Test

This module defines the auxiliary functions $\gamma, \delta$, step intervals $U_i^j$, index
stairs, cover counts $\mathrm{coverset}$ and $\mathrm{coverall}$, and step-difference intervals
$V_i^j$ from Section 2.2 of `arXiv:2407.14445`, together with unfolding equations and basic
`rangeMin`/`rangeMax`/`millerT0` specifications.

## Main declarations

- `millerGamma`, `millerDelta`, `millerPairInterval`, `ptGamma`, `ptDelta`, `rangeMin`,
  `rangeMax`, `millerT0Aux`, `millerT0`, `millerStairAux`, `millerStairStart`, `millerStair`,
  `millerStairLo`, `stairLookup`, `millerRightIdx`, `millerStageIntervals`, `millerTest`,
  `millerCover`, `millerCoverRat`, `millerTestMeasure`, `sampleOfFinset`, `millerCoverset`,
  `millerCoverall`, `millerDiffInterval`, `millerDiffLen`.
- `millerGamma_sub_millerDelta`, `pairwise_fst_lt`, `pairwise_snd_le`, `rangeMin_spec`,
  `rangeMax_spec`, `rangeMin_unique`, `millerT0_none_iff`, `millerT0_some_iff`,
  `millerStairStart_le`, `ptGamma_le_of_stairStart_le`, `stairStart_le_of_lt_gamma`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - Section 2.2 construction of $M(Q)$, $\gamma$, $\delta$, $t_0$, $(s_h, t_h)$, $r^j(i)$,
    $\mathrm{coverset}_Q$, $\mathrm{coverall}_Q$, and $V_i^j$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open MeasureTheory

/-! ### Core definitions -/

/-- Auxiliary function $\gamma(q, y) = y - c q$. -/
def millerGamma (c : ℚ) (p : ℚ × ℚ) : ℚ := p.2 - c * p.1

/-- Auxiliary function $\delta(q, y) = y - d q$. -/
def millerDelta (d : ℚ) (p : ℚ × ℚ) : ℚ := p.2 - d * p.1

/-- Interval endpoints $[(d - c) p_1, \gamma(q) - \delta(p)]$ associated with a pair of sample
points `p` and `q`. -/
def millerPairInterval (c d : ℚ) (p q : ℚ × ℚ) : ℚ × ℚ :=
  ((d - c) * p.1, millerGamma c q - millerDelta d p)

@[simp]
theorem millerGamma_eq (c : ℚ) (p : ℚ × ℚ) : millerGamma c p = p.2 - c * p.1 := by rfl

@[simp]
theorem millerDelta_eq (d : ℚ) (p : ℚ × ℚ) : millerDelta d p = p.2 - d * p.1 := by rfl

@[simp]
theorem millerPairInterval_eq (c d : ℚ) (p q : ℚ × ℚ) :
    millerPairInterval c d p q = ((d - c) * p.1, millerGamma c q - millerDelta d p) := by rfl

/-- Value $\gamma(q_i, g(q_i))$ at index `i` of `pts` (defaulting to `(0, 0)` out of bounds). -/
def ptGamma (c : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) : ℚ :=
  millerGamma c (pts.getD i (0, 0))

/-- Value $\delta(q_i, g(q_i))$ at index `i` of `pts` (defaulting to `(0, 0)` out of bounds). -/
def ptDelta (d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) : ℚ :=
  millerDelta d (pts.getD i (0, 0))

@[simp]
theorem ptGamma_eq (c : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) :
    ptGamma c pts i = millerGamma c (pts.getD i (0, 0)) := by rfl

@[simp]
theorem ptDelta_eq (d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) :
    ptDelta d pts i = millerDelta d (pts.getD i (0, 0)) := by rfl

/-- Largest minimizer of `f` on `[lo, lo + len]`. -/
def rangeMin (f : ℕ → ℚ) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | k + 1 =>
    let best := rangeMin f lo k
    if f (lo + k + 1) ≤ f best then lo + k + 1 else best

/-- Base equation for `rangeMin`. -/
@[simp]
theorem rangeMin_zero (f : ℕ → ℚ) (lo : ℕ) : rangeMin f lo 0 = lo := by rfl

/-- Step equation for `rangeMin`. -/
@[simp]
theorem rangeMin_succ (f : ℕ → ℚ) (lo k : ℕ) :
    rangeMin f lo (k + 1) =
      let best := rangeMin f lo k
      if f (lo + k + 1) ≤ f best then lo + k + 1 else best := by rfl

/-- Largest maximizer of `f` on `[lo, lo + len]`. -/
def rangeMax (f : ℕ → ℚ) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | k + 1 =>
    let best := rangeMax f lo k
    if f best ≤ f (lo + k + 1) then lo + k + 1 else best

/-- Base equation for `rangeMax`. -/
@[simp]
theorem rangeMax_zero (f : ℕ → ℚ) (lo : ℕ) : rangeMax f lo 0 = lo := by rfl

/-- Step equation for `rangeMax`. -/
@[simp]
theorem rangeMax_succ (f : ℕ → ℚ) (lo k : ℕ) :
    rangeMax f lo (k + 1) =
      let best := rangeMax f lo k
      if f best ≤ f (lo + k + 1) then lo + k + 1 else best := by rfl

/-- Bounded downward search helper for `millerT0`. -/
def millerT0Aux (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if ptGamma c pts j < ptGamma c pts k then some k else millerT0Aux c pts j k

/-- Base equation for `millerT0Aux`. -/
@[simp]
theorem millerT0Aux_zero (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerT0Aux c pts j 0 = none := by rfl

/-- Step equation for `millerT0Aux`. -/
@[simp]
theorem millerT0Aux_succ (c : ℚ) (pts : List (ℚ × ℚ)) (j k : ℕ) :
    millerT0Aux c pts j (k + 1) =
      if ptGamma c pts j < ptGamma c pts k then some k else millerT0Aux c pts j k := by rfl

/-- Largest index `t < j` with `millerGamma c pts[j] < millerGamma c pts[t]`, or `none`
(representing `-1`) if no such index exists. -/
def millerT0 (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : Option ℕ :=
  millerT0Aux c pts j j

/-- Unfolding identity for `millerT0`. -/
theorem millerT0_def (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerT0 c pts j = millerT0Aux c pts j j := by rfl

/-- Fuel-bounded recursive builder for `millerStair`. -/
def millerStairAux (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, lo =>
    if lo < j then
      let s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
      let t := rangeMax (ptGamma c pts) s (j - 1 - s)
      (s, t) :: millerStairAux c d pts j fuel (t + 1)
    else []

/-- Base equation for `millerStairAux`. -/
@[simp]
theorem millerStairAux_zero (c d : ℚ) (pts : List (ℚ × ℚ)) (j lo : ℕ) :
    millerStairAux c d pts j 0 lo = [] := by rfl

/-- Step equation for `millerStairAux`. -/
@[simp]
theorem millerStairAux_succ (c d : ℚ) (pts : List (ℚ × ℚ)) (j fuel lo : ℕ) :
    millerStairAux c d pts j (fuel + 1) lo =
      if lo < j then
        let s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
        let t := rangeMax (ptGamma c pts) s (j - 1 - s)
        (s, t) :: millerStairAux c d pts j fuel (t + 1)
      else [] := by rfl

/-- The lower index bound `t_0 + 1` (or `0` when `t_0 = none`) starting the index stair at
step `j`. -/
def millerStairStart (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : ℕ :=
  match millerT0 c pts j with
  | none => 0
  | some t => t + 1

/-- Unfolding identity for `millerStairStart`. -/
theorem millerStairStart_def (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerStairStart c pts j =
      match millerT0 c pts j with
      | none => 0
      | some t => t + 1 := by rfl

/-- Index stair `[(s_1, t_1), ..., (s_l, t_l)]` at step `j` of Miller's test construction. -/
def millerStair (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : List (ℕ × ℕ) :=
  let lo := millerStairStart c pts j
  millerStairAux c d pts j (j - lo) lo

/-- Unfolding identity for `millerStair`. -/
theorem millerStair_def (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerStair c d pts j =
      let lo := millerStairStart c pts j
      millerStairAux c d pts j (j - lo) lo := by rfl

/-- Lower bound `lo_h` of the minimization range defining `s_h` at index `h` of
`millerStair c d pts j`. -/
def millerStairLo (c d : ℚ) (pts : List (ℚ × ℚ)) (j h : ℕ) : ℕ :=
  if h = 0 then millerStairStart c pts j
  else ((millerStair c d pts j).getD (h - 1) (0, 0)).2 + 1

/-- Unfolding identity for `millerStairLo`. -/
theorem millerStairLo_def (c d : ℚ) (pts : List (ℚ × ℚ)) (j h : ℕ) :
    millerStairLo c d pts j h =
      if h = 0 then millerStairStart c pts j
      else ((millerStair c d pts j).getD (h - 1) (0, 0)).2 + 1 := by rfl

/-- Lookup right-endpoint update for index `i` in an index stair list. -/
def stairLookup (i : ℕ) : ℕ → List (ℕ × ℕ) → Option ℕ
  | _, [] => none
  | tPrev, (s, t) :: rest => if i = s then some tPrev else stairLookup i t rest

/-- Base equation for `stairLookup`. -/
@[simp]
theorem stairLookup_nil (i tPrev : ℕ) : stairLookup i tPrev [] = none := by rfl

/-- Cons equation for `stairLookup`. -/
@[simp]
theorem stairLookup_cons_eq (i tPrev s t : ℕ) (rest : List (ℕ × ℕ)) :
    stairLookup i tPrev ((s, t) :: rest) =
      if i = s then some tPrev else stairLookup i t rest := by rfl

/-- Right-endpoint index `r^j(i)` of the `i`-th interval after step `j` of Miller's test. -/
def millerRightIdx (c d : ℚ) (pts : List (ℚ × ℚ)) : ℕ → ℕ → ℕ
  | 0, i => i
  | j + 1, i =>
    match stairLookup i (j + 1) (millerStair c d pts (j + 1)) with
    | some r => r
    | none => millerRightIdx c d pts j i

/-- Base equation for `millerRightIdx`. -/
@[simp]
theorem millerRightIdx_zero (c d : ℚ) (pts : List (ℚ × ℚ)) (i : ℕ) :
    millerRightIdx c d pts 0 i = i := by rfl

/-- Step equation for `millerRightIdx`. -/
theorem millerRightIdx_succ (c d : ℚ) (pts : List (ℚ × ℚ)) (j i : ℕ) :
    millerRightIdx c d pts (j + 1) i =
      match stairLookup i (j + 1) (millerStair c d pts (j + 1)) with
      | some r => r
      | none => millerRightIdx c d pts j i := by rfl

/-- The list of intervals `[U_0^j, ..., U_n^j]` after step `j` of Miller's test. -/
def millerStageIntervals (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : List (ℚ × ℚ) :=
  (List.range pts.length).map fun i ↦
    millerPairInterval c d (pts.getD i (0, 0))
      (pts.getD (millerRightIdx c d pts j i) (0, 0))

/-- Unfolding identity for `millerStageIntervals`. -/
theorem millerStageIntervals_def (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerStageIntervals c d pts j =
      (List.range pts.length).map fun i ↦
        millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts j i) (0, 0)) := by rfl

/-- Miller's finite test $M(\mathrm{pts})$ on a finite sample list `pts`. -/
def millerTest (c d : ℚ) (pts : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  if pts = [] then [] else millerStageIntervals c d pts (pts.length - 1)

/-- Unfolding identity for `millerTest`. -/
theorem millerTest_def (c d : ℚ) (pts : List (ℚ × ℚ)) :
    millerTest c d pts =
      if pts = [] then [] else millerStageIntervals c d pts (pts.length - 1) := by rfl

/-- Number of intervals in `millerTest c d pts` covering `x : ℝ`. -/
noncomputable def millerCover (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℝ) : ℕ :=
  ((millerTest c d pts).map fun I ↦
    (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℕ)) x).sum

/-- Unfolding identity for `millerCover`. -/
theorem millerCover_def (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℝ) :
    millerCover c d pts x =
      ((millerTest c d pts).map fun I ↦
        (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℕ)) x).sum := by rfl

/-- Computable rational-argument cover count for `millerTest c d pts`. -/
def millerCoverRat (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℚ) : ℕ :=
  ((millerTest c d pts).map fun I ↦ if I.1 ≤ x ∧ x ≤ I.2 then 1 else 0).sum

/-- Unfolding identity for `millerCoverRat`. -/
theorem millerCoverRat_def (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℚ) :
    millerCoverRat c d pts x =
      ((millerTest c d pts).map fun I ↦ if I.1 ≤ x ∧ x ≤ I.2 then 1 else 0).sum := by rfl

/-- Bridge between `millerCover` at a rational point `(x : ℝ)` and computable `millerCoverRat`. -/
theorem millerCover_ratCast (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℚ) :
    millerCover c d pts (x : ℝ) = millerCoverRat c d pts x := by
  rw [millerCover_def, millerCoverRat_def]
  congr 1
  refine List.map_congr_left fun I _ ↦ ?_
  by_cases h : I.1 ≤ x ∧ x ≤ I.2
  · simp [Set.mem_Icc, h]
  · simp [Set.mem_Icc, h]

/-- Total length (Lebesgue measure) of the finite test `millerTest c d pts`. -/
def millerTestMeasure (c d : ℚ) (pts : List (ℚ × ℚ)) : ℚ :=
  ((millerTest c d pts).map fun I ↦ max (I.2 - I.1) 0).sum

/-- Unfolding identity for `millerTestMeasure`. -/
theorem millerTestMeasure_def (c d : ℚ) (pts : List (ℚ × ℚ)) :
    millerTestMeasure c d pts =
      ((millerTest c d pts).map fun I ↦ max (I.2 - I.1) 0).sum := by rfl

/-- Sorted sample list `[(q_0, g q_0), ..., (q_n, g q_n)]` associated with a finite set `Q`. -/
noncomputable def sampleOfFinset (g : ℚ → ℚ) (Q : Finset ℚ) : List (ℚ × ℚ) :=
  (Q.sort (· ≤ ·)).map fun q ↦ (q, g q)

/-- Unfolding identity for `sampleOfFinset`. -/
theorem sampleOfFinset_def (g : ℚ → ℚ) (Q : Finset ℚ) :
    sampleOfFinset g Q = (Q.sort (· ≤ ·)).map fun q ↦ (q, g q) := by rfl

/-- Cover multiplicity $\mathrm{coverset}_Q(x)$ of Miller's test on `Q`. -/
noncomputable def millerCoverset (c d : ℚ) (g : ℚ → ℚ) (Q : Finset ℚ) (x : ℝ) : ℕ :=
  millerCover c d (sampleOfFinset g Q) x

/-- Unfolding identity for `millerCoverset`. -/
theorem millerCoverset_def (c d : ℚ) (g : ℚ → ℚ) (Q : Finset ℚ) (x : ℝ) :
    millerCoverset c d g Q x = millerCover c d (sampleOfFinset g Q) x := by rfl

/-- Supremum cover multiplicity $\mathrm{coverall}_Q(x) = \max_{H \subseteq Q}
\mathrm{coverset}_H(x)$. -/
noncomputable def millerCoverall (c d : ℚ) (g : ℚ → ℚ) (Q : Finset ℚ) (x : ℝ) : ℕ :=
  Q.powerset.sup fun H ↦ millerCoverset c d g H x

/-- Unfolding identity for `millerCoverall`. -/
theorem millerCoverall_def (c d : ℚ) (g : ℚ → ℚ) (Q : Finset ℚ) (x : ℝ) :
    millerCoverall c d g Q x = Q.powerset.sup fun H ↦ millerCoverset c d g H x := by rfl

/-- Half-open step-difference interval $V_i^j = (\max U_i^{j-1}, \max U_i^j]$ at step `j`. -/
def millerDiffInterval (c d : ℚ) (pts : List (ℚ × ℚ)) (j i : ℕ) : Set ℝ :=
  Set.Ioc
    ((ptGamma c pts (millerRightIdx c d pts (j - 1) i) - ptDelta d pts i : ℚ) : ℝ)
    ((ptGamma c pts (millerRightIdx c d pts j i) - ptDelta d pts i : ℚ) : ℝ)

/-- Unfolding identity for `millerDiffInterval`. -/
theorem millerDiffInterval_def (c d : ℚ) (pts : List (ℚ × ℚ)) (j i : ℕ) :
    millerDiffInterval c d pts j i =
      Set.Ioc
        ((ptGamma c pts (millerRightIdx c d pts (j - 1) i) - ptDelta d pts i : ℚ) : ℝ)
        ((ptGamma c pts (millerRightIdx c d pts j i) - ptDelta d pts i : ℚ) : ℝ) := by rfl

/-- Step-difference length `γ(r^j(i)) - γ(r^{j-1}(i))` at step `j`, index `i`. -/
def millerDiffLen (c d : ℚ) (pts : List (ℚ × ℚ)) (j i : ℕ) : ℚ :=
  ptGamma c pts (millerRightIdx c d pts j i) -
    ptGamma c pts (millerRightIdx c d pts (j - 1) i)

/-- Unfolding identity for `millerDiffLen`. -/
theorem millerDiffLen_def (c d : ℚ) (pts : List (ℚ × ℚ)) (j i : ℕ) :
    millerDiffLen c d pts j i =
      ptGamma c pts (millerRightIdx c d pts j i) -
        ptGamma c pts (millerRightIdx c d pts (j - 1) i) := by rfl

/-! ### Elementary identities and `rangeMin`/`rangeMax`/`millerT0` specifications -/

/-- Fundamental relation $\gamma(p) - \delta(p) = (d - c) p_1$. -/
theorem millerGamma_sub_millerDelta (c d : ℚ) (p : ℚ × ℚ) :
    millerGamma c p - millerDelta d p = (d - c) * p.1 := by
  simp only [millerGamma, millerDelta]; ring

/-- Strict monotonicity of the first coordinate for `pts` via `getD`. -/
theorem pairwise_fst_lt {pts : List (ℚ × ℚ)}
    (hsort : (pts.map Prod.fst).Pairwise (· < ·)) {i j : ℕ}
    (hij : i < j) (hj : j < pts.length) :
    (pts.getD i (0, 0)).1 < (pts.getD j (0, 0)).1 := by
  have hi : i < pts.length := hij.trans hj
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  have h := (List.pairwise_iff_getElem.mp hsort) i j (by simpa using hi) (by simpa using hj) hij
  simpa using h

/-- Monotonicity of the second coordinate for `pts` via `getD`. -/
theorem pairwise_snd_le {pts : List (ℚ × ℚ)}
    (hmono : (pts.map Prod.snd).Pairwise (· ≤ ·)) {i j : ℕ}
    (hij : i < j) (hj : j < pts.length) :
    (pts.getD i (0, 0)).2 ≤ (pts.getD j (0, 0)).2 := by
  have hi : i < pts.length := hij.trans hj
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  have h := (List.pairwise_iff_getElem.mp hmono) i j (by simpa using hi) (by simpa using hj) hij
  simpa using h

/-- Specification of `rangeMin`: bounds and largest-minimizer property on `[lo, lo + len]`. -/
theorem rangeMin_spec (f : ℕ → ℚ) (lo len : ℕ) :
    lo ≤ rangeMin f lo len ∧ rangeMin f lo len ≤ lo + len ∧
      (∀ z, lo ≤ z → z ≤ lo + len → f (rangeMin f lo len) ≤ f z) ∧
      (∀ z, rangeMin f lo len < z → z ≤ lo + len → f (rangeMin f lo len) < f z) := by
  induction len with
  | zero =>
    refine ⟨le_rfl, by simp [rangeMin], fun z h1 h2 ↦ ?_, fun z h1 h2 ↦ ?_⟩
    · have hz : z = lo := by omega
      subst hz; exact le_rfl
    · simp only [rangeMin] at h1; omega
  | succ k ih =>
    obtain ⟨hlo, hhi, hmin, hgt⟩ := ih
    simp only [rangeMin]
    split_ifs with h
    · refine ⟨by omega, by omega, fun z hz1 hz2 ↦ ?_, fun z hz1 hz2 ↦ by omega⟩
      rcases eq_or_lt_of_le hz2 with rfl | hlt
      · exact le_rfl
      · exact h.trans (hmin z hz1 (by omega))
    · push Not at h
      refine ⟨hlo, by omega, fun z hz1 hz2 ↦ ?_, fun z hz1 hz2 ↦ ?_⟩
      · rcases eq_or_lt_of_le hz2 with rfl | hlt
        · exact h.le
        · exact hmin z hz1 (by omega)
      · rcases eq_or_lt_of_le hz2 with rfl | hlt
        · exact h
        · exact hgt z hz1 (by omega)

/-- Specification of `rangeMax`: bounds and largest-maximizer property on `[lo, lo + len]`. -/
theorem rangeMax_spec (f : ℕ → ℚ) (lo len : ℕ) :
    lo ≤ rangeMax f lo len ∧ rangeMax f lo len ≤ lo + len ∧
      (∀ z, lo ≤ z → z ≤ lo + len → f z ≤ f (rangeMax f lo len)) ∧
      (∀ z, rangeMax f lo len < z → z ≤ lo + len → f z < f (rangeMax f lo len)) := by
  induction len with
  | zero =>
    refine ⟨le_rfl, by simp [rangeMax], fun z h1 h2 ↦ ?_, fun z h1 h2 ↦ ?_⟩
    · have hz : z = lo := by omega
      subst hz; exact le_rfl
    · simp only [rangeMax] at h1; omega
  | succ k ih =>
    obtain ⟨hlo, hhi, hmax, hgt⟩ := ih
    simp only [rangeMax]
    split_ifs with h
    · refine ⟨by omega, by omega, fun z hz1 hz2 ↦ ?_, fun z hz1 hz2 ↦ by omega⟩
      rcases eq_or_lt_of_le hz2 with rfl | hlt
      · exact le_rfl
      · exact (hmax z hz1 (by omega)).trans h
    · push Not at h
      refine ⟨hlo, by omega, fun z hz1 hz2 ↦ ?_, fun z hz1 hz2 ↦ ?_⟩
      · rcases eq_or_lt_of_le hz2 with rfl | hlt
        · exact h.le
        · exact hmax z hz1 (by omega)
      · rcases eq_or_lt_of_le hz2 with rfl | hlt
        · exact h
        · exact hgt z hz1 (by omega)

/-- Uniqueness of the largest minimizer on `[lo, lo + len]`. -/
theorem rangeMin_unique {f : ℕ → ℚ} {lo len x : ℕ}
    (h1 : lo ≤ x) (h2 : x ≤ lo + len)
    (hmin : ∀ z, lo ≤ z → z ≤ lo + len → f x ≤ f z)
    (hgt : ∀ z, x < z → z ≤ lo + len → f x < f z) :
    rangeMin f lo len = x := by
  obtain ⟨r1, r2, rmin, rgt⟩ := rangeMin_spec f lo len
  rcases lt_trichotomy (rangeMin f lo len) x with hlt | heq | hlt
  · exact absurd (rgt x hlt h2) (not_lt.mpr (hmin _ r1 r2))
  · exact heq
  · exact absurd (hgt _ hlt r2) (not_lt.mpr (rmin x h1 h2))

private lemma millerT0Aux_none_iff (c : ℚ) (pts : List (ℚ × ℚ)) (j m : ℕ) :
    millerT0Aux c pts j m = none ↔ ∀ z < m, ptGamma c pts z ≤ ptGamma c pts j := by
  induction m with
  | zero => simp [millerT0Aux]
  | succ k ih =>
    simp only [millerT0Aux]
    split_ifs with h
    · refine ⟨by simp, fun hall ↦ absurd (hall k (Nat.lt_succ_self k)) (not_le.mpr h)⟩
    · rw [ih]
      refine ⟨fun hall z hz ↦ ?_, fun hall z hz ↦ hall z (Nat.lt_succ_of_lt hz)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
      · exact hall z hlt
      · exact not_lt.mp h

private lemma millerT0Aux_some_iff (c : ℚ) (pts : List (ℚ × ℚ)) (j m t : ℕ) :
    millerT0Aux c pts j m = some t ↔
      t < m ∧ ptGamma c pts j < ptGamma c pts t ∧
        ∀ z, t < z → z < m → ptGamma c pts z ≤ ptGamma c pts j := by
  induction m with
  | zero => simp [millerT0Aux]
  | succ k ih =>
    simp only [millerT0Aux]
    split_ifs with h
    · constructor
      · rintro ⟨rfl⟩
        exact ⟨Nat.lt_succ_self _, h, fun z hz1 hz2 ↦ by omega⟩
      · rintro ⟨ht, hgt, hle⟩
        congr 1
        by_contra hne
        have htk : t < k := by omega
        exact absurd (hle k htk (Nat.lt_succ_self k)) (not_le.mpr h)
    · rw [ih]
      constructor
      · rintro ⟨ht, hgt, hle⟩
        refine ⟨Nat.lt_succ_of_lt ht, hgt, fun z hz1 hz2 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz2 with hlt | rfl
        · exact hle z hz1 hlt
        · exact not_lt.mp h
      · rintro ⟨ht, hgt, hle⟩
        have htk : t < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hlt
          · exact absurd hgt h
        exact ⟨htk, hgt, fun z hz1 hz2 ↦ hle z hz1 (Nat.lt_succ_of_lt hz2)⟩

/-- Characterization of `millerT0 c pts j = none`. -/
theorem millerT0_none_iff (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerT0 c pts j = none ↔ ∀ z < j, ptGamma c pts z ≤ ptGamma c pts j :=
  millerT0Aux_none_iff c pts j j

/-- Characterization of `millerT0 c pts j = some t`. -/
theorem millerT0_some_iff (c : ℚ) (pts : List (ℚ × ℚ)) (j t : ℕ) :
    millerT0 c pts j = some t ↔
      t < j ∧ ptGamma c pts j < ptGamma c pts t ∧
        ∀ z, t < z → z < j → ptGamma c pts z ≤ ptGamma c pts j :=
  millerT0Aux_some_iff c pts j j t

/-- `millerStairStart c pts j` is at most `j`. -/
theorem millerStairStart_le (c : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    millerStairStart c pts j ≤ j := by
  simp only [millerStairStart]
  cases h : millerT0 c pts j with
  | none => exact Nat.zero_le j
  | some t =>
    dsimp only
    have ht := ((millerT0_some_iff c pts j t).mp h).1
    omega

/-- Any index `z` with `millerStairStart c pts j ≤ z < j` satisfies
`ptGamma c pts z ≤ ptGamma c pts j`. -/
theorem ptGamma_le_of_stairStart_le {c : ℚ} {pts : List (ℚ × ℚ)} {j z : ℕ}
    (h1 : millerStairStart c pts j ≤ z) (h2 : z < j) :
    ptGamma c pts z ≤ ptGamma c pts j := by
  simp only [millerStairStart] at h1
  cases h : millerT0 c pts j with
  | none => exact (millerT0_none_iff c pts j).mp h z h2
  | some t =>
    rw [h] at h1; dsimp only at h1
    exact ((millerT0_some_iff c pts j t).mp h).2.2 z (by omega) h2

/-- Any index `z < j` with `ptGamma c pts j < ptGamma c pts z` lies strictly below
`millerStairStart c pts j`. -/
theorem stairStart_le_of_lt_gamma {c : ℚ} {pts : List (ℚ × ℚ)} {j z : ℕ}
    (hz : z < j) (hgt : ptGamma c pts j < ptGamma c pts z) :
    z + 1 ≤ millerStairStart c pts j := by
  simp only [millerStairStart]
  cases h : millerT0 c pts j with
  | none => exact absurd ((millerT0_none_iff c pts j).mp h z hz) (not_le.mpr hgt)
  | some t =>
    dsimp only
    obtain ⟨_, _, hle⟩ := (millerT0_some_iff c pts j t).mp h
    by_contra hlt
    exact absurd (hle z (by omega) hz) (not_le.mpr hgt)

end Papers.arxiv_2407_14445
