module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.OuterFaceSubdiv

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent

/-!
# Curve Cycle Unwinding into Simple Closed Jordan Curves (Appendix B)

This module formalizes the curve-cycle unwinding procedure of Chan, He, and Xue, *Enclosing Points
with Geometric Objects* (`arXiv:2402.17322`, Appendix B, `main.tex:532-539`), unconditionally
under standard Lean axioms:

Given a closed chain `C` of `m` `CurveSubarc`s drawn from a family of `PlanarCurve`s that pairwise
intersect at most `s` times (`PairwiseInterBound s 𝒪 curve`), `exists_unwindCurveCycle` decomposes
`C` into a list `Ps` of simple closed Jordan curve cycles (`IsSimpleCurveCycle`) preserving
`curveCycleWind` off `curveCycleTrace curve C`, inheriting traces and host-curve indices from `C`,
and satisfying the total edge bound `(Ps.map List.length).sum ≤ curveUnwindBound s m`
(`0` for `m ≤ 1`, `2 * (s + 1)` for `m = 2`, and `4 * (s + 1) * (3 * m - 6)` for `m ≥ 3`).

## Main definitions

- `curveCycleTrace`, `curveCycleWind`: trace and integer winding sum of a `CurveSubarc` cycle.
- `IsClosedCurveCycle`, `IsSimpleCurveCycle`: closed and simple Jordan curve cycles.
- `curveUnwindBound`: explicit total edge bound after unwinding.

## Main results

- `IsSimpleCurveCycle.abs_curveCycleWind_le_one`: every simple closed curve cycle has
  `|curveCycleWind| ≤ 1` off its trace.
- `IsClosedCurveCycle.isEnclosed_of_curveCycleWind_ne_zero`: nonzero winding around `z` implies
  `IsEnclosed (curveCycleTrace curve P) z`.
- `unwind_digon`: Appendix B unwinding for `2`-edge cycles (`main.tex:532-539`).
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Metric Set Topology
open TauCeti TauCeti.Contour

/-! ### Closed and simple curve cycles, trace, and winding -/

section CurveCycleDefs

/-- The planar trace `⋃ e ∈ C, (e.toPlanarCurve curve).toSet` of a list of `CurveSubarc`s. -/
def curveCycleTrace {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) : Set ℂ :=
  ⋃ e ∈ C, (e.toPlanarCurve curve).toSet

theorem mem_curveCycleTrace_iff {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} {z : ℂ} :
    z ∈ curveCycleTrace curve C ↔ ∃ e ∈ C, z ∈ (e.toPlanarCurve curve).toSet := by
  simp [curveCycleTrace]

/-- Total `arcIntWind` sum of a list of `CurveSubarc`s around `z`. -/
noncomputable def curveCycleWind {ι : Type*} (curve : ι → PlanarCurve)
    (C : List (CurveSubarc ι)) (z : ℂ) : ℤ :=
  (C.map fun e ↦ arcIntWind (e.toPlanarCurve curve).gamma 0 1 z).sum

theorem curveCycleWind_nil {ι : Type*} (curve : ι → PlanarCurve) (z : ℂ) :
    curveCycleWind curve [] z = 0 := by rfl

theorem curveCycleWind_cons {ι : Type*} (curve : ι → PlanarCurve) (e : CurveSubarc ι)
    (rest : List (CurveSubarc ι)) (z : ℂ) :
    curveCycleWind curve (e :: rest) z =
      arcIntWind (e.toPlanarCurve curve).gamma 0 1 z + curveCycleWind curve rest z := by rfl

/-- A nonempty list of `CurveSubarc`s forms a **closed curve cycle** if consecutive arcs meet
endpoint-to-startpoint and the last arc's endpoint equals the first arc's startpoint. -/
def IsClosedCurveCycle {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) : Prop :=
  C ≠ [] ∧
  IsCurveChain (C.map (·.toPlanarCurve curve)) ∧
  ∀ h0 : 0 < C.length, (C[C.length - 1]'(by omega)).dst curve = (C[0]'h0).src curve

theorem isClosedCurveCycle_iff {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) :
    IsClosedCurveCycle curve C ↔
      C ≠ [] ∧
      IsCurveChain (C.map (·.toPlanarCurve curve)) ∧
      ∀ h0 : 0 < C.length, (C[C.length - 1]'(by omega)).dst curve = (C[0]'h0).src curve :=
  Iff.rfl

theorem IsClosedCurveCycle.ne_nil {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) : C ≠ [] :=
  hcl.1

theorem IsClosedCurveCycle.close {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) (h0 : 0 < C.length) :
    (C[C.length - 1]'(by omega)).dst curve = (C[0]'h0).src curve :=
  hcl.2.2 h0

/-- A closed curve cycle is **simple** if all start vertices are distinct and distinct arcs have
disjoint open interior from every other arc's closed trace. -/
def IsSimpleCurveCycle {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) : Prop :=
  IsClosedCurveCycle curve C ∧
  (C.map fun e ↦ e.src curve).Nodup ∧
  ∀ i (hi : i < C.length), ∀ j (hj : j < C.length), i ≠ j →
    Disjoint ((C[i]'hi).toPlanarCurve curve).openInterior ((C[j]'hj).toPlanarCurve curve).toSet

theorem isSimpleCurveCycle_iff {ι : Type*} (curve : ι → PlanarCurve) (C : List (CurveSubarc ι)) :
    IsSimpleCurveCycle curve C ↔
      IsClosedCurveCycle curve C ∧
      (C.map fun e ↦ e.src curve).Nodup ∧
      ∀ i (hi : i < C.length), ∀ j (hj : j < C.length), i ≠ j →
        Disjoint ((C[i]'hi).toPlanarCurve curve).openInterior
          ((C[j]'hj).toPlanarCurve curve).toSet :=
  Iff.rfl

theorem IsSimpleCurveCycle.isClosed {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hs : IsSimpleCurveCycle curve C) :
    IsClosedCurveCycle curve C :=
  hs.1

/-- Explicit Appendix B total-edge bound for unwinding a curve cycle of length `m` on an
`s`-intersecting curve family (`main.tex:536-539`). -/
def curveUnwindBound (s m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else if m = 2 then 2 * (s + 1) else 4 * (s + 1) * (3 * m - 6)

theorem curveUnwindBound_two (s : ℕ) : curveUnwindBound s 2 = 2 * (s + 1) := by rfl

theorem curveUnwindBound_of_three_le (s : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    curveUnwindBound s m = 4 * (s + 1) * (3 * m - 6) := by
  unfold curveUnwindBound
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem curveUnwindBound_le_mul (s m : ℕ) : curveUnwindBound s m ≤ 12 * (s + 1) * m := by
  unfold curveUnwindBound
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · subst h2; nlinarith
  · have : 3 * m - 6 ≤ 3 * m := Nat.sub_le _ _
    nlinarith

theorem isClosedCurveCycle_link {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) (i : ℕ) (hi : i < C.length) :
    (C[i]'hi).dst curve = (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))).src curve := by
  by_cases h1 : i + 1 < C.length
  · simp only [Nat.mod_eq_of_lt h1]
    have h := (isCurveChain_iff _).mp hcl.2.1 i (by simpa using h1)
    simpa [List.getElem_map, CurveSubarc.gamma_zero_eq_src, CurveSubarc.gamma_one_eq_dst] using h
  · have hlast : i = C.length - 1 := by omega
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    simp only [hlast, hmod]
    exact hcl.2.2 (by omega)

/-- A closed curve cycle cannot have length `1`. -/
theorem IsClosedCurveCycle.two_le_length {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) : 2 ≤ C.length := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hcl.1
  by_contra hlt
  have h1 : C.length = 1 := by omega
  have h := hcl.2.2 hpos
  simp only [h1, Nat.sub_self, ← CurveSubarc.gamma_one_eq_dst,
    ← CurveSubarc.gamma_zero_eq_src] at h
  exact (C[0]'hpos).toPlanarCurve curve |>.start_ne_end h.symm

private theorem concatCurve_closed_of_isClosedCurveCycle {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) :
    concatCurve (C.map (·.toPlanarCurve curve)) 0 =
      concatCurve (C.map (·.toPlanarCurve curve)) ((C.map (·.toPlanarCurve curve)).length : ℝ) := by
  have hLne : C.map (·.toPlanarCurve curve) ≠ [] := mt List.map_eq_nil_iff.mp hcl.1
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hcl.1
  rw [concatCurve_zero hLne, concatCurve_length hcl.2.1 hLne]
  simp only [List.length_map, List.getElem_map, CurveSubarc.gamma_zero_eq_src,
    CurveSubarc.gamma_one_eq_dst]
  exact (hcl.2.2 hpos).symm

/-- For any closed curve cycle avoiding `z`, `curveCycleWind` equals the complex contour
`windingNumber` of `concatCurve (C.map (·.toPlanarCurve curve))`. -/
theorem curveCycleWind_cast_eq_windingNumber {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) {z : ℂ}
    (hz : z ∉ curveCycleTrace curve C) :
    (curveCycleWind curve C z : ℂ) =
      windingNumber (concatCurve (C.map (·.toPlanarCurve curve))) 0 (C.length : ℝ) z := by
  set L := C.map (·.toPlanarCurve curve)
  have hLne : L ≠ [] := mt List.map_eq_nil_iff.mp hcl.1
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hcl.1
  have hclosed : concatCurve L 0 = concatCurve L (L.length : ℝ) :=
    concatCurve_closed_of_isClosedCurveCycle hcl
  have havoid : ∀ g ∈ L, z ∉ g.toSet := by
    intro g hg hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact hz (mem_curveCycleTrace_iff.mpr ⟨e, he, hm⟩)
  have hz_cat : z ∉ concatCurve L '' uIcc 0 (L.length : ℝ) := by
    rw [image_concatCurve hcl.2.1 hLne]
    rintro ⟨_, ⟨g, rfl⟩, _, ⟨hg, rfl⟩, hzg⟩
    exact havoid g hg hzg
  obtain ⟨k, hk⟩ := (ac_concatCurve hcl.2.1).exists_int_windingNumber hclosed hz_cat
  have hre_eq : (curveCycleWind curve C z : ℝ) =
      (windingNumber (concatCurve L) 0 (L.length : ℝ) z).re := by
    rw [windingNumber_concatCurve hcl.2.1 havoid, List.map_map]
    have hre_sum : ∀ xs : List ℂ, xs.sum.re = (xs.map Complex.re).sum := fun xs ↦ by
      induction xs with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hre_sum, List.map_map]
    unfold curveCycleWind
    have hcast_sum : ∀ xs : List ℤ, (xs.sum : ℝ) = (xs.map (Int.cast (R := ℝ))).sum := fun xs ↦ by
      induction xs with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hcast_sum, List.map_map]
    have hterm : ∀ i : Fin C.length,
        (arcIntWind ((C[i.1]'i.2).toPlanarCurve curve).gamma 0 1 z : ℝ) =
          (windingNumber ((C[i.1]'i.2).toPlanarCurve curve).gamma 0 1 z).re -
          (Complex.arg ((C[i.1]'i.2).dst curve - z) -
           Complex.arg ((C[i.1]'i.2).src curve - z)) / (2 * Real.pi) := fun i ↦ by
      have hzi : z ∉ ((C[i.1]'i.2).toPlanarCurve curve).gamma '' uIcc 0 1 := by
        rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]
        exact fun h ↦ hz (mem_curveCycleTrace_iff.mpr ⟨_, List.getElem_mem i.2, h⟩)
      simpa only [CurveSubarc.gamma_zero_eq_src, CurveSubarc.gamma_one_eq_dst] using
        arcIntWind_cast_eq ((C[i.1]'i.2).toPlanarCurve curve).ac hzi
    have hL1 : (C.map (Int.cast ∘ fun e ↦ arcIntWind (e.toPlanarCurve curve).gamma 0 1 z)).sum =
        ∑ i : Fin C.length, (arcIntWind ((C[i.1]'i.2).toPlanarCurve curve).gamma 0 1 z : ℝ) := by
      rw [← List.sum_ofFn]; congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    have hL2 : (C.map (Complex.re ∘ (fun c ↦ windingNumber c.gamma 0 1 z) ∘
        fun x ↦ x.toPlanarCurve curve)).sum =
        ∑ i : Fin C.length, (windingNumber ((C[i.1]'i.2).toPlanarCurve curve).gamma 0 1 z).re := by
      rw [← List.sum_ofFn]; congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hL1, hL2]
    have hsum : ∑ i : Fin C.length,
          (arcIntWind ((C[i.1]'i.2).toPlanarCurve curve).gamma 0 1 z : ℝ) =
        ∑ i : Fin C.length,
          ((windingNumber ((C[i.1]'i.2).toPlanarCurve curve).gamma 0 1 z).re -
           (Complex.arg ((C[i.1]'i.2).dst curve - z) -
            Complex.arg ((C[i.1]'i.2).src curve - z)) / (2 * Real.pi)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum, Finset.sum_sub_distrib]
    suffices hteles : ∑ i : Fin C.length,
        (Complex.arg ((C[i.1]'i.2).dst curve - z) -
         Complex.arg ((C[i.1]'i.2).src curve - z)) / (2 * Real.pi) = 0 by
      rw [hteles, sub_zero]
    have hsplit : ∑ i : Fin C.length,
        (Complex.arg ((C[i.1]'i.2).dst curve - z) -
         Complex.arg ((C[i.1]'i.2).src curve - z)) / (2 * Real.pi) =
        (∑ i : Fin C.length, Complex.arg ((C[i.1]'i.2).dst curve - z) / (2 * Real.pi)) -
        (∑ i : Fin C.length, Complex.arg ((C[i.1]'i.2).src curve - z) / (2 * Real.pi)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ sub_div _ _ _
    rw [hsplit]
    let σ : Fin C.length ≃ Fin C.length :=
      { toFun := fun i ↦ ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩
        invFun := fun i ↦ ⟨(i.1 + C.length - 1) % C.length, Nat.mod_lt _ hpos⟩
        left_inv := fun i ↦ Fin.ext (by
          dsimp only
          by_cases h1 : i.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt h1, show i.1 + 1 + C.length - 1 = i.1 + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have : i.1 + 1 = C.length := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
        right_inv := fun i ↦ Fin.ext (by
          dsimp only
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length),
              show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
          · rw [show i.1 + C.length - 1 = (i.1 - 1) + C.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.1 - 1 < C.length),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]) }
    have hshift : ∑ i : Fin C.length, Complex.arg ((C[i.1]'i.2).dst curve - z) / (2 * Real.pi) =
        ∑ i : Fin C.length, Complex.arg ((C[i.1]'i.2).src curve - z) / (2 * Real.pi) := by
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      change Complex.arg ((C[i.1]'i.2).dst curve - z) / (2 * Real.pi) =
        Complex.arg ((C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos)).src curve - z) / (2 * Real.pi)
      rw [isClosedCurveCycle_link hcl i.1 i.2]
    rw [hshift, sub_self]
  have hLlen : (L.length : ℝ) = (C.length : ℝ) := by simp [L]
  rw [hk, Complex.intCast_re] at hre_eq
  have hint : curveCycleWind curve C z = k := by exact_mod_cast hre_eq
  rw [hint, ← hLlen, hk]

/-- Every simple closed curve cycle has `|curveCycleWind| ≤ 1` off its trace. -/
theorem IsSimpleCurveCycle.abs_curveCycleWind_le_one {ι : Type*} {curve : ι → PlanarCurve}
    {P : List (CurveSubarc ι)} (hsimp : IsSimpleCurveCycle curve P) {z : ℂ}
    (hz : z ∉ curveCycleTrace curve P) :
    |curveCycleWind curve P z| ≤ 1 := by
  set L := P.map (·.toPlanarCurve curve)
  have hcl := hsimp.1
  have hLne : L ≠ [] := mt List.map_eq_nil_iff.mp hcl.1
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hcl.1
  have hLpos : (0 : ℝ) < (L.length : ℝ) := by simp [L, hpos]
  have hclosed : concatCurve L 0 = concatCurve L (L.length : ℝ) :=
    concatCurve_closed_of_isClosedCurveCycle hcl
  have hnd : (L.map fun c ↦ c.gamma 0).Nodup := by
    simpa [L, List.map_map, Function.comp_def, CurveSubarc.gamma_zero_eq_src] using hsimp.2.1
  have hdisj : ∀ i (hi : i < L.length), ∀ j (hj : j < L.length), i ≠ j →
      Disjoint (L[i]'hi).openInterior (L[j]'hj).toSet := by
    intro i hi j hj hij
    simp only [L, List.getElem_map]
    exact hsimp.2.2 i (by simpa [L] using hi) j (by simpa [L] using hj) hij
  have hinj : Set.InjOn (concatCurve L) (Set.Ico 0 (L.length : ℝ)) :=
    injOn_concatCurve hcl.2.1 hnd hdisj
  have himg : concatCurve L '' uIcc 0 (L.length : ℝ) = curveCycleTrace curve P := by
    rw [image_concatCurve hcl.2.1 hLne]
    ext w
    simp only [Set.mem_iUnion, List.mem_map, mem_curveCycleTrace_iff]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hw⟩ ↦ ⟨e, he, hw⟩, fun ⟨e, he, hw⟩ ↦ ⟨_, ⟨e, he, rfl⟩, hw⟩⟩
  have hcast := curveCycleWind_cast_eq_windingNumber hcl hz
  have hLlen : (L.length : ℝ) = (P.length : ℝ) := by simp [L]
  rw [← hLlen] at hcast
  by_cases hmem : z ∈ filledHull (concatCurve L '' uIcc 0 (L.length : ℝ))
  · have hjs := (ac_concatCurve hcl.2.1).jordanSign_eq_one_or_neg_one hLpos hclosed hinj
    have hz_sdiff : z ∈ filledHull (concatCurve L '' uIcc 0 (L.length : ℝ)) \
        (concatCurve L '' uIcc 0 (L.length : ℝ)) := ⟨hmem, by rwa [himg]⟩
    rcases hjs with h1 | hn1
    · have hw := (jordanSign_eq_one_iff.mp h1).2 z hz_sdiff
      rw [hw] at hcast
      have : curveCycleWind curve P z = 1 := by exact_mod_cast hcast
      rw [this]; norm_num
    · have hw := (jordanSign_eq_neg_one_iff.mp hn1).2 z hz_sdiff
      rw [hw] at hcast
      have : curveCycleWind curve P z = -1 := by exact_mod_cast hcast
      rw [this]; norm_num
  · have hw := (ac_concatCurve hcl.2.1).windingNumber_eq_zero_of_notMem_filledHull hclosed hmem
    rw [hw] at hcast
    have : curveCycleWind curve P z = 0 := by exact_mod_cast hcast
    rw [this]; norm_num

/-- Nonzero winding of a closed curve cycle around `z ∉ trace` implies `IsEnclosed`. -/
theorem IsClosedCurveCycle.isEnclosed_of_curveCycleWind_ne_zero {ι : Type*}
    {curve : ι → PlanarCurve} {P : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve P)
    {z : ℂ} (hz : z ∉ curveCycleTrace curve P) (hwind : curveCycleWind curve P z ≠ 0) :
    IsEnclosed (curveCycleTrace curve P) z := by
  set L := P.map (·.toPlanarCurve curve)
  have hLne : L ≠ [] := mt List.map_eq_nil_iff.mp hcl.1
  have hclosed : concatCurve L 0 = concatCurve L (L.length : ℝ) :=
    concatCurve_closed_of_isClosedCurveCycle hcl
  have himg : concatCurve L '' uIcc 0 (L.length : ℝ) = curveCycleTrace curve P := by
    rw [image_concatCurve hcl.2.1 hLne]
    ext w
    simp only [Set.mem_iUnion, List.mem_map, mem_curveCycleTrace_iff]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hw⟩ ↦ ⟨e, he, hw⟩, fun ⟨e, he, hw⟩ ↦ ⟨_, ⟨e, he, rfl⟩, hw⟩⟩
  rw [isEnclosed_iff_mem_filledHull]
  refine ⟨?_, hz⟩
  by_contra hnot
  have hnot' : z ∉ filledHull (concatCurve L '' uIcc 0 (L.length : ℝ)) := by rwa [himg]
  have hw := (ac_concatCurve hcl.2.1).windingNumber_eq_zero_of_notMem_filledHull hclosed hnot'
  have hcast := curveCycleWind_cast_eq_windingNumber hcl hz
  have hLlen : (L.length : ℝ) = (P.length : ℝ) := by simp [L]
  rw [← hLlen, hw] at hcast
  exact hwind (by exact_mod_cast hcast)

end CurveCycleDefs

/-! ### Subarc splitting, same-host merging, and cyclic rotation helpers -/

section SubarcOps

/-- Host parameter corresponding to a local parameter `s ∈ [0, 1]` of a `CurveSubarc`. -/
def hostParam {ι : Type*} (e : CurveSubarc ι) (s : ℝ) : ℝ :=
  if e.dir then AffineMap.lineMap e.a e.b s else AffineMap.lineMap e.a e.b (1 - s)

theorem toPlanarCurve_gamma_eq_hostParam {ι : Type*} (curve : ι → PlanarCurve)
    (e : CurveSubarc ι) (s : ℝ) :
    (e.toPlanarCurve curve).gamma s = (curve e.idx).gamma (hostParam e s) := by
  rw [CurveSubarc.toPlanarCurve_eq]
  cases hdir : e.dir <;> simp [hostParam, hdir]

theorem hostParam_mem_Icc {ι : Type*} (e : CurveSubarc ι) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : hostParam e s ∈ Set.Icc e.a e.b := by
  dsimp only [hostParam]
  have hlm : ∀ u ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap e.a e.b u ∈ Set.Icc e.a e.b := by
    intro u hu
    rw [AffineMap.lineMap_apply_module]; simp only [smul_eq_mul]
    exact ⟨by nlinarith [hu.1, hu.2, e.hab], by nlinarith [hu.1, hu.2, e.hab]⟩
  cases e.dir
  · exact hlm (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact hlm s hs

theorem hostParam_mem_Ioo {ι : Type*} (e : CurveSubarc ι) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : hostParam e s ∈ Set.Ioo e.a e.b := by
  dsimp only [hostParam]
  have hlm : ∀ u ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap e.a e.b u ∈ Set.Ioo e.a e.b := by
    intro u hu
    rw [AffineMap.lineMap_apply_module]; simp only [smul_eq_mul]
    exact ⟨by nlinarith [hu.1, hu.2, e.hab], by nlinarith [hu.1, hu.2, e.hab]⟩
  cases e.dir
  · exact hlm (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact hlm s hs

theorem toPlanarCurve_toSet_eq_Icc {ι : Type*} (curve : ι → PlanarCurve)
    (e : CurveSubarc ι) :
    (e.toPlanarCurve curve).toSet = (curve e.idx).gamma '' Set.Icc e.a e.b := by
  rw [CurveSubarc.toPlanarCurve_eq]
  cases e.dir <;> simp [PlanarCurve.subarc_toSet]

theorem toPlanarCurve_openInterior_eq_Ioo {ι : Type*} (curve : ι → PlanarCurve)
    (e : CurveSubarc ι) :
    (e.toPlanarCurve curve).openInterior = (curve e.idx).gamma '' Set.Ioo e.a e.b := by
  rw [CurveSubarc.toPlanarCurve_eq]
  cases e.dir <;> simp [PlanarCurve.subarc_openInterior]

theorem arcIntWind_curveSubarc {ι : Type*} (curve : ι → PlanarCurve) (e : CurveSubarc ι)
    {z : ℂ} (hz : z ∉ (e.toPlanarCurve curve).toSet) :
    arcIntWind (e.toPlanarCurve curve).gamma 0 1 z =
      arcIntWind (curve e.idx).gamma (hostParam e 0) (hostParam e 1) z := by
  have hz' : z ∉ (curve e.idx).gamma '' Set.Icc e.a e.b := by
    rwa [← toPlanarCurve_toSet_eq_Icc curve e]
  have hsub_u : uIcc e.a e.b ⊆ uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le e.hab.le, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc e.ha e.hb
  rw [CurveSubarc.toPlanarCurve_eq]
  cases hdir : e.dir
  · simp only [Bool.false_eq_true, ↓reduceIte, hostParam, hdir, sub_zero, sub_self,
      AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
    have hz_sub : z ∉ ((curve e.idx).subarc e.ha e.hab e.hb).toSet := by
      rwa [PlanarCurve.subarc_toSet]
    rw [arcIntWind_reverse _ hz_sub, arcIntWind_subarc _ e.ha e.hab e.hb hz',
      arcIntWind_symm ((curve e.idx).ac.mono hsub_u) (by rwa [Set.uIcc_of_le e.hab.le])]
  · simp only [↓reduceIte, hostParam, hdir, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one]
    exact arcIntWind_subarc _ e.ha e.hab e.hb hz'

/-- Construct a `CurveSubarc` on host `i` running from parameter `t₁` to `t₂` (`t₁ ≠ t₂`). -/
noncomputable def mkSubarc {ι : Type*} (i : ι) {t₁ t₂ : ℝ} (h1 : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (h2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) : CurveSubarc ι where
  idx := i
  dir := decide (t₁ < t₂)
  a := min t₁ t₂
  b := max t₁ t₂
  ha := le_min h1.1 h2.1
  hab := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  hb := max_le h1.2 h2.2

theorem mkSubarc_src {ι : Type*} (curve : ι → PlanarCurve) (i : ι) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) :
    (mkSubarc i h1 h2 hne).src curve = (curve i).gamma t₁ := by
  rw [CurveSubarc.src_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [mkSubarc, h, min_eq_left h.le]
  · simp [mkSubarc, not_lt.mpr h.le, max_eq_left h.le]

theorem mkSubarc_dst {ι : Type*} (curve : ι → PlanarCurve) (i : ι) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) :
    (mkSubarc i h1 h2 hne).dst curve = (curve i).gamma t₂ := by
  rw [CurveSubarc.dst_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [mkSubarc, h, max_eq_right h.le]
  · simp [mkSubarc, not_lt.mpr h.le, min_eq_right h.le]

theorem mkSubarc_hostParam_zero {ι : Type*} (i : ι) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) :
    hostParam (mkSubarc i h1 h2 hne) 0 = t₁ := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [hostParam, mkSubarc, h, min_eq_left h.le]
  · simp [hostParam, mkSubarc, not_lt.mpr h.le, max_eq_left h.le]

theorem mkSubarc_hostParam_one {ι : Type*} (i : ι) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) :
    hostParam (mkSubarc i h1 h2 hne) 1 = t₂ := by
  rcases lt_or_gt_of_ne hne with h | h
  · simp [hostParam, mkSubarc, h, max_eq_right h.le]
  · simp [hostParam, mkSubarc, not_lt.mpr h.le, min_eq_right h.le]

theorem mkSubarc_toSet {ι : Type*} (curve : ι → PlanarCurve) (i : ι) {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : t₂ ∈ Set.Icc (0 : ℝ) 1) (hne : t₁ ≠ t₂) :
    ((mkSubarc i h1 h2 hne).toPlanarCurve curve).toSet = (curve i).gamma '' uIcc t₁ t₂ := by
  rw [toPlanarCurve_toSet_eq_Icc]; rfl

/-- Split a `CurveSubarc` `e` at an interior host parameter `t₀ ∈ (e.a, e.b)` into two subarcs
`eL, eR` with `eL.src = e.src`, `eL.dst = eR.src = (curve e.idx).gamma t₀`, `eR.dst = e.dst`. -/
theorem split_curveSubarc {ι : Type*} (curve : ι → PlanarCurve) (e : CurveSubarc ι)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo e.a e.b) :
    ∃ eL eR : CurveSubarc ι,
      eL.idx = e.idx ∧ eR.idx = e.idx ∧
      eL.src curve = e.src curve ∧
      eL.dst curve = (curve e.idx).gamma t₀ ∧
      eR.src curve = (curve e.idx).gamma t₀ ∧
      eR.dst curve = e.dst curve ∧
      (eL.toPlanarCurve curve).toSet ⊆ (e.toPlanarCurve curve).toSet ∧
      (eR.toPlanarCurve curve).toSet ⊆ (e.toPlanarCurve curve).toSet ∧
      (eL.toPlanarCurve curve).toSet ∩ (eR.toPlanarCurve curve).toSet =
        {(curve e.idx).gamma t₀} ∧
      ∀ z : ℂ, z ∉ (e.toPlanarCurve curve).toSet →
        arcIntWind (e.toPlanarCurve curve).gamma 0 1 z =
          arcIntWind (eL.toPlanarCurve curve).gamma 0 1 z +
          arcIntWind (eR.toPlanarCurve curve).gamma 0 1 z := by
  have ht0_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨e.ha.trans ht₀.1.le, ht₀.2.le.trans e.hb⟩
  have h0_icc : hostParam e 0 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hostParam_mem_Icc e ⟨le_rfl, zero_le_one⟩
    exact ⟨e.ha.trans h.1, h.2.trans e.hb⟩
  have h1_icc : hostParam e 1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hostParam_mem_Icc e ⟨zero_le_one, le_rfl⟩
    exact ⟨e.ha.trans h.1, h.2.trans e.hb⟩
  have hne0 : hostParam e 0 ≠ t₀ := by
    cases hdir : e.dir <;> simp [hostParam, hdir] <;> linarith [ht₀.1, ht₀.2]
  have hne1 : t₀ ≠ hostParam e 1 := by
    cases hdir : e.dir <;> simp [hostParam, hdir] <;> linarith [ht₀.1, ht₀.2]
  let eL := mkSubarc e.idx h0_icc ht0_icc hne0
  let eR := mkSubarc e.idx ht0_icc h1_icc hne1
  have huL : uIcc (hostParam e 0) t₀ ⊆ Set.Icc e.a e.b := by
    cases hdir : e.dir
    · simp only [hostParam, hdir, Bool.false_eq_true, ↓reduceIte, sub_zero,
        AffineMap.lineMap_apply_one]
      rw [Set.uIcc_of_ge ht₀.2.le]; exact Set.Icc_subset_Icc ht₀.1.le le_rfl
    · simp only [hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_zero]
      rw [Set.uIcc_of_le ht₀.1.le]; exact Set.Icc_subset_Icc le_rfl ht₀.2.le
  have huR : uIcc t₀ (hostParam e 1) ⊆ Set.Icc e.a e.b := by
    cases hdir : e.dir
    · simp only [hostParam, hdir, Bool.false_eq_true, ↓reduceIte, sub_self,
        AffineMap.lineMap_apply_zero]
      rw [Set.uIcc_of_ge ht₀.1.le]; exact Set.Icc_subset_Icc le_rfl ht₀.2.le
    · simp only [hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_one]
      rw [Set.uIcc_of_le ht₀.2.le]; exact Set.Icc_subset_Icc ht₀.1.le le_rfl
  have hL_sub : (eL.toPlanarCurve curve).toSet ⊆ (e.toPlanarCurve curve).toSet := by
    rw [mkSubarc_toSet, toPlanarCurve_toSet_eq_Icc]; exact Set.image_mono huL
  have hR_sub : (eR.toPlanarCurve curve).toSet ⊆ (e.toPlanarCurve curve).toSet := by
    rw [mkSubarc_toSet, toPlanarCurve_toSet_eq_Icc]; exact Set.image_mono huR
  refine ⟨eL, eR, rfl, rfl, ?_, mkSubarc_dst curve e.idx h0_icc ht0_icc hne0,
    mkSubarc_src curve e.idx ht0_icc h1_icc hne1, ?_, hL_sub, hR_sub, ?_, ?_⟩
  · rw [mkSubarc_src, ← toPlanarCurve_gamma_eq_hostParam, CurveSubarc.gamma_zero_eq_src]
  · rw [mkSubarc_dst, ← toPlanarCurve_gamma_eq_hostParam, CurveSubarc.gamma_one_eq_dst]
  · rw [mkSubarc_toSet, mkSubarc_toSet]
    ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, heq⟩⟩
      have h1_i : s₁ ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Icc_subset_Icc e.ha e.hb (huL hs₁)
      have h2_i : s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Icc_subset_Icc e.ha e.hb (huR hs₂)
      have hseq : s₁ = s₂ := (curve e.idx).inj h1_i h2_i heq.symm
      subst hseq
      have ht_eq : s₁ = t₀ := by
        cases hdir : e.dir
        · simp only [hostParam, hdir, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self,
            AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hs₁ hs₂
          rw [Set.uIcc_of_ge ht₀.2.le] at hs₁; rw [Set.uIcc_of_ge ht₀.1.le] at hs₂
          linarith [hs₁.1, hs₂.2]
        · simp only [hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_zero,
            AffineMap.lineMap_apply_one] at hs₁ hs₂
          rw [Set.uIcc_of_le ht₀.1.le] at hs₁; rw [Set.uIcc_of_le ht₀.2.le] at hs₂
          linarith [hs₁.2, hs₂.1]
      rw [ht_eq]
    · rintro rfl
      exact ⟨⟨t₀, right_mem_uIcc, rfl⟩, ⟨t₀, left_mem_uIcc, rfl⟩⟩
  · intro z hz
    rw [arcIntWind_curveSubarc curve e hz,
      arcIntWind_curveSubarc curve eL (fun h ↦ hz (hL_sub h)),
      arcIntWind_curveSubarc curve eR (fun h ↦ hz (hR_sub h)),
      mkSubarc_hostParam_zero, mkSubarc_hostParam_one,
      mkSubarc_hostParam_zero, mkSubarc_hostParam_one]
    have hsub1 : uIcc (hostParam e 0) t₀ ⊆ uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]; exact huL.trans (Set.Icc_subset_Icc e.ha e.hb)
    have hsub2 : uIcc t₀ (hostParam e 1) ⊆ uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]; exact huR.trans (Set.Icc_subset_Icc e.ha e.hb)
    have hz1 : z ∉ (curve e.idx).gamma '' uIcc (hostParam e 0) t₀ := fun h ↦
      hz (by rw [toPlanarCurve_toSet_eq_Icc]; exact Set.image_mono huL h)
    have hz2 : z ∉ (curve e.idx).gamma '' uIcc t₀ (hostParam e 1) := fun h ↦
      hz (by rw [toPlanarCurve_toSet_eq_Icc]; exact Set.image_mono huR h)
    exact arcIntWind_concat ((curve e.idx).ac.mono hsub1) ((curve e.idx).ac.mono hsub2) hz1 hz2

/-- Cyclic rotation preserves `IsClosedCurveCycle`, trace, and winding sum. -/
theorem isClosedCurveCycle_rotate {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C) (k : ℕ) :
    IsClosedCurveCycle curve (C.rotate k) ∧
    curveCycleTrace curve (C.rotate k) = curveCycleTrace curve C ∧
    (∀ z, curveCycleWind curve (C.rotate k) z = curveCycleWind curve C z) ∧
    (∀ e ∈ C.rotate k, e ∈ C) := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hcl.1
  have hrot_len : (C.rotate k).length = C.length := List.length_rotate C k
  have hrot_get : ∀ i (hi : i < (C.rotate k).length),
      (C.rotate k)[i]'hi = C[(i + k) % C.length]'(Nat.mod_lt _ hpos) := fun i hi ↦ by
    rw [List.getElem_rotate]
  have hrot_ne : C.rotate k ≠ [] := by
    intro h
    have h0 := congrArg List.length h
    simp only [List.length_nil, hrot_len] at h0
    omega
  refine ⟨⟨hrot_ne, ?_, ?_⟩, ?_, ?_, fun e he ↦ (List.mem_rotate).mp he⟩
  · rw [isCurveChain_iff]
    intro i hi
    have hi' : i + 1 < (C.rotate k).length := by simpa using hi
    simp only [List.getElem_map, CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
    rw [hrot_get i (by omega), hrot_get (i + 1) hi']
    have hlink := isClosedCurveCycle_link hcl ((i + k) % C.length) (Nat.mod_lt _ hpos)
    have hmod : ((i + k) % C.length + 1) % C.length = (i + 1 + k) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    simp only [hmod] at hlink
    exact hlink
  · intro h0
    rw [hrot_get ((C.rotate k).length - 1) (by omega), hrot_get 0 h0]
    have hlink := isClosedCurveCycle_link hcl
      (((C.rotate k).length - 1 + k) % C.length) (Nat.mod_lt _ hpos)
    have hmod : (((C.rotate k).length - 1 + k) % C.length + 1) % C.length =
        (0 + k) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hrot_len,
        show C.length - 1 + k + 1 = k + C.length by omega, Nat.add_mod_right, zero_add]
    simp only [hmod] at hlink
    exact hlink
  · ext z; simp only [mem_curveCycleTrace_iff, List.mem_rotate]
  · intro z
    unfold curveCycleWind
    exact (List.Perm.map _ (List.rotate_perm C k)).sum_eq

/-- Merge or cancel two consecutive same-host `CurveSubarc`s `e₁, e₂` (`e₁.idx = e₂.idx`,
`e₁.dst = e₂.src`). -/
theorem merge_same_host {ι : Type*} (curve : ι → PlanarCurve)
    {e₁ e₂ : CurveSubarc ι} (hidx : e₁.idx = e₂.idx)
    (hlink : e₁.dst curve = e₂.src curve) :
    (e₁.src curve = e₂.dst curve ∧
      ∀ z : ℂ, z ∉ (e₁.toPlanarCurve curve).toSet → z ∉ (e₂.toPlanarCurve curve).toSet →
        arcIntWind (e₁.toPlanarCurve curve).gamma 0 1 z +
        arcIntWind (e₂.toPlanarCurve curve).gamma 0 1 z = 0) ∨
    (∃ eM : CurveSubarc ι,
      eM.idx = e₁.idx ∧
      eM.src curve = e₁.src curve ∧
      eM.dst curve = e₂.dst curve ∧
      (eM.toPlanarCurve curve).toSet ⊆
        (e₁.toPlanarCurve curve).toSet ∪ (e₂.toPlanarCurve curve).toSet ∧
      ∀ z : ℂ, z ∉ (e₁.toPlanarCurve curve).toSet → z ∉ (e₂.toPlanarCurve curve).toSet →
        arcIntWind (e₁.toPlanarCurve curve).gamma 0 1 z +
        arcIntWind (e₂.toPlanarCurve curve).gamma 0 1 z =
          arcIntWind (eM.toPlanarCurve curve).gamma 0 1 z) := by
  set t1 := hostParam e₁ 0
  set tm1 := hostParam e₁ 1
  set tm2 := hostParam e₂ 0
  set t2 := hostParam e₂ 1
  have ht1 : t1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hostParam_mem_Icc e₁ ⟨le_rfl, zero_le_one⟩; exact ⟨e₁.ha.trans h.1, h.2.trans e₁.hb⟩
  have htm1 : tm1 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hostParam_mem_Icc e₁ ⟨zero_le_one, le_rfl⟩; exact ⟨e₁.ha.trans h.1, h.2.trans e₁.hb⟩
  have htm2 : tm2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hostParam_mem_Icc e₂ ⟨le_rfl, zero_le_one⟩; exact ⟨e₂.ha.trans h.1, h.2.trans e₂.hb⟩
  have ht2 : t2 ∈ Set.Icc (0 : ℝ) 1 := by
    have h := hostParam_mem_Icc e₂ ⟨zero_le_one, le_rfl⟩; exact ⟨e₂.ha.trans h.1, h.2.trans e₂.hb⟩
  have htm_eq : tm1 = tm2 := by
    have h1 : (curve e₁.idx).gamma tm1 = (curve e₁.idx).gamma tm2 := by
      have ha : (curve e₁.idx).gamma tm1 = e₁.dst curve := by
        rw [← CurveSubarc.gamma_one_eq_dst]
        exact (toPlanarCurve_gamma_eq_hostParam curve e₁ 1).symm
      have hb : (curve e₁.idx).gamma tm2 = e₂.src curve := by
        rw [hidx, ← CurveSubarc.gamma_zero_eq_src]
        exact (toPlanarCurve_gamma_eq_hostParam curve e₂ 0).symm
      rw [ha, hb, hlink]
    exact (curve e₁.idx).inj htm1 htm2 h1
  have hu1_eq : uIcc t1 tm1 = Set.Icc e₁.a e₁.b := by
    cases hdir : e₁.dir
    · simp only [t1, tm1, hostParam, hdir, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self,
        AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, Set.uIcc_of_ge e₁.hab.le]
    · simp only [t1, tm1, hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one, Set.uIcc_of_le e₁.hab.le]
  have hu2_eq : uIcc tm2 t2 = Set.Icc e₂.a e₂.b := by
    cases hdir : e₂.dir
    · simp only [tm2, t2, hostParam, hdir, Bool.false_eq_true, ↓reduceIte, sub_zero, sub_self,
        AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero, Set.uIcc_of_ge e₂.hab.le]
    · simp only [tm2, t2, hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one, Set.uIcc_of_le e₂.hab.le]
  have hsub1 : uIcc t1 tm1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [hu1_eq, Set.uIcc_of_le (zero_le_one' ℝ)]; exact Set.Icc_subset_Icc e₁.ha e₁.hb
  have hsub2 : uIcc tm1 t2 ⊆ uIcc (0 : ℝ) 1 := by
    rw [htm_eq, hu2_eq, Set.uIcc_of_le (zero_le_one' ℝ)]; exact Set.Icc_subset_Icc e₂.ha e₂.hb
  by_cases h12 : t1 = t2
  · left
    refine ⟨?_, fun z hz1 hz2 ↦ ?_⟩
    · have ha : e₁.src curve = (curve e₁.idx).gamma t1 := by
        rw [← CurveSubarc.gamma_zero_eq_src]
        exact toPlanarCurve_gamma_eq_hostParam curve e₁ 0
      have hb : e₂.dst curve = (curve e₁.idx).gamma t2 := by
        rw [hidx, ← CurveSubarc.gamma_one_eq_dst]
        exact toPlanarCurve_gamma_eq_hostParam curve e₂ 1
      rw [ha, hb, h12]
    · rw [arcIntWind_curveSubarc curve e₁ hz1, arcIntWind_curveSubarc curve e₂ hz2, ← hidx]
      change arcIntWind (curve e₁.idx).gamma t1 tm1 z +
        arcIntWind (curve e₁.idx).gamma tm2 t2 z = 0
      rw [← htm_eq, ← h12]
      have hz1' : z ∉ (curve e₁.idx).gamma '' uIcc t1 tm1 := by
        rwa [hu1_eq, ← toPlanarCurve_toSet_eq_Icc curve e₁]
      rw [arcIntWind_symm ((curve e₁.idx).ac.mono hsub1) hz1', add_neg_cancel]
  · right
    let eM := mkSubarc e₁.idx ht1 ht2 h12
    have hM_sub : (eM.toPlanarCurve curve).toSet ⊆
        (e₁.toPlanarCurve curve).toSet ∪ (e₂.toPlanarCurve curve).toSet := by
      rw [mkSubarc_toSet, toPlanarCurve_toSet_eq_Icc, toPlanarCurve_toSet_eq_Icc, ← hidx,
        ← hu1_eq, ← hu2_eq, ← htm_eq, ← Set.image_union]
      exact Set.image_mono Set.uIcc_subset_uIcc_union_uIcc
    refine ⟨eM, rfl, ?_, ?_, hM_sub, fun z hz1 hz2 ↦ ?_⟩
    · rw [mkSubarc_src, ← toPlanarCurve_gamma_eq_hostParam, CurveSubarc.gamma_zero_eq_src]
    · rw [mkSubarc_dst, hidx, ← toPlanarCurve_gamma_eq_hostParam, CurveSubarc.gamma_one_eq_dst]
    · have hzM : z ∉ (eM.toPlanarCurve curve).toSet := fun h ↦
        (hM_sub h).elim hz1 hz2
      rw [arcIntWind_curveSubarc curve e₁ hz1, arcIntWind_curveSubarc curve e₂ hz2,
        arcIntWind_curveSubarc curve eM hzM, mkSubarc_hostParam_zero, mkSubarc_hostParam_one,
        ← hidx]
      change arcIntWind (curve e₁.idx).gamma t1 tm1 z +
        arcIntWind (curve e₁.idx).gamma tm2 t2 z = arcIntWind (curve e₁.idx).gamma t1 t2 z
      rw [← htm_eq]
      have hz1' : z ∉ (curve e₁.idx).gamma '' uIcc t1 tm1 := by
        rwa [hu1_eq, ← toPlanarCurve_toSet_eq_Icc curve e₁]
      have hz2' : z ∉ (curve e₁.idx).gamma '' uIcc tm1 t2 := by
        rw [htm_eq, hu2_eq, hidx, ← toPlanarCurve_toSet_eq_Icc curve e₂]; exact hz2
      exact (arcIntWind_concat ((curve e₁.idx).ac.mono hsub1) ((curve e₁.idx).ac.mono hsub2)
        hz1' hz2').symm

/-- Splitting a closed curve cycle `C` at indices `0 < k < C.length` when `C[0].src = C[k].src`
yields two strictly shorter closed cycles `C.take k` and `C.drop k`. -/
theorem split_at_repeated_vertex {ι : Type*} {curve : ι → PlanarCurve}
    {C : List (CurveSubarc ι)} (hcl : IsClosedCurveCycle curve C)
    {k : ℕ} (hk0 : 0 < k) (hkm : k < C.length)
    (heq : (C[0]'(by omega)).src curve = (C[k]'hkm).src curve) :
    IsClosedCurveCycle curve (C.take k) ∧
    IsClosedCurveCycle curve (C.drop k) ∧
    curveCycleTrace curve (C.take k) ⊆ curveCycleTrace curve C ∧
    curveCycleTrace curve (C.drop k) ⊆ curveCycleTrace curve C ∧
    (∀ z, curveCycleWind curve C z =
      curveCycleWind curve (C.take k) z + curveCycleWind curve (C.drop k) z) := by
  have ht_len : (C.take k).length = k := List.length_take_of_le hkm.le
  have hd_len : (C.drop k).length = C.length - k := List.length_drop
  refine ⟨⟨by intro h; have := congrArg List.length h; rw [ht_len] at this; simp at this; omega,
    ?_, ?_⟩,
    ⟨by intro h; have := congrArg List.length h; rw [hd_len] at this; simp at this; omega,
      ?_, ?_⟩,
    fun z hz ↦ by
      obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
      exact mem_curveCycleTrace_iff.mpr ⟨e, List.mem_of_mem_take he, hze⟩,
    fun z hz ↦ by
      obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
      exact mem_curveCycleTrace_iff.mpr ⟨e, List.mem_of_mem_drop he, hze⟩,
    fun z ↦ by
      unfold curveCycleWind
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]⟩
  · rw [isCurveChain_iff]
    intro i hi
    have hi' : i + 1 < k := by rw [List.length_map, ht_len] at hi; exact hi
    simp only [List.getElem_map, List.getElem_take, CurveSubarc.gamma_one_eq_dst,
      CurveSubarc.gamma_zero_eq_src]
    have h := isClosedCurveCycle_link hcl i (by omega)
    simp only [Nat.mod_eq_of_lt (show i + 1 < C.length by omega)] at h
    exact h
  · intro _
    simp only [List.getElem_take, ht_len]
    have h := isClosedCurveCycle_link hcl (k - 1) (by omega)
    simp only [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hkm] at h
    exact h.trans heq.symm
  · rw [isCurveChain_iff]
    intro i hi
    have hi' : i + 1 < C.length - k := by rw [List.length_map, hd_len] at hi; exact hi
    simp only [List.getElem_map, List.getElem_drop, CurveSubarc.gamma_one_eq_dst,
      CurveSubarc.gamma_zero_eq_src]
    have h := isClosedCurveCycle_link hcl (k + i) (by omega)
    simp only [show k + i + 1 = k + (i + 1) by omega] at h
    simp only [Nat.mod_eq_of_lt (show k + (i + 1) < C.length by omega)] at h
    exact h
  · intro _
    simp only [List.getElem_drop, hd_len, add_zero, show k + (C.length - k - 1) =
      C.length - 1 by omega]
    exact (hcl.2.2 (by omega)).trans heq

/-- Replacing `e₀` at the head of a closed cycle `e₀ :: rest` by its two split halves
`eL :: eR :: rest` preserves closedness, trace, host indices, and winding off `trace`. -/
theorem replace_head_with_split {ι : Type*} {curve : ι → PlanarCurve}
    {e₀ eL eR : CurveSubarc ι} {rest : List (CurveSubarc ι)}
    (hcl : IsClosedCurveCycle curve (e₀ :: rest))
    (hsL : eL.src curve = e₀.src curve) (hmid : eL.dst curve = eR.src curve)
    (hdR : eR.dst curve = e₀.dst curve)
    (hL_sub : (eL.toPlanarCurve curve).toSet ⊆ (e₀.toPlanarCurve curve).toSet)
    (hR_sub : (eR.toPlanarCurve curve).toSet ⊆ (e₀.toPlanarCurve curve).toSet)
    (hwind : ∀ z, z ∉ (e₀.toPlanarCurve curve).toSet →
      arcIntWind (e₀.toPlanarCurve curve).gamma 0 1 z =
        arcIntWind (eL.toPlanarCurve curve).gamma 0 1 z +
        arcIntWind (eR.toPlanarCurve curve).gamma 0 1 z) :
    IsClosedCurveCycle curve (eL :: eR :: rest) ∧
    curveCycleTrace curve (eL :: eR :: rest) ⊆ curveCycleTrace curve (e₀ :: rest) ∧
    (∀ z, z ∉ curveCycleTrace curve (e₀ :: rest) →
      curveCycleWind curve (e₀ :: rest) z = curveCycleWind curve (eL :: eR :: rest) z) := by
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, ?_, ?_⟩
  · rw [isCurveChain_iff]
    intro i hi
    cases i with
    | zero => simpa [CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src] using hmid
    | succ i' =>
      cases i' with
      | zero =>
        simp only [List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
          CurveSubarc.gamma_one_eq_dst]
        have h := (isCurveChain_iff _).mp hcl.2.1 0 (by simpa using hi)
        simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
          CurveSubarc.gamma_one_eq_dst] at h
        exact hdR.trans h
      | succ i'' =>
        have h := (isCurveChain_iff _).mp hcl.2.1 (i'' + 1) (by simpa using hi)
        simpa using h
  · intro _
    cases rest with
    | nil => exact absurd (hcl.two_le_length) (by simp)
    | cons r rs =>
      have h := hcl.2.2 (by simp)
      have hlen1 : (eL :: eR :: r :: rs).length - 1 = (r :: rs).length + 1 := by simp
      have hlen2 : (e₀ :: r :: rs).length - 1 = (r :: rs).length := by simp
      simp only [hlen1, List.getElem_cons_succ, List.getElem_cons_zero]
      simp only [hlen2, List.getElem_cons_zero] at h
      exact h.trans hsL.symm
  · intro z hz
    obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
    rcases List.mem_cons.mp he with rfl | he'
    · exact mem_curveCycleTrace_iff.mpr ⟨e₀, List.mem_cons_self, hL_sub hze⟩
    · rcases List.mem_cons.mp he' with rfl | he''
      · exact mem_curveCycleTrace_iff.mpr ⟨e₀, List.mem_cons_self, hR_sub hze⟩
      · exact mem_curveCycleTrace_iff.mpr ⟨e, List.mem_cons_of_mem _ he'', hze⟩
  · intro z hz
    have hz0 : z ∉ (e₀.toPlanarCurve curve).toSet := fun h ↦
      hz (mem_curveCycleTrace_iff.mpr ⟨e₀, List.mem_cons_self, h⟩)
    unfold curveCycleWind
    simp only [List.map_cons, List.sum_cons]
    rw [hwind z hz0, add_assoc]

end SubarcOps

/-! ### Digon unwinding (`m = 2`) and general Appendix B unwinding (`main.tex:532-539`) -/

section Unwinding

/-- If `sStar ∈ (0, 1)` is the largest parameter in `(0, 1)` where `a` meets `S`, then the right
subarc `aR` from `sStar` to `1` has open interior disjoint from `S`. -/
theorem split_right_openInterior_disjoint_of_max {ι : Type*} (curve : ι → PlanarCurve)
    (a : CurveSubarc ι) {S : Set ℂ} {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (a.toPlanarCurve curve).gamma s ∈ S → s ≤ sStar)
    {aR : CurveSubarc ι} (haR_idx : aR.idx = a.idx)
    (haR_src : aR.src curve = (curve a.idx).gamma (hostParam a sStar))
    (haR_dst : aR.dst curve = a.dst curve) :
    Disjoint (aR.toPlanarCurve curve).openInterior S := by
  rw [Set.disjoint_left]
  intro z hz_oo hzS
  rw [toPlanarCurve_openInterior_eq_Ioo] at hz_oo
  obtain ⟨t, ht, rfl⟩ := hz_oo
  have htA_oo : hostParam a sStar ∈ Set.Ioo a.a a.b := hostParam_mem_Ioo a hsStar
  have haR_ends : (curve a.idx).gamma aR.a = aR.src curve ∧
      (curve a.idx).gamma aR.b = aR.dst curve ∨
      (curve a.idx).gamma aR.a = aR.dst curve ∧
      (curve a.idx).gamma aR.b = aR.src curve := by
    rw [CurveSubarc.src_eq, CurveSubarc.dst_eq, haR_idx]
    cases aR.dir <;> simp
  have hpts : (aR.a = hostParam a sStar ∧ aR.b = hostParam a 1) ∨
      (aR.a = hostParam a 1 ∧ aR.b = hostParam a sStar) := by
    rcases haR_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [haR_src] at h1
      rw [haR_dst, ← CurveSubarc.gamma_one_eq_dst, toPlanarCurve_gamma_eq_hostParam] at h2
      exact ⟨(curve a.idx).inj ⟨aR.ha, aR.hab.le.trans aR.hb⟩
          ⟨a.ha.trans htA_oo.1.le, htA_oo.2.le.trans a.hb⟩ h1,
        (curve a.idx).inj ⟨aR.ha.trans aR.hab.le, aR.hb⟩
          ⟨a.ha.trans (hostParam_mem_Icc a ⟨zero_le_one, le_rfl⟩).1,
           (hostParam_mem_Icc a ⟨zero_le_one, le_rfl⟩).2.trans a.hb⟩ h2⟩
    · right
      rw [haR_dst, ← CurveSubarc.gamma_one_eq_dst, toPlanarCurve_gamma_eq_hostParam] at h1
      rw [haR_src] at h2
      exact ⟨(curve a.idx).inj ⟨aR.ha, aR.hab.le.trans aR.hb⟩
          ⟨a.ha.trans (hostParam_mem_Icc a ⟨zero_le_one, le_rfl⟩).1,
           (hostParam_mem_Icc a ⟨zero_le_one, le_rfl⟩).2.trans a.hb⟩ h1,
        (curve a.idx).inj ⟨aR.ha.trans aR.hab.le, aR.hb⟩
          ⟨a.ha.trans htA_oo.1.le, htA_oo.2.le.trans a.hb⟩ h2⟩
  have hlen : 0 < a.b - a.a := sub_pos.mpr a.hab
  cases hdir : a.dir
  · simp only [hostParam, hdir, Bool.false_eq_true, ↓reduceIte, sub_self,
      AffineMap.lineMap_apply_module, smul_eq_mul] at hpts
    have hlo : a.a < t ∧ t < sStar * a.a + (1 - sStar) * a.b := by
      rcases hpts with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; nlinarith [aR.hab, hsStar.1, hsStar.2, a.hab, h1, h2]
      · exact ⟨by linarith [h1, ht.1], by linarith [h2, ht.2]⟩
    set s : ℝ := (a.b - t) / (a.b - a.a)
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [s]
      exact ⟨div_pos (by nlinarith [hsStar.1, a.hab, hlo.2]) hlen,
        (div_lt_one hlen).mpr (by linarith [hlo.1])⟩
    have hs_gt : sStar < s := by
      dsimp only [s]; rw [lt_div_iff₀ hlen]; nlinarith [hlo.2]
    have hgamma_s : (a.toPlanarCurve curve).gamma s = (curve aR.idx).gamma t := by
      rw [toPlanarCurve_gamma_eq_hostParam, haR_idx]
      congr 1
      simp only [hostParam, hdir, Bool.false_eq_true, ↓reduceIte, AffineMap.lineMap_apply_module,
        smul_eq_mul, s]
      field_simp [hlen.ne']; ring
    have hs_le := hmax s hs_oo (hgamma_s ▸ hzS)
    linarith
  · simp only [hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_module, smul_eq_mul] at hpts
    have hhi : (1 - sStar) * a.a + sStar * a.b < t ∧ t < a.b := by
      rcases hpts with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [h1, ht.1], by linarith [h2, ht.2]⟩
      · exfalso; nlinarith [aR.hab, hsStar.1, hsStar.2, a.hab, h1, h2]
    set s : ℝ := (t - a.a) / (a.b - a.a)
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [s]
      exact ⟨div_pos (by nlinarith [htA_oo.1, hsStar.1, hhi.1, a.hab]) hlen,
        (div_lt_one hlen).mpr (by linarith [hhi.2])⟩
    have hs_gt : sStar < s := by
      dsimp only [s]; rw [lt_div_iff₀ hlen]; nlinarith [hhi.1]
    have hgamma_s : (a.toPlanarCurve curve).gamma s = (curve aR.idx).gamma t := by
      rw [toPlanarCurve_gamma_eq_hostParam, haR_idx]
      congr 1
      simp only [hostParam, hdir, ↓reduceIte, AffineMap.lineMap_apply_module, smul_eq_mul, s]
      field_simp [hlen.ne']; ring
    have hs_le := hmax s hs_oo (hgamma_s ▸ hzS)
    linarith

/-- Two arcs forming a closed digon `[a, b]` with `Disjoint a.openInterior b.toSet` form a
`IsSimpleCurveCycle`. -/
theorem isSimpleCurveCycle_digon_of_disjoint {ι : Type*} {curve : ι → PlanarCurve}
    {a b : CurveSubarc ι} (hcl : IsClosedCurveCycle curve [a, b])
    (hdisj : Disjoint (a.toPlanarCurve curve).openInterior (b.toPlanarCurve curve).toSet) :
    IsSimpleCurveCycle curve [a, b] := by
  have hab01 : a.dst curve = b.src curve := by
    have h := isClosedCurveCycle_link hcl 0 (by simp); simpa using h
  have hab10 : b.dst curve = a.src curve := by
    have h := hcl.2.2 (by simp); simpa using h
  refine ⟨hcl, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_self, and_true]
    rw [← hab01, ← CurveSubarc.gamma_zero_eq_src, ← CurveSubarc.gamma_one_eq_dst]
    exact (a.toPlanarCurve curve).start_ne_end
  · intro i hi j hj hij
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · exact absurd rfl hij
    · exact hdisj
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [Set.disjoint_left]
      intro z hz_b hz_a
      rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hz_a
      rcases hz_a with hz_oo | hz_end
      · exact Set.disjoint_left.mp hdisj hz_oo
          ((b.toPlanarCurve curve).openInterior_subset_toSet hz_b)
      · rcases hz_end with rfl | rfl
        · rw [CurveSubarc.gamma_zero_eq_src, ← hab10, ← CurveSubarc.gamma_one_eq_dst] at hz_b
          exact (b.toPlanarCurve curve).end_notMem_openInterior hz_b
        · rw [CurveSubarc.gamma_one_eq_dst, hab01, ← CurveSubarc.gamma_zero_eq_src] at hz_b
          exact (b.toPlanarCurve curve).start_notMem_openInterior hz_b
    · exact absurd rfl hij

/-- Unwinding a `2`-edge closed cycle `[e₀, e₁]` on an `s`-intersecting family into simple closed
digons with total edges `≤ 2 * (s + 1)`. -/
theorem unwind_digon {ι : Type*} {s : ℕ} {𝒪 : Finset ι} {curve : ι → PlanarCurve}
    (hpw : PairwiseInterBound s 𝒪 curve) (e₀ e₁ : CurveSubarc ι)
    (he0 : e₀.idx ∈ 𝒪) (he1 : e₁.idx ∈ 𝒪) (hcl : IsClosedCurveCycle curve [e₀, e₁]) :
    ∃ Ps : List (List (CurveSubarc ι)),
      (∀ P ∈ Ps, IsSimpleCurveCycle curve P) ∧
      (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve [e₀, e₁]) ∧
      (∀ P ∈ Ps, ∀ e ∈ P, e.idx ∈ ([e₀, e₁].map CurveSubarc.idx)) ∧
      (∀ z, z ∉ curveCycleTrace curve [e₀, e₁] →
        curveCycleWind curve [e₀, e₁] z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) ∧
      (Ps.map List.length).sum ≤ 2 * (s + 1) := by
  classical
  have hlink01 : e₀.dst curve = e₁.src curve := by
    have h := isClosedCurveCycle_link hcl 0 (by simp); simpa using h
  have hlink10 : e₁.dst curve = e₀.src curve := by
    have h := hcl.2.2 (by simp); simpa using h
  by_cases hidx : e₀.idx = e₁.idx
  · rcases merge_same_host curve hidx hlink01 with ⟨_, hzero⟩ | ⟨eM, _, hsrc, hdst, _, _⟩
    · refine ⟨[], by simp, by simp, by simp, fun z hz ↦ ?_, by simp⟩
      have hz0 : z ∉ (e₀.toPlanarCurve curve).toSet := fun h ↦
        hz (mem_curveCycleTrace_iff.mpr ⟨e₀, by simp, h⟩)
      have hz1 : z ∉ (e₁.toPlanarCurve curve).toSet := fun h ↦
        hz (mem_curveCycleTrace_iff.mpr ⟨e₁, by simp, h⟩)
      simpa [curveCycleWind] using hzero z hz0 hz1
    · exfalso
      rw [← CurveSubarc.gamma_zero_eq_src] at hsrc
      rw [← CurveSubarc.gamma_one_eq_dst] at hdst
      exact (eM.toPlanarCurve curve).start_ne_end (hsrc.trans (hlink10.symm.trans hdst.symm))
  · -- Distinct hosts: induct on `n = ((e₀.toSet ∩ e₁.toSet).ncard)`.
    obtain ⟨hfin_host, hcard_host⟩ := (pairwiseInterBound_iff.mp hpw) e₀.idx he0 e₁.idx he1 hidx
    have haux : ∀ n : ℕ, ∀ (a b : CurveSubarc ι),
        a.idx = e₀.idx → b.idx = e₁.idx →
        IsClosedCurveCycle curve [a, b] →
        ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).ncard ≤ n →
        ∃ Ps : List (List (CurveSubarc ι)),
          (∀ P ∈ Ps, IsSimpleCurveCycle curve P) ∧
          (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve [a, b]) ∧
          (∀ P ∈ Ps, ∀ e ∈ P, e.idx = e₀.idx ∨ e.idx = e₁.idx) ∧
          (∀ z, z ∉ curveCycleTrace curve [a, b] →
            curveCycleWind curve [a, b] z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) ∧
          (Ps.map List.length).sum ≤ 2 * n := by
      intro n
      induction n with
      | zero =>
        intro a b ha hb hcl' hle
        exfalso
        have hfin_ab : ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).Finite :=
          hfin_host.subset (Set.inter_subset_inter
            (ha ▸ CurveSubarc.toSet_subset curve a) (hb ▸ CurveSubarc.toSet_subset curve b))
        have hmem :
            a.src curve ∈ (a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet := by
          have h10 : b.dst curve = a.src curve := by have h := hcl'.2.2 (by simp); simpa using h
          refine ⟨?_, ?_⟩
          · rw [← CurveSubarc.gamma_zero_eq_src]; exact (a.toPlanarCurve curve).start_mem_toSet
          · rw [← h10, ← CurveSubarc.gamma_one_eq_dst]; exact (b.toPlanarCurve curve).end_mem_toSet
        have hpos : 0 < ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).ncard :=
          Set.ncard_pos hfin_ab |>.mpr ⟨_, hmem⟩
        omega
      | succ m ih =>
        intro a b ha hb hcl' hle
        have hfin_ab : ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).Finite :=
          hfin_host.subset (Set.inter_subset_inter
            (ha ▸ CurveSubarc.toSet_subset curve a) (hb ▸ CurveSubarc.toSet_subset curve b))
        have hab01 : a.dst curve = b.src curve := by
          have h := isClosedCurveCycle_link hcl' 0 (by simp); simpa using h
        have hab10 : b.dst curve = a.src curve := by
          have h := hcl'.2.2 (by simp); simpa using h
        let Ia : Set ℝ := {s ∈ Set.Ioo (0 : ℝ) 1 |
          (a.toPlanarCurve curve).gamma s ∈ (b.toPlanarCurve curve).toSet}
        have hIa_fin : Ia.Finite :=
          Set.Finite.of_finite_image
            (hfin_ab.subset fun z hz ↦ by
              obtain ⟨s, hs, rfl⟩ := hz
              exact ⟨(a.toPlanarCurve curve).openInterior_subset_toSet
                ((a.toPlanarCurve curve).mem_openInterior hs.1), hs.2⟩)
            ((a.toPlanarCurve curve).inj.mono fun s hs ↦ Set.Ioo_subset_Icc_self hs.1)
        by_cases hIa_ne : Ia.Nonempty
        · -- Pick largest interior intersection parameter `s* ∈ Ia`.
          let sStar := hIa_fin.toFinset.max' (Set.Finite.toFinset_nonempty _ |>.mpr hIa_ne)
          have hsStar_mem : sStar ∈ Ia := (Set.Finite.mem_toFinset hIa_fin).mp
            (Finset.max'_mem _ _)
          have hsStar_max : ∀ s ∈ Ia, s ≤ sStar := fun s hs ↦
            Finset.le_max' _ _ ((Set.Finite.mem_toFinset hIa_fin).mpr hs)
          have htA_oo : hostParam a sStar ∈ Set.Ioo a.a a.b := hostParam_mem_Ioo a hsStar_mem.1
          obtain ⟨aL, aR, haL_idx, haR_idx, haL_src, haL_dst, haR_src, haR_dst, haL_sub, haR_sub,
            haLR_inter, ha_wind⟩ := split_curveSubarc curve a htA_oo
          have hz_eq : (curve a.idx).gamma (hostParam a sStar) =
              (a.toPlanarCurve curve).gamma sStar :=
            (toPlanarCurve_gamma_eq_hostParam curve a sStar).symm
          have hz_b : (a.toPlanarCurve curve).gamma sStar ∈ (b.toPlanarCurve curve).toSet :=
            hsStar_mem.2
          rw [PlanarCurve.toSet_eq] at hz_b
          obtain ⟨uStar, huStar_icc, huStar_eq⟩ := hz_b
          have huStar_oo : uStar ∈ Set.Ioo (0 : ℝ) 1 := by
            refine ⟨lt_of_le_of_ne huStar_icc.1 fun h0 ↦ ?_,
              lt_of_le_of_ne huStar_icc.2 fun h1 ↦ ?_⟩
            · have hpt : (a.toPlanarCurve curve).gamma sStar =
                  (a.toPlanarCurve curve).gamma 1 := by
                rw [← huStar_eq, ← h0, CurveSubarc.gamma_zero_eq_src, ← hab01,
                  ← CurveSubarc.gamma_one_eq_dst]
              exact (a.toPlanarCurve curve).end_notMem_openInterior
                (hpt ▸ (a.toPlanarCurve curve).mem_openInterior hsStar_mem.1)
            · have hpt : (a.toPlanarCurve curve).gamma sStar =
                  (a.toPlanarCurve curve).gamma 0 := by
                rw [← huStar_eq, h1, CurveSubarc.gamma_one_eq_dst, hab10,
                  ← CurveSubarc.gamma_zero_eq_src]
              exact (a.toPlanarCurve curve).start_notMem_openInterior
                (hpt ▸ (a.toPlanarCurve curve).mem_openInterior hsStar_mem.1)
          have htB_oo : hostParam b uStar ∈ Set.Ioo b.a b.b := hostParam_mem_Ioo b huStar_oo
          obtain ⟨bL, bR, hbL_idx, hbR_idx, hbL_src, hbL_dst, hbR_src, hbR_dst, hbL_sub, hbR_sub,
            _, hb_wind⟩ := split_curveSubarc curve b htB_oo
          have hzb_eq : (curve b.idx).gamma (hostParam b uStar) =
              (a.toPlanarCurve curve).gamma sStar := by
            rw [← toPlanarCurve_gamma_eq_hostParam curve b uStar, huStar_eq]
          -- `D₁ = [aR, bL]` is an immediately simple Jordan digon!
          have hD1_cl : IsClosedCurveCycle curve [aR, bL] := by
            refine ⟨by simp, ?_, ?_⟩
            · rw [isCurveChain_iff]; intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
                CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
              rw [haR_dst, hbL_src, hab01]
            · intro _; simp only [List.length_cons, List.length_nil,
                List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hbL_dst, haR_src, hzb_eq, hz_eq]
          have haR_oo_disj_b : Disjoint (aR.toPlanarCurve curve).openInterior
              (b.toPlanarCurve curve).toSet :=
            split_right_openInterior_disjoint_of_max curve a hsStar_mem.1
              (fun s hs hmem ↦ hsStar_max s ⟨hs, hmem⟩) haR_idx haR_src haR_dst
          have hD1_simp : IsSimpleCurveCycle curve [aR, bL] :=
            isSimpleCurveCycle_digon_of_disjoint hD1_cl
              (Set.disjoint_of_subset Subset.rfl hbL_sub haR_oo_disj_b)
          -- `D₂ = [aL, bR]` is a closed digon with strictly fewer intersections (missing `a.dst`).
          have hD2_cl : IsClosedCurveCycle curve [aL, bR] := by
            refine ⟨by simp, ?_, ?_⟩
            · rw [isCurveChain_iff]; intro i hi
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0
              simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
                CurveSubarc.gamma_one_eq_dst, CurveSubarc.gamma_zero_eq_src]
              rw [haL_dst, hbR_src, hzb_eq, hz_eq]
            · intro _; simp only [List.length_cons, List.length_nil,
                List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hbR_dst, haL_src, hab10]
          have hD2_card_lt :
              ((aL.toPlanarCurve curve).toSet ∩ (bR.toPlanarCurve curve).toSet).ncard <
                ((a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet).ncard := by
            refine Set.ncard_lt_ncard ?_ hfin_ab
            refine Set.ssubset_iff_subset_ne.mpr
              ⟨Set.inter_subset_inter haL_sub hbR_sub, fun heq ↦ ?_⟩
            have hmem : a.dst curve ∈
                (a.toPlanarCurve curve).toSet ∩ (b.toPlanarCurve curve).toSet := by
              refine ⟨?_, ?_⟩
              · rw [← CurveSubarc.gamma_one_eq_dst]
                exact (a.toPlanarCurve curve).end_mem_toSet
              · rw [hab01, ← CurveSubarc.gamma_zero_eq_src]
                exact (b.toPlanarCurve curve).start_mem_toSet
            rw [← heq] at hmem
            have hm_aL : a.dst curve ∈ (aL.toPlanarCurve curve).toSet := hmem.1
            have hm_aR : a.dst curve ∈ (aR.toPlanarCurve curve).toSet := by
              rw [← haR_dst, ← CurveSubarc.gamma_one_eq_dst]
              exact (aR.toPlanarCurve curve).end_mem_toSet
            have hpt_mem : a.dst curve ∈
                ({(curve a.idx).gamma (hostParam a sStar)} : Set ℂ) :=
              haLR_inter ▸ ⟨hm_aL, hm_aR⟩
            have hpt : (a.toPlanarCurve curve).gamma 1 = (a.toPlanarCurve curve).gamma sStar := by
              rw [CurveSubarc.gamma_one_eq_dst, Set.mem_singleton_iff.mp hpt_mem, hz_eq]
            exact (a.toPlanarCurve curve).end_notMem_openInterior
              (hpt ▸ (a.toPlanarCurve curve).mem_openInterior hsStar_mem.1)
          obtain ⟨Ps₂, hPs₂_simp, hPs₂_tr, hPs₂_idx, hPs₂_wind, hPs₂_len⟩ :=
            ih aL bR (haL_idx.trans ha) (hbR_idx.trans hb) hD2_cl (by omega)
          refine ⟨[aR, bL] :: Ps₂, ?_, ?_, ?_, ?_, ?_⟩
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact hD1_simp
            · exact hPs₂_simp P hP'
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · intro z hz
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
              rcases List.mem_cons.mp he with rfl | he'
              · exact mem_curveCycleTrace_iff.mpr ⟨a, by simp, haR_sub hze⟩
              · rw [List.mem_singleton.mp he'] at hze
                exact mem_curveCycleTrace_iff.mpr ⟨b, by simp, hbL_sub hze⟩
            · exact (hPs₂_tr P hP').trans fun z hz ↦ by
                obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
                rcases List.mem_cons.mp he with rfl | he'
                · exact mem_curveCycleTrace_iff.mpr ⟨a, by simp, haL_sub hze⟩
                · rw [List.mem_singleton.mp he'] at hze
                  exact mem_curveCycleTrace_iff.mpr ⟨b, by simp, hbR_sub hze⟩
          · intro P hP e he
            rcases List.mem_cons.mp hP with rfl | hP'
            · rcases List.mem_cons.mp he with rfl | he'
              · exact Or.inl (haR_idx.trans ha)
              · rw [List.mem_singleton.mp he']; exact Or.inr (hbL_idx.trans hb)
            · exact hPs₂_idx P hP' e he
          · intro z hz
            have hza : z ∉ (a.toPlanarCurve curve).toSet := fun h ↦
              hz (mem_curveCycleTrace_iff.mpr ⟨a, by simp, h⟩)
            have hzb : z ∉ (b.toPlanarCurve curve).toSet := fun h ↦
              hz (mem_curveCycleTrace_iff.mpr ⟨b, by simp, h⟩)
            have hzD2 : z ∉ curveCycleTrace curve [aL, bR] := fun h ↦ by
              obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp h
              rcases List.mem_cons.mp he with rfl | he'
              · exact hza (haL_sub hze)
              · rw [List.mem_singleton.mp he'] at hze; exact hzb (hbR_sub hze)
            have h2 := hPs₂_wind z hzD2
            simp only [List.map_cons, List.sum_cons]
            rw [← h2]
            unfold curveCycleWind
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [ha_wind z hza, hb_wind z hzb]; ring
          · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
            omega
        · -- `Ia = ∅`, so `[a, b]` is ALREADY a simple Jordan digon!
          have ha_disj_b : Disjoint (a.toPlanarCurve curve).openInterior
              (b.toPlanarCurve curve).toSet := by
            rw [Set.disjoint_left]
            intro z hz_oo hz_b
            obtain ⟨s, hs, rfl⟩ := (PlanarCurve.mem_openInterior_iff _ _).mp hz_oo
            exact hIa_ne ⟨s, hs, hz_b⟩
          have hab_simp : IsSimpleCurveCycle curve [a, b] :=
            isSimpleCurveCycle_digon_of_disjoint hcl' ha_disj_b
          refine ⟨[[a, b]], ?_, ?_, ?_, ?_, ?_⟩
          · intro P hP; rw [List.mem_singleton.mp hP]; exact hab_simp
          · intro P hP; rw [List.mem_singleton.mp hP]
          · intro P hP e he; rw [List.mem_singleton.mp hP] at he
            rcases List.mem_cons.mp he with rfl | he'
            · exact Or.inl ha
            · rw [List.mem_singleton.mp he']; exact Or.inr hb
          · intro z _; simp
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.length_cons, List.length_nil]
            omega
    have hcard_ab : ((e₀.toPlanarCurve curve).toSet ∩ (e₁.toPlanarCurve curve).toSet).ncard ≤ s :=
      (Set.ncard_le_ncard (Set.inter_subset_inter (CurveSubarc.toSet_subset curve e₀)
        (CurveSubarc.toSet_subset curve e₁)) hfin_host).trans hcard_host
    obtain ⟨Ps, h1, h2, h3, h4, h5⟩ := haux s e₀ e₁ rfl rfl hcl hcard_ab
    refine ⟨Ps, h1, h2, fun P hP e he ↦ ?_, h4, by omega⟩
    rcases h3 P hP e he with h | h <;> simp [h]


end Unwinding

end Papers.arxiv_2402_17322
