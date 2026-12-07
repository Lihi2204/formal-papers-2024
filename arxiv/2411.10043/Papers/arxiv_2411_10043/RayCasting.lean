module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Chhabra, R. Inkulu, "Constant
   Workspace Algorithms for Computing Relative Hulls in the Plane", arXiv:2411.10043,
   https://arxiv.org/abs/2411.10043. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10043.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Segment.Jump
import TauCeti.Analysis.Fourier.Winding

/-!
# Constant-Workspace Horizontal Ray-Casting and Jordan Point-in-Polygon Equivalence

This module formalizes the constant-workspace horizontal left-ray parity machine (`rayCastMachine`,
`main.tex:392-398`) together with the full Jordan point-in-polygon equivalence
`mem_relInterior_iff_odd_leftRayCrossings`: for every planar simple polygon `P` and every point
`q ∉ P.toPolygon.boundary ℝ`, `q ∈ polygonRelInterior P` if and only if
`Odd (leftRayCrossings P.toPolygon q)`.

## Main definitions

- `leftRayCrossesEdge`, `leftRayCrossings`, `rayCastMachine`: constant-workspace `O(|P|)`-time
  horizontal left-ray crossing parity algorithm (`main.tex:392-398`).

## Main results

- `rayCastMachine_executes`: exact parity computation in `n + 1` steps and `O(1)` workspace.
- `mem_relInterior_iff_odd_leftRayCrossings`: Jordan point-in-polygon equivalence (`main.tex:392`).
- `rayCastMachine_decides_mem_relInterior`: `rayCastMachine` decides `q ∈ polygonRelInterior P`
  in `P.numVertices + 1` steps using `O(1)` workspace.
-/

public section

namespace Papers.arxiv_2411_10043

open Set

/-! ### Constant-workspace horizontal ray-casting parity machine (`main.tex:392-398`) -/

/-- Exact predicate testing whether the horizontal ray extending left from `q` intersects the
half-open edge `(a, b]` (standard Jordan parity convention when `q.im` differs from all vertex
`im` coordinates, `main.tex:392-398`). -/
noncomputable def leftRayCrossesEdge (q a b : ℂ) : Prop :=
  ((a.im ≤ q.im ∧ q.im < b.im) ∨ (b.im ≤ q.im ∧ q.im < a.im)) ∧
    a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re) < q.re

/-- Total number of edges of `poly` crossed by the horizontal left ray from `q`. -/
noncomputable def leftRayCrossings {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) : ℕ :=
  let _ := Classical.decPred fun i : Fin n ↦ leftRayCrossesEdge q (poly i) (poly (finRotate n i))
  (Finset.univ.filter fun i : Fin n ↦ leftRayCrossesEdge q (poly i) (poly (finRotate n i))).card

/-- Constant-workspace (`2`-word: `(edgeIdx, parityBit)`) horizontal ray-casting parity machine
(`main.tex:392-398`), running in `n + 1` steps (`O(|P|)` time) and `O(1)` workspace. -/
noncomputable def rayCastMachine (n : ℕ) :
    ConstantWorkspaceMachine (Polygon ℂ n × ℂ) (ℕ × Bool) Bool where
  init _ := (0, false)
  step inp st :=
    if h : st.1 < n then
      let _ := Classical.propDecidable
      let i : Fin n := ⟨st.1, h⟩
      let cross := decide (leftRayCrossesEdge inp.2 (inp.1 i) (inp.1 (finRotate n i)))
      (some (st.1 + 1, xor st.2 cross), none)
    else
      (none, some st.2)

/-- **Constant-workspace ray-casting parity theorem (`main.tex:392-398`):** `rayCastMachine n`
computes the exact parity `decide (Odd (leftRayCrossings poly q))` in `n + 1` steps (`O(|P|)` time)
using only `2` workspace words (`O(1)` workspace). -/
theorem rayCastMachine_executes {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) :
    (rayCastMachine n).Executes (poly, q) [decide (Odd (leftRayCrossings poly q))] (n + 1) := by
  classical
  let pred : Fin n → Prop := fun i ↦ leftRayCrossesEdge q (poly i) (poly (finRotate n i))
  have haux : ∀ (rem : ℕ) (k : ℕ) (hk : k ≤ n) (acc : Bool), n - k = rem →
      (rayCastMachine n).run (poly, q) (rem + 1) (k, acc) =
        some ([xor acc (decide (Odd (Finset.univ.filter
          fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i).card))], rem + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk acc hrem
      have hkn : ¬ k < n := by omega
      rw [ConstantWorkspaceMachine.run_succ]; simp only [rayCastMachine, hkn, ↓reduceDIte]
      have hempty : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ by omega
      simp [hempty]
    | succ rem ih =>
      intro k hk acc hrem
      have hkn : k < n := by omega
      set i₀ : Fin n := ⟨k, hkn⟩; set b : Bool := decide (pred i₀)
      have hst : (rayCastMachine n).step (poly, q) (k, acc) =
          (some (k + 1, xor acc b), none) := by
        simp only [rayCastMachine, hkn, ↓reduceDIte, i₀, b, pred]
      rw [ConstantWorkspaceMachine.run_succ, hst]; dsimp only
      rw [ih (k + 1) hkn (xor acc b) (by omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true]
      set S₁ := Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ (i : ℕ) ∧ pred i
      have hi0_not : i₀ ∉ S₁ := by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, i₀]; omega
      have hsplit : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i).card =
          (if pred i₀ then 1 else 0) + S₁.card := by
        by_cases hp : pred i₀
        · have heq : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i) = insert i₀ S₁ := by
            ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun ⟨hik, hpi⟩ ↦
                if h : (i : ℕ) = k then Or.inl (Fin.ext h) else Or.inr ⟨by omega, hpi⟩,
              by rintro (rfl | ⟨hik, hpi⟩) <;> [exact ⟨le_rfl, hp⟩; exact ⟨by omega, hpi⟩]⟩
          rw [heq, Finset.card_insert_of_notMem hi0_not]; simp only [hp, ↓reduceIte]; omega
        · have heq : (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ pred i) = S₁ := by
            ext i; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hik, hpi⟩ ↦
                ⟨by have : (i : ℕ) ≠ k := fun h ↦ hp ((show i = i₀ from Fin.ext h) ▸ hpi)
                    omega, hpi⟩,
              fun ⟨hik, hpi⟩ ↦ ⟨by omega, hpi⟩⟩
          rw [heq]; simp only [hp, ↓reduceIte, zero_add]
      rw [hsplit]
      by_cases hp : pred i₀
      · have hb : b = true := decide_eq_true hp
        rw [hb]; simp only [hp, ↓reduceIte]
        by_cases hodd : Odd S₁.card
        · cases acc <;> simp [hodd, Nat.odd_add]
        · cases acc <;> simp [hodd, Nat.not_odd_iff_even.mp hodd]
      · have hb : b = false := decide_eq_false hp
        rw [hb]; simp only [hp, ↓reduceIte, zero_add]
        cases acc <;> by_cases hodd : Odd S₁.card <;> simp [hodd]
  rw [ConstantWorkspaceMachine.executes_iff]
  refine ⟨n + 1, ?_⟩
  have h := haux n 0 (Nat.zero_le n) false (by omega)
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ (i : ℕ) ∧ pred i).card =
      leftRayCrossings poly q := by
    unfold leftRayCrossings; exact congrArg Finset.card (by ext i; simp [pred])
  rw [hcard_eq] at h; change (rayCastMachine n).run (poly, q) (n + 1) (0, false) = _ at h
  simpa [rayCastMachine] using h

/-! ### Jordan point-in-polygon equivalence for `leftRayCrossings` (`main.tex:392`) -/

private theorem poly_isPiecewiseC1On_boundaryParam {n : ℕ} [NeZero n] (poly : Polygon ℂ n) :
    TauCeti.IsPiecewiseC1On poly.boundaryParam 0 (n : ℝ) := by
  have hstep : ∀ k < n, TauCeti.IsPiecewiseC1On poly.boundaryParam (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have haff : ContDiffOn ℝ 1
        (fun t : ℝ ↦ poly.edgePath ℝ ⟨k, hk⟩ (t - (k : ℝ)))
        (uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      have hcd : ContDiff ℝ 1 (fun t : ℝ ↦
          (1 - (t - (k : ℝ))) • poly ⟨k, hk⟩ +
          (t - (k : ℝ)) • poly (finRotate n ⟨k, hk⟩)) := by fun_prop
      exact hcd.contDiffOn.congr fun t _ ↦ by
        simp [Polygon.edgePath, AffineMap.lineMap_apply_module]
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn haff).congr fun t ht ↦ ?_
    rw [uIcc_of_le hle] at ht
    have hts : t - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · linarith [ht.1]
      · have h2 := ht.2; push_cast at h2; linarith
    have hadd : ((⟨k, hk⟩ : Fin n) : ℕ) + (t - (k : ℝ)) = t := by simp
    have hbp := poly.boundaryParam_natCast_add ⟨k, hk⟩ hts
    rwa [hadd] at hbp
  simpa using TauCeti.IsPiecewiseC1On.trans_iterate (t := fun k : ℕ ↦ (k : ℝ)) hstep

private theorem poly_windingNumber_sub_zero {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (havoid : ∀ t ∈ uIcc a b, γ t ≠ z) :
    TauCeti.Contour.windingNumber (fun t ↦ γ t - z) a b 0 =
      TauCeti.Contour.windingNumber γ a b z := by
  have hsub : TauCeti.IsPiecewiseC1On (fun t ↦ γ t - z) a b :=
    hγ.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)
  have havoid' : ∀ t ∈ uIcc a b, γ t - z ≠ 0 := fun t ht ↦ sub_ne_zero.mpr (havoid t ht)
  have hint₁ := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ.continuousOn havoid
    hγ.intervalIntegrable_deriv
  have hint₂ := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hsub.continuousOn havoid'
    hsub.intervalIntegrable_deriv
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hsub.continuousOn havoid' hint₂,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hγ.continuousOn havoid hint₁]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_zero, deriv_sub_const]

private theorem polyWindingNumber_eq_contour {n : ℕ} [NeZero n]
    (poly : Polygon ℂ n) {z : ℂ} (hz : z ∉ poly.boundary ℝ) :
    (polyWindingNumber poly hz : ℂ) =
      TauCeti.Contour.windingNumber poly.boundaryParam 0 (n : ℝ) z := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hpw := poly_isPiecewiseC1On_boundaryParam poly
  have hAC : AbsolutelyContinuousOnInterval poly.boundaryParam 0 (n : ℝ) :=
    hpw.absolutelyContinuousOnInterval
  have himg : poly.boundaryParam '' uIcc 0 (n : ℝ) = poly.boundary ℝ := by
    rw [uIcc_of_le (le_of_lt hn_pos), ← poly.range_boundaryParam]
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro x ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := poly.periodic_boundaryParam.exists_mem_Ico₀ hn_pos t
    exact ⟨s, Ico_subset_Icc_self hs, hst.symm⟩
  have hcomp_pw : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ poly.boundaryParam (t * (n : ℝ))) 0 1 := by
    have hstep : ∀ k < n, TauCeti.IsPiecewiseC1On
        (fun t : ℝ ↦ poly.boundaryParam (t * (n : ℝ)))
        ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      intro k hk
      have hle : (k : ℝ) / (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hn_pos.le
      have haff : ContDiffOn ℝ 1
          (fun t : ℝ ↦ poly.edgePath ℝ ⟨k, hk⟩ (t * (n : ℝ) - (k : ℝ)))
          (uIcc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ))) := by
        have hcd : ContDiff ℝ 1 (fun t : ℝ ↦
            (1 - (t * (n : ℝ) - (k : ℝ))) • poly ⟨k, hk⟩ +
            (t * (n : ℝ) - (k : ℝ)) • poly (finRotate n ⟨k, hk⟩)) := by fun_prop
        exact hcd.contDiffOn.congr fun t _ ↦ by
          simp [Polygon.edgePath, AffineMap.lineMap_apply_module]
      refine (TauCeti.IsPiecewiseC1On.of_contDiffOn haff).congr fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      have hts : t * (n : ℝ) - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · have h1 := (div_le_iff₀ hn_pos).mp ht.1; linarith
        · have h2 := (le_div_iff₀ hn_pos).mp ht.2; push_cast at h2; linarith
      have hadd : ((⟨k, hk⟩ : Fin n) : ℕ) + (t * (n : ℝ) - (k : ℝ)) = t * (n : ℝ) := by simp
      have hbp := poly.boundaryParam_natCast_add ⟨k, hk⟩ hts
      rwa [hadd] at hbp
    simpa [div_self (ne_of_gt hn_pos)] using
      TauCeti.IsPiecewiseC1On.trans_iterate (t := fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) hstep
  have hrescaled_pw : TauCeti.IsPiecewiseC1On
      (fun t : ℝ ↦ polyShiftedCircle poly z (((t * (n : ℝ) : ℝ) : AddCircle (n : ℝ)))) 0 1 :=
    (hcomp_pw.sub (TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiffOn_const (c := z)))).congr
      fun t _ ↦ by
        simp [polyShiftedCircle_apply, Polygon.boundaryParamCircle_coe]
  have havoid_comp : ∀ t ∈ uIcc (0 : ℝ) 1, poly.boundaryParam (t * (n : ℝ)) ≠ z :=
    fun t _ htz ↦ hz (htz ▸ poly.boundaryParam_mem_boundary _)
  have h1 := ContinuousMap.coe_windingNumber_eq_contour_windingNumber
    (polyShiftedCircle poly z) (polyShiftedCircle_ne_zero poly hz) hrescaled_pw
  have h2 : TauCeti.Contour.windingNumber
      (fun t : ℝ ↦ polyShiftedCircle poly z (((t * (n : ℝ) : ℝ) : AddCircle (n : ℝ)))) 0 1 0 =
      TauCeti.Contour.windingNumber
        (fun t : ℝ ↦ poly.boundaryParam (t * (n : ℝ)) - z) 0 1 0 := by
    congr 1; ext t; simp [polyShiftedCircle_apply, Polygon.boundaryParamCircle_coe]
  have h3 := poly_windingNumber_sub_zero hcomp_pw havoid_comp
  have h4 : TauCeti.Contour.windingNumber (fun t : ℝ ↦ poly.boundaryParam (t * (n : ℝ))) 0 1 z =
      TauCeti.Contour.windingNumber poly.boundaryParam 0 (n : ℝ) z := by
    have hlm : (fun t : ℝ ↦ poly.boundaryParam (t * (n : ℝ))) =
        poly.boundaryParam ∘ AffineMap.lineMap 0 (n : ℝ) := by
      ext t; simp [AffineMap.lineMap_apply_module]
    rw [hlm]; exact hAC.windingNumber_comp_lineMap (by rwa [himg])
  rw [polyWindingNumber_eq, h1, h2, h3, h4]

private theorem polyWindingNumber_eq_one_or_neg_one_of_mem {n : ℕ} [NeZero n]
    {q : Polygon ℂ n} (hq : q.IsSimple ℝ) {z : ℂ} (hz : z ∉ q.boundary ℝ)
    (hin : z ∈ TauCeti.jordanInside (q.boundary ℝ)) :
    polyWindingNumber q hz = 1 ∨ polyWindingNumber q hz = -1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hAC : AbsolutelyContinuousOnInterval q.boundaryParam 0 (n : ℝ) :=
    (poly_isPiecewiseC1On_boundaryParam q).absolutelyContinuousOnInterval
  have hclosed : q.boundaryParam 0 = q.boundaryParam (n : ℝ) := by
    simpa using (q.periodic_boundaryParam 0).symm
  have himg : q.boundaryParam '' uIcc 0 (n : ℝ) = q.boundary ℝ := by
    rw [uIcc_of_le (le_of_lt hn_pos), ← q.range_boundaryParam]
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro x ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := q.periodic_boundaryParam.exists_mem_Ico₀ hn_pos t
    exact ⟨s, Ico_subset_Icc_self hs, hst.symm⟩
  have hjs := hAC.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hn_pos hclosed
    hq.injOn_boundaryParam (by rwa [himg, ← TauCeti.jordanInside_def])
  have hw := (polyWindingNumber_eq_contour q hz).trans hjs
  have hwind_eq : polyWindingNumber q hz = TauCeti.Contour.jordanSign q.boundaryParam 0 (n : ℝ) :=
    Int.cast_injective hw
  rw [hwind_eq]
  exact hAC.jordanSign_eq_one_or_neg_one hn_pos hclosed hq.injOn_boundaryParam

private theorem polyWindingNumber_eq_zero_of_notMem {n : ℕ} [NeZero n]
    {q : Polygon ℂ n} {z : ℂ} (hz : z ∉ q.boundary ℝ)
    (hout : z ∉ TauCeti.jordanInside (q.boundary ℝ)) :
    polyWindingNumber q hz = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hAC : AbsolutelyContinuousOnInterval q.boundaryParam 0 (n : ℝ) :=
    (poly_isPiecewiseC1On_boundaryParam q).absolutelyContinuousOnInterval
  have hclosed : q.boundaryParam 0 = q.boundaryParam (n : ℝ) := by
    simpa using (q.periodic_boundaryParam 0).symm
  have himg : q.boundaryParam '' uIcc 0 (n : ℝ) = q.boundary ℝ := by
    rw [uIcc_of_le (le_of_lt hn_pos), ← q.range_boundaryParam]
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro x ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := q.periodic_boundaryParam.exists_mem_Ico₀ hn_pos t
    exact ⟨s, Ico_subset_Icc_self hs, hst.symm⟩
  have hnotfh : z ∉ TauCeti.filledHull (q.boundary ℝ) := fun hfh ↦
    hout (TauCeti.mem_jordanInside_iff.mpr ⟨hfh, hz⟩)
  have hzero := hAC.windingNumber_eq_zero_of_notMem_filledHull hclosed (by rwa [himg])
  exact Int.cast_eq_zero.mp ((polyWindingNumber_eq_contour q hz).trans hzero)

private theorem polyWindingNumber_rotate {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {z : ℂ}
    (hz : z ∉ poly.boundary ℝ) (hz' : z ∉ poly.rotate.boundary ℝ) :
    polyWindingNumber poly.rotate hz' = polyWindingNumber poly hz := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  let H : C(unitInterval × AddCircle (n : ℝ), ℂ) :=
    ⟨fun p ↦ poly.boundaryParamCircle (p.2 + ((p.1 : ℝ) : AddCircle (n : ℝ))) - z,
      (poly.continuous_boundaryParamCircle.comp
        (continuous_snd.add (continuous_quotient_mk'.comp continuous_subtype_val |>.comp
          continuous_fst))).sub continuous_const⟩
  have hH_ne : ∀ p : unitInterval × AddCircle (n : ℝ), H p ≠ 0 := by
    rintro ⟨t, u⟩ h0
    apply hz
    have hsub := sub_eq_zero.mp h0
    rw [← hsub, ← poly.range_boundaryParamCircle]
    exact ⟨u + ((t : ℝ) : AddCircle (n : ℝ)), rfl⟩
  rw [polyWindingNumber_eq, polyWindingNumber_eq]
  refine (ContinuousMap.windingNumber_eq_of_homotopy
    (polyShiftedCircle_ne_zero poly hz) (polyShiftedCircle_ne_zero poly.rotate hz')
    H hH_ne ?_ ?_).symm
  · intro x; simp [H]
  · intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [H, ContinuousMap.coe_mk, h1, polyShiftedCircle_apply]
    rw [← QuotientAddGroup.mk_add, Polygon.boundaryParamCircle_coe,
      Polygon.boundaryParamCircle_coe, Polygon.boundaryParam_rotate]

private theorem polyWindingNumber_rotate_iter {n : ℕ} [NeZero n] (k : ℕ) (poly : Polygon ℂ n)
    {z : ℂ} (hz : z ∉ poly.boundary ℝ) (hz' : z ∉ (Polygon.rotate^[k] poly).boundary ℝ) :
    polyWindingNumber (Polygon.rotate^[k] poly) hz' = polyWindingNumber poly hz := by
  induction k generalizing poly with
  | zero => rfl
  | succ k ih =>
    have hbd : z ∉ poly.rotate.boundary ℝ := by rwa [Polygon.boundary_rotate]
    simpa [Function.iterate_succ_apply] using
      (ih poly.rotate hbd (by simpa [Function.iterate_succ_apply] using hz')).trans
        (polyWindingNumber_rotate poly hz hbd)

private theorem polyWindingNumber_horizontal_const {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    {a b y : ℝ} (hab : a ≤ b) (havoid : ∀ t ∈ Icc a b, (⟨t, y⟩ : ℂ) ∉ poly.boundary ℝ)
    (ha : (⟨a, y⟩ : ℂ) ∉ poly.boundary ℝ) (hb : (⟨b, y⟩ : ℂ) ∉ poly.boundary ℝ) :
    polyWindingNumber poly ha = polyWindingNumber poly hb := by
  have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
  let H : C(unitInterval × AddCircle (n : ℝ), ℂ) :=
    ⟨fun p ↦ poly.boundaryParamCircle p.2 -
        ((1 - (p.1 : ℝ)) • (⟨a, y⟩ : ℂ) + (p.1 : ℝ) • (⟨b, y⟩ : ℂ)), by
      refine (poly.continuous_boundaryParamCircle.comp continuous_snd).sub ?_
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)⟩
  have hH_ne : ∀ p : unitInterval × AddCircle (n : ℝ), H p ≠ 0 := by
    rintro ⟨t, u⟩ h0
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hmem : (1 - (t : ℝ)) * a + (t : ℝ) * b ∈ Icc a b :=
      ⟨by nlinarith, by nlinarith⟩
    apply havoid _ hmem
    have hsub := sub_eq_zero.mp h0
    have hpt : (⟨(1 - (t : ℝ)) * a + (t : ℝ) * b, y⟩ : ℂ) =
        (1 - (t : ℝ)) • (⟨a, y⟩ : ℂ) + (t : ℝ) • (⟨b, y⟩ : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hpt, ← hsub, ← poly.range_boundaryParamCircle]
    exact ⟨u, rfl⟩
  rw [polyWindingNumber_eq, polyWindingNumber_eq]
  exact ContinuousMap.windingNumber_eq_of_homotopy
    (polyShiftedCircle_ne_zero poly ha) (polyShiftedCircle_ne_zero poly hb)
    H hH_ne (fun x ↦ by simp [H]) (fun x ↦ by simp [H])

private theorem finRotate_iter_val {n : ℕ} [NeZero n] (m : ℕ) (j : Fin n) :
    ((finRotate n)^[m] j).1 = (j.1 + m) % n := by
  induction m generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n' =>
      cases n' with
      | zero => simp
      | succ n'' =>
        rw [finRotate_apply, Fin.val_add, Fin.val_one, Nat.mod_add_mod,
          Nat.add_assoc, Nat.add_comm 1 m]

private theorem rotate_iter_apply_eq {n : ℕ} (m : ℕ) (p : Polygon ℂ n) (j : Fin n) :
    (Polygon.rotate^[m] p) j = p ((finRotate n)^[m] j) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply Polygon.rotate, ih p.rotate, Polygon.rotate_apply,
      ← Function.iterate_succ_apply' (finRotate n)]

private theorem rotate_iter_apply_zero {n : ℕ} [NeZero n] (k : ℕ) (poly : Polygon ℂ n) :
    (Polygon.rotate^[k] poly) (0 : Fin n) =
      poly ⟨k % n, Nat.mod_lt k (Nat.pos_of_neZero n)⟩ := by
  rw [rotate_iter_apply_eq]
  congr 1; apply Fin.ext
  rw [finRotate_iter_val, Fin.val_zero, zero_add]

private theorem rotate_iter_apply_one {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (poly : Polygon ℂ n) :
    have : NeZero n := ⟨by omega⟩
    (Polygon.rotate^[k] poly) ⟨1, by omega⟩ =
      poly (finRotate n ⟨k % n, Nat.mod_lt k (by omega)⟩) := by
  have : NeZero n := ⟨by omega⟩
  rw [rotate_iter_apply_eq]
  congr 1; apply Fin.ext
  rw [finRotate_iter_val]
  cases n with
  | zero => omega
  | succ n' =>
    cases n' with
    | zero => omega
    | succ n'' =>
      rw [finRotate_apply, Fin.val_add, Fin.val_one, Fin.val_mk, Fin.val_mk, Nat.mod_add_mod,
        Nat.add_comm 1 k]

private theorem polyWindingNumber_jump_across_edge {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hsimple : poly.IsSimple ℝ) (i : Fin n) {y : ℝ}
    (hy : ((poly i).im < y ∧ y < (poly (finRotate n i)).im) ∨
          ((poly (finRotate n i)).im < y ∧ y < (poly i).im)) :
    let a := poly i
    let b := poly (finRotate n i)
    let x0 := a.re + (y - a.im) / (b.im - a.im) * (b.re - a.re)
    ∃ r > 0, ∀ δ ∈ Ioo 0 r,
      ∀ (hL : (⟨x0 - δ, y⟩ : ℂ) ∉ poly.boundary ℝ)
        (hR : (⟨x0 + δ, y⟩ : ℂ) ∉ poly.boundary ℝ),
        polyWindingNumber poly hR = polyWindingNumber poly hL + 1 ∨
        polyWindingNumber poly hR + 1 = polyWindingNumber poly hL := by
  have h3 : 3 ≤ n := hsimple.three_le
  set a := poly i
  set b := poly (finRotate n i)
  set x0 := a.re + (y - a.im) / (b.im - a.im) * (b.re - a.re)
  set Q : Polygon ℂ n := Polygon.rotate^[i.val] poly
  have hQ_simple : Q.IsSimple ℝ := by
    have hiter : ∀ (k : ℕ) (p : Polygon ℂ n), p.IsSimple ℝ → (Polygon.rotate^[k] p).IsSimple ℝ := by
      intro k
      induction k with
      | zero => intro p hp; exact hp
      | succ k ih =>
        intro p hp
        rw [Function.iterate_succ_apply]
        exact ih p.rotate ((Polygon.isSimple_rotate_iff p).mpr hp)
    exact hiter i.val poly hsimple
  have hQ0 : Q ⟨0, Nat.pos_of_neZero n⟩ = a := by
    change Q (0 : Fin n) = a
    dsimp [Q]; rw [rotate_iter_apply_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hQ1 : Q ⟨1, by omega⟩ = b := by
    dsimp [Q]; rw [rotate_iter_apply_one h3 i.val poly]
    congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have hfin0 : finRotate n ⟨0, Nat.pos_of_neZero n⟩ = ⟨1, by omega⟩ := by
    cases n with
    | zero => omega
    | succ n' => rw [Fin.ext_iff, finRotate_apply]; simp [Nat.mod_eq_of_lt (by omega : 1 < n' + 1)]
  set v : ℂ := b - a
  have hv_im : v.im ≠ 0 := by
    simp only [v, Complex.sub_im]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hv_ne : v ≠ 0 := fun h ↦ hv_im (by simp [h])
  set s : ℝ := (y - a.im) / (b.im - a.im)
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := by
    dsimp [s]
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : 0 < b.im - a.im := by linarith
      exact ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩
    · have hd : b.im - a.im < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).mpr (by linarith)⟩
  have hvs_eq : v * (s : ℂ) + a = ⟨x0, y⟩ := by
    have hd : b.im - a.im ≠ 0 := by simpa [v] using hv_im
    apply Complex.ext
    · simp only [v, x0, s, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    · simp only [v, s, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      field_simp [hd]; ring
  have hΓ : TauCeti.IsPiecewiseC1On Q.boundaryParam 0 (n : ℝ) :=
    poly_isPiecewiseC1On_boundaryParam Q
  have hclosed : Q.boundaryParam 0 = Q.boundaryParam (n : ℝ) := by
    simpa using (Q.periodic_boundaryParam 0).symm
  have hseg : EqOn Q.boundaryParam (fun t : ℝ ↦ v * (t : ℂ) + a) (Icc 0 1) := by
    intro t ht
    have hbp := Q.boundaryParam_natCast_add ⟨0, Nat.pos_of_neZero n⟩ ht
    simp only [Nat.cast_zero, zero_add,
      Polygon.edgePath, AffineMap.lineMap_apply_module, hQ0, hfin0, hQ1] at hbp
    rw [hbp]
    apply Complex.ext <;> simp [v] <;> ring
  have hp_not : v * (s : ℂ) + a ∉ Q.boundaryParam '' Icc 1 (n : ℝ) := by
    rintro ⟨t, ht, heq⟩
    have hse : Q.boundaryParam s = v * (s : ℂ) + a := hseg (Ioo_subset_Icc_self hs_mem)
    rw [← hse] at heq
    by_cases htn : t < (n : ℝ)
    · have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hst := hQ_simple.injOn_boundaryParam
        ⟨by linarith [hs_mem.1], by linarith [hs_mem.2, hn1]⟩
        ⟨by linarith [ht.1], htn⟩ heq.symm
      linarith [hs_mem.2, ht.1]
    · have htn_eq : t = (n : ℝ) := le_antisymm ht.2 (not_lt.mp htn)
      rw [htn_eq, ← hclosed] at heq
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have hs0 := hQ_simple.injOn_boundaryParam
        ⟨by linarith [hs_mem.1], by linarith [hs_mem.2, hn1]⟩
        ⟨le_rfl, Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩ heq.symm
      linarith [hs_mem.1]
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨r, hrpos, hr⟩ := TauCeti.Contour.exists_forall_windingNumber_eq_add_one_of_eqOn_segment
    hΓ hclosed h1n hseg hv_ne hs_mem hp_not
  refine ⟨r, hrpos, fun δ hδ hL hR ↦ ?_⟩
  have hQ_bd : ∀ (k : ℕ) (p : Polygon ℂ n), (Polygon.rotate^[k] p).boundary ℝ = p.boundary ℝ := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply, ih p.rotate, Polygon.boundary_rotate]
  have hL_Q : (⟨x0 - δ, y⟩ : ℂ) ∉ Q.boundary ℝ := by rwa [hQ_bd i.val poly]
  have hR_Q : (⟨x0 + δ, y⟩ : ℂ) ∉ Q.boundary ℝ := by rwa [hQ_bd i.val poly]
  have hwL_ball : (⟨x0 - δ, y⟩ : ℂ) ∈ Metric.ball (v * (s : ℂ) + a) r := by
    rw [hvs_eq, Metric.mem_ball, dist_eq_norm]
    have hsub : (⟨x0 - δ, y⟩ : ℂ) - ⟨x0, y⟩ = ((-δ : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by linarith [hδ.1])]
    linarith [hδ.2]
  have hwR_ball : (⟨x0 + δ, y⟩ : ℂ) ∈ Metric.ball (v * (s : ℂ) + a) r := by
    rw [hvs_eq, Metric.mem_ball, dist_eq_norm]
    have hsub : (⟨x0 + δ, y⟩ : ℂ) - ⟨x0, y⟩ = ((δ : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
    exact hδ.2
  have him_R : (((⟨x0 + δ, y⟩ : ℂ) - (v * (s : ℂ) + a)) / v).im =
      -(δ * v.im) / Complex.normSq v := by
    rw [hvs_eq]
    have hsub : (⟨x0 + δ, y⟩ : ℂ) - ⟨x0, y⟩ = ((δ : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [hsub, div_eq_mul_inv, Complex.inv_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_im, Complex.conj_re]
    ring
  have him_L : (((⟨x0 - δ, y⟩ : ℂ) - (v * (s : ℂ) + a)) / v).im =
      (δ * v.im) / Complex.normSq v := by
    rw [hvs_eq]
    have hsub : (⟨x0 - δ, y⟩ : ℂ) - ⟨x0, y⟩ = ((-δ : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [hsub, div_eq_mul_inv, Complex.inv_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_im, Complex.conj_re]
    ring
  have hnsq : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv_ne
  have hw_L_eq : (polyWindingNumber poly hL : ℂ) =
      TauCeti.Contour.windingNumber Q.boundaryParam 0 (n : ℝ) ⟨x0 - δ, y⟩ := by
    rw [← polyWindingNumber_rotate_iter i.val poly hL hL_Q]
    exact polyWindingNumber_eq_contour Q hL_Q
  have hw_R_eq : (polyWindingNumber poly hR : ℂ) =
      TauCeti.Contour.windingNumber Q.boundaryParam 0 (n : ℝ) ⟨x0 + δ, y⟩ := by
    rw [← polyWindingNumber_rotate_iter i.val poly hR hR_Q]
    exact polyWindingNumber_eq_contour Q hR_Q
  rcases lt_or_gt_of_ne hv_im with hv_neg | hv_pos
  · have hposR : 0 < (((⟨x0 + δ, y⟩ : ℂ) - (v * (s : ℂ) + a)) / v).im := by
      rw [him_R]; exact div_pos (by nlinarith [hδ.1]) hnsq
    have hnegL : (((⟨x0 - δ, y⟩ : ℂ) - (v * (s : ℂ) + a)) / v).im < 0 := by
      rw [him_L]; exact div_neg_of_neg_of_pos (by nlinarith [hδ.1]) hnsq
    have hj := hr ⟨x0 + δ, y⟩ hwR_ball ⟨x0 - δ, y⟩ hwL_ball hposR hnegL
    rw [← hw_R_eq, ← hw_L_eq] at hj
    left; exact Int.cast_injective (by simpa using hj)
  · have hposL : 0 < (((⟨x0 - δ, y⟩ : ℂ) - (v * (s : ℂ) + a)) / v).im := by
      rw [him_L]; exact div_pos (mul_pos hδ.1 hv_pos) hnsq
    have hnegR : (((⟨x0 + δ, y⟩ : ℂ) - (v * (s : ℂ) + a)) / v).im < 0 := by
      rw [him_R]; exact div_neg_of_neg_of_pos (by nlinarith [hδ.1]) hnsq
    have hj := hr ⟨x0 - δ, y⟩ hwL_ball ⟨x0 + δ, y⟩ hwR_ball hposL hnegR
    rw [← hw_L_eq, ← hw_R_eq] at hj
    right; exact Int.cast_injective (by simpa using hj.symm)

private theorem parity_sweep_list {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (y : ℝ)
    (L : List ℝ) :
    ∀ (a b : ℝ), a < b →
      L.Pairwise (· < ·) →
      (∀ x ∈ L, a < x ∧ x < b) →
      (∀ t ∈ Icc a b, (⟨t, y⟩ : ℂ) ∈ poly.boundary ℝ ↔ t ∈ L) →
      (∀ x ∈ L, ∃ r > 0, ∀ δ ∈ Ioo 0 r,
        ∀ (hL : (⟨x - δ, y⟩ : ℂ) ∉ poly.boundary ℝ)
          (hR : (⟨x + δ, y⟩ : ℂ) ∉ poly.boundary ℝ),
          polyWindingNumber poly hR = polyWindingNumber poly hL + 1 ∨
          polyWindingNumber poly hR + 1 = polyWindingNumber poly hL) →
      ∀ (ha : (⟨a, y⟩ : ℂ) ∉ poly.boundary ℝ) (hb : (⟨b, y⟩ : ℂ) ∉ poly.boundary ℝ),
      (Odd (polyWindingNumber poly hb) ↔ ¬ Odd (polyWindingNumber poly ha)) ↔ Odd L.length := by
  induction L with
  | nil =>
    intro a b hab _ _ hcross _ ha hb
    have havoid : ∀ t ∈ Icc a b, (⟨t, y⟩ : ℂ) ∉ poly.boundary ℝ := fun t ht hmem ↦ by
      simpa using (hcross t ht).mp hmem
    have heq := polyWindingNumber_horizontal_const poly hab.le havoid ha hb
    rw [heq]
    by_cases ho : Odd (polyWindingNumber poly hb) <;> simp [ho]
  | cons x L' ih =>
    intro a b hab hchain hbounds hcross hjump ha hb
    have hx_mem : x ∈ x :: L' := by simp
    have hx_ab := hbounds x hx_mem
    obtain ⟨r, hrpos, hr⟩ := hjump x hx_mem
    have hL'_chain : L'.Pairwise (· < ·) := (List.pairwise_cons.mp hchain).2
    have hL'_gt_x : ∀ z ∈ L', x < z := (List.pairwise_cons.mp hchain).1
    obtain ⟨bound, hbound_pos, hbound_a, hbound_b, hbound_L'⟩ :
        ∃ bound > 0, bound ≤ x - a ∧ bound ≤ b - x ∧ ∀ z ∈ L', bound ≤ z - x := by
      cases L' with
      | nil =>
        exact ⟨min (x - a) (b - x), lt_min (by linarith [hx_ab.1]) (by linarith [hx_ab.2]),
          min_le_left _ _, min_le_right _ _, fun _ h ↦ by simp at h⟩
      | cons z L'' =>
        have hzx : x < z := hL'_gt_x z (by simp)
        have hzb : z < b := (hbounds z (by simp)).2
        refine ⟨min (x - a) (z - x), lt_min (by linarith [hx_ab.1]) (by linarith),
          min_le_left _ _, by linarith [min_le_right (x - a) (z - x)], fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw''
        · exact min_le_right _ _
        · have := ((List.pairwise_cons.mp hL'_chain).1 w hw'').le
          linarith [min_le_right (x - a) (z - x)]
    set δ : ℝ := min (r / 2) (bound / 2)
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_lt_bound : δ < bound := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hx_minus_gt_a : a < x - δ := by linarith
    have hx_plus_lt_b : x + δ < b := by linarith
    have hx_plus_lt_L' : ∀ z ∈ L', x + δ < z := fun z hz ↦ by
      linarith [hbound_L' z hz]
    have hxm_not : (⟨x - δ, y⟩ : ℂ) ∉ poly.boundary ℝ := by
      intro hmem
      have hm := (hcross (x - δ) ⟨hx_minus_gt_a.le, by linarith [hx_ab.2]⟩).mp hmem
      rcases List.mem_cons.mp hm with heq | hm'
      · linarith
      · have := hL'_gt_x (x - δ) hm'; linarith
    have hxp_not : (⟨x + δ, y⟩ : ℂ) ∉ poly.boundary ℝ := by
      intro hmem
      have hm := (hcross (x + δ) ⟨by linarith [hx_ab.1], hx_plus_lt_b.le⟩).mp hmem
      rcases List.mem_cons.mp hm with heq | hm'
      · linarith
      · have := hx_plus_lt_L' (x + δ) hm'; linarith
    have hleft_avoid : ∀ t ∈ Icc a (x - δ), (⟨t, y⟩ : ℂ) ∉ poly.boundary ℝ := by
      intro t ht hmem
      have hm := (hcross t ⟨ht.1, by linarith [ht.2, hx_ab.2]⟩).mp hmem
      rcases List.mem_cons.mp hm with rfl | hm'
      · linarith [ht.2]
      · have := hL'_gt_x t hm'; linarith [ht.2]
    have heq_left := polyWindingNumber_horizontal_const poly hx_minus_gt_a.le hleft_avoid ha hxm_not
    have hjump_x := hr δ ⟨hδpos, hδ_lt_r⟩ hxm_not hxp_not
    have hflip : Odd (polyWindingNumber poly hxp_not) ↔ ¬ Odd (polyWindingNumber poly hxm_not) := by
      have h1 : ¬ Even (1 : ℤ) := by decide
      rcases hjump_x with hj | hj
      · rw [hj, Int.odd_add]; simp [h1]
      · have heq : polyWindingNumber poly hxm_not = polyWindingNumber poly hxp_not + 1 := hj.symm
        rw [heq, Int.odd_add]; simp [h1]
    have hih := ih (x + δ) b hx_plus_lt_b hL'_chain
      (fun z hz ↦ ⟨hx_plus_lt_L' z hz, (hbounds z (List.mem_cons_of_mem x hz)).2⟩)
      (fun t ht ↦ by
        have ht_ab : t ∈ Icc a b := ⟨by linarith [ht.1, hx_ab.1], ht.2⟩
        rw [hcross t ht_ab]
        exact ⟨fun hm ↦ (List.mem_cons.mp hm).resolve_left (by linarith [ht.1]),
          fun hm ↦ List.mem_cons_of_mem x hm⟩)
      (fun z hz ↦ hjump z (List.mem_cons_of_mem x hz))
      hxp_not hb
    rw [← heq_left] at hflip
    simp only [List.length_cons, Nat.odd_add]
    set pA : Prop := Odd (polyWindingNumber poly ha)
    set pB : Prop := Odd (polyWindingNumber poly hb)
    set pP : Prop := Odd (polyWindingNumber poly hxp_not)
    set pL : Prop := Odd L'.length
    have hstep : (pB ↔ ¬ pA) ↔ ¬ pL := by
      have h1 : (pB ↔ ¬ pP) ↔ pL := hih
      have h2 : pP ↔ ¬ pA := hflip
      by_cases hb' : pB <;> by_cases ha' : pA <;> by_cases hp' : pP <;> simp_all
    have h_even1 : ¬ Even (1 : ℕ) := by decide
    simpa [h_even1] using hstep

private theorem odd_relInterior_of_ne_im (P : PlanarSimplePolygon) {q : ℂ}
    (hq : q ∉ P.toPolygon.boundary ℝ)
    (hym : ∀ i : Fin P.numVertices, q.im ≠ (P.toPolygon i).im) :
    q ∈ polygonRelInterior P ↔ Odd (leftRayCrossings P.toPolygon q) := by
  classical
  set n := P.numVertices
  have : NeZero n := P.neZero
  let crossIdx : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    leftRayCrossesEdge q (P.toPolygon i) (P.toPolygon (finRotate n i))
  let xOf : Fin n → ℝ := fun i ↦
    (P.toPolygon i).re + (q.im - (P.toPolygon i).im) /
      ((P.toPolygon (finRotate n i)).im - (P.toPolygon i).im) *
      ((P.toPolygon (finRotate n i)).re - (P.toPolygon i).re)
  have hcross_im : ∀ i ∈ crossIdx,
      ((P.toPolygon i).im < q.im ∧ q.im < (P.toPolygon (finRotate n i)).im) ∨
      ((P.toPolygon (finRotate n i)).im < q.im ∧ q.im < (P.toPolygon i).im) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2.1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨lt_of_le_of_ne h1 (hym i).symm, h2⟩
    · exact Or.inr ⟨lt_of_le_of_ne h1 (hym (finRotate n i)).symm, h2⟩
  have hxOf_edge : ∀ i ∈ crossIdx, (⟨xOf i, q.im⟩ : ℂ) ∈ P.toPolygon.edgeSet ℝ i := by
    intro i hi
    set a := P.toPolygon i; set b := P.toPolygon (finRotate n i)
    have hci := hcross_im i hi
    have hs_mem : (q.im - a.im) / (b.im - a.im) ∈ Ioo (0 : ℝ) 1 := by
      rcases hci with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
    have hd : b.im - a.im ≠ 0 := by rcases hci with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    refine ⟨(q.im - a.im) / (b.im - a.im), Ioo_subset_Icc_self hs_mem, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    apply Complex.ext
    · simp only [xOf, a, b, Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · simp only [a, b, Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, zero_mul, add_zero]
      dsimp only [a, b, n] at hd ⊢
      field_simp [hd]
      ring
  have hxOf_inj : Set.InjOn xOf crossIdx := by
    intro i hi j hj heq
    by_contra hne
    have hxi := hxOf_edge i hi
    have hxj : (⟨xOf i, q.im⟩ : ℂ) ∈ P.toPolygon.edgeSet ℝ j := heq ▸ hxOf_edge j hj
    rcases P.isSimple.eq_vertex_of_mem_edgeSet hne hxi hxj with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact hym j (by simpa using congrArg Complex.im hv)
    · exact hym i (by simpa using congrArg Complex.im hv)
  let X : Finset ℝ := crossIdx.image xOf
  let L : List ℝ := X.sort (· ≤ ·)
  have hL_len : L.length = leftRayCrossings P.toPolygon q := by
    dsimp [L, X, leftRayCrossings]
    rw [Finset.length_sort, Finset.card_image_of_injOn hxOf_inj]
  have hL_chain : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort X (· ≤ ·)).and (Finset.sort_nodup X (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  set minRe : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ (P.toPolygon i).re)
  set M : ℝ := min q.re minRe - 1
  have hM_lt_q : M < q.re := by linarith [min_le_left q.re minRe]
  have hM_lt_vert : ∀ i : Fin n, M < (P.toPolygon i).re := fun i ↦ by
    have h1 : minRe ≤ (P.toPolygon i).re := Finset.inf'_le _ (Finset.mem_univ i)
    linarith [min_le_right q.re minRe]
  have hbd_ge_minRe : ∀ z ∈ P.toPolygon.boundary ℝ, minRe ≤ z.re := by
    intro z hz
    rw [Polygon.mem_boundary_iff] at hz
    obtain ⟨i, t, ht, rfl⟩ := hz
    have h1 : minRe ≤ (P.toPolygon i).re := Finset.inf'_le _ (Finset.mem_univ i)
    have h2 : minRe ≤ (P.toPolygon (finRotate n i)).re :=
      Finset.inf'_le _ (Finset.mem_univ (finRotate n i))
    rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [ht.1, ht.2]
  have hM_not_bd : (⟨M, q.im⟩ : ℂ) ∉ P.toPolygon.boundary ℝ := fun hmem ↦ by
    have hge := hbd_ge_minRe _ hmem
    linarith [min_le_right q.re minRe]
  have hM_not_in : (⟨M, q.im⟩ : ℂ) ∉ TauCeti.jordanInside (P.toPolygon.boundary ℝ) := by
    intro hin
    have hray : ∀ t : ℝ, 0 ≤ t → (⟨M, q.im⟩ : ℂ) + (t : ℂ) * (-1 : ℂ) ∉
        P.toPolygon.boundary ℝ := fun t ht hmem ↦ by
      have hge := hbd_ge_minRe _ hmem
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, mul_neg, mul_one] at hge
      linarith [min_le_right q.re minRe]
    have hout := mem_jordanOutside_of_ray_disjoint (K := P.toPolygon.boundary ℝ)
      (z := ⟨M, q.im⟩) (v := -1) (by norm_num) hray
    exact (TauCeti.disjoint_jordanInside_jordanOutside (P.toPolygon.boundary ℝ)).le_bot
      ⟨hin, hout⟩
  have hM_wn0 : polyWindingNumber P.toPolygon hM_not_bd = 0 :=
    polyWindingNumber_eq_zero_of_notMem hM_not_bd hM_not_in
  have hq_eq : (⟨q.re, q.im⟩ : ℂ) = q := Complex.ext rfl rfl
  have hq_not_bd : (⟨q.re, q.im⟩ : ℂ) ∉ P.toPolygon.boundary ℝ := by rwa [hq_eq]
  have hL_bounds : ∀ x ∈ L, M < x ∧ x < q.re := by
    intro x hx
    rw [Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨?_, (Finset.mem_filter.mp hi).2.2⟩
    have hge := hbd_ge_minRe _ (Set.mem_iUnion.mpr ⟨i, hxOf_edge i hi⟩)
    linarith [min_le_right q.re minRe]
  have hL_cross : ∀ t ∈ Icc M q.re, (⟨t, q.im⟩ : ℂ) ∈ P.toPolygon.boundary ℝ ↔ t ∈ L := by
    intro t ht
    constructor
    · intro hmem
      rw [Polygon.mem_boundary_iff] at hmem
      obtain ⟨i, s, hs, heq⟩ := hmem
      set a := P.toPolygon i; set b := P.toPolygon (finRotate n i)
      have him_eq : (1 - s) * a.im + s * b.im = q.im := by
        have := congrArg Complex.im heq
        simpa [Polygon.edgePath, AffineMap.lineMap_apply_module, a, b] using this
      have hre_eq : (1 - s) * a.re + s * b.re = t := by
        have := congrArg Complex.re heq
        simpa [Polygon.edgePath, AffineMap.lineMap_apply_module, a, b] using this
      have ha_ne : a.im ≠ q.im := (hym i).symm
      have hb_ne : b.im ≠ q.im := (hym (finRotate n i)).symm
      have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦
        ha_ne (by simpa [← h0] using him_eq)
      have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦
        hb_ne (by simpa [h1] using him_eq)
      have hopp : (a.im < q.im ∧ q.im < b.im) ∨ (b.im < q.im ∧ q.im < a.im) := by
        rcases lt_or_gt_of_ne ha_ne with h1 | h1
        · refine Or.inl ⟨h1, ?_⟩
          by_contra hle
          have hb_lt : b.im < q.im := lt_of_le_of_ne (not_lt.mp hle) hb_ne
          nlinarith
        · refine Or.inr ⟨?_, h1⟩
          by_contra hle
          have hb_gt : q.im < b.im := lt_of_le_of_ne (not_lt.mp hle) hb_ne.symm
          nlinarith
      have hba_ne : b.im - a.im ≠ 0 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hs_eq : s = (q.im - a.im) / (b.im - a.im) := by
        field_simp [hba_ne]; linarith
      have ht_eq : t = xOf i := by
        dsimp only [xOf, a, b, n] at hre_eq hs_eq hba_ne ⊢
        rw [← hre_eq, hs_eq]
        field_simp [hba_ne]
        ring
      have ht_lt_q : t < q.re := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exfalso
          exact hq (hq_eq ▸ heq ▸ Set.mem_iUnion.mpr ⟨i, P.toPolygon.edgePath_mem_edgeSet i hs⟩)
        · exact hlt
      have hi_mem : i ∈ crossIdx := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1.le, h2⟩
          · exact Or.inr ⟨h1.le, h2⟩
        · exact (show xOf i < q.re from ht_eq ▸ ht_lt_q)
      rw [Finset.mem_sort, Finset.mem_image]
      exact ⟨i, hi_mem, ht_eq.symm⟩
    · intro hx
      rw [Finset.mem_sort, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i, hxOf_edge i hi⟩
  have hL_jump : ∀ x ∈ L, ∃ r > 0, ∀ δ ∈ Ioo 0 r,
      ∀ (hL : (⟨x - δ, q.im⟩ : ℂ) ∉ P.toPolygon.boundary ℝ)
        (hR : (⟨x + δ, q.im⟩ : ℂ) ∉ P.toPolygon.boundary ℝ),
        polyWindingNumber P.toPolygon hR = polyWindingNumber P.toPolygon hL + 1 ∨
        polyWindingNumber P.toPolygon hR + 1 = polyWindingNumber P.toPolygon hL := by
    intro x hx
    rw [Finset.mem_sort, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact polyWindingNumber_jump_across_edge P.isSimple i (hcross_im i hi)
  have hsweep := parity_sweep_list P.toPolygon q.im L M q.re hM_lt_q hL_chain hL_bounds hL_cross
    hL_jump hM_not_bd hq_not_bd
  rw [hM_wn0, eq_true (by decide : ¬ Odd (0 : ℤ)), iff_true, hL_len] at hsweep
  have hq_wn_odd : Odd (polyWindingNumber P.toPolygon hq_not_bd) ↔ q ∈ polygonRelInterior P := by
    rw [polygonRelInterior_eq]
    constructor
    · intro hodd
      by_contra hnot
      have hz0 := polyWindingNumber_eq_zero_of_notMem hq_not_bd (by rwa [hq_eq])
      rw [hz0] at hodd
      exact absurd hodd (by decide)
    · intro hin
      rcases polyWindingNumber_eq_one_or_neg_one_of_mem P.isSimple hq_not_bd
        (by rwa [hq_eq]) with h1 | hneg1
      · rw [h1]; exact ⟨0, by norm_num⟩
      · rw [hneg1]; exact ⟨-1, by norm_num⟩
  exact hq_wn_odd.symm.trans hsweep

/-- **Jordan point-in-polygon equivalence (`main.tex:392`):** for any planar simple polygon `P`
and any point `q ∉ P.toPolygon.boundary ℝ`, `q` belongs to the relative interior
`polygonRelInterior P` if and only if the horizontal left ray from `q` crosses an odd number of
edges of `P` (`Odd (leftRayCrossings P.toPolygon q)`). -/
theorem mem_relInterior_iff_odd_leftRayCrossings (P : PlanarSimplePolygon) {q : ℂ}
    (hq : q ∉ P.toPolygon.boundary ℝ) :
    q ∈ polygonRelInterior P ↔ Odd (leftRayCrossings P.toPolygon q) := by
  classical
  set n := P.numVertices
  have : NeZero n := P.neZero
  have hcomp : IsCompact (P.toPolygon.boundary ℝ) := by
    have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
    rw [← P.toPolygon.range_boundaryParamCircle]
    exact isCompact_range P.toPolygon.continuous_boundaryParamCircle
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn
    ⟨P.toPolygon ⟨0, Nat.pos_of_neZero n⟩, P.toPolygon.apply_mem_boundary ℝ _⟩
    (continuous_id.dist (continuous_const (y := q))).continuousOn
  have hr : 0 < dist x₀ q := dist_pos.mpr fun hxq ↦ hq (hxq ▸ hx₀)
  let upVerts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ q.im < (P.toPolygon i).im
  let vertGap : ℝ := if hne : upVerts.Nonempty then
    upVerts.inf' hne (fun i ↦ (P.toPolygon i).im - q.im) else 1
  have hvertGap_pos : 0 < vertGap := by
    dsimp [vertGap]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    · norm_num
  -- For edges whose horizontal-line crossing `y`-dependence might flip `< q.re`, stay inside
  -- a positive neighborhood where the `x`-intercept keeps the same side of `q.re`.
  let edgeGap : Fin n → ℝ := fun i ↦
    let a := P.toPolygon i; let b := P.toPolygon (finRotate n i)
    if h : ((a.im ≤ q.im ∧ q.im < b.im) ∨ (b.im ≤ q.im ∧ q.im < a.im)) then
      let xq := a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re)
      |xq - q.re| * |b.im - a.im| / (2 * (|b.re - a.re| + |b.im - a.im| + 1))
    else 1
  have hedgeGap_pos : ∀ i : Fin n, 0 < edgeGap i := by
    intro i
    dsimp [edgeGap]
    split_ifs with h
    · set a := P.toPolygon i; set b := P.toPolygon (finRotate n i)
      set xq := a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re)
      have hba : b.im - a.im ≠ 0 := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hxq_ne : xq ≠ q.re := by
        intro heq
        apply hq
        refine Set.mem_iUnion.mpr ⟨i, (q.im - a.im) / (b.im - a.im), ⟨?_, ?_⟩, ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_nonneg (by linarith) (by linarith)
          · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (div_le_one (by linarith)).mpr (by linarith)
          · exact (div_le_one_of_neg (by linarith)).mpr (by linarith)
        · rw [AffineMap.lineMap_apply_module]
          apply Complex.ext
          · simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            rw [← heq]; dsimp [xq, a, b, n]; ring
          · simp only [Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.mul_im,
              Complex.ofReal_im, zero_mul, add_zero]
            dsimp only [a, b, n] at hba ⊢
            field_simp [hba]; ring
      have h1 : 0 < |xq - q.re| := abs_pos.mpr (sub_ne_zero.mpr hxq_ne)
      have h2 : 0 < |b.im - a.im| := abs_pos.mpr hba
      positivity
    · norm_num
  set minEdgeGap : ℝ := Finset.univ.inf' Finset.univ_nonempty edgeGap
  have hminEdge_pos : 0 < minEdgeGap := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hedgeGap_pos i
  set δ : ℝ := min (dist x₀ q / 2) (min (vertGap / 2) (minEdgeGap / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set q' : ℂ := q + (δ : ℂ) * Complex.I
  have hq'_re : q'.re = q.re := by simp [q']
  have hq'_im : q'.im = q.im + δ := by simp [q']
  have hseg_avoid : ∀ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap q q' t ∉ P.toPolygon.boundary ℝ := by
    intro t ht hbd
    have h1 : dist x₀ q ≤ dist (AffineMap.lineMap q q' t) q := hmin hbd
    have h2 : dist (AffineMap.lineMap q q' t) q = t * δ := by
      rw [AffineMap.lineMap_apply_module, dist_eq_norm]
      have hsub : (1 - t) • q + t • q' - q = (t : ℂ) * ((δ : ℂ) * Complex.I) := by
        simp only [q', Complex.real_smul]; push_cast; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hδ_pos.le]
    have h3 : t * δ ≤ δ := by nlinarith [ht.2, hδ_pos]
    have h4 : δ ≤ dist x₀ q / 2 := min_le_left _ _
    linarith
  have hq'_not_bd : q' ∉ P.toPolygon.boundary ℝ := by
    simpa using hseg_avoid 1 ⟨zero_le_one, le_rfl⟩
  have hym : ∀ i : Fin n, q'.im ≠ (P.toPolygon i).im := by
    intro i heq
    by_cases hlt : q.im < (P.toPolygon i).im
    · have him_mem : i ∈ upVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hvg : vertGap ≤ (P.toPolygon i).im - q.im := by
        dsimp [vertGap]; rw [dite_eq_left_of_eq_true (eq_true ⟨i, him_mem⟩)]
        exact Finset.inf'_le _ him_mem
      have hδ_le : δ ≤ vertGap / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hq'_im]
    · push Not at hlt; linarith [hq'_im, hδ_pos]
  have hcross_eq : leftRayCrossings P.toPolygon q' = leftRayCrossings P.toPolygon q := by
    dsimp only [leftRayCrossings]
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    set a := P.toPolygon i; set b := P.toPolygon (finRotate n i)
    have hband : ((a.im ≤ q'.im ∧ q'.im < b.im) ∨ (b.im ≤ q'.im ∧ q'.im < a.im)) ↔
        ((a.im ≤ q.im ∧ q.im < b.im) ∨ (b.im ≤ q.im ∧ q.im < a.im)) := by
      have him_lt_iff : ∀ v : Fin n, q.im < (P.toPolygon v).im ↔ q'.im < (P.toPolygon v).im := by
        intro v
        constructor
        · intro hv
          have hv_mem : v ∈ upVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          have hvg : vertGap ≤ (P.toPolygon v).im - q.im := by
            dsimp [vertGap]; rw [dite_eq_left_of_eq_true (eq_true ⟨v, hv_mem⟩)]
            exact Finset.inf'_le _ hv_mem
          have hδ_le : δ ≤ vertGap / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hq'_im]
        · intro hv; linarith [hq'_im, hδ_pos]
      have hle_iff : ∀ v : Fin n, (P.toPolygon v).im ≤ q.im ↔ (P.toPolygon v).im ≤ q'.im := by
        intro v
        rw [← not_lt, ← not_lt, him_lt_iff v]
      rw [hle_iff i, hle_iff (finRotate n i), him_lt_iff i, him_lt_iff (finRotate n i)]
    constructor
    · rintro ⟨hb', hx'⟩
      have hb := hband.mp hb'
      refine ⟨hb, ?_⟩
      have hba : b.im - a.im ≠ 0 := by rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have heg : edgeGap i = |a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re) - q.re| *
          |b.im - a.im| / (2 * (|b.re - a.re| + |b.im - a.im| + 1)) := by
        dsimp [edgeGap]; rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hδ_le : δ ≤ edgeGap i / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right
          (Finset.inf'_le _ (Finset.mem_univ i)) (by norm_num)))
      set xq := a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re)
      set xq' := a.re + (q'.im - a.im) / (b.im - a.im) * (b.re - a.re)
      have hdiff : |xq' - xq| ≤ δ * |b.re - a.re| / |b.im - a.im| := by
        have heq : xq' - xq = δ * (b.re - a.re) / (b.im - a.im) := by
          dsimp [xq', xq]; rw [hq'_im]; field_simp [hba]; ring
        rw [heq, abs_div, abs_mul, abs_of_pos hδ_pos]
      have hxq_ne : xq ≠ q.re := by
        have := hedgeGap_pos i
        rw [heg] at this
        intro h0
        simp [xq, h0] at this
      have hdiff_lt : |xq' - xq| < |xq - q.re| := by
        have hden_pos : 0 < |b.im - a.im| := abs_pos.mpr hba
        have hden2_pos : 0 < 2 * (|b.re - a.re| + |b.im - a.im| + 1) := by positivity
        have hle1 : δ * |b.re - a.re| / |b.im - a.im| ≤
            (edgeGap i / 2) * |b.re - a.re| / |b.im - a.im| := by
          gcongr
        have heq2 : (edgeGap i / 2) * |b.re - a.re| / |b.im - a.im| =
            |xq - q.re| * |b.re - a.re| / (4 * (|b.re - a.re| + |b.im - a.im| + 1)) := by
          rw [heg]; field_simp [ne_of_gt hden_pos]; ring
        have hlt3 : |xq - q.re| * |b.re - a.re| / (4 * (|b.re - a.re| + |b.im - a.im| + 1)) <
            |xq - q.re| := by
          rw [div_lt_iff₀ (by positivity)]
          have hpos_xq : 0 < |xq - q.re| := abs_pos.mpr (sub_ne_zero.mpr hxq_ne)
          nlinarith [abs_nonneg (b.re - a.re), abs_nonneg (b.im - a.im)]
        linarith
      rw [hq'_re] at hx'
      rcases lt_or_gt_of_ne hxq_ne with hlt | hgt
      · exact hlt
      · exfalso
        have h1 : xq - q.re = |xq - q.re| := (abs_of_pos (by linarith)).symm
        have h2 : xq - xq' ≤ |xq' - xq| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
    · rintro ⟨hb, hx⟩
      have hb' := hband.mpr hb
      refine ⟨hb', ?_⟩
      have hba : b.im - a.im ≠ 0 := by rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have heg : edgeGap i = |a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re) - q.re| *
          |b.im - a.im| / (2 * (|b.re - a.re| + |b.im - a.im| + 1)) := by
        dsimp [edgeGap]; rw [dite_eq_left_of_eq_true (eq_true hb)]
      have hδ_le : δ ≤ edgeGap i / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right
          (Finset.inf'_le _ (Finset.mem_univ i)) (by norm_num)))
      set xq := a.re + (q.im - a.im) / (b.im - a.im) * (b.re - a.re)
      set xq' := a.re + (q'.im - a.im) / (b.im - a.im) * (b.re - a.re)
      have hdiff : |xq' - xq| ≤ δ * |b.re - a.re| / |b.im - a.im| := by
        have heq : xq' - xq = δ * (b.re - a.re) / (b.im - a.im) := by
          dsimp [xq', xq]; rw [hq'_im]; field_simp [hba]; ring
        rw [heq, abs_div, abs_mul, abs_of_pos hδ_pos]
      have hden_pos : 0 < |b.im - a.im| := abs_pos.mpr hba
      have hpos_xq : 0 < q.re - xq := by linarith
      have hdiff_lt : |xq' - xq| < q.re - xq := by
        have hle1 : δ * |b.re - a.re| / |b.im - a.im| ≤
            (edgeGap i / 2) * |b.re - a.re| / |b.im - a.im| := by gcongr
        have heq2 : (edgeGap i / 2) * |b.re - a.re| / |b.im - a.im| =
            |xq - q.re| * |b.re - a.re| / (4 * (|b.re - a.re| + |b.im - a.im| + 1)) := by
          rw [heg]; field_simp [ne_of_gt hden_pos]; ring
        have habs_xq : |xq - q.re| = q.re - xq := by
          rw [abs_sub_comm]; exact abs_of_pos hpos_xq
        have hlt3 : |xq - q.re| * |b.re - a.re| / (4 * (|b.re - a.re| + |b.im - a.im| + 1)) <
            q.re - xq := by
          rw [habs_xq, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg (b.re - a.re), abs_nonneg (b.im - a.im)]
        linarith
      rw [hq'_re]
      linarith [le_abs_self (xq' - xq)]
  have hrel_eq : q ∈ polygonRelInterior P ↔ q' ∈ polygonRelInterior P := by
    rw [polygonRelInterior_eq,
      mem_jordanInside_iff_polyWindingNumber_ne_zero P.isSimple hq,
      mem_jordanInside_iff_polyWindingNumber_ne_zero P.isSimple hq'_not_bd]
    have hwn_eq : polyWindingNumber P.toPolygon hq = polyWindingNumber P.toPolygon hq'_not_bd := by
      have : Fact (0 < (n : ℝ)) := ⟨Nat.cast_pos.mpr (Nat.pos_of_neZero n)⟩
      let H : C(unitInterval × AddCircle (n : ℝ), ℂ) :=
        ⟨fun p ↦ P.toPolygon.boundaryParamCircle p.2 -
            ((1 - (p.1 : ℝ)) • q + (p.1 : ℝ) • q'), by
          refine (P.toPolygon.continuous_boundaryParamCircle.comp continuous_snd).sub ?_
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)⟩
      have hH_ne : ∀ p : unitInterval × AddCircle (n : ℝ), H p ≠ 0 := by
        rintro ⟨t, u⟩ h0
        apply hseg_avoid (t : ℝ) t.2
        rw [AffineMap.lineMap_apply_module]
        have hsub := sub_eq_zero.mp h0
        rw [← hsub, ← P.toPolygon.range_boundaryParamCircle]
        exact ⟨u, rfl⟩
      rw [polyWindingNumber_eq, polyWindingNumber_eq]
      exact ContinuousMap.windingNumber_eq_of_homotopy
        (polyShiftedCircle_ne_zero P.toPolygon hq)
        (polyShiftedCircle_ne_zero P.toPolygon hq'_not_bd)
        H hH_ne (fun x ↦ by simp [H]) (fun x ↦ by simp [H])
    rw [hwn_eq]
  rw [hrel_eq, ← hcross_eq]
  exact odd_relInterior_of_ne_im P hq'_not_bd hym

/-- **Constant-workspace point-in-polygon decision theorem (`main.tex:392-398`):** for any
planar simple polygon `P` and point `q ∉ P.toPolygon.boundary ℝ`, `rayCastMachine P.numVertices`
computes `b : Bool` with `b = true ↔ q ∈ polygonRelInterior P` in `P.numVertices + 1` steps using
`O(1)` workspace. -/
theorem rayCastMachine_decides_mem_relInterior (P : PlanarSimplePolygon) {q : ℂ}
    (hq : q ∉ P.toPolygon.boundary ℝ) :
    ∃ b : Bool,
      (rayCastMachine P.numVertices).Executes (P.toPolygon, q) [b] (P.numVertices + 1) ∧
      (b = true ↔ q ∈ polygonRelInterior P) := by
  refine ⟨decide (Odd (leftRayCrossings P.toPolygon q)), rayCastMachine_executes P.toPolygon q, ?_⟩
  rw [decide_eq_true_iff]
  exact (mem_relInterior_iff_odd_leftRayCrossings P hq).symm

end Papers.arxiv_2411_10043

