module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19071.IntervalTree
public import Papers.arxiv_2405_19071.TwoMixtureBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Ceiling-Interval Simulation and `5 / 4` Mixture Payoff Bound

This module formalizes under standard Lean axioms the continuous real soundness of the parallel
ceiling-interval game from Section 4.2 of Lhomme, Catusse, and Brauner (`arXiv:2405.19071v1`).
From the certified granularity-`14` strategy tables `ceilingTree4` and `ceilingTree6`, we construct
two explicit deterministic online algorithms `fiveFourthsDetAlg₁` and `fiveFourthsDetAlg₂` and prove
that on every continuous real instance `I` fitting into `2` unit bins (`FitsInUnitBins 2 I`), their
uniform (`p = 1 / 2`) mixture achieves stretching payoff at most `35 / 28 = 5 / 4`.

## Main declarations

* `Papers.arxiv_2405_19071.JointState`, `Papers.arxiv_2405_19071.jointChooseAux`,
  `Papers.arxiv_2405_19071.jointAdvanceAux`, `Papers.arxiv_2405_19071.jointSimAux`:
  parallel two-algorithm online simulation tracking exact real bin loads together with the
  granularity-`14` offline packing bitmask.
* `Papers.arxiv_2405_19071.fiveFourthsDetAlg₁`, `Papers.arxiv_2405_19071.fiveFourthsDetAlg₂`:
  explicit deterministic component online algorithms for `m = 2` bins.
* `Papers.arxiv_2405_19071.twoMixturePayoff_fiveFourthsDetAlg_le`:
  uniform-mixture (`p = 1 / 2`) stretching payoff bound `≤ 5 / 4` across all valid continuous real
  `FitsInUnitBins 2` instances.

## Source correspondence

* Section 4.2 (`source_2.tex`, lines 672–776): ceiling-interval upper-bound game, lexicographic pair
  symmetry at `p = 1 / 2`, partial-information `4`-tuple pruning, and offline packing reachability.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_19071

private theorem ceil14_item_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ ⌈14 * x⌉₊ ∧ ⌈14 * x⌉₊ ≤ 14 ∧
      ((⌈14 * x⌉₊ - 1 : ℕ) : ℝ) < 14 * x ∧ 14 * x ≤ (⌈14 * x⌉₊ : ℝ) := by
  have h14pos : 0 < 14 * x := by linarith
  have hc1 : 1 ≤ ⌈14 * x⌉₊ := Nat.ceil_pos.mpr h14pos
  have hc14 : ⌈14 * x⌉₊ ≤ 14 := Nat.ceil_le.mpr (by norm_num; linarith)
  have hlt : ((⌈14 * x⌉₊ - 1 : ℕ) : ℝ) < 14 * x := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one h14pos.le]
  exact ⟨hc1, hc14, hlt, Nat.le_ceil _⟩

private theorem ceil14_load_bounds {L : ℝ} (hL : 0 ≤ L) :
    ((⌈14 * L⌉₊ - 1 : ℕ) : ℝ) ≤ 14 * L ∧ 14 * L ≤ (⌈14 * L⌉₊ : ℝ) ∧
      (0 < L → ((⌈14 * L⌉₊ - 1 : ℕ) : ℝ) < 14 * L) := by
  have h14 : 0 ≤ 14 * L := by linarith
  refine ⟨?_, Nat.le_ceil _, fun hpos ↦ ?_⟩
  · rcases eq_or_lt_of_le hL with rfl | hpos
    · simp
    · have hc1 : 1 ≤ ⌈14 * L⌉₊ := Nat.ceil_pos.mpr (by linarith)
      rw [Nat.cast_sub hc1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one h14]
  · have hc1 : 1 ≤ ⌈14 * L⌉₊ := Nat.ceil_pos.mpr (by linarith)
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one h14]

private theorem ceil14_pair_sum_bounds {L0 L1 S : ℝ}
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (hsum : L0 + L1 = S) (hS : 0 < S) :
    (((⌈14 * L0⌉₊ - 1) + (⌈14 * L1⌉₊ - 1) : ℕ) : ℝ) < 14 * S ∧
      14 * S ≤ ((⌈14 * L0⌉₊ + ⌈14 * L1⌉₊ : ℕ) : ℝ) := by
  obtain ⟨h0_lo, h0_hi, h0_pos⟩ := ceil14_load_bounds hL0
  obtain ⟨h1_lo, h1_hi, h1_pos⟩ := ceil14_load_bounds hL1
  push_cast
  refine ⟨?_, by linarith⟩
  rcases lt_or_eq_of_le hL0 with hpos0 | hzero0
  · linarith [h0_pos hpos0]
  · have hpos1 : 0 < L1 := by linarith
    linarith [h1_pos hpos1]

private theorem ceil14_add_mem {L x : ℝ} (hL : 0 ≤ L) (hx0 : 0 < x) :
    let a := ⌈14 * L⌉₊
    let c := ⌈14 * x⌉₊
    ⌈14 * (L + x)⌉₊ ∈ (if a = 0 then [c] else [a + c - 1, a + c]) := by
  dsimp only
  set a := ⌈14 * L⌉₊
  set c := ⌈14 * x⌉₊
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (by linarith)
  have hcx_lo : (c : ℝ) - 1 < 14 * x := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 14 * x)]
  have hcx_hi : 14 * x ≤ (c : ℝ) := Nat.le_ceil _
  by_cases ha0 : a = 0
  · rw [ite_eq_left ha0]
    have hL0 : L = 0 := by
      have hle0 : 14 * L ≤ 0 := Nat.ceil_eq_zero.mp ha0
      linarith
    simp [hL0, c]
  · rw [ite_eq_right ha0]
    have ha1 : 1 ≤ a := by omega
    have haL_lo : (a : ℝ) - 1 < 14 * L := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 14 * L)]
    have haL_hi : 14 * L ≤ (a : ℝ) := Nat.le_ceil _
    set r := ⌈14 * (L + x)⌉₊
    have hr_hi : r ≤ a + c := Nat.ceil_le.mpr (by push_cast; linarith)
    have hr_lo : a + c - 1 ≤ r := by
      have hcast : ((a + c - 2 : ℕ) : ℝ) < (r : ℝ) := by
        have hsub : ((a + c - 2 : ℕ) : ℝ) = (a : ℝ) + (c : ℝ) - 2 := by
          have h2 : 2 ≤ a + c := by omega
          rw [Nat.cast_sub h2]
          push_cast
          ring
        have hr_ge : 14 * (L + x) ≤ (r : ℝ) := Nat.le_ceil _
        linarith
      have hlt_nat : a + c - 2 < r := Nat.cast_lt.mp hcast
      omega
    have hor : r = a + c - 1 ∨ r = a + c := by omega
    simpa using hor

/-- Translates a sorted-pair move `mv ∈ {0, 1}` back to physical bin index `Fin 2`. -/
def chooseBin (ra0 ra1 mv : ℕ) : Fin 2 :=
  if ra1 ≤ ra0 then
    if mv = 0 then 0 else 1
  else
    if mv = 0 then 1 else 0

private theorem chooseBin_stepPair_mem {L0 L1 x : ℝ}
    (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1) (hx0 : 0 < x) (mv : ℕ) :
    let ra0 := ⌈14 * L0⌉₊
    let ra1 := ⌈14 * L1⌉₊
    let c := ⌈14 * x⌉₊
    let pa := sort2 ra0 ra1
    let d := chooseBin ra0 ra1 mv
    let L0' := L0 + if d = 0 then x else 0
    let L1' := L1 + if d = 1 then x else 0
    ∃ p ∈ stepPair pa.1 pa.2 c mv,
      p = (⌈14 * L0'⌉₊, ⌈14 * L1'⌉₊) ∨ p = (⌈14 * L1'⌉₊, ⌈14 * L0'⌉₊) := by
  dsimp only
  set ra0 := ⌈14 * L0⌉₊
  set ra1 := ⌈14 * L1⌉₊
  set c := ⌈14 * x⌉₊
  have hmem0 := ceil14_add_mem hL0 hx0
  have hmem1 := ceil14_add_mem hL1 hx0
  dsimp only at hmem0 hmem1
  by_cases hle : ra1 ≤ ra0
  · have hpa : sort2 ra0 ra1 = (ra0, ra1) := by rw [sort2_eq, ite_eq_left hle]
    rw [hpa]
    by_cases hmv : mv = 0
    · have hd : chooseBin ra0 ra1 mv = 0 := by simp [chooseBin, hle, hmv]
      refine ⟨(⌈14 * (L0 + x)⌉₊, ra1), ?_, ?_⟩
      · simp only [stepPair_def, hmv]
        cases hz : Nat.beq ra0 0
        · have hne : ra0 ≠ 0 := fun h ↦ by simp [h] at hz
          rw [ite_eq_right hne] at hmem0
          simpa using hmem0
        · have heq : ra0 = 0 := Nat.beq_eq.mp hz
          rw [ite_eq_left heq] at hmem0
          simpa using hmem0
      · left
        simp [hd, ra1]
    · have hd : chooseBin ra0 ra1 mv = 1 := by simp [chooseBin, hle, hmv]
      have hmvb : Nat.beq mv 0 = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hmv (Nat.beq_eq.mp ht)
      refine ⟨(ra0, ⌈14 * (L1 + x)⌉₊), ?_, ?_⟩
      · simp only [stepPair_def, hmvb]
        cases hz : Nat.beq ra1 0
        · have hne : ra1 ≠ 0 := fun h ↦ by simp [h] at hz
          rw [ite_eq_right hne] at hmem1
          simpa using hmem1
        · have heq : ra1 = 0 := Nat.beq_eq.mp hz
          rw [ite_eq_left heq] at hmem1
          simpa using hmem1
      · left
        simp [hd, ra0]
  · have hpa : sort2 ra0 ra1 = (ra1, ra0) := by rw [sort2_eq, ite_eq_right hle]
    rw [hpa]
    by_cases hmv : mv = 0
    · have hd : chooseBin ra0 ra1 mv = 1 := by simp [chooseBin, hle, hmv]
      refine ⟨(⌈14 * (L1 + x)⌉₊, ra0), ?_, ?_⟩
      · simp only [stepPair_def, hmv]
        cases hz : Nat.beq ra1 0
        · have hne : ra1 ≠ 0 := fun h ↦ by simp [h] at hz
          rw [ite_eq_right hne] at hmem1
          simpa using hmem1
        · have heq : ra1 = 0 := Nat.beq_eq.mp hz
          rw [ite_eq_left heq] at hmem1
          simpa using hmem1
      · right
        simp [hd, ra0]
    · have hd : chooseBin ra0 ra1 mv = 0 := by simp [chooseBin, hle, hmv]
      have hmvb : Nat.beq mv 0 = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hmv (Nat.beq_eq.mp ht)
      refine ⟨(ra1, ⌈14 * (L0 + x)⌉₊), ?_, ?_⟩
      · simp only [stepPair_def, hmvb]
        cases hz : Nat.beq ra0 0
        · have hne : ra0 ≠ 0 := fun h ↦ by simp [h] at hz
          rw [ite_eq_right hne] at hmem0
          simpa using hmem0
        · have heq : ra0 = 0 := Nat.beq_eq.mp hz
          rw [ite_eq_left heq] at hmem0
          simpa using hmem0
      · right
        simp [hd, ra1]

/-! ### Parallel Online Simulation and Explicit Deterministic Component Algorithms -/

/-- Joint real bin loads and granularity-`14` floor-weight reachability state of the parallel
two-algorithm simulation. -/
structure JointState where
  /-- Current load of bin `0` in the first deterministic algorithm. -/
  l10 : ℝ
  /-- Current load of bin `1` in the first deterministic algorithm. -/
  l11 : ℝ
  /-- Current load of bin `0` in the second deterministic algorithm. -/
  l20 : ℝ
  /-- Current load of bin `1` in the second deterministic algorithm. -/
  l21 : ℝ
  /-- Cumulative granularity-`14` floor weight of positive items seen so far. -/
  sumw : ℕ
  /-- `14`-bit bitmask of reachable offline bin-`0` floor-weight sums in `{0, ..., 13}`. -/
  mask : ℕ

/-- Initial empty-bin joint simulation state `(0, 0, 0, 0, 0, 1)`. -/
def initJointState : JointState :=
  ⟨0, 0, 0, 0, 0, 1⟩

/-- Looks up the packed `28`-bit move table for canonical `4`-tuple `c4` in `t4` then `t6`. -/
def lookupMoves (t4 t6 : CeilingBST) (c4 : ℕ × ℕ × ℕ × ℕ) (sumw mask : ℕ) : ℕ :=
  match t4.lookup (pack4 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2) with
  | some m => m
  | none => (t6.lookup (pack6 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2 sumw mask)).getD 0

/-- Selects one-step bin decisions `(d₁, d₂) : Fin 2 × Fin 2` for item `x` from `t4` and `t6`. -/
noncomputable def jointChooseAux (t4 t6 : CeilingBST) (st : JointState) (x : ℝ) :
    Fin 2 × Fin 2 :=
  if x ≤ 0 then (0, 0)
  else
    let ra0 := min ⌈14 * max st.l10 0⌉₊ 49
    let ra1 := min ⌈14 * max st.l11 0⌉₊ 49
    let rb0 := min ⌈14 * max st.l20 0⌉₊ 49
    let rb1 := min ⌈14 * max st.l21 0⌉₊ 49
    let c := min (max ⌈14 * max x 0⌉₊ 1) 14
    let pa := sort2 ra0 ra1
    let pb := sort2 rb0 rb1
    let mvs := lookupMoves t4 t6 (canon4 ra0 ra1 rb0 rb1) st.sumw st.mask
    let (mFirst, mSecond) := getMoveAt mvs c
    let (mA, mB) := match lexLe pb pa with
      | true => (mFirst, mSecond)
      | false => (mSecond, mFirst)
    (chooseBin ra0 ra1 mA, chooseBin rb0 rb1 mB)

/-- Advances the parallel two-algorithm simulation state by one arriving item `x : ℝ`. -/
noncomputable def jointAdvanceAux (t4 t6 : CeilingBST) (st : JointState)
    (x : ℝ) : JointState :=
  if x ≤ 0 then st
  else
    let dc := jointChooseAux t4 t6 st x
    let c := min (max ⌈14 * max x 0⌉₊ 1) 14
    let w := c - 1
    { l10 := st.l10 + if dc.1 = 0 then x else 0
      l11 := st.l11 + if dc.1 = 1 then x else 0
      l20 := st.l20 + if dc.2 = 0 then x else 0
      l21 := st.l21 + if dc.2 = 1 then x else 0
      sumw := min (st.sumw + w) 28
      mask := nextMask st.sumw st.mask w }

/-- Runs the parallel two-algorithm simulation across an item prefix `I_prev : List ℝ`. -/
noncomputable def jointSimAux (t4 t6 : CeilingBST) (I_prev : List ℝ) : JointState :=
  I_prev.foldl (jointAdvanceAux t4 t6) initJointState

/-- First deterministic online algorithm induced by strategy tables `(t4, t6)`. -/
noncomputable def detAlg₁Aux (t4 t6 : CeilingBST) : DetOnlineAlg ℝ (Fin 2) where
  step I_prev _ r := (jointChooseAux t4 t6 (jointSimAux t4 t6 I_prev) r).1

/-- Second deterministic online algorithm induced by strategy tables `(t4, t6)`. -/
noncomputable def detAlg₂Aux (t4 t6 : CeilingBST) : DetOnlineAlg ℝ (Fin 2) where
  step I_prev _ r := (jointChooseAux t4 t6 (jointSimAux t4 t6 I_prev) r).2

/-- First deterministic online algorithm of the `5 / 4`-competitive uniform mixture in
$\mathcal{M}_2$ for two-bin online bin stretching. -/
noncomputable def fiveFourthsDetAlg₁ : DetOnlineAlg ℝ (Fin 2) :=
  detAlg₁Aux ceilingTree4 ceilingTree6

/-- Second deterministic online algorithm of the `5 / 4`-competitive uniform mixture in
$\mathcal{M}_2$ for two-bin online bin stretching. -/
noncomputable def fiveFourthsDetAlg₂ : DetOnlineAlg ℝ (Fin 2) :=
  detAlg₂Aux ceilingTree4 ceilingTree6

/-! ### Prefix Safety Invariant and `5 / 4` Mixture Payoff Bound -/

private theorem binLoad_take_eq {m : ℕ} (I : List ℝ) (D : List (Fin m))
    (hD : D.length = I.length) (k : ℕ) (hk : k ≤ I.length) (b : Fin m) :
    binLoad (I.take k) (D.take k) b =
      ∑ j : Fin k,
        if D[j.1]'(lt_of_lt_of_le j.2 (by omega)) = b then
          I[j.1]'(lt_of_lt_of_le j.2 hk)
        else 0 := by
  rw [binLoad_def]
  have hl₁ : (I.take k).length = k := List.length_take_of_le hk
  have hl₂ : (D.take k).length = k := List.length_take_of_le (by omega)
  have hmin : min (I.take k).length (D.take k).length = k := by rw [hl₁, hl₂, min_self]
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hmin j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨Fin.cast hmin.symm j, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ ?_)
  simp [List.getElem_take]

private theorem binLoad_take_succ {m : ℕ} (I : List ℝ) (D : List (Fin m))
    (hD : D.length = I.length) (k : ℕ) (hk : k + 1 ≤ I.length) (b : Fin m) :
    binLoad (I.take (k + 1)) (D.take (k + 1)) b =
      binLoad (I.take k) (D.take k) b +
        if D[k]'(by omega) = b then I[k]'(by omega) else 0 := by
  rw [binLoad_take_eq I D hD (k + 1) hk b, binLoad_take_eq I D hD k (Nat.le_of_succ_le hk) b,
    Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, Fin.val_last]

private noncomputable def itemW (x : ℝ) : ℕ :=
  if 0 < x then ⌈14 * x⌉₊ - 1 else 0

private theorem offline_w_sum_le_13 {I : List ℝ} (hnonneg : ∀ x ∈ I, 0 ≤ x)
    {assign : Fin I.length → Fin 2}
    (hbin : ∀ b : Fin 2, (∑ j : Fin I.length, if assign j = b then I[j.1] else 0) ≤ 1)
    (k : ℕ) (hk : k ≤ I.length) (b : Fin 2) :
    (∑ j : Fin k, if assign ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = b then itemW I[j.1] else 0) ≤ 13 := by
  classical
  let P : Finset (Fin k) :=
    Finset.univ.filter fun j ↦ assign ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = b ∧ 0 < I[j.1]
  have hsum_eq :
      (∑ j : Fin k, if assign ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = b then itemW I[j.1] else 0) =
        ∑ j ∈ P, (⌈14 * I[j.1]⌉₊ - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [itemW]
    by_cases ha : assign ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = b <;> by_cases hp : 0 < I[j.1] <;>
      simp [ha, hp]
  rw [hsum_eq]
  rcases P.eq_empty_or_nonempty with hP | hne
  · rw [hP]; simp
  · have hlt_real :
        ((∑ j ∈ P, (⌈14 * I[j.1]⌉₊ - 1) : ℕ) : ℝ) < ∑ j ∈ P, 14 * I[j.1] := by
      rw [Nat.cast_sum]
      refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have h14pos : 0 < 14 * I[j.1] := by linarith [hj.2.2]
      have hc1 : 1 ≤ ⌈14 * I[j.1]⌉₊ := Nat.ceil_pos.mpr h14pos
      rw [Nat.cast_sub hc1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one h14pos.le]
    have hsub_bin :
        (∑ j ∈ P, I[j.1]) ≤ ∑ m : Fin I.length, if assign m = b then I[m.1] else 0 := by
      let emb : Fin k → Fin I.length := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
      have himg :
          (∑ j ∈ P, I[j.1]) =
            ∑ m ∈ P.image emb, (if assign m = b then I[m.1] else 0) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hemb_inj h)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        simp [emb, hj.2.1]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ ?_
      split_ifs
      · exact hnonneg _ (List.getElem_mem _)
      · exact le_rfl
    have h14_le : (∑ j ∈ P, 14 * I[j.1]) ≤ 14 := by
      rw [← Finset.mul_sum]
      linarith [hsub_bin.trans (hbin b)]
    have hcast_lt : ((∑ j ∈ P, (⌈14 * I[j.1]⌉₊ - 1) : ℕ) : ℝ) < (14 : ℝ) :=
      hlt_real.trans_le h14_le
    have hnat_lt : (∑ j ∈ P, (⌈14 * I[j.1]⌉₊ - 1)) < 14 := Nat.cast_lt.mp hcast_lt
    omega


private theorem jointChoice_stepPair_mem
    {l10 l11 l20 l21 x : ℝ} (h10 : 0 ≤ l10) (h11 : 0 ≤ l11) (h20 : 0 ≤ l20) (h21 : 0 ≤ l21)
    (hx : 0 < x) (mvs : ℕ) {d1 d2 : Fin 2}
    (hd : (d1, d2) =
      let pa := sort2 ⌈14 * l10⌉₊ ⌈14 * l11⌉₊
      let pb := sort2 ⌈14 * l20⌉₊ ⌈14 * l21⌉₊
      let c := ⌈14 * x⌉₊
      let (mA, mB) := match lexLe pb pa with
        | true => ((getMoveAt mvs c).1, (getMoveAt mvs c).2)
        | false => ((getMoveAt mvs c).2, (getMoveAt mvs c).1)
      (chooseBin ⌈14 * l10⌉₊ ⌈14 * l11⌉₊ mA, chooseBin ⌈14 * l20⌉₊ ⌈14 * l21⌉₊ mB)) :
    let c4 := canon4 ⌈14 * l10⌉₊ ⌈14 * l11⌉₊ ⌈14 * l20⌉₊ ⌈14 * l21⌉₊
    let c := ⌈14 * x⌉₊
    let ra0' := ⌈14 * (l10 + if d1 = 0 then x else 0)⌉₊
    let ra1' := ⌈14 * (l11 + if d1 = 1 then x else 0)⌉₊
    let rb0' := ⌈14 * (l20 + if d2 = 0 then x else 0)⌉₊
    let rb1' := ⌈14 * (l21 + if d2 = 1 then x else 0)⌉₊
    ∃ p1 ∈ stepPair c4.1 c4.2.1 c (getMoveAt mvs c).1,
      ∃ p2 ∈ stepPair c4.2.2.1 c4.2.2.2 c (getMoveAt mvs c).2,
        canon4 p1.1 p1.2 p2.1 p2.2 = canon4 ra0' ra1' rb0' rb1' ∧
          ((p1.1 + p1.2 = ra0' + ra1' ∧ (p1.1 - 1) + (p1.2 - 1) = (ra0' - 1) + (ra1' - 1) ∧
            p2.1 + p2.2 = rb0' + rb1' ∧ (p2.1 - 1) + (p2.2 - 1) = (rb0' - 1) + (rb1' - 1)) ∨
           (p1.1 + p1.2 = rb0' + rb1' ∧ (p1.1 - 1) + (p1.2 - 1) = (rb0' - 1) + (rb1' - 1) ∧
            p2.1 + p2.2 = ra0' + ra1' ∧
            (p2.1 - 1) + (p2.2 - 1) = (ra0' - 1) + (ra1' - 1))) := by
  dsimp only at hd ⊢
  set ra0 := ⌈14 * l10⌉₊
  set ra1 := ⌈14 * l11⌉₊
  set rb0 := ⌈14 * l20⌉₊
  set rb1 := ⌈14 * l21⌉₊
  set c := ⌈14 * x⌉₊
  set pa := sort2 ra0 ra1
  set pb := sort2 rb0 rb1
  set c4 := canon4 ra0 ra1 rb0 rb1
  set mFirst := (getMoveAt mvs c).1
  set mSecond := (getMoveAt mvs c).2
  set ra0' := ⌈14 * (l10 + if d1 = 0 then x else 0)⌉₊
  set ra1' := ⌈14 * (l11 + if d1 = 1 then x else 0)⌉₊
  set rb0' := ⌈14 * (l20 + if d2 = 0 then x else 0)⌉₊
  set rb1' := ⌈14 * (l21 + if d2 = 1 then x else 0)⌉₊
  cases hlex : lexLe pb pa
  · have hc4_eq : c4 = (pb.1, pb.2, pa.1, pa.2) := by simp [c4, canon4_def, pa, pb, hlex]
    rw [hlex] at hd
    have hd1_eq : d1 = chooseBin ra0 ra1 mSecond := congrArg Prod.fst hd
    have hd2_eq : d2 = chooseBin rb0 rb1 mFirst := congrArg Prod.snd hd
    obtain ⟨p1, hp1_mem, hp1_or⟩ := chooseBin_stepPair_mem h20 h21 hx mFirst
    obtain ⟨p2, hp2_mem, hp2_or⟩ := chooseBin_stepPair_mem h10 h11 hx mSecond
    rw [← hd2_eq] at hp1_or
    rw [← hd1_eq] at hp2_or
    rw [hc4_eq]
    refine ⟨p1, hp1_mem, p2, hp2_mem, ?_, Or.inr ?_⟩
    · have hs1 : sort2 p1.1 p1.2 = sort2 rb0' rb1' := by
        rcases hp1_or with rfl | rfl
        · rfl
        · exact sort2_comm _ _
      have hs2 : sort2 p2.1 p2.2 = sort2 ra0' ra1' := by
        rcases hp2_or with rfl | rfl
        · rfl
        · exact sort2_comm _ _
      exact (canon4_eq_of_sort2_eq hs1 hs2).trans (canon4_swap_pairs _ _ _ _)
    · rcases hp1_or with rfl | rfl <;> rcases hp2_or with rfl | rfl <;>
        exact ⟨by omega, by omega, by omega, by omega⟩
  · have hc4_eq : c4 = (pa.1, pa.2, pb.1, pb.2) := by simp [c4, canon4_def, pa, pb, hlex]
    rw [hlex] at hd
    have hd1_eq : d1 = chooseBin ra0 ra1 mFirst := congrArg Prod.fst hd
    have hd2_eq : d2 = chooseBin rb0 rb1 mSecond := congrArg Prod.snd hd
    obtain ⟨p1, hp1_mem, hp1_or⟩ := chooseBin_stepPair_mem h10 h11 hx mFirst
    obtain ⟨p2, hp2_mem, hp2_or⟩ := chooseBin_stepPair_mem h20 h21 hx mSecond
    rw [← hd1_eq] at hp1_or
    rw [← hd2_eq] at hp2_or
    rw [hc4_eq]
    refine ⟨p1, hp1_mem, p2, hp2_mem, ?_, Or.inl ?_⟩
    · have hs1 : sort2 p1.1 p1.2 = sort2 ra0' ra1' := by
        rcases hp1_or with rfl | rfl
        · rfl
        · exact sort2_comm _ _
      have hs2 : sort2 p2.1 p2.2 = sort2 rb0' rb1' := by
        rcases hp2_or with rfl | rfl
        · rfl
        · exact sort2_comm _ _
      exact canon4_eq_of_sort2_eq hs1 hs2
    · rcases hp1_or with rfl | rfl <;> rcases hp2_or with rfl | rfl <;>
        exact ⟨by omega, by omega, by omega, by omega⟩

private def prefixSum (I : List ℝ) (k : ℕ) (hk : k ≤ I.length) : ℝ :=
  ∑ j : Fin k, I[j.1]'(lt_of_lt_of_le j.2 hk)

private noncomputable def offlineWSum (I : List ℝ) (assign : Fin I.length → Fin 2) (b : Fin 2)
    (k : ℕ) (hk : k ≤ I.length) : ℕ :=
  ∑ j : Fin k, if assign ⟨j.1, lt_of_lt_of_le j.2 hk⟩ = b then itemW I[j.1] else 0

private theorem prefixSum_le_two {I : List ℝ} (hI : FitsInUnitBins 2 I)
    (k : ℕ) (hk : k ≤ I.length) : prefixSum I k hk ≤ 2 := by
  let emb : Fin k → Fin I.length := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have himg : prefixSum I k hk = ∑ m ∈ Finset.univ.image emb, I[m.1] := by
    dsimp [prefixSum]
    rw [Finset.sum_image (fun x _ y _ h ↦ hemb_inj h)]
  have hle_tot : (∑ m ∈ Finset.univ.image emb, I[m.1]) ≤ ∑ m : Fin I.length, I[m.1] :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun m _ _ ↦ hI.1 _ (List.getElem_mem _)
  have htot : (∑ m : Fin I.length, I[m.1]) ≤ (2 : ℕ) := hI.sum_le
  norm_cast at htot
  exact (himg.trans_le hle_tot).trans htot

private def jointPrefixInv (t4 t6 : CeilingBST) (I : List ℝ) (D₁ D₂ : List (Fin 2))
    (assign : Fin I.length → Fin 2) (k : ℕ) (hk : k ≤ I.length) : Prop :=
  let st := jointSimAux t4 t6 (I.take k)
  let c4 := canon4 ⌈14 * st.l10⌉₊ ⌈14 * st.l11⌉₊ ⌈14 * st.l20⌉₊ ⌈14 * st.l21⌉₊
  (st.l10 = binLoad (I.take k) (D₁.take k) 0 ∧
    st.l11 = binLoad (I.take k) (D₁.take k) 1 ∧
    st.l20 = binLoad (I.take k) (D₂.take k) 0 ∧
    st.l21 = binLoad (I.take k) (D₂.take k) 1) ∧
  (0 ≤ st.l10 ∧ 0 ≤ st.l11 ∧ 0 ≤ st.l20 ∧ 0 ≤ st.l21) ∧
  (st.l10 + st.l11 = prefixSum I k hk ∧ st.l20 + st.l21 = prefixSum I k hk) ∧
  st.sumw = offlineWSum I assign 0 k hk + offlineWSum I assign 1 k hk ∧
  (st.mask < 16384 ∧ hasBit st.mask (offlineWSum I assign 0 k hk) = true) ∧
  ((prefixSum I k hk = 0 ∧ st.sumw = 0) ∨
    (0 < prefixSum I k hk ∧ (st.sumw : ℝ) < 14 * prefixSum I k hk)) ∧
  (t4.contains (pack4 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2) = true ∨
    t6.contains (pack6 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2 st.sumw st.mask) = true)

private theorem prefix_invariant_step {t4 t6 : CeilingBST}
    (ht4 : t4.allNodes (checkNode4 t4) = true)
    (ht6 : t6.allNodes (checkNode6 t4 t6) = true)
    {I : List ℝ} (hnonneg : ∀ x ∈ I, 0 ≤ x)
    {assign : Fin I.length → Fin 2}
    (hbin : ∀ b : Fin 2, (∑ j : Fin I.length, if assign j = b then I[j.1] else 0) ≤ 1)
    {k : ℕ} (hk : k + 1 ≤ I.length)
    (ih : jointPrefixInv t4 t6 I ((detAlg₁Aux t4 t6).run I) ((detAlg₂Aux t4 t6).run I)
      assign k (Nat.le_of_succ_le hk)) :
    jointPrefixInv t4 t6 I ((detAlg₁Aux t4 t6).run I) ((detAlg₂Aux t4 t6).run I)
      assign (k + 1) hk := by
  have hk0 : k ≤ I.length := Nat.le_of_succ_le hk
  have hI : FitsInUnitBins 2 I := ⟨hnonneg, assign, hbin⟩
  let D₁ := (detAlg₁Aux t4 t6).run I
  let D₂ := (detAlg₂Aux t4 t6).run I
  have hlen₁ : D₁.length = I.length := (detAlg₁Aux t4 t6).run_length I
  have hlen₂ : D₂.length = I.length := (detAlg₂Aux t4 t6).run_length I
  obtain ⟨hloads, hnn, hsums, hsumw, ⟨hmask_lt, hbit⟩, hSw, htree⟩ := ih
  set st := jointSimAux t4 t6 (I.take k)
  let x := I[k]'hk
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := hI.mem_Icc (List.getElem_mem hk)
  have hst_next : jointSimAux t4 t6 (I.take (k + 1)) = jointAdvanceAux t4 t6 st x := by
    rw [List.take_succ_eq_append_getElem hk, jointSimAux, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    rfl
  have hD₁_k : D₁[k]'(by omega) = (jointChooseAux t4 t6 st x).1 := by
    simpa [D₁, detAlg₁Aux, st, x] using DetOnlineAlg.getElem_run (detAlg₁Aux t4 t6) I k hk
  have hD₂_k : D₂[k]'(by omega) = (jointChooseAux t4 t6 st x).2 := by
    simpa [D₂, detAlg₂Aux, st, x] using DetOnlineAlg.getElem_run (detAlg₂Aux t4 t6) I k hk
  have hS_succ : prefixSum I (k + 1) hk = prefixSum I k hk0 + x := by
    dsimp [prefixSum]; rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last, x]
  have hs0_succ : offlineWSum I assign 0 (k + 1) hk =
      offlineWSum I assign 0 k hk0 + if assign ⟨k, hk⟩ = 0 then itemW x else 0 := by
    dsimp [offlineWSum]; rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last, x]
  have hs1_succ : offlineWSum I assign 1 (k + 1) hk =
      offlineWSum I assign 1 k hk0 + if assign ⟨k, hk⟩ = 1 then itemW x else 0 := by
    dsimp [offlineWSum]; rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last, x]
  unfold jointPrefixInv
  rw [hst_next]
  by_cases hx_le : x ≤ 0
  · have hx0 : x = 0 := le_antisymm hx_le hx_mem.1
    have hadv : jointAdvanceAux t4 t6 st x = st := by simp [jointAdvanceAux, hx_le]
    have hch : jointChooseAux t4 t6 st x = (0, 0) := by simp [jointChooseAux, hx_le]
    have hw0 : itemW x = 0 := by simp [itemW, hx0]
    rw [hadv]
    refine ⟨?_, hnn, ?_, ?_, ?_, ?_, htree⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [binLoad_take_succ I D₁ hlen₁ k hk 0, hD₁_k, hch, ← hloads.1]; simp [x, hx0]
      · rw [binLoad_take_succ I D₁ hlen₁ k hk 1, hD₁_k, hch, ← hloads.2.1]; simp
      · rw [binLoad_take_succ I D₂ hlen₂ k hk 0, hD₂_k, hch, ← hloads.2.2.1]; simp [x, hx0]
      · rw [binLoad_take_succ I D₂ hlen₂ k hk 1, hD₂_k, hch, ← hloads.2.2.2]; simp
    · rw [hS_succ, hx0, add_zero]; exact hsums
    · rw [hs0_succ, hs1_succ, hw0]; simp [hsumw]
    · rw [hs0_succ, hw0]; simp [hbit, hmask_lt]
    · rw [hS_succ, hx0, add_zero]; exact hSw
  · have hx_pos : 0 < x := lt_of_not_ge hx_le
    obtain ⟨hc1, hc14, hcw_lt, _⟩ := ceil14_item_bounds hx_pos hx_mem.2
    set c := ⌈14 * x⌉₊
    set w := c - 1
    have hw_eq : itemW x = w := by simp [itemW, hx_pos, c, w]
    have hc_clamp : min (max ⌈14 * max x 0⌉₊ 1) 14 = c := by
      rw [max_eq_left hx_pos.le, max_eq_left hc1, min_eq_left hc14]
    have hSk_le2 : prefixSum I k hk0 ≤ 2 := prefixSum_le_two hI k hk0
    have hra0_le : ⌈14 * st.l10⌉₊ ≤ 28 :=
      Nat.ceil_le.mpr (by norm_num; linarith [hnn.2.1, hsums.1])
    have hra1_le : ⌈14 * st.l11⌉₊ ≤ 28 :=
      Nat.ceil_le.mpr (by norm_num; linarith [hnn.1, hsums.1])
    have hrb0_le : ⌈14 * st.l20⌉₊ ≤ 28 :=
      Nat.ceil_le.mpr (by norm_num; linarith [hnn.2.2.2, hsums.2])
    have hrb1_le : ⌈14 * st.l21⌉₊ ≤ 28 :=
      Nat.ceil_le.mpr (by norm_num; linarith [hnn.2.2.1, hsums.2])
    have hcl_a0 : min ⌈14 * max st.l10 0⌉₊ 49 = ⌈14 * st.l10⌉₊ := by
      rw [max_eq_left hnn.1]; exact min_eq_left (by omega)
    have hcl_a1 : min ⌈14 * max st.l11 0⌉₊ 49 = ⌈14 * st.l11⌉₊ := by
      rw [max_eq_left hnn.2.1]; exact min_eq_left (by omega)
    have hcl_b0 : min ⌈14 * max st.l20 0⌉₊ 49 = ⌈14 * st.l20⌉₊ := by
      rw [max_eq_left hnn.2.2.1]; exact min_eq_left (by omega)
    have hcl_b1 : min ⌈14 * max st.l21 0⌉₊ 49 = ⌈14 * st.l21⌉₊ := by
      rw [max_eq_left hnn.2.2.2]; exact min_eq_left (by omega)
    set d1 := (jointChooseAux t4 t6 st x).1
    set d2 := (jointChooseAux t4 t6 st x).2
    have hs0_13 : offlineWSum I assign 0 (k + 1) hk ≤ 13 :=
      offline_w_sum_le_13 hnonneg hbin (k + 1) hk 0
    have hs1_13 : offlineWSum I assign 1 (k + 1) hk ≤ 13 :=
      offline_w_sum_le_13 hnonneg hbin (k + 1) hk 1
    have hassign_cases : assign ⟨k, hk⟩ = 0 ∨ assign ⟨k, hk⟩ = 1 := by omega
    have hsumw_next_eq :
        st.sumw + w = offlineWSum I assign 0 (k + 1) hk + offlineWSum I assign 1 (k + 1) hk := by
      rw [hs0_succ, hs1_succ, hw_eq]
      rcases hassign_cases with ha | ha <;> (simp [ha]; omega)
    have hsumw_next_le26 : st.sumw + w ≤ 26 := by omega
    have hadv_eq : jointAdvanceAux t4 t6 st x =
        { l10 := st.l10 + if d1 = 0 then x else 0
          l11 := st.l11 + if d1 = 1 then x else 0
          l20 := st.l20 + if d2 = 0 then x else 0
          l21 := st.l21 + if d2 = 1 then x else 0
          sumw := st.sumw + w
          mask := nextMask st.sumw st.mask w } := by
      simp only [jointAdvanceAux, ite_eq_right hx_le, hc_clamp]
      congr 1
      exact min_eq_left (by omega)
    rw [hadv_eq]
    dsimp only
    have hd1_cases : d1 = 0 ∨ d1 = 1 := by omega
    have hd2_cases : d2 = 0 ∨ d2 = 1 := by omega
    have hnn' :
        0 ≤ (st.l10 + if d1 = 0 then x else 0) ∧
        0 ≤ (st.l11 + if d1 = 1 then x else 0) ∧
        0 ≤ (st.l20 + if d2 = 0 then x else 0) ∧
        0 ≤ (st.l21 + if d2 = 1 then x else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> linarith
    have hsums' :
        (st.l10 + if d1 = 0 then x else 0) + (st.l11 + if d1 = 1 then x else 0) =
          prefixSum I (k + 1) hk ∧
        (st.l20 + if d2 = 0 then x else 0) + (st.l21 + if d2 = 1 then x else 0) =
          prefixSum I (k + 1) hk := by
      rw [hS_succ]
      exact ⟨by rcases hd1_cases with h | h <;> simp [h] <;> linarith [hsums.1],
             by rcases hd2_cases with h | h <;> simp [h] <;> linarith [hsums.2]⟩
    have hbit' :
        hasBit (nextMask st.sumw st.mask w) (offlineWSum I assign 0 (k + 1) hk) = true := by
      refine hasBit_nextMask_of_step hs0_13 hsumw_next_le26 (by omega) hbit ?_
      rw [hs0_succ, hw_eq]
      rcases hassign_cases with ha0 | ha1
      · right; simp [ha0]
      · left; simp [ha1]
    have hSw' :
        0 < prefixSum I (k + 1) hk ∧ ((st.sumw + w : ℕ) : ℝ) < 14 * prefixSum I (k + 1) hk := by
      have hSk_nonneg : 0 ≤ prefixSum I k hk0 := by linarith [hnn.1, hnn.2.1, hsums.1]
      rw [hS_succ, Nat.cast_add]
      refine ⟨by linarith, ?_⟩
      rcases hSw with ⟨hS0, hsw0⟩ | ⟨_, hsw_lt⟩
      · rw [hS0, hsw0]; simp; linarith
      · linarith
    refine ⟨⟨by rw [binLoad_take_succ I D₁ hlen₁ k hk 0, hD₁_k, hloads.1],
             by rw [binLoad_take_succ I D₁ hlen₁ k hk 1, hD₁_k, hloads.2.1],
             by rw [binLoad_take_succ I D₂ hlen₂ k hk 0, hD₂_k, hloads.2.2.1],
             by rw [binLoad_take_succ I D₂ hlen₂ k hk 1, hD₂_k, hloads.2.2.2]⟩,
      hnn', hsums', hsumw_next_eq, ⟨nextMask_lt _ _ _, hbit'⟩, Or.inr hSw', ?_⟩
    set c4 := canon4 ⌈14 * st.l10⌉₊ ⌈14 * st.l11⌉₊ ⌈14 * st.l20⌉₊ ⌈14 * st.l21⌉₊
    have hc4_lt := canon4_lt_64 (a0 := ⌈14 * st.l10⌉₊) (a1 := ⌈14 * st.l11⌉₊)
      (b0 := ⌈14 * st.l20⌉₊) (b1 := ⌈14 * st.l21⌉₊)
      (by omega) (by omega) (by omega) (by omega)
    set mvs := lookupMoves t4 t6 c4 st.sumw st.mask
    have hch_eq : (d1, d2) =
        let pa := sort2 ⌈14 * st.l10⌉₊ ⌈14 * st.l11⌉₊
        let pb := sort2 ⌈14 * st.l20⌉₊ ⌈14 * st.l21⌉₊
        let (mA, mB) := match lexLe pb pa with
          | true => ((getMoveAt mvs c).1, (getMoveAt mvs c).2)
          | false => ((getMoveAt mvs c).2, (getMoveAt mvs c).1)
        (chooseBin ⌈14 * st.l10⌉₊ ⌈14 * st.l11⌉₊ mA,
         chooseBin ⌈14 * st.l20⌉₊ ⌈14 * st.l21⌉₊ mB) := by
      simp only [d1, d2, jointChooseAux, ite_eq_right hx_le, hcl_a0, hcl_a1, hcl_b0, hcl_b1,
        hc_clamp]
      rfl
    obtain ⟨p1, hp1_mem, p2, hp2_mem, hcanon_eq, hsym_sums⟩ :=
      jointChoice_stepPair_mem hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2 hx_pos mvs hch_eq
    have ha_pair := ceil14_pair_sum_bounds hnn'.1 hnn'.2.1 hsums'.1 hSw'.1
    have hb_pair := ceil14_pair_sum_bounds hnn'.2.2.1 hnn'.2.2.2 hsums'.2 hSw'.1
    have hS1_le2 : prefixSum I (k + 1) hk ≤ 2 := prefixSum_le_two hI (k + 1) hk
    set ra0' := ⌈14 * (st.l10 + if d1 = 0 then x else 0)⌉₊
    set ra1' := ⌈14 * (st.l11 + if d1 = 1 then x else 0)⌉₊
    set rb0' := ⌈14 * (st.l20 + if d2 = 0 then x else 0)⌉₊
    set rb1' := ⌈14 * (st.l21 + if d2 = 1 then x else 0)⌉₊
    obtain ⟨hvalid6, hvalid4⟩ := valid6Pos_and_valid4Pos_of_bounds
      (Nat.cast_pos.mp (by linarith [hSw'.1, ha_pair.2] : (0 : ℝ) < ((ra0' + ra1' : ℕ) : ℝ)))
      (Nat.cast_pos.mp (by linarith [hSw'.1, hb_pair.2] : (0 : ℝ) < ((rb0' + rb1' : ℕ) : ℝ)))
      (Nat.cast_lt.mp (by linarith [ha_pair.1] : (((ra0' - 1) + (ra1' - 1) : ℕ) : ℝ) < 28))
      (Nat.cast_lt.mp (by linarith [hb_pair.1] : (((rb0' - 1) + (rb1' - 1) : ℕ) : ℝ) < 28))
      (Nat.cast_lt.mp (ha_pair.1.trans_le ha_pair.2))
      (Nat.cast_lt.mp (ha_pair.1.trans_le hb_pair.2))
      (Nat.cast_lt.mp (hb_pair.1.trans_le ha_pair.2))
      (Nat.cast_lt.mp (hb_pair.1.trans_le hb_pair.2))
      (by omega : st.sumw + w < 28)
      (Nat.cast_lt.mp (hSw'.2.trans_le ha_pair.2))
      (Nat.cast_lt.mp (hSw'.2.trans_le hb_pair.2))
      hsym_sums
    have hc_mem : c ∈ cList14 := mem_cList14_of_bounds hc1 hc14
    have hnmask_ne : nextMask st.sumw st.mask w ≠ 0 := fun hz ↦ by
      rw [hz] at hbit'; simp at hbit'
    cases hl4 : t4.lookup (pack4 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2) with
    | some m4 =>
      have hmvs_eq : mvs = m4 := by simp [mvs, lookupMoves, hl4]
      rw [hmvs_eq] at hp1_mem hp2_mem
      have h4_next := checkNode4_step_ok hc4_lt.2.1 hc4_lt.2.2.1 hc4_lt.2.2.2
        (CeilingBST.allNodes_of_lookup ht4 hl4) hc_mem hp1_mem hp2_mem hvalid4
      dsimp only at h4_next
      rw [hcanon_eq] at h4_next
      exact Or.inl h4_next
    | none =>
      have hc4_false : t4.contains (pack4 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2) = false := by
        rw [CeilingBST.contains_eq_isSome_lookup, hl4]; rfl
      have hc6_true :
          t6.contains (pack6 c4.1 c4.2.1 c4.2.2.1 c4.2.2.2 st.sumw st.mask) = true := by
        rcases htree with h4 | h6
        · rw [hc4_false] at h4; cases h4
        · exact h6
      rw [CeilingBST.contains_eq_isSome_lookup, Option.isSome_iff_exists] at hc6_true
      obtain ⟨m6, hl6⟩ := hc6_true
      have hmvs_eq : mvs = m6 := by simp [mvs, lookupMoves, hl4, hl6]
      rw [hmvs_eq] at hp1_mem hp2_mem
      have h6_next := checkNode6_step_ok hc4_lt.2.1 hc4_lt.2.2.1 hc4_lt.2.2.2
        (by omega : st.sumw < 32) hmask_lt (CeilingBST.allNodes_of_lookup ht6 hl6)
        hc_mem hnmask_ne hp1_mem hp2_mem hvalid6
      dsimp only at h6_next
      rw [hcanon_eq] at h6_next
      exact h6_next

private theorem prefix_invariant_aux {t4 t6 : CeilingBST}
    (ht4 : t4.allNodes (checkNode4 t4) = true)
    (ht6 : t6.allNodes (checkNode6 t4 t6) = true)
    (hroot : t6.contains (pack6 0 0 0 0 0 1) = true)
    {I : List ℝ} (hnonneg : ∀ x ∈ I, 0 ≤ x)
    {assign : Fin I.length → Fin 2}
    (hbin : ∀ b : Fin 2, (∑ j : Fin I.length, if assign j = b then I[j.1] else 0) ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ I.length),
      jointPrefixInv t4 t6 I ((detAlg₁Aux t4 t6).run I) ((detAlg₂Aux t4 t6).run I) assign k hk
  | 0, hk => by
    unfold jointPrefixInv
    have hst0 : jointSimAux t4 t6 (I.take 0) = initJointState := rfl
    rw [hst0]
    dsimp only [initJointState]
    simp only [List.take_zero, binLoad_nil, mul_zero, Nat.ceil_zero]
    have hS0 : prefixSum I 0 hk = 0 := by simp [prefixSum]
    have hs00 : offlineWSum I assign 0 0 hk = 0 := by simp [offlineWSum]
    have hs10 : offlineWSum I assign 1 0 hk = 0 := by simp [offlineWSum]
    rw [hS0, hs00, hs10, canon4_zero]
    exact ⟨⟨trivial, trivial, trivial, trivial⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
      ⟨by ring, by ring⟩, rfl, ⟨by decide, hasBit_one_zero⟩, Or.inl ⟨rfl, trivial⟩, Or.inr hroot⟩
  | k + 1, hk =>
    prefix_invariant_step ht4 ht6 hnonneg hbin hk
      (prefix_invariant_aux ht4 ht6 hroot hnonneg hbin k (Nat.le_of_succ_le hk))

private theorem twoMixturePayoff_detAlgAux_le {t4 t6 : CeilingBST}
    (ht4 : t4.allNodes (checkNode4 t4) = true)
    (ht6 : t6.allNodes (checkNode6 t4 t6) = true)
    (hroot : t6.contains (pack6 0 0 0 0 0 1) = true)
    {I : List ℝ} (hI : FitsInUnitBins 2 I) :
    twoMixturePayoff 2 (1 / 2) (detAlg₁Aux t4 t6) (detAlg₂Aux t4 t6) I ≤ 5 / 4 := by
  obtain ⟨hnonneg, assign, hbin⟩ := hI
  let D₁ := (detAlg₁Aux t4 t6).run I
  let D₂ := (detAlg₂Aux t4 t6).run I
  have hlen₁ : D₁.length = I.length := (detAlg₁Aux t4 t6).run_length I
  have hlen₂ : D₂.length = I.length := (detAlg₂Aux t4 t6).run_length I
  obtain ⟨hloads_f, hnn_f, hsums_f, hsumw_f, ⟨hmask_f, _⟩, _, htree_f⟩ :=
    prefix_invariant_aux ht4 ht6 hroot hnonneg hbin I.length le_rfl
  set stF := jointSimAux t4 t6 (I.take I.length)
  have hS_f : prefixSum I I.length le_rfl ≤ 2 := prefixSum_le_two ⟨hnonneg, assign, hbin⟩ _ le_rfl
  have hra0_f : ⌈14 * stF.l10⌉₊ < 64 := by
    have : ⌈14 * stF.l10⌉₊ ≤ 28 := Nat.ceil_le.mpr (by norm_num; linarith [hnn_f.2.1, hsums_f.1])
    omega
  have hra1_f : ⌈14 * stF.l11⌉₊ < 64 := by
    have : ⌈14 * stF.l11⌉₊ ≤ 28 := Nat.ceil_le.mpr (by norm_num; linarith [hnn_f.1, hsums_f.1])
    omega
  have hrb0_f : ⌈14 * stF.l20⌉₊ < 64 := by
    have : ⌈14 * stF.l20⌉₊ ≤ 28 := Nat.ceil_le.mpr (by norm_num; linarith [hnn_f.2.2.2, hsums_f.2])
    omega
  have hrb1_f : ⌈14 * stF.l21⌉₊ < 64 := by
    have : ⌈14 * stF.l21⌉₊ ≤ 28 := Nat.ceil_le.mpr (by norm_num; linarith [hnn_f.2.2.1, hsums_f.2])
    omega
  have hc4_f := canon4_lt_64 hra0_f hra1_f hrb0_f hrb1_f
  have hs0_f : offlineWSum I assign 0 I.length le_rfl ≤ 13 :=
    offline_w_sum_le_13 hnonneg hbin I.length le_rfl 0
  have hs1_f : offlineWSum I assign 1 I.length le_rfl ≤ 13 :=
    offline_w_sum_le_13 hnonneg hbin I.length le_rfl 1
  have hcap35 : (canon4 ⌈14 * stF.l10⌉₊ ⌈14 * stF.l11⌉₊ ⌈14 * stF.l20⌉₊ ⌈14 * stF.l21⌉₊).1 +
      (canon4 ⌈14 * stF.l10⌉₊ ⌈14 * stF.l11⌉₊ ⌈14 * stF.l20⌉₊ ⌈14 * stF.l21⌉₊).2.2.1 ≤ 35 :=
    tree_inv_implies_cap_aux ht4 ht6 hc4_f.2.1 hc4_f.2.2.1 hc4_f.2.2.2
      (by omega) hmask_f htree_f
  rw [canon4_sum_heads] at hcap35
  rw [List.take_of_length_le le_rfl, List.take_of_length_le hlen₁.le,
    List.take_of_length_le hlen₂.le] at hloads_f
  have hpay₁ : stretchingPayoff 2 I D₁ ≤
      ((max ⌈14 * stF.l10⌉₊ ⌈14 * stF.l11⌉₊ : ℕ) : ℝ) / 14 := by
    refine stretchingPayoff_le (m := 2) fun b ↦ ?_
    fin_cases b <;> dsimp
    · rw [← hloads_f.1, le_div_iff₀ (by norm_num), mul_comm]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    · rw [← hloads_f.2.1, le_div_iff₀ (by norm_num), mul_comm]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hpay₂ : stretchingPayoff 2 I D₂ ≤
      ((max ⌈14 * stF.l20⌉₊ ⌈14 * stF.l21⌉₊ : ℕ) : ℝ) / 14 := by
    refine stretchingPayoff_le (m := 2) fun b ↦ ?_
    fin_cases b <;> dsimp
    · rw [← hloads_f.2.2.1, le_div_iff₀ (by norm_num), mul_comm]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
    · rw [← hloads_f.2.2.2, le_div_iff₀ (by norm_num), mul_comm]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hcapR : ((max ⌈14 * stF.l10⌉₊ ⌈14 * stF.l11⌉₊ : ℕ) : ℝ) +
      ((max ⌈14 * stF.l20⌉₊ ⌈14 * stF.l21⌉₊ : ℕ) : ℝ) ≤ 35 := by
    exact_mod_cast hcap35
  rw [twoMixturePayoff_def]
  change (1 / 2 : ℝ) * stretchingPayoff 2 I D₁ +
    (1 - 1 / 2) * stretchingPayoff 2 I D₂ ≤ 5 / 4
  linarith

/-- For every valid continuous real instance `I` fitting into `2` unit-capacity bins, the uniform
(`p = 1 / 2`) mixture of `fiveFourthsDetAlg₁` and `fiveFourthsDetAlg₂` achieves weighted stretching
payoff at most `5 / 4`. -/
theorem twoMixturePayoff_fiveFourthsDetAlg_le {I : List ℝ} (hI : FitsInUnitBins 2 I) :
    twoMixturePayoff 2 (1 / 2) fiveFourthsDetAlg₁ fiveFourthsDetAlg₂ I ≤ 5 / 4 :=
  twoMixturePayoff_detAlgAux_le ceilingTree4_ok ceilingTree6_ok ceilingTree6_contains_root hI


theorem initJointState_def : initJointState = ⟨0, 0, 0, 0, 0, 1⟩ := by
  rfl

@[simp, grind =]
theorem jointSimAux_nil (t4 t6 : CeilingBST) :
    jointSimAux t4 t6 [] = initJointState := by
  rfl

theorem jointSimAux_append_singleton (t4 t6 : CeilingBST) (l : List ℝ) (x : ℝ) :
    jointSimAux t4 t6 (l ++ [x]) = jointAdvanceAux t4 t6 (jointSimAux t4 t6 l) x := by
  simp [jointSimAux]

@[simp, grind =]
theorem jointChooseAux_of_le_zero (t4 t6 : CeilingBST) (st : JointState) {x : ℝ} (hx : x ≤ 0) :
    jointChooseAux t4 t6 st x = (0, 0) := by
  simp [jointChooseAux, hx]

theorem jointChooseAux_of_not_le_zero (t4 t6 : CeilingBST) (st : JointState) {x : ℝ}
    (hx : ¬ x ≤ 0) :
    jointChooseAux t4 t6 st x =
      let ra0 := min ⌈14 * max st.l10 0⌉₊ 49
      let ra1 := min ⌈14 * max st.l11 0⌉₊ 49
      let rb0 := min ⌈14 * max st.l20 0⌉₊ 49
      let rb1 := min ⌈14 * max st.l21 0⌉₊ 49
      let c := min (max ⌈14 * max x 0⌉₊ 1) 14
      let pa := sort2 ra0 ra1
      let pb := sort2 rb0 rb1
      let mvs := lookupMoves t4 t6 (canon4 ra0 ra1 rb0 rb1) st.sumw st.mask
      let (mFirst, mSecond) := getMoveAt mvs c
      let (mA, mB) := match lexLe pb pa with
        | true => (mFirst, mSecond)
        | false => (mSecond, mFirst)
      (chooseBin ra0 ra1 mA, chooseBin rb0 rb1 mB) := by
  rw [jointChooseAux, ite_eq_right hx]
  rfl

@[simp, grind =]
theorem jointAdvanceAux_of_le_zero (t4 t6 : CeilingBST) (st : JointState) {x : ℝ} (hx : x ≤ 0) :
    jointAdvanceAux t4 t6 st x = st := by
  simp [jointAdvanceAux, hx]

theorem jointAdvanceAux_of_not_le_zero (t4 t6 : CeilingBST) (st : JointState) {x : ℝ}
    (hx : ¬ x ≤ 0) :
    jointAdvanceAux t4 t6 st x =
      let dc := jointChooseAux t4 t6 st x
      let c := min (max ⌈14 * max x 0⌉₊ 1) 14
      let w := c - 1
      { l10 := st.l10 + if dc.1 = 0 then x else 0
        l11 := st.l11 + if dc.1 = 1 then x else 0
        l20 := st.l20 + if dc.2 = 0 then x else 0
        l21 := st.l21 + if dc.2 = 1 then x else 0
        sumw := min (st.sumw + w) 28
        mask := nextMask st.sumw st.mask w } := by
  simp [jointAdvanceAux, hx]

@[simp, grind =]
theorem detAlg₁Aux_step (t4 t6 : CeilingBST) (I_prev : List ℝ) (D_prev : List (Fin 2)) (r : ℝ) :
    (detAlg₁Aux t4 t6).step I_prev D_prev r =
      (jointChooseAux t4 t6 (jointSimAux t4 t6 I_prev) r).1 := by
  rfl

@[simp, grind =]
theorem detAlg₂Aux_step (t4 t6 : CeilingBST) (I_prev : List ℝ) (D_prev : List (Fin 2)) (r : ℝ) :
    (detAlg₂Aux t4 t6).step I_prev D_prev r =
      (jointChooseAux t4 t6 (jointSimAux t4 t6 I_prev) r).2 := by
  rfl

theorem fiveFourthsDetAlg₁_def : fiveFourthsDetAlg₁ = detAlg₁Aux ceilingTree4 ceilingTree6 := by
  rfl

theorem fiveFourthsDetAlg₂_def : fiveFourthsDetAlg₂ = detAlg₂Aux ceilingTree4 ceilingTree6 := by
  rfl

end Papers.arxiv_2405_19071
