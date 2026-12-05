module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Kasper Green Larsen, André
   Nusser, Eva Rotenberg, Yanheng Wang, "Approximating Klee's Measure Problem and a Lower Bound
   for Union Volume Estimation", arXiv:2410.00996, https://arxiv.org/abs/2410.00996. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00996.ContinuousBlowUp
public import Papers.arxiv_2410_00996.DiscreteLowerBound

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Discrete-to-Continuous Reduction and Union Volume Lower Bound (Section 6, Theorem 1)

This module completes Section 6 and Theorem 1 (`thm:lowerbound`) of Bringmann, Larsen, Nusser,
Rotenberg, and Wang (*"Approximating Klee's Measure Problem and a Lower Bound for Union Volume
Estimation"*, `arXiv:2410.00996`, `main-arxiv.tex:145-150, 780-790`), building on the unit-cube
blow-up embedding and continuous query semantics in `ContinuousBlowUp.lean`:

* A `4 q`-query discrete simulation `simContByDisc` of any `q`-query continuous union volume
  algorithm on `N ≥ 2` polygons in `ℝ^2` over `2 ⌊N / 2⌋` equiponderous subsets of `ℤ^2`.
* Exact distributional coupling (`integral_simContByDisc_eq_continuous`) via the Section 6
  blow-up properties.
* **Theorem 1** (`thm_lowerbound`) establishing the `Ω(N / ε²)` query lower bound with explicit
  constant `continuousLowerBoundConst = discreteLowerBoundConst / 12 > 0`.
* An unconditional joint-hypothesis non-vacuity witness (`thm_lowerbound_nonvacuity`) exhibiting
  both two equiponderous axis-aligned polygons in `ℝ^2` and a concrete `57`-query algorithm
  satisfying `SolvesContinuousUnionVolume (Measure.dirac ()) alg (1 / 6)`.

## Main definitions

* `Papers.arxiv_2410_00996.continuousLowerBoundConst`: explicit constant
  `discreteLowerBoundConst / 12 > 0`.

## Main results

* `Papers.arxiv_2410_00996.thm_lowerbound`: **Theorem 1** (`main-arxiv.tex:145-150`).
* `Papers.arxiv_2410_00996.thm_lowerbound_nonvacuity`: joint-hypothesis non-vacuity witness
  in `ℝ^2`.
-/

public section

namespace Papers.arxiv_2410_00996

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

/-! ## Discrete-to-Continuous Query Simulation and Theorem 1 (`thm:lowerbound`) -/

/-- Index padding map `Fin N → Fin (2 * n)` (`n = N / 2`, mapping any extra `2n`-th object to
object `0`). -/
private def padIdx {N n : ℕ} (hn : 1 ≤ n) (idx : Fin N) : Fin (2 * n) :=
  if h : idx.1 < 2 * n then ⟨idx.1, h⟩ else ⟨0, by omega⟩

/-- Borel measurability of `Int.floor : ℝ → ℤ`. -/
private theorem measurable_intFloor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have heq : (Int.floor : ℝ → ℤ) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext x
    simp
  rw [heq]
  exact measurableSet_Ico

/-- Extract a single continuous response for step `t` from the continuous command `cmd`,
uniform cube offset `u_t ∈ [0, 1]^2`, and the 4 discrete responses at sub-steps `4 t .. 4 t + 3`. -/
private noncomputable def decodeContResp {N : ℕ} (cmd : UnionQueryCmd N (Fin 2 → ℝ))
    (ut : Fin 2 → ℝ) (r0 r1 r2 r3 : UnionQueryResp (ℤ × ℤ)) : UnionQueryResp (Fin 2 → ℝ) :=
  match cmd with
  | .askVolume _ =>
      match r0 with
      | .volResp v => .volResp v
      | _ => .volResp 0
  | .askSample _ =>
      match r0 with
      | .sampleResp p => .sampleResp (fun k ↦ (toVec2 p k : ℝ) + ut k)
      | _ => .sampleResp ut
  | .askContains x _ =>
      let bOf (r : UnionQueryResp (ℤ × ℤ)) (dx dy : ℤ) : Bool :=
        match r with
        | .containsResp b =>
            b && @decide (x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy)))
              (Classical.propDecidable _)
        | _ => false
      .containsResp (bOf r0 0 0 || bOf r1 0 1 || bOf r2 1 0 || bOf r3 1 1)

private theorem measurable_decodeContResp {N : ℕ} :
    Measurable fun z :
        ((Fin 2 → ℝ) × (UnionQueryResp (ℤ × ℤ) × UnionQueryResp (ℤ × ℤ) ×
          UnionQueryResp (ℤ × ℤ) × UnionQueryResp (ℤ × ℤ))) × UnionQueryCmd N (Fin 2 → ℝ) ↦
      decodeContResp z.2 z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 := by
  refine measurable_from_prod_unionQueryCmd _ (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
  · -- `askVolume`: extract `v` from `r0`.
    have hvol : Measurable (fun r : UnionQueryResp (ℤ × ℤ) ↦
        match r with
        | .volResp v => (UnionQueryResp.volResp v : UnionQueryResp (Fin 2 → ℝ))
        | _ => .volResp 0) :=
      measurable_from_unionQueryResp _
        (measurable_to_unionQueryResp measurable_inl) measurable_const
    exact hvol.comp (measurable_fst.comp measurable_snd)
  · -- `askSample`: combine `r0` (if `sampleResp p`) with `ut`.
    let extractPt : UnionQueryResp (ℤ × ℤ) → Option (ℤ × ℤ)
      | .sampleResp p => some p
      | _ => none
    let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
    have hex : Measurable extractPt :=
      measurable_from_unionQueryResp _ measurable_const Measurable.of_discrete
    have hcomb : Measurable fun p : (Fin 2 → ℝ) × Option (ℤ × ℤ) ↦
        match p.2 with
        | some q => UnionQueryResp.sampleResp (fun k ↦ (toVec2 q k : ℝ) + p.1 k)
        | none => UnionQueryResp.sampleResp p.1 := by
      refine measurable_from_prod_countable_left fun opt ↦ ?_
      cases opt with
      | none => exact measurable_to_unionQueryResp (measurable_inr.comp measurable_inl)
      | some q =>
          refine measurable_to_unionQueryResp ((measurable_inr.comp measurable_inl).comp ?_)
          exact measurable_pi_iff.mpr fun k ↦ measurable_const.add (measurable_pi_apply k)
    convert hcomb.comp (measurable_fst.prodMk (hex.comp (measurable_fst.comp measurable_snd)))
      using 1
    funext ⟨ut, r0, r1, r2, r3⟩
    cases r0 <;> rfl
  · -- `askContains`: combine `x` and booleans extracted from `r0, r1, r2, r3`.
    let extractBool : UnionQueryResp (ℤ × ℤ) → Bool
      | .containsResp b => b
      | _ => false
    have hbool : Measurable extractBool :=
      measurable_from_unionQueryResp _ measurable_const Measurable.of_discrete
    have hcube (dx dy : ℤ) : Measurable fun x : Fin 2 → ℝ ↦
        @decide (x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy))) (Classical.propDecidable _) := by
      have hset : MeasurableSet {x : Fin 2 → ℝ |
          x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy))} := by
        have hfl0 : Measurable fun x : Fin 2 → ℝ ↦ ⌊x 0⌋ :=
          measurable_intFloor.comp (measurable_pi_apply 0)
        have hfl1 : Measurable fun x : Fin 2 → ℝ ↦ ⌊x 1⌋ :=
          measurable_intFloor.comp (measurable_pi_apply 1)
        have hunion : {x : Fin 2 → ℝ | x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy))} =
            ⋃ a : ℤ, ⋃ b : ℤ, ({x | ⌊x 0⌋ = a} ∩ {x | ⌊x 1⌋ = b}) ∩
              unitCubeAt (toVec2 (a - dx, b - dy)) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨⌊x 0⌋, ⌊x 1⌋, ⟨rfl, rfl⟩, h⟩,
            fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ by rwa [ha, hb]⟩
        rw [hunion]
        exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
          ((hfl0 (MeasurableSet.singleton a)).inter (hfl1 (MeasurableSet.singleton b))).inter
            (measurableSet_unitCubeAt _)
      classical
      have heq : (fun x : Fin 2 → ℝ ↦
          @decide (x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy))) (Classical.propDecidable _)) =
          fun x ↦ if x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy)) then true else false := by
        funext x; by_cases h : x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy)) <;> simp [h]
      rw [heq]
      exact measurable_const.ite hset measurable_const
    let hbit (dx dy : ℤ)
        (sel : ((Fin 2 → ℝ) × (UnionQueryResp (ℤ × ℤ) × UnionQueryResp (ℤ × ℤ) ×
          UnionQueryResp (ℤ × ℤ) × UnionQueryResp (ℤ × ℤ))) × (Fin 2 → ℝ) →
          UnionQueryResp (ℤ × ℤ))
        (hsel : Measurable sel) :
        Measurable fun p ↦
          (extractBool (sel p) &&
            @decide (p.2 ∈ unitCubeAt (toVec2 (⌊p.2 0⌋ - dx, ⌊p.2 1⌋ - dy)))
              (Classical.propDecidable _)) :=
      (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 && b.2)).comp
        ((hbool.comp hsel).prodMk ((hcube dx dy).comp measurable_snd))
    have hb0 := hbit 0 0 (fun p ↦ p.1.2.1)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hb1 := hbit 0 1 (fun p ↦ p.1.2.2.1)
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    have hb2 := hbit 1 0 (fun p ↦ p.1.2.2.2.1)
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst))))
    have hb3 := hbit 1 1 (fun p ↦ p.1.2.2.2.2)
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_fst))))
    have hall : Measurable fun p :
        ((Fin 2 → ℝ) × (UnionQueryResp (ℤ × ℤ) × UnionQueryResp (ℤ × ℤ) ×
          UnionQueryResp (ℤ × ℤ) × UnionQueryResp (ℤ × ℤ))) × (Fin 2 → ℝ) ↦
        (extractBool p.1.2.1 &&
          @decide (p.2 ∈ unitCubeAt (toVec2 (⌊p.2 0⌋ - 0, ⌊p.2 1⌋ - 0)))
            (Classical.propDecidable _)) ||
        (extractBool p.1.2.2.1 &&
          @decide (p.2 ∈ unitCubeAt (toVec2 (⌊p.2 0⌋ - 0, ⌊p.2 1⌋ - 1)))
            (Classical.propDecidable _)) ||
        (extractBool p.1.2.2.2.1 &&
          @decide (p.2 ∈ unitCubeAt (toVec2 (⌊p.2 0⌋ - 1, ⌊p.2 1⌋ - 0)))
            (Classical.propDecidable _)) ||
        (extractBool p.1.2.2.2.2 &&
          @decide (p.2 ∈ unitCubeAt (toVec2 (⌊p.2 0⌋ - 1, ⌊p.2 1⌋ - 1)))
            (Classical.propDecidable _)) :=
      (Measurable.of_discrete (f := fun b : Bool × Bool × Bool × Bool ↦
        b.1 || b.2.1 || b.2.2.1 || b.2.2.2)).comp (hb0.prodMk (hb1.prodMk (hb2.prodMk hb3)))
    refine measurable_to_unionQueryResp ((measurable_inr.comp measurable_inr).comp ?_)
    have heq_b : ∀ (r : UnionQueryResp (ℤ × ℤ)) (x : Fin 2 → ℝ) (dx dy : ℤ),
        (match r with
          | .containsResp b =>
              b && @decide (x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy)))
                (Classical.propDecidable _)
          | _ => false) =
        (extractBool r &&
          @decide (x ∈ unitCubeAt (toVec2 (⌊x 0⌋ - dx, ⌊x 1⌋ - dy)))
            (Classical.propDecidable _)) := by
      intro r x dx dy; cases r <;> rfl
    convert hall using 1
    funext p
    simp only [heq_b]

/-- Inductively reconstruct the first `t ≤ q` continuous responses from `(ω, u)` and the first
`4 * t` discrete responses. -/
private noncomputable def reconstructContPrefix {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q)
    (ω : Ω) (u : Fin q → Fin 2 → ℝ) :
    (t : ℕ) → t ≤ q → (Fin (4 * t) → UnionQueryResp (ℤ × ℤ)) →
      (Fin t → UnionQueryResp (Fin 2 → ℝ))
  | 0, _, _ => Fin.elim0
  | t + 1, ht, discResps =>
      let prev := reconstructContPrefix alg ω u t (Nat.le_of_succ_le ht)
        (fun j ↦ discResps ⟨j.1, by omega⟩)
      let cmd := alg.step ⟨t, ht⟩ (ω, prev)
      let r0 := discResps ⟨4 * t, by omega⟩
      let r1 := discResps ⟨4 * t + 1, by omega⟩
      let r2 := discResps ⟨4 * t + 2, by omega⟩
      let r3 := discResps ⟨4 * t + 3, by omega⟩
      Fin.snoc prev (decodeContResp cmd (u ⟨t, ht⟩) r0 r1 r2 r3)

private theorem measurable_reconstructContPrefix {Ω : Type*} [MeasurableSpace Ω] {N q : ℕ}
    (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q) :
    ∀ (t : ℕ) (ht : t ≤ q),
      Measurable fun p : (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * t) → UnionQueryResp (ℤ × ℤ)) ↦
        reconstructContPrefix alg p.1.1 p.1.2 t ht p.2
  | 0, _ => measurable_const
  | t + 1, ht => by
      have hprev_raw := measurable_reconstructContPrefix alg t (Nat.le_of_succ_le ht)
      have htrunc : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          (p.1, fun j : Fin (4 * t) ↦ p.2 ⟨j.1, by omega⟩) :=
        measurable_fst.prodMk
          (Measurable.of_eval fun j ↦
            (measurable_pi_apply (⟨j.1, by omega⟩ : Fin (4 * (t + 1)))).comp measurable_snd)
      have hprev := hprev_raw.comp htrunc
      have hcmd : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          alg.step ⟨t, ht⟩ (p.1.1, reconstructContPrefix alg p.1.1 p.1.2 t (Nat.le_of_succ_le ht)
            (fun j ↦ p.2 ⟨j.1, by omega⟩)) :=
        (alg.measurable_step ⟨t, ht⟩).comp ((measurable_fst.comp measurable_fst).prodMk hprev)
      have hut : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          p.1.2 ⟨t, ht⟩ :=
        (measurable_pi_apply (⟨t, ht⟩ : Fin q)).comp (measurable_snd.comp measurable_fst)
      have hr0 : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          p.2 ⟨4 * t, by omega⟩ :=
        (measurable_pi_apply (⟨4 * t, by omega⟩ : Fin (4 * (t + 1)))).comp measurable_snd
      have hr1 : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          p.2 ⟨4 * t + 1, by omega⟩ :=
        (measurable_pi_apply (⟨4 * t + 1, by omega⟩ : Fin (4 * (t + 1)))).comp measurable_snd
      have hr2 : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          p.2 ⟨4 * t + 2, by omega⟩ :=
        (measurable_pi_apply (⟨4 * t + 2, by omega⟩ : Fin (4 * (t + 1)))).comp measurable_snd
      have hr3 : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          p.2 ⟨4 * t + 3, by omega⟩ :=
        (measurable_pi_apply (⟨4 * t + 3, by omega⟩ : Fin (4 * (t + 1)))).comp measurable_snd
      have hresp : Measurable fun p :
          (Ω × (Fin q → Fin 2 → ℝ)) × (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
          decodeContResp (alg.step ⟨t, ht⟩ (p.1.1, reconstructContPrefix alg p.1.1 p.1.2 t
            (Nat.le_of_succ_le ht) (fun j ↦ p.2 ⟨j.1, by omega⟩)))
            (p.1.2 ⟨t, ht⟩) (p.2 ⟨4 * t, by omega⟩) (p.2 ⟨4 * t + 1, by omega⟩)
            (p.2 ⟨4 * t + 2, by omega⟩) (p.2 ⟨4 * t + 3, by omega⟩) :=
        measurable_decodeContResp.comp
          ((hut.prodMk (hr0.prodMk (hr1.prodMk (hr2.prodMk hr3)))).prodMk hcmd)
      refine Measurable.of_eval fun j ↦ ?_
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [reconstructContPrefix, Fin.snoc_last] using hresp
      · have heq : (fun p : (Ω × (Fin q → Fin 2 → ℝ)) ×
              (Fin (4 * (t + 1)) → UnionQueryResp (ℤ × ℤ)) ↦
            reconstructContPrefix alg p.1.1 p.1.2 (t + 1) ht p.2 i.castSucc) =
            fun p ↦ reconstructContPrefix alg p.1.1 p.1.2 t (Nat.le_of_succ_le ht)
              (fun j ↦ p.2 ⟨j.1, by omega⟩) i := by
          funext p; simp only [reconstructContPrefix, Fin.snoc_castSucc]
        rw [heq]
        exact (measurable_pi_apply i).comp hprev

/-- Translate a continuous query `cmd` and sub-step `s ∈ {0, 1, 2, 3}` into the corresponding
discrete query on `2 * n` objects. -/
private noncomputable def translateCmd {N n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    UnionQueryCmd N (Fin 2 → ℝ) → UnionQueryCmd (2 * n) (ℤ × ℤ)
  | .askVolume idx => .askVolume (padIdx hn idx)
  | .askSample idx => if s = 0 then .askSample (padIdx hn idx) else .askVolume (padIdx hn idx)
  | .askContains x idx =>
      .askContains (⌊x 0⌋ - ((s / 2 : ℕ) : ℤ), ⌊x 1⌋ - ((s % 2 : ℕ) : ℤ)) (padIdx hn idx)

private theorem measurable_translateCmd {N n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    Measurable (translateCmd (N := N) hn s) := by
  refine measurable_from_unionQueryCmd _ fun idx ↦ ?_
  have hfl0 : Measurable fun x : Fin 2 → ℝ ↦ ⌊x 0⌋ - ((s / 2 : ℕ) : ℤ) :=
    (measurable_intFloor.comp (measurable_pi_apply 0)).sub measurable_const
  have hfl1 : Measurable fun x : Fin 2 → ℝ ↦ ⌊x 1⌋ - ((s % 2 : ℕ) : ℤ) :=
    (measurable_intFloor.comp (measurable_pi_apply 1)).sub measurable_const
  refine measurable_to_unionQueryCmd ?_
  let _ : MeasurableSpace (Fin (2 * n)) := ⊤
  exact (measurable_inr.comp measurable_inr).comp ((hfl0.prodMk hfl1).prodMk measurable_const)

/-- `4 q`-query discrete simulation of a `q`-query continuous union volume algorithm `alg` on
`N ≥ 2` objects (`n = N / 2`). -/
private noncomputable def simContByDisc {Ω : Type*} [MeasurableSpace Ω] {N n q : ℕ} (hn : 1 ≤ n)
    (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q) :
    RandomizedUnionQueryAlg (Ω × (Fin q → Fin 2 → ℝ)) (2 * n) (ℤ × ℤ) (4 * q) where
  step m p :=
    let t := m.1 / 4
    let s := m.1 % 4
    have htq : t < q := by omega
    have h4t : 4 * t ≤ m.1 := by omega
    let prev := reconstructContPrefix alg p.1.1 p.1.2 t (Nat.le_of_lt htq)
      (fun j ↦ p.2 ⟨j.1, lt_of_lt_of_le j.2 h4t⟩)
    translateCmd hn s (alg.step ⟨t, htq⟩ (p.1.1, prev))
  measurable_step m := by
    let t := m.1 / 4
    let s := m.1 % 4
    have htq : t < q := by omega
    have h4t : 4 * t ≤ m.1 := by omega
    have htrunc : Measurable fun p :
        (Ω × (Fin q → Fin 2 → ℝ)) × (Fin m.1 → UnionQueryResp (ℤ × ℤ)) ↦
        (p.1, fun j : Fin (4 * t) ↦ p.2 ⟨j.1, lt_of_lt_of_le j.2 h4t⟩) :=
      measurable_fst.prodMk
        (Measurable.of_eval fun j ↦
          (measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.2 h4t⟩ : Fin m.1)).comp measurable_snd)
    have hprev := (measurable_reconstructContPrefix alg t (Nat.le_of_lt htq)).comp htrunc
    have hcmd := (alg.measurable_step ⟨t, htq⟩).comp
      ((measurable_fst.comp measurable_fst).prodMk hprev)
    exact (measurable_translateCmd hn s).comp hcmd
  finish p := alg.finish (p.1.1, reconstructContPrefix alg p.1.1 p.1.2 q le_rfl p.2)
  measurable_finish :=
    alg.measurable_finish.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_reconstructContPrefix alg q le_rfl))

/-- Unit-square offset measure `Unif(0, 1)^2` on `Fin 2 → ℝ`. -/
private noncomputable def unitSquareMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1

private instance instIsProbabilityMeasure_unitSquareMeasure :
    IsProbabilityMeasure unitSquareMeasure := by
  unfold unitSquareMeasure; infer_instance

/-- Exact step-by-step reconstruction identity for `simContByDisc` over 4 discrete sub-steps. -/
private theorem reconstructContPrefix_simContByDisc_succ {Ω : Type*} [MeasurableSpace Ω]
    {N n q : ℕ} (hn : 1 ≤ n) (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q)
    (O : Fin (2 * n) → Finset (ℤ × ℤ)) (ω : Ω) (u : Fin q → Fin 2 → ℝ)
    (draws : DiscreteSampleDraw O (4 * q)) {k : ℕ} (hk : k + 1 ≤ q) :
    let O_cont : Fin N → Set (Fin 2 → ℝ) := fun idx ↦ blowUp2D (O (padIdx hn idx))
    let discResps (m : ℕ) (hm : m ≤ 4 * q) : Fin m → UnionQueryResp (ℤ × ℤ) :=
      discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws m hm
    let prev := reconstructContPrefix alg ω u k (Nat.le_of_succ_le hk)
      (discResps (4 * k) (by omega))
    reconstructContPrefix alg ω u (k + 1) hk (discResps (4 * (k + 1)) (by omega)) =
      Fin.snoc prev
        (match alg.step ⟨k, hk⟩ (ω, prev) with
        | .askVolume idx => .volResp (volume (O_cont idx)).toReal
        | .askSample idx =>
            let p := (draws ⟨4 * k, by omega⟩ (padIdx hn idx)).1
            .sampleResp (fun c ↦ (toVec2 p c : ℝ) + u ⟨k, hk⟩ c)
        | .askContains x idx =>
            .containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))) := by
  intro O_cont discResps prev
  -- Prefix consistency of `discreteExecPrefix`: shorter prefixes agree with longer ones.
  have hpref_eq : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 4 * q) (j : Fin a),
      discResps b hb ⟨j.1, lt_of_lt_of_le j.2 hab⟩ = discResps a (hab.trans hb) j := by
    intro a b hab hb
    suffices hgen : ∀ (d : ℕ) (hd : a + d ≤ 4 * q) (j : Fin a),
        discResps (a + d) hd ⟨j.1, by omega⟩ =
          discResps a (Nat.le_trans (Nat.le_add_right a d) hd) j by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact hgen d hb
    intro d
    induction d with
    | zero => intro _ j; rfl
    | succ d ih =>
        intro hd j
        have hstep : discResps (a + d + 1) hd ⟨j.1, by omega⟩ =
            discResps (a + d) (Nat.le_of_succ_le hd) ⟨j.1, by omega⟩ := by
          change discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (a + d + 1) hd
              (⟨j.1, by omega⟩ : Fin (a + d)).castSucc = _
          simp only [discreteExecPrefix_succ, Fin.snoc_castSucc]
          rfl
        exact hstep.trans (ih (Nat.le_of_succ_le hd) j)
  have htrunc_eq : (fun j : Fin (4 * k) ↦ discResps (4 * (k + 1)) (by omega) ⟨j.1, by omega⟩) =
      discResps (4 * k) (by omega) := funext fun j ↦ hpref_eq (4 * k) (4 * (k + 1)) (by omega) _ j
  have hsub_resp (s : ℕ) (hs : s < 4) :
      discResps (4 * (k + 1)) (by omega) ⟨4 * k + s, by omega⟩ =
        discreteAnswerCmd O (draws ⟨4 * k + s, by omega⟩)
          (translateCmd hn s (alg.step ⟨k, hk⟩ (ω, prev))) := by
    have h1 := hpref_eq (4 * k + s + 1) (4 * (k + 1)) (by omega) (by omega) ⟨4 * k + s, by omega⟩
    rw [h1]
    change discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * k + s + 1) (by omega)
        (Fin.last (4 * k + s)) = _
    simp only [discreteExecPrefix_succ, Fin.snoc_last]
    congr 1
    have hdiv : (4 * k + s) / 4 = k := by omega
    have hmod : (4 * k + s) % 4 = s := by omega
    have hstep_arg :
        alg.step ⟨(4 * k + s) / 4, by omega⟩
          (ω, reconstructContPrefix alg ω u ((4 * k + s) / 4) (by omega)
            (fun j : Fin (4 * ((4 * k + s) / 4)) ↦
              discResps (4 * k + s) (by omega) ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩)) =
        alg.step ⟨k, hk⟩ (ω, prev) := by
      have heq_rec : ∀ (t : ℕ) (ht : t < q) (htk : t = k) (h4t : 4 * t ≤ 4 * k + s),
          alg.step ⟨t, ht⟩ (ω, reconstructContPrefix alg ω u t (Nat.le_of_lt ht)
            (fun j : Fin (4 * t) ↦
              discResps (4 * k + s) (by omega) ⟨j.1, lt_of_lt_of_le j.2 h4t⟩)) =
          alg.step ⟨k, hk⟩ (ω, prev) := by
        intro t ht htk h4t
        subst htk
        congr 3
        funext j
        exact hpref_eq (4 * t) (4 * t + s) (by omega) (by omega) j
      exact heq_rec ((4 * k + s) / 4) (by omega) hdiv (by omega)
    change translateCmd hn ((4 * k + s) % 4)
        (alg.step ⟨(4 * k + s) / 4, by omega⟩
          (ω, reconstructContPrefix alg ω u ((4 * k + s) / 4) (by omega)
            (fun j : Fin (4 * ((4 * k + s) / 4)) ↦
              discResps (4 * k + s) (by omega) ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩))) = _
    rw [hmod, hstep_arg]
  simp only [reconstructContPrefix, htrunc_eq]
  congr 1
  have hsub0 : discResps (4 * (k + 1)) (by omega) ⟨4 * k, by omega⟩ =
      discreteAnswerCmd O (draws ⟨4 * k, by omega⟩)
        (translateCmd hn 0 (alg.step ⟨k, hk⟩ (ω, prev))) := hsub_resp 0 (by omega)
  rw [hsub0, hsub_resp 1 (by omega), hsub_resp 2 (by omega), hsub_resp 3 (by omega)]
  cases alg.step ⟨k, hk⟩ (ω, prev) with
  | askVolume idx =>
      simp only [translateCmd, discreteAnswerCmd_askVolume, decodeContResp, O_cont, volume_blowUp2D,
        ENNReal.toReal_natCast]
  | askSample idx =>
      simp only [translateCmd, ↓reduceIte, discreteAnswerCmd_askSample, decodeContResp]
  | askContains x idx =>
      classical
      simp only [translateCmd, discreteAnswerCmd_askContains, decodeContResp, O_cont]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_blowUp2D_iff_four]
      constructor
      · rintro (((h0 | h1) | h2) | h3)
        · exact ⟨⟨0, by omega⟩, by simpa using h0⟩
        · exact ⟨⟨1, by omega⟩, by simpa using h1⟩
        · exact ⟨⟨2, by omega⟩, by simpa using h2⟩
        · exact ⟨⟨3, by omega⟩, by simpa using h3⟩
      · rintro ⟨s, hs⟩
        fin_cases s
        · exact Or.inl (Or.inl (Or.inl (by simpa using hs)))
        · exact Or.inl (Or.inl (Or.inr (by simpa using hs)))
        · exact Or.inl (Or.inr (by simpa using hs))
        · exact Or.inr (by simpa using hs)

/-- Key discrete-to-continuous distribution coupling: for fixed `ω`, integrating any bounded
measurable function `F` of the first `k ≤ q` reconstructed continuous responses under
`simContByDisc` equals integrating `F` of `continuousExecPrefix` under
`continuousSampleMeasure O_cont q`. -/
private theorem integral_simContByDisc_eq_continuous {Ω : Type*} [MeasurableSpace Ω]
    {N n q : ℕ} (hn : 1 ≤ n) (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q)
    (O : Fin (2 * n) → Finset (ℤ × ℤ)) (hO_ne : ∀ j, (O j).Nonempty) (ω : Ω) :
    let O_cont : Fin N → Set (Fin 2 → ℝ) := fun idx ↦ blowUp2D (O (padIdx hn idx))
    let μU : Measure (Fin q → Fin 2 → ℝ) := Measure.pi fun _ : Fin q ↦ unitSquareMeasure
    ∀ (k : ℕ) (hk : k ≤ q) (F : (Fin k → UnionQueryResp (Fin 2 → ℝ)) → ℝ),
      Measurable F → (∀ r, |F r| ≤ 1) →
      ∫ u : Fin q → Fin 2 → ℝ,
        (∑ draws : DiscreteSampleDraw O (4 * q),
          F (reconstructContPrefix alg ω u k hk
            (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * k) (by omega)))) /
          (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂μU =
      ∫ contDraws : ContinuousSampleDraw 2 N q,
        F (continuousExecPrefix alg O_cont ω contDraws k hk) ∂(continuousSampleMeasure O_cont q)
          := by
  intro O_cont μU
  have hO_cont_meas : ∀ idx : Fin N, MeasurableSet (O_cont idx) := fun idx ↦
    measurableSet_blowUp2D _
  have hO_cont_prob : ∀ idx : Fin N, IsProbabilityMeasure (uniformOnSet (O_cont idx)) :=
    fun idx ↦ by
    refine isProbabilityMeasure_uniformOnSet ?_ ?_
    · rw [volume_blowUp2D]; exact Nat.cast_pos.mpr (hO_ne _).card_pos
    · rw [volume_blowUp2D]; exact ENNReal.natCast_lt_top _
  have : IsProbabilityMeasure (continuousSampleMeasure O_cont q) := by
    rw [continuousSampleMeasure_eq]; infer_instance
  have : Nonempty (DiscreteSampleDraw O (4 * q)) :=
    ⟨fun _ j ↦ ⟨(hO_ne j).choose, (hO_ne j).choose_spec⟩⟩
  intro k
  induction k with
  | zero =>
      intro hk F _ _
      have hcard : (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hL : ∀ u : Fin q → Fin 2 → ℝ,
          (∑ draws : DiscreteSampleDraw O (4 * q),
            F (reconstructContPrefix alg ω u 0 hk
              (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws 0 (by omega)))) /
            (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) = F Fin.elim0 := fun _ ↦ by
        simp only [reconstructContPrefix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hcard
      have hR : ∀ contDraws : ContinuousSampleDraw 2 N q,
          F (continuousExecPrefix alg O_cont ω contDraws 0 hk) = F Fin.elim0 := fun _ ↦ by
        rw [continuousExecPrefix_zero]
      simp_rw [hL, hR, integral_const, probReal_univ]
  | succ k ih =>
      intro hk F hF_meas hF_bd
      have hk_le : k ≤ q := Nat.le_of_succ_le hk
      let t0 : Fin q := ⟨k, hk⟩
      -- Define the 1-step conditional expectation `G(prev)`.
      let G : (Fin k → UnionQueryResp (Fin 2 → ℝ)) → ℝ := fun prev ↦
        match alg.step t0 (ω, prev) with
        | .askVolume idx => F (Fin.snoc prev (.volResp (volume (O_cont idx)).toReal))
        | .askContains x idx =>
            F (Fin.snoc prev (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
        | .askSample idx =>
            ∫ pt : Fin 2 → ℝ, F (Fin.snoc prev (.sampleResp pt)) ∂(uniformOnSet (O_cont idx))
      have hsnoc_meas :
          ∀ (respFn : (Fin k → UnionQueryResp (Fin 2 → ℝ)) → UnionQueryResp (Fin 2 → ℝ)),
            Measurable respFn →
            Measurable fun prev : Fin k → UnionQueryResp (Fin 2 → ℝ) ↦
              (Fin.snoc prev (respFn prev) : Fin (k + 1) → UnionQueryResp (Fin 2 → ℝ)) := by
        intro respFn hr
        refine Measurable.of_eval fun j ↦ ?_
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa only [Fin.snoc_last] using hr
        · simpa only [Fin.snoc_castSucc] using measurable_pi_apply i
      have hG_meas : Measurable G := by
        have hstep : Measurable fun prev : Fin k → UnionQueryResp (Fin 2 → ℝ) ↦
            (prev, alg.step t0 (ω, prev)) :=
          measurable_id.prodMk
            ((alg.measurable_step t0).comp (measurable_const.prodMk measurable_id))
        have hfn : Measurable fun z : (Fin k → UnionQueryResp (Fin 2 → ℝ)) ×
            UnionQueryCmd N (Fin 2 → ℝ) ↦
            match z.2 with
            | .askVolume idx => F (Fin.snoc z.1 (.volResp (volume (O_cont idx)).toReal))
            | .askContains x idx =>
                F (Fin.snoc z.1
                  (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
            | .askSample idx =>
                ∫ pt : Fin 2 → ℝ, F (Fin.snoc z.1 (.sampleResp pt))
                  ∂(uniformOnSet (O_cont idx)) := by
          refine measurable_from_prod_unionQueryCmd _ (fun idx ↦ ?_) (fun idx ↦ ?_) (fun idx ↦ ?_)
          · exact hF_meas.comp (hsnoc_meas _ measurable_const)
          · have hjoint : Measurable fun q : (Fin k → UnionQueryResp (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦
                F (Fin.snoc q.1 (.sampleResp q.2)) := by
              refine hF_meas.comp (Measurable.of_eval fun j ↦ ?_)
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · simpa only [Fin.snoc_last] using
                  (measurable_to_unionQueryResp
                    ((measurable_inr.comp measurable_inl).comp measurable_snd))
              · simpa only [Fin.snoc_castSucc, Function.comp_def] using
                  (measurable_pi_apply i).comp measurable_fst
            exact (hjoint.stronglyMeasurable.integral_prod_right').measurable
          · have hdec : Measurable fun q : (Fin k → UnionQueryResp (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦
                @decide (q.2 ∈ O_cont idx) (Classical.propDecidable _) := by
              classical
              have hset : MeasurableSet {q : (Fin k → UnionQueryResp (Fin 2 → ℝ)) × (Fin 2 → ℝ) |
                  q.2 ∈ O_cont idx} := (hO_cont_meas idx).preimage measurable_snd
              have heq : (fun q : (Fin k → UnionQueryResp (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦
                  @decide (q.2 ∈ O_cont idx) (Classical.propDecidable _)) =
                  fun q ↦ if q.2 ∈ O_cont idx then true else false := by
                funext q; by_cases h : q.2 ∈ O_cont idx <;> simp [h]
              rw [heq]; exact measurable_const.ite hset measurable_const
            have hsnoc_c : Measurable fun q : (Fin k → UnionQueryResp (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦
                (Fin.snoc q.1 (UnionQueryResp.containsResp
                  (@decide (q.2 ∈ O_cont idx) (Classical.propDecidable _))) :
                  Fin (k + 1) → UnionQueryResp (Fin 2 → ℝ)) := by
              refine Measurable.of_eval fun j ↦ ?_
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · simpa only [Fin.snoc_last] using
                  (measurable_to_unionQueryResp ((measurable_inr.comp measurable_inr).comp hdec))
              · simpa only [Fin.snoc_castSucc, Function.comp_def] using
                  (measurable_pi_apply i).comp measurable_fst
            exact hF_meas.comp hsnoc_c
        exact hfn.comp hstep
      have hG_bd : ∀ prev, |G prev| ≤ 1 := by
        intro prev
        dsimp only [G]
        cases alg.step t0 (ω, prev) with
        | askVolume idx => exact hF_bd _
        | askContains x idx => exact hF_bd _
        | askSample idx =>
            have hint : Integrable (fun pt : Fin 2 → ℝ ↦ F (Fin.snoc prev (.sampleResp pt)))
                (uniformOnSet (O_cont idx)) := by
              have hm : Measurable fun pt : Fin 2 → ℝ ↦ F (Fin.snoc prev (.sampleResp pt)) := by
                refine hF_meas.comp (Measurable.of_eval fun j ↦ ?_)
                refine Fin.lastCases ?_ (fun i ↦ ?_) j
                · simpa only [Fin.snoc_last] using
                    measurable_to_unionQueryResp (measurable_inr.comp measurable_inl)
                · simpa only [Fin.snoc_castSucc] using measurable_const
              exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
                (Filter.Eventually.of_forall fun pt ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
            calc |∫ pt, F (Fin.snoc prev (.sampleResp pt)) ∂(uniformOnSet (O_cont idx))|
                ≤ ∫ pt, |F (Fin.snoc prev (.sampleResp pt))| ∂(uniformOnSet (O_cont idx)) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _pt, (1 : ℝ) ∂(uniformOnSet (O_cont idx)) :=
                  integral_mono hint.abs (integrable_const _) fun pt ↦ hF_bd _
              _ = 1 := by simp
      -- Helper: splitting `Measure.pi` at `t0` via `piEquivPiSubtypeProd`.
      let eSub (α : Type) [MeasurableSpace α] :=
        MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin q ↦ α) (· = t0)
      -- Step A: Show RHS reduces to `∫ G (continuousExecPrefix ... k)`.
      have hRHS :
          (∫ contDraws : ContinuousSampleDraw 2 N q,
            F (continuousExecPrefix alg O_cont ω contDraws (k + 1) hk)
              ∂(continuousSampleMeasure O_cont q)) =
          ∫ contDraws : ContinuousSampleDraw 2 N q,
            G (continuousExecPrefix alg O_cont ω contDraws k hk_le)
              ∂(continuousSampleMeasure O_cont q) := by
        have hdep_cont : ∀ (m : ℕ) (hm : m ≤ q) (d₁ d₂ : ContinuousSampleDraw 2 N q),
            (∀ t : Fin q, t.1 < m → d₁ t = d₂ t) →
            continuousExecPrefix alg O_cont ω d₁ m hm =
              continuousExecPrefix alg O_cont ω d₂ m hm := by
          intro m
          induction m with
          | zero => intro _ _ _ _; simp only [continuousExecPrefix_zero]
          | succ m' ihm =>
              intro hm d₁ d₂ hagree
              have hprev := ihm (Nat.le_of_succ_le hm) d₁ d₂ fun t ht ↦ hagree t (by omega)
              have hstep := hagree ⟨m', hm⟩ (Nat.lt_succ_self m')
              simp only [continuousExecPrefix_succ, hprev, hstep]
        let νStep : Measure (Fin N → Fin 2 → ℝ) :=
          Measure.pi fun i : Fin N ↦ uniformOnSet (O_cont i)
        let μSub := Measure.pi fun _ : {t : Fin q // t = t0} ↦ νStep
        let μRest := Measure.pi fun _ : {t : Fin q // ¬ t = t0} ↦ νStep
        have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : Fin q ↦ νStep) (· = t0)
        have hmeas_LHS : Measurable fun d : ContinuousSampleDraw 2 N q ↦
            F (continuousExecPrefix alg O_cont ω d (k + 1) hk) :=
          hF_meas.comp ((measurable_continuousExecPrefix alg O_cont hO_cont_meas (k + 1) hk).comp
            (measurable_const.prodMk measurable_id))
        have hmeas_RHS : Measurable fun d : ContinuousSampleDraw 2 N q ↦
            G (continuousExecPrefix alg O_cont ω d k hk_le) :=
          hG_meas.comp ((measurable_continuousExecPrefix alg O_cont hO_cont_meas k hk_le).comp
            (measurable_const.prodMk measurable_id))
        let e : ContinuousSampleDraw 2 N q ≃ᵐ _ := eSub (Fin N → Fin 2 → ℝ)
        have hpi_eq : @Measure.pi {t : Fin q // t = t0} (fun _ ↦ Fin N → Fin 2 → ℝ)
            (Subtype.fintype (· = t0)) (fun _ ↦ inferInstance) (fun _ ↦ νStep) = μSub :=
          congrArg (fun inst ↦ @Measure.pi {t : Fin q // t = t0} (fun _ ↦ Fin N → Fin 2 → ℝ)
            inst (fun _ ↦ inferInstance) (fun _ ↦ νStep))
            (Subsingleton.elim (Subtype.fintype (· = t0)) (Fintype.subtypeEq t0))
        have hL_split :
            (∫ d, F (continuousExecPrefix alg O_cont ω d (k + 1) hk)
              ∂(continuousSampleMeasure O_cont q)) =
            ∫ p : ({t : Fin q // t = t0} → Fin N → Fin 2 → ℝ) ×
                ({t : Fin q // ¬ t = t0} → Fin N → Fin 2 → ℝ),
              F (continuousExecPrefix alg O_cont ω (e.symm p) (k + 1) hk) ∂(μSub.prod μRest) := by
          rw [continuousSampleMeasure_eq, ← hpi_eq]
          dsimp only [μRest, νStep]
          simpa only [e, eSub, MeasurableEquiv.symm_apply_apply] using
            hmp.integral_comp' (g := fun p ↦
              F (continuousExecPrefix alg O_cont ω (e.symm p) (k + 1) hk))
        have hR_split :
            (∫ d, G (continuousExecPrefix alg O_cont ω d k hk_le)
              ∂(continuousSampleMeasure O_cont q)) =
            ∫ p : ({t : Fin q // t = t0} → Fin N → Fin 2 → ℝ) ×
                ({t : Fin q // ¬ t = t0} → Fin N → Fin 2 → ℝ),
              G (continuousExecPrefix alg O_cont ω (e.symm p) k hk_le) ∂(μSub.prod μRest) := by
          rw [continuousSampleMeasure_eq, ← hpi_eq]
          dsimp only [μRest, νStep]
          simpa only [e, eSub, MeasurableEquiv.symm_apply_apply] using
            hmp.integral_comp' (g := fun p ↦
              G (continuousExecPrefix alg O_cont ω (e.symm p) k hk_le))
        have hintL : Integrable (fun p ↦ F (continuousExecPrefix alg O_cont ω (e.symm p) (k +
          1) hk))
            (μSub.prod μRest) :=
          (integrable_const (1 : ℝ)).mono' (hmeas_LHS.comp e.symm.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
        have hintR : Integrable (fun p ↦ G (continuousExecPrefix alg O_cont ω (e.symm p) k hk_le))
            (μSub.prod μRest) :=
          (integrable_const (1 : ℝ)).mono' (hmeas_RHS.comp e.symm.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hG_bd _)
        rw [hL_split, hR_split, MeasureTheory.integral_prod_symm _ hintL,
          MeasureTheory.integral_prod_symm _ hintR]
        refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
        -- For fixed `rest`, `prev` does not depend on the `t0` component `sub`.
        let sub0 : {t : Fin q // t = t0} → Fin N → Fin 2 → ℝ := fun _ _ _ ↦ 0
        let prev := continuousExecPrefix alg O_cont ω (e.symm (sub0, rest)) k hk_le
        have hprev_eq (sub : {t : Fin q // t = t0} → Fin N → Fin 2 → ℝ) :
            continuousExecPrefix alg O_cont ω (e.symm (sub, rest)) k hk_le = prev := by
          refine hdep_cont k hk_le _ _ fun t ht ↦ ?_
          have hne : t ≠ t0 := fun h ↦ by subst h; simp [t0] at ht
          simp [e, eSub, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hne]
        have hstep_eq (sub : {t : Fin q // t = t0} → Fin N → Fin 2 → ℝ) :
            continuousExecPrefix alg O_cont ω (e.symm (sub, rest)) (k + 1) hk =
              Fin.snoc prev (continuousAnswerCmd O_cont (sub ⟨t0, rfl⟩) (alg.step t0 (ω,
                prev))) := by
          rw [continuousExecPrefix_succ, hprev_eq sub]
          change (Fin.snoc prev
            (continuousAnswerCmd O_cont (e.symm (sub, rest) t0) (alg.step t0 (ω, prev))) :
              Fin (k + 1) → UnionQueryResp (Fin 2 → ℝ)) = _
          congr 2
          simp [e, eSub, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
        simp_rw [hprev_eq, hstep_eq, integral_const, probReal_univ, one_smul]
        dsimp only [G]
        cases alg.step t0 (ω, prev) with
        | askVolume idx => simp [continuousAnswerCmd_askVolume]
        | askContains x idx => simp [continuousAnswerCmd_askContains]
        | askSample idx =>
            simp only [continuousAnswerCmd_askSample]
            have hmeas_pt : Measurable fun pt : Fin 2 → ℝ ↦ F (Fin.snoc prev (.sampleResp pt)) := by
              refine hF_meas.comp (Measurable.of_eval fun j ↦ ?_)
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · simpa only [Fin.snoc_last] using
                  measurable_to_unionQueryResp (measurable_inr.comp measurable_inl)
              · simpa only [Fin.snoc_castSucc] using measurable_const
            have hmp1 := measurePreserving_eval (fun _ : {t : Fin q // t = t0} ↦ νStep) ⟨t0, rfl⟩
            have hmp2 := measurePreserving_eval (fun i : Fin N ↦ uniformOnSet (O_cont i)) idx
            have hcomp := hmp2.comp hmp1
            rw [← hcomp.map_eq, integral_map hcomp.measurable.aemeasurable
              hmeas_pt.aestronglyMeasurable]
            rfl
      -- Step B: Show LHS reduces to `∫ (avg over draws of G (reconstruct ... k)) ∂μU`.
      have hLHS :
          (∫ u : Fin q → Fin 2 → ℝ,
            (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω u (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * (k +
                  1)) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂μU) =
          ∫ u : Fin q → Fin 2 → ℝ,
            (∑ draws : DiscreteSampleDraw O (4 * q),
              G (reconstructContPrefix alg ω u k hk_le
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * k) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂μU := by
        -- Prefix independence of `discreteExecPrefix` and `reconstructContPrefix`.
        have hdep_disc : ∀ (m : ℕ) (hm : m ≤ 4 * q) (u₁ u₂ : Fin q → Fin 2 → ℝ)
            (d₁ d₂ : DiscreteSampleDraw O (4 * q)),
            (∀ t : Fin q, 4 * t.1 < m → u₁ t = u₂ t) →
            (∀ s : Fin (4 * q), s.1 < m → d₁ s = d₂ s) →
            discreteExecPrefix (simContByDisc hn alg) O (ω, u₁) d₁ m hm =
              discreteExecPrefix (simContByDisc hn alg) O (ω, u₂) d₂ m hm := by
          intro m
          induction m with
          | zero => intro _ _ _ _ _ _ _; simp only [discreteExecPrefix_zero]
          | succ m' ihm =>
              intro hm u₁ u₂ d₁ d₂ hu hd
              have hprev := ihm (Nat.le_of_succ_le hm) u₁ u₂ d₁ d₂
                (fun t ht ↦ hu t (by omega)) (fun s hs ↦ hd s (by omega))
              have hrecon_eq : ∀ (r : ℕ) (hr : r ≤ q) (h4r : 4 * r ≤ m')
                  (resps : Fin (4 * r) → UnionQueryResp (ℤ × ℤ)),
                  reconstructContPrefix alg ω u₁ r hr resps =
                    reconstructContPrefix alg ω u₂ r hr resps := by
                intro r
                induction r with
                | zero => intro _ _ _; rfl
                | succ r' ihr =>
                    intro hr h4r resps
                    have hp := ihr (Nat.le_of_succ_le hr) (by omega)
                      (fun j ↦ resps ⟨j.1, by omega⟩)
                    have hur : u₁ ⟨r', hr⟩ = u₂ ⟨r', hr⟩ :=
                      hu ⟨r', hr⟩ (show 4 * r' < m' + 1 by omega)
                    simp only [reconstructContPrefix, hp, hur]
              have hdm := hd ⟨m', hm⟩ (Nat.lt_succ_self m')
              simp only [discreteExecPrefix_succ, hprev, hdm]
              congr 2
              dsimp only [simContByDisc]
              congr 3
              exact hrecon_eq (m' / 4) (by omega) (by omega) _
        have hdep_recon : ∀ (r : ℕ) (hr : r ≤ q) (u₁ u₂ : Fin q → Fin 2 → ℝ)
            (resps : Fin (4 * r) → UnionQueryResp (ℤ × ℤ)),
            (∀ t : Fin q, t.1 < r → u₁ t = u₂ t) →
            reconstructContPrefix alg ω u₁ r hr resps =
              reconstructContPrefix alg ω u₂ r hr resps := by
          intro r
          induction r with
          | zero => intro _ _ _ _ _; rfl
          | succ r' ihr =>
              intro hr u₁ u₂ resps hu
              have hp := ihr (Nat.le_of_succ_le hr) u₁ u₂ (fun j ↦ resps ⟨j.1, by omega⟩)
                fun t ht ↦ hu t (by omega)
              have hur : u₁ ⟨r', hr⟩ = u₂ ⟨r', hr⟩ := hu ⟨r', hr⟩ (Nat.lt_succ_self r')
              simp only [reconstructContPrefix, hp, hur]
        -- Split `μU` at `t0 := ⟨k, hk⟩` using `piEquivPiSubtypeProd`.
        let eU : (Fin q → Fin 2 → ℝ) ≃ᵐ _ := eSub (Fin 2 → ℝ)
        let μUSub := Measure.pi fun _ : {t : Fin q // t = t0} ↦ unitSquareMeasure
        let μURest := Measure.pi fun _ : {t : Fin q // ¬ t = t0} ↦ unitSquareMeasure
        have hmpU := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (fun _ : Fin q ↦ unitSquareMeasure) (· = t0)
        have hmeas_disc_k (m : ℕ) (hm : m ≤ 4 * q) (draws : DiscreteSampleDraw O (4 * q)) :
            Measurable fun u : Fin q → Fin 2 → ℝ ↦
              discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws m hm :=
          (measurable_discreteExecPrefix (simContByDisc hn alg) O draws m hm).comp
            (measurable_const.prodMk measurable_id)
        have hmeas_L_u : Measurable fun u : Fin q → Fin 2 → ℝ ↦
            (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω u (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * (k +
                  1)) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) := by
          refine (Finset.measurable_sum Finset.univ fun draws _ ↦ ?_).div_const _
          exact hF_meas.comp ((measurable_reconstructContPrefix alg (k + 1) hk).comp
            ((measurable_const.prodMk measurable_id).prodMk
              (hmeas_disc_k (4 * (k + 1)) (by omega) draws)))
        have hmeas_R_u : Measurable fun u : Fin q → Fin 2 → ℝ ↦
            (∑ draws : DiscreteSampleDraw O (4 * q),
              G (reconstructContPrefix alg ω u k hk_le
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * k) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) := by
          refine (Finset.measurable_sum Finset.univ fun draws _ ↦ ?_).div_const _
          exact hG_meas.comp ((measurable_reconstructContPrefix alg k hk_le).comp
            ((measurable_const.prodMk measurable_id).prodMk
              (hmeas_disc_k (4 * k) (by omega) draws)))
        have hbd_avg : ∀ (φ : DiscreteSampleDraw O (4 * q) → ℝ), (∀ d, |φ d| ≤ 1) →
            |(∑ d : DiscreteSampleDraw O (4 * q), φ d) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ)| ≤ 1 := by
          intro φ hφ
          have hc : (0 : ℝ) < (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) :=
            Nat.cast_pos.mpr Fintype.card_pos
          rw [abs_div, abs_of_pos hc, div_le_one hc]
          calc |∑ d, φ d| ≤ ∑ d, |φ d| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d : DiscreteSampleDraw O (4 * q), (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ hφ d
            _ = (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) := by simp
        have hintLu : Integrable (fun p : ({t : Fin q // t = t0} → Fin 2 → ℝ) ×
              ({t : Fin q // ¬ t = t0} → Fin 2 → ℝ) ↦
            (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω (eU.symm p) (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm p) draws
                  (4 * (k + 1)) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ)) (μUSub.prod μURest) :=
          (integrable_const (1 : ℝ)).mono' (hmeas_L_u.comp eU.symm.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ by
              rw [Real.norm_eq_abs]; exact hbd_avg _ fun _ ↦ hF_bd _)
        have hintRu : Integrable (fun p : ({t : Fin q // t = t0} → Fin 2 → ℝ) ×
              ({t : Fin q // ¬ t = t0} → Fin 2 → ℝ) ↦
            (∑ draws : DiscreteSampleDraw O (4 * q),
              G (reconstructContPrefix alg ω (eU.symm p) k hk_le
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm p) draws
                  (4 * k) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ)) (μUSub.prod μURest) :=
          (integrable_const (1 : ℝ)).mono' (hmeas_R_u.comp eU.symm.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ by
              rw [Real.norm_eq_abs]; exact hbd_avg _ fun _ ↦ hG_bd _)
        have hpiU_eq : @Measure.pi {t : Fin q // t = t0} (fun _ ↦ Fin 2 → ℝ)
            (Subtype.fintype (· = t0)) (fun _ ↦ inferInstance) (fun _ ↦ unitSquareMeasure) =
            μUSub :=
          congrArg (fun inst ↦ @Measure.pi {t : Fin q // t = t0} (fun _ ↦ Fin 2 → ℝ)
            inst (fun _ ↦ inferInstance) (fun _ ↦ unitSquareMeasure))
            (Subsingleton.elim (Subtype.fintype (· = t0)) (Fintype.subtypeEq t0))
        have hLu_split :
            (∫ u, (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω u (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws
                  (4 * (k + 1)) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂μU) =
            ∫ p, (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω (eU.symm p) (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm p) draws
                  (4 * (k + 1)) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂(μUSub.prod μURest) := by
          rw [← hpiU_eq]
          dsimp only [μU, μURest]
          simpa only [eU, eSub, MeasurableEquiv.symm_apply_apply] using
            hmpU.integral_comp' (g := fun p ↦ (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω (eU.symm p) (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm p) draws
                  (4 * (k + 1)) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ))
        have hRu_split :
            (∫ u, (∑ draws : DiscreteSampleDraw O (4 * q),
              G (reconstructContPrefix alg ω u k hk_le
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws
                  (4 * k) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂μU) =
            ∫ p, (∑ draws : DiscreteSampleDraw O (4 * q),
              G (reconstructContPrefix alg ω (eU.symm p) k hk_le
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm p) draws
                  (4 * k) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) ∂(μUSub.prod μURest) := by
          rw [← hpiU_eq]
          dsimp only [μU, μURest]
          simpa only [eU, eSub, MeasurableEquiv.symm_apply_apply] using
            hmpU.integral_comp' (g := fun p ↦ (∑ draws : DiscreteSampleDraw O (4 * q),
              G (reconstructContPrefix alg ω (eU.symm p) k hk_le
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm p) draws
                  (4 * k) (by omega)))) /
              (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ))
        rw [hLu_split, hRu_split, MeasureTheory.integral_prod_symm _ hintLu,
          MeasureTheory.integral_prod_symm _ hintRu]
        refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
        -- For fixed `rest`, `prev(draws)` does not depend on `sub` (`u t0`) or on `draws (4*k)`.
        let sub0 : {t : Fin q // t = t0} → Fin 2 → ℝ := fun _ _ ↦ 0
        let prevOf (draws : DiscreteSampleDraw O (4 * q)) :=
          reconstructContPrefix alg ω (eU.symm (sub0, rest)) k hk_le
            (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub0, rest)) draws
              (4 * k) (by omega))
        have hprev_indep (sub : {t : Fin q // t = t0} → Fin 2 → ℝ)
            (draws : DiscreteSampleDraw O (4 * q)) :
            reconstructContPrefix alg ω (eU.symm (sub, rest)) k hk_le
              (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub, rest)) draws
                (4 * k) (by omega)) = prevOf draws := by
          have hdisc : discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub, rest)) draws
                (4 * k) (by omega) =
              discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub0, rest)) draws
                (4 * k) (by omega) :=
            hdep_disc (4 * k) (by omega) _ _ draws draws
              (fun t ht ↦ by
                have hne : t ≠ t0 := fun h ↦ by subst h; simp [t0] at ht
                simp [eU, eSub, MeasurableEquiv.piEquivPiSubtypeProd,
                  Equiv.piEquivPiSubtypeProd, hne])
              (fun _ _ ↦ rfl)
          rw [hdisc]
          exact hdep_recon k hk_le _ _ _ fun t ht ↦ by
            have hne : t ≠ t0 := fun h ↦ by subst h; simp [t0] at ht
            simp [eU, eSub, MeasurableEquiv.piEquivPiSubtypeProd,
              Equiv.piEquivPiSubtypeProd, hne]
        -- Average inside the `draws` sum over `draws ⟨4 * k, _⟩` BEFORE integrating over `sub`!
        let s0 : Fin (4 * q) := ⟨4 * k, by omega⟩
        let V := (j : Fin (2 * n)) → { p : ℤ × ℤ // p ∈ O j }
        have hVpos : (Fintype.card V : ℝ) ≠ 0 := by
          have : Nonempty V := ⟨fun j ↦ ⟨(hO_ne j).choose, (hO_ne j).choose_spec⟩⟩
          exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hsum_avg (sub : {t : Fin q // t = t0} → Fin 2 → ℝ) :
            (∑ draws : DiscreteSampleDraw O (4 * q),
              F (reconstructContPrefix alg ω (eU.symm (sub, rest)) (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub, rest)) draws
                  (4 * (k + 1)) (by omega)))) =
            ∑ draws : DiscreteSampleDraw O (4 * q),
              match alg.step t0 (ω, prevOf draws) with
              | .askVolume idx =>
                  F (Fin.snoc (prevOf draws) (.volResp (volume (O_cont idx)).toReal))
              | .askContains x idx =>
                  F (Fin.snoc (prevOf draws)
                    (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
              | .askSample idx =>
                  (∑ pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) },
                    F (Fin.snoc (prevOf draws)
                      (.sampleResp (fun c ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c)))) /
                    ((O (padIdx hn idx)).card : ℝ) := by
          have havg := sum_set_eq_card_mul (fun d : DiscreteSampleDraw O (4 * q) ↦ d s0)
            (fun d (v : V) ↦ Function.update d s0 v)
            (fun d v ↦ Function.update_self s0 v d)
            (fun d v ↦ by rw [Function.update_idem, Function.update_eq_self])
            (fun d ↦ F (reconstructContPrefix alg ω (eU.symm (sub, rest)) (k + 1) hk
              (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub, rest)) d
                (4 * (k + 1)) (by omega))))
          have hstep (d : DiscreteSampleDraw O (4 * q)) :
              (∑ v : V, F (reconstructContPrefix alg ω (eU.symm (sub, rest)) (k + 1) hk
                (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub, rest))
                  (Function.update d s0 v) (4 * (k + 1)) (by omega)))) =
              (Fintype.card V : ℝ) *
                match alg.step t0 (ω, prevOf d) with
                | .askVolume idx => F (Fin.snoc (prevOf d) (.volResp (volume (O_cont idx)).toReal))
                | .askContains x idx =>
                    F (Fin.snoc (prevOf d)
                      (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
                | .askSample idx =>
                    (∑ pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) },
                      F (Fin.snoc (prevOf d)
                        (.sampleResp (fun c ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c)))) /
                      ((O (padIdx hn idx)).card : ℝ) := by
            have hupd_prev (v : V) : prevOf (Function.update d s0 v) = prevOf d := by
              dsimp only [prevOf]
              congr 1
              exact hdep_disc (4 * k) (by omega) _ _ _ d (fun _ _ ↦ rfl) fun s hs ↦ by
                have hne : s ≠ s0 := fun h ↦ by subst h; simp [s0] at hs
                simp [Function.update, hne]
            have hu_eval : eU.symm (sub, rest) t0 = sub ⟨t0, rfl⟩ := by
              simp [eU, eSub, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
            have hrew (v : V) :
                F (reconstructContPrefix alg ω (eU.symm (sub, rest)) (k + 1) hk
                  (discreteExecPrefix (simContByDisc hn alg) O (ω, eU.symm (sub, rest))
                    (Function.update d s0 v) (4 * (k + 1)) (by omega))) =
                match alg.step t0 (ω, prevOf d) with
                | .askVolume idx => F (Fin.snoc (prevOf d) (.volResp (volume (O_cont idx)).toReal))
                | .askContains x idx =>
                    F (Fin.snoc (prevOf d)
                      (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
                | .askSample idx =>
                    F (Fin.snoc (prevOf d)
                      (.sampleResp (fun c ↦ (toVec2 (v (padIdx hn idx)).1 c : ℝ) +
                        sub ⟨t0, rfl⟩ c))) := by
              rw [reconstructContPrefix_simContByDisc_succ hn alg O ω (eU.symm (sub, rest))
                (Function.update d s0 v) hk, hprev_indep sub (Function.update d s0 v), hupd_prev v]
              change F (Fin.snoc (prevOf d) (match alg.step t0 (ω, prevOf d) with
                | .askVolume idx => .volResp (volume (O_cont idx)).toReal
                | .askSample idx =>
                    let p := (Function.update d s0 v s0 (padIdx hn idx)).1
                    .sampleResp (fun c ↦ (toVec2 p c : ℝ) + eU.symm (sub, rest) t0 c)
                | .askContains x idx =>
                    .containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _)))) = _
              rw [Function.update_self, hu_eval]
              cases alg.step t0 (ω, prevOf d) <;> rfl
            simp_rw [hrew]
            cases alg.step t0 (ω, prevOf d) with
            | askVolume idx => simp
            | askContains x idx => simp
            | askSample idx =>
                have hOcard : ((O (padIdx hn idx)).card : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hO_ne _)).ne'
                have hpt := sum_set_eq_card_mul (fun v : V ↦ v (padIdx hn idx))
                  (fun v (pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) }) ↦
                    Function.update v (padIdx hn idx) pt)
                  (fun v pt ↦ Function.update_self (padIdx hn idx) pt v)
                  (fun v pt ↦ by rw [Function.update_idem, Function.update_eq_self])
                  (fun v ↦ F (Fin.snoc (prevOf d)
                    (.sampleResp (fun c ↦ (toVec2 (v (padIdx hn idx)).1 c : ℝ) +
                      sub ⟨t0, rfl⟩ c))))
                have hpt' : (∑ _v : V, ∑ pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) },
                      F (Fin.snoc (prevOf d)
                        (.sampleResp (fun c ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c)))) =
                    ((O (padIdx hn idx)).card : ℝ) * ∑ v : V, F (Fin.snoc (prevOf d)
                      (.sampleResp (fun c ↦ (toVec2 (v (padIdx hn idx)).1 c : ℝ) +
                        sub ⟨t0, rfl⟩ c))) := by
                  simpa only [Function.update_self, Fintype.card_coe] using hpt
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hpt'
                field_simp
                linarith
          refine mul_left_cancel₀ hVpos ?_
          rw [← havg]
          trans (∑ draws : DiscreteSampleDraw O (4 * q),
              (Fintype.card V : ℝ) *
                match alg.step t0 (ω, prevOf draws) with
                | .askVolume idx =>
                    F (Fin.snoc (prevOf draws) (.volResp (volume (O_cont idx)).toReal))
                | .askContains x idx =>
                    F (Fin.snoc (prevOf draws)
                      (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
                | .askSample idx =>
                    (∑ pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) },
                      F (Fin.snoc (prevOf draws)
                        (.sampleResp (fun c ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c)))) /
                      ((O (padIdx hn idx)).card : ℝ))
          · exact Finset.sum_congr rfl fun draws _ ↦ hstep draws
          · rw [← Finset.mul_sum]
        simp_rw [hsum_avg, hprev_indep, integral_const, probReal_univ, one_smul]
        rw [integral_div]
        -- Exchange `∫ sub` with `∑ draws`!
        have hint_each (draws : DiscreteSampleDraw O (4 * q)) :
            Integrable (fun sub : {t : Fin q // t = t0} → Fin 2 → ℝ ↦
              match alg.step t0 (ω, prevOf draws) with
              | .askVolume idx =>
                  F (Fin.snoc (prevOf draws) (.volResp (volume (O_cont idx)).toReal))
              | .askContains x idx =>
                  F (Fin.snoc (prevOf draws)
                    (.containsResp (@decide (x ∈ O_cont idx) (Classical.propDecidable _))))
              | .askSample idx =>
                  (∑ pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) },
                    F (Fin.snoc (prevOf draws)
                      (.sampleResp (fun c ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c)))) /
                    ((O (padIdx hn idx)).card : ℝ)) μUSub := by
          cases alg.step t0 (ω, prevOf draws) with
          | askVolume idx => exact integrable_const _
          | askContains x idx => exact integrable_const _
          | askSample idx =>
              refine Integrable.div_const (integrable_finsetSum Finset.univ fun pt _ ↦ ?_) _
              have hm : Measurable fun sub : {t : Fin q // t = t0} → Fin 2 → ℝ ↦
                  F (Fin.snoc (prevOf draws)
                    (.sampleResp (fun c ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c))) := by
                refine hF_meas.comp (Measurable.of_eval fun j ↦ ?_)
                refine Fin.lastCases ?_ (fun i ↦ ?_) j
                · have hm_pt : Measurable fun sub : {t : Fin q // t = t0} → Fin 2 → ℝ ↦
                      (fun c : Fin 2 ↦ (toVec2 pt.1 c : ℝ) + sub ⟨t0, rfl⟩ c) :=
                    measurable_pi_iff.mpr fun c ↦ measurable_const.add
                      ((measurable_pi_apply c).comp
                        (measurable_pi_apply (⟨t0, rfl⟩ : {t : Fin q // t = t0})))
                  simpa only [Fin.snoc_last] using
                    measurable_to_unionQueryResp ((measurable_inr.comp measurable_inl).comp hm_pt)
                · simpa only [Fin.snoc_castSucc] using measurable_const
              exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
                (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
        rw [integral_finsetSum Finset.univ fun d _ ↦ hint_each d]
        congr 1
        refine Finset.sum_congr rfl fun draws _ ↦ ?_
        dsimp only [G]
        cases alg.step t0 (ω, prevOf draws) with
        | askVolume idx => simp
        | askContains x idx => simp
        | askSample idx =>
            dsimp only
            -- Apply `map_uniform_unitCubeBlowUp` to turn average over `pt ∈ O (padIdx hn idx)`
            -- + integral over `u_t0 ∼ unitSquareMeasure` into `∫ pt, F(...) ∂uniformOnSet (O_cont
            -- idx)`.
            let X := (O (padIdx hn idx)).image toVec2
            have hX_ne : X.Nonempty := (hO_ne (padIdx hn idx)).image toVec2
            have hX_card : X.card = (O (padIdx hn idx)).card :=
              Finset.card_image_of_injective _ toVec2_injective
            let μX : Measure (Fin 2 → ℤ) := (X.card : ℝ≥0∞)⁻¹ • ∑ z ∈ X, Measure.dirac z
            have hμX_prob : IsProbabilityMeasure μX := by
              refine ⟨?_⟩
              rw [_root_.smul_apply, smul_eq_mul]
              have hsum : (∑ z ∈ X, Measure.dirac z) Set.univ = (X.card : ℝ≥0∞) := by
                classical
                induction X using Finset.induction_on with
                | empty => simp
                | insert z s hz ih =>
                    rw [Finset.sum_insert hz, add_apply,
                      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
                      ih, Finset.card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one, add_comm]
              rw [hsum]
              exact ENNReal.inv_mul_cancel (Nat.cast_pos.mpr hX_ne.card_pos).ne'
                (ENNReal.natCast_ne_top _)
            let hF_pt : (Fin 2 → ℝ) → ℝ := fun pt ↦ F (Fin.snoc (prevOf draws) (.sampleResp pt))
            have hF_pt_meas : Measurable hF_pt := by
              refine hF_meas.comp (Measurable.of_eval fun j ↦ ?_)
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · simpa only [Fin.snoc_last] using
                  measurable_to_unionQueryResp (measurable_inr.comp measurable_inl)
              · simpa only [Fin.snoc_castSucc] using measurable_const
            let addMap : (Fin 2 → ℤ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
              fun p c ↦ (p.1 c : ℝ) + p.2 c
            have hadd_meas : Measurable addMap := by
              refine measurable_pi_iff.mpr fun c ↦ ?_
              exact ((Measurable.of_discrete (f := fun z : Fin 2 → ℤ ↦ (z c : ℝ))).comp
                measurable_fst).add ((measurable_pi_apply c).comp measurable_snd)
            have hpush : (μX.prod unitSquareMeasure).map addMap = uniformOnSet (O_cont idx) := by
              rw [uniformOnSet_eq, show O_cont idx = unitCubeBlowUp X from blowUp2D_eq _]
              exact map_uniform_unitCubeBlowUp hX_ne
            have hrhs_eq : (∫ pt, hF_pt pt ∂(uniformOnSet (O_cont idx))) =
                ∫ p, hF_pt (addMap p) ∂(μX.prod unitSquareMeasure) := by
              rw [← hpush, integral_map hadd_meas.aemeasurable hF_pt_meas.aestronglyMeasurable]
            have hint_prod : Integrable (fun p : (Fin 2 → ℤ) × (Fin 2 → ℝ) ↦ hF_pt (addMap p))
                (μX.prod unitSquareMeasure) :=
              (integrable_const (1 : ℝ)).mono'
                (hF_pt_meas.comp hadd_meas).aestronglyMeasurable
                (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
            have hμX_int : ∀ g : (Fin 2 → ℤ) → ℝ,
                (∫ z, g z ∂μX) = (∑ z ∈ X, g z) / (X.card : ℝ) := by
              intro g
              have hfin_int : ∀ s : Finset (Fin 2 → ℤ),
                  Integrable g (∑ w ∈ s, Measure.dirac w) ∧
                    ∫ z, g z ∂(∑ w ∈ s, Measure.dirac w) = ∑ w ∈ s, g w := by
                intro s
                classical
                induction s using Finset.induction_on with
                | empty => simp [integrable_zero_measure]
                | insert w s' hw ihs =>
                    rw [Finset.sum_insert hw]
                    refine ⟨(integrable_dirac (by simp)).add_measure ihs.1, ?_⟩
                    rw [integral_add_measure (integrable_dirac (by simp)) ihs.1,
                      integral_dirac, ihs.2, Finset.sum_insert hw]
              rw [integral_smul_measure, (hfin_int X).2, ENNReal.toReal_inv,
                ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]
            rw [hrhs_eq, MeasureTheory.integral_prod _ hint_prod, hμX_int, hX_card]
            have hmp_sub := measurePreserving_eval
              (fun _ : {t : Fin q // t = t0} ↦ unitSquareMeasure) ⟨t0, rfl⟩
            have hsum_X : (∑ z ∈ X, ∫ u, hF_pt (addMap (z, u)) ∂unitSquareMeasure) =
                ∑ pt : { p : ℤ × ℤ // p ∈ O (padIdx hn idx) },
                  ∫ sub, hF_pt (addMap (toVec2 pt.1, sub ⟨t0, rfl⟩)) ∂μUSub := by
              rw [Finset.sum_image (fun a _ b _ h ↦ toVec2_injective h), ← Finset.sum_attach]
              refine Finset.sum_congr rfl fun pt _ ↦ ?_
              have hgm : Measurable fun u : Fin 2 → ℝ ↦ hF_pt (addMap (toVec2 pt.1, u)) :=
                hF_pt_meas.comp (hadd_meas.comp (measurable_const.prodMk measurable_id))
              rw [← hmp_sub.map_eq, integral_map hmp_sub.measurable.aemeasurable
                hgm.aestronglyMeasurable]
            rw [hsum_X, integral_div]
            congr 1
            refine (integral_finsetSum Finset.univ fun pt _ ↦ ?_)
            have hm : Measurable fun sub : {t : Fin q // t = t0} → Fin 2 → ℝ ↦
                hF_pt (addMap (toVec2 pt.1, sub ⟨t0, rfl⟩)) :=
              (hF_pt_meas.comp (hadd_meas.comp (measurable_const.prodMk measurable_id))).comp
                (measurable_pi_apply (⟨t0, rfl⟩ : {t : Fin q // t = t0}))
            exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
      rw [hLHS, hRHS]
      exact ih hk_le G hG_meas hG_bd

/-- Explicit constant `c_cont := discreteLowerBoundConst / 12` for **Theorem 1**
(`thm_lowerbound`). -/
noncomputable def continuousLowerBoundConst : ℝ :=
  discreteLowerBoundConst / 12

/-- Positivity of `continuousLowerBoundConst`. -/
theorem continuousLowerBoundConst_pos : 0 < continuousLowerBoundConst := by
  unfold continuousLowerBoundConst
  have := discreteLowerBoundConst_pos
  positivity

/-- **Theorem 1 (`thm:lowerbound`, `main-arxiv.tex:145-150, 780-790`)**: Any randomized `q`-query
algorithm that computes a `(1 + ε)`-approximation (`0 < ε ≤ 1/6`) to the volume of the union of
`N ≥ 2` equiponderous axis-aligned polygons in `ℝ^2` via `Volume`, `Sample`, and `Contains`
queries with success probability at least `2/3` must make at least
`continuousLowerBoundConst · (N / ε²)` queries (`Ω(N / ε²)`). -/
theorem thm_lowerbound :
    ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (_hN : 2 ≤ N) (ε : ℝ) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 6)
        {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℕ) (alg : RandomizedUnionQueryAlg Ω N (Fin 2 → ℝ) q),
        SolvesContinuousUnionVolume P alg ε →
          c * ((N : ℝ) / ε ^ 2) ≤ (q : ℝ) := by
  refine ⟨continuousLowerBoundConst, continuousLowerBoundConst_pos, ?_⟩
  intro N hN ε hε0 hε1 Ω _ P _ q alg hsolve
  let n : ℕ := N / 2
  have hn : 1 ≤ n := by omega
  have hN_le : N ≤ 3 * n := by omega
  let μU : Measure (Fin q → Fin 2 → ℝ) := Measure.pi fun _ : Fin q ↦ unitSquareMeasure
  let P' : Measure (Ω × (Fin q → Fin 2 → ℝ)) := P.prod μU
  -- Show `simContByDisc hn alg` solves discrete equiponderous union volume on `2 * n` objects.
  have hdisc_solve : SolvesDiscreteUnionVolume P' (simContByDisc hn alg) ε := by
    rw [solvesDiscreteUnionVolume_iff]
    intro O hO_ne hO_eq
    classical
    let O_cont : Fin N → Set (Fin 2 → ℝ) := fun idx ↦ blowUp2D (O (padIdx hn idx))
    have hpoly : ∀ idx : Fin N, IsAxisAlignedPolygon2D (O_cont idx) := fun idx ↦
      isAxisAlignedPolygon2D_blowUp2D (hO_ne (padIdx hn idx))
    have hequip : AreEquiponderous O_cont :=
      areEquiponderous_blowUp2D (by omega) (fun idx ↦ hO_ne (padIdx hn idx))
        (fun i j ↦ hO_eq (padIdx hn i) (padIdx hn j))
    have hcont := solvesContinuousUnionVolume_apply hsolve O_cont hpoly hequip
    -- Union volume equality `Vol(⋃_{idx : Fin N} O_cont idx) = |⋃_{j : Fin (2 * n)} O j|`.
    have hunion_eq : (⋃ idx : Fin N, O_cont idx) =
        blowUp2D ((Finset.univ : Finset (Fin (2 * n))).biUnion O) := by
      ext x
      simp only [Set.mem_iUnion, O_cont, mem_blowUp2D_iff, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨idx, p, hp, hxp⟩
        exact ⟨p, ⟨padIdx hn idx, hp⟩, hxp⟩
      · rintro ⟨p, ⟨j, hp⟩, hxp⟩
        have hpad : padIdx hn (⟨j.1, by omega⟩ : Fin N) = j := by
          simp [padIdx, j.2]
        exact ⟨⟨j.1, by omega⟩, p, hpad.symm ▸ hp, hxp⟩
    have hV_eq : (volume (⋃ idx : Fin N, O_cont idx)).toReal =
        (((Finset.univ : Finset (Fin (2 * n))).biUnion O).card : ℝ) := by
      rw [hunion_eq, volume_blowUp2D, ENNReal.toReal_natCast]
    rw [hV_eq] at hcont
    set V : ℝ := (((Finset.univ : Finset (Fin (2 * n))).biUnion O).card : ℝ)
    -- Compare the two success probabilities via `integral_simContByDisc_eq_continuous`.
    have hO_cont_meas : ∀ idx : Fin N, MeasurableSet (O_cont idx) := fun idx ↦
      measurableSet_blowUp2D _
    have : IsProbabilityMeasure (continuousSampleMeasure O_cont q) :=
      isProbabilityMeasure_continuousSampleMeasure hequip q
    let S_disc : Set ((Ω × (Fin q → Fin 2 → ℝ)) × DiscreteSampleDraw O (4 * q)) :=
      {p | IsEpsApprox ε V (discreteExecFinish (simContByDisc hn alg) O p.1 p.2)}
    let S_cont : Set (Ω × ContinuousSampleDraw 2 N q) :=
      {p | IsEpsApprox ε V (continuousExecFinish alg O_cont p.1 p.2)}
    have hS_disc_meas : MeasurableSet S_disc := by
      have heq : S_disc =
          {p | |discreteExecFinish (simContByDisc hn alg) O p.1 p.2 - V| ≤ ε * V} := by
        ext p; exact isEpsApprox_iff
      rw [heq]
      exact measurableSet_le (continuous_abs.measurable.comp
        ((measurable_discreteExecFinish (simContByDisc hn alg) O).sub_const V)) measurable_const
    have hS_cont_meas : MeasurableSet S_cont := by
      have heq : S_cont = {p | |continuousExecFinish alg O_cont p.1 p.2 - V| ≤ ε * V} := by
        ext p; exact isEpsApprox_iff
      rw [heq]
      exact measurableSet_le (continuous_abs.measurable.comp
        ((measurable_continuousExecFinish alg O_cont hO_cont_meas).sub_const V)) measurable_const
    have hprob_eq : (P'.prod (discreteSampleMeasure O hO_ne (4 * q))).real S_disc =
        (P.prod (continuousSampleMeasure O_cont q)).real S_cont := by
      have hind_disc : ∫ p, S_disc.indicator (fun _ ↦ (1 : ℝ)) p
            ∂(P'.prod (discreteSampleMeasure O hO_ne (4 * q))) =
          (P'.prod (discreteSampleMeasure O hO_ne (4 * q))).real S_disc := by
        rw [integral_indicator_const _ hS_disc_meas, smul_eq_mul, mul_one]
      have hind_cont : ∫ p, S_cont.indicator (fun _ ↦ (1 : ℝ)) p
            ∂(P.prod (continuousSampleMeasure O_cont q)) =
          (P.prod (continuousSampleMeasure O_cont q)).real S_cont := by
        rw [integral_indicator_const _ hS_cont_meas, smul_eq_mul, mul_one]
      rw [← hind_disc, ← hind_cont,
        MeasureTheory.integral_prod _ ((integrable_const (1 : ℝ)).indicator hS_disc_meas),
        MeasureTheory.integral_prod _ ((integrable_const (1 : ℝ)).indicator hS_cont_meas)]
      have hint_P' : Integrable (fun q' : Ω × (Fin q → Fin 2 → ℝ) ↦
            ∫ draws, S_disc.indicator (fun _ ↦ (1 : ℝ)) (q', draws)
              ∂(discreteSampleMeasure O hO_ne (4 * q))) P' :=
        ((integrable_const (1 : ℝ)).indicator hS_disc_meas).integral_prod_left
      rw [MeasureTheory.integral_prod _ hint_P']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hinner_disc (u : Fin q → Fin 2 → ℝ) :
          (∫ draws, S_disc.indicator (fun _ ↦ (1 : ℝ)) ((ω, u), draws)
            ∂(discreteSampleMeasure O hO_ne (4 * q))) =
          (∑ draws : DiscreteSampleDraw O (4 * q),
            if IsEpsApprox ε V
              (alg.finish (ω, reconstructContPrefix alg ω u q le_rfl
                (discreteExecPrefix (simContByDisc hn alg) O (ω, u) draws (4 * q) le_rfl)))
            then (1 : ℝ) else 0) /
          (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) := by
        have : Nonempty (DiscreteSampleDraw O (4 * q)) :=
          ⟨fun _ j ↦ ⟨(hO_ne j).choose, (hO_ne j).choose_spec⟩⟩
        rw [discreteSampleMeasure_eq, integral_fintype Integrable.of_finite]
        have hmeas : ∀ draws : DiscreteSampleDraw O (4 * q),
            ((Cslib.Probability.PMF.uniformOfFintype (DiscreteSampleDraw O (4 * q))).toMeasure).real
              {draws} = (1 : ℝ) / (Fintype.card (DiscreteSampleDraw O (4 * q)) : ℝ) := fun d ↦ by
          rw [Measure.real, PMF.toMeasure_apply_singleton _ d
              (DiscreteMeasurableSpace.forall_measurableSet _),
            Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, one_div]
        simp_rw [hmeas, smul_eq_mul, ← Finset.mul_sum, one_div_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [Set.indicator, S_disc, Set.mem_ofPred_eq, discreteExecFinish_eq, simContByDisc]
        exact if_congr Iff.rfl rfl rfl
      simp_rw [hinner_disc]
      let F : (Fin q → UnionQueryResp (Fin 2 → ℝ)) → ℝ := fun resps ↦
        if IsEpsApprox ε V (alg.finish (ω, resps)) then 1 else 0
      have hF_meas : Measurable F := by
        have hfin : Measurable fun resps : Fin q → UnionQueryResp (Fin 2 → ℝ) ↦
            alg.finish (ω, resps) :=
          alg.measurable_finish.comp (measurable_const.prodMk measurable_id)
        have hset : MeasurableSet {resps | IsEpsApprox ε V (alg.finish (ω, resps))} := by
          have heq : {resps | IsEpsApprox ε V (alg.finish (ω, resps))} =
              {resps | |alg.finish (ω, resps) - V| ≤ ε * V} := by
            ext resps; exact isEpsApprox_iff
          rw [heq]
          exact measurableSet_le (continuous_abs.measurable.comp (hfin.sub_const V))
            measurable_const
        exact measurable_const.ite hset measurable_const
      have hF_bd : ∀ resps, |F resps| ≤ 1 := fun resps ↦ by
        dsimp only [F]; split_ifs <;> norm_num
      have hcoupl := integral_simContByDisc_eq_continuous hn alg O hO_ne ω q le_rfl F
        hF_meas hF_bd
      rw [hcoupl]
      refine integral_congr_ae (Filter.Eventually.of_forall fun draws ↦ ?_)
      simp only [Set.indicator, S_cont, Set.mem_ofPred_eq, continuousExecFinish_eq, F, O_cont]
    have hcont_real : (2 / 3 : ℝ) ≤ (P.prod (continuousSampleMeasure O_cont q)).real S_cont := by
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hcont
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P'.prod (discreteSampleMeasure O hO_ne (4 * q)))
      S_disc)]
    refine ENNReal.ofReal_le_ofReal ?_
    change (2 / 3 : ℝ) ≤ (P'.prod (discreteSampleMeasure O hO_ne (4 * q))).real S_disc
    rw [hprob_eq]
    exact hcont_real
  -- Apply Section 5 discrete lower bound to `simContByDisc hn alg` (making `4 * q` queries).
  have hdlb := lem_discrete_lowerbound P' hn hε0 hε1 (simContByDisc hn alg) hdisc_solve
  have hN_leR : (N : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hN_le
  have h4q : discreteLowerBoundConst * ((n : ℝ) / ε ^ 2) ≤ 4 * (q : ℝ) := by
    simpa [Nat.cast_mul] using hdlb
  unfold continuousLowerBoundConst
  have hpos := discreteLowerBoundConst_pos
  have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
  have hdiv : (N : ℝ) / ε ^ 2 ≤ 3 * ((n : ℝ) / ε ^ 2) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hN_leR hε2.le
  nlinarith

/-- Intended-domain joint-hypothesis non-vacuity witness for **Theorem 1** (`thm_lowerbound`):
exhibits two disjoint equiponderous unit squares `[0, 1]^2` and `[1, 2] × [0, 1]` in `ℝ^2` (both
axis-aligned polygons of volume `1` with union volume `2`), together with a concrete `57`-query
`RandomizedUnionQueryAlg` that genuinely satisfies `SolvesContinuousUnionVolume (Measure.dirac ())
alg (1 / 6)` (via `28` independent inclusion-exclusion samples from `O 0` tested against `O 1`
and Chebyshev's inequality) and the resulting Theorem 1 lower bound `c * (2 / (1 / 6)^2) ≤ 57`. -/
theorem thm_lowerbound_nonvacuity :
    ∃ (O : Fin 2 → Set (Fin 2 → ℝ)) (c : ℝ)
      (alg : RandomizedUnionQueryAlg Unit 2 (Fin 2 → ℝ) 57),
      (∀ i, IsAxisAlignedPolygon2D (O i)) ∧
      AreEquiponderous O ∧
      (volume (⋃ i : Fin 2, O i)).toReal = 2 ∧
      0 < c ∧
      SolvesContinuousUnionVolume (Measure.dirac ()) alg (1 / 6) ∧
      c * ((2 : ℝ) / (1 / 6 : ℝ) ^ 2) ≤ 57 := by
  rcases exists_solvesContinuousUnionVolume_two with ⟨O, alg, hpoly, hequip, hvol, hsolve⟩
  rcases thm_lowerbound with ⟨c, hc, hbound⟩
  exact ⟨O, c, alg, hpoly, hequip, hvol, hc, hsolve,
    hbound 2 (by omega) (1 / 6) (by norm_num) le_rfl (Measure.dirac ()) 57 alg hsolve⟩

end Papers.arxiv_2410_00996
